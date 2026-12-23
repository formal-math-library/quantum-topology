/-
Substitution of drawings in fillings.
-/
import Canon.DefectTQFT.Proofs.FRS.ClosedSubstitution
import Canon.DefectTQFT.Proofs.FRS.DrawingLinearity
import Canon.DefectTQFT.Proofs.FRS.DrawingParts
import Canon.DefectTQFT.Proofs.FRS.DrawingPresentation
import Canon.DefectTQFT.Proofs.FRS.VectorReplacement

/-!
# Substitution of drawings in a Reshetikhin–Turaev theory

Let fillings on one bordism agree outside the column of one chart and show in it drawings between
two centred boundaries, with upright coupons in the plane of the centres.  A linear relation
between the values of the drawings is one between the vectors of the fillings; in particular
drawings with one value give one vector.

## Main results

* `DefectTQFT.RT.exists_graphInvariants_sum_drawings_eq_zero`: connected closed cobordisms.
* `DefectTQFT.RTTheory.sum_mul_closedValue_drawings_eq_zero`: closed cobordisms.
* `DefectTQFT.RTTheory.sum_smul_vector_drawings_eq_zero`,
  `DefectTQFT.RTTheory.vector_eq_of_presentedVal_eq`: fillings.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory Set RibbonGraphB DGGPR DGGPR.Spanning
open LatticeConjectures.Skein (IsSpaceChart)

noncomputable section

universe w v u

namespace DefectTQFT.RT

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

variable {ι : Type w} [Fintype ι] {A A' : Boundary C} {c : ι → k}

/-- **Substitution of drawings in connected closed cobordisms.** -/
theorem exists_graphInvariants_sum_drawings_eq_zero (hθ : TensorCat.IsModular k θ) {D : k}
    (hD : D ^ 2 = TensorCat.premodularDim k θ) [Nonempty ι] (hA : A.IsCentred) (hA' : A'.IsCentred)
    (d : ι → Diagram A A')
    (hd : ∀ a c, ∀ q ∈ unitSquare, ((d a).plaque c q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ ((d a).plaque c) q (0, 1) = (0, 0, s))
    (hsum : ∑ a, c a • (d a).presentedVal hθ.1.2 hA hA' = 0)
    {P : ι → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty}
    {B : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface
      (DecoratedSurface.empty : DecoratedSurface C).surface}
    {χ : ℝ × ℝ × ℝ → B.carrier} {U : Set (ℝ × ℝ × ℝ)} {rest : BordismFigure C B.carrier} {n : ℤ}
    (hχ : IsSpaceChart B.orientation χ U) (hcU : column ⊆ U)
    (hr₁ : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab) (hr₂ : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column)
    (hP : ∀ a, ∃ ψ : (P a).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier,
      CGP.IsBordismEquiv (P a).toBordismB B ψ ∧ (P a).weight = n ∧ (P a).graph.figure.map ψ =
        rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (drawingColumn A A' (d a).figure))
    (hc : ∀ a, ConnectedSpace (P a).toBordismB.carrier)
    (Tc : ∀ a, InManifold C (P a).toBordismB.orientation) (hTc : ∀ a, (P a).HasClosedGraph (Tc a)) :
    ∃ z : ι → k,
      (∀ a, ReshetikhinTuraev.IsGraphInvariant k θ D (Tc a) 0 (z a)) ∧ ∑ a, c a * z a = 0 := by
  classical
  obtain ⟨M, hM, T, χ, U, rest, hUo, hcU, hχ, hinj, hor, hr₁, hr₂, hT, hTz⟩ :=
    exists_cubeModel (θ := θ) (D := D) hχ hcU hr₁ hr₂ hP hc Tc hTc
  obtain ⟨m, L, Tb, φ, G, κ, δ, hG, hpic, hoff, hsame⟩ :=
    exists_cubePresentation_of_drawings M hA hA' d hd T hUo hcU hχ hinj hor hr₁ hr₂ hT
  have := hθ.1.1
  obtain ⟨hfin, -⟩ := hθ.2
  let _ := Fintype.ofFinite (TensorCat.SimpleClass C)
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := TensorCat.IsTensor.unit_end
  choose G' hG' using fun (a : ι) (col : Fin m → TensorCat.SimpleClass C) =>
    (G a).exists_isRecolouring_of_annular (κ a) (hG a).2.1 (fun j => ((hG a).2.2.1 j).1)
      fun j => (col j).out
  choose E' hE' using fun a col => (G' a col).exists_isPresentedBy_expression
  let F : ι → (Fin m → TensorCat.SimpleClass C) → k :=
    fun a col => TensorCat.endScalar k (RibbonDiagramB.eval θ (E' a col))
  have hev : ∀ a col, RibbonDiagramB.eval θ (E' a col) = F a col • 𝟙 (𝟙_ C) :=
    fun a col => (TensorCat.endScalar_smul_id_eq hu _).symm
  refine ⟨fun a => ReshetikhinTuraev.surgeryFactor k θ D ((L.linkingMatrix fun j =>
      (Tb.corePair j).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)).signature m *
        ∑ col, (∏ j, TensorCat.ribbonScalarDim k θ (col j).out) * F a col,
    fun a => (hTz a).2 _ ⟨⟨hθ, fun X _ =>
      TensorCat.IsLocallyFinite.bijective_algebraMap_end k X⟩, hD, inferInstance, m, L, Tb, φ,
      G a, κ a, F a, hG a, fun col => ⟨G' a col, E' a col, hG' a col, hE' a col, hev a col⟩,
      by rw [ReshetikhinTuraev.anomalyFactor, zpow_zero, _root_.one_mul]⟩, ?_⟩
  simp only [mul_left_comm (c _), ← Finset.mul_sum]
  refine mul_eq_zero_of_right _ ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun col _ => ?_
  simp only [mul_left_comm (c _), ← Finset.mul_sum]
  rw [sum_mul_recolouring_drawings_eq_zero hθ.1.2 hu hA hA' d c hsum G κ hpic hoff hsame
    (F := fun a => F a col) fun a => ⟨G' a col, E' a col, hG' a col, hE' a col, hev a col⟩,
    mul_zero]

end DefectTQFT.RT

namespace DefectTQFT.RTTheory

open RT

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} (Z : RTTheory k θ D)
  {ι : Type w} [Fintype ι] {A A' : Boundary C} (hA : A.IsCentred) (hA' : A'.IsCentred)
  (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ)
  (d : ι → Diagram A A')
  (hd : ∀ a c, ∀ q ∈ unitSquare, ((d a).plaque c q).1 = 1 / 2 ∧
    ∃ s : ℝ, 0 < s ∧ fderiv ℝ ((d a).plaque c) q (0, 1) = (0, 0, s))
  (c : ι → k) (hsum : ∑ a, c a • (d a).presentedVal hθ.1.2 hA hA' = 0)
  {S : DecoratedSurface C} {U : Set (ℝ × ℝ × ℝ)} {n : ℤ}

include hD hd hsum in
/-- **Substitution of drawings in closed cobordisms.** -/
theorem sum_mul_closedValue_drawings_eq_zero
    {V : ι → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty}
    {B : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface
      (DecoratedSurface.empty : DecoratedSurface C).surface}
    {χ : ℝ × ℝ × ℝ → B.carrier} {rest : BordismFigure C B.carrier}
    (hχ : IsSpaceChart B.orientation χ U) (hcU : column ⊆ U)
    (hr₁ : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab) (hr₂ : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column)
    (hV : ∀ a, ∃ ψ : (V a).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier,
      CGP.IsBordismEquiv (V a).toBordismB B ψ ∧ (V a).weight = n ∧ (V a).graph.figure.map ψ =
        rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (drawingColumn A A' (d a).figure)) :
    ∑ a, c a * closedValue Z.map Z.unit (V a) = 0 := by
  cases isEmpty_or_nonempty ι
  · exact Finset.sum_eq_zero fun a _ => isEmptyElim a
  obtain ⟨P, Q, B', χ', U', rest', hχ', hcU', hr₁', hr₂', hP, hPQ⟩ :=
    exists_parts_of_columnChart hχ hcU hr₁ hr₂ (fun _ _ hz => drawingColumn_mem_columnSlab hz)
      (fun a _ hw => drawingColumn_coupon_mem_column (d a) hw) hV
  choose T hT hval using fun a => Z.exists_closedValue_eq (P a) (hPQ a).1
  obtain ⟨z, hz, h0⟩ := exists_graphInvariants_sum_drawings_eq_zero hθ hD hA hA' d hd hsum
    hχ' hcU' hr₁' hr₂' hP (fun a => (hPQ a).1) T hT
  calc ∑ a, c a * closedValue Z.map Z.unit (V a)
      = ∑ a, (ReshetikhinTuraev.anomalyFactor k θ D n * closedValue Z.map Z.unit Q) *
          (c a * z a) := Finset.sum_congr rfl fun a _ => by
        obtain ⟨_, -, hw, -⟩ := hP a
        rw [Z.closedValue_of_isGluing (hPQ a).2, hval a (z a) (hz a), hw]
        ring
    _ = 0 := by rw [← Finset.mul_sum, h0, mul_zero]

include hD hd hsum in
/-- **Substitution of drawings in fillings.**  A relation between the values of the drawings is
one between the vectors of fillings that show them in one column. -/
theorem sum_smul_vector_drawings_eq_zero {W : ι → DecoratedCobordism DecoratedSurface.empty S}
    {B : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface}
    {χ : ℝ × ℝ × ℝ → B.carrier} {rest : BordismFigure C B.carrier}
    (hχ : IsSpaceChart B.orientation χ U) (hcU : column ⊆ U)
    (hr₁ : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab) (hr₂ : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column)
    (hW : ∀ a, ∃ ψ : (W a).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier,
      CGP.IsBordismEquiv (W a).toBordismB B ψ ∧ (W a).weight = n ∧ (W a).graph.figure.map ψ =
        rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (drawingColumn A A' (d a).figure)) :
    ∑ a, c a • fillingVector Z.map Z.unit (W a) = 0 := by
  refine Z.eq_zero_of_forall_value _ fun N => ?_
  choose V hV using fun a => DecoratedCobordism.exists_isGluing (W a) N
  obtain ⟨B', χ', rest', n', hχ', hr₁', hr₂', hV'⟩ := exists_columnChart_of_isGluing hχ hcU hr₁ hr₂
    (fun _ _ hz => drawingColumn_mem_columnSlab hz) hW hV
  rw [← Z.sum_mul_closedValue_drawings_eq_zero hA hA' hθ hD d hd c hsum hχ' hcU hr₁' hr₂' hV']
  simp only [map_sum, map_smul, smul_eq_mul, closedValue]
  exact Finset.sum_congr rfl fun a _ => by rw [Z.vector_of_isGluing (hV a)]

include hD in
/-- **Drawings with one value give one vector.** -/
theorem vector_eq_of_presentedVal_eq {d₀ d₁ : Diagram A A'}
    (hd₀ : ∀ c, ∀ q ∈ unitSquare, (d₀.plaque c q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ (d₀.plaque c) q (0, 1) = (0, 0, s))
    (hd₁ : ∀ c, ∀ q ∈ unitSquare, (d₁.plaque c q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ (d₁.plaque c) q (0, 1) = (0, 0, s))
    (he : d₀.presentedVal hθ.1.2 hA hA' = d₁.presentedVal hθ.1.2 hA hA')
    {W₀ W₁ : DecoratedCobordism DecoratedSurface.empty S}
    {B : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface S.surface}
    {χ : ℝ × ℝ × ℝ → B.carrier} {rest : BordismFigure C B.carrier}
    (hχ : IsSpaceChart B.orientation χ U) (hcU : column ⊆ U)
    (hr₁ : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab) (hr₂ : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column)
    (hW₀ : ∃ ψ : W₀.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier,
      CGP.IsBordismEquiv W₀.toBordismB B ψ ∧ W₀.weight = n ∧ W₀.graph.figure.map ψ =
        rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (drawingColumn A A' d₀.figure))
    (hW₁ : ∃ ψ : W₁.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier,
      CGP.IsBordismEquiv W₁.toBordismB B ψ ∧ W₁.weight = n ∧ W₁.graph.figure.map ψ =
        rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (drawingColumn A A' d₁.figure)) :
    fillingVector Z.map Z.unit W₀ = fillingVector Z.map Z.unit W₁ := by
  have := Z.sum_smul_vector_drawings_eq_zero hA hA' hθ hD ![d₀, d₁]
    (Fin.forall_fin_two.2 ⟨hd₀, hd₁⟩) ![1, -1] (by simp [Fin.sum_univ_two, he])
    (W := ![W₀, W₁]) hχ hcU hr₁ hr₂ (Fin.forall_fin_two.2 ⟨hW₀, hW₁⟩)
  simpa [Fin.sum_univ_two, add_neg_eq_zero] using this

end DefectTQFT.RTTheory

end
