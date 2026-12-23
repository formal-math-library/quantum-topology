/-
Replacing drawings in a column of a bordism, for colours in any universe.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.MapSubstitution
import Canon.DefectTQFT.Proofs.RT.Surgery.CubeModel

/-!
# Local replacement in a Reshetikhin–Turaev theory

A theory of a modular category reads a relation between the values of drawings in one column as
a relation between the maps of the decorated cobordisms that show these drawings there and are
one cobordism elsewhere.  The category may live in any universe: the argument only compares
surgery presentations and never chooses an invariant.  A graph carried onto another one by an
equivalence of the bordism has the same map.

## Main results

* `FieldTheoryResults.Orbifold.Local.sum_smul_map_eq_zero`: relations between values give relations
  between maps.
* `FieldTheoryResults.Orbifold.Local.map_eq_of_column`, `smul_map_eq_smul_map`: the two-term cases.
* `FieldTheoryResults.Orbifold.Local.map_eq_of_figure_map`: carried graphs have one map.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory Set RibbonGraphB DGGPR DGGPR.Spanning TopologicalSpace
open DefectTQFT DefectTQFT.RT
open LatticeConjectures.Skein (IsSpaceChart)

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold.Local

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]

/-- One closed manifold for a connected family of column figures, for colours in any universe. -/
theorem exists_cubeModel {θ : 𝟭 C ≅ 𝟭 C} {D : k} {ι : Type w} [Nonempty ι] {Fs : ι → Figure C}
    {P : ι → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty}
    {B : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface
      (DecoratedSurface.empty : DecoratedSurface C).surface}
    {χ : ℝ × ℝ × ℝ → B.carrier} {U : Set (ℝ × ℝ × ℝ)} {rest : BordismFigure C B.carrier} {n : ℤ}
    (hχ : IsSpaceChart B.orientation χ U) (hcU : column ⊆ U)
    (hr₁ : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab) (hr₂ : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column)
    (hP : ∀ a, ∃ ψ : (P a).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier,
      CGP.IsBordismEquiv (P a).toBordismB B ψ ∧ (P a).weight = n ∧
        (P a).graph.figure.map ψ = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (Fs a))
    (hc : ∀ a, ConnectedSpace (P a).toBordismB.carrier)
    (Tc : ∀ a, InManifold C (P a).toBordismB.orientation) (hTc : ∀ a, (P a).HasClosedGraph (Tc a)) :
    ∃ (M : BordismB.ClosedOrientedManifold 3) (_ : ConnectedSpace M.carrier)
      (T : ι → InManifold C M.orientation) (χ : ℝ × ℝ × ℝ → M.carrier) (U : Set (ℝ × ℝ × ℝ))
      (rest : Set (Σ x : M.carrier, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ×
        Set ((unitSquare → M.carrier) × Arrow C)),
      IsOpen U ∧ column ⊆ U ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ χ U ∧ InjOn χ U ∧
      (∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        M.orientation χ p) ∧
      (∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab) ∧ (∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column) ∧
      (∀ a, (T a).figure = rest ⊔ RibbonGraphB.Figure.image (𝓡 3) χ (Fs a)) ∧
      ∀ a, (P a).weight = n ∧ ∀ z : k, ReshetikhinTuraev.IsGraphInvariant k θ D (T a) 0 z →
        ReshetikhinTuraev.IsGraphInvariant k θ D (Tc a) 0 z := by
  obtain ⟨a₀⟩ := ‹Nonempty ι›
  choose ψ hψ hn hfig using hP
  have : IsEmpty (DecoratedSurface.empty (C := C)).surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty
  have hB : ConnectedSpace B.carrier :=
    have := hc a₀
    (ψ a₀).surjective.connectedSpace (ψ a₀).continuous
  have huniv : IsClosed ((⊤ : Opens B.carrier) : Set B.carrier) := isClosed_univ
  obtain ⟨M, hM, f, hf⟩ := B.exists_partModel ⊤ huniv
    (show IsConnected (univ : Set B.carrier) from isConnected_univ)
  let d : B.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ (⊤ : Opens B.carrier) :=
    { toFun := fun x => ⟨x, trivial⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := Manifold.contMDiff_opens_iff.2 contMDiff_id
      contMDiff_invFun := contMDiff_subtype_val }
  have hd : B.orientation.Preserves (B.orientation.restrictOpens ⊤) d :=
    (B.orientation.restrictOpens_preserves ⊤).diffeomorph_symm (f := d.symm)
  let g : B.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier := d.trans f
  have hg : B.orientation.Preserves M.orientation g := hd.diffeomorph_trans hf
  have hψo : ∀ a, (P a).toBordismB.orientation.Preserves B.orientation (ψ a) := fun a => (hψ a).1
  let S : ∀ a, InManifold C B.orientation := fun a => (Tc a).mapDiffeomorph (ψ a) (hψo a)
  have hS : ∀ a, (S a).figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (Fs a) :=
    fun a => (congrArg (BordismFigure.map (ψ a)) (hTc a)).trans (hfig a)
  refine ⟨M, hM, fun a => (S a).mapDiffeomorph g hg, g ∘ χ, U,
    ((fun z => ⟨g z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡 3) g z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡 3) g z.1 z.2.2.1, z.2.2.2⟩) '' rest.1,
      (fun w => (g ∘ w.1, w.2)) '' rest.2),
    hχ.isOpen, hcU, fun p hp => ?_, fun p hp q hq e => hχ.injOn hp hq (g.injective e),
    fun p hp => ?_, ?_, ?_, fun a => ?_, fun a => ⟨hn a, fun z => ?_⟩⟩
  · exact (g.contMDiff.contMDiffAt).comp_contMDiffWithinAt p (hχ.contMDiffOn p hp)
  · exact (hg (χ p)).comp (hχ.preservesAt p hp) (g.mdifferentiable (by simp) _)
      ((hχ.contMDiffOn.contMDiffAt (hχ.isOpen.mem_nhds hp)).mdifferentiableAt (by simp))
  · rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, e⟩
    exact hr₁ z hz ⟨p, hp, g.injective e⟩
  · rintro _ ⟨w, hw, rfl⟩ q ⟨p, hp, e⟩
    exact hr₂ w hw q ⟨p, hp, g.injective e⟩
  · rw [Figure.image_diffeomorph_comp]
    refine Prod.ext ?_ ?_
    · show _ '' (S a).figure.1 = _
      rw [hS a]
      exact image_union _ _ _
    · show _ '' (S a).figure.2 = _
      rw [hS a]
      exact image_union _ _ _
  · rw [isGraphInvariant_mapDiffeomorph_iff]
    exact (isGraphInvariant_mapDiffeomorph_iff _ _ (hψo a) z).1

variable [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

variable {ι : Type w} [Fintype ι] {A A' : Boundary C} {c : ι → k}

/-- **Substitution of drawings in connected closed cobordisms.** -/
theorem exists_graphInvariants_of_drawings (hθ : TensorCat.IsModular k θ) {D : k}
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

variable {D : k} (Z : RTTheory k θ D) (hA : A.IsCentred) (hA' : A'.IsCentred)
  (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ)
  (d : ι → Diagram A A')
  (hd : ∀ a c, ∀ q ∈ unitSquare, ((d a).plaque c q).1 = 1 / 2 ∧
    ∃ s : ℝ, 0 < s ∧ fderiv ℝ ((d a).plaque c) q (0, 1) = (0, 0, s))
  (hsum : ∑ a, c a • (d a).presentedVal hθ.1.2 hA hA' = 0)
  {S : DecoratedSurface C} {U : Set (ℝ × ℝ × ℝ)} {n : ℤ}

include hD hd hsum in
/-- **Substitution of drawings in closed cobordisms.** -/
theorem sum_mul_closedValue_eq_zero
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
  obtain ⟨z, hz, h0⟩ := exists_graphInvariants_of_drawings hθ hD hA hA' d hd hsum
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
theorem sum_smul_vector_eq_zero {W : ι → DecoratedCobordism DecoratedSurface.empty S}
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
  rw [← sum_mul_closedValue_eq_zero Z hA hA' hθ hD d hd hsum hχ' hcU hr₁' hr₂' hV']
  simp only [map_sum, map_smul, smul_eq_mul, closedValue]
  exact Finset.sum_congr rfl fun a _ => by rw [Z.vector_of_isGluing (hV a)]

variable {S' : DecoratedSurface C}

include hD hd hsum in
/-- **Substitution of drawings in cobordisms.**  A relation between the values of the drawings is
one between the maps of cobordisms that show them in one column. -/
theorem sum_smul_map_eq_zero {W : ι → DecoratedCobordism S S'}
    {B : BordismB S.surface S'.surface} {χ : ℝ × ℝ × ℝ → B.carrier}
    {rest : BordismFigure C B.carrier}
    (hχ : IsSpaceChart B.orientation χ U) (hcU : column ⊆ U)
    (hr₁ : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab) (hr₂ : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column)
    (hW : ∀ a, ∃ ψ : (W a).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier,
      CGP.IsBordismEquiv (W a).toBordismB B ψ ∧ (W a).weight = n ∧ (W a).graph.figure.map ψ =
        rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (drawingColumn A A' (d a).figure)) :
    ∑ a, c a • Z.map (W a) = 0 := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext_on_range ((SkeinStructure.GraphBasis.IsUniversalConstruction.span_fillings Z.isGraphTQFT.2.1) S) fun M => ?_
  change _ = (0 : Z.obj S')
  choose V hV using fun a => DecoratedCobordism.exists_isGluing M (W a)
  obtain ⟨B', χ', rest', n', hχ', hr₁', hr₂', hV'⟩ := exists_columnChart_of_isGluing_right hχ hcU
    hr₁ hr₂ (fun _ _ hz => drawingColumn_mem_columnSlab hz) hW hV
  rw [← sum_smul_vector_eq_zero Z hA hA' hθ hD d hd hsum hχ' hcU hr₁' hr₂' hV']
  simp only [ModuleCat.hom_sum, ModuleCat.hom_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Finset.sum_congr rfl fun a _ => by rw [Z.vector_of_isGluing (hV a)]; rfl

omit [Fintype ι] in
include hD in
/-- If a multiple of the value of one drawing is a multiple of that of another, the maps of
cobordisms that show the two drawings in one column have the same relation. -/
theorem smul_map_eq_smul_map {c₀ c₁ : k} {d₀ d₁ : Diagram A A'}
    (hd₀ : ∀ c, ∀ q ∈ unitSquare, (d₀.plaque c q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ (d₀.plaque c) q (0, 1) = (0, 0, s))
    (hd₁ : ∀ c, ∀ q ∈ unitSquare, (d₁.plaque c q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ (d₁.plaque c) q (0, 1) = (0, 0, s))
    (he : c₀ • d₀.presentedVal hθ.1.2 hA hA' = c₁ • d₁.presentedVal hθ.1.2 hA hA')
    {W₀ W₁ : DecoratedCobordism S S'}
    {B : BordismB S.surface S'.surface} {χ : ℝ × ℝ × ℝ → B.carrier}
    {rest : BordismFigure C B.carrier}
    (hχ : IsSpaceChart B.orientation χ U) (hcU : column ⊆ U)
    (hr₁ : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab) (hr₂ : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column)
    (hW₀ : ∃ ψ : W₀.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier,
      CGP.IsBordismEquiv W₀.toBordismB B ψ ∧ W₀.weight = n ∧ W₀.graph.figure.map ψ =
        rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (drawingColumn A A' d₀.figure))
    (hW₁ : ∃ ψ : W₁.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier,
      CGP.IsBordismEquiv W₁.toBordismB B ψ ∧ W₁.weight = n ∧ W₁.graph.figure.map ψ =
        rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (drawingColumn A A' d₁.figure)) :
    c₀ • Z.map W₀ = c₁ • Z.map W₁ := by
  have := sum_smul_map_eq_zero Z hA hA' hθ hD ![d₀, d₁]
    (Fin.forall_fin_two.2 ⟨hd₀, hd₁⟩) (c := ![c₀, -c₁]) (by simp [Fin.sum_univ_two, he])
    (W := ![W₀, W₁]) hχ hcU hr₁ hr₂ (Fin.forall_fin_two.2 ⟨hW₀, hW₁⟩)
  simpa [Fin.sum_univ_two, add_neg_eq_zero] using this

omit [Fintype ι] in
include hD in
/-- Graphs in one bordism that agree outside a column and show drawings with one value there
have one map. -/
theorem map_eq_of_column {d₀ d₁ : Diagram A A'}
    (hd₀ : ∀ c, ∀ q ∈ unitSquare, (d₀.plaque c q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ (d₀.plaque c) q (0, 1) = (0, 0, s))
    (hd₁ : ∀ c, ∀ q ∈ unitSquare, (d₁.plaque c q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ (d₁.plaque c) q (0, 1) = (0, 0, s))
    (he : d₀.presentedVal hθ.1.2 hA hA' = d₁.presentedVal hθ.1.2 hA hA')
    {B : BordismB S.surface S'.surface} {G₀ G₁ : CobordismGraph B}
    {χ : ℝ × ℝ × ℝ → B.carrier} {rest : BordismFigure C B.carrier}
    (hχ : IsSpaceChart B.orientation χ U) (hcU : column ⊆ U)
    (hr₁ : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab) (hr₂ : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column)
    (h₀ : G₀.figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (drawingColumn A A' d₀.figure))
    (h₁ : G₁.figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (drawingColumn A A' d₁.figure)) :
    Z.map ⟨B, G₀, n⟩ = Z.map ⟨B, G₁, n⟩ := by
  simpa using smul_map_eq_smul_map Z hA hA' hθ hD (c₀ := 1) (c₁ := 1) hd₀ hd₁ (by rw [he])
    (W₀ := ⟨B, G₀, n⟩) (W₁ := ⟨B, G₁, n⟩) hχ hcU hr₁ hr₂
    ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl B, rfl,
      (BordismFigure.map_id_eq G₀.figure).trans h₀⟩
    ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl B, rfl,
      (BordismFigure.map_id_eq G₁.figure).trans h₁⟩

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype ι] in
/-- A graph carried onto another one by an equivalence of bordisms, in particular by the end of
an isotopy that keeps the collars, has the same map. -/
theorem map_eq_of_figure_map {B B' : BordismB S.surface S'.surface} (G : CobordismGraph B)
    (G' : CobordismGraph B') (ψ : B.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B'.carrier)
    (hψ : CGP.IsBordismEquiv B B' ψ) (h : G.figure.map ψ = G'.figure) (n : ℤ) :
    Z.map ⟨B, G, n⟩ = Z.map ⟨B', G', n⟩ :=
  Z.isGraphTQFT.1.map_congr _ _ ⟨ψ, hψ, h, rfl⟩

end FieldTheoryResults.Orbifold.Local

end
