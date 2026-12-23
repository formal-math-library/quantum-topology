/-
Substitution of drawings in the maps of cobordisms.
-/
import Canon.Lemmas.SkeinStructure.Interface.UniversalConstruction
import Canon.DefectTQFT.Proofs.FRS.DrawingSubstitution

/-!
# Substitution of drawings in the maps of cobordisms

The substitution of drawings, known for the vectors of fillings, holds for the linear maps of
cobordisms between arbitrary decorated surfaces: the vectors of fillings span the space of the
incoming end, and a filling glued before a family with one column again gives such a family.

## Main results

* `DefectTQFT.RT.exists_columnChart_of_isGluing_right`: gluing before column figures.
* `DefectTQFT.RTTheory.sum_smul_map_drawings_eq_zero`,
  `DefectTQFT.RTTheory.map_eq_of_presentedVal_eq`: maps of cobordisms.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Function Manifold
  DGGPR DGGPR.Spanning
open LatticeConjectures.Skein (IsSpaceChart)

noncomputable section

universe w v u

namespace DefectTQFT.RT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' T : DecoratedSurface C} {B : BordismB S.surface S'.surface}
  {χ : ℝ × ℝ × ℝ → B.carrier} {U : Set (ℝ × ℝ × ℝ)} {rest : BordismFigure C B.carrier} {n : ℤ}
  {ι : Type w} {W : ι → DecoratedCobordism S S'} {Fs : ι → Figure C}

/-- **Gluing before column figures.** If cobordisms show figures of the column in one chart and
agree elsewhere, then their gluings with one cobordism before them do so too. -/
theorem exists_columnChart_of_isGluing_right (hχ : IsSpaceChart B.orientation χ U)
    (hcU : column ⊆ U) (hr₁ : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab)
    (hr₂ : ∀ w ∈ rest.2, ∀ q, w.1 q ∉ χ '' column)
    (hFs : ∀ i, ∀ z ∈ (Fs i).1, z.1 ∈ columnSlab)
    (hW : ∀ i, ∃ ψ : (W i).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.carrier,
      CGP.IsBordismEquiv (W i).toBordismB B ψ ∧ (W i).weight = n ∧
        (W i).graph.figure.map ψ = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (Fs i))
    {M : DecoratedCobordism T S} {V : ι → DecoratedCobordism T S'}
    (hV : ∀ i, M.IsGluing (W i) (V i)) :
    ∃ (B' : BordismB T.surface S'.surface) (χ' : ℝ × ℝ × ℝ → B'.carrier)
      (rest' : BordismFigure C B'.carrier) (n' : ℤ),
      IsSpaceChart B'.orientation χ' U ∧
      (∀ z ∈ rest'.1, z.1 ∉ χ' '' columnSlab) ∧ (∀ w ∈ rest'.2, ∀ q, w.1 q ∉ χ' '' column) ∧
      ∀ i, ∃ ψ : (V i).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B'.carrier,
        CGP.IsBordismEquiv (V i).toBordismB B' ψ ∧ (V i).weight = n' ∧
          (V i).graph.figure.map ψ = rest' ⊔ Figure.image (𝓡∂ (2 + 1)) χ' (Fs i) := by
  obtain ⟨Xb, j₁, j₂, hg⟩ := BordismB.exists_isGluing M.toBordismB B
  obtain ⟨β, hβ, -⟩ := S.isLagrangian
  have hne : ∀ {p : ℝ × ℝ × ℝ}, p ∈ U → ∀ y, χ p ≠ B.inEnd y := fun {p} hp y e =>
    chart_notMem_boundary hχ hp (by rw [← B.range_boundaryMap]; exact ⟨Sum.inl y, e.symm⟩)
  have hface : ∀ {p : ℝ × ℝ × ℝ}, p ∈ U → χ p ∉ B.inCollar '' {q | q.1.1 0 = 0} := by
    rintro p hp ⟨⟨u, y⟩, hu, e⟩
    obtain rfl : u = halfLineMk 0 := (halfLine_coord_eq_zero_iff u).1 hu
    exact hne hp y e.symm
  have hjl := fun p (hp : p ∈ U) => hg.isLocalDiffeomorphAt_right _ (hface hp)
  choose ψ hψ hn hfig using hW
  choose k₁ k₂ hk hsupp hf₁ hf₂ β' hβ' hw using hV
  have hA := fun i => hg.congr_right (hψ i)
  choose θ hθ hθ₁ hθ₂ using fun i => (hk i).exists_isBordismEquiv (hA i)
  have hGmap := fun i => DecoratedCobordism.joined_graph_map (hk i) (V i).graph (hsupp i) (hf₁ i)
    (hf₂ i) (θ i) (hθ i) (hθ₁ i) (hθ₂ i)
  have hmap : ∀ i, (W i).graph.figure.map (j₂ ∘ ψ i) = BordismFigure.map j₂
      (rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (Fs i)) := fun i => by
    have hd : ∀ z ∈ (W i).graph.figure.1,
        MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₂ (ψ i z.1) := by
      intro z hz
      have hz' : _ ∈ ((W i).graph.map (ψ i) (hψ i)).figure.1 :=
        ((W i).graph.figure_map (ψ i) (hψ i)).ge.1 ⟨z, hz, rfl⟩
      exact (hg.isLocalDiffeomorphAt_right _
        (((W i).graph.map (ψ i) (hψ i)).fst_mem_of_mem_figure hz').2.1).mdifferentiableAt (by simp)
    rw [← hfig i, BordismFigure.map_map_of_mem (ψ i) j₂ _
      (fun z _ => (ψ i).mdifferentiable (by simp) _) hd]
  have hR : ∀ {p : ℝ × ℝ × ℝ}, p ∈ column → ∀ x, j₁ x ≠ j₂ (χ p) := fun {p} hp x e => by
    obtain ⟨y, -, hy⟩ := (hg.eq_iff _ _).1 e
    exact hne (hcU hp) y hy
  obtain ⟨rest', h₁, h₂, h₃⟩ := exists_rest_of_image hχ hcU hr₁ hr₂ hFs j₂ hg.continuous_right
    hg.injective_right hjl (M.graph.figure.map j₁)
    (by rintro _ ⟨z, -, rfl⟩ ⟨_, ⟨p, hp, rfl⟩, e⟩; exact hR hp _ e.symm)
    (by rintro _ ⟨w, -, rfl⟩ q ⟨_, ⟨p, hp, rfl⟩, e⟩; exact hR hp _ e.symm)
    ((S.finite_marks.image MarkedPoint.pt).image (j₁ ∘ M.toBordismB.outEnd))
    (disjoint_left.2 fun _ ⟨y, _, hy⟩ ⟨_, ⟨p, hp, hp'⟩, e⟩ =>
      hR hp (M.toBordismB.outEnd y) (hy.trans (e.symm.trans (congrArg j₂ hp'.symm))))
    (fun i => (V i).graph.map (θ i) (hθ i))
    (fun i => by
      rw [(hGmap i).1]
      rintro _ ⟨y, hy, rfl⟩
      exact .inl ⟨M.toBordismB.outEnd y, (M.graph.outEnd_mem_support_iff y).2 hy, rfl⟩)
    (fun i => by
      rw [← hmap i, union_comm, ← (hGmap i).2.1]
      ext z
      exact ⟨fun hz => ⟨hz.1, fun hr => hz.2
        (DecoratedCobordism.fst_mem_of_mem_range_seam (hA i) _ (hGmap i).1 hz.1 hr)⟩,
        fun hz => ⟨hz.1, fun hF => hz.2 (image_subset_range _ _ hF)⟩⟩)
    (fun i => by rw [← hmap i, union_comm]; exact (hGmap i).2.2)
  refine ⟨Xb, j₂ ∘ χ, rest',
    M.weight + n - β.maslovIndexB (M.toBordismB.pushLagrangian T.lagrangian) S.lagrangian
      (B.pullLagrangian S'.lagrangian),
    ⟨hχ.isOpen, fun p hp => (hjl p hp).contMDiffAt.comp_contMDiffWithinAt p (hχ.contMDiffOn p hp),
      hg.injective_right.comp_injOn hχ.injOn, fun p hp =>
        (hg.preservesAt_right _ (hface hp)).comp (hχ.preservesAt p hp)
          ((hjl p hp).mdifferentiableAt (by simp)) (hχ.mdifferentiableAt hp)⟩,
    h₁, h₂, fun i => ⟨θ i, hθ i, ?_, ((V i).graph.figure_map (θ i) (hθ i)).symm.trans (h₃ i)⟩⟩
  rw [hw i, hn i, (hβ' i).eq (k := 1) hβ, (hψ i).pullLagrangian_eq]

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
  {S S' : DecoratedSurface C} {U : Set (ℝ × ℝ × ℝ)} {n : ℤ}

include hD hd hsum in
/-- **Substitution of drawings in cobordisms.**  A relation between the values of the drawings is
one between the maps of cobordisms that show them in one column. -/
theorem sum_smul_map_drawings_eq_zero {W : ι → DecoratedCobordism S S'}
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
  rw [← Z.sum_smul_vector_drawings_eq_zero hA hA' hθ hD d hd c hsum hχ' hcU hr₁' hr₂' hV']
  simp only [ModuleCat.hom_sum, ModuleCat.hom_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Finset.sum_congr rfl fun a _ => by rw [Z.vector_of_isGluing (hV a)]; rfl

include hD in
/-- **Drawings with one value give one map.** -/
theorem map_eq_of_presentedVal_eq {d₀ d₁ : Diagram A A'}
    (hd₀ : ∀ c, ∀ q ∈ unitSquare, (d₀.plaque c q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ (d₀.plaque c) q (0, 1) = (0, 0, s))
    (hd₁ : ∀ c, ∀ q ∈ unitSquare, (d₁.plaque c q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ (d₁.plaque c) q (0, 1) = (0, 0, s))
    (he : d₀.presentedVal hθ.1.2 hA hA' = d₁.presentedVal hθ.1.2 hA hA')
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
    Z.map W₀ = Z.map W₁ := by
  have := Z.sum_smul_map_drawings_eq_zero hA hA' hθ hD ![d₀, d₁]
    (Fin.forall_fin_two.2 ⟨hd₀, hd₁⟩) ![1, -1] (by simp [Fin.sum_univ_two, he])
    (W := ![W₀, W₁]) hχ hcU hr₁ hr₂ (Fin.forall_fin_two.2 ⟨hW₀, hW₁⟩)
  simpa [Fin.sum_univ_two, add_neg_eq_zero] using this

end DefectTQFT.RTTheory

end
