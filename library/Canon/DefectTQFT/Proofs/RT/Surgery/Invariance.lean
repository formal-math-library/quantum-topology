/-
Uniqueness of the surgery invariant of a graph and its invariance under diffeomorphisms.
-/
import Canon.DefectTQFT.Proofs.RT.Surgery.LoopPresentation

/-!
# The surgery invariant is an invariant of pairs

For a graph with a strand this is the invariance of the renormalised invariant.  A value of any
graph is one of the graph with a loop coloured by the unit, and the values for two loops agree:
small loops inside each are compared with each other through graphs with two loops.

## Main results

* `DefectTQFT.RT.eq_of_isPairDiffeomorphism`: uniqueness and invariance for every graph.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR.Spanning
open LatticeConjectures.Skein (IsSpaceChart)

noncomputable section

universe v

namespace DefectTQFT.RT

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

omit [IsAlgClosed k] [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C] [MonoidalCategory C] [Category C] in
/-- Near the side of the column there are points off it. -/
private theorem exists_mem_notMem_column {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W) {y : ℝ}
    (hy : ((1 : ℝ), y, (0 : ℝ)) ∈ W) : ∃ q ∈ W, q ∉ column := by
  have hcont : Continuous fun x : ℝ => (x, y, (0 : ℝ)) := by fun_prop
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hW.preimage hcont) 1 hy
  have hmem : 1 + r / 2 ∈ Metric.ball (1 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  refine ⟨_, hball hmem, fun h => ?_⟩
  have h' : 1 + r / 2 ≤ 1 := h.1.1.2
  linarith

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsAlgClosed k] [Field k] [Preadditive C]
  [Linear k C] [BraidedCategory C] [ConnectedSpace M] [T2Space M] [CompactSpace M] in
/-- The identity is a diffeomorphism of the pair. -/
private theorem isPairDiffeomorphism_refl (T : InManifold C o) :
    Lyubashenko.IsPairDiffeomorphism (Diffeomorph.refl (𝓡 3) M ∞) T T :=
  ⟨fun p => o.preservesAt_id p, T.carries_id⟩

variable (d : SurgeryData k θ)

include d in
/-- Values of a graph with a strand are equal. -/
private theorem eq_of_mem_strands {T : InManifold C o} (hT : T.strands.Nonempty) {z z' : k}
    (hz : ReshetikhinTuraev.IsGraphInvariant k θ D T 0 z)
    (hz' : ReshetikhinTuraev.IsGraphInvariant k θ D T 0 z') : z = z' :=
  eq_of_isPairDiffeomorphism_of_mem_strands d hT (isPairDiffeomorphism_refl T) hz hz'

include d in
/-- **Two loops with disjoint columns give one value.** -/
private theorem eq_of_disjoint_loops (hθ : TensorCat.IsModular k θ) {T Ga Gb : InManifold C o}
    {χa χb : ℝ × ℝ × ℝ → M} {Ua Ub : Set (ℝ × ℝ × ℝ)} (hχa : IsSpaceChart o χa Ua)
    (hca : column ⊆ Ua) (hχb : IsSpaceChart o χb Ub) (hcb : column ⊆ Ub)
    (hTa : Disjoint T.support (χa '' column)) (hTb : Disjoint T.support (χb '' column))
    (hab : Disjoint (χa '' column) (χb '' column))
    (hGa : Ga.figure = T.figure ⊔ Figure.image (𝓡 3) χa (columnFigure (unitClosure C)))
    (hGb : Gb.figure = T.figure ⊔ Figure.image (𝓡 3) χb (columnFigure (unitClosure C)))
    {za zb : k} (hza : ReshetikhinTuraev.IsGraphInvariant k θ D Ga 0 za)
    (hzb : ReshetikhinTuraev.IsGraphInvariant k θ D Gb 0 zb) : za = zb := by
  obtain ⟨Ga', hGa', hsa, hna⟩ := exists_withLoop T hχa hca hTa
  obtain ⟨Gb', hGb', hsb, hnb⟩ := exists_withLoop T hχb hcb hTb
  obtain rfl : Ga = Ga' := InManifold.ext_figure (hGa.trans hGa'.symm)
  obtain rfl : Gb = Gb' := InManifold.ext_figure (hGb.trans hGb'.symm)
  have hdb : Disjoint Ga.support (χb '' column) := (hTb.union_left hab).mono_left hsa
  have hda : Disjoint Gb.support (χa '' column) := (hTa.union_left hab.symm).mono_left hsb
  obtain ⟨G, hG, -, hne⟩ := exists_withLoop Ga hχb hcb hdb
  have hG' : G.figure = Gb.figure ⊔ Figure.image (𝓡 3) χa (columnFigure (unitClosure C)) := by
    rw [hG, hGa, hGb, sup_right_comm]
  obtain ⟨w, hw, hw₂⟩ := exists_common_value hθ hza.2.1 Ga G hχb hcb hdb hG
  obtain ⟨w', hw', hw₂'⟩ := exists_common_value hθ hza.2.1 Gb G hχa hca hda hG'
  rw [eq_of_mem_strands d hna hza hw, eq_of_mem_strands d hne hw₂ hw₂',
    eq_of_mem_strands d hnb hw' hzb]

include d in
/-- **Any two loops give one value**: small loops beside them are compared. -/
private theorem eq_of_loops (hθ : TensorCat.IsModular k θ) {T G₁ G₂ : InManifold C o}
    {χ₁ χ₂ : ℝ × ℝ × ℝ → M} {U₁ U₂ : Set (ℝ × ℝ × ℝ)} (hχ₁ : IsSpaceChart o χ₁ U₁)
    (hc₁ : column ⊆ U₁) (hχ₂ : IsSpaceChart o χ₂ U₂) (hc₂ : column ⊆ U₂)
    (hT₁ : Disjoint T.support (χ₁ '' column)) (hT₂ : Disjoint T.support (χ₂ '' column))
    (hG₁ : G₁.figure = T.figure ⊔ Figure.image (𝓡 3) χ₁ (columnFigure (unitClosure C)))
    (hG₂ : G₂.figure = T.figure ⊔ Figure.image (𝓡 3) χ₂ (columnFigure (unitClosure C)))
    {z₁ z₂ : k} (hz₁ : ReshetikhinTuraev.IsGraphInvariant k θ D G₁ 0 z₁)
    (hz₂ : ReshetikhinTuraev.IsGraphInvariant k θ D G₂ 0 z₂) : z₁ = z₂ := by
  have hTo : IsOpen T.supportᶜ := T.isCompact_support.isClosed.isOpen_compl
  have hpre : ∀ {χ : ℝ × ℝ × ℝ → M} {U : Set (ℝ × ℝ × ℝ)} {O : Set M}, IsSpaceChart o χ U →
      IsOpen O → IsOpen (U ∩ χ ⁻¹' O) := fun hχ hO =>
    hχ.contMDiffOn.continuousOn.isOpen_inter_preimage hχ.isOpen hO
  have hside : ∀ y ∈ Icc (0 : ℝ) 1, ((1 : ℝ), y, (0 : ℝ)) ∈ column := fun y hy =>
    ⟨⟨⟨zero_le_one, le_rfl⟩, hy⟩, by norm_num, by norm_num⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- points beside the two columns with different images
  obtain ⟨q₁, hq₁, hq₁c⟩ := exists_mem_notMem_column (hpre hχ₁ hTo) (y := 0)
    ⟨hc₁ (hside 0 h01), hT₁.notMem_of_mem_right (mem_image_of_mem _ (hside 0 h01))⟩
  obtain ⟨y, hy, hne⟩ : ∃ y ∈ Icc (0 : ℝ) 1, χ₂ (1, y, 0) ≠ χ₁ q₁ := by
    by_contra! h
    exact zero_ne_one (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (hχ₂.injOn (hc₂ (hside 0 h01))
      (hc₂ (hside 1 h11)) ((h 0 h01).trans (h 1 h11).symm)))
  obtain ⟨q₂, hq₂, hq₂c⟩ := exists_mem_notMem_column
    (hpre hχ₂ (hTo.inter (isOpen_ne (x := χ₁ q₁)))) (y := y)
    ⟨hc₂ (hside y hy), hT₂.notMem_of_mem_right (mem_image_of_mem _ (hside y hy)), hne⟩
  obtain ⟨O₁, O₂, hO₁, hO₂, hm₁, hm₂, hO⟩ := t2_separation (Ne.symm hq₂.2.2)
  -- small loops there
  have hsmall : ∀ {χ : ℝ × ℝ × ℝ → M} {U : Set (ℝ × ℝ × ℝ)} {O : Set M}
      {q : ℝ × ℝ × ℝ}, IsSpaceChart o χ U → column ⊆ U → IsOpen O → q ∈ U → q ∉ column →
      χ q ∈ O → χ q ∉ T.support → ∃ (χ' : ℝ × ℝ × ℝ → M) (U' : Set (ℝ × ℝ × ℝ))
        (G : InManifold C o) (z : k), IsSpaceChart o χ' U' ∧ column ⊆ U' ∧
        Disjoint T.support (χ' '' column) ∧ Disjoint (χ '' column) (χ' '' column) ∧
        χ' '' column ⊆ O ∧
        G.figure = T.figure ⊔ Figure.image (𝓡 3) χ' (columnFigure (unitClosure C)) ∧
        ReshetikhinTuraev.IsGraphInvariant k θ D G 0 z := by
    intro χ U O q hχ hc hO' hqU hqc hqO hqT
    obtain ⟨χ', U', hχ', hc', himg⟩ := exists_subchart hχ
      (((hpre hχ (hTo.inter hO')).inter isCompact_column.isClosed.isOpen_compl))
      ⟨q, hqU, ⟨hqU, hqT, hqO⟩, hqc⟩
    have hT' : Disjoint T.support (χ' '' column) := disjoint_left.2 fun x hx hx' => by
      obtain ⟨p, hp, rfl⟩ := himg hx'
      exact hp.2.1.2.1 hx
    obtain ⟨G, hG, -, -⟩ := exists_withLoop T hχ' hc' hT'
    obtain ⟨z, hz⟩ := exists_isGraphInvariant hθ hz₁.2.1 G
    refine ⟨χ', U', G, z, hχ', hc', hT', disjoint_left.2 fun x hx hx' => ?_,
      himg.trans (image_subset_iff.2 fun p hp => hp.2.1.2.2), hG, hz⟩
    obtain ⟨p, hp, rfl⟩ := himg hx'
    obtain ⟨p', hp', e⟩ := hx
    exact hp.2.2 (hχ.injOn (hc hp') hp.1 e ▸ hp')
  obtain ⟨χ₃, U₃, G₃, z₃, hχ₃, hc₃, hT₃, h13, h3O, hG₃, hz₃⟩ :=
    hsmall hχ₁ hc₁ hO₁ hq₁.1 hq₁c hm₁ hq₁.2
  obtain ⟨χ₄, U₄, G₄, z₄, hχ₄, hc₄, hT₄, h24, h4O, hG₄, hz₄⟩ :=
    hsmall hχ₂ hc₂ hO₂ hq₂.1 hq₂c hm₂ hq₂.2.1
  calc z₁ = z₃ := eq_of_disjoint_loops d hθ hχ₁ hc₁ hχ₃ hc₃ hT₁ hT₃ h13 hG₁ hG₃ hz₁ hz₃
    _ = z₄ := eq_of_disjoint_loops d hθ hχ₃ hc₃ hχ₄ hc₄ hT₃ hT₄ (hO.mono h3O h4O) hG₃ hG₄
        hz₃ hz₄
    _ = z₂ := eq_of_disjoint_loops d hθ hχ₄ hc₄ hχ₂ hc₂ hT₄ hT₂ h24.symm hG₄ hG₂ hz₄ hz₂

variable {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M'] [T2Space M'] [CompactSpace M'] [ConnectedSpace M']
  {o' : Manifold.Orientation (𝓡 3) M'}

/-- **The surgery invariant is an invariant of pairs**: values of two graphs that correspond
under a diffeomorphism of pairs are equal; in particular a graph has one value. -/
theorem eq_of_isPairDiffeomorphism (hθ : TensorCat.IsModular k θ) {T : InManifold C o}
    {T' : InManifold C o'} {f : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M'}
    (hf : Lyubashenko.IsPairDiffeomorphism f T T') {z z' : k}
    (hz : ReshetikhinTuraev.IsGraphInvariant k θ D T 0 z)
    (hz' : ReshetikhinTuraev.IsGraphInvariant k θ D T' 0 z') : z = z' := by
  obtain ⟨d⟩ := nonempty_surgeryData k hθ
  obtain ⟨χ, U, G, hχ, hc, hT, hG, hGz⟩ := exists_loop_value hθ T hz
  obtain ⟨χ', U', G', hχ', hc', hT', hG', hGz'⟩ := exists_loop_value hθ T' hz'
  have hfo : o.Preserves o' f := hf.1
  obtain ⟨hs, hcp⟩ := InManifold.carries_iff.1 hf.2
  let H := G.mapDiffeomorph f hfo
  have hH : H.figure = T'.figure ⊔ Figure.image (𝓡 3) (f ∘ χ) (columnFigure (unitClosure C)) := by
    rw [Figure.image_diffeomorph_comp]
    refine Prod.ext ?_ ?_
    · show _ '' G.figure.1 = _
      rw [hG, Prod.fst_sup]
      exact (image_union _ _ _).trans (congrArg (· ∪ _) hs.symm)
    · show _ '' G.figure.2 = _
      rw [hG, Prod.snd_sup]
      exact (image_union _ _ _).trans (congrArg (· ∪ _) hcp.symm)
  have hfχ : IsSpaceChart o' (f ∘ χ) U :=
    ⟨hχ.isOpen, f.contMDiff.comp_contMDiffOn hχ.contMDiffOn, f.injective.comp_injOn hχ.injOn,
      fun p hp => (hfo _).comp (hχ.preservesAt p hp) (f.mdifferentiable (by simp) _)
        (hχ.mdifferentiableAt hp)⟩
  have hsupp : T'.support = f '' T.support := (hf.2.image_support).symm
  have hd : Disjoint T'.support ((f ∘ χ) '' column) := by
    rw [hsupp, image_comp]
    exact (disjoint_image_iff f.injective).2 hT
  obtain ⟨G₀, hG₀, -, hne⟩ := exists_withLoop T hχ hc hT
  obtain rfl : G = G₀ := InManifold.ext_figure (hG.trans hG₀.symm)
  obtain ⟨w, hw⟩ := exists_isGraphInvariant hθ hz.2.1 H
  calc z = w := eq_of_isPairDiffeomorphism_of_mem_strands d hne
        ⟨hf.1, InManifold.carries_mapDiffeomorph G f hfo⟩ hGz hw
    _ = z' := eq_of_loops d hθ hfχ hc hχ' hc' hd hT' hH hG' hw hGz'

end DefectTQFT.RT

end
