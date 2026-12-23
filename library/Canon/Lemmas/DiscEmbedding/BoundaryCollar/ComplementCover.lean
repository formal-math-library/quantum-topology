/-
The interior off the boundary collars, seen in a simply connected covering.
-/
import Canon.Lemmas.DiscEmbedding.BoundaryCollar.Complement
import Canon.Lemmas.Manifold.InteriorPush
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# The interior in a simply connected covering

Pushes of a manifold into its interior and along the boundary collars lift to a covering.  So over
a manifold with a simply connected covering the preimages of the interior, and of the interior less
the half collars of immersed discs, are simply connected.

## Main results

* `DiscEmbedding.isSimplyConnected_preimage_interior`: the preimage of the interior.
* `DiscEmbedding.IsCollared.isSimplyConnected_preimage_interior_diff_collarUnion`: off the half
  collars.
-/

open Set Function
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace DiscEmbedding

variable {E N : Type*} [TopologicalSpace E] [TopologicalSpace N] {p : E → N}

/-- A deformation of a subset into a smaller one lifts to the preimages. -/
theorem nonempty_homotopyEquiv_preimage (hp : IsCoveringMap p) {U V : Set N} (hVU : V ⊆ U)
    (G : C(I × ↥U, ↥U)) (h0 : ∀ y, G (0, y) = y) (h1 : ∀ y, (G (1, y) : N) ∈ V)
    (hV : ∀ (t : I) (y : ↥U), (y : N) ∈ V → (G (t, y) : N) ∈ V) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(p ⁻¹' V) ↥(p ⁻¹' U)) := by
  have hpc := hp.continuous
  let H : C(I × ↥(p ⁻¹' U), N) :=
    ⟨fun z => G (z.1, ⟨p z.2, z.2.2⟩), continuous_subtype_val.comp (G.continuous.comp
      (continuous_fst.prodMk
        ((hpc.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)))⟩
  let val : C(↥(p ⁻¹' U), E) := ⟨Subtype.val, continuous_subtype_val⟩
  have hH0 : ∀ e, H (0, e) = p (val e) := fun e => congrArg Subtype.val (h0 ⟨p e, e.2⟩)
  set L := hp.liftHomotopy H val hH0
  have hL : ∀ z, p (L z) = H z := fun z => congrFun (hp.liftHomotopy_lifts H val hH0) z
  have hL0 : ∀ e, L (0, e) = (e : E) := hp.liftHomotopy_zero H val hH0
  have hLU : ∀ z, L z ∈ p ⁻¹' U := fun z => by
    show p (L z) ∈ U
    rw [hL]
    exact (G _).2
  have hLV : ∀ e, L (1, e) ∈ p ⁻¹' V := fun e => by
    show p (L (1, e)) ∈ V
    rw [hL]
    exact h1 _
  have hVV : ∀ (t : I) (e : ↥(p ⁻¹' U)), (e : E) ∈ p ⁻¹' V → L (t, e) ∈ p ⁻¹' V := fun t e he => by
    show p (L (t, e)) ∈ V
    rw [hL]
    exact hV t _ he
  refine ⟨⟨⟨Set.inclusion (preimage_mono hVU), continuous_inclusion _⟩,
    ⟨fun e => ⟨L (1, e), hLV e⟩, by fun_prop⟩, ?_, ?_⟩⟩
  · refine ContinuousMap.Homotopic.symm ⟨{
      toFun := fun z => ⟨L (z.1, Set.inclusion (preimage_mono hVU) z.2), hVV _ _ z.2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun e => Subtype.ext (hL0 _)
      map_one_left := fun e => rfl }⟩
  · refine ContinuousMap.Homotopic.symm ⟨{
      toFun := fun z => ⟨L z, hLU z⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun e => Subtype.ext (hL0 _)
      map_one_left := fun e => rfl }⟩

/-- If compact sets can be pushed into `U` by deformations of the space which keep `U` and fix a
given point of it, the preimage of `U` in a simply connected covering is simply connected. -/
theorem isSimplyConnected_preimage_of_push [SimplyConnectedSpace E] (hp : IsCoveringMap p)
    {U : Set N} (hne : (p ⁻¹' U).Nonempty)
    (hpush : ∀ x ∈ U, ∀ K : Set N, IsCompact K → ∃ h : C(I × N, N), (∀ y, h (0, y) = y) ∧
      (∀ t, h (t, x) = x) ∧ (∀ t, ∀ y ∈ U, h (t, y) ∈ U) ∧ ∀ y ∈ K, h (1, y) ∈ U) :
    IsSimplyConnected (p ⁻¹' U) := by
  have hpc := hp.continuous
  -- the lifted pushes
  have key : ∀ e₀ ∈ p ⁻¹' U, ∀ K : Set E, IsCompact K → ∃ L : C(I × E, E), (∀ e, L (0, e) = e) ∧
      (∀ t, L (t, e₀) = e₀) ∧ (∀ t, ∀ e ∈ p ⁻¹' U, L (t, e) ∈ p ⁻¹' U) ∧
      ∀ e ∈ K, L (1, e) ∈ p ⁻¹' U := by
    intro e₀ he₀ K hK
    obtain ⟨h, h0, hx, hU, h1⟩ := hpush (p e₀) he₀ _ (hK.image hpc)
    let H : C(I × E, N) := ⟨fun z => h (z.1, p z.2), h.continuous.comp
      (continuous_fst.prodMk (hpc.comp continuous_snd))⟩
    have hH0 : ∀ e, H (0, e) = p ((ContinuousMap.id E) e) := fun e => h0 (p e)
    set L := hp.liftHomotopy H (ContinuousMap.id E) hH0
    have hL : ∀ z, p (L z) = h (z.1, p z.2) := fun z =>
      congrFun (hp.liftHomotopy_lifts H (ContinuousMap.id E) hH0) z
    have hL0 : ∀ e, L (0, e) = e := hp.liftHomotopy_zero H (ContinuousMap.id E) hH0
    refine ⟨L, hL0, fun t => ?_, fun t e he => ?_, fun e he => ?_⟩
    · rw [hp.const_of_comp (g := fun t : I => L (t, e₀)) (by fun_prop)
        (fun t t' => by rw [hL, hL, hx, hx]) t 0, hL0]
    · show p (L (t, e)) ∈ U
      rw [hL]
      exact hU t _ he
    · show p (L (1, e)) ∈ U
      rw [hL]
      exact h1 _ (mem_image_of_mem p he)
  show SimplyConnectedSpace ↥(p ⁻¹' U)
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨⟨hne.to_subtype, fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩, fun ⟨x, hx⟩ γ => ?_⟩
  · obtain ⟨q⟩ := PathConnectedSpace.joined x y
    obtain ⟨L, h0, hfix, hkeep, hK⟩ := key x hx _ (isCompact_range q.continuous)
    let q₁ : Path (⟨x, hx⟩ : ↥(p ⁻¹' U)) ⟨L (1, y), hkeep 1 y hy⟩ :=
      { toFun := fun t => ⟨L (1, q t), hK _ (mem_range_self t)⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (by simp [hfix])
        target' := Subtype.ext (by simp) }
    let q₂ : Path (⟨y, hy⟩ : ↥(p ⁻¹' U)) ⟨L (1, y), hkeep 1 y hy⟩ :=
      { toFun := fun t => ⟨L (t, y), hkeep t y hy⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (by simp [h0])
        target' := Subtype.ext (by simp) }
    exact ⟨q₁.trans q₂.symm⟩
  · obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic (γ.map continuous_subtype_val)
      (Path.refl x)
    obtain ⟨L, h0, hfix, hkeep, hK⟩ := key x hx _ (isCompact_range F.continuous)
    let γ₁ : Path (⟨x, hx⟩ : ↥(p ⁻¹' U)) ⟨x, hx⟩ :=
      { toFun := fun s => ⟨L (1, γ s), hkeep 1 _ (γ s).2⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (by simp [hfix])
        target' := Subtype.ext (by simp [hfix]) }
    refine Path.Homotopic.trans (p₁ := γ₁) ⟨{
      toFun := fun z => ⟨L (z.1, γ z.2), hkeep _ _ (γ z.2).2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun s => Subtype.ext (h0 _)
      map_one_left := fun s => rfl
      prop' := fun t s hs => Subtype.ext (by
        rcases hs with rfl | rfl <;> simp [hfix]) }⟩ ⟨{
      toFun := fun z => ⟨L (1, F z), hK _ (mem_range_self z)⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun s => Subtype.ext (congrArg (fun e => L (1, e)) (F.apply_zero s) :)
      map_one_left := fun s => Subtype.ext (by simp [hfix])
      prop' := fun t s hs => Subtype.ext (by
        rcases hs with rfl | rfl <;> simp [hfix]) }⟩

/-- **The preimage of the interior in a simply connected covering is simply connected.** -/
theorem isSimplyConnected_preimage_interior {EM : Type*} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] {HM : Type*} [TopologicalSpace HM]
    {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace HM M] [IsManifold J 1 M] [SimplyConnectedSpace E] {p : E → M}
    (hp : IsCoveringMap p) (hsurj : Surjective p) : IsSimplyConnected (p ⁻¹' J.interior M) := by
  obtain ⟨e⟩ : Nonempty E := inferInstance
  obtain ⟨h, -, -, -, -, -, hK⟩ := Manifold.exists_interiorPush_fixing
    isClosed_empty (empty_subset (J.interior M)) (isCompact_singleton (x := p e))
  obtain ⟨e', he'⟩ := hsurj (h (1, p e))
  refine isSimplyConnected_preimage_of_push hp ⟨e', show p e' ∈ J.interior M from
    he' ▸ hK _ rfl⟩ fun x hx K hK => ?_
  obtain ⟨h, hc, h0, hfix, hint, h1⟩ := Manifold.exists_interiorPush hx hK
  exact ⟨⟨h, hc⟩, h0, hfix, hint, h1⟩

variable {G : Type*} [Group G] [MulAction G E] {ι : Type*} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [Finite ι]
  {f : ι → EuclideanSpace ℝ (Fin 2) → M}
  {F : ι → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → M} {δ : ℝ} {p : E → M}

/-- **Off the collars too**: in a simply connected covering the preimage of the interior less the
half collars is simply connected. -/
theorem IsCollared.isSimplyConnected_preimage_interior_diff_collarUnion [SimplyConnectedSpace E]
    (hF : ∀ i, Manifold.IsNormalThickening (f i) (F i)) (h : IsCollared F δ)
    (hp : IsQuotientCoveringMap p G) :
    IsSimplyConnected (p ⁻¹' ((𝓡∂ 4).interior M \ collarUnion F δ)) := by
  obtain ⟨P, h0, h1, ht⟩ := h.exists_push hF
  obtain ⟨e⟩ := nonempty_homotopyEquiv_preimage hp.isCoveringMap
    (V := (𝓡∂ 4).interior M \ collarUnion F δ) sdiff_subset P h0
    (fun y => ⟨(P (1, y)).2, h1 y⟩) fun t y hy => ⟨(P (t, y)).2, ht t y hy.2⟩
  have := (isSimplyConnected_preimage_interior (J := 𝓡∂ 4) hp.isCoveringMap
    hp.surjective).simplyConnectedSpace
  exact e.simplyConnectedSpace

end DiscEmbedding

end
