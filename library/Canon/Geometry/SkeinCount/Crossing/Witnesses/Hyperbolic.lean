/-
A hyperbolic crossing of the torus brane.
-/
import Canon.Geometry.SkeinCount.Crossing.Witnesses.Degeneration
import Canon.Lemmas.SkeinCount.Hyperbolic.Family

/-!
# A hyperbolic crossing

In the family of the pairs of discs, and of the single discs which begin or end at the time zero,
the pair at the time zero is a hyperbolic crossing.

## Main results

* `AdditionalLemmas.Hyperbolic.isHyperbolicCrossing_of_radius`: the single discs may leave the node at
  any speed.
* `AdditionalLemmas.Hyperbolic.isHyperbolicCrossing`: the same for the radius `e^{-1/x}`.
-/

open Set SkeinsOnBranes SkeinsOnBranes.Hyperbolic SkeinsOnBranes.Torus
open scoped Manifold ContDiff

namespace AdditionalLemmas.Hyperbolic

/-- Where a path passes zero with a speed, the pair of discs which meets at the time zero is a
hyperbolic crossing, with single discs of any radius `r` that grows from zero.  They are there after
the time zero or before it, with the weight `1` or `-1`. -/
theorem isHyperbolicCrossing_of_radius {r : ℝ → ℝ} (hr : IsRadiusChange r)
    {u : Ici (0 : ℝ) → NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)} (h0 : u ⟨0, self_mem_Ici⟩ = nodal)
    (hu : ∀ g : Ici (0 : ℝ), (0 : ℝ) < g → ∀ h : 0 < r g, u g = smoothing h) (e : ℤˣ) (s : ℝ)
    {γ : ℝ → ℝ} {T : Set ℝ} {t₀ : ℝ} (hγ : IsTimeChange γ T t₀) :
    IsHyperbolicCrossing brane.toBraneFamily (fun _ : ℝ => s) (Sum.elim branches u)
    (Wall.moduli ((e : ℤ) : ℝ))
      (Wall.weight e) γ t₀ (Sum.inl 0) := by
  refine ⟨rfl, injective_mfderiv_branches 0,
    (isTransverse_disc isDisc_first s).union (isTransverse_disc (isDisc_second 0) s),
    Sum.inl pole, Sum.inr pole, Sum.inl_ne_inr, mem_boundary_of_mem_node (Sym2.mem_mk_left _ _),
    mem_boundary_of_mem_node (Sym2.mem_mk_right _ _),
    fun _ _ => branches_eq_iff.trans (or_congr_right (and_iff_right rfl)),
    fun m _ => linearIndependent_node (mfderiv_map_field s m),
    Wall.isStandardDegeneration_of_radius e hr hγ (Wall.isMovingChart hγ.1 (isAdaptedChart s))
      ?_ (fun _ hp => (branches_node hp).symm ▸ origin_mem.1)
      (fun t => isModelPiece_branches t) fun g hg => ?_⟩
  · have h : Sum.elim branches u (Wall.half 0) = curve (Wall.half 0) := by
      simp only [Wall.half, max_self, Sum.elim_inr, h0]
      exact (if_pos rfl).symm
    exact h ▸ isomorphicWithNodes_half
  · have hrg : 0 < r g := hr.2.2.symm.trans_lt (hr.2.1 self_mem_Ici hg.le hg)
    have h : Sum.elim branches u (Wall.half g) = smoothing hrg := by
      simp only [Wall.half, max_eq_left hg.le, Sum.elim_inr]
      exact hu ⟨g, hg.le⟩ hg hrg
    exact h ▸ isModelPiece_smoothing hrg

/-- Where a path passes zero with a speed, the pair of discs which meets at the time zero is a
hyperbolic crossing.  The single discs are there after the time zero or before it, with the weight
`1` or `-1`. -/
theorem isHyperbolicCrossing (e : ℤˣ) (s : ℝ) {γ : ℝ → ℝ} {T : Set ℝ} {t₀ : ℝ}
    (hγ : IsTimeChange γ T t₀) :
    IsHyperbolicCrossing brane.toBraneFamily (fun _ : ℝ => s) curve (Wall.moduli ((e : ℤ) : ℝ))
    (Wall.weight e) γ
      t₀ (Sum.inl 0) := by
  refine isHyperbolicCrossing_of_radius Wall.isRadiusChange_expNegInvGlue (u := smoothed)
    (if_pos rfl) (fun g hg h => ?_) e s hγ
  have he : Real.exp (-1 / g) = expNegInvGlue g := (Wall.expNegInvGlue_eq hg).symm
  refine (if_neg hg.ne').trans ?_
  congr 1

/-- It is one too if the radii of the single discs grow from zero in another way. -/
theorem isHyperbolicCrossing_of_isRadiusChange (e : ℤˣ) (s : ℝ) {r : ℝ → ℝ}
    (hr : IsRadiusChange r) {γ : ℝ → ℝ} {T : Set ℝ} {t₀ : ℝ} (hγ : IsTimeChange γ T t₀) :
    IsHyperbolicCrossing brane.toBraneFamily (fun _ : ℝ => s) (curveOf r)
    (Wall.moduli ((e : ℤ) : ℝ))
      (Wall.weight e) γ t₀ (Sum.inl 0) :=
  ⟨rfl, injective_mfderiv_branches 0,
    (isTransverse_disc isDisc_first s).union (isTransverse_disc (isDisc_second 0) s),
    Sum.inl pole, Sum.inr pole, Sum.inl_ne_inr, mem_boundary_of_mem_node (Sym2.mem_mk_left _ _),
    mem_boundary_of_mem_node (Sym2.mem_mk_right _ _),
    fun _ _ => branches_eq_iff.trans (or_congr_right (and_iff_right rfl)),
    fun m _ => linearIndependent_node (mfderiv_map_field s m),
    Wall.isStandardDegeneration_of_radius e hr hγ
      (Wall.isMovingChart hγ.1 (isAdaptedChart s)) (isomorphicWithNodes_curveOf r)
      (fun _ hp => (branches_node hp).symm ▸ origin_mem.1) (fun t => isModelPiece_branches t)
      fun _ hg => isModelPiece_curveOf hg
        (hr.2.2.symm.trans_lt (hr.2.1 self_mem_Ici hg.le hg))⟩

end AdditionalLemmas.Hyperbolic
