import Canon.Lemmas.ComplementaryLemmas.BorderedDisc.Stable
import Canon.Lemmas.RiemannSurface.InverseHolomorphic

/-!
# Isomorphism of marked surfaces is an equivalence relation

A homeomorphism between two Riemann surfaces with holes carries the interior to the interior, for
the boundary consists of the points without a neighbourhood in the plane.  So if it is holomorphic
inside, then so is its inverse.

## Main results

* `ComplementaryLemmas.BorderedDisc.iso_refl`, `ComplementaryLemmas.BorderedDisc.iso_symm`,
  `ComplementaryLemmas.BorderedDisc.iso_trans`.
* `ComplementaryLemmas.BorderedDisc.mk_eq_mk_iff`: the points of the moduli space.
-/

open Set Metric Topology
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.BorderedDisc

section Interior

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {n : ℕ} (c : BoundaryCoordinates X n)

/-- The points of a surface with holes that have a neighbourhood in the plane are those of the
interior. -/
theorem isPlanarAt_surface_iff (x : c.surface) :
    Surface.IsPlanarAt x ↔ (x : X) ∈ interior c.surface :=
  ⟨fun h => mem_interior_iff_mem_nhds.2 (Surface.IsPlanarAt.mem_nhds_of_subtype x.2
    (FloerAnalysis.Stab.isPlanarAt_of_chartedSpace _) h),
    fun h => .of_mem_interior h (FloerAnalysis.Stab.isPlanarAt_of_chartedSpace _)⟩

/-- A point of a surface with holes that is not in the interior lies on a boundary circle. -/
theorem exists_boundaryParam_eq [T2Space X] {x : X} (hx : x ∈ c.surface)
    (hi : x ∉ interior c.surface) : ∃ i ζ, c.boundaryParam i ζ = x := by
  have hK : IsClosed (⋃ i, (c.coord i).symm '' closedBall 0 1) :=
    isClosed_iUnion_of_finite fun i => ((isCompact_closedBall 0 1).image_of_continuousOn
      ((c.coord i).continuousOn_symm.mono (c.closedBall_subset i))).isClosed
  have hsub : (⋃ i, (c.coord i).symm '' closedBall 0 1)ᶜ ⊆ c.surface := fun y hy i hyi =>
    hy (mem_iUnion.2 ⟨i, image_mono ball_subset_closedBall hyi⟩)
  have hmem : x ∈ ⋃ i, (c.coord i).symm '' closedBall 0 1 := by
    by_contra h
    exact hi (interior_maximal hsub hK.isOpen_compl h)
  obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hmem
  have hw1 : ‖w‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hw)
    (not_lt.1 fun h => hx i ⟨w, mem_ball_zero_iff.2 h, rfl⟩)
  exact ⟨i, ⟨w⁻¹, mem_sphere_zero_iff_norm.2 (by rw [norm_inv, hw1, inv_one])⟩,
    congrArg (c.coord i).symm (inv_inv w)⟩

/-- A point of the boundary circles is not in the interior. -/
theorem boundaryParam_notMem_interior (i : Fin n) (ζ : Circle) :
    c.boundaryParam i ζ ∉ interior c.surface := fun h =>
  not_isPlanarAt_boundary c i ζ ((isPlanarAt_surface_iff c _).2 h)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {m : ℕ} {d : BoundaryCoordinates Y m}
  {c}

/-- The inverse of a bijection of surfaces with holes keeps them. -/
theorem mapsTo_of_invOn {Φ : X → Y} {Ψ : Y → X} (hb : BijOn Φ c.surface d.surface)
    (hinv : InvOn Ψ Φ c.surface d.surface) : MapsTo Ψ d.surface c.surface := fun y hy => by
  obtain ⟨x, hx, rfl⟩ := hb.surjOn hy
  rwa [hinv.1 hx]

/-- A homeomorphism between surfaces with holes carries the interior onto the interior. -/
theorem bijOn_interior {Φ : X → Y} {Ψ : Y → X} (hb : BijOn Φ c.surface d.surface)
    (hinv : InvOn Ψ Φ c.surface d.surface) (hΦ : ContinuousOn Φ c.surface)
    (hΨ : ContinuousOn Ψ d.surface) : BijOn Φ (interior c.surface) (interior d.surface) := by
  have hΨm := mapsTo_of_invOn hb hinv
  let e : c.surface ≃ₜ d.surface :=
    { toFun := hb.mapsTo.restrict
      invFun := hΨm.restrict
      left_inv := fun x => Subtype.ext (hinv.1 x.2)
      right_inv := fun x => Subtype.ext (hinv.2 x.2)
      continuous_toFun := hΦ.mapsToRestrict hb.mapsTo
      continuous_invFun := hΨ.mapsToRestrict hΨm }
  have h (x : c.surface) : Φ x ∈ interior d.surface ↔ (x : X) ∈ interior c.surface :=
    (isPlanarAt_surface_iff d (e x)).symm.trans
      ((Surface.isPlanarAt_homeomorph_iff e).trans (isPlanarAt_surface_iff c x))
  refine ⟨fun x hx => (h ⟨x, interior_subset hx⟩).2 hx, hb.injOn.mono interior_subset,
    fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hb.surjOn (interior_subset hy)
  exact ⟨x, (h ⟨x, hx⟩).1 hy, rfl⟩

end Interior

variable {g h r s : ℕ} {S T U : MarkedBorderedSurface g h r s}

/-- The interior marked points lie on the surface. -/
theorem interiorMark_mem (i : Fin s) : S.interiorMark i ∈ S.coords.surface := fun j hj =>
  S.interiorMark_not_mem i j (image_mono ball_subset_closedBall hj)

/-- Isomorphism of marked surfaces is reflexive. -/
theorem iso_refl (S : MarkedBorderedSurface g h r s) : S.Iso S :=
  ⟨id, id, .refl _, fun _ => .refl _, .refl _, bijOn_id _, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
    continuousOn_id, continuousOn_id, mdifferentiableOn_id, fun _ _ => rfl, fun _ => .inl rfl,
    fun _ => rfl, fun _ => rfl⟩

/-- Isomorphism of marked surfaces is symmetric. -/
theorem iso_symm (hST : S.Iso T) : T.Iso S := by
  obtain ⟨Φ, Ψ, σ, ψ, τ, hb, hinv, hΦ, hΨ, hd, hbd, hnode, hmark, hint⟩ := hST
  have hΨm := mapsTo_of_invOn hb hinv
  let F (p : Fin S.holes × Circle) : Fin T.holes × Circle := (σ p.1, ψ p.1 p.2)
  let F' (p : Fin T.holes × Circle) : Fin S.holes × Circle :=
    (σ.symm p.1, (ψ (σ.symm p.1)).symm p.2)
  have hF (p) : F' (F p) = p := by simp [F, F']
  refine ⟨Ψ, Φ, σ.symm, fun i => (ψ (σ.symm i)).symm, τ.symm, hinv.symm.bijOn hΨm hb.mapsTo,
    hinv.symm, hΨ, hΦ, ?_, fun i ζ => ?_, fun k => ?_, fun i => ?_, fun i => ?_⟩
  · exact RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn isOpen_interior
      isOpen_interior hd (bijOn_interior hb hinv hΦ hΨ) (hinv.mono interior_subset interior_subset)
      (hΨ.mono interior_subset)
  · have h := hbd (σ.symm i) ((ψ (σ.symm i)).symm ζ)
    rw [σ.apply_symm_apply, (ψ _).apply_symm_apply] at h
    rw [← h, hinv.1 (boundaryParam_mem_surface _ _ _)]
  · have h := hnode (τ.symm k)
    rw [τ.apply_symm_apply] at h
    change S.node (τ.symm k) = (F' (T.node k).1, F' (T.node k).2) ∨
      S.node (τ.symm k) = (F' (T.node k).2, F' (T.node k).1)
    change T.node k = (F (S.node _).1, F (S.node _).2) ∨
      T.node k = (F (S.node _).2, F (S.node _).1) at h
    rcases h with h | h <;> simp [h, hF]
  · exact ((congrArg F' (hmark i)).trans (hF _)).symm
  · rw [hint, hinv.1 (interiorMark_mem i)]

/-- Isomorphism of marked surfaces is transitive. -/
theorem iso_trans (hST : S.Iso T) (hTU : T.Iso U) : S.Iso U := by
  obtain ⟨Φ, Ψ, σ, ψ, τ, hb, hinv, hΦ, hΨ, hd, hbd, hnode, hmark, hint⟩ := hST
  obtain ⟨Φ', Ψ', σ', ψ', τ', hb', hinv', hΦ', hΨ', hd', hbd', hnode', hmark', hint'⟩ := hTU
  refine ⟨Φ' ∘ Φ, Ψ ∘ Ψ', σ.trans σ', fun i => (ψ i).trans (ψ' (σ i)), τ.trans τ', hb'.comp hb,
    ⟨?_, ?_⟩, hΦ'.comp hΦ hb.mapsTo, hΨ.comp hΨ' (mapsTo_of_invOn hb' hinv'), ?_, fun i ζ => ?_,
    fun k => ?_, fun i => ?_, fun i => ?_⟩
  · intro x hx
    simp only [Function.comp_apply]
    rw [hinv'.1 (hb.mapsTo hx), hinv.1 hx]
  · intro z hz
    simp only [Function.comp_apply]
    rw [hinv.2 (mapsTo_of_invOn hb' hinv' hz), hinv'.2 hz]
  · exact hd'.comp hd (bijOn_interior hb hinv hΦ hΨ).mapsTo
  · exact (congrArg Φ' (hbd i ζ)).trans (hbd' _ _)
  · rcases hnode k with h | h <;> rcases hnode' (τ k) with h' | h' <;> rw [h] at h'
    exacts [.inl h', .inr h', .inr h', .inl h']
  · rw [hmark', hmark]
    rfl
  · rw [hint', hint]
    rfl

/-- Two stable surfaces are the same point of the moduli space if and only if they are
isomorphic. -/
theorem mk_eq_mk_iff {S T : {S : MarkedBorderedSurface g h r s // S.IsStable}} :
    (Quot.mk _ S : MarkedBorderedSurface.Moduli g h r s) = Quot.mk _ T ↔ S.1.Iso T.1 :=
  have he : Equivalence fun S T : {S : MarkedBorderedSurface g h r s // S.IsStable} =>
    S.1.Iso T.1 := ⟨fun S => iso_refl S.1, iso_symm, iso_trans⟩
  he.quot_mk_eq_iff S T

end ComplementaryLemmas.BorderedDisc
