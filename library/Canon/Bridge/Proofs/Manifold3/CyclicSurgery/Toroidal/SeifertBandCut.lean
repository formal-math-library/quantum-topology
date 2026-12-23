/-
A vertical band as a two-sided cut.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.SeifertBand
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Sides

/-!
# A vertical band as a two-sided cut

The middle annulus of a vertical band, with the band as its collar, is a two-sided cut of the
piece.  The fibre of a given point can be kept off it.  On a torus at an end of the band the cut is
one circle in coordinates in which the fibres are the circles `{u} × S¹`.

## Main results

* `Manifold3.CyclicSurgery.exists_bandCut`: the cut.
* `Manifold3.CyclicSurgery.exists_sideCoordinates`: the cut on a torus at an end.
* `Manifold3.CyclicSurgery.isPathConnected_compl_surface`: a cut with joined sides does not
  separate.
-/

open Set Topology Function
open NormalSurfaces.TorusUniqueness (IsToralPiece)
open scoped Manifold

noncomputable section

namespace Manifold3.CyclicSurgery

variable {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 3) P] {k : ℕ}

/-- **The middle annulus of a vertical band**, off a given point, with the band as its collar. -/
theorem exists_bandCut (hP : IsToralPiece P) (S : SeifertFibration P) (T : BoundaryTori P k)
    {i l : Fin k} (hil : i ≠ l) (x₀ : P) :
    ∃ (C : Canon.TwoSidedCut P) (hA : Icc (-1 : ℝ) 1 × Circle ≃ₜ C.surface), x₀ ∉ C.surface ∧
      (∀ p p' τ τ', S.fibres.r (C.collar (hA p, τ)) (C.collar (hA p', τ')) ↔
        p.1 = p'.1 ∧ τ = τ') ∧
      (∀ x z, S.fibres.r x (C.collar z) → x ∈ range C.collar) ∧
      ∀ p τ m, C.collar (hA p, τ) ∈ range (T.torus m) ↔
        (p.1 : ℝ) = -1 ∧ m = i ∨ (p.1 : ℝ) = 1 ∧ m = l := by
  have := S.isOrientableManifold.t2Space
  obtain ⟨e, he, hrel, hsat, h0, h1, hin⟩ := exists_verticalBand hP S T hil
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ q, q.1.2 = c → ¬ S.fibres.r x₀ (e q) := by
    by_cases h : ∃ q, S.fibres.r x₀ (e q)
    · obtain ⟨q, hq⟩ := h
      refine ⟨q.1.2 + 1, fun q' hq' hr => ?_⟩
      have h' := (hrel q q').1 (S.fibres.iseqv.trans (S.fibres.iseqv.symm hq) hr)
      rw [← h'] at hq'
      linarith
    · exact ⟨0, fun q _ hr => h ⟨q, hr⟩⟩
  let a : Icc (-1 : ℝ) 1 × Circle → P := fun p => e ((p.1, c), p.2)
  have ha : IsEmbedding a := by
    refine (Continuous.isClosedEmbedding (he.continuous.comp (by fun_prop)) fun p p' h => ?_)
      |>.isEmbedding
    obtain ⟨h1, h2⟩ := Prod.mk_inj.1 (he.injective h)
    exact Prod.ext (Prod.mk_inj.1 h1).1 h2
  let hA : Icc (-1 : ℝ) 1 × Circle ≃ₜ range a := ha.toHomeomorph
  let H : range a × ℝ ≃ₜ (Icc (-1 : ℝ) 1 × ℝ) × Circle :=
    { toFun := fun z => (((hA.symm z.1).1, z.2 + c), (hA.symm z.1).2)
      invFun := fun q => (hA (q.1.1, q.2), q.1.2 - c)
      left_inv := fun z => by simp
      right_inv := fun q => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let C : Canon.TwoSidedCut P :=
    { surface := range a
      collar := e ∘ H
      isCompact := isCompact_range ha.continuous
      isOpenEmbedding := he.comp H.isOpenEmbedding
      collar_zero := fun y => by
        show e (((hA.symm y).1, 0 + c), (hA.symm y).2) = y
        rw [zero_add]
        exact congrArg Subtype.val (hA.apply_symm_apply y) }
  have hH : ∀ p τ, C.collar (hA p, τ) = e ((p.1, τ + c), p.2) := fun p τ => by
    show e (((hA.symm (hA p)).1, τ + c), (hA.symm (hA p)).2) = _
    rw [hA.symm_apply_apply]
  refine ⟨C, hA, ?_, fun p p' τ τ' => ?_, fun x z hx => ?_, fun p τ m => ?_⟩
  · rintro ⟨p, hp⟩
    exact hc ((p.1, c), p.2) rfl (hp ▸ S.fibres.iseqv.refl _)
  · rw [hH, hH, hrel, Prod.mk.injEq, add_left_inj]
  · obtain ⟨q, rfl⟩ := hsat _ _ hx
    exact ⟨H.symm q, congrArg e (H.apply_symm_apply q)⟩
  · rw [hH]
    constructor
    · intro hm
      rcases eq_or_lt_of_le p.1.2.1 with e0 | e0
      · refine .inl ⟨e0.symm, by_contra fun hmi => ?_⟩
        exact disjoint_left.1 (T.disjoint hmi) hm (h0 ((p.1, τ + c), p.2) e0.symm)
      · rcases eq_or_lt_of_le p.1.2.2 with e1 | e1
        · refine .inr ⟨e1, by_contra fun hml => ?_⟩
          exact disjoint_left.1 (T.disjoint hml) hm (h1 ((p.1, τ + c), p.2) e1)
        · exact absurd hm (hin ((p.1, τ + c), p.2) e0 e1 m)
    · rintro (⟨hp, rfl⟩ | ⟨hp, rfl⟩)
      exacts [h0 _ hp, h1 _ hp]

/-- **The cut on a torus at an end of the band**, in coordinates in which the fibres of the torus
are the circles `{u} × S¹`. -/
theorem exists_sideCoordinates (S : SeifertFibration P) (T : BoundaryTori P k) {m : Fin k}
    (e : Circle × Circle ≃ₜ Circle × Circle) {γ : C(Circle, Quotient S.fibres)} (hγi : Injective γ)
    (hγ : ∀ a, S.fibreMk (T.torus m (e a)) = γ a.1)
    {C : Canon.TwoSidedCut P} (hA : Icc (-1 : ℝ) 1 × Circle ≃ₜ C.surface)
    (hrel : ∀ p p' τ τ', S.fibres.r (C.collar (hA p, τ)) (C.collar (hA p', τ')) ↔
      p.1 = p'.1 ∧ τ = τ')
    {σ : Icc (-1 : ℝ) 1} (hm : ∀ p τ, C.collar (hA p, τ) ∈ range (T.torus m) ↔ p.1 = σ) :
    ∃ c : C(ℝ × Circle, Circle × Circle),
      (∀ τ θ, T.torus m (e (c (τ, θ))) = C.collar (hA (σ, θ), τ)) ∧
      (∀ τ θ, (c (τ, θ)).1 = (c (τ, 1)).1) ∧ (∀ τ, Injective fun θ => (c (τ, θ)).2) ∧
      (∀ τ ≠ 0, (c (τ, 1)).1 ≠ (c (0, 1)).1) ∧
      ∀ a : Circle × Circle, a.1 ≠ (c (0, 1)).1 → T.torus m (e a) ∉ C.surface := by
  have hmem : ∀ q : ℝ × Circle, C.collar (hA (σ, q.2), q.1) ∈ range (T.torus m) := fun q =>
    (hm _ _).2 rfl
  let c : C(ℝ × Circle, Circle × Circle) :=
    ⟨fun q => e.symm ((T.isEmbedding m).toHomeomorph.symm ⟨_, hmem q⟩),
      e.symm.continuous.comp ((T.isEmbedding m).toHomeomorph.symm.continuous.comp
        ((C.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _))⟩
  have hc : ∀ τ θ, T.torus m (e (c (τ, θ))) = C.collar (hA (σ, θ), τ) := fun τ θ => by
    show T.torus m (e (e.symm _)) = _
    rw [e.apply_symm_apply]
    exact congrArg Subtype.val ((T.isEmbedding m).toHomeomorph.apply_symm_apply _)
  have hfib : ∀ τ θ τ' θ', (c (τ, θ)).1 = (c (τ', θ')).1 ↔ τ = τ' := fun τ θ τ' θ' => by
    rw [← hγi.eq_iff, ← hγ, ← hγ, S.fibreMk_eq_iff, hc, hc, hrel]
    exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  refine ⟨c, hc, fun τ θ => (hfib _ _ _ _).2 rfl, fun τ θ θ' h => ?_,
    fun τ hτ h => hτ ((hfib _ _ _ _).1 h), fun a ha hmemA => ha ?_⟩
  · have h' : c (τ, θ) = c (τ, θ') := Prod.ext ((hfib _ _ _ _).2 rfl) h
    have h'' := congrArg (fun z => T.torus m (e z)) h'
    simp only [hc] at h''
    exact congrArg Prod.snd (hA.injective (congrArg Prod.fst (C.isOpenEmbedding.injective h'')))
  · obtain ⟨p, hp⟩ := hA.surjective ⟨_, hmemA⟩
    have hp' : C.collar (hA p, 0) = T.torus m (e a) := (C.collar_zero _).trans (congrArg Subtype.val hp)
    obtain rfl : p.1 = σ := (hm p 0).1 ⟨_, hp'.symm⟩
    rw [← hγi.eq_iff, ← hγ, ← hγ, hc, ← hp']
    exact S.fibreMk_eq_iff.2 ((hrel _ _ _ _).2 ⟨rfl, rfl⟩)

/-- **A cut with joined sides does not separate.** -/
theorem isPathConnected_compl_surface {M : Type*} [TopologicalSpace M] [PathConnectedSpace M]
    [LocallyPathConnectedSpace M] (C : Canon.TwoSidedCut M) [T2Space M]
    [PathConnectedSpace C.surface] {x₀ : M} (hx₀ : x₀ ∉ C.surface) {s : C.surface}
    (ha : JoinedIn C.surfaceᶜ x₀ (C.collar (s, 1)))
    (hb : JoinedIn C.surfaceᶜ x₀ (C.collar (s, -1))) : IsPathConnected C.surfaceᶜ := by
  have hopen : IsOpen C.surfaceᶜ := C.isCompact.isClosed.isOpen_compl
  set U := pathComponentIn C.surfaceᶜ x₀
  have hUo : IsOpen U := hopen.pathComponentIn x₀
  have hhalf : ∀ (J : Set ℝ), IsPathConnected J → (0 : ℝ) ∉ J → ∀ r ∈ J,
      JoinedIn C.surfaceᶜ x₀ (C.collar (s, r)) → ∀ y, ∀ τ ∈ J, C.collar (y, τ) ∈ U := by
    intro J hJ h0 r hr hx y τ hτ
    have hh : IsPathConnected (C.collar '' (univ ×ˢ J)) :=
      (isPathConnected_univ.prod hJ).image C.isOpenEmbedding.continuous
    refine hx.trans ((hh.joinedIn _ ⟨_, ⟨mem_univ s, hr⟩, rfl⟩ _ ⟨_, ⟨mem_univ y, hτ⟩, rfl⟩).mono
      ?_)
    rintro _ ⟨⟨z, u⟩, ⟨-, hu⟩, rfl⟩ hz
    exact h0 (C.collar_mem_surface_iff.1 hz ▸ hu)
  have hcol : ∀ z, C.collar z ∈ U ∪ C.surface := fun ⟨y, τ⟩ => by
    rcases lt_trichotomy τ 0 with h | h | h
    · exact .inl (hhalf (Iio 0) (convex_Iio 0 |>.isPathConnected ⟨-1, by norm_num⟩)
        self_notMem_Iio (-1) (by norm_num) hb y τ h)
    · exact .inr (C.collar_mem_surface_iff.2 h)
    · exact .inl (hhalf (Ioi 0) (convex_Ioi 0 |>.isPathConnected ⟨1, by norm_num⟩)
        self_notMem_Ioi 1 (by norm_num) ha y τ h)
  have huniv : U ∪ C.surface = univ := by
    refine IsClopen.eq_univ ⟨?_, ?_⟩ ⟨x₀, .inl (mem_pathComponentIn_self hx₀)⟩
    · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
      have hy' : y ∈ C.surfaceᶜ := fun h => hy (.inr h)
      refine Filter.mem_of_superset ((hopen.pathComponentIn y).mem_nhds
        (mem_pathComponentIn_self hy')) fun z hz hzU => ?_
      rcases hzU with hzU | hzA
      · exact hy (.inl (JoinedIn.trans hzU (JoinedIn.symm hz)))
      · exact hz.target_mem hzA
    · rw [show U ∪ C.surface = U ∪ range C.collar from Subset.antisymm
        (union_subset_union_right _ C.surface_subset_range)
        (union_subset subset_union_left (range_subset_iff.2 hcol))]
      exact hUo.union C.isOpenEmbedding.isOpen_range
  refine ⟨x₀, hx₀, fun {y} hy => ?_⟩
  exact ((huniv.symm.subset (mem_univ y)).resolve_right hy)

end Manifold3.CyclicSurgery
