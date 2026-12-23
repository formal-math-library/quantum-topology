/-
Invariance of domain for manifolds with boundary.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.TopManifold.AmbientChart
import Canon.Lemmas.TopManifold.Boundary

/-!
# Invariance of domain in the half-space

A continuous injective map between manifolds with boundary of one dimension which carries exactly
the boundary points to boundary points is open: in half-space charts, extended by reflection in
the bounding hyperplane, it is a continuous injective map of an open set of Euclidean space.

## Main results

* `TopManifold.isOpenMap_of_injective_of_boundary`.
-/

open Set Topology

namespace TopManifold

variable {n : ℕ} [NeZero n]

/-- A continuous injective map of an open piece of the half-space to the half-space, carrying the
hyperplane exactly to the hyperplane, has open image. -/
theorem isOpen_image_halfSpace_of_injOn {U : Set (EuclideanHalfSpace n)} (hU : IsOpen U)
    {f : EuclideanHalfSpace n → EuclideanHalfSpace n} (hf : ContinuousOn f U) (hinj : InjOn f U)
    (h0 : ∀ v ∈ U, (f v).1 0 = 0 ↔ v.1 0 = 0) : IsOpen (f '' U) := by
  let E := EuclideanSpace ℝ (Fin n)
  let p : E → EuclideanHalfSpace n := fun v =>
    ⟨setZeroth v |v 0|, by rw [setZeroth_apply_zero]; exact abs_nonneg _⟩
  have hp : Continuous p := (continuous_setZeroth.comp (continuous_id.prodMk
    (EuclideanSpace.proj (0 : Fin n)).continuous.abs)).subtype_mk _
  have hp0 : ∀ v, (p v).1 0 = |v 0| := fun v => setZeroth_apply_zero _ _
  have hback : ∀ v, setZeroth (p v).1 (v 0) = v := fun v => by
    show setZeroth (setZeroth v _) _ = _
    rw [setZeroth_setZeroth, setZeroth_self]
  let F : E → E := fun v =>
    if 0 ≤ v 0 then (f (p v)).1 else setZeroth (f (p v)).1 (-((f (p v)).1 0))
  let V : Set E := p ⁻¹' U
  have hV : IsOpen V := hU.preimage hp
  have hF0 : ∀ v ∈ V, (0 ≤ v 0 → 0 ≤ F v 0) ∧ (v 0 < 0 → F v 0 < 0) := fun v hv => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [F, if_pos h]; exact (f (p v)).2
    · simp only [F, if_neg (not_le.2 h), setZeroth_apply_zero, neg_lt_zero]
      refine lt_of_le_of_ne (f (p v)).2 fun e => h.ne ?_
      have := (h0 _ hv).1 e.symm
      rwa [hp0, abs_eq_zero] at this
  have hFc : ContinuousOn F V := by
    have hc : ContinuousOn (fun v => (f (p v)).1) V :=
      continuous_subtype_val.comp_continuousOn (hf.comp hp.continuousOn fun v hv => hv)
    refine ContinuousOn.if ?_ (hc.mono inter_subset_left)
      ((continuous_setZeroth.comp_continuousOn (hc.prodMk
        (((EuclideanSpace.proj (0 : Fin n)).continuous.comp_continuousOn hc).neg))).mono
        inter_subset_left)
    rintro v ⟨hv, hfr⟩
    have hv0 : v 0 = 0 :=
      (frontier_le_subset_eq continuous_const (EuclideanSpace.proj (0 : Fin n)).continuous hfr).symm
    have hz : (f (p v)).1 0 = 0 := (h0 _ hv).2 (by rw [hp0, hv0, abs_zero])
    show (f (p v)).1 = setZeroth (f (p v)).1 (-((f (p v)).1 0))
    calc (f (p v)).1 = setZeroth (f (p v)).1 ((f (p v)).1 0) := (setZeroth_self _).symm
      _ = _ := by rw [hz, neg_zero]
  have hFinj : InjOn F V := fun v hv w hw e => by
    have e0 := congrArg (fun u : E => u 0) e
    rcases le_or_gt 0 (v 0) with h | h <;> rcases le_or_gt 0 (w 0) with h' | h'
    · simp only [F, if_pos h, if_pos h'] at e
      rw [← hback v, ← hback w, hinj hv hw (Subtype.ext e), show v 0 = w 0 from ?_]
      have := congrArg (fun u : EuclideanHalfSpace n => u.1 0) (hinj hv hw (Subtype.ext e))
      simpa [hp0, abs_of_nonneg h, abs_of_nonneg h'] using this
    · exact absurd ((hF0 w hw).2 h') (not_lt.2 (e0 ▸ (hF0 v hv).1 h))
    · exact absurd ((hF0 v hv).2 h) (not_lt.2 (e0 ▸ (hF0 w hw).1 h'))
    · simp only [F, if_neg (not_le.2 h), if_neg (not_le.2 h')] at e e0
      rw [setZeroth_apply_zero, setZeroth_apply_zero, neg_inj] at e0
      have e1 : (f (p v)).1 = (f (p w)).1 := by
        have := congrArg (fun u => setZeroth u ((f (p v)).1 0)) e
        simp only [setZeroth_setZeroth, setZeroth_self] at this
        rw [e0, setZeroth_self] at this
        exact this
      have e2 := hinj hv hw (Subtype.ext e1)
      rw [← hback v, ← hback w, e2, show v 0 = w 0 from ?_]
      have := congrArg (fun u : EuclideanHalfSpace n => u.1 0) e2
      simpa [hp0, abs_of_neg h, abs_of_neg h'] using this
  have himg : Subtype.val ⁻¹' (F '' V) = f '' U := by
    ext u
    constructor
    · rintro ⟨v, hv, e⟩
      have hv0 : 0 ≤ v 0 := le_of_not_gt fun h =>
        absurd ((hF0 v hv).2 h) (not_lt.2 (by rw [e]; exact u.2))
      exact ⟨p v, hv, Subtype.ext (by rw [← e]; simp [F, hv0])⟩
    · rintro ⟨v, hv, rfl⟩
      have e : p v.1 = v := Subtype.ext (by
        show setZeroth v.1 |v.1 0| = v.1
        rw [abs_of_nonneg v.2, setZeroth_self])
      exact ⟨v.1, (by rw [mem_preimage, e]; exact hv), by simp [F, v.2, e]⟩
  rw [← himg]
  exact (Brouwer.isOpen_image_of_injOn hV hFc hFinj).preimage continuous_subtype_val

/-- **Invariance of domain with boundary**: a continuous injective map between manifolds with
boundary of one dimension which carries exactly the boundary to the boundary is open. -/
theorem isOpenMap_of_injective_of_boundary {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    (hX : ∀ x : X, ∃ Ψ : OpenPartialHomeomorph X (EuclideanHalfSpace n), x ∈ Ψ.source)
    (hM : ∀ y : M, ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace n), y ∈ Φ.source)
    {f : X → M} (hf : Continuous f) (hinj : Function.Injective f)
    (hb : ∀ x, f x ∈ boundary n M ↔ x ∈ boundary n X) : IsOpenMap f := by
  intro O hO
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨Ψ, hΨ⟩ := hX x
  obtain ⟨Φ, hΦ⟩ := hM (f x)
  let W : Set X := O ∩ Ψ.source ∩ f ⁻¹' Φ.source
  have hW : IsOpen W := (hO.inter Ψ.open_source).inter (Φ.open_source.preimage hf)
  have hWΨ : W ⊆ Ψ.source := fun z hz => hz.1.2
  let k : EuclideanHalfSpace n → EuclideanHalfSpace n := fun v => Φ (f (Ψ.symm v))
  have hinv : ∀ v ∈ Ψ '' W, Ψ.symm v ∈ W := by
    rintro _ ⟨z, hz, rfl⟩; rwa [Ψ.left_inv (hWΨ hz)]
  have hopen : IsOpen (k '' (Ψ '' W)) := by
    refine isOpen_image_halfSpace_of_injOn (Ψ.isOpen_image_of_subset_source hW hWΨ) ?_ ?_ ?_
    · refine Φ.continuousOn.comp (hf.comp_continuousOn (Ψ.continuousOn_symm.mono ?_))
        fun v hv => (hinv v hv).2
      exact (image_mono hWΨ).trans Ψ.image_source_eq_target.subset
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb', rfl⟩ e
      simp only [k, Ψ.left_inv (hWΨ ha), Ψ.left_inv (hWΨ hb')] at e
      rw [hinj (Φ.injOn ha.2 hb'.2 e)]
    · rintro _ ⟨z, hz, rfl⟩
      simp only [k, Ψ.left_inv (hWΨ hz)]
      rw [← mem_boundary_iff_of_mem_source Φ hz.2, hb,
        mem_boundary_iff_of_mem_source Ψ (hWΨ hz)]
  have himg : k '' (Ψ '' W) = Φ '' (f '' W) := by
    rw [image_image, image_image]
    exact image_congr fun z hz => congrArg (fun y => Φ (f y)) (Ψ.left_inv (hWΨ hz))
  have hfW : f '' W ⊆ Φ.source := by rintro _ ⟨z, hz, rfl⟩; exact hz.2
  refine Filter.mem_of_superset ?_ (image_mono (fun z hz => hz.1.1) : f '' W ⊆ f '' O)
  refine IsOpen.mem_nhds ?_ ⟨x, ⟨⟨hx, hΨ⟩, hΦ⟩, rfl⟩
  rw [← Φ.symm_image_image_of_subset_source hfW]
  refine Φ.isOpen_image_symm_of_subset_target (himg ▸ hopen) ?_
  exact (image_mono hfW).trans Φ.image_source_eq_target.subset

end TopManifold
