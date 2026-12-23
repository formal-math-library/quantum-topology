import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.Agreement
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.Slices
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Isotopy

/-!
# Parts of a cobordism

A cobordism is the part of another one during a stretch of time `[a, b]` when its positive frames
are those of the other one there, with the time stretched to the unit interval.

## Main definitions

* `Canon.LinkCobordism.IsPart`.

## Main results

* `Canon.LinkCobordism.isPositiveFrame_iff_of_forall_imp`: a linear map that carries positive
  frames to positive frames carries exactly them.
* `Canon.LinkCobordism.isPositiveFrame_image_iff`: the frames of an image.
* `Canon.LinkCobordism.IsSliceAt.transfer`: two cobordisms with a common slice have the same
  slices there.
* `Canon.LinkCobordism.IsPart.isSliceAt_iff`, `Canon.LinkCobordism.IsPart.trans`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

variable {L₀ L₁ K₀ K₁ M₀ M₁ : Link} {T : LinkCobordism L₀ L₁} {P : LinkCobordism K₀ K₁}
  {Q : LinkCobordism M₀ M₁} {p q u v : SpaceTime}

/-- If a linear bijection carries the positive frames at a point of one cobordism to positive
frames at a point of another one, it carries exactly them. -/
theorem isPositiveFrame_iff_of_forall_imp (A : SpaceTime ≃ₗ[ℝ] SpaceTime)
    (hmem : q ∈ T.carrier → p ∈ P.carrier)
    (h : ∀ u v, P.IsPositiveFrame p u v → T.IsPositiveFrame q (A u) (A v)) (u v : SpaceTime) :
    P.IsPositiveFrame p u v ↔ T.IsPositiveFrame q (A u) (A v) := by
  refine ⟨h u v, fun hT => ?_⟩
  have hp := hmem (mem_carrier_of_isPositiveFrame T hT)
  obtain ⟨a, b, hab⟩ := mem_carrier_iff_exists_frame.1 hp
  obtain ⟨ha, hb⟩ := mem_tangentSpan_of_isPositiveFrame P hab
  have hback : ∀ w, A w ∈ tangentSpan T.carrier q → w ∈ tangentSpan P.carrier p := by
    intro w hw
    rw [← T.span_pair_eq_tangentSpan (h a b hab), Submodule.mem_span_pair] at hw
    obtain ⟨x, y, hxy⟩ := hw
    rw [← map_smul, ← map_smul, ← map_add] at hxy
    rw [← A.injective hxy]
    exact add_mem (Submodule.smul_mem _ x ha) (Submodule.smul_mem _ y hb)
  obtain ⟨hu, hv⟩ := mem_tangentSpan_of_isPositiveFrame T hT
  have hind : LinearIndependent ℝ ![u, v] := by
    have hi := T.linearIndependent_of_isPositiveFrame hT
    rw [LinearIndependent.pair_iff] at hi ⊢
    intro x y hxy
    exact hi x y (by rw [← map_smul, ← map_smul, ← map_add, hxy, map_zero])
  exact (P.isPositiveFrame_or_swap hp (hback u hu) (hback v hv) hind).resolve_right
    fun hsw => T.not_isPositiveFrame_swap hT (h v u hsw)

/-- The frames of the image of a cobordism by a diffeomorphism are the images of the frames. -/
theorem isPositiveFrame_image_iff {e : SpaceTime ≃ SpaceTime} (he : Differentiable ℝ e)
    (he' : Differentiable ℝ e.symm) (hcar : P.carrier = e '' T.carrier)
    (h : ∀ p u v, T.IsPositiveFrame p u v →
      P.IsPositiveFrame (e p) (fderiv ℝ e p u) (fderiv ℝ e p v)) (q u v : SpaceTime) :
    P.IsPositiveFrame q u v ↔
      T.IsPositiveFrame (e.symm q) (fderiv ℝ e.symm q u) (fderiv ℝ e.symm q v) := by
  have hfi := EndFixed.fderiv_symm_fderiv he he' (e.symm q)
  rw [e.apply_symm_apply] at hfi
  let A : SpaceTime ≃ₗ[ℝ] SpaceTime :=
    LinearEquiv.ofLinearMap (fderiv ℝ e (e.symm q) : SpaceTime →ₗ[ℝ] SpaceTime)
      (fderiv ℝ e.symm q : SpaceTime →ₗ[ℝ] SpaceTime)
      (LinearMap.ext (EndFixed.fderiv_fderiv_symm he he' q)) (LinearMap.ext hfi)
  have key := isPositiveFrame_iff_of_forall_imp (P := T) (T := P) (p := e.symm q) (q := q) A
    (fun hq => by rwa [hcar, mem_image_equiv] at hq)
    (fun a b hab => by
      have := h _ _ _ hab
      rwa [e.apply_symm_apply] at this) (A.symm u) (A.symm v)
  rw [A.apply_symm_apply, A.apply_symm_apply] at key
  exact key.symm

/-- A positive multiple of the second vector keeps a frame positive. -/
theorem isPositiveFrame_smul_right {k : ℝ} (hk : 0 < k) (h : T.IsPositiveFrame p u v) :
    T.IsPositiveFrame p u (k • v) := by
  obtain ⟨form, -, -, -, hiff⟩ := T.exists_form
  obtain ⟨hp, hu, hv, hpos⟩ := (hiff p u v).1 h
  exact (hiff _ _ _).2 ⟨hp, hu, Submodule.smul_mem _ _ hv, by
    rw [map_smul, smul_eq_mul]; exact mul_pos hk hpos⟩

/-- At a common point two slices at one time run the same way. -/
theorem IsSliceAt.exists_pos_smul {t : ℝ} {L M : Link} (hL : T.IsSliceAt t L)
    (hM : T.IsSliceAt t M) {i : Fin L.numComponents} {j : Fin M.numComponents} {r s : ℝ}
    (h : M.curve j s = L.curve i r) :
    ∃ k : ℝ, 0 < k ∧ deriv (M.curve j) s = k • deriv (L.curve i) r := by
  obtain ⟨w, hw, hpos⟩ := hL.2 i r
  obtain ⟨w', hw', hpos'⟩ := hM.2 j s
  rw [h] at hpos'
  exact T.exists_pos_smul_of_isPositiveFrame hpos hpos' hw hw'

/-- Two cobordisms that have one slice in common have all the slices of one of them at that time
in common. -/
theorem IsSliceAt.transfer {t t' : ℝ} {L M : Link} (hL : T.IsSliceAt t L) (hM : T.IsSliceAt t M)
    (hL' : P.IsSliceAt t' L) : P.IsSliceAt t' M := by
  have himg : M.image = L.image := hM.1.symm.trans hL.1
  refine ⟨hL'.1.trans himg.symm, fun j s => ?_⟩
  obtain ⟨i, r, hr⟩ := L.exists_eq_curve (himg ▸ M.mem_image_curve j s)
  obtain ⟨k, hk, hd⟩ := hL.exists_pos_smul hM hr.symm
  obtain ⟨w, hw, hpos⟩ := hL'.2 i r
  refine ⟨w, hw, ?_⟩
  rw [← hr, hd]
  simpa using isPositiveFrame_smul_right hk hpos

/-- The surface `P` is the part of `T` during `[a, b]`, with the time stretched to `[0, 1]`. -/
def IsPart (P : LinkCobordism K₀ K₁) (T : LinkCobordism L₀ L₁) (a b : ℝ) : Prop :=
  ∀ p u v, p.2 ∈ Icc (0 : ℝ) 1 → (P.IsPositiveFrame p u v ↔
    T.IsPositiveFrame (p.1, a + p.2 * (b - a)) (u.1, (b - a) * u.2) (v.1, (b - a) * v.2))

/-- A cobordism is its part during the unit interval. -/
theorem isPart_self (T : LinkCobordism L₀ L₁) : T.IsPart T 0 1 := fun p u v _ => by simp

namespace IsPart

variable {a b : ℝ}

/-- A time of the part is a time of the stretch. -/
theorem mem_Icc_of_mem_Icc {s : ℝ} (hab : a ≤ b) (hs : s ∈ Icc (0 : ℝ) 1) :
    a + s * (b - a) ∈ Icc a b :=
  ⟨le_add_of_nonneg_right (mul_nonneg hs.1 (sub_nonneg.2 hab)),
    le_sub_iff_add_le'.1 (mul_le_of_le_one_left (sub_nonneg.2 hab) hs.2)⟩

/-- A part of a cobordism is that part of every cobordism with the same frames there. -/
theorem congr_right (h : P.IsPart T a b) (hab : a ≤ b) {L₀' L₁' : Link}
    {T' : LinkCobordism L₀' L₁'}
    (hT : ∀ p u v, p.2 ∈ Icc a b → (T.IsPositiveFrame p u v ↔ T'.IsPositiveFrame p u v)) :
    P.IsPart T' a b := fun p u v hp =>
  (h p u v hp).trans (hT _ _ _ (mem_Icc_of_mem_Icc hab hp))

/-- Two parts of one stretch of a cobordism have the same frames. -/
theorem isPositiveFrame_iff (h : P.IsPart T a b) (h' : Q.IsPart T a b) (p u v : SpaceTime) :
    P.IsPositiveFrame p u v ↔ Q.IsPositiveFrame p u v := by
  by_cases hp : p.2 ∈ Icc (0 : ℝ) 1
  · exact (h p u v hp).trans (h' p u v hp).symm
  · exact iff_of_false (fun hu => hp (P.mem_slab _ (mem_carrier_of_isPositiveFrame P hu)))
      fun hu => hp (Q.mem_slab _ (mem_carrier_of_isPositiveFrame Q hu))

/-- The points of a part. -/
theorem mem_iff (h : P.IsPart T a b) (hab : a ≠ b) {x : EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (x, s) ∈ P.carrier ↔ (x, a + s * (b - a)) ∈ T.carrier := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  rw [mem_carrier_iff_exists_frame, mem_carrier_iff_exists_frame]
  refine ⟨fun ⟨u, v, hu⟩ => ⟨_, _, (h (x, s) u v hs).1 hu⟩, fun ⟨u, v, hu⟩ => ?_⟩
  exact ⟨(u.1, u.2 / (b - a)), (v.1, v.2 / (b - a)), (h (x, s) _ _ hs).2 <| by
    rw [mul_div_cancel₀ _ hba, mul_div_cancel₀ _ hba]; exact hu⟩

/-- The slices of a part are those of the cobordism at the stretched times. -/
theorem isSliceAt_iff (h : P.IsPart T a b) (hab : a < b) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {L : Link} : P.IsSliceAt s L ↔ T.IsSliceAt (a + s * (b - a)) L := by
  have hba : 0 < b - a := sub_pos.2 hab
  refine and_congr ?_ (forall₂_congr fun i t => ?_)
  · rw [show {x | (x, s) ∈ P.carrier} = {x | (x, a + s * (b - a)) ∈ T.carrier} from
      Set.ext fun x => h.mem_iff hab.ne hs]
  refine ⟨fun ⟨w, hw, hpos⟩ => ⟨(w.1, (b - a) * w.2), mul_pos hba hw, ?_⟩,
    fun ⟨w, hw, hpos⟩ => ⟨(w.1, w.2 / (b - a)), div_pos hw hba, ?_⟩⟩
  · simpa using (h (L.curve i t, s) _ _ hs).1 hpos
  · refine (h (L.curve i t, s) _ _ hs).2 ?_
    simpa [mul_div_cancel₀ _ hba.ne'] using hpos

/-- A part of a part is a part. -/
theorem trans {c d : ℝ} (h' : Q.IsPart P c d) (h : P.IsPart T a b) (hcd : c ≤ d)
    (hc : 0 ≤ c) (hd : d ≤ 1) :
    Q.IsPart T (a + c * (b - a)) (a + d * (b - a)) := fun p u v hp => by
  have hcd' := mem_Icc_of_mem_Icc hcd hp
  have hscale : ∀ z : ℝ,
      (b - a) * ((d - c) * z) = (a + d * (b - a) - (a + c * (b - a))) * z := fun z => by ring
  refine (h' p u v hp).trans ((h _ _ _ ⟨hc.trans hcd'.1, hcd'.2.trans hd⟩).trans ?_)
  rw [show a + (c + p.2 * (d - c)) * (b - a) =
      a + c * (b - a) + p.2 * (a + d * (b - a) - (a + c * (b - a))) by ring, hscale, hscale]

end IsPart

end Canon.LinkCobordism

end
