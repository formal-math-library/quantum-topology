/-
Moving links of period 2π as moving links of period one, with their events.
-/
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Bridge.Proofs.Knot.Link
import Canon.Lemmas.Diagram.EventTime
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.PlanarPiece
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Events

/-!
# Moving links of period `2π` as curve families

A smooth family of links of period `2π` is a curve family of period one.  A nondegenerate tangency
or triple point of its projections is one of the curve family.

## Main definitions

* `CurveFamily.ofLinks`.

## Main results

* `CurveFamily.isTangencyAt_ofLinks`, `CurveFamily.isTripleAt_ofLinks`.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Function
open Diagram (vertProj coordPairL planeDet)

namespace Canon

namespace CurveFamily

variable {n : ℕ} {Φ : ℝ → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  (hΦ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Φ q.1 i q.2)

include hΦ

theorem contDiff_vertProj_links (i : Fin n) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => vertProj (Φ q.1 i q.2) := by
  have h := contDiff_euclidean.1 (hΦ i)
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  exacts [by simpa [vertProj] using h 0, by simpa [vertProj] using h 1]

omit hΦ in
theorem contDiff_double : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, 2 * π * q.2) :=
  contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)

/-- The velocity of the projection of a moving link of period one. -/
theorem hasDerivAt_planeOfLinks (i : Fin n) (u t : ℝ) :
    HasDerivAt (fun x => coordPairL (vertProj (Φ u i (2 * π * x))))
      ((2 * π) • coordPairL (deriv (fun x => vertProj (Φ u i x)) (2 * π * t))) t := by
  have hd : DifferentiableAt ℝ (fun x => vertProj (Φ u i x)) (2 * π * t) :=
    (((contDiff_vertProj_links hΦ i).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) _)
  have h := coordPairL.hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.scomp (g₁ := fun x => vertProj (Φ u i x)) t hd.hasDerivAt
      ((hasDerivAt_id t).const_mul (2 * π)))
  simpa [Function.comp_def, map_smul] using h

/-- A smooth family of links of period `2π` as a moving link of period one. -/
def ofLinks : CurveFamily where
  numComponents := n
  plane i q := coordPairL (vertProj (Φ q.1 i (2 * π * q.2)))
  height i q := Φ q.1 i (2 * π * q.2) 2
  contDiff_plane i :=
    coordPairL.contDiff.comp ((contDiff_vertProj_links hΦ i).comp contDiff_double)
  contDiff_height i := (contDiff_euclidean.1 (hΦ i) 2).comp contDiff_double
  periodic_plane i u t := by
    show coordPairL (vertProj (Φ u i (2 * π * (t + 1)))) = _
    rw [mul_add, mul_one, (Φ u).periodic i]
  periodic_height i u t := by
    show Φ u i (2 * π * (t + 1)) 2 = _
    rw [mul_add, mul_one, (Φ u).periodic i]
  injective u _ i j s t hp hz := (Φ u).toPeriodOne.eq_imp i j s t (by
    have h := Diagram.coordPairL_injective hp
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp only [Knot.Link.toPeriodOne_curve]
    ext k
    fin_cases k
    exacts [by simpa [vertProj] using h0, by simpa [vertProj] using h1, hz])
  immersed u _ i t := by
    by_contra! h
    have hd := ((Φ u).toPeriodOne.smooth i).differentiable (by simp) t
    have hk : ∀ k : Fin 3, HasDerivAt (fun x => Φ u i (2 * π * x) k)
        (deriv ((Φ u).toPeriodOne.curve i) t k) t := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
    have hp := Canon.hasDerivAt_param (f := fun q : ℝ × ℝ =>
        coordPairL (vertProj (Φ q.1 i (2 * π * q.2)))) (τ := u) (t := t)
      ((coordPairL.contDiff.comp ((contDiff_vertProj_links hΦ i).comp
        contDiff_double)).differentiable (by simp) _)
    have hh := Canon.hasDerivAt_param (f := fun q : ℝ × ℝ => Φ q.1 i (2 * π * q.2) 2)
      (τ := u) (t := t)
      (((contDiff_euclidean.1 (hΦ i) 2).comp contDiff_double).differentiable (by simp) _)
    have hv := hp.unique (f := fun x => coordPairL (vertProj (Φ u i (2 * π * x)))) (by
      simpa [vertProj] using (hk 0).prodMk (hk 1))
    refine (Φ u).toPeriodOne.deriv_ne_zero i t ?_
    ext k
    fin_cases k
    exacts [(congrArg Prod.fst (hv.symm.trans h.1)), (congrArg Prod.snd (hv.symm.trans h.1)),
      (hh.unique (hk 2)).symm.trans h.2]

/-- The curve family is the family read with period one. -/
theorem link_ofLinks {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (ofLinks hΦ).link hu = (Φ u).toPeriodOne :=
  Link.eq_of_curve rfl fun i t => by
    ext k
    fin_cases k <;> simp [link, ofLinks, vertProj] <;> rfl

/-- The velocity in the parameter of the curve family. -/
theorem partialParam_ofLinks (i : Fin n) (u t : ℝ) :
    partialParam ((ofLinks hΦ).plane i) (u, t) =
      (2 * π) • coordPairL (deriv (fun x => vertProj (Φ u i x)) (2 * π * t)) :=
  ((ofLinks hΦ).hasDerivAt_plane i u t).unique (hasDerivAt_planeOfLinks hΦ i u t)

/-- The velocity in time of the curve family. -/
theorem partialTime_ofLinks (i : Fin n) (u t : ℝ) :
    partialTime ((ofLinks hΦ).plane i) (u, t) =
      coordPairL (deriv (fun v => vertProj (Φ v i (2 * π * t))) u) := by
  have h1 := hasDerivAt_along (f := (ofLinks hΦ).plane i) (hasDerivAt_const u t)
    (((ofLinks hΦ).contDiff_plane i).differentiable (by simp) _)
  rw [zero_smul, add_zero] at h1
  refine h1.unique ?_
  have hd : DifferentiableAt ℝ (fun v => vertProj (Φ v i (2 * π * t))) u :=
    ((contDiff_vertProj_links hΦ i).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp) u
  exact coordPairL.hasFDerivAt.comp_hasDerivAt u hd.hasDerivAt

/-- The acceleration in the parameter of the curve family. -/
theorem partialParam_partialParam_ofLinks (i : Fin n) (u t : ℝ) :
    partialParam (partialParam ((ofLinks hΦ).plane i)) (u, t) =
      (2 * π * (2 * π)) •
        coordPairL (deriv (deriv fun x => vertProj (Φ u i x)) (2 * π * t)) := by
  refine (hasDerivAt_param ((contDiff_partialParam ((ofLinks hΦ).contDiff_plane i)).differentiable
    (by simp) (u, t))).unique ?_
  have hd : DifferentiableAt ℝ (deriv fun x => vertProj (Φ u i x)) (2 * π * t) :=
    ((contDiff_infty_iff_deriv.1 ((contDiff_vertProj_links hΦ i).comp
      (contDiff_const.prodMk contDiff_id))).2.differentiable (by simp)) _
  have h := (coordPairL.hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.scomp (g₁ := deriv fun x => vertProj (Φ u i x)) t hd.hasDerivAt
      ((hasDerivAt_id t).const_mul (2 * π)))).const_smul (2 * π)
  simp only [mul_one, map_smul, smul_smul] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => partialParam_ofLinks hΦ i u x)

theorem plane_ofLinks_eq_iff {i j : Fin n} {u s t : ℝ} :
    (ofLinks hΦ).plane i (u, s) = (ofLinks hΦ).plane j (u, t) ↔
      vertProj (Φ u i (2 * π * s)) = vertProj (Φ u j (2 * π * t)) :=
  Diagram.coordPairL_injective.eq_iff

omit hΦ in
theorem sameParam_iff_two_pi {p q : Fin n × ℝ} :
    SameParam p q ↔ Diagram.SameParam p.1 q.1 (2 * π * p.2) (2 * π * q.2) := by
  rw [Diagram.sameParam_two_pi_mul_iff_add]
  refine and_congr_right fun _ => ⟨fun ⟨k, hk⟩ => ⟨-k, by push_cast; linarith⟩,
    fun ⟨k, hk⟩ => ⟨-k, by push_cast; linarith⟩⟩

theorem isMeeting_ofLinks_iff {u : ℝ} (p q : Fin n × ℝ) :
    (ofLinks hΦ).IsMeeting u p q ↔
      vertProj (Φ u p.1 (2 * π * p.2)) = vertProj (Φ u q.1 (2 * π * q.2)) ∧
        ¬ Diagram.SameParam p.1 q.1 (2 * π * p.2) (2 * π * q.2) :=
  and_congr (plane_ofLinks_eq_iff hΦ) (not_congr sameParam_iff_two_pi)

/-- The cross product of velocities is a positive multiple of their determinant. -/
theorem cross_ofLinks (u : ℝ) (p q : Fin n × ℝ) :
    (ofLinks hΦ).cross u p q = 2 * π * (2 * π) *
      planeDet (deriv (fun x => vertProj (Φ u p.1 x)) (2 * π * p.2))
        (deriv (fun x => vertProj (Φ u q.1 x)) (2 * π * q.2)) := by
  simp only [cross]
  rw [partialParam_ofLinks hΦ, partialParam_ofLinks hΦ, Diagram.planeCross_smul_coordPairL]

omit hΦ in
/-- The parameter of period one of a parameter of period `2π`. -/
theorem two_pi_mul_div (s : ℝ) : 2 * π * (s / (2 * π)) = s :=
  mul_div_cancel₀ s (by positivity)

/-- The derivative along a line of a moving projected point. -/
theorem fderiv_vertProj_links (i : Fin n) (u s du ds : ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => vertProj (Φ q.1 i q.2)) (u, s) (du, ds) =
      du • deriv (fun v => vertProj (Φ v i s)) u + ds • deriv (fun x => vertProj (Φ u i x)) s := by
  have hd := (contDiff_vertProj_links hΦ i).differentiable (by simp) (u, s)
  have h2 := hasDerivAt_param hd
  have h1 := hasDerivAt_along (hasDerivAt_const u s) hd
  rw [zero_smul, add_zero] at h1
  rw [fderiv_apply_eq, h1.deriv, h2.deriv]

/-- **A nondegenerate triple point of the projections is one of the curve family.** -/
theorem isTripleAt_ofLinks {e : ℝ} {i j k : Fin n} {s t r : ℝ}
    (h : Diagram.IsTripleTime (fun u l x => vertProj (Φ u l x)) e i j k s t r)
    (hij : Φ e j t 2 < Φ e i s 2) (hjk : Φ e k r 2 < Φ e j t 2) :
    (ofLinks hΦ).IsTripleAt e (i, s / (2 * π)) (j, t / (2 * π)) (k, r / (2 * π)) := by
  have hm : ∀ {a b : Fin n} {x y : ℝ}, vertProj (Φ e a x) = vertProj (Φ e b y) →
      ¬ Diagram.SameParam a b x y →
      (ofLinks hΦ).IsMeeting e (a, x / (2 * π)) (b, y / (2 * π)) := fun h1 h2 =>
    (isMeeting_ofLinks_iff hΦ (_, _) (_, _)).2
      (by simpa only [two_pi_mul_div] using ⟨h1, h2⟩)
  have hs : ∀ {a : Fin n} {x : ℝ} {q : Fin n × ℝ}, Diagram.SameParam a q.1 x (2 * π * q.2) →
      SameParam (a, x / (2 * π)) q := fun h =>
    sameParam_iff_two_pi.2 (by simpa only [two_pi_mul_div] using h)
  refine
    { immersed := fun l x => (partialParam_ofLinks hΦ l e x).trans_ne (smul_ne_zero (by positivity)
        ((map_ne_zero_iff _ Diagram.coordPairL_injective).2 (h.deriv_ne_zero _ _)))
      cross_ne := fun p q hpq => by
        obtain ⟨he, hne⟩ := (isMeeting_ofLinks_iff hΦ p q).1 hpq
        exact (cross_ofLinks hΦ e p q).trans_ne
          (mul_ne_zero (by positivity) (h.transversal _ _ _ _ he hne))
      isMeeting_top_middle := hm h.eq₁₂ h.not_sameParam₁₂
      isMeeting_top_bottom := hm (h.eq₁₂.trans h.eq₂₃) h.not_sameParam₁₃
      isMeeting_middle_bottom := hm h.eq₂₃ h.not_sameParam₂₃
      middle_lt_top := by simpa [ofLinks, two_pi_mul_div] using hij
      bottom_lt_middle := by simpa [ofLinks, two_pi_mul_div] using hjk
      sameParam := fun p q r' hpq hpr hne => ?_
      sameParam_of_isMeeting := fun q hq => ?_
      speed_ne := ?_ }
  · obtain ⟨e1, h1⟩ := (isMeeting_ofLinks_iff hΦ p q).1 hpq
    obtain ⟨e2, h2⟩ := (isMeeting_ofLinks_iff hΦ p r').1 hpr
    have hqr : ¬ Diagram.SameParam q.1 r'.1 (2 * π * q.2) (2 * π * r'.2) := fun h' =>
      hne (sameParam_iff_two_pi.2 h')
    rcases h.sameParam_of_eq _ _ (h.eq_of_triple p.1 q.1 r'.1 _ _ _ e1 (e1.symm.trans e2) h1 hqr
      h2) with h' | h' | h'
    exacts [.inl (hs h'), .inr (.inl (hs h')), .inr (.inr (hs h'))]
  · obtain ⟨e1, h1⟩ := (isMeeting_ofLinks_iff hΦ _ q).1 hq
    simp only [two_pi_mul_div] at e1 h1
    rcases h.sameParam_of_eq _ _ e1.symm with h' | h' | h'
    exacts [absurd h' h1, .inl (hs h'), .inr (hs h')]
  · rintro ⟨α, β, γ, e1, e2⟩
    rw [partialTime_ofLinks hΦ, partialTime_ofLinks hΦ, partialParam_ofLinks hΦ,
      partialParam_ofLinks hΦ, two_pi_mul_div, two_pi_mul_div, smul_smul, smul_smul,
      ← map_smul, ← map_smul, ← map_add, ← map_add] at e1
    rw [partialTime_ofLinks hΦ, partialTime_ofLinks hΦ, partialParam_ofLinks hΦ,
      partialParam_ofLinks hΦ, two_pi_mul_div, two_pi_mul_div, smul_smul, smul_smul,
      ← map_smul, ← map_smul, ← map_add, ← map_add] at e2
    replace e1 := Diagram.coordPairL_injective e1
    replace e2 := Diagram.coordPairL_injective e2
    let x₀ : ℝ × ℝ × ℝ × ℝ := (e, s, t, r)
    have hc : ∀ (l : Fin n) (g : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ),
        HasFDerivAt (fun x => vertProj (Φ (g x).1 l (g x).2))
          ((fderiv ℝ (fun q : ℝ × ℝ => vertProj (Φ q.1 l q.2)) (g x₀)).comp g) x₀ := fun l g =>
      (((contDiff_vertProj_links hΦ l).differentiable (by simp) _).hasFDerivAt).comp x₀
        g.hasFDerivAt
    let F₁ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)
    let S₁ := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)
    let gi := F₁.prod ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp S₁)
    let gj := F₁.prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp S₁))
    let gk := F₁.prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp S₁))
    have hfd : fderiv ℝ (fun x : ℝ × ℝ × ℝ × ℝ => (vertProj (Φ x.1 i x.2.1) -
        vertProj (Φ x.1 j x.2.2.1), vertProj (Φ x.1 j x.2.2.1) - vertProj (Φ x.1 k x.2.2.2)))
        x₀ = _ :=
      (((hc i gi).fun_sub (hc j gj)).prodMk ((hc j gj).fun_sub (hc k gk))).fderiv
    have hz := h.injective_fderiv.eq_iff' (map_zero _) (a := (1, α * (2 * π), β * (2 * π),
      γ * (2 * π)))
    rw [hfd] at hz
    refine one_ne_zero (congrArg Prod.fst (hz.1 ?_))
    refine Prod.ext ?_ ?_
    · simp only [gi, gj, F₁, S₁, x₀, ContinuousLinearMap.prod_apply, sub_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        fderiv_vertProj_links hΦ, one_smul, Prod.fst_zero]
      rw [sub_eq_zero]
      exact e1
    · simp only [gj, gk, F₁, S₁, x₀, ContinuousLinearMap.prod_apply, sub_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        fderiv_vertProj_links hΦ, one_smul, Prod.snd_zero]
      rw [sub_eq_zero]
      exact e1.symm.trans e2

/-- **A nondegenerate tangency of the projections is one of the curve family.** -/
theorem isTangencyAt_ofLinks {e : ℝ} {i j : Fin n} {s t : ℝ}
    (h : Diagram.IsTangencyTime (fun u l x => vertProj (Φ u l x)) e i j s t) :
    (ofLinks hΦ).IsTangencyAt e (i, s / (2 * π)) (j, t / (2 * π)) := by
  have hs : ∀ {a : Fin n} {x : ℝ} {q : Fin n × ℝ}, Diagram.SameParam a q.1 x (2 * π * q.2) →
      SameParam (a, x / (2 * π)) q := fun h =>
    sameParam_iff_two_pi.2 (by simpa only [two_pi_mul_div] using h)
  set vi := deriv (fun x => vertProj (Φ e i x)) s with hvi
  set vj := deriv (fun x => vertProj (Φ e j x)) t with hvj
  set ai := deriv (deriv fun x => vertProj (Φ e i x)) s with hai
  set aj := deriv (deriv fun x => vertProj (Φ e j x)) t with haj
  have hvj0 : vj ≠ 0 := h.deriv_ne_zero j t
  let N : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun x =>
    (vertProj (Φ x.1 i x.2.1) - vertProj (Φ x.1 j x.2.2),
      planeDet (deriv (fun y => vertProj (Φ x.1 i y)) x.2.1)
        (deriv (fun y => vertProj (Φ x.1 j y)) x.2.2))
  have hN : ContDiff ℝ ∞ N := by
    have hv : ∀ l, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
        deriv (fun y => vertProj (Φ q.1 l y)) q.2 := fun l => by
      have := contDiff_partialParam (contDiff_vertProj_links hΦ l)
      convert this using 1
      funext q
      exact (hasDerivAt_param
        ((contDiff_vertProj_links hΦ l).differentiable (by simp) (q.1, q.2))).deriv
    have p1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => (x.1, x.2.1) :=
      contDiff_fst.prodMk contDiff_snd.fst
    have p2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => (x.1, x.2.2) :=
      contDiff_fst.prodMk contDiff_snd.snd
    have a := contDiff_euclidean.1 ((hv i).comp p1)
    have b := contDiff_euclidean.1 ((hv j).comp p2)
    exact (((contDiff_vertProj_links hΦ i).comp p1).sub
      ((contDiff_vertProj_links hΦ j).comp p2)).prodMk
      (((a 0).mul (b 1)).sub ((a 1).mul (b 0)))
  have hker : ∀ v, fderiv ℝ N (e, s, t) v = 0 → v = 0 := fun v hv =>
    h.injective_fderiv (hv.trans (map_zero _).symm)
  -- the first component of the derivative and the second along the parameters
  have hfst : ∀ du ds dt : ℝ, (fderiv ℝ N (e, s, t) (du, ds, dt)).1 =
      du • (deriv (fun v => vertProj (Φ v i s)) e - deriv (fun v => vertProj (Φ v j t)) e) +
        (ds • vi - dt • vj) := fun du ds dt => by
    have hd : ∀ (l : Fin n) (g : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ),
        HasFDerivAt (fun x => vertProj (Φ (g x).1 l (g x).2))
          ((fderiv ℝ (fun q : ℝ × ℝ => vertProj (Φ q.1 l q.2)) (g (e, s, t))).comp g) (e, s, t) :=
      fun l g => (((contDiff_vertProj_links hΦ l).differentiable (by simp) _).hasFDerivAt).comp _
        g.hasFDerivAt
    let F₁ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    let S₁ := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
    have h1' : HasFDerivAt (fun x => (N x).1)
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp (fderiv ℝ N (e, s, t)))
        (e, s, t) :=
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt.comp _
        (hN.differentiable (by simp) _).hasFDerivAt
    have h1 := HasFDerivAt.unique (f := fun x => (N x).1)
      ((hd i (F₁.prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp S₁))).fun_sub
      (hd j (F₁.prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp S₁)))) h1'
    have h2 := congrArg (fun f : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => f (du, ds, dt)) h1
    simp only [F₁, S₁, ContinuousLinearMap.prod_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', fderiv_vertProj_links hΦ] at h2
    rw [← h2, smul_sub, hvi, hvj]
    abel
  have hsnd : ∀ ds dt : ℝ, (fderiv ℝ N (e, s, t) (0, ds, dt)).2 =
      ds * planeDet ai vj + dt * planeDet vi aj := fun ds dt => by
    have hl : HasDerivAt (fun x : ℝ => (e, s + x * ds, t + x * dt)) (0, ds, dt) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) e).prodMk
        ((((hasDerivAt_id (0 : ℝ)).mul_const ds).const_add s).prodMk
          (((hasDerivAt_id (0 : ℝ)).mul_const dt).const_add t))
    have h1 : HasDerivAt (fun x : ℝ => N (e, s + x * ds, t + x * dt))
        (fderiv ℝ N (e, s, t) (0, ds, dt)) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := N) (f := fun x : ℝ => (e, s + x * ds, t + x * dt)) 0
        (by simpa using (hN.differentiable (by simp) (e, s, t)).hasFDerivAt) hl
    have h2 := hasFDerivAt_snd.comp_hasDerivAt (0 : ℝ) h1
    have hd2 : ∀ (l : Fin n) (x₀ d : ℝ), HasDerivAt
        (fun x : ℝ => deriv (fun y => vertProj (Φ e l y)) (x₀ + x * d))
        (d • deriv (deriv fun y => vertProj (Φ e l y)) x₀) 0 := fun l x₀ d => by
      have hd : DifferentiableAt ℝ (deriv fun y => vertProj (Φ e l y)) x₀ :=
        ((contDiff_infty_iff_deriv.1 ((contDiff_vertProj_links hΦ l).comp
          (contDiff_const.prodMk contDiff_id))).2.differentiable (by simp)) _
      exact HasDerivAt.scomp (g₁ := deriv fun y => vertProj (Φ e l y)) 0
        (by simpa using hd.hasDerivAt)
        (((hasDerivAt_id (0 : ℝ)).mul_const d).const_add x₀ |>.congr_deriv (one_mul d))
    have hc : ∀ k : Fin 2, ∀ {g : ℝ → EuclideanSpace ℝ (Fin 2)} {g'}, HasDerivAt g g' 0 →
        HasDerivAt (fun x => g x k) (g' k) 0 := fun k _ _ hg =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt 0 hg
    have h3 := (((hc 0 (hd2 i s ds)).fun_mul (hc 1 (hd2 j t dt))).fun_sub
      ((hc 1 (hd2 i s ds)).fun_mul (hc 0 (hd2 j t dt))))
    simp only [Function.comp_def, N, planeDet] at h2
    rw [show (fderiv ℝ N (e, s, t) (0, ds, dt)).2 = _ from h2.unique h3]
    simp [planeDet, hvi, hvj, hai, haj]
    ring
  have hpar : ∀ c : ℝ, vi = c • vj → planeDet ai vj + c * planeDet vi aj ≠ 0 := fun c hc hz => by
    have := hker (0, 1, c) (Prod.ext (by rw [hfst, hc]; simp) (by rw [hsnd, one_mul]; exact hz))
    simp at this
  have hdet : ∀ {v w : EuclideanSpace ℝ (Fin 2)}, v ≠ 0 → planeDet v w = 0 →
      ∃ c : ℝ, w = c • v := fun {v w} hv hz => by
    simp only [planeDet] at hz
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 => hv (by ext k; fin_cases k <;> assumption)
      refine ⟨w 1 / v 1, ?_⟩
      ext k
      fin_cases k
      · have : w 0 = 0 := by
          rw [h0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hz
          exact hz.resolve_left h1
        simp [this, h0]
      · simp [h1]
    · refine ⟨w 0 / v 0, ?_⟩
      ext k
      fin_cases k
      · simp [h0]
      · simp only [PiLp.smul_apply, smul_eq_mul, Fin.mk_one]
        field_simp
        linarith
  refine
    { immersed := fun l x => (partialParam_ofLinks hΦ l e x).trans_ne (smul_ne_zero (by positivity)
        ((map_ne_zero_iff _ Diagram.coordPairL_injective).2 (h.deriv_ne_zero _ _)))
      isMeeting := (isMeeting_ofLinks_iff hΦ (_, _) (_, _)).2
        (by simpa only [two_pi_mul_div] using ⟨h.eq, h.not_sameParam⟩)
      cross_eq_zero := (cross_ofLinks hΦ e (_, _) (_, _)).trans (by
        simp only [two_pi_mul_div]
        rw [h.planeDet_eq_zero, mul_zero])
      sameParam := fun p q hpq hx => ?_
      curvature_ne := fun c hc hz => ?_
      speed_ne := fun hz => ?_
      noTriple := fun p q r hpq hpr => ?_ }
  · obtain ⟨he, hne⟩ := (isMeeting_ofLinks_iff hΦ p q).1 hpq
    replace hx := (cross_ofLinks hΦ e p q).symm.trans hx
    rw [mul_eq_zero, or_iff_right (by positivity)] at hx
    exact (h.sameParam_of_planeDet_eq_zero _ _ _ _ he hne hx).imp (And.imp hs hs) (And.imp hs hs)
  · rw [partialParam_ofLinks hΦ, partialParam_ofLinks hΦ, two_pi_mul_div, two_pi_mul_div,
      smul_comm c (2 * π), ← map_smul coordPairL c] at hc
    have hvc : vi = c • vj := Diagram.coordPairL_injective
      (smul_right_injective (ℝ × ℝ) (by positivity : (2 * π : ℝ) ≠ 0) hc)
    refine hpar c hvc ?_
    rw [partialParam_ofLinks hΦ, partialParam_partialParam_ofLinks hΦ,
      partialParam_partialParam_ofLinks hΦ, two_pi_mul_div, two_pi_mul_div,
      smul_comm (c ^ 2), ← smul_sub, ← map_smul coordPairL (c ^ 2), ← map_sub,
      Diagram.planeCross_smul_coordPairL, mul_eq_zero, or_iff_right (by positivity)] at hz
    rw [hvc, ← neg_eq_zero, ← hz]
    simp only [planeDet, hvj, hai, haj, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · rw [partialParam_ofLinks hΦ, partialTime_ofLinks hΦ, partialTime_ofLinks hΦ,
      two_pi_mul_div, two_pi_mul_div, ← map_sub,
      ← one_smul ℝ (coordPairL (_ - _)), Diagram.planeCross_smul_coordPairL, mul_eq_zero,
      or_iff_right (by positivity)] at hz
    obtain ⟨lam, hlam⟩ := hdet hvj0 hz
    obtain ⟨c, hc⟩ := hdet hvj0 (w := vi) (by
      have := h.planeDet_eq_zero
      simp only [planeDet, hvi, hvj] at this ⊢
      linarith)
    set L := fderiv ℝ N (e, s, t)
    set q := (L (1, 0, lam)).2
    set P := planeDet ai vj + c * planeDet vi aj
    have hP : P ≠ 0 := hpar c hc
    have h2 : L (0, 1, c) = (0, P) :=
      Prod.ext (by rw [hfst, hc]; simp) (by rw [hsnd, one_mul])
    have h1 : L (1, 0, lam) = (0, q) := Prod.ext (by rw [hfst, hlam]; simp) rfl
    have h0 : L ((1, 0, lam) + (-q / P) • ((0, 1, c) : ℝ × ℝ × ℝ)) = 0 := by
      rw [map_add, map_smul, h1, h2]
      simp [hP]
    simpa using congrArg Prod.fst (hker _ h0)
  · obtain ⟨e1, h1⟩ := (isMeeting_ofLinks_iff hΦ p q).1 hpq
    obtain ⟨e2, h2⟩ := (isMeeting_ofLinks_iff hΦ p r).1 hpr
    rcases h.no_triple _ _ _ _ _ _ e1.symm e2 with h' | h' | h'
    · exact absurd (sameParam_iff_two_pi.2 h').symm hpq.2
    · exact absurd h' h2
    · exact sameParam_iff_two_pi.2 h'

end CurveFamily

end Canon

end
