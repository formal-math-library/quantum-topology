import Canon.Lemmas.CassonGordon.SliceExterior.CircleFamily
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Extending a homeomorphism over a circle

Let `X` and `X'` be compact Hausdorff spaces, `τ` a tube about a circle in `X` and `c` a circle in
`X'`.  A homeomorphism `h` of the complements of the circles whose values in polar coordinates of
`τ` extend continuously to radius zero, with limit `c (V u v)` at the angles `(u, v)`, becomes
extendable after composition with a map homotopic to the identity that straightens `V` inside the
tube; so `X` and `X'` are homeomorphic, compatibly with `h` up to homotopy.

## Main results

* `CassonGordon.exists_homeomorph_polarRegluing`: the homeomorphism.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace CassonGordon

variable {X X' : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [TopologicalSpace X']
  [T2Space X']

/-- The core of a tube. -/
abbrev tubeCore (τ : C(ℂ × Circle, X)) : Set X := range fun v => τ (0, v)

/-- Polar coordinates of the solid torus. -/
def polarTube : C(I × Circle × Circle, closedBall (0 : ℂ) 1 × Circle) :=
  ⟨fun q => (⟨(q.1 : ℝ) • (q.2.1 : ℂ), by
      simp [Circle.norm_coe, abs_of_nonneg q.1.2.1, q.1.2.2]⟩, q.2.2), by fun_prop⟩

/-- Polar coordinates cover the solid torus. -/
theorem surjective_polarTube : Function.Surjective polarTube := by
  rintro ⟨⟨z, hz⟩, v⟩
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
  refine ⟨(⟨‖z‖, norm_nonneg z, hz1⟩, Circle.exp (Complex.arg z), v),
    Prod.ext (Subtype.ext ?_) rfl⟩
  simp [polarTube, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

/-- The radius and direction of a point of the solid torus off its axis. -/
theorem exists_polarTube_eq {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ ≤ 1) :
    ∃ (s : I) (u : Circle), 0 < (s : ℝ) ∧ (s : ℝ) • (u : ℂ) = z :=
  ⟨⟨‖z‖, norm_nonneg z, hz⟩, Circle.exp (Complex.arg z), norm_pos_iff.2 hz0,
    by simp [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩

/-- Radius and direction are determined. -/
theorem eq_of_smul_eq {s s' : I} {u u' : Circle} (hs : 0 < (s : ℝ))
    (h : (s : ℝ) • (u : ℂ) = (s' : ℝ) • (u' : ℂ)) : s = s' ∧ u = u' := by
  have h1 := congrArg norm h
  rw [norm_smul, norm_smul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
    Real.norm_of_nonneg s.2.1, Real.norm_of_nonneg s'.2.1] at h1
  rw [← h1] at h
  exact ⟨Subtype.ext h1, Circle.coe_injective (smul_right_injective ℂ hs.ne' h)⟩

open scoped Classical in
/-- **Extension over the circle.** -/
theorem exists_homeomorph_polarRegluing {τ : C(ℂ × Circle, X)} (hτ : IsOpenEmbedding τ)
    {c : C(Circle, X')} (hc : Function.Injective c)
    (h : ↥(tubeCore τ)ᶜ ≃ₜ ↥(range c)ᶜ) (Q : C(I × Circle × Circle, X'))
    (hQ : ∀ (s : I) (u v : Circle), 0 < (s : ℝ) → ∀ x : ↥(tubeCore τ)ᶜ,
      (x : X) = τ ((s : ℝ) • (u : ℂ), v) → Q (s, u, v) = h x)
    (V : C(Circle × Circle, Circle)) (hV : ∀ u, Function.Injective fun v => V (u, v))
    (ℓ : C(Circle, ℝ)) (hℓ : ∀ u, Circle.exp (ℓ u) = V (u, 1))
    (hQ0 : ∀ u v, Q (0, u, v) = c (V (u, v))) :
    ∃ H : X ≃ₜ X',
      ((H : C(X, X')).comp ⟨Subtype.val, continuous_subtype_val (p := fun x => x ∈ (tubeCore τ)ᶜ)⟩
        ).Homotopic ⟨fun x => (h x : X'), continuous_subtype_val.comp h.continuous⟩ := by
  obtain ⟨A, hA, hA1, hV1, hA0⟩ := exists_circleFamily_straightening V hV ℓ hℓ
  have hmemS : ∀ {z : ℂ} {v : Circle}, z ≠ 0 → τ (z, v) ∈ (tubeCore τ)ᶜ := fun hz ⟨v', hv'⟩ =>
    hz (congrArg Prod.fst (hτ.injective hv')).symm
  have hne : ∀ {s : I} (u : Circle), 0 < (s : ℝ) → (s : ℝ) • (u : ℂ) ≠ 0 := fun u hs =>
    smul_ne_zero hs.ne' (Circle.coe_ne_zero u)
  let K : Set X := τ '' (closedBall (0 : ℂ) 1 ×ˢ univ)
  have hK : IsClosed K :=
    (((isCompact_closedBall _ _).prod isCompact_univ).image τ.continuous).isClosed
  let K' : Set X := (τ '' (ball (0 : ℂ) 1 ×ˢ univ))ᶜ
  have hK' : IsClosed K' := (hτ.isOpenMap _ (isOpen_ball.prod isOpen_univ)).isClosed_compl
  -- the straightening of the complement, at every time
  have hpol : ∀ x : ↥(tubeCore τ)ᶜ, (x : X) ∈ K → ∃ (s : I) (u v : Circle),
      0 < (s : ℝ) ∧ τ ((s : ℝ) • (u : ℂ), v) = x := by
    rintro x ⟨⟨z, v⟩, ⟨hz, -⟩, hx⟩
    obtain ⟨s, u, hs, rfl⟩ := exists_polarTube_eq
      (fun h0 => x.2 ⟨v, (congrArg (fun w => τ (w, v)) h0.symm).trans hx⟩)
      (mem_closedBall_zero_iff.1 hz)
    exact ⟨s, u, v, hs, hx⟩
  choose rad dir ang hrad hval using hpol
  let P : I × ↥(tubeCore τ)ᶜ → ↥(tubeCore τ)ᶜ := fun q =>
    if hx : (q.2 : X) ∈ K then
      ⟨τ ((rad q.2 hx : ℝ) • (dir q.2 hx : ℂ), A (max q.1 (rad q.2 hx), dir q.2 hx, ang q.2 hx)),
        hmemS (hne _ (hrad q.2 hx))⟩
    else q.2
  have hPval : ∀ (t s : I) (u v : Circle) (x : ↥(tubeCore τ)ᶜ), 0 < (s : ℝ) →
      τ ((s : ℝ) • (u : ℂ), v) = x → (P (t, x) : X) = τ ((s : ℝ) • (u : ℂ), A (max t s, u, v)) := by
    intro t s u v x hs hx
    have hxK : (x : X) ∈ K := ⟨_, ⟨mem_closedBall_zero_iff.2 (by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg s.2.1]; exact s.2.2),
      mem_univ _⟩, hx⟩
    simp only [P, dif_pos hxK]
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hτ.injective ((hval x hxK).trans hx.symm))
    obtain ⟨e1, e2⟩ := eq_of_smul_eq (hrad x hxK) h1
    rw [e1, e2, show ang x hxK = v from h2]
  have hPid : ∀ (t : I) (x : ↥(tubeCore τ)ᶜ), (x : X) ∈ K' → P (t, x) = x := by
    intro t x hx
    by_cases hxK : (x : X) ∈ K
    · obtain hs := hval x hxK
      have h1 : rad x hxK = 1 := by
        by_contra hne1
        refine hx ⟨_, ⟨mem_ball_zero_iff.2 ?_, mem_univ _⟩, hs⟩
        rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (rad x hxK).2.1]
        exact lt_of_le_of_ne (rad x hxK).2.2 fun h1 => hne1 (Subtype.ext h1)
      refine Subtype.ext ((hPval t _ _ _ x (hrad x hxK) hs).trans ?_)
      rw [h1, max_eq_right (show t ≤ (1 : I) from t.2.2), hA1]
      rw [h1] at hs
      exact hs
    · exact dif_neg hxK
  have hPc : Continuous P := by
    rw [← continuousOn_univ]
    have hcover : (univ : Set (I × ↥(tubeCore τ)ᶜ)) =
        {q | (q.2 : X) ∈ K} ∪ {q | (q.2 : X) ∈ K'} := by
      refine (eq_univ_of_forall fun q => ?_).symm
      by_cases hq : (q.2 : X) ∈ τ '' (ball (0 : ℂ) 1 ×ˢ univ)
      · exact Or.inl (image_mono (prod_mono_left ball_subset_closedBall) hq)
      · exact Or.inr hq
    rw [hcover]
    refine ContinuousOn.union_of_isClosed ?_
      (continuousOn_snd.congr fun q hq => hPid q.1 q.2 hq)
      (hK.preimage (by fun_prop)) (hK'.preimage (by fun_prop))
    -- on the closed tube, through the coordinates
    rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
    let D := {q : I × ↥(tubeCore τ)ᶜ | (q.2 : X) ∈ K}
    let e := hτ.isEmbedding.toHomeomorph
    let co : D → ℂ × Circle := fun q => e.symm ⟨q.1.2, image_subset_range _ _ q.2⟩
    have hco : Continuous co := e.symm.continuous.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
    have hcoe : ∀ q : D, τ (co q) = q.1.2 := fun q =>
      congrArg Subtype.val (e.apply_symm_apply ⟨q.1.2, _⟩)
    have hco0 : ∀ q : D, (co q).1 ≠ 0 := fun q h0 => q.1.2.2 ⟨(co q).2, by
      rw [← hcoe q, show co q = (0, (co q).2) from Prod.ext h0 rfl]⟩
    have hco1 : ∀ q : D, ‖(co q).1‖ ≤ 1 := fun q => by
      obtain ⟨p, hp, hpq⟩ := q.2
      rw [← hτ.injective (hpq.trans (hcoe q).symm)]
      exact mem_closedBall_zero_iff.1 hp.1
    let sOf : D → I := fun q => ⟨‖(co q).1‖, norm_nonneg _, hco1 q⟩
    let uOf : D → Circle := fun q => ⟨(co q).1 / (‖(co q).1‖ : ℂ), by
      simp [Submonoid.unitSphere, hco0 q]⟩
    have huOf : Continuous uOf := ((hco.fst.div (Complex.continuous_ofReal.comp hco.fst.norm)
      fun q => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hco0 q))).subtype_mk _)
    have hsOf : Continuous sOf := hco.fst.norm.subtype_mk _
    refine (τ.continuous.comp (hco.fst.prodMk (A.continuous.comp
      (((continuous_fst.comp continuous_subtype_val).max hsOf).prodMk
        (huOf.prodMk hco.snd))))).congr fun q => ?_
    have hz : (sOf q : ℝ) • (uOf q : ℂ) = (co q).1 := by
      rw [Complex.real_smul]
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hco0 q)))
    have hq := hPval q.1.1 (sOf q) (uOf q) (co q).2 q.1.2 (norm_pos_iff.2 (hco0 q))
      (by rw [hz]; exact hcoe q)
    rw [hz] at hq
    exact hq.symm
  have hPbij : Function.Bijective fun x => P (0, x) := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · dsimp only at hxy
      by_cases hx : (x : X) ∈ K <;> by_cases hy : (y : X) ∈ K
      · have e1 := congrArg Subtype.val hxy
        rw [hPval 0 _ _ _ x (hrad x hx) (hval x hx), hPval 0 _ _ _ y (hrad y hy) (hval y hy)] at e1
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hτ.injective e1)
        obtain ⟨es, eu⟩ := eq_of_smul_eq (hrad x hx) h1
        simp only [max_eq_right (show (0 : I) ≤ rad y hy from (rad y hy).2.1), es, eu] at h2
        refine Subtype.ext ((hval x hx).symm.trans (Eq.trans ?_ (hval y hy)))
        rw [es, eu, (hA _ _).1 h2]
      · refine absurd ?_ hy
        rw [show y = P (0, x) by rw [hxy]; simp [P, hy],
          hPval 0 _ _ _ x (hrad x hx) (hval x hx)]
        exact ⟨_, ⟨mem_closedBall_zero_iff.2 (by
          rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (rad x hx).2.1]
          exact (rad x hx).2.2), mem_univ _⟩, rfl⟩
      · refine absurd ?_ hx
        rw [show x = P (0, y) by rw [← hxy]; simp [P, hx],
          hPval 0 _ _ _ y (hrad y hy) (hval y hy)]
        exact ⟨_, ⟨mem_closedBall_zero_iff.2 (by
          rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (rad y hy).2.1]
          exact (rad y hy).2.2), mem_univ _⟩, rfl⟩
      · simpa [P, hx, hy] using hxy
    · by_cases hy : (y : X) ∈ K
      · obtain ⟨v, hv⟩ := (hA (rad y hy) (dir y hy)).2 (ang y hy)
        refine ⟨⟨τ ((rad y hy : ℝ) • (dir y hy : ℂ), v), hmemS (hne _ (hrad y hy))⟩,
          Subtype.ext ?_⟩
        dsimp only
        rw [hPval 0 _ _ v _ (hrad y hy) rfl,
          max_eq_right (show (0 : I) ≤ rad y hy from (rad y hy).2.1)]
        exact (congrArg (fun w => τ (_, w)) hv).trans (hval y hy)
      · exact ⟨y, dif_neg hy⟩
  -- the map of the compact spaces
  let H : X → X' := fun x =>
    if hx : x ∈ (tubeCore τ)ᶜ then (h (P (0, ⟨x, hx⟩)) : X')
    else c (V (1, if hex : ∃ v, τ (0, v) = x then hex.choose else 1))
  have hHS : ∀ x : ↥(tubeCore τ)ᶜ, H x = h (P (0, x)) := fun x => dif_pos x.2
  have hHcore : ∀ v, H (τ (0, v)) = c (V (1, v)) := fun v => by
    have hx : τ (0, v) ∉ (tubeCore τ)ᶜ := fun h => h ⟨v, rfl⟩
    have hex : ∃ w, τ (0, w) = τ (0, v) := ⟨v, rfl⟩
    simp only [H, dif_neg hx, dif_pos hex]
    exact congrArg (fun w => c (V (1, w))) (congrArg Prod.snd (hτ.injective hex.choose_spec) :)
  have hHc : Continuous H := by
    rw [← continuousOn_univ, show (univ : Set X) = K ∪ K' from (eq_univ_of_forall fun x => by
      by_cases hx : x ∈ τ '' (ball (0 : ℂ) 1 ×ˢ univ)
      · exact Or.inl (image_mono (prod_mono_left ball_subset_closedBall) hx)
      · exact Or.inr hx).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hK hK'
    · -- on the closed tube, through polar coordinates
      let j : closedBall (0 : ℂ) 1 × Circle → X := fun q => τ ((q.1 : ℂ), q.2)
      have hj : Continuous j := τ.continuous.comp (by fun_prop)
      have hje : IsClosedEmbedding j := hj.isClosedEmbedding fun q q' e => by
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hτ.injective e)
        exact Prod.ext (Subtype.ext e1) e2
      have hKj : K = range j := by
        ext x
        exact ⟨fun ⟨q, hq, hx⟩ => ⟨(⟨q.1, hq.1⟩, q.2), hx⟩,
          fun ⟨q, hx⟩ => ⟨(q.1, q.2), ⟨q.1.2, mem_univ _⟩, hx⟩⟩
      have hHj : Continuous fun q => H (j q) := by
        refine ((polarTube.continuous.isClosedMap.isQuotientMap polarTube.continuous
          surjective_polarTube).continuous_iff).2 ?_
        refine (Q.continuous.comp (continuous_fst.prodMk
          ((continuous_fst.comp continuous_snd).prodMk A.continuous))).congr fun q => ?_
        obtain ⟨s, u, v⟩ := q
        rcases s.2.1.eq_or_lt with hs | hs
        · have hs' : s = 0 := Subtype.ext hs.symm
          subst hs'
          change Q (0, u, A (0, u, v)) = H (τ ((((0 : I) : ℝ) • (u : ℂ)), v))
          rw [Set.Icc.coe_zero, zero_smul, hHcore, hQ0, hA0]
        · change Q (s, u, A (s, u, v)) = H (τ ((s : ℝ) • (u : ℂ), v))
          rw [hHS ⟨_, hmemS (hne u hs)⟩]
          refine hQ s u _ hs _ ?_
          rw [hPval 0 s u v ⟨_, hmemS (hne u hs)⟩ hs rfl,
            max_eq_right (show (0 : I) ≤ s from s.2.1)]
      rw [hKj, continuousOn_iff_continuous_domRestrict]
      exact (hHj.comp hje.isEmbedding.toHomeomorph.symm.continuous).congr fun x =>
        congrArg H (congrArg Subtype.val (hje.isEmbedding.toHomeomorph.apply_symm_apply x))
    · -- outside the tube nothing is moved
      have hsub : K' ⊆ (tubeCore τ)ᶜ := fun x hx ⟨v, hv⟩ =>
        hx ⟨_, ⟨mem_ball_self one_pos, mem_univ _⟩, hv⟩
      rw [continuousOn_iff_continuous_domRestrict]
      refine ((continuous_subtype_val.comp h.continuous).comp
        (continuous_inclusion hsub)).congr fun x => ?_
      change _ = H (x : X)
      rw [hHS ⟨x, hsub x.2⟩, hPid 0 ⟨x, hsub x.2⟩ x.2]
      rfl
  have hHbij : Function.Bijective H := by
    have hcore : ∀ x : X, x ∉ (tubeCore τ)ᶜ → ∃ v, τ (0, v) = x := fun x hx => not_not.1 hx
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · by_cases hx : x ∈ (tubeCore τ)ᶜ <;> by_cases hy : y ∈ (tubeCore τ)ᶜ
      · rw [hHS ⟨x, hx⟩, hHS ⟨y, hy⟩] at hxy
        exact congrArg Subtype.val (hPbij.1 (h.injective (Subtype.ext hxy)))
      · obtain ⟨v, rfl⟩ := hcore y hy
        rw [hHS ⟨x, hx⟩, hHcore] at hxy
        exact absurd ⟨_, hxy.symm⟩ (h (P (0, ⟨x, hx⟩))).2
      · obtain ⟨v, rfl⟩ := hcore x hx
        rw [hHS ⟨y, hy⟩, hHcore] at hxy
        exact absurd ⟨_, hxy⟩ (h (P (0, ⟨y, hy⟩))).2
      · obtain ⟨v, rfl⟩ := hcore x hx
        obtain ⟨w, rfl⟩ := hcore y hy
        rw [hHcore, hHcore] at hxy
        rw [hV1.1 (hc hxy)]
    · by_cases hy : y ∈ range c
      · obtain ⟨w, rfl⟩ := hy
        obtain ⟨v, rfl⟩ := hV1.2 w
        exact ⟨τ (0, v), hHcore v⟩
      · obtain ⟨x, hx⟩ := hPbij.2 (h.symm ⟨y, hy⟩)
        exact ⟨x, by rw [hHS, show P (0, x) = h.symm ⟨y, hy⟩ from hx, h.apply_symm_apply]⟩
  refine ⟨(show Continuous (Equiv.ofBijective H hHbij) from hHc).homeoOfEquivCompactToT2, ?_⟩
  refine ⟨⟨⟨fun q => (h (P q) : X'), continuous_subtype_val.comp (h.continuous.comp hPc)⟩,
    fun x => (hHS x).symm, fun x => ?_⟩⟩
  refine congrArg (fun y => (h y : X')) ?_
  by_cases hx : (x : X) ∈ K
  · refine Subtype.ext ((hPval 1 _ _ _ x (hrad x hx) (hval x hx)).trans ?_)
    rw [max_eq_left (show rad x hx ≤ (1 : I) from (rad x hx).2.2), hA1]
    exact hval x hx
  · exact dif_neg hx

end CassonGordon
