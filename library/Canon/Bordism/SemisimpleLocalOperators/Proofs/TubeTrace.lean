/-
A product with the circle without a tube is a strip without the tube, closed up.
-/
import Canon.Bordism.SemisimpleLocalOperators.Proofs.TubeStrip
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Surface.TorusOrientation

/-!
# Products with the circle as closed strips

The covering `K × ℝ → K × S¹` carries the part of `K × ℝ` between the heights `-2` and `2`, without
the tube over the unit disc, and a cylinder to `K × S¹` without the tube.

## Main results

* `RefinedNotions.mk_tubeExterior`: the exterior of the tube as a composite.
-/

open Set Function BordismB Module HandleCalculus.RoundAlgebra Filter Topology CategoryTheory
  MonoidalCategory
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions

variable {K : ClosedOrientedManifold 3} {Y : ClosedOrientedManifold 3}
  {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
  {β : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → K.carrier}

/-- Angles which differ by less than a full turn are equal when their points are. -/
theorem eq_of_circleExp_eq {s t : ℝ} (h : |s - t| < 2 * π) (he : Circle.exp s = Circle.exp t) :
    s = t := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
  have hπ := Real.pi_pos
  have h1 : |(m : ℝ)| * (2 * π) < 1 * (2 * π) := by
    rw [one_mul, ← abs_of_pos (show (0 : ℝ) < 2 * π by positivity), ← abs_mul, abs_of_pos
      (show (0 : ℝ) < 2 * π by positivity)]
    rwa [show s - t = m * (2 * π) by linarith] at h
  have h2 : |m| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 (by positivity)
  rw [Int.abs_lt_one_iff.1 h2] at hm
  simpa using hm

/-- The covering of `K × S¹` by `K × ℝ`. -/
def wind (p : K.carrier × ℝ) : K.carrier × Circle :=
  (p.1, Circle.exp p.2)

/-- The covering is a local diffeomorphism which preserves orientation. -/
theorem wind_spec (p : K.carrier × ℝ) :
    IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod (𝓡 1)) ∞ (wind (K := K)) p ∧
      (lineProd K).PreservesAt (K.orientation.prod Surface.circleOrientation) wind p :=
  ⟨IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡 3) K.carrier ∞).isLocalDiffeomorph p.1)
    (Manifold.isLocalDiffeomorph_circleExp p.2),
    Manifold.Orientation.PreservesAt.prodMap (K.orientation.preservesAt_id p.1)
      (Surface.preserves_circleExp p.2) mdifferentiableAt_id
      ((Manifold.isLocalDiffeomorph_circleExp (n := ∞) p.2).mdifferentiableAt (by simp))⟩

/-- The covering is one-to-one over intervals shorter than a full turn. -/
theorem wind_inj {p q : K.carrier × ℝ} (h : |p.2 - q.2| < 2 * π) (he : wind p = wind q) : p = q :=
  Prod.ext (Prod.ext_iff.1 he).1 (eq_of_circleExp_eq h (Prod.ext_iff.1 he).2)

/-- The covering carries a short band to a band. -/
theorem isBand_wind {N : ClosedOrientedManifold 3} {γ : ℝ × N.carrier → K.carrier × ℝ}
    (h : IsBand (lineProd K) γ) {c : ℝ} (hc : ∀ p, |(γ p).2 - c| < 1) :
    IsBand (I := (𝓡 3).prod (𝓡 1)) (K.orientation.prod Surface.circleOrientation)
      fun p => wind (γ p) := by
  refine ⟨fun p => (h.1 p).comp _ _ (wind_spec _).1, fun p q e => h.2.1 (wind_inj ?_ e),
    fun p => (wind_spec _).2.comp (h.2.2 p) ((wind_spec _).1.mdifferentiableAt (by simp))
      ((h.1 p).mdifferentiableAt (by simp))⟩
  have h1 := abs_lt.1 (hc p)
  have h2 := abs_lt.1 (hc q)
  have := Real.pi_gt_three
  rw [abs_lt]
  constructor <;> linarith

/-- The band of `K` and its reverse about the heights `-2` and `2`. -/
theorem isBand_windPair :
    IsBand (I := (𝓡 3).prod (𝓡 1)) (K.orientation.prod Surface.circleOrientation)
      (N := K.sum K.reverse) fun p => Sum.elim (fun x => wind (x, -2 - squash p.1))
        (fun x => wind (x, 2 + squash p.1)) p.2 := by
  have h1 := isBand_wind (c := -2) (isBand_down (K := K) (contDiff_const.sub contDiff_squash)
    (fun t => (hasDerivAt_squash t).const_sub (-2)) (fun t => neg_lt_zero.2 (by positivity))
    (fun s t e => injective_squash (sub_right_injective e))) fun p => by
      show |-2 - squash p.1 - -2| < 1
      rw [sub_sub_cancel_left, abs_neg]
      exact (abs_squash_lt p.1).trans (by norm_num)
  have h2 := isBand_wind (c := 2) (isBand_up (K := K) (contDiff_const.add contDiff_squash)
    (fun t => (hasDerivAt_squash t).const_add 2) (fun t => by positivity)
    (fun s t e => injective_squash (add_right_injective 2 e))) fun p => by
      simpa using (abs_squash_lt p.1).trans (show (1 / 4 : ℝ) < 1 by norm_num)
  refine h1.sum h2 (Set.disjoint_left.2 ?_)
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  have h3 := abs_lt.1 (abs_squash_lt p.1)
  have h4 := abs_lt.1 (abs_squash_lt q.1)
  have h5 := congrArg Prod.snd (wind_inj (by
    have := Real.pi_gt_three
    rw [abs_lt]
    constructor <;> dsimp only <;> linarith) hq)
  dsimp only at h5
  linarith

/-- **The product with the circle without the tube is the strip without the tube closed up.** -/
theorem mk_tubeExterior (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    {T : BordismB Y (K.sum K.reverse)} (hT : IsTubeStrip β he (-2) 2 id T)
    {C : BordismB Y (ClosedOrientedManifold.empty 3)} {κ : C.carrier → K.carrier × Circle}
    (hC : IsTubeExterior β C e κ) :
    (Hom.mk C : Y ⟶ 𝟙_ (ClosedOrientedManifold 3)) =
      (Hom.mk T : Y ⟶ K ⊗ K.reverse) ≫ (β_ K K.reverse).hom ≫
        (Hom.mk (cylinder K).bendOut : K.reverse ⊗ K ⟶ 𝟙_ (ClosedOrientedManifold 3)) := by
  have hπ := Real.pi_gt_three
  have hinj : ∀ c : ℝ, InjOn (wind (K := K)) {p | p.2 ∈ Ioo (c - π) (c + π)} :=
    fun c p hp q hq => wind_inj (abs_lt.2 ⟨by linarith [hp.1, hq.2], by linarith [hp.2, hq.1]⟩)
  have ho : ∀ c : ℝ, IsOpen {p : K.carrier × ℝ | p.2 ∈ Ioo (c - π) (c + π)} := fun c =>
    isOpen_Ioo.preimage continuous_snd
  have h1 := hT.map (F := wind) (ho 0)
    (fun p hp => ⟨by linarith [hp.1.2.1], by linarith [hp.1.2.2]⟩)
    (hinj 0) fun p _ => wind_spec p
  have h2 := (((isDrawn_down (K := K) (show (2 : ℝ) < 2 * π - 2 by linarith)).bendOut.map
    (F := wind) (ho π) (fun p hp => ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩) (hinj π)
      fun p _ => wind_spec p).relabelIn (ClosedOrientedManifold.sumComm K K.reverse)
        (ClosedOrientedManifold.preserves_sumComm _ _)).congr rfl
    (a' := wind ∘ (Sum.elim (fun x => (x, -2)) (fun x => (x, 2)) :
      (K.sum K.reverse).carrier → K.carrier × ℝ)) (funext fun x => by
        rcases x with x | x
        · refine Prod.ext rfl (?_ : Circle.exp (2 * π - 2) = Circle.exp (-2))
          rw [sub_eq_neg_add]
          exact Circle.periodic_exp _
        · rfl) rfl
  set S : Set (K.carrier × ℝ) :=
    univ ×ˢ Icc (-2) 2 \ bandTube β '' {q | q.2 ∈ id '' Metric.ball 0 1} with hS
  have hsq : ∀ t, -(1 / 4) < squash t ∧ squash t < 1 / 4 := fun t => abs_lt.1 (abs_squash_lt t)
  have hin : ∀ (x : K.carrier) (t : ℝ), |t| < 3 → (wind (x, t) ∈ wind '' S ↔ (x, t) ∈ S) :=
    fun x t ht => (hinj 0).mem_image_iff
      (fun p hp => ⟨by linarith [hp.1.2.1], by linarith [hp.1.2.2]⟩)
      ⟨by linarith [(abs_lt.1 ht).1], by linarith [(abs_lt.1 ht).2]⟩
  have hin' : ∀ (x : K.carrier) (t : ℝ), 1 < t → t < 2 * π - 1 →
      (wind (x, t) ∈ wind '' (univ ×ˢ Icc 2 (2 * π - 2)) ↔ t ∈ Icc 2 (2 * π - 2)) :=
    fun x t h3 h4 => ((hinj π).mem_image_iff
      (fun p hp => ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)
      ⟨by linarith, by linarith⟩).trans (and_iff_right (mem_univ x))
  have htube : ∀ (x : K.carrier) (t : ℝ), 1 ≤ |t| → ((x, t) ∈ S ↔ t ∈ Icc (-2) 2) :=
      fun x t ht => by
    refine ⟨fun h => h.1.2, fun h => ⟨⟨mem_univ x, h⟩, ?_⟩⟩
    rintro ⟨q, ⟨v, hv, hvq⟩, hq⟩
    have h3 : ‖q.2‖ < 1 := hvq ▸ mem_ball_zero_iff.1 hv
    have h4 : q.2 1 = t := congrArg Prod.snd hq
    linarith [(PiLp.norm_apply_le q.2 1).trans_lt h3, congrArg abs h4, Real.norm_eq_abs (q.2 1)]
  have hper : ∀ (x : K.carrier) (t : ℝ), wind (x, t) = wind (x, t + 2 * π) := fun x t =>
    Prod.ext rfl (Circle.periodic_exp t).symm
  have key := h1.comp h2 isBand_windPair
    (fun y => by rcases y with y | y <;> simp [squash] <;> rfl)
    (by
      rintro ⟨t, x | (x : K.carrier)⟩
      · show wind (x, -2 - squash t) ∈ _ ↔ t ≤ 0
        rw [hin x _ (abs_lt.2 ⟨by linarith [hsq t], by linarith [hsq t]⟩),
          htube x _ (le_abs.2 (Or.inr (by linarith [hsq t]))), ← squash_nonpos_iff]
        exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by linarith [hsq t]⟩⟩
      · show wind (x, 2 + squash t) ∈ wind '' S ↔ t ≤ 0
        rw [hin x _ (abs_lt.2 ⟨by linarith [hsq t], by linarith [hsq t]⟩),
          htube x _ (le_abs.2 (Or.inl (by linarith [hsq t]))), ← squash_nonpos_iff]
        exact ⟨fun h => by linarith [h.2], fun h => ⟨by linarith [hsq t], by linarith⟩⟩)
    (by
      rintro ⟨t, x | (x : K.carrier)⟩
      · show wind (x, -2 - squash t) ∈ _ ↔ 0 ≤ t
        rw [hper, hin' x _ (by linarith [hsq t]) (by linarith [hsq t]), ← squash_nonneg_iff]
        exact ⟨fun h => by linarith [h.2], fun h => ⟨by linarith [hsq t], by linarith⟩⟩
      · show wind (x, 2 + squash t) ∈ wind '' (univ ×ˢ Icc 2 (2 * π - 2)) ↔ 0 ≤ t
        rw [hin' x _ (by linarith [hsq t]) (by linarith [hsq t]), ← squash_nonneg_iff]
        exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by linarith [hsq t]⟩⟩)
    (by
      rintro _ ⟨⟨p, hp, rfl⟩, ⟨q, hq, hqp⟩⟩
      rcases lt_or_ge (q.2 - p.2) (2 * π) with h | h
      · have h3 := congrArg Prod.snd (wind_inj (abs_lt.2 ⟨by linarith [hq.2.1, hp.1.2.2], h⟩) hqp)
        exact ⟨Sum.inr p.1, congrArg wind (Prod.ext rfl (show (2 : ℝ) = p.2 by
          linarith [hq.2.1, hp.1.2.2]))⟩
      · exact ⟨Sum.inl p.1, congrArg wind (Prod.ext rfl (show (-2 : ℝ) = p.2 by
          linarith [hq.2.2, hp.1.2.1]))⟩)
  obtain ⟨U, hU, hUr⟩ := key
  obtain ⟨hCd, hCr, hCi⟩ := hC
  have hCU : Hom.mk C = Hom.mk U := by
    refine IsDrawn.mk_eq_mk ⟨κ, hCd, hCr, hCi, fun x => isEmptyElim x⟩
      (hUr.congr ?_ (funext fun y => ?_) rfl)
    · ext p
      constructor
      · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) ⟨q, hq, hqr⟩
        · have h3 := abs_lt.1 ((PiLp.norm_apply_le q.2 1).trans_lt hq)
          refine hr.2 ⟨q, ⟨q.2, mem_ball_zero_iff.2 hq, rfl⟩, wind_inj (abs_lt.2 ?_) hqr⟩
          have h4 : (bandTube β q).2 = q.2 1 := rfl
          rw [h4]
          constructor <;> linarith [hr.1.2.1, hr.1.2.2, h3.1, h3.2]
        · have h3 := abs_lt.1 ((PiLp.norm_apply_le q.2 1).trans_lt hq)
          have h4 : (bandTube β q).2 = q.2 1 := rfl
          have h5 := congrArg Prod.snd (wind_inj (p := bandTube β q) (q := r) (abs_lt.2 (by
            rw [h4]
            constructor <;> linarith [hr.2.1, hr.2.2, h3.1, h3.2])) hqr)
          linarith [hr.2.1, h3.2]
      · intro hp
        obtain ⟨x, z⟩ := p
        have h3 := Complex.neg_pi_lt_arg (z : ℂ)
        have h4 := Complex.arg_le_pi (z : ℂ)
        have h5 : wind (x, Complex.arg z) = (x, z) := Prod.ext rfl (Circle.exp_arg z)
        rcases lt_or_ge (Complex.arg z) (-2) with h | h
        · exact Or.inr ⟨(x, Complex.arg z + 2 * π), ⟨mem_univ _, show 2 ≤ Complex.arg z + 2 * π by
            linarith, show Complex.arg z + 2 * π ≤ 2 * π - 2 by linarith⟩, (hper _ _).symm.trans h5⟩
        rcases lt_or_ge 2 (Complex.arg z) with h' | h'
        · exact Or.inr ⟨(x, Complex.arg z), ⟨mem_univ _, h'.le, show Complex.arg z ≤ 2 * π - 2 by
            linarith⟩, h5⟩
        · refine Or.inl ⟨(x, Complex.arg z), ⟨⟨mem_univ _, h, h'⟩, ?_⟩, h5⟩
          rintro ⟨q, ⟨v, hv, hvq⟩, hq⟩
          exact hp ⟨q, (congrArg norm (hvq : v = q.2)).symm.trans_lt (mem_ball_zero_iff.1 hv),
            (congrArg wind hq).trans h5⟩
    · exact (congrArg (fun q => wind (bandTube β q)) (tubeModel_boundary he id y))
  rw [hCU, ← hU, ← Hom.ofDiffeo_comp_mk]
  rfl

end RefinedNotions
