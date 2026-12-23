import Canon.Lemmas.Braid.Homological.Conf.LemniscateLog
import Canon.Lemmas.Braid.Homological.Config.Basic
import Canon.Lemmas.Braid.Homological.HalfTwistClass
import Canon.Lemmas.Braid.Homological.Winding
import Canon.Lemmas.Topology.ChordRescaling
import Canon.AlgebraicTopology.SingularChainComplex

/-!
# The half twist of a pair of punctures on one moving point

For two punctures `±1/3` the half twist has winding number one and moves the class of a figure
eight around them in the first homology of the cover by logarithms of one moving point.  Rescaling
chords by the interpolation between equal knots does nothing.

## Main results

* `Knots.chordMap_interpolate_self`
* `Braid.discWinding_mk_halfTwist_two`
* `Braid.exists_homology_one_map_ne_of_halfTwist_two`
-/

open CategoryTheory Set Metric
open scoped Real

namespace Knots

/-- The interpolation between equal knots is the identity between the extreme ones. -/
theorem interpolate_self {m : ℕ} {P : Fin (m + 1) → ℝ} (hP : StrictMono P) {x : ℝ}
    (hx : x ∈ Icc (P 0) (P (Fin.last m))) : interpolate P P x = x := by
  have e : ∀ k : Fin m, (P k.succ - P k.castSucc) *
      max 0 (min 1 ((x - P k.castSucc) / (P k.succ - P k.castSucc))) =
      min x (P k.succ) - min x (P k.castSucc) := fun k => by
    have hk : 0 < P k.succ - P k.castSucc := sub_pos.2 (hP Fin.castSucc_lt_succ)
    rcases le_total x (P k.castSucc) with h | h
    · rw [max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith)
        hk.le)), min_eq_left h, min_eq_left (h.trans (by linarith))]
      ring
    rcases le_total x (P k.succ) with h' | h'
    · rw [min_eq_right ((div_le_one hk).2 (by linarith)),
        max_eq_right (div_nonneg (by linarith) hk.le), min_eq_left h', min_eq_right h]
      field_simp
    · rw [min_eq_left ((one_le_div hk).2 (by linarith)), max_eq_right zero_le_one,
        min_eq_right h, min_eq_right h']
      ring
  rw [interpolate, Finset.sum_congr rfl fun k _ => e k]
  have hsum : ∀ (j : Fin (m + 1)), ∑ k ∈ Finset.univ.filter (fun k : Fin m => (k : ℕ) < j),
      (min x (P k.succ) - min x (P k.castSucc)) = min x (P j) - min x (P 0) := by
    intro j
    induction j using Fin.induction with
    | zero => simp
    | succ i ih =>
      have hs : (Finset.univ.filter fun k : Fin m => (k : ℕ) < (i.succ : Fin (m + 1))) =
          insert i (Finset.univ.filter fun k : Fin m => (k : ℕ) < (i.castSucc : Fin (m + 1))) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
          Fin.val_castSucc, Fin.ext_iff]
        omega
      rw [hs, Finset.sum_insert (by simp), ih]
      ring
  have hall : (Finset.univ.filter fun k : Fin m => (k : ℕ) < (Fin.last m : Fin (m + 1))) =
      Finset.univ := by
    simp
  have := hsum (Fin.last m)
  rw [hall] at this
  rw [this, min_eq_left hx.2, min_eq_right hx.1]
  ring

/-- So rescaling the chords by it fixes every point of the disc. -/
theorem chordMap_interpolate_self {d : ℕ} {p : Fin d → ℝ} (hp : StrictMono p)
    (hpm : ∀ j, p j ∈ Ioo (-1 : ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Complex.chordMap (interpolate (withEnds p) (withEnds p)) z = z := by
  have hx := Complex.re_mem_Icc hz
  have hf : interpolate (withEnds p) (withEnds p) z.re = z.re :=
    interpolate_self (strictMono_withEnds hp hpm)
      (by simpa [withEnds, ← Fin.succ_last] using hx)
  apply Complex.ext
  · exact hf
  show z.im * (√(1 - _ ^ 2) / √(1 - z.re ^ 2)) = z.im
  rw [hf]
  rcases eq_or_ne (√(1 - z.re ^ 2)) 0 with h | h
  · rw [sq_eq_zero_iff.1 (le_antisymm ((Complex.im_sq_le hz).trans (Real.sqrt_eq_zero'.1 h))
      (sq_nonneg _)), zero_mul]
  · rw [div_self h, mul_one]

end Knots

namespace Hurewicz

variable {X : Type} [TopologicalSpace X]

/-- A self-map that changes the turns of some function without zeros along some loop moves a
class of degree one. -/
theorem exists_homologyMap_ne_of_logChange_ne (F : C(X, X)) (f : C(X, ℂ)) (h0 : ∀ x, f x ≠ 0)
    {y : X} (γ : Path y y)
    (hne : Complex.logChange (fun s => f (F (γ s))) ≠ Complex.logChange (fun s => f (γ s))) :
    ∃ v : (AlgebraicTopology.singularChainComplexB ℤ X).homology 1,
      (HomologicalComplex.homologyMap (AlgebraicTopology.singularChainMap ℤ F) 1).hom v ≠ v := by
  refine ⟨loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv y
    (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))), fun heq => hne ?_⟩
  have key : ∀ (g : C(X, ℂ)) (hg : ∀ x, g x ≠ 0),
      ((circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (circleMap g hg))).hom
        (loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv y
          (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))) : ℤ) : ℂ) *
        (2 * π * Complex.I) = Complex.logChange fun s => g (γ s) := by
    intro g hg
    obtain ⟨k, hk⟩ := Complex.exists_int_logChange (γ := fun s => g (γ s)) (by fun_prop)
      (fun s => hg _) (by simp)
    obtain ⟨ℓ, hℓ, hexp⟩ := Complex.exists_continuous_log_of_ne_zero (γ := fun s => g (γ s))
      (by fun_prop) (fun s => hg _)
    have hk' := hk
    rw [Complex.logChange_eq hℓ hexp] at hk'
    rw [hk, loopClass_map, circleHomologyOneEquiv_loopClass]
    have hturn : Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (γ.map (circleMap g hg).continuous))) =
        Multiplicative.ofAdd k := by
      refine (Circle.fundamentalGroupEquiv_apply_eq_iff _ ⟨fun t => (ℓ t).im, by fun_prop⟩
        (fun t => ?_) k).2 ?_
      · apply Circle.ext
        rw [Circle.coe_exp]
        show Complex.exp (((ℓ t).im : ℂ) * Complex.I) = g (γ t) / (‖g (γ t)‖ : ℂ)
        rw [← hexp t, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub]
        congr 1
        apply Complex.ext <;> simp
      · show (ℓ 1).im = (ℓ 0).im + k * (2 * Real.pi)
        have h := congrArg Complex.im hk'
        simp at h
        linarith
    have hmap : FundamentalGroup.map (circleMap g hg) y
        (Additive.toMul (Additive.ofMul (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk γ)))) =
        FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (γ.map (circleMap g hg).continuous)) := rfl
    rw [hmap, hturn]
    simp
  have hc : TopCat.ofHom (circleMap (f.comp F) fun x => h0 _) =
      TopCat.ofHom F ≫ TopCat.ofHom (circleMap f h0) := rfl
  have h1 := key (f.comp F) fun x => h0 _
  rw [hc, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  rw [← key f h0]
  refine h1.symm.trans ?_
  congr 4

end Hurewicz

namespace Braid

open Config UnorderedConfigurationSpace

variable {P : Finset (ball (0 : ℂ) 1)}
  (hP : ∀ w : ℂ, w ∈ punctures P ↔ w = ((-1 / 3 : ℝ) : ℂ) ∨ w = ((1 / 3 : ℝ) : ℂ))

include hP

/-- The class of a homeomorphism that acts as the half twist about `0` winds once. -/
theorem discWinding_mk_halfTwist_two (g : discHomeoGroup P)
    (hg : ∀ z : closedBall (0 : ℂ) 1, (g.1 z : ℂ) = DiscTwist.rotate 0 (2 / 3) π z) :
    discWinding P (QuotientGroup.mk g) = Multiplicative.ofAdd 1 := by
  refine discWinding_mk_of_rotate_pi g (c := 0) (ρ := 2 / 3) (w := ((1 / 3 : ℝ) : ℂ))
    (by norm_num) (by norm_num) hg (by norm_num) ?_ ?_ ?_ fun y hy h1 h2 => ?_
  · rw [Complex.norm_real]
    norm_num
  · exact (hP _).2 (Or.inl (by push_cast; ring))
  · exact (hP _).2 (Or.inr (by push_cast; ring))
  · rcases (hP y).1 hy with h | h
    · exact absurd h (by convert h1 using 1; push_cast; ring_nf)
    · exact absurd h (by simpa using h2)

/-- Every self-map of the cover of one moving point above that half twist moves a class. -/
theorem exists_homology_one_map_ne_of_halfTwist_two (g : discHomeoGroup P)
    (hg : ∀ z : closedBall (0 : ℂ) 1, (g.1 z : ℂ) = DiscTwist.rotate 0 (2 / 3) π z)
    (F : C(LogCover.Total (funs (P := P) (n := 1)), LogCover.Total (funs (P := P) (n := 1))))
    (hF : ∀ x, LogCover.proj (F x) = mapFun g (LogCover.proj x)) :
    ∃ v : (AlgebraicTopology.singularChainComplexB ℤ
        (LogCover.Total (funs (P := P) (n := 1)))).homology 1,
      (HomologicalComplex.homologyMap (AlgebraicTopology.singularChainMap ℤ F) 1).hom v ≠ v := by
  classical
  have hp : ∀ r : ℝ, |r| = 1 / 3 → r ≠ (0 : ℝ) ∧ |r - 0| ≠ 1 / 2 := fun r hr =>
    ⟨fun e => by norm_num [e] at hr, by rw [sub_zero, hr]; norm_num⟩
  obtain ⟨La, hLa, hea, hLa0⟩ := Lemniscate.exists_log (m := 0) (w := 1 / 2) (h := 1 / 10)
    (p := -1 / 3) (by norm_num) (by norm_num) (hp _ (by norm_num)).1 (hp _ (by norm_num)).2
  obtain ⟨Lb, hLb, heb, hLb0⟩ := Lemniscate.exists_log (m := 0) (w := 1 / 2) (h := 1 / 10)
    (p := 1 / 3) (by norm_num) (by norm_num) (hp _ (by norm_num)).1 (hp _ (by norm_num)).2
  have hper := Lemniscate.log_add_log_periodic (m := 0) (w := 1 / 2) (h := 1 / 10)
    (a := -1 / 3) (b := 1 / 3) (by norm_num) hLa hLb hea heb
  -- the turn around the right puncture
  have hb1 : Lb 1 = Lb 0 + 2 * π * Complex.I := by
    have h1 := Lemniscate.log_eq_lowerLog_of_left (m := 0) (w := 1 / 2) (h := 1 / 10)
      (p := 1 / 3) (by norm_num) (by norm_num) hLb heb hLb0 (hp _ (by norm_num)).1
      (hp _ (by norm_num)).2 (θ := 1 / 2) ⟨le_rfl, by norm_num⟩
    rw [if_pos (by norm_num : (0 : ℝ) < 1 / 3 ∧ (1 / 3 : ℝ) < 0 + 1 / 2), one_mul] at h1
    have hhalf : Lemniscate.curve 0 (1 / 2) (1 / 10) (1 / 2) =
        Lemniscate.curve 0 (1 / 2) (1 / 10) 0 := by
      apply Complex.ext
      · rw [Lemniscate.re_curve, Lemniscate.re_curve, show 2 * π * (1 / 2 : ℝ) = π by ring]
        simp
      · rw [Lemniscate.im_curve, Lemniscate.im_curve, show 2 * π * (1 / 2 : ℝ) = π by ring]
        simp
    have hre : ∀ θ ∈ Icc (1 / 2 : ℝ) 1,
        (Lemniscate.curve 0 (1 / 2) (1 / 10) θ).re < 1 / 3 := fun θ hθ => by
      rw [Lemniscate.re_curve, zero_add]
      have : Real.sin (2 * π * θ) ≤ 0 := by
        rw [show 2 * π * θ = 2 * π * θ - 2 * π + 2 * π by ring, Real.sin_add_two_pi]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [Real.pi_pos, hθ.2])
          (by nlinarith [Real.pi_pos, hθ.1])
      linarith
    have h2 := Lemniscate.sub_eq_sub_of_exp_eq (L := Lb)
      (B := fun θ => LKCover.lowerLog (Lemniscate.curve 0 (1 / 2) (1 / 10) θ - ((1 / 3 : ℝ) : ℂ)))
      (a := 1 / 2) (b := 1) (by norm_num) hLb.continuousOn (fun θ hθ => ?_) fun θ hθ => ?_
    · rw [show (1 : ℝ) = 0 + 1 by norm_num, Lemniscate.curve_periodic, zero_add, hhalf] at h2
      rw [hhalf, Lemniscate.curve_zero, ← Complex.ofReal_sub, ← hLb0] at h1
      linear_combination h2 + h1
    · refine ((LKCover.continuousAt_lowerLog ?_).comp
        ((Lemniscate.continuous_curve.sub continuous_const).continuousAt)).continuousWithinAt
      intro h
      have h' := h.1
      simp only [Pi.sub_apply, Complex.sub_re, Complex.ofReal_re, sub_eq_zero] at h'
      linarith [hre θ hθ]
    · rw [heb, LKCover.exp_lowerLog (Lemniscate.curve_sub_ne_zero (by norm_num) (by norm_num)
        (hp _ (by norm_num)).1 (hp _ (by norm_num)).2 θ)]
  have hne : ∀ θ, Lemniscate.curve 0 (1 / 2) (1 / 10) θ ∉ punctures P := fun θ h => by
    rcases (hP _).1 h with e | e
    · exact Lemniscate.curve_sub_ne_zero (by norm_num) (by norm_num) (hp _ (by norm_num)).1
        (hp _ (by norm_num)).2 θ (sub_eq_zero.2 e)
    · exact Lemniscate.curve_sub_ne_zero (by norm_num) (by norm_num) (hp _ (by norm_num)).1
        (hp _ (by norm_num)).2 θ (sub_eq_zero.2 e)
  have hdisc : ∀ θ, ‖Lemniscate.curve 0 (1 / 2) (1 / 10) θ‖ ≤ 1 := fun θ => by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 := Lemniscate.abs_re_curve_sub_le (m := 0) (h := 1 / 10) (w := 1 / 2) (by norm_num) θ
    rw [sub_zero] at h1
    have h2 : |(Lemniscate.curve 0 (1 / 2) (1 / 10) θ).im| ≤ 1 / 10 := by
      show |-(1 / 10 * Real.sin (4 * π * θ))| ≤ _
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
      exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _)
    linarith
  let A : ball (0 : ℂ) 1 := ⟨((-1 / 3 : ℝ) : ℂ), by
    rw [mem_ball_zero_iff, Complex.norm_real]; norm_num⟩
  let B : ball (0 : ℂ) 1 := ⟨((1 / 3 : ℝ) : ℂ), by
    rw [mem_ball_zero_iff, Complex.norm_real]; norm_num⟩
  have hAB : A ≠ B := fun e => by
    have := congrArg (fun z : ball (0 : ℂ) 1 => (z : ℂ).re) e
    norm_num [A, B] at this
  have hPeq : P = {A, B} := by
    ext p
    rw [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact ((hP _).1 ⟨p, h, rfl⟩).imp (fun e => Subtype.ext e) fun e => Subtype.ext e
    · obtain ⟨q, hq, e⟩ := (hP (p : ℂ)).2 (h.imp (congrArg Subtype.val) (congrArg Subtype.val))
      exact Subtype.ext e ▸ hq
  -- the loop in the cover
  let z : unitInterval → Tuples P 1 := fun s =>
    ⟨fun _ => ⟨⟨Lemniscate.curve 0 (1 / 2) (1 / 10) s, mem_closedBall_zero_iff.2 (hdisc _)⟩,
      hne _⟩, fun a b _ => Subsingleton.elim a b⟩
  let L : Fin 2 → unitInterval → ℂ := ![fun s => La s + Lb s, fun _ => 0]
  have hexp : ∀ s k, Complex.exp (L k s) = funs k (mk (z s)) := fun s k => by
    fin_cases k
    · show Complex.exp (La s + Lb s) = punctureProd (mk (z s))
      rw [Complex.exp_add, hea, heb, punctureProd_mk, Fin.prod_univ_one]
      exact (Finset.prod_pair (f := fun p : ball (0 : ℂ) 1 => point (z s) 0 - (p : ℂ))
          hAB).symm.trans
        (Finset.prod_congr hPeq.symm fun _ _ => rfl)
    · show Complex.exp 0 = sepSq (mk (z s))
      rw [Complex.exp_zero, sepSq_mk, Fin.prod_univ_one,
        show Finset.Ioi (0 : Fin 1) = ∅ from rfl, Finset.prod_empty]
  let Γ : unitInterval → LogCover.Total (funs (P := P) (n := 1)) := fun s =>
    ⟨(mk (z s), fun k => L k s), hexp s⟩
  have hΓ : Continuous Γ := LogCover.continuous_of_components
    (continuous_mk.comp (continuous_tuple fun _ => Continuous.subtype_mk (Continuous.subtype_mk
      (Lemniscate.continuous_curve.comp continuous_subtype_val) _) _)) fun k => by
    fin_cases k
    exacts [(hLa.add hLb).comp continuous_subtype_val, continuous_const]
  have hloop : Γ 1 = Γ 0 := by
    refine LogCover.ext (congrArg mk (Subtype.ext (funext fun _ => Subtype.ext (Subtype.ext ?_))))
      fun k => ?_
    · show Lemniscate.curve 0 (1 / 2) (1 / 10) ((1 : unitInterval) : ℝ) =
        Lemniscate.curve 0 (1 / 2) (1 / 10) ((0 : unitInterval) : ℝ)
      simpa using Lemniscate.curve_periodic (m := 0) (w := 1 / 2) (h := 1 / 10) 0
    · fin_cases k
      · show La ((1 : unitInterval) : ℝ) + Lb ((1 : unitInterval) : ℝ) =
          La ((0 : unitInterval) : ℝ) + Lb ((0 : unitInterval) : ℝ)
        simpa using hper 0
      · rfl
  -- the function
  let f₀ : Space P 1 → ℂ := descend (fun w => point w 0 - ((1 / 3 : ℝ) : ℂ)) fun σ w => by
    show ((w.1 (σ 0) : UnmarkedPoint P).1 : ℂ) - _ = ((w.1 0 : UnmarkedPoint P).1 : ℂ) - _
    rw [Subsingleton.elim (σ 0) 0]
  let f : C(LogCover.Total (funs (P := P) (n := 1)), ℂ) :=
    ⟨fun x => f₀ (LogCover.proj x),
      (continuous_descend _ ((continuous_point 0).sub continuous_const)).comp
        LogCover.continuous_proj⟩
  have hf : ∀ x, f x ≠ 0 := fun x => by
    obtain ⟨w, hw⟩ := mk_surjective (LogCover.proj x)
    show f₀ (LogCover.proj x) ≠ 0
    rw [← hw]
    exact sub_ne_zero.2 fun e => (w.1 0).2 ((hP _).2 (Or.inr e))
  refine Hurewicz.exists_homologyMap_ne_of_logChange_ne F f hf
    ⟨⟨Γ, hΓ⟩, rfl, hloop⟩ ?_
  have hrot : DiscTwist.rotate 0 (2 / 3) π ((-1 / 3 : ℝ) : ℂ) = ((1 / 3 : ℝ) : ℂ) := by
    rw [DiscTwist.rotate_pi_of_le_half (by norm_num)]
    · push_cast
      ring
    · rw [sub_zero, Complex.norm_real]
      norm_num
  have hFf : ∀ s, f (F (Γ s)) = DiscTwist.rotate 0 (2 / 3) π
      (Lemniscate.curve 0 (1 / 2) (1 / 10) s) - DiscTwist.rotate 0 (2 / 3) π
        ((-1 / 3 : ℝ) : ℂ) := fun s => by
    show f₀ (LogCover.proj (F (Γ s))) = _
    rw [hF, hrot]
    exact congrArg (· - _) (hg _)
  show Complex.logChange (fun s => f (F (Γ s))) ≠ Complex.logChange fun s => f (Γ s)
  rw [funext hFf, DiscTwist.logChange_rotate_sub 0 (by norm_num) π
      (x := fun s : unitInterval => Lemniscate.curve 0 (1 / 2) (1 / 10) s)
      (Lemniscate.continuous_curve.comp continuous_subtype_val)
      (by simpa using (Lemniscate.curve_periodic (m := 0) (w := 1 / 2) (h := 1 / 10) 0).symm)
      (fun s e => hne s ((hP _).2 (Or.inl e))),
    Complex.logChange_eq (ℓ := fun s : unitInterval => La s) (hLa.comp continuous_subtype_val)
      (fun s => hea s),
    Complex.logChange_eq (γ := fun s => f (Γ s)) (ℓ := fun s : unitInterval => Lb s)
      (hLb.comp continuous_subtype_val) (fun s => heb s)]
  intro h
  have h1 : La 1 + Lb 1 = La 0 + Lb 0 := by simpa using hper 0
  have h2 : La 1 - La 0 = Lb 1 - Lb 0 := by simpa using h
  exact Complex.two_pi_I_ne_zero (by linear_combination (1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * h2 - hb1)

end Braid
