import Canon.Braid.Homological.Cover
import Canon.Braid.Homological.HalfTwist
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Topology.LogChange

/-!
# A homology class of degree one that the half twists move

For the disc with its `n` standard punctures and `i < n - 1`, consider the closed curve of
configurations in which one point runs once counterclockwise around the puncture `p_i` and the
other once clockwise around `p_{i+1}`, on circles that contain no other puncture.  The
logarithms of the two functions that define the cover `Braid.LKCover` do not change along it, so
it lifts to a closed curve of the cover.  The function `{x, y} ↦ (x - p_{i+1}) (y - p_{i+1})`
winds once clockwise around the origin along this curve, and once counterclockwise along its
image under the half twist `σ_i`.  Hence every continuous self-map of the cover that lies above
the action of `σ_i` moves the class of the lifted curve in the singular homology of degree one.

## Main results

* `Hurewicz.map_loopClass_ne_of_logChange_ne`: a continuous self-map `F` of a space moves the
  homology class of a closed curve `γ` as soon as some continuous function without zeros has
  different changes of its logarithm along `γ` and along `F ∘ γ`.
* `DiscTwist.logChange_rotate_sub`: a twist of the plane does not change the number of turns of
  a closed curve about a point.
* `Braid.exists_homologyOne_map_ne_of_rotate`: the statement above for a half turn that
  exchanges two marked points of the disc.
* `Braid.exists_homologyOne_map_ne_of_halfTwist`: the statement above for the half twists.
-/

open CategoryTheory

namespace Hurewicz

variable {X : Type} [TopologicalSpace X]

/-- The map `x ↦ f x / |f x|` to the unit circle of a continuous function `f` without zeros. -/
noncomputable def circleMap (f : C(X, ℂ)) (h0 : ∀ x, f x ≠ 0) : C(X, Circle) where
  toFun x := ⟨f x / (‖f x‖ : ℂ), by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (h0 x))]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact f.continuous.div (Complex.continuous_ofReal.comp f.continuous.norm)
      fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 x))

/-- The winding number of a closed curve `γ` for a continuous function `f` without zeros, read
on homology: if the logarithm of `f` changes by `2 π i k` along `γ`, then the map induced on the
first homology by `x ↦ f x / |f x|` sends the class of `γ` to `k` times the generator of the
first homology of the circle. -/
theorem circleHomologyOneEquiv_map_loopClass (f : C(X, ℂ)) (h0 : ∀ x, f x ≠ 0) {y : X}
    (γ : Path y y) (k : ℤ)
    (hk : Complex.logChange (fun s => f (γ s)) = k * (2 * Real.pi * Complex.I)) :
    circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ)
      ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
          (TopCat.ofHom (circleMap f h0))).hom
        (loopClass (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) y
          (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))) = k := by
  rw [loopClass_map, circleHomologyOneEquiv_loopClass]
  obtain ⟨ℓ, hℓ, hexp⟩ := Complex.exists_continuous_log_of_ne_zero (γ := fun s => f (γ s))
    (by fun_prop) (fun s => h0 _)
  rw [Complex.logChange_eq hℓ hexp] at hk
  have key : Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (γ.map (circleMap f h0).continuous))) =
      Multiplicative.ofAdd k := by
    refine (Circle.fundamentalGroupEquiv_apply_eq_iff _ ⟨fun t => (ℓ t).im, by fun_prop⟩
      (fun t => ?_) k).2 ?_
    · apply Circle.ext
      rw [Circle.coe_exp]
      show Complex.exp (((ℓ t).im : ℂ) * Complex.I) = f (γ t) / (‖f (γ t)‖ : ℂ)
      rw [← hexp t, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub]
      congr 1
      apply Complex.ext <;> simp
    · show (ℓ 1).im = (ℓ 0).im + k * (2 * Real.pi)
      have h := congrArg Complex.im hk
      simp at h
      linarith
  have hmap : FundamentalGroup.map (circleMap f h0) y
      (Additive.toMul (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) =
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (γ.map (circleMap f h0).continuous)) := rfl
  rw [hmap, key]
  rfl

/-- A continuous self-map `F` of a space moves the homology class of a closed curve `γ` as soon
as some continuous function `f` without zeros has different changes of its logarithm along `γ`
and along `F ∘ γ`. -/
theorem map_loopClass_ne_of_logChange_ne (F : C(X, X)) (f : C(X, ℂ)) (h0 : ∀ x, f x ≠ 0) {y : X}
    (γ : Path y y)
    (hne : Complex.logChange (fun s => f (F (γ s))) ≠ Complex.logChange (fun s => f (γ s))) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom F)).hom
        (loopClass (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) y
          (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) ≠
      loopClass (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) y
        (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) := by
  intro heq
  obtain ⟨k, hk⟩ := Complex.exists_int_logChange (γ := fun s => f (γ s)) (by fun_prop)
    (fun s => h0 _) (by simp)
  obtain ⟨k', hk'⟩ := Complex.exists_int_logChange (γ := fun s => f (F (γ s))) (by fun_prop)
    (fun s => h0 _) (by simp)
  have h1 := circleHomologyOneEquiv_map_loopClass f h0 γ k hk
  have h2 := circleHomologyOneEquiv_map_loopClass (f.comp F) (fun x => h0 _) γ k' hk'
  have hc : TopCat.ofHom (circleMap (f.comp F) (fun x => h0 _)) =
      TopCat.ofHom F ≫ TopCat.ofHom (circleMap f h0) := rfl
  rw [hc, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, heq, h1] at h2
  apply hne
  rw [hk, hk', ← h2]

end Hurewicz

namespace DiscTwist

/-- Twists are injective. -/
theorem rotate_injective (c : ℂ) (ρ a : ℝ) : Function.Injective (rotate c ρ a) := by
  intro z w h
  have h' := congrArg (rotate c ρ (-a)) h
  rwa [rotate_rotate, rotate_rotate, neg_add_cancel, rotate_zero, rotate_zero] at h'

/-- A twist does not change the number of turns of a closed curve about a point: the change of
the logarithm of `x s - p` along a closed curve `x` that avoids the point `p` is the same for the
images of the curve and the point under a twist. -/
theorem logChange_rotate_sub (c : ℂ) {ρ : ℝ} (hρ : ρ ≠ 0) (a : ℝ) {x : unitInterval → ℂ}
    (hx : Continuous x) (hloop : x 0 = x 1) {p : ℂ} (hp : ∀ s, x s ≠ p) :
    Complex.logChange (fun s => rotate c ρ a (x s) - rotate c ρ a p) =
      Complex.logChange (fun s => x s - p) := by
  have hG : Continuous fun q : unitInterval × unitInterval =>
      rotate c ρ ((q.1 : ℝ) * a) (x q.2) - rotate c ρ ((q.1 : ℝ) * a) p := by
    refine (continuous_rotate_comp c continuous_const ?_ (hx.comp continuous_snd)
      fun _ => hρ).sub (continuous_rotate_comp c continuous_const ?_ continuous_const fun _ => hρ)
    all_goals fun_prop
  have h0 : ∀ q : unitInterval × unitInterval,
      rotate c ρ ((q.1 : ℝ) * a) (x q.2) - rotate c ρ ((q.1 : ℝ) * a) p ≠ 0 := fun q =>
    sub_ne_zero.2 fun h => hp q.2 (rotate_injective c ρ _ h)
  have h := Complex.logChange_boundary hG h0
  simp only [Set.Icc.coe_one, one_mul, Set.Icc.coe_zero, zero_mul, rotate_zero] at h
  rw [hloop] at h
  exact add_left_cancel (h.trans (add_comm _ _))

end DiscTwist

namespace Braid

open Metric

/-- The circle of radius `r` about `a`, run `m` times counterclockwise. -/
noncomputable def circ (a : ℂ) (r : ℝ) (m : ℤ) (s : unitInterval) : ℂ :=
  a + r * Complex.exp (m * (2 * Real.pi * Complex.I * s))

/-- The circle is a continuous curve. -/
theorem continuous_circ (a : ℂ) (r : ℝ) (m : ℤ) : Continuous (circ a r m) := by
  unfold circ
  fun_prop

/-- The circle is a closed curve. -/
theorem circ_zero_eq_one (a : ℂ) (r : ℝ) (m : ℤ) : circ a r m 0 = circ a r m 1 := by
  simp only [circ, Set.Icc.coe_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    Set.Icc.coe_one, Complex.ofReal_one, mul_one, Complex.exp_int_mul_two_pi_mul_I]

/-- The points of the circle are at distance `r` from its centre. -/
theorem norm_circ_sub (a : ℂ) {r : ℝ} (hr : 0 ≤ r) (m : ℤ) (s : unitInterval) :
    ‖circ a r m s - a‖ = r := by
  have h : (m : ℂ) * (2 * Real.pi * Complex.I * s) =
      ((m * (2 * Real.pi * s) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [circ, add_sub_cancel_left, norm_mul, h, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hr]

/-- A circle about `a` of radius at most `1 - |a|` lies in the closed unit disc. -/
theorem norm_circ_le (a : ℂ) {r : ℝ} (hr : 0 ≤ r) (h1 : ‖a‖ + r ≤ 1) (m : ℤ) (s : unitInterval) :
    ‖circ a r m s‖ ≤ 1 := by
  have h := norm_add_le (circ a r m s - a) a
  rw [sub_add_cancel, norm_circ_sub a hr] at h
  linarith

/-- The circle about `a` of radius `r` avoids `a` and the points further than `r` from `a`. -/
theorem circ_ne (a : ℂ) {r : ℝ} (hr : 0 < r) (m : ℤ) (s : unitInterval) {p : ℂ}
    (hp : p = a ∨ r < ‖a - p‖) : circ a r m s ≠ p := by
  intro h
  have hn := norm_circ_sub a hr.le m s
  rcases hp with rfl | hp
  · rw [h, sub_self, norm_zero] at hn
    exact hr.ne hn
  · rw [← h, norm_sub_rev, hn] at hp
    exact lt_irrefl _ hp

/-- Along the circle about `a` the logarithm of `z - a` changes by `2 π i m`. -/
theorem logChange_circ_sub (a : ℂ) {r : ℝ} (hr : 0 < r) (m : ℤ) :
    Complex.logChange (fun s => circ a r m s - a) = m * (2 * Real.pi * Complex.I) := by
  have h : (fun s => circ a r m s - a) =
      fun s : unitInterval => (r : ℂ) * Complex.exp (m * (2 * Real.pi * Complex.I * s)) := by
    funext s
    rw [circ, add_sub_cancel_left]
  rw [h, Complex.logChange_const_mul (Complex.ofReal_ne_zero.2 hr.ne') (by fun_prop)
    (fun s => Complex.exp_ne_zero _),
    Complex.logChange_exp (f := fun s : unitInterval => (m : ℂ) * (2 * Real.pi * Complex.I * s))
      (by fun_prop)]
  simp

/-- Along the circle about `a` the logarithm of `z - p` does not change when `p` lies outside the
circle. -/
theorem logChange_circ_sub_of_lt (a : ℂ) {r : ℝ} (hr : 0 ≤ r) (m : ℤ) {p : ℂ}
    (hp : r < ‖a - p‖) : Complex.logChange (fun s => circ a r m s - p) = 0 := by
  refine Complex.logChange_eq_zero_of_norm_sub_lt (A := a - p)
    ((continuous_circ a r m).sub continuous_const) (fun s => ?_) ?_
  · have h : circ a r m s - p - (a - p) = circ a r m s - a := by ring
    rw [h, norm_circ_sub a hr]
    exact hp
  · show circ a r m 0 - p = circ a r m 1 - p
    rw [circ_zero_eq_one]

namespace PairConfig

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- The function `{x, y} ↦ (x - b) (y - b)` on the configuration space. -/
noncomputable def pointProd (b : ℂ) : PairConfig P → ℂ :=
  Quotient.lift (fun w : orderedConfig P => ((w.1.1 : ℂ) - b) * ((w.1.2 : ℂ) - b))
    (by
      rintro a c (hab | hab)
      · simp only [hab]
      · simp only [hab, Prod.fst_swap, Prod.snd_swap, mul_comm])

/-- The function `{x, y} ↦ (x - b) (y - b)` is continuous. -/
theorem continuous_pointProd (b : ℂ) : Continuous (pointProd P b) := by
  unfold pointProd
  refine Continuous.quotient_lift ?_ _
  fun_prop

/-- The function `{x, y} ↦ (x - b) (y - b)` has no zeros when `b` is a marked point. -/
theorem pointProd_ne_zero {b : ℂ} (hb : b ∈ punctures P) (c : PairConfig P) :
    pointProd P b c ≠ 0 := by
  induction c using Quotient.inductionOn with
  | _ w =>
    show ((w.1.1 : ℂ) - b) * ((w.1.2 : ℂ) - b) ≠ 0
    exact mul_ne_zero (sub_ne_zero.2 fun h => w.2.1 (h ▸ hb))
      (sub_ne_zero.2 fun h => w.2.2.1 (h ▸ hb))

end PairConfig

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- The curve of configurations `{x s, y s}` given by two curves in the disc. -/
noncomputable def pairCurve {x y : unitInterval → ℂ} (hx1 : ∀ s, ‖x s‖ ≤ 1)
    (hy1 : ∀ s, ‖y s‖ ≤ 1) (hxP : ∀ s, x s ∉ punctures P) (hyP : ∀ s, y s ∉ punctures P)
    (hxy : ∀ s, x s ≠ y s) (s : unitInterval) : PairConfig P :=
  PairConfig.mk P ⟨x s, mem_closedBall_zero_iff.2 (hx1 s)⟩ ⟨y s, mem_closedBall_zero_iff.2 (hy1 s)⟩
    (hxP s) (hyP s) (fun h => hxy s (congrArg Subtype.val h))

/-- The curve of configurations given by two continuous curves is continuous. -/
theorem continuous_pairCurve {x y : unitInterval → ℂ} (hx : Continuous x) (hy : Continuous y)
    (hx1 : ∀ s, ‖x s‖ ≤ 1) (hy1 : ∀ s, ‖y s‖ ≤ 1) (hxP : ∀ s, x s ∉ punctures P)
    (hyP : ∀ s, y s ∉ punctures P) (hxy : ∀ s, x s ≠ y s) :
    Continuous (pairCurve P hx1 hy1 hxP hyP hxy) := by
  unfold pairCurve PairConfig.mk
  exact continuous_quotient_mk'.comp
    (Continuous.subtype_mk ((hx.subtype_mk _).prodMk (hy.subtype_mk _)) _)

/-- A closed curve of configurations along which the logarithms of the two functions of the
cover do not change lifts to a closed curve in the cover. -/
theorem LKCover.exists_path_of_logChange_eq_zero {c : unitInterval → PairConfig P}
    (hc : Continuous c) (hloop : c 0 = c 1)
    (h1 : Complex.logChange (fun s => PairConfig.punctureProd P (c s)) = 0)
    (h2 : Complex.logChange (fun s => PairConfig.sepSq P (c s)) = 0) :
    ∃ (e : LKCover P) (γ : Path e e), ∀ s, LKCover.proj P (γ s) = c s := by
  obtain ⟨u, hu, hue⟩ := Complex.exists_continuous_log_of_ne_zero
    (γ := fun s => PairConfig.punctureProd P (c s))
    ((PairConfig.continuous_punctureProd P).comp hc) (fun s => PairConfig.punctureProd_ne_zero P _)
  obtain ⟨v, hv, hve⟩ := Complex.exists_continuous_log_of_ne_zero
    (γ := fun s => PairConfig.sepSq P (c s))
    ((PairConfig.continuous_sepSq P).comp hc) (fun s => PairConfig.sepSq_ne_zero P _)
  rw [Complex.logChange_eq hu hue, sub_eq_zero] at h1
  rw [Complex.logChange_eq hv hve, sub_eq_zero] at h2
  let g : unitInterval → LKCover P := fun s => ⟨(c s, u s, v s), hue s, hve s⟩
  have hg : Continuous g := Continuous.subtype_mk (hc.prodMk (hu.prodMk hv)) _
  refine ⟨g 0, ⟨⟨g, hg⟩, rfl, ?_⟩, fun s => rfl⟩
  exact Subtype.ext (Prod.ext hloop.symm (Prod.ext h1 h2))

/-- The curve of configurations has the same value at two parameters at which both curves
do. -/
theorem pairCurve_eq_of_eq {x y : unitInterval → ℂ} (hx1 : ∀ s, ‖x s‖ ≤ 1)
    (hy1 : ∀ s, ‖y s‖ ≤ 1) (hxP : ∀ s, x s ∉ punctures P) (hyP : ∀ s, y s ∉ punctures P)
    (hxy : ∀ s, x s ≠ y s) {s s' : unitInterval} (hxs : x s = x s') (hys : y s = y s') :
    pairCurve P hx1 hy1 hxP hyP hxy s = pairCurve P hx1 hy1 hxP hyP hxy s' :=
  congrArg (Quotient.mk (swapSetoid P))
    (Subtype.ext (Prod.ext (Subtype.ext hxs) (Subtype.ext hys)))

variable {P}

/-- **A homology class of degree one that a half turn moves.**  Let `h` be a member of
`discHomeoGroup P` that is a half turn of a twist of the plane and maps the marked point `a` to
the marked point `b`, and let `r` be so small that the circles of radius `r` about `a` and `b`
lie in the disc, contain no other marked point and are further apart than `2 r`.  Then every
continuous self-map of the cover that lies above the action of `h` moves a class of the singular
homology of degree one of the cover: the class of a closed curve above the curve of
configurations in which one point runs once counterclockwise around `a` and the other once
clockwise around `b`. -/
theorem exists_homologyOne_map_ne_of_rotate (h : discHomeoGroup P) {c : ℂ} {ρ : ℝ} (hρ : ρ ≠ 0)
    (hrot : ∀ z : closedBall (0 : ℂ) 1, (h.1 z : ℂ) = DiscTwist.rotate c ρ Real.pi z)
    {a b : ℂ} (ha : a ∈ punctures P) (hb : b ∈ punctures P)
    (hab : DiscTwist.rotate c ρ Real.pi a = b)
    {r : ℝ} (hr : 0 < r) (ha1 : ‖a‖ + r ≤ 1) (hb1 : ‖b‖ + r ≤ 1)
    (hPa : ∀ p ∈ punctures P, p ≠ a → r < ‖a - p‖)
    (hPb : ∀ p ∈ punctures P, p ≠ b → r < ‖b - p‖) (hr2 : 2 * r < ‖a - b‖)
    (F : C(LKCover P, LKCover P))
    (hF : ∀ e, LKCover.proj P (F e) = PairConfig.map P h (LKCover.proj P e)) :
    ∃ v : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (LKCover P)),
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom F)).hom v ≠ v := by
  have hx : Continuous (circ a r 1) := continuous_circ a r 1
  have hy : Continuous (circ b r (-1)) := continuous_circ b r (-1)
  have hab' : a ≠ b := by
    rintro rfl
    rw [sub_self, norm_zero] at hr2
    linarith
  have hrab : r < ‖a - b‖ := by linarith
  have hrba : r < ‖b - a‖ := by rw [norm_sub_rev]; exact hrab
  have hx1 : ∀ s, ‖circ a r 1 s‖ ≤ 1 := norm_circ_le a hr.le ha1 1
  have hy1 : ∀ s, ‖circ b r (-1) s‖ ≤ 1 := norm_circ_le b hr.le hb1 (-1)
  have hxne : ∀ s, ∀ p ∈ punctures P, circ a r 1 s ≠ p := fun s p hp =>
    circ_ne a hr 1 s (by by_cases hpa : p = a; exacts [Or.inl hpa, Or.inr (hPa p hp hpa)])
  have hyne : ∀ s, ∀ p ∈ punctures P, circ b r (-1) s ≠ p := fun s p hp =>
    circ_ne b hr (-1) s (by by_cases hpb : p = b; exacts [Or.inl hpb, Or.inr (hPb p hp hpb)])
  have hxP : ∀ s, circ a r 1 s ∉ punctures P := fun s hs => hxne s _ hs rfl
  have hyP : ∀ s, circ b r (-1) s ∉ punctures P := fun s hs => hyne s _ hs rfl
  have hsep : ∀ s, ‖circ a r 1 s - circ b r (-1) s - (a - b)‖ < ‖a - b‖ := by
    intro s
    have h1 : circ a r 1 s - circ b r (-1) s - (a - b) =
        (circ a r 1 s - a) - (circ b r (-1) s - b) := by ring
    rw [h1]
    calc ‖(circ a r 1 s - a) - (circ b r (-1) s - b)‖
        ≤ ‖circ a r 1 s - a‖ + ‖circ b r (-1) s - b‖ := norm_sub_le _ _
      _ = r + r := by rw [norm_circ_sub a hr.le, norm_circ_sub b hr.le]
      _ < ‖a - b‖ := by linarith
  have hxy : ∀ s, circ a r 1 s ≠ circ b r (-1) s := by
    intro s hs
    have h1 := hsep s
    rw [hs, sub_self, zero_sub, norm_neg] at h1
    exact lt_irrefl _ h1
  have lxa : Complex.logChange (fun s => circ a r 1 s - a) = 2 * Real.pi * Complex.I := by
    rw [logChange_circ_sub a hr 1]
    simp
  have lyb : Complex.logChange (fun s => circ b r (-1) s - b) = -(2 * Real.pi * Complex.I) := by
    rw [logChange_circ_sub b hr (-1)]
    simp
  have lx : ∀ p, r < ‖a - p‖ → Complex.logChange (fun s => circ a r 1 s - p) = 0 :=
    fun p hp => logChange_circ_sub_of_lt a hr.le 1 hp
  have ly : ∀ p, r < ‖b - p‖ → Complex.logChange (fun s => circ b r (-1) s - p) = 0 :=
    fun p hp => logChange_circ_sub_of_lt b hr.le (-1) hp
  have lxy : Complex.logChange (fun s => circ a r 1 s - circ b r (-1) s) = 0 :=
    Complex.logChange_eq_zero_of_norm_sub_lt (hx.sub hy) hsep
      (by rw [circ_zero_eq_one, circ_zero_eq_one])
  have hmem : ∀ p ∈ P, (p : ℂ) ∈ punctures P := fun p hp =>
    Set.mem_image_of_mem _ (Finset.mem_coe.2 hp)
  have hcfg := continuous_pairCurve P hx hy hx1 hy1 hxP hyP hxy
  have hloop : pairCurve P hx1 hy1 hxP hyP hxy 0 = pairCurve P hx1 hy1 hxP hyP hxy 1 :=
    pairCurve_eq_of_eq P hx1 hy1 hxP hyP hxy (circ_zero_eq_one _ _ _) (circ_zero_eq_one _ _ _)
  have l1 : Complex.logChange
      (fun s => PairConfig.punctureProd P (pairCurve P hx1 hy1 hxP hyP hxy s)) = 0 := by
    show Complex.logChange (fun s => ∏ p ∈ P,
      ((circ a r 1 s - (p : ℂ)) * (circ b r (-1) s - (p : ℂ)))) = 0
    rw [Complex.logChange_prod P
      (fun p s => (circ a r 1 s - (p : ℂ)) * (circ b r (-1) s - (p : ℂ)))
      (fun p _ => (hx.sub continuous_const).mul (hy.sub continuous_const))
      (fun p hp s => mul_ne_zero (sub_ne_zero.2 (hxne s _ (hmem p hp)))
        (sub_ne_zero.2 (hyne s _ (hmem p hp))))]
    have hterm : ∀ p ∈ P,
        Complex.logChange (fun s => (circ a r 1 s - (p : ℂ)) * (circ b r (-1) s - (p : ℂ))) =
          Complex.logChange (fun s => circ a r 1 s - (p : ℂ)) +
            Complex.logChange (fun s => circ b r (-1) s - (p : ℂ)) := fun p hp =>
      Complex.logChange_mul (hx.sub continuous_const)
        (fun s => sub_ne_zero.2 (hxne s _ (hmem p hp))) (hy.sub continuous_const)
        (fun s => sub_ne_zero.2 (hyne s _ (hmem p hp)))
    rw [Finset.sum_congr rfl hterm]
    obtain ⟨pa, hpa, hpa'⟩ := ha
    obtain ⟨pb, hpb, hpb'⟩ := hb
    rw [Finset.sum_eq_add pa pb (fun h' => hab' (by rw [← hpa', ← hpb', h'])) ?_
      (fun h' => absurd (Finset.mem_coe.1 hpa) h') (fun h' => absurd (Finset.mem_coe.1 hpb) h')]
    · rw [hpa', hpb', lxa, ly a hrba, lx b hrab, lyb]
      ring
    · rintro q hq ⟨hqa, hqb⟩
      rw [lx _ (hPa _ (hmem q hq) fun h' => hqa (Subtype.ext (h'.trans hpa'.symm))),
        ly _ (hPb _ (hmem q hq) fun h' => hqb (Subtype.ext (h'.trans hpb'.symm))), add_zero]
  have l2 : Complex.logChange
      (fun s => PairConfig.sepSq P (pairCurve P hx1 hy1 hxP hyP hxy s)) = 0 := by
    have e : (fun s => PairConfig.sepSq P (pairCurve P hx1 hy1 hxP hyP hxy s)) =
        fun s => (circ a r 1 s - circ b r (-1) s) * (circ a r 1 s - circ b r (-1) s) :=
      funext fun s => pow_two _
    rw [e, Complex.logChange_mul (γ := fun s => circ a r 1 s - circ b r (-1) s)
      (γ' := fun s => circ a r 1 s - circ b r (-1) s) (hx.sub hy)
      (fun s => sub_ne_zero.2 (hxy s)) (hx.sub hy) (fun s => sub_ne_zero.2 (hxy s)), lxy, add_zero]
  obtain ⟨e, γ, hγ⟩ := LKCover.exists_path_of_logChange_eq_zero P hcfg hloop l1 l2
  let f : C(LKCover P, ℂ) := ⟨fun e => PairConfig.pointProd P b (LKCover.proj P e),
    (PairConfig.continuous_pointProd P b).comp (LKCover.continuous_proj P)⟩
  have hf0 : ∀ e, f e ≠ 0 := fun e => PairConfig.pointProd_ne_zero P hb _
  refine ⟨_, Hurewicz.map_loopClass_ne_of_logChange_ne F f hf0 γ ?_⟩
  have e1 : (fun s => f (γ s)) = fun s => (circ a r 1 s - b) * (circ b r (-1) s - b) :=
    funext fun s => by
      show PairConfig.pointProd P b (LKCover.proj P (γ s)) = _
      rw [hγ s]
      rfl
  have e2 : (fun s => f (F (γ s))) = fun s =>
      (DiscTwist.rotate c ρ Real.pi (circ a r 1 s) - DiscTwist.rotate c ρ Real.pi a) *
        (DiscTwist.rotate c ρ Real.pi (circ b r (-1) s) - DiscTwist.rotate c ρ Real.pi a) :=
    funext fun s => by
      show PairConfig.pointProd P b (LKCover.proj P (F (γ s))) = _
      rw [hF, hγ s, hab]
      show ((h.1 ⟨circ a r 1 s, _⟩ : ℂ) - b) * ((h.1 ⟨circ b r (-1) s, _⟩ : ℂ) - b) = _
      rw [hrot, hrot]
  rw [e1, e2, Complex.logChange_mul (γ := fun s => circ a r 1 s - b)
      (γ' := fun s => circ b r (-1) s - b) (hx.sub continuous_const)
      (fun s => sub_ne_zero.2 (hxne s b hb)) (hy.sub continuous_const)
      (fun s => sub_ne_zero.2 (hyne s b hb)),
    Complex.logChange_mul
      (γ := fun s => DiscTwist.rotate c ρ Real.pi (circ a r 1 s) - DiscTwist.rotate c ρ Real.pi a)
      (γ' := fun s =>
        DiscTwist.rotate c ρ Real.pi (circ b r (-1) s) - DiscTwist.rotate c ρ Real.pi a)
      (((DiscTwist.continuous_rotate c ρ Real.pi).comp hx).sub continuous_const)
      (fun s => sub_ne_zero.2 fun h' => hxne s a ha (DiscTwist.rotate_injective c ρ _ h'))
      (((DiscTwist.continuous_rotate c ρ Real.pi).comp hy).sub continuous_const)
      (fun s => sub_ne_zero.2 fun h' => hyne s a ha (DiscTwist.rotate_injective c ρ _ h')),
    DiscTwist.logChange_rotate_sub c hρ Real.pi hx (circ_zero_eq_one a r 1)
      (fun s => hxne s a ha),
    DiscTwist.logChange_rotate_sub c hρ Real.pi hy (circ_zero_eq_one b r (-1))
      (fun s => hyne s a ha), lxa, ly a hrba, lx b hrab, lyb]
  intro hcon
  have h0 : (2 * Real.pi * Complex.I : ℂ) = 0 := by linear_combination hcon / 2
  exact Complex.two_pi_I_ne_zero h0

/-- The standard punctures lie at a distance of at least `1 / (2 (n + 1))` from the boundary
circle. -/
theorem norm_standardCoord_add_le {n j : ℕ} (hj : j < n) :
    ‖(standardCoord n j : ℂ)‖ + 1 / (2 * ((n : ℝ) + 1)) ≤ 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hr : 1 / (2 * ((n : ℝ) + 1)) * ((n : ℝ) + 1) = 1 / 2 := by
    field_simp
  have h : |standardCoord n j| ≤ 1 - 1 / (2 * ((n : ℝ) + 1)) := by
    rw [standardCoord, abs_le, le_div_iff₀ hn, div_le_iff₀ hn]
    constructor <;> nlinarith
  rw [Complex.norm_real, Real.norm_eq_abs]
  linarith

/-- Two different standard punctures are further apart than `1 / (2 (n + 1))`. -/
theorem lt_norm_standardCoord_sub (n : ℕ) {j k : ℕ} (hjk : j ≠ k) :
    1 / (2 * ((n : ℝ) + 1)) < ‖(standardCoord n k : ℂ) - (standardCoord n j : ℂ)‖ := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have e : standardCoord n k - standardCoord n j = 2 * ((k : ℝ) - j) / (n + 1) := by
    unfold standardCoord
    ring
  have h1 : (1 : ℝ) ≤ |(k : ℝ) - j| := by
    rcases Nat.lt_or_gt_of_ne hjk with h | h
    · have h' : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have h' : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, e, abs_div, abs_of_pos hn,
    div_lt_div_iff₀ (by positivity) hn, abs_mul, abs_two]
  nlinarith

/-- **The half twists move a homology class of degree one.**  For the disc with its `n`
standard punctures, every continuous self-map of the cover that lies above the action of the
half twist `σ_i` moves a class of the singular homology of degree one of the cover. -/
theorem exists_homologyOne_map_ne_of_halfTwist (n : ℕ) (i : Fin (n - 1))
    (F : C(LKCover (standardPunctures n), LKCover (standardPunctures n)))
    (hF : ∀ e, LKCover.proj (standardPunctures n) (F e) =
      PairConfig.map (standardPunctures n) (halfTwist n i)
        (LKCover.proj (standardPunctures n) e)) :
    ∃ v : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (LKCover (standardPunctures n))),
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom F)).hom v ≠ v := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hi : (i : ℕ) + 1 < n := by
    have := i.isLt
    omega
  have hP : ∀ k : ℕ, ∀ p ∈ punctures (standardPunctures n), p ≠ (standardCoord n k : ℂ) →
      1 / (2 * ((n : ℝ) + 1)) < ‖(standardCoord n k : ℂ) - p‖ := by
    intro k p hp hpk
    obtain ⟨j, rfl⟩ := mem_punctures_standardPunctures.1 hp
    exact lt_norm_standardCoord_sub n fun h => hpk (by rw [h])
  refine exists_homologyOne_map_ne_of_rotate (halfTwist n i) (c := (standardMid n i : ℂ))
    (ρ := 2 / ((n : ℝ) + 1)) (by positivity) (fun z => rfl)
    (a := (standardCoord n i : ℂ)) (b := (standardCoord n (i + 1) : ℂ))
    (mem_punctures_standardPunctures.2 ⟨⟨i, by omega⟩, rfl⟩)
    (mem_punctures_standardPunctures.2 ⟨⟨i + 1, hi⟩, rfl⟩)
    (rotate_standardCoord_left n i le_rfl Complex.exp_pi_mul_I)
    (r := 1 / (2 * ((n : ℝ) + 1))) (by positivity) (norm_standardCoord_add_le (by omega))
    (norm_standardCoord_add_le hi) (hP i) (hP (i + 1)) ?_ F hF
  have e : standardCoord n i - standardCoord n (i + 1) = -(2 / ((n : ℝ) + 1)) := by
    unfold standardCoord
    push_cast
    ring
  have h2 : 2 * (1 / (2 * ((n : ℝ) + 1))) = 1 / ((n : ℝ) + 1) := by
    field_simp
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, e, abs_neg,
    abs_of_pos (by positivity), h2]
  exact div_lt_div_of_pos_right (by norm_num) hn

end Braid
