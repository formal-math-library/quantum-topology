import Canon.Bridge.Proofs.Knot.Families.TorusKnot
import Canon.Other.Proofs.Lemmas.Knot.TorusLinkSymmetry

/-!
# Torus links on the Clifford torus and on the torus of revolution

The torus link `Knot.torusLink p q` of the 3-sphere is the image, under inverse stereographic
projection, of a link of space whose period-one form is isotopic to `Canon.Link.torusLink q p`.
The isotopy is the one that bends the torus of revolution in `Knot.torusKnotFamily`, here applied
to all the parallel curves at once.

* `Knot.exists_torusLink_eq_toSphere`.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set

namespace Knot

variable (p q : ℤ)

/-- The angle along the core of the `k`-th curve of `T(p, q)` at the parameter `t`. -/
def torusLinkCoreAngle (k : ℕ) (t : ℝ) : ℝ :=
  ((q / (Int.gcd p q : ℤ) : ℤ) : ℝ) * t + 2 * π * k * p / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)

/-- The angle round the tube of the `k`-th curve of `T(p, q)` at the parameter `t`. -/
def torusLinkTubeAngle (k : ℕ) (t : ℝ) : ℝ :=
  ((p / (Int.gcd p q : ℤ) : ℤ) : ℝ) * t - 2 * π * k * q / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)

/-- The curves of the isotopy between the torus links on the two tori. -/
def torusLinkFamily (u : ℝ) (k : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  bentRingPoint (coreRadius u) (bendAngle u) (torusLinkCoreAngle p q k t)
    (torusLinkTubeAngle p q k t + π / 2 * u)

/-- The family is smooth in the time and the parameter. -/
theorem contDiff_torusLinkFamily (k : ℕ) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => torusLinkFamily p q x.1 k x.2 := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, torusLinkFamily, torusLinkCoreAngle,
    torusLinkTubeAngle, bentRingPoint, coreRadius,
    bendAngle, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk,
    Matrix.cons_val] <;>
    fun_prop (disch := exact fun x => (one_sub_sin_mul_sin_pos (cos_bendAngle_pos x.1) _).ne')

variable {p q}

/-- Two parameters on curves of a stage with one image lie on one curve and differ by a period. -/
theorem torusLinkFamily_eq_imp {u s t : ℝ} {i j : ℕ} (hi : i < Int.gcd p q)
    (hj : j < Int.gcd p q) (he : torusLinkFamily p q u i s = torusLinkFamily p q u j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  obtain ⟨⟨k, hk⟩, l, hl⟩ := bentRingPoint_eq_imp (one_lt_coreRadius u) (cos_bendAngle_pos u) he
  have hd : 0 < Int.gcd p q := lt_of_le_of_lt (Nat.zero_le _) hi
  refine torusLines_injective (isCoprime_div_gcd hd) isCoprime_one_left hi hj
    (div_gcd_mul_step hd) ⟨k, ?_⟩ ⟨l, ?_⟩
  · rw [← hk, torusLinkCoreAngle, torusLinkCoreAngle]; ring
  · rw [← hl, torusLinkTubeAngle, torusLinkTubeAngle]; ring

/-- The curves of a stage have nowhere vanishing velocity. -/
theorem deriv_torusLinkFamily_ne_zero {k : ℕ} (hk : k < Int.gcd p q) (u t : ℝ) :
    deriv (torusLinkFamily p q u k) t ≠ 0 := by
  set a : ℝ := ((q / (Int.gcd p q : ℤ) : ℤ) : ℝ) with ha
  set b : ℝ := ((p / (Int.gcd p q : ℤ) : ℤ) : ℝ) with hb
  set c : ℝ := 2 * π * k * p / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) with hc
  set e : ℝ := -(2 * π * k * q / ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)) + π / 2 * u with he
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not, ha, hb, Int.cast_eq_zero, Int.cast_eq_zero] at hcon
    have h0 := isCoprime_div_gcd (lt_of_le_of_lt (Nat.zero_le _) hk)
    rw [hcon.1, hcon.2, isCoprime_zero_left] at h0
    exact not_isUnit_zero h0
  intro hd
  set f := torusLinkFamily p q u k with hf
  have hf' : f = fun x => bentRingPoint (coreRadius u) (bendAngle u) (a * x + c) (b * x + e) := by
    funext x
    simp only [hf, torusLinkFamily, torusLinkCoreAngle, torusLinkTubeAngle, ha, hb, hc, he]
    ring_nf
  have hdiff : DifferentiableAt ℝ f t :=
    ((contDiff_torusLinkFamily p q k).comp (contDiff_const.prodMk contDiff_id :
      ContDiff ℝ ∞ fun x : ℝ => (u, x))).differentiable (by simp) t
  have h := hdiff.hasDerivAt
  rw [hd] at h
  have hj : ∀ j : Fin 3, HasDerivAt (fun x => f x j) 0 t := fun j => by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t h
  -- a turn about the axis takes away the constant of the angle along the core
  set g := fun x => bentRingPoint (coreRadius u) (bendAngle u) (a * x) (b * x + e) with hg
  have hx : ∀ x, g x 0 = cos c * f x 0 + sin c * f x 1 ∧
      g x 1 = -sin c * f x 0 + cos c * f x 1 ∧ g x 2 = f x 2 := fun x => by
    simp only [hg, hf', bentRingPoint, cos_add (a * x), sin_add (a * x), PiLp.toLp_apply,
      Matrix.cons_val]
    refine ⟨?_, ?_, trivial⟩
    · linear_combination -(coreRadius u + (sin (b * x + e) - sin (bendAngle u)) /
        (1 - sin (bendAngle u) * sin (b * x + e))) * cos (a * x) * sin_sq_add_cos_sq c
    · linear_combination -(coreRadius u + (sin (b * x + e) - sin (bendAngle u)) /
        (1 - sin (bendAngle u) * sin (b * x + e))) * sin (a * x) * sin_sq_add_cos_sq c
  have hgj : ∀ j : Fin 3, HasDerivAt (fun x => g x j) 0 t := by
    intro j
    fin_cases j
    · exact ((((hj 0).const_mul (cos c)).fun_add ((hj 1).const_mul (sin c))).congr_of_eventuallyEq
        (.of_eq (funext fun x => (hx x).1))).congr_deriv (by simp)
    · exact ((((hj 0).const_mul (-sin c)).fun_add ((hj 1).const_mul (cos c))).congr_of_eventuallyEq
        (.of_eq (funext fun x => (hx x).2.1))).congr_deriv (by simp)
    · exact (hj 2).congr_of_eventuallyEq (.of_eq (funext fun x => (hx x).2.2))
  have hgs : ContDiff ℝ ∞ g := by
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp only [hg, Fin.zero_eta, Fin.isValue, bentRingPoint, Matrix.cons_val_zero,
      Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] <;>
      fun_prop (disch := exact fun x => (one_sub_sin_mul_sin_pos (cos_bendAngle_pos u) _).ne')
  have hg0 : HasDerivAt g 0 t := by
    have h := (hgs.differentiable (by simp) t).hasDerivAt
    suffices deriv g t = 0 by rwa [this] at h
    ext j
    simpa using ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t h).unique
      (hgj j)
  exact deriv_bentRingPoint_ne_zero (one_lt_coreRadius u) (cos_bendAngle_pos u) hab e t hg0.deriv

/-- The curves of a stage have period `2π`. -/
theorem periodic_torusLinkFamily (u : ℝ) (k : ℕ) :
    Function.Periodic (torusLinkFamily p q u k) (2 * π) := by
  intro t
  set a : ℤ := q / (Int.gcd p q : ℤ) with ha
  set b : ℤ := p / (Int.gcd p q : ℤ) with hb
  have e1 : torusLinkCoreAngle p q k (t + 2 * π) = torusLinkCoreAngle p q k t + a * (2 * π) := by
    rw [torusLinkCoreAngle, torusLinkCoreAngle, ← ha]; ring
  have e2 : torusLinkTubeAngle p q k (t + 2 * π) + π / 2 * u =
      torusLinkTubeAngle p q k t + π / 2 * u + b * (2 * π) := by
    rw [torusLinkTubeAngle, torusLinkTubeAngle, ← hb]; ring
  simp only [torusLinkFamily, bentRingPoint, e1, e2, cos_add_int_mul_two_pi,
    sin_add_int_mul_two_pi]

/-- A curve of a stage is smooth. -/
theorem contDiff_torusLinkFamily_stage (p q : ℤ) (u : ℝ) (k : ℕ) :
    ContDiff ℝ ∞ (torusLinkFamily p q u k) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => (u, t) := contDiff_const.prodMk contDiff_id
  have h' := (contDiff_torusLinkFamily p q k).comp h
  exact h'

/-- A stage of the family as a link of space. -/
def torusLinkStage (p q : ℤ) (u : ℝ) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (Int.gcd p q) :=
  Link.ofContDiff (fun k => torusLinkFamily p q u k)
    (fun k => contDiff_torusLinkFamily_stage p q u k) (fun k => periodic_torusLinkFamily u k)
    (fun k => deriv_torusLinkFamily_ne_zero k.isLt u)
    fun i j _ _ he =>
      ⟨Fin.ext (torusLinkFamily_eq_imp i.isLt j.isLt he).1,
        (torusLinkFamily_eq_imp i.isLt j.isLt he).2⟩

/-- Stereographic projection carries the first stage onto the torus link of the Clifford torus. -/
theorem toSphere_torusLinkStage_zero (p q : ℤ) :
    (torusLinkStage p q 0).toSphere = torusLink p q := by
  refine Link.ext fun i t => Subtype.ext ?_
  change (stereoInv (torusLinkFamily p q 0 i t) : EuclideanSpace ℝ (Fin 4)) = torusCurve p q i t
  simp only [torusLinkFamily, coreRadius, bendAngle, mul_zero, sin_zero, cos_zero, mul_one,
    add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  exact stereoInv_bentRingPoint _ _

/-- The first and the last stage of the family are isotopic. -/
theorem isotopicB_torusLinkStage (p q : ℤ) :
    (torusLinkStage p q 0).IsotopicB (torusLinkStage p q 1) :=
  Link.isotopic_of_curveFamily _ _ (fun u k => torusLinkFamily p q u k)
    (fun k => contDiff_torusLinkFamily p q k) (fun u _ k => periodic_torusLinkFamily u k)
    (fun u _ k => deriv_torusLinkFamily_ne_zero k.isLt u)
    (fun _ _ i j _ _ he => ⟨Fin.ext (torusLinkFamily_eq_imp i.isLt j.isLt he).1,
      (torusLinkFamily_eq_imp i.isLt j.isLt he).2⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- The link of space under the torus link `T(p, q)` of the Clifford torus is, in period one and up
to numbering, the link that winds `q` times along the core and `p` times round the tube. -/
theorem isIsotopic_torusLinkStage (p q : ℤ) :
    (torusLinkStage p q 0).toPeriodOne.IsIsotopic (Canon.Link.torusLink q p) := by
  have hg : Int.gcd (-q) (-p) = Int.gcd p q := by rw [Int.gcd_neg, Int.neg_gcd, Int.gcd_comm]
  have h := Canon.Link.torusLink_reverse_isIsotopic (-q) (-p)
  rw [neg_neg, neg_neg] at h
  refine ((Link.isIsotopic_toPeriodOne (isotopicB_torusLinkStage p q)).trans ?_).trans h
  refine Canon.Link.isIsotopic_of_curve_eq (Equiv.refl (Fin (Int.gcd p q)))
    (finCongr hg.symm) fun i => funext fun t => ?_
  show torusLinkFamily p q 1 i (2 * π * t) = Canon.Link.torusCurve (-q) (-p) i (-t)
  simp only [Canon.Link.torusCurve, hg, torusLinkFamily, torusLinkCoreAngle, torusLinkTubeAngle,
    bendAngle, coreRadius, mul_one, cos_pi_div_two, sin_pi_div_two, bentRingPoint,
    Canon.torusPoint, sin_zero, cos_zero, zero_mul, one_mul, sub_zero, div_one, one_pow,
    sin_add_pi_div_two, cos_add_pi_div_two, mul_zero,
    Int.neg_ediv_of_dvd (Int.gcd_dvd_left p q), Int.neg_ediv_of_dvd (Int.gcd_dvd_right p q)]
  have hd : (Int.gcd p q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt i.isLt)
  have hp : (Int.gcd p q : ℝ) * ((p / (Int.gcd p q : ℤ) : ℤ) : ℝ) = p := by
    exact_mod_cast Int.mul_ediv_cancel' (Int.gcd_dvd_left p q)
  have hq : (Int.gcd p q : ℝ) * ((q / (Int.gcd p q : ℤ) : ℤ) : ℝ) = q := by
    exact_mod_cast Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)
  push_cast
  generalize ((p / (Int.gcd p q : ℤ) : ℤ) : ℝ) = a at hp ⊢
  generalize ((q / (Int.gcd p q : ℤ) : ℤ) : ℝ) = b at hq ⊢
  generalize (Int.gcd p q : ℝ) = d at hd hp hq ⊢
  rw [← hp, ← hq]
  have e1 : ∀ x : ℝ, 2 * π * -b * -t + -(2 * π * -a * (x / (d * ((-b) ^ 2 + (-a) ^ 2)))) =
      b * (2 * π * t) + 2 * π * x * (d * a) / ((d * a) ^ 2 + (d * b) ^ 2) := fun x => by
    field_simp; ring
  have e2 : ∀ x : ℝ, 2 * π * -a * -t + 2 * π * -b * (x / (d * ((-b) ^ 2 + (-a) ^ 2))) =
      a * (2 * π * t) - 2 * π * x * (d * b) / ((d * a) ^ 2 + (d * b) ^ 2) := fun x => by
    field_simp; ring
  rw [e1, e2, show √2 + (2 - √2) = (2 : ℝ) by ring]

/-- The torus link `T(p, q)` of the 3-sphere is the image of a link of space whose period-one
form is isotopic to the link `T(q, p)` on the torus of revolution. -/
theorem exists_torusLink_eq_toSphere (p q : ℤ) :
    ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (Int.gcd p q),
      K.toSphere = torusLink p q ∧ K.toPeriodOne.IsIsotopic (Canon.Link.torusLink q p) :=
  ⟨_, toSphere_torusLinkStage_zero p q, isIsotopic_torusLinkStage p q⟩

end Knot
