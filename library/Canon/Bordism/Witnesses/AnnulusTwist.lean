/-
The twists of the annulus and their mapping cylinders.
-/
import Canon.Bordism.TwoCylinder
import Canon.Bordism.TwoMappingCylinder
import Canon.Lemmas.Bordism.CircleIsotopy
import Canon.Lemmas.Bordism.CylinderCollar
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Homotopy.Lifting

/-!
# Twists of the annulus

The annulus `[0, 1] × S¹` is the identity bordism of the circle.  For an integer `n`, the map
`(u, z) ↦ (u, exp (2π i n f(u)) z)`, with `f` a smooth step from `0` to `1` supported in the
middle third, is an orientation-preserving diffeomorphism of the annulus which is the identity
near both ends: the `n`-th power of the Dehn twist.  It therefore has a mapping cylinder, a
bordism of dimension three from the annulus to itself.

## Main definitions

* `BordismB.annulusTwist n`: the `n`-th power of the Dehn twist of the annulus.
* `BordismB.TwoBordism.annulusTwistCylinder n`: its mapping cylinder.

## Main results

* `BordismB.TwoBordism.not_equiv_cylinder_annulusTwistCylinder`: for `n ≠ 0` this is not
  equivalent to the cylinder over the annulus.  An equivalence would restrict on the square
  `[0, 1] × ([0, 1] × {1})` to a map to the circle which is `1` on three edges and winds `-n`
  times on the fourth; lifted to the line, it shows `n = 0`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace BordismB

/-- The angle of the `n`-th power of the twist: `(u, θ) ↦ θ + 2π n f(u)`, where `f` is the
smooth step from `0` on `u ≤ 1 / 3` to `1` on `2 / 3 ≤ u`. -/
def annulusTwistAngle (n : ℤ) (q : ℝ × ℝ) : ℝ :=
  q.2 + n * (2 * Real.pi) * Real.smoothTransition (3 * q.1 - 1)

/-- The angle of a twist depends smoothly on the level and on the angle. -/
theorem contDiff_annulusTwistAngle (n : ℤ) : ContDiff ℝ ∞ (annulusTwistAngle n) :=
  contDiff_snd.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_fst).sub contDiff_const)))

/-- The angle of a twist commutes with whole turns. -/
theorem annulusTwistAngle_add_int_mul (n : ℤ) (s θ : ℝ) (k : ℤ) :
    annulusTwistAngle n (s, θ + k * (2 * Real.pi)) =
      annulusTwistAngle n (s, θ) + k * (2 * Real.pi) := by
  simp only [annulusTwistAngle]
  ring

/-- On `u ≤ 1 / 3` the twists do not turn. -/
theorem annulusTwistAngle_of_le (n : ℤ) {s : ℝ} (hs : s ≤ 1 / 3) (θ : ℝ) :
    annulusTwistAngle n (s, θ) = θ := by
  simp [annulusTwistAngle, Real.smoothTransition.zero_of_nonpos (show 3 * s - 1 ≤ 0 by linarith)]

/-- On `2 / 3 ≤ u` the `n`-th twist turns by `n` whole turns. -/
theorem annulusTwistAngle_of_ge (n : ℤ) {s : ℝ} (hs : 2 / 3 ≤ s) (θ : ℝ) :
    annulusTwistAngle n (s, θ) = θ + n * (2 * Real.pi) := by
  simp [annulusTwistAngle, Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * s - 1 by linarith)]

/-- The `n`-th twist of `[0, 1] × S¹` followed by the `k`-th is the identity when
`n + k = 0`. -/
theorem levelTwist_annulusTwistAngle_cancel {n k : ℤ} (h : k + n = 0)
    (p : Icc (0 : ℝ) 1 × Circle) :
    Circle.levelTwist (annulusTwistAngle k) (Circle.levelTwist (annulusTwistAngle n) p) = p := by
  rw [Circle.levelTwist_levelTwist (annulusTwistAngle_add_int_mul k)]
  have e : (fun q : ℝ × ℝ => annulusTwistAngle k (q.1, annulusTwistAngle n q)) =
      fun q => q.2 := by
    funext q
    have h' : (k : ℝ) + n = 0 := by exact_mod_cast h
    simp only [annulusTwistAngle]
    linear_combination (2 * Real.pi * Real.smoothTransition (3 * q.1 - 1)) * h'
  rw [e, Circle.levelTwist_snd]

/-- The `n`-th twist as a diffeomorphism of the product `[0, 1] × S¹`. -/
def annulusTwistProd (n : ℤ) :
    (Icc (0 : ℝ) 1 × Circle) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), (𝓡∂ 1).prod (𝓡 1)⟯
      (Icc (0 : ℝ) 1 × Circle) where
  toFun := Circle.levelTwist (annulusTwistAngle n)
  invFun := Circle.levelTwist (annulusTwistAngle (-n))
  left_inv := levelTwist_annulusTwistAngle_cancel (by ring)
  right_inv := levelTwist_annulusTwistAngle_cancel (by ring)
  contMDiff_toFun :=
    Circle.contMDiff_levelTwist (contDiff_annulusTwistAngle n) (annulusTwistAngle_add_int_mul n)
  contMDiff_invFun :=
    Circle.contMDiff_levelTwist (contDiff_annulusTwistAngle (-n))
      (annulusTwistAngle_add_int_mul (-n))

/-- A twist fixes the points of the levels `u ≤ 1 / 3`. -/
theorem annulusTwistProd_of_le (n : ℤ) {p : Icc (0 : ℝ) 1 × Circle} (hp : (p.1 : ℝ) ≤ 1 / 3) :
    annulusTwistProd n p = p :=
  Circle.levelTwist_of_eq_snd fun _ => annulusTwistAngle_of_le n hp _

/-- A twist fixes the points of the levels `2 / 3 ≤ u`. -/
theorem annulusTwistProd_of_ge (n : ℤ) {p : Icc (0 : ℝ) 1 × Circle} (hp : 2 / 3 ≤ (p.1 : ℝ)) :
    annulusTwistProd n p = p :=
  (Circle.levelTwist_of_eq_lift (D := fun t => t + n * (2 * Real.pi)) (d := id)
    (fun t => by rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, id])
    fun _ => annulusTwistAngle_of_ge n hp _).trans rfl

/-- The `n`-th power of the Dehn twist of the annulus, the cylinder over the circle. -/
def annulusTwist (n : ℤ) :
    (cylinder circle).carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ (cylinder circle).carrier :=
  ((cylinderDiffeomorph circle).trans (annulusTwistProd n)).trans
    (cylinderDiffeomorph circle).symm

/-- A twist of the annulus preserves its orientation. -/
theorem preserves_annulusTwist (n : ℤ) :
    (cylinder circle).orientation.Preserves (cylinder circle).orientation (annulusTwist n) :=
  ((preserves_cylinderDiffeomorph circle).diffeomorph_trans
    (preserves_prod_of_eq_self_near_zero circle (annulusTwistProd n) (ε := 1 / 3) (by norm_num)
      fun _ hp => annulusTwistProd_of_le n hp.le)).diffeomorph_trans
    (preserves_cylinderDiffeomorph_symm circle)

/-- A twist of the annulus is the identity on the collar of the incoming circle. -/
theorem annulusTwist_inCollar (n : ℤ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × circle.carrier, p.1.1 0 < ε →
      annulusTwist n ((cylinder circle).inCollar p) = (cylinder circle).inCollar p :=
  ⟨1 / 3, by norm_num, fun p hp =>
    congrArg (cylinderDiffeomorph circle).symm (annulusTwistProd_of_le n
      ((cylinderInCollar_fst (X := Circle) p).trans_le
        ((collarProfile_le_self (Manifold.halfLineCoord_nonneg p.1)).trans hp.le)))⟩

/-- A twist of the annulus is the identity on the collar of the outgoing circle. -/
theorem annulusTwist_outCollar (n : ℤ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × circle.carrier, p.1.1 0 < ε →
      annulusTwist n ((cylinder circle).outCollar p) = (cylinder circle).outCollar p :=
  ⟨1 / 3, by norm_num, fun p hp =>
    congrArg (cylinderDiffeomorph circle).symm (annulusTwistProd_of_ge n (by
      have h := collarProfile_le_self (Manifold.halfLineCoord_nonneg p.1)
      have h' : Manifold.halfLineCoord p.1 < 1 / 3 := hp
      have e : (((cylinderOutCollar Circle p).1 : ℝ)) =
          1 - collarProfile (Manifold.halfLineCoord p.1) := cylinderOutCollar_fst p
      show 2 / 3 ≤ (((cylinderOutCollar Circle p).1 : ℝ))
      linarith))⟩

/-- The angle by which a twist moves the point `(u, exp (i θ))`. -/
theorem annulusTwist_apply_exp (n : ℤ) (u : Icc (0 : ℝ) 1) (θ : ℝ) :
    (show Icc (0 : ℝ) 1 × Circle from annulusTwist n (u, Circle.exp θ)) =
      (u, Circle.exp (annulusTwistAngle n (u, θ))) :=
  Circle.levelTwist_exp (annulusTwistAngle_add_int_mul n) u θ

/-- The inverse of a twist turns the point `(u, exp (i θ))` backwards. -/
theorem annulusTwist_symm_apply_exp (n : ℤ) (u : Icc (0 : ℝ) 1) (θ : ℝ) :
    (show Icc (0 : ℝ) 1 × Circle from (annulusTwist n).symm (u, Circle.exp θ)) =
      (u, Circle.exp (annulusTwistAngle (-n) (u, θ))) :=
  Circle.levelTwist_exp (annulusTwistAngle_add_int_mul (-n)) u θ

namespace TwoBordism

/-- The mapping cylinder of the `n`-th power of the Dehn twist of the annulus, a bordism from
the annulus to itself. -/
def annulusTwistCylinder (n : ℤ) :
    TwoBordism (BordismB.cylinder circle) (BordismB.cylinder circle) :=
  mappingCylinder (S := BordismB.cylinder circle) (T := BordismB.cylinder circle)
    (annulusTwist n) (preserves_annulusTwist n) (annulusTwist_inCollar n)
    (annulusTwist_outCollar n)

/-- The mapping cylinder of a non-zero power of the Dehn twist is not equivalent to the cylinder:
an equivalence would shrink the winding of the twist to a constant, relative to the ends. -/
theorem not_equiv_cylinder_annulusTwistCylinder {n : ℤ} (hn : n ≠ 0) :
    ¬ (cylinder (BordismB.cylinder circle)).Equiv (annulusTwistCylinder n) := by
  rintro ⟨Φ, -, ε, hε, hs, ht, hi, ho⟩
  have h0 : (Manifold.halfLineMk 0).1 0 < ε := by simpa [Manifold.halfLineMk] using hε
  have hbot : ∀ {X : Type} (x : X), cylinderInCollar X (Manifold.halfLineMk 0, x) = (⊥, x) :=
    fun x => Prod.ext (Subtype.ext ((cylinderInCollar_fst_eq_zero_iff _).2
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) rfl
  have htop : ∀ {X : Type} (x : X), cylinderOutCollar X (Manifold.halfLineMk 0, x) = (⊤, x) :=
    fun x => Prod.ext (Subtype.ext ((cylinderOutCollar_fst_eq_one_iff _).2
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) rfl
  have hΦs : ∀ q : Icc (0 : ℝ) 1 × Circle, Φ (⊥, q) = (⊥, q) := fun q =>
    (congrArg Φ (hbot q).symm).trans ((hs (Manifold.halfLineMk 0, q) h0).trans (hbot q))
  have hΦt : ∀ q : Icc (0 : ℝ) 1 × Circle, Φ (⊤, q) = (⊤, (annulusTwist n).symm q) := fun q =>
    (congrArg Φ (htop q).symm).trans
      ((ht (Manifold.halfLineMk 0, q) h0).trans (htop ((annulusTwist n).symm q)))
  have hΦi : ∀ (u : Icc (0 : ℝ) 1) (z : Circle),
      Φ (u, ((⊥ : Icc (0 : ℝ) 1), z)) = (u, (⊥, z)) := fun u z =>
    (congrArg (fun w => Φ (u, w)) (hbot z).symm).trans
      ((hi (Manifold.halfLineMk 0, (u, z)) h0).trans (congrArg (Prod.mk u) (hbot z)))
  have hΦo : ∀ (u : Icc (0 : ℝ) 1) (z : Circle),
      Φ (u, ((⊤ : Icc (0 : ℝ) 1), z)) = (u, (⊤, z)) := fun u z =>
    (congrArg (fun w => Φ (u, w)) (htop z).symm).trans
      ((ho (Manifold.halfLineMk 0, (u, z)) h0).trans (congrArg (Prod.mk u) (htop z)))
  let pr : Icc (0 : ℝ) 1 × (Icc (0 : ℝ) 1 × Circle) → Circle := fun w => w.2.2
  have hc : Continuous fun q : Icc (0 : ℝ) 1 × (Icc (0 : ℝ) 1 × Circle) => pr (Φ q) :=
    (continuous_snd.comp continuous_snd).comp Φ.continuous
  let H : C(unitInterval × unitInterval, Circle) :=
    ⟨fun q => pr (Φ (q.1, (q.2, (1 : Circle)))),
      hc.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))⟩
  have cov := Circle.isCoveringMap_exp
  have H0 : ∀ s, H (0, s) =
      Circle.exp ((ContinuousMap.const unitInterval (0 : ℝ)) s) := fun s =>
    (congrArg pr (hΦs (s, 1))).trans Circle.exp_zero.symm
  let L := cov.liftHomotopy H (ContinuousMap.const _ 0) H0
  have hL : ∀ q, Circle.exp (L q) = H q := congrFun (cov.liftHomotopy_lifts H _ H0)
  have hL0 : ∀ s, L (0, s) = 0 := cov.liftHomotopy_zero H _ H0
  have hedge : ∀ (c : unitInterval), (∀ u, H (u, c) = 1) → ∀ u, L (u, c) = 0 := fun c hc1 u => by
    have := cov.const_of_comp (g := fun v => L (v, c))
      (L.continuous.comp (Continuous.prodMk_left c))
      (fun a a' => by rw [hL, hL, hc1, hc1]) u 0
    rw [this, hL0]
  have hi1 : ∀ u, H (u, 0) = 1 := fun u => congrArg pr (hΦi u 1)
  have ho1 : ∀ u, H (u, 1) = 1 := fun u => congrArg pr (hΦo u 1)
  let K : unitInterval → ℝ := fun s => annulusTwistAngle (-n) ((s : ℝ), 0)
  have hK : Continuous K :=
    (contDiff_annulusTwistAngle (-n)).continuous.comp
      (continuous_subtype_val.prodMk continuous_const)
  have htop1 : ∀ s, H (1, s) = Circle.exp (K s) := fun s =>
    (congrArg pr (hΦt (s, 1))).trans ((congrArg (fun z => pr (⊤,
      (show Icc (0 : ℝ) 1 × Circle from (annulusTwist n).symm (s, z)))) Circle.exp_zero.symm).trans
      (congrArg Prod.snd (annulusTwist_symm_apply_exp n s 0)))
  have hLK : (fun s => L (1, s)) = K := cov.eq_of_comp_eq
    (L.continuous.comp (Continuous.prodMk_right 1)) hK
    (funext fun s => (hL (1, s)).trans (htop1 s)) 0
    ((hedge 0 hi1 1).trans (annulusTwistAngle_of_le (-n) (by norm_num) 0).symm)
  have h1 : K 1 = 0 := (congrFun hLK 1).symm.trans (hedge 1 ho1 1)
  rw [show K 1 = 0 + (-n : ℤ) * (2 * Real.pi) from annulusTwistAngle_of_ge (-n) (by norm_num) 0]
    at h1
  simp [Real.pi_ne_zero, hn] at h1

end TwoBordism

end BordismB
