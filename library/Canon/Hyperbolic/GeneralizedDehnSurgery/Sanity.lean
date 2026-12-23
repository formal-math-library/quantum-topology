/-
Tests of generalized Dehn surgery coefficients.
-/
import Canon.Hyperbolic.GeneralizedDehnSurgery
import Canon.Hyperbolic.ComplexLength.Sanity
import Canon.Hyperbolic.CuspBasis.Sanity
import Canon.Hyperbolic.DevelopingPair.Sanity
import Canon.Lemmas.DehnSurgeryCompleteness.CompleteNear
import Canon.Lemmas.DehnSurgeryCompleteness.FiniteVolume
import Canon.Lemmas.DehnSurgeryCompleteness.FlaredEnd
import Canon.Lemmas.DehnSurgeryCompleteness.RaisedCusp
import Canon.Lemmas.Hyperbolic.CuspDeformationPath
import Canon.Lemmas.Hyperbolic.CuspDeformationPaths
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.CuspTubeLift
import Canon.Lemmas.Hyperbolic.HoroballNest
import Canon.Lemmas.Hyperbolic.InvariantCuspHoroball
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Canon.Lemmas.Hyperbolic.TranslationDistance
import Canon.Lemmas.Hyperbolic.TubeEndLattice
import Canon.Lemmas.Hyperbolic.TubeReverse

/-!
# Generalized Dehn surgery: tests

The example throughout is the model deformation of a cusp: for a complete structure whose group
consists of horizontal translations, the developing pairs `cuspDeformation hΓ w`, `w ∈ ℂ`, in
which the translation by `c` has holonomy `Z ↦ exp (w c) Z + (exp (w c) - 1) / w`, and the path
`cuspDeformationPath hΓ w`, which is `s ↦ cuspDeformation hΓ (s w)`. Here `m` and `l` are the
translations by `a` and `b`, linearly independent over `ℝ`; where a complex length or a
coefficient is asserted, `m` and `l` are assumed to generate the group.

* Generators: the meridian and the longitude of a cusp of a cusp basis generate the group of a
  cusp (`CompleteStructure.CuspBasis.isCuspGenerators`), and so do two independent translations
  that generate the whole group (`CompleteStructure.isCuspGenerators_of_translations`); a basis
  may be changed by an integer matrix of determinant `± 1`
  (`CompleteStructure.IsCuspGenerators.zpow_mul_zpow`), generators commute and are not the
  identity. A pair with a trivial element, a pair `(m ^ 2, l)`, any pair in the group of a rank
  one cusp and any pair in the group of a compact `X` do not generate the group of a cusp
  (`CompleteStructure.not_isCuspGenerators_one_left`, `CompleteStructure.not_isCuspGenerators_sq`,
  `CompleteStructure.not_isCuspGenerators_rankOneModel`,
  `CompleteStructure.not_isCuspGenerators_of_compactSpace`); such pairs have neither a complex
  length nor a coefficient, finite or infinite, for any hyperbolic structure
  (`not_isComplexLength_one_left`, `not_isComplexLength_sq`,
  `not_isComplexLength_of_compactSpace`, `not_hasDehnSurgeryCoefficient_one_left`,
  `not_hasDehnSurgeryCoefficient_sq`, `not_hasDehnSurgeryCoefficient_rankOneModel`,
  `not_hasDehnSurgeryCoefficient_of_compactSpace`).
* Tube ends: for `w ≠ 0` the end is a tube end of `cuspDeformation hΓ w` whose lifted holonomies
  are `w a` and `w b` (`isTubeEnd_cuspDeformation`: the developing map wraps a horoball around
  the geodesic from `-1 / w` to `∞`); at a tube end the holonomies have a common axis with the
  given complex lengths (`IsTubeEnd.hasAxisLengths`); exchanging the generators exchanges the
  lengths and reversing the axis changes their signs (`IsTubeEnd.symm`, `IsTubeEnd.neg`).
* Tube ends along a directed geodesic: the form with the lifted holonomy of the two generators
  and the form with a direction of the geodesic and the lifted holonomy of the whole group agree
  (`isTubeEnd_iff_exists_isTubeEndAlong`).
* Ends with an axis: a tube end has its geodesic as an axis, with the same lifted holonomy
  (`IsTubeEndAlong.isAxialEndAlong`); the lifted holonomy of the group follows from that of the
  generators (`isAxialEndAlong_of_isTubeShift`); reversing the direction changes its sign
  (`IsAxialEndAlong.neg`).
* The complex length: that of `cuspDeformation hΓ w`, for the axis from `-1 / w` to `∞` directed
  towards `∞`, is `(x, y) ↦ w (x a + y b)`, so that the translation by `c` has the complex length
  `w c` (`isComplexLength_cuspDeformation`); this map and its negative are the only complex
  lengths of the end (`IsComplexLength.eq_or_eq_neg_of_cuspDeformation`); in particular the map
  with the values `w a + 2 π i` and `w b` at the generators is none, although the holonomies
  have these lengths along their axis as well: the lift sees the angle itself
  (`not_isComplexLength_cuspDeformation_add_two_pi`). The complex length is `0` exactly at a
  cusp (`isComplexLength_zero_iff`), and `0` and nothing else at the complete structure
  (`isComplexLength_developingPair_iff`, `CuspBasis.isComplexLength_developingPair_iff`). Off
  the cusps the holonomy of `m ^ a * l ^ b` is, in the coordinate along the axis, the isometry
  with complex length `L (a, b)` (`IsComplexLength.hol_zpow_mul_zpow_smul`): it moves the points
  of the axis by the signed distance `re (L (a, b))` in the direction of the axis
  (`IsComplexLength.hol_zpow_mul_zpow_smul_mk_zero`), this is the least distance by which it
  moves a point (`IsComplexLength.exists_dist_eq_and_forall_le`), and it is given by a matrix
  with trace `λ + λ⁻¹` for `λ = exp (L (a, b) / 2)` (`IsComplexLength.exists_trace_eq`). The
  complex length is a function on the group of the end: for other generators `m ^ p * l ^ q` and
  `m ^ r * l ^ s`, `p s - q r = ± 1`, it is composed with the change of coordinates
  (`IsComplexLength.zpow_mul_zpow`); the continuous logarithm of the developed image of every
  path from a point deep in the cusp to its translate increases by the complex length
  (`IsComplexLength.exists_horoball_forall_path_sub_eq`), which can be `4 π i` on an element
  with trivial holonomy (`exists_isComplexLength_eq_four_pi_mul_I`); exchanging the generators
  exchanges the coordinates and reversing the axis changes the sign (`IsComplexLength.swap`,
  `IsComplexLength.neg`). The lifted holonomies of a tube end, which the coefficient uses, are
  complex lengths (`IsTubeEnd.exists_isComplexLength`), and a complex length does not require a
  tube end (`isComplexLength_cuspCollar`).
* The complex length is well defined, for every hyperbolic structure: with respect to one
  coordinate there is at most one (`IsComplexLength.eq`), since a cusp has no axis
  (`IsCuspEnd.not_isAxialEndAlong`) and at an end with an axis the neighbourhood of the end and
  the logarithm of the developing map may be chosen freely (`IsAxialEndAlong.eq`); it depends on
  the coordinate only through the directed axis (`IsComplexLength.mul_affineMatrix`); and two
  complex lengths with respect to any two coordinates are equal or negatives of each other, for
  the two directions of the one axis (`IsComplexLength.eq_or_eq_neg`).
* Coefficients: a finite coefficient `(x, y)` is a solution of `L (x, y) = 2 π i` for a complex
  length `L` of a tube end (`hasDehnSurgeryCoefficient_coe_iff`), and `∞` is the coefficient of an
  end near which the structure is complete (`hasDehnSurgeryCoefficient_infty_iff`), as at a cusp
  (`IsCuspEnd.hasDehnSurgeryCoefficient`). At an end that is a cusp or a tube, and at every end if
  the volume is finite, `∞` means a cusp (`hasDehnSurgeryCoefficient_infty_iff_isCuspEnd`,
  `hasDehnSurgeryCoefficient_infty_iff_isCuspEnd_of_developedVolume_ne_top`), but a complete
  structure of infinite volume has the coefficient `∞` also at an end that flares out
  (`hasDehnSurgeryCoefficient_cuspFlip_iff`). A structure is complete exactly when all its
  coefficients are `∞` (`isComplete_iff_forall_hasDehnSurgeryCoefficient`); one coefficient `∞` is
  not enough (`exists_hasDehnSurgeryCoefficient_infty_not_isComplete`). The end of
  `cuspDeformation hΓ w` has the coefficient `(x, y)` with `x (w a) + y (w b) = 2 π i`
  (`hasDehnSurgeryCoefficient_cuspDeformation`), and no other than `± (x, y)`, in particular not
  `∞` (`HasDehnSurgeryCoefficient.eq_or_eq_neg_of_cuspDeformation`); the coefficient tends to `∞`
  as `w` tends to `0` (`tendsto_hasDehnSurgeryCoefficient_cuspDeformation`). The complete
  structure has coefficient `∞` and no other (`hasDehnSurgeryCoefficient_developingPair_iff`, and
  only with respect to translations that generate the group,
  `hasDehnSurgeryCoefficient_developingPair_infty_iff`;
  `CuspBasis.hasDehnSurgeryCoefficient_developingPair_iff`, with the six-cusped orbit space of a
  congruence subgroup of the Picard group as an instance of finite volume,
  `exists_cuspBasis_picardModel_hasDehnSurgeryCoefficient_iff`). The coefficient `(0, 0)` never
  occurs; a coefficient `(p, q)` of integers kills the holonomy of `m ^ p * l ^ q`, the curve that
  bounds a disc after Dehn filling (`HasDehnSurgeryCoefficient.hol_zpow_mul_zpow`), and for a
  coefficient `(t p, t q)` this holonomy is the rotation by the cone angle `2 π / t` about the
  axis (`HasDehnSurgeryCoefficient.exists_forall_hol_zpow_mul_zpow_smul_eq`); reversing the axis
  and exchanging the generators act as `(x, y) ↦ (-x, -y)` and `(x, y) ↦ (y, x)`.
* The collar of the model deformation, which is the model deformation restricted to the
  complement of a collar of the cusp, has the holonomy and the complex length of the model
  deformation, but its end is not a tube end and has no coefficient, finite or infinite, also for
  `w = 0`, where the holonomy is parabolic
  (`isComplexLength_cuspCollar`, `not_isTubeEnd_cuspCollar`,
  `not_hasDehnSurgeryCoefficient_cuspCollar`): the coefficient is not a function of the holonomy
  alone.
* Deformations: along the path `cuspDeformationPath hΓ w` the end has the complex length
  `(x, y) ↦ s w (x a + y b)` at the time `s`, which varies continuously from `0`
  (`isComplexLength_cuspDeformationPath`). The model of a rank two cusp has a hyperbolic
  structure with coefficient `d`, joined to the complete one by a path along which the complex
  lengths of the generators vary continuously from `(0, 0)`, exactly for `d ≠ (0, 0)`
  (`exists_path_hasDehnSurgeryCoefficient_cuspModel_iff`).
-/

noncomputable section

namespace Hyperbolic

open Complex Matrix Topology

/-! ### Horizontal translations -/

/-- The isometry `g` of `H³` is the horizontal translation by `c`: it maps `(z, t)` to
`(z + c, t)`. -/
abbrev IsTranslationBy (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (c : ℂ) : Prop :=
  ∀ p : UpperHalfSpace, g p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos

/-! ### Linear independence over the reals -/

/-- Two complex numbers that are linearly independent over `ℝ` stay so after multiplication by a
nonzero complex number. -/
theorem linearIndependent_mul_left {w a b : ℂ} (hw : w ≠ 0)
    (h : LinearIndependent ℝ ![a, b]) : LinearIndependent ℝ ![w * a, w * b] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  refine h s t ?_
  apply mul_left_cancel₀ hw
  simp only [Complex.real_smul] at hst ⊢
  linear_combination hst

/-- If `α` and `β` are linearly independent over `ℝ`, they are not both in `2 π i ℤ`. -/
theorem not_exp_eq_one_and_of_linearIndependent {α β : ℂ} (h : LinearIndependent ℝ ![α, β]) :
    ¬ (Complex.exp α = 1 ∧ Complex.exp β = 1) := by
  rintro ⟨h1, h2⟩
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h2
  rw [LinearIndependent.pair_iff] at h
  have h3 := h (k : ℝ) (-(n : ℝ)) (by
    simp only [Complex.real_smul, hn, hk]
    push_cast
    ring)
  have hk0 : k = 0 := by exact_mod_cast h3.1
  rw [hk0] at hk
  have h4 := h 0 1 (by simp [hk])
  exact one_ne_zero h4.2

/-- Real coefficients of a combination of two complex numbers that are linearly independent over
`ℝ` are determined by the combination. -/
theorem eq_and_eq_of_linearIndependent {α β : ℂ} (h : LinearIndependent ℝ ![α, β])
    {x y x' y' : ℝ} (hxy : (x : ℂ) * α + y * β = x' * α + y' * β) : x = x' ∧ y = y' := by
  rw [LinearIndependent.pair_iff] at h
  have := h (x - x') (y - y') (by
    simp only [Complex.real_smul]
    push_cast
    linear_combination hxy)
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- Two complex numbers that are linearly independent over `ℝ` are not both purely imaginary. -/
theorem re_ne_zero_or_of_linearIndependent {α β : ℂ} (h : LinearIndependent ℝ ![α, β]) :
    α.re ≠ 0 ∨ β.re ≠ 0 := by
  by_contra hcon
  push Not at hcon
  rw [LinearIndependent.pair_iff] at h
  by_cases hb0 : β.im = 0
  · have hβ : β = 0 := Complex.ext (by simpa using hcon.2) (by simpa using hb0)
    exact one_ne_zero (h 0 1 (by simp [hβ])).2
  · have := h β.im (-α.im) (by
      apply Complex.ext <;> simp [hcon.1, hcon.2]
      ring)
    exact hb0 this.1

/-! ### Complex lengths of words -/

open UpperHalfSpace in
/-- If `h₁` and `h₂` have complex lengths `u` and `v` along a common axis and
`p u + q v = 2 π i` for integers `p` and `q`, then `h₁ ^ p * h₂ ^ q` is the identity: it
translates by `0` along the axis and rotates by a full turn about it. -/
theorem HasAxisLengths.zpow_mul_zpow_eq_one {h₁ h₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {u v : ℂ}
    (h : HasAxisLengths h₁ h₂ u v) {p q : ℤ} (hpq : (p : ℂ) * u + q * v = 2 * Real.pi * I) :
    h₁ ^ p * h₂ ^ q = 1 := by
  obtain ⟨g, hg⟩ := h
  have key : ∀ (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (c : ℂ),
      (∀ x, f (g • x) = g • axial c x) → ∀ (n : ℤ) (x : UpperHalfSpace),
        (f ^ n) (g • x) = g • axial (n * c) x := by
    intro f c hf n
    have hinv : ∀ y, f⁻¹ (g • y) = g • axial (-c) y := by
      intro y
      have h1 := hf (axial (-c) y)
      rw [← axial_add, add_neg_cancel, axial_zero] at h1
      rw [← h1, IsometryEquiv.inv_apply_self]
    induction n using Int.induction_on with
    | zero => intro x; simp [axial_zero]
    | succ n ih =>
      intro x
      rw [_root_.zpow_add_one, IsometryEquiv.mul_apply, hf, ih]
      push_cast
      rw [add_mul, one_mul, axial_add]
    | pred n ih =>
      intro x
      rw [_root_.zpow_sub_one, IsometryEquiv.mul_apply, hinv, ih]
      push_cast
      rw [sub_mul, one_mul, sub_eq_add_neg, axial_add]
  refine IsometryEquiv.ext fun y => ?_
  obtain ⟨x, rfl⟩ : ∃ x, g • x = y := ⟨g⁻¹ • y, smul_inv_smul g y⟩
  rw [IsometryEquiv.mul_apply, key h₂ v (fun x => (hg x).2), key h₁ u (fun x => (hg x).1),
    ← axial_add, hpq]
  have := axial_add_two_pi_I 0 x
  rw [zero_add, axial_zero] at this
  rw [this]
  rfl

open UpperHalfSpace in
/-- An isometry whose complex length along an axis is a multiple of `2 π i` is the identity. -/
theorem HasAxisLengths.eq_one_of_exp_eq_one {h₁ h₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {u v : ℂ}
    (h : HasAxisLengths h₁ h₂ u v) (hu : Complex.exp u = 1) : h₁ = 1 := by
  obtain ⟨g, hg⟩ := h
  refine IsometryEquiv.ext fun y => ?_
  obtain ⟨x, rfl⟩ : ∃ x, g • x = y := ⟨g⁻¹ • y, smul_inv_smul g y⟩
  have h2 : Real.exp u.re = 1 := by rw [← Complex.norm_exp, hu, norm_one]
  have h3 : axial u x = x :=
    UpperHalfSpace.ext (by rw [axial_z, hu, one_mul]) (by rw [axial_t, h2, one_mul])
  rw [(hg x).1, h3]
  rfl

open UpperHalfSpace in
/-- Two isometries with a common axis whose derivatives at a common fixed point at infinity
are `1` are trivial: no parabolic isometry has an axis. -/
theorem HasAxisLengths.eq_one_of_hasFixedPointLogs_zero {h₁ h₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {u v : ℂ} (hax : HasAxisLengths h₁ h₂ u v) (h0 : HasFixedPointLogs h₁ h₂ 0 0) :
    h₁ = 1 ∧ h₂ = 1 := by
  have h1 : Complex.exp u = 1 ∧ Complex.exp v = 1 := by
    rcases h0.exp_eq_or hax.hasFixedPointLogs with h1 | h1
    · simpa using h1
    · simpa using h1
  exact ⟨hax.eq_one_of_exp_eq_one h1.1, hax.symm.eq_one_of_exp_eq_one h1.2⟩

namespace CompleteStructure

/-! ### Generators of the group of a cusp -/

variable {X : Type*} [TopologicalSpace X]

variable {S : CompleteStructure X} {k : ℕ}

/-- The meridian and the longitude of a cusp of a cusp basis generate the group of a cusp. -/
theorem CuspBasis.isCuspGenerators (c : S.CuspBasis k) (i : Fin k) :
    S.IsCuspGenerators (c.meridian i) (c.longitude i) := by
  obtain ⟨g, a, b, hli, hm, hl, hsep, -⟩ := c.isCuspBasis
  exact ⟨g i, a i, b i, hli i, hm i, hl i, fun γ hγ hne => (hsep i i γ hγ hne).2⟩

/-- Two translations by complex numbers that are linearly independent over `ℝ` generate the
group of a cusp when they generate the whole group `Γ`. -/
theorem isCuspGenerators_of_translations {a b : ℂ} {m l : S.Γ}
    (hm : IsTranslationBy m a) (hl : IsTranslationBy l b)
    (hab : LinearIndependent ℝ ![a, b])
    (hgen : ∀ γ ∈ S.Γ, γ ∈ Subgroup.closure
      {(m : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l : UpperHalfSpace ≃ᵢ UpperHalfSpace)}) :
    S.IsCuspGenerators m l :=
  ⟨1, a, b, hab, fun p => by rw [one_smul, one_smul, hm]; rfl,
    fun p => by rw [one_smul, one_smul, hl]; rfl, fun γ hγ _ => hgen γ hγ⟩

/-- Exchanging the two generators of the group of a cusp. -/
theorem IsCuspGenerators.symm {m l : S.Γ} (h : S.IsCuspGenerators m l) :
    S.IsCuspGenerators l m := by
  obtain ⟨g, a, b, hab, hm, hl, hsep⟩ := h
  refine ⟨g, b, a, ?_, hl, hm, fun γ hγ hne => ?_⟩
  · rw [LinearIndependent.pair_iff] at hab ⊢
    intro s t hst
    exact and_comm.1 (hab t s (by rw [add_comm]; exact hst))
  · rw [Set.pair_comm]
    exact hsep γ hγ hne

/-- Generators of the group of a cusp are not the identity. -/
theorem IsCuspGenerators.ne_one {m l : S.Γ} (h : S.IsCuspGenerators m l) : m ≠ 1 ∧ l ≠ 1 := by
  obtain ⟨g, a, b, hab, hm, hl, -⟩ := h
  have key : ∀ (γ : S.Γ) (w : ℂ), w ≠ 0 →
      (∀ p, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) = g • UpperHalfSpace.shift w p) →
      γ ≠ 1 := by
    rintro γ w hw hγ rfl
    have h1 := hγ (UpperHalfSpace.mk 0 1 one_pos)
    have h2 : g • UpperHalfSpace.mk 0 1 one_pos =
        g • UpperHalfSpace.shift w (UpperHalfSpace.mk 0 1 one_pos) := h1
    have h3 := congrArg UpperHalfSpace.z (smul_left_cancel g h2)
    simp only [UpperHalfSpace.shift, UpperHalfSpace.mk_z, zero_add] at h3
    exact hw h3.symm
  exact ⟨key m a (hab.ne_zero 0) hm, key l b (hab.ne_zero 1) hl⟩

/-- No pair with a trivial element generates the group of a cusp; in particular hyperbolic space
itself, whose group is trivial, has no cusp. -/
theorem not_isCuspGenerators_one_left (l : S.Γ) : ¬ S.IsCuspGenerators 1 l := fun h =>
  h.ne_one.1 rfl

/-- The basis of the group of a cusp may be changed by an integer matrix of determinant `1` or
`-1`. -/
theorem IsCuspGenerators.zpow_mul_zpow {m l : S.Γ} (h : S.IsCuspGenerators m l) {p q r s : ℤ}
    (hd : p * s - q * r = 1 ∨ p * s - q * r = -1) :
    S.IsCuspGenerators (m ^ p * l ^ q) (m ^ r * l ^ s) := by
  obtain ⟨g, a, b, hab, hm, hl, hsep⟩ := h
  have hm' : ∀ pt, ((m ^ p * l ^ q : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • pt) =
      g • UpperHalfSpace.shift (p * a + q * b) pt := fun pt =>
    zpow_mul_zpow_apply_smul hm hl p q pt
  have hl' : ∀ pt, ((m ^ r * l ^ s : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • pt) =
      g • UpperHalfSpace.shift (r * a + s * b) pt := fun pt =>
    zpow_mul_zpow_apply_smul hm hl r s pt
  refine ⟨g, p * a + q * b, r * a + s * b, ?_, hm', hl', fun γ hγ hne => ?_⟩
  · rw [LinearIndependent.pair_iff] at hab ⊢
    intro u v huv
    obtain ⟨h1, h2⟩ := hab (u * p + v * r) (u * q + v * s) (by
      simp only [Complex.real_smul] at huv ⊢
      push_cast
      linear_combination huv)
    have hu : u * ((p : ℝ) * s - q * r) = 0 := by
      linear_combination (s : ℝ) * h1 - (r : ℝ) * h2
    have hv : v * ((p : ℝ) * s - q * r) = 0 := by
      linear_combination (p : ℝ) * h2 - (q : ℝ) * h1
    have hd' : (p : ℝ) * s - q * r ≠ 0 := by
      rcases hd with hd | hd
      · have : ((p * s - q * r : ℤ) : ℝ) = 1 := by rw [hd]; norm_num
        push_cast at this
        rw [this]
        norm_num
      · have : ((p * s - q * r : ℤ) : ℝ) = -1 := by rw [hd]; norm_num
        push_cast at this
        rw [this]
        norm_num
    exact ⟨(mul_eq_zero.1 hu).resolve_right hd', (mul_eq_zero.1 hv).resolve_right hd'⟩
  · have hmem := hsep γ hγ hne
    rw [mem_closure_pair_iff_of_shift hm hl] at hmem
    rw [mem_closure_pair_iff_of_shift hm' hl']
    obtain ⟨x, y, hxy⟩ := hmem
    rcases hd with hd | hd
    · have hd' : (p : ℂ) * s - q * r = 1 := by exact_mod_cast hd
      refine ⟨x * s - y * r, -(x * q) + y * p, fun pt => ?_⟩
      rw [hxy]
      congr 2
      push_cast
      linear_combination (-(x : ℂ) * a - y * b) * hd'
    · have hd' : (p : ℂ) * s - q * r = -1 := by exact_mod_cast hd
      refine ⟨-(x * s - y * r), -(-(x * q) + y * p), fun pt => ?_⟩
      rw [hxy]
      congr 2
      push_cast
      linear_combination ((x : ℂ) * a + y * b) * hd'

/-- The old generators in terms of the new ones after a change of basis: with `d = p s - q r`,
`(m ^ p * l ^ q) ^ s * (m ^ r * l ^ s) ^ (-q) = m ^ d` and
`(m ^ p * l ^ q) ^ (-r) * (m ^ r * l ^ s) ^ p = l ^ d`. -/
theorem IsCuspGenerators.zpow_mul_zpow_zpow {m l : S.Γ} (h : S.IsCuspGenerators m l)
    (p q r s : ℤ) :
    (m ^ p * l ^ q) ^ s * (m ^ r * l ^ s) ^ (-q) = m ^ (p * s - q * r) ∧
      (m ^ p * l ^ q) ^ (-r) * (m ^ r * l ^ s) ^ p = l ^ (p * s - q * r) := by
  obtain ⟨g, a, b, -, hm, hl, -⟩ := h
  have hm' : ∀ pt, ((m ^ p * l ^ q : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • pt) =
      g • UpperHalfSpace.shift (p * a + q * b) pt := fun pt =>
    zpow_mul_zpow_apply_smul hm hl p q pt
  have hl' : ∀ pt, ((m ^ r * l ^ s : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • pt) =
      g • UpperHalfSpace.shift (r * a + s * b) pt := fun pt =>
    zpow_mul_zpow_apply_smul hm hl r s pt
  constructor
  · apply Subtype.ext
    refine IsometryEquiv.ext fun x => ?_
    have hx : x = g • (g⁻¹ • x) := (smul_inv_smul g x).symm
    rw [hx]
    have h1 := zpow_mul_zpow_apply_smul hm' hl' s (-q) (g⁻¹ • x)
    have h2 := zpow_mul_zpow_apply_smul hm hl (p * s - q * r) 0 (g⁻¹ • x)
    simp only [zpow_zero, mul_one] at h2
    refine h1.trans (Eq.trans ?_ h2.symm)
    congr 2
    push_cast
    ring
  · apply Subtype.ext
    refine IsometryEquiv.ext fun x => ?_
    have hx : x = g • (g⁻¹ • x) := (smul_inv_smul g x).symm
    rw [hx]
    have h1 := zpow_mul_zpow_apply_smul hm' hl' (-r) p (g⁻¹ • x)
    have h2 := zpow_mul_zpow_apply_smul hm hl 0 (p * s - q * r) (g⁻¹ • x)
    simp only [zpow_zero, one_mul] at h2
    refine h1.trans (Eq.trans ?_ h2.symm)
    congr 2
    push_cast
    ring

/-- After a change of basis by an integer matrix of determinant `1` or `-1`, a homomorphism that
is nontrivial on one of the old generators is nontrivial on one of the new ones. -/
theorem IsCuspGenerators.map_ne_one_or {G : Type*} [Group G] {m l : S.Γ}
    (h : S.IsCuspGenerators m l) (f : S.Γ →* G) {p q r s : ℤ}
    (hd : p * s - q * r = 1 ∨ p * s - q * r = -1) (hne : f m ≠ 1 ∨ f l ≠ 1) :
    f (m ^ p * l ^ q) ≠ 1 ∨ f (m ^ r * l ^ s) ≠ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := h.zpow_mul_zpow_zpow p q r s
  have e1 : f m ^ (p * s - q * r) = 1 := by
    rw [← map_zpow, ← h1, map_mul, map_zpow, map_zpow, hcon.1, hcon.2, _root_.one_zpow,
      _root_.one_zpow, mul_one]
  have e2 : f l ^ (p * s - q * r) = 1 := by
    rw [← map_zpow, ← h2, map_mul, map_zpow, map_zpow, hcon.1, hcon.2, _root_.one_zpow,
      _root_.one_zpow, mul_one]
  rcases hd with hd | hd
  · rw [hd, zpow_one] at e1 e2
    exact hne.elim (fun h => h e1) fun h => h e2
  · rw [hd, _root_.zpow_neg, zpow_one, inv_eq_one] at e1 e2
    exact hne.elim (fun h => h e1) fun h => h e2

/-- A pair that generates a proper subgroup of the group of a cusp does not generate the group
of a cusp: the square of an element of `Γ` and another element never do. -/
theorem not_isCuspGenerators_sq (m l : S.Γ) : ¬ S.IsCuspGenerators (m ^ 2) l := by
  intro h'
  obtain ⟨g, a, b, hab, hm, hl, hsep⟩ := h'
  have hsq : ∀ q, ((m ^ 2 : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) q =
      (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) ((m : UpperHalfSpace ≃ᵢ UpperHalfSpace) q) :=
    fun q => by
      rw [pow_two]
      rfl
  have hcomm : (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) * ((m ^ 2 : S.Γ) : _) =
      ((m ^ 2 : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) * m := by
    refine IsometryEquiv.ext fun q => ?_
    show (m : UpperHalfSpace ≃ᵢ UpperHalfSpace)
        (((m ^ 2 : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) q) =
      ((m ^ 2 : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace)
        ((m : UpperHalfSpace ≃ᵢ UpperHalfSpace) q)
    rw [hsq, hsq]
  have hne := image_horoball_inter_horoball_nonempty_of_mul_eq_mul (hab.ne_zero 0)
    (hab.ne_zero 0) hm hm hcomm
  have hmem := hsep m m.2 hne
  rw [mem_closure_pair_iff_of_shift hm hl] at hmem
  obtain ⟨x, y, hxy⟩ := hmem
  have h2 := hm (UpperHalfSpace.mk 0 1 one_pos)
  rw [hsq, hxy, hxy] at h2
  have h3 := congrArg UpperHalfSpace.z (smul_left_cancel g h2)
  have h4 : (2 * (x : ℂ) - 1) * a + 2 * y * b = 0 := by
    simp only [UpperHalfSpace.shift, UpperHalfSpace.mk_z] at h3
    linear_combination h3
  rw [LinearIndependent.pair_iff] at hab
  obtain ⟨h5, -⟩ := hab (2 * x - 1) (2 * y) (by
    simp only [Complex.real_smul]
    push_cast
    linear_combination h4)
  have h6 : (2 * x - 1 : ℤ) = 0 := by exact_mod_cast h5
  omega

/-- Generators of the group of a cusp commute. -/
theorem IsCuspGenerators.commute {m l : S.Γ} (h : S.IsCuspGenerators m l) : Commute m l := by
  obtain ⟨g, a, b, -, hm, hl, -⟩ := h
  have h' := commute_conj_translation (moebius g) a b
  rw [← eq_conj_translation hm, ← eq_conj_translation hl] at h'
  exact Subtype.ext h'.eq

/-- Generators of the group of a cusp generate a free abelian group of rank two: a product of
powers of them is trivial only if both exponents vanish. -/
theorem IsCuspGenerators.zpow_mul_zpow_eq_one {m l : S.Γ} (h : S.IsCuspGenerators m l) {x y : ℤ}
    (hxy : m ^ x * l ^ y = 1) : x = 0 ∧ y = 0 := by
  obtain ⟨g, a, b, hab, hm, hl, -⟩ := h
  have h' : (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ x *
      (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ y = 1 := by
    have := congrArg Subtype.val hxy
    simpa using this
  rw [eq_conj_translation hm, eq_conj_translation hl] at h'
  exact zpow_mul_zpow_conj_translation_eq_one hab _ x y h'

/-- A cyclic group contains no generators of the group of a rank two cusp. -/
theorem not_isCuspGenerators_of_le_zpowers {τ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hτ : S.Γ ≤ Subgroup.zpowers τ) (m l : S.Γ) : ¬ S.IsCuspGenerators m l := by
  intro h
  obtain ⟨x, hx⟩ := Subgroup.mem_zpowers_iff.1 (hτ m.2)
  obtain ⟨y, hy⟩ := Subgroup.mem_zpowers_iff.1 (hτ l.2)
  have h1 : m ^ y * l ^ (-x) = 1 := by
    apply Subtype.ext
    show (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ y *
      (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ (-x) = 1
    rw [← hx, ← hy, ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add]
    have : x * y + y * -x = 0 := by ring
    rw [this, zpow_zero]
  obtain ⟨-, hx0⟩ := h.zpow_mul_zpow_eq_one h1
  have hx0' : x = 0 := by omega
  rw [hx0', zpow_zero] at hx
  exact h.ne_one.1 (Subtype.ext hx.symm)

/-- The rank one cusp, the orbit space of the group generated by one translation, has no
generators of the group of a rank two cusp. -/
theorem not_isCuspGenerators_rankOneModel (m l : rankOneModel.Γ) :
    ¬ rankOneModel.IsCuspGenerators m l :=
  not_isCuspGenerators_of_le_zpowers (τ := translation 1) le_rfl m l

/-- A compact space has no cusp: if `X` is compact, no two elements of `Γ` generate the group of
a cusp, since a parabolic translation moves some points by less than any given distance, while
the nontrivial elements of the group of a compact space move every point by at least a fixed
positive distance. -/
theorem not_isCuspGenerators_of_compactSpace [CompactSpace X] (m l : S.Γ) :
    ¬ S.IsCuspGenerators m l := by
  intro h
  have hm1 := h.ne_one.1
  obtain ⟨g, a, b, -, hm, -, -⟩ := h
  obtain ⟨K, hK, hcov⟩ := S.exists_isCompact_forall_exists_mem
  obtain ⟨ε, hε, hdisp⟩ := S.exists_pos_forall_le_dist_apply hK
  have hT0 : 0 < ‖a‖ / ε + 1 := by positivity
  set q : UpperHalfSpace := g • UpperHalfSpace.mk 0 (‖a‖ / ε + 1) hT0 with hq
  have hdist : dist q ((m : UpperHalfSpace ≃ᵢ UpperHalfSpace) q) < ε :=
    dist_apply_lt_of_shift hm hε (by
      show ‖a‖ / ε < ‖a‖ / ε + 1
      linarith)
  obtain ⟨γ, hγ, hγq⟩ := hcov q
  have hδ : γ * (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) * γ⁻¹ ∈ S.Γ :=
    S.Γ.mul_mem (S.Γ.mul_mem hγ m.2) (S.Γ.inv_mem hγ)
  have hδ1 : γ * (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) * γ⁻¹ ≠ 1 := by
    intro h1
    refine hm1 (Subtype.ext ?_)
    have e : (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) =
        γ⁻¹ * (γ * (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) * γ⁻¹) * γ := by group
    rw [e, h1]
    simp
  have h2 := hdisp (γ q) hγq _ hδ hδ1
  have e : (γ * (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) * γ⁻¹) (γ q) =
      γ ((m : UpperHalfSpace ≃ᵢ UpperHalfSpace) q) := by
    show γ ((m : UpperHalfSpace ≃ᵢ UpperHalfSpace) (γ⁻¹ (γ q))) = _
    rw [IsometryEquiv.inv_apply_self]
  rw [e, γ.dist_eq] at h2
  linarith

/-- In a group of horizontal translations, generators of the group of a cusp generate the whole
group: every element commutes with them, so it maps a point of the horoball of the cusp into
this horoball. -/
theorem IsCuspGenerators.mem_closure_of_translations {m l : S.Γ} (h : S.IsCuspGenerators m l)
    (hΓ : ∀ γ ∈ S.Γ, ∃ c : ℂ, IsTranslationBy γ c) :
    ∀ γ ∈ S.Γ, γ ∈ Subgroup.closure
      {(m : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l : UpperHalfSpace ≃ᵢ UpperHalfSpace)} := by
  intro γ hγ
  obtain ⟨g, a, b, hab, hm, hl, hsep⟩ := h
  obtain ⟨c, hc⟩ := hΓ γ hγ
  obtain ⟨c', hc'⟩ := hΓ m m.2
  have hcomm : γ * (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) =
      (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) * γ := by
    refine IsometryEquiv.ext fun q => ?_
    show γ ((m : UpperHalfSpace ≃ᵢ UpperHalfSpace) q) =
      (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) (γ q)
    rw [hc', hc, hc, hc']
    refine UpperHalfSpace.ext ?_ rfl
    simp only [UpperHalfSpace.mk_z]
    ring
  exact hsep γ hγ (image_horoball_inter_horoball_nonempty_of_mul_eq_mul (hab.ne_zero 0)
    (hab.ne_zero 0) hm hm hcomm)

end CompleteStructure

namespace DevelopingPair

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-! ### Tube ends -/

/-- At a tube end the holonomies of the two generators preserve a common geodesic, along which
they have the given complex lengths. -/
theorem IsTubeEnd.hasAxisLengths {P : DevelopingPair S.homeomorph} {m l : S.Γ} {L₁ L₂ : ℂ}
    (h : P.IsTubeEnd m l L₁ L₂) : HasAxisLengths (P.hol m) (P.hol l) L₁ L₂ := by
  obtain ⟨-, -, g, -, -, -, -, -, -, -, -, -, hg, -⟩ := h
  exact ⟨g, hg⟩

/-- Being a tube end does not depend on the order of the two generators. -/
theorem IsTubeEnd.symm {P : DevelopingPair S.homeomorph} {m l : S.Γ} {L₁ L₂ : ℂ}
    (h : P.IsTubeEnd m l L₁ L₂) : P.IsTubeEnd l m L₂ L₁ := by
  obtain ⟨g₁, g₂, g, r, N, ζ, h1, h2, h3, h4, h5, h6, h7, hc, he, hs⟩ := h
  exact ⟨g₁, g₂, g, r, N, ζ, h1, h2, h4, h3, h5, h6, fun p => ⟨(h7 p).2, (h7 p).1⟩, hc, he,
    fun p hp => ⟨(hs p hp).2, (hs p hp).1⟩⟩

/-- Reversing the direction of the geodesic of a tube end changes the signs of both complex
lengths. -/
theorem IsTubeEnd.neg {P : DevelopingPair S.homeomorph} {m l : S.Γ} {L₁ L₂ : ℂ}
    (h : P.IsTubeEnd m l L₁ L₂) : P.IsTubeEnd m l (-L₁) (-L₂) := by
  obtain ⟨g₁, g₂, g, r, N, ζ, h1, h2, h3, h4, h5, h6, h7, hc, he, hs⟩ := h
  obtain ⟨ζ', hc', he', hs'⟩ := exists_continuousOn_log_mul_inversionMatrix hc he
  have hm := hs' m L₁ fun p => (h7 p).1
  have hl := hs' l L₂ fun p => (h7 p).2
  refine ⟨g₁, g₂, g * inversionMatrix, r, N, ζ', h1, h2, h3, h4, ?_, h6,
    fun p => ⟨hm.1 p, hl.1 p⟩, hc', he', fun p hp => ⟨hm.2 p (hs p hp).1, hl.2 p (hs p hp).2⟩⟩
  rw [image_mul_inversionMatrix_axis]
  exact h5

/-- Being a cusp end does not depend on the order of the two generators. -/
theorem IsCuspEnd.symm {P : DevelopingPair S.homeomorph} {m l : S.Γ} (h : P.IsCuspEnd m l) :
    P.IsCuspEnd l m := by
  obtain ⟨g₁, g₂, g', N, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨g₁, g₂, g', N, h1, h2, h4, h3, h5, h6⟩

/-- If the holonomies of `m` and `l` have derivative `1` at a common fixed point at infinity, as
parabolic isometries with a common fixed point do, then at a tube end both are trivial. -/
theorem IsTubeEnd.hol_eq_one_of_hasFixedPointLogs_zero {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {L₁ L₂ : ℂ} (h : P.IsTubeEnd m l L₁ L₂)
    (h0 : HasFixedPointLogs (P.hol m) (P.hol l) 0 0) : P.hol m = 1 ∧ P.hol l = 1 :=
  h.hasAxisLengths.eq_one_of_hasFixedPointLogs_zero h0

/-! ### Words in the generators -/

/-- The covering transformation `γ` maps the set `N` onto itself, has complex length `L` along
the geodesic of the coordinate `g`, and shifts the logarithm `ζ` on `N` by `L`. -/
def IsTubeShift (P : DevelopingPair S.homeomorph) (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (N : Set UpperHalfSpace) (ζ : UpperHalfSpace → ℂ) (γ : S.Γ) (L : ℂ) : Prop :=
  (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' N = N ∧
    (∀ x, P.hol γ (g • x) = g • UpperHalfSpace.axial L x) ∧
    ∀ x ∈ N, ζ ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) x) = ζ x + L

/-- The identity shifts by `0`. -/
theorem IsTubeShift.one {P : DevelopingPair S.homeomorph} {g : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    {N : Set UpperHalfSpace} {ζ : UpperHalfSpace → ℂ} : P.IsTubeShift g N ζ 1 0 := by
  refine ⟨Set.image_id N, fun x => ?_, fun x _ => ?_⟩
  · rw [map_one, UpperHalfSpace.axial_zero]
    rfl
  · rw [add_zero]
    rfl

/-- The shifts of a product add up. -/
theorem IsTubeShift.mul {P : DevelopingPair S.homeomorph} {g : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    {N : Set UpperHalfSpace} {ζ : UpperHalfSpace → ℂ} {γ γ' : S.Γ} {L L' : ℂ}
    (h : P.IsTubeShift g N ζ γ L) (h' : P.IsTubeShift g N ζ γ' L') :
    P.IsTubeShift g N ζ (γ * γ') (L + L') := by
  obtain ⟨a1, a2, a3⟩ := h
  obtain ⟨b1, b2, b3⟩ := h'
  refine ⟨?_, fun x => ?_, fun x hx => ?_⟩
  · have hcomp : (((γ * γ' : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
        UpperHalfSpace → UpperHalfSpace) =
        (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∘ (γ' : UpperHalfSpace ≃ᵢ UpperHalfSpace) := rfl
    rw [hcomp, Set.image_comp, b1, a1]
  · rw [map_mul, IsometryEquiv.mul_apply, b2, a2, ← UpperHalfSpace.axial_add]
  · have hx' : (γ' : UpperHalfSpace ≃ᵢ UpperHalfSpace) x ∈ N := by
      rw [← b1]
      exact Set.mem_image_of_mem _ hx
    show ζ ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ((γ' : UpperHalfSpace ≃ᵢ UpperHalfSpace) x)) =
      ζ x + (L + L')
    rw [a3 _ hx', b3 x hx]
    ring

/-- The inverse shifts by the negative. -/
theorem IsTubeShift.inv {P : DevelopingPair S.homeomorph} {g : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    {N : Set UpperHalfSpace} {ζ : UpperHalfSpace → ℂ} {γ : S.Γ} {L : ℂ}
    (h : P.IsTubeShift g N ζ γ L) : P.IsTubeShift g N ζ γ⁻¹ (-L) := by
  obtain ⟨a1, a2, a3⟩ := h
  have hinv : ∀ y : UpperHalfSpace, ((γ⁻¹ : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace)
      ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) y) = y := fun y =>
    IsometryEquiv.inv_apply_self (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) y
  have himg : ((γ⁻¹ : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' N = N := by
    conv_lhs => rw [← a1]
    rw [Set.image_image]
    simp only [hinv, Set.image_id']
  refine ⟨himg, fun x => ?_, fun x hx => ?_⟩
  · rw [map_inv]
    have h1 := a2 (UpperHalfSpace.axial (-L) x)
    rw [← UpperHalfSpace.axial_add, add_neg_cancel, UpperHalfSpace.axial_zero] at h1
    rw [← h1, IsometryEquiv.inv_apply_self]
  · obtain ⟨y, hy, rfl⟩ : ∃ y ∈ N, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) y = x := by
      rw [← a1] at hx
      exact hx
    rw [hinv, a3 y hy]
    ring

/-- The shift of a power is the multiple. -/
theorem IsTubeShift.zpow {P : DevelopingPair S.homeomorph} {g : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    {N : Set UpperHalfSpace} {ζ : UpperHalfSpace → ℂ} {γ : S.Γ} {L : ℂ}
    (h : P.IsTubeShift g N ζ γ L) (n : ℤ) : P.IsTubeShift g N ζ (γ ^ n) (n * L) := by
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero, Int.cast_zero, zero_mul]
    exact IsTubeShift.one
  | succ n ih =>
    have h2 := ih.mul h
    rw [_root_.zpow_add_one]
    have e : ((n + 1 : ℤ) : ℂ) * L = n * L + L := by
      push_cast
      ring
    rw [e]
    exact h2
  | pred n ih =>
    have h2 := ih.mul h.inv
    rw [_root_.zpow_sub_one]
    have e : ((-(n : ℤ) - 1 : ℤ) : ℂ) * L = ((-(n : ℤ) : ℤ) : ℂ) * L + -L := by
      push_cast
      ring
    rw [e]
    exact h2

/-- **The lifted holonomy is additive.** At a tube end at which `m` and `l` have the complex
lengths `L₁` and `L₂`, the elements `m ^ p * l ^ q` and `m ^ r * l ^ s` of the group of the end
have the complex lengths `p L₁ + q L₂` and `r L₁ + s L₂`. -/
theorem IsTubeEnd.zpow_mul_zpow {P : DevelopingPair S.homeomorph} {m l : S.Γ} {L₁ L₂ : ℂ}
    (h : P.IsTubeEnd m l L₁ L₂) (p q r s : ℤ) :
    P.IsTubeEnd (m ^ p * l ^ q) (m ^ r * l ^ s) (p * L₁ + q * L₂) (r * L₁ + s * L₂) := by
  obtain ⟨g₁, g₂, g, r₀, N, ζ, h1, h2, h3, h4, h5, h6, h7, hc, he, hs⟩ := h
  have hm : P.IsTubeShift g N ζ m L₁ := ⟨h3, fun x => (h7 x).1, fun x hx => (hs x hx).1⟩
  have hl : P.IsTubeShift g N ζ l L₂ := ⟨h4, fun x => (h7 x).2, fun x hx => (hs x hx).2⟩
  obtain ⟨a1, a2, a3⟩ := (hm.zpow p).mul (hl.zpow q)
  obtain ⟨b1, b2, b3⟩ := (hm.zpow r).mul (hl.zpow s)
  exact ⟨g₁, g₂, g, r₀, N, ζ, h1, h2, a1, b1, h5, h6, fun x => ⟨a2 x, b2 x⟩, hc, he,
    fun x hx => ⟨a3 x hx, b3 x hx⟩⟩

/-- A cusp end for `m` and `l` is a cusp end for any two elements `m ^ p * l ^ q` and
`m ^ r * l ^ s` of the group that they generate. -/
theorem IsCuspEnd.zpow_mul_zpow {P : DevelopingPair S.homeomorph} {m l : S.Γ} (h : P.IsCuspEnd m l)
    (p q r s : ℤ) : P.IsCuspEnd (m ^ p * l ^ q) (m ^ r * l ^ s) := by
  obtain ⟨g₁, g₂, g', N, h1, h2, h3, h4, h5, h6⟩ := h
  let H : Subgroup S.Γ :=
    { carrier := {γ | (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' N = N}
      mul_mem' := fun {γ γ'} a b => by
        have hcomp : (((γ * γ' : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
            UpperHalfSpace → UpperHalfSpace) =
            (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∘ (γ' : UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
          rfl
        show ((γ * γ' : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' N = N
        rw [hcomp, Set.image_comp, show (γ' : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' N = N from b,
          show (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' N = N from a]
      one_mem' := Set.image_id N
      inv_mem' := fun {γ} a => by
        have a' : (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' N = N := a
        have hinv : ∀ y : UpperHalfSpace, ((γ⁻¹ : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace)
            ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) y) = y := fun y =>
          IsometryEquiv.inv_apply_self (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) y
        show ((γ⁻¹ : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' N = N
        conv_lhs => rw [← a']
        rw [Set.image_image]
        simp only [hinv, Set.image_id'] }
  exact ⟨g₁, g₂, g', N, h1, h2, H.mul_mem (H.zpow_mem h3 p) (H.zpow_mem h4 q),
    H.mul_mem (H.zpow_mem h3 r) (H.zpow_mem h4 s), h5, h6⟩

/-! ### Tube ends along a directed geodesic -/

/-- A real linear map from `ℝ²` to `ℂ` is given by its values at `(1, 0)` and `(0, 1)`. -/
theorem apply_eq_mul_add_mul (L : ℝ × ℝ →ₗ[ℝ] ℂ) (x y : ℝ) :
    L (x, y) = x * L (1, 0) + y * L (0, 1) := by
  have h : ((x, y) : ℝ × ℝ) = x • ((1, 0) : ℝ × ℝ) + y • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  rw [h, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

/-- Any two complex numbers are the values at `(1, 0)` and `(0, 1)` of a real linear map from
`ℝ²` to `ℂ`. -/
theorem exists_linearMap_apply_eq (L₁ L₂ : ℂ) :
    ∃ L : ℝ × ℝ →ₗ[ℝ] ℂ, ∀ x y : ℝ, L (x, y) = x * L₁ + y * L₂ :=
  ⟨(LinearMap.toSpanSingleton ℝ ℂ L₁).coprod (LinearMap.toSpanSingleton ℝ ℂ L₂), fun x y => by
    rw [LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply,
      Complex.real_smul, Complex.real_smul]⟩

/-- **From the generators to the group**, at an end with an axis: if the generators `m` and `l`
map a horoball onto itself, have the complex lengths `L (1, 0)` and `L (0, 1)` along the geodesic
of the coordinate `g` and add them to the logarithm `ζ`, then so does every element
`m ^ a * l ^ b` with `L (a, b)`. -/
theorem isAxialEndAlong_of_isTubeShift {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {h₀ g : SpecialLinearGroup (Fin 2) ℂ} {ζ : UpperHalfSpace → ℂ} {L : ℝ × ℝ →ₗ[ℝ] ℂ}
    (hc : ContinuousOn ζ (horoball h₀))
    (he : ∀ p ∈ horoball h₀, (g⁻¹ • P.dev p).z = exp (ζ p))
    (hm : P.IsTubeShift g (horoball h₀) ζ m (L (1, 0)))
    (hl : P.IsTubeShift g (horoball h₀) ζ l (L (0, 1))) :
    P.IsAxialEndAlong m l g L := by
  refine ⟨h₀, ζ, hm.1, hl.1, hc, he, fun a b => ?_⟩
  have h := (hm.zpow a).mul (hl.zpow b)
  have e : L ((a : ℝ), (b : ℝ)) = (a : ℂ) * L (1, 0) + (b : ℂ) * L (0, 1) := by
    rw [apply_eq_mul_add_mul, Complex.ofReal_intCast, Complex.ofReal_intCast]
  rw [e]
  exact ⟨h.2.1, h.2.2⟩

/-- **From the generators to the group.** If the generators `m` and `l` map `N` onto itself,
have the complex lengths `L (1, 0)` and `L (0, 1)` along the geodesic of the coordinate `g` and
add them to the logarithm `ζ`, then every element `m ^ a * l ^ b` has the complex length
`L (a, b)` and adds it to `ζ`: the end is a tube end along `g` with the lifted holonomy `L`. -/
theorem isTubeEndAlong_of_isTubeShift {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {g₁ g₂ g : SpecialLinearGroup (Fin 2) ℂ} {r : ℝ} {N : Set UpperHalfSpace}
    {ζ : UpperHalfSpace → ℂ} {L : ℝ × ℝ →ₗ[ℝ] ℂ}
    (h1 : horoball g₂ ⊆ N) (h2 : N ⊆ horoball g₁)
    (h5 : P.dev '' N = Metric.thickening r ((fun p => g • p) '' {p | p.z = 0}) \
      ((fun p => g • p) '' {p | p.z = 0}))
    (h6 : IsCoveringMapOn (N.domRestrict P.dev) (P.dev '' N))
    (hc : ContinuousOn ζ N) (he : ∀ p ∈ N, (g⁻¹ • P.dev p).z = exp (ζ p))
    (hm : P.IsTubeShift g N ζ m (L (1, 0))) (hl : P.IsTubeShift g N ζ l (L (0, 1))) :
    P.IsTubeEndAlong m l g L := by
  refine ⟨g₁, g₂, r, N, ζ, h1, h2, hm.1, hl.1, h5, h6, hc, he, fun a b => ?_⟩
  have h := (hm.zpow a).mul (hl.zpow b)
  have e : L ((a : ℝ), (b : ℝ)) = (a : ℂ) * L (1, 0) + (b : ℂ) * L (0, 1) := by
    rw [apply_eq_mul_add_mul, Complex.ofReal_intCast, Complex.ofReal_intCast]
  rw [e]
  exact ⟨h.2.1, h.2.2⟩

/-- At a tube end along a directed geodesic with the lifted holonomy `L`, the generators `m` and
`l` have the lifted holonomies `L (1, 0)` and `L (0, 1)`. -/
theorem IsTubeEndAlong.isTubeEnd {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {g : SpecialLinearGroup (Fin 2) ℂ} {L : ℝ × ℝ →ₗ[ℝ] ℂ} (h : P.IsTubeEndAlong m l g L) :
    P.IsTubeEnd m l (L (1, 0)) (L (0, 1)) := by
  obtain ⟨g₁, g₂, r, N, ζ, h1, h2, h3, h4, h5, h6, hc, he, hs⟩ := h
  have hm := hs 1 0
  have hl := hs 0 1
  simp only [zpow_one, zpow_zero, mul_one, one_mul, Int.cast_one, Int.cast_zero] at hm hl
  exact ⟨g₁, g₂, g, r, N, ζ, h1, h2, h3, h4, h5, h6, fun p => ⟨hm.1 p, hl.1 p⟩, hc, he,
    fun p hp => ⟨hm.2 p hp, hl.2 p hp⟩⟩

/-- A tube end at which `m` and `l` have the lifted holonomies `L (1, 0)` and `L (0, 1)` is a
tube end along a geodesic with a direction, with the lifted holonomy `L`. -/
theorem IsTubeEnd.exists_isTubeEndAlong {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {L : ℝ × ℝ →ₗ[ℝ] ℂ} (h : P.IsTubeEnd m l (L (1, 0)) (L (0, 1))) :
    ∃ g : SpecialLinearGroup (Fin 2) ℂ, P.IsTubeEndAlong m l g L := by
  obtain ⟨g₁, g₂, g, r, N, ζ, h1, h2, h3, h4, h5, h6, h7, hc, he, hs⟩ := h
  exact ⟨g, isTubeEndAlong_of_isTubeShift h1 h2 h5 h6 hc he
    ⟨h3, fun x => (h7 x).1, fun x hx => (hs x hx).1⟩
    ⟨h4, fun x => (h7 x).2, fun x hx => (hs x hx).2⟩⟩

/-- **The two forms of a tube end agree.** The end is a tube end at which the generators `m` and
`l` have the lifted holonomies `L₁` and `L₂` exactly when, for some direction of its geodesic,
it is a tube end whose lifted holonomy `L` on the group has the values `L₁` at `m` and `L₂` at
`l`. -/
theorem isTubeEnd_iff_exists_isTubeEndAlong {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {L₁ L₂ : ℂ} :
    P.IsTubeEnd m l L₁ L₂ ↔ ∃ (g : SpecialLinearGroup (Fin 2) ℂ) (L : ℝ × ℝ →ₗ[ℝ] ℂ),
      P.IsTubeEndAlong m l g L ∧ L (1, 0) = L₁ ∧ L (0, 1) = L₂ := by
  constructor
  · intro h
    obtain ⟨L, hL⟩ := exists_linearMap_apply_eq L₁ L₂
    have e1 : L (1, 0) = L₁ := by simpa using hL 1 0
    have e2 : L (0, 1) = L₂ := by simpa using hL 0 1
    rw [← e1, ← e2] at h
    obtain ⟨g, hg⟩ := h.exists_isTubeEndAlong
    exact ⟨g, L, hg, e1, e2⟩
  · rintro ⟨g, L, h, rfl, rfl⟩
    exact h.isTubeEnd

/-! ### Ends with an axis -/

/-- A tube end of a rank two cusp along a directed geodesic is an end with this axis and the same
lifted holonomy: the neighbourhood that covers the tube contains a horoball about the cusp. -/
theorem IsTubeEndAlong.isAxialEndAlong {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {g : SpecialLinearGroup (Fin 2) ℂ} {L : ℝ × ℝ →ₗ[ℝ] ℂ} (h : P.IsTubeEndAlong m l g L)
    (hg : S.IsCuspGenerators m l) : P.IsAxialEndAlong m l g L := by
  obtain ⟨g₁, g₂, -, N, ζ, h1, h2, h3, h4, -, -, hc, he, hs⟩ := h
  obtain ⟨h₀, hsub', -, hm₀, hl₀⟩ := hg.exists_invariant_horoball_subset h1 h2 h3
  have hsub : horoball h₀ ⊆ N := hsub'.trans h1
  exact ⟨h₀, ζ, hm₀, hl₀, hc.mono hsub, fun p hp => he p (hsub hp),
    fun x y => ⟨(hs x y).1, fun p hp => (hs x y).2 p (hsub hp)⟩⟩

/-- At an end with an axis the holonomies of the two generators preserve it and have the complex
lengths `L (1, 0)` and `L (0, 1)` along it. -/
theorem IsAxialEndAlong.hasAxisLengths {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {g : SpecialLinearGroup (Fin 2) ℂ} {L : ℝ × ℝ →ₗ[ℝ] ℂ} (h : P.IsAxialEndAlong m l g L) :
    HasAxisLengths (P.hol m) (P.hol l) (L (1, 0)) (L (0, 1)) := by
  obtain ⟨_, _, _, _, _, _, hs⟩ := h
  exact ⟨g, fun p => ⟨by simpa using (hs 1 0).1 p, by simpa using (hs 0 1).1 p⟩⟩

/-- If the holonomies of `m` and `l` have derivative `1` at a common fixed point at infinity,
then at an end with an axis both are trivial. -/
theorem IsAxialEndAlong.hol_eq_one_of_hasFixedPointLogs_zero {P : DevelopingPair S.homeomorph}
    {m l : S.Γ} {g : SpecialLinearGroup (Fin 2) ℂ} {L : ℝ × ℝ →ₗ[ℝ] ℂ}
    (h : P.IsAxialEndAlong m l g L) (h0 : HasFixedPointLogs (P.hol m) (P.hol l) 0 0) :
    P.hol m = 1 ∧ P.hol l = 1 :=
  h.hasAxisLengths.eq_one_of_hasFixedPointLogs_zero h0

/-- **Reversing the direction of the axis** changes the sign of the lifted holonomy. -/
theorem IsAxialEndAlong.neg {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {g : SpecialLinearGroup (Fin 2) ℂ} {L : ℝ × ℝ →ₗ[ℝ] ℂ} (h : P.IsAxialEndAlong m l g L) :
    P.IsAxialEndAlong m l (g * inversionMatrix) (-L) := by
  obtain ⟨h₀, ζ, h3, h4, hc, he, hs⟩ := h
  obtain ⟨ζ', hc', he', hs'⟩ := exists_continuousOn_log_mul_inversionMatrix hc he
  refine ⟨h₀, ζ', h3, h4, hc', he', fun a b => ?_⟩
  have h := hs' (m ^ a * l ^ b) (L (a, b)) (hs a b).1
  rw [LinearMap.neg_apply]
  exact ⟨h.1, fun p hp => h.2 p ((hs a b).2 p hp)⟩

/-- **Only the directed geodesic matters.** The coordinate `g * affineMatrix c 0` gives the same
geodesic with the same direction as the coordinate `g`: it differs from `g` by the isometry
`(z, t) ↦ (exp c * z, exp (re c) * t)` along the vertical geodesic from `0` to `∞`. An axis of
the end in one coordinate is one in the other, with the same lifted holonomy. -/
theorem IsAxialEndAlong.mul_affineMatrix {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {g : SpecialLinearGroup (Fin 2) ℂ} {L : ℝ × ℝ →ₗ[ℝ] ℂ} (h : P.IsAxialEndAlong m l g L)
    (c : ℂ) : P.IsAxialEndAlong m l (g * affineMatrix c 0) L := by
  obtain ⟨h₀, ζ, h3, h4, hc, he, hs⟩ := h
  have hcancel : ∀ y : UpperHalfSpace, affineMatrix c 0 • affineMatrix (-c) 0 • y = y := by
    intro y
    rw [← UpperHalfSpace.axial_eq_smul, ← UpperHalfSpace.axial_eq_smul,
      ← UpperHalfSpace.axial_add, add_neg_cancel, UpperHalfSpace.axial_zero]
  have hinv : ∀ y : UpperHalfSpace, (affineMatrix c 0)⁻¹ • y = affineMatrix (-c) 0 • y := by
    intro y
    rw [inv_smul_eq_iff, hcancel]
  refine ⟨h₀, fun p => ζ p - c, h3, h4, hc.sub continuousOn_const,
    fun p hp => ?_, fun a b => ⟨fun p => ?_, fun p hp => ?_⟩⟩
  · rw [_root_.mul_inv_rev, mul_smul, hinv, affineMatrix_smul_z, he p hp, add_zero,
      ← Complex.exp_add]
    congr 1
    ring
  · rw [mul_smul, ← UpperHalfSpace.axial_eq_smul, (hs a b).1, ← UpperHalfSpace.axial_add,
      add_comm, UpperHalfSpace.axial_add, UpperHalfSpace.axial_eq_smul c, mul_smul]
  · show ζ _ - c = ζ p - c + L (a, b)
    rw [(hs a b).2 p hp]
    ring

/-- **Exchanging the generators** at an end with an axis exchanges the two coordinates of `ℝ²`. -/
theorem IsAxialEndAlong.swap {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {g : SpecialLinearGroup (Fin 2) ℂ} {L L' : ℝ × ℝ →ₗ[ℝ] ℂ} (h : P.IsAxialEndAlong m l g L)
    (hL' : ∀ x y : ℝ, L' (x, y) = L (y, x)) : P.IsAxialEndAlong l m g L' := by
  obtain ⟨h₀, ζ, h3, h4, hc, he, hs⟩ := h
  have hm := hs 1 0
  have hl := hs 0 1
  simp only [zpow_one, zpow_zero, mul_one, one_mul, Int.cast_one, Int.cast_zero] at hm hl
  refine isAxialEndAlong_of_isTubeShift hc he ?_ ?_
  · rw [hL']
    exact ⟨h4, hl.1, hl.2⟩
  · rw [hL']
    exact ⟨h3, hm.1, hm.2⟩

/-- **A change of generators** at an end with an axis: for the generators `m ^ p * l ^ q` and
`m ^ r * l ^ s` of the group, the lifted holonomy is the one for `m` and `l` composed with the
change of coordinates `(x, y) ↦ (p x + r y, q x + s y)` of `ℝ²`. -/
theorem IsAxialEndAlong.zpow_mul_zpow {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {g : SpecialLinearGroup (Fin 2) ℂ} {L L' : ℝ × ℝ →ₗ[ℝ] ℂ} (h : P.IsAxialEndAlong m l g L)
    (p q r s : ℤ) (hL' : ∀ x y : ℝ, L' (x, y) = L (p * x + r * y, q * x + s * y)) :
    P.IsAxialEndAlong (m ^ p * l ^ q) (m ^ r * l ^ s) g L' := by
  obtain ⟨h₀, ζ, h3, h4, hc, he, hs⟩ := h
  have hm := hs 1 0
  have hl := hs 0 1
  simp only [zpow_one, zpow_zero, mul_one, one_mul, Int.cast_one, Int.cast_zero] at hm hl
  have hm' : P.IsTubeShift g (horoball h₀) ζ m (L (1, 0)) :=
    ⟨h3, hm.1, hm.2⟩
  have hl' : P.IsTubeShift g (horoball h₀) ζ l (L (0, 1)) :=
    ⟨h4, hl.1, hl.2⟩
  refine isAxialEndAlong_of_isTubeShift hc he ?_ ?_
  · have e : L' (1, 0) = (p : ℂ) * L (1, 0) + (q : ℂ) * L (0, 1) := by
      rw [hL', apply_eq_mul_add_mul]
      push_cast
      ring
    rw [e]
    exact (hm'.zpow p).mul (hl'.zpow q)
  · have e : L' (0, 1) = (r : ℂ) * L (1, 0) + (s : ℂ) * L (0, 1) := by
      rw [hL', apply_eq_mul_add_mul]
      push_cast
      ring
    rw [e]
    exact (hm'.zpow r).mul (hl'.zpow s)

/-- **A cusp has no axis.** For generators `m` and `l` of the group of a rank two cusp of
`X`, the end is not at once a cusp of the hyperbolic structure `P` and an end with an axis: at a
cusp the holonomy of `m` maps a horoball onto itself and fixes none of its points, which no
isometry with an axis does. In particular a cusp is not a tube end. -/
theorem IsCuspEnd.not_isAxialEndAlong {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {g : SpecialLinearGroup (Fin 2) ℂ} {L : ℝ × ℝ →ₗ[ℝ] ℂ} (hg : S.IsCuspGenerators m l)
    (hc : P.IsCuspEnd m l) : ¬ P.IsAxialEndAlong m l g L := by
  intro ht
  obtain ⟨g₁, g₂, g', N, h1, h2, h3, -, hinj, himg⟩ := hc
  obtain ⟨_, _, _, _, _, _, hs⟩ := ht
  have hm1 : m ≠ 1 := hg.ne_one.1
  have hol : ∀ p, P.hol m (g • p) = g • UpperHalfSpace.axial (L (1, 0)) p := by
    intro p
    have h := (hs 1 0).1 p
    simpa using h
  have hMact : ∀ q, P.hol m q = (g * affineMatrix (L (1, 0)) 0 * g⁻¹) • q := by
    intro q
    rw [mul_smul, mul_smul, ← UpperHalfSpace.axial_eq_smul, ← hol, smul_inv_smul]
  have hmN : ∀ p ∈ N, (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) p ∈ N := by
    intro p hp
    rw [← h3]
    exact Set.mem_image_of_mem _ hp
  have hdev : ∀ p, P.dev ((m : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = P.hol m (P.dev p) :=
    fun p => P.dev_apply m p
  have hfree : ∀ p ∈ N, P.hol m (P.dev p) ≠ P.dev p := by
    intro p hp hfix
    have h5 : (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) p = p :=
      hinj (hmN p hp) hp ((hdev p).trans hfix)
    exact hm1 (Subtype.ext (S.free m m.2 p h5))
  set k : SpecialLinearGroup (Fin 2) ℂ :=
    g'⁻¹ * (g * affineMatrix (L (1, 0)) 0 * g⁻¹) * g' with hk
  have hkact : ∀ q, P.hol m (g' • q) = g' • (k • q) := by
    intro q
    rw [hMact, hk, ← mul_smul, ← mul_smul]
    congr 1
    group
  have hfix : ∀ q : UpperHalfSpace, 1 < q.t → k • q ≠ q := by
    intro q hq hfix
    obtain ⟨p, hp, hpq⟩ : g' • q ∈ P.dev '' N := by
      rw [himg]
      exact ⟨q, hq, rfl⟩
    apply hfree p hp
    rw [hpq, hkact, hfix]
  have hin : ∀ q : UpperHalfSpace, 1 < q.t → 1 < (k • q).t := by
    intro q hq
    obtain ⟨p, hp, hpq⟩ : g' • q ∈ P.dev '' N := by
      rw [himg]
      exact ⟨q, hq, rfl⟩
    have h4 : g' • (k • q) ∈ horoball g' := by
      rw [← hkact, ← hpq, ← hdev, ← himg]
      exact Set.mem_image_of_mem _ (hmN p hp)
    obtain ⟨q', hq', hqq⟩ := h4
    rw [← smul_left_cancel g' hqq]
    exact hq'
  have hon : ∀ q : UpperHalfSpace, 1 < q.t → ∃ q' : UpperHalfSpace, 1 < q'.t ∧ k • q' = q := by
    intro q hq
    obtain ⟨p, hp, hpq⟩ : g' • q ∈ P.dev '' N := by
      rw [himg]
      exact ⟨q, hq, rfl⟩
    obtain ⟨p', hp', rfl⟩ : p ∈ (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' N := by
      rw [h3]
      exact hp
    obtain ⟨q', hq', hqq⟩ : P.dev p' ∈ horoball g' := by
      rw [← himg]
      exact Set.mem_image_of_mem _ hp'
    have hqq' : g' • q' = P.dev p' := hqq
    refine ⟨q', hq', smul_left_cancel g' ?_⟩
    rw [← hkact, hqq', ← hdev, hpq]
  have c0 : k 1 0 = 0 := lower_left_eq_zero_of_forall_one_lt_smul_t k hin
  have hd := diag_mul_eq_one_of_lower_left_eq_zero k c0
  have hpos : 0 < Complex.normSq (k 0 0) := by
    apply Complex.normSq_pos.2
    intro h0
    rw [h0, zero_mul] at hd
    exact zero_ne_one hd
  have hν : Complex.normSq (k 0 0) = 1 := by
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      obtain ⟨q', hq', hqq⟩ := hon (UpperHalfSpace.mk 0 ((1 + Complex.normSq (k 0 0)) / 2)
        (by linarith)) (by show 1 < (1 + Complex.normSq (k 0 0)) / 2; linarith)
      have h5 := congrArg UpperHalfSpace.t hqq
      rw [smul_t_of_lower_left_eq_zero k c0] at h5
      simp only [UpperHalfSpace.mk_t] at h5
      nlinarith
    · by_contra hlt
      push Not at hlt
      have h5 := hin (UpperHalfSpace.mk 0 ((1 + 1 / Complex.normSq (k 0 0)) / 2)
        (by positivity)) (by
          show 1 < (1 + 1 / Complex.normSq (k 0 0)) / 2
          have : 1 < 1 / Complex.normSq (k 0 0) := by
            rw [lt_div_iff₀ hpos]
            linarith
          linarith)
      rw [smul_t_of_lower_left_eq_zero k c0] at h5
      simp only [UpperHalfSpace.mk_t] at h5
      have h6 : Complex.normSq (k 0 0) * ((1 + 1 / Complex.normSq (k 0 0)) / 2) =
          (Complex.normSq (k 0 0) + 1) / 2 := by
        field_simp
      rw [h6] at h5
      linarith
  by_cases hsq : k 0 0 ^ 2 = 1
  · -- the holonomy is a translation, so its matrix has trace `± 2`
    have h11 : k 1 1 = k 0 0 := by
      have h0 : k 0 0 ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hd
        exact zero_ne_one hd
      have : k 0 0 * k 1 1 = k 0 0 * k 0 0 := by rw [hd, ← sq, hsq]
      exact mul_left_cancel₀ h0 this
    have htr : k.1.trace = exp (L (1, 0) / 2) + (exp (L (1, 0) / 2))⁻¹ := by
      have e1 : k.1 = (g'⁻¹).1 * ((g.1 * (affineMatrix (L (1, 0)) 0).1 * (g⁻¹).1) * g'.1) := by
        rw [hk]
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
      have e2 : g'.1 * (g'⁻¹).1 = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
      have e3 : (g⁻¹).1 * g.1 = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
      rw [e1, Matrix.trace_mul_comm, Matrix.mul_assoc, e2, Matrix.mul_one,
        Matrix.trace_mul_cycle, e3, Matrix.one_mul, Matrix.trace_fin_two]
      obtain ⟨h00, -, -, h11'⟩ := affineMatrix_apply (L (1, 0)) 0
      rw [show (affineMatrix (L (1, 0)) 0).1 0 0 = exp (L (1, 0) / 2) from h00,
        show (affineMatrix (L (1, 0)) 0).1 1 1 = exp (-(L (1, 0) / 2)) from h11', Complex.exp_neg]
    have htr' : k.1.trace = 2 * k 0 0 := by
      rw [Matrix.trace_fin_two]
      show k 0 0 + k 1 1 = 2 * k 0 0
      rw [h11]
      ring
    have hlam : exp (L (1, 0) / 2) ≠ 0 := Complex.exp_ne_zero _
    have hlam2 : exp (L (1, 0) / 2) = k 0 0 := by
      have h7 : exp (L (1, 0) / 2) + (exp (L (1, 0) / 2))⁻¹ = 2 * k 0 0 := htr.symm.trans htr'
      have h8 : (exp (L (1, 0) / 2) - k 0 0) ^ 2 = 0 := by
        field_simp at h7
        linear_combination h7 + hsq
      exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h8)
    have hexp : exp (L (1, 0)) = 1 := by
      have : L (1, 0) = L (1, 0) / 2 + L (1, 0) / 2 := by ring
      rw [this, Complex.exp_add, hlam2, ← sq, hsq]
    obtain ⟨x, hx⟩ := horoball_nonempty g₂
    apply hfree x (h1 hx)
    obtain ⟨y, hy⟩ : ∃ y, g • y = P.dev x := ⟨g⁻¹ • P.dev x, smul_inv_smul g _⟩
    rw [← hy, hol]
    congr 1
    refine UpperHalfSpace.ext ?_ ?_
    · show exp (L (1, 0)) * y.z = y.z
      rw [hexp, one_mul]
    · show Real.exp (L (1, 0)).re * y.t = y.t
      have : Real.exp (L (1, 0)).re = 1 := by
        rw [← Complex.norm_exp, hexp, norm_one]
      rw [this, one_mul]
  · -- the holonomy fixes a vertical line, which meets the horoball
    have hne : 1 - k 0 0 ^ 2 ≠ 0 := fun h => hsq (by linear_combination -h)
    refine hfix (UpperHalfSpace.mk (k 0 0 * k 0 1 / (1 - k 0 0 ^ 2)) 2 two_pos)
      (by show (1 : ℝ) < 2; norm_num) (UpperHalfSpace.ext ?_ ?_)
    · rw [smul_z_of_lower_left_eq_zero k c0]
      show k 0 0 ^ 2 * (k 0 0 * k 0 1 / (1 - k 0 0 ^ 2)) + k 0 0 * k 0 1 =
        k 0 0 * k 0 1 / (1 - k 0 0 ^ 2)
      field_simp
      ring
    · rw [smul_t_of_lower_left_eq_zero k c0, hν, one_mul]

/-- **The lifted holonomy along a directed axis is unique.** For generators
`m` and `l` of the group of a rank two cusp of `X` and a coordinate `g`, the end has the axis
of `g` for at most one linear map `L`: the choices of the neighbourhood of
the end and of the logarithm of the developing map do not matter, since two such neighbourhoods
contain a common horoball about the fixed point of `m` and `l`, on which two logarithms differ
by a constant. -/
theorem IsAxialEndAlong.eq {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {g : SpecialLinearGroup (Fin 2) ℂ} {L L' : ℝ × ℝ →ₗ[ℝ] ℂ} (hg : S.IsCuspGenerators m l)
    (h : P.IsAxialEndAlong m l g L) (h' : P.IsAxialEndAlong m l g L') : L = L' := by
  obtain ⟨g₀, a, b, hab, hm, hl, -⟩ := hg
  obtain ⟨h₀, ζ, h3, _, hc, he, hs⟩ := h
  obtain ⟨h₀', ζ', h3', _, hc', he', hs'⟩ := h'
  have ha : a ≠ 0 := hab.ne_zero 0
  obtain ⟨T, hT0, hT⟩ := exists_forall_lt_t_smul_mem_horoball ha hm subset_rfl subset_rfl h3
  obtain ⟨T', hT0', hT'⟩ := exists_forall_lt_t_smul_mem_horoball ha hm subset_rfl subset_rfl h3'
  have hB := isPreconnected_image_smul_setOf_lt_t g₀ (le_max_of_le_left hT0 : 0 ≤ max T T')
  have hBN : (fun p : UpperHalfSpace => g₀ • p) '' {p | max T T' < p.t} ⊆
      horoball h₀ := by
    rintro _ ⟨p, hp, rfl⟩
    exact hT p (lt_of_le_of_lt (le_max_left T T') hp)
  have hBN' : (fun p : UpperHalfSpace => g₀ • p) '' {p | max T T' < p.t} ⊆
      horoball h₀' := by
    rintro _ ⟨p, hp, rfl⟩
    exact hT' p (lt_of_le_of_lt (le_max_right T T') hp)
  have hexp : ∀ p ∈ (fun p : UpperHalfSpace => g₀ • p) '' {p | max T T' < p.t},
      exp (ζ p) = exp (ζ' p) := fun p hp => by
    rw [← he p (hBN hp), ← he' p (hBN' hp)]
  have key : ∀ x y : ℤ, L (x, y) = L' (x, y) := by
    intro x y
    have hp₀ : g₀ • UpperHalfSpace.mk 0 (max T T' + 1) (by positivity) ∈
        (fun p : UpperHalfSpace => g₀ • p) '' {p | max T T' < p.t} :=
      ⟨_, by show max T T' < max T T' + 1; linarith, rfl⟩
    have hp₁ : ((m ^ x * l ^ y : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace)
        (g₀ • UpperHalfSpace.mk 0 (max T T' + 1) (by positivity)) ∈
        (fun p : UpperHalfSpace => g₀ • p) '' {p | max T T' < p.t} := by
      have e := zpow_mul_zpow_apply_smul hm hl x y
        (UpperHalfSpace.mk 0 (max T T' + 1) (by positivity))
      have e' : ((m ^ x * l ^ y : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace)
          (g₀ • UpperHalfSpace.mk 0 (max T T' + 1) (by positivity)) =
          g₀ • UpperHalfSpace.shift (x * a + y * b)
            (UpperHalfSpace.mk 0 (max T T' + 1) (by positivity)) := e
      rw [e']
      exact ⟨_, by show max T T' < max T T' + 1; linarith, rfl⟩
    have h4 := sub_eq_sub_of_exp_eq_exp hB (hc.mono hBN) (hc'.mono hBN') hexp hp₁ hp₀
    rw [(hs x y).2 _ (hBN hp₀), (hs' x y).2 _ (hBN' hp₀)] at h4
    linear_combination h4
  refine LinearMap.ext fun ⟨x, y⟩ => ?_
  rw [apply_eq_mul_add_mul L, apply_eq_mul_add_mul L']
  have k1 := key 1 0
  have k2 := key 0 1
  simp only [Int.cast_one, Int.cast_zero] at k1 k2
  rw [k1, k2]

/-! ### General properties of the complex length -/

/-- A complex length is given only for generators of the group of a rank two cusp of `X`. -/
theorem IsComplexLength.isCuspGenerators {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {g : SpecialLinearGroup (Fin 2) ℂ} {L : ℝ × ℝ →ₗ[ℝ] ℂ} (h : P.IsComplexLength m l g L) :
    S.IsCuspGenerators m l :=
  h.1

/-- If the end is not a cusp, a complex length is the lifted holonomy along the axis given by
its coordinate. -/
theorem IsComplexLength.isAxialEndAlong {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {g : SpecialLinearGroup (Fin 2) ℂ} {L : ℝ × ℝ →ₗ[ℝ] ℂ} (h : P.IsComplexLength m l g L)
    (hcusp : ¬ P.IsCuspEnd m l) : P.IsAxialEndAlong m l g L := by
  rcases h.2 with ⟨-, h⟩ | ⟨-, h⟩
  · exact absurd h hcusp
  · exact h

/-- **The complex length is `0` exactly at a cusp**: for generators `m`, `l` of the group of a
rank two cusp of `X` and any coordinate `g`, exactly when the structure is complete near this
end. -/
theorem isComplexLength_zero_iff {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {g : SpecialLinearGroup (Fin 2) ℂ} :
    P.IsComplexLength m l g 0 ↔ S.IsCuspGenerators m l ∧ P.IsCuspEnd m l := by
  constructor
  · rintro ⟨hg, ⟨-, h⟩ | ⟨hne, h⟩⟩
    · exact ⟨hg, h⟩
    · have hax := h.hasAxisLengths
      rw [LinearMap.zero_apply, LinearMap.zero_apply] at hax
      have h1 := hax.eq_one_of_exp_eq_one Complex.exp_zero
      have h2 := hax.symm.eq_one_of_exp_eq_one Complex.exp_zero
      exact absurd h2 (hne.resolve_left fun h => h h1)
  · exact fun h => ⟨h.1, Or.inl ⟨rfl, h.2⟩⟩

/-- **For a given direction of the axis the complex length is unique.** For a hyperbolic
structure `P` and a coordinate `g`, there is at most one complex length of the end with group
generated by `m` and `l`: a cusp has no axis, and at an end with an axis the
choices of the neighbourhood of the end and of the lift of the developing map do not matter.
The complex length is a function of the structure, the generators and the directed axis. -/
theorem IsComplexLength.eq {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {g : SpecialLinearGroup (Fin 2) ℂ} {L L' : ℝ × ℝ →ₗ[ℝ] ℂ} (h : P.IsComplexLength m l g L)
    (h' : P.IsComplexLength m l g L') : L = L' := by
  rcases h.2 with ⟨rfl, hc⟩ | ⟨-, ht⟩ <;> rcases h'.2 with ⟨rfl, hc'⟩ | ⟨-, ht'⟩
  · rfl
  · exact absurd ht' (hc.not_isAxialEndAlong h.1)
  · exact absurd ht (hc'.not_isAxialEndAlong h.1)
  · exact ht.eq h.1 ht'

/-- **A tube end has a complex length.** If the end is a tube end at which `m` and `l` have the
lifted holonomies `L₁` and `L₂`, the form in which the generalized Dehn surgery coefficient uses
them, and their holonomies are not both trivial, then `L₁` and `L₂` are the values at `m` and `l`
of a complex length of the end, for some direction of the axis. -/
theorem IsTubeEnd.exists_isComplexLength {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {L₁ L₂ : ℂ} (hg : S.IsCuspGenerators m l) (hne : P.hol m ≠ 1 ∨ P.hol l ≠ 1)
    (h : P.IsTubeEnd m l L₁ L₂) :
    ∃ (g : SpecialLinearGroup (Fin 2) ℂ) (L : ℝ × ℝ →ₗ[ℝ] ℂ),
      P.IsComplexLength m l g L ∧ L (1, 0) = L₁ ∧ L (0, 1) = L₂ := by
  obtain ⟨g, L, hL, e⟩ := isTubeEnd_iff_exists_isTubeEndAlong.1 h
  exact ⟨g, L, ⟨hg, Or.inr ⟨hne, hL.isAxialEndAlong hg⟩⟩, e⟩

/-- **Off the cusps, in the coordinate along the axis.** If the end is not a cusp, then in the
coordinate `g` the holonomy of the element `m ^ a * l ^ b` of the group of the end is
`(z, t) ↦ (exp (L (a, b)) * z, exp (re (L (a, b))) * t)`: it preserves the axis, the image under
`g` of the vertical geodesic from `0` to `∞`. -/
theorem IsComplexLength.hol_zpow_mul_zpow_smul {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {g : SpecialLinearGroup (Fin 2) ℂ} {L : ℝ × ℝ →ₗ[ℝ] ℂ} (h : P.IsComplexLength m l g L)
    (hcusp : ¬ P.IsCuspEnd m l) (a b : ℤ) (p : UpperHalfSpace) :
    P.hol (m ^ a * l ^ b) (g • p) = g • UpperHalfSpace.mk (exp (L (a, b)) * p.z)
      (Real.exp (L (a, b)).re * p.t) (mul_pos (Real.exp_pos _) p.t_pos) := by
  obtain ⟨_, _, _, _, _, _, hs⟩ := h.isAxialEndAlong hcusp
  exact (hs a b).1 p

/-- **The real part of the complex length is the signed translation distance along the directed
axis.** If the end is not a cusp, the holonomy of `m ^ a * l ^ b` moves the point at the height
`t` of the axis, in the coordinate `g`, to the point at the height `exp (re (L (a, b))) * t`:
towards the end `g • ∞` of the axis, by the distance `re (L (a, b))`, when this is positive. -/
theorem IsComplexLength.hol_zpow_mul_zpow_smul_mk_zero {P : DevelopingPair S.homeomorph}
    {m l : S.Γ} {g : SpecialLinearGroup (Fin 2) ℂ} {L : ℝ × ℝ →ₗ[ℝ] ℂ}
    (h : P.IsComplexLength m l g L) (hcusp : ¬ P.IsCuspEnd m l) (a b : ℤ) {t : ℝ} (ht : 0 < t) :
    P.hol (m ^ a * l ^ b) (g • UpperHalfSpace.mk 0 t ht) =
      g • UpperHalfSpace.mk 0 (Real.exp (L (a, b)).re * t) (mul_pos (Real.exp_pos _) ht) := by
  rw [h.hol_zpow_mul_zpow_smul hcusp a b]
  congr 1
  exact UpperHalfSpace.ext (by simp) (by simp)

/-- **The complex length and the trace.** If the end is not a cusp, the holonomy of
`m ^ a * l ^ b` is the Möbius transformation of a matrix of `SL(2, ℂ)` with the trace
`λ + λ⁻¹` for `λ = exp (L (a, b) / 2)`: the matrix is conjugate to the diagonal matrix with the
entries `λ` and `λ⁻¹`, which multiplies the coordinate along the axis by `λ ^ 2`, so that the
complex length is twice the logarithm of `λ`. -/
theorem IsComplexLength.exists_trace_eq {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {g : SpecialLinearGroup (Fin 2) ℂ} {L : ℝ × ℝ →ₗ[ℝ] ℂ} (h : P.IsComplexLength m l g L)
    (hcusp : ¬ P.IsCuspEnd m l) (a b : ℤ) :
    ∃ A : SpecialLinearGroup (Fin 2) ℂ, (∀ p, P.hol (m ^ a * l ^ b) p = A • p) ∧
      A.1.trace = exp (L (a, b) / 2) + (exp (L (a, b) / 2))⁻¹ := by
  obtain ⟨_, _, _, _, _, _, hs⟩ := h.isAxialEndAlong hcusp
  have key : ∀ u : ℂ, (g * affineMatrix u 0 * g⁻¹).1.trace = exp (u / 2) + (exp (u / 2))⁻¹ := by
    intro u
    have h1 : (g * affineMatrix u 0 * g⁻¹).1 = g.1 * (affineMatrix u 0).1 * (g⁻¹).1 := rfl
    have h2 : (g⁻¹).1 * g.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    rw [h1, Matrix.trace_mul_cycle, h2, one_mul, Matrix.trace_fin_two]
    obtain ⟨h00, -, -, h11⟩ := affineMatrix_apply u 0
    rw [show (affineMatrix u 0).1 0 0 = exp (u / 2) from h00,
      show (affineMatrix u 0).1 1 1 = exp (-(u / 2)) from h11, Complex.exp_neg]
  have act : ∀ (u : ℂ) (q : UpperHalfSpace),
      g • UpperHalfSpace.axial u (g⁻¹ • q) = (g * affineMatrix u 0 * g⁻¹) • q := by
    intro u q
    rw [UpperHalfSpace.axial_eq_smul, mul_smul, mul_smul]
  refine ⟨g * affineMatrix (L (a, b)) 0 * g⁻¹, fun q => ?_, key _⟩
  rw [← act, ← (hs a b).1, smul_inv_smul]

/-- **The imaginary part is the total angle.** Off the cusps, `m` and `l` map some horoball onto
itself whose developing image misses the axis, and along every path `c` in this horoball from a
point to its translate by `m ^ a * l ^ b`, every continuous logarithm `θ` of the complex
coordinate of the developed path in the coordinate `g` increases by `L (a, b)`. So
`im (L (a, b))` is the turning of the developed path about the axis, counted with all full
turns. -/
theorem IsComplexLength.exists_horoball_forall_path_sub_eq {P : DevelopingPair S.homeomorph}
    {m l : S.Γ} {g : SpecialLinearGroup (Fin 2) ℂ} {L : ℝ × ℝ →ₗ[ℝ] ℂ}
    (h : P.IsComplexLength m l g L) (hcusp : ¬ P.IsCuspEnd m l) :
    ∃ h₀ : SpecialLinearGroup (Fin 2) ℂ,
      (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' horoball h₀ = horoball h₀ ∧
      (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' horoball h₀ = horoball h₀ ∧
      (∀ p ∈ horoball h₀, P.dev p ∉ (fun q => g • q) '' {q : UpperHalfSpace | q.z = 0}) ∧
      ∀ (a b : ℤ) (c : ℝ → UpperHalfSpace) (θ : ℝ → ℂ),
        ContinuousOn c (Set.Icc 0 1) → Set.MapsTo c (Set.Icc 0 1) (horoball h₀) →
        c 1 = ((m ^ a * l ^ b : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) (c 0) →
        ContinuousOn θ (Set.Icc 0 1) →
        (∀ s ∈ Set.Icc (0 : ℝ) 1, exp (θ s) = (g⁻¹ • P.dev (c s)).z) →
        θ 1 - θ 0 = L (a, b) := by
  obtain ⟨h₀, ζ, h3, h4, hc, he, hs⟩ := h.isAxialEndAlong hcusp
  refine ⟨h₀, h3, h4, fun p hp => ?_, fun a b c θ hcc hmaps hend hθ hexp => ?_⟩
  · rintro ⟨q, hq, hqp⟩
    have e := he p hp
    have hqp' : g • q = P.dev p := hqp
    rw [← hqp', inv_smul_smul, hq] at e
    exact Complex.exp_ne_zero _ e.symm
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  have key := sub_eq_sub_of_exp_eq_exp (ζ' := fun s => ζ (c s)) isPreconnected_Icc hθ
    (hc.comp hcc hmaps) (fun s hs' => by rw [hexp s hs', he _ (hmaps hs')]) h1 h0
  simp only [hend, (hs a b).2 (c 0) (hmaps h0)] at key
  linear_combination key

/-- **Exchanging meridian and longitude** exchanges the two coordinates of `ℝ²`. -/
theorem IsComplexLength.swap {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {g : SpecialLinearGroup (Fin 2) ℂ} {L L' : ℝ × ℝ →ₗ[ℝ] ℂ} (h : P.IsComplexLength m l g L)
    (hL' : ∀ x y : ℝ, L' (x, y) = L (y, x)) : P.IsComplexLength l m g L' := by
  refine ⟨h.1.symm, ?_⟩
  rcases h.2 with ⟨rfl, hc⟩ | ⟨hne, ht⟩
  · exact Or.inl ⟨LinearMap.ext fun ⟨x, y⟩ => by rw [hL']; rfl, hc.symm⟩
  · exact Or.inr ⟨hne.symm, ht.swap hL'⟩

/-- **Reversing the direction of the axis** changes the sign of the complex length: in the
coordinate `g * inversionMatrix`, which gives the axis of the coordinate `g` with the opposite
direction, the complex length is `-L`. -/
theorem IsComplexLength.neg {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {g : SpecialLinearGroup (Fin 2) ℂ} {L : ℝ × ℝ →ₗ[ℝ] ℂ} (h : P.IsComplexLength m l g L) :
    P.IsComplexLength m l (g * inversionMatrix) (-L) := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨rfl, hc⟩ | ⟨hne, ht⟩
  · exact Or.inl ⟨neg_zero, hc⟩
  · exact Or.inr ⟨hne, ht.neg⟩

/-- **Only the directed axis matters.** A complex length with respect to the coordinate `g` is
one with respect to every coordinate `g * affineMatrix c 0`, which gives the same axis with the
same direction. -/
theorem IsComplexLength.mul_affineMatrix {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {g : SpecialLinearGroup (Fin 2) ℂ} {L : ℝ × ℝ →ₗ[ℝ] ℂ} (h : P.IsComplexLength m l g L)
    (c : ℂ) : P.IsComplexLength m l (g * affineMatrix c 0) L := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with hc | ⟨hne, ht⟩
  · exact Or.inl hc
  · exact Or.inr ⟨hne, ht.mul_affineMatrix c⟩

/-- **The two directions of the axis.** Two complex lengths of one end, for one hyperbolic
structure and any two coordinates, are equal or negatives of each other: the axis is the only
geodesic that the holonomy of the group of the end preserves, and its two directions give the
two signs. -/
theorem IsComplexLength.eq_or_eq_neg {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {g g' : SpecialLinearGroup (Fin 2) ℂ} {L L' : ℝ × ℝ →ₗ[ℝ] ℂ}
    (h : P.IsComplexLength m l g L) (h' : P.IsComplexLength m l g' L') :
    L' = L ∨ L' = -L := by
  rcases h.2 with ⟨rfl, hc⟩ | ⟨hne, ht⟩ <;> rcases h'.2 with ⟨rfl, hc'⟩ | ⟨-, ht'⟩
  · exact Or.inl rfl
  · exact absurd ht' (hc.not_isAxialEndAlong h.1)
  · exact absurd ht (hc'.not_isAxialEndAlong h.1)
  · -- a generator with nontrivial holonomy
    have hax := ht'.hasAxisLengths
    obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, exp (L' (a, b)) ≠ 1 := by
      by_contra hcon
      push Not at hcon
      have e1 := hcon 1 0
      have e2 := hcon 0 1
      simp only [Int.cast_one, Int.cast_zero] at e1 e2
      exact hne.elim (fun h => h (hax.eq_one_of_exp_eq_one e1))
        fun h => h (hax.symm.eq_one_of_exp_eq_one e2)
    obtain ⟨_, _, _, _, _, _, hs⟩ := id ht
    obtain ⟨_, _, _, _, _, _, hs'⟩ := id ht'
    have hK : ∀ p : UpperHalfSpace, (affineMatrix (L (a, b)) 0 * (g⁻¹ * g')) • p =
        ((g⁻¹ * g') * affineMatrix (L' (a, b)) 0) • p := by
      intro p
      apply smul_left_cancel g
      rw [mul_smul, mul_smul, mul_smul, mul_smul, smul_inv_smul,
        ← UpperHalfSpace.axial_eq_smul, ← (hs a b).1, smul_inv_smul, (hs' a b).1,
        UpperHalfSpace.axial_eq_smul]
    have hdet := Geodesic.det_eq (g⁻¹ * g')
    rcases diagonal_or_antidiagonal_of_forall_smul_eq (g⁻¹ * g') hab hK with
      ⟨k01, k10⟩ | ⟨k00, k11⟩
    · -- the same direction
      left
      rw [k01, zero_mul, sub_zero] at hdet
      have h00 : (g⁻¹ * g') 0 0 ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hdet
        exact zero_ne_one hdet
      have hg' : g' = g * affineMatrix (2 * Complex.log ((g⁻¹ * g') 0 0)) 0 := by
        have e : g⁻¹ * g' = affineMatrix (2 * Complex.log ((g⁻¹ * g') 0 0)) 0 := by
          obtain ⟨a00, a01, a10, a11⟩ :=
            affineMatrix_apply (2 * Complex.log ((g⁻¹ * g') 0 0)) 0
          have hexp : exp (2 * Complex.log ((g⁻¹ * g') 0 0) / 2) = (g⁻¹ * g') 0 0 := by
            rw [mul_div_cancel_left₀ _ (two_ne_zero), Complex.exp_log h00]
          apply Subtype.ext
          ext i j
          fin_cases i <;> fin_cases j
          · exact (a00.trans hexp).symm
          · exact k01.trans (a01.trans (zero_mul _)).symm
          · exact k10.trans a10.symm
          · refine Eq.trans ?_ a11.symm
            rw [Complex.exp_neg, hexp]
            exact eq_inv_of_mul_eq_one_right hdet
        rw [← e, mul_inv_cancel_left]
      rw [hg'] at ht'
      exact (ht'.eq h.1 (ht.mul_affineMatrix _))
    · -- the opposite direction
      right
      rw [k00, zero_mul, zero_sub] at hdet
      have h10 : (g⁻¹ * g') 1 0 ≠ 0 := by
        intro h0
        rw [h0, mul_zero, neg_zero] at hdet
        exact zero_ne_one hdet
      have hg' : g' = g * inversionMatrix *
          affineMatrix (2 * Complex.log ((g⁻¹ * g') 1 0)) 0 := by
        have e : g⁻¹ * g' = inversionMatrix *
            affineMatrix (2 * Complex.log ((g⁻¹ * g') 1 0)) 0 := by
          obtain ⟨a00, a01, a10, a11⟩ :=
            affineMatrix_apply (2 * Complex.log ((g⁻¹ * g') 1 0)) 0
          have hexp : exp (2 * Complex.log ((g⁻¹ * g') 1 0) / 2) = (g⁻¹ * g') 1 0 := by
            rw [mul_div_cancel_left₀ _ (two_ne_zero), Complex.exp_log h10]
          have i00 : inversionMatrix 0 0 = 0 := rfl
          have i01 : inversionMatrix 0 1 = -1 := rfl
          have i10 : inversionMatrix 1 0 = 1 := rfl
          have i11 : inversionMatrix 1 1 = 0 := rfl
          apply Subtype.ext
          ext i j
          fin_cases i <;> fin_cases j
          · show (g⁻¹ * g') 0 0 = _
            rw [k00]
            show (0 : ℂ) = (inversionMatrix.1 * (affineMatrix _ 0).1) 0 0
            rw [Matrix.mul_apply, Fin.sum_univ_two]
            show (0 : ℂ) = inversionMatrix 0 0 * affineMatrix _ 0 0 0 +
              inversionMatrix 0 1 * affineMatrix _ 0 1 0
            rw [i00, a10]
            ring
          · show (g⁻¹ * g') 0 1 = (inversionMatrix.1 * (affineMatrix _ 0).1) 0 1
            rw [Matrix.mul_apply, Fin.sum_univ_two]
            show (g⁻¹ * g') 0 1 = inversionMatrix 0 0 * affineMatrix _ 0 0 1 +
              inversionMatrix 0 1 * affineMatrix _ 0 1 1
            rw [i00, i01, a11, Complex.exp_neg, hexp, zero_mul, zero_add, neg_one_mul]
            rw [eq_neg_iff_add_eq_zero]
            field_simp
            linear_combination -hdet
          · show (g⁻¹ * g') 1 0 = (inversionMatrix.1 * (affineMatrix _ 0).1) 1 0
            rw [Matrix.mul_apply, Fin.sum_univ_two]
            show (g⁻¹ * g') 1 0 = inversionMatrix 1 0 * affineMatrix _ 0 0 0 +
              inversionMatrix 1 1 * affineMatrix _ 0 1 0
            rw [i10, i11, a00, hexp]
            ring
          · show (g⁻¹ * g') 1 1 = _
            rw [k11]
            show (0 : ℂ) = (inversionMatrix.1 * (affineMatrix _ 0).1) 1 1
            rw [Matrix.mul_apply, Fin.sum_univ_two]
            show (0 : ℂ) = inversionMatrix 1 0 * affineMatrix _ 0 0 1 +
              inversionMatrix 1 1 * affineMatrix _ 0 1 1
            rw [i11, a01]
            ring
        rw [mul_assoc, ← e, mul_inv_cancel_left]
      rw [hg'] at ht'
      exact (ht'.eq h.1 (ht.neg.mul_affineMatrix _))

/-- **The complex length is a function on the group of the end.** For any other pair of
generators `m ^ p * l ^ q` and `m ^ r * l ^ s` of the group of the end, `p s - q r = ± 1`, and
the same direction of the axis, the complex length is the one for `m` and `l` composed with the
change of coordinates `(x, y) ↦ (p x + r y, q x + s y)` of `ℝ²`: the complex length of an
element of the group does not depend on the generators in which it is written. -/
theorem IsComplexLength.zpow_mul_zpow {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {g : SpecialLinearGroup (Fin 2) ℂ} {L L' : ℝ × ℝ →ₗ[ℝ] ℂ} (h : P.IsComplexLength m l g L)
    {p q r s : ℤ} (hdet : p * s - q * r = 1 ∨ p * s - q * r = -1)
    (hL' : ∀ x y : ℝ, L' (x, y) = L (p * x + r * y, q * x + s * y)) :
    P.IsComplexLength (m ^ p * l ^ q) (m ^ r * l ^ s) g L' := by
  obtain ⟨hg, h⟩ := h
  refine ⟨hg.zpow_mul_zpow hdet, ?_⟩
  rcases h with ⟨rfl, hc⟩ | ⟨hne, ht⟩
  · exact Or.inl ⟨LinearMap.ext fun ⟨x, y⟩ => by rw [hL']; rfl, hc.zpow_mul_zpow p q r s⟩
  · exact Or.inr ⟨hg.map_ne_one_or P.hol hdet hne, ht.zpow_mul_zpow p q r s hL'⟩

/-! ### General properties of the coefficient -/

/-- **The coefficient solves the generalized Dehn surgery equation.** The end has the finite
coefficient `(x, y)` exactly when it is a tube end along a directed geodesic whose lifted
holonomy `L` is a complex length of the end with `L (x, y) = 2 π i`. -/
theorem hasDehnSurgeryCoefficient_coe_iff {P : DevelopingPair S.homeomorph} {m l : S.Γ} {x y : ℝ} :
    P.HasDehnSurgeryCoefficient m l ((x, y) : ℝ × ℝ) ↔
      ∃ (g : SpecialLinearGroup (Fin 2) ℂ) (L : ℝ × ℝ →ₗ[ℝ] ℂ),
        P.IsComplexLength m l g L ∧ P.IsTubeEndAlong m l g L ∧
          L (x, y) = 2 * Real.pi * I := by
  constructor
  · rintro ⟨hg, ⟨h, -⟩ | ⟨a, b, L₁, L₂, hd, hne, htube, heq⟩⟩
    · exact absurd h (OnePoint.coe_ne_infty _)
    · have hab := OnePoint.coe_injective hd
      have ha : a = x := (congrArg Prod.fst hab).symm
      have hb : b = y := (congrArg Prod.snd hab).symm
      subst ha hb
      obtain ⟨g, L, hL, rfl, rfl⟩ := isTubeEnd_iff_exists_isTubeEndAlong.1 htube
      exact ⟨g, L, ⟨hg, Or.inr ⟨hne, hL.isAxialEndAlong hg⟩⟩, hL,
        by rw [apply_eq_mul_add_mul]; exact heq⟩
  · rintro ⟨g, L, ⟨hg, ⟨rfl, -⟩ | ⟨hne, -⟩⟩, htube, heq⟩
    · rw [LinearMap.zero_apply] at heq
      exact absurd heq.symm Complex.two_pi_I_ne_zero
    · exact ⟨hg, Or.inr ⟨x, y, L (1, 0), L (0, 1), rfl, hne, htube.isTubeEnd,
        by rw [← apply_eq_mul_add_mul]; exact heq⟩⟩

/-- A coefficient is given only to generators of the group of a rank two cusp of `X`. -/
theorem HasDehnSurgeryCoefficient.isCuspGenerators {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {d : OnePoint (ℝ × ℝ)} (h : P.HasDehnSurgeryCoefficient m l d) : S.IsCuspGenerators m l :=
  h.1

/-- The coefficient `∞` means exactly that `m` and `l` generate the group of a rank two cusp of
`X` and that the structure is complete near this end. -/
theorem hasDehnSurgeryCoefficient_infty_iff {P : DevelopingPair S.homeomorph} {m l : S.Γ} :
    P.HasDehnSurgeryCoefficient m l OnePoint.infty ↔
      S.IsCuspGenerators m l ∧ P.IsCompleteNear m l := by
  constructor
  · rintro ⟨hg, ⟨-, h⟩ | ⟨a, b, L₁, L₂, hd, -⟩⟩
    · exact ⟨hg, h⟩
    · exact absurd hd.symm (OnePoint.coe_ne_infty _)
  · exact fun h => ⟨h.1, Or.inl ⟨rfl, h.2⟩⟩

/-- An end that is a cusp of the structure has the coefficient `∞`. -/
theorem IsCuspEnd.hasDehnSurgeryCoefficient {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    (h : P.IsCuspEnd m l) (hg : S.IsCuspGenerators m l) :
    P.HasDehnSurgeryCoefficient m l OnePoint.infty :=
  hasDehnSurgeryCoefficient_infty_iff.2 ⟨hg, h.isCompleteNear hg⟩

/-- **Cusp or tube.** At an end that has the form of a cusp or of a tube, the coefficient is `∞`
exactly when the end is a cusp: a structure is not complete near a tube end, since the Cauchy
sequences that approach the geodesic do not converge. -/
theorem hasDehnSurgeryCoefficient_infty_iff_isCuspEnd {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    (hg : S.IsCuspGenerators m l) (h : P.IsCuspEnd m l ∨ ∃ L₁ L₂, P.IsTubeEnd m l L₁ L₂) :
    P.HasDehnSurgeryCoefficient m l OnePoint.infty ↔ P.IsCuspEnd m l := by
  refine ⟨fun hc => h.resolve_right ?_, fun h => h.hasDehnSurgeryCoefficient hg⟩
  rintro ⟨L₁, L₂, ht⟩
  exact ht.not_isCompleteNear hg (hasDehnSurgeryCoefficient_infty_iff.1 hc).2

/-- **Cusps in finite volume.** For a hyperbolic structure of finite volume the coefficient `∞` means
that the end is a cusp: an end that flares out has infinite volume. -/
theorem hasDehnSurgeryCoefficient_infty_iff_isCuspEnd_of_developedVolume_ne_top
    {P : DevelopingPair S.homeomorph} {m l : S.Γ} (hg : S.IsCuspGenerators m l)
    (hvol : Published2.DevelopedVolume.developedVolume P ≠ ⊤) :
    P.HasDehnSurgeryCoefficient m l OnePoint.infty ↔ P.IsCuspEnd m l :=
  ⟨fun h => ComparisonTheorems.CompleteEnd.isCuspEnd_of_developedVolume_ne_top hg
    (hasDehnSurgeryCoefficient_infty_iff.1 h).2 hvol, fun h => h.hasDehnSurgeryCoefficient hg⟩

/-- **A complete structure has the coefficient `∞` at every end.** -/
theorem IsComplete.hasDehnSurgeryCoefficient {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    (h : P.IsComplete) (hg : S.IsCuspGenerators m l) :
    P.HasDehnSurgeryCoefficient m l OnePoint.infty :=
  hasDehnSurgeryCoefficient_infty_iff.2 ⟨hg, h.isCompleteNear hg⟩

/-- **The complete structures are those with all coefficients `∞`.** If the ends of `X` are the
cusps of a cusp basis, a hyperbolic structure on `X` is complete exactly when it has the coefficient
`∞` at each of them. -/
theorem isComplete_iff_forall_hasDehnSurgeryCoefficient {k : ℕ} (c : S.CuspBasis k)
    (P : DevelopingPair S.homeomorph) :
    P.IsComplete ↔
      ∀ i, P.HasDehnSurgeryCoefficient (c.meridian i) (c.longitude i) OnePoint.infty := by
  rw [isComplete_iff_forall_isCompleteNear c.isCuspBasis]
  exact forall_congr' fun i => ⟨fun h => hasDehnSurgeryCoefficient_infty_iff.2
    ⟨c.isCuspGenerators i, h⟩, fun h => (hasDehnSurgeryCoefficient_infty_iff.1 h).2⟩

/-- The coefficient `(0, 0)` never occurs: `0 * L m + 0 * L l` is not `2 π i`. -/
theorem not_hasDehnSurgeryCoefficient_zero (P : DevelopingPair S.homeomorph) (m l : S.Γ) :
    ¬ P.HasDehnSurgeryCoefficient m l (((0 : ℝ), (0 : ℝ)) : ℝ × ℝ) := by
  rw [hasDehnSurgeryCoefficient_coe_iff]
  rintro ⟨g, L, -, -, h⟩
  rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, map_zero] at h
  exact Complex.two_pi_I_ne_zero h.symm

/-- **The filling curve has trivial holonomy.** If the coefficient is a pair `(p, q)` of
integers, the holonomy of `m ^ p * l ^ q` is trivial: this is the curve that bounds a disc in the
manifold obtained by the Dehn filling with slope `(p, q)`. -/
theorem HasDehnSurgeryCoefficient.hol_zpow_mul_zpow {P : DevelopingPair S.homeomorph}
    {m l : S.Γ} {p q : ℤ} (h : P.HasDehnSurgeryCoefficient m l (((p : ℝ), (q : ℝ)) : ℝ × ℝ)) :
    P.hol (m ^ p * l ^ q) = 1 := by
  rcases h.2 with ⟨h, -⟩ | ⟨a, b, L₁, L₂, hd, -, hax, heq⟩
  · exact absurd h (OnePoint.coe_ne_infty _)
  · have hab := OnePoint.coe_injective hd
    have ha : a = p := (congrArg Prod.fst hab).symm
    have hb : b = q := (congrArg Prod.snd hab).symm
    rw [ha, hb] at heq
    rw [map_mul, map_zpow, map_zpow]
    exact hax.hasAxisLengths.zpow_mul_zpow_eq_one (by exact_mod_cast heq)

/-- **The cone angle.** If the coefficient is `(t p, t q)` for integers `p`, `q` and a real
number `t ≠ 0`, the holonomy of `m ^ p * l ^ q` is the rotation by the angle `2 π / t` about
the axis: in a coordinate `g` that moves the vertical geodesic from `0` to `∞` to the axis it
is `(z, s) ↦ ((cos (2 π / t) + sin (2 π / t) i) z, s)`. This is the cone angle `2 π p / (t p)`
of the completion along the added circle; for `t = 1` the rotation is the identity. -/
theorem HasDehnSurgeryCoefficient.exists_forall_hol_zpow_mul_zpow_smul_eq
    {P : DevelopingPair S.homeomorph} {m l : S.Γ} {p q : ℤ} {t : ℝ} (ht : t ≠ 0)
    (h : P.HasDehnSurgeryCoefficient m l ((t * p, t * q) : ℝ × ℝ)) :
    ∃ g : SpecialLinearGroup (Fin 2) ℂ, ∀ x : UpperHalfSpace,
      P.hol (m ^ p * l ^ q) (g • x) = g • UpperHalfSpace.mk
        ((Real.cos (2 * Real.pi / t) + Real.sin (2 * Real.pi / t) * I) * x.z) x.t x.t_pos := by
  rcases h.2 with ⟨h, -⟩ | ⟨a, b, L₁, L₂, hd, -, htube, heq⟩
  · exact absurd h (OnePoint.coe_ne_infty _)
  · have hab := OnePoint.coe_injective hd
    have ha : a = t * p := (congrArg Prod.fst hab).symm
    have hb : b = t * q := (congrArg Prod.snd hab).symm
    rw [ha, hb] at heq
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
    have hL : (p : ℂ) * L₁ + q * L₂ = ((2 * Real.pi / t : ℝ) : ℂ) * I := by
      push_cast at heq ⊢
      field_simp
      linear_combination heq
    obtain ⟨g, hg⟩ := (htube.zpow_mul_zpow p q 0 0).hasAxisLengths
    refine ⟨g, fun x => ?_⟩
    rw [(hg x).1, hL, UpperHalfSpace.axial_ofReal_mul_I]

/-- **Reversing the axis.** The coefficients `(x, y)` and `(-x, -y)` occur together. -/
theorem HasDehnSurgeryCoefficient.neg {P : DevelopingPair S.homeomorph} {m l : S.Γ} {x y : ℝ}
    (h : P.HasDehnSurgeryCoefficient m l ((x, y) : ℝ × ℝ)) :
    P.HasDehnSurgeryCoefficient m l ((-x, -y) : ℝ × ℝ) := by
  rcases h with ⟨hg, ⟨h, -⟩ | ⟨a, b, L₁, L₂, hd, hne, htube, heq⟩⟩
  · exact absurd h (OnePoint.coe_ne_infty _)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OnePoint.coe_injective hd)
    exact ⟨hg, Or.inr ⟨-x, -y, -L₁, -L₂, rfl, hne, htube.neg, by
      push_cast
      linear_combination heq⟩⟩

/-- **Exchanging meridian and longitude** exchanges the two entries of the coefficient. -/
theorem HasDehnSurgeryCoefficient.swap {P : DevelopingPair S.homeomorph} {m l : S.Γ} {x y : ℝ}
    (h : P.HasDehnSurgeryCoefficient m l ((x, y) : ℝ × ℝ)) :
    P.HasDehnSurgeryCoefficient l m ((y, x) : ℝ × ℝ) := by
  rcases h with ⟨hg, ⟨h, -⟩ | ⟨a, b, L₁, L₂, hd, hne, htube, heq⟩⟩
  · exact absurd h (OnePoint.coe_ne_infty _)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OnePoint.coe_injective hd)
    exact ⟨hg.symm, Or.inr ⟨y, x, L₂, L₁, rfl, hne.symm, htube.symm, by
      linear_combination heq⟩⟩

/-- Exchanging meridian and longitude exchanges the two entries of the coefficient and fixes
`∞`. -/
theorem HasDehnSurgeryCoefficient.map_swap {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {d : OnePoint (ℝ × ℝ)} (h : P.HasDehnSurgeryCoefficient m l d) :
    P.HasDehnSurgeryCoefficient l m (d.map Prod.swap) := by
  induction d using OnePoint.rec with
  | infty =>
    obtain ⟨hg, g₁, g₂, N, h2, h1, hm, hl, hN⟩ := hasDehnSurgeryCoefficient_infty_iff.1 h
    exact hasDehnSurgeryCoefficient_infty_iff.2 ⟨hg.symm, g₁, g₂, N, h2, h1, hl, hm, hN⟩
  | coe p => exact h.swap

/-! ### Existence and uniqueness of the coefficient -/

/-- **The lifted holonomy of a tube end has rank two.** The complex lengths of the generators of
the group of a tube end are linearly independent over `ℝ`: their multiples never cancel, so the
equation `a L m + b L l = 2 π i` is not degenerate. -/
theorem IsTubeEnd.linearIndependent {P : DevelopingPair S.homeomorph} {m l : S.Γ} {L₁ L₂ : ℂ}
    (hg : S.IsCuspGenerators m l) (h : P.IsTubeEnd m l L₁ L₂) :
    LinearIndependent ℝ ![L₁, L₂] := by
  obtain ⟨g, L, hL, rfl, rfl⟩ := isTubeEnd_iff_exists_isTubeEndAlong.1 h
  refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
  have hv : L (x, y) = L 0 := by
    rw [apply_eq_mul_add_mul, map_zero]
    simpa [Complex.real_smul] using hxy
  exact ⟨congrArg Prod.fst (hL.injective hg hv), congrArg Prod.snd (hL.injective hg hv)⟩

/-- **The holonomy of a tube end is not trivial**: of the conditions on a coefficient in `ℝ²`, the
one that the holonomies of the two generators are not both trivial follows from the others. -/
theorem IsTubeEnd.hol_ne_one_or {P : DevelopingPair S.homeomorph} {m l : S.Γ} {L₁ L₂ : ℂ}
    (hg : S.IsCuspGenerators m l) (h : P.IsTubeEnd m l L₁ L₂) : P.hol m ≠ 1 ∨ P.hol l ≠ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨g, hax⟩ := h.hasAxisLengths
  have h1 := hax (UpperHalfSpace.mk 1 1 one_pos)
  rw [hcon.1, hcon.2] at h1
  refine not_exp_eq_one_and_of_linearIndependent (h.linearIndependent hg) ⟨?_, ?_⟩
  · simpa [UpperHalfSpace.axial_z] using
      (congrArg UpperHalfSpace.z (smul_left_cancel g h1.1)).symm
  · simpa [UpperHalfSpace.axial_z] using
      (congrArg UpperHalfSpace.z (smul_left_cancel g h1.2)).symm

/-- **The complex length of a tube end spans the plane**: a tube end has a complex length with
the values `L₁` and `L₂` at the two generators, and these are independent over `ℝ`. -/
theorem IsTubeEnd.exists_isComplexLength_linearIndependent {P : DevelopingPair S.homeomorph}
    {m l : S.Γ} {L₁ L₂ : ℂ} (hg : S.IsCuspGenerators m l) (hne : P.hol m ≠ 1 ∨ P.hol l ≠ 1)
    (h : P.IsTubeEnd m l L₁ L₂) :
    (∃ (g : SpecialLinearGroup (Fin 2) ℂ) (L : ℝ × ℝ →ₗ[ℝ] ℂ),
      P.IsComplexLength m l g L ∧ L (1, 0) = L₁ ∧ L (0, 1) = L₂) ∧
      LinearIndependent ℝ ![L₁, L₂] :=
  ⟨IsTubeEnd.exists_isComplexLength hg hne h, IsTubeEnd.linearIndependent hg h⟩

/-- **Every tube end has a coefficient in `ℝ²`**, provided the holonomy of the group of the end
is not trivial. -/
theorem exists_hasDehnSurgeryCoefficient_of_isTubeEnd {P : DevelopingPair S.homeomorph}
    {m l : S.Γ} {L₁ L₂ : ℂ} (hg : S.IsCuspGenerators m l) (hne : P.hol m ≠ 1 ∨ P.hol l ≠ 1)
    (h : P.IsTubeEnd m l L₁ L₂) :
    ∃ x y : ℝ, P.HasDehnSurgeryCoefficient m l ((x, y) : ℝ × ℝ) := by
  obtain ⟨g, L, hL, -, -⟩ := isTubeEnd_iff_exists_isTubeEndAlong.1 h
  obtain ⟨v, hv, -⟩ := hL.existsUnique_apply_eq hg (2 * Real.pi * I)
  exact ⟨v.1, v.2, hasDehnSurgeryCoefficient_coe_iff.2
    ⟨g, L, ⟨hg, Or.inr ⟨hne, hL.isAxialEndAlong hg⟩⟩, hL, hv⟩⟩

/-- **The coefficient is unique up to sign.** For every structure, not only for the model
deformations, two coefficients of one end are both `∞`, or are equal, or are opposite. -/
theorem HasDehnSurgeryCoefficient.eq_or_eq_neg {P : DevelopingPair S.homeomorph} {m l : S.Γ}
    {d d' : OnePoint (ℝ × ℝ)} (h : P.HasDehnSurgeryCoefficient m l d)
    (h' : P.HasDehnSurgeryCoefficient m l d') : d' = d ∨ d' = d.map Neg.neg := by
  induction d using OnePoint.rec with
  | infty =>
    induction d' using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe q =>
      obtain ⟨g, L, hL, ht, -⟩ := hasDehnSurgeryCoefficient_coe_iff.1 h'
      exact absurd (hasDehnSurgeryCoefficient_infty_iff.1 h).2
        (ht.isTubeEnd.not_isCompleteNear hL.1)
  | coe p =>
    obtain ⟨g, L, hL, ht, heq⟩ := hasDehnSurgeryCoefficient_coe_iff.1 h
    induction d' using OnePoint.rec with
    | infty =>
      exact absurd (hasDehnSurgeryCoefficient_infty_iff.1 h').2
        (ht.isTubeEnd.not_isCompleteNear hL.1)
    | coe q =>
      obtain ⟨g', L', hL', -, heq'⟩ := hasDehnSurgeryCoefficient_coe_iff.1 h'
      rcases hL.eq_or_eq_neg hL' with rfl | rfl
      · exact Or.inl (congrArg _ (ht.injective hL.1 (heq'.trans heq.symm)))
      · refine Or.inr (congrArg _ (ht.injective hL.1 ?_))
        rw [LinearMap.neg_apply] at heq'
        rw [map_neg, heq]
        linear_combination -heq'

/-! ### Pairs that do not generate the group of a cusp -/

/-- **Non-example: a trivial generator.** The pair of the identity and any `l` has no complex
length for any hyperbolic structure: it does not generate the group of a cusp. -/
theorem not_isComplexLength_one_left (P : DevelopingPair S.homeomorph) (l : S.Γ)
    (g : SpecialLinearGroup (Fin 2) ℂ) (L : ℝ × ℝ →ₗ[ℝ] ℂ) : ¬ P.IsComplexLength 1 l g L :=
  fun h => CompleteStructure.not_isCuspGenerators_one_left l h.isCuspGenerators

/-- **Non-example: a trivial generator.** The pair of the identity and any `l` has no
generalized Dehn surgery coefficient, finite or infinite, for any hyperbolic structure; in
particular the complete structure does not have the coefficient `∞` with respect to the pair
`(1, 1)`, although a horoball is developed injectively onto a horoball. -/
theorem not_hasDehnSurgeryCoefficient_one_left (P : DevelopingPair S.homeomorph) (l : S.Γ)
    (d : OnePoint (ℝ × ℝ)) : ¬ P.HasDehnSurgeryCoefficient 1 l d := fun h =>
  CompleteStructure.not_isCuspGenerators_one_left l h.isCuspGenerators

/-- **Non-example: a sublattice.** A square and any `l` have no complex length: they generate
at most a proper subgroup of the group of a cusp, whose first homology is not all of that of the
torus of the end. -/
theorem not_isComplexLength_sq (P : DevelopingPair S.homeomorph) (m l : S.Γ)
    (g : SpecialLinearGroup (Fin 2) ℂ) (L : ℝ × ℝ →ₗ[ℝ] ℂ) :
    ¬ P.IsComplexLength (m ^ 2) l g L := fun h =>
  CompleteStructure.not_isCuspGenerators_sq m l h.isCuspGenerators

/-- **Non-example: a sublattice.** A square and any `l` have no generalized Dehn surgery
coefficient: if the end of `m` and `l` has the coefficient `(x, y)`, the pair `(m ^ 2, l)`,
which would satisfy the equation with `(x / 2, y)`, has none. -/
theorem not_hasDehnSurgeryCoefficient_sq (P : DevelopingPair S.homeomorph) (m l : S.Γ)
    (d : OnePoint (ℝ × ℝ)) : ¬ P.HasDehnSurgeryCoefficient (m ^ 2) l d := fun h =>
  CompleteStructure.not_isCuspGenerators_sq m l h.isCuspGenerators

/-- **Non-example: a closed manifold.** If `X` is compact, no pair of elements of its group has
a complex length for any hyperbolic structure on `X`: a closed manifold has no end. -/
theorem not_isComplexLength_of_compactSpace [CompactSpace X] (P : DevelopingPair S.homeomorph)
    (m l : S.Γ) (g : SpecialLinearGroup (Fin 2) ℂ) (L : ℝ × ℝ →ₗ[ℝ] ℂ) :
    ¬ P.IsComplexLength m l g L := fun h =>
  CompleteStructure.not_isCuspGenerators_of_compactSpace m l h.isCuspGenerators

/-- **Non-example: a closed manifold.** If `X` is compact, no pair of elements of its group has
a generalized Dehn surgery coefficient, finite or infinite, for any hyperbolic structure on
`X`: a closed manifold has no end. -/
theorem not_hasDehnSurgeryCoefficient_of_compactSpace [CompactSpace X]
    (P : DevelopingPair S.homeomorph) (m l : S.Γ) (d : OnePoint (ℝ × ℝ)) :
    ¬ P.HasDehnSurgeryCoefficient m l d := fun h =>
  CompleteStructure.not_isCuspGenerators_of_compactSpace m l h.isCuspGenerators

/-- **Non-example: hyperbolic space itself.** If the group of `X` is trivial, as for `H³`
itself, no pair has a generalized Dehn surgery coefficient, finite or infinite. -/
theorem not_hasDehnSurgeryCoefficient_of_Γ_eq_bot (hS : S.Γ = ⊥) (P : DevelopingPair S.homeomorph)
    (m l : S.Γ) (d : OnePoint (ℝ × ℝ)) : ¬ P.HasDehnSurgeryCoefficient m l d := by
  have hm : m = 1 := Subtype.ext (Subgroup.mem_bot.1 (hS ▸ m.2))
  rw [hm]
  exact not_hasDehnSurgeryCoefficient_one_left P l d

/-- **Non-example: the rank one cusp.** On the orbit space of `H³` by the group generated by one
translation, no pair has a complex length or a generalized Dehn surgery coefficient, finite or
infinite: its end is not a rank two cusp. -/
theorem not_hasDehnSurgeryCoefficient_rankOneModel (P : DevelopingPair rankOneModel.homeomorph)
    (m l : rankOneModel.Γ) (g : SpecialLinearGroup (Fin 2) ℂ) (L : ℝ × ℝ →ₗ[ℝ] ℂ)
    (d : OnePoint (ℝ × ℝ)) :
    ¬ P.IsComplexLength m l g L ∧ ¬ P.HasDehnSurgeryCoefficient m l d :=
  ⟨fun h => CompleteStructure.not_isCuspGenerators_rankOneModel m l h.isCuspGenerators,
    fun h => CompleteStructure.not_isCuspGenerators_rankOneModel m l h.isCuspGenerators⟩

section Cusp

variable (hΓ : ∀ γ ∈ S.Γ, ∃ c : ℂ, IsTranslationBy γ c)

/-- The model deformation `cuspPair` of the tests of developing pairs is the structure
`cuspDeformation` that the tests below use. -/
theorem cuspPair_eq_cuspDeformation (w : ℂ) : cuspPair S hΓ w = cuspDeformation hΓ w :=
  rfl

/-- **Example.** In the model deformation of a cusp with parameter `w ≠ 0`, the end is a tube
end with respect to the translations by `a` and `b`, with lifted holonomies `w a` and `w b`. In
the proof the developing map sends the horoball of the points of height greater than
one onto the deleted neighbourhood of radius `arsinh (1 / |w|)` of the geodesic from `-1 / w` to
`∞`, as a covering map, and the continuous logarithm is `w z - log w - log √(1 + |w|² t²)`. -/
theorem isTubeEnd_cuspDeformation {w a b : ℂ} {m l : S.Γ}
    (hm : IsTranslationBy m a) (hl : IsTranslationBy l b)
    (hw : w ≠ 0) : (cuspDeformation hΓ w).IsTubeEnd m l (w * a) (w * b) :=
  exists_tube_cuspDeformation hΓ hm hl hw

/-- For `w ≠ 0` the holonomies of the model deformation on two translations that are linearly
independent over `ℝ` are not both trivial. -/
theorem hol_cuspDeformation_ne_one {w a b : ℂ} {m l : S.Γ}
    (hm : IsTranslationBy m a) (hl : IsTranslationBy l b)
    (hw : w ≠ 0) (hab : LinearIndependent ℝ ![a, b]) :
    (cuspDeformation hΓ w).hol m ≠ 1 ∨ (cuspDeformation hΓ w).hol l ≠ 1 := by
  by_contra hcon
  push Not at hcon
  rw [show (cuspDeformation hΓ w).hol m = _ from cuspHol_apply hΓ w m hm,
    show (cuspDeformation hΓ w).hol l = _ from cuspHol_apply hΓ w l hl] at hcon
  exact not_exp_eq_one_and_of_linearIndependent (linearIndependent_mul_left hw hab)
    ⟨exp_eq_one_of_moebius_cuspHolMatrix_eq_one hcon.1,
      exp_eq_one_of_moebius_cuspHolMatrix_eq_one hcon.2⟩

/-- **Non-example.** In the model deformation of a cusp with parameter `w ≠ 0` the end is no
longer a cusp. -/
theorem not_isCuspEnd_cuspDeformation {w a b : ℂ} {m l : S.Γ}
    (hm : IsTranslationBy m a) (hl : IsTranslationBy l b)
    (hw : w ≠ 0) (hab : LinearIndependent ℝ ![a, b]) :
    ¬ (cuspDeformation hΓ w).IsCuspEnd m l := by
  intro h
  rcases re_ne_zero_or_of_linearIndependent (linearIndependent_mul_left hw hab) with h1 | h1
  · exact not_isCuspEnd_cuspPair S hΓ l hm h1 h
  · exact not_isCuspEnd_cuspPair S hΓ m hl h1 h.symm

/-! #### The complex length of the model deformation -/

/-- **Example.** In the model deformation of a cusp with parameter `w ≠ 0`, the end is a tube
end along the geodesic from `-1 / w` to `∞`, with this direction, with respect to the
translations by `a` and `b`, and the lifted holonomy is `(x, y) ↦ w (x a + y b)`: the
translation by `c` has the lifted holonomy `w c`. -/
theorem isTubeEndAlong_cuspDeformation {w a b : ℂ} {m l : S.Γ}
    (hm : IsTranslationBy m a) (hl : IsTranslationBy l b) (hw : w ≠ 0)
    {L : ℝ × ℝ →ₗ[ℝ] ℂ} (hL : ∀ x y : ℝ, L (x, y) = w * (x * a + y * b)) :
    (cuspDeformation hΓ w).IsTubeEndAlong m l (affineMatrix 0 (-1 / w)) L := by
  obtain ⟨r, ζ, h5, h6, hc, he, hs⟩ := exists_lift_cuspDeformation hΓ hw
  have e1 : L (1, 0) = w * a := by
    rw [hL]
    push_cast
    ring
  have e2 : L (0, 1) = w * b := by
    rw [hL]
    push_cast
    ring
  refine isTubeEndAlong_of_isTubeShift horoball_one.le horoball_one.ge h5 h6 hc.continuousOn
    (fun p _ => he p) ?_ ?_
  · rw [e1]
    exact ⟨image_setOf_one_lt_t_of_shift hm, (hs m a hm).1, fun p _ => (hs m a hm).2 p⟩
  · rw [e2]
    exact ⟨image_setOf_one_lt_t_of_shift hl, (hs l b hl).1, fun p _ => (hs l b hl).2 p⟩

/-- **Example and value.** In the model deformation of a cusp with parameter `w`, the end whose
group is generated by the translations by `a` and `b`, linearly independent over `ℝ`, has the
complex length `(x, y) ↦ w (x a + y b)` with respect to the axis from `-1 / w` to `∞`, directed
towards `∞`: the complex length of the translation by `c` is `w c`. For `w = 0`, the complete
structure, this is `0`. -/
theorem isComplexLength_cuspDeformation {a b : ℂ} {m l : S.Γ}
    (hm : IsTranslationBy m a) (hl : IsTranslationBy l b)
    (hab : LinearIndependent ℝ ![a, b])
    (hgen : ∀ γ ∈ S.Γ, γ ∈ Subgroup.closure
      {(m : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l : UpperHalfSpace ≃ᵢ UpperHalfSpace)}) (w : ℂ)
    {L : ℝ × ℝ →ₗ[ℝ] ℂ} (hL : ∀ x y : ℝ, L (x, y) = w * (x * a + y * b)) :
    (cuspDeformation hΓ w).IsComplexLength m l (affineMatrix 0 (-1 / w)) L := by
  refine ⟨CompleteStructure.isCuspGenerators_of_translations hm hl hab hgen, ?_⟩
  rcases eq_or_ne w 0 with rfl | hw
  · rw [cuspDeformation_zero]
    exact Or.inl ⟨LinearMap.ext fun ⟨x, y⟩ => by rw [hL, zero_mul]; rfl,
      isCuspEnd_developingPair hm hl⟩
  · exact Or.inr ⟨hol_cuspDeformation_ne_one hΓ hm hl hw hab,
      (isTubeEndAlong_cuspDeformation hΓ hm hl hw hL).isAxialEndAlong
        (CompleteStructure.isCuspGenerators_of_translations hm hl hab hgen)⟩

/-- **The complex length varies continuously from zero along the model deformation.** At the
time `s` of the path `cuspDeformationPath hΓ w` from the complete structure to the model
deformation with parameter `w`, the end has the complex length `(x, y) ↦ s w (x a + y b)`. -/
theorem isComplexLength_cuspDeformationPath {a b : ℂ} {m l : S.Γ}
    (hm : IsTranslationBy m a) (hl : IsTranslationBy l b)
    (hab : LinearIndependent ℝ ![a, b])
    (hgen : ∀ γ ∈ S.Γ, γ ∈ Subgroup.closure
      {(m : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l : UpperHalfSpace ≃ᵢ UpperHalfSpace)}) (w : ℂ)
    (s : unitInterval) {L : ℝ × ℝ →ₗ[ℝ] ℂ}
    (hL : ∀ x y : ℝ, L (x, y) = s * (w * (x * a + y * b))) :
    (cuspDeformationPath hΓ w s).IsComplexLength m l (affineMatrix 0 (-1 / (s * w))) L := by
  rw [cuspDeformationPath_apply]
  exact isComplexLength_cuspDeformation hΓ hm hl hab hgen _ fun x y => by rw [hL, mul_assoc]

/-- **The lift pins the complex lengths.** In the model deformation of a cusp with parameter
`w ≠ 0`, the end is a tube end with respect to the translations by `a ≠ 0` and `b`, with
holonomies not both trivial, only with the complex lengths `(w a, w b)` or, for the reversed
axis, `(-w a, -w b)`. -/
theorem IsTubeEnd.eq_or_eq_neg_of_cuspDeformation {w a b : ℂ} {m l : S.Γ}
    (hm : IsTranslationBy m a) (hl : IsTranslationBy l b)
    (hw : w ≠ 0) (ha : a ≠ 0) (hne : Complex.exp (w * a) ≠ 1 ∨ Complex.exp (w * b) ≠ 1)
    {L₁ L₂ : ℂ} (h : (cuspDeformation hΓ w).IsTubeEnd m l L₁ L₂) :
    (L₁ = w * a ∧ L₂ = w * b) ∨ (L₁ = -(w * a) ∧ L₂ = -(w * b)) := by
  obtain ⟨g₁, g₂, g, r, N, ζ, h1, h2, h3, -, -, -, h7, hc, he, hs⟩ := h
  refine eq_or_eq_neg_of_continuousOn_log_cuspDev hw ha hne h1 h2 (fun p hp => ?_) (fun p => ?_)
    hc he fun p hp => ?_
  · rw [← hm p, ← h3]
    exact Set.mem_image_of_mem _ hp
  · have := h7 p
    rwa [cuspDeformation_hol hΓ w m hm, cuspDeformation_hol hΓ w l hl] at this
  · have := hs p hp
    rwa [hm p, hl p] at this

/-- **The values are forced.** The only complex lengths of the end of the model deformation of a
cusp with parameter `w ≠ 0` are `(x, y) ↦ w (x a + y b)` and its negative, for the reversed
axis. -/
theorem IsComplexLength.eq_or_eq_neg_of_cuspDeformation {w a b : ℂ} {m l : S.Γ}
    (hm : IsTranslationBy m a) (hl : IsTranslationBy l b)
    (hw : w ≠ 0) (hab : LinearIndependent ℝ ![a, b]) {g : SpecialLinearGroup (Fin 2) ℂ}
    {L : ℝ × ℝ →ₗ[ℝ] ℂ} (h : (cuspDeformation hΓ w).IsComplexLength m l g L) :
    (∀ x y : ℝ, L (x, y) = w * (x * a + y * b)) ∨
      ∀ x y : ℝ, L (x, y) = -(w * (x * a + y * b)) := by
  obtain ⟨L₀, hL₀⟩ := exists_linearMap_apply_eq (w * a) (w * b)
  have e : ∀ x y : ℝ, L₀ (x, y) = w * (x * a + y * b) := fun x y => by
    rw [hL₀]
    ring
  have h₀ : (cuspDeformation hΓ w).IsComplexLength m l (affineMatrix 0 (-1 / w)) L₀ :=
    ⟨h.1, Or.inr ⟨hol_cuspDeformation_ne_one hΓ hm hl hw hab,
      (isTubeEndAlong_cuspDeformation hΓ hm hl hw e).isAxialEndAlong h.1⟩⟩
  rcases h₀.eq_or_eq_neg h with rfl | rfl
  · exact Or.inl e
  · exact Or.inr fun x y => by rw [LinearMap.neg_apply, e]

/-- **Non-example: the lift sees the angle itself.** The holonomies of the model deformation of
a cusp have the complex lengths `w a + 2 π i` and `w b` along their common axis as well, since a
full turn is not seen by an isometry; but the linear map with these values at the generators is
not a complex length of the end, for any direction of the axis: the lift of the developing map
fixes the angle of rotation, not only its class modulo `2 π`. -/
theorem not_isComplexLength_cuspDeformation_add_two_pi {w a b : ℂ} {m l : S.Γ}
    (hm : IsTranslationBy m a) (hl : IsTranslationBy l b)
    (hw : w ≠ 0) (hab : LinearIndependent ℝ ![a, b]) (g : SpecialLinearGroup (Fin 2) ℂ)
    {L : ℝ × ℝ →ₗ[ℝ] ℂ}
    (hL : ∀ x y : ℝ, L (x, y) = x * (w * a + 2 * Real.pi * I) + y * (w * b)) :
    HasAxisLengths ((cuspDeformation hΓ w).hol m) ((cuspDeformation hΓ w).hol l)
        (L (1, 0)) (L (0, 1)) ∧
      ¬ (cuspDeformation hΓ w).IsComplexLength m l g L := by
  have e1 : L (1, 0) = w * a + 2 * Real.pi * I := by
    rw [hL]
    push_cast
    ring
  have e2 : L (0, 1) = w * b := by
    rw [hL]
    push_cast
    ring
  constructor
  · obtain ⟨g', hg'⟩ := (isTubeEnd_cuspDeformation hΓ hm hl hw).hasAxisLengths
    rw [e1, e2]
    refine ⟨g', fun p => ⟨?_, (hg' p).2⟩⟩
    rw [(hg' p).1]
    congr 1
    refine UpperHalfSpace.ext ?_ ?_
    · show Complex.exp (w * a) * p.z = Complex.exp (w * a + 2 * Real.pi * I) * p.z
      rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    · show Real.exp (w * a).re * p.t = Real.exp (w * a + 2 * Real.pi * I).re * p.t
      simp
  · intro h
    have hb : b ≠ 0 := by
      rintro rfl
      rw [LinearIndependent.pair_iff] at hab
      exact one_ne_zero (hab 0 1 (by simp)).2
    rcases h.eq_or_eq_neg_of_cuspDeformation hΓ hm hl hw hab with e | e
    · have h1 := e 1 0
      rw [e1] at h1
      have : (2 * Real.pi * I : ℂ) = 0 := by
        push_cast at h1
        linear_combination h1
      exact Complex.two_pi_I_ne_zero this
    · have h2 := e 0 1
      rw [e2] at h2
      have : w * b = 0 := by
        push_cast at h2
        linear_combination h2 / 2
      exact mul_ne_zero hw hb this

/-- **Value at the complete structure.** For the complete structure, two translations `m` and
`l` have a complex length exactly when they generate the group of a rank two cusp, and then
their complex length is `0` and no other, for every direction: the holonomies are parabolic, so
there is no tube end. -/
theorem isComplexLength_developingPair_iff {a b : ℂ} {m l : S.Γ}
    (hm : IsTranslationBy m a) (hl : IsTranslationBy l b) {g : SpecialLinearGroup (Fin 2) ℂ}
    {L : ℝ × ℝ →ₗ[ℝ] ℂ} :
    S.developingPair.IsComplexLength m l g L ↔ S.IsCuspGenerators m l ∧ L = 0 := by
  constructor
  · rintro ⟨hg, ⟨h1, -⟩ | ⟨hne, h⟩⟩
    · exact ⟨hg, h1⟩
    · exfalso
      have hm' : S.developingPair.hol m = translation a :=
        IsometryEquiv.ext fun p => (hm p).trans (translation_apply a p).symm
      have hl' : S.developingPair.hol l = translation b :=
        IsometryEquiv.ext fun p => (hl p).trans (translation_apply b p).symm
      have h0 := h.hol_eq_one_of_hasFixedPointLogs_zero (by
        rw [hm', hl']
        exact hasFixedPointLogs_translation a b)
      exact hne.elim (fun h1 => h1 h0.1) fun h1 => h1 h0.2
  · rintro ⟨hg, rfl⟩
    exact ⟨hg, Or.inl ⟨rfl, isCuspEnd_developingPair hm hl⟩⟩

/-! #### Coefficients of the model deformation -/

/-- **Example and value.** In the model deformation of a cusp with parameter `w ≠ 0`, the end
whose group is generated by the translations by `a` and `b`, linearly independent over `ℝ`, has
generalized Dehn surgery coefficient `(x, y)`, where `x` and `y` are the real numbers with
`x (w a) + y (w b) = 2 π i`. -/
theorem hasDehnSurgeryCoefficient_cuspDeformation {w a b : ℂ} {m l : S.Γ}
    (hm : IsTranslationBy m a) (hl : IsTranslationBy l b)
    (hw : w ≠ 0) (hab : LinearIndependent ℝ ![a, b])
    (hgen : ∀ γ ∈ S.Γ, γ ∈ Subgroup.closure
      {(m : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l : UpperHalfSpace ≃ᵢ UpperHalfSpace)}) {x y : ℝ}
    (hxy : (x : ℂ) * (w * a) + y * (w * b) = 2 * Real.pi * I) :
    (cuspDeformation hΓ w).HasDehnSurgeryCoefficient m l ((x, y) : ℝ × ℝ) :=
  ⟨CompleteStructure.isCuspGenerators_of_translations hm hl hab hgen,
    Or.inr ⟨x, y, w * a, w * b, rfl, hol_cuspDeformation_ne_one hΓ hm hl hw hab,
      isTubeEnd_cuspDeformation hΓ hm hl hw, hxy⟩⟩

/-- **Non-example.** In the model deformation of a cusp with parameter `w ≠ 0` the end does not
have coefficient `∞`: the structure is not complete near it. -/
theorem not_hasDehnSurgeryCoefficient_cuspDeformation_infty {w a b : ℂ} {m l : S.Γ}
    (hm : IsTranslationBy m a) (hl : IsTranslationBy l b) (hw : w ≠ 0) :
    ¬ (cuspDeformation hΓ w).HasDehnSurgeryCoefficient m l OnePoint.infty := fun h =>
  (isTubeEnd_cuspDeformation hΓ hm hl hw).not_isCompleteNear h.isCuspGenerators
    (hasDehnSurgeryCoefficient_infty_iff.1 h).2

/-- **The value is forced.** In the model deformation of a cusp with parameter `w ≠ 0`, a finite
generalized Dehn surgery coefficient `(x, y)` of the end satisfies
`x (w a) + y (w b) = ± 2 π i`: the complex lengths of the end are `± (w a, w b)`. -/
theorem HasDehnSurgeryCoefficient.mul_add_mul_of_cuspDeformation {w a b : ℂ} {m l : S.Γ}
    (hm : IsTranslationBy m a) (hl : IsTranslationBy l b)
    (hw : w ≠ 0) (hab : LinearIndependent ℝ ![a, b]) {x y : ℝ}
    (h : (cuspDeformation hΓ w).HasDehnSurgeryCoefficient m l ((x, y) : ℝ × ℝ)) :
    (x : ℂ) * (w * a) + y * (w * b) = 2 * Real.pi * I ∨
      (x : ℂ) * (w * a) + y * (w * b) = -(2 * Real.pi * I) := by
  obtain ⟨g, L, hL, -, heq⟩ := hasDehnSurgeryCoefficient_coe_iff.1 h
  rcases hL.eq_or_eq_neg_of_cuspDeformation hΓ hm hl hw hab with e | e
  · left
    rw [e] at heq
    linear_combination heq
  · right
    rw [e] at heq
    linear_combination -heq

/-- **Uniqueness of the value.** In the model deformation of a cusp with parameter `w ≠ 0`, the
only generalized Dehn surgery coefficients of the end are `(x, y)` and `(-x, -y)`, where
`x (w a) + y (w b) = 2 π i`: the lift of the developing map leaves no other choice than the
direction of the axis. In particular the coefficient is not `∞`. -/
theorem HasDehnSurgeryCoefficient.eq_or_eq_neg_of_cuspDeformation {w a b : ℂ} {m l : S.Γ}
    (hm : IsTranslationBy m a) (hl : IsTranslationBy l b)
    (hw : w ≠ 0) (hab : LinearIndependent ℝ ![a, b]) {x y : ℝ}
    (hxy : (x : ℂ) * (w * a) + y * (w * b) = 2 * Real.pi * I) {d : OnePoint (ℝ × ℝ)}
    (h : (cuspDeformation hΓ w).HasDehnSurgeryCoefficient m l d) :
    d = ((x, y) : ℝ × ℝ) ∨ d = ((-x, -y) : ℝ × ℝ) := by
  have hind := linearIndependent_mul_left hw hab
  induction d using OnePoint.rec with
  | infty =>
    exact absurd h (not_hasDehnSurgeryCoefficient_cuspDeformation_infty hΓ hm hl hw)
  | coe p =>
    obtain ⟨x', y'⟩ := p
    rcases h.mul_add_mul_of_cuspDeformation hΓ hm hl hw hab with heq | heq
    · left
      obtain ⟨rfl, rfl⟩ := eq_and_eq_of_linearIndependent hind (heq.trans hxy.symm)
      rfl
    · right
      have h3 : ((-x' : ℝ) : ℂ) * (w * a) + ((-y' : ℝ) : ℂ) * (w * b) =
          x * (w * a) + y * (w * b) := by
        push_cast
        linear_combination -heq - hxy
      obtain ⟨h4, h5⟩ := eq_and_eq_of_linearIndependent hind h3
      rw [show x' = -x by linarith, show y' = -y by linarith]

/-- **Small deformations have coefficients near `∞`.** If `d w` is a generalized Dehn surgery
coefficient of the end of the model deformation with parameter `w`, for every `w ≠ 0`, then
`d w` tends to `∞` as `w` tends to `0`: a finite coefficient `(x, y)` satisfies
`x (w a) + y (w b) = ± 2 π i`, so its norm is at least `2 π / (|w| (|a| + |b|))`. -/
theorem tendsto_hasDehnSurgeryCoefficient_cuspDeformation {a b : ℂ} {m l : S.Γ}
    (hm : IsTranslationBy m a) (hl : IsTranslationBy l b)
    (hab : LinearIndependent ℝ ![a, b]) {d : ℂ → OnePoint (ℝ × ℝ)}
    (hd : ∀ w, w ≠ 0 → (cuspDeformation hΓ w).HasDehnSurgeryCoefficient m l (d w)) :
    Filter.Tendsto d (𝓝[≠] 0) (𝓝 OnePoint.infty) := by
  rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
  rintro K ⟨-, hK⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ × ℝ)
  have hev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ‖w‖ * ((|R| + 1) * (‖a‖ + ‖b‖)) < 2 * Real.pi := by
    have hc : ContinuousAt (fun w : ℂ => ‖w‖ * ((|R| + 1) * (‖a‖ + ‖b‖))) 0 := by fun_prop
    have h0 : ‖(0 : ℂ)‖ * ((|R| + 1) * (‖a‖ + ‖b‖)) < 2 * Real.pi := by
      rw [norm_zero, zero_mul]
      exact Real.two_pi_pos
    exact nhdsWithin_le_nhds (hc.eventually (gt_mem_nhds h0))
  filter_upwards [hev, self_mem_nhdsWithin] with w hw1 hw0
  have h := hd w hw0
  generalize d w = e at h
  induction e using OnePoint.rec with
  | infty => exact Or.inr rfl
  | coe p =>
    refine Or.inl ⟨p, fun hp => ?_, rfl⟩
    obtain ⟨x, y⟩ := p
    have hnorm : ‖(x, y)‖ ≤ |R| := by
      have := hR hp
      rw [mem_closedBall_zero_iff] at this
      exact this.trans (le_abs_self R)
    have hx : |x| ≤ |R| := (le_max_left _ _).trans (by simpa [Prod.norm_def] using hnorm)
    have hy : |y| ≤ |R| := (le_max_right _ _).trans (by simpa [Prod.norm_def] using hnorm)
    have key : ‖(x : ℂ) * (w * a) + y * (w * b)‖ = 2 * Real.pi := by
      rcases h.mul_add_mul_of_cuspDeformation hΓ hm hl hw0 hab with heq | heq
      · rw [heq]
        simp [abs_of_pos Real.pi_pos]
      · rw [heq]
        simp [abs_of_pos Real.pi_pos]
    have bound : ‖(x : ℂ) * (w * a) + y * (w * b)‖ ≤ ‖w‖ * (|R| * (‖a‖ + ‖b‖)) := by
      calc ‖(x : ℂ) * (w * a) + y * (w * b)‖
          ≤ ‖(x : ℂ) * (w * a)‖ + ‖(y : ℂ) * (w * b)‖ := norm_add_le _ _
        _ = ‖w‖ * (|x| * ‖a‖ + |y| * ‖b‖) := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            ring
        _ ≤ ‖w‖ * (|R| * (‖a‖ + ‖b‖)) := by
            gcongr
            nlinarith [norm_nonneg a, norm_nonneg b, abs_nonneg R]
    have : ‖w‖ * (|R| * (‖a‖ + ‖b‖)) ≤ ‖w‖ * ((|R| + 1) * (‖a‖ + ‖b‖)) := by
      gcongr
      linarith
    linarith

/-- **Value at the complete structure.** For the complete structure, two translations `m` and
`l` have a coefficient exactly when they generate the group of a rank two cusp, and then the
coefficient is `∞` and no other: the end is a cusp, and it has no tube end, since its holonomies
are parabolic. -/
theorem hasDehnSurgeryCoefficient_developingPair_iff {a b : ℂ} {m l : S.Γ}
    (hm : IsTranslationBy m a) (hl : IsTranslationBy l b) {d : OnePoint (ℝ × ℝ)} :
    S.developingPair.HasDehnSurgeryCoefficient m l d ↔
      S.IsCuspGenerators m l ∧ d = OnePoint.infty := by
  constructor
  · intro h
    refine ⟨h.isCuspGenerators, ?_⟩
    induction d using OnePoint.rec with
    | infty => rfl
    | coe p =>
      exfalso
      obtain ⟨x, y⟩ := p
      obtain ⟨g, L, hL, -, heq⟩ := hasDehnSurgeryCoefficient_coe_iff.1 h
      obtain ⟨-, rfl⟩ := (isComplexLength_developingPair_iff hm hl).1 hL
      rw [LinearMap.zero_apply] at heq
      exact Complex.two_pi_I_ne_zero heq.symm
  · rintro ⟨hg, rfl⟩
    exact (isCuspEnd_developingPair hm hl).hasDehnSurgeryCoefficient hg

include hΓ in
/-- **The generators must generate.** For a group of horizontal translations and the
translations `m`, `l` by `a`, `b`, linearly independent over `ℝ`, the complete structure has
the coefficient `∞` with respect to `m` and `l` exactly when `m` and `l` generate the group:
translations that generate a sublattice only are not generators of the group of the end. -/
theorem hasDehnSurgeryCoefficient_developingPair_infty_iff {a b : ℂ} {m l : S.Γ}
    (hm : IsTranslationBy m a) (hl : IsTranslationBy l b)
    (hab : LinearIndependent ℝ ![a, b]) :
    S.developingPair.HasDehnSurgeryCoefficient m l OnePoint.infty ↔
      ∀ γ ∈ S.Γ, γ ∈ Subgroup.closure
        {(m : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l : UpperHalfSpace ≃ᵢ UpperHalfSpace)} := by
  rw [hasDehnSurgeryCoefficient_developingPair_iff hm hl]
  constructor
  · rintro ⟨hg, -⟩
    exact hg.mem_closure_of_translations hΓ
  · exact fun hgen => ⟨CompleteStructure.isCuspGenerators_of_translations hm hl hab hgen, rfl⟩

include hΓ in
/-- **All coefficients but `(0, 0)` occur for the model of a cusp.** For a group of horizontal
translations generated by the translations `m`, `l` by `a`, `b`, linearly independent over `ℝ`,
a point `d` of `ℝ² ∪ {∞}` is the generalized Dehn surgery coefficient of the end for some
hyperbolic structure exactly when `d ≠ (0, 0)`: `∞` for the complete structure, and `(x, y)` for
the model deformation with parameter `w = 2 π i / (x a + y b)`. -/
theorem exists_hasDehnSurgeryCoefficient_iff {a b : ℂ} {m l : S.Γ}
    (hm : IsTranslationBy m a) (hl : IsTranslationBy l b)
    (hab : LinearIndependent ℝ ![a, b])
    (hgen : ∀ γ ∈ S.Γ, γ ∈ Subgroup.closure
      {(m : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l : UpperHalfSpace ≃ᵢ UpperHalfSpace)})
    (d : OnePoint (ℝ × ℝ)) :
    (∃ P : DevelopingPair S.homeomorph, P.HasDehnSurgeryCoefficient m l d) ↔
      d ≠ (((0 : ℝ), (0 : ℝ)) : ℝ × ℝ) := by
  have hg := CompleteStructure.isCuspGenerators_of_translations hm hl hab hgen
  constructor
  · rintro ⟨P, h⟩ rfl
    exact not_hasDehnSurgeryCoefficient_zero P m l h
  · intro hd
    induction d using OnePoint.rec with
    | infty => exact ⟨_, (isCuspEnd_developingPair hm hl).hasDehnSurgeryCoefficient hg⟩
    | coe p =>
      obtain ⟨x, y⟩ := p
      have hne : (x : ℂ) * a + y * b ≠ 0 := by
        intro h0
        rw [LinearIndependent.pair_iff] at hab
        obtain ⟨rfl, rfl⟩ := hab x y (by simpa only [Complex.real_smul] using h0)
        exact hd rfl
      have hw : 2 * Real.pi * I / ((x : ℂ) * a + y * b) ≠ 0 :=
        div_ne_zero Complex.two_pi_I_ne_zero hne
      refine ⟨cuspDeformation hΓ (2 * Real.pi * I / ((x : ℂ) * a + y * b)),
        hasDehnSurgeryCoefficient_cuspDeformation hΓ hm hl hw hab hgen ?_⟩
      field_simp

include hΓ in
/-- **The model deformations are deformations of the complete structure.** For a group of
horizontal translations generated by the translations `m`, `l` by `a`, `b`, linearly independent
over `ℝ`, every `d ≠ (0, 0)` is the coefficient of the end for a hyperbolic structure `P` that is
joined to the complete one by a path along which `m` and `l` have complex lengths `u s`, `v s`,
the values at `(1, 0)` and `(0, 1)` of a complex length of the end, that vary continuously from
`0`, and a finite `d = (x, y)` then satisfies `x (u 1) + y (v 1) = 2 π i`. -/
theorem exists_path_hasDehnSurgeryCoefficient {a b : ℂ} {m l : S.Γ}
    (hm : IsTranslationBy m a) (hl : IsTranslationBy l b)
    (hab : LinearIndependent ℝ ![a, b])
    (hgen : ∀ γ ∈ S.Γ, γ ∈ Subgroup.closure
      {(m : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l : UpperHalfSpace ≃ᵢ UpperHalfSpace)})
    {d : OnePoint (ℝ × ℝ)}
    (hd : d ≠ (((0 : ℝ), (0 : ℝ)) : ℝ × ℝ)) :
    ∃ (P : DevelopingPair S.homeomorph) (φ : Path S.developingPair P) (u v : unitInterval → ℂ),
      Continuous u ∧ Continuous v ∧ u 0 = 0 ∧ v 0 = 0 ∧
      (∀ s, ∃ (g : SpecialLinearGroup (Fin 2) ℂ) (L : ℝ × ℝ →ₗ[ℝ] ℂ),
        (φ s).IsComplexLength m l g L ∧ L (1, 0) = u s ∧ L (0, 1) = v s) ∧
      P.HasDehnSurgeryCoefficient m l d ∧
      ∀ x y : ℝ, d = ((x, y) : ℝ × ℝ) → x * u 1 + y * v 1 = 2 * Real.pi * I := by
  have hg := CompleteStructure.isCuspGenerators_of_translations hm hl hab hgen
  induction d using OnePoint.rec with
  | infty =>
    refine ⟨S.developingPair, Path.refl _, fun _ => 0, fun _ => 0, continuous_const,
      continuous_const, rfl, rfl,
      fun s => ⟨1, 0, ⟨hg, Or.inl ⟨rfl, isCuspEnd_developingPair hm hl⟩⟩, rfl, rfl⟩,
      (isCuspEnd_developingPair hm hl).hasDehnSurgeryCoefficient hg, fun x y h => ?_⟩
    exact absurd h.symm (OnePoint.coe_ne_infty _)
  | coe p =>
    obtain ⟨x, y⟩ := p
    have hne : (x : ℂ) * a + y * b ≠ 0 := by
      intro h0
      rw [LinearIndependent.pair_iff] at hab
      obtain ⟨rfl, rfl⟩ := hab x y (by simpa only [Complex.real_smul] using h0)
      exact hd rfl
    have hw : 2 * Real.pi * I / ((x : ℂ) * a + y * b) ≠ 0 :=
      div_ne_zero Complex.two_pi_I_ne_zero hne
    have hxy : (x : ℂ) * (2 * Real.pi * I / ((x : ℂ) * a + y * b) * a) +
        y * (2 * Real.pi * I / ((x : ℂ) * a + y * b) * b) = 2 * Real.pi * I := by
      field_simp
    refine ⟨_, cuspDeformationPath hΓ (2 * Real.pi * I / ((x : ℂ) * a + y * b)),
      fun s => (s : ℝ) * (2 * Real.pi * I / ((x : ℂ) * a + y * b) * a),
      fun s => (s : ℝ) * (2 * Real.pi * I / ((x : ℂ) * a + y * b) * b),
      by fun_prop, by fun_prop, by simp, by simp, fun s => ?_,
      hasDehnSurgeryCoefficient_cuspDeformation hΓ hm hl hw hab hgen hxy, fun x' y' h => ?_⟩
    · obtain ⟨L, hL⟩ := exists_linearMap_apply_eq
        ((s : ℝ) * (2 * Real.pi * I / ((x : ℂ) * a + y * b) * a))
        ((s : ℝ) * (2 * Real.pi * I / ((x : ℂ) * a + y * b) * b))
      refine ⟨_, L, isComplexLength_cuspDeformationPath hΓ hm hl hab hgen _ s fun x' y' => ?_,
        by simpa using hL 1 0, by simpa using hL 0 1⟩
      rw [hL]
      ring
    have hxy' := OnePoint.coe_injective h
    have hx : x' = x := (congrArg Prod.fst hxy').symm
    have hy : y' = y := (congrArg Prod.snd hxy').symm
    subst hx hy
    simp only [Set.Icc.coe_one, Complex.ofReal_one, one_mul]
    exact hxy

/-! #### The collar of the model deformation

A hyperbolic structure that has the holonomy of the model deformation but is not developed onto
a deleted neighbourhood of a geodesic: the model deformation restricted to the complement of a
collar of the cusp. It shows that the coefficient of an end is not a function of the holonomy
alone, and that a complex length does not require the end to be developed onto a tube. -/

/-- The collar of the model deformation has the holonomy of the model deformation. -/
theorem hol_cuspCollar (w : ℂ) (σ : ℝ) :
    (cuspCollar hΓ w σ).hol = (cuspDeformation hΓ w).hol :=
  cuspCollar_hol hΓ w σ

/-- The collar of the model deformation has no cusp end: its holonomy is that of the model
deformation, which is loxodromic on a translation by `c` with `re (w c) ≠ 0`. -/
theorem not_isCuspEnd_cuspCollar {w : ℂ} {σ : ℝ} {m : S.Γ} (l : S.Γ) {c : ℂ}
    (hc : IsTranslationBy m c) (hw : (w * c).re ≠ 0) :
    ¬ (cuspCollar hΓ w σ).IsCuspEnd m l := by
  intro h
  have hA : (cuspCollar hΓ w σ).hol m = moebius (cuspHolMatrix w c) := cuspHol_apply hΓ w m hc
  obtain ⟨q, hq⟩ := h.exists_dist_lt hA (abs_pos.2 hw)
  rw [hA] at hq
  have h3 := abs_re_le_dist_affineMatrix_smul (w * c) (c * expSlope (w * c)) q
  exact absurd hq (not_lt.2 h3)

/-- **Non-example: the collar.** The model deformation of a cusp restricted to the complement of
a collar of the cusp has the holonomy of the model deformation, but no neighbourhood of its end
is developed onto a deleted neighbourhood of a geodesic: it has no tube end, whatever the
complex lengths. -/
theorem not_isTubeEnd_cuspCollar {w a b : ℂ} {m l : S.Γ}
    (hm : IsTranslationBy m a) (hl : IsTranslationBy l b)
    (hw : w ≠ 0) (hab : LinearIndependent ℝ ![a, b]) {σ : ℝ} (hσ : σ ≠ 0) (L₁ L₂ : ℂ) :
    ¬ (cuspCollar hΓ w σ).IsTubeEnd m l L₁ L₂ := by
  rintro ⟨g₁, g₂, g, r, N, ζ, h2, -, hmN, hlN, himg, -⟩
  have hne : N.Nonempty := (horoball_nonempty g₂).mono h2
  rcases re_ne_zero_or_of_linearIndependent (linearIndependent_mul_left hw hab) with h1 | h1
  · exact image_cuspDev_squeeze_ne_thickening_diff hw h1 hσ hne
      (fun p hp n => mk_add_intCast_mul_mem hm hmN hp n) g r himg
  · exact image_cuspDev_squeeze_ne_thickening_diff hw h1 hσ hne
      (fun p hp n => mk_add_intCast_mul_mem hl hlN hp n) g r himg

/-- **Example: an end with a complex length that is not a tube end.** The complex length needs
only the axis and the angle about it: the collar of the model deformation, whose end is not
developed onto a tube about the axis (`not_isTubeEnd_cuspCollar`), has the complex length
`(x, y) ↦ w (x a + y b)` of the model deformation. -/
theorem isComplexLength_cuspCollar {w a b : ℂ} {m l : S.Γ}
    (hm : IsTranslationBy m a) (hl : IsTranslationBy l b) (hw : w ≠ 0)
    (hab : LinearIndependent ℝ ![a, b])
    (hgen : ∀ γ ∈ S.Γ, γ ∈ Subgroup.closure
      {(m : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l : UpperHalfSpace ≃ᵢ UpperHalfSpace)}) (σ : ℝ)
    {L : ℝ × ℝ →ₗ[ℝ] ℂ} (hL : ∀ x y : ℝ, L (x, y) = w * (x * a + y * b)) :
    (cuspCollar hΓ w σ).IsComplexLength m l (affineMatrix 0 (-1 / w)) L := by
  refine ⟨CompleteStructure.isCuspGenerators_of_translations hm hl hab hgen,
    Or.inr ⟨by rw [cuspCollar_hol]; exact hol_cuspDeformation_ne_one hΓ hm hl hw hab, ?_⟩⟩
  obtain ⟨r, ζ, -, -, hc, he, hs⟩ := exists_lift_cuspDeformation hΓ hw
  have hshift : ∀ (γ : S.Γ) (c : ℂ), IsTranslationBy γ c →
      (cuspCollar hΓ w σ).IsTubeShift (affineMatrix 0 (-1 / w)) (horoball 1)
        (fun p => ζ (UpperHalfSpace.squeeze σ p)) γ (w * c) := fun γ c hγ => by
    refine ⟨by rw [horoball_one]; exact image_setOf_one_lt_t_of_shift hγ, fun p => ?_,
      fun p _ => ?_⟩
    · rw [cuspCollar_hol]
      exact (hs γ c hγ).1 p
    show ζ (UpperHalfSpace.squeeze σ _) = _
    rw [hγ, UpperHalfSpace.squeeze_mk_add, ← hγ]
    exact (hs γ c hγ).2 _
  have e1 : L (1, 0) = w * a := by simp [hL]
  have e2 : L (0, 1) = w * b := by simp [hL]
  refine isAxialEndAlong_of_isTubeShift (h₀ := 1)
    (hc.comp (UpperHalfSpace.isLocalHomeomorph_squeeze σ).continuous).continuousOn
    (fun p _ => he (UpperHalfSpace.squeeze σ p)) (e1 ▸ hshift m a hm) (e2 ▸ hshift l b hl)

/-- **Non-example: the coefficient is not determined by the holonomy.** The collar of the model
deformation with parameter `w` has the holonomy of the model deformation, whose end has a
coefficient, but its own end has none, finite or infinite. This includes the collar of the cusp of
the complete structure, for `w = 0`: its holonomy is parabolic, but it is not complete near the
end. -/
theorem not_hasDehnSurgeryCoefficient_cuspCollar {w a b : ℂ} {m l : S.Γ}
    (hm : IsTranslationBy m a) (hl : IsTranslationBy l b)
    (hab : LinearIndependent ℝ ![a, b]) {σ : ℝ} (hσ : σ ≠ 0)
    (d : OnePoint (ℝ × ℝ)) : ¬ (cuspCollar hΓ w σ).HasDehnSurgeryCoefficient m l d := by
  rintro ⟨-, ⟨-, hc⟩ | ⟨x, y, L₁, L₂, -, hne, ht, -⟩⟩
  · exact not_isCompleteNear_of_forall_exists_cauchy (hab.ne_zero 0) hm
      (ComparisonTheorems.CompleteEnd.exists_cauchy_forall_not_tendsto_cuspCollar hΓ hσ) hc
  · rcases eq_or_ne w 0 with rfl | hw
    · have hm' : (cuspCollar hΓ 0 σ).hol m = translation a := by
        rw [hol_cuspCollar, cuspDeformation_zero]
        exact IsometryEquiv.ext fun p => (hm p).trans (translation_apply a p).symm
      have hl' : (cuspCollar hΓ 0 σ).hol l = translation b := by
        rw [hol_cuspCollar, cuspDeformation_zero]
        exact IsometryEquiv.ext fun p => (hl p).trans (translation_apply b p).symm
      have h0 := ht.hasAxisLengths.eq_one_of_hasFixedPointLogs_zero (by
        rw [hm', hl']
        exact hasFixedPointLogs_translation a b)
      exact hne.elim (fun h => h h0.1) fun h => h h0.2
    · exact not_isTubeEnd_cuspCollar hΓ hm hl hw hab hσ _ _ ht

/-! #### The flared end

The orbit space of `H³` by a group generated by two independent translations is the product of a
torus and a line, and has two ends. The flip `(z, t) ↦ (z, 1 / t)` exchanges them. It develops a
complete hyperbolic structure `cuspFlip hΓ`, whose end at infinity is not a cusp but flares out,
with infinite volume. -/

/-- **Example: complete, but no cusp.** The flipped structure is complete. So it has the coefficient
`∞` at its end, and no other coefficient, although this end is not a cusp. -/
theorem hasDehnSurgeryCoefficient_cuspFlip_iff {a b : ℂ} {m l : S.Γ}
    (hm : IsTranslationBy m a) (hl : IsTranslationBy l b) (hab : LinearIndependent ℝ ![a, b])
    (hgen : ∀ γ ∈ S.Γ, γ ∈ Subgroup.closure
      {(m : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l : UpperHalfSpace ≃ᵢ UpperHalfSpace)}) :
    (cuspFlip hΓ).IsComplete ∧ ¬ (cuspFlip hΓ).IsCuspEnd m l ∧
      ∀ d, (cuspFlip hΓ).HasDehnSurgeryCoefficient m l d ↔ d = OnePoint.infty := by
  have h := (isComplete_cuspFlip hΓ).hasDehnSurgeryCoefficient
    (CompleteStructure.isCuspGenerators_of_translations hm hl hab hgen)
  refine ⟨isComplete_cuspFlip hΓ, not_isCuspEnd_cuspFlip hΓ l (hab.ne_zero 0) hm, fun d =>
    ⟨fun h' => ?_, fun hd => hd ▸ h⟩⟩
  exact (h.eq_or_eq_neg h').elim id id

include hΓ in
/-- **Example: complete near one end only.** Some hyperbolic structure that is not complete has the
coefficient `∞` at the end of a cusp: the coefficient sees only what happens near the end. -/
theorem exists_hasDehnSurgeryCoefficient_infty_not_isComplete {m l : S.Γ}
    (hg : S.IsCuspGenerators m l) :
    ∃ P : DevelopingPair S.homeomorph,
      P.HasDehnSurgeryCoefficient m l OnePoint.infty ∧ ¬ P.IsComplete := by
  obtain ⟨P, hP, hc⟩ := ComparisonTheorems.CompleteEnd.exists_isCuspEnd_not_isComplete hΓ m l
  exact ⟨P, hP.hasDehnSurgeryCoefficient hg, hc⟩

end Cusp

end DevelopingPair

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}

/-! ### Cusp bases -/

/-- In the coordinate of its cusp horoball, the meridian and the longitude of a cusp are
translations, so the logarithms of their derivatives at the fixed point are `0`. -/
theorem CuspBasis.hasFixedPointLogs_zero (c : S.CuspBasis k) (i : Fin k) :
    HasFixedPointLogs (c.meridian i : UpperHalfSpace ≃ᵢ UpperHalfSpace)
      (c.longitude i : UpperHalfSpace ≃ᵢ UpperHalfSpace) 0 0 := by
  obtain ⟨g, a, b, -, hm, hl, -⟩ := c.isCuspBasis
  refine ⟨g i, a i, b i, fun p => ?_⟩
  rw [UpperHalfSpace.axial_zero]
  exact ⟨hm i p, hl i p⟩

/-- Every cusp of a cusp basis is a cusp end of the complete structure. -/
theorem CuspBasis.isCuspEnd_developingPair (c : S.CuspBasis k) (i : Fin k) :
    S.developingPair.IsCuspEnd (c.meridian i) (c.longitude i) := by
  obtain ⟨g, a, b, -, hm, hl, -⟩ := c.isCuspBasis
  exact ⟨g i, g i, g i, horoball (g i), subset_rfl, subset_rfl, image_horoball_of_shift (hm i),
    image_horoball_of_shift (hl i), Function.injective_id.injOn, Set.image_id _⟩

/-- **Value at the complete structure.** For the complete structure, every cusp of a cusp basis
has the complex length `0` and no other, for every direction: the holonomies of its meridian and
longitude are parabolic, so the cusp is not a tube end. -/
theorem CuspBasis.isComplexLength_developingPair_iff (c : S.CuspBasis k) (i : Fin k)
    {g : SpecialLinearGroup (Fin 2) ℂ} {L : ℝ × ℝ →ₗ[ℝ] ℂ} :
    S.developingPair.IsComplexLength (c.meridian i) (c.longitude i) g L ↔ L = 0 := by
  constructor
  · rintro ⟨-, ⟨h1, -⟩ | ⟨hne, h⟩⟩
    · exact h1
    · have h0 := h.hol_eq_one_of_hasFixedPointLogs_zero (c.hasFixedPointLogs_zero i)
      exact absurd h0.2 (hne.resolve_left fun h => h h0.1)
  · rintro rfl
    exact ⟨c.isCuspGenerators i, Or.inl ⟨rfl, c.isCuspEnd_developingPair i⟩⟩

/-- **Value at the complete structure.** For the complete structure, every cusp of a cusp basis
has generalized Dehn surgery coefficient `∞` and no other. -/
theorem CuspBasis.hasDehnSurgeryCoefficient_developingPair_iff (c : S.CuspBasis k) (i : Fin k)
    {d : OnePoint (ℝ × ℝ)} :
    S.developingPair.HasDehnSurgeryCoefficient (c.meridian i) (c.longitude i) d ↔
      d = OnePoint.infty := by
  constructor
  · intro h
    induction d using OnePoint.rec with
    | infty => rfl
    | coe p =>
      exfalso
      obtain ⟨x, y⟩ := p
      obtain ⟨g, L, hL, -, heq⟩ := DevelopingPair.hasDehnSurgeryCoefficient_coe_iff.1 h
      rw [(c.isComplexLength_developingPair_iff i).1 hL, LinearMap.zero_apply] at heq
      exact Complex.two_pi_I_ne_zero heq.symm
  · rintro rfl
    exact (c.isCuspEnd_developingPair i).hasDehnSurgeryCoefficient (c.isCuspGenerators i)

end CompleteStructure

/-! ### A manifold of finite volume with six cusps -/

/-- **Example of the source's kind.** The orbit space of the congruence subgroup of level `2 + i`
of the Picard group is a complete hyperbolic 3-manifold of finite volume with six cusps. For its
complete structure, each cusp of a cusp basis has generalized Dehn surgery coefficient `∞` and no
other. -/
theorem exists_cuspBasis_picardModel_hasDehnSurgeryCoefficient_iff :
    ∃ c : picardModel.CuspBasis 6, picardModel.volume < ⊤ ∧
      ∀ (i : Fin 6) (d : OnePoint (ℝ × ℝ)),
        picardModel.developingPair.HasDehnSurgeryCoefficient (c.meridian i) (c.longitude i) d ↔
          d = OnePoint.infty := by
  obtain ⟨c, -⟩ := exists_cuspBasis_picardModel
  exact ⟨c, c.volume_lt_top, fun i d => c.hasDehnSurgeryCoefficient_developingPair_iff i⟩

/-! ### The model of a rank two cusp -/

section CuspModel

variable (a b : ℂ) (h : LinearIndependent ℝ ![a, b])

/-- The group of the model of a rank two cusp consists of horizontal translations. -/
theorem exists_forall_apply_eq_of_mem_cuspModel :
    ∀ γ ∈ (cuspModel a b h).Γ, ∃ c : ℂ, IsTranslationBy γ c := by
  intro γ hγ
  obtain ⟨m, n, rfl⟩ := mem_closure_pair_translation.1 hγ
  exact ⟨_, fun p => translation_apply _ p⟩

/-- The translation by `a` as an element of the group of the model of a rank two cusp. -/
def cuspModelMeridian : (cuspModel a b h).Γ :=
  ⟨translation a, Subgroup.subset_closure (Set.mem_insert _ _)⟩

/-- The translation by `b` as an element of the group of the model of a rank two cusp. -/
def cuspModelLongitude : (cuspModel a b h).Γ :=
  ⟨translation b, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩

/-- The translations by `a` and `b` generate the group of the model of a rank two cusp. -/
theorem mem_closure_cuspModelMeridian_cuspModelLongitude :
    ∀ γ ∈ (cuspModel a b h).Γ, γ ∈ Subgroup.closure
      {(cuspModelMeridian a b h : UpperHalfSpace ≃ᵢ UpperHalfSpace),
        (cuspModelLongitude a b h : UpperHalfSpace ≃ᵢ UpperHalfSpace)} :=
  fun _ hγ => hγ

/-- **The model of a rank two cusp has every coefficient but `(0, 0)`**: the orbit space of
`H³` by the translations by `m a + n b` has a hyperbolic structure with generalized Dehn surgery
coefficient `d` at its end, with respect to the translations by `a` and `b`, exactly when
`d ≠ (0, 0)`. -/
theorem exists_hasDehnSurgeryCoefficient_cuspModel_iff (d : OnePoint (ℝ × ℝ)) :
    (∃ P : DevelopingPair (cuspModel a b h).homeomorph,
      P.HasDehnSurgeryCoefficient (cuspModelMeridian a b h) (cuspModelLongitude a b h) d) ↔
      d ≠ (((0 : ℝ), (0 : ℝ)) : ℝ × ℝ) :=
  DevelopingPair.exists_hasDehnSurgeryCoefficient_iff
    (exists_forall_apply_eq_of_mem_cuspModel a b h) (fun p => translation_apply a p)
    (fun p => translation_apply b p) h (mem_closure_cuspModelMeridian_cuspModelLongitude a b h) d

/-- **Every coefficient but `(0, 0)` along a deformation.** The model of a rank two cusp has a
hyperbolic structure `P` with coefficient `d` that is joined to the complete one by a path along
which the translations by `a` and `b` have complex lengths `u s`, `v s`, the values at `(1, 0)`
and `(0, 1)` of a complex length of the end, varying continuously from `0`, with
`x (u 1) + y (v 1) = 2 π i` when `d = (x, y)`, exactly when `d ≠ (0, 0)`. -/
theorem exists_path_hasDehnSurgeryCoefficient_cuspModel_iff (d : OnePoint (ℝ × ℝ)) :
    (∃ (P : DevelopingPair (cuspModel a b h).homeomorph)
        (φ : Path (cuspModel a b h).developingPair P) (u v : unitInterval → ℂ),
        Continuous u ∧ Continuous v ∧ u 0 = 0 ∧ v 0 = 0 ∧
        (∀ s, ∃ (g : SpecialLinearGroup (Fin 2) ℂ) (L : ℝ × ℝ →ₗ[ℝ] ℂ),
          (φ s).IsComplexLength (cuspModelMeridian a b h) (cuspModelLongitude a b h) g L ∧
            L (1, 0) = u s ∧ L (0, 1) = v s) ∧
        P.HasDehnSurgeryCoefficient (cuspModelMeridian a b h) (cuspModelLongitude a b h) d ∧
        ∀ x y : ℝ, d = ((x, y) : ℝ × ℝ) → x * u 1 + y * v 1 = 2 * Real.pi * I) ↔
      d ≠ (((0 : ℝ), (0 : ℝ)) : ℝ × ℝ) := by
  constructor
  · rintro ⟨P, -, -, -, -, -, -, -, -, hP, -⟩ rfl
    exact DevelopingPair.not_hasDehnSurgeryCoefficient_zero P _ _ hP
  · exact DevelopingPair.exists_path_hasDehnSurgeryCoefficient
      (exists_forall_apply_eq_of_mem_cuspModel a b h) (fun p => translation_apply a p)
      (fun p => translation_apply b p) h (mem_closure_cuspModelMeridian_cuspModelLongitude a b h)

end CuspModel

/-- **A total angle of two full turns.** On the orbit space of `H³` by the translations by `1`
and `i` some hyperbolic structure has, at its end, a complex length with the value `4 π i` at
the translation by `1`, whose holonomy is then the identity, and the real value `-4 π` at the
translation by `i`: the imaginary part is a real number and not only an angle. -/
theorem exists_isComplexLength_eq_four_pi_mul_I (h : LinearIndependent ℝ ![(1 : ℂ), I]) :
    ∃ (P : DevelopingPair (cuspModel 1 I h).homeomorph) (g : SpecialLinearGroup (Fin 2) ℂ)
      (L : ℝ × ℝ →ₗ[ℝ] ℂ),
      P.IsComplexLength (cuspModelMeridian 1 I h) (cuspModelLongitude 1 I h) g L ∧
        L (1, 0) = 4 * Real.pi * I ∧ L (0, 1) = -(4 * Real.pi : ℝ) ∧
        P.hol (cuspModelMeridian 1 I h) = 1 := by
  set w : ℂ := 4 * Real.pi * I with hw
  have hw0 : w ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  obtain ⟨L, hL⟩ := DevelopingPair.exists_linearMap_apply_eq (w * 1) (w * I)
  have hΓ := exists_forall_apply_eq_of_mem_cuspModel 1 I h
  have hm : ∀ p : UpperHalfSpace,
      (cuspModelMeridian 1 I h : UpperHalfSpace ≃ᵢ UpperHalfSpace) p =
        UpperHalfSpace.mk (p.z + 1) p.t p.t_pos := fun p => translation_apply 1 p
  have hl : ∀ p : UpperHalfSpace,
      (cuspModelLongitude 1 I h : UpperHalfSpace ≃ᵢ UpperHalfSpace) p =
        UpperHalfSpace.mk (p.z + I) p.t p.t_pos := fun p => translation_apply I p
  have hlen := DevelopingPair.isComplexLength_cuspDeformation hΓ hm hl h
    (mem_closure_cuspModelMeridian_cuspModelLongitude 1 I h) w
    (L := L) fun x y => by rw [hL]; ring
  refine ⟨_, _, L, hlen, ?_, ?_, ?_⟩
  · simp [hL, hw]
  · simp [hL, hw, mul_assoc]
  · refine IsometryEquiv.ext fun p => ?_
    obtain ⟨q, rfl⟩ : ∃ q, affineMatrix 0 (-1 / w) • q = p := ⟨_, smul_inv_smul _ p⟩
    have e := hlen.hol_zpow_mul_zpow_smul
      (DevelopingPair.not_isCuspEnd_cuspDeformation hΓ hm hl hw0 h) 1 0 q
    have e1 : L (((1 : ℤ) : ℝ), ((0 : ℤ) : ℝ)) = (2 : ℤ) * (2 * Real.pi * I) := by
      simp [hL, hw]
      ring
    rw [e1, zpow_one, zpow_zero, mul_one] at e
    rw [e, IsometryEquiv.coe_one, id_eq]
    congr 1
    refine UpperHalfSpace.ext ?_ ?_
    · rw [UpperHalfSpace.mk_z, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    · simp

end Hyperbolic

end
