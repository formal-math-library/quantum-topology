/-
Curves of which multiples are homotopic have a bigon in every position.
-/
import Canon.Lemmas.BorderedFloer.CurvePosition.RegularClass
import Canon.Lemmas.BorderedFloer.DoubleTranslate
import Canon.Lemmas.FurtherNotions.CurveFloer.DimensionFormula
import Canon.Lemmas.StatementNotions.BorderedFloer.ModelPairs
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Bigons between curves with homotopic multiples

Two pulled tight curves of which multiples are freely homotopic have a bigon in every admissible
position.  Otherwise the crossings that belong to the common period would be a basis of their part
of the homology, which for trivial local systems makes them two, and for a local system whose
transport along the common period fixes only zero makes them none.

So a curve and its double have a bigon in every position, although they are not homotopic: that
curves without homotopic components have a position without bigons is false for curves that are
multiples of others.

## Main results

* `BorderedFloer.CurvePosition.exists_isBigon_of_isFreelyHomotopic`: the bigon.
* `BorderedFloer.CurvePosition.exists_isPeriodic_forall_isBigon`: a curve and its double.
-/

open Set Real
open scoped ContDiff Kronecker Matrix

noncomputable section

namespace BorderedFloer.CurvePosition

open BorderedFloer CurveFloer CurvePairing PuncturedTorus SineFinger StatementNotions
  StatementNotions.ModelPairs

/-- For every nonzero power there is an automorphism of a vector space over `F₂` whose power fixes
only zero. -/
theorem exists_isUnit_one_add_zpow {n : ℤ} (hn : n ≠ 0) :
    ∃ (r : ℕ) (M : GL (Fin r) (ZMod 2)), 0 < r ∧
      IsUnit (1 + ((M ^ n : GL (Fin r) (ZMod 2)) : Matrix (Fin r) (Fin r) (ZMod 2))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let k := n.natAbs + 1
  let F := GaloisField 2 k
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = 2 ^ k - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, GaloisField.card 2 k (by omega)]
  have hgn : ((g ^ n : Fˣ) : F) ≠ 1 := fun h => by
    have h1 := orderOf_dvd_iff_zpow_eq_one.2 (Units.ext h)
    have h2 := Int.le_of_dvd (by omega) (Int.dvd_natAbs.2 h1)
    rw [hord] at h2
    have h3 := Nat.lt_two_pow_self (n := k)
    omega
  let b := Module.finBasis (ZMod 2) F
  let φ := (Algebra.leftMulMatrix b).toRingHom
  refine ⟨_, Units.map φ.toMonoidHom g, Module.finrank_pos (R := ZMod 2) (M := F), ?_⟩
  have h1 : (1 : F) + ((g ^ n : Fˣ) : F) ≠ 0 := fun h => hgn (by
    have := eq_neg_of_add_eq_zero_right h
    rwa [CharTwo.neg_eq] at this)
  have h2 := (isUnit_iff_ne_zero.2 h1).map φ
  rw [map_add, map_one] at h2
  rw [← map_zpow]
  exact h2

/-- Pulled tight curves in admissible position of which lifts have a common period have a bigon:
otherwise the number of crossings of these lifts in a period would be two by the trivial local
systems and none by one whose transport along the period fixes only zero. -/
theorem exists_isBigon_of_mem_fixer {c c' : DecoratedCurve} (hc : c.IsPulledTight)
    (hc' : c'.IsPulledTight) (h : IsAdmissiblePair (fun _ : Fin 1 => c) fun _ : Fin 1 => c')
    (L : LiftedPair c.curve c'.curve) {g : FreeGroup (Fin 2)} {n : ℤ × ℤ} (hn : n ∈ L.fixer g)
    (hn0 : n ≠ 0) : ∃ s s' t t', IsBigon c.curve c'.curve s s' t t' := by
  classical
  by_contra! hb
  let _ : Fintype (intersectionParameters c.curve c'.curve) :=
    (finite_intersectionParameters c.isImmersed c'.isImmersed (h 0 0).1).fintype
  obtain ⟨a, ha₁, ha₂, ha⟩ := (LiftedPair.fixer_eq_bot_or_eq_zmultiples (L := L)
    (LiftedPair.period_ne_one hc.1) (LiftedPair.period₂_ne_one hc'.1) g).resolve_left fun e =>
      hn0 (by rwa [e, AddSubgroup.mem_bot] at hn)
  -- the number of crossings of the class, counted by a local system on the second curve
  have key {r : ℕ} (M : GL (Fin r) (ZMod 2)) (hr : 0 < r) :
      Nat.card (L.cosetCrossings g) * r = 2 * Module.finrank (ZMod 2) (LinearMap.ker
        (1 + transport ⟨c.curve, 1, 1, one_pos, c.isImmersed⟩
          ⟨c'.curve, r, M, hr, c'.isImmersed⟩ a).vecMulLinear) := by
    let d : DecoratedCurve := ⟨c.curve, 1, 1, one_pos, c.isImmersed⟩
    let d' : DecoratedCurve := ⟨c'.curve, r, M, hr, c'.isImmersed⟩
    let L' : LiftedPair d.curve d'.curve := L
    have h1 := (FurtherTheory.CurveFloer.hasClassHomology_of_isPulledTight d d' hc hc' (h 0 0).1
      (h 0 0).2 L').2 g a ha ha₁ ha₂
    have hM : L'.classMatrix g = 0 := Matrix.ext fun x y =>
      finsum_eq_zero_of_forall_eq_zero fun n => if_neg (hb _ _ _ _)
    rw [← h1, hM]
    refine ((finrank_homology_of_eq_zero (LinearMap.ext fun v => Matrix.vecMul_zero v)).trans
      ?_).symm
    rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin, mul_one]
  obtain ⟨r, M, hr, hM⟩ := exists_isUnit_one_add_zpow ha₂
  have h1 := key 1 one_pos
  have h2 := key M hr
  have e1 : 1 + transport ⟨c.curve, 1, 1, one_pos, c.isImmersed⟩
      ⟨c'.curve, 1, 1, one_pos, c'.isImmersed⟩ a = 0 := by
    simp only [transport, one_zpow, Units.val_one, Matrix.transpose_one, Matrix.one_kronecker_one]
    rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul]
  have e2 : LinearMap.ker (1 + transport ⟨c.curve, 1, 1, one_pos, c.isImmersed⟩
      ⟨c'.curve, r, M, hr, c'.isImmersed⟩ a).vecMulLinear = ⊥ := by
    have e : 1 + transport ⟨c.curve, 1, 1, one_pos, c.isImmersed⟩
        ⟨c'.curve, r, M, hr, c'.isImmersed⟩ a =
          (1 + ((M ^ a.2 : GL (Fin r) (ZMod 2)) : Matrix (Fin r) (Fin r) (ZMod 2)))ᵀ ⊗ₖ 1 := by
      simp only [transport, one_zpow, Units.val_one, Matrix.transpose_one, Matrix.transpose_add,
        Matrix.add_kronecker, Matrix.one_kronecker_one]
    rw [e, LinearMap.ker_eq_bot, Matrix.coe_vecMulLinear]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine Matrix.vecMul_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 ?_)
    rw [Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 ((Matrix.isUnit_transpose _).2 hM)).pow _
  rw [e2, finrank_bot] at h2
  have h3 : Module.finrank (ZMod 2) (LinearMap.ker (Matrix.vecMulLinear
      (0 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) (ZMod 2)))) = 1 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [show Matrix.vecMulLinear (0 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) (ZMod 2)) = 0 from
      LinearMap.ext fun v => Matrix.vecMul_zero v, LinearMap.ker_zero, finrank_top,
      Module.finrank_fintype_fun_eq_card]
    rfl
  rw [e1, h3] at h1
  have h4 : Nat.card (L.cosetCrossings g) = 0 := by
    have := Nat.mul_eq_zero.1 h2
    omega
  omega

/-- **Curves with homotopic multiples have a bigon.**  In every admissible position of two pulled
tight curves of which multiples are freely homotopic, possibly after one is reversed, there is a
bigon. -/
theorem exists_isBigon_of_isFreelyHomotopic {c c' : DecoratedCurve} (hc : c.IsPulledTight)
    (hc' : c'.IsPulledTight) (h : IsAdmissiblePair (fun _ : Fin 1 => c) fun _ : Fin 1 => c')
    {m n : ℕ} (hm : m ≠ 0)
    (hh : IsFreelyHomotopic (fun t => c.curve (m * t)) (fun t => c'.curve (n * t)) ∨
      IsFreelyHomotopic (fun t => c.curve (m * t)) fun t => c'.curve (n * -t)) :
    ∃ s s' t t', IsBigon c.curve c'.curve s s' t t' := by
  obtain ⟨w, hw⟩ := exists_isSheet_of_isClosedCurve c.isImmersed.1
  obtain ⟨w', hw'⟩ := exists_isSheet_of_isClosedCurve c'.isImmersed.1
  let L : LiftedPair c.curve c'.curve := ⟨c.isImmersed.1, c'.isImmersed.1, w, w', hw, hw'⟩
  have e := holonomy_comp_mul hw c.isImmersed.1 m
  have e' := holonomy_comp_mul hw' c'.isImmersed.1 n
  rcases hh with hh | hh
  · have h1 := holonomy_eq_of_isFreelyHomotopic hh
    rw [e, e', ConjClasses.mk_eq_mk_iff_isConj, isConj_comm] at h1
    obtain ⟨g, hg⟩ := isConj_iff.1 h1
    refine exists_isBigon_of_mem_fixer hc hc' h L (g := g) (n := (m, n)) ?_
      fun h0 => hm (by simpa using congrArg Prod.fst h0)
    change L.period₁ ^ (m : ℤ) * g = g * L.period₂ ^ (n : ℤ)
    rw [zpow_natCast, zpow_natCast]
    exact eq_mul_inv_iff_mul_eq.1 hg.symm
  · have h1 := holonomy_eq_of_isFreelyHomotopic hh
    rw [e, holonomy_reverse_eq (isClosedCurve_comp_mul c'.isImmersed.1 n) e',
      ConjClasses.mk_eq_mk_iff_isConj, isConj_comm] at h1
    obtain ⟨g, hg⟩ := isConj_iff.1 h1
    refine exists_isBigon_of_mem_fixer hc hc' h L (g := g) (n := (m, -n)) ?_
      fun h0 => hm (by simpa using congrArg Prod.fst h0)
    change L.period₁ ^ (m : ℤ) * g = g * L.period₂ ^ (-n : ℤ)
    rw [zpow_natCast, zpow_neg, zpow_natCast]
    exact eq_mul_inv_iff_mul_eq.1 hg.symm

/-- The horizontal curve run twice, with the two strands crossing once. -/
def doubled (t : ℝ) : ℝ × ℝ :=
  (1 + 2 * t, (finger t).2)

theorem hasDerivAt_doubled (t : ℝ) : HasDerivAt doubled (2, cos (2 * π * t) * (π / 4)) t := by
  refine HasDerivAt.prodMk ?_ (hasDerivAt_finger t).snd
  simpa using ((hasDerivAt_id t).const_mul 2).const_add 1

theorem doubled_add_one (t : ℝ) : doubled (t + 1) = doubled t + latticePoint (2, 0) := by
  simp [doubled, finger, latticePoint, mul_add, sin_add_two_pi]
  ring

theorem isImmersed_doubled : IsImmersedCurve doubled := by
  refine ⟨⟨?_, ⟨(2, 0), doubled_add_one⟩, fun t p =>
    ne_latticePoint (x := doubled t) (finger_snd_mem t) p⟩, ?_,
    fun t h => ?_⟩
  · unfold doubled finger
    fun_prop
  · unfold doubled finger
    fun_prop
  · rw [(hasDerivAt_doubled t).deriv] at h
    exact two_ne_zero (congrArg Prod.fst h)

/-- The doubled curve meets itself once in a period. -/
theorem selfIntersections_doubled : selfIntersections doubled ⊆ {(0, 1 / 2)} := by
  rintro ⟨a, b⟩ ⟨(h0 : 0 ≤ a), (hab : a < b), (hb : b < 1), ⟨i, j⟩, h⟩
  simp only [doubled, finger, latticePoint, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h
  obtain ⟨h1, h2⟩ := h
  have i1 : -2 < i := by exact_mod_cast (by linarith : (-2 : ℝ) < i)
  have i2 : i < 0 := by exact_mod_cast (by linarith : (i : ℝ) < 0)
  obtain rfl : i = -1 := by omega
  obtain rfl : b = a + 1 / 2 := by push_cast at h1; linarith
  have s1 := abs_le.1 (abs_sin_le_one (2 * π * a))
  rw [show 2 * π * (a + 1 / 2) = 2 * π * a + π by ring, sin_add_pi] at h2
  have j1 : -1 < j := by exact_mod_cast (by linarith : (-1 : ℝ) < j)
  have j2 : j < 1 := by exact_mod_cast (by linarith : (j : ℝ) < 1)
  obtain rfl : j = 0 := by omega
  have ha : 2 * π * a < π := by nlinarith [pi_pos]
  have hz : 2 * π * a = 0 := (sin_eq_zero_iff_of_lt_of_lt (by nlinarith [pi_pos]) ha).1
    (by push_cast at h2; linarith)
  have : a = 0 := by simpa [pi_ne_zero] using hz
  subst this
  norm_num

/-- The doubled curve is pulled tight, as a curve that runs twice meets itself. -/
theorem isPulledTight_of_curve_eq_doubled {c : DecoratedCurve} (hc : c.curve = doubled) :
    c.IsPulledTight := by
  refine ⟨fun x h => ?_, fun γ' hγ' h => ?_⟩
  · rw [hc] at h
    have h1 := displacement_eq_of_isFreelyHomotopic h doubled_add_one (p' := 0)
      fun t => by simp [latticePoint]
    simp at h1
  · obtain ⟨q, hq⟩ := hγ'.1.2.1
    rw [hc] at h
    obtain rfl := displacement_eq_of_isFreelyHomotopic h doubled_add_one hq
    rw [hc]
    calc (selfIntersections doubled).encard
        ≤ ({(0, 1 / 2)} : Set (ℝ × ℝ)).encard := encard_le_encard selfIntersections_doubled
      _ = 1 := encard_singleton _
      _ ≤ (selfIntersections γ').encard :=
        one_le_encard_iff_nonempty.2 (selfIntersections_nonempty_of_double hγ'.1.1 hq)

/-- The doubled curve is homotopic to the horizontal one run twice. -/
theorem isFreelyHomotopic_doubled : IsFreelyHomotopic (fun t => level ((2 : ℕ) * t)) doubled := by
  refine isFreelyHomotopic_of_segment (p := (2, 0)) (by unfold level; fun_prop)
    isImmersed_doubled.1.1 (fun t => ?_) doubled_add_one fun t u hu q => ne_latticePoint ?_ q
  · simp [level, latticePoint]
    ring
  · have h1 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    exact convex_Ioo (0 : ℝ) 1 h1 (finger_snd_mem t) (sub_nonneg.2 hu.2) hu.1
      (sub_add_cancel _ _)

/-- The horizontal curve and the doubled one cobound no annulus. -/
theorem not_boundsImmersedAnnulus_doubled : ¬ BoundsImmersedAnnulus level doubled := by
  rintro ⟨f, φ, ψ, p, q, e, e', hf, hφ, hψ, he, he', hper, himm, hside⟩
  -- the period of the annulus
  obtain ⟨hq, hφ1, hψ1⟩ := hper 0 0
  have hq' := (hper 0 1).1
  have hdn (n : ℤ) (t : ℝ) : doubled (t + n) = doubled t + latticePoint (2 * n, 0) := by
    simp only [doubled, finger, latticePoint, mul_add]
    rw [show 2 * π * (n : ℝ) = n * (2 * π) by ring, sin_add_int_mul_two_pi]
    ext <;> simp
    ring
  rw [(hside _).2, (hside _).2, hψ1, hdn, add_right_comm, add_right_inj] at hq'
  obtain rfl := latticePoint_injective hq'
  rw [(hside _).1, (hside _).1, hφ1] at hq
  have hee : (e : ℝ) = 2 * e' := by
    have := congrArg Prod.fst hq
    simp only [level, latticePoint, Prod.fst_add] at this
    push_cast at this
    linarith
  -- the plane with the first coordinate halved, possibly reflected
  obtain ⟨ε, δ, k, hε, hδ, hp⟩ : ∃ (ε δ : ℤ) (k : ℤ), (ε = 1 ∨ ε = -1) ∧
      (∀ t : ℝ, sin (2 * π * (t + δ / 2)) = ε * sin (2 * π * t)) ∧ p.1 = 2 * k + δ := by
    rcases Int.even_or_odd' p.1 with ⟨k, hk | hk⟩
    · exact ⟨1, 0, k, Or.inl rfl, fun t => by simp, by rw [hk, add_zero]⟩
    · refine ⟨-1, 1, k, Or.inr rfl, fun t => ?_, hk⟩
      rw [show 2 * π * (t + ((1 : ℤ) : ℝ) / 2) = 2 * π * t + π by push_cast; ring, sin_add_pi]
      simp
  have hε2 : (ε : ℝ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  let A : ℝ × ℝ → ℝ × ℝ := fun z => (z.1 * 2⁻¹, 1 / 2 + ε * (z.2 - 1 / 2))
  have hA (z v : ℝ × ℝ) : fderiv ℝ (fun z => A (f z)) z v =
      ((fderiv ℝ f z v).1 * 2⁻¹, ε * (fderiv ℝ f z v).2) := by
    have hD := (hf.differentiable (by simp) z).hasFDerivAt
    have h1 := (hD.fst.mul_const (2⁻¹ : ℝ)).prodMk
      (((hD.snd.sub_const (1 / 2)).const_mul (ε : ℝ)).const_add (1 / 2))
    rw [show fderiv ℝ (fun z => A (f z)) z = _ from h1.fderiv]
    simp [mul_comm]
  refine ModelPairs.false_of_annulus (f := fun z => A (f z)) (φ := fun x => φ x / 2 - 1 / 4)
    (ψ := fun x => ψ x + δ / 2) (p := (k, ε * p.2)) (q := (e', 0)) (e := e') (e' := e') ?_ ?_ he'
    (fun x u => ⟨?_, ?_, ?_⟩) (fun x u hu => ⟨?_, fun k hk => ?_⟩) fun x => ⟨?_, ?_⟩
  · exact (hf.fst.mul contDiff_const).prodMk
      (contDiff_const.add (contDiff_const.mul (hf.snd.sub contDiff_const)))
  · exact hψ.add contDiff_const
  · simp only [A, (hper x u).1, latticePoint]
    ext <;> simp
    ring
  · rw [(hper x u).2.1, hee]
    ring
  · rw [(hper x u).2.2]
    ring
  · have h1 := (himm x u hu).1
    rw [hA, hA]
    refine fun h0 => h1 ?_
    simp only [cross] at h0 ⊢
    linear_combination (2 * ε : ℝ) * h0 - ((fderiv ℝ f (x, u) (1, 0)).1 *
      (fderiv ℝ f (x, u) (0, 1)).2 - (fderiv ℝ f (x, u) (1, 0)).2 *
        (fderiv ℝ f (x, u) (0, 1)).1) * hε2
  · refine (himm x u hu).2 (2 * k.1, if ε = 1 then k.2 else 1 - k.2) ?_
    simp only [A, latticePoint, Prod.mk.injEq] at hk
    rcases hε with rfl | rfl
    · ext <;> simp [latticePoint]
      · linarith [hk.1]
      · have := hk.2
        push_cast at this
        linarith
    · ext <;> simp [latticePoint]
      · linarith [hk.1]
      · have := hk.2
        push_cast at this
        linarith
  · simp only [A, (hside x).1, level]
    ext <;> simp
    ring
  · simp only [A, (hside x).2, doubled, finger, latticePoint, hδ]
    ext <;> simp [hp]
    · ring
    · ring

/-- The horizontal curve is not periodic. -/
theorem not_isPeriodic_of_curve_eq_level {c : DecoratedCurve} (hc : c.curve = level) :
    ¬ c.IsPeriodic := by
  rintro ⟨δ, n, hn, hδ, h⟩
  obtain ⟨p, hp⟩ := hδ.1.2.1
  have h1 := displacement_eq_of_isFreelyHomotopic (p := (1, 0)) (p' := (n : ℤ) • p)
    (CurveUniqueness.isFreelyHomotopic_of_isRegularlyHomotopic h) (fun t => by
      simp [hc, level, latticePoint]
      ring) fun t => by
        simp only [mul_add, mul_one, latticePoint_zsmul]
        exact_mod_cast apply_add_intCast hp (n * t) n
  have h2 := Int.eq_one_or_neg_one_of_mul_eq_one (congrArg Prod.fst h1).symm
  omega

/-- **A curve and its double.**  The horizontal curve and the same curve run twice, with one
crossing, are not homotopic, also after one is reversed, are pulled tight and form an admissible
pair; every admissible pair of pulled tight positions of them has a bigon.  The second curve is
periodic. -/
theorem exists_isPeriodic_forall_isBigon :
    ∃ c c' : DecoratedCurve, ¬ c.IsPeriodic ∧ c'.IsPeriodic ∧ c.IsImage id c ∧ c'.IsImage id c' ∧
      ¬ IsFreelyHomotopic c.curve c'.curve ∧
      ¬ IsFreelyHomotopic c.curve (fun t => c'.curve (-t)) ∧
      IsAdmissiblePair (fun _ : Fin 1 => c) (fun _ : Fin 1 => c') ∧
      ∀ d d' : DecoratedCurve, c.IsImage id d → c'.IsImage id d' →
        IsAdmissiblePair (fun _ : Fin 1 => d) (fun _ : Fin 1 => d') →
          ∃ s s' t t', IsBigon d.curve d'.curve s s' t t' := by
  let c : DecoratedCurve := ⟨level, 1, 1, one_pos, isImmersed_level⟩
  let c' : DecoratedCurve := ⟨doubled, 1, 1, one_pos, isImmersed_doubled⟩
  have hc : c.IsPulledTight := isPulledTight_of_curve_eq_level rfl
  have hc' : c'.IsPulledTight := isPulledTight_of_curve_eq_doubled rfl
  have himage {d : DecoratedCurve} (hd : d.IsPulledTight) : d.IsImage id d :=
    ⟨hd, isTorusLift_id, LinearEquiv.refl _ _,
      Or.inl ⟨isFreelyHomotopic_refl d.isImmersed.1, fun v => rfl⟩⟩
  have hlevel (t : ℝ) : level (t + 1) = level t + latticePoint (1, 0) := by
    simp [level, latticePoint]
    ring
  refine ⟨c, c', not_isPeriodic_of_curve_eq_level rfl, isPeriodic_of_isPulledTight hc'
    ⟨level, 2, le_rfl, isImmersed_level, isFreelyHomotopic_symm isFreelyHomotopic_doubled⟩,
    himage hc, himage hc', fun h => ?_, fun h => ?_, fun _ _ => ⟨fun s t p h => ?_,
      not_boundsImmersedAnnulus_doubled⟩, fun d d' hd hd' h => ?_⟩
  · have := displacement_eq_of_isFreelyHomotopic h hlevel doubled_add_one
    simp at this
  · have := displacement_eq_of_isFreelyHomotopic h hlevel (p' := (-2, 0)) fun t => by
      change doubled _ = doubled _ + _
      have := doubled_add_one (-(t + 1))
      rw [show -(t + 1) + 1 = -t by ring] at this
      rw [this, add_assoc, ← latticePoint_add]
      simp [latticePoint]
    simp at this
  · change cross (deriv level s) (deriv doubled t) ≠ 0
    rw [(hasDerivAt_level s).deriv, (hasDerivAt_doubled t).deriv]
    have h2 : 1 / 2 = 1 / 2 + sin (2 * π * t) / 8 + p.2 := congrArg Prod.snd h
    have h3 := abs_le.1 (abs_sin_le_one (2 * π * t))
    have h4 : p.2 = 0 := by
      have a1 : -1 < p.2 := by exact_mod_cast (by linarith : (-1 : ℝ) < p.2)
      have a2 : p.2 < 1 := by exact_mod_cast (by linarith : (p.2 : ℝ) < 1)
      omega
    have h5 : sin (2 * π * t) = 0 := by
      rw [h4, Int.cast_zero] at h2
      linarith
    have h6 := sin_sq_add_cos_sq (2 * π * t)
    simp only [cross, one_mul, zero_mul, sub_zero]
    refine mul_ne_zero (fun h7 => ?_) (by positivity)
    norm_num [h5, h7] at h6
  · obtain ⟨ht, -, _, hh⟩ := hd
    obtain ⟨ht', -, _, hh'⟩ := hd'
    have key {γ γ' : ℝ → ℝ × ℝ} (h1 : IsFreelyHomotopic level γ)
        (h2 : IsFreelyHomotopic doubled γ') : IsFreelyHomotopic (fun t => γ ((2 : ℕ) * t)) γ' :=
      isFreelyHomotopic_trans (isFreelyHomotopic_trans
        (isFreelyHomotopic_comp_mul (isFreelyHomotopic_symm h1) 2) isFreelyHomotopic_doubled) h2
    refine exists_isBigon_of_isFreelyHomotopic ht ht' h (m := 2) (n := 1) two_ne_zero ?_
    rcases hh with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rcases hh' with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
      have h3 := key h1 h2
    · exact Or.inl (by simpa using h3)
    · exact Or.inr (by simpa using h3)
    · exact Or.inr (by simpa using isFreelyHomotopic_reverse h3)
    · exact Or.inl (by simpa using isFreelyHomotopic_reverse h3)

end BorderedFloer.CurvePosition
