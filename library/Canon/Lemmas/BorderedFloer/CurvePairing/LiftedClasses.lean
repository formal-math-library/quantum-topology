/-
The classes of two words are the classes of two lifted curves freely homotopic to their curves.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LiftedPair.Blocks
import Canon.Lemmas.BorderedFloer.CurvePairing.Contragredient
import Canon.Lemmas.BorderedFloer.CurvePairing.Turning

/-!
# Classes of lifted curves

The periods of two lifted curves are conjugate to the products of the letters of any words with
freely homotopic curves.  A pair of conjugating elements carries the classes of translations of
the words to those of the curves, common periods to fixing shifts, and the values fixed by all
common periods, for the contragredient of the first local system, to the kernel of one plus the transport along a generating shift.

## Main definitions

* `BorderedFloer.CurvePairing.classEquiv`: the bijection of classes.

## Main statements

* `BorderedFloer.CurvePairing.hasCommonPeriod_iff_fixer_ne_bot`: common periods.
* `BorderedFloer.CurvePairing.finrank_periodicFixed_eq_ker`: fixed values.
-/

noncomputable section

namespace BorderedFloer.CurvePairing

open PuncturedTorus CurveFloer

variable {k k' : ℕ} {w : Fin (k + 1) → ZMod 4} {w' : Fin (k' + 1) → ZMod 4}

/-- The period of a lifted curve is conjugate to the letters of a word with a homotopic curve. -/
theorem exists_period₁_eq_conj {γ γ' : ℝ → ℝ × ℝ} (L : LiftedPair γ γ')
    (h : IsFreelyHomotopic γ (wordCurve w)) :
    ∃ u, L.period₁ = u * periodWord w * u⁻¹ := by
  have e := holonomy_eq_of_isFreelyHomotopic h
  rw [holonomy_eq L.isSheet₁ L.closed₁, holonomy_wordCurve,
    ConjClasses.mk_eq_mk_iff_isConj] at e
  obtain ⟨u, hu⟩ := isConj_iff.1 e.symm
  exact ⟨u, hu.symm⟩

/-- The period of the second lifted curve is conjugate to the letters of its word. -/
theorem exists_period₂_eq_conj {γ γ' : ℝ → ℝ × ℝ} (L : LiftedPair γ γ')
    (h : IsFreelyHomotopic γ' (wordCurve w')) :
    ∃ v, L.period₂ = v * periodWord w' * v⁻¹ :=
  exists_period₁_eq_conj (L := ⟨L.closed₂, L.closed₁, _, _, L.isSheet₂, L.isSheet₁⟩) h

section classes

variable {γ γ' : ℝ → ℝ × ℝ} (L : LiftedPair γ γ') {u v : FreeGroup (Fin 2)}
  (hu : L.period₁ = u * periodWord w * u⁻¹) (hv : L.period₂ = v * periodWord w' * v⁻¹)

/-- Double cosets of conjugate pairs of cyclic groups correspond. -/
def classEquiv : PeriodQuotient w w' ≃
    DoubleCoset.Quotient (Subgroup.zpowers L.period₁ : Set (FreeGroup (Fin 2)))
      (Subgroup.zpowers L.period₂ : Set (FreeGroup (Fin 2))) :=
  Quotient.congr ((Equiv.mulLeft u).trans (Equiv.mulRight v⁻¹)) fun g g' => by
    simp only [DoubleCoset.rel_iff, Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight,
      Subgroup.mem_zpowers_iff, hu, hv]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, _, ⟨c, rfl⟩, rfl⟩
      exact ⟨_, ⟨a, rfl⟩, _, ⟨c, rfl⟩, by simp only [conj_zpow]; group⟩
    · rintro ⟨_, ⟨a, rfl⟩, _, ⟨c, rfl⟩, e⟩
      refine ⟨_, ⟨a, rfl⟩, _, ⟨c, rfl⟩, ?_⟩
      simp only [conj_zpow] at e
      refine mul_left_cancel (a := u) (mul_right_cancel (b := v⁻¹) (e.trans ?_))
      group

/-- The class of a translation goes to the class of the conjugated one. -/
theorem classEquiv_periodClass (g : FreeGroup (Fin 2)) :
    classEquiv L hu hv (periodClass w w' g) = DoubleCoset.mk _ _ (u * g * v⁻¹) :=
  rfl

include hu hv in
/-- The shifts that fix a label are the common periods. -/
theorem mem_fixer_iff_commonPeriod (g : FreeGroup (Fin 2)) (n : ℤ × ℤ) :
    n ∈ L.fixer (u * g * v⁻¹) ↔ periodWord w ^ n.1 * g = g * periodWord w' ^ n.2 := by
  show L.period₁ ^ n.1 * (u * g * v⁻¹) = u * g * v⁻¹ * L.period₂ ^ n.2 ↔ _
  rw [hu, hv, conj_zpow, conj_zpow]
  constructor <;> intro h
  · refine mul_left_cancel (a := u) (mul_right_cancel (b := v⁻¹) ?_)
    refine (Eq.trans ?_ (h.trans ?_)) <;> group
  · have := congrArg (fun x => u * x * v⁻¹) h
    refine (Eq.trans ?_ (this.trans ?_)) <;> group

include hu hv in
/-- A translation has a common period exactly when some shift fixes its label. -/
theorem hasCommonPeriod_iff_fixer_ne_bot (hw' : IsReducedWord w') (g : FreeGroup (Fin 2)) :
    HasCommonPeriod w w' g ↔ L.fixer (u * g * v⁻¹) ≠ ⊥ := by
  rw [ne_eq, AddSubgroup.eq_bot_iff_forall]
  push Not
  constructor
  · rintro ⟨a, c, ha, h⟩
    exact ⟨(a, c), (mem_fixer_iff_commonPeriod L hu hv g (a, c)).2 h,
      fun e => ha (congrArg Prod.fst e)⟩
  · rintro ⟨⟨a, c⟩, hn, hne⟩
    have h := (mem_fixer_iff_commonPeriod L hu hv g (a, c)).1 hn
    refine ⟨a, c, fun e => hne ?_, h⟩
    obtain rfl : a = 0 := e
    obtain rfl : c = 0 := eq_zero_of_commonPeriod hw' h
    rfl

end classes

/-- The entries of a value, the second index first. -/
def valueEntries (r r' : ℕ) : ArcSystem.Value r r' ≃ₗ[ZMod 2] (Fin r' × Fin r → ZMod 2) where
  toFun x p := x p.2 p.1
  invFun f := Matrix.of fun i j => f (j, i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An entry of a value. -/
theorem valueEntries_apply {r r' : ℕ} (x : ArcSystem.Value r r') (j : Fin r') (i : Fin r) :
    valueEntries r r' x (j, i) = x i j :=
  rfl

/-- The transport of periods for the contragredient of the first local system is the transport of
the entries along the shift. -/
theorem valueEntries_periodTransport (c c' : DecoratedCurve) (a : ℤ × ℤ)
    (x : ArcSystem.Value c.rank c'.rank) :
    valueEntries _ _ (periodTransport (contragredient c).monodromy c'.monodromy a.1 a.2 x) =
      Matrix.vecMul (valueEntries _ _ x) (transport c c' a) := by
  funext p
  obtain ⟨j', i'⟩ := p
  simp only [valueEntries_apply, periodTransport, transport, zpow_transposeUnit_inv,
    neg_neg, Matrix.transpose_transpose, Matrix.vecMul, dotProduct,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The values fixed by all common periods, for the contragredient of the first local system, form
the kernel of one plus the transport along a generating shift. -/
theorem finrank_periodicFixed_eq_ker {c c' : DecoratedCurve} (L : LiftedPair c.curve c'.curve)
    {u v : FreeGroup (Fin 2)} (hu : L.period₁ = u * periodWord w * u⁻¹)
    (hv : L.period₂ = v * periodWord w' * v⁻¹) {g : FreeGroup (Fin 2)} {a : ℤ × ℤ}
    (ha : L.fixer (u * g * v⁻¹) = AddSubgroup.zmultiples a) :
    Module.finrank (ZMod 2) (periodicFixed w w' (contragredient c).monodromy c'.monodromy g) =
      Module.finrank (ZMod 2) (LinearMap.ker (1 + transport c c' a).vecMulLinear) := by
  refine (LinearEquiv.finrank_eq
    ((valueEntries c.rank c'.rank).submoduleMap
      (periodicFixed w w' (contragredient c).monodromy c'.monodromy g))).trans
      (congrArg (fun S : Submodule (ZMod 2) (Fin c'.rank × Fin c.rank → ZMod 2) =>
        Module.finrank (ZMod 2) S) ?_)
  ext f
  obtain ⟨x, rfl⟩ := (valueEntries c.rank c'.rank).surjective f
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_ker,
    Matrix.vecMulLinear_apply, Matrix.vecMul_add, Matrix.vecMul_one,
    ← valueEntries_periodTransport, ← map_add, LinearEquiv.map_eq_zero_iff]
  have hneg : ∀ z : ArcSystem.Value c.rank c'.rank, -z = z := fun z =>
    Matrix.ext fun i j => ZMod.neg_eq_self_mod_two (z i j)
  constructor
  · intro h
    rw [h a.1 a.2 ((mem_fixer_iff_commonPeriod L hu hv g a).1
      (ha ▸ AddSubgroup.mem_zmultiples a))]
    nth_rw 2 [← hneg x]
    exact add_neg_cancel x
  · intro h p q hpq
    have h₁ : periodTransport (contragredient c).monodromy c'.monodromy a.1 a.2 x = x := by
      rw [eq_neg_of_add_eq_zero_right h, hneg]
    have h₂ : periodTransport (contragredient c).monodromy c'.monodromy (-a.1) (-a.2) x = x := by
      conv_lhs => rw [← h₁]
      rw [periodTransport_add, neg_add_cancel, neg_add_cancel, periodTransport_zero]
    have hmem : ((p, q) : ℤ × ℤ) ∈ AddSubgroup.zmultiples a :=
      ha ▸ (mem_fixer_iff_commonPeriod L hu hv g (p, q)).2 hpq
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 hmem
    obtain ⟨rfl, rfl⟩ : m * a.1 = p ∧ m * a.2 = q := by
      simpa [Prod.ext_iff] using hm
    clear hm hmem hpq
    induction m with
    | zero => simp [periodTransport_zero]
    | succ m ih =>
      rw [add_mul, one_mul, add_mul, one_mul, ← periodTransport_add, h₁, ih]
    | pred m ih =>
      rw [sub_mul, one_mul, sub_mul, one_mul, sub_eq_add_neg, sub_eq_add_neg,
        ← periodTransport_add, h₂, ih]

end BorderedFloer.CurvePairing
