import Canon.Lemmas.ComplementaryLemmas.FormalDeformation.Endomorphism
import Canon.RingTheory.FormalGroup.Height
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Endomorphisms of high order are divisible by `p ^ s`

Let `F` be a commutative formal group law of height `n` over a ring of characteristic `p`. An
endomorphism of `F` whose coefficients below `X ^ (p ^ (n s))` vanish is `p ^ s` times an
endomorphism.
-/

noncomputable section

open MvPowerSeries

namespace ComplementaryLemmas.FormalGroup

variable {R : Type*} [CommRing R] (F : FormalGroup R) {σ τ : Type*}

/-- The `n`-series of `F` is `n` times the coordinate. -/
theorem nSeries_eq (n : ℕ) : F.nSeries n = (n • pointOfHom (FormalGroup.Hom.id F)).val := by
  induction n with
  | zero => rw [zero_nsmul]; rfl
  | succ n ih =>
    rw [succ_nsmul]
    change MvPowerSeries.subst ![F.nSeries n, PowerSeries.X] F.toPowerSeries = F.toPowerSeries.subst
      ![(n • pointOfHom (FormalGroup.Hom.id F)).val, PowerSeries.X]
    rw [ih]

/-- The value at `a` of `n` times the coordinate is `n` times `a`. -/
theorem evalPoint_nsmul_id (n : ℕ) (x : F.Point τ) :
    evalPoint F x.2 (n • pointOfHom (FormalGroup.Hom.id F)) = n • x := by
  rw [map_nsmul]
  congr 1
  exact Subtype.ext (PowerSeries.subst_X x.2)

/-- Multiplication by `n` is an endomorphism of a commutative law. -/
theorem exists_nsmulHom [F.IsComm] (n : ℕ) :
    ∃ γ : F.Hom F, pointOfHom γ = n • pointOfHom (FormalGroup.Hom.id F) :=
  ⟨homOfPoint (n • pointOfHom (FormalGroup.Hom.id F))
    (coeff_nsmul_of_constantCoeff F (constantCoeff_pointOfHom _) n).1 (by
      rw [map_nsmul, map_nsmul, map_nsmul, evalPoint_pointOfHom, nsmul_add]), rfl⟩

variable {F} {p : ℕ} [hp : Fact p.Prime] [CharP R p] {n : ℕ}

/-- For a law of height `n`, the `p`-series is `X ^ (p ^ n)` up to a unit. -/
theorem exists_nSeries_eq_mul (h : F.HasHeight p n) :
    ∃ u : (PowerSeries R)ˣ, F.nSeries p = PowerSeries.X ^ p ^ n * (u : PowerSeries R) := by
  obtain ⟨g, hg⟩ := PowerSeries.X_pow_dvd_iff.2 h.1
  have hu : IsUnit g := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have h2 := h.2
    rwa [hg, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self] at h2
  exact ⟨hu.unit, hg⟩

/-- For a law of height `n`, the `p ^ s`-series is `X ^ (p ^ (n s))` up to a unit. -/
theorem exists_pow_nsmul_eq_mul (h : F.HasHeight p n) (s : ℕ) : ∃ u : (PowerSeries R)ˣ,
    (p ^ s • pointOfHom (FormalGroup.Hom.id F)).val =
      PowerSeries.X ^ p ^ (n * s) * (u : PowerSeries R) := by
  induction s with
  | zero =>
    refine ⟨1, ?_⟩
    rw [pow_zero, one_nsmul, mul_zero, pow_zero, pow_one, Units.val_one, mul_one]
    rfl
  | succ s ih =>
    obtain ⟨w, hw⟩ := exists_nSeries_eq_mul h
    obtain ⟨u, hu⟩ := ih
    set x := p ^ s • pointOfHom (FormalGroup.Hom.id F) with hx
    have ha : PowerSeries.HasSubst x.val := x.2
    obtain ⟨w', hw'⟩ : IsUnit (PowerSeries.subst x.val (w : PowerSeries R)) := by
      rw [← PowerSeries.coe_substAlgHom ha]
      exact w.isUnit.map _
    have e : p ^ (s + 1) • pointOfHom (FormalGroup.Hom.id F) = p • x := by
      rw [hx, pow_succ', mul_nsmul']
    have e' : (p • x).val = PowerSeries.subst x.val (F.nSeries p) := by
      rw [nSeries_eq, ← val_evalPoint ha, evalPoint_nsmul_id]
    refine ⟨u ^ p ^ n * w', ?_⟩
    rw [e, e', hw, PowerSeries.subst_mul ha, PowerSeries.subst_pow ha, PowerSeries.subst_X ha,
      ← hw', hu, mul_pow, ← pow_mul, Units.val_mul, Units.val_pow_eq_pow_val, mul_add, mul_one,
      pow_add, mul_assoc]

omit hp [CharP R p] in
/-- Substituting `u(Xᵢ ^ q)` for every variable `Xᵢ` is injective if `u` has no constant term and an
invertible linear coefficient. -/
theorem subst_expand_injective {q : ℕ} (hq : q ≠ 0) {u : PowerSeries R} (h0 : u.constantCoeff = 0)
    (hu : IsUnit (PowerSeries.coeff 1 u)) [Finite σ] : Function.Injective
      fun f : MvPowerSeries σ R ↦ f.subst fun i ↦
        (PowerSeries.expand q hq u).subst (X i : MvPowerSeries σ R) := by
  set v := u.substInvOfIsUnit hu
  have hv0 : v.constantCoeff = 0 := PowerSeries.constantCoeff_substInvOfIsUnit u hu
  have hX (w : PowerSeries R) (hw : w.constantCoeff = 0) :
      HasSubst fun i ↦ w.subst (X i : MvPowerSeries σ R) :=
    hasSubst_of_constantCoeff_zero fun i ↦
      PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X i) w hw
  have hP (f : MvPowerSeries σ R) : (f.subst fun i ↦ (PowerSeries.expand q hq u).subst
      (X i : MvPowerSeries σ R)) =
        MvPowerSeries.expand q hq (f.subst fun i ↦ u.subst (X i : MvPowerSeries σ R)) := by
    rw [MvPowerSeries.expand_subst q hq (hX u h0)]
    congr 1
    funext i
    have hi : PowerSeries.HasSubst (X i : MvPowerSeries σ R) := PowerSeries.HasSubst.X i
    rw [PowerSeries.expand_subst q hq hi, expand_X, PowerSeries.expand_apply,
      PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X_pow hq) hi,
      PowerSeries.subst_pow hi, PowerSeries.subst_X hi]
  have hinv (f : MvPowerSeries σ R) : (f.subst fun i ↦ u.subst (X i : MvPowerSeries σ R)).subst
      (fun i ↦ v.subst (X i : MvPowerSeries σ R)) = f := by
    rw [subst_comp_subst_apply (hX u h0) (hX v hv0)]
    refine Eq.trans ?_ (congrFun subst_self f)
    congr 1
    funext i
    rw [PowerSeries.subst, subst_comp_subst_apply (PowerSeries.HasSubst.X i).const (hX v hv0),
      subst_X (hX v hv0)]
    change PowerSeries.subst (v.subst (X i : MvPowerSeries σ R)) u = X i
    rw [← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' hv0)
      (PowerSeries.HasSubst.X i), PowerSeries.subst_substInvOfIsUnit_right u h0 hu,
      PowerSeries.subst_X (PowerSeries.HasSubst.X i)]
  intro f g h
  have h' := expand_injective q hq ((hP f).symm.trans (h.trans (hP g)))
  rw [← hinv f, h', hinv]

/-- An endomorphism of a commutative law `F` of height `n` whose coefficients below
`X ^ (p ^ (n s))` vanish is `p ^ s` times an endomorphism. -/
theorem exists_eq_pow_nsmul [F.IsComm] (h : F.HasHeight p n) (s : ℕ) (α : F.Hom F)
    (hα : ∀ j < p ^ (n * s), PowerSeries.coeff j α.toPowerSeries = 0) :
    ∃ β : F.Hom F, pointOfHom α = p ^ s • pointOfHom β := by
  obtain ⟨γ, hγ⟩ := exists_nsmulHom F (p ^ s)
  obtain ⟨w, hw⟩ := exists_pow_nsmul_eq_mul h s
  rw [← hγ] at hw
  change γ.toPowerSeries = _ at hw
  have hq : p ^ (n * s) ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  obtain ⟨⟨u, hu0, _⟩, hu⟩ := exists_expand p (n * s) γ fun j hj ↦ by
    rw [hw, PowerSeries.coeff_X_pow_mul', if_neg hj.not_ge]
  obtain ⟨⟨g, hg0, _⟩, hg⟩ := exists_expand p (n * s) α hα
  change _ = PowerSeries.expand _ hq u at hu
  change _ = PowerSeries.expand _ hq g at hg
  have hu1 : IsUnit (PowerSeries.coeff 1 u) := by
    rw [← PowerSeries.coeff_expand_mul _ hq u, ← hu, hw, mul_one, PowerSeries.coeff_X_pow_mul',
      if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact PowerSeries.isUnit_constantCoeff _ w.isUnit
  have hγ0 := PowerSeries.HasSubst.of_constantCoeff_zero' γ.constantCoeff_eq_zero
  set v := u.substInvOfIsUnit hu1
  have hv0 : v.constantCoeff = 0 := PowerSeries.constantCoeff_substInvOfIsUnit u hu1
  have hv := PowerSeries.HasSubst.of_constantCoeff_zero' hv0
  have hX := PowerSeries.HasSubst.X_pow (R := R) hq
  have hP : PowerSeries.subst γ.toPowerSeries (PowerSeries.subst v g) = α.toPowerSeries := by
    rw [PowerSeries.subst_comp_subst_apply hv hγ0, hu, PowerSeries.expand_apply,
      ← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' hu0) hX,
      PowerSeries.subst_substInvOfIsUnit_left u hu0 hu1, PowerSeries.subst_X hX,
      ← PowerSeries.expand_apply (p ^ (n * s)) hq, hg]
  have hh0 : PowerSeries.constantCoeff (PowerSeries.subst v g) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero hv0 _ hg0
  let x : F.Point Unit := ⟨PowerSeries.subst v g, PowerSeries.HasSubst.of_constantCoeff_zero' hh0⟩
  have hb0 (i : Fin 2) :
      constantCoeff (γ.toPowerSeries.subst (X i : MvPowerSeries (Fin 2) R)) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X i) _ γ.constantCoeff_eq_zero
  have hb := hasSubst_of_constantCoeff_zero hb0
  have hx {a : MvPowerSeries (Fin 2) R} (ha : PowerSeries.HasSubst a) {c : MvPowerSeries (Fin 2) R}
      (hc : PowerSeries.HasSubst c) (hac : a.subst (fun i ↦ γ.toPowerSeries.subst
        (X i : MvPowerSeries (Fin 2) R)) = γ.toPowerSeries.subst c) :
      substPoint F hb (evalPoint F ha x) = evalPoint F hc (pointOfHom α) := Subtype.ext <| by
    change MvPowerSeries.subst _ (MvPowerSeries.subst (fun _ ↦ a) (PowerSeries.subst v g)) =
      PowerSeries.subst c α.toPowerSeries
    rw [subst_comp_subst_apply ha.const hb, hac, ← hP, PowerSeries.subst_comp_subst_apply hγ0 hc]
    rfl
  have key : evalPoint F (hasSubst_law F) x = evalPoint F (PowerSeries.HasSubst.X (0 : Fin 2)) x +
      evalPoint F (PowerSeries.HasSubst.X 1) x := by
    refine Subtype.ext (subst_expand_injective hq hu0 hu1 ?_)
    rw [← hu]
    refine congrArg Subtype.val (a₁ := substPoint F hb _) (a₂ := substPoint F hb _) ?_
    rw [map_add, hx (hasSubst_law F) (hasSubst_law F) γ.map_add.symm,
      hx (PowerSeries.HasSubst.X 0) (PowerSeries.HasSubst.X 0) (subst_X hb 0),
      hx (PowerSeries.HasSubst.X 1) (PowerSeries.HasSubst.X 1) (subst_X hb 1)]
    exact evalPoint_pointOfHom α
  refine ⟨homOfPoint x hh0 key, ?_⟩
  have e : homPoint (homOfPoint x hh0 key) Unit (pointOfHom γ) = pointOfHom α := Subtype.ext hP
  rw [← e, hγ, map_nsmul]
  congr 1
  exact Subtype.ext (PowerSeries.X_subst _)

end ComplementaryLemmas.FormalGroup
