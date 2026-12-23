/-
The extended Bloch group over the Bloch group.
-/
import Canon.Lemmas.ExtendedBloch.Chi
import Canon.Lemmas.ExtendedBloch.ForgetLogarithms
import Canon.Lemmas.ExtendedBloch.RegulatorHom
import Canon.Lemmas.FurtherTheory.FlattenedBloch.ExteriorSquare
import Canon.Lemmas.FiniteTypeFoundations.BlochWignerHom

/-!
# The extended Bloch group over the Bloch group

The pairs of logarithms `(e, f)` with `exp e + exp f = 1` are the points over the cross-ratios
`exp e`. Adding `2πi` to the second logarithm changes the class of a pair by `χ e`, and

`0 → ℂ / 4πiℤ → P̂(ℂ) → P(ℂ) → 0`

is exact. On the kernels of the two maps `ν` it gives `0 → ℚ / 2ℤ → B̂(ℂ) → B(ℂ) → 0`, as `ν (χ e)`
is `e ∧ 2πi`, and the two maps `ν` have the same cokernel.

## Main results

* `Checks.ExtendedBlochDiagram.ker_chi`, `ker_forget`, `forget_surjective`: the exact sequence of
  the pre-Bloch groups.
* `Checks.ExtendedBlochDiagram.mem_blochGroup_and_forget_eq_zero_iff`, `map_blochGroup`: that of the
  Bloch groups.
* `Checks.ExtendedBlochDiagram.mem_range_nu_iff`: the cokernels.
-/

noncomputable section

open Complex DecoratedSimplex ExtendedBloch FurtherTheory.FlattenedBlochGroup

open scoped Real

namespace Checks.ExtendedBlochDiagram

/-- The homomorphism `χ` into the extended pre-Bloch group. -/
def chi : ℂ →+ PreBlochGroup :=
  exists_chi.choose

/-- The value `χ e` is the change of the class of a pair `(e, f)` when `2πi` is added to `f`. -/
theorem chi_fst {w w' : Cover} (h : w'.1 = (w.1.1, w.1.2 + 2 * π * I)) :
    chi w.1.1 = PreBlochGroup.symbol w' - PreBlochGroup.symbol w := by
  have e := exists_chi.choose_spec.2 w w' 0 1 (by simp [h]) (by simp [h])
  rw [PreBlochGroup.symbol, PreBlochGroup.symbol, e]
  simp [chi]

/-- Any change of the two logarithms by multiples of `2πi` changes the class by a value of `χ`. -/
theorem symbol_sub_symbol {w w' : Cover} (h : w'.proj = w.proj) :
    PreBlochGroup.symbol w' - PreBlochGroup.symbol w ∈ chi.range := by
  obtain ⟨p, hp⟩ := exp_eq_exp_iff_exists_int.1 h
  obtain ⟨q, hq⟩ := exp_eq_exp_iff_exists_int.1 (show exp w'.1.2 = exp w.1.2 by
    rw [Cover.proj, Cover.proj] at h
    linear_combination w'.2 - w.2 - h)
  exact ⟨_, (exists_chi.choose_spec.2 w w' p q (by rw [hp]; ring) (by rw [hq]; ring)).symm⟩

/-- Every complex number is a sum of two first logarithms of pairs. -/
theorem exists_add_eq (e : ℂ) : ∃ v w : Cover, v.1.1 + w.1.1 = e := by
  obtain ⟨a, ha, hea⟩ := exists_exp_ne e
  exact ⟨⟨(a, log (1 - exp a)), exp_add_exp_log_one_sub ha⟩,
    ⟨(e - a, log (1 - exp (e - a))), exp_add_exp_log_one_sub hea⟩, add_sub_cancel _ _⟩

/-- A homomorphism from `ℂ` is determined by its values at the first logarithms of pairs. -/
theorem hom_ext {G : Type*} [AddCommGroup G] {f g : ℂ →+ G} (h : ∀ w : Cover, f w.1.1 = g w.1.1) :
    f = g :=
  AddMonoidHom.ext fun e => by
    obtain ⟨v, w, rfl⟩ := exists_add_eq e
    rw [map_add, map_add, h, h]

/-- The pair with `2πi` added to its second logarithm. -/
def turn (w : Cover) : Cover :=
  ⟨(w.1.1, w.1.2 + 2 * π * I), by rw [exp_add, exp_two_pi_mul_I, mul_one]; exact w.2⟩

/-- The regulator of `χ e` is `-πi e` modulo `4π²`. -/
theorem regulatorHom_chi (e : ℂ) :
    regulatorHom (chi e) = ((-(π * I) * e : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)) := by
  refine DFunLike.congr_fun (hom_ext (f := regulatorHom.comp chi)
    (g := (QuotientAddGroup.mk' _).comp (AddMonoidHom.mulLeft (-(π * I)))) fun w => ?_) e
  have hp : (turn w).proj = w.proj := rfl
  have hs : ∀ v : Cover, regulatorHom (PreBlochGroup.symbol v) = regulator v := fun v => by
    rw [PreBlochGroup.symbol, regulatorHom_mk]
    exact (Finsupp.sum_single_index (h := fun v (k : ℤ) => k • regulator v)
      (zero_zsmul _)).trans (one_zsmul _)
  rw [AddMonoidHom.comp_apply, chi_fst (w := w) (w' := turn w) rfl, map_sub, hs, hs, regulator,
    regulator, hp, ← QuotientAddGroup.mk_sub]
  refine congrArg _ ?_
  simp only [turn, AddMonoidHom.coe_mulLeft]
  ring

/-- The kernel of `χ` consists of the multiples of `4πi`. -/
theorem ker_chi : chi.ker = AddSubgroup.zmultiples (4 * π * I) := by
  refine le_antisymm (fun e he => ?_)
    (AddSubgroup.zmultiples_le.2 exists_chi.choose_spec.1)
  have h := regulatorHom_chi e
  rw [(AddMonoidHom.mem_ker).1 he, map_zero, eq_comm, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_zmultiples_iff] at h
  obtain ⟨k, hk⟩ := h
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨k, ?_⟩
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  refine mul_left_cancel₀ (mul_ne_zero hπ I_ne_zero) ?_
  rw [zsmul_eq_mul] at hk ⊢
  linear_combination -hk + 4 * k * π ^ 2 * I_sq

/-- The map of the extended pre-Bloch group to the pre-Bloch group that takes a pair of logarithms
to its cross-ratio. -/
def forget : PreBlochGroup →+ PreBloch.Group :=
  exists_forgetHom.choose

/-- The cross-ratio of a pair is a shape. -/
theorem proj_ne (w : Cover) : w.proj ≠ 0 ∧ w.proj ≠ 1 :=
  ⟨exp_ne_zero _, fun h => exp_ne_zero w.1.2 (by
    rw [Cover.proj] at h
    linear_combination w.2 - h)⟩

/-- The value of the map at the class of a pair. -/
theorem forget_symbol (w : Cover) :
    forget (PreBlochGroup.symbol w) = PreBloch.Group.symbol ⟨w.proj, proj_ne w⟩ :=
  exists_forgetHom.choose_spec.1 w (proj_ne w)

/-- The pair of principal logarithms over a shape. -/
def principal (z : PreBloch.Shape) : Cover :=
  ⟨(log z.1, log (1 - z.1)), by
    rw [exp_log z.2.1, exp_log (sub_ne_zero.2 z.2.2.symm), add_sub_cancel]⟩

/-- Its cross-ratio is the shape. -/
theorem proj_principal (z : PreBloch.Shape) : (principal z).proj = z.1 :=
  exp_log z.2.1

/-- Every class of the pre-Bloch group comes from the extended group. -/
theorem forget_surjective : Function.Surjective forget := by
  intro x
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  induction r using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    exact ⟨u + v, by rw [map_add, hu, hv, QuotientAddGroup.mk_add]⟩
  | single z n =>
    refine ⟨n • PreBlochGroup.symbol (principal z), ?_⟩
    rw [map_zsmul, forget_symbol, PreBloch.Group.symbol, ← map_zsmul, Finsupp.smul_single_one]
    exact congrArg (fun s => (QuotientAddGroup.mk (Finsupp.single s n) : PreBloch.Group))
      (Subtype.ext (proj_principal z))

/-- The class in the extended pre-Bloch group of a combination of shapes, with the principal
logarithms. -/
def principalClass : (PreBloch.Shape →₀ ℤ) →+ PreBlochGroup :=
  Finsupp.liftAddHom fun z => zmultiplesHom _ (PreBlochGroup.symbol (principal z))

/-- Its value at a shape. -/
theorem principalClass_single (z : PreBloch.Shape) :
    principalClass (Finsupp.single z 1) = PreBlochGroup.symbol (principal z) := by
  simp [principalClass]

/-- The cross-ratios of a combination of pairs. -/
def shapes : (Cover →₀ ℤ) →+ (PreBloch.Shape →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom fun w => ⟨w.proj, proj_ne w⟩

/-- Modulo the values of `χ` a class is that of its cross-ratios with the principal logarithms. -/
theorem mk_sub_principalClass (r : Cover →₀ ℤ) :
    PreBlochGroup.mk r - principalClass (shapes r) ∈ chi.range := by
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, map_add, add_sub_add_comm]
    exact add_mem ha hb
  | single w n =>
    have e : shapes (Finsupp.single w 1) = Finsupp.single ⟨w.proj, proj_ne w⟩ 1 :=
      Finsupp.mapDomain_single
    have h := zsmul_mem (symbol_sub_symbol (w := principal ⟨w.proj, proj_ne w⟩) (w' := w)
      (proj_principal ⟨w.proj, proj_ne w⟩).symm) n
    rwa [← principalClass_single, ← e, zsmul_sub, PreBlochGroup.symbol, ← map_zsmul, ← map_zsmul,
      ← map_zsmul, Finsupp.smul_single_one] at h

/-- The map to the pre-Bloch group on combinations of pairs. -/
theorem forget_mk (r : Cover →₀ ℤ) :
    forget (PreBlochGroup.mk r) = QuotientAddGroup.mk (shapes r) := by
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, QuotientAddGroup.mk_add]
  | single w n =>
    rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul, map_zsmul, QuotientAddGroup.mk_zsmul]
    refine congrArg _ ((forget_symbol w).trans ?_)
    exact congrArg _ (Finsupp.mapDomain_single (f := fun w : Cover =>
      (⟨w.proj, proj_ne w⟩ : PreBloch.Shape))).symm

/-- The five-term relations hold modulo the values of `χ`. -/
theorem fiveTermRelations_le : PreBloch.fiveTermRelations ≤ chi.range.comap principalClass := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨x, hx, rfl⟩
  set s : Fin 5 → PreBloch.Shape := fun i =>
    PreBloch.shape (x ∘ i.succAbove) (hx.comp Fin.succAbove_right_injective) with hs
  obtain ⟨r₂, r₃, r₄⟩ := FiniteTypeFoundations.crossRatio_five x hx s fun _ => rfl
  have n : ∀ i, (1 : ℂ) - (s i).1 ≠ 0 := fun i => sub_ne_zero.2 (s i).2.2.symm
  have l₁ : ∀ i, exp (log (s i).1) = (s i).1 := fun i => exp_log (s i).2.1
  have l₂ : ∀ i, exp (log (1 - (s i).1)) = 1 - (s i).1 := fun i => exp_log (n i)
  have h : ∀ i, exp (log (s i).1) + exp (log (1 - (s i).1)) = 1 := fun i => (principal (s i)).2
  have h₂ : exp (log (s 1).1 - log (s 0).1) + exp (log (1 - (s 2).1)) = 1 := by
    rw [exp_sub, l₁, l₁, l₂, ← r₂, mul_div_cancel_right₀ _ (s 0).2.1, add_sub_cancel]
  have h₃ := RogersSheets.fourth_mem_curve (h 0) (h 1) h₂
  have h₄ := RogersSheets.fifth_mem_curve (h 0) (h 1) h₂
  have key := classAt_fiveTerm (h 0) (h 1) h₂
  have m : ∀ (i : Fin 5) {a b : ℂ} (hab : exp a + exp b = 1), exp a = (s i).1 →
      principalClass (Finsupp.single (s i) 1) - classAt a b ∈ chi.range := fun i a b hab ha => by
    rw [principalClass_single, show classAt a b = PreBlochGroup.symbol ⟨(a, b), hab⟩ from
      (mk_single_eq_classAt ⟨(a, b), hab⟩).symm]
    exact symbol_sub_symbol ((proj_principal _).trans ha.symm)
  have e₃ : exp (log (s 1).1 - log (s 0).1 + log (1 - (s 0).1) - log (1 - (s 1).1)) = (s 3).1 := by
    rw [exp_sub, exp_add, exp_sub, l₁, l₁, l₂, l₂, div_eq_iff (n 1), div_mul_eq_mul_div,
      div_eq_iff (s 0).2.1, ← r₃]
    ring
  have e₄ : exp (log (1 - (s 0).1) - log (1 - (s 1).1)) = (s 4).1 := by
    rw [exp_sub, l₂, l₂, ← r₄, mul_div_cancel_right₀ _ (n 1)]
  have e₂ : exp (log (s 1).1 - log (s 0).1) = (s 2).1 := by
    rw [exp_sub, l₁, l₁, ← r₂, mul_div_cancel_right₀ _ (s 0).2.1]
  have t := add_mem (sub_mem (add_mem (sub_mem (m 0 (h 0) (l₁ 0)) (m 1 (h 1) (l₁ 1))) (m 2 h₂ e₂))
    (m 3 h₃ e₃)) (m 4 h₄ e₄)
  have e : principalClass (∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (s i) 1) =
      principalClass (Finsupp.single (s 0) 1) - principalClass (Finsupp.single (s 1) 1) +
        principalClass (Finsupp.single (s 2) 1) - principalClass (Finsupp.single (s 3) 1) +
          principalClass (Finsupp.single (s 4) 1) := by
    rw [Fin.sum_univ_five]
    simp
    abel
  show principalClass (∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (s i) 1) ∈ chi.range
  rw [e, ← sub_zero (_ + _), ← key]
  convert t using 1
  abel

/-- The map to the pre-Bloch group vanishes at the values of `χ`. -/
theorem forget_chi (e : ℂ) : forget (chi e) = 0 := by
  refine DFunLike.congr_fun (hom_ext (f := forget.comp chi) (g := 0) fun w => ?_) e
  rw [AddMonoidHom.comp_apply, chi_fst (w := w) (w' := turn w) rfl, map_sub, forget_symbol,
    forget_symbol]
  exact sub_self _

/-- The kernel of the map to the pre-Bloch group consists of the values of `χ`. -/
theorem ker_forget : forget.ker = chi.range := by
  refine le_antisymm (fun x hx => ?_) ?_
  · obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
    have h : shapes r ∈ PreBloch.fiveTermRelations :=
      (QuotientAddGroup.eq_zero_iff _).1 ((forget_mk r).symm.trans hx)
    have := add_mem (mk_sub_principalClass r) (fiveTermRelations_le h)
    rwa [sub_add_cancel] at this
  · rintro _ ⟨e, rfl⟩
    exact forget_chi e

/-- The value of `ν` at the class of a pair. -/
theorem nu_symbol (w : Cover) : nu (PreBlochGroup.symbol w) = wedge w.1.1 w.1.2 :=
  (Finsupp.liftAddHom_apply_single _ _ _).trans (one_zsmul _)

/-- The value of `ν` at `χ e` is `e ∧ 2πi`. -/
theorem nu_chi (e : ℂ) : nu (chi e) = wedge e (2 * π * I) := by
  refine DFunLike.congr_fun (hom_ext (f := nu.comp chi) (g := wedge.flip (2 * π * I))
    fun w => ?_) e
  rw [AddMonoidHom.comp_apply, chi_fst (w := w) (w' := turn w) rfl, map_sub, nu_symbol, nu_symbol]
  simp [turn]

/-- The value `χ e` lies in the extended Bloch group exactly when `exp e` is a root of unity. -/
theorem chi_mem_blochGroup_iff (e : ℂ) : chi e ∈ blochGroup ↔ ∃ r : ℚ, e = r * (2 * π * I) := by
  rw [← wedge_eq_zero_iff two_pi_I_ne_zero, ← nu_chi]
  exact Iff.rfl

/-- The two maps `ν` commute with the exponential, up to the factor of `PreBloch.nu`. -/
theorem nu_forget (x : PreBlochGroup) : PreBloch.nu (forget x) = -expSquare (nu x) := by
  rw [forget, exists_forgetHom.choose_spec.2.1]
  refine DFunLike.congr_fun (wedge_hom_ext (f := (zsmulAddGroupHom 2).comp
    (exteriorPower.map 2 expUnit.toIntLinearMap).toAddMonoidHom) (g := -expSquare)
    fun a b => ?_) (nu x)
  rw [AddMonoidHom.neg_apply, expSquare_wedge, neg_smul, neg_neg]
  refine congrArg ((2 : ℤ) • ·) ((exteriorPower.map_apply_ιMulti _ _).trans ?_)
  exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

/-- A wedge that the exponential kills is a value of `ν` at a value of `χ`. -/
theorem exists_nu_chi_eq {y : ⋀[ℤ]^2 ℂ} (h : expSquare y = 0) : ∃ e, nu (chi e) = y := by
  obtain ⟨u, rfl⟩ := (expSquare_eq_zero_iff y).1 h
  refine ⟨u / 2, ?_⟩
  rw [nu_chi, show (2 * π * I : ℂ) = (2 : ℤ) • (π * I) by rw [zsmul_eq_mul]; push_cast; ring,
    map_zsmul, ← AddMonoidHom.zsmul_apply, ← map_zsmul, zsmul_eq_mul]
  congr 2
  push_cast
  ring

/-- The extended Bloch group maps onto the Bloch group. -/
theorem map_blochGroup : blochGroup.map forget = PreBloch.blochGroup := by
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    show PreBloch.nu (forget x) = 0
    rw [nu_forget, show nu x = 0 from hx, map_zero, neg_zero]
  · obtain ⟨x, rfl⟩ := forget_surjective y
    obtain ⟨e, he⟩ := exists_nu_chi_eq (neg_eq_zero.1 ((nu_forget x).symm.trans hy))
    refine ⟨x - chi e, ?_, by rw [map_sub, forget_chi, sub_zero]⟩
    show nu (x - chi e) = 0
    rw [map_sub, he, sub_self]

/-- The elements of the extended Bloch group over zero are the values of `χ` at the rational
multiples of `2πi`. -/
theorem mem_blochGroup_and_forget_eq_zero_iff (x : PreBlochGroup) :
    x ∈ blochGroup ∧ forget x = 0 ↔ ∃ r : ℚ, x = chi (r * (2 * π * I)) := by
  constructor
  · rintro ⟨hx, h₀⟩
    obtain ⟨e, rfl⟩ : x ∈ chi.range := ker_forget ▸ h₀
    obtain ⟨r, rfl⟩ := (chi_mem_blochGroup_iff e).1 hx
    exact ⟨r, rfl⟩
  · rintro ⟨r, rfl⟩
    exact ⟨(chi_mem_blochGroup_iff _).2 ⟨r, rfl⟩, forget_chi _⟩

/-- An element of `ℂ ∧ ℂ` is a value of `ν` exactly when its exponential, doubled, is a value of
`ν` on the pre-Bloch group, so that both maps have the same cokernel. -/
theorem mem_range_nu_iff (y : ⋀[ℤ]^2 ℂ) : y ∈ nu.range ↔ expSquare y ∈ PreBloch.nu.range := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨-forget x, by rw [map_neg, nu_forget, neg_neg]⟩
  · rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := forget_surjective z
    obtain ⟨e, he⟩ := exists_nu_chi_eq (y := y + nu x) (by
      rw [map_add, ← hz, nu_forget, neg_add_cancel])
    exact ⟨chi e - x, by rw [map_sub, he, add_sub_cancel_right]⟩

end Checks.ExtendedBlochDiagram

end
