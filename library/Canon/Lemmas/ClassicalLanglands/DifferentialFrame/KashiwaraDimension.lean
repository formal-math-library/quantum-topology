/-
The characteristic variety of a module on a slice of a differential frame.
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Holonomic
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Kashiwara
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Characteristic varieties under Kashiwara's equivalence

Let `M = N[∂]` be the module on the frame of `D` of a module `N` on a slice. A good filtration of
`N` gives one of `M`, putting `∂ᵃ u` in the degree of `u` plus `|a|`, and the annihilator of its
graded module is the preimage of `J[η]`, where `J` is the annihilator of the graded module of `N`.
So the characteristic variety of `M` is that of `N` times the fibres of the conormal bundle.

## Main results

* `DifferentialFrame.Slice.ringKrullDim_quotient_annihilator`: the dimension grows by `s`.
* `DifferentialFrame.Slice.hasCharDimLE_iff`: the dimension bounds `d + s` and `d` correspond.
-/

noncomputable section

open MvPolynomial

universe u v u' v' w

theorem Ideal.ringKrullDim_quotient_congr_radical {A : Type*} [CommRing A] {I J : Ideal A}
    (h : I.radical = J.radical) : ringKrullDim (A ⧸ I) = ringKrullDim (A ⧸ J) := by
  rw [ringKrullDim_quotient, ringKrullDim_quotient, ← PrimeSpectrum.zeroLocus_radical, h,
    PrimeSpectrum.zeroLocus_radical]

namespace DifferentialFrame

variable {R : Type u} {D : Type v} [CommRing R] [Ring D]

theorem Filtration.dimLE_iff {n : ℕ} {Φ : DifferentialFrame R D n} {M : Type*} [AddCommGroup M]
    [Module D M] (G : Φ.Filtration M) (d : ℕ) :
    G.DimLE d ↔ ringKrullDim (MvPolynomial (Fin n) R ⧸
      Module.annihilator (MvPolynomial (Fin n) R) G.Gr) ≤ d := by
  refine ⟨fun h => ?_, fun h P _ hle => (ringKrullDim_le_of_surjective _
    (Ideal.Quotient.factor_surjective hle)).trans h⟩
  rw [ringKrullDim_quotient]
  refine iSup_le fun p => ?_
  have hP := h p.head.1.asIdeal p.head.1.isPrime p.head.2
  rw [ringKrullDim_quotient] at hP
  refine le_trans ?_ hP
  exact Order.LTSeries.length_le_krullDim (LTSeries.mk
    (α := PrimeSpectrum.zeroLocus (p.head.1.asIdeal : Set (MvPolynomial (Fin n) R))) p.length
    (fun i => ⟨(p i).1, show p.head.1.asIdeal ≤ _ from p.head_le i⟩)
    fun _ _ hij => p.strictMono hij)

namespace Slice

variable {R₀ : Type u'} {D₀ : Type v'} [CommRing R₀] [Ring D₀] {r s : ℕ}
  {Φ : DifferentialFrame R D (r + s)} {Φ₀ : DifferentialFrame R₀ D₀ r} {S : Φ.Slice Φ₀}
  {M : Type w} [AddCommGroup M] [Module D M] [Module ℚ M]

/-- The filtration of `N[∂]` with `∂ᵃ u` in the degree of `u` plus `|a|`. -/
def expandFiltration (h : S.IsTorsion M) (G₀ : Φ₀.Filtration (S.kernel M)) : Φ.Filtration M where
  level j :=
    { carrier := {m | ∀ a, S.components h m a ∈ G₀.level (j - a.degree)}
      zero_mem' := fun a => by simp
      add_mem' := fun hm hm' a => by rw [map_add, Finsupp.add_apply]; exact add_mem (hm a) (hm' a)
      neg_mem' := fun hm a => by rw [map_neg, Finsupp.neg_apply]; exact neg_mem (hm a) }
  level_zero := (AddSubgroup.eq_bot_iff_forall _).2 fun m hm => (S.components h).injective <| by
    refine Finsupp.ext fun a => ?_
    have ha := hm a
    rw [Nat.zero_sub, G₀.level_zero, AddSubgroup.mem_bot] at ha
    rw [ha, map_zero, Finsupp.zero_apply]
  mono' _ _ hij _ hm a := G₀.mono' (Nat.sub_le_sub_right hij _) (hm a)
  exhaustive m := by
    choose g hg using fun a => G₀.exhaustive (S.components h m a)
    refine ⟨(S.components h m).support.sup fun a => g a + a.degree, fun a => ?_⟩
    by_cases ha : a ∈ (S.components h m).support
    · refine G₀.mono' ?_ (hg a)
      have := Finset.le_sup (f := fun a => g a + Finsupp.degree a) ha
      omega
    · rw [Finsupp.notMem_support_iff.1 ha]
      exact zero_mem _
  smul_mem' {a j P m} hP hm := by
    let L (j : ℕ) : AddSubgroup M :=
      { carrier := {m | ∀ a, S.components h m a ∈ G₀.level (j - a.degree)}
        zero_mem' := fun a => by simp
        add_mem' := fun hm hm' a => by
          rw [map_add, Finsupp.add_apply]; exact add_mem (hm a) (hm' a)
        neg_mem' := fun hm a => by rw [map_neg, Finsupp.neg_apply]; exact neg_mem (hm a) }
    refine Φ.smul_mem_of_generators (L := L) (fun _ _ hij _ hm a =>
      G₀.mono' (Nat.sub_le_sub_right hij _) (hm a)) (fun f j m hm b => ?_)
      (fun i j m hm b => ?_) hP hm
    · refine components_coeff_smul_mem h (fun f₀ u hu => ?_) b
        (fun a hba => G₀.mono' (Nat.sub_le_sub_left hba j) (hm a)) f
      have := G₀.smul_mem' (a := 0) (Φ₀.coeff_mem_orderLT f₀) hu
      rwa [Nat.zero_add] at this
    · induction i using Fin.addCases with
      | left i =>
        rw [components_op_castAdd_smul]
        by_cases hb : b.degree ≤ j
        · exact G₀.mono' (by omega) (G₀.smul_mem' (a := 1) (Φ₀.op_mem_orderLT i) (hm b))
        · have h0 := hm b
          rw [Nat.sub_eq_zero_of_le (by omega), G₀.level_zero, AddSubgroup.mem_bot] at h0
          rw [h0, smul_zero]
          exact zero_mem _
      | right t =>
        by_cases hb : b t = 0
        · rw [components_op_natAdd_smul_eq_zero h t _ hb]
          exact zero_mem _
        · obtain ⟨c, rfl⟩ : ∃ c, b = c + Finsupp.single t 1 :=
            ⟨_, (tsub_add_cancel_of_le
              (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hb))).symm⟩
          rw [components_op_natAdd_smul_add, map_add, Finsupp.degree_single, Nat.add_sub_add_right]
          exact hm c

theorem mem_expandFiltration {h : S.IsTorsion M} {G₀ : Φ₀.Filtration (S.kernel M)} {j : ℕ}
    {m : M} : m ∈ (expandFiltration h G₀).level j ↔
      ∀ a, S.components h m a ∈ G₀.level (j - a.degree) :=
  Iff.rfl

variable (S) in
/-- Symbols read on the slice, with one variable for each normal direction. -/
def symbolHom : MvPolynomial (Fin (r + s)) R →+*
    MvPolynomial (Fin s) (MvPolynomial (Fin r) R₀) :=
  eval₂Hom ((C.comp C).comp S.proj) (Fin.addCases (fun i => C (X i)) X)

theorem symbolHom_C (f : R) : S.symbolHom (C f) = C (C (S.proj f)) :=
  eval₂Hom_C _ _ _

theorem symbolHom_X_castAdd (i : Fin r) : S.symbolHom (X (Fin.castAdd s i)) = C (X i) := by
  simp [symbolHom]

theorem symbolHom_X_natAdd (t : Fin s) : S.symbolHom (X (Fin.natAdd r t)) = X t := by
  simp [symbolHom]

theorem symbolHom_surjective : Function.Surjective S.symbolHom := by
  intro q
  induction q using MvPolynomial.induction_on with
  | C c =>
    induction c using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨f, rfl⟩ := S.proj_surjective a
      exact ⟨C f, symbolHom_C f⟩
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by rw [map_add, ha, hb, ← map_add]⟩
    | mul_X p i hp =>
      obtain ⟨a, ha⟩ := hp
      exact ⟨a * X (Fin.castAdd s i), by rw [map_mul, ha, symbolHom_X_castAdd, ← map_mul]⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by rw [map_add, ha, hb]⟩
  | mul_X p t hp =>
    obtain ⟨a, ha⟩ := hp
    exact ⟨a * X (Fin.natAdd r t), by rw [map_mul, ha, symbolHom_X_natAdd]⟩

variable (h : S.IsTorsion M) (G₀ : Φ₀.Filtration (S.kernel M))

theorem coe_mem_expandFiltration {j : ℕ} {u : S.kernel M} (hu : u ∈ G₀.level j) :
    (u : M) ∈ (expandFiltration h G₀).level j := fun a => by
  classical
  rw [components_coe, Finsupp.single_apply]
  split_ifs with ha
  · subst ha
    simpa using hu
  · exact zero_mem _

/-- The graded module of the kernel inside that of the module. -/
def inclGr : G₀.Gr →+ (expandFiltration h G₀).Gr :=
  DirectSum.toAddMonoid fun j => QuotientAddGroup.lift _
    (((expandFiltration h G₀).cls j).comp (AddMonoidHom.mk'
      (fun x : G₀.level (j + 1) => (⟨((x : S.kernel M) : M), coe_mem_expandFiltration h G₀ x.2⟩ :
        (expandFiltration h G₀).level (j + 1))) fun _ _ => rfl))
    fun _ hx => ((expandFiltration h G₀).cls_eq_zero_iff _).2
      (coe_mem_expandFiltration h G₀ (AddSubgroup.mem_addSubgroupOf.1 hx))

theorem inclGr_cls (j : ℕ) (x : G₀.level (j + 1)) :
    inclGr h G₀ (G₀.cls j x) = (expandFiltration h G₀).cls j
      ⟨((x : S.kernel M) : M), coe_mem_expandFiltration h G₀ x.2⟩ :=
  DirectSum.toAddMonoid_of _ _ _

theorem inclGr_C_smul (f : R) (x : G₀.Gr) :
    inclGr h G₀ ((C (S.proj f) : MvPolynomial (Fin r) R₀) • x) =
      (C f : MvPolynomial (Fin (r + s)) R) • inclGr h G₀ x := by
  induction x using G₀.gr_induction with
  | zero => simp
  | add p q hp hq => simp only [smul_add, map_add, hp, hq]
  | cls j x =>
    rw [G₀.smul_cls (isHomogeneous_C _ _), inclGr_cls, inclGr_cls,
      (expandFiltration h G₀).smul_cls (isHomogeneous_C _ _)]
    exact (expandFiltration h G₀).cls_congr rfl (by simp)

theorem inclGr_X_smul (i : Fin r) (x : G₀.Gr) :
    inclGr h G₀ ((X i : MvPolynomial (Fin r) R₀) • x) =
      (X (Fin.castAdd s i) : MvPolynomial (Fin (r + s)) R) • inclGr h G₀ x := by
  induction x using G₀.gr_induction with
  | zero => simp
  | add p q hp hq => simp only [smul_add, map_add, hp, hq]
  | cls j x =>
    rw [G₀.smul_cls (isHomogeneous_X _ _), inclGr_cls, inclGr_cls,
      (expandFiltration h G₀).smul_cls (isHomogeneous_X _ _)]
    exact (expandFiltration h G₀).cls_congr rfl (by simp)

/-- The sum of the `ηᵃ x`. -/
def totalGr : ((Fin s →₀ ℕ) →₀ G₀.Gr) →+ (expandFiltration h G₀).Gr :=
  Finsupp.liftAddHom fun a => (DistribSMul.toAddMonoidHom _
    (monomial (a.mapDomain (Fin.natAdd r)) 1 : MvPolynomial (Fin (r + s)) R)).comp (inclGr h G₀)

theorem totalGr_single (a : Fin s →₀ ℕ) (x : G₀.Gr) :
    totalGr h G₀ (Finsupp.single a x) =
      (monomial (a.mapDomain (Fin.natAdd r)) 1 : MvPolynomial (Fin (r + s)) R) • inclGr h G₀ x :=
  Finsupp.liftAddHom_apply_single _ _ _

theorem X_natAdd_smul_totalGr (t : Fin s) (v : (Fin s →₀ ℕ) →₀ G₀.Gr) :
    (X (Fin.natAdd r t) : MvPolynomial (Fin (r + s)) R) • totalGr h G₀ v =
      totalGr h G₀ (v.mapDomain (· + Finsupp.single t 1)) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, smul_add, hx, hy, Finsupp.mapDomain_add, map_add]
  | single a x =>
    rw [totalGr_single, Finsupp.mapDomain_single, totalGr_single, ← mul_smul, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single, X, monomial_mul, one_mul,
      add_comm (Finsupp.single (Fin.natAdd r t) 1)]

theorem cls_normalOp_smul {i : ℕ} (a : Fin s →₀ ℕ) (u : G₀.level (i + 1)) :
    ∃ hm, (monomial (a.mapDomain (Fin.natAdd r)) 1 : MvPolynomial (Fin (r + s)) R) •
        inclGr h G₀ (G₀.cls i u) =
      (expandFiltration h G₀).cls (a.degree + i)
        ⟨S.normalOp a • ((u : S.kernel M) : M), hm⟩ := by
  have hdeg : (a.mapDomain (Fin.natAdd r)).degree = a.degree := Finsupp.degree_mapDomain _ _
  have hm : S.normalOp a • ((u : S.kernel M) : M) ∈
      (expandFiltration h G₀).level (a.degree + i + 1) := by
    have h1 := (expandFiltration h G₀).smul_mem'
      (Filtration.opMonomial_mem_orderLT (Φ := Φ) (a.mapDomain (Fin.natAdd r)))
      (coe_mem_expandFiltration h G₀ u.2)
    rwa [hdeg, ← Nat.add_assoc] at h1
  refine ⟨hm, ?_⟩
  rw [inclGr_cls, (expandFiltration h G₀).smul_cls (isHomogeneous_monomial 1 hdeg)]
  exact (expandFiltration h G₀).cls_congr rfl (by simp [normalOp])

theorem totalGr_surjective : Function.Surjective (totalGr h G₀) := by
  classical
  intro y
  induction y using (expandFiltration h G₀).gr_induction with
  | zero => exact ⟨0, map_zero _⟩
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, map_add _ _ _⟩
  | cls j m =>
    set v := S.components h (m : M) with hv
    have hdeg : ∀ a ∈ v.support, a.degree ≤ j := by
      intro a ha
      by_contra hlt
      have h0 : v a ∈ G₀.level (j + 1 - a.degree) := m.2 a
      rw [Nat.sub_eq_zero_of_le (by omega), G₀.level_zero, AddSubgroup.mem_bot] at h0
      exact Finsupp.mem_support_iff.1 ha h0
    have hmem : ∀ a : v.support, v a ∈ G₀.level (j - (a : Fin s →₀ ℕ).degree + 1) := fun a =>
      G₀.mono' (by have := hdeg a a.2; omega) (m.2 (a : Fin s →₀ ℕ))
    refine ⟨∑ a : v.support,
      Finsupp.single (a : Fin s →₀ ℕ) (G₀.cls (j - (a : Fin s →₀ ℕ).degree) ⟨v a, hmem a⟩), ?_⟩
    have hterm : ∀ a : v.support, ∃ hm, totalGr h G₀ (Finsupp.single (a : Fin s →₀ ℕ)
        (G₀.cls (j - (a : Fin s →₀ ℕ).degree) ⟨v a, hmem a⟩)) =
        (expandFiltration h G₀).cls j
          ⟨S.normalOp (a : Fin s →₀ ℕ) • ((v a : S.kernel M) : M), hm⟩ := by
      intro a
      obtain ⟨hm, e⟩ := cls_normalOp_smul h G₀ (a : Fin s →₀ ℕ) ⟨v a, hmem a⟩
      refine ⟨?_, ?_⟩
      · rwa [show (a : Fin s →₀ ℕ).degree + (j - (a : Fin s →₀ ℕ).degree) + 1 = j + 1 by
          have := hdeg a a.2; omega] at hm
      · rw [totalGr_single, e]
        exact (expandFiltration h G₀).cls_congr (by have := hdeg a a.2; omega) rfl
    choose hm e using hterm
    rw [map_sum, Finset.sum_congr rfl fun a _ => e a, ← map_sum]
    refine (expandFiltration h G₀).cls_congr rfl ?_
    rw [AddSubgroup.val_finsetSum,
      Finset.sum_coe_sort v.support fun a => S.normalOp a • ((v a : S.kernel M) : M)]
    conv_rhs => rw [← sum_components h (m : M), ← hv, ← Finsupp.sum_single v, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun a _ => (sum_single S a _).symm

/-- The component of exponent `b` of a class. -/
def componentGr (b : Fin s →₀ ℕ) : (expandFiltration h G₀).Gr →+ G₀.Gr :=
  DirectSum.toAddMonoid fun j => QuotientAddGroup.lift _
    (if hb : b.degree ≤ j then (G₀.cls (j - b.degree)).comp (AddMonoidHom.mk'
      (fun x : (expandFiltration h G₀).level (j + 1) =>
        (⟨S.components h x b, G₀.mono' (by omega) (x.2 b)⟩ : G₀.level (j - b.degree + 1)))
      fun x y => Subtype.ext (by simp))
    else 0)
    fun x hx => by
      split_ifs
      · exact (G₀.cls_eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.1 hx b)
      · rfl

theorem componentGr_totalGr (b : Fin s →₀ ℕ) (v : (Fin s →₀ ℕ) →₀ G₀.Gr) :
    componentGr h G₀ b (totalGr h G₀ v) = v b := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, Finsupp.add_apply]
  | single a x =>
    induction x using G₀.gr_induction with
    | zero => simp
    | add p q hp hq => rw [Finsupp.single_add, map_add, map_add, hp, hq, Finsupp.add_apply]
    | cls i u =>
      obtain ⟨hm, e⟩ := cls_normalOp_smul h G₀ a u
      rw [totalGr_single, e, Finsupp.single_apply]
      refine (DirectSum.toAddMonoid_of _ _ _).trans ((QuotientAddGroup.lift_mk' _ _ _).trans ?_)
      by_cases hb : b.degree ≤ a.degree + i
      · rw [dif_pos hb]
        show G₀.cls _ _ = _
        by_cases hab : a = b
        · subst hab
          rw [if_pos rfl]
          exact G₀.cls_congr (Nat.add_sub_cancel_left _ _) (by simp [components_normalOp_smul])
        · rw [if_neg hab, G₀.cls_eq_zero_iff]
          simp [components_normalOp_smul, Finsupp.single_eq_of_ne' hab]
      · rw [dif_neg hb, if_neg fun (hab : a = b) => hb (hab ▸ Nat.le_add_right _ _)]
        rfl

theorem totalGr_injective : Function.Injective (totalGr h G₀) := fun v w hvw =>
  Finsupp.ext fun b => by rw [← componentGr_totalGr h G₀ b v, hvw, componentGr_totalGr]

/-- A symbol acts on the image of the kernel through its coefficients in the normal variables. -/
theorem exists_smul_inclGr_eq (p : MvPolynomial (Fin (r + s)) R) : ∀ x : G₀.Gr,
    ∃ v, p • inclGr h G₀ x = totalGr h G₀ v ∧
      ∀ b, v b = MvPolynomial.coeff b (S.symbolHom p) • x := by
  classical
  induction p using MvPolynomial.induction_on with
  | C f =>
    intro x
    refine ⟨Finsupp.single 0 ((C (S.proj f) : MvPolynomial (Fin r) R₀) • x), ?_, fun b => ?_⟩
    · rw [totalGr_single, Finsupp.mapDomain_zero, monomial_zero', map_one, one_smul, inclGr_C_smul]
    · rw [symbolHom_C, MvPolynomial.coeff_C, Finsupp.single_apply]
      split_ifs <;> simp
  | add p q hp hq =>
    intro x
    obtain ⟨v, hv, hv'⟩ := hp x
    obtain ⟨w, hw, hw'⟩ := hq x
    exact ⟨v + w, by rw [add_smul, hv, hw, map_add],
      fun b => by rw [Finsupp.add_apply, hv', hw', map_add, MvPolynomial.coeff_add, add_smul]⟩
  | mul_X p i hp =>
    intro x
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨v, hv, hv'⟩ := hp ((X i : MvPolynomial (Fin r) R₀) • x)
      refine ⟨v, by rw [mul_smul, ← inclGr_X_smul, hv], fun b => ?_⟩
      rw [hv', map_mul, symbolHom_X_castAdd, mul_comm (S.symbolHom p), MvPolynomial.coeff_C_mul,
        ← mul_smul, mul_comm (X i)]
    | right t =>
      obtain ⟨v, hv, hv'⟩ := hp x
      refine ⟨v.mapDomain (· + Finsupp.single t 1), ?_, fun b => ?_⟩
      · rw [mul_comm, mul_smul, hv, X_natAdd_smul_totalGr]
      rw [map_mul, symbolHom_X_natAdd, MvPolynomial.coeff_mul_X']
      split_ifs with hb
      · obtain ⟨c, rfl⟩ : ∃ c, b = c + Finsupp.single t 1 :=
          ⟨_, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2
            (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hb)))).symm⟩
        rw [Finsupp.mapDomain_apply (add_left_injective _), add_tsub_cancel_right, hv']
      · rw [zero_smul, Finsupp.mapDomain_of_notMem_range]
        rintro ⟨c, hc⟩
        rw [← hc] at hb
        simp at hb

theorem mem_annihilator_iff_forall_coeff {p : MvPolynomial (Fin (r + s)) R} :
    p ∈ Module.annihilator (MvPolynomial (Fin (r + s)) R) (expandFiltration h G₀).Gr ↔
      ∀ b, MvPolynomial.coeff b (S.symbolHom p) ∈
        Module.annihilator (MvPolynomial (Fin r) R₀) G₀.Gr := by
  simp only [Module.mem_annihilator]
  constructor
  · intro hp b x
    obtain ⟨v, hv, hv'⟩ := exists_smul_inclGr_eq h G₀ p x
    rw [hp, eq_comm, map_eq_zero_iff _ (totalGr_injective h G₀)] at hv
    rw [← hv', hv, Finsupp.zero_apply]
  · intro hp y
    obtain ⟨v, rfl⟩ := totalGr_surjective h G₀ y
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, smul_add, hx, hy, add_zero]
    | single a x =>
      obtain ⟨w, hw, hw'⟩ := exists_smul_inclGr_eq h G₀ p x
      have hw0 : w = 0 := Finsupp.ext fun b => by rw [hw', hp, Finsupp.zero_apply]
      rw [totalGr_single, smul_comm, hw, hw0, map_zero, smul_zero]

/-- A good filtration of the kernel gives a good filtration of the module. -/
theorem isGood_expandFiltration {G₀ : Φ₀.Filtration (S.kernel M)} (hG : G₀.IsGood) :
    (expandFiltration h G₀).IsGood := by
  classical
  obtain ⟨T, hT⟩ := (hG : Module.Finite (MvPolynomial (Fin r) R₀) G₀.Gr).fg_top
  refine ⟨⟨T.image (inclGr h G₀), eq_top_iff.2 fun y hy => ?_⟩⟩
  clear hy
  set N := Submodule.span (MvPolynomial (Fin (r + s)) R) (↑(T.image (inclGr h G₀)) : Set (expandFiltration h G₀).Gr)
  have hincl : ∀ x, inclGr h G₀ x ∈ N := by
    intro x
    have hx : x ∈ Submodule.span (MvPolynomial (Fin r) R₀) (T : Set G₀.Gr) := hT ▸ trivial
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul q x _ hx =>
      have key : ∀ (q : MvPolynomial (Fin r) R₀) (x : G₀.Gr), inclGr h G₀ x ∈ N →
          inclGr h G₀ (q • x) ∈ N := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C a =>
          intro x hx
          obtain ⟨f, rfl⟩ := S.proj_surjective a
          rw [inclGr_C_smul]
          exact N.smul_mem _ hx
        | add p q hp hq =>
          intro x hx
          rw [add_smul, map_add]
          exact add_mem (hp x hx) (hq x hx)
        | mul_X p i hp =>
          intro x hx
          rw [mul_smul]
          exact hp _ (by rw [inclGr_X_smul]; exact N.smul_mem _ hx)
      exact key q x hx
  obtain ⟨v, rfl⟩ := totalGr_surjective h G₀ y
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | single a x => rw [totalGr_single]; exact N.smul_mem _ (hincl x)

include h in
/-- The characteristic variety gains `s` dimensions, for any good filtrations. -/
theorem ringKrullDim_quotient_annihilator [IsNoetherianRing R] {G : Φ.Filtration M}
    (hG : G.IsGood) {G₀ : Φ₀.Filtration (S.kernel M)} (hG₀ : G₀.IsGood) :
    ringKrullDim (MvPolynomial (Fin (r + s)) R ⧸
        Module.annihilator (MvPolynomial (Fin (r + s)) R) G.Gr) =
      ringKrullDim (MvPolynomial (Fin r) R₀ ⧸
        Module.annihilator (MvPolynomial (Fin r) R₀) G₀.Gr) + (s : ℕ) := by
  have : IsNoetherianRing R₀ := isNoetherianRing_of_surjective R R₀ S.proj S.proj_surjective
  set J := Module.annihilator (MvPolynomial (Fin r) R₀) G₀.Gr
  rw [Ideal.ringKrullDim_quotient_congr_radical
    (hG.radical_annihilator_eq (isGood_expandFiltration h hG₀))]
  let χ := (MvPolynomial.map (σ := Fin s) (Ideal.Quotient.mk J)).comp S.symbolHom
  have hker : RingHom.ker χ =
      Module.annihilator (MvPolynomial (Fin (r + s)) R) (expandFiltration h G₀).Gr := by
    ext p
    rw [mem_annihilator_iff_forall_coeff, RingHom.mem_ker, MvPolynomial.ext_iff]
    simp [χ, MvPolynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem, J]
  rw [← hker, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective (f := χ)
      ((MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective).comp symbolHom_surjective)),
    MvPolynomial.ringKrullDim_of_isNoetherianRing, Nat.card_eq_fintype_card, Fintype.card_fin]

include h in
/-- **Holonomicity along a slice**: the bounds `d + s` and `d` correspond. -/
theorem hasCharDimLE_iff [Algebra ℚ R] [IsNoetherianRing R] (d : ℕ) :
    Φ.HasCharDimLE M (d + s) ↔ Φ₀.HasCharDimLE (S.kernel M) d := by
  have key : ∀ (G : Φ.Filtration M) (G₀ : Φ₀.Filtration (S.kernel M)), G.IsGood → G₀.IsGood →
      (G.DimLE (d + s) ↔ G₀.DimLE d) := by
    intro G G₀ hG hG₀
    rw [G.dimLE_iff, G₀.dimLE_iff, ringKrullDim_quotient_annihilator h hG hG₀]
    generalize ringKrullDim (MvPolynomial (Fin r) R₀ ⧸
      Module.annihilator (MvPolynomial (Fin r) R₀) G₀.Gr) = x
    induction x with
    | bot => simp
    | coe a =>
      rw [Nat.cast_add]
      exact_mod_cast ENat.add_le_add_iff_right (n := a) (m := (d : ℕ∞)) (ENat.natCast_ne_top s)
  constructor
  · intro hM
    have := hM.1
    have := (finite_iff h).1 hM.1
    obtain ⟨G, hG, hd⟩ := hM.exists_isGood
    obtain ⟨G₀, hG₀⟩ := DifferentialFrame.exists_isGood Φ₀ (S.kernel M)
    exact hasCharDimLE_of_isGood hG₀ ((key G G₀ hG hG₀).1 hd)
  · intro hN
    obtain ⟨G₀, hG₀, hd⟩ := hN.exists_isGood
    have := (finite_iff h).2 hN.1
    exact hasCharDimLE_of_isGood (isGood_expandFiltration h hG₀)
      ((key _ G₀ (isGood_expandFiltration h hG₀) hG₀).2 hd)

end Slice

end DifferentialFrame
