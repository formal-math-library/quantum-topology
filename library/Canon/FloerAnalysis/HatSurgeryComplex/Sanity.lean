/-
Tests for the hat complexes of large surgeries.
-/
import Canon.FloerAnalysis.HatSurgeryComplex
import Canon.Lemmas.FloerAnalysis.ALG.Basic
import Mathlib.Tactic

/-!
# Tests for the hat complexes of large surgeries

* Shape.  The hook of `s` is the union of the half lines `i = 0, j ≤ s` and `j = s, i ≤ 0`; it
  holds exactly one basis element for every generator, so the complex is finite-dimensional, and
  the induced differential squares to zero.
* Ends.  For `s` at least every Alexander grading the coefficients of the differential are the
  constant terms of the differential over `F₂[U]`, those of the hat complex of the sphere; for
  `s` at most every Alexander grading they are the terms that keep the second level.
  The homology is that of the column `i = 0`, respectively of the row `j = s`.
* Relation to `A⁺ₛ`.  The complex is the kernel of `U` on `A⁺ₛ`, with its differential, so the
  homology is that of this kernel.
* Values.  An arrow from level `(0, 0)` to `(0, -1)` cancels exactly for `0 ≤ s`, which tells the
  label and the two axes apart.  Every summand of the unknot and of the right-handed trefoil is a line; for the
  left-handed trefoil the summand `s = 0` has dimension three and the summand `s = 1` is a line.
-/

noncomputable section

namespace FloerAnalysis.HatSurgeryComplexTests

open Finsupp KnotFloer HeegaardFloer

abbrev Poly : Type := MvPolynomial (Fin 1) (ZMod 2)

variable {G : Type*}

/-- The differential of the summand of `s`. -/
abbrev hookDifferential (C : KnotComplex G) (s : ℤ) :
    Module.End (ZMod 2) (regionBasis C.alexander (hookRegion s) →₀ ZMod 2) :=
  (region C (hookRegion s) (ordConnected_hookRegion s)).differential

theorem mem_regionBasis (A : G → ℤ) (s : ℤ) (x : G) (a : ℤ) :
    (x, a) ∈ regionBasis A (hookRegion s) ↔ a = -max 0 (A x - s) := by
  simp only [regionBasis, hookRegion, Set.mem_ofPred_eq]
  omega

/-- Each generator gives exactly one basis element. -/
def basisEquiv (A : G → ℤ) (s : ℤ) : G ≃ regionBasis A (hookRegion s) where
  toFun x := ⟨(x, -max 0 (A x - s)), (mem_regionBasis A s x _).2 rfl⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl ((mem_regionBasis A s p.1.1 p.1.2).1 p.2).symm)

theorem toInfinity_X (a : ℤ) (y : G) :
    toInfinity a (single y (MvPolynomial.X 0 : Poly)) = single (y, a - 1) 1 := by
  rw [MvPolynomial.X, toInfinity_single_monomial]; simp

theorem toInfinity_one (a : ℤ) (y : G) :
    toInfinity a (single y (1 : Poly)) = single (y, a) 1 := by
  rw [show (1 : Poly) = MvPolynomial.monomial 0 1 from rfl, toInfinity_single_monomial]; simp

theorem toInfinity_apply (a : ℤ) (c : G →₀ Poly) (y : G) (k : ℕ) :
    toInfinity a c (y, a - (k : ℤ)) =
      MvPolynomial.coeff (Finsupp.single (0 : Fin 1) k) (c y) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' => simp [h, h']
  | single z f =>
    induction f using MvPolynomial.induction_on' with
    | monomial m r =>
      rw [toInfinity_single_monomial]
      have hm : m = Finsupp.single (0 : Fin 1) k ↔ m 0 = k := by
        refine ⟨fun h => by simp [h], fun h => Finsupp.ext fun i => ?_⟩
        fin_cases i; simpa using h
      by_cases hz : z = y <;> simp [Finsupp.single_apply, hz, MvPolynomial.coeff_monomial, hm]
    | add p q hp hq => simp [single_add, hp, hq, MvPolynomial.coeff_add]

theorem toInfinity_apply_of_lt (a : ℤ) (c : G →₀ Poly) (y : G) (b : ℤ) (h : a < b) :
    toInfinity a c (y, b) = 0 := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' => simp [h, h']
  | single z f =>
    induction f using MvPolynomial.induction_on' with
    | monomial m r =>
      rw [toInfinity_single_monomial]
      refine single_eq_of_ne fun e => ?_
      have := congrArg Prod.snd e
      simp only at this
      omega
    | add p q hp hq => simp [single_add, hp, hq]

theorem differential_apply (C : KnotComplex G) (s : ℤ) (x y : G) :
    hookDifferential C s (single (basisEquiv C.alexander s x) 1)
        (basisEquiv C.alexander s y) =
      if max 0 (C.alexander x - s) ≤ max 0 (C.alexander y - s) then
        MvPolynomial.coeff
          (Finsupp.single (0 : Fin 1)
            (max 0 (C.alexander y - s) - max 0 (C.alexander x - s)).toNat)
          (C.differential (single x 1) y)
      else 0 := by
  rw [projection_apply_single, infinityDifferential_single]
  simp only [basisEquiv, Equiv.coe_fn_mk]
  split_ifs with h
  · rw [show -max 0 (C.alexander y - s) = -max 0 (C.alexander x - s) -
      (((max 0 (C.alexander y - s) - max 0 (C.alexander x - s)).toNat : ℕ) : ℤ) by omega,
      toInfinity_apply]
  · exact toInfinity_apply_of_lt _ _ _ _ (by omega)

/-- For `s` at least every Alexander grading the differential is that of the hat complex of the
ambient manifold. -/
theorem differential_apply_of_le (C : KnotComplex G) (s : ℤ) (hs : ∀ x, C.alexander x ≤ s)
    (x y : G) :
    hookDifferential C s (single (basisEquiv C.alexander s x) 1)
        (basisEquiv C.alexander s y) =
      MvPolynomial.constantCoeff (C.differential (single x 1) y) := by
  have hx := hs x
  have hy := hs y
  rw [differential_apply, if_pos (by omega), max_eq_left (by omega), max_eq_left (by omega)]
  simp [MvPolynomial.constantCoeff_eq]

/-- For `s` at most every Alexander grading it counts the terms that keep the second level. -/
theorem differential_apply_of_ge (C : KnotComplex G) (s : ℤ) (hs : ∀ x, s ≤ C.alexander x)
    (x y : G) :
    hookDifferential C s (single (basisEquiv C.alexander s x) 1)
        (basisEquiv C.alexander s y) =
      if C.alexander x ≤ C.alexander y then
        MvPolynomial.coeff (Finsupp.single (0 : Fin 1) (C.alexander y - C.alexander x).toNat)
          (C.differential (single x 1) y)
      else 0 := by
  have hx := hs x
  have hy := hs y
  rw [differential_apply, max_eq_right (by omega), max_eq_right (by omega)]
  by_cases h : C.alexander x ≤ C.alexander y
  · rw [if_pos (by omega), if_pos h,
      show C.alexander y - s - (C.alexander x - s) = C.alexander y - C.alexander x by ring]
  · rw [if_neg (by omega), if_neg h]

theorem differential_sq (C : KnotComplex G) (s : ℤ) :
    hookDifferential C s ∘ₗ hookDifferential C s = 0 :=
  (region C (hookRegion s) (ordConnected_hookRegion s)).differential_sq

theorem finrank_differentialHomology_add {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {f : V →ₗ[ZMod 2] V} (h : f ∘ₗ f = 0) :
    Module.finrank (ZMod 2) (differentialHomology f) +
      2 * Module.finrank (ZMod 2) (LinearMap.range f) = Module.finrank (ZMod 2) V := by
  have h1 := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range f).comap (LinearMap.ker f).subtype)
  have h2 : Module.finrank (ZMod 2) ((LinearMap.range f).comap (LinearMap.ker f).subtype) =
      Module.finrank (ZMod 2) (LinearMap.range f) :=
    (Submodule.comapSubtypeEquivOfLe (LinearMap.range_le_ker_iff.2 h)).finrank_eq
  have h3 := f.finrank_range_add_finrank_ker
  change Module.finrank (ZMod 2) (↥(LinearMap.ker f) ⧸
    (LinearMap.range f).comap (LinearMap.ker f).subtype) + _ = _
  omega

def AT : Fin 3 → ℤ := ![1, 0, -1]

def δR : (Fin 3 →₀ Poly) →ₗ[Poly] (Fin 3 →₀ Poly) :=
  linearCombination Poly fun x => if x = 1 then single 0 (MvPolynomial.X 0) + single 2 1 else 0

def δL : (Fin 3 →₀ Poly) →ₗ[Poly] (Fin 3 →₀ Poly) :=
  linearCombination Poly fun x =>
    if x = 0 then single 1 1 else if x = 2 then single 1 (MvPolynomial.X 0) else 0

/-- The staircase of the right-handed trefoil. -/
def trefoil : KnotComplex (Fin 3) where
  differential := δR
  maslov := ![0, -1, -2]
  alexander := AT
  finite_generator := inferInstance
  differential_sq := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.zero_apply, δR,
      linearCombination_single, one_smul]
    fin_cases x <;> simp
  maslov_differential x y m hm := by
    simp only [δR, linearCombination_single, one_smul] at hm
    fin_cases x <;> fin_cases y <;> simp_all [MvPolynomial.X]
    subst hm; simp
  alexander_differential x y m hm := by
    simp only [δR, linearCombination_single, one_smul] at hm
    fin_cases x <;> fin_cases y <;> simp_all [AT, MvPolynomial.X]
    subst hm; simp

/-- Its dual, the complex of the left-handed trefoil. -/
def mirrorTrefoil : KnotComplex (Fin 3) where
  differential := δL
  maslov := ![2, 1, 0]
  alexander := AT
  finite_generator := inferInstance
  differential_sq := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.zero_apply, δL,
      linearCombination_single, one_smul]
    fin_cases x <;> simp
  maslov_differential x y m hm := by
    simp only [δL, linearCombination_single, one_smul] at hm
    fin_cases x <;> fin_cases y <;> simp_all [MvPolynomial.X]
    subst hm; simp
  alexander_differential x y m hm := by
    simp only [δL, linearCombination_single, one_smul] at hm
    fin_cases x <;> fin_cases y <;> simp_all [AT, MvPolynomial.X]
    subst hm; simp

theorem finrank_chains (C : KnotComplex (Fin 3)) (s : ℤ) :
    Module.finrank (ZMod 2) (regionBasis C.alexander (hookRegion s) →₀ ZMod 2) = 3 := by
  rw [← (Finsupp.domLCongr (basisEquiv C.alexander s)).finrank_eq, Module.finrank_finsupp_self,
    Fintype.card_fin]

theorem finrank_add (C : KnotComplex (Fin 3)) (s : ℤ) :
    Module.finrank (ZMod 2) (hatSurgeryHomology C s) +
      2 * Module.finrank (ZMod 2) (LinearMap.range (hookDifferential C s)) = 3 := by
  have : Finite (regionBasis C.alexander (hookRegion s)) :=
    Finite.of_equiv _ (basisEquiv C.alexander s)
  refine Eq.trans ?_ (finrank_chains C s)
  exact finrank_differentialHomology_add (differential_sq C s)

theorem finrank_eq_one_of_entry (C : KnotComplex (Fin 3)) (s : ℤ) (x y : Fin 3)
    (h : hookDifferential C s (single (basisEquiv C.alexander s x) 1)
      (basisEquiv C.alexander s y) = 1) :
    Module.finrank (ZMod 2) (hatSurgeryHomology C s) = 1 := by
  have : Finite (regionBasis C.alexander (hookRegion s)) :=
    Finite.of_equiv _ (basisEquiv C.alexander s)
  have h' := finrank_add C s
  have : Module.finrank (ZMod 2) (LinearMap.range (hookDifferential C s)) ≠ 0 := by
    rw [ne_eq, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
    intro h0
    simp [h0] at h
  omega

/-- All large positive surgeries on the right-handed trefoil are L-spaces: every summand is a
line. -/
theorem finrank_trefoil (s : ℤ) : Module.finrank (ZMod 2) (hatSurgeryHomology trefoil s) = 1 := by
  rcases le_or_gt 0 s with hs | hs
  · refine finrank_eq_one_of_entry trefoil s 1 2 ?_
    rw [differential_apply]
    simp [trefoil, AT, δR, hs, show (-1 : ℤ) ≤ s by omega]
  · refine finrank_eq_one_of_entry trefoil s 1 0 ?_
    rw [differential_apply, if_pos (by simp [trefoil, AT]; omega)]
    rw [show (max 0 (trefoil.alexander 0 - s) - max 0 (trefoil.alexander 1 - s)).toNat = 1 by
      simp [trefoil, AT]; omega]
    simp [trefoil, δR, MvPolynomial.X]

/-- On the left-handed trefoil the middle summand has rank three, so no large positive surgery
on it is an L-space. -/
theorem finrank_mirrorTrefoil :
    Module.finrank (ZMod 2) (hatSurgeryHomology mirrorTrefoil 0) = 3 := by
  have h' := finrank_add mirrorTrefoil 0
  have : LinearMap.range (hookDifferential mirrorTrefoil 0) = ⊥ := by
    rw [LinearMap.range_eq_bot]
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring (Finsupp.ext fun q => ?_)
    obtain ⟨x, rfl⟩ := (basisEquiv mirrorTrefoil.alexander 0).surjective p
    obtain ⟨y, rfl⟩ := (basisEquiv mirrorTrefoil.alexander 0).surjective q
    simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.zero_apply, Finsupp.coe_zero,
      Pi.zero_apply, differential_apply]
    fin_cases x <;> fin_cases y <;> simp [mirrorTrefoil, AT, δL, MvPolynomial.X]
  rw [this, finrank_bot] at h'
  omega

/-- For the other values of the label the summand of the left-handed trefoil is a line. -/
theorem finrank_mirrorTrefoil_one :
    Module.finrank (ZMod 2) (hatSurgeryHomology mirrorTrefoil 1) = 1 := by
  refine finrank_eq_one_of_entry mirrorTrefoil 1 0 1 ?_
  rw [differential_apply]
  simp [mirrorTrefoil, AT, δL]

/-- The levels `(i, j)` of the summand: the two half lines that meet at `(0, s)`. -/
theorem mem_hookRegion (s i j : ℤ) :
    (i, j) ∈ hookRegion s ↔ i = 0 ∧ j ≤ s ∨ j = s ∧ i ≤ 0 := by
  simp only [hookRegion, Set.mem_ofPred_eq]
  omega

/-- The complex of the unknot. -/
def unknot : KnotComplex Unit where
  differential := 0
  maslov _ := 0
  alexander _ := 0
  finite_generator := inferInstance
  differential_sq := by simp
  maslov_differential _ _ m hm := by simp at hm
  alexander_differential _ _ m hm := by simp at hm

/-- Every summand of the unknot is a line, as the large surgeries on it are lens spaces. -/
theorem finrank_unknot (s : ℤ) : Module.finrank (ZMod 2) (hatSurgeryHomology unknot s) = 1 := by
  have : Finite (regionBasis unknot.alexander (hookRegion s)) :=
    Finite.of_equiv _ (basisEquiv unknot.alexander s)
  have h0 : hookDifferential unknot s = 0 := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring (Finsupp.ext fun q => ?_)
    obtain ⟨x, rfl⟩ := (basisEquiv unknot.alexander s).surjective p
    obtain ⟨y, rfl⟩ := (basisEquiv unknot.alexander s).surjective q
    simp only [LinearMap.comp_apply, lsingle_apply, differential_apply]
    simp [unknot]
    rfl
  have h := finrank_differentialHomology_add (differential_sq unknot s)
  rw [← (Finsupp.domLCongr (basisEquiv unknot.alexander s)).finrank_eq,
    Module.finrank_finsupp_self, Fintype.card_unit, h0, LinearMap.range_zero, finrank_bot,
    mul_zero, add_zero, ← h0] at h
  exact h

/-- The inclusion of the summand in `A⁺ₛ`. -/
def toAComplex (C : KnotComplex G) (s : ℤ) :
    (regionBasis C.alexander (hookRegion s) →₀ ZMod 2) →ₗ[ZMod 2] (aComplex C s).Chain :=
  lmapDomain (ZMod 2) (ZMod 2) fun p => ⟨p.1, le_of_eq (Eq.symm p.2)⟩

theorem toAComplex_apply (C : KnotComplex G) (s : ℤ)
    (v : regionBasis C.alexander (hookRegion s) →₀ ZMod 2)
    (q : regionBasis C.alexander (hookRegion s)) :
    toAComplex C s v ⟨q.1, le_of_eq (Eq.symm q.2)⟩ = v q :=
  mapDomain_apply (f := fun p : regionBasis C.alexander (hookRegion s) =>
    (⟨p.1, le_of_eq (Eq.symm p.2)⟩ : regionBasis C.alexander (aRegion s)))
    (fun _ _ h => Subtype.ext (congrArg (fun r => r.1) h)) v q

theorem toAComplex_injective (C : KnotComplex G) (s : ℤ) :
    Function.Injective (toAComplex C s) :=
  mapDomain_injective fun _ _ h => Subtype.ext (congrArg (fun r => r.1) h)

theorem toAComplex_apply_eq_zero (C : KnotComplex G) (s : ℤ)
    (v : regionBasis C.alexander (hookRegion s) →₀ ZMod 2) (q : (aComplex C s).basis)
    (h : q.1 ∉ regionBasis C.alexander (hookRegion s)) : toAComplex C s v q = 0 := by
  refine mapDomain_of_notMem_range _ _ ?_
  rintro ⟨p, rfl⟩
  exact h p.2

/-- The differential of the summand is that of `A⁺ₛ`. -/
theorem toAComplex_differential (C : KnotComplex G) (s : ℤ) :
    toAComplex C s ∘ₗ hookDifferential C s =
      (aComplex C s).differential ∘ₗ toAComplex C s := by
  classical
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring (Finsupp.ext fun q => ?_)
  have hr : ((aComplex C s).differential (toAComplex C s (single p 1))) q =
      infinityDifferential C.differential (single p.1 1) q.1 := by
    rw [toAComplex, lmapDomain_apply, mapDomain_single]
    exact projection_apply_single _ _ _ _ _
  simp only [LinearMap.comp_apply, lsingle_apply]
  rw [hr]
  by_cases hq : q.1 ∈ regionBasis C.alexander (hookRegion s)
  · rw [show q = ⟨q.1, le_of_eq (Eq.symm hq)⟩ from Subtype.ext rfl]
    exact (toAComplex_apply C s _ ⟨q.1, hq⟩).trans
      (projection_apply_single _ _ _ p ⟨q.1, hq⟩)
  · rw [toAComplex_apply_eq_zero C s _ q hq]
    symm
    by_contra hne
    have h1 := (C.mem_support_infinityDifferential (mem_support_iff.2 hne)).1
    have h2 := p.2
    have h3 := q.2
    simp only [regionBasis, hookRegion, aRegion, Set.mem_ofPred_eq, Prod.mk_le_mk]
      at h1 h2 h3 hq
    omega

/-- The summand is the kernel of `U` on `A⁺ₛ`, as the hat complex is that of `CF⁺`. -/
theorem range_toAComplex (C : KnotComplex G) (s : ℤ) :
    LinearMap.range (toAComplex C s) = LinearMap.ker (aComplex C s).U := by
  classical
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    suffices h : (aComplex C s).U ∘ₗ toAComplex C s = 0 from LinearMap.congr_fun h v
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring (Finsupp.ext fun q => ?_)
    simp only [LinearMap.comp_apply, lsingle_apply, toAComplex, lmapDomain_apply,
      mapDomain_single, LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply]
    refine (projection_apply_single _ _ _ _ q).trans ?_
    simp only [infinityShift, lmapDomain_apply, mapDomain_single]
    refine single_eq_of_ne fun e => ?_
    have h2 := p.2
    have h3 := q.2
    simp only [regionBasis, hookRegion, aRegion, Set.mem_ofPred_eq, e] at h2 h3
    omega
  · intro hw
    rw [LinearMap.mem_ker] at hw
    refine ⟨w.comapDomain (fun p => ⟨p.1, le_of_eq (Eq.symm p.2)⟩)
      (fun _ _ _ _ h => Subtype.ext (congrArg (fun r : (aComplex C s).basis => r.1) h)),
      Finsupp.ext fun q => ?_⟩
    by_cases hq : q.1 ∈ regionBasis C.alexander (hookRegion s)
    · rw [show q = ⟨q.1, le_of_eq (Eq.symm hq)⟩ from Subtype.ext rfl]
      exact (toAComplex_apply C s _ ⟨q.1, hq⟩).trans (comapDomain_apply _ _ _ _)
    · rw [toAComplex_apply_eq_zero C s _ q hq]
      have h3 := q.2
      have hmem : (q.1.1, q.1.2 - 1) ∈ (aComplex C s).basis := by
        simp only [regionBasis, hookRegion, aRegion, Set.mem_ofPred_eq] at h3 hq ⊢
        omega
      have := DFunLike.congr_fun hw ⟨_, hmem⟩
      rw [Finsupp.zero_apply, ← Finsupp.sum_single w, map_finsuppSum, Finsupp.sum_apply,
        Finsupp.sum, Finset.sum_eq_single q] at this
      · rw [← smul_single_one q (w q), map_smul, Finsupp.smul_apply] at this
        have hone : ((aComplex C s).U (single q 1)) ⟨_, hmem⟩ = 1 :=
          (projection_apply_single _ _ _ q _).trans (by simp [infinityShift])
        rw [hone] at this
        simpa using this.symm
      · intro r _ hr
        rw [← smul_single_one r (w r), map_smul, Finsupp.smul_apply]
        have : ((aComplex C s).U (single r 1)) ⟨_, hmem⟩ = 0 := by
          refine (projection_apply_single _ _ _ r _).trans ?_
          simp only [infinityShift, lmapDomain_apply, mapDomain_single]
          refine single_eq_of_ne fun e => hr (Subtype.ext ?_)
          rw [Prod.ext_iff] at e ⊢
          simp only at e ⊢
          exact ⟨e.1.symm, by omega⟩
        rw [this, smul_zero]
      · intro h0
        simp [Finsupp.notMem_support_iff.1 h0]

/-- For a label at least every Alexander grading the summand is the column `i = 0`, the hat
complex of the ambient manifold. -/
theorem hatSurgeryHomology_of_le (C : KnotComplex G) (s : ℤ) (hs : ∀ x, C.alexander x ≤ s)
    (hS : Set.OrdConnected {p : ℤ × ℤ | p.1 = 0}) :
    hatSurgeryHomology C s = differentialHomology (region C {p | p.1 = 0} hS).differential := by
  have h : regionBasis C.alexander (hookRegion s) = regionBasis C.alexander {p | p.1 = 0} := by
    ext ⟨x, a⟩
    have := hs x
    simp only [regionBasis, hookRegion, Set.mem_ofPred_eq]
    omega
  exact congrArg
    (fun B => differentialHomology (projection (infinityDifferential C.differential) B B)) h

/-- For a label at most every Alexander grading the summand is the row `j = s`. -/
theorem hatSurgeryHomology_of_ge (C : KnotComplex G) (s : ℤ) (hs : ∀ x, s ≤ C.alexander x)
    (hS : Set.OrdConnected {p : ℤ × ℤ | p.2 = s}) :
    hatSurgeryHomology C s = differentialHomology (region C {p | p.2 = s} hS).differential := by
  have h : regionBasis C.alexander (hookRegion s) = regionBasis C.alexander {p | p.2 = s} := by
    ext ⟨x, a⟩
    have := hs x
    simp only [regionBasis, hookRegion, Set.mem_ofPred_eq]
    omega
  exact congrArg
    (fun B => differentialHomology (projection (infinityDifferential C.differential) B B)) h

theorem mapsTo_ker_U (C : KnotComplex G) (s : ℤ) :
    ∀ v ∈ LinearMap.ker (aComplex C s).U,
      (aComplex C s).differential v ∈ LinearMap.ker (aComplex C s).U := fun v hv => by
  have h := LinearMap.congr_fun (aComplex C s).U_comp_differential v
  simp only [LinearMap.comp_apply, LinearMap.mem_ker.1 hv, map_zero] at h
  exact h

/-- The summand has the homology of the kernel of `U` on `A⁺ₛ`. -/
theorem nonempty_equiv_ker_U (C : KnotComplex G) (s : ℤ) :
    Nonempty (hatSurgeryHomology C s ≃ₗ[ZMod 2]
      differentialHomology (V := ↥(LinearMap.ker (aComplex C s).U))
        ((aComplex C s).differential.restrict (mapsTo_ker_U C s))) :=
  ⟨FloerAnalysis.homologyEquivOfEquiv
    ((LinearEquiv.ofInjective (toAComplex C s) (toAComplex_injective C s)).trans
      (LinearEquiv.ofEq _ _ (range_toAComplex C s)))
    (LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun (toAComplex_differential C s) v))⟩

/-- An arrow from level `(0, 0)` to level `(0, -1)`. -/
def arrow : KnotComplex (Fin 2) where
  differential := linearCombination Poly fun x => if x = 0 then single 1 1 else 0
  maslov := ![0, -1]
  alexander := ![0, -1]
  finite_generator := inferInstance
  differential_sq := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.zero_apply,
      linearCombination_single, one_smul]
    fin_cases x <;> simp
  maslov_differential x y m hm := by
    simp only [linearCombination_single, one_smul] at hm
    fin_cases x <;> fin_cases y <;> simp_all
  alexander_differential x y m hm := by
    simp only [linearCombination_single, one_smul] at hm
    fin_cases x <;> fin_cases y <;> simp_all

/-- The arrow lies in the hook of `s` exactly for `0 ≤ s`: it cancels there and leaves two
classes for negative labels. -/
theorem finrank_arrow (s : ℤ) :
    Module.finrank (ZMod 2) (hatSurgeryHomology arrow s) = if 0 ≤ s then 0 else 2 := by
  have : Finite (regionBasis arrow.alexander (hookRegion s)) :=
    Finite.of_equiv _ (basisEquiv arrow.alexander s)
  have h : Module.finrank (ZMod 2) (hatSurgeryHomology arrow s) +
      2 * Module.finrank (ZMod 2) (LinearMap.range (hookDifferential arrow s)) = 2 := by
    refine Eq.trans (finrank_differentialHomology_add (differential_sq arrow s)) ?_
    rw [← (Finsupp.domLCongr (basisEquiv arrow.alexander s)).finrank_eq,
      Module.finrank_finsupp_self, Fintype.card_fin]
  split_ifs with hs
  · have : Module.finrank (ZMod 2) (LinearMap.range (hookDifferential arrow s)) ≠ 0 := by
      rw [ne_eq, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
      intro h0
      have h1 := differential_apply arrow s 0 1
      simp only [h0, LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply] at h1
      simp [arrow, hs, show (-1 : ℤ) ≤ s by omega] at h1
    omega
  · have : LinearMap.range (hookDifferential arrow s) = ⊥ := by
      rw [LinearMap.range_eq_bot]
      refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring (Finsupp.ext fun q => ?_)
      obtain ⟨x, rfl⟩ := (basisEquiv arrow.alexander s).surjective p
      obtain ⟨y, rfl⟩ := (basisEquiv arrow.alexander s).surjective q
      simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.zero_apply, Finsupp.coe_zero,
        Pi.zero_apply, differential_apply]
      fin_cases x <;> fin_cases y <;> simp [arrow]
      omega
    rw [this, finrank_bot] at h
    omega

end FloerAnalysis.HatSurgeryComplexTests

end
