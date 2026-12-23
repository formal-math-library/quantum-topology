import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.Restriction
import Mathlib.Algebra.DualNumber

open Finsupp SteenrodAlgebra MinimalFreeResolution

namespace SteenrodAlgebra.RestrictionSanity

section general

variable {k : Type*} [CommRing k] {R : Type*} [Ring R] [Algebra k R] {ε : R →ₐ[k] k}
  {𝒜 : ℕ → Submodule k R} (P : MinimalFreeResolution k R ε 𝒜)
  {R' : Type*} [Ring R'] [Algebra k R'] {ε' : R' →ₐ[k] k} {𝒜' : ℕ → Submodule k R'}
  {R'' : Type*} [Ring R''] [Algebra k R''] {ε'' : R'' →ₐ[k] k} {𝒜'' : ℕ → Submodule k R''}

/-- The counit on a class `[r]` is `ε r`. -/
theorem counit_mk (B : Subalgebra k R) (r : R) :
    B.hopfQuotientCounit ε (Submodule.Quotient.mk r) = ε r :=
  rfl

/-- The counit `𝔽 = R//R → k` takes the class `[1]` of the unit to `1`. -/
theorem counit_mk_one :
    (⊤ : Subalgebra k R).hopfQuotientCounit ε (Submodule.Quotient.mk 1) = 1 :=
  map_one ε

/-- The counit inverts the unit `k → 𝔽`: `counit [algebraMap t] = t`. -/
theorem counit_mk_algebraMap (t : k) :
    (⊤ : Subalgebra k R).hopfQuotientCounit ε (Submodule.Quotient.mk (algebraMap k R t)) = t := by
  show ε (algebraMap k R t) = t
  rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

/-- Every element `q` of `𝔽` is the class of `algebraMap (counit q)`. -/
theorem mk_algebraMap_counit (q : (⊤ : Subalgebra k R).HopfQuotient ε) :
    Submodule.Quotient.mk (algebraMap k R ((⊤ : Subalgebra k R).hopfQuotientCounit ε q)) = q := by
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [counit_mk, Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨Algebra.mem_top, by simp⟩

/-- The identity comparison of a resolution with itself. -/
noncomputable def idComparison : P.Comparison P (AlgHom.id k R) where
  comp_aug := AlgHom.comp_id ε
  φ _ := { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  aug_comp _ := rfl
  comm _ _ := rfl

variable {P} {Q : MinimalFreeResolution k R' ε' 𝒜'} {S : MinimalFreeResolution k R'' ε'' 𝒜''}

/-- The composite of comparisons over `f : R' → R` and `f' : R'' → R'`. -/
noncomputable def compComparison {f : R' →ₐ[k] R} {f' : R'' →ₐ[k] R'} (c₁ : P.Comparison Q f)
    (c₂ : Q.Comparison S f') : P.Comparison S (f.comp f') where
  comp_aug := by rw [← AlgHom.comp_assoc, c₁.comp_aug, c₂.comp_aug]
  φ n :=
    { toFun := fun y => c₁.φ n (c₂.φ n y)
      map_add' := fun y z => by simp only [map_add]
      map_smul' := fun r y => by rw [map_smulₛₗ, map_smulₛₗ]; rfl }
  aug_comp y := (c₁.aug_comp (c₂.φ 0 y)).trans (c₂.aug_comp y)
  comm n y := (c₁.comm n (c₂.φ (n + 1) y)).trans (congrArg (c₁.φ n) (c₂.comm n y))

/-- The value of a restriction. -/
theorem restriction_apply {f : R' →ₐ[k] R} (c : P.Comparison Q f) (s : ℕ)
    (x : ({g : ℕ // (g : ℕ∞) < P.rank s} →₀ R) →ₗ[R] (⊤ : Subalgebra k R).HopfQuotient ε)
    (y : {g : ℕ // (g : ℕ∞) < Q.rank s} →₀ R') :
    c.restriction s x y = Submodule.Quotient.mk
      (algebraMap k R' ((⊤ : Subalgebra k R).hopfQuotientCounit ε (x (c.φ s y)))) :=
  rfl

/-- Restriction along the identity comparison is the identity of `Ext^s`. -/
theorem restriction_id (s : ℕ)
    (x : ({g : ℕ // (g : ℕ∞) < P.rank s} →₀ R) →ₗ[R] (⊤ : Subalgebra k R).HopfQuotient ε) :
    (idComparison P).restriction s x = x :=
  LinearMap.ext fun y => mk_algebraMap_counit (x y)

/-- Restriction sends the unit class `0_0` (the augmentation `C_0 → 𝔽`) to the unit class. -/
theorem restriction_aug {f : R' →ₐ[k] R} (c : P.Comparison Q f) :
    c.restriction 0 P.aug = Q.aug :=
  LinearMap.ext fun y => by
    show Submodule.Quotient.mk (algebraMap k R'
      ((⊤ : Subalgebra k R).hopfQuotientCounit ε (P.aug (c.φ 0 y)))) = Q.aug y
    rw [c.aug_comp, mk_algebraMap_counit]

/-- Restriction is functorial: along a composite comparison it is the composite of the
restrictions. -/
theorem restriction_comp {f : R' →ₐ[k] R} {f' : R'' →ₐ[k] R'} (c₁ : P.Comparison Q f)
    (c₂ : Q.Comparison S f') (s : ℕ)
    (x : ({g : ℕ // (g : ℕ∞) < P.rank s} →₀ R) →ₗ[R] (⊤ : Subalgebra k R).HopfQuotient ε) :
    (compComparison c₁ c₂).restriction s x = c₂.restriction s (c₁.restriction s x) :=
  LinearMap.ext fun y => by
    rw [restriction_apply, restriction_apply, restriction_apply, counit_mk_algebraMap]; rfl

end general

/-- The inclusion `E(2) = E(Q₀, Q₁, Q₂) ≤ A(2)` assumed by `ι'` holds. -/
theorem exteriorSubalgebra_le_finiteSubalgebra :
    exteriorSubalgebra 2 2 ≤ finiteSubalgebra 2 2 := by
  have key : ∀ i, i ≤ 2 → milnorPrimitive 2 i ∈ finiteSubalgebra 2 2 := by
    intro i
    induction i with
    | zero => intro _; exact Algebra.subset_adjoin (Set.mem_insert _ _)
    | succ i ih =>
      intro hi
      have hg : powerGenerator 2 i ∈ finiteSubalgebra 2 2 :=
        Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨⟨i, by omega⟩, rfl⟩)
      have hq := ih (by omega)
      exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ hg hq) (Subalgebra.mul_mem _ hq hg)
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  exact key i (Nat.le_of_lt_succ i.isLt)

/-- `ι` sends the unit class `0_0 ∈ Ext_A^{0,0}` to `0_0 ∈ Ext_{A(2)}^{0,0}`. -/
theorem extRestriction_aug {P : MinimalResolution}
    {Q : SubalgebraMinimalResolution (finiteSubalgebra 2 2)}
    (c : P.Comparison Q (finiteSubalgebra 2 2).val) :
    extRestriction c 0 P.aug = Q.aug :=
  restriction_aug c

/-- `ι'` sends the unit class `0_0 ∈ Ext_{A(2)}^{0,0}` to `0_0 ∈ Ext_{E(2)}^{0,0}`. -/
theorem extRestrictionExterior_aug {P : SubalgebraMinimalResolution (finiteSubalgebra 2 2)}
    {Q : SubalgebraMinimalResolution (exteriorSubalgebra 2 2)}
    (c : P.Comparison Q (Subalgebra.inclusion exteriorSubalgebra_le_finiteSubalgebra)) :
    extRestrictionExterior exteriorSubalgebra_le_finiteSubalgebra c 0 P.aug = Q.aug :=
  restriction_aug c

/-- `ι' ∘ ι : Ext_A → Ext_{E(2)}` is the restriction along the composite `E(2) ⊂ A(2) ⊂ A`. -/
theorem extRestrictionExterior_comp_extRestriction {P : MinimalResolution}
    {Q : SubalgebraMinimalResolution (finiteSubalgebra 2 2)}
    {S : SubalgebraMinimalResolution (exteriorSubalgebra 2 2)}
    (c₁ : P.Comparison Q (finiteSubalgebra 2 2).val)
    (c₂ : Q.Comparison S (Subalgebra.inclusion exteriorSubalgebra_le_finiteSubalgebra)) (s : ℕ)
    (x : ({g : ℕ // (g : ℕ∞) < P.rank s} →₀ SteenrodAlgebra 2) →ₗ[SteenrodAlgebra 2]
      (⊤ : Subalgebra (ZMod 2) (SteenrodAlgebra 2)).HopfQuotient (augmentation 2)) :
    extRestrictionExterior exteriorSubalgebra_le_finiteSubalgebra c₂ s (extRestriction c₁ s x) =
      (compComparison c₁ c₂).restriction s x :=
  (restriction_comp c₁ c₂ s x).symm

section deltaClasses

variable {R : Type*} [Ring R] [Algebra (ZMod 2) R] {ε : R →ₐ[ZMod 2] ZMod 2}
  {𝒜 : ℕ → Submodule (ZMod 2) R}

/-- `ε` vanishes on the augmentation ideal `R·ker ε`. -/
theorem aug_ideal_apply {r : R} (hr : r ∈ (⊤ : Subalgebra (ZMod 2) R).hopfQuotientIdeal ε) :
    ε r = 0 := by
  induction hr using Submodule.span_induction with
  | mem x hx => exact hx.2
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

/-- `[1] ≠ 0` in `𝔽 = R//R`. -/
theorem mk_one_ne_zero :
    (Submodule.Quotient.mk 1 : (⊤ : Subalgebra (ZMod 2) R).HopfQuotient ε) ≠ 0 := by
  intro h
  have := aug_ideal_apply ((Submodule.Quotient.mk_eq_zero _).mp h)
  simp at this

/-- `s_g` is `[1]` on `s*_g` and `0` on every other generator. -/
theorem dualCocycle_single (P : MinimalFreeResolution (ZMod 2) R ε 𝒜) (s g : ℕ)
    (x : {g : ℕ // (g : ℕ∞) < P.rank s}) :
    P.dualCocycle s g (single x 1) = if (x : ℕ) = g then Submodule.Quotient.mk 1 else 0 := by
  by_cases h : (g : ℕ∞) < P.rank s
  · simp only [MinimalFreeResolution.dualCocycle, dif_pos h, LinearMap.comp_apply,
      Finsupp.lapply_apply, Submodule.mkQ_apply, Finsupp.single_apply, Subtype.ext_iff]
    split_ifs <;> simp
  · have hx : (x : ℕ) ≠ g := fun hx => h (hx ▸ x.2)
    simp [MinimalFreeResolution.dualCocycle, h, hx]

end deltaClasses

variable (Q : SubalgebraMinimalResolution (finiteSubalgebra 2 2))

/-- Cocycles over `A(2)` have exponent `2`. -/
theorem self_add_self (L : type_of% (Q.dualCocycle 7 0)) : L + L = 0 := by
  have h2 : (2 : finiteSubalgebra 2 2) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) (finiteSubalgebra 2 2)) 2,
      show (OfNat.ofNat 2 : ZMod 2) = 0 by decide, map_zero]
  refine LinearMap.ext fun y => ?_
  rw [LinearMap.add_apply, ← two_smul (finiteSubalgebra 2 2) (L y), h2, zero_smul,
    LinearMap.zero_apply]

/-- The normalisation of the degree-`39` basis of `C_7` assumed by `ExtA2.delta`. -/
abbrev DeltaBasis : Prop :=
  (∃ h : ((11 : ℕ) : ℕ∞) < Q.rank 7, Q.deg 7 ⟨11, h⟩ = 39) ∧
    ∀ xl : Q.CocycleLift 7 (Q.dualCocycle 7 11),
      Q.yonedaProduct (Q.dualCocycle 1 0) xl ≠ 0 ∧ Q.yonedaProduct (Q.dualCocycle 1 1) xl ≠ 0

/-- `δ` is `7_11`: it takes the value `1` on the generator `7*_11` and `0` on `7*_12`. -/
theorem delta_apply_generator (hQ : DeltaBasis Q) (h11 : ((11 : ℕ) : ℕ∞) < Q.rank 7)
    (h12 : ((12 : ℕ) : ℕ∞) < Q.rank 7) :
    ExtA2.delta Q hQ (single ⟨11, h11⟩ 1) = Submodule.Quotient.mk 1 ∧
      ExtA2.delta Q hQ (single ⟨12, h12⟩ 1) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [ExtA2.delta, dualCocycle_single]; exact if_pos rfl
  · rw [ExtA2.delta, dualCocycle_single]; exact if_neg (by simp)

/-- With the source's identification `αg = 7_11 + 7_12`, the class `δ' = δ + αg` is `7_12`. -/
theorem deltaPrime_eq_of_alphaG (hQ : DeltaBasis Q) {i j : ℕ}
    (hi : ∃ h : (i : ℕ∞) < Q.rank 3, Q.deg 3 ⟨i, h⟩ = 15)
    (hj : ∃ h : (j : ℕ∞) < Q.rank 4, Q.deg 4 ⟨j, h⟩ = 24)
    (gl : Q.CocycleLift 4 (Q.dualCocycle 4 j))
    (h : Q.yonedaProduct (Q.dualCocycle 3 i) gl = Q.dualCocycle 7 11 + Q.dualCocycle 7 12) :
    ExtA2.deltaPrime Q hQ hi hj gl = Q.dualCocycle 7 12 := by
  rw [ExtA2.deltaPrime, ExtA2.delta, h, ← add_assoc, self_add_self, zero_add]

/-- With `αg = 7_11 + 7_12` and at least `13` generators in `C_7`, `δ' ≠ δ`. -/
theorem deltaPrime_ne_delta (hQ : DeltaBasis Q) {i j : ℕ}
    (hi : ∃ h : (i : ℕ∞) < Q.rank 3, Q.deg 3 ⟨i, h⟩ = 15)
    (hj : ∃ h : (j : ℕ∞) < Q.rank 4, Q.deg 4 ⟨j, h⟩ = 24)
    (gl : Q.CocycleLift 4 (Q.dualCocycle 4 j))
    (h : Q.yonedaProduct (Q.dualCocycle 3 i) gl = Q.dualCocycle 7 11 + Q.dualCocycle 7 12)
    (h11 : ((11 : ℕ) : ℕ∞) < Q.rank 7) (h12 : ((12 : ℕ) : ℕ∞) < Q.rank 7) :
    ExtA2.deltaPrime Q hQ hi hj gl ≠ ExtA2.delta Q hQ := by
  intro heq
  rw [deltaPrime_eq_of_alphaG Q hQ hi hj gl h] at heq
  have h1 := (delta_apply_generator Q hQ h11 h12).1
  have h0 : Q.dualCocycle 7 12 (single ⟨11, h11⟩ 1) = 0 := by
    rw [dualCocycle_single]; exact if_neg (by simp)
  rw [← heq, h0] at h1
  exact mk_one_ne_zero h1.symm

/-- The dual numbers `𝔽₂[ε]/(ε²)`. -/
abbrev DualF2 : Type := DualNumber (ZMod 2)

/-- The augmentation `𝔽₂[ε] → 𝔽₂`, `ε ↦ 0`. -/
noncomputable abbrev dualAug : DualF2 →ₐ[ZMod 2] ZMod 2 :=
  TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)

/-- The grading of `𝔽₂[ε]` with `ε` in degree `1`: degree `n` is spanned by `εⁿ`. -/
def dualGrading (n : ℕ) : Submodule (ZMod 2) DualF2 :=
  Submodule.span (ZMod 2) {DualNumber.eps ^ n}

/-- The only generator index below `1` is `0`. -/
theorem eq_zero_of_lt_one' (g : {g : ℕ // (g : ℕ∞) < 1}) :
    g = ⟨0, by simp⟩ :=
  Subtype.ext (by have := g.2; exact_mod_cast Order.lt_one_iff.1 this)

/-- An element of `𝔽₂[ε]` with vanishing augmentation is a multiple of `ε`. -/
theorem dual_eq_eps_mul_of_fst_eq_zero {a : DualF2} (h : a.fst = 0) :
    a = DualNumber.eps * TrivSqZeroExt.inl a.snd :=
  TrivSqZeroExt.ext (by simp [h]) (by simp)

/-- `ε·a = 0` in `𝔽₂[ε]` iff the augmentation of `a` vanishes. -/
theorem dual_eps_mul_eq_zero_iff (a : DualF2) : DualNumber.eps * a = 0 ↔ a.fst = 0 := by
  constructor
  · intro h
    simpa [DualNumber.snd_mul] using congrArg TrivSqZeroExt.snd h
  · intro h
    exact TrivSqZeroExt.ext (by simp) (by simp [h])

/-- The boundary `C_{s+1} = D → D = C_s`, multiplication by `ε`. -/
noncomputable def dualD : ({g : ℕ // (g : ℕ∞) < 1} →₀ DualF2) →ₗ[DualF2]
    ({g : ℕ // (g : ℕ∞) < 1} →₀ DualF2) :=
  (DualNumber.eps : DualF2) • LinearMap.id

/-- The augmentation `C_0 = D → D//D = 𝔽₂`. -/
noncomputable def dualAug0 : ({g : ℕ // (g : ℕ∞) < 1} →₀ DualF2) →ₗ[DualF2]
    (⊤ : Subalgebra (ZMod 2) DualF2).HopfQuotient dualAug :=
  Submodule.mkQ _ ∘ₗ Finsupp.lapply ⟨0, by simp⟩

/-- The image of `ε·` is the set of chains with vanishing augmentation. -/
theorem mem_range_dualD (x : {g : ℕ // (g : ℕ∞) < 1} →₀ DualF2) :
    x ∈ LinearMap.range dualD ↔ (x ⟨0, by simp⟩).fst = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    simp [dualD]
  · intro h
    refine ⟨Finsupp.single ⟨0, by simp⟩ (TrivSqZeroExt.inl (x ⟨0, by simp⟩).snd), ?_⟩
    refine Finsupp.ext fun g => ?_
    rw [eq_zero_of_lt_one' g]
    simp only [dualD, LinearMap.smul_apply, LinearMap.id_apply, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul]
    exact (dual_eq_eps_mul_of_fst_eq_zero h).symm

/-- The kernel of `ε·` is the set of chains with vanishing augmentation. -/
theorem mem_ker_dualD (x : {g : ℕ // (g : ℕ∞) < 1} →₀ DualF2) :
    x ∈ LinearMap.ker dualD ↔ (x ⟨0, by simp⟩).fst = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have := DFunLike.congr_fun h ⟨0, by simp⟩
    simp only [dualD, LinearMap.smul_apply, LinearMap.id_apply, Finsupp.smul_apply,
      smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at this
    exact (dual_eps_mul_eq_zero_iff _).1 this
  · intro h
    refine Finsupp.ext fun g => ?_
    rw [eq_zero_of_lt_one' g]
    simp only [dualD, LinearMap.smul_apply, LinearMap.id_apply, Finsupp.smul_apply,
      smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply]
    exact (dual_eps_mul_eq_zero_iff _).2 h

/-- The kernel of `D → 𝔽₂` is the set of chains with vanishing augmentation. -/
theorem mem_ker_dualAug0 (x : {g : ℕ // (g : ℕ∞) < 1} →₀ DualF2) :
    x ∈ LinearMap.ker dualAug0 ↔ (x ⟨0, by simp⟩).fst = 0 := by
  rw [LinearMap.mem_ker, dualAug0, LinearMap.comp_apply, Finsupp.lapply_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨aug_ideal_apply, fun h => Submodule.subset_span ⟨Algebra.mem_top, h⟩⟩

/-- The minimal free resolution `⋯ → D → D → D → 𝔽₂` over the dual numbers
`D = 𝔽₂[ε]/(ε²)`, every boundary multiplication by `ε`, `C_s = D{s*_0}` in internal degree `s`;
so `Ext_D(𝔽₂, 𝔽₂) = 𝔽₂[h₀]` with `h₀ = 1_0`. -/
noncomputable def dualResolution :
    MinimalFreeResolution (ZMod 2) DualF2 dualAug dualGrading where
  rank _ := 1
  deg s _ := s
  deg_mono _ _ _ _ := le_rfl
  d _ := dualD
  aug := dualAug0
  aug_surjective q := by
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ q
    exact ⟨Finsupp.single ⟨0, by simp⟩ a, by simp [dualAug0]⟩
  ker_aug := by
    ext x
    rw [mem_ker_dualAug0, mem_range_dualD]
  exact _ := by
    ext x
    rw [mem_ker_dualD, mem_range_dualD]
  homogeneous s x y := by
    refine Or.inr ⟨Nat.le_succ s, ?_⟩
    show (dualD (Finsupp.single x (1 : DualF2))) y ∈ dualGrading (s + 1 - s)
    rw [eq_zero_of_lt_one' x, eq_zero_of_lt_one' y, Nat.add_sub_cancel_left]
    simpa only [dualD, dualGrading, LinearMap.smul_apply, LinearMap.id_apply,
      Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, pow_one] using
      Submodule.mem_span_singleton_self (R := ZMod 2) (DualNumber.eps : DualF2)
  aug_homogeneous _ := Or.inr rfl
  minimal s φ := by
    refine LinearMap.ext fun y => ?_
    rw [LinearMap.comp_apply, LinearMap.zero_apply]
    show φ ((DualNumber.eps : DualF2) • y) = 0
    rw [map_smul]
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (φ y)
    rw [← ha, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨Algebra.mem_top, by simp⟩

/-- The ranks of the resolution of `𝔽₂` over itself: `1` in degree `0`, else `0`. -/
def pointRank : ℕ → ℕ∞
  | 0 => 1
  | _ + 1 => 0

/-- The generator `0*_0` of the resolution of `𝔽₂` over itself exists. -/
theorem zero_lt_pointRank : ((0 : ℕ) : ℕ∞) < pointRank 0 := by
  simp [pointRank]

/-- The minimal resolution `0 → 𝔽₂ → 𝔽₂` of `𝔽₂` over the ground field `𝔽₂`. -/
noncomputable def pointResolution :
    MinimalFreeResolution (ZMod 2) (ZMod 2) (AlgHom.id (ZMod 2) (ZMod 2))
      (fun n => if n = 0 then ⊤ else ⊥) where
  rank := pointRank
  deg _ _ := 0
  deg_mono _ _ _ _ := le_rfl
  d _ := 0
  aug := Submodule.mkQ _ ∘ₗ Finsupp.lapply ⟨0, by simp [pointRank]⟩
  aug_surjective q := by
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ q
    exact ⟨Finsupp.single ⟨0, by simp [pointRank]⟩ a, by simp⟩
  ker_aug := by
    rw [LinearMap.range_zero, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Finsupp.lapply_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.mem_bot]
    refine Finsupp.ext fun g => ?_
    rw [eq_zero_of_lt_one' g]
    exact aug_ideal_apply hx
  exact s := by
    have : IsEmpty {g : ℕ // (g : ℕ∞) < pointRank (s + 1)} :=
      ⟨fun g => by simpa [pointRank] using g.2⟩
    ext x
    simp [Subsingleton.elim x 0]
  homogeneous _ _ _ := Or.inl rfl
  aug_homogeneous _ := Or.inr rfl
  minimal _ φ := LinearMap.comp_zero φ

/-- The unit map `𝔽₂ → 𝔽₂[ε]`. -/
noncomputable abbrev dualUnit : ZMod 2 →ₐ[ZMod 2] DualF2 :=
  Algebra.ofId (ZMod 2) DualF2

/-- `φ_0 : 𝔽₂ → D`, the unit map on the single generator `0*_0`. -/
noncomputable def dualUnitPhiZero :
    ({g : ℕ // (g : ℕ∞) < 1} →₀ ZMod 2) →ₛₗ[(dualUnit : ZMod 2 →+* DualF2)]
      ({g : ℕ // (g : ℕ∞) < 1} →₀ DualF2) where
  toFun c := Finsupp.mapRange (algebraMap (ZMod 2) DualF2) (map_zero _) c
  map_add' a b := Finsupp.mapRange_add (map_add _) a b
  map_smul' r c := Finsupp.ext fun g => map_mul (algebraMap (ZMod 2) DualF2) r (c g)

/-- The components `φ_n` of the comparison along the unit map; `φ_n = 0` for `n > 0`. -/
noncomputable def dualUnitPhi : (n : ℕ) →
    ({g : ℕ // (g : ℕ∞) < pointRank n} →₀ ZMod 2) →ₛₗ[(dualUnit : ZMod 2 →+* DualF2)]
      ({g : ℕ // (g : ℕ∞) < 1} →₀ DualF2)
  | 0 => dualUnitPhiZero
  | _ + 1 => 0

/-- A comparison chain map along the unit map `𝔽₂ → D = 𝔽₂[ε]/(ε²)` of augmented algebras, from
the resolution `𝔽₂` of `𝔽₂` over `𝔽₂` to the infinite minimal resolution `⋯ →ε D →ε D → 𝔽₂`
over `D`: `φ_0` is the unit map `𝔽₂ → D` on `0*_0`, the higher `φ_n` are zero. Restriction
along it is `Ext_D(𝔽₂, 𝔽₂) = 𝔽₂[h₀] → Ext_{𝔽₂}(𝔽₂, 𝔽₂) = 𝔽₂`.
Catalogue: ht-con-restriction-homomorphism-induced-by-the-unit-map. -/
noncomputable def dualUnitComparison : dualResolution.Comparison pointResolution dualUnit where
  comp_aug := AlgHom.ext fun r => by simp [dualAug]
  φ := dualUnitPhi
  aug_comp c := by
    show dualAug (algebraMap (ZMod 2) DualF2 (c ⟨0, zero_lt_pointRank⟩)) =
      c ⟨0, zero_lt_pointRank⟩
    simp [dualAug]
  comm n c := by
    show dualD ((0 : _ →ₛₗ[(dualUnit : ZMod 2 →+* DualF2)] _) c) =
      dualUnitPhi n ((0 : _ →ₗ[ZMod 2] _) c)
    rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, map_zero]

/-- The comparison `dualUnitComparison` is not the zero chain map: `φ_0` sends the generator
`0*_0` over `𝔽₂` to the generator `0*_0` over `D`.
Catalogue: ht-con-restriction-homomorphism-induced-by-the-unit-map. -/
theorem dualUnitComparison_phi_zero :
    dualUnitComparison.φ 0 (Finsupp.single ⟨0, zero_lt_pointRank⟩ 1) =
      Finsupp.single (⟨0, by simp⟩ : {g : ℕ // (g : ℕ∞) < 1}) 1 := by
  show Finsupp.mapRange (algebraMap (ZMod 2) DualF2) (map_zero _)
    (Finsupp.single (⟨0, zero_lt_pointRank⟩ : {g : ℕ // (g : ℕ∞) < pointRank 0})
      (1 : ZMod 2)) = _
  exact Finsupp.mapRange_single.trans (congrArg _ (map_one _))

end SteenrodAlgebra.RestrictionSanity
