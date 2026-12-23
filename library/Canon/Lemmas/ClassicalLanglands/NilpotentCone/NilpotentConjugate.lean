/-
Nilpotent elements of a reductive Lie algebra are conjugate into a fixed nilradical.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.CartanConjugate
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.SemisimplePart
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.TraceForm
import Canon.Lemmas.Lie.ReductiveDecomposition
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Localization.Integer

/-!
# Conjugates of nilpotent elements

Let `L` be a Lie algebra whose radical is its centre, `t` a root-spanned subspace with integral
roots in some basis, and let a group act by automorphisms realising exponentials.  A nilpotent
element `e` of the derived algebra is an eigenvector of eigenvalue `2` of a semisimple element,
which can be moved into `t`; replacing that element by an integral one, `e` is conjugate into the
span of the root vectors that are positive on some regular integral element of `t`.

In any module of `L`, an element of the sum of the positive integral eigenspaces of the bracket
with a fixed element acts nilpotently.

## Main results

* `LieAlgebra.IsRootSpanned.exists_conj_mem_span`: into the eigenspace of eigenvalue `2`.
* `LieAlgebra.IsRootSpanned.exists_conj_mem`: into a fixed subspace of positive root vectors.
* `LieModule.isNilpotent_toEnd_of_mem_iSup_pos`: positive weights act nilpotently.
-/

open Module

namespace LieModule

attribute [local instance 100] LieRing.ofAssociativeRing

/-- An element of the sum of the eigenspaces of positive integral eigenvalue of the bracket with
`h` acts nilpotently in every finite-dimensional module. -/
theorem isNilpotent_toEnd_of_mem_iSup_pos (K : Type*) {L M : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [LieRingModule L M] [LieModule K L M] (h : L) {y : L}
    (hy : y ∈ ⨆ (z : ℤ) (_ : 0 < z), (LieAlgebra.ad K L h).maxGenEigenspace (z : K)) :
    _root_.IsNilpotent (toEnd K L M y) := by
  set f := toEnd K L M h
  let U : K → ℕ → Submodule K M := fun a N =>
    ⨆ (z : ℤ) (_ : (N : ℤ) ≤ z), f.maxGenEigenspace (a + z)
  have hstep : ∀ (a : K) (N : ℕ), ∀ v ∈ U a N, ⁅y, v⁆ ∈ U a (N + 1) := by
    intro a N v hv
    induction hy using Submodule.iSup_induction' with
    | mem z w hw =>
      induction hw using Submodule.iSup_induction' with
      | mem hz w hw =>
        induction hv using Submodule.iSup_induction' with
        | mem z' u hu =>
          induction hu using Submodule.iSup_induction' with
          | mem hz' u hu =>
            have := lie_mem_maxGenEigenspace_toEnd hw hu
            rw [show (z : K) + (a + z') = a + ((z + z' : ℤ) : K) by push_cast; ring] at this
            exact Submodule.mem_iSup_of_mem (z + z')
              (Submodule.mem_iSup_of_mem (by push_cast; omega) this)
          | zero => simp
          | add _ _ _ _ h₁ h₂ => rw [lie_add]; exact add_mem h₁ h₂
        | zero => simp
        | add _ _ _ _ h₁ h₂ => rw [lie_add]; exact add_mem h₁ h₂
      | zero => simp
      | add _ _ _ _ h₁ h₂ => rw [add_lie]; exact add_mem h₁ h₂
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [add_lie]; exact add_mem h₁ h₂
  have hpow : ∀ (a : K) (N : ℕ), ∀ v ∈ f.maxGenEigenspace a,
      (toEnd K L M y ^ N) v ∈ U a N := by
    intro a N v hv
    induction N with
    | zero =>
      exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simp) (by simpa using hv))
    | succ N ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact hstep a N _ ih
  obtain ⟨B, hB⟩ : BddAbove ((Int.cast : ℤ → K) ⁻¹'
      Set.image2 (fun b a => b - a) {b | f.HasEigenvalue b} {a | f.HasEigenvalue a}) :=
    (((Module.End.finite_hasEigenvalue f).image2 _ (Module.End.finite_hasEigenvalue f)).preimage
      Int.cast_injective.injOn).bddAbove
  have hzero : ∀ b, ¬ f.HasEigenvalue b → f.maxGenEigenspace b = ⊥ := fun b hb => by
    by_contra hne
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hv
    exact hb (Module.End.hasEigenvalue_of_hasGenEigenvalue
      (k := n) fun h0 => hv0 ((Submodule.mem_bot K).1 (h0 ▸ Module.End.mem_genEigenspace_nat.2 hn)))
  refine ⟨B.toNat + 1, LinearMap.ext fun v => ?_⟩
  have hv : v ∈ ⨆ a, f.maxGenEigenspace a := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top]; exact Submodule.mem_top
  rw [LinearMap.zero_apply]
  induction hv using Submodule.iSup_induction' with
  | mem a v hv =>
    by_cases ha : f.HasEigenvalue a
    · have hbot : U a (B.toNat + 1) = ⊥ := by
        refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
        induction hw using Submodule.iSup_induction' with
        | mem z w hw =>
          induction hw using Submodule.iSup_induction' with
          | mem hz w hw =>
            rw [hzero _ fun hb => ?_, Submodule.mem_bot] at hw
            · exact hw
            · have := hB (show z ∈ _ from ⟨a + z, hb, a, ha, by ring⟩)
              omega
          | zero => rfl
          | add _ _ _ _ h₁ h₂ => rw [h₁, h₂, add_zero]
        | zero => rfl
        | add _ _ _ _ h₁ h₂ => rw [h₁, h₂, add_zero]
      exact (Submodule.mem_bot K).1 (hbot ▸ hpow a _ v hv)
    · rw [hzero a ha, Submodule.mem_bot] at hv
      rw [hv, map_zero]
  | zero => rw [map_zero]
  | add _ _ _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]

end LieModule

namespace LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {c : Submodule K L} {m : ℕ}
  {e : Fin m → L} {α : Fin m → Dual K c}

/-- An eigenvector of nonzero eigenvalue of the bracket with an element of the subspace is a
combination of the root vectors with that value. -/
theorem IsRootSpanned.mem_span_of_lie_eq_smul (hc : IsRootSpanned c e α) {h : c} {a : K}
    (ha : a ≠ 0) {y : L} (hy : ⁅(h : L), y⁆ = a • y) :
    y ∈ Submodule.span K (e '' {l | α l h = a}) := by
  set f := ad K L (h : L)
  have he : ∀ l, e l ∈ Module.End.eigenspace f (α l h) := fun l =>
    Module.End.mem_eigenspace_iff.2 (hc.lie_eq h l)
  have hspan : y ∈ Submodule.span K (Set.range e) := by
    obtain ⟨u, hu, h₀, hh₀, hyu⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := y))
    have hfu : f u ∈ Submodule.span K (Set.range e) := by
      have : Submodule.span K (Set.range e) ≤ (Submodule.span K (Set.range e)).comap f := by
        rw [Submodule.span_le, Set.range_subset_iff]
        exact fun l => by
          simpa [f, hc.lie_eq] using Submodule.smul_mem _ (α l h) (Submodule.subset_span (Set.mem_range_self l))
      exact this hu
    have : a • y = f u := by
      rw [← hy, ← hyu, lie_add, hc.lie_eq_zero h ⟨h₀, hh₀⟩, add_zero]
      rfl
    rw [← inv_smul_smul₀ ha y, this]
    exact Submodule.smul_mem _ _ hfu
  rw [show Set.range e = e '' {l | α l h = a} ∪ e '' {l | α l h ≠ a} by
    rw [← Set.image_union, ← Set.image_univ]
    congr 1
    ext l
    simp [em], Submodule.span_union, Submodule.mem_sup] at hspan
  obtain ⟨u, hu, u', hu', hyu⟩ := hspan
  have hua : u ∈ Module.End.eigenspace f a := by
    refine Submodule.span_le.2 ?_ hu
    rintro _ ⟨l, hl, rfl⟩
    exact (show α l h = a from hl) ▸ he l
  have hu'a : u' ∈ Module.End.eigenspace f a := by
    rw [show u' = y - u by rw [← hyu, add_sub_cancel_left]]
    exact sub_mem (Module.End.mem_eigenspace_iff.2 hy) hua
  have hle : Submodule.span K (e '' {l | α l h ≠ a}) ≤
      ⨆ (b : K) (_ : b ≠ a), Module.End.eigenspace f b := by
    rw [Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    exact Submodule.mem_iSup_of_mem (α l h) (Submodule.mem_iSup_of_mem hl (he l))
  rw [← hyu, Submodule.disjoint_def.1 (Module.End.eigenspaces_iSupIndep f a) u' hu'a (hle hu'),
    add_zero]
  exact hu

/-- An abelian subspace that spans with common eigenvectors, none killed by it, is root-spanned. -/
theorem IsRootSpanned.exists_roots (hab : ∀ h h' : c, ⁅(h : L), (h' : L)⁆ = 0)
    (hne : ∀ l, ∃ h : c, ⁅(h : L), e l⁆ ≠ 0)
    (heig : ∀ (h : c) l, ∃ a : K, ⁅(h : L), e l⁆ = a • e l)
    (hsup : Submodule.span K (Set.range e) ⊔ c = ⊤) : ∃ α, IsRootSpanned c e α := by
  have hone : ∀ l, ∃ φ : Dual K L, φ (e l) = 1 := fun l => by
    obtain ⟨h, hh⟩ := hne l
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero K
      (fun h0 => hh (by rw [h0, lie_zero]) : e l ≠ 0)
    exact ⟨(φ (e l))⁻¹ • φ, by simp [hφ]⟩
  choose φ hφ using hone
  let α : Fin m → Dual K c := fun l =>
    φ l ∘ₗ (ad K L).toLinearMap.flip (e l) ∘ₗ c.subtype
  have hlie : ∀ (h : c) l, ⁅(h : L), e l⁆ = α l h • e l := fun h l => by
    obtain ⟨a, ha⟩ := heig h l
    rw [show α l h = φ l ⁅(h : L), e l⁆ from rfl, ha, map_smul, hφ, smul_eq_mul, mul_one]
  refine ⟨α, hlie, hab, fun l h0 => ?_, hsup⟩
  obtain ⟨h, hh⟩ := hne l
  exact hh (by rw [hlie, h0, LinearMap.zero_apply, zero_smul])

variable [CharZero K] [IsAlgClosed K] [FiniteDimensional K L]

/-- A semisimple element of the derived algebra of a Lie algebra whose radical is its centre
lies in a root-spanned subspace. -/
theorem exists_isRootSpanned_mem (hrad : radical K L = center K L)
    {s : derivedSeries K L 1} (hs : (ad K (derivedSeries K L 1) s).IsSemisimple) :
    ∃ (c : Submodule K L) (m : ℕ) (e : Fin m → L) (α : Fin m → Dual K c),
      IsRootSpanned c e α ∧ (s : L) ∈ c := by
  have : HasTrivialRadical K (derivedSeries K L 1) :=
    hasTrivialRadical_derivedSeries_of_radical_eq_center hrad
  have hcompl := isCompl_center_derivedSeries_of_radical_eq_center hrad
  obtain ⟨C, hC, hsC⟩ := exists_isCartanSubalgebra_mem_of_isSemisimple hs
  let i : derivedSeries K L 1 →ₗ[K] L := (derivedSeries K L 1).toSubmodule.subtype
  let S : Set (derivedSeries K L 1) :=
    {x | x ≠ 0 ∧ ∃ χ : C → K, χ ≠ 0 ∧ x ∈ rootSpace C χ}
  obtain ⟨v, hvS, hv, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K S
  have hcen : ∀ z ∈ center K L, ∀ y : L, ⁅z, y⁆ = 0 := fun z hz y => by
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule K L L z).1 hz y, neg_zero]
  have hmem : ∀ h : ((center K L).toSubmodule ⊔ C.toSubmodule.map i : Submodule K L),
      ∃ z ∈ center K L, ∃ y : C, (h : L) = z + i y := fun h => by
    obtain ⟨z, hz, _, ⟨y, hy, rfl⟩, hzy⟩ := Submodule.mem_sup.1 h.2
    exact ⟨z, hz, ⟨y, hy⟩, hzy.symm⟩
  have hlie : ∀ {χ : C → K} {x : derivedSeries K L 1}, x ∈ rootSpace C χ → ∀ y : C,
      ⁅(i y : L), i x⁆ = χ y • i x := fun hx y => by
    exact (congrArg i (IsKilling.lie_eq_smul_of_mem_rootSpace hx y)).trans (map_smul i _ _)
  refine ⟨(center K L).toSubmodule ⊔ C.toSubmodule.map i, _, i ∘ v, ?_⟩
  have hex := IsRootSpanned.exists_roots (c := (center K L).toSubmodule ⊔ C.toSubmodule.map i)
    (e := i ∘ v) ?_ ?_ ?_ ?_
  · obtain ⟨α, hα⟩ := hex
    exact ⟨α, hα, Submodule.mem_sup_right ⟨s, hsC, rfl⟩⟩
  · intro h h'
    obtain ⟨z, hz, y, hy⟩ := hmem h
    obtain ⟨z', hz', y', hy'⟩ := hmem h'
    have habel : ⁅(y : derivedSeries K L 1), (y' : derivedSeries K L 1)⁆ = 0 :=
      congrArg Subtype.val (trivial_lie_zero C C y y')
    rw [hy, hy', add_lie, hcen z hz, zero_add, lie_add, ← lie_skew (i y) z', hcen z' hz', neg_zero,
      zero_add]
    exact congrArg i habel
  · intro l
    obtain ⟨hne, χ, hχ, hx⟩ := hvS l
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hχ
    refine ⟨⟨i y, Submodule.mem_sup_right ⟨y, y.2, rfl⟩⟩, ?_⟩
    change ⁅i y, i (v l)⁆ ≠ 0
    rw [hlie hx y]
    exact smul_ne_zero hy fun h0 => hne (Subtype.ext h0)
  · intro h l
    obtain ⟨z, hz, y, hy⟩ := hmem h
    obtain ⟨-, χ, -, hx⟩ := hvS l
    exact ⟨χ y, by rw [hy, add_lie, hcen z hz, zero_add]; exact hlie hx y⟩
  · rw [eq_top_iff, ← LieSubmodule.top_toSubmodule (R := K) (L := L), ← hcompl.sup_eq_top,
      LieSubmodule.sup_toSubmodule, sup_le_iff]
    refine ⟨le_sup_of_le_right le_sup_left, ?_⟩
    have htop : (⊤ : Submodule K (derivedSeries K L 1)) ≤ Submodule.span K S ⊔ C.toSubmodule := by
      rw [← LieSubmodule.top_toSubmodule (R := K) (L := C),
        ← LieModule.iSup_genWeightSpace_eq_top' K C (derivedSeries K L 1),
        LieSubmodule.iSup_toSubmodule, iSup_le_iff]
      intro χ
      by_cases h0 : (χ : C → K) = 0
      · refine le_sup_of_le_right fun x hx => ?_
        have : x ∈ rootSpace C (0 : C → K) := h0 ▸ hx
        rwa [rootSpace_zero_eq, LieSubalgebra.mem_toLieSubmodule] at this
      · refine le_sup_of_le_left fun x hx => ?_
        rcases eq_or_ne x 0 with rfl | hx0
        · exact zero_mem _
        · exact Submodule.subset_span ⟨hx0, χ, h0, hx⟩
    intro x hx
    have := Submodule.mem_map_of_mem (f := i) (htop (Submodule.mem_top (x := ⟨x, hx⟩)))
    rw [Submodule.map_sup, ← hv, Submodule.map_span, ← Set.range_comp] at this
    exact (sup_le_sup_left le_sup_right _ : Submodule.span K _ ⊔ C.toSubmodule.map i ≤
      Submodule.span K _ ⊔ ((center K L).toSubmodule ⊔ C.toSubmodule.map i)) this

variable {Γ : Type*} [Group Γ] {ρ : Representation K Γ L}

/-- A nilpotent element of the derived algebra is conjugate into the root vectors of value `2` at
an element of a root-spanned subspace. -/
theorem IsRootSpanned.exists_conj_mem_span (hexp : HasExponentials ρ)
    (hρ : ∀ g x y, ρ g ⁅x, y⁆ = ⁅ρ g x, ρ g y⁆) (hrad : radical K L = center K L)
    (hc : IsRootSpanned c e α) {y : L} (hy : y ∈ derivedSeries K L 1)
    (hnil : IsNilpotent (ad K L y)) :
    ∃ g, ∃ s : c, ρ g y ∈ Submodule.span K (e '' {l | α l s = 2}) := by
  have : HasTrivialRadical K (derivedSeries K L 1) :=
    hasTrivialRadical_derivedSeries_of_radical_eq_center hrad
  have hnil' : IsNilpotent (ad K (derivedSeries K L 1) ⟨y, hy⟩) := by
    obtain ⟨n, hn⟩ := hnil
    refine ⟨n, LinearMap.ext fun x => Subtype.ext ?_⟩
    have hit : ∀ n, (((ad K (derivedSeries K L 1) ⟨y, hy⟩) ^ n) x : L) = (ad K L y ^ n) (x : L) :=
      fun n => by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
          rfl
    rw [hit, hn, LinearMap.zero_apply, LinearMap.zero_apply]
    rfl
  obtain ⟨f, hf⟩ := LieModule.exists_lie_lie_eq_two_smul K
    (M := derivedSeries K L 1) (IsKilling.killingForm_nondegenerate K _) hnil'
  obtain ⟨s, hs, hse⟩ := exists_isSemisimple_lie_eq_smul hf
  obtain ⟨c', m', e', α', hc', hsc⟩ := exists_isRootSpanned_mem hrad hs
  obtain ⟨g, hg⟩ := hc'.exists_map_eq hexp hρ hc
  refine ⟨g, ⟨ρ g s, hg _ hsc⟩, hc.mem_span_of_lie_eq_smul two_ne_zero ?_⟩
  rw [← hρ, show ⁅(s : L), y⁆ = (2 : K) • y from congrArg Subtype.val hse, map_smul]

omit [IsAlgClosed K] [FiniteDimensional K L] in
/-- A finite family of linear forms with integral values on a basis has a regular integral
element that is positive where an element takes the value `2`. -/
theorem exists_integral_regular {V : Type*} [AddCommGroup V] [Module K V] {r : ℕ}
    (b : Basis (Fin r) K V) (α : Fin m → Dual K V) (hα : ∀ l, α l ≠ 0)
    (hint : ∀ l i, ∃ z : ℤ, α l (b i) = z) (s : V) :
    ∃ (x : V) (N : Fin m → ℤ), (∀ l, α l x = N l) ∧ (∀ l, N l ≠ 0) ∧
      ∀ l, α l s = 2 → 0 < N l := by
  choose n hn using hint
  have hn' : ∀ l, ∃ i, n l i ≠ 0 := fun l => by
    by_contra h
    push Not at h
    exact hα l (b.ext fun i => by simp [hn, h])
  obtain ⟨π, hπ⟩ : ∃ π : Dual ℚ K, π 1 = 1 := by
    obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_ne_zero ℚ (one_ne_zero : (1 : K) ≠ 0)
    exact ⟨(π 1)⁻¹ • π, by simp [hπ]⟩
  obtain ⟨⟨D, hD⟩, hq⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun i => π (b.repr s i)
  choose q hq using hq
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℤ, ∀ l, ∑ i, n l i * M₀ ^ (i : ℕ) ≠ 0 := by
    let P : Fin m → Polynomial ℤ := fun l =>
      ∑ i, Polynomial.C (n l i) * Polynomial.X ^ (i : ℕ)
    have hP : ∀ l, P l ≠ 0 := fun l h0 => by
      obtain ⟨i, hi⟩ := hn' l
      exact hi (by simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, ← Fin.ext_iff]
        using congrArg (fun p => p.coeff (i : ℕ)) h0)
    obtain ⟨M₀, hM₀⟩ : ∃ M₀, (∏ l, P l).eval M₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact Finset.prod_ne_zero_iff.2 (fun l _ => hP l) (Polynomial.funext fun x => (h x).trans Polynomial.eval_zero.symm)
    refine ⟨M₀, fun l h0 => hM₀ ?_⟩
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simpa [P, Polynomial.eval_finsetSum] using h0)
  set R : Fin m → ℤ := fun l => ∑ i, n l i * M₀ ^ (i : ℕ)
  set Q : Fin m → ℤ := fun l => ∑ i, n l i * q i
  set A : ℤ := 1 + ∑ l, |R l|
  have hA : ∀ l, |R l| < A := fun l => Int.lt_add_one_iff.2
    (Finset.single_le_sum (fun l _ => abs_nonneg (R l)) (Finset.mem_univ l)) |>.trans_eq (add_comm _ _)
  refine ⟨∑ i, ((A * D * q i + M₀ ^ (i : ℕ) : ℤ) : K) • b i,
    fun l => A * D * Q l + R l, fun l => ?_, fun l => ?_, fun l hl => ?_⟩
  · simp only [map_sum, map_smul, hn, smul_eq_mul, R, Q, Int.cast_add, Int.cast_mul, Int.cast_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  · intro (h0 : A * D * Q l + R l = 0)
    rcases eq_or_ne (D * Q l) 0 with hQ | hQ
    · rw [mul_assoc, hQ, mul_zero, zero_add] at h0
      exact hM₀ l h0
    · have h1 : A ≤ |A * D * Q l| := by
        rw [mul_assoc, abs_mul, abs_of_pos ((abs_nonneg _).trans_lt (hA l))]
        exact le_mul_of_one_le_right ((abs_nonneg _).trans (hA l).le) (Int.one_le_abs hQ)
      rw [eq_neg_of_add_eq_zero_left h0, abs_neg] at h1
      exact (hA l).not_ge h1
  · change 0 < A * D * Q l + R l
    have hQ : ((Q l : ℤ) : ℚ) = D * 2 := by
      have h2 : π (α l s) = 2 := by
        rw [hl, show (2 : K) = (2 : ℚ) • 1 by rw [Rat.smul_def]; simp, map_smul, hπ]
        simp
      rw [← h2, ← b.sum_repr s]
      simp only [map_sum, map_smul, hn, smul_eq_mul, Q, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm _ ((n l i : ℤ) : K),
        show ((n l i : ℤ) : K) * b.repr s i = (n l i : ℤ) • b.repr s i from (zsmul_eq_mul _ _).symm,
        map_zsmul, zsmul_eq_mul, show (D : ℚ) * ((n l i : ℤ) * π (b.repr s i)) =
          (n l i : ℤ) * ((D : ℚ) * π (b.repr s i)) by ring]
      exact congrArg _ ((hq i).trans (by simp [Algebra.smul_def]))
    have hQ' : Q l = D * 2 := by exact_mod_cast hQ
    have hD1 : 1 ≤ D * D :=
      Int.one_le_abs (mul_ne_zero (nonZeroDivisors.ne_zero hD) (nonZeroDivisors.ne_zero hD)) |>.trans_eq
        (abs_mul_self D)
    rw [hQ', show A * D * (D * 2) = A * (2 * (D * D)) by ring]
    have h2 : A ≤ A * (2 * (D * D)) :=
      le_mul_of_one_le_right ((abs_nonneg _).trans (hA l).le) (by linarith)
    linarith [neg_abs_le (R l), hA l]

/-- **Nilpotent elements go into the positive root vectors.**  `hW` says that each regular
integral element of the subspace is conjugate to one whose positive root vectors lie in `n`. -/
theorem IsRootSpanned.exists_conj_mem (hexp : HasExponentials ρ)
    (hρ : ∀ g x y, ρ g ⁅x, y⁆ = ⁅ρ g x, ρ g y⁆) (hrad : radical K L = center K L)
    (hc : IsRootSpanned c e α) {r : ℕ} (b : Basis (Fin r) K c)
    (hint : ∀ l i, ∃ z : ℤ, α l (b i) = z) {n : Submodule K L}
    (hW : ∀ x : c, (∀ l, ∃ z : ℤ, z ≠ 0 ∧ α l x = z) → ∃ g, ∃ x' : c, ρ g (x : L) = x' ∧
      ∀ l, (∃ z : ℤ, 0 < z ∧ α l x' = z) → e l ∈ n)
    {y : L} (hy : y ∈ derivedSeries K L 1) (hnil : IsNilpotent (ad K L y)) :
    ∃ g, ρ g y ∈ n := by
  obtain ⟨g₁, s, hs⟩ := hc.exists_conj_mem_span hexp hρ hrad hy hnil
  obtain ⟨x, N, hx, hN0, hNpos⟩ := exists_integral_regular b α hc.ne_zero hint s
  obtain ⟨g₂, x', hx', hn⟩ := hW x fun l => ⟨N l, hN0 l, hx l⟩
  refine ⟨g₂ * g₁, ?_⟩
  rw [map_mul, Module.End.mul_apply]
  refine (Submodule.span_le.2 ?_ : Submodule.span K (e '' {l | α l s = 2}) ≤ n.comap (ρ g₂)) hs
  rintro _ ⟨l, hl, rfl⟩
  change ρ g₂ (e l) ∈ n
  refine Submodule.span_le.2 ?_ (hc.mem_span_of_lie_eq_smul (h := x') (a := (N l : K))
    (y := ρ g₂ (e l)) (Int.cast_ne_zero.2 (hN0 l)) ?_)
  · rintro _ ⟨j, hj, rfl⟩
    exact hn j ⟨N l, hNpos l hl, hj⟩
  · rw [← hx', ← hρ, hc.lie_eq, hx, map_smul]

end LieAlgebra
