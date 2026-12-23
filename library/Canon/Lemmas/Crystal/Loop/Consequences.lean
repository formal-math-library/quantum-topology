/-
Consequences of the induction hypothesis of Kashiwara's grand loop.
-/
import Canon.Lemmas.Crystal.Loop.Invariant
import Canon.Lemmas.Crystal.Loop.Singular
import Canon.Lemmas.Crystal.Loop.Sl2Lattice

/-!
# Consequences of the induction hypothesis of the grand loop

For the modules `V(λ) = QuantumGroup.IntegrableModule.RootForm C n`, with the monomials
`QuantumGroup.IntegrableModule.RootForm.mono C n w` and the induction hypothesis
`QuantumGroup.IntegrableModule.RootForm.LoopInv C l` of `Canon/Lemmas/Crystal/Loop/Invariant.lean`.

## Main definitions

* `QuantumGroup.IntegrableModule.RootForm.latticePart C n ξ`: the part `L(λ)_ξ` of `L(λ)` of weight
  `λ - ξ`; its level is the height `ξ.degree` of `ξ`.
* `RaiseStable`, `RaiseMonomial`, `LowerRaise`, `FormRegular`, `FormOrthonormal`: the statements
  **A**, **B**, **N** and the two halves of **O** of the induction, up to a level `l`, for one
  module; these are the fields of `LoopInv C l` read in one module.

## Main results

* `latticePart_eq_span`, `latticePart_fg`, `latticePart_zero`: `L(λ)_ξ` is spanned by the
  finitely many monomials of weight `λ - ξ`, and `L(λ)_0 = A₀ v_λ`.
* `LoopInv.zero`: the induction hypothesis holds at level `0`.
* `exists_stringSum_eq`, `exists_stringSum_smul_mem`, `RaiseStable.exists_stringSum` (**Str**):
  the string decomposition of a weight vector is homogeneous, and the string components of the
  vectors of the lattice lie in the lattice where **A** holds.
* `RaiseStable.polarization_kashiwaraF_sub` (**Adj**): `(f̃_i x, y) ≡ (x, ẽ_i y)` modulo `q`.
* `RaiseStable.formRegular`: **A** implies the first half of **O**.
* `IsString C n i ξ x u`: the sequence `u` is the `i`-string decomposition of the vector `x` of
  weight `λ - ξ`; `exists_isString`, `IsString.kashiwaraE_eq`, `IsString.kashiwaraF_eq`.
* `LoopInv.smul_string_mem`, `LoopInv.string_mem`: the same consequences with the hypotheses
  spelled out in the vocabulary of `LoopInv`.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped Pointwise DirectSum

open Crystal (regularAtZero evalZero)

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-! ### The weight parts of the lattice -/

/-- The part `L(λ)_ξ` of the crystal lattice in the weight space of weight `λ - ξ`. -/
noncomputable def latticePart (ξ : I →₀ ℕ) :
    Submodule regularAtZero (IntegrableModule.RootForm C n) :=
  crystalLattice C n ⊓ (weightSpace C n ξ).restrictScalars regularAtZero

/-- The monomial `m_w` lies in `L(λ)_|w|`. -/
theorem mono_mem_latticePart (w : List I) :
    mono C n w ∈ latticePart C n (LusztigFree.weight w) :=
  ⟨mono_mem_crystalLattice C n w, mono_mem_weightSpace C n w⟩

/-- `L(λ)_ξ` is spanned over `A₀` by the monomials of weight `λ - ξ`. -/
theorem latticePart_eq_span (ξ : I →₀ ℕ) :
    latticePart C n ξ = Submodule.span regularAtZero
      (mono C n '' {w : List I | LusztigFree.weight w = ξ}) := by
  classical
  apply le_antisymm
  · rintro x ⟨hxL, hxW⟩
    set N : (I →₀ ℕ) → Submodule regularAtZero (IntegrableModule.RootForm C n) := fun ν =>
      Submodule.span regularAtZero (mono C n '' {w : List I | LusztigFree.weight w = ν})
      with hN
    have hNW : ∀ ν, N ν ≤ (weightSpace C n ν).restrictScalars regularAtZero := by
      intro ν
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, hw, rfl⟩
      have hw' : LusztigFree.weight w = ν := hw
      rw [← hw']
      exact mono_mem_weightSpace C n w
    have hL : crystalLattice C n ≤ ⨆ ν, N ν := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, rfl⟩
      exact Submodule.mem_iSup_of_mem (LusztigFree.weight w)
        (Submodule.subset_span ⟨w, rfl, rfl⟩)
    have hx := hL hxL
    rw [iSup_split_single N ξ] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    have hbW : b ∈ (weightSpace C n ξ).restrictScalars regularAtZero := by
      have h := sub_mem hxW (hNW ξ ha)
      rwa [add_sub_cancel_left] at h
    have hb' : b ∈ ⨆ (ν) (_ : ν ≠ ξ), (weightSpace C n ν).restrictScalars regularAtZero :=
      (iSup₂_mono fun ν _ => hNW ν) hb
    have hb0 : b = 0 :=
      Submodule.disjoint_def.mp (iSupIndep_weightSpace_restrictScalars C n ξ) b hbW hb'
    rw [hb0, add_zero]
    exact ha
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    have hw' : LusztigFree.weight w = ξ := hw
    rw [← hw']
    exact mono_mem_latticePart C n w

/-- `L(λ)_ξ` is a finitely generated `A₀`-module. -/
theorem latticePart_fg (ξ : I →₀ ℕ) : (latticePart C n ξ).FG := by
  rw [latticePart_eq_span]
  exact Submodule.fg_span ((LusztigFree.finite_setOf_weight_eq ξ).image _)

/-- `L(λ)_0 = A₀ v_λ`. -/
theorem latticePart_zero :
    latticePart C n 0 = Submodule.span regularAtZero {vector C n} := by
  rw [latticePart_eq_span]
  congr 1
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw' : LusztigFree.weight w = 0 := hw
    cases w with
    | nil => simp
    | cons i w =>
      exfalso
      have h := DFunLike.congr_fun hw' i
      rw [LusztigFree.weight_cons, Finsupp.add_apply, Finsupp.single_eq_same] at h
      simp at h
  · rintro rfl
    exact ⟨[], by simp [LusztigFree.weight_nil], by simp⟩

/-- A vector of `q L(λ)` of weight `λ - ξ` lies in `q L(λ)_ξ`. -/
theorem mem_X_smul_latticePart {ξ : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) (hxW : x ∈ weightSpace C n ξ) :
    x ∈ (RatFunc.X : RatFunc ℚ) • latticePart C n ξ := by
  rw [Crystal.mem_X_smul_iff] at hx ⊢
  exact ⟨hx, Submodule.smul_mem _ _ hxW⟩

/-! ### The statements of the induction in one module -/

/-- Statement **A** of the grand loop up to level `l`: the operators `ẽ_i` map the parts
`L(λ)_ξ` of height `|ξ| ≤ l` into `L(λ)`. -/
def RaiseStable (l : ℕ) : Prop :=
  ∀ (i : I) (ξ : I →₀ ℕ), ξ.degree ≤ l → ∀ x ∈ latticePart C n ξ,
    kashiwaraE C n i x ∈ crystalLattice C n

/-- Statement **B** of the grand loop up to level `l`: for a word `w` of length at most `l`, the
vector `ẽ_i m_w` is congruent modulo `q L(λ)` to zero or to a monomial. -/
def RaiseMonomial (l : ℕ) : Prop :=
  ∀ (i : I) (w : List I), w.length ≤ l →
    kashiwaraE C n i (mono C n w) ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n ∨
      ∃ w' : List I, kashiwaraE C n i (mono C n w) - mono C n w' ∈
        (RatFunc.X : RatFunc ℚ) • crystalLattice C n

/-- Statement **N** of the grand loop up to level `l`: for a word `w` of length at most `l`, if
neither `m_w` nor `ẽ_i m_w` lies in `q L(λ)`, then `f̃_i ẽ_i m_w` is congruent to `m_w` modulo
`q L(λ)`. -/
def LowerRaise (l : ℕ) : Prop :=
  ∀ (i : I) (w : List I), w.length ≤ l →
    mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
    kashiwaraE C n i (mono C n w) ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
    kashiwaraF C n i (kashiwaraE C n i (mono C n w)) - mono C n w ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n

/-- Statement **O** of the grand loop up to level `l`, first half: the polarization takes values
regular at `q = 0` on the parts `L(λ)_ξ` of height `|ξ| ≤ l`. -/
def FormRegular (l : ℕ) : Prop :=
  ∀ ξ : I →₀ ℕ, ξ.degree ≤ l → ∀ x ∈ latticePart C n ξ, ∀ y ∈ latticePart C n ξ,
    polarization C n x y ∈ regularAtZero

/-- Statement **O** of the grand loop up to level `l`, second half: two monomials `m_w`, `m_w'`
of the same weight and of length at most `l`, neither in `q L(λ)`, have `(m_w, m_w')` equal to
`1` at `q = 0` if they are congruent modulo `q L(λ)`, and to `0` if they are not. -/
def FormOrthonormal (l : ℕ) : Prop :=
  ∀ w w' : List I, w.length ≤ l → LusztigFree.weight w = LusztigFree.weight w' →
    mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
    mono C n w' ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
    (mono C n w - mono C n w' ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
      evalZero (polarization C n (mono C n w) (mono C n w')) = 1) ∧
    (mono C n w - mono C n w' ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
      evalZero (polarization C n (mono C n w) (mono C n w')) = 0)

variable {C n}

/-- Statement **A** up to level `l` gives it up to every lower level. -/
theorem RaiseStable.mono {l l' : ℕ} (h : RaiseStable C n l) (hl : l' ≤ l) :
    RaiseStable C n l' :=
  fun i ξ hξ => h i ξ (hξ.trans hl)

/-- The first half of **O** up to level `l` gives it up to every lower level. -/
theorem FormRegular.mono {l l' : ℕ} (h : FormRegular C n l) (hl : l' ≤ l) :
    FormRegular C n l' :=
  fun ξ hξ => h ξ (hξ.trans hl)

/-- Statement **A** in one module, from the induction hypothesis. -/
theorem LoopInv.raiseStable {l : ℕ} (h : LoopInv C l) (n : I → ℕ) : RaiseStable C n l :=
  fun i ξ hξ x hx => h.stable n ξ hξ i x hx.1 hx.2

/-- Statement **B** in one module, from the induction hypothesis. -/
theorem LoopInv.raiseMonomial {l : ℕ} (h : LoopInv C l) (n : I → ℕ) : RaiseMonomial C n l :=
  fun i w hw => h.raise_mono n w hw i

/-- Statement **N** in one module, from the induction hypothesis. -/
theorem LoopInv.lowerRaise {l : ℕ} (h : LoopInv C l) (n : I → ℕ) : LowerRaise C n l :=
  fun i w hw _ he => h.lower_raise n w hw i he

/-- The first half of statement **O** in one module, from the induction hypothesis. -/
theorem LoopInv.formRegular {l : ℕ} (h : LoopInv C l) (n : I → ℕ) : FormRegular C n l :=
  fun ξ hξ x hx y hy => h.form_mem n ξ hξ x hx.1 hx.2 y hy.1 hy.2

/-- The second half of statement **O** in one module, from the induction hypothesis. -/
theorem LoopInv.formOrthonormal {l : ℕ} (h : LoopInv C l) (n : I → ℕ) :
    FormOrthonormal C n l :=
  fun w w' hw hww' h1 h2 => h.form_mono n w w' hw hww' h1 h2

variable (C n)

/-- Statement **A** at level `0`. -/
theorem raiseStable_zero : RaiseStable C n 0 := by
  intro i ξ hξ x hx
  have hξ0 : ξ = 0 := (Finsupp.degree_eq_zero_iff ξ).mp (Nat.le_zero.mp hξ)
  subst hξ0
  rw [kashiwaraE_eq_zero_of_mem_weightSpace C n i hx.2 rfl]
  exact zero_mem _

/-- Statement **B** at level `0`. -/
theorem raiseMonomial_zero : RaiseMonomial C n 0 := by
  intro i w hw
  obtain rfl : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
  left
  rw [mono_nil, kashiwaraE_vector]
  exact zero_mem _

/-- The first half of statement **O** at level `0`, where `L(λ)_0 = A₀ v_λ`. -/
theorem formRegular_zero : FormRegular C n 0 := by
  intro ξ hξ x hx y hy
  have hξ0 : ξ = 0 := (Finsupp.degree_eq_zero_iff ξ).mp (Nat.le_zero.mp hξ)
  subst hξ0
  rw [latticePart_zero] at hx hy
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [Subalgebra.smul_def, Subalgebra.smul_def, map_smul, map_smul, LinearMap.smul_apply,
    polarization_vector, smul_eq_mul, smul_eq_mul, mul_one]
  exact mul_mem b.2 a.2

/-- The second half of statement **O** at level `0`. -/
theorem formOrthonormal_zero : FormOrthonormal C n 0 := by
  intro w w' hw hww' _ _
  obtain rfl : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
  have hw' : w'.length = 0 := (length_eq_of_weight_eq hww').symm
  obtain rfl : w' = [] := List.length_eq_zero_iff.mp hw'
  refine ⟨fun _ => ?_, fun h => ?_⟩
  · rw [mono_nil, polarization_vector, Crystal.evalZero_one]
  · rw [sub_self] at h
    exact absurd (zero_mem _) h

/-- The induction hypothesis of the grand loop holds at level `0`. -/
theorem LoopInv.zero : LoopInv C 0 where
  stable n ξ hξ i x hx hxW := raiseStable_zero C n i ξ hξ x ⟨hx, hxW⟩
  raise_mono n w hw i := raiseMonomial_zero C n i w hw
  lower_raise n w hw i h := by
    obtain rfl : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
    rw [mono_nil, kashiwaraE_vector] at h
    exact absurd (zero_mem _) h
  form_mem n ξ hξ x hx hxW y hy hyW := formRegular_zero C n ξ hξ x ⟨hx, hxW⟩ y ⟨hy, hyW⟩
  form_mono n w w' hw hww' h1 h2 := formOrthonormal_zero C n w w' hw hww' h1 h2

/-! ### Strings of weight vectors -/

/-- The string decomposition of a weight vector is homogeneous: a vector `x` of weight `λ - ν` is
the sum of the vectors `F_i^(k) u_k` for heads `u_k` of `i`-strings of weight
`λ - ν + k α_i`, and `u_k = 0` for `k > ν_i`. -/
theorem exists_stringSum_eq (i : I) {ν : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ν) :
    ∃ s : ⨁ k, Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opE C n i) (opK C n i) k,
      Crystal.stringSum (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (opE C n i) (opK C n i)) (opF C n i) 0 s = x ∧
        (∀ k, (s k : IntegrableModule.RootForm C n) ∈ weightSpace C n (ν - Finsupp.single i k)) ∧
        ∀ k, ν i < k → s k = 0 := by
  classical
  refine Submodule.span_induction (p := fun x _ => ∃ s : ⨁ k,
      Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opE C n i) (opK C n i) k,
      Crystal.stringSum (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (opE C n i) (opK C n i)) (opF C n i) 0 s = x ∧
        (∀ k, (s k : IntegrableModule.RootForm C n) ∈ weightSpace C n (ν - Finsupp.single i k)) ∧
        ∀ k, ν i < k → s k = 0) ?_ ?_ ?_ ?_ (weightSpace_le_span_weightStrings C n i ν hx)
  · rintro _ ⟨m, μ, u, hμ, hu, hE, rfl⟩
    by_cases h0 : dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) m • u = 0
    · exact ⟨0, by rw [map_zero, h0], fun k => by simp, fun k _ => rfl⟩
    · obtain ⟨l, hml, hK⟩ := exists_opK_eq_of_dividedPower_smul_ne_zero C n i hu hE h0
      rw [X_pow_mul_eq_val_zpow] at hK
      have huH := Crystal.mem_stringHead hml hE hK
      refine ⟨DirectSum.of _ m ⟨u, huH⟩, ?_, ?_, ?_⟩
      · rw [Crystal.stringSum_of, add_zero, dividedPowerInt_opF_apply]
      · intro k
        by_cases hkm : k = m
        · subst hkm
          rw [DirectSum.of_eq_same]
          have : ν - Finsupp.single i k = μ := by
            rw [← hμ, add_tsub_cancel_right]
          rw [this]
          exact hu
        · rw [DirectSum.of_eq_of_ne _ _ _ hkm]
          simp
      · intro k hk
        have hkm : k ≠ m := by
          rintro rfl
          rw [← hμ, Finsupp.add_apply, Finsupp.single_eq_same] at hk
          omega
        rw [DirectSum.of_eq_of_ne _ _ _ hkm]
  · exact ⟨0, by rw [map_zero], fun k => by simp, fun k _ => rfl⟩
  · rintro a b _ _ ⟨sa, hsa, hwa, hza⟩ ⟨sb, hsb, hwb, hzb⟩
    refine ⟨sa + sb, by rw [map_add, hsa, hsb], fun k => ?_, fun k hk => ?_⟩
    · rw [DirectSum.add_apply, Submodule.coe_add]
      exact add_mem (hwa k) (hwb k)
    · rw [DirectSum.add_apply, hza k hk, hzb k hk, add_zero]
  · rintro c b _ ⟨sb, hsb, hwb, hzb⟩
    refine ⟨c • sb, by rw [map_smul, hsb], fun k => ?_, fun k hk => ?_⟩
    · rw [DirectSum.smul_apply, Submodule.coe_smul]
      exact Submodule.smul_mem _ c (hwb k)
    · rw [DirectSum.smul_apply, hzb k hk, smul_zero]

/-- In `ℕ[I]`: `ξ - (j + 1) α_i + α_i = ξ - j α_i` when `j + 1 ≤ ξ_i`. -/
theorem sub_single_succ_add_single {ξ : I →₀ ℕ} {i : I} {j : ℕ} (h : j + 1 ≤ ξ i) :
    ξ - Finsupp.single i (j + 1) + Finsupp.single i 1 = ξ - Finsupp.single i j := by
  classical
  ext a
  by_cases ha : a = i
  · subst ha
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
    omega
  · simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne ha]

/-- The height of `ξ - j α_i` is at most that of `ξ`. -/
theorem degree_sub_single_le (ξ : I →₀ ℕ) (i : I) (j : ℕ) :
    (ξ - Finsupp.single i j).degree ≤ ξ.degree :=
  Finsupp.degree_mono tsub_le_self

/-- `ẽ_i` maps the vectors of weight `λ - ξ` to vectors of weight `λ - ξ + α_i`, which are zero
if `α_i` does not occur in `ξ`. -/
theorem kashiwaraE_mem_weightSpace_sub (i : I) {ξ : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ξ) :
    kashiwaraE C n i x ∈ weightSpace C n (ξ - Finsupp.single i 1) := by
  rcases Nat.eq_zero_or_pos (ξ i) with h0 | h0
  · rw [kashiwaraE_eq_zero_of_mem_weightSpace C n i hx h0]
    exact zero_mem _
  · have h1 : ξ - Finsupp.single i 1 + Finsupp.single i 1 = ξ :=
      Finsupp.sub_add_single_one_cancel (by omega)
    rw [← h1] at hx
    exact kashiwaraE_mem_weightSpace C n i hx

/-- `ẽ_i ^ a` maps the vectors of weight `λ - ξ` to vectors of weight `λ - ξ + a α_i`, and to
zero if `a > ξ_i`. -/
theorem kashiwaraE_pow_mem_weightSpace (i : I) (a : ℕ) {ξ : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ξ) :
    (kashiwaraE C n i ^ a) x ∈ weightSpace C n (ξ - Finsupp.single i a) ∧
      (ξ i < a → (kashiwaraE C n i ^ a) x = 0) := by
  induction a with
  | zero => exact ⟨by simpa using hx, fun h => absurd h (by omega)⟩
  | succ a ih =>
    rw [pow_succ', Module.End.mul_apply]
    obtain ⟨h1, h2⟩ := ih
    rcases Nat.lt_or_ge (ξ i) (a + 1) with hlt | hge
    · have h0 : kashiwaraE C n i ((kashiwaraE C n i ^ a) x) = 0 := by
        rcases Nat.lt_or_ge (ξ i) a with hlt' | hge'
        · rw [h2 hlt', map_zero]
        · refine kashiwaraE_eq_zero_of_mem_weightSpace C n i h1 ?_
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
      rw [h0]
      exact ⟨zero_mem _, fun _ => rfl⟩
    · refine ⟨?_, fun h => absurd h (by omega)⟩
      rw [← sub_single_succ_add_single hge] at h1
      exact kashiwaraE_mem_weightSpace C n i h1

/-- String components in a lattice, in general form.  Let `x` be a vector of weight `λ - ξ` and
`c` a scalar, and suppose that `ẽ_i` maps `L(λ)_(ξ - j α_i)` into `L(λ)` for all `j ≥ a`.  If
`c • ẽ_i ^ a x` lies in `L(λ)`, then the string decomposition `x = ∑ k, F_i^(k) u_k` has
`c • F_i^(k - j) u_k` in `L(λ)_(ξ - j α_i)` for all `k ≥ a` and `j ≤ k`. -/
theorem exists_stringSum_smul_mem (i : I) (ξ : I →₀ ℕ) (c : RatFunc ℚ) (a : ℕ)
    (hA : ∀ j, a ≤ j → ∀ y ∈ latticePart C n (ξ - Finsupp.single i j),
      kashiwaraE C n i y ∈ crystalLattice C n)
    {x : IntegrableModule.RootForm C n} (hx : x ∈ weightSpace C n ξ)
    (hxa : c • (kashiwaraE C n i ^ a) x ∈ crystalLattice C n) :
    ∃ s : ⨁ k, Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opE C n i) (opK C n i) k,
      Crystal.stringSum (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (opE C n i) (opK C n i)) (opF C n i) 0 s = x ∧
        (∀ k, (s k : IntegrableModule.RootForm C n) ∈ weightSpace C n (ξ - Finsupp.single i k)) ∧
        (∀ k, ξ i < k → s k = 0) ∧
        ∀ k j : ℕ, a ≤ k → j ≤ k →
          c • Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (opF C n i) ((k : ℤ) - j) (s k : IntegrableModule.RootForm C n) ∈
              latticePart C n (ξ - Finsupp.single i j) := by
  obtain ⟨s, hs, hsW, hs0⟩ := exists_stringSum_eq C n i hx
  refine ⟨s, hs, hsW, hs0, ?_⟩
  -- the family of subgroups along the string
  let 𝔏 : ℕ → AddSubgroup (IntegrableModule.RootForm C n) := fun j =>
    { carrier := {y | y ∈ weightSpace C n (ξ - Finsupp.single i j) ∧
        c • y ∈ crystalLattice C n ∧ (ξ i < j → y = 0)}
      zero_mem' := ⟨zero_mem _, by rw [smul_zero]; exact zero_mem _, fun _ => rfl⟩
      add_mem' := by
        rintro y z ⟨hy1, hy2, hy3⟩ ⟨hz1, hz2, hz3⟩
        exact ⟨add_mem hy1 hz1, by rw [smul_add]; exact add_mem hy2 hz2,
          fun h => by rw [hy3 h, hz3 h, add_zero]⟩
      neg_mem' := by
        rintro y ⟨hy1, hy2, hy3⟩
        exact ⟨neg_mem hy1, by rw [smul_neg]; exact neg_mem hy2, fun h => by rw [hy3 h, neg_zero]⟩ }
  have he : ∀ j, a ≤ j → ∀ y ∈ 𝔏 j, Crystal.raiseTilde
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opE C n i) (opF C n i)
      (opK C n i) y ∈ 𝔏 (j + 1) := by
    rintro j hj y ⟨hy1, hy2, hy3⟩
    rw [show Crystal.raiseTilde (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opE C n i) (opF C n i) (opK C n i) = kashiwaraE C n i from
      (IntegrableModule.RootForm.kashiwaraE_eq C n i).symm]
    rcases Nat.lt_or_ge (ξ i) (j + 1) with hlt | hge
    · have h0 : kashiwaraE C n i y = 0 := by
        rcases Nat.lt_or_ge (ξ i) j with hlt' | hge'
        · rw [hy3 hlt', map_zero]
        · refine kashiwaraE_eq_zero_of_mem_weightSpace C n i hy1 ?_
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
      rw [h0]
      exact (𝔏 (j + 1)).zero_mem
    · refine ⟨?_, ?_, fun h => absurd h (by omega)⟩
      · rw [← sub_single_succ_add_single hge] at hy1
        exact kashiwaraE_mem_weightSpace C n i hy1
      · rw [← map_smul]
        exact hA j hj _ ⟨hy2, Submodule.smul_mem _ c hy1⟩
  have hf : ∀ j, ∀ y ∈ 𝔏 (j + 1), Crystal.lowerTilde
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opE C n i) (opF C n i)
      (opK C n i) y ∈ 𝔏 j := by
    rintro j y ⟨hy1, hy2, hy3⟩
    rw [show Crystal.lowerTilde (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opE C n i) (opF C n i) (opK C n i) = kashiwaraF C n i from
      (IntegrableModule.RootForm.kashiwaraF_eq C n i).symm]
    rcases Nat.lt_or_ge (ξ i) (j + 1) with hlt | hge
    · rw [hy3 hlt, map_zero]
      exact (𝔏 j).zero_mem
    · refine ⟨?_, ?_, fun h => absurd h (by omega)⟩
      · have h := kashiwaraF_mem_weightSpace C n i hy1
        rwa [sub_single_succ_add_single hge] at h
      · rw [← map_smul]
        exact kashiwaraF_mem_crystalLattice C n i hy2
  have hl : (Crystal.raiseTilde (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opE C n i) (opF C n i) (opK C n i) ^ a)
      (Crystal.stringSum (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opE C n i) (opK C n i)) (opF C n i) 0 s) ∈ 𝔏 a := by
    rw [hs, show Crystal.raiseTilde (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opE C n i) (opF C n i) (opK C n i) = kashiwaraE C n i from
      (IntegrableModule.RootForm.kashiwaraE_eq C n i).symm]
    obtain ⟨h1, h2⟩ := kashiwaraE_pow_mem_weightSpace C n i a hx
    exact ⟨h1, hxa, h2⟩
  intro k j hak hjk
  obtain ⟨h1, h2, -⟩ := (isSl2 C n i).component_mem_of_stable 𝔏 a he hf s hl hak hjk
  exact ⟨h2, Submodule.smul_mem _ c h1⟩

variable {C n}

/-- **Str**: string components stay in the lattice.  If `ẽ_i` maps the parts of `L(λ)` of
height at most `l` into `L(λ)`, then the string decomposition `x = ∑ k, F_i^(k) u_k` of a vector
of `L(λ)_ξ`, `|ξ| ≤ l`, has `F_i^(k - j) u_k` in `L(λ)_(ξ - j α_i)` for all `j ≤ k`; in
particular `u_k` lies in `L(λ)` and so does `F_i^(k) u_k`. -/
theorem RaiseStable.exists_stringSum {l : ℕ} (hA : RaiseStable C n l) (i : I) {ξ : I →₀ ℕ}
    (hξ : ξ.degree ≤ l) {x : IntegrableModule.RootForm C n} (hx : x ∈ latticePart C n ξ) :
    ∃ s : ⨁ k, Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opE C n i) (opK C n i) k,
      Crystal.stringSum (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (opE C n i) (opK C n i)) (opF C n i) 0 s = x ∧
        (∀ k, (s k : IntegrableModule.RootForm C n) ∈ weightSpace C n (ξ - Finsupp.single i k)) ∧
        (∀ k, ξ i < k → s k = 0) ∧
        ∀ k j : ℕ, j ≤ k →
          Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (opF C n i) ((k : ℤ) - j) (s k : IntegrableModule.RootForm C n) ∈
              latticePart C n (ξ - Finsupp.single i j) := by
  obtain ⟨s, hs, hsW, hs0, h⟩ := exists_stringSum_smul_mem C n i ξ 1 0
    (fun j _ y hy => hA i _ ((degree_sub_single_le ξ i j).trans hξ) y hy) hx.2
    (by rw [pow_zero, Module.End.one_apply, one_smul]; exact hx.1)
  refine ⟨s, hs, hsW, hs0, fun k j hjk => ?_⟩
  have := h k j (Nat.zero_le k) hjk
  rwa [one_smul] at this

variable (C n)

/-! ### Lattices modulo `q` -/

/-- `f̃_i` preserves `q L(λ)`. -/
theorem kashiwaraF_mem_X_smul (i : I) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    kashiwaraF C n i x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n :=
  Crystal.apply_mem_X_smul (kashiwaraF C n i) (fun _ h => kashiwaraF_mem_crystalLattice C n i h) hx

variable {C n}

/-- If `ẽ_i` maps the parts of `L(λ)` of height at most `l` into `L(λ)`, it maps the vectors of
`q L(λ)` of weight `λ - ξ`, `|ξ| ≤ l`, into `q L(λ)`. -/
theorem RaiseStable.kashiwaraE_mem_X_smul {l : ℕ} (hA : RaiseStable C n l) (i : I)
    {ξ : I →₀ ℕ} (hξ : ξ.degree ≤ l) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) (hxW : x ∈ weightSpace C n ξ) :
    kashiwaraE C n i x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  rw [Crystal.mem_X_smul_iff] at hx ⊢
  rw [← map_smul]
  exact hA i ξ hξ _ ⟨hx, Submodule.smul_mem _ _ hxW⟩

variable (C n)

/-! ### Adjointness of `f̃_i` and `ẽ_i` modulo `q` -/

/-- The pairing of `h_i` with `ξ + α_i` is that with `ξ` plus `2`. -/
theorem sum_cartan_add_single (i : I) (ξ : I →₀ ℕ) :
    ((ξ + Finsupp.single i 1).sum fun j k => (k : ℤ) * C.cartan i j) =
      (ξ.sum fun j k => (k : ℤ) * C.cartan i j) + 2 := by
  rw [Finsupp.sum_add_index' (fun _ => by rw [Nat.cast_zero, zero_mul])
    (fun _ _ _ => by rw [Nat.cast_add, add_mul]),
    Finsupp.sum_single_index (by rw [Nat.cast_zero, zero_mul]), Nat.cast_one, one_mul,
    C.cartan_diag]

/-- In `ℕ[I]`: `ξ + α_i - (k + 1) α_i = ξ - k α_i`. -/
theorem add_single_sub_single_succ (ξ : I →₀ ℕ) (i : I) (k : ℕ) :
    ξ + Finsupp.single i 1 - Finsupp.single i (k + 1) = ξ - Finsupp.single i k := by
  classical
  ext a
  by_cases ha : a = i
  · subst ha
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
    omega
  · simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne ha]

variable {C n}

/-- **Adj**: Kashiwara's operators are adjoint modulo `q` for the polarization.  Suppose that
`ẽ_i` maps the parts of `L(λ)` of height at most `l` into `L(λ)` and that the polarization is
regular at `q = 0` on the parts of height less than `l`.  Then for `x` in `L(λ)_ξ` and `y` in
`L(λ)_(ξ + α_i)`, of height at most `l`, the difference `(f̃_i x, y) - (x, ẽ_i y)` lies in
`q A₀`. -/
theorem RaiseStable.polarization_kashiwaraF_sub {l : ℕ} (hA : RaiseStable C n l)
    (hO : FormRegular C n (l - 1)) (i : I) {ξ : I →₀ ℕ}
    (hξ : (ξ + Finsupp.single i 1).degree ≤ l) {x y : IntegrableModule.RootForm C n}
    (hx : x ∈ latticePart C n ξ) (hy : y ∈ latticePart C n (ξ + Finsupp.single i 1)) :
    ∃ a ∈ regularAtZero, polarization C n (kashiwaraF C n i x) y -
      polarization C n x (kashiwaraE C n i y) = RatFunc.X * a := by
  have hdeg : ξ.degree + 1 ≤ l := by
    rwa [map_add, Finsupp.degree_single] at hξ
  obtain ⟨sx, hsx, -, -, hsxL⟩ := hA.exists_stringSum i (by omega : ξ.degree ≤ l) hx
  obtain ⟨sy, hsy, -, -, hsyL⟩ := hA.exists_stringSum i hξ hy
  obtain ⟨hv, hv0⟩ := Crystal.evalZero_mk0_X_pow (C.d_pos i).ne'
  have hTx := opK_eq_val_zpow_of_mem_weightSpace C n i hx.2
  have hTy := opK_eq_val_zpow_of_mem_weightSpace C n i hy.2
  rw [sum_cartan_add_single] at hTy
  have hw : (n i : ℤ) - (ξ.sum fun j k => (k : ℤ) * C.cartan i j) =
      ((n i : ℤ) - ((ξ.sum fun j k => (k : ℤ) * C.cartan i j) + 2)) + 2 := by ring
  rw [hw] at hTx
  rw [← hsx] at hTx
  rw [← hsy] at hTy
  have key := (isSl2 C n i).form_lowerTilde_sub_form_raiseTilde_mem hv hv0 (polarization C n)
    (polarization_symm C n) (polarization_opF_units C n i) sx sy hTx hTy (fun k => by
      have h1 := hsxL k k le_rfl
      have h2 := hsyL (k + 1) (k + 1) le_rfl
      rw [sub_self, Crystal.dividedPowerInt_zero, Module.End.one_apply] at h1 h2
      rw [add_single_sub_single_succ] at h2
      exact hO _ ((degree_sub_single_le ξ i k).trans (by omega)) _ h1 _ h2)
  rw [hsx, hsy, show Crystal.lowerTilde
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opE C n i) (opF C n i) (opK C n i) = kashiwaraF C n i from
      (IntegrableModule.RootForm.kashiwaraF_eq C n i).symm, show Crystal.raiseTilde
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opE C n i) (opF C n i) (opK C n i) = kashiwaraE C n i from
      (IntegrableModule.RootForm.kashiwaraE_eq C n i).symm] at key
  exact key

/-- Statement **O**, first half, follows from statement **A**: if `ẽ_i` maps the parts of `L(λ)`
of height at most `l` into `L(λ)`, then the polarization is regular at `q = 0` on these parts. -/
theorem RaiseStable.formRegular {l : ℕ} (hA : RaiseStable C n l) : FormRegular C n l := by
  induction l with
  | zero => exact formRegular_zero C n
  | succ l ih =>
    have hO := ih (hA.mono (Nat.le_succ l))
    intro ξ hξ x hx y hy
    rcases Nat.lt_or_ge ξ.degree (l + 1) with hlt | hge
    · exact hO ξ (by omega) x hx y hy
    · have hx' := hx
      rw [latticePart_eq_span] at hx'
      refine Submodule.span_induction
        (p := fun x _ => polarization C n x y ∈ regularAtZero) ?_ ?_ ?_ ?_ hx'
      · rintro _ ⟨w, hw, rfl⟩
        have hw' : LusztigFree.weight w = ξ := hw
        cases w with
        | nil =>
          exfalso
          rw [LusztigFree.weight_nil] at hw'
          rw [← hw', map_zero] at hge
          omega
        | cons i w =>
          rw [LusztigFree.weight_cons, add_comm] at hw'
          subst hw'
          rw [mono_cons]
          obtain ⟨a, ha, he⟩ := hA.polarization_kashiwaraF_sub (by simpa using hO) i hξ
            (mono_mem_latticePart C n w) hy
          have hey : kashiwaraE C n i y ∈ latticePart C n (LusztigFree.weight w) :=
            ⟨hA i _ hξ y hy, kashiwaraE_mem_weightSpace C n i hy.2⟩
          have hdeg : (LusztigFree.weight w).degree ≤ l := by
            rw [map_add, Finsupp.degree_single] at hξ
            omega
          have h2 := hO _ hdeg _ (mono_mem_latticePart C n w) _ hey
          rw [sub_eq_iff_eq_add] at he
          rw [he]
          exact add_mem (mul_mem Crystal.X_mem_regularAtZero ha) h2
      · rw [map_zero, LinearMap.zero_apply]
        exact zero_mem _
      · intro a b _ _ ha hb
        rw [map_add, LinearMap.add_apply]
        exact add_mem ha hb
      · intro a b _ hb
        rw [Subalgebra.smul_def, map_smul, LinearMap.smul_apply, smul_eq_mul]
        exact mul_mem a.2 hb

variable (C n)

/-! ### String decompositions as sequences of vectors -/

/-- `u` is the `i`-string decomposition of the vector `x` of weight `λ - ξ`: `x` is the sum of
the vectors `F_i^(k) u_k`, `k ≤ ξ_i`, where `u_k` is a vector of weight `λ - ξ + k α_i` killed by
`E_i`, and a nonzero `u_k` has `k ≤ ξ_i` and `K_i u_k = q_i ^ m u_k` for a natural number
`m ≥ k`. -/
structure IsString (i : I) (ξ : I →₀ ℕ) (x : IntegrableModule.RootForm C n)
    (u : ℕ → IntegrableModule.RootForm C n) : Prop where
  /-- `u k` has weight `λ - ξ + k α_i`. -/
  mem_weightSpace : ∀ k, u k ∈ weightSpace C n (ξ - Finsupp.single i k)
  /-- `u k` is killed by `E_i`. -/
  raise_eq_zero : ∀ k, opE C n i (u k) = 0
  /-- A nonzero `u k` has `k ≤ ξ_i` and is the head of a string of length at least `k`. -/
  torus : ∀ k, u k ≠ 0 → k ≤ ξ i ∧ ∃ m : ℕ, k ≤ m ∧ opK C n i (u k) =
    (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (m : ℤ) : (RatFunc ℚ)ˣ) :
      RatFunc ℚ) • u k
  /-- `x` is the sum of the vectors `F_i^(k) u_k`. -/
  sum_eq : x = ∑ k ∈ Finset.range (ξ i + 1),
    Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opF C n i) (k : ℤ) (u k)

variable {C n}

namespace IsString

variable {i : I} {ξ : I →₀ ℕ} {x : IntegrableModule.RootForm C n} {u : ℕ → IntegrableModule.RootForm C n}

/-- The members of a string decomposition are heads of strings. -/
theorem mem_stringHead (hu : IsString C n i ξ x u) (k : ℕ) :
    u k ∈ Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opE C n i) (opK C n i) k := by
  by_cases h0 : u k = 0
  · rw [h0]
    exact zero_mem _
  · obtain ⟨-, m, hkm, hK⟩ := hu.torus k h0
    exact Crystal.mem_stringHead hkm (hu.raise_eq_zero k) hK

/-- The members of a string decomposition vanish beyond `ξ_i`. -/
theorem eq_zero_of_lt (hu : IsString C n i ξ x u) {k : ℕ} (hk : ξ i < k) : u k = 0 := by
  by_contra h0
  have := (hu.torus k h0).1
  omega

/-- The element of the direct sum of the spaces of heads attached to a string decomposition. -/
noncomputable def toDirectSum (hu : IsString C n i ξ x u) :
    ⨁ k, Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opE C n i) (opK C n i) k :=
  DirectSum.mk _ (Finset.range (ξ i + 1)) fun k => ⟨u k, hu.mem_stringHead k⟩

/-- The components of the element of the direct sum are the members of the decomposition. -/
theorem toDirectSum_apply (hu : IsString C n i ξ x u) (k : ℕ) :
    (hu.toDirectSum k : IntegrableModule.RootForm C n) = u k := by
  by_cases hk : k ∈ Finset.range (ξ i + 1)
  · rw [toDirectSum, DirectSum.mk_apply_of_mem hk]
  · rw [toDirectSum, DirectSum.mk_apply_of_notMem hk]
    rw [Finset.mem_range] at hk
    rw [hu.eq_zero_of_lt (by omega)]
    rfl

/-- The shifted string sums of a string decomposition, as finite sums. -/
theorem stringSum_toDirectSum (hu : IsString C n i ξ x u) (d : ℤ) :
    Crystal.stringSum (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opE C n i) (opK C n i)) (opF C n i) d hu.toDirectSum =
      ∑ k ∈ Finset.range (ξ i + 1),
        Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opF C n i) (k + d) (u k) := by
  rw [Crystal.stringSum_eq_sum_range _ _ _ d hu.toDirectSum (ξ i + 1) (fun j hj => by
    apply Subtype.ext
    rw [toDirectSum_apply, hu.eq_zero_of_lt (by omega)]
    rfl)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [toDirectSum_apply]

/-- The string sum of the direct sum element of a string decomposition of `x` is `x`. -/
theorem stringSum_toDirectSum_zero (hu : IsString C n i ξ x u) :
    Crystal.stringSum (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opE C n i) (opK C n i)) (opF C n i) 0 hu.toDirectSum = x := by
  rw [hu.stringSum_toDirectSum 0, hu.sum_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [add_zero]

/-- The vector decomposed into strings has weight `λ - ξ`. -/
theorem mem (hu : IsString C n i ξ x u) : x ∈ weightSpace C n ξ := by
  rw [hu.sum_eq]
  refine Submodule.sum_mem _ fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [dividedPowerInt_opF_apply]
  have h := dividedPower_theta_smul_mem_weightSpace C n i k (hu.mem_weightSpace k)
  have e : ξ - Finsupp.single i k + Finsupp.single i k = ξ := by
    classical
    ext a
    by_cases ha : a = i
    · subst ha
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · simp [Finsupp.single_eq_of_ne ha]
  rwa [e] at h

/-- `ẽ_i` in terms of a string decomposition. -/
theorem kashiwaraE_eq (hu : IsString C n i ξ x u) :
    kashiwaraE C n i x = ∑ k ∈ Finset.range (ξ i),
      Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opF C n i) (k : ℤ) (u (k + 1)) := by
  have h := LinearMap.congr_fun (Crystal.stringShift_comp_stringSum
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) _ (opF C n i)
    (isSl2 C n i).bijective (-1)) hu.toDirectSum
  rw [LinearMap.comp_apply, hu.stringSum_toDirectSum_zero, hu.stringSum_toDirectSum (-1),
    ← IntegrableModule.RootForm.kashiwaraE_eq C n i] at h
  rw [h, Finset.sum_range_succ']
  rw [Crystal.dividedPowerInt_of_neg _ _ (by norm_num), LinearMap.zero_apply, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  push_cast
  ring

/-- `f̃_i` in terms of a string decomposition. -/
theorem kashiwaraF_eq (hu : IsString C n i ξ x u) :
    kashiwaraF C n i x = ∑ k ∈ Finset.range (ξ i + 1),
      Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opF C n i) ((k : ℤ) + 1) (u k) := by
  have h := LinearMap.congr_fun (Crystal.stringShift_comp_stringSum
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) _ (opF C n i)
    (isSl2 C n i).bijective 1) hu.toDirectSum
  rw [LinearMap.comp_apply, hu.stringSum_toDirectSum_zero, hu.stringSum_toDirectSum 1,
    ← IntegrableModule.RootForm.kashiwaraF_eq C n i] at h
  exact h

end IsString

variable (C n)

/-- Every vector of weight `λ - ξ` has an `i`-string decomposition. -/
theorem exists_isString (i : I) {ξ : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ξ) : ∃ u : ℕ → IntegrableModule.RootForm C n, IsString C n i ξ x u := by
  obtain ⟨s, hs, hsW, hs0⟩ := exists_stringSum_eq C n i hx
  refine ⟨fun k => (s k : IntegrableModule.RootForm C n), hsW,
    fun k => Crystal.raise_eq_zero_of_mem_stringHead (s k).2, fun k hk => ?_, ?_⟩
  · have hkξ : k ≤ ξ i := by
      by_contra hcon
      exact hk (by rw [hs0 k (by omega)]; rfl)
    refine ⟨hkξ, ?_⟩
    have hK := opK_eq_val_zpow_of_mem_weightSpace C n i (hsW k)
    have hw : (k : ℤ) ≤ (n i : ℤ) -
        ((ξ - Finsupp.single i k).sum fun j m => (m : ℤ) * C.cartan i j) := by
      by_contra hcon
      exact hk (Crystal.eq_zero_of_mem_stringHead_of_weight_lt
        (LusztigAlgebraB.mk0_X_pow_zpow_ne_one C i) (s k).2 hK (not_le.mp hcon))
    refine ⟨((n i : ℤ) - ((ξ - Finsupp.single i k).sum
      fun j m => (m : ℤ) * C.cartan i j)).toNat, by omega, ?_⟩
    rw [hK, Int.toNat_of_nonneg (by omega)]
  · rw [← hs, Crystal.stringSum_eq_sum_range _ _ _ 0 s (ξ i + 1) (fun j hj => hs0 j (by omega))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_zero]

/-! ### String components in the lattice, for string decompositions -/

variable {C n}

/-- String components in a lattice, in general form.  Let `u` be the `i`-string decomposition of
`x`, of weight `λ - ξ`, and `c` a scalar, and suppose that `ẽ_i` maps the vectors of `L(λ)` of
weight `λ - ξ + j α_i` into `L(λ)` for all `j ≥ a`.  If `c • ẽ_i ^ a x` lies in `L(λ)`, then
`c • F_i^(k - j) u_k` lies in `L(λ)` for all `k ≥ a` and `j ≤ k`. -/
theorem IsString.smul_dividedPowerInt_mem {i : I} {ξ : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    {u : ℕ → IntegrableModule.RootForm C n} (hu : IsString C n i ξ x u) (c : RatFunc ℚ) (a : ℕ)
    (hA : ∀ j, a ≤ j → ∀ y ∈ crystalLattice C n, y ∈ weightSpace C n (ξ - Finsupp.single i j) →
      kashiwaraE C n i y ∈ crystalLattice C n)
    (hxa : c • (kashiwaraE C n i ^ a) x ∈ crystalLattice C n) {k j : ℕ} (hak : a ≤ k)
    (hjk : j ≤ k) :
    c • Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opF C n i) ((k : ℤ) - j) (u k) ∈ crystalLattice C n := by
  obtain ⟨s, hs, -, -, h⟩ := exists_stringSum_smul_mem C n i ξ c a
    (fun j hj y hy => hA j hj y hy.1 hy.2) hu.mem hxa
  have hs' : s = hu.toDirectSum :=
    (isSl2 C n i).bijective.1 (by rw [hs, hu.stringSum_toDirectSum_zero])
  have := (h k j hak hjk).1
  rwa [hs', hu.toDirectSum_apply] at this

/-- The height of `ξ - j α_i` when `j ≤ ξ_i`. -/
theorem degree_sub_single_add {ξ : I →₀ ℕ} {i : I} {j : ℕ} (h : j ≤ ξ i) :
    (ξ - Finsupp.single i j).degree + j = ξ.degree := by
  have e : ξ - Finsupp.single i j + Finsupp.single i j = ξ := by
    classical
    ext a
    by_cases ha : a = i
    · subst ha
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · simp [Finsupp.single_eq_of_ne ha]
  conv_rhs => rw [← e]
  rw [map_add, Finsupp.degree_single]

/-- **Str**, scaled, one level above the induction hypothesis: let `x` be a vector of weight
`λ - ξ` with `|ξ| ≤ l + 1` and `a` a scalar such that `a • x` and `a • ẽ_i x` lie in `L(λ)`.
Then `a • u_k` lies in `L(λ)` for all members `u_k` of the `i`-string decomposition of `x`. -/
theorem LoopInv.smul_string_mem {l : ℕ} (h : LoopInv C l) {n : I → ℕ} {i : I} {ξ : I →₀ ℕ}
    (hξ : ξ.degree ≤ l + 1) {x : IntegrableModule.RootForm C n} {u : ℕ → IntegrableModule.RootForm C n}
    (hu : IsString C n i ξ x u) (a : RatFunc ℚ) (hax : a • x ∈ crystalLattice C n)
    (hae : a • kashiwaraE C n i x ∈ crystalLattice C n) (k : ℕ) :
    a • u k ∈ crystalLattice C n := by
  have hA : ∀ j, 1 ≤ j → ∀ y ∈ crystalLattice C n,
      y ∈ weightSpace C n (ξ - Finsupp.single i j) → kashiwaraE C n i y ∈ crystalLattice C n := by
    intro j hj y hy hyW
    rcases Nat.lt_or_ge (ξ i) j with hlt | hge
    · rw [kashiwaraE_eq_zero_of_mem_weightSpace C n i hyW (by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega)]
      exact zero_mem _
    · have := degree_sub_single_add hge
      exact h.stable n _ (by omega) i y hy hyW
  have hxa : a • (kashiwaraE C n i ^ 1) x ∈ crystalLattice C n := by rwa [pow_one]
  have key : ∀ k j : ℕ, 1 ≤ k → j ≤ k →
      a • Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opF C n i) ((k : ℤ) - j) (u k) ∈ crystalLattice C n :=
    fun k j hk hjk => hu.smul_dividedPowerInt_mem a 1 hA hxa hk hjk
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have e : a • u 0 = a • x - ∑ k ∈ Finset.range (ξ i),
        a • Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opF C n i) (((k + 1 : ℕ) : ℤ)) (u (k + 1)) := by
      conv_rhs => rw [hu.sum_eq, Finset.sum_range_succ', smul_add, Finset.smul_sum]
      rw [Nat.cast_zero, Crystal.dividedPowerInt_zero, Module.End.one_apply, add_sub_cancel_left]
    rw [e]
    refine sub_mem hax (Submodule.sum_mem _ fun k _ => ?_)
    have := key (k + 1) 0 (by omega) (by omega)
    rwa [Nat.cast_zero, sub_zero] at this
  · have := key k k hk le_rfl
    rwa [sub_self, Crystal.dividedPowerInt_zero, Module.End.one_apply] at this

/-- **Str**: under the induction hypothesis at level `l`, the members of the `i`-string
decomposition of a vector of `L(λ)` of weight `λ - ξ`, `|ξ| ≤ l`, lie in `L(λ)`. -/
theorem LoopInv.string_mem {l : ℕ} (h : LoopInv C l) {n : I → ℕ} {i : I} {ξ : I →₀ ℕ}
    (hξ : ξ.degree ≤ l) {x : IntegrableModule.RootForm C n} {u : ℕ → IntegrableModule.RootForm C n}
    (hu : IsString C n i ξ x u) (hx : x ∈ crystalLattice C n) (k : ℕ) :
    u k ∈ crystalLattice C n := by
  have := h.smul_string_mem (by omega : ξ.degree ≤ l + 1) hu 1 (by rwa [one_smul])
    (by rw [one_smul]; exact h.stable n ξ hξ i x hx hu.mem) k
  rwa [one_smul] at this

variable (C n)

end IntegrableModule.RootForm

end QuantumGroup
