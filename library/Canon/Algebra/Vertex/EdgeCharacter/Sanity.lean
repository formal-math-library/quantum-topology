import Canon.Algebra.Vertex.EdgeCharacter
import Mathlib.Data.Finset.Finsupp
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section

namespace CFT.EdgeTheory.Sanity

open scoped UpperHalfPlane ComplexConjugate

private lemma mem_maxGenEigenspace_smul_one {M : Type} [AddCommGroup M] [Module ℂ M]
    (μ ν : ℂ) (x : M) :
    x ∈ (μ • 1 : Module.End ℂ M).maxGenEigenspace ν ↔ μ = ν ∨ x = 0 := by
  have hp : ∀ k : ℕ, ((μ • 1 - ν • 1 : Module.End ℂ M) ^ k) x = (μ - ν) ^ k • x := by
    intro k
    induction k with
    | zero => simp only [pow_zero, Module.End.one_apply, one_smul]
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul]
      simp only [LinearMap.smul_apply, Module.End.one_apply, ← sub_smul, smul_smul]
      rw [pow_succ]
  rw [Module.End.mem_maxGenEigenspace]
  simp_rw [hp, smul_eq_zero]
  constructor
  · rintro ⟨k, hk | hk⟩
    · exact Or.inl (sub_eq_zero.mp (pow_eq_zero_iff'.mp hk).1)
    · exact Or.inr hk
  · rintro (h | h)
    · exact ⟨1, Or.inl (by rw [h, sub_self, pow_one])⟩
    · exact ⟨0, Or.inr h⟩

private lemma maxGenEigenspace_smul_one {M : Type} [AddCommGroup M] [Module ℂ M] (μ ν : ℂ) :
    (μ • 1 : Module.End ℂ M).maxGenEigenspace ν = if μ = ν then ⊤ else ⊥ := by
  ext x
  rw [mem_maxGenEigenspace_smul_one]
  by_cases hc : μ = ν
  · rw [if_pos hc]; simp only [Submodule.mem_top, iff_true]; exact Or.inl hc
  · rw [if_neg hc, Submodule.mem_bot]; tauto

/-- The edge theory with one field in each sector `a`, on which `L₀ = wt a` and
`L̄₀ = wtBar a`. -/
def scalarEdge {L : Type} (vac : L) (wt wtBar : L → ℂ) (c cbar : ℝ) : EdgeTheory.{0, 0} L where
  vacuum := vac
  space _ := ModuleCat.of ℂ ℂ
  weight a := wt a • 1
  weightBar a := wtBar a • 1
  commute_weight _ := ((Commute.refl 1).smul_right _).smul_left _
  finiteDimensional_weightSpace _ _ _ := inferInstance
  iSup_weightSpace_eq_top a := by
    refine eq_top_iff.mpr fun x _ => ?_
    refine Submodule.mem_iSup_of_mem (wt a) (Submodule.mem_iSup_of_mem (wtBar a) ?_)
    rw [maxGenEigenspace_smul_one, maxGenEigenspace_smul_one, if_pos rfl, if_pos rfl, inf_top_eq]
    exact Submodule.mem_top
  centralCharge := c
  centralChargeBar := cbar

private lemma finrank_weightSpace_scalarEdge {L : Type} (vac : L) (wt wtBar : L → ℂ)
    (c cbar : ℝ) (a : L) (h hbar : ℂ) :
    Module.finrank ℂ ((scalarEdge vac wt wtBar c cbar).weightSpace a h hbar) =
      if wt a = h ∧ wtBar a = hbar then 1 else 0 := by
  show Module.finrank ℂ ↥((wt a • 1 : Module.End ℂ (ModuleCat.of ℂ ℂ)).maxGenEigenspace h ⊓
    (wtBar a • 1 : Module.End ℂ (ModuleCat.of ℂ ℂ)).maxGenEigenspace hbar) = _
  rw [maxGenEigenspace_smul_one, maxGenEigenspace_smul_one]
  by_cases h1 : wt a = h
  · by_cases h2 : wtBar a = hbar
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, inf_top_eq, finrank_top]
      exact Module.finrank_self ℂ
    · rw [if_neg h2, inf_bot_eq, if_neg (fun h' => h2 h'.2), finrank_bot]
  · rw [if_neg h1, bot_inf_eq, if_neg (fun h' => h1 h'.1), finrank_bot]

private lemma sectorCharacter_scalarEdge {L : Type} (vac : L) (wt wtBar : L → ℂ) (c cbar : ℝ)
    (a : L) (τ : ℍ) :
    (scalarEdge vac wt wtBar c cbar).sectorCharacter a τ =
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) * (wt a - c / 24)) *
        Complex.exp (-(2 * Real.pi * Complex.I * conj (τ : ℂ) * (wtBar a - cbar / 24))) := by
  rw [EdgeTheory.sectorCharacter, tsum_eq_single (wt a, wtBar a)]
  · rw [finrank_weightSpace_scalarEdge, if_pos ⟨rfl, rfl⟩, Nat.cast_one, one_mul]; rfl
  · intro p hp
    rw [finrank_weightSpace_scalarEdge, if_neg (fun h => hp (Prod.ext h.1.symm h.2.symm)),
      Nat.cast_zero, zero_mul, zero_mul]

/-- The vacuum of weight `(0, 0)` contributes `q^{-c/24} q̄^{-c̄/24}` to `χ₁`, with
`q̄ = e^{-2πi τ̄}`. -/
theorem vacuumCharacter_vacuumOnly (c cbar : ℝ) (τ : ℍ) :
    (scalarEdge () (fun _ => 0) (fun _ => 0) c cbar).vacuumCharacter τ =
      Complex.exp (-(2 * Real.pi * Complex.I * τ * (c / 24))) *
        Complex.exp (2 * Real.pi * Complex.I * conj (τ : ℂ) * (cbar / 24)) := by
  rw [EdgeTheory.vacuumCharacter, sectorCharacter_scalarEdge]
  congr 1 <;> congr 1 <;> ring

/-- Kitaev's Eq. 166 in its easiest instance: under the Dehn twist `τ ↦ τ + 1`,
`χ₁(τ + 1) = e^{-2πi c₋/24} χ₁(τ)` with `c₋ = c - c̄`. -/
theorem vacuumCharacter_vadd_one (c cbar : ℝ) (τ : ℍ) :
    (scalarEdge () (fun _ => 0) (fun _ => 0) c cbar).vacuumCharacter ((1 : ℝ) +ᵥ τ) =
      Complex.exp (-(2 * Real.pi * Complex.I * (c - cbar) / 24)) *
        (scalarEdge () (fun _ => 0) (fun _ => 0) c cbar).vacuumCharacter τ := by
  rw [vacuumCharacter_vacuumOnly, vacuumCharacter_vacuumOnly, UpperHalfPlane.coe_vadd, map_add,
    Complex.conj_ofReal]
  simp only [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A field of antiholomorphic weight `h̄` contributes `q̄^{h̄} = e^{-2πi τ̄ h̄}`, not `q^{h̄}`. -/
theorem vacuumCharacter_antiholomorphic (hbar : ℂ) (τ : ℍ) :
    (scalarEdge () (fun _ => 0) (fun _ => hbar) 0 0).vacuumCharacter τ =
      Complex.exp (-(2 * Real.pi * Complex.I * conj (τ : ℂ) * hbar)) := by
  rw [EdgeTheory.vacuumCharacter, sectorCharacter_scalarEdge]
  simp only [sub_zero, zero_div, mul_zero, Complex.exp_zero, one_mul, Complex.ofReal_zero]

/-- Sectors are kept apart: with a field of weight `h` in the nontrivial sector `true` and the
vacuum of weight `0` (`c = c̄ = 0`), `χ₁ = 1`, while `χ_true = q^h`. -/
theorem vacuumCharacter_sectorCharacter_bool (h : ℂ) (τ : ℍ) :
    (scalarEdge false (fun a => if a then h else 0) (fun _ => 0) 0 0).vacuumCharacter τ = 1 ∧
      (scalarEdge false (fun a => if a then h else 0) (fun _ => 0) 0 0).sectorCharacter true τ =
        Complex.exp (2 * Real.pi * Complex.I * τ * h) := by
  refine ⟨?_, ?_⟩
  · rw [EdgeTheory.vacuumCharacter, sectorCharacter_scalarEdge]
    simp only [scalarEdge, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero, zero_div,
      sub_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one]
  · rw [sectorCharacter_scalarEdge]
    simp only [↓reduceIte, Complex.ofReal_zero, zero_div, sub_zero, mul_zero, neg_zero,
      Complex.exp_zero, mul_one]

/-- The joint weight spaces span `H_a`: a sector with a nonzero field has a nonzero joint weight
space `H_a(h, h̄)`, so its fields are seen by `χ_a`. -/
theorem exists_weightSpace_ne_bot {L : Type*} (E : EdgeTheory L) (a : L)
    [Nontrivial (E.space a)] : ∃ h hbar : ℂ, E.weightSpace a h hbar ≠ ⊥ := by
  by_contra hc
  simp only [not_exists, ne_eq, not_not] at hc
  have h0 : (⨆ (h : ℂ) (hbar : ℂ), E.weightSpace a h hbar) = ⊤ := E.iSup_weightSpace_eq_top a
  simp only [hc, iSup_bot] at h0
  exact bot_ne_top h0

/-- The diagonal operator `x ↦ (b ↦ w b * x b)` on `B →₀ ℂ`. -/
def diagonal {B : Type} (w : B → ℂ) : Module.End ℂ (B →₀ ℂ) where
  toFun x := Finsupp.onFinset x.support (fun b => w b * x b) fun b hb =>
    Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hb)
  map_add' x y := by ext b; simp only [Finsupp.onFinset_apply, Finsupp.coe_add, Pi.add_apply,
    mul_add]
  map_smul' c x := by ext b; simp only [Finsupp.onFinset_apply, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, RingHom.id_apply, mul_left_comm]

theorem diagonal_apply {B : Type} (w : B → ℂ) (x : B →₀ ℂ) (b : B) :
    diagonal w x b = w b * x b := rfl

theorem diagonal_commute {B : Type} (w v : B → ℂ) : Commute (diagonal w) (diagonal v) := by
  refine LinearMap.ext fun x => Finsupp.ext fun b => ?_
  simp only [Module.End.mul_apply, diagonal_apply]
  ring

theorem pow_sub_diagonal_apply {B : Type} (w : B → ℂ) (h : ℂ) (k : ℕ) (x : B →₀ ℂ) (b : B) :
    ((diagonal w - h • 1) ^ k) x b = (w b - h) ^ k * x b := by
  induction k generalizing x with
  | zero => simp only [pow_zero, Module.End.one_apply, one_mul]
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      diagonal_apply, pow_succ, sub_mul, mul_assoc]

/-- A vector in a generalized eigenspace of a diagonal operator is supported on the basis
vectors of that eigenvalue. -/
theorem support_subset_of_mem_maxGenEigenspace {B : Type} (w : B → ℂ) (h : ℂ) (x : B →₀ ℂ)
    (hx : x ∈ (diagonal w).maxGenEigenspace h) : ↑x.support ⊆ {b | w b = h} := by
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
  intro b hb
  have h0 := congrArg (· b) hk
  simp only [pow_sub_diagonal_apply, Finsupp.coe_zero, Pi.zero_apply, mul_eq_zero] at h0
  rcases h0 with h0 | h0
  · exact sub_eq_zero.mp (pow_eq_zero_iff'.mp h0).1
  · exact absurd h0 (Finsupp.mem_support_iff.mp hb)

/-- The basis vector `b` is an eigenvector of `diagonal w` of eigenvalue `w b`. -/
theorem single_mem_maxGenEigenspace {B : Type} (w : B → ℂ) (b : B) (c : ℂ) :
    Finsupp.single b c ∈ (diagonal w).maxGenEigenspace (w b) := by
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨1, Finsupp.ext fun b' => ?_⟩
  rw [pow_sub_diagonal_apply, Finsupp.coe_zero, Pi.zero_apply, pow_one]
  by_cases hb : b' = b
  · rw [hb, sub_self, zero_mul]
  · rw [Finsupp.single_eq_of_ne hb, mul_zero]

/-- The edge theory on the free `ℂ`-spaces with bases `B a`, on which `L₀`, `L̄₀` are
diagonal with eigenvalues `wt a b`, `wtBar a b`, each joint eigenvalue having finitely many basis
vectors. -/
def diagonalEdge {L : Type} (B : L → Type) (vac : L) (wt wtBar : ∀ a, B a → ℂ)
    (hfin : ∀ a h hbar, {b | wt a b = h ∧ wtBar a b = hbar}.Finite) (c cbar : ℝ) :
    EdgeTheory.{0, 0} L where
  vacuum := vac
  space a := ModuleCat.of ℂ (B a →₀ ℂ)
  weight a := diagonal (wt a)
  weightBar a := diagonal (wtBar a)
  commute_weight a := diagonal_commute _ _
  finiteDimensional_weightSpace a h hbar := by
    have : FiniteDimensional ℂ
        (Finsupp.supported ℂ ℂ {b | wt a b = h ∧ wtBar a b = hbar}) := by
      have := (hfin a h hbar).to_subtype
      exact LinearEquiv.finiteDimensional
        (Finsupp.supportedEquivFinsupp (M := ℂ) (R := ℂ) _).symm
    refine Submodule.finiteDimensional_of_le
      (S₂ := Finsupp.supported ℂ ℂ {b | wt a b = h ∧ wtBar a b = hbar}) fun x hx => ?_
    intro b hb
    exact ⟨support_subset_of_mem_maxGenEigenspace (wt a) h x hx.1 hb,
      support_subset_of_mem_maxGenEigenspace (wtBar a) hbar x hx.2 hb⟩
  iSup_weightSpace_eq_top a := by
    refine eq_top_iff.mpr fun x hx => ?_
    clear hx
    induction x using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | single b c =>
      exact Submodule.mem_iSup_of_mem (wt a b) (Submodule.mem_iSup_of_mem (wtBar a b)
        ⟨single_mem_maxGenEigenspace (wt a) b c, single_mem_maxGenEigenspace (wtBar a) b c⟩)
  centralCharge := c
  centralChargeBar := cbar

/-- A joint weight with no basis vector has a zero weight space. -/
theorem weightSpace_diagonalEdge_eq_bot {L : Type} (B : L → Type) (vac : L)
    (wt wtBar : ∀ a, B a → ℂ) (hfin : ∀ a h hbar, {b | wt a b = h ∧ wtBar a b = hbar}.Finite)
    (c cbar : ℝ) (a : L) (h hbar : ℂ) (hne : ∀ b, ¬ (wt a b = h ∧ wtBar a b = hbar)) :
    (diagonalEdge B vac wt wtBar hfin c cbar).weightSpace a h hbar = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Submodule.mem_bot]
  refine Finsupp.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem fun b hb => hne b ?_)
  exact ⟨support_subset_of_mem_maxGenEigenspace (wt a) h x hx.1 hb,
    support_subset_of_mem_maxGenEigenspace (wtBar a) hbar x hx.2 hb⟩

/-- One sector holding two fields, both of weight `(0, 0)`. -/
def twoVacua (c : ℝ) : EdgeTheory.{0, 0} Unit :=
  diagonalEdge (fun _ => Bool) () (fun _ _ => 0) (fun _ _ => 0) (fun _ _ _ => Set.toFinite _) c 0

/-- Multiplicity: a weight space of dimension `2` contributes `2 q^{-c/24}` to `χ₁`. -/
theorem vacuumCharacter_twoVacua (c : ℝ) (τ : ℍ) :
    (twoVacua c).vacuumCharacter τ =
      2 * Complex.exp (-(2 * Real.pi * Complex.I * τ * (c / 24))) := by
  have hall : ∀ y : Bool →₀ ℂ, y ∈ (diagonal (fun _ : Bool => (0 : ℂ))).maxGenEigenspace 0 := by
    intro y
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨1, Finsupp.ext fun b => ?_⟩
    rw [pow_sub_diagonal_apply, sub_self, pow_one, zero_mul, Finsupp.coe_zero, Pi.zero_apply]
  have htop : (twoVacua c).weightSpace () 0 0 = ⊤ :=
    eq_top_iff.mpr fun x _ => ⟨hall x, hall x⟩
  have hbot : ∀ p : ℂ × ℂ, p ≠ (0, 0) → (twoVacua c).weightSpace () p.1 p.2 = ⊥ :=
    fun p hp => weightSpace_diagonalEdge_eq_bot _ _ _ _ _ _ _ () p.1 p.2
      fun _ h => hp (Prod.ext h.1.symm h.2.symm)
  rw [EdgeTheory.vacuumCharacter, EdgeTheory.sectorCharacter, tsum_eq_single (0, 0)]
  · change (Module.finrank ℂ ((twoVacua c).weightSpace () 0 0) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) * (0 - (c : ℂ) / 24)) *
        Complex.exp (-(2 * Real.pi * Complex.I * conj (τ : ℂ) * (0 - ((0 : ℝ) : ℂ) / 24))) = _
    rw [htop, finrank_top]
    change (Module.finrank ℂ (Bool →₀ ℂ) : ℂ) * _ * _ = _
    rw [Module.finrank_finsupp_self, Fintype.card_bool, Complex.ofReal_zero, zero_div, sub_zero,
      mul_zero, neg_zero, Complex.exp_zero, mul_one, Nat.cast_ofNat]
    congr 2
    ring
  · intro p hp
    change (Module.finrank ℂ ((twoVacua c).weightSpace () p.1 p.2) : ℂ) * _ * _ = 0
    rw [hbot p hp, finrank_bot, Nat.cast_zero, zero_mul, zero_mul]

/-- The level `∑ (i + 1) dᵢ` of the Fock state `α_{-1}^{d₀} α_{-2}^{d₁} ⋯ |0⟩`. -/
def level (d : ℕ →₀ ℕ) : ℕ := Finsupp.weight (fun i : ℕ => i + 1) d

theorem le_level (d : ℕ →₀ ℕ) (i : ℕ) : d i ≤ level d :=
  Finsupp.le_weight _ (Nat.succ_ne_zero i) d

theorem succ_le_level {d : ℕ →₀ ℕ} {i : ℕ} (hi : d i ≠ 0) : i + 1 ≤ level d :=
  Finsupp.le_weight_of_ne_zero' (w := fun i : ℕ => i + 1) hi

/-- Each level of the Fock space has finitely many monomial states. -/
theorem finite_level_eq (n : ℕ) : {d : ℕ →₀ ℕ | level d = n}.Finite := by
  refine (Finset.finite_toSet
    ((Finset.range n).finsupp fun _ => Finset.range (n + 1))).subset fun d hd => ?_
  replace hd : level d = n := hd
  rw [Finset.mem_coe, Finset.mem_finsupp_iff]
  refine ⟨fun i hi => ?_, fun i _ => ?_⟩
  · have := succ_le_level (Finsupp.mem_support_iff.mp hi)
    rw [Finset.mem_range]
    omega
  · have := le_level d i
    rw [Finset.mem_range]
    omega

/-- The chiral free boson, the edge theory of central charge `c = 1`: one (vacuum) sector whose
fields are the Heisenberg Fock space `ℂ[α_{-1}, α_{-2}, …]|0⟩`, `L₀` the level, `L̄₀ = 0`,
`c̄ = 0`; its vacuum character is `η(τ)⁻¹`.
Catalogue: qt-def-vacuum-character-and-sector-character-of-edge-excitations. -/
def freeBoson : EdgeTheory.{0, 0} Unit :=
  diagonalEdge (fun _ => ℕ →₀ ℕ) () (fun _ d => (level d : ℂ)) (fun _ _ => 0)
    (fun _ h hbar => by
      by_cases hh : ∃ n : ℕ, (n : ℂ) = h
      · obtain ⟨n, rfl⟩ := hh
        exact (finite_level_eq n).subset fun d hd => by
          exact_mod_cast hd.1
      · exact Set.finite_empty.subset fun d hd => hh ⟨_, hd.1⟩)
    1 0

/-- The free boson is not degenerate: its vacuum sector, the Fock space, is infinite-dimensional. -/
theorem not_finiteDimensional_freeBoson_space : ¬ FiniteDimensional ℂ (freeBoson.space ()) := by
  intro h
  have : Module.Finite ℂ ((ℕ →₀ ℕ) →₀ ℂ) := h
  have : Finite (ℕ →₀ ℕ) := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℂ))
  exact not_finite (ℕ →₀ ℕ)

/-- The weight `L₀ = (a + k m)² / (2k) + level d` of the state of winding `m` and Fock
monomial `d` in the sector `a` of `U(1)_k`. -/
def compactBosonWeight (k : ℕ) (a : ZMod k) (b : ℤ × (ℕ →₀ ℕ)) : ℂ :=
  (((a.val : ℤ) + k * b.1 : ℤ) : ℂ) ^ 2 / (2 * k) + level b.2

/-- Each weight of `U(1)_k` is carried by finitely many states. -/
theorem finite_compactBosonWeight_eq (k : ℕ) [NeZero k] (a : ZMod k) (h : ℂ) :
    {b | compactBosonWeight k a b = h}.Finite := by
  set n : ℕ := ⌈‖h‖⌉₊
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hT : {m : ℤ | (a.val : ℤ) + k * m ∈ Set.Icc (-(2 * k * n : ℤ)) (2 * k * n)}.Finite := by
    refine (Set.finite_Icc _ _).preimage fun m₁ _ m₂ _ hm => ?_
    have hk' : (k : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne k
    exact mul_left_cancel₀ hk' (add_left_cancel hm)
  have hU : {d : ℕ →₀ ℕ | level d ≤ n}.Finite :=
    (Set.Finite.biUnion (Finset.finite_toSet (Finset.range (n + 1))) fun j _ =>
      finite_level_eq j).subset fun d hd =>
        Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))) rfl
  refine (hT.prod hU).subset fun ⟨m, d⟩ hb => ?_
  replace hb : compactBosonWeight k a (m, d) = h := hb
  set t : ℤ := (a.val : ℤ) + k * m with ht
  have hx : ((t : ℝ) ^ 2 / (2 * k) + level d : ℝ) = ‖h‖ := by
    have e : compactBosonWeight k a (m, d) = (((t : ℝ) ^ 2 / (2 * k) + level d : ℝ) : ℂ) := by
      simp only [compactBosonWeight, ht]
      push_cast
      ring
    rw [← hb, e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hn : ‖h‖ ≤ n := Nat.le_ceil _
  have hq : 0 ≤ (t : ℝ) ^ 2 / (2 * k) := by positivity
  have hl : (0 : ℝ) ≤ level d := Nat.cast_nonneg _
  have h2 : (t : ℝ) ^ 2 ≤ 2 * k * n := by
    have : (t : ℝ) ^ 2 / (2 * k) ≤ n := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  refine ⟨?_, ?_⟩
  · show t ∈ Set.Icc _ _
    have h3 : t ^ 2 ≤ 2 * k * n := by exact_mod_cast h2
    have h4 : |t| ≤ t ^ 2 := by rw [Int.abs_eq_natAbs]; exact Int.natAbs_le_self_sq t
    rw [Set.mem_Icc, ← abs_le]
    linarith
  · show level d ≤ n
    exact_mod_cast (show (level d : ℝ) ≤ n by linarith)

/-- The compact chiral boson `U(1)_k`, the edge theory of the `U(1)_k` anyon model (`k ≥ 1`): the
sectors are `a ∈ ZMod k`, `H_a = ⊕_{m ∈ ℤ} Fock` with basis the pairs (winding `m`, Fock monomial
`d`), `L₀ = (a + k m)²/(2k) + level d`, `L̄₀ = 0`, `c = 1`, `c̄ = 0`; `χ_a = θ_{a/k}/η` in
the usual normalisation, with `θ_{a/k}(τ) = ∑_m q^{k (m + a/k)²/2}`.
Catalogue: qt-def-vacuum-character-and-sector-character-of-edge-excitations. -/
def compactBoson (k : ℕ) [NeZero k] : EdgeTheory.{0, 0} (ZMod k) :=
  diagonalEdge (fun _ => ℤ × (ℕ →₀ ℕ)) 0 (compactBosonWeight k) (fun _ _ => 0)
    (fun a h _ => (finite_compactBosonWeight_eq k a h).subset fun _ hb => hb.1) 1 0

/-- The sectors of `U(1)_k` are separated: the vacuum sector alone holds a field of weight
`(0, 0)` (the vacuum state), so `χ_a ≠ χ₁` for `a ≠ 0` already at leading order. -/
theorem weightSpace_compactBoson_zero_ne_bot_iff (k : ℕ) [NeZero k] (a : ZMod k) :
    (compactBoson k).weightSpace a 0 0 ≠ ⊥ ↔ a = 0 := by
  constructor
  · intro hne
    by_contra ha
    refine hne (weightSpace_diagonalEdge_eq_bot _ _ _ _ _ _ _ a 0 0 fun ⟨m, d⟩ hb => ?_)
    have hb1 : compactBosonWeight k a (m, d) = 0 := hb.1
    have ht : (a.val : ℤ) + k * m ≠ 0 := by
      intro ht
      have hdvd : (k : ℤ) ∣ a.val := ⟨-m, by linarith⟩
      have hval : a.val = 0 := by
        have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by
          simp only [Int.natAbs_natCast]; exact ZMod.val_lt a)
        exact_mod_cast this
      exact ha ((ZMod.val_eq_zero a).mp hval)
    have hpos : (0 : ℝ) < ((((a.val : ℤ) + k * m : ℤ) : ℝ) ^ 2 / (2 * k) + level d : ℝ) := by
      have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
      have : (0 : ℝ) < (((a.val : ℤ) + k * m : ℤ) : ℝ) ^ 2 := by
        have : (((a.val : ℤ) + k * m : ℤ) : ℝ) ≠ 0 := by exact_mod_cast ht
        positivity
      positivity
    refine hpos.ne' ?_
    have e : compactBosonWeight k a (m, d) =
        ((((((a.val : ℤ) + k * m : ℤ) : ℝ) ^ 2 / (2 * k) + level d : ℝ)) : ℂ) := by
      simp only [compactBosonWeight]
      push_cast
      ring
    exact_mod_cast e.symm.trans hb1
  · rintro rfl hbot
    have hmem : Finsupp.single ((0 : ℤ), (0 : ℕ →₀ ℕ)) (1 : ℂ) ∈
        (compactBoson k).weightSpace 0 0 0 := by
      have h0 : compactBosonWeight k 0 (0, 0) = 0 := by
        simp only [compactBosonWeight, ZMod.val_zero, mul_zero, add_zero,
          Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
          level, map_zero, CharP.cast_eq_zero]
      refine ⟨?_, single_mem_maxGenEigenspace (fun _ => (0 : ℂ)) _ 1⟩
      have := single_mem_maxGenEigenspace (compactBosonWeight k 0) ((0 : ℤ), (0 : ℕ →₀ ℕ)) 1
      rwa [h0] at this
    rw [hbot] at hmem
    have h1 : (Finsupp.single ((0 : ℤ), (0 : ℕ →₀ ℕ)) (1 : ℂ) : ℤ × (ℕ →₀ ℕ) →₀ ℂ) = 0 :=
      (Submodule.mem_bot (R := ℂ) (M := (compactBoson k).space 0)).mp hmem
    exact one_ne_zero (Finsupp.single_eq_zero.mp h1)

end CFT.EdgeTheory.Sanity
