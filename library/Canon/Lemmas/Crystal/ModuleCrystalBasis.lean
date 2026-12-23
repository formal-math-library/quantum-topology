/-
Crystal bases of the modules of a quantum group: the integrable highest weight modules.
-/
import Canon.Crystal.CrystalBasis
import Canon.Lemmas.Crystal.RootFormCrystal
import Canon.Lemmas.Crystal.CrystalBasisImage
import Canon.Lemmas.Crystal.CrystalImage
import Canon.Lemmas.Crystal.Loop.Infinity
import Canon.Lemmas.QuantumGroup.IntegrableRep

/-!
# The crystal basis of `V(λ)` as a module over the quantum group

The grand loop gives the crystal basis `(L(λ), B(λ))` of `V(λ)` for the weight spaces
`V(λ)_{λ - ν}` indexed by the sums `ν` of simple roots.  Each of these lies in a weight space of
the torus of the quantum group, so `(L(λ), B(λ))` is a crystal basis of the module `V(λ)` over
the quantum group, in the sense of `QuantumGroup.IsCrystalBasis`.

## Main results

* `Crystal.IsCrystalBasis.mono_weight`: a crystal basis for a family of subspaces is a crystal
  basis for every coarser family.
* `QuantumGroup.IntegrableModule.RootForm.LoopOutput.uqIsCrystalBasis`: `(L(λ), B(λ))` is a crystal basis
  of the module `V(λ)` over the quantum group.
* `QuantumGroup.IntegrableModule.RootForm.LoopOutput.exists_sum_smul_vector` and
  `QuantumGroup.IntegrableModule.RootForm.LoopOutput.exists_smul_vector_of_mem_crystal`: the weight
  decomposition of `L(λ)` and of `B(λ)` along the spaces `V(λ)_{λ - ν} = f_ν v_λ` themselves.
* `QuantumGroup.LusztigAlgebraB.mem_crystalLattice_inf_weightSpace_zero_iff`: the lattice `L(∞)`
  meets the weight zero part of the negative part in `A₀ 1`.
-/

namespace Crystal

open scoped Pointwise

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V] [Module ℚ V]
variable {ω ω' ι : Type*} {W : ω → Submodule (RatFunc ℚ) V} {W' : ω' → Submodule (RatFunc ℚ) V}
variable {e f : ι → Module.End (RatFunc ℚ) V} {L : Submodule regularAtZero V}
variable {B : Set (V ⧸ (RatFunc.X : RatFunc ℚ) • L)}

/-- A crystal basis for the subspaces `W μ` is a crystal basis for every family of subspaces
`W' μ'` such that each `W μ` lies in some `W' μ'`. -/
theorem IsCrystalBasis.mono_weight (h : IsCrystalBasis W e f L B)
    (hW : ∀ μ, ∃ μ', W μ ≤ W' μ') : IsCrystalBasis W' e f L B where
  lattice := h.lattice
  basis_indep := h.basis_indep
  basis_span := h.basis_span
  basis_mem := fun b hb => by
    obtain ⟨μ, x, hx, hxW, hxb⟩ := h.basis_mem b hb
    obtain ⟨μ', hμ⟩ := hW μ
    exact ⟨μ', x, hx, hμ hxW, hxb⟩
  weight_sum := by
    refine le_antisymm ?_ (iSup_le fun μ' => inf_le_left)
    intro x hx
    rw [h.weight_sum] at hx
    refine (iSup_le fun μ => ?_ :
      (⨆ μ, L ⊓ (W μ).restrictScalars regularAtZero) ≤
        ⨆ μ', L ⊓ (W' μ').restrictScalars regularAtZero) hx
    obtain ⟨μ', hμ⟩ := hW μ
    exact le_trans (inf_le_inf_left L fun y hy => hμ hy)
      (le_iSup (fun μ' => L ⊓ (W' μ').restrictScalars regularAtZero) μ')
  stable_e := h.stable_e
  stable_f := h.stable_f
  e_basis := h.e_basis
  f_basis := h.f_basis
  f_eq_iff := h.f_eq_iff

end Crystal

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped Pointwise

variable {I : Type*} {C : CartanDatum I}

/-- **The crystal basis of the module `V(λ)`.**  If `(L(λ), B(λ))` is a crystal basis of `V(λ)`
for the weight spaces `V(λ)_{λ - ν}`, it is a crystal basis of the module `V(λ)` over the
quantum group: each `V(λ)_{λ - ν}` lies in a weight space of the torus. -/
theorem LoopOutput.uqIsCrystalBasis (h : LoopOutput C) (n : I → ℕ) :
    IsCrystalBasis (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) (crystalLattice C n)
      (crystal C n) := by
  rw [isCrystalBasis_iff_ambient, image_toAmbient_crystal]
  exact (h.basis n).mono_weight fun ν =>
    ⟨rootWeight C n - ν.sum fun j k => (k : ℤ) • (RootDatum.rootLattice C).pairing j,
      weightSpace_le_uq_weightSpace C n (RootDatum.rootLattice C) (rootWeight_root C n) ν⟩

/-- **The weight decomposition of `L(λ)`.**  Every element of `L(λ)` is a finite sum of vectors
`P_ν • v_λ` lying in `L(λ)`, with `P_ν` in the weight space `f_ν` of the negative part: `L(λ)` is
the sum of its parts in the spaces `V(λ)_{λ - ν} = f_ν v_λ`. -/
theorem LoopOutput.exists_sum_smul_vector (h : LoopOutput C) (n : I → ℕ)
    {x : IntegrableModule.RootForm C n} (hx : x ∈ crystalLattice C n) :
    ∃ (s : Finset (I →₀ ℕ)) (P : (I →₀ ℕ) → LusztigAlgebraB C),
      (∀ ν ∈ s, P ν ∈ LusztigAlgebraB.weightSpace C ν ∧
        P ν • vector C n ∈ crystalLattice C n) ∧
      x = ∑ ν ∈ s, P ν • vector C n := by
  rw [(h.basis n).weight_sum, Submodule.mem_iSup_iff_exists_finsupp] at hx
  obtain ⟨f, hf, rfl⟩ := hx
  have hP : ∀ ν, ∃ P ∈ LusztigAlgebraB.weightSpace C ν, P • vector C n = f ν := fun ν =>
    exists_smul_vector_of_mem_weightSpace C n (hf ν).2
  choose P hPw hPf using hP
  refine ⟨f.support, P, fun ν _ => ⟨hPw ν, ?_⟩, ?_⟩
  · rw [hPf ν]
    exact (hf ν).1
  · rw [Finsupp.sum]
    exact Finset.sum_congr rfl fun ν _ => (hPf ν).symm

/-- **The members of `B(λ)` are classes of weight vectors.**  Every member of `B(λ)` is the
class of a vector `P • v_λ` of `L(λ)` with `P` in some weight space `f_ν` of the negative
part. -/
theorem LoopOutput.exists_smul_vector_of_mem_crystal (h : LoopOutput C) (n : I → ℕ)
    {b : ↥(crystalLattice C n) ⧸ Submodule.comap (crystalLattice C n).subtype
      ((RatFunc.X : RatFunc ℚ) • crystalLattice C n)} (hb : b ∈ crystal C n) :
    ∃ ν, ∃ P ∈ LusztigAlgebraB.weightSpace C ν, ∃ y : crystalLattice C n,
      (y : IntegrableModule.RootForm C n) = P • vector C n ∧ Submodule.Quotient.mk y = b := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  obtain ⟨ν, x, hxL, hxW, hxy⟩ := (h.basis n).basis_mem _ ((mk_mem_crystal_iff C n y).mp hb)
  obtain ⟨P, hP, hPx⟩ := exists_smul_vector_of_mem_weightSpace C n hxW
  exact ⟨ν, P, hP, ⟨x, hxL⟩, hPx.symm, (Crystal.mk_eq_mk_iff _ _).mpr hxy⟩

end IntegrableModule.RootForm

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- The lattice `L(∞)` meets the weight zero part of the negative part in `A₀ 1`. -/
theorem mem_crystalLattice_inf_weightSpace_zero_iff (x : LusztigAlgebraB C) :
    x ∈ crystalLattice C ∧ x ∈ weightSpace C 0 ↔
      x ∈ Submodule.span Crystal.regularAtZero {(1 : LusztigAlgebraB C)} := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hL, h0⟩ := h
    rw [weightSpace_zero, Submodule.mem_span_singleton] at h0
    obtain ⟨c, rfl⟩ := h0
    have h1 := form_one_mem_regularAtZero C hL
    rw [map_smul, form_one_one, smul_eq_mul, mul_one] at h1
    exact Submodule.mem_span_singleton.mpr ⟨⟨c, h1⟩, rfl⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp h
    exact ⟨(crystalLattice C).smul_mem a (Crystal.mem_monomialSpan_self (kashiwaraF C) 1),
      (weightSpace C 0).smul_mem (a : RatFunc ℚ) (one_mem_weightSpace C)⟩

end LusztigAlgebraB

end QuantumGroup
