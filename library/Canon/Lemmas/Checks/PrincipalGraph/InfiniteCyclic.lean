import Canon.PrincipalGraph.Dynkin
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RepresentationTheory.Invariants

/-!
# The McKay graph of an infinite cyclic subgroup of `SU(2)`

Jones, Morrison and Snyder (p. 20) get the principal graphs of index four from subgroups of `SU(2)`:
the vertices are irreducible representations, and the edges count how often one of them occurs in
the tensor product of another one with `ℂ²`. The infinite cyclic group gives the two-sided infinite
path. Here the group may be any infinite group of diagonal matrices, and the vertex `n` is its
character `z ↦ zⁿ`.

## Main results

* `Checks.PrincipalGraph.finrank_intertwiningMap_eq_adj`: the numbers of edges are these
  multiplicities.
-/

noncomputable section

namespace Checks.PrincipalGraph

open Matrix Module PointedGraph Representation TensorProduct

/-- The diagonal matrix in `SU(2)` with the entries `z` and `z⁻¹`. -/
def torus : Circle →* specialUnitaryGroup (Fin 2) ℂ where
  toFun z := ⟨diagonal ![(z : ℂ), (z⁻¹ : Circle)], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, star_eq_conjTranspose,
      diagonal_conjTranspose, diagonal_mul_diagonal, det_diagonal]
    refine ⟨?_, by simp⟩
    rw [← diagonal_one]
    congr 1
    ext i
    fin_cases i <;> simp [Complex.mul_conj', ← mul_inv, Circle.norm_coe]⟩
  map_one' := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  map_mul' z w := Subtype.ext (by
    simp only [Submonoid.coe_mul, diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i <;> simp [mul_comm])

variable (H : Subgroup Circle)

/-- A group of diagonal matrices acts on `ℂ²`. -/
def plane : Representation ℂ H (Fin 2 → ℂ) :=
  (toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] _).toMonoidHom.comp
    ((specialUnitaryGroup (Fin 2) ℂ).subtype.comp (torus.comp H.subtype))

/-- The one-dimensional representation `z ↦ zⁿ`. -/
def weight (n : ℤ) : Representation ℂ H ℂ :=
  (Algebra.lmul ℂ ℂ).toMonoidHom.comp (Circle.coeHom.comp ((zpowGroupHom n).comp H.subtype))

variable {H}

/-- An element `z` multiplies the first coordinate of a vector of `ℂ²` by `z` and the second by
`z⁻¹`. -/
theorem plane_apply (z : H) (v : Fin 2 → ℂ) :
    plane H z v = ![(z : ℂ) * v 0, (z : ℂ)⁻¹ * v 1] := by
  ext i
  fin_cases i <;> simp [plane, torus, toLinAlgEquiv'_apply, mulVec_diagonal]

/-- In the representation `weight H n` an element `z` acts as multiplication by `zⁿ`. -/
theorem weight_apply (n : ℤ) (z : H) (c : ℂ) : weight H n z c = (z : ℂ) ^ n * c := by
  simp [weight, show Circle.coeHom z = (z : ℂ) from rfl]

/-- Two characters `z ↦ zⁿ` of an infinite group are different. -/
theorem exists_zpow_ne [Infinite H] {m n : ℤ} (h : m ≠ n) :
    ∃ z : H, (z : ℂ) ^ m ≠ (z : ℂ) ^ n := by
  by_contra! hz
  have hz' (z : H) : (z : ℂ) ^ (m - n).natAbs = 1 := by
    have h1 : (z : ℂ) ^ (m - n) = 1 := by
      rw [zpow_sub₀ z.1.coe_ne_zero, hz, div_self (zpow_ne_zero _ z.1.coe_ne_zero)]
    obtain h2 | h2 := Int.natAbs_eq (m - n) <;> rw [h2] at h1
    · exact_mod_cast h1
    · rwa [zpow_neg, inv_eq_one, zpow_natCast] at h1
  have hpos : 0 < (m - n).natAbs := by omega
  refine Set.infinite_range_of_injective (f := fun z : H => (z : ℂ))
    (Circle.coe_injective.comp Subtype.val_injective)
    ((Polynomial.nthRootsFinset (m - n).natAbs (1 : ℂ)).finite_toSet.subset ?_)
  rintro _ ⟨z, rfl⟩
  exact (Polynomial.mem_nthRootsFinset hpos _).2 (hz' z)

/-- The vector that stands for an intertwining map from a character. -/
def vector (m n : ℤ) :
    IntertwiningMap (weight H n) ((weight H m).tprod (plane H)) →ₗ[ℂ] Fin 2 → ℂ where
  toFun f := TensorProduct.lid ℂ _ (f 1)
  map_add' f g := by simp
  map_smul' c f := by simp

/-- An intertwining map from a character is determined by the vector that stands for it. -/
theorem vector_injective (m n : ℤ) : Function.Injective (vector (H := H) m n) := fun f g h => by
  refine IntertwiningMap.ext (LinearMap.ext_ring ?_)
  exact (TensorProduct.lid ℂ _).injective h

/-- The vectors of intertwining maps are those of the right weight. -/
theorem mem_range_vector (m n : ℤ) (v : Fin 2 → ℂ) :
    v ∈ LinearMap.range (vector (H := H) m n) ↔
      ∀ z : H, (z : ℂ) ^ n • v = (z : ℂ) ^ m • ![(z : ℂ) * v 0, (z : ℂ)⁻¹ * v 1] := by
  have key (z : H) (w : Fin 2 → ℂ) : ((weight H m).tprod (plane H)) z (1 ⊗ₜ w) =
      1 ⊗ₜ[ℂ] ((z : ℂ) ^ m • ![(z : ℂ) * w 0, (z : ℂ)⁻¹ * w 1]) := by
    rw [Representation.tprod_apply, map_tmul, weight_apply, plane_apply, mul_one, tmul_smul,
      smul_tmul', smul_eq_mul, mul_one]
  constructor
  · rintro ⟨f, rfl⟩ z
    have h := IntertwiningMap.isIntertwining _ _ f z 1
    have h1 : f 1 = 1 ⊗ₜ vector m n f := ((TensorProduct.lid ℂ _).symm_apply_apply _).symm
    rw [weight_apply, ← smul_eq_mul, map_smul, h1, key] at h
    simpa using congrArg (TensorProduct.lid ℂ _) h
  · intro h
    refine ⟨LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      (LinearMap.toSpanSingleton ℂ _ (1 ⊗ₜ v)) fun z c => ?_, by simp [vector]⟩
    rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, map_smul, key, ← h,
      weight_apply, mul_comm, mul_smul, tmul_smul]

/-- The multiplicity of the character `n` in the tensor product of the character `m` with `ℂ²` is
the number of edges between `m` and `n` in the two-sided infinite path. -/
theorem finrank_intertwiningMap_eq_adj [Infinite H] (m n : ℤ) :
    finrank ℂ (IntertwiningMap (weight H n) ((weight H m).tprod (plane H))) =
      dynkinAInftyInfty.adj m n := by
  have hadj : dynkinAInftyInfty.adj m n = if n = m + 1 ∨ n = m - 1 then 1 else 0 := by
    simp only [dynkinAInftyInfty, ofSimpleGraph, SimpleGraph.adjMatrix_apply,
      SimpleGraph.fromRel_adj]
    congr 1
    simp only [eq_iff_iff]
    omega
  have h0 {v} (hv : v ∈ LinearMap.range (vector (H := H) m n)) (h : n ≠ m + 1) : v 0 = 0 := by
    obtain ⟨z, hz⟩ := exists_zpow_ne (H := H) h
    have := congrFun ((mem_range_vector m n v).1 hv z) 0
    by_contra hv0
    refine hz (mul_right_cancel₀ hv0 ?_)
    rw [zpow_add_one₀ z.1.coe_ne_zero, mul_assoc]
    simpa using this
  have h1 {v} (hv : v ∈ LinearMap.range (vector (H := H) m n)) (h : n ≠ m - 1) : v 1 = 0 := by
    obtain ⟨z, hz⟩ := exists_zpow_ne (H := H) h
    have := congrFun ((mem_range_vector m n v).1 hv z) 1
    by_contra hv1
    refine hz (mul_right_cancel₀ hv1 ?_)
    rw [zpow_sub_one₀ z.1.coe_ne_zero, mul_assoc]
    simpa using this
  rw [← LinearMap.finrank_range_of_inj (vector_injective (H := H) m n), hadj]
  by_cases hn : n = m + 1
  · have hmem : Pi.single 0 1 ∈ LinearMap.range (vector (H := H) m n) :=
      (mem_range_vector m n _).2 fun z => by
        ext i
        fin_cases i <;> simp [hn, zpow_add_one₀ z.1.coe_ne_zero]
    rw [if_pos (Or.inl hn)]
    refine (finrank_eq_one_iff_of_nonzero' ⟨_, hmem⟩ fun h => ?_).2 fun w =>
      ⟨w.1 0, Subtype.ext ?_⟩
    · simpa using congrFun (congrArg Subtype.val h) 0
    · ext i
      fin_cases i <;> simp [h1 w.2 (by omega)]
  by_cases hn' : n = m - 1
  · have hmem : Pi.single 1 1 ∈ LinearMap.range (vector (H := H) m n) :=
      (mem_range_vector m n _).2 fun z => by
        ext i
        fin_cases i <;> simp [hn', zpow_sub_one₀ z.1.coe_ne_zero]
    rw [if_pos (Or.inr hn')]
    refine (finrank_eq_one_iff_of_nonzero' ⟨_, hmem⟩ fun h => ?_).2 fun w =>
      ⟨w.1 1, Subtype.ext ?_⟩
    · simpa using congrFun (congrArg Subtype.val h) 1
    · ext i
      fin_cases i <;> simp [h0 w.2 hn]
  rw [if_neg (by tauto), Submodule.finrank_eq_zero, eq_bot_iff]
  intro v hv
  ext i
  fin_cases i
  · exact h0 hv hn
  · exact h1 hv hn'

end Checks.PrincipalGraph
