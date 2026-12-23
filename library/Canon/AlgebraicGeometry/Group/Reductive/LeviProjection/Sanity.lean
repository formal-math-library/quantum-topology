import Canon.Lemmas.ComplementaryLemmas.Semisimplification.Projection
import Canon.Lemmas.ComplementaryLemmas.Semisimplification.Unipotent

/-!
# The projection of a parabolic subgroup to its Levi subgroup: tests

The projection `P(λ) → M(λ)` is the limit of `λ(t) x λ(t)⁻¹` at `t = 0`, it is the identity on
`M(λ)`, its kernel is a unipotent complement of `M(λ)`, and it depends only on `P(λ)` and `M(λ)`.
On the upper triangular matrices of `GL₂(ℂ)` it keeps the diagonal.
-/

noncomputable section

namespace ComplementaryLemmas.LeviProjectionSanity

open Matrix Matrix.GeneralLinearGroup ComplementaryLemmas.Cocharacter ComplementaryLemmas.Unipotent Topology

variable {n k : Type*} [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] {L : Subgroup (GL n k)}
  (c : Cocharacter L) (hL : IsClosed[LinearAlgebraicGroup.zariskiTopology n k] (L : Set (GL n k)))

/-- Along `t ↦ λ(t) x λ(t)⁻¹` every regular function is a polynomial in `t`, and its value at `0` is
the value of the function at the projection of `x`. -/
theorem exists_polynomial_leviProjection (x : c.parabolic) {f : GL n k → k}
    (hf : f ∈ LinearAlgebraicGroup.regularFunctions n k) : ∃ p : Polynomial k,
      p.eval 0 = f (leviProjection c hL x : L) ∧ ∀ t : kˣ, p.eval (t : k) =
        f (c.conj * diagonalPow c.weight t * c.conj⁻¹ * (x : L) *
          (c.conj * diagonalPow c.weight t * c.conj⁻¹)⁻¹) :=
  exists_polynomial c x hf

/-- The projection is the identity on `M(λ)`. -/
theorem leviProjection_of_mem (x : c.parabolic) (hx : (x : L) ∈ c.levi) :
    (leviProjection c hL x : L) = x :=
  leviProjection_of_mem_levi c hL x hx

/-- `P(λ)` is the semidirect product of `M(λ)` and the kernel of the projection. -/
theorem isComplement_levi_ker :
    Subgroup.IsComplement' (c.levi.subgroupOf c.parabolic) (leviProjection c hL).ker := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · rw [Subgroup.disjoint_def]
    intro x hx hx'
    apply Subtype.ext
    rw [← leviProjection_of_mem c hL x hx, MonoidHom.mem_ker.1 hx']
    rfl
  · refine Set.eq_univ_of_forall fun x => ?_
    let m : c.parabolic := ⟨leviProjection c hL x, levi_le_parabolic c (leviProjection c hL x).2⟩
    have hm : leviProjection c hL m = leviProjection c hL x :=
      Subtype.ext (leviProjection_of_mem c hL m (leviProjection c hL x).2)
    have hk : m⁻¹ * x ∈ (leviProjection c hL).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hm, inv_mul_cancel]
    exact Set.mem_mul.2 ⟨m, (leviProjection c hL x).2, m⁻¹ * x, hk, mul_inv_cancel_left m x⟩

/-- The kernel of the projection consists of unipotent matrices. -/
theorem isNilpotent_of_mem_ker (x : c.parabolic) (hx : x ∈ (leviProjection c hL).ker) :
    IsNilpotent ((((x : L) : GL n k) : Matrix n n k) - 1) :=
  isNilpotent_of_limit_eq_one c x
    (congrArg (fun y : c.levi => ((y : L) : GL n k)) (MonoidHom.mem_ker.1 hx))

/-- Two cocharacters with the same parabolic and the same Levi subgroup have the same
projection. -/
theorem leviProjection_eq (c' : Cocharacter L) (hM : c'.levi = c.levi) (x : c.parabolic)
    (hx : (x : L) ∈ c'.parabolic) :
    (leviProjection c hL x : L) = leviProjection c' hL ⟨x, hx⟩ :=
  Subtype.ext (limit_eq_of_levi_eq c hL hM x ⟨x, hx⟩ rfl)

theorem isClosed_top :
    IsClosed[LinearAlgebraicGroup.zariskiTopology n k] ((⊤ : Subgroup (GL n k)) : Set (GL n k)) :=
  @isClosed_univ _ (LinearAlgebraicGroup.zariskiTopology n k)

/-- On the upper triangular matrices of `GL₂(ℂ)` the projection keeps the diagonal entries and
replaces the other ones by zero. -/
theorem leviProjection_cocharacter (x : cocharacter.parabolic) :
    (((leviProjection cocharacter isClosed_top x : (⊤ : Subgroup (GL (Fin 2) ℂ))) :
      GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        diagonal fun i => ((x : (⊤ : Subgroup (GL (Fin 2) ℂ))) : GL (Fin 2) ℂ) i i := by
  rw [coe_leviProjection, coe_limit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cocharacter, weightBlocks]

/-- The projection of `[[1, 1], [0, 1]]` is trivial. -/
theorem leviProjection_shear :
    leviProjection cocharacter isClosed_top ⟨shear, (mem_parabolic_cocharacter _).2 rfl⟩ = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  rw [leviProjection_cocharacter]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_shear]

end ComplementaryLemmas.LeviProjectionSanity

end
