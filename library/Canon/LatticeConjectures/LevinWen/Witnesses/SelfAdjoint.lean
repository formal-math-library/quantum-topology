/-
The Levin–Wen Hamiltonian is self-adjoint.
-/
import Canon.LatticeConjectures.LevinWen.Witnesses.WholeSpace
import Canon.Lemmas.LatticeConjectures.LevinWen.General.NetAdjoint

/-!
# The Levin–Wen Hamiltonian is self-adjoint

Between configurations admissible at the corners of a face the plaquette operator of the face has
the entries of the plaquette operator of its region, which is self-adjoint; between all others it
vanishes both ways. The vertex projections are diagonal with real entries.

## Main results

* `LatticeConjectures.LevinWenNet.isSelfAdjoint_plaquetteOp`: each plaquette operator.
* `LatticeConjectures.LevinWenNet.isSelfAdjoint_levinWenHamiltonian`: the Hamiltonian.
-/

namespace LatticeConjectures.LevinWenNet

open FusionTheory CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [DecidableEq F] {T : FusionTheory M} {Γ : CombinatorialMapB D V E F}
  (hΓ : Γ.IsTrivalent) (b : {dir : E → D // Γ.IsBranching dir})
include hΓ

/-- **The matrix of each plaquette operator is Hermitian.** -/
theorem isHermitian_plaquetteOp (p : F) :
    ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (T.plaquetteOp Γ b p)).IsHermitian := by
  classical
  set A := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (T.plaquetteOp Γ b p) with hA
  have hR := isRegion_of_faces Γ ({p} : Finset F)
  have hp : ∀ d, Γ.face d = p → d ∈ regionDarts Γ {p} := fun d hd =>
    mem_regionDarts_of_mem Γ (Finset.mem_singleton_self p) (Or.inl hd)
  ext c' c
  rw [Matrix.conjTranspose_apply]
  by_cases hadm : ∀ v ∈ regionVerts Γ {p}, T.IsAdmissibleAt Γ b.1 c' v ∧
      T.IsAdmissibleAt Γ b.1 c v
  · let y₀ : V → State T := fun _ => ⟨T.one, T.one, T.one, T.unitR T.one⟩
    rw [hA, plaquetteOp_apply_eq_netPlaquette hΓ b hR hp (fun v hv => (hadm v hv).2)
        (fun v hv => (hadm v hv).1) y₀,
      plaquetteOp_apply_eq_netPlaquette hΓ b hR hp (fun v hv => (hadm v hv).1)
        (fun v hv => (hadm v hv).2) y₀, apply_ite Star.star, star_zero,
      ← Matrix.conjTranspose_apply, conjTranspose_netPlaquette hΓ b.2 hR]
    exact if_congr (by simp only [eq_comm]) rfl rfl
  · have hzero : ∀ x' x, (x' = c' ∧ x = c) ∨ (x' = c ∧ x = c') → A x' x = 0 := by
      intro x' x hx
      by_contra hne
      obtain ⟨hiff, hface⟩ := isAdmissibleAt_of_plaquetteOp_ne_zero hΓ b hne
      refine hadm fun v hv => ?_
      simp only [regionVerts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hv
      obtain ⟨d, hd, rfl⟩ := hv
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(hiff _).2 (hface d hd), hface d hd⟩
      · exact ⟨hface d hd, (hiff _).2 (hface d hd)⟩
    rw [hzero c' c (Or.inl ⟨rfl, rfl⟩), hzero c c' (Or.inr ⟨rfl, rfl⟩), star_zero]

/-- **Each plaquette operator is self-adjoint.** -/
theorem isSelfAdjoint_plaquetteOp (p : F) : IsSelfAdjoint (T.plaquetteOp Γ b p) := by
  rw [← (Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply (T.plaquetteOp Γ b p)]
  exact IsSelfAdjoint.map (isHermitian_plaquetteOp hΓ b p) (Matrix.toEuclideanCLM (𝕜 := ℂ))

/-- **The Levin–Wen Hamiltonian of every fusion theory is self-adjoint.** -/
theorem isSelfAdjoint_levinWenHamiltonian [Fintype F] :
    IsSelfAdjoint (T.levinWenHamiltonian Γ b) := by
  rw [← (Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply (T.levinWenHamiltonian Γ b)]
  refine IsSelfAdjoint.map ?_ (Matrix.toEuclideanCLM (𝕜 := ℂ))
  simp only [levinWenHamiltonian, map_sub, map_neg, map_sum, vertexProj,
    StarAlgEquiv.symm_apply_apply]
  refine (IsSelfAdjoint.neg (isSelfAdjoint_sum _ fun v _ => ?_)).sub
    (isSelfAdjoint_sum _ fun p _ => isHermitian_plaquetteOp hΓ b p)
  exact Matrix.isHermitian_diagonal_iff.2 fun c => by
    split_ifs
    exacts [IsSelfAdjoint.one ℂ, IsSelfAdjoint.zero ℂ]

end LatticeConjectures.LevinWenNet
