/-
Tests for the ground space of the Walker–Wang model.
-/
import Canon.FusionTheory.WalkerWang.GroundSpace
import Canon.Lemmas.FusionTheory.WalkerWang.SemionTheta
import Canon.Lemmas.FusionTheory.WalkerWang.Assembly
import Canon.Lemmas.FusionTheory.WalkerWang.FusionFuses
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingFuses
import Canon.Lemmas.FusionTheory.WalkerWang.VisitUnitary
import Canon.Lemmas.FusionTheory.WalkerWang.SemionHamiltonian
import Canon.FusionTheory.WalkerWang.Sanity

/-!
# Tests: the ground space of the Walker–Wang model

* the vectors of the ground space have the energy `-(|V| + |P|)`;
* semions on the theta graph without plaquettes: a configuration is a ground vector exactly when
  its labels fuse at the vertices;
* with the plaquette of a loop wound round a leg the vacuum configuration leaves it, and the
  image of the vacuum under this plaquette, a superposition with the loop, is a ground vector;
* with one label every plaquette operator fixes everything: for the three faces of the theta
  graph, a cellulation of the sphere, the ground space is a line.
-/

namespace FusionTheory

namespace GroundSpaceTest

open CombinatorialMapB CombinatorialMapB.ThetaSphere WalkerWangTest Matrix

universe u

set_option synthInstance.maxSize 2000

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {P : Type*}

/-- On a ground vector every projection of the Hamiltonian is `1`, so it has the energy
`-(|V| + |P|)`. -/
theorem hamiltonian_eq_of_mem [Fintype P] (T : FusionTheory M) (B : T.Braiding)
    (Γ : CombinatorialMapB D V E F) (b : {dir : E → D // Γ.IsBranching dir})
    (L : Γ.PlaquetteSystem P) {w} (hw : w ∈ T.walkerWangGroundSpace B Γ b L) :
    T.walkerWangHamiltonian B Γ b L w = -((Fintype.card V + Fintype.card P : ℂ)) • w := by
  simp only [walkerWangGroundSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, Module.End.one_apply, ContinuousLinearMap.coe_coe, sub_eq_zero] at hw
  simp only [walkerWangHamiltonian, _root_.sub_apply, _root_.neg_apply,
    FunLike.coe_sum, Finset.sum_apply, hw.1, hw.2, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ]
  module

/-- Semions on the theta graph without plaquettes: a configuration is a ground vector exactly
when the labels fuse at the vertices. -/
theorem single_mem_emptySystem_iff (l : Fin 3 → ℤˣ) :
    EuclideanSpace.single (config l) (1 : ℂ) ∈
        semion.walkerWangGroundSpace semionBraiding thetaSphere thetaBranching emptySystem ↔
      l 1 * l 0 = l 2 := by
  simp only [walkerWangGroundSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, Module.End.one_apply, ContinuousLinearMap.coe_coe, sub_eq_zero,
    vertexProj_config]
  refine ⟨fun h => ?_, fun hl => ⟨fun _ => if_pos hl, fun p => p.elim0⟩⟩
  by_contra hl
  have h0 := h.1 0
  rw [if_neg hl] at h0
  have := congrArg (fun w => w.ofLp (config l)) h0
  simp at this

/-- The vacuum is a ground vector without plaquettes. -/
theorem vacuum_mem :
    EuclideanSpace.single (config ![1, 1, 1]) (1 : ℂ) ∈
      semion.walkerWangGroundSpace semionBraiding thetaSphere thetaBranching emptySystem :=
  (single_mem_emptySystem_iff _).2 (by decide)

/-- A configuration with a single semion is no ground vector. -/
theorem semion_end_not_mem :
    EuclideanSpace.single (config ![-1, 1, 1]) (1 : ℂ) ∉
      semion.walkerWangGroundSpace semionBraiding thetaSphere thetaBranching emptySystem :=
  fun h => absurd ((single_mem_emptySystem_iff _).1 h) (by decide)

/-- With a plaquette the vacuum configuration is no ground vector: the plaquette creates a loop
from it. -/
theorem vacuum_not_mem_curlSystem :
    EuclideanSpace.single (config ![1, 1, 1]) (1 : ℂ) ∉
      semion.walkerWangGroundSpace semionBraiding thetaSphere thetaBranching curlSystem := by
  intro h
  simp only [walkerWangGroundSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, Module.End.one_apply, ContinuousLinearMap.coe_coe, sub_eq_zero] at h
  exact plaquette_curlSystem_vacuum_ne (h.2 0)

/-- Semions with the wound loop: the plaquette takes the vacuum to a ground vector, which is
not zero and has both the vacuum and the loop in it. -/
theorem plaquette_vacuum_mem_curlSystem :
    let w := semion.walkerWangPlaquette semionBraiding thetaSphere thetaBranching curlSystem 0
      (EuclideanSpace.single (config ![1, 1, 1]) (1 : ℂ))
    w ∈ semion.walkerWangGroundSpace semionBraiding thetaSphere thetaBranching curlSystem ∧
      w.ofLp (config ![1, 1, 1]) = 1 / 2 ∧ w.ofLp (config ![-1, -1, 1]) = -Complex.I / 2 := by
  intro w
  refine ⟨?_, curlSystem_diagonal, curlSystem_entry⟩
  have hΓ : thetaSphere.IsTrivalent := curlSystem.trivalent
  obtain ⟨-, hB, -, hAB, -⟩ := walkerWang_commuting_projectors_of_local
    (T := semion) (B := semionBraiding) (b := thetaBranching) (L := curlSystem) hΓ
    (isBondGauge_bondGauge semionBraiding)
    (fun p x hx hx0 s t y'' y j' j k' k => by
      obtain ⟨r, ⟨hrv, hr⟩, -⟩ := thetaBranching.2.existsUnique_isRoot hΓ (thetaSphere.vert x.1)
      by_cases ho : thetaBranching.1 (thetaSphere.edge r) = r
      · exact sum_visitMatrix_mul_eq_of_fusion semionBraiding hΓ hr ho hx hx0 hrv.symm s t y'' y
          j' j k' k
      · exact sum_visitMatrix_mul_eq_of_splitting semionBraiding hΓ hr ho hx hx0 hrv.symm s t y''
          y j' j k' k)
    (isUnitaryAtVisits hΓ) (isTrivialForVacuum hΓ)
    (fun p q hpq => absurd (Subsingleton.elim p q) hpq)
  simp only [walkerWangGroundSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, Module.End.one_apply, ContinuousLinearMap.coe_coe, sub_eq_zero]
  refine ⟨fun v => ?_, fun p => ?_⟩
  · have h := congrArg (fun f => f (EuclideanSpace.single (config ![1, 1, 1]) (1 : ℂ))) (hAB v 0).eq
    simp only [mul_apply_eq_comp, vertexProj_config, if_pos (show
      (![1, 1, 1] : Fin 3 → ℤˣ) 1 * (![1, 1, 1] : Fin 3 → ℤˣ) 0 =
        (![1, 1, 1] : Fin 3 → ℤˣ) 2 by decide)] at h
    exact h
  · obtain rfl : p = 0 := Subsingleton.elim _ _
    exact congrArg (fun f => f (EuclideanSpace.single (config ![1, 1, 1]) (1 : ℂ)))
      (hB 0).isIdempotentElem.eq

/-- With one label the plaquette conditions hold everywhere, so every vector is a ground
vector. -/
theorem eq_top_trivial {D' V' E' F' P' : Type} [Fintype D'] [DecidableEq D'] [Fintype V']
    [DecidableEq V'] [Fintype E'] [DecidableEq E'] [Fintype P'] (B : trivial.Braiding)
    (Γ : CombinatorialMapB D' V' E' F') (b : {dir : E' → D' // Γ.IsBranching dir})
    (L : Γ.PlaquetteSystem P') : trivial.walkerWangGroundSpace B Γ b L = ⊤ := by
  have hA : ∀ v, trivial.vertexProj Γ b v = 1 := by
    intro v
    rw [vertexProj, ← map_one (Matrix.toEuclideanCLM (𝕜 := ℂ))]
    congr 1
    rw [← Matrix.diagonal_one]
    congr 1
    funext c
    exact if_pos fun r _ _ => ⟨⟨(), (), (), ()⟩, isStateAt_trivial Γ b c r _⟩
  rw [eq_top_iff]
  intro w _
  simp [walkerWangGroundSpace, hA,
    (walkerWangHamiltonian_trivial B Γ b L).1]

/-- The trivial theory on the cellulation of the three-sphere by the faces of the theta graph,
with its three plaquettes: the ground space is a line. -/
theorem finrank_trivial_facialSystem (B : trivial.Braiding) :
    Module.finrank ℂ
      (trivial.walkerWangGroundSpace B thetaSphere thetaBranching facialSystem) = 1 := by
  rw [eq_top_trivial, finrank_top, finrank_euclideanSpace, Fintype.card_eq_one_iff]
  refine ⟨fun x => ?_, fun c => funext fun x => ?_⟩
  · exact match x with
      | Sum.inl e => ⟨fun _ => (), fun _ => Subsingleton.elim (α := Unit) _ _⟩
      | Sum.inr _ => none
  · cases x with
    | inl e => exact Subtype.ext (funext fun _ => Subsingleton.elim (α := Unit) _ _)
    | inr v =>
      rcases h : c (Sum.inr v) with _ | ⟨y, hy⟩
      · rfl
      · exact absurd hy (not_lt_of_ge (Fintype.card_unique (α := Unit)).le)

end GroundSpaceTest

end FusionTheory
