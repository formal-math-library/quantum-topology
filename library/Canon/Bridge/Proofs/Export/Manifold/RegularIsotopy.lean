import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular
import Mathlib.Topology.Homotopy.Basic

/-!
# Relative isotopies to the identity as homotopies through homeomorphisms

A level-preserving homeomorphism of the cylinder that fixes a set pointwise gives a homotopy
through homeomorphisms that fix this set, so the older smoothing theorem is read in Mathlib's
terms.

## Main results

* `Export.Manifold3.exists_homotopicWith_regular`: the older theorem in these terms.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval

namespace Export.Manifold3

/-- An isotopy of the identity relative to a set is a homotopy through homeomorphisms each of
which fixes the set pointwise. -/
theorem homotopicWith_of_isIsotopicToIdRel {X : Type*} [TopologicalSpace X] {A : Set X}
    {φ : X ≃ₜ X} (h : Canon.IsIsotopicToIdRel A φ) :
    ContinuousMap.HomotopicWith (ContinuousMap.id X) (φ : C(X, X))
      fun g => IsHomeomorph g ∧ EqOn g id A := by
  obtain ⟨F, hF, h0, h1, hA⟩ := h
  have hsymm : ∀ p, (F.symm p).1 = p.1 := fun p => by rw [← hF, F.apply_symm_apply]
  have hpair : ∀ s x, (s, (F (s, x)).2) = F (s, x) := fun s x => Prod.ext (hF (s, x)).symm rfl
  have hpair' : ∀ s x, (s, (F.symm (s, x)).2) = F.symm (s, x) :=
    fun s x => Prod.ext (hsymm (s, x)).symm rfl
  refine ⟨⟨⟨⟨fun p => (F p).2, by fun_prop⟩, fun x => congrArg Prod.snd (h0 x),
    fun x => congrArg Prod.snd (h1 x)⟩, fun s => ⟨?_, fun x hx => congrArg Prod.snd (hA s x hx)⟩⟩⟩
  exact Homeomorph.isHomeomorph
    { toFun := fun x => (F (s, x)).2
      invFun := fun x => (F.symm (s, x)).2
      left_inv := fun x => by simp [hpair]
      right_inv := fun x => by simp [hpair']
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

variable {M N : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- A homeomorphism of smooth three-manifolds becomes a local diffeomorphism at the points of a
compact set after composition with a homeomorphism, compactly supported in a given neighbourhood
off a closed set of regular points and isotopic to the identity relative to the rest. -/
theorem exists_homotopicWith_regular (f : M ≃ₜ N) {C K U : Set M} (hC : IsCompact C)
    (hK : IsClosed K) (hKr : ∀ x ∈ K, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) (hU : IsOpen U)
    (hCU : C ⊆ U) :
    ∃ φ : M ≃ₜ M,
      ContinuousMap.HomotopicWith (ContinuousMap.id M) (φ : C(M, M))
          (fun g => IsHomeomorph g ∧ EqOn g id (Uᶜ ∪ K)) ∧
        (∃ S, IsCompact S ∧ S ⊆ U \ K ∧ EqOn φ id Sᶜ) ∧
        ∀ x ∈ C ∪ K, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (f ∘ φ) x := by
  obtain ⟨φ, hφ, hS, hreg⟩ :=
    Canon.Smoothing.exists_isIsotopicToIdRel_regular f hC hK hKr hU hCU
  exact ⟨φ, homotopicWith_of_isIsotopicToIdRel hφ, hS, hreg⟩

end Export.Manifold3
