/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.SemifieldSeed.Statements
import Canon.Lemmas.Cluster.SemifieldSeed.Basic
import Canon.Lemmas.Cluster.SemifieldSeed.MutationSystem
import Canon.Lemmas.Cluster.FiniteType.Counterpart
import Canon.Lemmas.Cluster.FiniteType.MakeSource
import Canon.Lemmas.Cluster.FiniteType.SeedEvaluation
import Canon.Lemmas.Cluster.FiniteType.SourceOrbit
import Canon.Lemmas.Cluster.FiniteType.TypeInvariant

/-!
# The finite type classification of cluster algebras: proofs

The finite type criterion through the Cartan counterpart and the well-definedness of the
Cartan–Killing type of a cluster algebra of finite type, for seeds with coefficients in any
semifield.
-/

namespace Cluster

open ClusterAlgebra FiniteType

universe u v

/-- A seed whose Cartan counterpart has finite type has finitely many cluster variables. -/
theorem finite_clusterVariables_of_isFiniteTypeCartan {P : Type u} [CoefficientSemifield P]
    {F : Type v} [Field F] [Algebra (MonoidAlgebra ℤ P) F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (S : SemifieldSeed P F ι) (h : S.B.cartanCounterpart.IsFiniteTypeCartan) :
    S.clusterVariables.Finite :=
  SemifieldSeed.finite_clusterVariables_of_finite_reachable
    (SemifieldSeed.finite_setOf_reachable S h)

/-- Two reachable seeds with Cartan counterparts of finite type have counterparts of the same
Cartan–Killing type. -/
theorem sameCartanKillingType_of_reachable {P : Type u} [CoefficientSemifield P] {F : Type v}
    [Field F] [Algebra (MonoidAlgebra ℤ P) F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S S' : SemifieldSeed P F ι} (hr : S.Reachable S')
    (h : S.B.cartanCounterpart.IsFiniteTypeCartan)
    (h' : S'.B.cartanCounterpart.IsFiniteTypeCartan) :
    S.B.cartanCounterpart.SameCartanKillingType S'.B.cartanCounterpart := by
  obtain ⟨d, hd, hskew⟩ := S.skewSymmetrizable
  have hB : Symmetrizes d S.B := ⟨hd, hskew⟩
  obtain ⟨ks, hks⟩ := hr.reach_B.exists_list
  have hB' : Symmetrizes d S'.B := hks ▸ hB.mutateList ks
  obtain ⟨r, hinj, hrank⟩ := hB.exists_rank h
  obtain ⟨e, he⟩ := (hB.posCartan h).exists_equiv_of_reach (hB'.posCartan h') rfl hinj hB
    (fun i j hij => cartanCounterpart_of_ne S.B hij) hrank hr.reach_B
    (fun i j hij => cartanCounterpart_of_ne S'.B hij)
  refine ⟨e.symm, ?_⟩
  ext i j
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply]
  exact (he i j).symm

/-- The finite type criterion: finitely many cluster variables exactly when some reachable seed
has a Cartan counterpart of finite type.

Route: if the counterpart has finite type, finiteness is
`Cluster.SemifieldSeed.finite_setOf_reachable`: the columns of the C-matrices stay frames of roots
(`Cluster.PosCartan.Frame.mutation`) and a seed is determined by its frame, through the rank two
periodicity of Fomin and Zelevinsky (`Cluster.SemifieldSeed.foldl_mutate_x_polygon`,
`Cluster.coeffStep_polygon`) and confluence (`Cluster.MutationSystem.finite_reachable`). The
converse: finitely many variables give finite positive real exchange orbits
(`Cluster.SemifieldSeed.finiteRealOrbits_of_reachable`), hence every acyclic part of every reachable
matrix is dominant (`Cluster.FiniteType.hereditary_of_finiteRealOrbits`), hence an acyclic dominant
matrix is reachable (`Cluster.FiniteType.exists_reach_acyclic_dominant`), whose counterpart has
finite type (`Cluster.FiniteType.Symmetrizes.isFiniteTypeCartan_of_dominant`). Departures from the
sequel of Fomin and Zelevinsky: the generalised associahedra (almost positive roots, compatibility
degrees, the cluster complex and its geodesic loops) are not used; two-finiteness, which the sequel
has from the classification in rank two, and the diagram mutations that find the two-finite matrices
are replaced by the dominance of acyclic parts. -/
theorem finite_clusterVariables_iff_exists_isFiniteTypeCartan_proved {P : Type u}
    [CoefficientSemifield P] {F : Type v} [Field F] [Algebra (MonoidAlgebra ℤ P) F] {n : ℕ}
    (S₀ : SemifieldSeed P F (Fin n)) :
    S₀.clusterVariables.Finite ↔
      ∃ S, S₀.Reachable S ∧ S.B.cartanCounterpart.IsFiniteTypeCartan := by
  constructor
  · intro hfin
    obtain ⟨d, hd, hskew⟩ := S₀.skewSymmetrizable
    have hB : Symmetrizes d S₀.B := ⟨hd, hskew⟩
    have hher := hereditary_of_finiteRealOrbits hB
      (SemifieldSeed.finiteRealOrbits_of_reachable hfin (SemifieldSeed.Reachable.refl S₀))
    obtain ⟨B', hr, -, hdom⟩ := exists_reach_acyclic_dominant hB hher
    obtain ⟨S, hS, rfl⟩ := SemifieldSeed.exists_reachable_B hr
    obtain ⟨ks, hks⟩ := hr.exists_list
    exact ⟨S, hS, (hks ▸ hB.mutateList ks : Symmetrizes d S.B).isFiniteTypeCartan_of_dominant hdom⟩
  · rintro ⟨S, hS, h⟩
    rw [← hS.clusterVariables_eq]
    exact finite_clusterVariables_of_isFiniteTypeCartan S h

/-- Finite type depends only on the exchange matrix of the initial seed: finiteness of one
cluster algebra passes to every other with the same initial exchange matrix, since the matrices
reached by mutation do not depend on the coefficients. -/
theorem isFiniteType_of_B_eq {P : Type u} [CoefficientSemifield P] {F : Type v} [Field F]
    [Algebra (MonoidAlgebra ℤ P) F] {P' : Type u} [CoefficientSemifield P'] {F' : Type v}
    [Field F'] [Algebra (MonoidAlgebra ℤ P') F'] {n : ℕ} (S₀ : SemifieldSeed P F (Fin n))
    (S₀' : SemifieldSeed P' F' (Fin n)) (hB : S₀.B = S₀'.B) (h : S₀.IsFiniteType) :
    S₀'.IsFiniteType := by
  obtain ⟨S, hS, hf⟩ := (finite_clusterVariables_iff_exists_isFiniteTypeCartan_proved S₀).1 h
  obtain ⟨T, hT, hTB⟩ := SemifieldSeed.exists_reachable_B (hB ▸ hS.reach_B)
  exact (finite_clusterVariables_iff_exists_isFiniteTypeCartan_proved S₀').2 ⟨T, hT, hTB ▸ hf⟩

/-- The type of a cluster algebra of finite type: it is well defined and every type occurs.

Route: the source splits the theorem into three. Finiteness for a counterpart of finite type is
`Cluster.SemifieldSeed.finite_setOf_reachable`, for the matrix with a given counterpart of
`Cluster.FiniteType.exists_symmetrizes_of_isFiniteTypeCartan`, which uses the symmetrizer
`Cluster.exists_symmetrizer_of_isFiniteType`. That every algebra of finite type has such a seed is
`Cluster.finite_clusterVariables_iff_exists_isFiniteTypeCartan_proved`. That two such seeds have the
same counterpart up to renumbering is `Cluster.PosCartan.exists_equiv_of_reach`. Departures: for
finiteness the source attaches matrices to the clusters of almost positive roots, with the cluster
fan and the dihedral symmetry of its paper on Y-systems, and passes to other signs by mutations of
trees; here the columns of the C-matrices stay frames of roots (`Cluster.PosCartan.Frame.mutation`),
whatever the signs. For the last part the source uses its theorem that the cluster complex is that
of the root system, and the tables of root systems; here the simple roots are carried along the
frames, and two bases of one root system are compared without the classification
(`Cluster.PosCartan.exists_equiv_of_abs_form`). -/
theorem cartanKillingType_wellDefined_and_surjective_proved :
    (∀ {P : Type u} [CoefficientSemifield P] {F : Type v} [Field F]
      [Algebra (MonoidAlgebra ℤ P) F] {n : ℕ} (S₀ : SemifieldSeed P F (Fin n)),
      S₀.IsFiniteType →
        (∃ S, S₀.Reachable S ∧ S.B.cartanCounterpart.IsFiniteTypeCartan) ∧
          ∀ S S', S₀.Reachable S → S₀.Reachable S' →
            S.B.cartanCounterpart.IsFiniteTypeCartan → S'.B.cartanCounterpart.IsFiniteTypeCartan →
              S.B.cartanCounterpart.SameCartanKillingType S'.B.cartanCounterpart) ∧
    (∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) ℤ), C.IsFiniteTypeCartan →
      (∃ B : Matrix (Fin n) (Fin n) ℤ, B.IsSkewSymmetrizable ∧ B.cartanCounterpart = C) ∧
      ∀ B : Matrix (Fin n) (Fin n) ℤ, B.IsSkewSymmetrizable → B.cartanCounterpart = C →
        ∀ {P : Type u} [CoefficientSemifield P] {F : Type v} [Field F]
          [Algebra (MonoidAlgebra ℤ P) F] (S₀ S : SemifieldSeed P F (Fin n)),
          S₀.Reachable S → S.B = B →
            S₀.IsFiniteType ∧ ∀ T, S₀.Reachable T → T.B.cartanCounterpart.IsFiniteTypeCartan →
              T.B.cartanCounterpart.SameCartanKillingType C) ∧
    ∀ (n : ℕ) {P : Type u} [CoefficientSemifield P] {F : Type v} [Field F]
      [Algebra (MonoidAlgebra ℤ P) F] {P' : Type u} [CoefficientSemifield P'] {F' : Type v}
      [Field F'] [Algebra (MonoidAlgebra ℤ P') F'] (S₀ : SemifieldSeed P F (Fin n))
      (S₀' : SemifieldSeed P' F' (Fin n)), S₀.B = S₀'.B →
        (S₀.IsFiniteType ↔ S₀'.IsFiniteType) := by
  refine ⟨fun S₀ hfin => ⟨(finite_clusterVariables_iff_exists_isFiniteTypeCartan_proved S₀).1 hfin,
    fun S S' hS hS' h h' => ?_⟩, fun n C hC => ⟨?_, ?_⟩,
    fun n P _ F _ _ P' _ F' _ _ S₀ S₀' hB =>
      ⟨isFiniteType_of_B_eq S₀ S₀' hB, isFiniteType_of_B_eq S₀' S₀ hB.symm⟩⟩
  · exact sameCartanKillingType_of_reachable (hS.symm.trans hS') h h'
  · obtain ⟨B, ⟨d, hd⟩, hBC⟩ := exists_symmetrizes_of_isFiniteTypeCartan hC
    exact ⟨B, ⟨d, hd⟩, hBC⟩
  · intro B _ hBC P _ F _ _ S₀ S hS hSB
    subst hSB
    have h : S.B.cartanCounterpart.IsFiniteTypeCartan := hBC.symm ▸ hC
    refine ⟨?_, fun T hT hTf => ?_⟩
    · rw [SemifieldSeed.IsFiniteType, ← hS.clusterVariables_eq]
      exact finite_clusterVariables_of_isFiniteTypeCartan S h
    · rw [← hBC]
      exact sameCartanKillingType_of_reachable (hT.symm.trans hS) hTf h

end Cluster
