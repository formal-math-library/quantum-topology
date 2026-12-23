/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Categorification
import Canon.FurtherTheorems.HernandezLeclerc.Proofs.FundamentalIso
import Canon.FurtherTheorems.HernandezLeclerc.Statements

/-!
# Cluster variables and simple modules of the category `C_1`: proofs

* `FurtherTheorems.HernandezLeclerc.isRealSimple_of_isSimpleModule_proved`.
* `FurtherTheorems.HernandezLeclerc.rootVariable_eq_rootModule_proved`.
-/

open Cluster SkewSymmetrizableSeed QuantumGroup QuantumGroup.QuantumAffine

namespace FurtherTheorems.HernandezLeclerc

variable {n : ℕ} (C : CartanDatum (Fin n)) (q : ℂˣ) (I₀ : Finset (Fin n))

/-- The cluster variables, the isomorphism, its values and the simple objects of `C_1`.

Route: departure from Hernandez and Leclerc, who compare F-polynomials with truncated q-characters
in types `A` and `D`: the truncated q-character of every simple object of `C_1` is computed as the
expansion of an integer vector at the bipartite seed (`truncation_qCharacter_simple`), in every
simply laced type, and an expansion is a cluster monomial, with a single factor exactly for an
almost positive root (`hasRootExpansion`).  This gives the denominator vectors
(`isRootVariable_iff`), the values of the isomorphism (`IsFundamentalIso.eq_of_isRootVariable`) and
the classes of the simple objects (`IsFundamentalIso.image_clusterMonomials`); a square of a
cluster monomial is one, so simple objects are real. -/
theorem rootVariable_eq_rootModule_proved (hADE : C.IsADE) (hsimple : C.IsIndecomposable)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q) :
    (∀ β ∈ almostPositiveRoots C, ∃! z, IsRootVariable C.cartan I₀ β z) ∧
    (∀ z ∈ clusterVariables (initialSeed C.cartan I₀),
      (∃ β ∈ almostPositiveRoots C, IsRootVariable C.cartan I₀ β z) ∨
        ∃ i, z = (initialSeed C.cartan I₀).1 (Fin.natAdd n i)) ∧
    (∃! Φ, IsFundamentalIso C q I₀ Φ) ∧
    ∀ Φ, IsFundamentalIso C q I₀ Φ →
      (∀ β ∈ almostPositiveRoots C, (∃ V, IsRootModule C q I₀ β V) ∧
        ∀ (a : clusterSubring (initialSeed C.cartan I₀)) (V : TypeOneModule C q),
          IsRootVariable C.cartan I₀ β a → IsRootModule C q I₀ β V →
            IsInCategoryC C q (bipartiteHeight I₀) 1 V ∧ Φ a = RepGroup.of C q V) ∧
      (∀ i, (∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i 2 (q ^ bipartiteHeight I₀ i)) ∧
        ∀ (a : clusterSubring (initialSeed C.cartan I₀)) (V : TypeOneModule C q),
          (a : FractionRing _) = (initialSeed C.cartan I₀).1 (Fin.natAdd n i) →
            IsKirillovReshetikhin C q V i 2 (q ^ bipartiteHeight I₀ i) →
              Φ a = RepGroup.of C q V) ∧
      IsMonoidalCategorification C q (IsInCategoryC C q (bipartiteHeight I₀) 1)
        (initialSeed C.cartan I₀) Φ ∧
      ∀ V : TypeOneModule C q, IsInCategoryC C q (bipartiteHeight I₀) 1 V →
        IsSimpleModule (QuantumAffine C q) V →
          (∃ a : clusterSubring (initialSeed C.cartan I₀),
            (a : FractionRing _) ∈ clusterMonomials (initialSeed C.cartan I₀) ∧
              Φ a = RepGroup.of C q V) ∧
          IsRealSimple C q V := by
  have hd := hADE.1.1
  have hfin := hADE.2
  refine ⟨fun β hβ => ⟨_, (isRootVariable_iff hfin hd hI₀ hβ).2 rfl, fun z hz =>
      (isRootVariable_iff hfin hd hI₀ hβ).1 hz⟩,
    fun z hz => exists_isRootVariable_of_mem_clusterVariables hfin hd hI₀ hz,
    existsUnique_of_exists_of_unique (exists_isFundamentalIso hfin hsimple hd hI₀ hq)
      fun Φ Φ' hΦ hΦ' => isFundamentalIso_unique hfin hsimple hd hI₀ hq hΦ hΦ',
    fun Φ hΦ => ?_⟩
  have hmon := hΦ.image_clusterMonomials hfin hsimple hd hI₀ hq
  refine ⟨fun β hβ => ⟨exists_isRootModule hfin hq β,
      hΦ.eq_of_isRootVariable hfin hsimple hd hI₀ hq hβ⟩,
    fun i => ⟨exists_typeOneModule_isKirillovReshetikhin hfin (fun k hk h =>
        hq (isOfFinOrder_iff_pow_eq_one.2 ⟨k, Nat.pos_of_ne_zero hk, h⟩)) i 2 _,
      hΦ.eq_of_isKirillovReshetikhin hfin hsimple hd hI₀ hq i⟩,
    (isMonoidalCategorification_of_image_clusterMonomials hfin hq ⟨fun _ => 1, fun _ => Int.one_pos,
      fun i j => ?_⟩ hΦ.1 hmon).1,
    fun V hV hs => ⟨hmon.ge ⟨V, ⟨hV, hs⟩, rfl⟩,
      isRealSimple_of_image_clusterMonomials hfin hq hΦ.1 hmon hV hs⟩⟩
  have h := hernandezLeclercMatrix_skew (I₀ := I₀) (cartan_comm_of_isSymmetric hd) hI₀ i j
  simpa [neg_eq_iff_eq_neg] using h

/-- Simple objects of `C_1` are real, and their classes are images of cluster monomials.

Route: the last clauses of `rootVariable_eq_rootModule_proved`. -/
theorem isRealSimple_of_isSimpleModule_proved (hADE : C.IsADE) (hsimple : C.IsIndecomposable)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q) :
    (∃! Φ, IsFundamentalIso C q I₀ Φ) ∧
    ∀ Φ, IsFundamentalIso C q I₀ Φ →
      (∀ β ∈ almostPositiveRoots C, (∃ z, IsRootVariable C.cartan I₀ β z) ∧
        (∃ V, IsRootModule C q I₀ β V) ∧
        ∀ (a : clusterSubring (initialSeed C.cartan I₀)) (V : TypeOneModule C q),
          IsRootVariable C.cartan I₀ β a → IsRootModule C q I₀ β V → Φ a = RepGroup.of C q V) ∧
      (∀ i, (∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i 2 (q ^ bipartiteHeight I₀ i)) ∧
        ∀ (a : clusterSubring (initialSeed C.cartan I₀)) (V : TypeOneModule C q),
          (a : FractionRing _) = (initialSeed C.cartan I₀).1 (Fin.natAdd n i) →
            IsKirillovReshetikhin C q V i 2 (q ^ bipartiteHeight I₀ i) →
              Φ a = RepGroup.of C q V) ∧
      IsMonoidalCategorification C q (IsInCategoryC C q (bipartiteHeight I₀) 1)
        (initialSeed C.cartan I₀) Φ ∧
      ∀ V : TypeOneModule C q, IsInCategoryC C q (bipartiteHeight I₀) 1 V →
        IsSimpleModule (QuantumAffine C q) V →
          (∃ a : clusterSubring (initialSeed C.cartan I₀),
            (a : FractionRing _) ∈ clusterMonomials (initialSeed C.cartan I₀) ∧
              Φ a = RepGroup.of C q V) ∧
          IsRealSimple C q V := by
  obtain ⟨hvar, -, hΦ, h⟩ := rootVariable_eq_rootModule_proved C q I₀ hADE hsimple hI₀ hq
  exact ⟨hΦ, fun Φ hΦ => ⟨fun β hβ => ⟨(hvar β hβ).exists, ((h Φ hΦ).1 β hβ).1,
    fun a V ha hV => (((h Φ hΦ).1 β hβ).2 a V ha hV).2⟩, (h Φ hΦ).2⟩⟩

end FurtherTheorems.HernandezLeclerc
