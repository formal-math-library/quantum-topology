import Canon.Other.Proofs.Lemmas.FiniteType.LMO.AllPairings

/-!
# Joining in all pairings, with legs left free

Le, Murakami and Ohtsuki's Lemma 3.4 for graphs with free legs: with a circle counting as `-2n`,
joining `2 n + 2` legs by all pairings leaves only graphs whose vertices and free legs number at
least `2 n + 2`, that is, of degree more than `n`.

## Main results

* `SkeinStructure.NullType.joinAllPairings_mem_span`.
-/

noncomputable section

namespace SkeinStructure.NullType

open Canon.FiniteType Canon.FiniteType.LeggedGraph

attribute [local instance] LeggedGraph.LegPairing.fintype

variable {R : Type} [CommRing R] [Algebra ℚ R] {J L : Type} [Fintype J] [Fintype L]

/-- With a circle counting as `-2n`, joining `2 n + 2` legs by all pairings leaves the graphs in
which the vertices and the free legs number at least `2 n + 2`. -/
theorem joinAllPairings_mem_span (n : ℕ) (hJ : Fintype.card J = 2 * n + 2)
    (u : LeggedSpace R (J ⊕ L)) :
    joinAllPairings R J L (-(2 * n : R)) u ∈
      Submodule.span R {x | ∃ (k : ℕ) (H : LeggedGraph (Fin k) L),
        2 * n + 2 ≤ k + Fintype.card L ∧ x = cls R H} := by
  classical
  refine (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun
    (f := Submodule.mkQ _ ∘ₗ joinAllPairings R J L (-(2 * n : R))) (g := 0)
    (hom_ext fun k G => ?_) u)
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  by_cases hleg : ∃ a b : J, G.mate (.inr (.inl a)) = .inr (.inl b)
  · obtain ⟨a, b, hG⟩ := hleg
    rw [joinAllPairings_cls_of_mate_leg G _ hG, hJ, Nat.add_sub_cancel, Nat.cast_mul,
      Nat.cast_ofNat, neg_add_cancel, zero_smul]
    exact zero_mem _
  by_cases hshare : ∃ (a b : J) (v : Fin k) (i j : Fin 3), a ≠ b ∧
      G.mate (.inr (.inl a)) = .inl (v, i) ∧ G.mate (.inr (.inl b)) = .inl (v, j)
  · obtain ⟨a, b, v, i, j, hab, ha, hb⟩ := hshare
    rw [joinAllPairings_cls_of_mate_vertex G _ hab ha hb]
    exact zero_mem _
  have hend : ∀ a : J, ∃ z : (Fin k × Fin 3) ⊕ L,
      G.mate (.inr (.inl a)) = Sum.map id Sum.inr z := fun a => by
    rcases h : G.mate (.inr (.inl a)) with q | b | l
    · exact ⟨.inl q, rfl⟩
    · exact absurd ⟨a, b, h⟩ hleg
    · exact ⟨.inr l, rfl⟩
  choose z hz using hend
  have hinj : Function.Injective fun a => Sum.map Prod.fst id (z a) := fun a b h => by
    rcases hza : z a with ⟨v, i⟩ | l <;> rcases hzb : z b with ⟨w, j⟩ | m <;>
      simp only [hza, hzb, Sum.map_inl, Sum.map_inr, id_eq, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq] at h
    · subst h
      by_contra hne
      exact hshare ⟨a, b, v, i, j, hne, by rw [hz a, hza]; rfl, by rw [hz b, hzb]; rfl⟩
    · subst h
      exact Sum.inl_injective (Sum.inr_injective (G.mate.injective
        (((hz a).trans (congrArg _ hza)).trans ((hz b).trans (congrArg _ hzb)).symm)))
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [hJ, Fintype.card_sum, Fintype.card_fin] at hcard
  rw [joinAllPairings_apply]
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [joinLegsCls_cls, joinValue]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, _, hcard, rfl⟩)

end SkeinStructure.NullType

end
