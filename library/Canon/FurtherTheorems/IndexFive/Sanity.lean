/-
Tests of the group–subgroup subfactor of a given subgroup.
-/
import Canon.Lemmas.Checks.GroupSubgroupSubfactor
import Canon.Lemmas.Checks.Subfactor.OuterAction
import Canon.FurtherTheorems.IndexFive
import Canon.Subfactor.Witnesses.GroupSubgroupExamples
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Tests of the group–subgroup subfactor of a subgroup
-/

namespace FurtherTheorems.IndexFive.Sanity

open Subfactor VonNeumannAlgebra

universe u v w

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {G : Type v} [Group G] {S : Subgroup G}

/-- Every subgroup of every finite group has a group–subgroup subfactor, which is a proper inclusion
exactly when the subgroup is proper. -/
theorem exists_isGroupSubgroupSubfactorOf :
    ∀ (G : Type) [Group G] [Finite G] (S : Subgroup G),
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (N M : VonNeumannAlgebra H), IsGroupSubgroupSubfactorOf N M S ∧ (N = M ↔ S = ⊤) := by
  intro G _ _ S
  obtain ⟨α, hα, hfix⟩ := GroupVonNeumann.exists_isOuterAction_groupVN_finitaryPerm G
  obtain ⟨P, hP⟩ := hfix Set.univ
  obtain ⟨Q, hQ⟩ := hfix S
  have hfac := GroupVonNeumann.isIIOneFactor_groupVN_finitaryPerm
  refine ⟨_, inferInstance, inferInstance, inferInstance, P, Q,
    ⟨hP.le_of_univ hQ, inferInstance, _, inferInstance, inferInstance, inferInstance, _, P, Q, α,
      hfac, ⟨_, GroupVonNeumann.groupSpan_permBelow_mono,
        GroupVonNeumann.finiteDimensional_groupSpan_permBelow,
        GroupVonNeumann.image_ofCLM_groupVN_finitaryPerm⟩, hα, hP, hQ,
      ⟨StarAlgEquiv.refl ℂ _, fun _ => Iff.rfl⟩⟩, fun h => ?_, ?_⟩
  · exact top_le_iff.1 (IsFixedPointAlgebra.subgroup_le hα hfac (T := (⊤ : Subgroup G))
      (by rwa [Subgroup.coe_top]) hQ h.ge)
  · rintro rfl
    exact le_antisymm (hP.le_of_univ hQ) fun x hx => (hP.2 ⟨x, hQ.1 hx⟩).2 fun g _ =>
      (hQ.2 ⟨x, hQ.1 hx⟩).1 hx g (Subgroup.mem_top g)

/-- The smaller algebra comes first, and the group is finite. -/
theorem le_and_finite :
    ∀ (G : Type) [Group G] (S : Subgroup G) (H : Type) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (N M : VonNeumannAlgebra H),
      IsGroupSubgroupSubfactorOf N M S → N ≤ M ∧ Finite G :=
  fun _ _ _ _ _ _ _ _ _ h => ⟨h.1, h.2.1⟩

/-- An algebra in itself is the group–subgroup subfactor of no proper subgroup. -/
theorem eq_top_of_self :
    ∀ (G : Type) [Group G] (S : Subgroup G) (H : Type) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (N : VonNeumannAlgebra H),
      IsGroupSubgroupSubfactorOf N N S → S = ⊤ := by
  rintro G _ S H _ _ _ N ⟨-, hfin, K, i₁, i₂, i₃, R, P, Q, α, hR, -, hα, hP, hQ, θ, hθ⟩
  refine top_le_iff.1 (IsFixedPointAlgebra.subgroup_le hα hR (T := (⊤ : Subgroup G))
    (by rwa [Subgroup.coe_top]) hQ fun x hx => ?_)
  obtain ⟨y, hy⟩ := θ.surjective ⟨x, hx⟩
  have h := (hθ y).2 y.2
  rwa [show (θ y : K →L[ℂ] K) = x from congrArg Subtype.val hy] at h

/-- The notion of the library is this one with the pair forgotten, but for the index of the
subgroup. -/
theorem isGroupSubgroupSubfactor_iff (n : ℕ) :
    IsGroupSubgroupSubfactor N M n ↔ ∃ (G : Type) (_ : Group G) (S : Subgroup G),
      S.index = n ∧ IsGroupSubgroupSubfactorOf N M S := by
  constructor
  · rintro ⟨hle, G, hG, hfin, S, K, i₁, i₂, i₃, R, P, Q, α, hS, h⟩
    exact ⟨G, hG, S, hS, hle, hfin, K, i₁, i₂, i₃, R, P, Q, α, h⟩
  · rintro ⟨G, hG, S, hS, hle, hfin, K, i₁, i₂, i₃, R, P, Q, α, h⟩
    exact ⟨hle, G, hG, hfin, S, K, i₁, i₂, i₃, R, P, Q, α, hS, h⟩

/-- An isomorphism of groups carries the subgroup along. -/
theorem of_map {G' : Type w} [Group G'] (e : G ≃* G')
    (h : IsGroupSubgroupSubfactorOf N M (S.map e.toMonoidHom)) :
    IsGroupSubgroupSubfactorOf N M S := by
  obtain ⟨hle, hfin, K, i₁, i₂, i₃, R, P, Q, α, hR, hyp, hα, hP, hQ, hc⟩ := h
  refine ⟨hle, .of_equiv _ e.symm.toEquiv, K, i₁, i₂, i₃, R, P, Q, α.comp e.toMonoidHom, hR, hyp,
    fun g hg => hα (e g) (by simpa using hg), ⟨hP.1, fun x => (hP.2 x).trans ?_⟩,
    ⟨hQ.1, fun x => (hQ.2 x).trans ?_⟩, hc⟩
  · exact ⟨fun h g _ => h (e g) trivial, fun h g _ => by
      simpa using h (e.symm g) trivial⟩
  · exact ⟨fun h g hg => h (e g) ⟨g, hg, rfl⟩, by
      rintro h _ ⟨g, hg, rfl⟩
      exact h g hg⟩

/-- A group–subgroup subfactor of a subgroup is one of its index in the sense of the library, in
whatever universe the group lies. -/
theorem isGroupSubgroupSubfactor_index (h : IsGroupSubgroupSubfactorOf N M S) :
    IsGroupSubgroupSubfactor N M S.index := by
  have := h.2.1
  obtain ⟨G', _, _, ⟨e⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{v, 0} G
  refine (isGroupSubgroupSubfactor_iff _).2 ⟨G', inferInstance, S.map e.toMonoidHom,
    S.index_map_equiv e, of_map e.symm ?_⟩
  rw [Subgroup.map_map]
  convert h
  ext g
  simp

/-- Both algebras are factors of type II₁, only scalars of the larger one commute with the smaller
one, and the Jones index is the index of the subgroup. -/
theorem isIrreducible_and_jonesIndex (h : IsGroupSubgroupSubfactorOf N M S) :
    N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ IsIrreducible N M ∧ jonesIndex N M = S.index :=
  have h' := isGroupSubgroupSubfactor_index h
  ⟨(Checks.isIIOneFactor_of_isGroupSubgroupSubfactor h').1,
    (Checks.isIIOneFactor_of_isGroupSubgroupSubfactor h').2,
    Checks.isIrreducible_of_isGroupSubgroupSubfactor h',
    Checks.jonesIndex_of_isGroupSubgroupSubfactor h'⟩

/-- For the trivial subgroup the larger algebra is the factor itself: the group acts on it by an
outer action, and the smaller algebra consists of the fixed points. -/
theorem exists_isOuterAction_of_bot (h : IsGroupSubgroupSubfactorOf N M (⊥ : Subgroup G)) :
    ∃ α : G →* (M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra),
      IsOuterAction M α ∧ IsFixedPointAlgebra M α Set.univ N := by
  obtain ⟨hle, hfin, K, i₁, i₂, i₃, R, P, Q, α, hR, hyp, hα, hP, hQ, θ, hθ⟩ := h
  obtain rfl : Q = R := le_antisymm hQ.1 fun x hx => (hQ.2 ⟨x, hx⟩).2 fun g hg => by
    rw [Subgroup.mem_bot.1 hg, map_one]
    rfl
  obtain ⟨β, hβ⟩ : ∃ β : G →* (M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra),
      ∀ g x, β g x = θ.symm (α g (θ x)) :=
    ⟨{ toFun := fun g => (θ.trans (α g)).trans θ.symm
       map_one' := StarAlgEquiv.ext fun x => by
         change θ.symm (α 1 (θ x)) = x
         rw [map_one]
         exact θ.symm_apply_apply x
       map_mul' := fun g g' => StarAlgEquiv.ext fun x => by
         change θ.symm (α (g * g') (θ x)) = θ.symm (α g (θ (θ.symm (α g' (θ x)))))
         rw [map_mul, θ.apply_symm_apply]
         rfl }, fun _ _ => rfl⟩
  refine ⟨β, fun g hg => ?_, hle, fun x => ?_⟩
  · rintro ⟨u, hu, hu', e⟩
    refine hα g hg ⟨θ u, ?_, ?_, fun y => ?_⟩
    · rw [← map_star, ← map_mul, hu, map_one]
    · rw [← map_star, ← map_mul, hu', map_one]
    · have h := congrArg θ (e (θ.symm y))
      rwa [hβ, θ.apply_symm_apply, θ.apply_symm_apply, map_mul, map_mul, map_star,
        θ.apply_symm_apply] at h
  · rw [← hθ, hP.2]
    refine forall₂_congr fun g _ => ?_
    rw [hβ]
    exact ⟨fun h => by rw [h, θ.symm_apply_apply], fun h => by
      rw [← θ.apply_symm_apply (α g (θ x)), h]⟩

/-- **The subfactor shows the group.** An inclusion that is the group–subgroup subfactor of the
trivial subgroups of two groups shows that the groups are isomorphic. -/
theorem nonempty_mulEquiv_of_bot {G' : Type w} [Group G']
    (h : IsGroupSubgroupSubfactorOf N M (⊥ : Subgroup G))
    (h' : IsGroupSubgroupSubfactorOf N M (⊥ : Subgroup G')) : Nonempty (G ≃* G') := by
  have hM := (isIrreducible_and_jonesIndex h).2.1
  have := h.2.1
  have := h'.2.1
  obtain ⟨α, hα, hN⟩ := exists_isOuterAction_of_bot h
  obtain ⟨α', hα', hN'⟩ := exists_isOuterAction_of_bot h'
  have hinj := ((Checks.OuterAction.iff_isIrreducible hM hN).1 hα).1
  have hinj' := ((Checks.OuterAction.iff_isIrreducible hM hN').1 hα').1
  have hr : α.range = α'.range := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨g, rfl⟩
      obtain ⟨g', hg', -⟩ := Checks.OuterAction.existsUnique_eq hM hα' hN' (α g) fun x hx =>
        (hN.2 x).1 hx g trivial
      exact ⟨g', hg'⟩
    · rintro _ ⟨g, rfl⟩
      obtain ⟨g', hg', -⟩ := Checks.OuterAction.existsUnique_eq hM hα hN (α' g) fun x hx =>
        (hN'.2 x).1 hx g trivial
      exact ⟨g', hg'⟩
  exact ⟨(MonoidHom.ofInjective hinj).trans
    ((MulEquiv.subgroupCongr hr).trans (MonoidHom.ofInjective hinj').symm)⟩

/-- The subfactors of the trivial subgroups of the cyclic and of the other group of order four have
the same index and are different. -/
theorem exists_not_isGroupSubgroupSubfactorOf :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), jonesIndex N M = 4 ∧
        IsGroupSubgroupSubfactorOf N M (⊥ : Subgroup (Multiplicative (ZMod 4))) ∧
        ¬ IsGroupSubgroupSubfactorOf N M (⊥ : Subgroup (Multiplicative (ZMod 2 × ZMod 2))) := by
  obtain ⟨H, i₁, i₂, i₃, N, M, h, -⟩ :=
    exists_isGroupSubgroupSubfactorOf (Multiplicative (ZMod 4)) ⊥
  refine ⟨H, i₁, i₂, i₃, N, M, ?_, h, fun h' => ?_⟩
  · rw [(isIrreducible_and_jonesIndex h).2.2.2, Subgroup.index_bot, Nat.card_eq_fintype_card]
    rfl
  · obtain ⟨e⟩ := nonempty_mulEquiv_of_bot h h'
    have h1 : e (.ofAdd 1 * .ofAdd 1) = 1 := by
      rw [map_mul]
      exact (by decide : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x * x = 1) _
    exact absurd ((EmbeddingLike.map_eq_one_iff).1 h1) (by decide)

/-- The group–subgroup subfactors of the five pairs that the source lists have index five. -/
theorem jonesIndex_eq_five :
    (IsGroupSubgroupSubfactorOf N M (⊥ : Subgroup (Multiplicative (ZMod 5))) →
      jonesIndex N M = 5) ∧
    (IsGroupSubgroupSubfactorOf N M (Subgroup.zpowers (DihedralGroup.sr 0 : DihedralGroup 5)) →
      jonesIndex N M = 5) ∧
    (IsGroupSubgroupSubfactorOf N M (SemidirectProduct.inr : MulAut (Multiplicative (ZMod 5)) →*
        Multiplicative (ZMod 5) ⋊[MonoidHom.id _] MulAut (Multiplicative (ZMod 5))).range →
      jonesIndex N M = 5) ∧
    (IsGroupSubgroupSubfactorOf N M
        (MulAction.stabilizer (alternatingGroup (Fin 5)) (0 : Fin 5)) →
      jonesIndex N M = 5) ∧
    (IsGroupSubgroupSubfactorOf N M (MulAction.stabilizer (Equiv.Perm (Fin 5)) (0 : Fin 5)) →
      jonesIndex N M = 5) := by
  have key : ∀ {G : Type} [Group G] {S : Subgroup G}, S.index = 5 →
      IsGroupSubgroupSubfactorOf N M S → jonesIndex N M = 5 := fun hS h => by
    rw [(isIrreducible_and_jonesIndex h).2.2.2, hS]
    norm_num
  refine ⟨key ?_, key ?_, key ?_, key ?_, key ?_⟩
  · rw [Subgroup.index_bot, Nat.card_eq_fintype_card]
    rfl
  · have h := (Subgroup.zpowers (DihedralGroup.sr 0 : DihedralGroup 5)).card_mul_index
    rw [Nat.card_zpowers, DihedralGroup.orderOf_sr, DihedralGroup.nat_card] at h
    omega
  · have h := (SemidirectProduct.inr : MulAut (Multiplicative (ZMod 5)) →*
      Multiplicative (ZMod 5) ⋊[MonoidHom.id _] MulAut (Multiplicative (ZMod 5))).range.card_mul_index
    rw [← Nat.card_congr (MonoidHom.ofInjective SemidirectProduct.inr_injective).toEquiv,
      SemidirectProduct.card, mul_comm] at h
    rw [Nat.eq_of_mul_eq_mul_right Nat.card_pos h, Nat.card_eq_fintype_card]
    rfl
  · have := alternatingGroup.isPretransitive_of_three_le_card (Fin 5) (by simp)
    rw [MulAction.index_stabilizer_of_transitive, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [MulAction.index_stabilizer_of_transitive, Nat.card_eq_fintype_card, Fintype.card_fin]

end FurtherTheorems.IndexFive.Sanity
