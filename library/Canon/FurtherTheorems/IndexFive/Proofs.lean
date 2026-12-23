import Canon.Lemmas.FurtherTheorems.IndexFive.Proofs.Actions
import Canon.Lemmas.FurtherTheorems.IndexFive.Proofs.Groups
import Canon.Lemmas.FurtherTheorems.IndexFive.Proofs.Invariance
import Canon.FurtherTheorems.IndexFive.Statements

/-!
# The seven standard invariants of index five: proof

## Main results

* `FurtherTheorems.IndexFive.exists_seven_standardInvariants_proved`
-/

open Equiv MulAction SmallIndexSubfactors Subfactor

universe u

namespace FurtherTheorems.IndexFive

attribute [local instance 2000] MulAction.instMulAction in
/-- Proof of `exists_seven_standardInvariants`.

Route: the five transitive groups of degree five act outerly on the hyperfinite factor of type II₁,
and the fixed points of the whole group inside those of the stabiliser of a point give five
subfactors (`exists_fivePointModels`). For the question when two such subfactors are equivalent the
source quotes a criterion in terms of the groups. Departure: here the numbers of orbits on
quadruples of points tell the five apart (`eq_of_haveIsomorphic`, `eq_of_haveDual`), and any two
subfactors of the same group and subgroup have isomorphic invariants
(`haveIsomorphic_of_isGroupSubgroupSubfactorOf`). Every invariant has a dual
(`exists_haveDualStandardInvariants`); for the alternating and the symmetric group it is a new one,
since the centres of two boxes differ in dimension (`not_haveDual_self`). This makes seven, the
number in the classification at index five (`seven_standardInvariants_index_five_proved`), so there
are no others (`exists_of_index_five`) and the first three are self-dual (`haveDual_self_iff`). -/
theorem exists_seven_standardInvariants_proved :
    ∃ (H : Fin 7 → Type u) (_ : ∀ k, NormedAddCommGroup (H k))
      (_ : ∀ k, InnerProductSpace ℂ (H k)) (_ : ∀ k, CompleteSpace (H k))
      (N M : ∀ k, VonNeumannAlgebra (H k)),
      (∀ k, (N k).IsIIOneFactor ∧ (M k).IsIIOneFactor ∧ IsIrreducible (N k) (M k) ∧
        VonNeumannAlgebra.jonesIndex (N k) (M k) = 5 ∧ ¬ IsTemperleyLiebJones (N k) (M k)) ∧
      (∀ k l, HaveIsomorphicStandardInvariants (N k) (M k) (N l) (M l) → k = l) ∧
      (∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (P Q : VonNeumannAlgebra K), P.IsIIOneFactor → Q.IsIIOneFactor → IsIrreducible P Q →
        VonNeumannAlgebra.jonesIndex P Q = 5 →
        IsTemperleyLiebJones P Q ∨ ∃ k, HaveIsomorphicStandardInvariants P Q (N k) (M k)) ∧
      IsGroupSubgroupSubfactorOf (N 0) (M 0) (⊥ : Subgroup (Multiplicative (ZMod 5))) ∧
      IsGroupSubgroupSubfactorOf (N 1) (M 1)
        (Subgroup.zpowers (DihedralGroup.sr 0 : DihedralGroup 5)) ∧
      IsGroupSubgroupSubfactorOf (N 2) (M 2)
        (SemidirectProduct.inr : MulAut (Multiplicative (ZMod 5)) →*
          Multiplicative (ZMod 5) ⋊[MonoidHom.id _] MulAut (Multiplicative (ZMod 5))).range ∧
      IsGroupSubgroupSubfactorOf (N 3) (M 3)
        (MulAction.stabilizer (alternatingGroup (Fin 5)) (0 : Fin 5)) ∧
      IsGroupSubgroupSubfactorOf (N 4) (M 4)
        (MulAction.stabilizer (Equiv.Perm (Fin 5)) (0 : Fin 5)) ∧
      (∀ k ≤ 2, HaveDualStandardInvariants (N k) (M k) (N k) (M k)) ∧
      (¬ HaveDualStandardInvariants (N 3) (M 3) (N 3) (M 3) ∧
        HaveDualStandardInvariants (N 3) (M 3) (N 5) (M 5)) ∧
      (¬ HaveDualStandardInvariants (N 4) (M 4) (N 4) (M 4) ∧
        HaveDualStandardInvariants (N 4) (M 4) (N 6) (M 6)) ∧
      ∀ (k : Fin 7) (G : Type) [Group G] (S : Subgroup G),
        IsGroupSubgroupSubfactorOf (N k) (M k) S →
        ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
          (P Q : VonNeumannAlgebra K), IsGroupSubgroupSubfactorOf P Q S →
          HaveIsomorphicStandardInvariants P Q (N k) (M k) := by
  obtain ⟨H, i₁, i₂, i₃, N, M, -, hact⟩ := exists_fivePointModels.{u}
  choose R α hR hyp hα hN hM using hact
  have hb := base hR hα hN hM
  have hfin := jonesIndex_ne_top hR hα hN hM
  have hTLJ := not_isTemperleyLiebJones hR hα hN hM
  have hext : ∀ k, IsExtremal (N k) (M k) := fun k =>
    isExtremal_of_isIrreducible (hb k).2.2.1 (hb k).1 (hb k).2.1 (hfin k)
  have hrefl : ∀ k, HaveIsomorphicStandardInvariants (N k) (M k) (N k) (M k) := fun k =>
    haveIsomorphic_refl (hb k).1 (hb k).2.1 (hb k).2.2.1.1 (hfin k)
  choose A B hA hB hAB hidx hd using fun k =>
    exists_haveDualStandardInvariants (hb k).1 (hb k).2.1 (hb k).2.2.1 (hfin k)
  -- number `k` is the inclusion of group `s k`, or its dual if `b k` holds
  let s : Fin 7 → Fin 5 := ![0, 1, 2, 3, 4, 3, 4]
  let b : Fin 7 → Bool := ![false, false, false, false, false, true, true]
  have hsb : ∀ k l, s k = s l → b k = b l → k = l := by decide
  have hbs : ∀ k, b k = true → s k = 3 ∨ s k = 4 := by decide
  have hno : ∀ i j, (i = 3 ∨ i = 4) →
      ¬ HaveIsomorphicStandardInvariants (A i) (B i) (N j) (M j) := fun i j hi h => by
    have h' := haveDual_congr (hd i) (hrefl i) h
    obtain rfl := eq_of_haveDual hR hα hN hM h'
    exact not_haveDual_self hR hα hN hM hi h'
  let N' : ∀ k, VonNeumannAlgebra (H (s k)) := fun k => bif b k then A (s k) else N (s k)
  let M' : ∀ k, VonNeumannAlgebra (H (s k)) := fun k => bif b k then B (s k) else M (s k)
  have hgroup : ∀ (k : Fin 5) {G : Type} [Group G] {ρ : G →* Perm (Fin 5)},
      Function.Injective ρ → ρ.range = fivePointGroup k → ∀ {S : Subgroup G},
      (∀ g, g ∈ S ↔ ρ g 0 = 0) → IsGroupSubgroupSubfactorOf (N k) (M k) S :=
    fun k _ _ _ hρ h _ hS =>
      isGroupSubgroupSubfactorOf_of_range (hR k) (hyp k) (hα k) (hN k) (hM k) hρ h hS
  refine ⟨fun k => H (s k), fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
    N', M', fun k => ?_, fun k l hkl => ?_, fun K _ _ _ P Q hP hQ hirr h5 => ?_,
    hgroup 0 (by decide) range_rotations mem_bot_iff,
    hgroup 1 (by decide) range_pentagon mem_zpowers_sr_iff,
    hgroup 2 affine_injective range_affine mem_range_inr_iff,
    hgroup 3 (ρ := (alternatingGroup (Fin 5)).subtype) Subtype.val_injective
      (Subgroup.range_subtype _) fun _ => Iff.rfl,
    hgroup 4 (ρ := MonoidHom.id _) Function.injective_id (MonoidHom.range_eq_top.2
      Function.surjective_id) fun _ => Iff.rfl, fun k hk => ?_,
    ⟨not_haveDual_self hR hα hN hM (.inl rfl), hd 3⟩,
    ⟨not_haveDual_self hR hα hN hM (.inr rfl), hd 4⟩,
    fun k G _ S h K _ _ _ P Q h' => haveIsomorphic_of_isGroupSubgroupSubfactorOf h' h⟩
  · cases hk : b k <;> simp only [N', M', hk, cond_true, cond_false]
    · exact ⟨(hb _).1, (hb _).2.1, (hb _).2.2.1, (hb _).2.2.2, hTLJ _⟩
    · exact ⟨hA _, hB _, hAB _, (hidx _).trans (hb _).2.2.2, fun hT =>
        hTLJ _ (isTemperleyLiebJones_of_haveDual (haveDual_symm (hd _) (hext _)) hT)⟩
  · cases hk : b k <;> cases hl : b l <;> simp only [N', M', hk, hl, cond_true, cond_false] at hkl
    · exact hsb k l (eq_of_haveIsomorphic hR hα hN hM hkl) (hk.trans hl.symm)
    · exact absurd (haveIsomorphic_symm hkl) (hno _ _ (hbs l hl))
    · exact absurd hkl (hno _ _ (hbs k hk))
    · exact hsb k l (eq_of_haveIsomorphic hR hα hN hM
        (haveDual_unique (haveDual_symm (hd _) (hext _))
          (haveDual_congr (haveDual_symm (hd _) (hext _)) (haveIsomorphic_symm hkl) (hrefl _))))
        (hk.trans hl.symm)
  · refine or_iff_not_imp_left.2 fun hT => ?_
    rcases exists_of_index_five hR hα hN hM hP hQ hirr h5 hT with ⟨k, h⟩ | ⟨k, hk, h⟩
    · have hk : ∃ l, s l = k ∧ b l = false := by
        clear h
        revert k
        decide
      obtain ⟨l, rfl, hl⟩ := hk
      exact ⟨l, by simpa only [N', M', hl, cond_false] using h⟩
    · have hk : ∃ l, s l = k ∧ b l = true := by
        clear h
        revert k
        decide
      obtain ⟨l, rfl, hl⟩ := hk
      refine ⟨l, ?_⟩
      simp only [N', M', hl, cond_true]
      exact haveDual_unique h (hd _)
  · have hk' : b k = false ∧ ¬ (s k = 3 ∨ s k = 4) := by
      revert k
      decide
    simp only [N', M', hk'.1, cond_false]
    exact (haveDual_self_iff hR hα hN hM _).2 hk'.2

end FurtherTheorems.IndexFive
