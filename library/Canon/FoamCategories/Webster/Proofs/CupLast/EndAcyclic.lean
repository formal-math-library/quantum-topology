/-
The cup at the last place against any order that keeps its pair in order.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.EndAcyclic
import Canon.FoamCategories.Webster.Proofs.CupLast.Colours

/-!
# The cup at the last place has no higher `Tor` against orders that keep its pair

As at the first place: where the bimodule of a cup at the last place is induced from a module of
its ends beside a strip of the other strands, a permutation that keeps the order of the last two red
strands leads to an order that restricts to those of the two parts, so the higher `Tor` against the
bimodule of the permutation vanishes.

## Main statements

* `FloerLinks.Webster.CupLast.isTorAcyclic_cup_braiding_back_of_bridge`: the vanishing, from
  the cup as an induced module.
-/

noncomputable section

universe u v

open MulOpposite BalancedTensorProduct
open scoped TensorProduct Classical

namespace FloerLinks.Webster.CupLast

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open Canon.Stendhal (finP)
open FloerLinks.Webster.RedKLR
open FloerLinks.Webster.RedCut (redColours orderList)

attribute [local instance high] instBEqOfDecidableEq
attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra
  tensorLeftModule tensorRightModule

variable {I : Type u} {l : ℕ}

/-- The order of the other strands and of the ends has no repetition. -/
theorem nodup_wholeOrder :
    (orderList (restEmb l) ++ endsOrder I l : List (I ⊕ Fin (l + 2))).Nodup := by
  rw [← orderList_one]
  exact (List.nodup_finRange (l + 2)).map fun a b h => (1 : Equiv.Perm (Fin (l + 2)))⁻¹.injective
    (Sum.inr_injective h)

/-- The order of a permutation that keeps the last two in order restricts to that of the ends and
to an order of the others. -/
theorem exists_rest_order (μ : I →₀ ℕ) {π : Equiv.Perm (Fin (l + 2))}
    (hπ : π (Fin.last l).castSucc < π (Fin.last l).succ) :
    let ρ : List (I ⊕ Fin (l + 2)) := orderList (π⁻¹).toEmbedding
    ρ.Nodup ∧ (endsOrder I l).Sublist ρ ∧ ∃ τ : List (I ⊕ Fin (l + 2)), τ.Sublist ρ ∧
      (Finsupp.toMultiset (restWeight l μ)).filter (· ∈ redColours I (l + 2)) =
        (τ : Multiset (I ⊕ Fin (l + 2))) := by
  intro ρ
  have hρ : ρ.Nodup :=
    (List.nodup_finRange (l + 2)).map fun a b h => (π⁻¹).injective (Sum.inr_injective h)
  have hsub : [π (Fin.last l).castSucc, π (Fin.last l).succ].Sublist (List.finRange (l + 2)) := by
    rcases pair_sublist_total (List.mem_finRange (π (Fin.last l).castSucc))
      (List.mem_finRange (π (Fin.last l).succ)) (ne_of_lt hπ) with h | h
    · exact h
    · exact absurd ((List.pairwise_lt_finRange (l + 2)).sublist h |> List.rel_of_pairwise_cons)
        (fun h => lt_asymm hπ (h (List.mem_cons_self ..)))
  have hends : (endsOrder I l).Sublist ρ := by
    have h := hsub.map fun m => (Sum.inr (π⁻¹ m) : I ⊕ Fin (l + 2))
    simpa [ρ, endsOrder, orderList] using h
  refine ⟨hρ, hends, ρ.filter fun a => a ∉ endsOrder I l, List.filter_sublist, ?_⟩
  rw [filter_restWeight μ, ← Multiset.filter_coe,
    show (ρ : Multiset (I ⊕ Fin (l + 2))) =
        (orderList (restEmb l) ++ endsOrder I l : List (I ⊕ Fin (l + 2))) from
      (Multiset.coe_eq_coe.2 (List.perm_of_nodup_nodup_toFinset_eq hρ nodup_wholeOrder
        (by
          rw [← orderList_one]
          ext a
          simp only [ρ, orderList, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and]
          constructor
          · rintro ⟨m, rfl⟩
            exact ⟨π⁻¹ m, by simp⟩
          · rintro ⟨m, rfl⟩
            exact ⟨π m, by simp⟩))),
    Multiset.filter_coe, List.filter_append]
  have hd := List.nodup_append.1 (nodup_wholeOrder (I := I) (l := l))
  rw [List.filter_eq_nil_iff.2 (fun (a : I ⊕ Fin (l + 2)) (ha : a ∈ endsOrder I l) => by
      simp [ha]),
    List.filter_eq_self.2 (fun a ha => by simpa using fun e => hd.2.2 a ha a e rfl),
    List.append_nil]

variable [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} [NeZero D]
  {w₀ : List I} (hQ : IsParameterPolynomials C Q) (Lam : Fin (l + 2) → I → ℕ) {ν : Multiset I}
  {μ g : I →₀ ℕ} (hN : Finsupp.toMultiset (μ + g) = ν + capContent C w₀ Lam (Fin.last l))

/-- **The cup at the last place has no higher `Tor` against a permutation that keeps the order of
its pair**, given the cup as a module induced from the ends beside a strip of the other strands
whose pulls to the sequences are exact. -/
theorem isTorAcyclic_cup_braiding_back_of_bridge {π : Equiv.Perm (Fin (l + 2))}
    (hπ : π (Fin.last l).castSucc < π (Fin.last l).succ)
    {S₁ : Type (max u v)} [Ring S₁] [Algebra k S₁]
    {π₁ : Canon.KLR.SizeAlgebra (finP hQ.toOther Lam) (Canon.KLR.size (restWeight l μ)) →ₙ+* S₁}
    (hπ₁ : ∀ (c : k) a, π₁ (c • a) = c • π₁ a)
    (hcut : ∀ t, HasExactPull π₁
      (isIdempotentElem_cornerIdem (P := finP hQ.toOther Lam)
        (n := Canon.KLR.size (restWeight l μ))
        (orderLists (redColours I (l + 2)) (orderList (restEmb l))))
      (isIdempotentElem_E (P := finP hQ.toOther Lam) t))
    {L : Type (max u v)} [AddCommGroup L] [Module k L]
    [Module (isIdempotentElem_blockOrder (finP hQ.toOther Lam) (endsWeight l g)
      (redColours I (l + 2)) (endsOrder I l)).Cornerᵐᵒᵖ L]
    [SMulCommClass (isIdempotentElem_blockOrder (finP hQ.toOther Lam) (endsWeight l g)
      (redColours I (l + 2)) (endsOrder I l)).Cornerᵐᵒᵖ k L]
    [IsScalarTower k (isIdempotentElem_blockOrder (finP hQ.toOther Lam) (endsWeight l g)
      (redColours I (l + 2)) (endsOrder I l)).Cornerᵐᵒᵖ L]
    {hf : IsIdempotentElem (blockOrder (finP hQ.toOther Lam) (endsWeight l g)
        (redColours I (l + 2)) (endsOrder I l) ⊗ₜ[k] orderIdem (finP hQ.toOther Lam)
        (Canon.KLR.size (restWeight l μ)) (redColours I (l + 2)) (orderList (restEmb l)))} :
    letI he₁ := isIdempotentElem_cornerIdem (P := finP hQ.toOther Lam)
      (n := Canon.KLR.size (restWeight l μ))
      (orderLists (redColours I (l + 2)) (orderList (restEmb l)))
    letI he := isIdempotentElem_cornerIdem (P := finP hQ.toOther Lam)
      (n := Canon.KLR.size (restWeight l μ + endsWeight l g))
      (orderLists (redColours I (l + 2)) (orderList (restEmb l) ++ endsOrder I l))
    letI Y := Strip (NonUnitalRingHom.id S₁) (he₁.map π₁) π₁ he₁
    haveI : IsScalarTower k he₁.Cornerᵐᵒᵖ Y := Strip.isScalarTower_right hπ₁
    letI := twoBlockModule (hf₀ := isIdempotentElem_blockOrder (finP hQ.toOther Lam)
      (endsWeight l g) (redColours I (l + 2)) (endsOrder I l)) (hf₁ := he₁) hf L Y
    ∀ (κ : (cupBimodule C Q D w₀ Lam (Fin.last l) ν).carrier ≃+
        BalancedTensorProduct hf.Corner (L ⊗[k] Y)
          (Strip (lastBlock (finP hQ.toOther Lam) (endsWeight l g) (restWeight l μ)) hf
            (NonUnitalRingHom.id _) he)),
      (∀ (t : TensorProductAlgebra Q Lam (ν + capContent C w₀ Lam (Fin.last l))) (a : he.Corner),
          cornerVal (RedStrip.algebraValue hQ Lam hN 1 (lam' := Lam) rfl t) =
            RedStrip.toBlock hQ.toOther Lam (size_add μ g) (cornerVal a) →
          ∀ x, κ (op t • x) = op a • κ x) →
      IsTorAcyclic (TensorProductAlgebra Q Lam (ν + capContent C w₀ Lam (Fin.last l)))
        (cupBimodule C Q D w₀ Lam (Fin.last l) ν).carrier
        (braidingGradedBimodule C D Q Lam π (ν + capContent C w₀ Lam (Fin.last l))).carrier := by
  let he₁ := isIdempotentElem_cornerIdem (P := finP hQ.toOther Lam)
    (n := Canon.KLR.size (restWeight l μ))
    (orderLists (redColours I (l + 2)) (orderList (restEmb l)))
  have : IsScalarTower k he₁.Cornerᵐᵒᵖ
      (Strip (NonUnitalRingHom.id S₁) (he₁.map π₁) π₁ he₁) := Strip.isScalarTower_right hπ₁
  let := twoBlockModule (hf₀ := isIdempotentElem_blockOrder (finP hQ.toOther Lam)
    (endsWeight l g) (redColours I (l + 2)) (endsOrder I l)) (hf₁ := he₁) hf L
    (Strip (NonUnitalRingHom.id S₁) (he₁.map π₁) π₁ he₁)
  intro κ hκ
  let φ := RedStrip.toBlock hQ.toOther Lam (size_add μ g)
  let ρ : List (I ⊕ Fin (l + 2)) := orderList (π⁻¹).toEmbedding
  have he := isIdempotentElem_cornerIdem (P := finP hQ.toOther Lam)
    (n := Canon.KLR.size (restWeight l μ + endsWeight l g))
    (orderLists (redColours I (l + 2)) (orderList (restEmb l) ++ endsOrder I l))
  have hgρ : IsIdempotentElem (orderIdem (finP hQ.toOther Lam)
      (Canon.KLR.size (restWeight l μ + endsWeight l g)) (redColours I (l + 2)) ρ) :=
    isIdempotentElem_cornerIdem _
  have ee : φ (orderIdem (finP hQ.toOther Lam)
      (Canon.KLR.size (restWeight l μ + endsWeight l g)) (redColours I (l + 2))
      (orderList (restEmb l) ++ endsOrder I l)) =
      RedStrip.blockUnit hQ.toOther Lam (μ + g) 1 := by
    rw [← orderList_one]
    exact RedStrip.toBlock_orderIdem _ _
  have eg : φ (orderIdem (finP hQ.toOther Lam)
      (Canon.KLR.size (restWeight l μ + endsWeight l g)) (redColours I (l + 2)) ρ) =
      RedStrip.blockUnit hQ.toOther Lam (μ + g) π :=
    RedStrip.toBlock_orderIdem _ _
  obtain ⟨α, βB, hα, hBl⟩ := CupFirst.exists_stripFrame (he.map φ)
    (RedStrip.isIdempotentElem_blockUnit 1)
    (hgρ.map φ) (RedStrip.isIdempotentElem_blockUnit π) ee eg
    (RedStrip.algebraValue hQ Lam hN 1 (lam' := Lam) rfl)
    (AddEquiv.ofBijective
      (RedStrip.braidingStrip hQ Lam hN 1 π (lam' := Lam) rfl (mul_one π).symm)
      (RedStrip.braidingStrip_bijective hQ Lam hN 1 π (lam' := Lam) rfl (mul_one π).symm))
    (fun t x => RedStrip.braidingStrip_smul hQ Lam hN 1 π (lam' := Lam) rfl (mul_one π).symm t x)
  obtain ⟨hρ, hends, τ, hτ, hfilt⟩ := exists_rest_order (I := I) μ hπ
  exact isTorAcyclic_frame hπ₁ α βB hBl lastBlock_mul_orderIdem.1 lastBlock_mul_orderIdem.2
    (RedStrip.hasExactPull_toBlock _ nodup_wholeOrder _) κ
    (fun t a ha x => hκ t a ((hα t).symm.trans ha) x)
    (isTorAcyclic_lastBlock_order (by convert filter_endsWeight g)
      (by convert filter_restWeight μ) nodup_wholeOrder (List.sublist_append_right _ _)
      (List.sublist_append_left _ _) fun t _ => (hcut t).1)
    (isTorAcyclic_lastBlock_order (by convert filter_endsWeight g) (by convert hfilt) hρ hends hτ
      fun t _ => (hcut t).1)

end FloerLinks.Webster.CupLast

end
