/-
The cup at the first place against any order that keeps its pair in order.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.FrameOrders
import Canon.FoamCategories.Webster.Proofs.CupFirst.InducedBridge
import Canon.FoamCategories.Webster.Proofs.OrderStrips.EndBlock
import Canon.FoamCategories.Webster.Proofs.OrderStrips.FrameProducts
import Canon.FoamCategories.Webster.Proofs.RedStrip.BraidBijective
import Canon.Lemmas.FloerLinks.Webster.Moves.BraidingProductIso

/-!
# The cup at the first place has no higher `Tor` against orders that keep its pair

The bimodule of a cup at the first place is induced from the module of the box beside the strip of
the other strands. A permutation that keeps the order of the first two red strands leads to an
order that restricts to that of the box and to some order of the other strands, so the induced
module has no higher `Tor` against its bimodule.

## Main statements

* `FloerLinks.Webster.CupFirst.isTorAcyclic_cup_braiding_front_of_bridge`: the vanishing, from
  the cup as an induced module.
* `FloerLinks.Webster.CupFirst.isTorAcyclic_cup_braiding_front`: the vanishing for a weight and
  its dual.
-/

noncomputable section

universe u v

open MulOpposite BalancedTensorProduct
open scoped TensorProduct Classical

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open Canon.Stendhal (finP)
open FloerLinks.Webster.RedKLR
open FloerLinks.Webster.RedCut (redColours orderList)

attribute [local instance high] instBEqOfDecidableEq
attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra
  tensorLeftModule tensorRightModule

/-- A corner and strips from it to another, for equal idempotents. -/
theorem exists_stripFrame {S T B : Type*} [Ring S] [Ring T] [AddCommGroup B] [Module T B]
    {e e' g g' : S} (he : IsIdempotentElem e) (he' : IsIdempotentElem e')
    (hg : IsIdempotentElem g) (hg' : IsIdempotentElem g') (ee : e = e') (eg : g = g')
    (α₀ : T ≃+* he'.Corner)
    (β₀ : B ≃+ Strip (NonUnitalRingHom.id S) he' (NonUnitalRingHom.id S) hg')
    (hl : ∀ t x, β₀ (t • x) = α₀ t • β₀ x) :
    ∃ (α : T ≃+* he.Corner) (β : B ≃+ Strip (NonUnitalRingHom.id S) he (NonUnitalRingHom.id S) hg),
      (∀ t, cornerVal (α t) = cornerVal (α₀ t)) ∧ ∀ t x, β (t • x) = α t • β x := by
  subst ee eg
  exact ⟨α₀, β₀, fun _ => rfl, hl⟩

variable {I : Type u} {l : ℕ}

/-- The order of a permutation that keeps the first two in order restricts to that of the ends and
to an order of the others. -/
theorem exists_rest_order (μ : I →₀ ℕ) {π : Equiv.Perm (Fin (l + 2))} (hπ : π 0 < π 1) :
    let ρ : List (I ⊕ Fin (l + 2)) := orderList (π⁻¹).toEmbedding
    ρ.Nodup ∧ (endsOrder I l).Sublist ρ ∧ ∃ τ : List (I ⊕ Fin (l + 2)), τ.Sublist ρ ∧
      (Finsupp.toMultiset (restWeight l μ)).filter (· ∈ redColours I (l + 2)) =
        (τ : Multiset (I ⊕ Fin (l + 2))) := by
  intro ρ
  have hρ : ρ.Nodup :=
    (List.nodup_finRange (l + 2)).map fun a b h => (π⁻¹).injective (Sum.inr_injective h)
  have hsub : [π 0, π 1].Sublist (List.finRange (l + 2)) := by
    rcases pair_sublist_total (List.mem_finRange (π 0)) (List.mem_finRange (π 1))
      (ne_of_lt hπ) with h | h
    · exact h
    · exact absurd ((List.pairwise_lt_finRange (l + 2)).sublist h |> List.rel_of_pairwise_cons)
        (fun h => lt_asymm hπ (h (List.mem_cons_self ..)))
  have hends : (endsOrder I l).Sublist ρ := by
    have h := hsub.map fun m => (Sum.inr (π⁻¹ m) : I ⊕ Fin (l + 2))
    simpa [ρ, orderList] using h
  refine ⟨hρ, hends, ρ.filter fun a => a ∉ endsOrder I l, List.filter_sublist, ?_⟩
  have h1 : (1 : Equiv.Perm (Fin (l + 2))) 0 = 0 := rfl
  have h1' : (1 : Equiv.Perm (Fin (l + 2))) 1 = 1 := rfl
  rw [filter_restWeight μ h1 h1', ← Multiset.filter_coe,
    show (ρ : Multiset (I ⊕ Fin (l + 2))) =
        (endsOrder I l ++ orderList (restEmb 1) : List (I ⊕ Fin (l + 2))) from
      (Multiset.coe_eq_coe.2 (List.perm_of_nodup_nodup_toFinset_eq hρ (nodup_wholeOrder h1 h1')
        (by
          rw [← orderList_inv h1 h1']
          ext a
          simp only [ρ, orderList, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and]
          constructor
          · rintro ⟨m, rfl⟩
            exact ⟨π⁻¹ m, by simp⟩
          · rintro ⟨m, rfl⟩
            exact ⟨π m, by simp⟩))),
    Multiset.filter_coe, List.filter_append]
  have hd := List.nodup_append.1 (nodup_wholeOrder (I := I) h1 h1')
  rw [List.filter_eq_nil_iff.2 (fun a ha => by simp [ha]),
    List.filter_eq_self.2 (fun a ha => by simpa using fun e => hd.2.2 a e a ha rfl),
    List.nil_append]

variable [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} [NeZero D]
  {w₀ : List I} (hQ : IsParameterPolynomials C Q) (Lam : Fin (l + 2) → I → ℕ) {ν : Multiset I}
  {μ g : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w₀ Lam (0 : Fin (l + 1)))

/-- **The cup at the first place has no higher `Tor` against a permutation that keeps the order of
its pair**, given the cup as an induced module over the algebra below. -/
theorem isTorAcyclic_cup_braiding_front_of_bridge {π : Equiv.Perm (Fin (l + 2))} (hπ : π 0 < π 1)
    (κ :
      letI := twoBlockModule (hf₀ := isIdempotentElem_blockOrder (finP hQ.toOther Lam)
          (endsWeight l g) (redColours I (l + 2)) (endsOrder I l))
        (hf₁ := isIdempotentElem_restOrderIdem hQ Lam (μ := μ) (w := 1))
        (isIdempotentElem_pairIdem hQ Lam μ g 1)
        (BoxQuotient C Q hQ Lam g D w₀ hg) (RestStrip hQ Lam μ 1)
      (cupBimodule C Q D w₀ (Lam ∘ ⇑(1 : Equiv.Perm (Fin (l + 2)))⁻¹) (0 : Fin (l + 1)) ν).carrier
        ≃+ BalancedTensorProduct (isIdempotentElem_pairIdem hQ Lam μ g 1).Corner
          (BoxQuotient C Q hQ Lam g D w₀ hg ⊗[k] RestStrip hQ Lam μ 1)
          (Strip (firstBlock (finP hQ.toOther Lam) (endsWeight l g) (restWeight l μ))
            (isIdempotentElem_pairIdem hQ Lam μ g 1) (NonUnitalRingHom.id _)
            (isIdempotentElem_wholeIdem hQ Lam μ g 1)))
    (hκ :
      letI := twoBlockModule (hf₀ := isIdempotentElem_blockOrder (finP hQ.toOther Lam)
          (endsWeight l g) (redColours I (l + 2)) (endsOrder I l))
        (hf₁ := isIdempotentElem_restOrderIdem hQ Lam (μ := μ) (w := 1))
        (isIdempotentElem_pairIdem hQ Lam μ g 1)
        (BoxQuotient C Q hQ Lam g D w₀ hg) (RestStrip hQ Lam μ 1)
      ∀ (t : TensorProductAlgebra Q (Lam ∘ ⇑(1 : Equiv.Perm (Fin (l + 2)))⁻¹)
            (ν + capContent C w₀ (Lam ∘ ⇑(1 : Equiv.Perm (Fin (l + 2)))⁻¹) (0 : Fin (l + 1))))
          (a : (isIdempotentElem_wholeIdem hQ Lam μ g 1).Corner) x,
        cornerVal (RedStrip.algebraValue hQ Lam
            (toMultiset_add_capContent C w₀ (Lam ∘ ⇑(1 : Equiv.Perm (Fin (l + 2)))⁻¹)
              (0 : Fin (l + 1)) hν (capContent_comp Lam g hg rfl)) 1 rfl t) =
          RedStrip.toBlock hQ.toOther Lam (size_wholeWeight μ g) (cornerVal a) →
        κ (op t • x) = op a • κ x) :
    IsTorAcyclic (TensorProductAlgebra Q Lam (ν + capContent C w₀ Lam (0 : Fin (l + 1))))
      (cupBimodule C Q D w₀ Lam (0 : Fin (l + 1)) ν).carrier
      (braidingGradedBimodule C D Q Lam π (ν + capContent C w₀ Lam (0 : Fin (l + 1)))).carrier := by
  have h1 : (1 : Equiv.Perm (Fin (l + 2))) 0 = 0 := rfl
  have h1' : (1 : Equiv.Perm (Fin (l + 2))) 1 = 1 := rfl
  let hM := toMultiset_add_capContent C w₀ (Lam ∘ ⇑(1 : Equiv.Perm (Fin (l + 2)))⁻¹)
    (0 : Fin (l + 1)) hν (capContent_comp Lam g hg h1)
  let φ := RedStrip.toBlock hQ.toOther Lam (size_wholeWeight μ g)
  let ρ : List (I ⊕ Fin (l + 2)) := orderList (π⁻¹).toEmbedding
  have he := isIdempotentElem_wholeIdem hQ Lam μ g 1
  have hgρ : IsIdempotentElem (orderIdem (finP hQ.toOther Lam)
      (Canon.KLR.size (endsWeight l g + restWeight l μ)) (redColours I (l + 2)) ρ) :=
    isIdempotentElem_cornerIdem _
  have ee : φ (wholeIdem hQ Lam μ g 1) = RedStrip.blockUnit hQ.toOther Lam (μ + g) 1 := by
    rw [wholeIdem, ← orderList_inv h1 h1']
    exact RedStrip.toBlock_orderIdem _ _
  have eg : φ (orderIdem (finP hQ.toOther Lam)
      (Canon.KLR.size (endsWeight l g + restWeight l μ)) (redColours I (l + 2)) ρ) =
      RedStrip.blockUnit hQ.toOther Lam (μ + g) π :=
    RedStrip.toBlock_orderIdem _ _
  obtain ⟨α, βB, hα, hBl⟩ := exists_stripFrame (he.map φ) (RedStrip.isIdempotentElem_blockUnit 1)
    (hgρ.map φ) (RedStrip.isIdempotentElem_blockUnit π) ee eg
    (RedStrip.algebraValue hQ Lam hM 1 rfl)
    (AddEquiv.ofBijective (RedStrip.braidingStrip hQ Lam hM 1 π rfl (mul_one π).symm)
      (RedStrip.braidingStrip_bijective hQ Lam hM 1 π rfl (mul_one π).symm))
    (fun t x => RedStrip.braidingStrip_smul hQ Lam hM 1 π rfl (mul_one π).symm t x)
  obtain ⟨hρ, hends, τ, hτ, hfilt⟩ := exists_rest_order (I := I) μ hπ
  have hnd := nodup_wholeOrder (I := I) (w := (1 : Equiv.Perm (Fin (l + 2)))) h1 h1'
  have hrest : (orderList (restEmb (1 : Equiv.Perm (Fin (l + 2)))) :
      List (I ⊕ Fin (l + 2))).Nodup := (List.nodup_append.1 hnd).2.1
  exact isTorAcyclic_frame (restCut_smul) α βB hBl firstBlock_mul_orderIdem.1
    firstBlock_mul_orderIdem.2 (RedStrip.hasExactPull_toBlock _ hnd _) κ
    (fun t a ha x => hκ t a x ((hα t).symm.trans ha))
    (isTorAcyclic_firstBlock (by convert filter_endsWeight g)
      (by convert filter_restWeight μ h1 h1')
      hnd fun t _ =>
      (hasExactPull_restCut_E hQ.toOther Lam μ hrest t).1)
    (isTorAcyclic_firstBlock_order (by convert filter_endsWeight g) (by convert hfilt) hρ hends hτ
      fun t _ =>
      (hasExactPull_restCut_E hQ.toOther Lam μ hrest t).1)

/-- **The cup of a weight and its dual at the first place has no higher `Tor` against a permutation
that keeps the order of its pair.** -/
theorem isTorAcyclic_cup_braiding_front (hw : C.IsLongestWord w₀) {j : Fin (l + 1)}
    (hj : (j : ℕ) = 0) {π : Equiv.Perm (Fin (l + 2))} (hπ : π j.castSucc < π j.succ)
    (hdual : Lam j.succ = dualWeight C w₀ (Lam j.castSucc)) (ν : Multiset I) :
    IsTorAcyclic (TensorProductAlgebra Q Lam (ν + capContent C w₀ Lam j))
      (cupBimodule C Q D w₀ Lam j ν).carrier
      (braidingGradedBimodule C D Q Lam π (ν + capContent C w₀ Lam j)).carrier := by
  obtain rfl : ‹DecidableEq I› = Classical.decEq I := Subsingleton.elim _ _
  obtain rfl : j = 0 := Fin.ext hj
  have hQ : IsParameterPolynomials C Q := Fact.out
  have hν := Multiset.toFinsupp_toMultiset ν
  have hg := Multiset.toFinsupp_toMultiset (capContent C w₀ Lam (0 : Fin (l + 1)))
  have h1 : (1 : Equiv.Perm (Fin (l + 2))) 0 = 0 := rfl
  have h1' : (1 : Equiv.Perm (Fin (l + 2))) 1 = 1 := rfl
  have hmod : HasCapModules C Q D w₀ (Lam ∘ ⇑(1 : Equiv.Perm (Fin (l + 2)))⁻¹)
      (0 : Fin (l + 1)) ν :=
    hasCapModules_of_isLongestWord C Q D w₀ _ 0 hw hdual ν
  obtain ⟨κ, hκ, -⟩ := exists_inducedBridge hQ Lam hg h1 h1' hν (size_wholeWeight _ _) hmod
  exact isTorAcyclic_cup_braiding_front_of_bridge hQ Lam hν hg hπ κ hκ

end FloerLinks.Webster.CupFirst

end
