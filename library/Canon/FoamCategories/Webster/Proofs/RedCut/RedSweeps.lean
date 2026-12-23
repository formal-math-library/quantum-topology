/-
The red sweeps.
-/
import Canon.FoamCategories.Webster.Proofs.RedCut.OrderPieces
import Canon.FoamCategories.Webster.Proofs.RedCut.RedSweep
import Canon.Lemmas.FloerLinks.Webster.Moves.TorPieces
import Canon.FoamCategories.Webster.Proofs.FirstRed.Projection

/-!
# Red sweeps

Read in the tensor product algebras, the quotient map of the sweep of a red strand forgets the
first red strand. So it is a product of first-red inflations, which have no higher `Tor` and
finite projective dimension; with one red strand it is an isomorphism or zero.

## Main statements

* `FloerLinks.Webster.RedCut.orderPiece_sweep`: the sweep forgets the first strand.
* `FloerLinks.Webster.RedCut.hasRedSweeps`: the red sweeps.
-/

noncomputable section

universe u v

open MulOpposite CategoryTheory Canon Canon.KLR Canon.KLR.SizeAlgebra
open Canon.Stendhal (finP colours Triple)
open Canon.TensorProductAlgebra (ofStendhal)
open scoped Classical

namespace FloerLinks.Webster

namespace RedCut

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k] {P : KLRParameters D k}
  {L ℓ : ℕ} {lam : Fin L → I → ℕ} {n : ℕ}

/-- A triple that is not violated begins with a red strand. -/
theorem exists_tail_of_not_isViolated {ν : I →₀ ℕ} (w : Triple ν (ℓ + 1)) (h : ¬ w.IsViolated) :
    ∃ w' : Triple ν ℓ, w.1 = none :: w'.1 := by
  obtain ⟨c, l, hl⟩ : ∃ c l, w.1 = c :: l :=
    List.exists_cons_of_ne_nil fun e => by simpa [e] using w.length_eq
  rcases c with _ | i
  · refine ⟨⟨l, ?_⟩, hl⟩
    have h1 := w.2
    rw [hl, ← Multiset.cons_coe, Multiset.replicate_succ, Multiset.add_cons] at h1
    exact (Multiset.cons_inj_right _).1 h1
  · exact absurd ⟨i, l, hl⟩ h

/-- The dot on the first strand is zero in `T^λ`. -/
theorem ofStendhal_x_zero (lam' : Fin (ℓ + 1) → I → ℕ) (ν : I →₀ ℕ) :
    ofStendhal P lam' ν (StendhalAlgebra.x P lam' ν 0) = 0 := by
  rw [← mul_one (StendhalAlgebra.x P lam' ν 0), ← StendhalAlgebra.sum_e, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun w _ => ?_
  by_cases h : w.IsViolated
  · rw [map_mul]
    exact (congrArg (_ * ·) (TensorProductAlgebra.e_eq_zero_of_isViolated P lam' h)).trans
      (mul_zero _)
  · obtain ⟨w', hw⟩ := exists_tail_of_not_isViolated w h
    rw [StendhalAlgebra.x_red P lam' (a := 0) (l₁ := []) hw rfl, map_zero]

/-- The crossing of the first two strands is zero in `T^λ`. -/
theorem ofStendhal_tau_zero (lam' : Fin (ℓ + 1) → I → ℕ) (ν : I →₀ ℕ) :
    ofStendhal P lam' ν (StendhalAlgebra.tau P lam' ν 0) = 0 := by
  rw [← mul_one (StendhalAlgebra.tau P lam' ν 0), ← StendhalAlgebra.sum_e, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun w _ => ?_
  by_cases h : w.IsViolated
  · rw [map_mul]
    exact (congrArg (_ * ·) (TensorProductAlgebra.e_eq_zero_of_isViolated P lam' h)).trans
      (mul_zero _)
  obtain ⟨w', hw⟩ := exists_tail_of_not_isViolated w h
  rcases hl : w'.1 with _ | ⟨c, l⟩
  · have := w.length_eq
    rw [hw, hl, List.length_singleton] at this
    rw [StendhalAlgebra.tau_out P lam' (by omega), zero_mul, map_zero]
  rcases c with _ | i
  · rw [StendhalAlgebra.tau_red P lam' (a := 0) (l₁ := []) (l₂ := l)
      (hw.trans (by rw [hl]; rfl)) rfl,
      map_zero]
  · rw [StendhalAlgebra.tau_mul_e, map_mul]
    refine (congrArg (· * _) (TensorProductAlgebra.e_eq_zero_of_isViolated P lam'
      ⟨i, none :: l, ?_⟩)).trans (zero_mul _)
    exact Triple.swap_val_append (l₁ := []) (hw.trans (by rw [hl]; rfl)) rfl

/-- Without red strands a non-empty block of `T^λ` is zero. -/
theorem subsingleton_of_no_red (lam' : Fin 0 → I → ℕ) {ν : I →₀ ℕ} (hν : KLR.size ν ≠ 0) :
    Subsingleton (TensorProductAlgebra P lam' ν) := by
  refine subsingleton_of_zero_eq_one ?_
  rw [← map_one (ofStendhal P lam' ν), ← StendhalAlgebra.sum_e, map_sum]
  refine (Finset.sum_eq_zero fun w _ => TensorProductAlgebra.e_eq_zero_of_isViolated P lam' ?_).symm
  obtain ⟨c, l, hl⟩ : ∃ c l, w.1 = c :: l :=
    List.exists_cons_of_ne_nil fun e => hν (by simpa [e] using w.length_eq.symm)
  rcases c with _ | i
  · have h : (none : Option I) ∈ (w.1 : Multiset (Option I)) := by simp [hl]
    rw [w.2] at h
    simp at h
  · exact ⟨i, l, hl⟩

/-- An order lists its first colour first. -/
theorem orderList_succ (f' : Fin (ℓ + 1) ↪ Fin L) :
    orderList (I := I) f' = Sum.inr (f' 0) :: orderList ((Fin.succEmb ℓ).trans f') := by
  rw [orderList, List.finRange_succ, List.map_cons, List.map_map]
  rfl

/-- The letters read from a line of strands one red strand further. -/
theorem map_colours_succ {J : Type*} {g g' : ℕ → I ⊕ J} (hg : ∀ m, g' (m + 1) = g m) :
    ∀ (m : ℕ) (l : List (Option I)),
      (colours (m + 1) l).map (Sum.elim Sum.inl g') = (colours m l).map (Sum.elim Sum.inl g)
  | _, [] => rfl
  | m, none :: l => by simp [colours, hg, map_colours_succ hg (m + 1) l]
  | m, some i :: l => by simp [colours, map_colours_succ hg m l]

variable [Fintype I] {f' : Fin (ℓ + 1) ↪ Fin L}

/-- Adding a first strand is linear. -/
theorem addFirst_smul {J : Type*} [Fintype J] {D' : CartanDatum J} {Q : KLRParameters D' k}
    (i : J) (c : k) (r : SizeAlgebra Q n) : addFirst Q n i (c • r) = c • addFirst Q n i r := by
  simp only [addFirst_apply, addLast_apply, map_smul, smul_mul_assoc]

/-- A product in the corner of an order goes to the product. -/
theorem orderLevel_cornerVal_mul {f : Fin ℓ ↪ Fin L}
    (u v : (isIdempotentElem_cutOrder (finP P lam) (redColours I L) n (orderList f)).Corner) :
    orderLevel P lam f n (cornerVal (u * v)) =
      orderLevel P lam f n (cornerVal u) * orderLevel P lam f n (cornerVal v) := by
  rw [cornerVal_mul, ← orderLevel_mul, show cornerVal u * orderCorner P lam f n = cornerVal u from
    cornerVal_mul_self u]

/-- The colour of the first strand fixes the idempotent of the order. -/
theorem orderLevel_mul_colour_zero (y : SizeAlgebra (finP P lam) (n + 1)) :
    orderLevel P lam f' (n + 1) (cutMap (finP P lam) (redColours I L) (n + 1)
        (y * colour (finP P lam) 0 (Sum.inr (f' 0)))) =
      orderLevel P lam f' (n + 1) (cutMap (finP P lam) (redColours I L) (n + 1) y) := by
  have hq : cutMap (finP P lam) (redColours I L) (n + 1)
      (colour (finP P lam) 0 (Sum.inr (f' 0))) * orderCorner P lam f' (n + 1) =
        orderCorner P lam f' (n + 1) := by
    rw [orderCorner, orderList_succ f', cutMap_orderLists_cons (Set.mem_range_self _), ← map_mul,
      ← addFirst_one, ← map_mul, one_mul]
  refine (orderLevel_corner_mul_mul (f := f') _).symm.trans ?_
  rw [map_mul (cutMap (finP P lam) (redColours I L) (n + 1)), mul_assoc, mul_assoc, hq,
    ← mul_assoc, orderLevel_corner_mul_mul]

/-- The corner of an order of no colours is zero above the empty line. -/
theorem subsingleton_corner_of_no_red {f : Fin 0 ↪ Fin L} (hn : n ≠ 0) :
    Subsingleton
      (isIdempotentElem_cutOrder (finP P lam) (redColours I L) n (orderList f)).Corner :=
  have : ∀ ν : {ν : I →₀ ℕ // KLR.size ν + 0 = n},
      Subsingleton (TensorProductAlgebra P (lam ∘ f) ν.1) := fun ν =>
    subsingleton_of_no_red _ fun e => hn (by rw [← ν.2, e])
  orderPiece_bijective.1.subsingleton

variable
  {π : (isIdempotentElem_cutOrder (finP P lam) (redColours I L) (n + 1) (orderList f')).Corner →+*
    (isIdempotentElem_cutOrder (finP P lam) (redColours I L) n
      (orderList ((Fin.succEmb ℓ).trans f'))).Corner}
  (hfirst : ∀ g β, cornerVal β = orderCorner P lam f' (n + 1) *
      cutMap (finP P lam) (redColours I L) (n + 1)
        (addFirst (finP P lam) n (Sum.inr (f' 0)) g) * orderCorner P lam f' (n + 1) →
    cornerVal (π β) = orderCorner P lam ((Fin.succEmb ℓ).trans f') n *
      cutMap (finP P lam) (redColours I L) n g * orderCorner P lam ((Fin.succEmb ℓ).trans f') n)

include hfirst

/-- A diagram with a first strand added, and its image under the sweep. -/
theorem exists_orderLevel_addFirst (g : SizeAlgebra (finP P lam) n) :
    ∃ β, orderLevel P lam f' (n + 1) (cornerVal β) = orderLevel P lam f' (n + 1)
        (cutMap (finP P lam) (redColours I L) (n + 1)
          (addFirst (finP P lam) n (Sum.inr (f' 0)) g)) ∧
      orderLevel P lam ((Fin.succEmb ℓ).trans f') n (cornerVal (π β)) =
        orderLevel P lam ((Fin.succEmb ℓ).trans f') n
          (cutMap (finP P lam) (redColours I L) n g) := by
  refine ⟨toCorner _ (orderCorner P lam f' (n + 1) * cutMap (finP P lam) (redColours I L) (n + 1)
      (addFirst (finP P lam) n (Sum.inr (f' 0)) g) * orderCorner P lam f' (n + 1))
    (show orderCorner P lam f' (n + 1) * _ = _ by simp only [← mul_assoc, orderCorner_mul_self])
    (show _ * orderCorner P lam f' (n + 1) = _ by simp only [mul_assoc, orderCorner_mul_self]),
    ?_, ?_⟩
  · rw [cornerVal_toCorner, orderLevel_corner_mul_mul]
  · rw [hfirst g _ (cornerVal_toCorner _ _ _), orderLevel_corner_mul_mul]

/-- A scalar and its image under the sweep. -/
theorem exists_orderLevel_scalar (c : k) : ∃ β,
    orderLevel P lam f' (n + 1) (cornerVal β) =
        c • orderLevel P lam f' (n + 1) (orderCorner P lam f' (n + 1)) ∧
      orderLevel P lam ((Fin.succEmb ℓ).trans f') n (cornerVal (π β)) =
        c • orderLevel P lam ((Fin.succEmb ℓ).trans f') n
          (orderCorner P lam ((Fin.succEmb ℓ).trans f') n) := by
  obtain ⟨β, h1, h2⟩ := exists_orderLevel_addFirst hfirst (c • 1)
  have hone : ∀ {ℓ' m : ℕ} (f : Fin ℓ' ↪ Fin L),
      orderLevel P lam f m (cutMap (finP P lam) (redColours I L) m 1) =
        orderLevel P lam f m (orderCorner P lam f m) := fun {ℓ' m} f => by
    rw [cutMap_one, ← orderLevel_corner_mul_mul, mul_one, orderCorner_mul_self]
  refine ⟨β, ?_, ?_⟩
  · rw [h1, addFirst_smul, cutMap_smul, map_smul, addFirst_one,
      ← one_mul (colour (finP P lam) 0 _), orderLevel_mul_colour_zero, hone]
  · rw [h2, cutMap_smul, map_smul, hone]

/-- **The sweep forgets the first strand.** -/
theorem orderPiece_sweep {ν : I →₀ ℕ} (h : KLR.size ν + ℓ = n)
    (h' : KLR.size ν + (ℓ + 1) = n + 1)
    (φ : TensorProductAlgebra P (lam ∘ f') ν →ₐ[k]
      TensorProductAlgebra P (lam ∘ ((Fin.succEmb ℓ).trans f')) ν)
    (map_e : ∀ (w : Triple ν (ℓ + 1)) (w' : Triple ν ℓ), w.1 = none :: w'.1 →
      φ (TensorProductAlgebra.e P (lam ∘ f') w) =
        TensorProductAlgebra.e P (lam ∘ ((Fin.succEmb ℓ).trans f')) w')
    (map_x : ∀ a, φ (ofStendhal P _ ν (StendhalAlgebra.x P (lam ∘ f') ν (a + 1))) =
      ofStendhal P _ ν (StendhalAlgebra.x P (lam ∘ ((Fin.succEmb ℓ).trans f')) ν a))
    (map_tau : ∀ a, φ (ofStendhal P _ ν (StendhalAlgebra.tau P (lam ∘ f') ν (a + 1))) =
      ofStendhal P _ ν (StendhalAlgebra.tau P (lam ∘ ((Fin.succEmb ℓ).trans f')) ν a))
    (β : (isIdempotentElem_cutOrder (finP P lam) (redColours I L) (n + 1)
      (orderList f')).Corner) :
    orderPiece P lam ((Fin.succEmb ℓ).trans f') n ν h (π β) =
      φ (orderPiece P lam f' (n + 1) ν h' β) := by
  let f := (Fin.succEmb ℓ).trans f'
  let Q : TensorProductAlgebra P (lam ∘ f') ν → Prop := fun y => ∃ β,
    orderLevel P lam f' (n + 1) (cornerVal β) = Pi.single ν y ∧
      orderLevel P lam f n (cornerVal (π β)) ν = φ y
  have hadd : ∀ y z, Q y → Q z → Q (y + z) := fun y z ⟨β, h1, h2⟩ ⟨β', h3, h4⟩ =>
    ⟨β + β', by rw [cornerVal_add, map_add, h1, h3, Pi.single_add],
      by rw [map_add π, cornerVal_add, map_add (orderLevel P lam f n), Pi.add_apply, h2, h4,
        map_add φ]⟩
  have hzero : Q 0 := ⟨0, by rw [cornerVal_zero, map_zero, Pi.single_zero],
    by rw [map_zero π, cornerVal_zero, map_zero, map_zero φ]; rfl⟩
  have hmul : ∀ y z, Q y → Q z → Q (y * z) := fun y z ⟨β, h1, h2⟩ ⟨β', h3, h4⟩ =>
    ⟨β * β', by rw [orderLevel_cornerVal_mul, h1, h3, Pi.single_mul],
      by rw [map_mul π, orderLevel_cornerVal_mul, Pi.mul_apply, h2, h4, map_mul φ]⟩
  have he : ∀ w, Q (TensorProductAlgebra.e P (lam ∘ f') w) := fun w => by
    by_cases hw : w.IsViolated
    · rw [TensorProductAlgebra.e_eq_zero_of_isViolated P _ hw]
      exact hzero
    obtain ⟨w', hw'⟩ := exists_tail_of_not_isViolated w hw
    let g : ℕ → I ⊕ Fin L := fun m =>
      if hm : m < ℓ then Sum.inr (f ⟨m, hm⟩) else Sum.inr (f' 0)
    let g' : ℕ → I ⊕ Fin L
      | 0 => Sum.inr (f' 0)
      | m + 1 => g m
    have hg : ∀ m : Fin ℓ, g m = Sum.inr (f m) := fun m => dif_pos m.isLt
    have hg' : ∀ m : Fin (ℓ + 1), g' m = Sum.inr (f' m) := fun m => by
      refine Fin.cases rfl (fun m => ?_) m
      exact hg m
    obtain ⟨β, h1, h2⟩ := exists_orderLevel_addFirst hfirst
      (E (finP P lam) ((colours 0 w'.1).map (Sum.elim Sum.inl g)))
    refine ⟨β, ?_, ?_⟩
    · have hl : (colours 0 w.1).map (Sum.elim Sum.inl g') =
          Sum.inr (f' 0) :: (colours 0 w'.1).map (Sum.elim Sum.inl g) := by
        rw [hw', colours, List.map_cons]
        exact congrArg _ (map_colours_succ (fun _ => rfl) 0 w'.1)
      rw [h1, addFirst_E _ (by simp [h]), ← hl, orderLevel_E h' w g' hg']
    · rw [h2, orderLevel_E h w' g hg, Pi.single_eq_same, map_e w w' hw']
  have hone : Q 1 := by
    rw [← map_one (ofStendhal P (lam ∘ f') ν), ← StendhalAlgebra.sum_e, map_sum]
    exact Finset.sum_induction _ Q hadd hzero fun w _ => he w
  obtain ⟨β₁, hβ₁, hβ₁'⟩ := hone
  rw [map_one φ] at hβ₁'
  have hgen : ∀ (y : TensorProductAlgebra P (lam ∘ f') ν) (β₀ : _),
      orderLevel P lam f' (n + 1) (cornerVal β₀) ν = y →
      orderLevel P lam f n (cornerVal (π β₀)) ν = φ y → Q y := fun y β₀ h1 h2 =>
    ⟨β₀ * β₁, by
      rw [orderLevel_cornerVal_mul, hβ₁]
      funext μ
      rcases eq_or_ne μ ν with rfl | hμ
      · rw [Pi.mul_apply, Pi.single_eq_same, Pi.single_eq_same, mul_one, h1]
      · rw [Pi.mul_apply, Pi.single_eq_of_ne hμ, Pi.single_eq_of_ne hμ, mul_zero],
      by rw [map_mul π, orderLevel_cornerVal_mul, Pi.mul_apply, h2, hβ₁', mul_one]⟩
  have hall : ∀ y, Q y := fun y => by
    obtain ⟨r, rfl⟩ := TensorProductAlgebra.ofStendhal_surjective P _ y
    induction r using StendhalAlgebra.induction with
    | algebraMap c =>
      obtain ⟨β₀, h1, h2⟩ := exists_orderLevel_scalar hfirst c
      refine hgen _ β₀ ?_ ?_
      · rw [h1, Pi.smul_apply, orderLevel_orderCorner_apply h', AlgHom.commutes,
          Algebra.algebraMap_eq_smul_one]
      · rw [h2, Pi.smul_apply, orderLevel_orderCorner_apply h, AlgHom.commutes, AlgHom.commutes,
          Algebra.algebraMap_eq_smul_one]
    | e w => exact he w
    | x a =>
      rcases a with _ | a
      · rw [ofStendhal_x_zero]
        exact hzero
      by_cases ha : a < n
      · obtain ⟨β₀, h1, h2⟩ := exists_orderLevel_addFirst hfirst (X (finP P lam) a)
        refine hgen _ β₀ ?_ ?_
        · rw [h1, addFirst_X _ ha, orderLevel_mul_colour_zero, orderLevel_X h']
        · rw [h2, orderLevel_X h, map_x]
      · rw [StendhalAlgebra.x_out P _ (by omega), map_zero]
        exact hzero
    | tau a =>
      rcases a with _ | a
      · rw [ofStendhal_tau_zero]
        exact hzero
      by_cases ha : a + 1 < n
      · obtain ⟨β₀, h1, h2⟩ := exists_orderLevel_addFirst hfirst (T (finP P lam) a)
        refine hgen _ β₀ ?_ ?_
        · rw [h1, addFirst_T _ ha, orderLevel_mul_colour_zero, orderLevel_T h']
        · rw [h2, orderLevel_T h, map_tau]
      · rw [StendhalAlgebra.tau_out P _ (by omega), map_zero]
        exact hzero
    | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb
    | mul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb
  obtain ⟨β₂, h1, h2⟩ := hall (orderPiece P lam f' (n + 1) ν h' β)
  have heq : β * β₁ = β₂ := orderLevel_cornerVal_injective <| by
    show orderLevel P lam f' (n + 1) _ = orderLevel P lam f' (n + 1) _
    rw [orderLevel_cornerVal_mul, hβ₁, h1, orderPiece_apply]
    funext μ
    rcases eq_or_ne μ ν with rfl | hμ
    · rw [Pi.mul_apply, Pi.single_eq_same, Pi.single_eq_same, mul_one]
    · rw [Pi.mul_apply, Pi.single_eq_of_ne hμ, Pi.single_eq_of_ne hμ, mul_zero]
  rw [← heq, map_mul π, orderLevel_cornerVal_mul, Pi.mul_apply, hβ₁', mul_one] at h2
  exact h2

omit hfirst in
/-- With one red strand and no black one the sweep is one to one. -/
theorem injective_sweep_of_one_red {f' : Fin 1 ↪ Fin L}
    {π : (isIdempotentElem_cutOrder (finP P lam) (redColours I L) 1 (orderList f')).Corner →+*
      (isIdempotentElem_cutOrder (finP P lam) (redColours I L) 0
        (orderList ((Fin.succEmb 0).trans f'))).Corner}
    (hfirst : ∀ g β, cornerVal β = orderCorner P lam f' 1 *
        cutMap (finP P lam) (redColours I L) 1
          (addFirst (finP P lam) 0 (Sum.inr (f' 0)) g) * orderCorner P lam f' 1 →
      cornerVal (π β) = orderCorner P lam ((Fin.succEmb 0).trans f') 0 *
        cutMap (finP P lam) (redColours I L) 0 g * orderCorner P lam ((Fin.succEmb 0).trans f') 0)
    (hB : ¬ Subsingleton (isIdempotentElem_cutOrder (finP P lam) (redColours I L) 0
      (orderList ((Fin.succEmb 0).trans f'))).Corner) :
    Function.Injective π := by
  have hsize : KLR.size (0 : I →₀ ℕ) = 0 := by simp [KLR.size]
  have h0 : KLR.size (0 : I →₀ ℕ) + 0 = 0 := by omega
  have h1 : KLR.size (0 : I →₀ ℕ) + 1 = 1 := by omega
  have honly : ∀ μ : I →₀ ℕ, KLR.size μ = 0 → μ = 0 := fun μ hμ =>
    Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp
      ((Multiset.card_eq_zero.1 hμ).trans (map_zero _).symm)
  have hscalar : ∀ y : TensorProductAlgebra P (lam ∘ f') (0 : I →₀ ℕ), ∃ c : k, y = c • 1 := by
    intro y
    obtain ⟨r, rfl⟩ := TensorProductAlgebra.ofStendhal_surjective P _ y
    induction r using StendhalAlgebra.induction with
    | algebraMap c => exact ⟨c, by rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]⟩
    | e w =>
      have hw : ∀ z : Triple (0 : I →₀ ℕ) 1, z = w := fun z => by
        have key : ∀ z : Triple (0 : I →₀ ℕ) 1, z.1 = [none] := fun z => by
          have h2 : (z.1 : Multiset (Option I)) = ([none] : List (Option I)) := by
            rw [z.2]; simp
          exact List.perm_singleton.1 (Multiset.coe_eq_coe.1 h2)
        exact Triple.ext ((key z).trans (key w).symm)
      refine ⟨1, ?_⟩
      rw [one_smul, ← map_one (ofStendhal P (lam ∘ f') 0), ← StendhalAlgebra.sum_e,
        Finset.sum_eq_single w (fun z _ hz => absurd (hw z) hz) (by simp)]
    | x a =>
      refine ⟨0, ?_⟩
      rcases a with _ | a
      · rw [ofStendhal_x_zero, zero_smul]
      · rw [StendhalAlgebra.x_out P _ (by omega), map_zero, zero_smul]
    | tau a => exact ⟨0, by rw [StendhalAlgebra.tau_out P _ (by omega), map_zero, zero_smul]⟩
    | add a b ha hb =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨d, hd⟩ := hb
      exact ⟨c + d, by rw [map_add, hc, hd, add_smul]⟩
    | mul a b ha hb =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨d, hd⟩ := hb
      exact ⟨c * d, by rw [map_mul, hc, hd, smul_mul_smul_comm, one_mul]⟩
  refine (injective_iff_map_eq_zero _).2 fun β hβ => ?_
  obtain ⟨c, hc⟩ := hscalar (orderPiece P lam f' 1 0 h1 β)
  obtain ⟨β₀, e1, e2⟩ := exists_orderLevel_scalar hfirst c
  have hββ : β = β₀ := orderPiece_bijective.1 (funext fun ⟨μ, hμ⟩ => by
    obtain rfl := honly μ (by omega)
    show orderPiece P lam f' 1 0 hμ β = orderPiece P lam f' 1 0 hμ β₀
    rw [hc, orderPiece_apply, e1, Pi.smul_apply, orderLevel_orderCorner_apply hμ])
  have hz :
      c • (1 : TensorProductAlgebra P (lam ∘ ((Fin.succEmb 0).trans f')) (0 : I →₀ ℕ)) = 0 := by
    rw [← orderLevel_orderCorner_apply (f := (Fin.succEmb 0).trans f') h0, ← Pi.smul_apply, ← e2,
      ← hββ, hβ, cornerVal_zero, map_zero]
    rfl
  have hc0 : c = 0 := by
    by_contra hc0
    refine hB ⟨fun u v => orderPiece_bijective.1 (funext fun ⟨μ, hμ⟩ => ?_)⟩
    obtain rfl := honly μ (by omega)
    have := subsingleton_of_zero_eq_one (((smul_eq_zero_iff_right hc0).1 hz).symm)
    exact Subsingleton.elim _ _
  exact orderPiece_bijective.1 (funext fun ⟨μ, hμ⟩ => by
    obtain rfl := honly μ (by omega)
    show orderPiece P lam f' 1 0 hμ β = orderPiece P lam f' 1 0 hμ 0
    rw [hc, hc0, zero_smul, map_zero])

omit hfirst

/-- The quotient of the sweep, read at the order itself, has no higher `Tor` and finite
projective dimension. -/
theorem sweep_torAcyclic_and_dimension
    {ρ : List (I ⊕ Fin L)} (hρ : orderList f' = ρ)
    (π : (isIdempotentElem_cutOrder (finP P lam) (redColours I L) (n + 1) ρ).Corner →+*
      (isIdempotentElem_cutOrder (finP P lam) (redColours I L) n
        (orderList ((Fin.succEmb ℓ).trans f'))).Corner)
    (hfirst : ∀ g β, cornerVal β =
        cutMap (finP P lam) (redColours I L) (n + 1)
            (cornerIdem (finP P lam) (n + 1) (orderLists (redColours I L) ρ)) *
          cutMap (finP P lam) (redColours I L) (n + 1)
            (addFirst (finP P lam) n (Sum.inr (f' 0)) g) *
          cutMap (finP P lam) (redColours I L) (n + 1)
            (cornerIdem (finP P lam) (n + 1) (orderLists (redColours I L) ρ)) →
      cornerVal (π β) = orderCorner P lam ((Fin.succEmb ℓ).trans f') n *
        cutMap (finP P lam) (redColours I L) n g * orderCorner P lam ((Fin.succEmb ℓ).trans f') n)
    (hsurj : Function.Surjective π) :
    (letI := Module.compHom (isIdempotentElem_cutOrder (finP P lam) (redColours I L) n
      (orderList ((Fin.succEmb ℓ).trans f'))).Corner π
    letI := Module.compHom (isIdempotentElem_cutOrder (finP P lam) (redColours I L) n
      (orderList ((Fin.succEmb ℓ).trans f'))).Corner π.op
    IsTorAcyclic (isIdempotentElem_cutOrder (finP P lam) (redColours I L) (n + 1) ρ).Corner
      (isIdempotentElem_cutOrder (finP P lam) (redColours I L) n
        (orderList ((Fin.succEmb ℓ).trans f'))).Corner
      (isIdempotentElem_cutOrder (finP P lam) (redColours I L) n
        (orderList ((Fin.succEmb ℓ).trans f'))).Corner) ∧
    letI := Module.compHom (isIdempotentElem_cutOrder (finP P lam) (redColours I L) n
      (orderList ((Fin.succEmb ℓ).trans f'))).Corner π.op
    ∃ d, HasProjectiveDimensionLT (ModuleCat.of
      (isIdempotentElem_cutOrder (finP P lam) (redColours I L) (n + 1) ρ).Cornerᵐᵒᵖ
      (isIdempotentElem_cutOrder (finP P lam) (redColours I L) n
        (orderList ((Fin.succEmb ℓ).trans f'))).Corner) d := by
  subst hρ
  rcases ℓ with _ | ℓ
  · refine isTorAcyclic_and_dimension_of_bijective π ?_
    rcases eq_or_ne n 0 with rfl | hn
    · exact or_iff_not_imp_left.2 fun hB => ⟨injective_sweep_of_one_red hfirst hB, hsurj⟩
    · exact Or.inl (subsingleton_corner_of_no_red hn)
  have : Fintype {ν : I →₀ ℕ // KLR.size ν + (ℓ + 1 + 1) = n + 1} := Fintype.ofFinite _
  choose φ hφ using fun ν => hasFirstRedInflations P (lam ∘ f') ν
  let φ' : ∀ ν, TensorProductAlgebra P (lam ∘ f') ν →ₐ[k]
      TensorProductAlgebra P (lam ∘ ((Fin.succEmb (ℓ + 1)).trans f')) ν := φ
  have hB : Function.Bijective fun
      (u : (isIdempotentElem_cutOrder (finP P lam) (redColours I L) n
        (orderList ((Fin.succEmb (ℓ + 1)).trans f'))).Corner)
      (ν : {ν : I →₀ ℕ // KLR.size ν + (ℓ + 1 + 1) = n + 1}) =>
        orderPiece P lam ((Fin.succEmb (ℓ + 1)).trans f') n ν.1
          (show KLR.size ν.1 + (ℓ + 1) = n by have := ν.2; omega) u :=
    ⟨fun u v e => orderPiece_bijective.1 (funext fun ⟨ν, hν⟩ => congrFun e ⟨ν, by omega⟩),
      fun z => by
        obtain ⟨u, hu⟩ := (orderPiece_bijective (P := P) (lam := lam)
          (f := (Fin.succEmb (ℓ + 1)).trans f') (n := n)).2 fun ν => z ⟨ν.1, by
            have := ν.2; omega⟩
        exact ⟨u, funext fun ν => congrFun hu ⟨ν.1, by have := ν.2; omega⟩⟩⟩
  have hcomm : ∀ β (ν : {ν : I →₀ ℕ // KLR.size ν + (ℓ + 1 + 1) = n + 1}),
      orderPiece P lam ((Fin.succEmb (ℓ + 1)).trans f') n ν.1
          (show KLR.size ν.1 + (ℓ + 1) = n by have := ν.2; omega) (π β) =
        (φ' ν.1).toRingHom (orderPiece P lam f' (n + 1) ν.1 ν.2 β) := fun β ν =>
    orderPiece_sweep hfirst (by have := ν.2; omega) ν.2 (φ' ν.1) (hφ ν.1).map_e (hφ ν.1).map_x
      (hφ ν.1).map_tau β
  refine ⟨isTorAcyclic_of_piecewise π
      (fun ν : {ν : I →₀ ℕ // KLR.size ν + (ℓ + 1 + 1) = n + 1} =>
        orderPiece P lam f' (n + 1) ν.1 ν.2)
      (fun ν : {ν : I →₀ ℕ // KLR.size ν + (ℓ + 1 + 1) = n + 1} =>
        orderPiece P lam ((Fin.succEmb (ℓ + 1)).trans f') n ν.1
          (show KLR.size ν.1 + (ℓ + 1) = n by have := ν.2; omega))
      (fun ν => (φ' ν.1).toRingHom) orderPiece_bijective hB hcomm ?_, ?_⟩
  · exact fun ν => (hφ ν.1).isTorAcyclic
  · exact exists_hasProjectiveDimensionLT_of_pieces π
      (fun ν : {ν : I →₀ ℕ // KLR.size ν + (ℓ + 1 + 1) = n + 1} =>
        orderPiece P lam f' (n + 1) ν.1 ν.2)
      (fun ν : {ν : I →₀ ℕ // KLR.size ν + (ℓ + 1 + 1) = n + 1} =>
        orderPiece P lam ((Fin.succEmb (ℓ + 1)).trans f') n ν.1
          (show KLR.size ν.1 + (ℓ + 1) = n by have := ν.2; omega))
      (fun ν => (φ' ν.1).toRingHom) orderPiece_bijective hB hcomm fun ν => (hφ ν.1).right_dimension

/-- **A red strand that is first in the other order sweeps across all others**, with no higher
`Tor` and finite projective dimension of the quotient. -/
theorem hasRedSweeps (P : KLRParameters D k) (lam : Fin L → I → ℕ) :
    HasRedSweeps (finP P lam) (redColours I L) := by
  intro n b σ τ hb hσ hred hτ
  have hτ' : (b :: τ).Nodup :=
    ((hτ.cons b).trans (List.perm_append_singleton b σ).symm).nodup_iff.2 hσ
  have hred' : ∀ a ∈ b :: τ, a ∈ redColours I L :=
    List.forall_mem_cons.2 ⟨hb, fun a ha => hred a (hτ.mem_iff.1 ha)⟩
  obtain ⟨ℓ', f', hf'⟩ := exists_orderList_eq hτ' hred'
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ, ℓ' = ℓ + 1 := ⟨ℓ' - 1, by
    have := congrArg List.length hf'
    simp [orderList] at this
    omega⟩
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 (hf'.symm.trans (orderList_succ f'))
  obtain ⟨π, Φ, hsw, -, hfirst⟩ := exists_isRedSweep
    (hp' := isIdempotentElem_cutOrder (finP P lam) (redColours I L) n σ)
    (hq := isIdempotentElem_cutOrder (finP P lam) (redColours I L) (n + 1)
      (Sum.inr (f' 0) :: orderList ((Fin.succEmb ℓ).trans f')))
    (hq' := isIdempotentElem_cutOrder (finP P lam) (redColours I L) n
      (orderList ((Fin.succEmb ℓ).trans f'))) hb hσ hτ'
  exact ⟨π, Φ, hsw, sweep_torAcyclic_and_dimension hf' π hfirst hsw.surjective⟩

end RedCut

end FloerLinks.Webster

end
