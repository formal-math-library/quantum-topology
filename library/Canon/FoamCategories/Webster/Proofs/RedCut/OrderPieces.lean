/-
The corner of an order of red colours as a product of tensor product algebras.
-/
import Canon.FoamCategories.Webster.Proofs.RedCut.HalfTwist
import Canon.FoamCategories.Webster.Proofs.RedCut.Trace

/-!
# The corner of an order as a product

For the order of red colours that `f` lists, the corner modulo the cut ideal is the product of
`T^(λ ∘ f)` over the contents with the right number of strands, and the dots, crossings and
sequence idempotents go to those of the factors.

## Main definitions

* `FloerLinks.Webster.RedCut.orderPiece`: the map to one factor.

## Main statements

* `FloerLinks.Webster.RedCut.orderPiece_bijective`: the product of all of them is bijective.
* `FloerLinks.Webster.RedCut.orderLevel_E`: the sequence idempotent of a triple.
-/

noncomputable section

universe u v

open Canon Canon.KLR Canon.KLR.SizeAlgebra
open Canon.Stendhal (finP finPoly finContent finColour finRelabel orderedLists colours Triple
  sizeCornerMap)
open Canon.TensorProductAlgebra (ofStendhal)
open scoped Classical

namespace FloerLinks.Webster.RedCut

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k] {P : KLRParameters D k}
  {L ℓ : ℕ} {lam : Fin L → I → ℕ} {f : Fin ℓ ↪ Fin L} {n : ℕ}

variable [Fintype I]

instance (m : ℕ) : Finite {ν : I →₀ ℕ // KLR.size ν + ℓ = m} :=
  Finite.of_injective (fun ν => finContent (ℓ := ℓ) ν.1 ν.2) fun _ _ h =>
    Subtype.ext (Canon.Stendhal.Components.finContent_injective h)

/-- The map to the level on a class, at one content. -/
theorem orderLevel_cutMap_apply (r : SizeAlgebra (finP P lam) n) (ν : I →₀ ℕ) :
    orderLevel P lam f n (cutMap (finP P lam) (redColours I L) n r) ν =
      sizeCornerMap P (lam ∘ f) ν n (rangeMap (finP_Q_orderColours P lam f) n r) := by
  rw [orderLevel_cutMap, Canon.Stendhal.Components.levelMap_mk]

/-- The map to the level lives on the level. -/
theorem orderLevel_apply_of_ne {ν : I →₀ ℕ} (h : KLR.size ν + ℓ ≠ n)
    (u : CutAlgebra (finP P lam) (redColours I L) n) : orderLevel P lam f n u ν = 0 := by
  obtain ⟨r, rfl⟩ := cutMap_surjective u
  rw [orderLevel_cutMap_apply, Canon.Stendhal.sizeCornerMap_of_ne h, LinearMap.zero_apply]

/-- The idempotent of the order is one on the level. -/
theorem orderLevel_orderCorner_apply {ν : I →₀ ℕ} (h : KLR.size ν + ℓ = n) :
    orderLevel P lam f n (orderCorner P lam f n) ν = 1 := by
  rw [orderLevel_orderCorner, Canon.Stendhal.Components.levelIdem, if_pos h]

variable (P lam f n) in
/-- The map of the corner of an order to the tensor product algebra of a content. -/
def orderPiece (ν : I →₀ ℕ) (h : KLR.size ν + ℓ = n) :
    (isIdempotentElem_cutOrder (finP P lam) (redColours I L) n (orderList f)).Corner →+*
      TensorProductAlgebra P (lam ∘ f) ν where
  toFun u := orderLevel P lam f n (cornerVal u) ν
  map_one' := by rw [cornerVal_one]; exact orderLevel_orderCorner_apply h
  map_mul' u v := by
    rw [cornerVal_mul]
    have h1 := congrFun (orderLevel_mul (f := f) (cornerVal u) (cornerVal v)) ν
    rw [Pi.mul_apply, show cornerVal u * orderCorner P lam f n = cornerVal u from
      cornerVal_mul_self u] at h1
    exact h1
  map_zero' := by rw [cornerVal_zero, map_zero]; rfl
  map_add' u v := by rw [cornerVal_add, map_add]; rfl

/-- The map to a factor on an element. -/
theorem orderPiece_apply {ν : I →₀ ℕ} (h : KLR.size ν + ℓ = n)
    (u : (isIdempotentElem_cutOrder (finP P lam) (redColours I L) n (orderList f)).Corner) :
    orderPiece P lam f n ν h u = orderLevel P lam f n (cornerVal u) ν :=
  rfl

/-- The level map is one to one on the corner. -/
theorem orderLevel_cornerVal_injective :
    Function.Injective fun u : (isIdempotentElem_cutOrder (finP P lam) (redColours I L) n
      (orderList f)).Corner => orderLevel P lam f n (cornerVal u) := fun u v h => by
  refine sub_eq_zero.1 (cornerVal_injective ((eq_zero_of_orderLevel (f := f) ?_ ?_).trans
    cornerVal_zero.symm))
  · rw [show orderCorner P lam f n * cornerVal (u - v) = cornerVal (u - v) from mul_cornerVal _]
    exact cornerVal_mul_self _
  · have hs : cornerVal (u - v) = cornerVal u - cornerVal v :=
      eq_sub_of_add_eq ((cornerVal_add _ _).symm.trans (congrArg _ (sub_add_cancel u v)))
    rw [hs, map_sub]
    exact sub_eq_zero.2 h

/-- **The corner of an order is the product of the factors.** -/
theorem orderPiece_bijective : Function.Bijective
    fun (u : (isIdempotentElem_cutOrder (finP P lam) (redColours I L) n (orderList f)).Corner)
      (ν : {ν : I →₀ ℕ // KLR.size ν + ℓ = n}) => orderPiece P lam f n ν.1 ν.2 u := by
  refine ⟨fun u v h => orderLevel_cornerVal_injective (funext fun ν => ?_), fun z => ?_⟩
  · by_cases hν : KLR.size ν + ℓ = n
    · exact congrFun h ⟨ν, hν⟩
    · exact (orderLevel_apply_of_ne hν _).trans (orderLevel_apply_of_ne hν _).symm
  · obtain ⟨u, hu, hb⟩ := exists_orderLevel_eq (P := P) (lam := lam) (f := f) (n := n)
      (fun ν => if h : KLR.size ν + ℓ = n then z ⟨ν, h⟩ else 0)
    refine ⟨toCorner _ u ?_ ?_, funext fun ν => ?_⟩
    · show orderCorner P lam f n * u = u
      rw [← hu]
      simp only [← mul_assoc, orderCorner_mul_self]
    · show u * orderCorner P lam f n = u
      rw [← hu]
      simp only [mul_assoc, orderCorner_mul_self]
    · show orderLevel P lam f n _ ν.1 = z ν
      rw [cornerVal_toCorner, hb, Pi.mul_apply, Canon.Stendhal.Components.levelIdem, if_pos ν.2,
        one_mul, dif_pos ν.2]

/-- The dots. -/
theorem orderLevel_X {ν : I →₀ ℕ} (h : KLR.size ν + ℓ = n) (a : ℕ) :
    orderLevel P lam f n (cutMap (finP P lam) (redColours I L) n (X (finP P lam) a)) ν =
      ofStendhal P (lam ∘ f) ν (StendhalAlgebra.x P (lam ∘ f) ν a) := by
  rw [orderLevel_cutMap_apply, rangeMap_X, Canon.Stendhal.sizeCornerMap_apply h,
    show X (finP P (lam ∘ f)) a (finContent ν h) = KLR.x (finP P (lam ∘ f)) (finContent ν h).1 a
      from rfl, finRelabel, KLR.relabel_x, Canon.Stendhal.cornerMap_x]

/-- The crossings. -/
theorem orderLevel_T {ν : I →₀ ℕ} (h : KLR.size ν + ℓ = n) (a : ℕ) :
    orderLevel P lam f n (cutMap (finP P lam) (redColours I L) n (T (finP P lam) a)) ν =
      ofStendhal P (lam ∘ f) ν (StendhalAlgebra.tau P (lam ∘ f) ν a) := by
  rw [orderLevel_cutMap_apply, rangeMap_T, Canon.Stendhal.sizeCornerMap_apply h,
    show T (finP P (lam ∘ f)) a (finContent ν h) = KLR.tau (finP P (lam ∘ f)) (finContent ν h).1 a
      from rfl, finRelabel, KLR.relabel_tau, Canon.Stendhal.cornerMap_tau]

/-- The sequence idempotent of a triple, with the red colours of the order. -/
theorem orderLevel_E {ν : I →₀ ℕ} (h : KLR.size ν + ℓ = n) (w : Triple ν ℓ)
    (g : ℕ → I ⊕ Fin L) (hg : ∀ m : Fin ℓ, g m = Sum.inr (f m)) :
    orderLevel P lam f n (cutMap (finP P lam) (redColours I L) n
        (E (finP P lam) ((colours 0 w.1).map (Sum.elim Sum.inl g)))) =
      Pi.single ν (TensorProductAlgebra.e P (lam ∘ f) w) := by
  let s := (KLR.seqEquiv (finColour I ℓ) (Canon.Stendhal.mapDomain_finContent ν h)).symm w.toSeq
  have hs : (colours 0 w.1) = s.1.map (finColour I ℓ) := by
    rw [← KLR.seqEquiv_val (finColour I ℓ) (Canon.Stendhal.mapDomain_finContent ν h),
      Equiv.apply_symm_apply]
    rfl
  have hmap : (colours 0 w.1).map (Sum.elim Sum.inl g) = s.1.map (orderColours I f) := by
    rw [hs, List.map_map]
    refine List.map_congr_left fun c _ => ?_
    rcases c with i | m
    · rfl
    · exact hg m
  funext μ
  rw [orderLevel_cutMap_apply, rangeMap_E, hmap,
    show {l' : List (I ⊕ Fin ℓ) | l'.map (orderColours I f) = s.1.map (orderColours I f)} = {s.1}
      from Set.ext fun l' => (List.map_injective_iff.2 (orderColours I f).injective).eq_iff,
    cornerIdem_singleton]
  by_cases hμ : KLR.size μ + ℓ = n
  swap
  · rw [Canon.Stendhal.sizeCornerMap_of_ne hμ, LinearMap.zero_apply,
      Pi.single_eq_of_ne fun e : μ = ν => hμ (by rw [e]; exact h)]
  rw [Canon.Stendhal.sizeCornerMap_apply hμ]
  rcases eq_or_ne μ ν with rfl | hne
  · rw [Pi.single_eq_same, show E (n := n) (finP P (lam ∘ f)) s.1 (finContent μ hμ) =
      KLR.e (finP P (lam ∘ f)) s from dif_pos s.2, finRelabel, KLR.relabel_e,
      Equiv.apply_symm_apply, Canon.Stendhal.cornerMap_e]
  · rw [Pi.single_eq_of_ne hne, E_apply_of_ne _ fun e => hne ?_, map_zero, map_zero]
    refine Canon.Stendhal.Components.finContent_injective (h := hμ) (h' := h) (Subtype.ext ?_)
    exact (Function.LeftInverse.injective Finsupp.toMultiset_toFinsupp (s.2.symm.trans e)).symm

end FloerLinks.Webster.RedCut

end
