import Canon.Lemmas.GaussDiagram.Formula.ArrowDiagram
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The signed versions of an arrow diagram

An arrow diagram is a based Gauss diagram without signs: it comes from one for every choice of
signs of its arrows, hence from `2 ^ n` of them if it has `n` arrows.  Its pairing with a Gauss
diagram is the alternating sum of the pairings of these signed versions.

## Main results

* `Checks.SignedVersions.card_toArrowDiagram_eq`
* `Checks.SignedVersions.arrowPairing_single_eq_finsum`
-/

open BasedGaussDiagram WKnot

namespace Checks.SignedVersions

/-- A valid word is twice as long as the list of its tails. -/
theorem length_eq_two_mul {ι : Type*} {w : List (ι ⊕ ι)} (h : Valid w) :
    w.length = 2 * (tails w).length := by
  have e := (perm_tails_heads w).length_eq
  rw [List.length_append, List.length_map, List.length_map, h.2.length_eq] at e
  omega

/-- Every arrow diagram is the arrow diagram of a based Gauss diagram. -/
theorem toArrowDiagram_surjective : Function.Surjective toArrowDiagram := by
  intro A
  have hv := A.valid_word
  have hL : A.word.length = 2 * A.degree := length_eq_two_mul hv
  have hswap (x : ℕ ⊕ ℕ) (hx : x ∈ A.word) : x.swap ∈ A.word := by
    cases x
    · exact hv.inr_mem_iff.2 hx
    · exact hv.inr_mem_iff.1 hx
  let letter (i : Fin (2 * A.degree)) : ℕ ⊕ ℕ := A.word[(i : ℕ)]'(by omega)
  have hmem (i) : letter i ∈ A.word := List.getElem_mem _
  have hinj : Function.Injective letter := fun i j h => Fin.ext (hv.nodup.getElem_inj_iff.1 h)
  have hsurj (x) (hx : x ∈ A.word) : ∃ i, letter i = x := by
    obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 hx
    exact ⟨⟨k, hL ▸ hk⟩, e⟩
  choose p hp using fun i => hsurj _ (hswap _ (hmem i))
  let D : BasedGaussDiagram :=
    { arrows := A.degree
      partner := p
      isHead := fun i => (letter i).isRight
      sign := fun _ => 1
      partner_partner := fun i => hinj (by rw [hp, hp, Sum.swap_swap])
      isHead_partner := fun i => by
        rw [hp]
        cases letter i <;> rfl
      sign_partner := fun _ => rfl }
  refine ⟨D, ?_⟩
  let f (i : Fin (2 * A.degree)) : ℕ := arrowOf (letter i)
  have hw : (List.ofFn D.letterAt).map (Sum.map f f) = A.word := by
    refine List.ext_getElem (by simp [D, hL]) fun k h1 h2 => ?_
    rw [List.getElem_map, List.getElem_ofFn, letterAt_eq]
    have e := hp ⟨k, hL ▸ h2⟩
    change Sum.map f f (if (letter ⟨k, _⟩).isRight = true then _ else Sum.inl (p ⟨k, _⟩)) =
      letter ⟨k, hL ▸ h2⟩
    cases h : letter ⟨k, hL ▸ h2⟩ <;> simp_all [f]
  have hf : Set.InjOn f (arrows (List.ofFn D.letterAt)) := by
    have hhead (i) (hi : i ∈ arrows (List.ofFn D.letterAt)) : letter i = Sum.inr (f i) := by
      obtain ⟨j, hj⟩ | ⟨j, hj⟩ := hi.imp (List.mem_ofFn' _ _).1 (List.mem_ofFn' _ _).1 <;>
        rw [letterAt_eq] at hj
      · change (if (letter j).isRight = true then _ else Sum.inl (p j)) = _ at hj
        have e := hp j
        cases h : letter j <;> simp_all [f]
      · change (if (letter j).isRight = true then _ else Sum.inl (p j)) = _ at hj
        cases h : letter j <;> simp_all [f]
    exact fun i hi j hj h => hinj (by rw [hhead i hi, hhead j hj, h])
  exact (ArrowDiagram.ofWord_map f _ hf).symm.trans (hw ▸ A.ofWord_word)

/-- An arrow diagram with `n` arrows has `2 ^ n` signed versions. -/
theorem card_toArrowDiagram_eq (A : ArrowDiagram) :
    Nat.card {D : BasedGaussDiagram // D.toArrowDiagram = A} = 2 ^ A.degree := by
  obtain ⟨D, rfl⟩ := toArrowDiagram_surjective A
  have hdeg : D.toArrowDiagram.degree = D.arrows := by
    have h := length_eq_two_mul D.valid_ofFn_letterAt
    rw [List.length_ofFn] at h
    exact (ArrowDiagram.degree_ofWord D.valid_ofFn_letterAt).trans (by omega)
  have hhead (i) : D.headOf i ∈ D.heads := by
    rw [BasedGaussDiagram.heads, Finset.mem_filter_univ, headOf]
    cases h : D.isHead i <;> simp [h, D.isHead_partner]
  let e (s : D.heads → ℤˣ) : {E : BasedGaussDiagram // E.toArrowDiagram = D.toArrowDiagram} :=
    ⟨{ D with
        sign := fun i => s ⟨D.headOf i, hhead i⟩
        sign_partner := fun i => by simp only [D.headOf_partner] }, rfl⟩
  have he : Function.Bijective e := by
    constructor
    · intro s t h
      have h := eq_of_heq (BasedGaussDiagram.mk.inj (congrArg Subtype.val h)).2.2.2
      ext1 x
      have hx : D.headOf x = x := if_pos (Finset.mem_filter_univ _ |>.1 x.2)
      simpa only [e, hx] using congrFun h x
    · rintro ⟨E, hE⟩
      obtain ⟨σ, ⟨hp, hh⟩, -⟩ := (toArrowDiagram_eq_iff _ _).1 hE
      obtain ⟨n, p, h, s, h1, h2, h3⟩ := E
      obtain rfl : n = D.arrows := by
        have := Fin.equiv_iff_eq.1 ⟨σ.toEquiv⟩
        simpa using this
      obtain rfl : σ = OrderIso.refl _ := Subsingleton.elim _ _
      obtain rfl : p = D.partner := funext hp
      obtain rfl : h = D.isHead := funext fun i => (hh i).symm
      refine ⟨fun x => s x, Subtype.ext ?_⟩
      simp only [e, BasedGaussDiagram.mk.injEq, heq_eq_eq, true_and]
      ext1 i
      unfold headOf
      split_ifs
      · rfl
      · exact h3 i
  have hcard : D.heads.card = D.arrows := by
    have h := D.card_ends D.heads
    rw [Finset.eq_univ_of_forall fun i => D.mem_ends.2 (hhead i), Finset.card_univ,
      Fintype.card_fin, Finset.filter_true_of_mem (s := D.heads)
        (fun i hi => (Finset.mem_filter.1 hi).2)] at h
    omega
  rw [← Nat.card_congr (Equiv.ofBijective e he), hdeg, Nat.card_fun, Nat.card_eq_fintype_card,
    Fintype.card_units_int, Nat.card_eq_fintype_card, Fintype.card_coe, hcard]

/-- The pairing of an arrow diagram with a Gauss diagram `G` is the alternating sum of the
pairings of its signed versions with `G`: the sign of a version is `-1` to the number of its
negative arrows. -/
theorem arrowPairing_single_eq_finsum (A : ArrowDiagram) (G : BasedGaussDiagram) :
    arrowPairing (Finsupp.single A 1) G =
      ∑ᶠ (B : BasedGaussDiagram) (_ : B.toArrowDiagram = A),
        (-1) ^ (B.heads.filter fun i => B.sign i = -1).card * pairing (Finsupp.single B 1) G := by
  have hsign (B : BasedGaussDiagram) : ∏ i ∈ B.heads, (B.sign i : ℤ) =
      (-1) ^ (B.heads.filter fun i => B.sign i = -1).card := by
    rw [← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases Int.units_eq_one_or (B.sign i) with h | h
    · rw [h, if_neg (by decide), Units.val_one]
    · simp [h]
  have hpair (B : BasedGaussDiagram) : pairing (Finsupp.single B 1) G =
      subdiagramMap (Finsupp.single G 1) B := by
    simp [pairing]
  rw [arrowPairing_single_eq_sum, finsum_congr fun B => finsum_eq_if]
  refine (Eq.symm (finsum_eq_sum_of_support_subset _ fun B hB => ?_)).trans
    (finsum_congr fun B => ?_)
  · refine Finsupp.mem_support_iff.2 fun h => hB ?_
    simp only [h, mul_zero, ite_self]
  · rw [hpair, ← hsign]
    rfl

end Checks.SignedVersions
