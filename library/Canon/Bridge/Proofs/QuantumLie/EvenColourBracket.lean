/-
The even colours of quantum `sl₂` on the closures of braids.
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RankOneBridge.Colour
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.ColouringSumBracket

/-!
# The value of the even colours on a closed braid

The colour of the even weights below `r - 1`, each weighted by its dimension, gives a closed braid
the even Kirby bracket of every diagram of its framed closure.

## Main statements

* `Canon.RankOneBridge.evenColour`: the colour of the even weights.
* `Canon.RankOneBridge.eq_bracketEval_evenKirbyBracket_of_isColourValue`
-/

noncomputable section

open Finset

namespace Canon.RankOneBridge

open BraidGroup BraidWord CartanDatum
open LusztigSpecialisation (WeylModule IsColouredInvariant exists_isColouredInvariant_weylModule
  trace_pivotalElement_weylModule_A1)

/-- The colour of the weights `2 i`, `i ≤ k / 2`, each weighted by its dimension at the level
`v ^ (1/2) = z`. -/
def evenColour (k : ℕ) (z : ℂˣ) : Colour (Fin 1) ℂ :=
  ∑ i : Fin (k / 2 + 1), Finsupp.single (fun _ => 2 * (i : ℕ)) (colorWeight (z ^ 2) (2 * i))

/-- The even weights are listed once. -/
theorem injective_evenWeight (k : ℕ) :
    Function.Injective fun (i : Fin (k / 2 + 1)) (_ : Fin 1) => 2 * (i : ℕ) :=
  fun a b h => Fin.ext (by simpa using congrFun h 0)

/-- The coefficient of an even weight is its dimension. -/
theorem evenColour_apply (k : ℕ) (z : ℂˣ) (i : Fin (k / 2 + 1)) :
    evenColour k z (fun _ => 2 * (i : ℕ)) = colorWeight (z ^ 2) (2 * i) := by
  rw [evenColour, Finsupp.finsetSum_apply, Finset.sum_eq_single i
    (fun j _ hj => Finsupp.single_eq_of_ne' fun h => hj (injective_evenWeight k h))
    (fun h => (h (mem_univ i)).elim), Finsupp.single_eq_same]

/-- Only the even weights occur. -/
theorem support_evenColour_subset (k : ℕ) (z : ℂˣ) :
    (evenColour k z).support ⊆ univ.image fun (i : Fin (k / 2 + 1)) (_ : Fin 1) => 2 * (i : ℕ) := by
  classical
  intro g hg
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hg)
  exact mem_image.2 ⟨i, mem_univ i, (Finset.mem_singleton.1 (Finsupp.support_single_subset hi)).symm⟩

/-- A value of the even colours on a closed braid is the even Kirby bracket of every diagram of
its framed closure. -/
theorem eq_bracketEval_evenKirbyBracket_of_isColourValue {k : ℕ} (hk : Odd k) {z : ℂˣ} {J : Type}
    [Fintype J] {n : ℕ} {β : BraidGroup n} {f : Fin n → J} {x : ℂ}
    (h : (typeA 1).IsColourValue z β f (fun _ => evenColour k z) x) {F : SpatialFramedLink}
    (hF : β.IsFramedClosure F) {D : LinkDiagram} (hD : D.RepresentsFramed F) :
    x = bracketEval z (D.evenKirbyBracket (k + 2)) := by
  classical
  obtain ⟨⟨hsurj, hiff⟩, value, hvalue, rfl⟩ := h
  have hfin : (typeA 1).IsFiniteType := TypeA.isFiniteType
  have hN : (typeA 1).connectionIndex = 2 := by
    rw [TypeA.isFiniteType.connectionIndex_eq_natAbs_det]
    simp [typeA, CartanMatrix.A]
  have hq : (typeA 1).quantumParameter z = z ^ 2 := by rw [quantumParameter, hN]
  have hroot : (typeA 1).rMatrixRoot z = z := by
    rw [rMatrixRoot, hN, NaturalModule.weightDenominator_A1, Nat.div_self two_pos, pow_one]
  have hcol : ∀ p, f (toPerm β p) = f p := fun p =>
    (hiff _ p).2 (Equiv.Perm.SameCycle.refl _ _).apply_left
  choose X hX using fun g : J → Fin 1 → ℕ =>
    exists_isColouredInvariant_weylModule (D := typeA 1) (g := g) hfin (ζ := z ^ 2) (s := z)
      (by rw [NaturalModule.weightDenominator_A1]) β f hcol
  have hconv : ∀ {q s : ℂˣ} {g : J → Fin 1 → ℕ} {y : ℂ}, q = z ^ 2 → s = z →
      IsColouredInvariant (typeA 1) q s (fun j => WeylModule (typeA 1) q (g j)) β f y →
        IsColouredInvariant (typeA 1) (z ^ 2) z (fun j => WeylModule (typeA 1) (z ^ 2) (g j)) β f y := by
    rintro _ _ g y rfl rfl h
    exact h
  let w : Fin (k / 2 + 1) → Fin 1 → ℕ := fun i _ => 2 * (i : ℕ)
  have hval : ∑ g ∈ Fintype.piFinset fun _ : J => (evenColour k z).support,
      (∏ j, evenColour k z (g j)) * value g =
      ∑ b : J → Fin (k / 2 + 1),
        (∏ j, colorWeight (z ^ 2) (2 * (b j : ℕ))) * X (fun j => w (b j)) := by
    calc _ = ∑ g ∈ Fintype.piFinset fun _ : J => (evenColour k z).support,
          (∏ j, evenColour k z (g j)) * X g := by
          refine sum_congr rfl fun g hg => congrArg _ ?_
          exact (hconv hq hroot (hvalue g hg)).unique hfin (hX g)
      _ = ∑ g ∈ Fintype.piFinset fun _ : J => univ.image w,
          (∏ j, evenColour k z (g j)) * X g := by
          refine sum_subset (Fintype.piFinset_subset _ _ fun _ => support_evenColour_subset k z)
            fun g _ hg => ?_
          obtain ⟨j, hj⟩ : ∃ j, g j ∉ (evenColour k z).support := by
            simpa [Fintype.mem_piFinset] using hg
          exact mul_eq_zero_of_left
            (prod_eq_zero (f := fun j => evenColour k z (g j)) (mem_univ j)
              (Finsupp.notMem_support_iff.1 hj)) _
      _ = _ := by
          rw [Fintype.piFinset_image, sum_image fun a _ b _ hab =>
            funext fun j => injective_evenWeight k (congrFun hab j), Fintype.piFinset_univ]
          simp only [w, evenColour_apply]
  rw [hval]
  rcases n with _ | _ | n
  · have : IsEmpty J := ⟨fun j => Fin.elim0 (hsurj j).choose⟩
    obtain ⟨v, -, hv⟩ := hF
    obtain rfl : v = [] := List.eq_nil_iff_forall_not_mem.2 fun a _ => by
      have := a.1.isLt
      omega
    have hiso : (closureDiagram ([] : BraidWord 0)).IsIso (LinkDiagram.circles 0) :=
      ⟨rfl, Equiv.refl _, fun x => x.elim0, fun x => x.1.elim0⟩
    rw [hD.evenKirbyBracket_eq (hv.of_isIso hiso) (SpatialFramedLink.isIsotopicUnoriented_refl _),
      LinkDiagram.evenKirbyBracket_circles_zero, map_one,
      sum_eq_single isEmptyElim (fun b _ hb => absurd (funext fun j => isEmptyElim j) hb)
        fun hb => (hb (by convert mem_univ _)).elim,
      prod_of_isEmpty, one_mul]
    have hone : β = 1 := by
      obtain ⟨u, rfl⟩ := ofWord_surjective β
      obtain rfl : u = [] := List.eq_nil_iff_forall_not_mem.2 fun a _ => by
        have := a.1.isLt
        omega
      exact ofWord_nil
    subst hone
    rw [(hX _).eq_prod_one, Fin.prod_univ_zero]
  · have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    have : Subsingleton J := hsurj.subsingleton
    let _ : Unique J := uniqueOfSubsingleton (f 0)
    obtain ⟨v, hv1, hv⟩ := hF
    obtain rfl : v = [] := List.eq_nil_iff_forall_not_mem.2 fun a _ => a.1.elim0
    have hiso : (closureDiagram ([] : BraidWord 1)).IsIso (LinkDiagram.circles 1) :=
      ⟨by decide, Equiv.refl _, fun x => x.elim0, fun x => x.1.elim0⟩
    have hcard : Fintype.card (LinkDiagram.circles 1).Component = 1 := by decide
    rw [hD.evenKirbyBracket_eq (hv.of_isIso hiso) (SpatialFramedLink.isIsotopicUnoriented_refl _),
      LinkDiagram.evenKirbyBracket_circles, hcard, pow_one, map_sum, ← Fin.sum_univ_eq_sum_range
        fun i => bracketEval z (unknotColourValue (2 * i) ^ 2)]
    have hk2 : k / 2 + 1 = (k + 2 - 1) / 2 := by
      obtain ⟨m, rfl⟩ := hk
      omega
    refine sum_equiv ((Equiv.funUnique J _).trans (finCongr hk2)) (by simp) fun b _ => ?_
    rw [ofWord_nil] at hv1
    subst hv1
    rw [map_pow, bracketEval_unknotColourValue_even, (hX _).eq_prod_one, Fintype.prod_unique,
      Fin.prod_univ_one, Subsingleton.elim (f 0) default, pow_two (colorWeight _ _)]
    refine congrArg₂ (· * ·) rfl ?_
    rw [show ((Equiv.funUnique J _).trans (finCongr hk2) b : ℕ) = b default from rfl, colorWeight,
      qInt_natCast, pow_mul, neg_one_sq, one_pow, one_mul]
    exact (trace_pivotalElement_weylModule_A1 _ (w (b default))).trans rfl
  · obtain ⟨u, hasc, ht, hu⟩ := exists_isAscending_ofWord (by omega) β
    subst hu
    rw [hD.evenKirbyBracket_eq (IsFramedClosure.representsFramed_closureDiagram hF (by omega))
      (SpatialFramedLink.isIsotopicUnoriented_refl _)]
    exact sum_colorWeight_mul_eq_bracketEval_evenKirbyBracket hk (by omega) (hw := ht) hasc hsurj
      hiff rfl (fun b => X fun j => w (b j)) fun b => hX _

end Canon.RankOneBridge

end
