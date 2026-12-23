import Canon.Jacobi.MixedSpace
import Canon.Jacobi.SkeletonSpace
import Canon.Lemmas.Checks.MixedSymmetrization
import Canon.Lemmas.Jacobi.MixedSites
import Canon.Lemmas.Jacobi.SymmetrizationAll

/-!
# The symmetrization map of the spaces of mixed Jacobi diagrams

Mixed Jacobi diagrams have legs on the components of a skeleton and free legs with labels, which
carry link relations. Attaching the legs with one label to a new circle, in the average over all
orders, is a linear bijection onto the mixed diagrams whose skeleton has one more component
(`Checks.MixedSymmetrization.symmetrizationAt_bijective`). Here it is written for the spaces
`MixedSpace`, with its values on diagrams, and for all labels together.

## Main results

* `Checks.MixedSymmetrization.exists_linearEquiv_mixedSpace`: the isomorphism of the spaces of
  mixed diagrams that turns a label into a component of the skeleton.
* `Checks.MixedSymmetrization.exists_linearEquiv_skeleton`: all labels at once.
-/

noncomputable section

namespace Checks.MixedSymmetrization

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

section circle

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] {s : S}
  {κ κ' : S → SiteKind}

/-- The symmetrization map onto a circle on the class of a diagram: the average over the orders of
the legs. -/
theorem symmetrizationAt_of (hs : κ s = SiteKind.circledAsterisk) (hs' : κ' s = SiteKind.circle)
    (hκ : ∀ t, t ≠ s → κ' t = κ t) (D : TangleDiagram S) :
    symmetrizationAt k s κ κ' (Or.inr ⟨Or.inr hs, hs'⟩) hκ (of k κ D) =
      ((D.numLegs s).factorial : k)⁻¹ •
        ((D.legs s).permutations.map fun l => of k κ' (D.setLegs s l)).sum :=
  lift_of _ _ _ _ _ _ D

/-- Iterating the isomorphism: placing the legs of any number of colours with link relations on
circles, in the average over all orders, is a linear bijection. -/
theorem exists_linearEquiv_reorderings (l : List S) (hl : l.Nodup) {κ κ' : S → SiteKind}
    (h : ∀ t ∈ l, κ t = SiteKind.circledAsterisk ∧ κ' t = SiteKind.circle)
    (hκ : ∀ t, t ∉ l → κ' t = κ t) :
    ∃ χ : TangleSpace k κ ≃ₗ[k] TangleSpace k κ', ∀ D : TangleDiagram S,
      χ (of k κ D) = (l.map fun t => ((D.numLegs t).factorial : k)⁻¹).prod •
        ((D.reorderings l).map (of k κ')).sum := by
  induction l generalizing κ' with
  | nil =>
    obtain rfl : κ' = κ := funext fun t => hκ t List.not_mem_nil
    exact ⟨LinearEquiv.refl k _, fun D => by simp [reorderings_nil]⟩
  | cons s l ih =>
    obtain ⟨hsl, hl⟩ := List.nodup_cons.mp hl
    obtain ⟨hs, hs'⟩ := h s List.mem_cons_self
    have hne : ∀ t ∈ l, t ≠ s := fun t ht e => hsl (e ▸ ht)
    obtain ⟨χ, hχ⟩ := ih hl (κ' := Function.update κ' s SiteKind.circledAsterisk)
      (fun t ht => ⟨(h t (List.mem_cons_of_mem s ht)).1, by
        rw [Function.update_of_ne (hne t ht)]
        exact (h t (List.mem_cons_of_mem s ht)).2⟩)
      (fun t ht => by
        by_cases hts : t = s
        · subst hts
          rw [Function.update_self, hs]
        · rw [Function.update_of_ne hts]
          exact hκ t fun hmem => (List.mem_cons.mp hmem).elim hts ht)
    have hu : ∀ t, t ≠ s → κ' t = Function.update κ' s SiteKind.circledAsterisk t := fun t ht =>
      (Function.update_of_ne ht _ _).symm
    refine ⟨χ.trans (LinearEquiv.ofBijective _
      (symmetrizationAt_bijective (k := k) (Function.update_self _ _ _) hs' hu)), fun D => ?_⟩
    rw [LinearEquiv.trans_apply, hχ, map_smul, map_list_sum, List.map_map, List.map_cons,
      List.prod_cons, mul_comm, mul_smul, reorderings_cons, list_sum_map_flatMap]
    refine congrArg _ ?_
    rw [List.smul_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun E hE => ?_)
    rw [Function.comp_apply, Function.comp_apply, ← numLegs_of_mem_reorderings hE s, List.map_map]
    exact symmetrizationAt_of (Function.update_self _ _ _) hs' hu E

end circle

section mixed

variable {k : Type*} [Field k] [CharZero k] {X Y : Type} [DecidableEq X] [DecidableEq Y]

/-- The sites of the mixed diagrams with the labels `Option Y`, the label `none` being read as one
more component of the skeleton. -/
def promote (X Y : Type) : X ⊕ Option Y ≃ Option X ⊕ Y where
  toFun := Sum.elim (fun x => Sum.inl (some x)) fun y => y.elim (Sum.inl none) Sum.inr
  invFun := Sum.elim (fun x => x.elim (Sum.inr none) Sum.inl) fun y => Sum.inr (some y)
  left_inv := by rintro (x | _ | y) <;> rfl
  right_inv := by rintro ((_ | x) | y) <;> rfl

omit [DecidableEq X] [DecidableEq Y] in
/-- The inverse of `promote` as a partial inverse. -/
theorem isPartialInv_promote (X Y : Type) :
    Function.IsPartialInv (promote X Y) fun t => some ((promote X Y).symm t) := fun _ _ =>
  (Option.some_inj).trans ((promote X Y).symm_apply_eq.trans eq_comm)

/-- **The isomorphism of the spaces of mixed diagrams.** For every skeleton and all sets of labels,
the average over the ways of attaching the legs with one label to a new circle is an isomorphism
from the space of mixed diagrams to the space in which this label has become a component of the
skeleton. -/
theorem exists_linearEquiv_mixedSpace (closed : X → Bool) :
    ∃ χ : MixedSpace k closed (Option Y) ≃ₗ[k]
        MixedSpace k (fun x : Option X => x.elim true closed) Y,
      ∀ D : TangleDiagram (X ⊕ Option Y), χ (of k _ D) =
        ((D.numLegs (Sum.inr none)).factorial : k)⁻¹ • ((D.legs (Sum.inr none)).permutations.map
          fun l => of k _ ((D.setLegs (Sum.inr none) l).embedSites
            (isPartialInv_promote X Y))).sum := by
  have hu : ∀ t : X ⊕ Option Y, t ≠ Sum.inr none →
      Function.update (mixedKinds closed (Option Y)) (Sum.inr none) SiteKind.circle t
        = mixedKinds closed (Option Y) t := fun t ht => Function.update_of_ne ht _ _
  have hκ : ∀ t : X ⊕ Option Y,
      mixedKinds (fun x : Option X => x.elim true closed) Y (promote X Y t)
        = Function.update (mixedKinds closed (Option Y)) (Sum.inr none) SiteKind.circle t := by
    rintro (x | _ | y)
    · exact (hu (Sum.inl x) Sum.inl_ne_inr).symm
    · exact (Function.update_self (Sum.inr none) SiteKind.circle
        (mixedKinds closed (Option Y))).symm
    · exact (hu (Sum.inr (some y)) fun h => Option.some_ne_none y (Sum.inr_injective h)).symm
  refine ⟨(LinearEquiv.ofBijective _ (symmetrizationAt_bijective (k := k) (s := Sum.inr none)
    (κ := mixedKinds closed (Option Y)) rfl (Function.update_self _ _ _) hu)).trans
      (LinearEquiv.ofBijective _ (embedSites_bijective k _ _ hκ (isPartialInv_promote X Y)
        (promote X Y).surjective)), fun D => ?_⟩
  rw [LinearEquiv.trans_apply]
  refine (congrArg _ (symmetrizationAt_of (k := k) (s := Sum.inr none) rfl
    (Function.update_self _ _ _) hu D)).trans ?_
  rw [map_smul, map_list_sum, List.map_map]
  refine congrArg _ (congrArg List.sum (List.map_congr_left fun l _ => ?_))
  exact embedSites_of k _ _ (isPartialInv_promote X Y) hκ (D.setLegs (Sum.inr none) l)

/-- **All labels at once.** The space of mixed diagrams with a skeleton and finitely many labels is
isomorphic to the space of diagrams on the skeleton together with one circle for every label, by
the average over the ways of attaching the legs with each label to its circle. -/
theorem exists_linearEquiv_skeleton (closed : X → Bool) (l : List Y) (hl : l.Nodup)
    (hall : ∀ y, y ∈ l) :
    ∃ χ : MixedSpace k closed Y ≃ₗ[k]
        TangleSpace k (skeletonKinds (Sum.elim closed fun _ : Y => true)),
      ∀ D : TangleDiagram (X ⊕ Y), χ (of k _ D) =
        (l.map fun y => ((D.numLegs (Sum.inr y)).factorial : k)⁻¹).prod •
          ((D.reorderings (l.map Sum.inr)).map (of k _)).sum := by
  obtain ⟨χ, hχ⟩ := exists_linearEquiv_reorderings (k := k) (l.map (Sum.inr : Y → X ⊕ Y))
    (hl.map Sum.inr_injective) (κ := mixedKinds closed Y)
    (κ' := skeletonKinds (Sum.elim closed fun _ : Y => true))
    (fun t ht => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp ht
      exact ⟨rfl, rfl⟩)
    (fun t ht => by
      rcases t with x | y
      · rfl
      · exact absurd (List.mem_map_of_mem (hall y)) ht)
  refine ⟨χ, fun D => (hχ D).trans ?_⟩
  rw [List.map_map]
  rfl

end mixed

end Checks.MixedSymmetrization

end
