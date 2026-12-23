/-
Lists of summands with equal counts.
-/
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.FromSum
import Canon.Lemmas.Manifold3.IrreducibleSubset

/-!
# Matching lists of summands

Two lists of irreducible manifolds and products of circle and sphere, none of them the sphere,
with as many products and with as many summands homeomorphic to each oriented manifold, agree up
to a permutation and oriented homeomorphisms.

* `KneserMilnor.exists_equiv_of_counts`
-/

open Set Metric Topology TopManifold

noncomputable section

namespace KneserMilnor

universe u

/-- The three-sphere. -/
private abbrev S3 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

private theorem card_get_eq_countP {α : Type*} (L : List α) (p : α → Prop) [DecidablePred p] :
    Fintype.card {i : Fin L.length // p (L.get i)} = L.countP fun a => p a := by
  have h1 : ((Finset.univ : Finset (Fin L.length)).val.map L.get) = (L : Multiset α) := by
    rw [Fin.univ_val_map, List.ofFn_get]
  rw [Fintype.card_subtype, Finset.card_def, Finset.filter_val, ← Multiset.countP_eq_card_filter,
    ← Multiset.coe_countP, ← h1, Multiset.countP_map, ← Multiset.countP_eq_card_filter]

private theorem isIrreducible_congr {P Q : OrientedManifold.{u} 3} (h : P.Homeomorphic Q)
    (hP : Manifold3.IsIrreducible P.carrier) : Manifold3.IsIrreducible Q.carrier :=
  let ⟨e, _⟩ := h
  Manifold3.forall_bicollar_exists_ball_of_homeomorph e hP

open scoped Classical in
/-- Lists with equal counts agree up to a permutation and oriented homeomorphisms. -/
theorem exists_equiv_of_counts (L L' : List (OrientedManifold.{u} 3))
    (hP : ∀ P ∈ L ++ L', ¬ Nonempty (P.carrier ≃ₜ S3) ∧ (Manifold3.IsIrreducible P.carrier ∨
      Nonempty (P.carrier ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))
    (h0 : L.countP (fun P => ¬ Manifold3.IsIrreducible P.carrier) =
      L'.countP fun P => ¬ Manifold3.IsIrreducible P.carrier)
    (h1 : ∀ Y : OrientedManifold.{u} 3, ¬ Nonempty (Y.carrier ≃ₜ S3) →
      L.countP (fun P => Manifold3.IsIrreducible P.carrier ∧ P.Homeomorphic Y) =
        L'.countP fun P => Manifold3.IsIrreducible P.carrier ∧ P.Homeomorphic Y) :
    ∃ σ : Fin L.length ≃ Fin L'.length, ∀ i, (L.get i).Homeomorphic (L'.get (σ i)) := by
  let s : Setoid (OrientedManifold.{u} 3) :=
    ⟨fun P Q => P.Homeomorphic Q, ⟨homeomorphic_refl, fun h => Homeomorphic.symm h,
      fun h h' => Homeomorphic.trans h h'⟩⟩
  -- in the two lists each class has equally many members
  have hc : ∀ Y ∈ L ++ L', L.countP (fun P => P.Homeomorphic Y) =
      L'.countP fun P => P.Homeomorphic Y := by
    intro Y hY
    by_cases hirr : Manifold3.IsIrreducible Y.carrier
    · have h := h1 Y (hP Y hY).1
      have key : ∀ l : List (OrientedManifold.{u} 3), l.countP (fun P => P.Homeomorphic Y) =
          l.countP fun P => Manifold3.IsIrreducible P.carrier ∧ P.Homeomorphic Y := fun l =>
        List.countP_congr fun P _ => by
          simpa using fun h' => isIrreducible_congr (Homeomorphic.symm h') hirr
      rw [key, key, h]
    · obtain ⟨Φ⟩ := (hP Y hY).2.resolve_left hirr
      have key : ∀ l : List (OrientedManifold.{u} 3), (∀ P ∈ l, P ∈ L ++ L') →
          l.countP (fun P => P.Homeomorphic Y) =
            l.countP fun P => ¬ Manifold3.IsIrreducible P.carrier := fun l hl =>
        List.countP_congr fun P hPl => by
          simp only [decide_eq_true_eq]
          refine ⟨fun h' hi => hirr (isIrreducible_congr h' hi), fun hi => ?_⟩
          obtain ⟨Ψ⟩ := (hP P (hl P hPl)).2.resolve_left hi
          exact homeomorphic_of_circle_prod_sphere Ψ Φ
      rw [key L fun P hP => List.mem_append_left _ hP,
        key L' fun P hP => List.mem_append_right _ hP, h0]
  let f : Fin L.length → Quotient s := fun i => ⟦L.get i⟧
  let g : Fin L'.length → Quotient s := fun i => ⟦L'.get i⟧
  have hfib : ∀ c : Quotient s, Nonempty ({i // f i = c} ≃ {i // g i = c}) := by
    intro c
    induction c using Quotient.inductionOn with | _ Y =>
    refine Fintype.card_eq.1 ?_
    simp only [f, g]
    rw [card_get_eq_countP L fun P => (⟦P⟧ : Quotient s) = ⟦Y⟧,
      card_get_eq_countP L' fun P => (⟦P⟧ : Quotient s) = ⟦Y⟧]
    have hiff : ∀ l : List (OrientedManifold.{u} 3),
        l.countP (fun P => (⟦P⟧ : Quotient s) = ⟦Y⟧) = l.countP fun P => P.Homeomorphic Y :=
      fun l => List.countP_congr fun P _ => by
        simp only [decide_eq_true_eq]; exact Quotient.eq
    rw [hiff, hiff]
    by_cases h : ∃ P ∈ L ++ L', P.Homeomorphic Y
    · obtain ⟨P, hPm, hPY⟩ := h
      have key : ∀ l : List (OrientedManifold.{u} 3),
          l.countP (fun Q => Q.Homeomorphic Y) = l.countP fun Q => Q.Homeomorphic P := fun l =>
        List.countP_congr fun Q _ => by
          simp only [decide_eq_true_eq]
          exact ⟨fun h' => Homeomorphic.trans h' (Homeomorphic.symm hPY),
            fun h' => Homeomorphic.trans h' hPY⟩
      rw [key, key, hc P hPm]
    · rw [List.countP_eq_zero.2 fun P hP => by
          simpa using fun h' => h ⟨P, List.mem_append_left _ hP, h'⟩,
        List.countP_eq_zero.2 fun P hP => by
          simpa using fun h' => h ⟨P, List.mem_append_right _ hP, h'⟩]
  refine ⟨Equiv.ofFiberEquiv fun c => (hfib c).some, fun i => ?_⟩
  exact Homeomorphic.symm (Quotient.exact (Equiv.ofFiberEquiv_map (fun c => (hfib c).some) i))

end KneserMilnor
