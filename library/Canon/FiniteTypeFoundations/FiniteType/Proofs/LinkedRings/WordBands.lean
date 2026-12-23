/-
Crossings of parallel strands as slabs and as morphisms of bands.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.Crossings
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.DeepBands
import Canon.Lemmas.Tangle.Ribbon.TwistBlock

/-!
# Slabs of crossings on parallel strands

On strands of one sign the morphism of the slabs of a word of crossings is that of the word on
bands which are single strands.

## Main definitions

* `FiniteTypeFoundations.strandsIso`: the product of the strands as bands.

## Main results

* `FiniteTypeFoundations.crossTo_replicate`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath Gen genHom)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

/-- The product of `N` parallel strands as bands is the object of their signs. -/
def strandsIso (b : Bool) : ∀ N,
    prodList (List.replicate N (pt b)) ≅ ofList (List.replicate N b)
  | 0 => Iso.refl _
  | N + 1 => show pt b ⊗ prodList (List.replicate N (pt b)) ≅ pt b ⊗ ofList (List.replicate N b)
      from whiskerLeftIso (pt b) (strandsIso b N)

theorem swapAt_replicate {α : Type*} (a : α) : ∀ i N : ℕ,
    swapAt i (List.replicate N a) = List.replicate N a
  | 0, _ + 2 => rfl
  | 0, 0 => rfl
  | 0, 1 => rfl
  | _ + 1, 0 => rfl
  | i + 1, N + 1 => congrArg (a :: ·) (swapAt_replicate a i N)

theorem isPath_crossingSlabs_replicate (b : Bool) (w : List (ℕ × Bool)) {N : ℕ}
    (hw : ∀ c ∈ w, c.1 + 1 < N) :
    IsPath (List.replicate N b) (crossingSlabs w (List.replicate N b)) (List.replicate N b) := by
  induction w with
  | nil => exact rfl
  | cons c w ih =>
    have h := isPath_crossingSlab c.2 (M := List.replicate N b) (by simpa using hw c (by simp))
    rw [swapAt_replicate] at h
    show IsPath _ ([crossingSlab c.1 c.2 (List.replicate N b)] ++
      crossingSlabs w (swapAt c.1 (List.replicate N b))) _
    rw [swapAt_replicate]
    exact h.append (ih fun d hd => hw d (by simp [hd]))

private theorem crossTo_replicate_single (b p : Bool) : ∀ (i N : ℕ), i + 1 < N →
    ∀ h : IsPath (List.replicate N b) [crossingSlab i p (List.replicate N b)]
      (List.replicate N b),
    crossTo [(i, p)] (List.replicate N (pt b)) = ⟨List.replicate N (pt b),
      (strandsIso b N).hom ≫ ofWord _ h ≫ (strandsIso b N).inv⟩
  | 0, N + 2, _, h => by
    refine Sigma.ext rfl (heq_of_eq ?_)
    have hg : ofWord [crossingSlab 0 p (List.replicate (N + 2) b)] h =
        (show pt b ⊗ (pt b ⊗ ofList (List.replicate N b)) ⟶
            pt b ⊗ (pt b ⊗ ofList (List.replicate N b)) from
          (α_ (pt b) (pt b) (ofList (List.replicate N b))).inv ≫
            crossPair p (pt b) (pt b) ▷ ofList (List.replicate N b) ≫ (α_ _ _ _).hom) := by
      have hc : (proj.map (genHom (S := sig) (.box (p, b, b))) : pt b ⊗ pt b ⟶ pt b ⊗ pt b) =
          crossPair p (pt b) (pt b) := by
        cases p <;> simp only [crossPair, braiding_pt_pt, if_true, Bool.false_eq_true, if_false]
          <;> rfl
      refine Eq.trans ?_ (associator_conj_pt b (pt b) (ofList (List.replicate N b)) _).symm
      rw [← hc]
      have hS : crossingSlab 0 p (List.replicate (N + 2) b) =
          ⟨[], .box (p, b, b), List.replicate N b⟩ := by
        simp [crossingSlab, List.replicate_succ]
      exact (ofWord_congr (W' := [⟨[], .box (p, b, b), List.replicate N b⟩]) (by rw [hS]) h
        (hS ▸ h)).trans ((ofWord_singleton [] (.box (p, b, b)) (List.replicate N b)
          (hS ▸ h)).trans ((id_whiskerLeft _).trans (leftUnitor_conj _)))
    rw [hg]
    show crossList p 0 (pt b :: pt b :: List.replicate N (pt b)) ≫ 𝟙 _ =
      (pt b ◁ pt b ◁ (strandsIso b N).hom) ≫
        ((α_ (pt b) (pt b) (ofList (List.replicate N b))).inv ≫
            crossPair p (pt b) (pt b) ▷ ofList (List.replicate N b) ≫ (α_ _ _ _).hom) ≫
          pt b ◁ pt b ◁ (strandsIso b N).inv
    show ((α_ _ _ _).inv ≫ crossPair p (pt b) (pt b) ▷ prodList (List.replicate N (pt b)) ≫
      (α_ _ _ _).hom) ≫ 𝟙 (pt b ⊗ (pt b ⊗ prodList (List.replicate N (pt b)))) = _
    rw [Category.comp_id]
    symm
    calc _ = (α_ _ _ _).inv ≫ ((pt b ⊗ pt b) ◁ (strandsIso b N).hom ≫
          crossPair p (pt b) (pt b) ▷ ofList (List.replicate N b)) ≫
            (pt b ⊗ pt b) ◁ (strandsIso b N).inv ≫
            (α_ _ _ _).hom := by simp
      _ = _ := by rw [whisker_exchange]; simp
  | i + 1, N + 1, hi, h => by
    have h' := isPath_crossingSlab p (i := i) (M := List.replicate N b)
      (by simpa using (show i + 1 < N by omega))
    rw [swapAt_replicate] at h'
    have hs : crossingSlab (i + 1) p (List.replicate (N + 1) b) =
        (crossingSlab i p (List.replicate N b)).addLeft [b] := by
      simp [crossingSlab, Slab.addLeft, List.replicate_succ]
    have e := crossTo_shift (pt b) [(i, p)] (List.replicate N (pt b))
    rw [crossTo_replicate_single b p i N (by omega) h'] at e
    refine e.trans (Sigma.ext rfl (heq_of_eq ?_))
    have ho : ofWord _ h = (show pt b ⊗ ofList (List.replicate N b) ⟶
        pt b ⊗ ofList (List.replicate N b) from pt b ◁ ofWord _ h') :=
      (ofWord_congr (W' := [crossingSlab i p (List.replicate N b)].map (Slab.addLeft [b]))
        (by rw [hs]; rfl) h (by rw [List.map_singleton, ← hs]; exact h)).trans
          (ofWord_map_addLeft [b] h' _)
    rw [ho]
    show pt b ◁ _ = (pt b ◁ (strandsIso b N).hom) ≫ (pt b ◁ ofWord _ h') ≫
      pt b ◁ (strandsIso b N).inv
    simp
  | 0, 0, hi, _ => absurd hi (by omega)
  | 0, 1, hi, _ => absurd hi (by omega)
  | _ + 1, 0, hi, _ => absurd hi (by omega)

/-- **A word on parallel strands is the morphism of its slabs.** -/
theorem crossTo_replicate (b : Bool) : ∀ (w : List (ℕ × Bool)) {N : ℕ}
    (hw : ∀ c ∈ w, c.1 + 1 < N),
    crossTo w (List.replicate N (pt b)) = ⟨List.replicate N (pt b), (strandsIso b N).hom ≫
      ofWord _ (isPath_crossingSlabs_replicate b w hw) ≫ (strandsIso b N).inv⟩
  | [], N, _ => Sigma.ext rfl (heq_of_eq (by
      show 𝟙 _ = (strandsIso b N).hom ≫ 𝟙 (ofList (List.replicate N b)) ≫ (strandsIso b N).inv
      simp))
  | c :: w, N, hw => by
    have hc : IsPath (List.replicate N b) [crossingSlab c.1 c.2 (List.replicate N b)]
        (List.replicate N b) := by
      have := isPath_crossingSlab c.2 (M := List.replicate N b) (by simpa using hw c (by simp))
      rwa [swapAt_replicate] at this
    have hw' : ∀ d ∈ w, d.1 + 1 < N := fun d hd => hw d (by simp [hd])
    have key : ∀ (M : List RibbonCat) (u : prodList (List.replicate N (pt b)) ⟶ prodList M),
        crossTo [c] (List.replicate N (pt b)) = ⟨M, u⟩ →
          crossTo (c :: w) (List.replicate N (pt b)) = afterTo u (crossTo w M) := by
      intro M u e
      obtain ⟨rfl, e⟩ := Sigma.mk.inj e
      refine (crossTo_append [c] w _).trans ?_
      rw [eq_of_heq e]
    rw [key _ _ (crossTo_replicate_single b c.2 c.1 N (hw c (by simp)) hc),
      crossTo_replicate b w hw']
    refine Sigma.ext rfl (heq_of_eq ?_)
    have e : ∀ (W : List (Slab sig)) (h : IsPath (List.replicate N b) W (List.replicate N b))
        (_ : W = crossingSlabs w (List.replicate N b))
        (h₀ : IsPath (List.replicate N b) ([crossingSlab c.1 c.2 (List.replicate N b)] ++ W)
          (List.replicate N b)), ofWord _ h₀ = ofWord _ hc ≫ ofWord W h := fun _ _ _ _ => rfl
    simp only [afterTo, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (ofWord _ hc),
      ← e _ (isPath_crossingSlabs_replicate b w hw') rfl
        (hc.append (isPath_crossingSlabs_replicate b w hw'))]
    exact congrArg (fun u => _ ≫ u ≫ _)
      (ofWord_congr (by rw [crossingSlabs, swapAt_replicate]; rfl) _ _)

end FiniteTypeFoundations

end
