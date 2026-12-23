/-
Rigidity of the chains about an extremum and about a saddle.
-/
import Canon.FoamCategories.Ball.Proofs.HeldLayered.ChainsRigid

/-!
# Chains about a critical point

About an extremum the arcs at the two times have the same ends and there is one loop in all, so
insides are rigid in the degree `1 - N`.  About a saddle two arcs trade their ends and there is no
loop, so they are rigid in the degree `N - 1`.

## Main results

* `FloerLinks.LocalMaps.isRigid_of_innerChains_loop`: **about an extremum.**
* `FloerLinks.LocalMaps.isRigid_of_innerChains_swap`: **about a saddle.**
-/

noncomputable section

open FoamCat Relation
open FloerLinks.TangleMaps

namespace FloerLinks.LocalMaps

variable {N k l l' m : ℕ} {o : ℝ × ℝ} {ρ : ℝ} {D D' : GlFoam.DrawnDiagram}
  {C : InnerChains (Canon.roundDisc o ρ) D k l} {C' : InnerChains (Canon.roundDisc o ρ) D' k l'}

/-- **Arcs with the same ends and one loop in all are rigid in degree `1 - N`.** -/
theorem isRigid_of_innerChains_loop (hρ : 0 < ρ) (hN : 0 < N)
    (hag : AgreeOutside D D' (Canon.roundDisc o ρ) m) (hm : D.numCrossings = m)
    (hm' : D'.numCrossings = m) (hrim : TouchesRimAtEnds D (Canon.roundDisc o ρ))
    (hrim' : TouchesRimAtEnds D' (Canon.roundDisc o ρ)) (hnest : C.IsNested o ρ)
    (hsrc : ∀ j, C'.source j = C.source j) (htgt : ∀ j, C'.target j = C.target j)
    (hl : l + l' = 1) : IsRigid N D D' (Canon.roundDisc o ρ) m ((1 - (N : ℤ)) * 1) :=
  isRigid_of_innerChains hρ hN hag hm hm' hrim hrim' hnest hsrc (τ := id) htgt (merge := id)
    Function.surjective_id
    (fun i j => ⟨fun h => by obtain rfl : i = j := h; exact .refl _,
      fun h => by induction h <;> simp_all⟩)
    (by rw [sub_self, zero_add]; exact_mod_cast hl.symm)

/-- The classes of arcs when two trade their ends are one fewer than the arcs. -/
theorem exists_merge_swap {i j : Fin k} (h : i ≠ j) :
    ∃ (K : ℕ) (merge : Fin k → Fin K), K + 1 = k ∧ Function.Surjective merge ∧
      ∀ a b, merge a = merge b ↔ EqvGen (fun a b => Equiv.swap i j a = b) a b := by
  classical
  let rep : Fin k → {a // a ≠ j} := fun a => if ha : a = j then ⟨i, h⟩ else ⟨a, ha⟩
  refine ⟨Fintype.card {a : Fin k // a ≠ j}, Fintype.equivFin _ ∘ rep, ?_,
    (Fintype.equivFin _).surjective.comp fun a => ⟨a.1, by simp [rep, a.2]⟩, fun a b => ⟨?_, ?_⟩⟩
  · rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    have := i.pos
    omega
  · intro hab
    have hR : ∀ a, EqvGen (fun a b => Equiv.swap i j a = b) a (rep a).1 := fun a => by
      by_cases ha : a = j
      · subst ha
        simpa [rep] using EqvGen.rel (r := fun x y => Equiv.swap i a x = y) a i
          (Equiv.swap_apply_right i a)
      · simpa [rep, ha] using EqvGen.refl (r := fun a b => Equiv.swap i j a = b) a
    refine .trans _ _ _ (hR a) ?_
    rw [(Fintype.equivFin _).injective hab]
    exact .symm _ _ (hR b)
  · intro hab
    refine congrArg (Fintype.equivFin _) ?_
    induction hab with
    | rel a b hab =>
      subst hab
      rcases eq_or_ne a j with rfl | ha
      · simp [rep, h]
      rcases eq_or_ne a i with rfl | hi
      · simp [rep, ha]
      · rw [Equiv.swap_apply_of_ne_of_ne hi ha]
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- **Arcs of which two trade their ends are rigid in degree `N - 1`.** -/
theorem isRigid_of_innerChains_swap (hρ : 0 < ρ) (hN : 0 < N)
    (hag : AgreeOutside D D' (Canon.roundDisc o ρ) m) (hm : D.numCrossings = m)
    (hm' : D'.numCrossings = m) (hrim : TouchesRimAtEnds D (Canon.roundDisc o ρ))
    (hrim' : TouchesRimAtEnds D' (Canon.roundDisc o ρ)) (hnest : C.IsNested o ρ) {i j : Fin k}
    (h : i ≠ j) (hsrc : ∀ a, C'.source a = C.source a)
    (htgt : ∀ a, C'.target a = C.target (Equiv.swap i j a)) (hl : l = 0) (hl' : l' = 0) :
    IsRigid N D D' (Canon.roundDisc o ρ) m ((1 - (N : ℤ)) * -1) := by
  obtain ⟨K, merge, hK, hsurj, hmerge⟩ := exists_merge_swap h
  exact isRigid_of_innerChains hρ hN hag hm hm' hrim hrim' hnest hsrc htgt hsurj hmerge
    (by subst hK hl hl'; push_cast; ring)

end FloerLinks.LocalMaps

end
