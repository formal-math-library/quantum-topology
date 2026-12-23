/-
Cobordisms modulo the local relations are universal.
-/
import Canon.BarNatan.DottedKob

/-!
# The universal property of cobordisms modulo the local relations

A functor from the category of cobordisms to a preadditive category factors through the category of
cobordisms modulo the local relations exactly when it respects the three relations, and then in one
way only.

## Main results

* `BarNatan.Cob3.existsUnique_toCob3l_comp_eq_iff`: the universal property.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ}

/-- **The functor from `Cob³` to `Cob³/l` is universal** among the functors to preadditive
categories that respect the local relations: a functor on the cobordisms is this one followed by an
additive functor, and by one only, exactly when it sends a cobordism with a closed sphere to zero,
counts a closed torus as the number `2`, and takes the same value on the two sides of the
four-tube relation. -/
theorem Cob3.existsUnique_toCob3l_comp_eq_iff {D : Type 1} [Category.{0} D] [Preadditive D]
    (G : Cob3 k ⥤ D) :
    (∃! H : Cob3l k ⥤ D, H.Additive ∧ Cob3.toCob3l k ⋙ H = G) ↔
      (∀ (O O' : Smoothing k) (C : Cobordism O O'), 0 ∈ C.closed → G.map (Cob3.homMk C) = 0) ∧
      (∀ (O O' : Smoothing k) (C : Cobordism O O'),
        G.map (Cob3.homMk (C.addClosed 1)) = 2 • G.map (Cob3.homMk C)) ∧
      ∀ (O O' : Smoothing k) (E : Cobordism (O.addLoops 4) O'),
        G.map (Cob3.homMk ((Cobordism.tube O 0 1).comp E)) +
            G.map (Cob3.homMk ((Cobordism.tube O 2 3).comp E)) =
          G.map (Cob3.homMk ((Cobordism.tube O 0 2).comp E)) +
            G.map (Cob3.homMk ((Cobordism.tube O 1 3).comp E)) := by
  have hsum (O O' : Smoothing k) (E : Cobordism (O.addLoops 4) O') :
      (fourTuTerms.map fun t =>
        t.1 • Cob3.freeMk ((Cobordism.tube O t.2.1 t.2.2).comp E)).sum =
        Cob3.freeMk ((Cobordism.tube O 0 1).comp E) + Cob3.freeMk ((Cobordism.tube O 2 3).comp E) -
          (Cob3.freeMk ((Cobordism.tube O 0 2).comp E) +
            Cob3.freeMk ((Cobordism.tube O 1 3).comp E)) := by
    simp only [fourTuTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    abel
  constructor
  · rintro ⟨H, ⟨hH, rfl⟩, -⟩
    have key {O O' : Smoothing k} {x : Cob3.freeOf O ⟶ Cob3.freeOf O'} (hx : x ∈ localGen O O') :
        H.map ((Cob3l.quotient k).map x) = 0 := by
      have : (Cob3l.quotient k).map x = (Cob3l.quotient k).map 0 :=
        (CategoryTheory.Quotient.functor_map_eq_iff (localRel k) x 0).2
          (AddSubgroup.subset_closure ⟨O, O', 𝟙 _, x, 𝟙 _, hx, by simp⟩)
      rw [this, Functor.map_zero, Functor.map_zero]
    refine ⟨fun O O' C hC => key (Or.inl ⟨C, hC, rfl⟩), fun O O' C => ?_, fun O O' E => ?_⟩
    · have := key (Or.inr (Or.inl ⟨C, rfl⟩))
      rw [Functor.map_sub, Functor.map_sub, Functor.map_add, Functor.map_add, sub_eq_zero] at this
      exact this.trans (two_nsmul _).symm
    · have := key (Or.inr (Or.inr ⟨E, rfl⟩))
      rw [hsum, Functor.map_sub, Functor.map_sub, Functor.map_add, Functor.map_add,
        Functor.map_add, Functor.map_add, sub_eq_zero] at this
      exact this
  · rintro ⟨hS, hT, hF⟩
    have hG {O O' : Smoothing k} (C : Cobordism O O') :
        (Free.lift ℤ G).map (Cob3.freeMk C) = G.map (Cob3.homMk C) :=
      (Free.lift_map_single ℤ G _ 1).trans (one_smul ℤ _)
    have hgen {O O' : Smoothing k} {x : Cob3.freeOf O ⟶ Cob3.freeOf O'} (hx : x ∈ localGen O O') :
        (Free.lift ℤ G).map x = 0 := by
      rcases hx with ⟨C, hC, rfl⟩ | ⟨C, rfl⟩ | ⟨E, rfl⟩
      · exact (hG C).trans (hS _ _ C hC)
      · rw [Functor.map_sub, Functor.map_add, sub_eq_zero, hG, hG]
        exact (hT _ _ C).trans (two_nsmul _)
      · rw [hsum, Functor.map_sub, Functor.map_add, Functor.map_add, sub_eq_zero, hG, hG, hG, hG]
        exact hF _ _ E
    have hl (X Y : Free ℤ (Cob3 k)) (f g : X ⟶ Y) (h : localRel k f g) :
        (Free.lift ℤ G).map f = (Free.lift ℤ G).map g := by
      rw [← sub_eq_zero, ← Functor.map_sub]
      refine AddSubgroup.closure_induction (p := fun y _ => (Free.lift ℤ G).map y = 0) ?_ ?_ ?_ ?_ h
      · rintro y ⟨P, P', a, x, b, hx, rfl⟩
        rw [Functor.map_comp, Functor.map_comp, hgen hx, Limits.zero_comp, Limits.comp_zero]
      · exact Functor.map_zero _ _ _
      · intro y z _ _ hy hz
        rw [Functor.map_add, hy, hz, add_zero]
      · intro y _ hy
        rw [Functor.map_neg, hy, neg_zero]
    have hlift (F : Free ℤ (Cob3 k) ⥤ D) [F.Additive] :
        F = Free.lift ℤ (Free.embedding ℤ (Cob3 k) ⋙ F) := by
      have key (X Y : Cob3 k) (f : (X ⟶ Y) →₀ ℤ) :
          F.map (X := (Free.embedding ℤ (Cob3 k)).obj X)
              (Y := (Free.embedding ℤ (Cob3 k)).obj Y) f =
            (Free.lift ℤ (Free.embedding ℤ (Cob3 k) ⋙ F)).map
              (X := (Free.embedding ℤ (Cob3 k)).obj X)
              (Y := (Free.embedding ℤ (Cob3 k)).obj Y) f := by
        induction f using Finsupp.induction_linear with
        | zero => exact (F.map_zero _ _).trans (Functor.map_zero (Free.lift ℤ _) _ _).symm
        | add f g hf hg =>
          exact (F.map_add (f := f) (g := g)).trans ((congrArg₂ (· + ·) hf hg).trans
            (Functor.map_add (Free.lift ℤ _) (f := f) (g := g)).symm)
        | single c n =>
          refine Eq.trans ?_ (Free.lift_map_single ℤ (Free.embedding ℤ (Cob3 k) ⋙ F) c n).symm
          rw [← Finsupp.smul_single_one c n]
          exact F.map_zsmul (f := (Free.embedding ℤ (Cob3 k)).map c) (r := n)
      exact CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq (key X Y f)
    let H : Cob3l k ⥤ D := CategoryTheory.Quotient.lift (localRel k) (Free.lift ℤ G) hl
    have hH : Cob3l.quotient k ⋙ H = Free.lift ℤ G := CategoryTheory.Quotient.lift_spec _ _ _
    refine ⟨H, ⟨?_, ?_⟩, ?_⟩
    · have : (Cob3l.quotient k ⋙ H).Additive := hH ▸ inferInstance
      have : (Cob3l.quotient k).Full :=
        inferInstanceAs (CategoryTheory.Quotient.functor (localRel k)).Full
      have : (Cob3l.quotient k).EssSurj :=
        inferInstanceAs (CategoryTheory.Quotient.functor (localRel k)).EssSurj
      exact Functor.additive_of_full_essSurj_comp (Cob3l.quotient k) H
    · change Free.embedding ℤ (Cob3 k) ⋙ (Cob3l.quotient k ⋙ H) = G
      rw [hH]
      exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f =>
        heq_of_eq ((Free.lift_map_single ℤ G f 1).trans (one_smul ℤ _))
    · rintro H' ⟨hH', rfl⟩
      exact CategoryTheory.Quotient.lift_unique (localRel k) _ hl H' (hlift (Cob3l.quotient k ⋙ H'))

end BarNatan
