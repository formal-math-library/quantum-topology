/-
The morphisms of the category of diagrams are the classes of planar isotopy.
-/
import Canon.Lemmas.Autonomous.WordDiagrams

/-!
# The hom-sets of the category of diagrams

`Autonomous.IsDiagramsModuloIsotopy` describes the category of diagrams modulo planar isotopy by a
relation between morphisms and diagrams.  Here the same category is given by its hom-sets: the
morphisms from `X` to `Y` are the quotient of the set of diagrams with inputs `X` and outputs `Y`
by planar isotopy, and composition and tensor product are induced by drawing diagrams one after
the other and one above the other.
-/

namespace Autonomous

universe u

open CategoryTheory MonoidalCategory

variable {S : Signature.{u}}

section General

variable [Category.{u} (List (S.Obj × ℤ))] [MonoidalCategory (List (S.Obj × ℤ))]
  [RigidCategory (List (S.Obj × ℤ))] {i : Interpretation S (List (S.Obj × ℤ))}

/-- In a category of diagrams, diagrams with matching ends can be drawn one after the other, once
they are moved by planar isotopies. -/
theorem IsDiagramsModuloIsotopy.exists_isComp (h : IsDiagramsModuloIsotopy i) {D E : Diagram S}
    (hDE : D.cod = E.dom) :
    ∃ D' E' F : Diagram S, D.PlanarIsotopic D' ∧ E.PlanarIsotopic E' ∧ F.IsComp D' E' := by
  obtain ⟨-, -, -, -, -, rep, -, h2, -, h4, -, -, h7, -⟩ := h
  obtain ⟨f, hf⟩ := h2 D
  have key : ∀ Y, E.dom = Y → ∃ g : Y ⟶ E.cod, rep g E := by
    rintro _ rfl
    exact h2 E
  obtain ⟨g, hg⟩ := key _ hDE.symm
  obtain ⟨D', E', F, hD, hE, hF⟩ := h7 f g
  exact ⟨D', E', F, (h4 f D D' hf).1 hD, (h4 g E E' hg).1 hE, hF⟩

/-- In a category of diagrams, any two diagrams can be drawn one above the other, once they are
moved by planar isotopies. -/
theorem IsDiagramsModuloIsotopy.exists_isTensor (h : IsDiagramsModuloIsotopy i) (D E : Diagram S) :
    ∃ D' E' F : Diagram S, D.PlanarIsotopic D' ∧ E.PlanarIsotopic E' ∧ F.IsTensor D' E' := by
  obtain ⟨-, -, -, -, -, rep, -, h2, -, h4, -, -, -, -, h9, -⟩ := h
  obtain ⟨f, hf⟩ := h2 D
  obtain ⟨g, hg⟩ := h2 E
  obtain ⟨D', E', F, hD, hE, hF⟩ := h9 f g
  exact ⟨D', E', F, (h4 f D D' hf).1 hD, (h4 g E E' hg).1 hE, hF⟩

/-- In a category of diagrams, a diagram of straight wires has the same inputs and outputs. -/
theorem IsDiagramsModuloIsotopy.cod_eq_dom (h : IsDiagramsModuloIsotopy i) {D : Diagram S}
    (hb : D.boxes = []) (hp : ∀ p, ¬ D.IsTurn p) : D.cod = D.dom := by
  obtain ⟨-, -, -, -, -, rep, h1, -, -, -, -, -, -, -, -, h10, -⟩ := h
  exact (h1 _ D (h10 D.dom D hb hp rfl)).2

end General

/-- Diagrams with matching ends can be drawn one after the other, once they are moved by planar
isotopies. -/
theorem Diagram.exists_isComp {D E : Diagram S} (hDE : D.cod = E.dom) :
    ∃ D' E' F : Diagram S, D.PlanarIsotopic D' ∧ E.PlanarIsotopic E' ∧ F.IsComp D' E' :=
  @IsDiagramsModuloIsotopy.exists_isComp S (inferInstanceAs (Category (WordCat.Obj S.wordSig)))
    (inferInstanceAs (MonoidalCategory (WordCat.Obj S.wordSig)))
    (inferInstanceAs (RigidCategory (WordCat.Obj S.wordSig))) (wordInterp S)
    (isDiagramsModuloIsotopy_wordInterp S) _ _ hDE

/-- Any two diagrams can be drawn one above the other, once they are moved by planar isotopies. -/
theorem Diagram.exists_isTensor (D E : Diagram S) :
    ∃ D' E' F : Diagram S, D.PlanarIsotopic D' ∧ E.PlanarIsotopic E' ∧ F.IsTensor D' E' :=
  @IsDiagramsModuloIsotopy.exists_isTensor S (inferInstanceAs (Category (WordCat.Obj S.wordSig)))
    (inferInstanceAs (MonoidalCategory (WordCat.Obj S.wordSig)))
    (inferInstanceAs (RigidCategory (WordCat.Obj S.wordSig))) (wordInterp S)
    (isDiagramsModuloIsotopy_wordInterp S) D E

/-- A diagram of straight wires has the same inputs and outputs. -/
theorem Diagram.cod_eq_dom {D : Diagram S} (hb : D.boxes = []) (hp : ∀ p, ¬ D.IsTurn p) :
    D.cod = D.dom :=
  @IsDiagramsModuloIsotopy.cod_eq_dom S (inferInstanceAs (Category (WordCat.Obj S.wordSig)))
    (inferInstanceAs (MonoidalCategory (WordCat.Obj S.wordSig)))
    (inferInstanceAs (RigidCategory (WordCat.Obj S.wordSig))) (wordInterp S)
    (isDiagramsModuloIsotopy_wordInterp S) D hb hp

/-- A rigid monoidal structure on the sequences of wire labels is the category of diagrams modulo
planar isotopy exactly when its objects are as drawn and its hom-sets are the quotients of the sets
of diagrams by planar isotopy, in such a way that diagrams drawn one after the other are composed,
diagrams drawn one above the other are multiplied, diagrams of straight wires are the identities and
the structure maps of the tensor product, single bent wires are the evaluations and coevaluations,
and single boxes are the values of the morphism variables. -/
theorem isDiagramsModuloIsotopy_iff_exists_equiv [Category.{u} (List (S.Obj × ℤ))]
    [MonoidalCategory (List (S.Obj × ℤ))] [RigidCategory (List (S.Obj × ℤ))]
    (i : Interpretation S (List (S.Obj × ℤ))) :
    IsDiagramsModuloIsotopy i ↔
      (∀ X Y : List (S.Obj × ℤ), X ⊗ Y = X ++ Y) ∧ 𝟙_ (List (S.Obj × ℤ)) = [] ∧
      (∀ X : List (S.Obj × ℤ), Xᘁ = X.reverse.map fun w => (w.1, w.2 + 1)) ∧
      (∀ X : List (S.Obj × ℤ), (ᘁX : List (S.Obj × ℤ)) = X.reverse.map fun w => (w.1, w.2 - 1)) ∧
      (∀ a : S.Obj, i.obj a = [(a, 0)]) ∧
      ∃ e : ∀ X Y : List (S.Obj × ℤ), Quot (fun D E : {D : Diagram S // D.dom = X ∧ D.cod = Y} =>
          D.1.PlanarIsotopic E.1) ≃ (X ⟶ Y),
        (∀ X Y Z D E F, F.1.IsComp D.1 E.1 →
          e X Z (Quot.mk _ F) = e X Y (Quot.mk _ D) ≫ e Y Z (Quot.mk _ E)) ∧
        (∀ X Y X' Y' D E F, F.1.IsTensor D.1 E.1 →
          e (X ⊗ X') (Y ⊗ Y') (Quot.mk _ F) = e X Y (Quot.mk _ D) ⊗ₘ e X' Y' (Quot.mk _ E)) ∧
        (∀ X D, D.1.boxes = [] → (∀ p, ¬ D.1.IsTurn p) → e X X (Quot.mk _ D) = 𝟙 X) ∧
        (∀ X Y Z D, D.1.boxes = [] → (∀ p, ¬ D.1.IsTurn p) →
          e _ _ (Quot.mk _ D) = (α_ X Y Z).hom) ∧
        (∀ X D, D.1.boxes = [] → (∀ p, ¬ D.1.IsTurn p) → e _ _ (Quot.mk _ D) = (λ_ X).hom) ∧
        (∀ X D, D.1.boxes = [] → (∀ p, ¬ D.1.IsTurn p) → e _ _ (Quot.mk _ D) = (ρ_ X).hom) ∧
        (∀ w : S.Obj × ℤ,
          (∀ D, D.1.boxes = [] → (∀ p q, D.1.IsTurn p → D.1.IsTurn q → p = q) →
            e _ _ (Quot.mk _ D) = ε_ [w] ([w] : List (S.Obj × ℤ))ᘁ) ∧
          (∀ D, D.1.boxes = [] → (∀ p q, D.1.IsTurn p → D.1.IsTurn q → p = q) →
            e _ _ (Quot.mk _ D) = η_ [w] ([w] : List (S.Obj × ℤ))ᘁ) ∧
          (∀ D, D.1.boxes = [] → (∀ p q, D.1.IsTurn p → D.1.IsTurn q → p = q) →
            e _ _ (Quot.mk _ D) = ε_ (ᘁ[w] : List (S.Obj × ℤ)) [w]) ∧
          ∀ D, D.1.boxes = [] → (∀ p q, D.1.IsTurn p → D.1.IsTurn q → p = q) →
            e _ _ (Quot.mk _ D) = η_ (ᘁ[w] : List (S.Obj × ℤ)) [w]) ∧
        ∀ (f : S.Mor) D, D.1.boxes.map Prod.snd = [f] → (∀ p, ¬ D.1.IsTurn p) →
          e _ _ (Quot.mk _ D) = i.hom f := by
  constructor
  · rintro ⟨ht, hu, hr, hl, ho, rep, h1, h2, h3, h4, h5, h6, -, h8, -, h10, h11, h12, h13, h14, h15⟩
    have key : ∀ X Y (D : {D : Diagram S // D.dom = X ∧ D.cod = Y}), ∃ f : X ⟶ Y, rep f D.1 := by
      rintro _ _ ⟨D, rfl, rfl⟩
      exact h2 D
    choose c hc using key
    have hcc : ∀ X Y D E, c X Y D = c X Y E ↔ D.1.PlanarIsotopic E.1 := fun X Y D E =>
      ⟨fun h => (h4 _ _ _ (hc X Y D)).1 (h ▸ hc X Y E),
        fun h => h5 _ _ _ ((h4 _ _ _ (hc X Y D)).2 h) (hc X Y E)⟩
    let e : ∀ X Y : List (S.Obj × ℤ), Quot (fun D E : {D : Diagram S // D.dom = X ∧ D.cod = Y} =>
        D.1.PlanarIsotopic E.1) ≃ (X ⟶ Y) := fun X Y =>
      Equiv.ofBijective (Quot.lift (c X Y) fun D E h => (hcc X Y D E).2 h) ⟨by
        rintro ⟨D⟩ ⟨E⟩ h
        exact Quot.sound ((hcc X Y D E).1 h), fun f => by
        obtain ⟨D, hD⟩ := h3 f
        exact ⟨Quot.mk _ ⟨D, h1 f D hD⟩, h5 _ _ D (hc X Y ⟨D, h1 f D hD⟩) hD⟩⟩
    have he : ∀ X Y D (f : X ⟶ Y), rep f D.1 → e X Y (Quot.mk _ D) = f := fun X Y D f h =>
      h5 _ _ _ (hc X Y D) h
    refine ⟨ht, hu, hr, hl, ho, e, fun X Y Z D E F hF => he _ _ F _ ?_,
      fun X Y X' Y' D E F hF => he _ _ F _ ?_, fun X D hb hp => he _ _ D _ (h10 X D.1 hb hp D.2.1),
      fun X Y Z D hb hp => he _ _ D _ (h11 X Y Z D.1 hb hp D.2.1),
      fun X D hb hp => he _ _ D _ (h12 X D.1 hb hp D.2.1),
      fun X D hb hp => he _ _ D _ (h13 X D.1 hb hp D.2.1), fun w =>
      ⟨fun D hb hp => he _ _ D _ ((h14 w D.1 hb hp).1 D.2.1 D.2.2),
        fun D hb hp => he _ _ D _ ((h14 w D.1 hb hp).2.1 D.2.1 D.2.2),
        fun D hb hp => he _ _ D _ ((h14 w D.1 hb hp).2.2.1 D.2.1 D.2.2),
        fun D hb hp => he _ _ D _ ((h14 w D.1 hb hp).2.2.2 D.2.1 D.2.2)⟩,
      fun f D hb hp => he _ _ D _ (h15 f D.1 hb hp D.2.1 D.2.2)⟩
    · exact h6 _ _ D.1 E.1 F.1 (hc X Y D) (hc Y Z E) hF
    · exact h8 _ _ D.1 E.1 F.1 (hc X Y D) (hc X' Y' E) hF
  · rintro ⟨ht, hu, hr, hl, ho, e, g1, g2, g3, g4, g5, g6, g7, g8⟩
    have heq : Equivalence (Diagram.PlanarIsotopic (S := S)) := Relation.EqvGen.is_equivalence _
    have hmk : ∀ X Y (D E : {D : Diagram S // D.dom = X ∧ D.cod = Y}),
        e X Y (Quot.mk _ D) = e X Y (Quot.mk _ E) ↔ D.1.PlanarIsotopic E.1 := fun X Y D E => by
      rw [(e X Y).apply_eq_iff_eq]
      exact (heq.comap Subtype.val).quot_mk_eq_iff D E
    have hiso : ∀ X Y (D : {D : Diagram S // D.dom = X ∧ D.cod = Y}) (D' : Diagram S),
        D.1.PlanarIsotopic D' → ∃ h : D'.dom = X ∧ D'.cod = Y,
          e X Y (Quot.mk _ ⟨D', h⟩) = e X Y (Quot.mk _ D) := fun X Y D D' hD =>
      have h' : D'.dom = X ∧ D'.cod = Y := ⟨hD.dom_eq ▸ D.2.1, hD.cod_eq ▸ D.2.2⟩
      ⟨h', ((hmk X Y D ⟨D', h'⟩).2 hD).symm⟩
    refine ⟨ht, hu, hr, hl, ho,
      fun {X Y} f D => ∃ h : D.dom = X ∧ D.cod = Y, e X Y (Quot.mk _ ⟨D, h⟩) = f,
      fun f D h => h.1, fun D => ⟨_, ⟨rfl, rfl⟩, rfl⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro X Y f
      obtain ⟨⟨D⟩, hD⟩ := (e X Y).surjective f
      exact ⟨D.1, D.2, hD⟩
    · rintro X Y f D D' ⟨h, rfl⟩
      exact ⟨fun ⟨h', hh⟩ => (hmk X Y ⟨D, h⟩ ⟨D', h'⟩).1 hh.symm, hiso X Y ⟨D, h⟩ D'⟩
    · rintro X Y _ _ D ⟨h, rfl⟩ ⟨h', rfl⟩
      rfl
    · rintro X Y Z _ _ D E F ⟨hD, rfl⟩ ⟨hE, rfl⟩ hF
      have h : F.dom = X ∧ F.cod = Z := by
        rw [← hD.1, ← hE.2, Diagram.dom, Diagram.cod, hF.2.2.2.2.1, hF.2.2.2.2.2.1]
        exact ⟨rfl, rfl⟩
      exact ⟨h, g1 X Y Z ⟨D, hD⟩ ⟨E, hE⟩ ⟨F, h⟩ hF⟩
    · intro X Y Z f g
      obtain ⟨⟨D⟩, rfl⟩ := (e X Y).surjective f
      obtain ⟨⟨E⟩, rfl⟩ := (e Y Z).surjective g
      obtain ⟨D', E', F, hD, hE, hF⟩ := Diagram.exists_isComp (D.2.2.trans E.2.1.symm)
      exact ⟨D', E', F, hiso X Y D D' hD, hiso Y Z E E' hE, hF⟩
    · rintro X Y X' Y' _ _ D E F ⟨hD, rfl⟩ ⟨hE, rfl⟩ hF
      have h : F.dom = X ⊗ X' ∧ F.cod = Y ⊗ Y' := by
        rw [ht, ht, ← hD.1, ← hD.2, ← hE.1, ← hE.2, Diagram.dom, Diagram.cod, hF.2.2.2.2.2.1,
          hF.2.2.2.2.2.2.1]
        exact ⟨List.map_append, List.map_append⟩
      exact ⟨h, g2 X Y X' Y' ⟨D, hD⟩ ⟨E, hE⟩ ⟨F, h⟩ hF⟩
    · intro X Y X' Y' f g
      obtain ⟨⟨D⟩, rfl⟩ := (e X Y).surjective f
      obtain ⟨⟨E⟩, rfl⟩ := (e X' Y').surjective g
      obtain ⟨D', E', F, hD, hE, hF⟩ := Diagram.exists_isTensor D.1 E.1
      exact ⟨D', E', F, hiso X Y D D' hD, hiso X' Y' E E' hE, hF⟩
    · intro X D hb hp hX
      exact ⟨⟨hX, (Diagram.cod_eq_dom hb hp).trans hX⟩, g3 X ⟨D, _⟩ hb hp⟩
    · intro X Y Z D hb hp hX
      exact ⟨⟨hX, (Diagram.cod_eq_dom hb hp).trans
        (hX.trans (by simp only [ht, List.append_assoc]))⟩, g4 X Y Z ⟨D, _⟩ hb hp⟩
    · intro X D hb hp hX
      exact ⟨⟨hX, (Diagram.cod_eq_dom hb hp).trans (hX.trans (by rw [ht, hu, List.nil_append]))⟩,
        g5 X ⟨D, _⟩ hb hp⟩
    · intro X D hb hp hX
      exact ⟨⟨hX, (Diagram.cod_eq_dom hb hp).trans (hX.trans (by rw [ht, hu, List.append_nil]))⟩,
        g6 X ⟨D, _⟩ hb hp⟩
    · intro w D hb hp
      obtain ⟨a, b, c, d⟩ := g7 w
      exact ⟨fun h h' => ⟨⟨h, h'⟩, a ⟨D, _⟩ hb hp⟩, fun h h' => ⟨⟨h, h'⟩, b ⟨D, _⟩ hb hp⟩,
        fun h h' => ⟨⟨h, h'⟩, c ⟨D, _⟩ hb hp⟩, fun h h' => ⟨⟨h, h'⟩, d ⟨D, _⟩ hb hp⟩⟩
    · intro f D hb hp h h'
      exact ⟨⟨h, h'⟩, g8 f ⟨D, _⟩ hb hp⟩

end Autonomous
