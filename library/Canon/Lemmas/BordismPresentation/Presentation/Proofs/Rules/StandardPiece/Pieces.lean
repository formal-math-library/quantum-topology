/-
The six standard cells as elementary pieces in the model of an input of the circle.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Birth
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Genus
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Join
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Translations

/-!
# The standard pieces of the model of an input

In the model of an input of the circle the standard cells are pieces: a birth and its reverse,
a handle of index one with the longitude of the new handle for belt and one with the neck of the
joined component, and their reverses with the same circles incoming.  Every piece is a translate
of one of them.

## Main definitions

* `BordismPresentation.StandardPiece.genusBelt`, `joinBelt`: the chosen belts.
* `BordismPresentation.StandardPiece.pieceOf`: the structure of a piece on each cell.

## Main results

* `BordismPresentation.StandardPiece.genusBelt_spec`, `joinBelt_spec`: feet and circles.
* `BordismPresentation.StandardPiece.exists_translate_pieceOf`: every piece is a translate.
-/

open Set Topology CategoryTheory Bicategory BordismB
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.StandardPiece

open Generation Surgery Model
open TwoBordism Oriented.CobBicat

/-- A morphism of a handle with a belt has that belt. -/
theorem isBelt_of_isBeltAt {L M : ClosedOrientedManifold 2} {x : L ⟶ M} {W : BordismB L M}
    {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier} {γ : C(Circle, M.carrier)}
    (hx : x = Hom.mk W) (h : Handle.IsBeltAt W d γ) : IsBelt x γ := by
  obtain ⟨hd, c, h, hc, hh, hhi, hu, h0, h1, hm, hγ⟩ := h
  exact ⟨W, d, c, h, hx, hd, hc, hh, hhi, hu, h0, h1, hm, hγ⟩

variable {J : BuildInput} (hI : J.IsCircleInput) (hA : J.data.IsAnomalyFree)
  {ι : J.mul.carrier → ℂ}
  (hι : IsStandardPants (J.mul : BordismB (circle.sum circle) circle) ι)

include hI hι in
/-- A handle inserted and its reverse are one handle with the longitude for belt. -/
theorem exists_genusBelt (a : ℕ) (hs : List ℕ) :
    ∃ γ : C(Circle, (standardSurface (builtModel hA) ((a + 1) :: hs)).carrier),
      ∃ W d, Cell.cls (builtModel hA) (.genus a hs) = Hom.mk W ∧
        (Hom.reverse (Cell.cls (builtModel hA) (.lower a hs)) :
          standardSurface (builtModel hA) (a :: hs) ⟶
            standardSurface (builtModel hA) ((a + 1) :: hs)) = Hom.mk W ∧
        Handle.IsBeltAt W d γ ∧ IsEmbedding γ ∧
        (∀ i, ∃ w, d i 0 = surfaceEquiv (closedValue (builtModel hA) (a :: hs))
          (glueL (componentValue (builtModel hA) a) (closedValue (builtModel hA) hs) w)) ∧
        range γ = surfaceEquiv _ '' (glueL (componentValue (builtModel hA) (a + 1))
          (closedValue (builtModel hA) hs) '' componentLongitude ι (a + 1) 0) := by
  obtain ⟨W, d, γ, h1, h2, hγ, he, hd, hr⟩ := exists_genusHandle hI hA hι a hs
  exact ⟨γ, W, d, toClass_injective ((Cell.toClass_cls _ (.genus a hs)).trans h1.symm),
    (congrArg Hom.reverse (toClass_injective ((Cell.toClass_cls _ (.lower a hs)).trans h2.symm))
      ).trans (Hom.reverse_reverse _), hγ, he, hd, hr⟩

/-- The belt of the standard handle inserted. -/
def genusBelt (a : ℕ) (hs : List ℕ) :
    C(Circle, (standardSurface (builtModel hA) ((a + 1) :: hs)).carrier) :=
  (exists_genusBelt hI hA hι a hs).choose

/-- Its handle, feet and circle. -/
theorem genusBelt_spec (a : ℕ) (hs : List ℕ) :
    ∃ W d, Cell.cls (builtModel hA) (.genus a hs) = Hom.mk W ∧
      (Hom.reverse (Cell.cls (builtModel hA) (.lower a hs)) :
        standardSurface (builtModel hA) (a :: hs) ⟶
          standardSurface (builtModel hA) ((a + 1) :: hs)) = Hom.mk W ∧
      Handle.IsBeltAt W d (genusBelt hI hA hι a hs) ∧ IsEmbedding (genusBelt hI hA hι a hs) ∧
      (∀ i, ∃ w, d i 0 = surfaceEquiv (closedValue (builtModel hA) (a :: hs))
        (glueL (componentValue (builtModel hA) a) (closedValue (builtModel hA) hs) w)) ∧
      range (genusBelt hI hA hι a hs) = surfaceEquiv _ ''
        (glueL (componentValue (builtModel hA) (a + 1)) (closedValue (builtModel hA) hs) ''
          componentLongitude ι (a + 1) 0) :=
  (exists_genusBelt hI hA hι a hs).choose_spec

include hI in
/-- A join and its reverse are one handle with the neck for belt. -/
theorem exists_joinBelt (a b : ℕ) (hs : List ℕ) :
    ∃ γ : C(Circle, (standardSurface (builtModel hA) ((b + a) :: hs)).carrier),
      ∃ W d, Cell.cls (builtModel hA) (.join a b hs) = Hom.mk W ∧
        (Hom.reverse (Cell.cls (builtModel hA) (.split a b hs)) :
          standardSurface (builtModel hA) (a :: b :: hs) ⟶
            standardSurface (builtModel hA) ((b + a) :: hs)) = Hom.mk W ∧
        Handle.IsBeltAt W d γ ∧ IsEmbedding γ ∧
        (∃ w, d false 0 = surfaceEquiv (closedValue (builtModel hA) (a :: b :: hs))
          (glueL (componentValue (builtModel hA) a) (closedValue (builtModel hA) (b :: hs)) w)) ∧
        (∃ w, d true 0 = surfaceEquiv (closedValue (builtModel hA) (a :: b :: hs))
          (glueR (componentValue (builtModel hA) a) (closedValue (builtModel hA) (b :: hs))
            (glueL (componentValue (builtModel hA) b) (closedValue (builtModel hA) hs) w))) ∧
        Surface.IsotopicWithCompactSupport (range γ) (surfaceEquiv _ ''
          (glueL (componentValue (builtModel hA) (b + a)) (closedValue (builtModel hA) hs) ''
            componentNeck J a b)) := by
  obtain ⟨W, d, γ, h1, h2, hγ, he, hd, hd', hr⟩ := exists_joinHandle hI hA a b hs
  exact ⟨γ, W, d, toClass_injective ((Cell.toClass_cls _ (.join a b hs)).trans h1.symm),
    (congrArg Hom.reverse (toClass_injective ((Cell.toClass_cls _ (.split a b hs)).trans h2.symm))
      ).trans (Hom.reverse_reverse _), hγ, he, hd, hd', hr⟩

/-- The belt of the standard join. -/
def joinBelt (a b : ℕ) (hs : List ℕ) :
    C(Circle, (standardSurface (builtModel hA) ((b + a) :: hs)).carrier) :=
  (exists_joinBelt hI hA a b hs).choose

/-- Its handle, feet and circle. -/
theorem joinBelt_spec (a b : ℕ) (hs : List ℕ) :
    ∃ W d, Cell.cls (builtModel hA) (.join a b hs) = Hom.mk W ∧
      (Hom.reverse (Cell.cls (builtModel hA) (.split a b hs)) :
        standardSurface (builtModel hA) (a :: b :: hs) ⟶
          standardSurface (builtModel hA) ((b + a) :: hs)) = Hom.mk W ∧
      Handle.IsBeltAt W d (joinBelt hI hA a b hs) ∧ IsEmbedding (joinBelt hI hA a b hs) ∧
      (∃ w, d false 0 = surfaceEquiv (closedValue (builtModel hA) (a :: b :: hs))
        (glueL (componentValue (builtModel hA) a) (closedValue (builtModel hA) (b :: hs)) w)) ∧
      (∃ w, d true 0 = surfaceEquiv (closedValue (builtModel hA) (a :: b :: hs))
        (glueR (componentValue (builtModel hA) a) (closedValue (builtModel hA) (b :: hs))
          (glueL (componentValue (builtModel hA) b) (closedValue (builtModel hA) hs) w))) ∧
      Surface.IsotopicWithCompactSupport (range (joinBelt hI hA a b hs)) (surfaceEquiv _ ''
        (glueL (componentValue (builtModel hA) (b + a)) (closedValue (builtModel hA) hs) ''
          componentNeck J a b)) :=
  (exists_joinBelt hI hA a b hs).choose_spec

include hI in
/-- A new component is a birth. -/
theorem isBirth_cls (hs : List ℕ) : IsBirth (Cell.cls (builtModel hA) (.birth hs)) := by
  obtain ⟨x, hx, -, hb⟩ := exists_birthHandle hI hA hs
  rwa [show Cell.cls (builtModel hA) (.birth hs) = x from
    toClass_injective ((Cell.toClass_cls _ (.birth hs)).trans hx.symm)]

include hI in
/-- A component removed is, reversed, a birth. -/
theorem isBirth_reverse_cls (hs : List ℕ) :
    IsBirth (Hom.reverse (Cell.cls (builtModel hA) (.death hs)) :
      standardSurface (builtModel hA) hs ⟶ standardSurface (builtModel hA) (0 :: hs)) := by
  obtain ⟨x, hx, hb⟩ := exists_deathHandle hI hA hs
  rwa [show Cell.cls (builtModel hA) (.death hs) = x from
    toClass_injective ((Cell.toClass_cls _ (.death hs)).trans hx.symm)]

/-- The structure of a piece on each standard cell. -/
def pieceOf : ∀ c : Cell, Piece (c.cls (builtModel hA))
  | .birth hs => .zero (isBirth_cls hI hA hs)
  | .death hs => .three (isBirth_reverse_cls hI hA hs)
  | .genus a hs => .one (genusBelt hI hA hι a hs)
      (let ⟨_, _, h, _, hγ, _⟩ := genusBelt_spec hI hA hι a hs; isBelt_of_isBeltAt h hγ)
  | .lower a hs => .two (genusBelt hI hA hι a hs)
      (let ⟨_, _, _, h, hγ, _⟩ := genusBelt_spec hI hA hι a hs; isBelt_of_isBeltAt h hγ)
  | .join a b hs => .one (joinBelt hI hA a b hs)
      (let ⟨_, _, h, _, hγ, _⟩ := joinBelt_spec hI hA a b hs; isBelt_of_isBeltAt h hγ)
  | .split a b hs => .two (joinBelt hI hA a b hs)
      (let ⟨_, _, _, h, hγ, _⟩ := joinBelt_spec hI hA a b hs; isBelt_of_isBeltAt h hγ)

/-- **Every piece is a translate of one of the standard pieces of the model of an input.** -/
theorem exists_translate_pieceOf {L M : ClosedOrientedManifold 2} {x : L ⟶ M} (p : Piece x) :
    ∃ (c : Cell)
      (f : (standardSurface (builtModel hA) c.src).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier)
      (hf : (standardSurface (builtModel hA) c.src).orientation.Preserves L.orientation f)
      (g : (standardSurface (builtModel hA) c.tgt).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier)
      (hg : (standardSurface (builtModel hA) c.tgt).orientation.Preserves M.orientation g),
      (pieceOf hI hA hι c).IsTranslate f hf g hg p :=
  exists_translate_cell _ (preconnectedSpace_componentValue hI hA)
    (exists_diffeomorph_standardSurface hI hA) _ (fun _ => rfl) (fun _ => rfl)
    (fun a hs => let ⟨W, d, h, _, hγ, _, hd, _⟩ := genusBelt_spec hI hA hι a hs
      ⟨W, d, _, h, hγ, rfl, hd⟩)
    (fun a hs => let ⟨W, d, _, h, hγ, _, hd, _⟩ := genusBelt_spec hI hA hι a hs
      ⟨W, d, _, h, hγ, rfl, hd⟩)
    (fun a b hs => let ⟨W, d, h, _, hγ, _, hd, hd', _⟩ := joinBelt_spec hI hA a b hs
      ⟨W, d, _, h, hγ, rfl, hd, hd'⟩)
    (fun a b hs => let ⟨W, d, _, h, hγ, _, hd, hd', _⟩ := joinBelt_spec hI hA a b hs
      ⟨W, d, _, h, hγ, rfl, hd, hd'⟩) p

end BordismPresentation.StandardPiece
