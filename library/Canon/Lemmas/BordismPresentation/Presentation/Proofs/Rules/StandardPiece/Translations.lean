/-
The six standard pieces have a translate of every piece.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.Patterns
import Canon.Lemmas.BordismPresentation.Generation.Standard.BuildModel
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.ExistsTranslate
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Cells
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Cover

/-!
# Translations onto the standard pieces

When standard surfaces cover all closed surfaces and have connected components, structures of
pieces on the six standard cells, with the feet of the handles in the first component, or in the
first two for a join and a split, have a translate of every piece.

## Main results

* `BordismPresentation.StandardPiece.exists_translate_cell`: the translations.
-/

open Set CategoryTheory Bicategory BordismB
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.StandardPiece

open Generation Surgery
open TwoBordism Oriented.CobBicat

variable (φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1))

/-- **Every piece is a translate of one of the six standard pieces.** -/
theorem exists_translate_cell (hconn : ∀ a, PreconnectedSpace (componentValue φ₀ a).carrier)
    (hcover : ∀ L : ClosedOrientedManifold 2, ∃ (hs : List ℕ)
      (f : (standardSurface φ₀ hs).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier),
      (standardSurface φ₀ hs).orientation.Preserves L.orientation f)
    (piece : ∀ c : Cell, Piece (c.cls φ₀))
    (hbirth : ∀ hs, (piece (.birth hs)).index = 0) (hdeath : ∀ hs, (piece (.death hs)).index = 3)
    (hgenus : ∀ a hs, ∃ W d γ, Cell.cls φ₀ (.genus a hs) = Hom.mk W ∧ Handle.IsBeltAt W d γ ∧
      (piece (.genus a hs)).outCircle = some γ ∧
      ∀ i, ∃ w, d i 0 = surfaceEquiv (closedValue φ₀ (a :: hs))
        (glueL (componentValue φ₀ a) (closedValue φ₀ hs) w))
    (hlower : ∀ a hs, ∃ W d γ, (Hom.reverse (Cell.cls φ₀ (.lower a hs)) :
        standardSurface φ₀ (a :: hs) ⟶ standardSurface φ₀ ((a + 1) :: hs)) = Hom.mk W ∧
      Handle.IsBeltAt W d γ ∧ (piece (.lower a hs)).inCircle = some γ ∧
      ∀ i, ∃ w, d i 0 = surfaceEquiv (closedValue φ₀ (a :: hs))
        (glueL (componentValue φ₀ a) (closedValue φ₀ hs) w))
    (hjoin : ∀ a b hs, ∃ W d γ, Cell.cls φ₀ (.join a b hs) = Hom.mk W ∧
      Handle.IsBeltAt W d γ ∧ (piece (.join a b hs)).outCircle = some γ ∧
      (∃ w, d false 0 = surfaceEquiv (closedValue φ₀ (a :: b :: hs))
        (glueL (componentValue φ₀ a) (closedValue φ₀ (b :: hs)) w)) ∧
      ∃ w, d true 0 = surfaceEquiv (closedValue φ₀ (a :: b :: hs))
        (glueR (componentValue φ₀ a) (closedValue φ₀ (b :: hs))
          (glueL (componentValue φ₀ b) (closedValue φ₀ hs) w)))
    (hsplit : ∀ a b hs, ∃ W d γ, (Hom.reverse (Cell.cls φ₀ (.split a b hs)) :
        standardSurface φ₀ (a :: b :: hs) ⟶ standardSurface φ₀ ((b + a) :: hs)) = Hom.mk W ∧
      Handle.IsBeltAt W d γ ∧ (piece (.split a b hs)).inCircle = some γ ∧
      (∃ w, d false 0 = surfaceEquiv (closedValue φ₀ (a :: b :: hs))
        (glueL (componentValue φ₀ a) (closedValue φ₀ (b :: hs)) w)) ∧
      ∃ w, d true 0 = surfaceEquiv (closedValue φ₀ (a :: b :: hs))
        (glueR (componentValue φ₀ a) (closedValue φ₀ (b :: hs))
          (glueL (componentValue φ₀ b) (closedValue φ₀ hs) w)))
    {L M : ClosedOrientedManifold 2} {x : L ⟶ M} (p : Piece x) :
    ∃ (c : Cell)
      (f : (standardSurface φ₀ c.src).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier)
      (hf : (standardSurface φ₀ c.src).orientation.Preserves L.orientation f)
      (g : (standardSurface φ₀ c.tgt).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier)
      (hg : (standardSurface φ₀ c.tgt).orientation.Preserves M.orientation g),
      (piece c).IsTranslate f hf g hg p := by
  refine exists_translate piece (fun L => ?_) (fun L u v => ?_) (fun M u v => ?_) (fun M => ?_) p
  · obtain ⟨hs, f, hf⟩ := hcover L
    exact ⟨.birth hs, hbirth hs, f, hf⟩
  · rcases exists_first_second φ₀ hconn hcover L u v with
      ⟨a, hs, f, hf, h⟩ | ⟨a, b, hs, f, hf, hu, hv⟩
    · obtain ⟨W, d, γ, hW, hWd, hγ, hd⟩ := hgenus a hs
      obtain ⟨w, hw⟩ := hd false
      obtain ⟨w', hw'⟩ := hd true
      exact ⟨.genus a hs, W, d, γ, hW, hWd, hγ, f, hf,
        Or.inl ⟨(congrArg f hw).symm ▸ (h w).1, (congrArg f hw').symm ▸ (h w').2⟩⟩
    · obtain ⟨W, d, γ, hW, hWd, hγ, ⟨w, hw⟩, w', hw'⟩ := hjoin a b hs
      exact ⟨.join a b hs, W, d, γ, hW, hWd, hγ, f, hf,
        Or.inl ⟨(congrArg f hw).symm ▸ hu w, (congrArg f hw').symm ▸ hv w'⟩⟩
  · rcases exists_first_second φ₀ hconn hcover M u v with
      ⟨a, hs, f, hf, h⟩ | ⟨a, b, hs, f, hf, hu, hv⟩
    · obtain ⟨W, d, γ, hW, hWd, hγ, hd⟩ := hlower a hs
      obtain ⟨w, hw⟩ := hd false
      obtain ⟨w', hw'⟩ := hd true
      exact ⟨.lower a hs, W, d, γ, hW, hWd, hγ, f, hf,
        Or.inl ⟨(congrArg f hw).symm ▸ (h w).1, (congrArg f hw').symm ▸ (h w').2⟩⟩
    · obtain ⟨W, d, γ, hW, hWd, hγ, ⟨w, hw⟩, w', hw'⟩ := hsplit a b hs
      exact ⟨.split a b hs, W, d, γ, hW, hWd, hγ, f, hf,
        Or.inl ⟨(congrArg f hw).symm ▸ hu w, (congrArg f hw').symm ▸ hv w'⟩⟩
  · obtain ⟨hs, f, hf⟩ := hcover M
    exact ⟨.death hs, hdeath hs, f, hf⟩

/-- The closed components of the model of an input are connected. -/
theorem preconnectedSpace_componentValue {J : Model.BuildInput} (hJ : J.IsCircleInput)
    (hA : J.data.IsAnomalyFree) (a : ℕ) :
    PreconnectedSpace (componentValue (builtModel hA) a).carrier :=
  (connectedSpace_closedComponentSentence hJ a).toPreconnectedSpace

/-- The standard surfaces of the model of an input cover all closed surfaces. -/
theorem exists_diffeomorph_standardSurface {J : Model.BuildInput} (hJ : J.IsCircleInput)
    (hA : J.data.IsAnomalyFree) (L : ClosedOrientedManifold 2) :
    ∃ (hs : List ℕ)
      (f : (standardSurface (builtModel hA) hs).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier),
      (standardSurface (builtModel hA) hs).orientation.Preserves L.orientation f := by
  obtain ⟨hs, -, -, ⟨f, hf, -⟩⟩ := exists_iso_standardSurface (builtModel hA) rfl
    (heq_of_eq (classOf_mul hJ)) (heq_of_eq (classOf_comul hJ)) (heq_of_eq (classOf_unit hJ))
    (heq_of_eq (classOf_counit hJ)) L
  exact ⟨hs, f, hf⟩

end BordismPresentation.StandardPiece
