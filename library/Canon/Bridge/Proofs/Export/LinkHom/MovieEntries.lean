/-
Disoriented maps of movies by the entries of Bar-Natan's map of the movie.
-/
import Canon.Bridge.Proofs.Export.LinkHom.ComparisonUnique
import Canon.Bridge.Proofs.Export.LinkHom.LiftEntries
import Canon.Bridge.Proofs.Export.LinkHom.MovieGaussianClass

/-!
# Disoriented movie maps, entry by entry

Where the frames at the two ends of a movie show the colours of the regions of the records, the
map of the drawn codes is the map of the movie itself, and a disoriented map of the movie is a
phase times the map with the conjugate entries of Bar-Natan's.

## Main results

* `Export.drawnMovieMap_eq_codeMap`;
* `Export.exists_quotient_map_eq_of_leftColour`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory
open BarNatan (OrientedTangleDiagram Movie Cob3l komToUndotted)
open Canon.ClarkMorrisonWalker (FormalComparison plainFunctor gaussianUnitI)
open ClarkMorrisonWalker

attribute [local instance] Mat_.linear

attribute [local instance] DisorientedSmoothing.circleFintype
  DisorientedSmoothing.sourceFintype DisorientedSmoothing.sinkFintype

namespace Export

variable (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
  {X Y : OrientedTangleDiagram []}

/-- A twist by equal colours is trivial. -/
theorem frameTwist_eq_id (F : Knot.Frame X.toCode) (h : X.leftColour = F.leftColour) :
    frameTwist X F = 𝟙 _ := by
  have key : ∀ (δ : Canon.LinkHomology.MarkedPoint X.linkCode.toUnorientedDiagram → Bool)
      (hδ : X.linkCode.IsPieceLabelling δ), δ = (fun _ => false) →
      Canon.LinkHomology.twistHom F.toDrawing.isPlanar_ofLinkDiagram δ hδ = 𝟙 _ := by
    rintro δ hδ rfl
    exact Canon.LinkHomology.twistHom_false _ _
  exact key _ _ (funext fun p => by rw [h]; exact Bool.xor_self _)

/-- Where the frames show the colours of the records, the map of the drawn codes is that of the
movie. -/
theorem drawnMovieMap_eq_codeMap (m : Movie X Y) {F : Knot.Frame X.toCode}
    {G : Knot.Frame Y.toCode} (hF : X.leftColour = F.leftColour)
    (hG : Y.leftColour = G.leftColour) :
    drawnMovieMap so m F G = OrientedTangleDiagram.codeMap F.toDrawing.isPlanar_ofLinkDiagram
      G.toDrawing.isPlanar_ofLinkDiagram (so X) (so Y) (m.map so) := by
  have hi : (frameIso X F so).inv = (X.bracketIso F.toDrawing.isPlanar_ofLinkDiagram (so X)).inv :=
    (congrArg (· ≫ _) (frameTwist_eq_id F hF)).trans (Category.id_comp _)
  have hh : (frameIso Y G so).hom = (Y.bracketIso G.toDrawing.isPlanar_ofLinkDiagram (so Y)).hom :=
    (congrArg (_ ≫ ·) (frameTwist_eq_id G hG)).trans (Category.comp_id _)
  rw [drawnMovieMap, hi, hh]
  rfl

/-- **A disoriented movie map is a phase times the conjugate of Bar-Natan's, entry by entry.** -/
theorem exists_quotient_map_eq_of_leftColour {m : Movie X Y} {F : Knot.Frame X.toCode}
    {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)} {G : Knot.Frame Y.toCode}
    (hF : X.leftColour = F.leftColour) (hG : Y.leftColour = G.leftColour)
    {S : Knot.LinkCobordism F.link G.link} (hm : m.toKnot.Represents F J G S)
    {φ : recordComplex GaussianInt gaussianI X ⟶ recordComplex GaussianInt gaussianI Y}
    (hφ : IsMovieMap m φ)
    {κ : FormalComparison (D := X.toCode.1.toLinkDiagram X.toCode.2)
      (plainFunctor GaussianInt gaussianUnitI) F.toDrawing.isPlanar_ofLinkDiagram}
    {κ' : FormalComparison (D := Y.toCode.1.toLinkDiagram Y.toCode.2)
      (plainFunctor GaussianInt gaussianUnitI) G.toDrawing.isPlanar_ofLinkDiagram}
    (hκ : Canon.ClarkMorrisonWalker.IsComparisonAt
      (Canon.LinkHomology.isCanonicalColour_windingColour F.drawnDiagram) κ)
    (hκ' : Canon.ClarkMorrisonWalker.IsComparisonAt
      (Canon.LinkHomology.isCanonicalColour_windingColour G.drawnDiagram) κ')
    (x : ∀ (s : X.State) (t : Y.State), Cob3l.of (X.smoothing s) ⟶ Cob3l.of (Y.smoothing t))
    (hx : ∀ r a b, (m.map so).hom.f r a b =
      x (BarNatan.cubeVertex (so X) X.numNegative r a)
        (BarNatan.cubeVertex (so Y) Y.numNegative r b)) :
    ∃ c : GaussianInt, IsUnit c ∧
      c ∈ Canon.BarNatan.phaseSpan ((Canon.LinkHomology.windingCycle F.drawnDiagram).weight +
        (Canon.LinkHomology.windingCycle G.drawnDiagram).weight) ∧
      ∀ Φ : recordComplex GaussianInt gaussianI X ⟶ recordComplex GaussianInt gaussianI Y,
        (∀ s t, Y.toCode.1.stateHeight Y.toCode.2 t = X.toCode.1.stateHeight X.toCode.2 s →
          chainEntry Φ s t = c • ((stateComparisonIso X κ s).inv ≫
            (LinkHom.seamlessCob GaussianInt gaussianUnitI).map (x s t) ≫
              (stateComparisonIso Y κ' t).hom)) →
        (HomotopyCategory.quotient _ _).map φ = (HomotopyCategory.quotient _ _).map Φ := by
  obtain ⟨κ₀, hκ₀⟩ := Canon.ClarkMorrisonWalker.exists_drawnComparison
  obtain rfl : κ₀ F.drawnDiagram = κ :=
    formalComparison_eq_of_isComparisonAt hκ ⟨(hκ₀ _).1, (hκ₀ _).2⟩
  obtain rfl : κ₀ G.drawnDiagram = κ' :=
    formalComparison_eq_of_isComparisonAt hκ' ⟨(hκ₀ _).1, (hκ₀ _).2⟩
  obtain ⟨c, hc, hcw, he⟩ := exists_readClass_liftClass_movieMap so hκ₀ hm hφ
  refine ⟨c, hc, hcw, fun Φ hΦ => he.trans ?_⟩
  refine (quotient_map_eq_readClass_liftClass (κ₀ F.drawnDiagram) (κ₀ G.drawnDiagram) c
    (drawnMovieMap so m F G) x (fun r s t hs ht => ?_) hΦ).symm
  rw [drawnMovieMap_eq_codeMap so m hF hG]
  obtain ⟨a, ha⟩ := (X.columnEquiv (so X) r).surjective ⟨X.stateSet s, hs⟩
  obtain ⟨b, hb⟩ := (Y.columnEquiv (so Y) r).surjective ⟨Y.stateSet t, ht⟩
  obtain rfl : BarNatan.cubeVertex (so X) X.numNegative r a = s :=
    X.toCode.1.stateFinset.injective (congrArg Subtype.val ha)
  obtain rfl : BarNatan.cubeVertex (so Y) Y.numNegative r b = t :=
    Y.toCode.1.stateFinset.injective (congrArg Subtype.val hb)
  rw [← hx r a b]
  exact OrientedTangleDiagram.codeMap_f F.toDrawing.isPlanar_ofLinkDiagram
    G.toDrawing.isPlanar_ofLinkDiagram (m.map so) r a b

end Export

end
