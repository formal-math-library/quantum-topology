/-
Comparison of the foam homology of drawn links with the Khovanov homology of their mirror images.
-/
import Canon.Bridge.Proofs.BarNatan.CobordismValue
import Canon.Bridge.Proofs.KhRTwo.Records
import Canon.Bridge.Proofs.Knot.Movie.Exist.SameFrames
import Canon.Bridge.Proofs.LevineZemke.HeightParts
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.Lemmas.FloerLinks.MovieDictionary.CyclicThird.Positive
import Canon.Lemmas.FloerLinks.Window.OutsideLinear
import Canon.Lemmas.FoamCategories.Lasagna.Placement
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.MirrorCobordism

/-!
# Foam homology and the Khovanov homology of mirror images

The complex of `gl₂` foams of a drawn link, at `x₁ = x₂ = 0`, is the complex of labelled states of
its mirror image.  We fix what a comparison of the two is and when a map of the first agrees with
the value of a cobordism in Bar-Natan's theory.

## Main definitions

* `KhRTwo.IsOver`: a marked point of a drawn code lies on the arc over a point of the plane.
* `KhRTwo.IsComparison`: comparisons of the two complexes.
* `KhRTwo.Agrees`: a foam map agrees with the value of the mirror image of a cobordism.
* `KhRTwo.KeepsOutside`: a map of labelled states keeps what lies over a part of the plane.
* `KhRTwo.HasAgreeingMap`: along a cobordism there is a map of movies that agrees.

This file contains helper definitions only.
-/

noncomputable section

open BarNatan FoamCat GlFoam Set
open scoped Manifold
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkCobordism (drawnBracket)
open Canon.LinkHomology (Chains formalChains khovanovDifferential heightChains signedDot MarkedPoint)
open FloerLinks.Window (pieceDot)
open FurtherProofs.LasagnaAlgebra (mirrorCobordism)

namespace KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- The chains of labelled states of the record of the mirror image. -/
abbrev MirrorChains (X : DrawnLink) : Type := Chains ℤ (mirrorDrawn X).diagram

/-! ## Points over the plane -/

/-- The colour of a marked point, from colours of ends and of circles. -/
def markColour (Z : Canon.DrawnDiagram) (col : Canon.PictureEnd → Bool)
    (circ : Set (EuclideanSpace ℝ (Fin 3)) → Bool) :
    MarkedPoint Z.diagram.toUnorientedDiagram → Bool :=
  Sum.elim (fun x => col (Z.drawing.slotEnd x.1 x.2)) fun k => circ (Z.drawing.circleSet k)

/-- The arc of the link over the point `y` of the plane, which is no crossing, is that of the
marked point `q`: whatever is constant along the arcs agrees at both. -/
def IsOver (Z : Canon.DrawnDiagram) (q : MarkedPoint Z.diagram.toUnorientedDiagram)
    (y : ℝ × ℝ) : Prop :=
  ∃ i s, Z.link.shadow i s = y ∧ ¬Z.link.IsDoublePoint (i, s) ∧
    ∀ col circ, Z.link.IsEndColouring col circ →
      markColour Z col circ q = col (Z.link.curve i s, true)

/-! ## Comparisons of the complexes -/

/-- The crossing of the record lies where that of the drawn link is placed. -/
def IsAt (X : DrawnLink) (c : Fin X.diagram.numCrossings)
    (x : Fin (mirrorDrawn X).diagram.numCrossings) : Prop :=
  ∃ p, Placement.IsCrossPoint X.diagram c p ∧ (mirrorDrawn X).drawing.crossingPoint x = X.chart p

/-- The dot on a segment, on chains. -/
def edgeDot (D : GlFoam.DrawnDiagram) (e : Fin D.numEdges) (i : ℤ) :
    D.Chain 2 ℤ i →ₗ[SymPoly 2 ℤ] D.Chain 2 ℤ i :=
  LinearMap.pi fun r => (pieceDot 2 D r.1 (Sum.inl e)).comp (LinearMap.proj r)

/-- The maps `φ` compare the foam complex of `X` at `x₁ = x₂ = 0` with the labelled states of the
mirror image: they are isomorphisms of complexes that turn the quantum degree round, take a
resolution to the state that smoothes the crossings in the same way, and turn the dot on a segment
into the dot, with the sign of the winding colour, at the points of the arc over it. -/
structure IsComparison (X : DrawnLink)
    (φ : ∀ i, X.diagram.Chain 2 ℤ i →+ MirrorChains X) : Prop where
  apply_eq_zero_iff : ∀ i x, φ i x = 0 ↔
    x ∈ DrawnDiagram.augmentationIdeal 2 ℤ • (⊤ : Submodule (SymPoly 2 ℤ) (X.diagram.Chain 2 ℤ i))
  mem_range_iff : ∀ i z, z ∈ (φ i).range ↔ z ∈ heightChains ℤ (mirrorDrawn X).diagram i
  comm : ∀ i x, khovanovDifferential ℤ (mirrorDrawn X).diagram (φ i x) =
    φ (i + 1) (X.diagram.differential 2 ℤ i (i + 1) x)
  quantumDegree : ∀ i j, ∀ x ∈ X.diagram.chainPart 2 ℤ i j, ∀ g, φ i x g ≠ 0 →
    g.quantumDegree = -j
  state : ∀ i (r : {r : X.diagram.State // X.diagram.stateDegree r = i})
    (v : StateSpace 2 ℤ (X.diagram.resolution r.1)), ∀ g,
    φ i (LinearMap.single (SymPoly 2 ℤ) (fun s : {r : X.diagram.State //
      X.diagram.stateDegree r = i} => StateSpace 2 ℤ (X.diagram.resolution s.1)) r v) g ≠ 0 →
      ∀ c x, IsAt X c x → (x ∈ g.state ↔ ((r.1 c : ℕ) = 0 ↔ X.diagram.IsPositive c))
  dot : ∀ i e, X.diagram.IsPlain e → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ q,
    IsOver (mirrorDrawn X) q
      (X.chart (AffineMap.lineMap (X.diagram.tail e) (X.diagram.head e) s)) →
      ∀ x, φ i (edgeDot X.diagram e i x) = signedDot ℤ (mirrorDrawn X) q (φ i x)

/-! ## Agreement of the two values of a cobordism -/

variable {X Y : DrawnLink} {d : ℤ}

/-- Under the comparisons `φ` and `φ'` the foam map `F` agrees with the map of the formal map `ψ`,
up to one sign, boundaries and torsion. -/
def AgreesUnder (φ : ∀ i, X.diagram.Chain 2 ℤ i →+ MirrorChains X)
    (φ' : ∀ i, Y.diagram.Chain 2 ℤ i →+ MirrorChains Y) (F : GradedChainMap 2 X.diagram Y.diagram d)
    (ψ : drawnBracket (mirrorDrawn X) ⟶ drawnBracket (mirrorDrawn Y)) : Prop :=
  ∃ (ε : ℤˣ) (m : ℤ), m ≠ 0 ∧ ∀ i x,
    khovanovDifferential ℤ (mirrorDrawn X).diagram (φ i x) = 0 →
      m • (φ' i (F.toFun i x) - (ε : ℤ) • formalChains ℤ ψ (φ i x)) ∈
        LinearMap.range (khovanovDifferential ℤ (mirrorDrawn Y).diagram)

/-- The foam map `F` agrees with the value of the mirror image of the cobordism `S` in Bar-Natan's
theory. -/
def Agrees (S : Knot.LinkCobordism X.link Y.link) (F : GradedChainMap 2 X.diagram Y.diagram d) :
    Prop :=
  ∃ φ φ' ψ, IsComparison X φ ∧ IsComparison Y φ' ∧
    (mirrorCobordism S).toSlab.IsFormalValue (mirrorRecord X).frame.toDrawing
      (mirrorRecord Y).frame.toDrawing ((toKobUpToSign ℤ).map ψ) ∧ AgreesUnder φ φ' F ψ

/-! ## Maps that keep what lies outside a disc -/

/-- The map of labelled states keeps what lies over the part `S` of the plane, which the move takes
by `h` to its places in the second diagram: it joins only states that agree at the crossings there
and commutes with the dots on the arcs there. -/
structure KeepsOutside (Z W : Canon.DrawnDiagram) (h : ℝ × ℝ → ℝ × ℝ) (S : Set (ℝ × ℝ))
    (G : Chains ℤ Z.diagram →ₗ[ℤ] Chains ℤ W.diagram) : Prop where
  state : ∀ v g', G v g' ≠ 0 → ∃ g, v g ≠ 0 ∧ ∀ x x', Z.drawing.crossingPoint x ∈ S →
    W.drawing.crossingPoint x' = h (Z.drawing.crossingPoint x) → (x ∈ g.state ↔ x' ∈ g'.state)
  dot : ∀ y ∈ S, ∀ q q', IsOver Z q y → IsOver W q' (h y) →
    signedDot ℤ W q' ∘ₗ G = G ∘ₗ signedDot ℤ Z q

/-- Along the cobordism there is a map of movies, whatever the coefficients, that agrees. -/
def HasAgreeingMap (S : Knot.LinkCobordism X.link Y.link) : Prop :=
  ∃ (d : ℤ) (F : GradedChainMap 2 X.diagram Y.diagram d) (n : ℤˣ),
    (∀ (k : Type) [CommRing k], IsMovieMap 2 k X Y S (n • F.homologyMap k)) ∧ Agrees S F

/-- The steps of one kind have agreeing maps between some drawings of their ends. -/
def HasAgreeingSteps (K : Knot.MoveKind) : Prop :=
  ∀ (P Q : Σ P : _root_.Diagram.PD, P.Orientation) (F : Knot.Frame P) (G : Knot.Frame Q)
    (E : Knot.LinkCobordism F.link G.link) (s : Knot.MovieStep P Q), s.kind = K →
    s.IsRealizedBy F G E →
    (K = .reidemeister → P.1.numCrossings = Q.1.numCrossings → ∀ d, ∃ d', s.dart d d') →
    ∃ (A B : DrawnLink) (T : Knot.LinkCobordism A.link B.link), E.SameFrames T ∧ HasAgreeingMap T

end KhRTwo

end
