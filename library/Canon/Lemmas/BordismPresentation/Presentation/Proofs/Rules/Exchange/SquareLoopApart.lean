/-
The squares of a loop and a handle apart from it.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.BehindHandle
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.HandleSquare
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SquarePatterns

/-!
# A loop and a handle apart from it

A handle inserted in the first component and any handle of index one behind that component, in the
two orders, are a square: the cells commute by exchange and each circle is kept.  A handle
inserted and two components joined give the squares over two loops at two components and over a
loop and an edge which do not meet.

## Main results

* `BordismPresentation.StandardPiece.hasSquareOver_genus_behind`: the square.
* `hasLeadingSquares_loopsApart`, `hasLeadingSquares_loopEdgeApart`: the two patterns.
-/

open scoped Manifold ContDiff
open Set Function Topology CategoryTheory Bicategory BordismB

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardPiece

open Generation Surgery Model
open StandardAction (IsComponentAction componentMod)
open StandardHandle (closed)

variable {J : BuildInput} {hI : J.IsCircleInput} {hA : J.data.IsAnomalyFree}
  {ι : J.mul.carrier → ℂ}
  {hι : IsStandardPants (J.mul : BordismB (circle.sum circle) circle) ι}
  {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {ρ : ∀ h, componentMod (builtModel hA) h →* Aut (φ.sentence (closedComponentSentence h))}
  {H : IsComponentAction (builtModel hA) φ ρ} {cover exists_translate natural}

/-- **A loop and a handle behind it**: a square. -/
theorem hasSquareOver_genus_behind (a : ℕ) {l l' : List ℕ}
    {x : standardSurface (builtModel hA) l ⟶ standardSurface (builtModel hA) l'}
    {γ : C(Circle, (standardSurface (builtModel hA) l').carrier)}
    {z : closed (dataOfModel φ) l ⟶ closed (dataOfModel φ) l'}
    {z' : closed (dataOfModel φ) l' ⟶ closed (dataOfModel φ) l}
    (h : IsHandleValue hI hι H x γ z z') (hγ : IsEmbedding γ)
    {q : Bool → (standardSurface (builtModel hA) l).carrier} (hq : StandsOn x γ q)
    (v : (componentValue (builtModel hA) a).carrier) :
    HasSquareOver (builtPieces hI hι H cover exists_translate natural)
      (fun _ => inFirst (componentValue (builtModel hA) a) (closedValue (builtModel hA) l) v)
      fun i => behindMap (builtModel hA) a l (q i) := by
  obtain ⟨y, δ, hy, hδ, -, hkeep⟩ := h.exists_behind (a + 1)
  obtain ⟨y', δ', hy', hδ', hq', -⟩ := h.exists_behind a
  refine hasSquareOver_of_cells (.genus a l) hy hy' (.genus a l')
    (a := (behindMap (builtModel hA) (a + 1) l').comp γ)
    (b := inHead hA l' (handleLoop hA hι (a + 1) 0))
    (whisker_exchange (StandardHandle.genus (dataOfModel φ) a) z).symm
    (whisker_exchange (StandardHandle.lower (dataOfModel φ) a) z')
    (whisker_exchange (StandardHandle.lower (dataOfModel φ) a) z)
    (whisker_exchange (StandardHandle.genus (dataOfModel φ) a) z').symm
    hδ.symm (sameCircle_genusBelt hA hι l' hI a).symm
    ((hkeep (handleLoop hA hι (a + 1) 0)).congr (sameCircle_genusBelt hA hι l hI a).symm (.refl _))
    (Carried.congr (carried_genus_inTail hA a l'
      ((⟨(surfaceEquiv (closedValue (builtModel hA) l')).symm,
        (surfaceEquiv (closedValue (builtModel hA) l')).symm.continuous⟩ : C(_, _)).comp γ))
      hδ'.symm (.refl _))
    (apart_inHead_behindMap (isEmbedding_handleLoop hA hι _ _) hγ).symm
    (standsOn_genusBelt hA hι l hI a v) (hq' q hq)

/-- **Squares over two loops at two components.** -/
theorem hasLeadingSquares_loopsApart :
    HasLeadingSquares (builtModel hA) (builtPieces hI hι H cover exists_translate natural) 2
      (fun _ => 0) fun _ => 1 := by
  intro hs hl P Q hP hQ
  obtain ⟨a, b, hs, rfl⟩ : ∃ a b l, hs = a :: b :: l := by
    match hs, hl with
    | a :: b :: l, _ => exact ⟨a, b, l, rfl⟩
  obtain ⟨v, hv⟩ := hP false
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hQ false
  have hconn := preconnectedSpace_componentValue hI hA
  refine HasSquareOver.congr (hasSquareOver_genus_behind a (.genus b hs)
    (genusBelt_spec hI hA hι b hs).choose_spec.choose_spec.2.2.2.1
    (standsOn_genusBelt hA hι hs hI b w) v) (fun z => exists_congr fun i => ?_)
      fun z => exists_congr fun i => ?_
  · exact iff_of_eq (congrArg (fun c => z ∈ c) ((congrArg connectedComponent
      (congrArg (surfaceEquiv _) hv)).trans (connectedComponent_eq
        ((surfaceEquiv _).continuous.image_connectedComponent_subset _
          ⟨_, InPlace.mem_connectedComponent hconn (hP false) (hP i), rfl⟩))))
  · exact iff_of_eq (congrArg (fun c => z ∈ c) ((congrArg connectedComponent
      ((behindMap_surfaceEquiv a _ _).trans (congrArg (surfaceEquiv _) hw))).trans
        (connectedComponent_eq ((surfaceEquiv _).continuous.image_connectedComponent_subset _
          ⟨_, InPlace.mem_connectedComponent hconn (hQ false) (hQ i), rfl⟩))))

/-- **Squares over a loop and an edge which do not meet.** -/
theorem hasLeadingSquares_loopEdgeApart :
    HasLeadingSquares (builtModel hA) (builtPieces hI hι H cover exists_translate natural) 3
      (fun _ => 0) fun i => if i then 2 else 1 := by
  intro hs hl P Q hP hQ
  obtain ⟨a, b, c, hs, rfl⟩ : ∃ a b c l, hs = a :: b :: c :: l := by
    match hs, hl with
    | a :: b :: c :: l, _ => exact ⟨a, b, c, l, rfl⟩
  obtain ⟨v, hv⟩ := hP false
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hQ false
  obtain ⟨_, ⟨_, ⟨w', rfl⟩, rfl⟩, hw'⟩ := hQ true
  have hconn := preconnectedSpace_componentValue hI hA
  refine HasSquareOver.congr (hasSquareOver_genus_behind a (.join b c hs)
    (joinBelt_spec hI hA b c hs).choose_spec.choose_spec.2.2.2.1
    (standsOn_joinBelt hA hs hI b c w w') v) (fun z => exists_congr fun i => ?_)
      fun z => exists_congr fun i => ?_
  · exact iff_of_eq (congrArg (fun c => z ∈ c) ((congrArg connectedComponent
      (congrArg (surfaceEquiv _) hv)).trans (connectedComponent_eq
        ((surfaceEquiv _).continuous.image_connectedComponent_subset _
          ⟨_, InPlace.mem_connectedComponent hconn (hP false) (hP i), rfl⟩))))
  · cases i
    · exact iff_of_eq (congrArg (fun q => z ∈ connectedComponent q)
        ((behindMap_surfaceEquiv a _ _).trans (congrArg (surfaceEquiv _) hw)))
    · exact iff_of_eq (congrArg (fun q => z ∈ connectedComponent q)
        ((behindMap_surfaceEquiv a _ _).trans (congrArg (surfaceEquiv _) hw')))

end BordismPresentation.StandardPiece
