/-
Handles and necks as loops on a standard surface, and the belts of the standard cells among them.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Cancel.GenusPair
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.RowNecks
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Square
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.TopLift
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.Split
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Separating.NeckSides
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Pieces

/-!
# The belts of the standard handles as loops

The longitude of each handle of a standard component and each of its necks are embedded loops.
The belt of a handle inserted is the loop of the first handle, that of two components joined the
loop of the neck between their handles; the first stands on the first component and the second on
the first two.

## Main definitions

* `BordismPresentation.StandardPiece.handleLoop`, `neckLoop`: the loops.
* `BordismPresentation.StandardPiece.inSecond`: the second of two surfaces beside each other.

## Main results

* `sameCircle_genusBelt`, `sameCircle_joinBelt`: the belts.
* `standsOn_genusBelt`, `standsOn_joinBelt`: their feet.
* `apart_handleLoop_neckLoop`, `apart_handleLoop`: loops apart.
-/

open scoped Manifold ContDiff
open Set Function Topology CategoryTheory Bicategory BordismB
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation.Surgery

open BordismPresentation.Handle

/-- A handle stands on the components of its feet. -/
theorem standsOn_of_isBeltAt {L M : ClosedOrientedManifold 2} {x : L ⟶ M}
    {W : BordismB L M} {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier}
    {γ : C(Circle, M.carrier)} (hx : x = Hom.mk W) (hW : IsBeltAt W d γ) {p : Bool → L.carrier}
    (hp : ∀ i, d i 0 ∈ connectedComponent (p i)) : StandsOn x γ p := by
  obtain ⟨e, h, H, hγ⟩ := hW.exists_pieces
  have foot : ∀ i, Linked x (d i 0) (γ 1) := fun i => ⟨W, hx, by
    have h1 : h (endPoint i, ⟨0, by simp⟩) ∈ connectedComponent (W.outEnd (γ 1)) :=
      have : PreconnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
        isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
      (isPreconnected_range H.continuous).subset_connectedComponent ⟨_, (hγ 1).symm⟩ ⟨_, rfl⟩
    rw [connectedComponent_eq h1, H.apply_end]
    exact H.cylinder.inEnd_mem_connectedComponent (d i 0, 1)⟩
  refine fun z => ⟨fun hz => ?_, fun ⟨i, hi⟩ => Linked.congr (foot i) ?_ mem_connectedComponent⟩
  · by_cases hc : z ∈ connectedComponent (d false 0)
    · exact ⟨false, connectedComponent_eq (hp false) ▸ hc⟩
    · have h1 := connectedComponent_eq ((foot false).mem_rep hx)
      have h2 := hz.mem_rep hx
      rw [h1] at h2
      obtain ⟨j, hj⟩ := H.connectedComponent_inEnd
        (show W.inEnd (d false 0) ∈ connectedComponent (W.inEnd z) from
          connectedComponent_eq h2 ▸ mem_connectedComponent)
        fun hm => hc (connectedComponent_eq hm ▸ mem_connectedComponent)
      exact ⟨j, connectedComponent_eq (hp j) ▸ connectedComponent_eq hj ▸ mem_connectedComponent⟩
  · exact connectedComponent_eq (hp i) ▸ hi

end BordismPresentation.Surgery

namespace BordismPresentation.StandardPiece

open Generation Surgery Model
open TwoBordism Oriented.CobBicat

/-- The second surface inside the closed surface of two. -/
def inSecond {M N P : ClosedOrientedManifold 1} [IsEmpty M.carrier] [IsEmpty P.carrier]
    (S : BordismB M N) (S' : BordismB N P) : C(S'.carrier, (toSurface (glue S S')).carrier) :=
  ⟨fun w => surfaceEquiv _ (glueR S S' w),
    (surfaceEquiv _).continuous.comp (isGluing_glueL_glueR S S').continuous_right⟩

/-- It is an embedding. -/
theorem isEmbedding_inSecond {M N P : ClosedOrientedManifold 1} [IsEmpty M.carrier]
    [IsEmpty P.carrier] (S : BordismB M N) (S' : BordismB N P) :
    IsEmbedding (inSecond S S') :=
  ((inSecond S S').continuous.isClosedEmbedding
    ((surfaceEquiv _).injective.comp (isGluing_glueL_glueR S S').injective_right)).isEmbedding

variable {J : BuildInput} (hA : J.data.IsAnomalyFree) {ι : J.mul.carrier → ℂ}
  (hι : IsStandardPants (J.mul : BordismB (circle.sum circle) circle) ι)

/-- The longitude of a handle of a standard component. -/
def handleLoop (g : ℕ) (i : Fin g) : C(Circle, (componentValue (builtModel hA) g).carrier) :=
  ⟨componentHandle J g i ∘ (isSimpleClosedCurve_handleLongitude hι).choose,
    (isInteriorPiece_componentHandle g i).continuous.comp
      (isSimpleClosedCurve_handleLongitude hι).choose_spec.1.continuous⟩

/-- The neck of a standard component after its first `j` handles. -/
def neckLoop (g : ℕ) (j : Fin (g + 1)) : C(Circle, (componentValue (builtModel hA) g).carrier) :=
  ⟨componentNeckLoop J g j, (isGluing_glueL_glueR _ _).continuous_right.comp
    ((isGluing_glueL_glueR _ _).continuous_left.comp (continuous_rowNeck g j))⟩

/-- The loop goes around the longitude. -/
theorem range_handleLoop (g : ℕ) (i : Fin g) :
    range (handleLoop hA hι g i) = componentLongitude ι g i := by
  refine (range_comp (componentHandle J g i) _).trans ?_
  exact (congrArg (componentHandle J g i '' ·)
    (isSimpleClosedCurve_handleLongitude hι).choose_spec.2).trans
      (Separating.componentLongitude_eq ι i).symm

/-- The longitude is an embedded loop. -/
theorem isEmbedding_handleLoop (g : ℕ) (i : Fin g) : IsEmbedding (handleLoop hA hι g i) := by
  refine ((handleLoop hA hι g i).continuous.isClosedEmbedding fun u v e => ?_).isEmbedding
  have hs := (isSimpleClosedCurve_handleLongitude hι).choose_spec
  have hi : ∀ u, _ := fun u => ((isInteriorPoint_iff_notMem _ _).1
    (isInteriorPoint_handleLongitude hι _ (hs.2.le (mem_range_self u)))).1
  exact hs.1.injective
    (Separating.componentHandle_inj (fun z e' => hi u z e') (fun z e' => hi v z e') e).2

/-- A neck is an embedded loop. -/
theorem isEmbedding_neckLoop (g : ℕ) (j : Fin (g + 1)) : IsEmbedding (neckLoop hA g j) := by
  have key : ∀ (k : ℕ) (j : Fin (k + 1)), Injective (rowNeck J k j) := by
    intro k
    induction k with
    | zero => exact fun j u v e =>
        congrArg Prod.snd ((handlesValue J 0).injective_inCollar e)
    | succ k ih =>
      intro j
      induction j using Fin.cases with
      | zero => exact fun u v e => congrArg Prod.snd ((handlesValue J (k + 1)).injective_inCollar e)
      | succ j => exact (isGluing_glueL_glueR _ _).injective_right.comp (ih j)
  exact ((neckLoop hA g j).continuous.isClosedEmbedding ((isGluing_glueL_glueR _ _).injective_right
    |>.comp ((isGluing_glueL_glueR _ _).injective_left.comp (key g j)))).isEmbedding

variable (hs : List ℕ)

/-- A loop of the first component on the standard surface. -/
abbrev inHead {g : ℕ} (γ : C(Circle, (componentValue (builtModel hA) g).carrier)) :
    C(Circle, (standardSurface (builtModel hA) (g :: hs)).carrier) :=
  (inFirst (componentValue (builtModel hA) g) (closedValue (builtModel hA) hs)).comp γ

/-- A loop of the later components on the standard surface. -/
abbrev inTail (g : ℕ) (γ : C(Circle, (closedValue (builtModel hA) hs).carrier)) :
    C(Circle, (standardSurface (builtModel hA) (g :: hs)).carrier) :=
  (inSecond (componentValue (builtModel hA) g) (closedValue (builtModel hA) hs)).comp γ

/-- A loop of a component as one of the surface which it starts. -/
abbrev inNext (g : ℕ) (γ : C(Circle, (componentValue (builtModel hA) g).carrier)) :
    C(Circle, (closedValue (builtModel hA) (g :: hs)).carrier) :=
  ⟨fun u => glueL (componentValue (builtModel hA) g) (closedValue (builtModel hA) hs) (γ u),
    (isGluing_glueL_glueR _ _).continuous_left.comp γ.continuous⟩

/-- A loop of the later components as one of the surface with one more before them. -/
abbrev inLater (g : ℕ) (γ : C(Circle, (closedValue (builtModel hA) hs).carrier)) :
    C(Circle, (closedValue (builtModel hA) (g :: hs)).carrier) :=
  ⟨fun u => glueR (componentValue (builtModel hA) g) (closedValue (builtModel hA) hs) (γ u),
    (isGluing_glueL_glueR _ _).continuous_right.comp γ.continuous⟩

/-- The loops of a component in the first place keep their images. -/
theorem range_inHead {g : ℕ} (γ : C(Circle, (componentValue (builtModel hA) g).carrier)) :
    range (inHead hA hs γ) =
      inFirst (componentValue (builtModel hA) g) (closedValue (builtModel hA) hs) '' range γ :=
  range_comp (inFirst (componentValue (builtModel hA) g) (closedValue (builtModel hA) hs)) γ

variable (hI : J.IsCircleInput)

include hI in
/-- **The belt of a handle inserted is the longitude of the first handle.** -/
theorem sameCircle_genusBelt (a : ℕ) :
    SameCircle (genusBelt hI hA hι a hs) (inHead hA hs (handleLoop hA hι (a + 1) 0)) := by
  obtain ⟨W, d, -, -, -, he, -, hr⟩ := genusBelt_spec hI hA hι a hs
  refine sameCircle_of_range_eq he
    ((isEmbedding_inFirst _ _).comp (isEmbedding_handleLoop hA hι _ _)) ?_
  rw [hr, range_inHead, range_handleLoop]
  exact (image_comp _ _ _).symm

include hI in
/-- **The belt of two components joined is the neck between their handles.** -/
theorem sameCircle_joinBelt (a b : ℕ) :
    SameCircle (joinBelt hI hA a b hs) (inHead hA hs (neckLoop hA (b + a) ⟨a, by omega⟩)) := by
  obtain ⟨W, d, -, -, -, he, -, -, hr⟩ := joinBelt_spec hI hA a b hs
  refine CrossingPair.sameCircle_of_isotopic he
    ((isEmbedding_inFirst _ _).comp (isEmbedding_neckLoop hA _ _)) ?_
  rw [range_inHead,
    show range (neckLoop hA (b + a) ⟨a, by omega⟩) = componentNeck J a b from
      range_componentNeckLoop a b]
  exact (congrArg (Surface.IsotopicWithCompactSupport _) (image_comp (surfaceEquiv
    (glue (componentValue (builtModel hA) (b + a)) (closedValue (builtModel hA) hs)))
      (glueL (componentValue (builtModel hA) (b + a)) (closedValue (builtModel hA) hs)) _)).mpr hr

include hI in
/-- A point of a component lies in the component of any other. -/
theorem mem_connectedComponent_inFirst {g : ℕ}
    (w w' : (componentValue (builtModel hA) g).carrier) :
    inFirst (componentValue (builtModel hA) g) (closedValue (builtModel hA) hs) w ∈
      connectedComponent (inFirst (componentValue (builtModel hA) g)
        (closedValue (builtModel hA) hs) w') :=
  have := preconnectedSpace_componentValue hI hA g
  (isPreconnected_range (inFirst _ _).continuous).subset_connectedComponent ⟨w', rfl⟩ ⟨w, rfl⟩

include hI in
/-- **A handle inserted stands on the first component.** -/
theorem standsOn_genusBelt (a : ℕ) (w : (componentValue (builtModel hA) a).carrier) :
    StandsOn (Cell.cls (builtModel hA) (.genus a hs)) (genusBelt hI hA hι a hs) fun _ =>
      inFirst (componentValue (builtModel hA) a) (closedValue (builtModel hA) hs) w := by
  obtain ⟨W, d, hx, -, hW, -, hd, -⟩ := genusBelt_spec hI hA hι a hs
  refine standsOn_of_isBeltAt hx hW fun i => ?_
  obtain ⟨v, hv⟩ := hd i
  exact (congrArg (· ∈ connectedComponent _) hv).mpr (mem_connectedComponent_inFirst hA hs hI v w)

include hI in
/-- **Two components joined stand on them.** -/
theorem standsOn_joinBelt (a b : ℕ) (w : (componentValue (builtModel hA) a).carrier)
    (w' : (componentValue (builtModel hA) b).carrier) :
    StandsOn (Cell.cls (builtModel hA) (.join a b hs)) (joinBelt hI hA a b hs) fun i =>
      bif i then inSecond (componentValue (builtModel hA) a)
          (closedValue (builtModel hA) (b :: hs))
          (glueL (componentValue (builtModel hA) b) (closedValue (builtModel hA) hs) w')
        else inFirst (componentValue (builtModel hA) a)
          (closedValue (builtModel hA) (b :: hs)) w := by
  obtain ⟨W, d, hx, -, hW, -, ⟨v, hv⟩, ⟨v', hv'⟩, -⟩ := joinBelt_spec hI hA a b hs
  refine standsOn_of_isBeltAt hx hW fun i => ?_
  cases i
  · exact (congrArg (· ∈ connectedComponent _) hv).mpr
      (mem_connectedComponent_inFirst hA (b :: hs) hI v w)
  · have := preconnectedSpace_componentValue hI hA b
    exact (congrArg (· ∈ connectedComponent _) hv').mpr ((isPreconnected_range
      ((inSecond _ _).continuous.comp (isGluing_glueL_glueR _ _).continuous_left))
        |>.subset_connectedComponent ⟨w', rfl⟩ ⟨v', rfl⟩)

/-- Different longitudes are apart. -/
theorem apart_handleLoop {g : ℕ} {i j : Fin g} (hij : i ≠ j) :
    Apart (some (inHead hA hs (handleLoop hA hι g i)))
      (some (inHead hA hs (handleLoop hA hι g j))) := by
  rintro a ⟨⟩ b ⟨⟩
  refine ⟨_, _, .refl _, .refl _, (isEmbedding_inFirst _ _).comp (isEmbedding_handleLoop hA hι _ _),
    (isEmbedding_inFirst _ _).comp (isEmbedding_handleLoop hA hι _ _), ?_⟩
  rw [range_inHead, range_inHead]
  refine disjoint_image_of_injective (isEmbedding_inFirst _ _).injective ?_
  rw [range_handleLoop, range_handleLoop,
    Separating.componentLongitude_eq, Separating.componentLongitude_eq]
  exact Separating.disjoint_componentHandle hij (isInteriorPoint_handleLongitude hι)
    (isInteriorPoint_handleLongitude hι)

/-- A longitude and a neck are apart. -/
theorem apart_handleLoop_neckLoop (a b : ℕ) (i : Fin (b + a)) :
    Apart (some (inHead hA hs (handleLoop hA hι (b + a) i)))
      (some (inHead hA hs (neckLoop hA (b + a) ⟨a, by omega⟩))) := by
  rintro x ⟨⟩ y ⟨⟩
  refine ⟨_, _, .refl _, .refl _, (isEmbedding_inFirst _ _).comp (isEmbedding_handleLoop hA hι _ _),
    (isEmbedding_inFirst _ _).comp (isEmbedding_neckLoop hA _ _), ?_⟩
  rw [range_inHead, range_inHead]
  refine disjoint_image_of_injective (isEmbedding_inFirst _ _).injective ?_
  rw [range_handleLoop,
    Separating.componentLongitude_eq,
    show range (neckLoop hA (b + a) ⟨a, by omega⟩) = componentNeck J a b from
      range_componentNeckLoop a b]
  exact disjoint_componentNeck (isInteriorPoint_handleLongitude hι)

end BordismPresentation.StandardPiece
