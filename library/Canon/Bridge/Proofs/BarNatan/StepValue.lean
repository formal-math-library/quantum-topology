import Canon.Bridge.Proofs.BarNatan.BigonSides
import Canon.Bridge.Proofs.BarNatan.IsotopyValue
import Canon.Bridge.Proofs.BarNatan.Twist
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.StepHomotopy

/-!
# The value of a shown step, up to the twists of the ends

Whatever reading of a step between codes is taken, its map differs from the value of a cobordism
that shows the step by the twists at the two ends: by where the colours of the reading differ
from those of the frames.  A reading whose map is the value has this property when its map
commutes with the twists of corresponding labellings.

## Main results

* `Canon.LinkHomology.DressedStep.IsKobMap.eq`, `colourTwist_mul_self`;
* `Knot.MovieStep.HasTwistedValue`, with `.of_isStepValue` and `.of_isShownBy`.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology

open Canon.BarNatan

variable {D D' : LinkDiagram} {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
  {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar}

/-- The formal maps of a dressed step have one class. -/
theorem DressedStep.IsKobMap.eq {μ : DressedStep D D'} {g g' : _} (h : μ.IsKobMap hD hD' g)
    (h' : μ.IsKobMap hD hD' g') : g = g' := by
  obtain ⟨_, _, φ, χ, ψ, hφ, hχ, hψ, rfl⟩ := h
  obtain ⟨_, _, φ', χ', ψ', hφ', hχ', hψ', rfl⟩ := h'
  simp only [Functor.map_comp]
  rw [toKobUpToSign_map_eq (.inl (hφ.nonempty_homotopy hφ')),
    toKobUpToSign_map_eq (.inl (hχ.nonempty_homotopy hχ')),
    toKobUpToSign_map_eq (.inl (hψ.nonempty_homotopy hψ'))]

variable (hD)

/-- The class of the twist by where two left colourings differ. -/
def colourTwist {c e : MarkedPoint D.toUnorientedDiagram → Bool} (hc : D.IsLeftColouring c)
    (he : D.IsLeftColouring e) :=
  (toKobUpToSign ℤ).map (twistHom hD _ (hc.isPieceLabelling he))

theorem colourTwist_congr {c e e' : MarkedPoint D.toUnorientedDiagram → Bool}
    (hc : D.IsLeftColouring c) (he : D.IsLeftColouring e) (he' : D.IsLeftColouring e')
        (h : e = e') :
    colourTwist hD hc he = colourTwist hD hc he' := by
  subst h; rfl

/-- A twist is its own inverse. -/
theorem colourTwist_mul_self {c e : MarkedPoint D.toUnorientedDiagram → Bool}
    (hc : D.IsLeftColouring c) (he : D.IsLeftColouring e) :
    colourTwist hD hc he ≫ colourTwist hD hc he = 𝟙 _ := by
  have hδ := hc.isPieceLabelling he
  have h : D.IsPieceLabelling fun p => (c p ^^ e p) ^^ (c p ^^ e p) := by
    simp only [Bool.xor_self]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  rw [colourTwist, ← Functor.map_comp, twistHom_comp hD hδ hδ h]
  simp only [Bool.xor_self, twistHom_false, CategoryTheory.Functor.map_id]

/-- The maps of a dressed step commute with the twists by where colourings differ that agree away
from the change. -/
def DressedStep.IsTwistNatural (μ : DressedStep D D') : Prop :=
  ∀ (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar) (g : _) (c e : _) (c' e' : _)
    (hc : D.IsLeftColouring c) (he : D.IsLeftColouring e) (hc' : D'.IsLeftColouring c')
    (he' : D'.IsLeftColouring e'), μ.IsKobMap hD hD' g → μ.Compat c c' → μ.Compat e e' →
      colourTwist hD hc he ≫ g = g ≫ colourTwist hD' hc' he'

end Canon.LinkHomology

namespace Knot.MovieStep

open Canon Canon.BarNatan Canon.LinkHomology

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F F' : Frame X} {G G' : Frame Y}

/-- Every reading of the step with its points off the bigon has the value of the cobordism, twisted
at the two ends by where its colours differ from those of the frames. -/
def HasTwistedValue (s : MovieStep X Y) (F : Frame X) (G : Frame Y)
    (E : LinkCobordism F.link G.link) : Prop :=
  ∀ (μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)) (g : _) (c : _) (c' : _)
    (hc : (X.1.toLinkDiagram X.2).IsLeftColouring c)
    (hc' : (Y.1.toLinkDiagram Y.2).IsLeftColouring c'),
    μ.Underlies s → μ.HasOuterPoints → μ.Compat c c' →
    μ.IsKobMap F.toDrawing.isPlanar_ofLinkDiagram G.toDrawing.isPlanar_ofLinkDiagram g →
    ∃ v, E.toSlab.IsFormalValue F.toDrawing G.toDrawing v ∧
      g = colourTwist F.toDrawing.isPlanar_ofLinkDiagram hc F.isLeftColouring_leftColour ≫ v ≫
        colourTwist G.toDrawing.isPlanar_ofLinkDiagram hc' G.isLeftColouring_leftColour

variable {E : LinkCobordism F.link G.link}
  {μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)}

/-- A reading whose map is the value has the twisted value. -/
theorem exists_twistedValue_of_isStepValue (hμ : IsStepValue μ F G E) (hn : μ.IsTwistNatural)
    {g : _} {c : _} {c' : _} (hc : (X.1.toLinkDiagram X.2).IsLeftColouring c)
    (hc' : (Y.1.toLinkDiagram Y.2).IsLeftColouring c') (hcc : μ.Compat c c')
    (hg : μ.IsKobMap F.toDrawing.isPlanar_ofLinkDiagram G.toDrawing.isPlanar_ofLinkDiagram g) :
    ∃ v, E.toSlab.IsFormalValue F.toDrawing G.toDrawing v ∧
      g = colourTwist F.toDrawing.isPlanar_ofLinkDiagram hc F.isLeftColouring_leftColour ≫ v ≫
        colourTwist G.toDrawing.isPlanar_ofLinkDiagram hc' G.isLeftColouring_leftColour := by
  obtain ⟨v, he, hv, hE⟩ := hμ
  refine ⟨v, hE, ?_⟩
  rw [hg.eq hv, ← hn _ _ v c _ c' _ hc F.isLeftColouring_leftColour hc'
      G.isLeftColouring_leftColour hv hcc he, ← Category.assoc, colourTwist_mul_self,
    Category.id_comp]

/-- An elementary cobordism between planar isotopies has the twisted value of the one in it. -/
theorem HasTwistedValue.of_isShownBy {s : MovieStep X Y}
    (hR : ∀ (F : Frame X) (G : Frame Y) (E : LinkCobordism F.link G.link),
      s.IsRealizedBy F G E → s.HasTwistedValue F G E)
    (h : s.IsShownBy F G E) : s.HasTwistedValue F G E := by
  obtain ⟨F', G', I, E', I', hi, hE, hi', hiso⟩ := h
  intro ν g c c' hc hc' hν ho hcc hg
  obtain ⟨v, hv, hgv⟩ := hR F' G' E' hE ν g c c' hc hc' hν ho hcc hg
  have hpre := hi.isPlainIsotopy
  have hpost := hi'.isPlainIsotopy
  refine ⟨v, ?_, ?_⟩
  · have := (Knot.LinkCobordism.isFormalValue_stack
      (Knot.LinkCobordism.isFormalValue_stack hpre.isFormalValue hv)
      hpost.isFormalValue).of_isotopic (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab hiso)
    rwa [Category.id_comp, Category.comp_id] at this
  · rwa [colourTwist_congr _ hc F.isLeftColouring_leftColour F'.isLeftColouring_leftColour
        hpre.leftColour_eq.symm,
      colourTwist_congr _ hc' G.isLeftColouring_leftColour G'.isLeftColouring_leftColour
        hpost.leftColour_eq]

end Knot.MovieStep

end
