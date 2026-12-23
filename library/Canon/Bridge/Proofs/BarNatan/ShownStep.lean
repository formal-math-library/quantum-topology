import Canon.Bridge.Proofs.BarNatan.DrawnColour
import Canon.Bridge.Proofs.BarNatan.DrawnValue
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.TheoremFour

/-!
# Values of steps between frames

A step between codes is valued, on a cobordism between the drawings of two frames, by a dressed
step compatible with the colours on the left in the frames.  A planar isotopy swept out by the
identity relabelling has the identity as value and keeps these colours.

## Main results

* `Knot.MovieStep.IsStepValue`, `Knot.MovieStep.isStepValue_of_sweptOut`;
* `Knot.MovieStep.IsPlainIsotopy.isFormalValue`, `Knot.MovieStep.IsPlainIsotopy.leftColour_eq`.
-/

noncomputable section

open CategoryTheory
open scoped Manifold

namespace Canon.LinkHomology

open BarNatan

variable {D D' : LinkDiagram} {L : Link}

/-- Matched drawings of one link have the same colours on the left. -/
theorem windingColour_of_isMatched {V : D.Drawing L} {V' : D'.Drawing L} (M : D.Relabelling D')
    (hM : V.IsMatched V' M.crossing M.circle) (p : MarkedPoint D.toUnorientedDiagram) :
    windingColour ⟨L, D', V'⟩ (M.point p) = windingColour ⟨L, D, V⟩ p :=
  MovieStep.IsSweptOut.compat_windingColour (step := .relabel M) (T := LinkCobordism.product L)
    (V := V) (V' := V')
    (LinkCobordism.isPlanarIsotopyPiece_of_forall_isSliceAt zero_le_one
      (fun _ hτ => LinkCobordism.isSliceAt_product L hτ)
      (fun c => by simp only [LinkDiagram.Drawing.crossingPoint, hM.1 c true]) hM.2)
    zero_lt_one subset_rfl (LinkCobordism.isSliceAt_product L ⟨le_rfl, zero_le_one⟩)
    (LinkCobordism.isSliceAt_product L ⟨zero_le_one, le_rfl⟩) p

end Canon.LinkHomology

namespace Knot.MovieStep

open Canon Canon.BarNatan Canon.LinkHomology

variable {X Y : Σ P : Diagram.PD, P.Orientation}

/-- A planar isotopy that is swept out by the identity relabelling. -/
def IsPlainIsotopy (F F' : Frame X) (I : LinkCobordism F.link F'.link) : Prop :=
  ∃ T, I.toSlab.IsIsotopicRelBoundary T ∧
    T.IsPlanarIsotopyPiece 0 1 F.toDrawing F'.toDrawing
      (identityRelabelling (X.1.toLinkDiagram X.2))

/-- The value of a cobordism between the frames is the map of the dressed step, whose two
colourings on the left in the frames agree away from the change. -/
def IsStepValue (μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)) (F : Frame X)
    (G : Frame Y) (E : LinkCobordism F.link G.link) : Prop :=
  ∃ g, μ.Compat F.leftColour G.leftColour ∧
    μ.IsKobMap F.toDrawing.isPlanar_ofLinkDiagram G.toDrawing.isPlanar_ofLinkDiagram g ∧
    E.toSlab.IsFormalValue F.toDrawing G.toDrawing g

variable {F F' : Frame X} {G : Frame Y}

/-- A step swept out between drawings matched with those of the frames is the value. -/
theorem isStepValue_of_sweptOut {E : LinkCobordism F.link G.link}
    {T : Canon.LinkCobordism F.link.toPeriodOne G.link.toPeriodOne}
    (hT : E.toSlab.IsIsotopicRelBoundary T)
    (μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))
    (V : μ.source.Drawing F.link.toPeriodOne) (V' : μ.target.Drawing G.link.toPeriodOne)
    (h₀ : F.toDrawing.IsMatched V μ.pre.crossing μ.pre.circle)
    (h₁ : V'.IsMatched G.toDrawing μ.post.crossing μ.post.circle)
    (hw : μ.step.IsSweptOut T 0 1 V V') : IsStepValue μ F G E := by
  obtain ⟨φ, hφ⟩ := exists_isFormalStepMap_relabel ℤ F.toDrawing.isPlanar_ofLinkDiagram
    V.isPlanar_ofLinkDiagram μ.pre
  obtain ⟨ψ, hψ⟩ := exists_isFormalStepMap_relabel ℤ V'.isPlanar_ofLinkDiagram
    G.toDrawing.isPlanar_ofLinkDiagram μ.post
  obtain ⟨χ, hχ⟩ :=
    μ.step.exists_isFormalStepMap ℤ V.isPlanar_ofLinkDiagram V'.isPlanar_ofLinkDiagram
  refine ⟨(toKobUpToSign ℤ).map (φ ≫ χ ≫ ψ),
    ⟨windingColour ⟨_, μ.source, V⟩, windingColour ⟨_, μ.target, V'⟩,
      windingColour_of_isMatched μ.pre h₀,
      hw.compat_windingColour zero_lt_one subset_rfl T.slice_zero T.slice_one,
      windingColour_of_isMatched μ.post h₁⟩,
    ⟨V.isPlanar_ofLinkDiagram, V'.isPlanar_ofLinkDiagram, φ, χ, ψ, hφ, hχ, hψ, rfl⟩, ?_⟩
  rw [Functor.map_comp, Functor.map_comp]
  exact Knot.LinkCobordism.isFormalValue_changeDrawings
    (Canon.LinkCobordism.IsFormalValue.of_step hT μ.step hw hχ) μ.pre h₀ μ.post h₁ hφ hψ

/-- The value of a plain isotopy is the identity. -/
theorem IsPlainIsotopy.isFormalValue {I : LinkCobordism F.link F'.link}
    (h : IsPlainIsotopy F F' I) : I.toSlab.IsFormalValue F.toDrawing F'.toDrawing (𝟙 _) := by
  obtain ⟨T, hT, hw⟩ := h
  obtain ⟨χ, hχ⟩ := exists_isFormalStepMap_relabel ℤ F.toDrawing.isPlanar_ofLinkDiagram
    F'.toDrawing.isPlanar_ofLinkDiagram (identityRelabelling (X.1.toLinkDiagram X.2))
  have := Canon.LinkCobordism.IsFormalValue.of_step (V := F.toDrawing)
    (V' := F'.toDrawing) hT (.relabel (identityRelabelling (X.1.toLinkDiagram X.2))) hw hχ
  rwa [eq_id_of_isFormalStepMap_relabel _ rfl rfl hχ, CategoryTheory.Functor.map_id] at this

/-- The colours on the left do not change along a plain isotopy. -/
theorem IsPlainIsotopy.leftColour_eq {I : LinkCobordism F.link F'.link}
    (h : IsPlainIsotopy F F' I) : F'.leftColour = F.leftColour := by
  obtain ⟨T, -, hw⟩ := h
  funext p
  have := MovieStep.IsSweptOut.compat_windingColour
      (step := .relabel (identityRelabelling (X.1.toLinkDiagram X.2))) (V := F.toDrawing)
    (V' := F'.toDrawing) hw zero_lt_one subset_rfl T.slice_zero T.slice_one
  rcases p with ⟨c, j⟩ | i
  · exact this (.inl (c, j))
  · exact this (.inr i)

end Knot.MovieStep

end
