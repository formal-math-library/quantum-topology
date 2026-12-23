import Canon.Bridge.Proofs.BarNatan.StepData
import Canon.Bridge.Proofs.Knot.Movie.Isotopy
import Canon.Bridge.Proofs.Knot.Movie.PlanarRefl
import Canon.Bridge.Proofs.KhovanovRozansky.Functor

/-!
# The morphisms of presented cobordisms

Between two frames of movies the translation of a cobordism has one morphism in homology up to
units.  A planar isotopy has the identity, so a shown step has the morphism of one of its
elementary cobordisms, and a stack has the composite.

## Main results

* `KhovanovRozansky.frameClass`: the morphism of a cobordism between two frames.
* `KhovanovRozansky.frameClass_stack`: stacks go to composites.
* `KhovanovRozansky.frameClass_eq_id_of_isPlanarIsotopy`,
  `KhovanovRozansky.exists_frameClass_eq_of_isShownBy`: planar isotopies and shown steps.
* `KhovanovRozansky.IsDressedClass`, `KhovanovRozansky.isDressedClass_frameClass`: morphisms of
  dressed steps.
* `KhovanovRozansky.frameClass_induction_of_represents`: induction along presenting movies.
* `KhovanovRozansky.functor_map_eq_frameClass`: the functor in terms of frames.
-/

noncomputable section

open scoped Manifold
open CategoryTheory GradedModule

namespace KhovanovRozansky

open Canon.LinkHomology.KhovanovRozansky

variable {n : ℕ} (hn : 0 < n) {X Y Z : Σ P : Diagram.PD, P.Orientation}
  {F : Knot.Frame X} {G : Knot.Frame Y} {H : Knot.Frame Z}

/-- The morphism in homology of a cobordism between two frames, from the translated code of the
first to that of the second. -/
def frameClass (F : Knot.Frame X) (G : Knot.Frame Y) (S : Knot.LinkCobordism F.link G.link) :
    homologyObj n (X.1.toLinkDiagram X.2) ⟶ homologyObj n (Y.1.toLinkDiagram Y.2) :=
  cobordismClass hn S.toSlab F.toDrawing G.toDrawing

/-- Isotopic cobordisms between frames have one morphism. -/
theorem frameClass_congr {S S' : Knot.LinkCobordism F.link G.link} (h : S.IsotopicB S') :
    frameClass hn F G S = frameClass hn F G S' :=
  cobordismClass_congr hn (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab h) _ _

/-- The morphism of a stack is the composite. -/
theorem frameClass_stack (S : Knot.LinkCobordism F.link G.link)
    (S' : Knot.LinkCobordism G.link H.link) :
    frameClass hn F H (S.stack S') = frameClass hn F G S ≫ frameClass hn G H S' :=
  cobordismClass_composite hn (Knot.LinkCobordism.isComposite_toSlab S S') _ _ _

/-- The morphism of a planar isotopy is the identity. -/
theorem frameClass_eq_id_of_isPlanarIsotopy {G : Knot.Frame X}
    {I : Knot.LinkCobordism F.link G.link} (h : Knot.IsPlanarIsotopy F G I) :
    frameClass hn F G I = 𝟙 (homologyObj n (X.1.toLinkDiagram X.2)) := by
  obtain ⟨M, hM, hdart, hloop, -, -⟩ := Knot.IsIsotopyStep.exists_relabelling h
  refine cobordismClass_eq_id_of_planar hn (.refl _) (M := M) (Equiv.ext fun c => ?_)
    (Equiv.ext fun k => (hloop k k).1 rfl) hM
  exact (congrArg Prod.fst ((hdart (c, 0) (c, 0)).1 rfl)).symm

/-- The morphism of a shown step is that of one of its elementary cobordisms. -/
theorem exists_frameClass_eq_of_isShownBy {s : Knot.MovieStep X Y}
    {E : Knot.LinkCobordism F.link G.link} (h : s.IsShownBy F G E) :
    ∃ (F' : Knot.Frame X) (G' : Knot.Frame Y) (E' : Knot.LinkCobordism F'.link G'.link),
      s.IsRealizedBy F' G' E' ∧ frameClass hn F G E = frameClass hn F' G' E' := by
  obtain ⟨F', G', I, E', I', hI, hE', hI', he⟩ := h
  refine ⟨F', G', E', hE', ?_⟩
  rw [frameClass_congr hn he, frameClass_stack, frameClass_stack,
    frameClass_eq_id_of_isPlanarIsotopy hn hI, frameClass_eq_id_of_isPlanarIsotopy hn hI',
    Category.id_comp, Category.comp_id]

/-- The morphism is, for some dressed step underlying `s`, the composite of the classes of any maps
of the relabelling before, of the step and of the relabelling after. -/
def IsDressedClass (s : Knot.MovieStep X Y)
    (f : homologyObj n (X.1.toLinkDiagram X.2) ⟶ homologyObj n (Y.1.toLinkDiagram Y.2)) : Prop :=
  ∃ μ : Canon.LinkHomology.DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2),
    μ.Underlies s ∧ ∀ ρ₀ χ ρ₁, IsStepMap n (.relabel μ.pre) ρ₀ → IsStepMap n μ.step χ →
      IsStepMap n (.relabel μ.post) ρ₁ →
      f = ρ₀.toProjHom ≫ χ.toProjHom ≫ ρ₁.toProjHom

/-- A cobordism between frames that is swept out, up to isotopy, by a dressed step between
drawings matched with those of the frames has the class of that step. -/
theorem isDressedClass_frameClass {s : Knot.MovieStep X Y} {E : Knot.LinkCobordism F.link G.link}
    (μ : Canon.LinkHomology.DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))
    (hμ : μ.Underlies s) {W₀ : μ.source.Drawing F.link.toPeriodOne}
    {W₁ : μ.target.Drawing G.link.toPeriodOne}
    (h₀ : F.toDrawing.IsMatched W₀ μ.pre.crossing μ.pre.circle)
    (h₁ : W₁.IsMatched G.toDrawing μ.post.crossing μ.post.circle)
    {T : Canon.LinkCobordism F.link.toPeriodOne G.link.toPeriodOne}
    (hT : E.toSlab.IsIsotopicRelBoundary T) (hstep : μ.step.IsSweptOut T 0 1 W₀ W₁) :
    IsDressedClass s (frameClass hn F G E) :=
  ⟨μ, hμ, fun _ _ _ hρ₀ hχ hρ₁ =>
    cobordismClass_eq_of_matched_sweptOut hn hT h₀ h₁ hstep hχ hρ₀ hρ₁⟩

/-- What holds of the morphisms of shown steps and is kept on adding a shown step holds of the
morphism of every presented cobordism. -/
theorem frameClass_induction_of_represents
    (P : ∀ {X Y : Σ P : Diagram.PD, P.Orientation}, Knot.Movie X Y →
      (homologyObj n (X.1.toLinkDiagram X.2) ⟶ homologyObj n (Y.1.toLinkDiagram Y.2)) → Prop)
    (nil : ∀ (X : Σ P : Diagram.PD, P.Orientation),
      P (Knot.Movie.nil X) (𝟙 (homologyObj n (X.1.toLinkDiagram X.2))))
    (single : ∀ {X Y : Σ P : Diagram.PD, P.Orientation} (s : Knot.MovieStep X Y)
      (F : Knot.Frame X) (G : Knot.Frame Y) (E : Knot.LinkCobordism F.link G.link),
      s.IsShownBy F G E → P ((Knot.Movie.nil X).snoc s) (frameClass hn F G E))
    (snoc : ∀ {X Y Z : Σ P : Diagram.PD, P.Orientation} (m : Knot.Movie X Y)
      (s : Knot.MovieStep Y Z) (f : homologyObj n (X.1.toLinkDiagram X.2) ⟶
        homologyObj n (Y.1.toLinkDiagram Y.2))
      (G : Knot.Frame Y) (H : Knot.Frame Z) (E : Knot.LinkCobordism G.link H.link),
      P m f → s.IsShownBy G H E → P (m.snoc s) (f ≫ frameClass hn G H E))
    {m : Knot.Movie X Y} {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)}
    {S : Knot.LinkCobordism F.link G.link} (h : m.Represents F J G S) :
    P m (frameClass hn F G S) := by
  induction m generalizing J with
  | nil =>
    obtain ⟨-, rfl, hS⟩ := (Knot.Movie.represents_nil _ _ _ _).1 h
    rw [frameClass_congr hn hS, frameClass_eq_id_of_isPlanarIsotopy hn
      (F.isPlanarIsotopy_cylinder_self)]
    exact nil _
  | cons m s ih =>
    cases m with
    | nil => exact single s F G S ((Knot.Movie.represents_single s F J G S).1 h).2
    | cons m s' =>
      obtain ⟨J', G₁, S₁, E, -, h₁, hE, hS⟩ :=
        (Knot.Movie.represents_snoc_snoc m s' s F J G S).1 h
      rw [frameClass_congr hn hS, frameClass_stack]
      exact snoc _ s _ G₁ G E (ih h₁) hE

/-- On the links of two frames the functor is the morphism between the frames, between the
isomorphisms of the frames. -/
theorem functor_map_eq_frameClass (F : Knot.Frame X) (G : Knot.Frame Y)
    (S : Knot.LinkCobordism F.link G.link) :
    (functor hn).map (X := ⟨F.n, F.link⟩) (Y := ⟨G.n, G.link⟩) (Quot.mk _ S) =
      (drawingIso hn (X := ⟨F.n, F.link⟩) F.toDrawing).hom ≫ frameClass hn F G S ≫
        (drawingIso hn (X := ⟨G.n, G.link⟩) G.toDrawing).inv :=
  functor_map_eq hn (X := ⟨F.n, F.link⟩) (Y := ⟨G.n, G.link⟩) F.toDrawing G.toDrawing _

end KhovanovRozansky
