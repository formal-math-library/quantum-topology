import Canon.Bridge.Proofs.KhovanovRozansky.MovieExistence
import Canon.Bridge.Proofs.KhovanovRozansky.Objects
import Canon.Bridge.Proofs.KhovanovRozansky.StepClass
import Canon.KhovanovRozansky.CobordismMap

/-!
# From maps of steps to the maps of cobordisms

If, after isomorphisms between the two homologies of each diagram, the morphism of every shown
step is a map of that step, then the morphism of every cobordism between two frames is its map
`C(S)`, and the functor with the isomorphisms of frames is the one of the theorem.

## Main results

* `KhovanovRozansky.isMovieMap_conj_frameClass`;
* `KhovanovRozansky.exists_functor_of_isStepMap`.
-/

noncomputable section

open scoped Manifold
open CategoryTheory GradedModule

namespace KhovanovRozansky

open Canon.LinkHomology.KhovanovRozansky (homologyObj)

variable {n : ℕ} (hn : 0 < n)
  (κ : ∀ X : Σ P : Diagram.PD, P.Orientation,
    homologyObj n (X.1.toLinkDiagram X.2) ≅ homologyObject n X)
  (hstep : ∀ {X Y : Σ P : Diagram.PD, P.Orientation} (s : Knot.MovieStep X Y)
    (F : Knot.Frame X) (G : Knot.Frame Y) (E : Knot.LinkCobordism F.link G.link),
    s.IsShownBy F G E → IsStepMap n s ((κ X).inv ≫ frameClass hn F G E ≫ (κ Y).hom))

include hstep in
/-- The morphism of a presented cobordism is a map of its movie. -/
theorem isMovieMap_conj_frameClass {X Y : Σ P : Diagram.PD, P.Orientation} {F : Knot.Frame X}
    {G : Knot.Frame Y} {m : Knot.Movie X Y}
    {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)}
    {S : Knot.LinkCobordism F.link G.link} (h : m.Represents F J G S) :
    IsMovieMap n m ((κ X).inv ≫ frameClass hn F G S ≫ (κ Y).hom) :=
  frameClass_induction_of_represents hn
    (fun {X Y} m f => IsMovieMap n m ((κ X).inv ≫ f ≫ (κ Y).hom))
    (fun X => by simp [IsMovieMap])
    (fun s F G E h => ⟨𝟙 _, _, rfl, hstep s F G E h, (Category.id_comp _).symm⟩)
    (fun m s f G H E hm h => ⟨_, _, hm, hstep s G H E h, by simp only [Category.assoc,
      Iso.hom_inv_id_assoc]⟩)
    h

include hstep in
/-- The functor of link homology, with the isomorphisms of frames, has the maps of cobordisms as
morphisms and the shifts of the degrees. -/
theorem exists_functor_of_isStepMap (hκ : ∀ X, ProjCat.HasDegree (κ X).hom 0) :
    ∃ (F : Knot.LinkCob ⥤ ProjCat.{0} ℚ (ℤ × ℤ))
      (e : ∀ (X : Σ P : Diagram.PD, P.Orientation) (G : Knot.Frame X),
        F.obj ⟨G.n, G.link⟩ ≅ homologyObject n X),
      (∀ (X : Knot.LinkCob) (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o X.2 →
        ∃ e' : F.obj X ≅ (fun p : ℤ × ℤ => ModuleCat.of ℚ (linkHomology n D o p.1 p.2)),
          ProjCat.HasDegree e'.hom 0) ∧
      (∀ (X : Σ P : Diagram.PD, P.Orientation) (G : Knot.Frame X),
        ProjCat.HasDegree (e X G).hom 0) ∧
      (∀ (X Y : Σ P : Diagram.PD, P.Orientation) (F₀ : Knot.Frame X) (F₁ : Knot.Frame Y)
          (S : Knot.LinkCobordism F₀.link F₁.link),
        ∃ φ : homologyObject n X ⟶ homologyObject n Y,
          IsCobordismMap n F₀ F₁ S φ ∧
          F.map (X := ⟨F₀.n, F₀.link⟩) (Y := ⟨F₁.n, F₁.link⟩) (Quot.mk _ S) =
            (e X F₀).hom ≫ φ ≫ (e Y F₁).inv) ∧
      ∀ (X Y : Knot.LinkCob) (S : Knot.LinkCobordism X.2 Y.2),
        ProjCat.HasDegree (F.map (X := X) (Y := Y) (Quot.mk _ S))
          (0, (1 - (n : ℤ)) * AlgebraicTopology.eulerCharacteristic S.surface) := by
  refine ⟨functor hn,
    fun X G => drawingIso hn (X := ⟨G.n, G.link⟩) G.toDrawing ≪≫ κ X,
    fun _ _ _ h => exists_iso_linkHomology hn h, fun X G => ?_, fun X Y F₀ F₁ S => ?_,
    fun _ _ S => hasDegree_functor_map hn S⟩
  · have h := (hasDegree_drawingIso hn (X := ⟨G.n, G.link⟩) G.toDrawing).comp (hκ X)
    rw [add_zero] at h
    exact h
  · refine ⟨(κ X).inv ≫ frameClass hn F₀ F₁ S ≫ (κ Y).hom,
      ⟨Knot.Movie.exists_represents F₀ F₁ S,
        fun z J hz => isMovieMap_conj_frameClass hn κ hstep hz⟩,
      (functor_map_eq_frameClass hn F₀ F₁ S).trans ?_⟩
    simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc, Iso.hom_inv_id_assoc]

end KhovanovRozansky

end
