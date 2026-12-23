/-
Functoriality up to sign from the values of single steps.
-/
import Canon.BarNatan.MovieMap.Proofs.Consequences
import Canon.Bridge.Proofs.BarNatan.DrawnValue
import Canon.Bridge.Proofs.BarNatan.StateCircles
import Canon.Bridge.Proofs.Knot.Movie.Frame

/-!
# The descent of the maps of movies to cobordisms

Suppose that the bracket of a record with a frame is identified with the bracket of the drawn
code in such a way that every step shown by a cobordism has, through these identifications, the
formal value of that cobordism.  Then every movie has the value of the cobordism that it
presents, so its class depends only on the isotopy class and respects identities and stacks.

## Main results

* `BarNatan.StepValues`: the hypothesis on single steps.
* `BarNatan.StepValues.movie`: its consequence for movies.
* `BarNatan.StepValues.isFunctorialUpToSign`, `BarNatan.StepValues.map_eq_id`,
  `BarNatan.StepValues.map_eq_comp`: the clauses of the theorem.
-/

open CategoryTheory
open Canon.BarNatan (KobUpToSign toKobUpToSign)

namespace BarNatan

/-- The object of `Kob/±h(∅)` over the undotted category of the bracket of a record. -/
noncomputable abbrev bracketClass
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
    (X : OrientedTangleDiagram []) : KobUpToSign ℤ :=
  (toKobUpToSign ℤ).obj
    (komToUndotted.obj ((toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X))))

/-- The object of `Kob/±h(∅)` of the drawing of a frame. -/
noncomputable abbrev frameClass (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode) :
    KobUpToSign ℤ :=
  (toKobUpToSign ℤ).obj
    ((Canon.VirtualTangleDiagram.ofLinkDiagram (X.toCode.1.toLinkDiagram X.toCode.2)).bracket ℤ
      F.toDrawing.isPlanar_ofLinkDiagram)

/-- Identifications of the brackets of records with those of their drawings through which every
shown step has the value of its cobordism. -/
structure StepValues
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)) where
  /-- The identification at a record with a frame. -/
  iso : ∀ (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode),
    bracketClass so X ≅ frameClass X F
  /-- A shown step has the value of the cobordism that shows it. -/
  step : ∀ {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) (F : Knot.Frame X.toCode)
    (G : Knot.Frame Y.toCode) (E : Knot.LinkCobordism F.link G.link),
    σ.toKnot.IsShownBy F G E → ∃ g, E.toSlab.IsFormalValue F.toDrawing G.toDrawing g ∧
      (toKobUpToSign ℤ).map (komToUndotted.map (σ.map (so X) (so Y))) =
        (iso X F).hom ≫ g ≫ (iso Y G).inv

namespace StepValues

variable {so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)}
  (V : StepValues so)

/-- A movie has the value of the cobordism that it presents. -/
theorem movie : ∀ {X Y : OrientedTangleDiagram []} (m : Movie X Y) (F : Knot.Frame X.toCode)
    (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)) (G : Knot.Frame Y.toCode)
    (S : Knot.LinkCobordism F.link G.link), m.toKnot.Represents F J G S →
      ∃ g, S.toSlab.IsFormalValue F.toDrawing G.toDrawing g ∧
        (toKobUpToSign ℤ).map (komToUndotted.map (m.map so)) =
          (V.iso X F).hom ≫ g ≫ (V.iso Y G).inv
  | _, _, @Quiver.Path.nil _ movieQuiver _, F, J, G, S, h => by
    obtain ⟨-, rfl, hS⟩ := (Knot.Movie.represents_nil F G J S).1 h
    refine ⟨𝟙 _, (Canon.LinkCobordism.IsFormalValue.of_isCylinder
      (Knot.LinkCobordism.isCylinder_toSlab F.link) F.toDrawing).of_isotopic
      (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab hS), ?_⟩
    simp [Movie.map]
  | _, _, @Quiver.Path.cons _ movieQuiver _ _ _ (@Quiver.Path.nil _ movieQuiver _) σ,
      F, J, G, S, h => by
    obtain ⟨g, hg, he⟩ := V.step σ F G S ((Knot.Movie.represents_single _ F J G S).1 h).2
    refine ⟨g, hg, ?_⟩
    rw [← he]
    simp [Movie.map]
  | _, _, @Quiver.Path.cons _ movieQuiver _ _ _ (@Quiver.Path.cons _ movieQuiver _ _ _ m σ') σ,
      F, J, G, S, h => by
    obtain ⟨J', H, S₁, E, -, h₁, hE, hS⟩ :=
      (Knot.Movie.represents_snoc_snoc _ _ _ F J G S).1 h
    obtain ⟨g₁, hg₁, he₁⟩ := movie (@Quiver.Path.cons _ movieQuiver _ _ _ m σ') F J' H S₁ h₁
    obtain ⟨g₂, hg₂, he₂⟩ := V.step σ H G E hE
    refine ⟨g₁ ≫ g₂, (Knot.LinkCobordism.isFormalValue_stack hg₁ hg₂).of_isotopic
      (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab hS), ?_⟩
    rw [Movie.map, Functor.map_comp, Functor.map_comp, he₁, he₂]
    simp

include V in
/-- Movies of isotopic cobordisms have one class. -/
theorem isFunctorialUpToSign : IsFunctorialUpToSign so := by
  intro X Y F₀ F₁ S S' m m' J J' hS hm hm'
  obtain ⟨g, hg, he⟩ := V.movie m F₀ J F₁ S hm
  obtain ⟨g', hg', he'⟩ := V.movie m' F₀ J' F₁ S' hm'
  rw [projectivization_map_eq_iff, he, he', hg.eq
    (hg'.of_isotopic (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab hS))]

/-- Cobordisms of one class in the category are isotopic relative to the boundary in the slab. -/
theorem isIsotopicRelBoundary_of_quot {n₀ n₁ : ℕ}
    {L₀ : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace ℝ (Fin 3)) n₁}
    {S S' : Knot.LinkCobordism L₀ L₁}
    (h : Quot.mk Knot.LinkCobordism.IsotopicB S = Quot.mk _ S') :
    S.toSlab.IsIsotopicRelBoundary S'.toSlab := by
  have he := Quot.eqvGen_exact h
  clear h
  induction he with
  | rel _ _ h => exact Knot.LinkCobordism.isIsotopicRelBoundary_toSlab h
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

include V in
/-- A movie of the product cobordism has the class of the identity. -/
theorem map_eq_id (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode)
    (S : Knot.LinkCobordism F.link F.link) (m : Movie X X)
    (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z))
    (hm : m.toKnot.Represents F J F S)
    (hS : Quot.mk _ S = @CategoryStruct.id Knot.LinkCob _ ⟨F.n, F.link⟩) :
    (Projectivization.functor (KomH (Mat_ (Cob3l 0)))).map
        ((Quotient.functor (Kom.homotopic (Mat_ (Cob3l 0)))).map (m.map so)) = 𝟙 _ := by
  obtain ⟨g, hg, he⟩ := V.movie m F J F S hm
  have hid := (Canon.LinkCobordism.IsFormalValue.of_isCylinder
    (Knot.LinkCobordism.isCylinder_toSlab F.link) F.toDrawing).of_isotopic
    (isIsotopicRelBoundary_of_quot (S' := Knot.LinkCobordism.cylinder F.link) hS)
  rw [← CategoryTheory.Functor.map_id, ← CategoryTheory.Functor.map_id, projectivization_map_eq_iff,
      CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, he, hg.eq hid, Category.id_comp, Iso.hom_inv_id]

include V in
/-- A movie of a stack has the composite class. -/
theorem map_eq_comp (X Y Z : OrientedTangleDiagram []) (F₀ : Knot.Frame X.toCode)
    (F₁ : Knot.Frame Y.toCode) (F₂ : Knot.Frame Z.toCode)
    (S : Knot.LinkCobordism F₀.link F₁.link) (S' : Knot.LinkCobordism F₁.link F₂.link)
    (S'' : Knot.LinkCobordism F₀.link F₂.link) (m : Movie X Y) (m' : Movie Y Z) (m'' : Movie X Z)
    (J J' J'' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z))
    (hm : m.toKnot.Represents F₀ J F₁ S) (hm' : m'.toKnot.Represents F₁ J' F₂ S')
    (hm'' : m''.toKnot.Represents F₀ J'' F₂ S'')
    (hS : Quot.mk _ S'' = @CategoryStruct.comp Knot.LinkCob _ ⟨F₀.n, F₀.link⟩ ⟨F₁.n, F₁.link⟩
      ⟨F₂.n, F₂.link⟩ (Quot.mk _ S) (Quot.mk _ S')) :
    (Projectivization.functor (KomH (Mat_ (Cob3l 0)))).map
        ((Quotient.functor (Kom.homotopic (Mat_ (Cob3l 0)))).map (m''.map so)) =
      (Projectivization.functor (KomH (Mat_ (Cob3l 0)))).map
          ((Quotient.functor (Kom.homotopic (Mat_ (Cob3l 0)))).map (m.map so)) ≫
        (Projectivization.functor (KomH (Mat_ (Cob3l 0)))).map
          ((Quotient.functor (Kom.homotopic (Mat_ (Cob3l 0)))).map (m'.map so)) := by
  obtain ⟨g, hg, he⟩ := V.movie m F₀ J F₁ S hm
  obtain ⟨g', hg', he'⟩ := V.movie m' F₁ J' F₂ S' hm'
  obtain ⟨g'', hg'', he''⟩ := V.movie m'' F₀ J'' F₂ S'' hm''
  have hc := (Knot.LinkCobordism.isFormalValue_stack hg hg').of_isotopic
    (isIsotopicRelBoundary_of_quot (S' := S.stack S') hS)
  rw [← Functor.map_comp, ← Functor.map_comp, projectivization_map_eq_iff, Functor.map_comp,
    Functor.map_comp, he, he', he'', hg''.eq hc]
  simp

end StepValues

end BarNatan
