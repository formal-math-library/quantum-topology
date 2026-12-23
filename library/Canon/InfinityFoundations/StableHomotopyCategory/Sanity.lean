import Canon.InfinityFoundations.StableHomotopyCategory
import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.Suspensions
import Canon.Lemmas.InfinityCat.DerivedCategory.IntegerEndomorphisms
import Canon.Lemmas.InfinityCat.DerivedCategory.SingleVertices
import Canon.Lemmas.InfinityCat.NerveHoFunctor
import Canon.Lemmas.InfinityCat.Stable.Additive.IsoEdge
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.CofibreDiagrams
import Canon.Lemmas.InfinityCat.Stable.CornerUnique
import Canon.Lemmas.InfinityCat.Stable.DegenerateSquare
import Canon.Lemmas.InfinityCat.Stable.NerveSuspension
import Canon.Lemmas.InfinityCat.Stable.Octahedron
import Canon.Lemmas.InfinityCat.Stable.PretriangulatedStructure
import Canon.Lemmas.InfinityCat.Stable.ShiftFunctorValues
import Canon.Lemmas.InfinityCat.Stable.Sign.ConnectingSign
import Canon.Lemmas.InfinityCat.Stable.SquareEquivalence
import Canon.Lemmas.InfinityCat.Stable.SuspensionChange
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.InfinityTwo.HoVertex
import Canon.Lemmas.SSet.NerveRectangle
import Canon.Models.NerveCofiberAb
import Canon.Models.NervePushoutSides
import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Tests: suspension and cofibre sequences in the homotopy category

* A functor `S` that is suspension has `S x ≅ w` for every suspension square from `x` to `w`.  In a
  stable ∞-category these functors are the ones that the suspension functors of
  `SSet.AreShiftFunctors` induce, and every functor isomorphic to one of them is one.
* For a section `s` of the upper left corner of a stable ∞-category the functor `e ∘ s` is
  suspension, with exactly one isomorphism that is the identity at the squares of `s`; the transpose
  of a square has the opposite isomorphism.
* The canonical isomorphisms come from a natural transformation of functors to `C`.  In a stable
  ∞-category every natural isomorphism of the values of `S` with the last corners is the canonical
  one of a section.
* In the derived ∞-category of an abelian category suspension shifts complexes by one.  In the nerve
  of abelian groups the zero functor is suspension and the identity is not.  In the nerve of
  `0 < 1`, which has no zero object, no functor is suspension.
* In an ∞-category a cofibre diagram is the same as two pushout squares with the two zero objects;
  `ℤ ⟶ ℤ² ⟶ ℤ` and `0 ⟶ ℤ = ℤ` give one and `0 ⟶ ℤ ⟶ 0` does not.
* Two cofibre diagrams on the same edge have isomorphic cofibres, and in a stable ∞-category every
  edge starts one.
* The composites in a cofibre triangle pass through zero objects and the class is closed under
  isomorphisms; in a stable ∞-category every morphism starts such a triangle, and these triangles
  make the homotopy category triangulated.
* In the derived ∞-category the cofibre triangle of a chain map ends at its mapping cone, and
  `ℤ = ℤ = ℤ` is no cofibre triangle.
* A suspension square from `x` through `o` to `w` gives the cofibre triangle `x ⟶ o ⟶ w` with
  connecting map the inverse of its canonical isomorphism; the connecting map of a cofibre triangle
  with zero middle object is invertible, and the third object of one with invertible first map is
  zero.
* The third object of the triangle of a cofibre diagram is the middle one of its lower row, not
  the last one.
* Exchanging the coordinates of the outer rectangle changes the sign of the connecting map; for
  multiplication by three on `ℤ` the triangle with the other sign is no cofibre triangle.
* For two sections the cofibre triangles differ by an automorphism of the shift.
-/

namespace InfinityFoundations.StableHomotopyCategorySanity

noncomputable section

open CategoryTheory MonoidalCategory Limits Simplicial Opposite CategoryTheory.Pretriangulated SSet
  InfinityCat NerveSquare

universe w v u

variable {C : SSet.{u}}

/-! ### Suspension squares -/

/-- A square is a suspension square exactly when it is a pushout with zero objects at `(1, 0)` and
`(0, 1)`. -/
theorem diagramVertex_mem_suspensionDiagrams_iff (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    diagramVertex z ∈ (suspensionDiagrams C).obj (op ⦋0⦌) ↔
      (IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) ∧ IsPushoutDiagram z) ∧
        IsZeroVertex C (z.app _ (unitSquareVertex 1 0)) := by
  rw [suspensionDiagrams, vertex_mem_fullSubcomplex_iff_pred]
  unfold IsCoexactTriangle squareCorner
  rw [homOfVertex_diagramVertex_eq]
  exact Iff.rfl

/-- A functor that is suspension has the last corners of suspension squares as its values. -/
theorem nonempty_iso_corner {S : hoFunctor.obj C ⥤ hoFunctor.obj C} (φ : SuspensionIso C S)
    (F : ((ihom (Δ[1] ⊗ Δ[1])).obj C) _⦋0⦌) (hF : F ∈ (suspensionDiagrams C).obj (op ⦋0⦌)) :
    Nonempty (S.obj (hoObj (squareCorner C F 0 0)) ≅ hoObj (squareCorner C F 1 1)) :=
  ⟨S.mapIso (eqToIso (congrArg hoObj (evalAt_app_eq_homOfVertex_app F (unitSquareVertex 0 0)).symm))
    ≪≫ φ.app (hoObj (X := (suspensionDiagrams C : SSet.{u})) ⟨F, hF⟩) ≪≫
    eqToIso (congrArg hoObj (evalAt_app_eq_homOfVertex_app F (unitSquareVertex 1 1)))⟩

/-- A functor that is suspension is isomorphic to the one that any suspension functor induces. -/
theorem nonempty_iso_of_areShiftFunctors {S L : C ⟶ C} (h : AreShiftFunctors C S L)
    {S' : hoFunctor.obj C ⥤ hoFunctor.obj C} (φ : SuspensionIso C S') :
    Nonempty (S' ≅ (hoFunctor.map S).toFunctor) := by
  obtain ⟨⟨s, h₀, h₁⟩, -⟩ := h
  have e₀ : (hoFunctor.map s).toFunctor ⋙ (hoFunctor.map (suspensionSource C)).toFunctor =
      𝟭 _ := by
    rw [← Cat.Hom.comp_toFunctor, ← Functor.map_comp, show s ≫ suspensionSource C = 𝟙 _ from h₀,
      CategoryTheory.Functor.map_id]
    rfl
  have e₁ : (hoFunctor.map s).toFunctor ⋙ (hoFunctor.map (suspensionTarget C)).toFunctor =
      (hoFunctor.map S).toFunctor := by
    rw [← Cat.Hom.comp_toFunctor, ← Functor.map_comp, show s ≫ suspensionTarget C = S from h₁]
  exact ⟨S'.leftUnitor.symm ≪≫ Functor.isoWhiskerRight (eqToIso e₀.symm) S' ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ φ.toIso ≪≫ eqToIso e₁⟩

/-! ### Cofibre diagrams -/

/-- The corners of the rectangles of a diagram. -/
theorem cofiberShapeSquare_app_vertex (D : Δ[2] ⊗ Δ[1] ⟶ C) (i : Fin 3) (a b : Fin 2) :
    (cofiberShapeSquare D i).app _ (unitSquareVertex a b) =
      D.app _ (cofiberShapeVertex (i.succAbove a) b) :=
  congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun _ ↦ rfl) rfl)

/-- In an ∞-category a cofibre diagram is two adjacent pushout squares with zero objects at
`(2, 0)` and `(0, 1)`: the pasting law makes the rectangle a suspension square. -/
theorem isCofiberDiagram_iff [Quasicategory C] (D : Δ[2] ⊗ Δ[1] ⟶ C) :
    IsCofiberDiagram D ↔
      IsZeroVertex C (D.app _ (cofiberShapeVertex 2 0)) ∧
        IsZeroVertex C (D.app _ (cofiberShapeVertex 0 1)) ∧
          IsPushoutDiagram (cofiberShapeSquare D 2) ∧
            IsPushoutDiagram (cofiberShapeSquare D 0) := by
  refine ⟨fun h ↦ ⟨h.isZero_upper, h.isZero_lower, h.isPushout_left, h.isPushout_right⟩,
    fun ⟨h₂₀, h₀₁, hl, hr⟩ ↦ ⟨h₂₀, h₀₁, hl, hr, ?_⟩⟩
  rw [diagramVertex_mem_suspensionDiagrams_iff, cofiberShapeSquare_app_vertex,
    cofiberShapeSquare_app_vertex]
  exact ⟨⟨h₀₁, isPushoutSquare_outer hl hr⟩, h₂₀⟩

/-- Two cofibre diagrams on the same edge have isomorphic cofibres. -/
theorem nonempty_iso_of_isCofiberDiagram [Quasicategory C] {D D' : Δ[2] ⊗ Δ[1] ⟶ C}
    (hD : IsCofiberDiagram D) (hD' : IsCofiberDiagram D')
    (h : (cofiberShapeSquare D' 2).app _ (unitSquareEdge 0 0 1 0).edge =
      (cofiberShapeSquare D 2).app _ (unitSquareEdge 0 0 1 0).edge) :
    Nonempty (hoObj (D.app _ (cofiberShapeVertex 1 1)) ≅
      hoObj (D'.app _ (cofiberShapeVertex 1 1))) := by
  obtain ⟨e⟩ := nonempty_iso_corner_of_isPushoutSquare
    (z := cofiberShapeSquare D 2) (z₀ := cofiberShapeSquare D' 2)
    (by rw [cofiberShapeSquare_app_vertex]; exact hD.isZero_lower)
    (by rw [cofiberShapeSquare_app_vertex]; exact hD'.isZero_lower)
    h hD.isPushout_left hD'.isPushout_left
  exact ⟨eqToIso (congrArg hoObj (cofiberShapeSquare_app_vertex D 2 1 1).symm) ≪≫ e ≪≫
    eqToIso (congrArg hoObj (cofiberShapeSquare_app_vertex D' 2 1 1))⟩

/-- In a stable ∞-category every edge is the first edge of a cofibre diagram. -/
theorem exists_isCofiberDiagram (hC : IsStableCategory C) {x y : C _⦋0⦌} (g : Edge x y) :
    ∃ D : Δ[2] ⊗ Δ[1] ⟶ C, IsCofiberDiagram D ∧
      D.app _ (cofiberShapeEdge 0 0 1 0).edge = g.edge := by
  have := hC.quasicategory
  obtain ⟨z₁, hg, hz₁, hp₁⟩ := exists_nullPushout hC g
  obtain ⟨z, hz, hz₂, hp₂⟩ := exists_nullPushout hC ((unitSquareEdge 1 0 1 1).map z₁)
  obtain ⟨D, hD₂, hD₀⟩ := exists_rectangle z₁ (squareTransposition ≫ z) (by
    refine SSet.yonedaEquiv.injective ?_
    rw [yonedaEquiv_comp, yonedaEquiv_comp]
    refine Eq.trans (congrArg (z₁.app _) ?_) (hz.symm.trans (congrArg (z.app _) ?_))
    all_goals
      refine Prod.ext (SSet.stdSimplex.ext _ _ fun l ↦ ?_) (SSet.stdSimplex.ext _ _ fun l ↦ ?_) <;>
        fin_cases l <;> rfl)
  refine ⟨D, (isCofiberDiagram_iff D).2 ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (congrArg (IsZeroVertex C) ((cofiberShapeSquare_app_vertex D 0 1 0).symm.trans
      (congrArg (fun φ ↦ φ.app _ (unitSquareVertex 1 0)) hD₀))).mpr hz₂
  · exact (congrArg (IsZeroVertex C) ((cofiberShapeSquare_app_vertex D 2 0 1).symm.trans
      (congrArg (fun φ ↦ φ.app _ (unitSquareVertex 0 1)) hD₂))).mpr hz₁
  · rw [cofiberShapeSquare, hD₂]
    exact hp₁
  · rw [cofiberShapeSquare, hD₀]
    exact isPushoutSquare_transposition z hp₂
  · refine Eq.trans ?_ hg
    rw [← hD₂]
    exact congrArg (D.app _)
      (Prod.ext (SSet.stdSimplex.ext _ _ fun l ↦ by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun _ ↦ rfl))

/-! ### Nerves -/

section Nerve

variable {D : Type u} [SmallCategory D]

/-- A zero object is zero in the homotopy category of the nerve. -/
theorem isZero_hoObj {v : (nerve D) _⦋0⦌} (hv : IsZero (nerveEquiv v)) : IsZero (hoObj v) :=
  IsZero.of_full_of_faithful_of_isZero (hoNerveTo D) _ hv

/-- In the nerve of a category with a zero object every vertex starts a suspension square. -/
theorem exists_suspensionSource_eq {Z : D} (hZ : IsZero Z) (v : (nerve D) _⦋0⦌) :
    ∃ F, (suspensionSource (nerve D)).app _ F = v := by
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective v
  have w : hZ.from_ X ≫ 𝟙 Z = hZ.from_ X ≫ 𝟙 Z := rfl
  obtain ⟨h₀₀, h₁₀, h₀₁, h₁₁⟩ := squareMap_app_unitSquareVertex w
  refine ⟨⟨square _ _ _ _ w, ?_⟩, (value_app_diagramVertex _ _).trans h₀₀⟩
  rw [square, diagramVertex_mem_suspensionDiagrams_iff, IsPushoutDiagram,
    isPushoutSquare_nerve_iff_of_isZero _ (h₁₀ ▸ hZ) (h₀₁ ▸ hZ), h₀₁, h₁₀, h₁₁,
    isZeroVertex_nerve_iff_isZero]
  exact ⟨⟨hZ, hZ⟩, hZ⟩

/-- In the nerve of a category with a zero object, the zero functor is suspension. -/
theorem nonempty_suspensionIso_zeroFunctor {Z : D} (hZ : IsZero Z) :
    Nonempty (SuspensionIso (nerve D)
      ((Functor.const (hoFunctor.obj (nerve D))).obj (hoObj (nerveEquiv.symm Z)))) := by
  have h₀ : IsZero (hoObj (X := nerve D) (nerveEquiv.symm Z)) :=
    isZero_hoObj (v := nerveEquiv.symm Z) hZ
  let e : (hoFunctor.map (suspensionSource (nerve D))).toFunctor ⋙
      (Functor.const (hoFunctor.obj (nerve D))).obj (hoObj (nerveEquiv.symm Z)) ≅
        (hoFunctor.map (suspensionTarget (nerve D))).toFunctor := by
    refine NatIso.ofComponents (fun c ↦ h₀.iso ?_) fun _ ↦ h₀.eq_of_src _ _
    obtain ⟨⟨F, hF⟩, rfl⟩ := exists_hoFunctor_obj_eq _ c
    have h := (diagramVertex_mem_suspensionDiagrams_iff (homOfVertex F)).1
      ((diagramVertex_homOfVertex_eq F).symm ▸ hF)
    have hzero : ∀ v : (nerve D) _⦋0⦌, IsZeroVertex (nerve D) v → IsZero (nerveEquiv v) :=
      fun v hv ↦ (isZeroVertex_nerve_iff_isZero _).1 ((nerveEquiv.symm_apply_apply v).symm ▸ hv)
    refine isZero_hoObj (v := (evalAt (nerve D) (unitSquareVertex 1 1)).app _ F) ?_
    rw [evalAt_app_eq_homOfVertex_app]
    exact (isPushoutSquare_nerve_iff_of_isZero _ (hzero _ h.2) (hzero _ h.1.1)).1 h.1.2
  exact ⟨⟨e, exists_section_of_iso_suspension (exists_suspensionSource_eq hZ) e⟩⟩

variable {X Y U V Z W : D} {t : X ⟶ Y} {t' : Y ⟶ U} {l : X ⟶ V} {m : Y ⟶ Z} {r : U ⟶ W}
  {b : V ⟶ Z} {b' : Z ⟶ W} (w : t ≫ m = l ≫ b) (w' : t' ≫ r = m ≫ b')

/-- Two adjacent commutative squares give a cofibre diagram of the nerve exactly when they are
pushouts and the two outer corners are zero. -/
theorem isCofiberDiagram_rectangleMap_iff :
    IsCofiberDiagram (rectangleMap (rectangleFunctor w w')) ↔
      IsZero U ∧ IsZero V ∧ IsPushout t l m b ∧ IsPushout t' m r b' := by
  rw [isCofiberDiagram_iff,
    show (rectangleMap (rectangleFunctor w w')).app _ (cofiberShapeVertex 2 0) = nerveEquiv.symm U
      from ComposableArrows.ext₀ rfl,
    show (rectangleMap (rectangleFunctor w w')).app _ (cofiberShapeVertex 0 1) = nerveEquiv.symm V
      from ComposableArrows.ext₀ rfl,
    isZeroVertex_nerve_iff_isZero, isZeroVertex_nerve_iff_isZero]
  refine and_congr_right' (and_congr_right' (and_congr ?_ ?_))
  · refine (isPushoutSquare_map_iff _).trans ?_
    change IsPushout (𝟙 X ≫ (t ≫ 𝟙 Y) ≫ 𝟙 Y) (𝟙 X ≫ (𝟙 X ≫ l) ≫ 𝟙 V)
      (𝟙 Y ≫ (𝟙 Y ≫ m) ≫ 𝟙 Z) (𝟙 V ≫ (b ≫ 𝟙 Z) ≫ 𝟙 Z) ↔ _
    simp
  · refine (isPushoutSquare_map_iff _).trans ?_
    change IsPushout (𝟙 Y ≫ (t' ≫ 𝟙 U) ≫ 𝟙 U) (𝟙 Y ≫ (𝟙 Y ≫ m) ≫ 𝟙 Z)
      (𝟙 U ≫ (𝟙 U ≫ r) ≫ 𝟙 W) (𝟙 Z ≫ (b' ≫ 𝟙 W) ≫ 𝟙 W) ↔ _
    simp

end Nerve

/-- In the nerve of two uniquely isomorphic objects, both zero, the constant functor at one of them
is suspension, although the last corner of a suspension square may be the other one. -/
theorem nonempty_suspensionIso_const_bool :
    Nonempty (SuspensionIso (nerve (Codiscrete Bool))
      ((Functor.const (hoFunctor.obj (nerve (Codiscrete Bool)))).obj
        (hoObj (nerveEquiv.symm (⟨true⟩ : Codiscrete Bool))))) :=
  nonempty_suspensionIso_zeroFunctor
    ⟨fun _ ↦ ⟨⟨⟨⟨⟩⟩, fun _ ↦ rfl⟩⟩, fun _ ↦ ⟨⟨⟨⟨⟩⟩, fun _ ↦ rfl⟩⟩⟩

section AbelianGroups

open NerveCofiberAb

/-- In the nerve of abelian groups the zero functor is suspension. -/
theorem nonempty_suspensionIso_zero_ab :
    Nonempty (SuspensionIso (nerve AbCat) ((Functor.const (hoFunctor.obj (nerve AbCat))).obj
      (hoObj (X := nerve AbCat) (nerveEquiv.symm zeroObj)))) :=
  nonempty_suspensionIso_zeroFunctor isZero_zeroObj

/-- In the nerve of abelian groups the identity is not suspension. -/
theorem isEmpty_suspensionIso_id :
    IsEmpty (SuspensionIso (nerve AbCat) (𝟭 (hoFunctor.obj (nerve AbCat)))) := by
  refine ⟨fun φ ↦ not_isZero_Z1 ?_⟩
  have w : intToZero ≫ 𝟙 zeroObj = intToZero ≫ 𝟙 zeroObj := rfl
  have hF : square _ _ _ _ w ∈ (suspensionDiagrams (nerve AbCat)).obj (op ⦋0⦌) := by
    rw [square, diagramVertex_mem_suspensionDiagrams_iff, IsPushoutDiagram,
      isPushoutSquare_squareMap_iff, (squareMap_app_unitSquareVertex w).2.1,
      (squareMap_app_unitSquareVertex w).2.2.1, isZeroVertex_nerve_iff_isZero]
    refine ⟨⟨isZero_zeroObj, ?_⟩, isZero_zeroObj⟩
    rw [isZero_zeroObj.eq_of_tgt intToZero (isZero_zeroObj.from_ intObj)]
    exact IsPushout.of_isZero isZero_zeroObj intObj
  obtain ⟨e⟩ := nonempty_iso_corner φ _ hF
  have h₀ : squareCorner _ (square _ _ _ _ w) 0 0 = nerveEquiv.symm intObj :=
    (congrArg (fun ψ : (Δ[1] : SSet.{1}) ⊗ Δ[1] ⟶ nerve AbCat ↦ ψ.app _ (unitSquareVertex 0 0))
      (homOfVertex_diagramVertex_eq _)).trans
      (squareMap_app_unitSquareVertex w).1
  have h₁ : squareCorner _ (square _ _ _ _ w) 1 1 = nerveEquiv.symm zeroObj :=
    (congrArg (fun ψ : (Δ[1] : SSet.{1}) ⊗ Δ[1] ⟶ nerve AbCat ↦ ψ.app _ (unitSquareVertex 1 1))
      (homOfVertex_diagramVertex_eq _)).trans
      (squareMap_app_unitSquareVertex w).2.2.2
  obtain ⟨e'⟩ := (nonempty_hoIso_nerve_iff intObj zeroObj).1
    (show Nonempty (hoObj (X := nerve AbCat) (nerveEquiv.symm intObj) ≅
        hoObj (X := nerve AbCat) (nerveEquiv.symm zeroObj)) from
      ⟨eqToIso (congrArg hoObj h₀.symm) ≪≫ e ≪≫ eqToIso (congrArg hoObj h₁)⟩)
  exact isZero_Z0.of_iso e'

/-- The sequence `ℤ ⟶ ℤ² ⟶ ℤ` is a cofibre diagram of abelian groups. -/
theorem isCofiberDiagram_inl_snd :
    IsCofiberDiagram (rectangleMap (rectangleFunctor isPushout_inlA.w
      (show isZero_Z0.from_ Z2 ≫ 𝟙 Z0 = sndA ≫ toZeroA from isZero_Z0.eq_of_tgt _ _))) := by
  rw [isCofiberDiagram_rectangleMap_iff]
  refine ⟨isZero_Z0, isZero_Z0, isPushout_inlA, IsPushout.of_left ?_
    (isZero_Z0.eq_of_tgt _ _) isPushout_inlA⟩
  rw [isZero_Z0.eq_of_tgt (inlA ≫ isZero_Z0.from_ Z2) (isZero_Z0.from_ Z1),
    isZero_Z0.eq_of_tgt toZeroA (isZero_Z0.from_ Z1), isZero_Z0.eq_of_tgt (fromZeroA ≫ _) (𝟙 Z0)]
  exact IsPushout.of_isZero isZero_Z0 Z1

/-- The sequence `0 ⟶ ℤ = ℤ` is a cofibre diagram of abelian groups. -/
theorem isCofiberDiagram_zero_int_int :
    IsCofiberDiagram (rectangleMap (rectangleFunctor
      (show zeroToInt ≫ 𝟙 intObj = 𝟙 zeroObj ≫ zeroToInt by simp)
      (show intToZero ≫ 𝟙 zeroObj = 𝟙 intObj ≫ intToZero by simp))) :=
  (isCofiberDiagram_rectangleMap_iff _ _).2 ⟨isZero_zeroObj, isZero_zeroObj,
    IsPushout.of_vert_isIso ⟨by simp⟩, IsPushout.of_vert_isIso ⟨by simp⟩⟩

/-- The sequence `0 ⟶ ℤ ⟶ 0` is not a cofibre diagram of abelian groups. -/
theorem not_isCofiberDiagram_zero_int_zero :
    ¬ IsCofiberDiagram (rectangleMap (rectangleFunctor
      (show zeroToInt ≫ intToZero = 𝟙 zeroObj ≫ 𝟙 zeroObj from isZero_zeroObj.eq_of_tgt _ _)
      (show intToZero ≫ 𝟙 zeroObj = intToZero ≫ 𝟙 zeroObj from rfl))) := by
  rw [isCofiberDiagram_rectangleMap_iff]
  rintro ⟨-, -, h, -⟩
  refine not_isZero_Z1 (IsZero.of_iso isZero_zeroObj (@asIso _ _ _ _ intToZero ?_))
  exact h.isIso_inl_of_isIso (inst := inferInstanceAs (IsIso (𝟙 zeroObj)))

end AbelianGroups

/-! ### Triangles -/

section Triangles

/-- The triangle of three comparable points of `Δ[2] × Δ[1]`. -/
theorem cofiberShapeHom_comp (D : Δ[2] ⊗ Δ[1] ⟶ C) (i : Fin 3) (j : Fin 2) (k : Fin 3) (l : Fin 2)
    (p : Fin 3) (q : Fin 2) (h₁ : i ≤ k) (h₂ : j ≤ l) (h₃ : k ≤ p) (h₄ : l ≤ q) :
    cofiberShapeHom D i j k l h₁ h₂ ≫ cofiberShapeHom D k l p q h₃ h₄ =
      cofiberShapeHom D i j p q (h₁.trans h₃) (h₂.trans h₄) := by
  let τ : Edge.CompStruct (cofiberShapeEdge.{u} i j k l h₁ h₂) (cofiberShapeEdge k l p q h₃ h₄)
      (cofiberShapeEdge i j p q (h₁.trans h₃) (h₂.trans h₄)) :=
    Edge.CompStruct.mk
      (SSet.stdSimplex.triangle i k p h₁ h₃, SSet.stdSimplex.triangle j l q h₂ h₄)
      (Prod.ext (SSet.stdSimplex.ext _ _ fun a ↦ by fin_cases a <;> rfl)
        (SSet.stdSimplex.ext _ _ fun a ↦ by fin_cases a <;> rfl))
      (Prod.ext (SSet.stdSimplex.ext _ _ fun a ↦ by fin_cases a <;> rfl)
        (SSet.stdSimplex.ext _ _ fun a ↦ by fin_cases a <;> rfl))
      (Prod.ext (SSet.stdSimplex.ext _ _ fun a ↦ by fin_cases a <;> rfl)
        (SSet.stdSimplex.ext _ _ fun a ↦ by fin_cases a <;> rfl))
  exact Truncated.HomotopyCategory.homMk_comp_homMk (τ.map D).toTruncated

variable [HasShift (hoFunctor.obj C) ℤ]
  {φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))}

omit [HasShift (hoFunctor.obj C) ℤ] in
/-- Replacing a factorisation inside a composite. -/
theorem factor_assoc {K : Type u} [Category.{u} K] {w x y y' z v : K} {a : x ⟶ y} {b : y ⟶ z}
    {a' : x ⟶ y'} {b' : y' ⟶ z} (h : a ≫ b = a' ≫ b') (p : w ⟶ x) (q : z ⟶ v) :
    p ≫ (a ≫ b) ≫ q = (p ≫ a') ≫ b' ≫ q := by
  simp [h]

omit [HasShift (hoFunctor.obj C) ℤ] in
/-- The same with a longer tail. -/
theorem factor_assoc₂ {K : Type u} [Category.{u} K] {w x y y' z z' v : K} {a : x ⟶ y}
    {b : y ⟶ z} {a' : x ⟶ y'} {b' : y' ⟶ z} (h : a ≫ b = a' ≫ b') (p : w ⟶ x) (r : z ⟶ z')
    (q : z' ⟶ v) : p ≫ (a ≫ b ≫ r) ≫ q = (p ≫ a') ≫ b' ≫ r ≫ q := by
  simp [reassoc_of% h]

/-- Both composites of consecutive maps of a cofibre triangle pass through zero objects. -/
theorem factors_through_zero {T : Triangle (hoFunctor.obj C)} (h : IsCofiberTriangle φ T) :
    (∃ (o : C _⦋0⦌) (a : T.obj₁ ⟶ hoObj o) (b : hoObj o ⟶ T.obj₃),
        IsZeroVertex C o ∧ T.mor₁ ≫ T.mor₂ = a ≫ b) ∧
      ∃ (o : C _⦋0⦌) (a : T.obj₂ ⟶ hoObj o) (b : hoObj o ⟶ T.obj₁⟦(1 : ℤ)⟧),
        IsZeroVertex C o ∧ T.mor₂ ≫ T.mor₃ = a ≫ b := by
  obtain ⟨D, hD, ⟨e⟩⟩ := h
  have h₁ : T.mor₁ ≫ T.mor₂ = e.hom.hom₁ ≫ ((hD.triangle φ).mor₁ ≫ (hD.triangle φ).mor₂) ≫
      e.inv.hom₃ := by
    rw [Category.assoc, ← e.hom.comm₁_assoc, ← e.hom.comm₂_assoc, Iso.hom_inv_id_triangle_hom₃,
      Category.comp_id]
  have h₂ : T.mor₂ ≫ T.mor₃ = e.hom.hom₂ ≫ ((hD.triangle φ).mor₂ ≫ (hD.triangle φ).mor₃) ≫
      e.inv.hom₁⟦(1 : ℤ)⟧' := by
    rw [Category.assoc, ← e.hom.comm₂_assoc, ← e.hom.comm₃_assoc, ← Functor.map_comp,
      Iso.hom_inv_id_triangle_hom₁, CategoryTheory.Functor.map_id, Category.comp_id]
  have c₁ := (cofiberShapeHom_comp D 0 0 1 0 1 1 (by decide) (by decide) (by decide)
    (by decide)).trans (cofiberShapeHom_comp D 0 0 0 1 1 1 (by decide) (by decide) (by decide)
      (by decide)).symm
  have c₂ := (cofiberShapeHom_comp D 1 0 1 1 2 1 (by decide) (by decide) (by decide)
    (by decide)).trans (cofiberShapeHom_comp D 1 0 2 0 2 1 (by decide) (by decide) (by decide)
      (by decide)).symm
  exact ⟨⟨_, _, _, hD.isZero_lower, h₁.trans (factor_assoc c₁ _ _)⟩,
    _, _, _, hD.isZero_upper, h₂.trans (factor_assoc₂ c₂ _ _ _)⟩

/-- Cofibre triangles are closed under isomorphisms. -/
theorem isCofiberTriangle_of_iso {T T' : Triangle (hoFunctor.obj C)} (h : IsCofiberTriangle φ T)
    (e : T' ≅ T) : IsCofiberTriangle φ T' := by
  obtain ⟨D, hD, ⟨e'⟩⟩ := h
  exact ⟨D, hD, ⟨e ≪≫ e'⟩⟩

omit [HasShift (hoFunctor.obj C) ℤ] in
/-- The class of a degenerate edge is an identity. -/
theorem homMk_eq_eqToHom_of_degenerate {x y : C _⦋0⦌} (e : Edge x y) (h : e.edge = C.σ 0 x)
    (q : hoObj x = hoObj y) : Truncated.HomotopyCategory.homMk e.toTruncated = eqToHom q := by
  obtain rfl : y = x :=
    (e.tgt_eq.symm.trans (congrArg (C.δ 0) h)).trans (δ_comp_σ_self_apply (i := 0) x)
  obtain rfl : e = Edge.id y := Edge.ext h
  exact Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj C) y

omit [HasShift (hoFunctor.obj C) ℤ] in
/-- Edges with one underlying simplex have one class, their ends being identified. -/
theorem homMk_comp_eqToHom {a b a' b' : C _⦋0⦌} (e : Edge a b) (e' : Edge a' b')
    (h : e.edge = e'.edge) (ha : hoObj a = hoObj a') (hb : hoObj b = hoObj b') :
    (Truncated.HomotopyCategory.homMk e.toTruncated : hoObj a ⟶ hoObj b) ≫ eqToHom hb =
      eqToHom ha ≫ (Truncated.HomotopyCategory.homMk e'.toTruncated : hoObj a' ⟶ hoObj b') := by
  obtain rfl : a = a' := e.src_eq.symm.trans ((congrArg (C.δ 1) h).trans e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans ((congrArg (C.δ 0) h).trans e'.tgt_eq)
  obtain rfl := Edge.ext h
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The last map of the triangle of a diagram whose lower right edge is an identity is the inverse
of the canonical isomorphism at any name of its outer square. -/
theorem inv_app_congr {s z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hs : diagramVertex s ∈ (suspensionDiagrams C).obj (op ⦋0⦌))
    (hz : diagramVertex z ∈ (suspensionDiagrams C).obj (op ⦋0⦌)) (h : s = z)
    {X X' W V V' : hoFunctor.obj C}
    (a : V' = (hoFunctor.map (suspensionTarget C)).toFunctor.obj
      (hoObj (X := (suspensionDiagrams C : SSet.{u})) ⟨diagramVertex s, hs⟩))
    (a' : W = (hoFunctor.map (suspensionTarget C)).toFunctor.obj
      (hoObj (X := (suspensionDiagrams C : SSet.{u})) ⟨diagramVertex z, hz⟩))
    (b : (hoFunctor.map (suspensionSource C)).toFunctor.obj
      (hoObj (X := (suspensionDiagrams C : SSet.{u})) ⟨diagramVertex s, hs⟩) = X')
    (b' : (hoFunctor.map (suspensionSource C)).toFunctor.obj
      (hoObj (X := (suspensionDiagrams C : SSet.{u})) ⟨diagramVertex z, hz⟩) = X)
    (r : X = X') (q : W = V) (d : V = V') {k : V ⟶ V'} (hk : k = eqToHom d) :
    (eqToHom a' ≫ φ.inv.app _ ≫ (shiftFunctor (hoFunctor.obj C) (1 : ℤ)).map (eqToHom b')) ≫
        (shiftFunctor (hoFunctor.obj C) (1 : ℤ)).map (eqToHom r) =
      eqToHom q ≫ k ≫ eqToHom a ≫ φ.inv.app _ ≫
        (shiftFunctor (hoFunctor.obj C) (1 : ℤ)).map (eqToHom b) := by
  subst h hk r q d
  simp

/-- A suspension square `z` from `x` through `o` to `w` gives the cofibre triangle
`x ⟶ o ⟶ w ⟶ x⟦1⟧` whose last map is the inverse of the canonical isomorphism of `z`. -/
theorem isCofiberTriangle_suspensionSquare [Quasicategory C]
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (hz : diagramVertex z ∈ (suspensionDiagrams C).obj (op ⦋0⦌)) :
    IsCofiberTriangle φ (Triangle.mk
      (Truncated.HomotopyCategory.homMk ((unitSquareEdge 0 0 1 0).map z).toTruncated :
        hoObj (z.app _ (unitSquareVertex 0 0)) ⟶ hoObj (z.app _ (unitSquareVertex 1 0)))
      (Truncated.HomotopyCategory.homMk ((unitSquareEdge 1 0 1 1).map z).toTruncated :
        hoObj (z.app _ (unitSquareVertex 1 0)) ⟶ hoObj (z.app _ (unitSquareVertex 1 1)))
      (eqToHom (congrArg hoObj (value_app_diagramVertex z (unitSquareVertex 1 1)).symm) ≫
        φ.inv.app (hoObj (X := (suspensionDiagrams C : SSet.{u})) ⟨diagramVertex z, hz⟩) ≫
        (shiftFunctor (hoFunctor.obj C) (1 : ℤ)).map
          (eqToHom (congrArg hoObj (value_app_diagramVertex z (unitSquareVertex 0 0)))))) := by
  obtain ⟨⟨h₀₁, hp⟩, h₁₀⟩ := (diagramVertex_mem_suspensionDiagrams_iff z).1 hz
  let p : (Δ[2] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.σ 1
  let D : Δ[2] ⊗ Δ[1] ⟶ C := p ▷ Δ[1] ≫ z
  let e : (Δ[1] : SSet.{u}) ⟶ C :=
    CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ z
  have hv : ∀ i j, D.app _ (cofiberShapeVertex i j) =
      z.app _ (unitSquareVertex (Fin.predAbove 1 i) j) := fun i j ↦
    congrArg (z.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun _ ↦ rfl) rfl)
  have h₂ : cofiberShapeSquare D 2 = z := by
    have h : SSet.stdSimplex.δ (2 : Fin 3) ≫ p = 𝟙 (Δ[1] : SSet.{u}) :=
      CosimplicialObject.δ_comp_σ_succ SSet.stdSimplex (i := 1)
    rw [cofiberShapeSquare, ← comp_whiskerRight_assoc, h, id_whiskerRight, Category.id_comp]
  have h₀ : cofiberShapeSquare D 0 = CartesianMonoidalCategory.snd Δ[1] Δ[1] ≫ e := by
    rw [cofiberShapeSquare, ← comp_whiskerRight_assoc, ← Category.assoc]
    refine congrArg (· ≫ z) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · ext d a
      refine SSet.stdSimplex.ext _ _ fun l ↦ ?_
      change Fin.predAbove 1 (Fin.succAbove 0 (SSet.stdSimplex.asOrderHom a.1 l)) = 1
      generalize SSet.stdSimplex.asOrderHom a.1 l = m
      fin_cases m <;> rfl
    · ext d a
      rfl
  have hD : IsCofiberDiagram D := (isCofiberDiagram_iff D).2
    ⟨(hv 2 0).symm ▸ h₁₀, (hv 0 1).symm ▸ h₀₁, h₂.symm ▸ hp,
      h₀.symm ▸ (isPushoutSquareMap_iff _).1 (isPushoutSquareMap_snd e)⟩
  have h₁ : cofiberShapeSquare D 1 = z := by
    have h : SSet.stdSimplex.δ (1 : Fin 3) ≫ p = 𝟙 (Δ[1] : SSet.{u}) :=
      CosimplicialObject.δ_comp_σ_self SSet.stdSimplex (i := 1)
    rw [cofiberShapeSquare, ← comp_whiskerRight_assoc, h, id_whiskerRight, Category.id_comp]
  refine ⟨D, hD, ⟨Triangle.isoMk _ _ (eqToIso (congrArg hoObj (hv 0 0).symm))
    (eqToIso (congrArg hoObj (hv 1 0).symm)) (eqToIso (congrArg hoObj (hv 1 1).symm)) ?_ ?_ ?_⟩⟩
  · refine homMk_comp_eqToHom ((unitSquareEdge 0 0 1 0).map z)
      ((cofiberShapeEdge 0 0 1 0).map D) ?_ (congrArg hoObj (hv 0 0).symm)
      (congrArg hoObj (hv 1 0).symm)
    refine congrArg (z.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l ↦ ?_)
      (SSet.stdSimplex.ext _ _ fun l ↦ ?_)) <;> fin_cases l <;> rfl
  · refine homMk_comp_eqToHom ((unitSquareEdge 1 0 1 1).map z)
      ((cofiberShapeEdge 1 0 1 1).map D) ?_ (congrArg hoObj (hv 1 0).symm)
      (congrArg hoObj (hv 1 1).symm)
    refine congrArg (z.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l ↦ ?_)
      (SSet.stdSimplex.ext _ _ fun l ↦ ?_)) <;> fin_cases l <;> rfl
  · have hd : cofiberShapeHom D 1 1 2 1 =
        eqToHom (congrArg hoObj ((hv 1 1).trans (hv 2 1).symm)) :=
      homMk_eq_eqToHom_of_degenerate _ (by
        refine Eq.trans ?_ (NatTrans.naturality_apply D (SimplexCategory.σ 0).op
          (cofiberShapeVertex 1 1))
        change z.app _ _ = z.app _ _
        refine congrArg (z.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun a ↦ ?_)
          (SSet.stdSimplex.ext _ _ fun a ↦ ?_)) <;> fin_cases a <;> rfl) _
    exact inv_app_congr hD.outer_mem hz h₁
      (congrArg hoObj
        (value_app_diagramVertex (cofiberShapeSquare D 1) (unitSquareVertex 1 1)).symm)
      (congrArg hoObj (value_app_diagramVertex z (unitSquareVertex 1 1)).symm)
      (congrArg hoObj (value_app_diagramVertex (cofiberShapeSquare D 1) (unitSquareVertex 0 0)))
      (congrArg hoObj (value_app_diagramVertex z (unitSquareVertex 0 0)))
      (congrArg hoObj (hv 0 0).symm) (congrArg hoObj (hv 1 1).symm)
      (congrArg hoObj ((hv 1 1).trans (hv 2 1).symm)) hd

omit [HasShift (hoFunctor.obj C) ℤ] in
/-- In the nerve of two uniquely isomorphic objects some cofibre diagram has `false` at `(2, 1)`
and gives a triangle with third object `true`. -/
theorem exists_triangle_obj₃_bool :
    ∃ (_ : HasShift (hoFunctor.obj (nerve (Codiscrete Bool))) ℤ)
      (φ : SuspensionIso (nerve (Codiscrete Bool))
        (shiftFunctor (hoFunctor.obj (nerve (Codiscrete Bool))) (1 : ℤ)))
      (D : Δ[2] ⊗ Δ[1] ⟶ nerve (Codiscrete Bool)) (hD : IsCofiberDiagram D),
      D.app _ (cofiberShapeVertex 2 1) = nerveEquiv.symm (⟨false⟩ : Codiscrete Bool) ∧
        (hD.triangle φ).obj₃ = hoObj (nerveEquiv.symm (⟨true⟩ : Codiscrete Bool)) := by
  have hs : ∀ x y : Codiscrete Bool, Subsingleton (x ⟶ y) := fun _ _ ↦ ⟨fun _ _ ↦ rfl⟩
  have hz : ∀ x : Codiscrete Bool, IsZero x := fun x ↦
    ⟨fun _ ↦ ⟨⟨⟨⟨⟩⟩, fun _ ↦ rfl⟩⟩, fun _ ↦ ⟨⟨⟨⟨⟩⟩, fun _ ↦ rfl⟩⟩⟩
  have hi : ∀ {x y : Codiscrete Bool} (f : x ⟶ y), IsIso f := fun f ↦ ⟨⟨⟨⟩, rfl, rfl⟩⟩
  let h := hasShiftMk (hoFunctor.obj (nerve (Codiscrete Bool))) ℤ
    { F := fun _ ↦ 𝟭 _
      zero := Iso.refl _
      add := fun _ _ ↦ (Functor.leftUnitor _).symm }
  refine ⟨h, ⟨NatIso.ofComponents
      (fun c ↦ (IsZero.of_full_of_faithful_of_isZero (hoNerveTo _) _ (hz _)).iso
        (IsZero.of_full_of_faithful_of_isZero (hoNerveTo _) _ (hz _)))
      (fun _ ↦ (hoNerveTo _).map_injective ((hs _ _).elim _ _)),
      exists_section_of_iso_suspension (exists_suspensionSource_eq (hz ⟨true⟩)) _⟩,
    rectangleMap (rectangleFunctor (X := (⟨true⟩ : Codiscrete Bool)) (Y := ⟨true⟩) (U := ⟨true⟩)
      (V := ⟨true⟩) (Z := ⟨true⟩) (W := ⟨false⟩) (t := ⟨⟩) (t' := ⟨⟩) (l := ⟨⟩) (m := ⟨⟩) (r := ⟨⟩)
      (b := ⟨⟩) (b' := ⟨⟩) rfl rfl),
    (isCofiberDiagram_rectangleMap_iff _ _).2 ⟨hz _, hz _,
      @IsPushout.of_horiz_isIso _ _ _ _ _ _ _ _ _ _ (hi _) (hi _) ⟨rfl⟩,
      @IsPushout.of_horiz_isIso _ _ _ _ _ _ _ _ _ _ (hi _) (hi _) ⟨rfl⟩⟩,
    ComposableArrows.ext₀ rfl, congrArg hoObj (ComposableArrows.ext₀ rfl)⟩

/-- In a stable ∞-category every morphism of the homotopy category starts a cofibre triangle. -/
theorem exists_isCofiberTriangle (hC : IsStableCategory C) {x y : C _⦋0⦌}
    (f : hoObj x ⟶ hoObj y) :
    ∃ (z : C _⦋0⦌) (g : hoObj y ⟶ hoObj z) (h : hoObj z ⟶ (hoObj x)⟦(1 : ℤ)⟧),
      IsCofiberTriangle φ (Triangle.mk f g h) := by
  have := hC.quasicategory
  obtain ⟨g, rfl⟩ := TwoCells.exists_homMk_eq f
  obtain ⟨D, hD, hg⟩ := exists_isCofiberDiagram hC g
  obtain rfl : D.app _ (cofiberShapeVertex 0 0) = x :=
    ((cofiberShapeEdge 0 0 1 0).map D).src_eq.symm.trans ((congrArg (C.δ 1) hg).trans g.src_eq)
  obtain rfl : D.app _ (cofiberShapeVertex 1 0) = y :=
    ((cofiberShapeEdge 0 0 1 0).map D).tgt_eq.symm.trans ((congrArg (C.δ 0) hg).trans g.tgt_eq)
  obtain rfl : (cofiberShapeEdge 0 0 1 0).map D = g := Edge.ext hg
  exact ⟨_, _, _, D, hD, ⟨Iso.refl _⟩⟩

omit [HasShift (hoFunctor.obj C) ℤ] in
/-- In a cofibre diagram an invertible upper edge of either square has an invertible lower edge
below it. -/
theorem isIso_cofiberShapeHom_lower [Quasicategory C] {D : Δ[2] ⊗ Δ[1] ⟶ C}
    (hD : IsCofiberDiagram D) :
    (IsIso (cofiberShapeHom D 0 0 1 0) → IsIso (cofiberShapeHom D 0 1 1 1)) ∧
      (IsIso (cofiberShapeHom D 1 0 2 0) → IsIso (cofiberShapeHom D 1 1 2 1)) := by
  have congr : ∀ {x y x' y' : C _⦋0⦌} (f : Edge x y) (f' : Edge x' y'), f.edge = f'.edge →
      IsIso (Truncated.HomotopyCategory.homMk f.toTruncated) →
      IsIso (Truncated.HomotopyCategory.homMk f'.toTruncated) := fun {x y x' y'} f f' h hf ↦ by
    obtain rfl : x = x' := f.src_eq.symm.trans ((congrArg (C.δ 1) h).trans f'.src_eq)
    obtain rfl : y = y' := f.tgt_eq.symm.trans ((congrArg (C.δ 0) h).trans f'.tgt_eq)
    rwa [← Edge.ext h]
  constructor <;> intro h
  · refine congr _ _ ?_ (isIso_homMk_bottom _ hD.isPushout_left (congr _ _ ?_ h)) <;>
    · refine congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l ↦ ?_)
        (SSet.stdSimplex.ext _ _ fun l ↦ ?_)) <;> fin_cases l <;> rfl
  · refine congr _ _ ?_ (isIso_homMk_bottom _ hD.isPushout_right (congr _ _ ?_ h)) <;>
    · refine congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l ↦ ?_)
        (SSet.stdSimplex.ext _ _ fun l ↦ ?_)) <;> fin_cases l <;> rfl

/-- The connecting map of a cofibre triangle with zero middle object is invertible. -/
theorem isIso_mor₃_of_isZero_obj₂ [Quasicategory C] {T : Triangle (hoFunctor.obj C)}
    (h : IsCofiberTriangle φ T) (h₂ : IsZero T.obj₂) : IsIso T.mor₃ := by
  obtain ⟨D, hD, ⟨e⟩⟩ := h
  have hy : IsZero (hD.triangle φ).obj₂ := h₂.of_iso (Triangle.π₂.mapIso e).symm
  have hu := InfinityCat.isZero_hoObj hD.isZero_upper
  have hi := (isIso_cofiberShapeHom_lower hD).2
    ⟨⟨hu.to_ _, hy.eq_of_src _ _, hu.eq_of_src _ _⟩⟩
  have h₃ : IsIso (hD.triangle φ).mor₃ :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ hi (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
      (@IsIso.comp_isIso _ _ _ _ _ _ _ ⟨⟨φ.hom.app _, φ.inv_hom_id_app _, φ.hom_inv_id_app _⟩⟩
        ((shiftFunctor (hoFunctor.obj C) (1 : ℤ)).mapIso (eqToIso (congrArg hoObj
          (value_app_diagramVertex (cofiberShapeSquare D 1) (unitSquareVertex 0 0))))).isIso_hom))
  have hT : T.mor₃ = e.hom.hom₃ ≫ (hD.triangle φ).mor₃ ≫ e.inv.hom₁⟦(1 : ℤ)⟧' := by
    rw [← e.hom.comm₃_assoc, ← Functor.map_comp, Iso.hom_inv_id_triangle_hom₁,
      CategoryTheory.Functor.map_id, Category.comp_id]
  rw [hT]
  infer_instance

/-- The third object of a cofibre triangle with invertible first map is zero. -/
theorem isZero_obj₃_of_isIso_mor₁ [Quasicategory C] {T : Triangle (hoFunctor.obj C)}
    (h : IsCofiberTriangle φ T) (h₁ : IsIso T.mor₁) : IsZero T.obj₃ := by
  obtain ⟨D, hD, ⟨e⟩⟩ := h
  have h₁' : IsIso (hD.triangle φ).mor₁ := by
    have he : (hD.triangle φ).mor₁ = e.inv.hom₁ ≫ T.mor₁ ≫ e.hom.hom₂ := by
      rw [e.hom.comm₁, Iso.inv_hom_id_triangle_hom₁_assoc]
    rw [he]
    infer_instance
  exact ((InfinityCat.isZero_hoObj hD.isZero_lower).of_iso
    (@asIso _ _ _ _ _ ((isIso_cofiberShapeHom_lower hD).1 h₁')).symm).of_iso (Triangle.π₃.mapIso e)

/-- In a stable ∞-category the triangle of an identity is a cofibre triangle with zero third
object. -/
theorem exists_isCofiberTriangle_id (hC : IsStableCategory C) (x : C _⦋0⦌) :
    ∃ (o : C _⦋0⦌) (g : hoObj x ⟶ hoObj o) (h : hoObj o ⟶ (hoObj x)⟦(1 : ℤ)⟧),
      IsZero (hoObj o) ∧ IsCofiberTriangle φ (Triangle.mk (𝟙 (hoObj x)) g h) := by
  have := hC.quasicategory
  obtain ⟨o, g, h, hT⟩ := exists_isCofiberTriangle (φ := φ) hC (𝟙 (hoObj x))
  exact ⟨o, g, h, isZero_obj₃_of_isIso_mor₁ hT (inferInstanceAs (IsIso (𝟙 _))), hT⟩

/-- In a stable ∞-category, whichever shift is suspension, the cofibre triangles are the
distinguished triangles of a triangulated structure on the homotopy category. -/
theorem exists_isTriangulated (hC : IsStableCategory C) :
    ∃ (_ : HasZeroObject (hoFunctor.obj C)) (_ : Preadditive (hoFunctor.obj C))
      (_ : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive)
      (_ : Pretriangulated (hoFunctor.obj C)), IsTriangulated (hoFunctor.obj C) ∧
        ∀ T : Triangle (hoFunctor.obj C),
          T ∈ distTriang (hoFunctor.obj C) ↔ IsCofiberTriangle φ T := by
  have := hC.quasicategory
  let := hoPreadditive hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC φ
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    isTriangulated_of_isCofiberTriangle φ hC fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩

/-- In a stable ∞-category the cofibre of a map `0 ⟶ y` is `y`. -/
theorem isIso_mor₂_of_isZero_obj₁ (hC : IsStableCategory C) {T : Triangle (hoFunctor.obj C)}
    (h : IsCofiberTriangle φ T) (h₁ : IsZero T.obj₁) : IsIso T.mor₂ := by
  obtain ⟨_, _, _, _, -, H⟩ := exists_isTriangulated (φ := φ) hC
  exact (T.isZero₁_iff_isIso₂ ((H T).2 h)).1 h₁

/-- In a stable ∞-category the cofibre of a zero map `x ⟶ y` is the direct sum of `y` and `x⟦1⟧`. -/
theorem exists_iso_biprod_of_mor₁_eq_zero (hC : IsStableCategory C)
    {T : Triangle (hoFunctor.obj C)} (h : IsCofiberTriangle φ T) :
    ∃ (_ : Preadditive (hoFunctor.obj C)) (_ : HasBinaryBiproducts (hoFunctor.obj C)),
      T.mor₁ = 0 → ∃ e : T.obj₃ ≅ T.obj₂ ⊞ T.obj₁⟦(1 : ℤ)⟧,
        T.mor₂ ≫ e.hom = biprod.inl ∧ T.mor₃ = e.hom ≫ biprod.snd := by
  obtain ⟨_, _, _, _, -, H⟩ := exists_isTriangulated (φ := φ) hC
  have := hC.quasicategory
  have := hasBinaryBiproducts_hoFunctor hC
  refine ⟨inferInstance, inferInstance, fun h₁ ↦ ?_⟩
  obtain ⟨e, he, he'⟩ := exists_iso_binaryBiproduct_of_distTriang T.rotate
    (rot_of_distTriang _ ((H T).2 h))
    (neg_eq_zero.2 <| (congrArg (shiftFunctor _ (1 : ℤ)).map h₁).trans (Functor.map_zero _ _ _))
  exact ⟨e, he, he'⟩

omit [HasShift (hoFunctor.obj C) ℤ] in
/-- Every stable ∞-category has a shift that is suspension, for which every morphism of the homotopy
category starts a cofibre triangle. -/
theorem exists_suspensionIso_of_stable (hC : IsStableCategory C) :
    ∃ (_ : HasShift (hoFunctor.obj C) ℤ)
      (ψ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))),
      ∀ {x y : C _⦋0⦌} (f : hoObj x ⟶ hoObj y),
        ∃ (z : C _⦋0⦌) (g : hoObj y ⟶ hoObj z) (h : hoObj z ⟶ (hoObj x)⟦(1 : ℤ)⟧),
          IsCofiberTriangle ψ (Triangle.mk f g h) :=
  ⟨suspensionHasShift hC, suspensionShiftIso hC,
    fun f ↦ @exists_isCofiberTriangle C (suspensionHasShift hC) (suspensionShiftIso hC) hC _ _ f⟩

omit [HasShift (hoFunctor.obj C) ℤ] in
/-- The preorder `0 < 1` has no zero object. -/
theorem not_isZeroVertex_arrow (v : (nerve (ULift.{u} (Fin 2))) _⦋0⦌) :
    ¬ IsZeroVertex (nerve (ULift.{u} (Fin 2))) v := by
  intro h
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective v
  rw [isZeroVertex_nerve_iff_isZero] at h
  have h₀ := leOfHom (h.to_ ⟨0⟩)
  have h₁ := leOfHom (h.from_ ⟨1⟩)
  exact absurd (ULift.down_le.2 (h₁.trans h₀)) (by decide)

omit [HasShift (hoFunctor.obj C) ℤ] in
/-- In the nerve of `0 < 1`, which has no zero object, no functor is suspension. -/
theorem isEmpty_suspensionIso_arrow :
    ∀ S : hoFunctor.obj (nerve (ULift.{u} (Fin 2))) ⥤ hoFunctor.obj (nerve (ULift.{u} (Fin 2))),
      IsEmpty (SuspensionIso (nerve (ULift.{u} (Fin 2))) S) := by
  refine fun S ↦ ⟨fun φ ↦ ?_⟩
  obtain ⟨s, -⟩ := φ.exists_section
  let F := s.app (op ⦋0⦌) (nerveEquiv.symm ⟨0⟩)
  exact not_isZeroVertex_arrow _ ((diagramVertex_mem_suspensionDiagrams_iff (homOfVertex F.1)).1
    ((diagramVertex_homOfVertex_eq F.1).symm ▸ F.2)).2

omit [HasShift (hoFunctor.obj C) ℤ] in
/-- For a section `s` of the upper left corner, the functor `e ∘ s` is suspension. -/
theorem nonempty_suspensionIso_section (hC : IsStableCategory C)
    {s : C ⟶ (suspensionDiagrams C : SSet.{u})} (hs : s ≫ suspensionSource C = 𝟙 C) :
    Nonempty (SuspensionIso C (hoFunctor.map (s ≫ suspensionTarget C)).toFunctor) :=
  ⟨(suspensionIsoEquivOfSection hC hs _).symm (Iso.refl _)⟩

omit [HasShift (hoFunctor.obj C) ℤ] in
/-- The suspension functor `e ∘ s` of a section `s` has exactly one natural isomorphism with the
last corner of suspension squares that is the identity at the squares of the section. -/
theorem existsUnique_suspensionIso_identity (hC : IsStableCategory C)
    {s : C ⟶ (suspensionDiagrams C : SSet.{u})} (hs : s ≫ suspensionSource C = 𝟙 C) :
    ∃! φ : SuspensionIso C (hoFunctor.map (s ≫ suspensionTarget C)).toFunctor,
      ∀ x, ∃ h, φ.hom.app ((hoFunctor.map s).toFunctor.obj x) = eqToHom h :=
  existsUnique_suspensionIso_section hC hs

/-- The cofibre triangles for two choices `φ` and `ψ` of the canonical isomorphisms differ by an
automorphism of the shift: another section only renames the suspension. -/
theorem isCofiberTriangle_change (hC : IsStableCategory C)
    (φ ψ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))) :
    ∃ α : shiftFunctor (hoFunctor.obj C) (1 : ℤ) ≅ shiftFunctor (hoFunctor.obj C) (1 : ℤ),
      ∀ T : Triangle (hoFunctor.obj C), IsCofiberTriangle ψ T ↔
        IsCofiberTriangle φ (.mk T.mor₁ T.mor₂ (T.mor₃ ≫ α.hom.app T.obj₁)) :=
  exists_iso_isCofiberTriangle_iff hC φ ψ

omit [HasShift (hoFunctor.obj C) ℤ] in
/-- The canonical isomorphisms are determined by those at the squares of a section `s` of the upper
left corner. -/
theorem suspensionIso_ext_section (hC : IsStableCategory C)
    {s : C ⟶ (suspensionDiagrams C : SSet.{u})} (hs : s ≫ suspensionSource C = 𝟙 C)
    {S : hoFunctor.obj C ⥤ hoFunctor.obj C} {φ ψ : SuspensionIso C S}
    (h : ∀ x, φ.hom.app ((hoFunctor.map s).toFunctor.obj x) =
      ψ.hom.app ((hoFunctor.map s).toFunctor.obj x)) : φ = ψ := by
  have := isEquivalence_hoFunctor_suspensionSource hC
  have e₀ : (hoFunctor.map s).toFunctor ⋙ (hoFunctor.map (suspensionSource C)).toFunctor =
      𝟭 _ := by
    rw [← Cat.Hom.comp_toFunctor, ← Functor.map_comp, hs, CategoryTheory.Functor.map_id]
    rfl
  refine (suspensionIsoEquiv hC S).injective (Iso.ext (NatTrans.ext (funext fun c ↦ ?_)))
  change φ.hom.app c = ψ.hom.app c
  let i := (hoFunctor.map (suspensionSource C)).toFunctor.preimageIso
    (eqToIso (Functor.congr_obj e₀ ((hoFunctor.map (suspensionSource C)).toFunctor.obj c)))
  rw [← cancel_epi (((hoFunctor.map (suspensionSource C)).toFunctor ⋙ S).map i.hom),
    φ.hom.naturality, ψ.hom.naturality, h]

end Triangles

/-! ### Suspension functors -/

/-- In a stable ∞-category the functors that are suspension are those induced by the suspension
functors of `C`. -/
theorem nonempty_suspensionIso_iff (hC : IsStableCategory C)
    (S : hoFunctor.obj C ⥤ hoFunctor.obj C) :
    Nonempty (SuspensionIso C S) ↔
      ∃ S' L : C ⟶ C, AreShiftFunctors C S' L ∧ (hoFunctor.map S').toFunctor = S := by
  constructor
  · rintro ⟨φ⟩
    obtain ⟨s, hs, h, -⟩ := φ.exists_section
    obtain ⟨_, L, -, hL⟩ := exists_areShiftFunctors hC
    exact ⟨_, L, ⟨⟨s, hs, rfl⟩, hL⟩, h⟩
  · rintro ⟨_, L, ⟨⟨s, hs, rfl⟩, -⟩, rfl⟩
    exact nonempty_suspensionIso_section hC hs

/-- In a stable ∞-category every functor isomorphic to suspension is suspension. -/
theorem nonempty_suspensionIso_of_iso (hC : IsStableCategory C)
    {S S' : hoFunctor.obj C ⥤ hoFunctor.obj C} (φ : SuspensionIso C S) (e : S' ≅ S) :
    Nonempty (SuspensionIso C S') :=
  ⟨(suspensionIsoEquiv hC S').symm (Functor.isoWhiskerLeft _ e ≪≫ φ.toIso)⟩

/-- In a stable ∞-category every natural isomorphism from `S` of the first corner of suspension
squares to their last corner is the canonical one of a section. -/
theorem existsUnique_suspensionIso_toIso (hC : IsStableCategory C)
    {S : hoFunctor.obj C ⥤ hoFunctor.obj C}
    (e : (hoFunctor.map (suspensionSource C)).toFunctor ⋙ S ≅
      (hoFunctor.map (suspensionTarget C)).toFunctor) :
    ∃! φ : SuspensionIso C S, φ.toIso = e :=
  (suspensionIsoEquiv hC S).bijective.existsUnique e

/-- A natural isomorphism from `P ⋙ S` to `Q` that is the identity at the target of an arrow sent to
an identity by `P` has at its source the image of the arrow under `Q` as inverse. -/
theorem exists_inv_app_eq {A B D : Type*} [Category* A] [Category* B] [Category* D] {P : A ⥤ B}
    {S : B ⥤ D} {Q : A ⥤ D} (e : P ⋙ S ≅ Q) {X Y : A} (f : X ⟶ Y) (h₀ : P.obj X = P.obj Y)
    (hP : P.map f = eqToHom h₀) (hY : ∃ h, e.hom.app Y = eqToHom h) {V W : D} (g : V ⟶ W)
    (hV : Q.obj X = V) (hW : W = Q.obj Y) (hg : Q.map f = eqToHom hV ≫ g ≫ eqToHom hW) :
    ∃ a b, e.inv.app X = eqToHom a ≫ g ≫ eqToHom b := by
  obtain ⟨h, hY⟩ := hY
  subst hV hW
  have n := e.hom.naturality f
  rw [Functor.comp_map, hP, hY, eqToHom_map, eqToHom_trans] at n
  refine ⟨rfl, h.symm.trans (congrArg S.obj h₀.symm), ?_⟩
  rw [← cancel_epi (e.hom.app X), Iso.hom_inv_id_app]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg ⊢
  rw [← hg, ← Category.assoc, ← n, eqToHom_trans, eqToHom_refl]

/-- In an ∞-category the canonical isomorphisms come from a natural transformation of functors to
`C`: one from the last corner of suspension squares to a suspension functor of the first corner. -/
theorem exists_transformation [Quasicategory C] {S : hoFunctor.obj C ⥤ hoFunctor.obj C}
    (φ : SuspensionIso C S) :
    ∃ (T : C ⟶ C) (h : (suspensionDiagrams C : SSet.{u}) ⊗ Δ[1] ⟶ C),
      (hoFunctor.map T).toFunctor = S ∧ ι₀ ≫ h = suspensionTarget C ∧
        ι₁ ≫ h = suspensionSource C ≫ T ∧ ∀ F : (suspensionDiagrams C : SSet.{u}) _⦋0⦌, ∃ a b,
          φ.inv.app (hoObj F) = eqToHom a ≫
            Truncated.HomotopyCategory.homMk (homotopyEdge h F).toTruncated ≫ eqToHom b := by
  obtain ⟨s, hs, hS, hid⟩ := φ.exists_section
  have hp : trivialFibrations (suspensionSource C) := by
    rw [trivialFibrations, rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact hasLiftingProperty_boundary_of_isInitialOver isInitialOver_suspensionFirstCorner
      (fun c ↦ ⟨s.app _ c, congrArg (fun f : C ⟶ C ↦ f.app _ c) hs⟩) n
  obtain ⟨H, h₀, h₁, hH, -⟩ := exists_invertibleTransformation_of_comp_eq hp
    (f := 𝟙 (suspensionDiagrams C : SSet.{u})) (g := suspensionSource C ≫ s) (by simp [hs])
  refine ⟨s ≫ suspensionTarget C, H ≫ suspensionTarget C, hS, by rw [reassoc_of% h₀],
    by rw [reassoc_of% h₁], fun F ↦ ?_⟩
  have e₀ : (ι₀ ≫ H).app _ F = F := congrArg (fun f ↦ f.app _ F) h₀
  have e₁ : (ι₁ ≫ H).app _ F = s.app _ ((suspensionSource C).app _ F) :=
    congrArg (fun f ↦ f.app _ F) h₁
  let E : Edge F (s.app _ ((suspensionSource C).app _ F)) := Edge.mk (homotopyEdge H F).edge
    ((homotopyEdge H F).src_eq.trans e₀) ((homotopyEdge H F).tgt_eq.trans e₁)
  have hP : (hoFunctor.map (suspensionSource C)).toFunctor.map
      (Truncated.HomotopyCategory.homMk E.toTruncated) =
        eqToHom (congrArg hoObj (congrArg (fun f : C ⟶ C ↦
          f.app _ ((suspensionSource C).app _ F)) hs).symm) :=
    homMk_eq_eqToHom_of_degenerate (E.map (suspensionSource C))
      ((congrArg (fun f ↦ f.app _ ((suspensionDiagrams C : SSet.{u}).σ 0 F,
        SSet.yonedaEquiv (𝟙 Δ[1]))) hH).trans
          (NatTrans.naturality_apply (suspensionSource C) (SimplexCategory.σ 0).op F)) _
  exact exists_inv_app_eq φ.toIso (Truncated.HomotopyCategory.homMk E.toTruncated) _ hP
    (hid (hoObj ((suspensionSource C).app _ F)))
    (Truncated.HomotopyCategory.homMk (homotopyEdge (H ≫ suspensionTarget C) F).toTruncated)
    (congrArg (fun x ↦ hoObj ((suspensionTarget C).app _ x)) e₀.symm)
    (congrArg (fun x ↦ hoObj ((suspensionTarget C).app _ x)) e₁)
    (TwoCells.eqToHom_homMk_eqToHom (homotopyEdge (H ≫ suspensionTarget C) F).toTruncated
      (E.map (suspensionTarget C)).toTruncated rfl _ _).symm

/-- The canonical isomorphisms, read backwards, are the components of one natural transformation. -/
theorem exists_transformation_arrow [Quasicategory C] {S : hoFunctor.obj C ⥤ hoFunctor.obj C}
    (φ : SuspensionIso C S) :
    ∃ (T : C ⟶ C) (h : (suspensionDiagrams C : SSet.{u}) ⊗ Δ[1] ⟶ C),
      (hoFunctor.map T).toFunctor = S ∧ ι₀ ≫ h = suspensionTarget C ∧
        ι₁ ≫ h = suspensionSource C ≫ T ∧ ∀ F : (suspensionDiagrams C : SSet.{u}) _⦋0⦌,
          Arrow.mk (φ.inv.app (hoObj F)) =
            Arrow.mk (Truncated.HomotopyCategory.homMk (homotopyEdge h F).toTruncated) := by
  obtain ⟨T, h, hT, h₀, h₁, H⟩ := exists_transformation φ
  refine ⟨T, h, hT, h₀, h₁, fun F ↦ ?_⟩
  obtain ⟨a, b, e⟩ := H F
  exact (Arrow.mk_eq_mk_iff _ _).2 ⟨a, b.symm, e⟩

/-- The canonical isomorphism of the transpose of a suspension square is the opposite one. -/
theorem suspensionIso_transposition [Quasicategory C] [Preadditive (hoFunctor.obj C)]
    (hC : IsStableCategory C) {S : hoFunctor.obj C ⥤ hoFunctor.obj C} (φ : SuspensionIso C S)
    (s : (suspensionDiagrams C : SSet.{u}) _⦋0⦌) :
    ∃ h h', φ.hom.app (hoObj ((suspensionTransposition C).app _ s)) =
      eqToHom h ≫ (-(φ.hom.app (hoObj s))) ≫ eqToHom h' :=
  ⟨_, _, suspensionIso_hom_app_transposition hC φ s⟩

/-- As an arrow, the canonical isomorphism of the transpose is the negative of the given one. -/
theorem suspensionIso_transposition_arrow [Quasicategory C] [Preadditive (hoFunctor.obj C)]
    (hC : IsStableCategory C) {S : hoFunctor.obj C ⥤ hoFunctor.obj C} (φ : SuspensionIso C S)
    (s : (suspensionDiagrams C : SSet.{u}) _⦋0⦌) :
    Arrow.mk (φ.hom.app (hoObj ((suspensionTransposition C).app _ s))) =
      Arrow.mk (-(φ.hom.app (hoObj s))) := by
  obtain ⟨h, h', e⟩ := suspensionIso_transposition hC φ s
  exact (Arrow.mk_eq_mk_iff _ _).2 ⟨h, h'.symm, e⟩

/-- Read with its coordinates exchanged, the outer rectangle of a cofibre diagram gives a cofibre
triangle once the sign of the connecting map is changed. -/
theorem isCofiberTriangle_transposition [Quasicategory C] [Preadditive (hoFunctor.obj C)]
    [HasShift (hoFunctor.obj C) ℤ] {φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))}
    (hC : IsStableCategory C) {D : Δ[2] ⊗ Δ[1] ⟶ C} (hD : IsCofiberDiagram D) :
    ∃ (ht : diagramVertex (squareTransposition ≫ SSet.stdSimplex.δ 1 ▷ Δ[1] ≫ D) ∈
        (suspensionDiagrams C).obj (op ⦋0⦌)) (h h' : _),
      IsCofiberTriangle φ (Triangle.mk (cofiberShapeHom D 0 0 1 0) (cofiberShapeHom D 1 0 1 1)
        (-(cofiberShapeHom D 1 1 2 1 ≫ eqToHom h ≫
          φ.inv.app (hoObj (X := (suspensionDiagrams C : SSet.{u})) ⟨_, ht⟩) ≫
            (shiftFunctor (hoFunctor.obj C) (1 : ℤ)).map (eqToHom h')))) := by
  obtain ⟨ht, h, h', e⟩ := exists_transposition_eq_neg hC φ hD
  exact ⟨ht, h, h', D, hD, ⟨eqToIso (congrArg (Triangle.mk _ _) (neg_eq_iff_eq_neg.2 e))⟩⟩

/-- The outer rectangle of a cofibre diagram with its coordinates exchanged. -/
abbrev transposedRectangle (D : Δ[2] ⊗ Δ[1] ⟶ C) : Δ[1] ⊗ Δ[1] ⟶ C :=
  squareTransposition ≫ SSet.stdSimplex.δ 1 ▷ Δ[1] ≫ D

/-- The triangle of a cofibre diagram whose outer rectangle is read with its coordinates
exchanged. -/
def transposedTriangle [HasShift (hoFunctor.obj C) ℤ]
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))) (D : Δ[2] ⊗ Δ[1] ⟶ C)
    (ht : diagramVertex (transposedRectangle D) ∈ (suspensionDiagrams C).obj (op ⦋0⦌)) :
    Triangle (hoFunctor.obj C) :=
  Triangle.mk (cofiberShapeHom D 0 0 1 0) (cofiberShapeHom D 1 0 1 1)
    (cofiberShapeHom D 1 1 2 1 ≫
      eqToHom (congrArg hoObj (value_app_diagramVertex (transposedRectangle D)
        (unitSquareVertex 1 1)).symm) ≫
      φ.inv.app (hoObj (X := (suspensionDiagrams C : SSet.{u})) ⟨_, ht⟩) ≫
      (shiftFunctor (hoFunctor.obj C) (1 : ℤ)).map (eqToHom (congrArg hoObj
        (value_app_diagramVertex (transposedRectangle D) (unitSquareVertex 0 0)))))

/-- That triangle is a cofibre triangle once the sign of its connecting map is changed. -/
theorem isCofiberTriangle_neg_transposedTriangle [Quasicategory C] [Preadditive (hoFunctor.obj C)]
    [HasShift (hoFunctor.obj C) ℤ] {φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))}
    (hC : IsStableCategory C) {D : Δ[2] ⊗ Δ[1] ⟶ C} (hD : IsCofiberDiagram D) :
    ∃ ht, IsCofiberTriangle φ (Triangle.mk (transposedTriangle φ D ht).mor₁
      (transposedTriangle φ D ht).mor₂ (-(transposedTriangle φ D ht).mor₃)) := by
  obtain ⟨ht, h, h', H⟩ := isCofiberTriangle_transposition hC hD
  exact ⟨ht, H⟩

/-! ### The derived ∞-category -/

section Derived

open FurtherTheory.DerivedInfinityCategory DerivedHo

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- In the derived ∞-category of an abelian category suspension shifts complexes by one. -/
theorem nonempty_toDerived_suspension [HasDerivedCategory.{w} A]
    {S : hoFunctor.obj (derivedInfinityCategory A) ⥤ hoFunctor.obj (derivedInfinityCategory A)}
    (φ : SuspensionIso (derivedInfinityCategory A) S) (x : (derivedInfinityCategory A) _⦋0⦌) :
    Nonempty ((toDerived A).obj (S.obj (hoObj x)) ≅
      ((toDerived A).obj (hoObj x))⟦(1 : ℤ)⟧) := by
  obtain ⟨y, ⟨F, hF, rfl, rfl⟩, ⟨e⟩⟩ := exists_isSuspension_derived_iso x
  obtain ⟨i⟩ := nonempty_iso_corner φ F hF
  exact ⟨(toDerived A).mapIso i ≪≫ toDerivedObjIso _ ≪≫ e ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso (toDerivedObjIso _).symm⟩

/-- In the derived ∞-category a chain map starts a cofibre triangle whose third object has the
homology of the mapping cone. -/
theorem exists_isCofiberTriangle_mappingCone
    [HasShift (hoFunctor.obj (derivedInfinityCategory A)) ℤ]
    {φ : SuspensionIso (derivedInfinityCategory A)
      (shiftFunctor (hoFunctor.obj (derivedInfinityCategory A)) (1 : ℤ))}
    {x y : (derivedInfinityCategory A) _⦋0⦌} (g : Edge x y)
    (f : complexOf x ⟶ complexOf y) (hf : g.edge.1 = DGNerve.chainEdge f) :
    ∃ (z : (derivedInfinityCategory A) _⦋0⦌) (b : hoObj y ⟶ hoObj z)
      (c : hoObj z ⟶ (hoObj x)⟦(1 : ℤ)⟧),
      IsCofiberTriangle φ (Triangle.mk (Truncated.HomotopyCategory.homMk g.toTruncated) b c) ∧
        ∀ i, Nonempty ((complexOf z).homology i ≅
          (CochainComplex.mappingCone f).homology i) := by
  obtain ⟨z, htop, hz, hpo, h⟩ := hasConeCofibres_derived A g f hf
  obtain ⟨D, hD, rfl⟩ :=
    exists_cofibreDiagram_of_square (isStableCategory_derivedInfinityCategory A) z hz hpo
  have hg : D.app _ (cofiberShapeEdge 0 0 1 0).edge = g.edge := by
    rw [← htop]
    exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l ↦ by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun _ ↦ rfl))
  obtain rfl : D.app _ (cofiberShapeVertex 0 0) = x :=
    ((cofiberShapeEdge 0 0 1 0).map D).src_eq.symm.trans
      ((congrArg ((derivedInfinityCategory A).δ 1) hg).trans g.src_eq)
  obtain rfl : D.app _ (cofiberShapeVertex 1 0) = y :=
    ((cofiberShapeEdge 0 0 1 0).map D).tgt_eq.symm.trans
      ((congrArg ((derivedInfinityCategory A).δ 0) hg).trans g.tgt_eq)
  obtain rfl : (cofiberShapeEdge 0 0 1 0).map D = g := Edge.ext hg
  exact ⟨_, _, _, ⟨D, hD, ⟨Iso.refl _⟩⟩, fun i ↦ (h i).map fun e ↦ HomologicalComplex.homologyMapIso
    (eqToIso (congrArg complexOf (cofiberShapeSquare_app_vertex D 2 1 1).symm)) i ≪≫ e⟩

/-- In an ∞-category no triangle `x = x = x` on a nonzero object is a cofibre triangle. -/
theorem not_isCofiberTriangle_id_id [Quasicategory C] [HasShift (hoFunctor.obj C) ℤ]
    {φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))} {X : hoFunctor.obj C}
    (hX : ¬ IsZero X) (h : X ⟶ X⟦(1 : ℤ)⟧) :
    ¬ IsCofiberTriangle φ (Triangle.mk (𝟙 X) (𝟙 X) h) := by
  intro hT
  obtain ⟨⟨o, a, b, ho, e⟩, -⟩ := factors_through_zero hT
  have hz := InfinityCat.isZero_hoObj ho
  exact hX (hz.of_iso ⟨a, b, e.symm.trans (Category.id_comp _), hz.eq_of_src _ _⟩)

/-- The derived ∞-category of abelian groups has a shift that is suspension, for which every
morphism starts a cofibre triangle. -/
theorem exists_suspensionIso_derived_int :
    ∃ (_ : HasShift (hoFunctor.obj (derivedInfinityCategory (ModuleCat.{0} ℤ))) ℤ)
      (φ : SuspensionIso (derivedInfinityCategory (ModuleCat.{0} ℤ))
        (shiftFunctor (hoFunctor.obj (derivedInfinityCategory (ModuleCat.{0} ℤ))) (1 : ℤ))),
      ∀ (x y : (derivedInfinityCategory (ModuleCat.{0} ℤ)) _⦋0⦌) (f : hoObj x ⟶ hoObj y),
        ∃ (z : (derivedInfinityCategory (ModuleCat.{0} ℤ)) _⦋0⦌) (g : hoObj y ⟶ hoObj z)
          (h : hoObj z ⟶ (hoObj x)⟦(1 : ℤ)⟧), IsCofiberTriangle φ (Triangle.mk f g h) := by
  obtain ⟨i, φ, h⟩ :=
    exists_suspensionIso_of_stable (isStableCategory_derivedInfinityCategory (ModuleCat.{0} ℤ))
  exact ⟨i, φ, fun x y f ↦ h f⟩

/-- In the derived ∞-category of abelian groups there is an object `x`, the group `ℤ`, for which
`x = x = x` is no cofibre triangle, whatever the connecting map. -/
theorem exists_not_isCofiberTriangle_derived_int :
    ∃ x : (derivedInfinityCategory (ModuleCat.{0} ℤ)) _⦋0⦌,
      Nonempty ((derivedUnderlying (ModuleCat.{0} ℤ) x).homology 0 ≅ ModuleCat.of ℤ ℤ) ∧
      ∀ (_ : HasShift (hoFunctor.obj (derivedInfinityCategory (ModuleCat.{0} ℤ))) ℤ)
        (φ : SuspensionIso (derivedInfinityCategory (ModuleCat.{0} ℤ))
          (shiftFunctor (hoFunctor.obj (derivedInfinityCategory (ModuleCat.{0} ℤ))) (1 : ℤ)))
        (h : hoObj x ⟶ (hoObj x)⟦(1 : ℤ)⟧),
        ¬ IsCofiberTriangle φ (Triangle.mk (𝟙 (hoObj x)) (𝟙 (hoObj x)) h) := by
  have := quasicategory_derivedInfinityCategory (ModuleCat.{0} ℤ)
  obtain ⟨x, -, ⟨e⟩⟩ := exists_single_vertex.{0} (ModuleCat.of ℤ ℤ) 0
  refine ⟨x, ⟨e⟩, fun _ φ h ↦ not_isCofiberTriangle_id_id (fun hx ↦ ?_) h⟩
  have h₀ := (isZero_homology_of_subsingleton_end ⟨hx.eq_of_src⟩ 0).of_iso e.symm
  exact one_ne_zero (α := ℤ) (congrArg (fun k : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ ↦ k.hom (1 : ℤ))
    (h₀.eq_of_src (𝟙 _) 0))

/-- In the derived ∞-category of abelian groups there is an object `x`, the group `ℤ`, for which a
cofibre triangle on multiplication by three is none with the opposite connecting map. -/
theorem exists_not_isCofiberTriangle_neg :
    ∃ x : (derivedInfinityCategory (ModuleCat.{0} ℤ)) _⦋0⦌,
      Nonempty ((derivedUnderlying (ModuleCat.{0} ℤ) x).homology 0 ≅ ModuleCat.of ℤ ℤ) ∧
      ∀ (_ : Preadditive (hoFunctor.obj (derivedInfinityCategory (ModuleCat.{0} ℤ))))
        (_ : HasShift (hoFunctor.obj (derivedInfinityCategory (ModuleCat.{0} ℤ))) ℤ)
        (φ : SuspensionIso (derivedInfinityCategory (ModuleCat.{0} ℤ))
          (shiftFunctor (hoFunctor.obj (derivedInfinityCategory (ModuleCat.{0} ℤ))) (1 : ℤ)))
        (z : hoFunctor.obj (derivedInfinityCategory (ModuleCat.{0} ℤ))) (g : hoObj x ⟶ z)
        (h : z ⟶ (hoObj x)⟦(1 : ℤ)⟧),
        IsCofiberTriangle φ (Triangle.mk ((3 : ℤ) • 𝟙 (hoObj x)) g h) →
          ¬ IsCofiberTriangle φ (Triangle.mk ((3 : ℤ) • 𝟙 (hoObj x)) g (-h)) := by
  obtain ⟨x, hx, H⟩ := exists_end_int
  refine ⟨x, hx, fun _ _ φ z g h h₁ h₂ ↦ ?_⟩
  obtain ⟨f, hf, h1⟩ := H ‹_›
  have hC := isStableCategory_derivedInfinityCategory (ModuleCat.{0} ℤ)
  have := hC.quasicategory
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC φ
  obtain ⟨r, hr⟩ := exists_smul_eq_id h₁ h₂ fun e he ↦ hf (by
    have := congrArg f he
    rw [map_zsmul, map_zero, smul_eq_mul] at this
    rw [map_zero]
    omega)
  have := congrArg f hr
  rw [map_zsmul, h1, smul_eq_mul] at this
  omega

/-- In the derived ∞-category of abelian groups there is a cofibre diagram whose outer rectangle,
read with its coordinates exchanged, gives no cofibre triangle. -/
theorem exists_not_isCofiberTriangle_transposition :
    ∃ (_ : HasShift (hoFunctor.obj (derivedInfinityCategory (ModuleCat.{0} ℤ))) ℤ)
      (φ : SuspensionIso (derivedInfinityCategory (ModuleCat.{0} ℤ))
        (shiftFunctor (hoFunctor.obj (derivedInfinityCategory (ModuleCat.{0} ℤ))) (1 : ℤ)))
      (D : Δ[2] ⊗ Δ[1] ⟶ derivedInfinityCategory (ModuleCat.{0} ℤ)) (_ : IsCofiberDiagram D)
      (ht : diagramVertex (squareTransposition ≫ SSet.stdSimplex.δ 1 ▷ Δ[1] ≫ D) ∈
        (suspensionDiagrams (derivedInfinityCategory (ModuleCat.{0} ℤ))).obj (op ⦋0⦌)) (h h' : _),
      ¬ IsCofiberTriangle φ (Triangle.mk (cofiberShapeHom D 0 0 1 0) (cofiberShapeHom D 1 0 1 1)
        (cofiberShapeHom D 1 1 2 1 ≫ eqToHom h ≫
          φ.inv.app (hoObj
            (X := (suspensionDiagrams (derivedInfinityCategory (ModuleCat.{0} ℤ)) : SSet.{1}))
            ⟨_, ht⟩) ≫ (shiftFunctor _ (1 : ℤ)).map (eqToHom h'))) := by
  have hC := isStableCategory_derivedInfinityCategory (ModuleCat.{0} ℤ)
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  obtain ⟨x, -, H⟩ := exists_not_isCofiberTriangle_neg
  obtain ⟨z, g, h, hT⟩ :=
    exists_isCofiberTriangle (φ := suspensionShiftIso hC) hC ((3 : ℤ) • 𝟙 (hoObj x))
  exact ⟨_, _, exists_not_isCofiberTriangle_of_neg hC hT (H _ _ _ _ _ _ hT)⟩

/-- In the derived ∞-category of abelian groups such a triangle need not be a cofibre triangle. -/
theorem exists_not_isCofiberTriangle_transposedTriangle :
    ∃ (_ : HasShift (hoFunctor.obj (derivedInfinityCategory (ModuleCat.{0} ℤ))) ℤ)
      (φ : SuspensionIso (derivedInfinityCategory (ModuleCat.{0} ℤ))
        (shiftFunctor (hoFunctor.obj (derivedInfinityCategory (ModuleCat.{0} ℤ))) (1 : ℤ)))
      (D : Δ[2] ⊗ Δ[1] ⟶ derivedInfinityCategory (ModuleCat.{0} ℤ)) (_ : IsCofiberDiagram D)
      (ht : _), ¬ IsCofiberTriangle φ (transposedTriangle φ D ht) := by
  obtain ⟨i, φ, D, hD, ht, h, h', H⟩ := exists_not_isCofiberTriangle_transposition
  exact ⟨i, φ, D, hD, ht, H⟩

end Derived

end

end InfinityFoundations.StableHomotopyCategorySanity
