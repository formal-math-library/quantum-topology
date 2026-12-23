import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Bridge.Proofs.KhovanovRozansky.CobordismClass
import Canon.Lemmas.Knot.Cobordism.AmbientTrack
import Canon.Lemmas.SingularHomology.EulerUniverse
import Canon.Bridge.Proofs.Knot.Cobordism
import Canon.Knot.CobordismCategory

/-!
# The functor of link homology on link cobordisms

The five clauses of the functoriality of `Hₙ` on links of period one give a functor on
`Knot.LinkCob`.  Every link is isotopic to one on which a diagram is drawn; the object of a link
is the homology of such a diagram, and the morphism of a cobordism is that of its translation,
carried along the isotopies.  Between links with drawn diagrams it is the class of any map of the
translated cobordism (`functor_map_eq`).

## Main results

* `Knot.Link.exists_isotopicB_drawing`: every link is isotopic to a link with a drawn diagram.
* `KhovanovRozansky.functor`: the functor.
* `KhovanovRozansky.drawingIso`: its values on links with drawn diagrams.
* `KhovanovRozansky.functor_map_eq`: its value on a cobordism between such links.
* `KhovanovRozansky.hasDegree_functor_map`: the degree of the map of a cobordism.
* `KhovanovRozansky.exists_iso_homologyObj`: its values on links with diagrams.
-/

noncomputable section

open scoped Manifold
open CategoryTheory GradedModule

namespace Knot.Link

variable {m : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- A diagram of a link is drawn, after translation, on an isotopic link. -/
theorem exists_isotopicB_drawing_of_isDiagramOf {P : Diagram.PD} {o : P.Orientation}
    (h : P.IsDiagramOf o L) :
    ∃ L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m,
      L.IsotopicB L' ∧ Nonempty ((P.toLinkDiagram o).Drawing L'.toPeriodOne) := by
  obtain ⟨D, hP, L', hL, hD⟩ := h
  exact ⟨L', hL, (hP.isProjectionOf_toLinkDiagram hD).nonempty_drawing⟩

/-- Every link is isotopic to a link with a drawn diagram. -/
theorem exists_isotopicB_drawing (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :
    ∃ (L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (D : Canon.LinkDiagram),
      L.IsotopicB L' ∧ Nonempty (D.Drawing L'.toPeriodOne) := by
  obtain ⟨D, hD⟩ :=
    (Canon.LinkHomology.KhovanovRozansky.khovanovRozanskyHomology_functorial_proved 1
      one_pos).1 L.toPeriodOne
  obtain ⟨P, o, hP⟩ := Diagram.PD.exists_toLinkDiagram_isIso_of_represents hD
  obtain ⟨L', hL, hV⟩ :=
    exists_isotopicB_drawing_of_isDiagramOf (Diagram.PD.isDiagramOf_iff_represents.2
      (hD.of_isIso hP.symm))
  exact ⟨L', _, hL, hV⟩

end Knot.Link

namespace KhovanovRozansky

open Canon.LinkHomology.KhovanovRozansky

variable {n : ℕ} (hn : 0 < n) {X Y Z : Knot.LinkCob} {D D' D'' : Canon.LinkDiagram}

/-- The morphism of a class of cobordisms between diagrams drawn on its ends. -/
def drawnMap (V : D.Drawing X.2.toPeriodOne) (V' : D'.Drawing Y.2.toPeriodOne) (f : X ⟶ Y) :
    homologyObj n D ⟶ homologyObj n D' :=
  Quot.lift (fun S : Knot.LinkCobordism X.2 Y.2 => cobordismClass hn S.toSlab V V')
    (fun _ _ h => cobordismClass_congr hn
      (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab h) V V') f

/-- The morphism of an identity is the identity. -/
theorem drawnMap_id (V : D.Drawing X.2.toPeriodOne) :
    drawnMap hn V V (𝟙 X) = 𝟙 (homologyObj n D) :=
  cobordismClass_cylinder hn (Knot.LinkCobordism.isCylinder_toSlab X.2) V

/-- The morphism of a composite is the composite of the morphisms. -/
theorem drawnMap_comp (V : D.Drawing X.2.toPeriodOne) (V' : D'.Drawing Y.2.toPeriodOne)
    (V'' : D''.Drawing Z.2.toPeriodOne) (f : X ⟶ Y) (g : Y ⟶ Z) :
    drawnMap hn V V'' (f ≫ g) = drawnMap hn V V' f ≫ drawnMap hn V' V'' g := by
  rcases f with ⟨S⟩
  rcases g with ⟨S'⟩
  exact cobordismClass_composite hn
    (Knot.LinkCobordism.isComposite_toSlab S S') V V' V''

/-- An isomorphism of links with drawn diagrams gives one of their homologies. -/
def drawnIso (V : D.Drawing X.2.toPeriodOne) (V' : D'.Drawing Y.2.toPeriodOne) (a : X ≅ Y) :
    homologyObj n D ≅ homologyObj n D' where
  hom := drawnMap hn V V' a.hom
  inv := drawnMap hn V' V a.inv
  hom_inv_id := by rw [← drawnMap_comp, a.hom_inv_id, drawnMap_id]
  inv_hom_id := by rw [← drawnMap_comp, a.inv_hom_id, drawnMap_id]

/-- The morphism underlying the isomorphism of homologies. -/
theorem drawnIso_hom (V : D.Drawing X.2.toPeriodOne) (V' : D'.Drawing Y.2.toPeriodOne)
    (a : X ≅ Y) : (drawnIso hn V V' a).hom = drawnMap hn V V' a.hom := rfl

variable (X) in
/-- A chosen link with a drawn diagram for each link. -/
def drawnLink : Knot.LinkCob := ⟨X.1, X.2.exists_isotopicB_drawing.choose⟩

variable (X) in
/-- The chosen diagram of each link. -/
def chosenDiagram : Canon.LinkDiagram := X.2.exists_isotopicB_drawing.choose_spec.choose

variable (X) in
/-- The drawing of the chosen diagram. -/
def chosenDrawing : (chosenDiagram X).Drawing (drawnLink X).2.toPeriodOne :=
  Classical.choice X.2.exists_isotopicB_drawing.choose_spec.choose_spec.2

variable (X) in
/-- A motion carries each link to the chosen one. -/
theorem exists_motion_drawnLink :
    ∃ ψ : Knot.AmbientMotion, ∀ i t, ψ.toFun 1 (X.2 i t) = (drawnLink X).2 i t :=
  Knot.AmbientMotion.exists_of_isotopic X.2.exists_isotopicB_drawing.choose_spec.choose_spec.1

variable (X) in
/-- The isomorphism of a link to the chosen one, by the track of a motion. -/
def toDrawnLink : X ≅ drawnLink X :=
  (exists_motion_drawnLink X).choose.trackIso (exists_motion_drawnLink X).choose_spec

/-- **The functor of link homology.**  A link goes to the homology of the chosen diagram, a class
of cobordisms to the morphism of its translation between the chosen diagrams. -/
def functor : Knot.LinkCob ⥤ ProjCat.{0} ℚ (ℤ × ℤ) where
  obj X := homologyObj n (chosenDiagram X)
  map {X Y} f := drawnMap hn (chosenDrawing X) (chosenDrawing Y)
    ((toDrawnLink X).inv ≫ f ≫ (toDrawnLink Y).hom)
  map_id X := by rw [Category.id_comp, Iso.inv_hom_id, drawnMap_id]
  map_comp f g := by rw [← drawnMap_comp]; simp

/-- The object of a link with a drawn diagram is the homology of that diagram. -/
def drawingIso (V : D.Drawing X.2.toPeriodOne) : (functor hn).obj X ≅ homologyObj n D :=
  drawnIso hn (chosenDrawing X) V (toDrawnLink X).symm

/-- Between links with drawn diagrams the functor is the morphism of the translated class. -/
theorem functor_map_eq (V : D.Drawing X.2.toPeriodOne) (V' : D'.Drawing Y.2.toPeriodOne)
    (f : X ⟶ Y) :
    (functor hn).map f = (drawingIso hn V).hom ≫ drawnMap hn V V' f ≫ (drawingIso hn V').inv := by
  simp only [functor, drawingIso, drawnIso, Iso.symm_hom, Iso.symm_inv, ← drawnMap_comp]

/-- The morphism of a cobordism between drawn diagrams has the bidegree `(0, (1 - n) χ)`. -/
theorem hasDegree_drawnMap_mk (V : D.Drawing X.2.toPeriodOne) (V' : D'.Drawing Y.2.toPeriodOne)
    (S : Knot.LinkCobordism X.2 Y.2) :
    ProjCat.HasDegree (drawnMap hn V V' (Quot.mk _ S))
      (0, (1 - (n : ℤ)) * AlgebraicTopology.eulerCharacteristic S.surface) := by
  rw [← Knot.LinkCobordism.eulerCharacteristic_toSlab]
  exact hasDegree_cobordismClass hn _ V V'

/-- The morphism of a cobordism, carried along tracks to drawn diagrams, has the bidegree
`(0, (1 - n) χ)`. -/
theorem hasDegree_drawnMap_conj {p q : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) p}
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) p}
    {M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) q}
    {M' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) q}
    (ψ φ : Knot.AmbientMotion) (h : ∀ i t, ψ.toFun 1 (L i t) = L' i t)
    (h' : ∀ i t, φ.toFun 1 (M i t) = M' i t) (V : D.Drawing L'.toPeriodOne)
    (V' : D'.Drawing M'.toPeriodOne) (S : Knot.LinkCobordism L M) :
    ProjCat.HasDegree
      (drawnMap hn (X := ⟨p, L'⟩) (Y := ⟨q, M'⟩) V V'
        ((ψ.trackIso h).inv ≫ @CategoryStruct.comp Knot.LinkCob _ ⟨p, L⟩ ⟨q, M⟩ ⟨q, M'⟩
          (Quot.mk _ S) (φ.trackIso h').hom))
      (0, (1 - (n : ℤ)) * AlgebraicTopology.eulerCharacteristic S.surface) := by
  show ProjCat.HasDegree
    (cobordismClass hn ((ψ.track h).reverse.stack (S.stack (φ.track h'))).toSlab V V') _
  obtain ⟨e⟩ := ψ.nonempty_homeomorph_surface_conj φ h h' S
  rw [AlgebraicTopology.eulerCharacteristic_congr e,
    ← Knot.LinkCobordism.eulerCharacteristic_toSlab]
  exact hasDegree_cobordismClass hn _ V V'

/-- The morphism of a cobordism has the bidegree `(0, (1 - n) χ)`. -/
theorem hasDegree_functor_map (S : Knot.LinkCobordism X.2 Y.2) :
    ProjCat.HasDegree ((functor hn).map (X := X) (Y := Y) (Quot.mk _ S))
      (0, (1 - (n : ℤ)) * AlgebraicTopology.eulerCharacteristic S.surface) :=
  hasDegree_drawnMap_conj hn _ _ (exists_motion_drawnLink X).choose_spec
    (exists_motion_drawnLink Y).choose_spec (chosenDrawing X) (chosenDrawing Y) S

include hn in
/-- The surface of a product cobordism adds nothing to degrees. -/
theorem mul_eulerCharacteristic_cylinder {p : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) p) :
    (1 - (n : ℤ)) *
      AlgebraicTopology.eulerCharacteristic (Knot.LinkCobordism.cylinder L).surface = 0 := by
  obtain ⟨L', D, hL, ⟨V⟩⟩ := L.exists_isotopicB_drawing
  obtain ⟨ψ, hψ⟩ := Knot.AmbientMotion.exists_of_isotopic hL
  obtain ⟨e⟩ := ψ.nonempty_homeomorph_surface_cylinder hψ
  rw [AlgebraicTopology.eulerCharacteristic_congr e,
    ← Knot.LinkCobordism.eulerCharacteristic_toSlab]
  have hS := Knot.LinkCobordism.isCylinder_toSlab L'
  obtain ⟨φ, hφ⟩ := exists_isCobordismMap hn (Knot.LinkCobordism.cylinder L').toSlab V V
  obtain ⟨a, ha, h⟩ := (khovanovRozanskyHomology_functorial_proved n hn).2.2.2.1 _ _ hS _ V φ hφ
  rw [← ((((khovanovRozanskyHomology_functorial_proved n hn).2.2.1 _ _ _).2 _ _ V V).2 φ hφ).1, h]
  rfl

/-- The isomorphism at a link with a drawn diagram has bidegree zero. -/
theorem hasDegree_drawingIso (V : D.Drawing X.2.toPeriodOne) :
    ProjCat.HasDegree (drawingIso hn V).hom 0 := by
  obtain ⟨e⟩ := (exists_motion_drawnLink X).choose.nonempty_homeomorph_surface_reverse_track
    (exists_motion_drawnLink X).choose_spec
  have key := hasDegree_drawnMap_mk hn (X := drawnLink X) (Y := X) (chosenDrawing X) V
    ((exists_motion_drawnLink X).choose.track (exists_motion_drawnLink X).choose_spec).reverse
  have hz := (congrArg ((1 - (n : ℤ)) * ·)
    (AlgebraicTopology.eulerCharacteristic_congr e).symm).trans
    (mul_eulerCharacteristic_cylinder hn X.2)
  rw [drawingIso, drawnIso_hom]
  exact (congrArg (fun d => ProjCat.HasDegree
    (drawnMap hn (chosenDrawing X) V (toDrawnLink X).inv) ((0 : ℤ), d)) hz).mp key

/-- The value at a link of the functor is, in bidegree zero, the homology of every translated
diagram of the link. -/
theorem exists_iso_homologyObj {P : Diagram.PD} {o : P.Orientation} (h : P.IsDiagramOf o X.2) :
    ∃ e : (functor hn).obj X ≅ homologyObj n (P.toLinkDiagram o),
      ProjCat.HasDegree e.hom 0 := by
  obtain ⟨L', hL, ⟨V⟩⟩ := Knot.Link.exists_isotopicB_drawing_of_isDiagramOf h
  obtain ⟨φ, hφ⟩ := Knot.AmbientMotion.exists_of_isotopic hL
  let Y : Knot.LinkCob := ⟨X.1, L'⟩
  let T : X ≅ Y := φ.trackIso hφ
  refine ⟨drawnIso hn (Y := Y) (chosenDrawing X) V ((toDrawnLink X).symm ≪≫ T), ?_⟩
  have key := hasDegree_drawnMap_conj hn (exists_motion_drawnLink X).choose φ
    (exists_motion_drawnLink X).choose_spec hφ (chosenDrawing X) V
    (Knot.LinkCobordism.cylinder X.2)
  rw [mul_eulerCharacteristic_cylinder hn X.2] at key
  have hT : ((toDrawnLink X).symm ≪≫ T).hom = (toDrawnLink X).inv ≫ 𝟙 X ≫ T.hom :=
    congrArg ((toDrawnLink X).inv ≫ ·) (Category.id_comp T.hom).symm
  have k2 : ProjCat.HasDegree
      (drawnMap hn (chosenDrawing X) V ((toDrawnLink X).inv ≫ 𝟙 X ≫ T.hom)) (0, 0) := key
  rw [drawnIso_hom, hT]
  exact k2

end KhovanovRozansky
