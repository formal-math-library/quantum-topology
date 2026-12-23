/-
The homotopy category of the nerve of a topological category, its functors and equivalences.
-/
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.HigherCat.Looping
import Canon.Lemmas.Checks.Proofs.HigherCat.TopologicalCategories
import Canon.Lemmas.Checks.Proofs.HigherCat.TopologicalSpaces
import Canon.Lemmas.HigherCat.EdgeClass

/-!
# Homotopy categories of topological categories

Calaque and Scheimbauer, Section 1.3.2, form the homotopy category of a Segal space from the path
components of its spaces of arrows, and call a map a Dwyer–Kan equivalence when it is essentially
surjective there and a weak equivalence on spaces of arrows.  On the nerve of a topological category
these are the usual notions: arrows are composed as they are, up to paths of arrows.

## Main statements

* `Checks.TopologicalCategories.isComposite_iff`: composition of homotopy classes.
* `Checks.TopologicalCategories.isEquivalence_fromClasses`: the homotopy category.
* `Checks.TopologicalCategories.toHoCat_comp_map`: the functor of homotopy categories of a functor.
* `Checks.TopologicalCategories.isDwyerKanEquivalence_iff`: Dwyer–Kan equivalences.
* `Checks.TopologicalCategories.isEquivalence_toHoCat`: Example 1.10.
* `Checks.TopologicalCategories.nonempty_looping_iso`: the looping of a topological monoid.
-/

universe u v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open NUpleSimplicialSpace HoCatSanity

namespace Checks.TopologicalCategories

attribute [local instance] arrowSpace stringSpace

variable {C : Type u} [SmallCategory C] [TopologicalCategory C] {n : ℕ}

/-! ### Composition -/

/-- Operators act on points of the nerve as on strings. -/
theorem map_string {m : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) (F : ComposableArrows C n) :
    ((singNerve C).map φ.op).app _ (string F) = string ((nerve C).map φ.op F) := rfl

/-- The objects of a triangle. -/
theorem vertex_string {x y z : C} (f : x ⟶ y) (g : y ⟶ z) (i : Fin 3) :
    triangleVertex (singNerve C) (string (.mk₂ f g)) i = point ((ComposableArrows.mk₂ f g).obj i) :=
  (map_string _ _).trans (congrArg string (ComposableArrows.ext₀ rfl))

/-- The sides of a triangle. -/
theorem side_string {x y z : C} (f : x ⟶ y) (g : y ⟶ z) (i : Fin 3) {a b : C} (h : a ⟶ b)
    (h₀ : (ComposableArrows.mk₂ f g).obj (i.succAbove 0) = a)
    (h₁ : (ComposableArrows.mk₂ f g).obj (i.succAbove 1) = b)
    (w : (ComposableArrows.mk₂ f g).map (homOfLE ((Fin.strictMono_succAbove i).monotone
      (zero_le_one (α := Fin 2)))) = eqToHom h₀ ≫ h ≫ eqToHom h₁.symm) :
    ((singNerve C).δ i).app (op ⦋0⦌) (string (.mk₂ f g)) = string (.mk₁ h) :=
  (map_string _ _).trans (congrArg string (ComposableArrows.ext₁ h₀ h₁ w))

/-- The first side of a triangle. -/
theorem first_string {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    ((singNerve C).δ (2 : Fin 3)).app (op ⦋0⦌) (string (.mk₂ f g)) = string (.mk₁ f) :=
  side_string f g 2 f rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The second side of a triangle. -/
theorem second_string {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    ((singNerve C).δ (0 : Fin 3)).app (op ⦋0⦌) (string (.mk₂ f g)) = string (.mk₁ g) :=
  side_string f g 0 g rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The long side of a triangle. -/
theorem long_string {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    ((singNerve C).δ (1 : Fin 3)).app (op ⦋0⦌) (string (.mk₂ f g)) = string (.mk₁ (f ≫ g)) :=
  side_string f g 1 (f ≫ g) rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The class of an arrow of `C` in the homotopy category. -/
noncomputable def arrowClass {x y : C} (f : x ⟶ y) :
    SSet.π₀ (mapSpace (singNerve C) (point x) (point y)) :=
  SSet.π₀.mk ((toMapSpace x y).app _ (singPoint (Y := TopCat.of (x ⟶ y)) f))

/-- **The arrows of the homotopy category** are the path components of the spaces of arrows. -/
theorem bijective_arrowClass (x y : C) : Function.Bijective
    fun a : ZerothHomotopy (x ⟶ y) => SSet.mapπ₀ (toMapSpace x y)
      (TopCat.zerothHomotopyEquiv (X := TopCat.of (x ⟶ y)) a) :=
  (isWeakEquivalence_of_isIso (toMapSpace x y)).bijective_mapπ₀.comp (Equiv.bijective _)

/-- Two arrows have the same class when a path joins them. -/
theorem arrowClass_eq_iff {x y : C} (f g : x ⟶ y) : arrowClass f = arrowClass g ↔ Joined f g :=
  (bijective_arrowClass x y).injective.eq_iff.trans Quotient.eq

/-- Every class is that of an arrow. -/
theorem surjective_arrowClass (x y : C) : Function.Surjective (arrowClass (x := x) (y := y)) := by
  intro a
  obtain ⟨c, hc⟩ := (bijective_arrowClass x y).surjective a
  induction c using Quotient.inductionOn with | h f => ?_
  exact ⟨f, hc⟩

/-- The class of an arrow, from the arrow as an edge of the nerve. -/
theorem mk_point_eq {x y : C} (f : x ⟶ y) {e : (singNerve C _⦋1⦌) _⦋0⦌}
    (he : e = string (.mk₁ f)) (hx : edgeSource (singNerve C) e = point x)
    (hy : edgeTarget (singNerve C) e = point y) :
    SSet.π₀.mk (mapSpace.point (singNerve C) e hx hy) = arrowClass f := by
  subst he
  refine congrArg SSet.π₀.mk (SSet.yonedaEquiv.symm.injective
    ((Equiv.symm_apply_apply _ _).trans (Eq.symm ?_)))
  refine (SSet.yonedaEquiv_symm_zero _).trans ((SSet.const_comp _ _).symm.trans ?_)
  exact (hoPullback.comp_lift (isPullback_arrows x y).w _).trans
    (hoPullback.lift_congr _ (SSet.const_comp _ _) (by ext))

/-- The degenerate arrow on an object is its identity. -/
theorem string_id (x : C) :
    ((singNerve C).σ (0 : Fin 1)).app (op ⦋0⦌) (point x) = string (.mk₁ (𝟙 x)) :=
  congrArg string (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans
    (Category.comp_id _)).symm : (nerve C).map (SimplexCategory.σ (0 : Fin 1)).op
      (ComposableArrows.mk₀ x) = ComposableArrows.mk₁ (𝟙 x))

/-- The class of an identity arrow. -/
theorem mk_idPoint_eq (x : C) :
    SSet.π₀.mk (mapSpace.idPoint (singNerve C) (point x)) = arrowClass (𝟙 x) :=
  mk_point_eq (𝟙 x) (string_id x) (mapSpace.edgeSource_σ (singNerve C) (point x))
    (mapSpace.edgeTarget_σ (singNerve C) (point x))

/-- A composite of arrows gives a composite of classes. -/
theorem isComposite_comp {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    IsComposite (singNerve C) (arrowClass f) (arrowClass g) (arrowClass (f ≫ g)) := by
  refine ⟨compSpace.point _ (string (.mk₂ f g)) (vertex_string f g 0) (vertex_string f g 1)
    (vertex_string f g 2), ?_, ?_, ?_⟩
  · exact (congrArg SSet.π₀.mk (compSpace.first_point ..)).trans
      (mk_point_eq f (first_string f g) _ _)
  · exact (congrArg SSet.π₀.mk (compSpace.second_point ..)).trans
      (mk_point_eq g (second_string f g) _ _)
  · exact (congrArg SSet.π₀.mk (compSpace.composite_point ..)).trans
      (mk_point_eq (f ≫ g) (long_string f g) _ _)

/-- **Composition.** The class of `h` is the composite of those of `f` and `g` when a path of arrows
joins `h` to the composite of `f` and `g`. -/
theorem isComposite_iff {x y z : C} (f : x ⟶ y) (g : y ⟶ z) (h : x ⟶ z) :
    IsComposite (singNerve C) (arrowClass f) (arrowClass g) (arrowClass h) ↔ Joined (f ≫ g) h := by
  rw [← arrowClass_eq_iff]
  refine ⟨fun H => ?_, fun H => H ▸ isComposite_comp f g⟩
  exact (existsUnique_isComposite_of_isSegalSpace _ isSegalSpace_singNerve _ _).unique
    (isComposite_comp f g) H

/-! ### The homotopy category -/

variable (C) in
/-- The nerve as a 1-uple simplicial space. -/
noncomputable abbrev nerveSpace : NUpleSimplicialSpace.{u} 1 := ofSimplicial.obj (singNerve C)

/-- The nerve is a 1-fold Segal space. -/
theorem isNFoldSegal_nerveSpace : IsNFoldSegal (nerveSpace C) :=
  (isNFoldSegal_ofSimplicial_iff _).2 isSegalSpace_singNerve

/-- An object of the nerve is one of `C`. -/
theorem surjective_point : Function.Surjective (point : C → (singNerve C _⦋0⦌) _⦋0⦌) := fun p => by
  obtain ⟨F, rfl⟩ := (TopCat.toSSetObj₀Equiv (X := (topNerve C) _⦋0⦌)).symm.surjective p
  obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective F
  exact ⟨x, rfl⟩

/-- The source of an arrow as an edge of the nerve. -/
theorem source_string {x y : C} (f : x ⟶ y) :
    edgeSource (nerveSpace C).zeroSlice (string (.mk₁ f)) = (nerveSpace C).objZero (point x) :=
  (congrArg string (ComposableArrows.ext₀ rfl :
    (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (ComposableArrows.mk₁ f) = .mk₀ x)).trans
      (ofSimplicial_objZero (singNerve C) (point x)).symm

/-- The target of an arrow as an edge of the nerve. -/
theorem target_string {x y : C} (f : x ⟶ y) :
    edgeTarget (nerveSpace C).zeroSlice (string (.mk₁ f)) = (nerveSpace C).objZero (point y) :=
  (congrArg string (ComposableArrows.ext₀ rfl :
    (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (ComposableArrows.mk₁ f) = .mk₀ y)).trans
      (ofSimplicial_objZero (singNerve C) (point y)).symm

variable (C) in
/-- The functor from `C` to the homotopy category of its nerve: an arrow goes to its class. -/
noncomputable def toHoCat : C ⥤ hoCat (nerveSpace C) where
  obj x := hoCat.mk (point x)
  map f := hoCat.homOfEdge (string (.mk₁ f)) (source_string f) (target_string f)
  map_id x := by
    have h := string_id x
    exact (hoCat.homOfEdge_congr (nerveSpace C) h.symm _ _ (h ▸ source_string (𝟙 x))
      (h ▸ target_string (𝟙 x))).trans (hoCat.homOfEdge_σ (nerveSpace C) (point x) (point x) _ _)
  map_comp f g := by
    have hv (i : Fin 3) : triangleVertex (nerveSpace C).zeroSlice (string (.mk₂ f g)) i =
        (nerveSpace C).objZero (point ((ComposableArrows.mk₂ f g).obj i)) :=
      (vertex_string f g i).trans (ofSimplicial_objZero (singNerve C) _).symm
    exact ((congrArg₂ (· ≫ ·) (hoCat.homOfEdge_congr (nerveSpace C) (first_string f g) _ _ _ _)
      (hoCat.homOfEdge_congr (nerveSpace C) (second_string f g) _ _ _ _)).symm.trans
        ((hoCat.homOfEdge_comp_of_triangle (nerveSpace C) (string (.mk₂ f g)) (hv 0) (hv 1)
          (hv 2)).trans (hoCat.homOfEdge_congr (nerveSpace C) (long_string f g) _ _ _ _))).symm

/-- Arrows with the same class, between any names of the objects. -/
theorem mk_point_eq_iff {x y : C} (f g : x ⟶ y) {x' y' : (singNerve C _⦋0⦌) _⦋0⦌}
    (hx : point x = x') (hy : point y = y') (hs ht hs' ht') :
    SSet.π₀.mk (mapSpace.point (singNerve C) (x := x') (y := y') (string (.mk₁ f)) hs ht) =
      SSet.π₀.mk (mapSpace.point (singNerve C) (string (.mk₁ g)) hs' ht') ↔ Joined f g := by
  subst hx hy
  rw [mk_point_eq f rfl, mk_point_eq g rfl, arrowClass_eq_iff]

/-- Every class is that of an arrow, between any names of the objects. -/
theorem exists_mk_eq {x y : C} {x' y' : (singNerve C _⦋0⦌) _⦋0⦌} (hx : point x = x')
    (hy : point y = y') (a : (mapSpace (singNerve C) x' y') _⦋0⦌) : ∃ f : x ⟶ y, ∀ hs ht,
      SSet.π₀.mk a = SSet.π₀.mk (mapSpace.point (singNerve C) (string (.mk₁ f)) hs ht) := by
  subst hx hy
  obtain ⟨f, hf⟩ := surjective_arrowClass x y (SSet.π₀.mk a)
  exact ⟨f, fun hs ht => hf.symm.trans (mk_point_eq f rfl hs ht).symm⟩

/-- Two arrows are equal in the homotopy category when a path joins them. -/
theorem toHoCat_map_eq_iff {x y : C} (f g : x ⟶ y) :
    (toHoCat C).map f = (toHoCat C).map g ↔ Joined f g :=
  (hoCat.homMk_eq_iff_of_isNFoldSegal isNFoldSegal_nerveSpace _ _).trans
    (mk_point_eq_iff f g (ofSimplicial_objZero (singNerve C) _).symm
      (ofSimplicial_objZero (singNerve C) _).symm _ _ _ _)

/-- Every arrow of the homotopy category is the class of one of `C`. -/
instance : (toHoCat C).Full where
  map_surjective {x y} φ := by
    obtain ⟨a, rfl⟩ := hoCat.exists_eq_homMk_of_isSegalSpace (nerveSpace C)
      isSegalSpace_singNerve φ
    obtain ⟨f, hf⟩ := exists_mk_eq (ofSimplicial_objZero (singNerve C) (point x)).symm
      (ofSimplicial_objZero (singNerve C) (point y)).symm a
    exact ⟨f, ((hoCat.homMk_eq_iff_of_isNFoldSegal isNFoldSegal_nerveSpace a _).2
      (hf (source_string f) (target_string f))).symm⟩

/-- Every object of the homotopy category is one of `C`. -/
instance : (toHoCat C).EssSurj where
  mem_essImage p := by
    obtain ⟨p, rfl⟩ := HoCatSanity.hoCat.mk_bijective.surjective p
    obtain ⟨x, rfl⟩ := surjective_point p
    exact ⟨x, ⟨Iso.refl _⟩⟩

variable (C) in
/-- Arrows joined by a path. -/
def Homotopic : HomRel C := fun _ _ f g => Joined f g

variable (C) in
/-- The functor to the homotopy category of the nerve, on the category of classes of arrows. -/
noncomputable def fromClasses : CategoryTheory.Quotient (Homotopic C) ⥤ hoCat (nerveSpace C) :=
  CategoryTheory.Quotient.lift _ (toHoCat C) fun _ _ f g => (toHoCat_map_eq_iff f g).2

/-- **The homotopy category** of the nerve is the category of classes of arrows up to paths. -/
theorem isEquivalence_fromClasses : (fromClasses C).IsEquivalence where
  faithful := ⟨fun {x y} φ ψ h => by
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective φ
    obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective ψ
    exact CategoryTheory.Quotient.sound _ ((toHoCat_map_eq_iff f g).1 h)⟩
  full := ⟨fun φ => by
    obtain ⟨f, rfl⟩ := (toHoCat C).map_surjective φ
    exact ⟨(CategoryTheory.Quotient.functor _).map f, rfl⟩⟩
  essSurj := ⟨fun p => by
    obtain ⟨x, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := toHoCat C) p
    exact ⟨(CategoryTheory.Quotient.functor _).obj x, ⟨e⟩⟩⟩

/-- **Example 1.10.** When the spaces of arrows are discrete, the homotopy category is `C`. -/
theorem isEquivalence_toHoCat [∀ x y : C, TotallyDisconnectedSpace (x ⟶ y)] :
    (toHoCat C).IsEquivalence where
  faithful := ⟨fun {x y} f g h => by
    obtain ⟨γ⟩ := (toHoCat_map_eq_iff f g).1 h
    exact γ.source.symm.trans ((TotallyDisconnectedSpace.eq_of_continuous γ γ.continuous 0 1).trans
      γ.target)⟩

/-! ### Functors -/

variable {D : Type u} [SmallCategory D] [TopologicalCategory D] (F : C ⥤ D)
  (hF : ∀ x y : C, Continuous (F.map : (x ⟶ y) → _))

/-- A continuous functor on families of arrows. -/
def onFamilies {T : Type v} [TopologicalSpace T] : Families C T ⥤ Families D T where
  obj x := ⟨F.obj x.obj⟩
  map f := ⟨fun t => F.map (f.1 t), (hF _ _).comp f.continuous⟩
  map_id _ := ContinuousMap.ext fun _ => F.map_id _
  map_comp _ _ := ContinuousMap.ext fun _ => F.map_comp _ _

/-- The map of nerves of a continuous functor. -/
noncomputable def topNerveMap : topNerve C ⟶ topNerve D where
  app d := TopCat.ofHom ⟨fun G => G ⋙ F, by
    rw [← (stringHomeomorph C _).comp_continuous_iff']
    refine continuous_sigma fun x => ?_
    refine (continuous_ev (tautological x ⋙ onFamilies F hF)).congr fun f => ?_
    exact congrArg (fun G => G ⋙ F) (tautological_ev x f)⟩

/-- The map of nerves, on singular complexes. -/
noncomputable abbrev singNerveMap : singNerve C ⟶ singNerve D :=
  Functor.whiskerRight (topNerveMap F hF) TopCat.toSSet

/-- The map of nerves on objects. -/
theorem singNerveMap_point (x : C) :
    ((singNerveMap F hF).app (op ⦋0⦌)).app (op ⦋0⦌) (point x) = point (F.obj x) :=
  congrArg string (ComposableArrows.ext₀ rfl :
    (ComposableArrows.mk₀ x ⋙ F : ComposableArrows D 0) = ComposableArrows.mk₀ (F.obj x))

/-- The map of nerves on arrows. -/
theorem singNerveMap_string {x y : C} (f : x ⟶ y) :
    ((singNerveMap F hF).app (op ⦋1⦌)).app (op ⦋0⦌) (string (.mk₁ f)) = string (.mk₁ (F.map f)) :=
  congrArg string (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans
    (Category.comp_id _)).symm : (ComposableArrows.mk₁ f ⋙ F : ComposableArrows D 1) =
      ComposableArrows.mk₁ (F.map f))

/-- **The functor of homotopy categories** of a continuous functor is that functor on classes. -/
theorem toHoCat_comp_map : toHoCat C ⋙ hoCat.map (ofSimplicial.map (singNerveMap F hF)) =
    F ⋙ toHoCat D := by
  have hv (x : C) : objMap (ofSimplicial.map (singNerveMap F hF)) (point x) = point (F.obj x) :=
    singNerveMap_point F hF x
  refine CategoryTheory.Functor.ext (fun x => congrArg hoCat.mk (hv x)) fun x y f => ?_
  have he := singNerveMap_string F hF f
  refine (HoCatSanity.hoCat.map_homOfEdge _ _ _ _).trans ?_
  refine (hoCat.homOfEdge_eq_eqToHom_comp (nerveSpace D) (hv x) (hv y) _ _ _
    (he ▸ source_string (F.map f)) (he ▸ target_string (F.map f))).trans ?_
  exact congrArg (fun g => eqToHom _ ≫ g ≫ eqToHom _)
    (hoCat.homOfEdge_congr (nerveSpace D) he _ _ _ _)

/-- The map of spaces of arrows of a continuous functor. -/
def onArrows (x y : C) : TopCat.of (x ⟶ y) ⟶ TopCat.of (F.obj x ⟶ F.obj y) :=
  TopCat.ofHom ⟨F.map, hF x y⟩

/-- The map of nerves on the space of arrows. -/
theorem arrows_comp_topNerveMap (x y : C) : arrows x y ≫ (topNerveMap F hF).app (op ⦋1⦌) =
    onArrows F hF x y ≫ arrows (F.obj x) (F.obj y) := by
  ext f
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The space of arrows, between any names of the objects. -/
theorem isIso_lift {x y : C} {x' y' : (singNerve C _⦋0⦌) _⦋0⦌} (hx : point x = x')
    (hy : point y = y') {q : TopCat.toSSet.obj (TopCat.of (x ⟶ y)) ⟶ Δ[0]}
    (w : TopCat.toSSet.map (arrows x y) ≫
      lift ((singNerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((singNerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
      q ≫ lift (SSet.const x') (SSet.const y')) : IsIso (hoPullback.lift w) := by
  obtain rfl : SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) = q := by ext
  subst hx hy
  exact isIso_toMapSpace x y

/-- The map of nerves on spaces of arrows is that of the functor. -/
theorem isWeakEquivalence_map_iff (x y : C) :
    IsWeakEquivalence (mapSpace.map (singNerveMap F hF) (point x) (point y)) ↔
      IsWeakEquivalence (TopCat.toSSet.map (onArrows F hF x y)) := by
  have w : TopCat.toSSet.map (arrows (F.obj x) (F.obj y)) ≫
      lift ((singNerve D).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((singNerve D).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫
        lift (SSet.const (((singNerveMap F hF).app (op ⦋0⦌)).app (op ⦋0⦌) (point x)) : Δ[0] ⟶ _)
          (SSet.const (((singNerveMap F hF).app (op ⦋0⦌)).app (op ⦋0⦌) (point y))) := by
    rw [singNerveMap_point, singNerveMap_point]
    exact (isPullback_arrows _ _).w
  have h : toMapSpace x y ≫ mapSpace.map (singNerveMap F hF) (point x) (point y) =
      TopCat.toSSet.map (onArrows F hF x y) ≫ hoPullback.lift w := by
    refine (hoPullback.lift_map (isPullback_arrows x y).w _ _ _ _ _).trans
      ((hoPullback.lift_congr _ ?_ (by ext)).trans (hoPullback.comp_lift w _).symm)
    exact (TopCat.toSSet.map_comp _ _).symm.trans
      ((congrArg _ (arrows_comp_topNerveMap F hF x y)).trans (TopCat.toSSet.map_comp _ _))
  have hw : IsWeakEquivalence (hoPullback.lift w) := @isWeakEquivalence_of_isIso _ _ _
    (isIso_lift (singNerveMap_point F hF x).symm (singNerveMap_point F hF y).symm w)
  exact ⟨fun H => hw.of_comp_right (h ▸ (isWeakEquivalence_of_isIso _).comp H),
    fun H => (isWeakEquivalence_of_isIso (toMapSpace x y)).of_comp_left (h ▸ H.comp hw)⟩

/-- Two objects of the nerve are equivalent when they have arrows inverse to each other up to
paths. -/
theorem isEquivalentObj_iff (x y : C) : IsEquivalentObj (nerveSpace C) (point x) (point y) ↔
    ∃ (f : x ⟶ y) (g : y ⟶ x), Joined (f ≫ g) (𝟙 x) ∧ Joined (g ≫ f) (𝟙 y) := by
  refine (isEquivalentObj_ofSimplicial_iff _ _ _).trans ?_
  rw [mk_idPoint_eq, mk_idPoint_eq]
  refine (surjective_arrowClass x y).exists.trans (exists_congr fun f => ?_)
  refine (surjective_arrowClass y x).exists.trans (exists_congr fun g => ?_)
  rw [isComposite_iff, isComposite_iff]

/-- **Dwyer–Kan equivalences.** The map of nerves of a continuous functor is a Dwyer–Kan equivalence
when every object of the target is equivalent to a value and the maps of spaces of arrows are weak
homotopy equivalences. -/
theorem isDwyerKanEquivalence_iff {C D : Type} [SmallCategory C] [TopologicalCategory C]
    [SmallCategory D] [TopologicalCategory D] (F : C ⥤ D)
    (hF : ∀ x y : C, Continuous (F.map : (x ⟶ y) → _)) :
    IsDwyerKanEquivalence (ofSimplicial.map (singNerveMap F hF)) ↔
      (∀ d : D, ∃ (c : C) (f : F.obj c ⟶ d) (g : d ⟶ F.obj c),
        Joined (f ≫ g) (𝟙 _) ∧ Joined (g ≫ f) (𝟙 _)) ∧
      ∀ x y : C, (onArrows F hF x y).hom.IsWeakHomotopyEquiv := by
  refine (isDwyerKanEquivalence_ofSimplicial_map_iff (singNerveMap F hF)).trans (and_congr ?_ ?_)
  · refine surjective_point.forall.trans (forall_congr' fun d => ?_)
    refine surjective_point.exists.trans (exists_congr fun c => ?_)
    rw [singNerveMap_point]
    exact isEquivalentObj_iff (F.obj c) d
  · refine surjective_point.forall.trans (forall_congr' fun x => ?_)
    refine surjective_point.forall.trans (forall_congr' fun y => ?_)
    refine (isWeakEquivalence_map_iff F hF x y).trans ⟨?_, fun h => ?_⟩
    · exact FoundationalLemmas.OmegaExamples.isWeakHomotopyEquiv_of_singular _
    · exact (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
        (FurtherNotions.isWeakEquivalence_toSSet_map h)

/-! ### Loopings -/

/-- The space of arrows of a simplicial space, viewed as a 1-uple simplicial space. -/
theorem homSpace_ofSimplicial (Z : SimplicialObject SSet.{u}) (p q : (Z _⦋0⦌) _⦋0⦌) :
    ((ofSimplicial.obj Z).homSpace p q).obj (op (zeroIndex 0)) = mapSpace Z p q :=
  (homSpace_obj_zeroIndex (ofSimplicial.obj Z) p q).trans
    (congrArg₂ (mapSpace Z) (ofSimplicial_objZero Z p) (ofSimplicial_objZero Z q))

/-- The space of arrows of the nerve, viewed as a 1-uple simplicial space. -/
theorem nonempty_homSpace_iso (x y : C) : Nonempty (TopCat.toSSet.obj (TopCat.of (x ⟶ y)) ≅
    ((nerveSpace C).homSpace (point x) (point y)).obj (op (zeroIndex 0))) :=
  ⟨asIso (toMapSpace x y) ≪≫ eqToIso (homSpace_ofSimplicial (singNerve C) _ _).symm⟩

/-- A topological monoid as a topological category with one object. -/
local instance (M : Type) [Monoid M] [TopologicalSpace M] [ContinuousMul M] :
    TopologicalCategory (SingleObj M) where
  topHom _ _ := inferInstanceAs (TopologicalSpace M)
  continuous_comp _ _ _ := (continuous_snd (X := M) (Y := M)).mul continuous_fst

/-- The looping is the space of arrows from an object to itself. -/
theorem looping_obj (X : NUpleSimplicialSpace.{u} (0 + 1)) (x : X.Obj) :
    (iteratedLooping 1 X x).obj (op (zeroIndex 0)) = (X.homSpace x x).obj (op (zeroIndex 0)) :=
  rfl

/-- **The looping** of the nerve of a topological monoid is the monoid. -/
theorem nonempty_looping_iso (M : Type) [Monoid M] [TopologicalSpace M] [ContinuousMul M] :
    Nonempty (TopCat.toSSet.obj (TopCat.of M) ≅ (iteratedLooping 1 (nerveSpace (SingleObj M))
      (point (SingleObj.star M))).obj (op (zeroIndex 0))) :=
  (nonempty_homSpace_iso (SingleObj.star M) (SingleObj.star M)).map
    (· ≪≫ eqToIso (looping_obj _ _).symm)

end Checks.TopologicalCategories
