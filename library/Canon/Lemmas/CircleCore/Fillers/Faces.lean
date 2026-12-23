/-
Diagrams of compatible faces.
-/
import Canon.Lemmas.CircleCore.Fillers.Walls
import Canon.Lemmas.HigherFusion.Pants.TrivialFibrations

/-!
# Compatible faces

Let `Z` be a diagram on `C` of diagrams of simplicial sets on `E`, and let `s` be a family of
morphisms out of an object `c₀` of `C`, its faces. The value of `Z` at `c₀` maps to the compatible
families of cells at the faces. If `Z` is injectively fibrant, this map is an injective fibration;
so it lifts against all monomorphisms as soon as it is a levelwise weak equivalence.

## Main definitions and results

* `AdditionalLemmas.CircleCore.faces Z s`: the compatible families of cells at the faces.
* `AdditionalLemmas.CircleCore.rlp_toFaces`: the cells with given faces.
* `AdditionalLemmas.CircleCore.exists_filler`: the same with walls.
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat
open Published3 (IsInjectivelyFibrant)
open MorphismProperty (monomorphisms)

noncomputable section

namespace AdditionalLemmas.CircleCore

section Faces

variable {C : Type*} [Category.{0} C] {E : Type*} [Category E] (Z : C ⥤ E ⥤ SSet.{u}) {c₀ : C}
  {ι : Type} {c : ι → C} (s : ∀ j, c₀ ⟶ c j)

/-- The compatible families of cells at the faces `s`. -/
def faces : E ⥤ SSet.{u} where
  obj e :=
    { obj l := {v : ∀ j, ((Z.obj (c j)).obj e).obj l // ∀ j j' d (t : c j ⟶ d) (t' : c j' ⟶ d),
        s j ≫ t = s j' ≫ t' → ((Z.map t).app e).app l (v j) = ((Z.map t').app e).app l (v j')}
      map θ := ↾fun v => ⟨fun j => ((Z.obj (c j)).obj e).map θ (v.1 j), fun j j' d t t' h =>
        (NatTrans.naturality_apply ((Z.map t).app e) θ _).trans
          ((congrArg (((Z.obj d).obj e).map θ) (v.2 j j' d t t' h)).trans
            (NatTrans.naturality_apply ((Z.map t').app e) θ _).symm)⟩
      map_id l := ConcreteCategory.hom_ext _ _ fun v => Subtype.ext (funext fun j =>
        Functor.map_id_apply _ _ _)
      map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun v => Subtype.ext (funext fun j =>
        Functor.map_comp_apply _ _ _ _) }
  map f :=
    { app l := ↾fun v => ⟨fun j => ((Z.obj (c j)).map f).app l (v.1 j), fun j j' d t t' h =>
        (congrArg (fun q => q.app l (v.1 j)) ((Z.map t).naturality f)).trans
          ((congrArg (((Z.obj d).map f).app l) (v.2 j j' d t t' h)).trans
            (congrArg (fun q => q.app l (v.1 j')) ((Z.map t').naturality f)).symm)⟩
      naturality l l' θ := by
        ext v j
        exact NatTrans.naturality_apply ((Z.obj (c j)).map f) θ (v.1 j) }
  map_id e := by
    ext l v j
    exact congrArg (fun q => q.app l (v.1 j)) ((Z.obj (c j)).map_id e)
  map_comp f g := by
    ext l v j
    exact congrArg (fun q => q.app l (v.1 j)) ((Z.obj (c j)).map_comp f g)

/-- One face. -/
def faces.proj (j : ι) : faces Z s ⟶ Z.obj (c j) where
  app e := { app l := ↾fun v => v.1 j }

variable {Z s}

theorem faces.hom_ext {A : E ⥤ SSet.{u}} {f g : A ⟶ faces Z s}
    (h : ∀ j, f ≫ faces.proj Z s j = g ≫ faces.proj Z s j) : f = g := by
  ext e l x
  exact Subtype.ext (funext fun j => congrArg (fun q => (q.app e).app l x) (h j))

theorem faces.condition {j j' : ι} {d : C} (t : c j ⟶ d) (t' : c j' ⟶ d) (h : s j ≫ t = s j' ≫ t') :
    faces.proj Z s j ≫ Z.map t = faces.proj Z s j' ≫ Z.map t' := by
  ext e l v
  exact v.2 j j' d t t' h

/-- A compatible family of maps. -/
def faces.lift {A : E ⥤ SSet.{u}} (v : ∀ j, A ⟶ Z.obj (c j))
    (hv : ∀ {j j' d} (t : c j ⟶ d) (t' : c j' ⟶ d), s j ≫ t = s j' ≫ t' →
      v j ≫ Z.map t = v j' ≫ Z.map t') : A ⟶ faces Z s where
  app e :=
    { app l := ↾fun x => ⟨fun j => ((v j).app e).app l x, fun j j' d t t' h =>
        congrArg (fun q => (q.app e).app l x) (hv t t' h)⟩
      naturality l l' θ := by
        ext x
        refine Subtype.ext (funext fun j => ?_)
        exact NatTrans.naturality_apply ((v j).app e) θ x }
  naturality e e' f := by
    ext l x
    refine Subtype.ext (funext fun j => ?_)
    exact congrArg (fun q => q.app l x) ((v j).naturality f)

variable (Z s) in
/-- The faces of a cell. -/
def toFaces : Z.obj c₀ ⟶ faces Z s :=
  faces.lift (fun j => Z.map (s j)) fun t t' h => by rw [← Z.map_comp, h, Z.map_comp]

theorem toFaces_proj (j : ι) : toFaces Z s ≫ faces.proj Z s j = Z.map (s j) :=
  rfl

/-- A face that passes through one of the given ones. -/
def faces.at {d : C} (r : c₀ ⟶ d) (h : ∃ j, ∃ t : c j ⟶ d, s j ≫ t = r) : faces Z s ⟶ Z.obj d :=
  faces.proj Z s h.choose ≫ Z.map h.choose_spec.choose

theorem faces.at_eq {d : C} {r : c₀ ⟶ d} (h : ∃ j, ∃ t : c j ⟶ d, s j ≫ t = r) {j : ι} (t : c j ⟶ d)
    (ht : s j ≫ t = r) : faces.at (Z := Z) r h = faces.proj Z s j ≫ Z.map t :=
  faces.condition _ _ (h.choose_spec.choose_spec.trans ht.symm)

theorem faces.at_comp {d d' : C} {r : c₀ ⟶ d} (h : ∃ j, ∃ t : c j ⟶ d, s j ≫ t = r) (g : d ⟶ d')
    {r' : c₀ ⟶ d'} (hr : r ≫ g = r') (h' : ∃ j, ∃ t : c j ⟶ d', s j ≫ t = r') :
    faces.at (Z := Z) r h ≫ Z.map g = faces.at r' h' := by
  obtain ⟨j, t, ht⟩ := h
  rw [faces.at_eq _ t ht, faces.at_eq h' (t ≫ g) (by rw [← Category.assoc, ht, hr]), Z.map_comp,
    Category.assoc]

theorem toFaces_at {d : C} {r : c₀ ⟶ d} (h : ∃ j, ∃ t : c j ⟶ d, s j ≫ t = r) :
    toFaces Z s ≫ faces.at r h = Z.map r := by
  obtain ⟨j, t, ht⟩ := h
  rw [faces.at_eq _ t ht, ← Category.assoc, toFaces_proj, ← Z.map_comp, ht]

/-- **Restriction to faces is an injective fibration** if the diagram is injectively fibrant. -/
theorem hasLiftingProperty_toFaces (hZ : IsInjectivelyFibrant (Functor.uncurry.obj Z))
    {A B : E ⥤ SSet.{u}} (i : A ⟶ B) [Mono i] (hi : ∀ e, IsWeakEquivalence (i.app e)) :
    HasLiftingProperty i (toFaces Z s) := by
  refine ⟨fun {a b} sq => ?_⟩
  have hQ {d d' : C} (r : c₀ ⟶ d) (g : d ⟶ d') : (∃ j, ∃ t : c j ⟶ d, s j ≫ t = r) →
      ∃ j, ∃ t : c j ⟶ d', s j ≫ t = r ≫ g :=
    fun ⟨j, t, h⟩ => ⟨j, t ≫ g, by rw [← h, Category.assoc]⟩
  obtain ⟨w, hw, hw'⟩ := HigherFusion.Pants.exists_extension_rel hZ i hi _ hQ a
    (fun r h => b ≫ faces.at r h)
    (fun r g h => by rw [Category.assoc, faces.at_comp h g rfl (hQ r g h)])
    (fun r h => by rw [← sq.w_assoc, toFaces_at])
  refine ⟨⟨⟨w, hw, faces.hom_ext fun j => (hw' (s j) ⟨j, 𝟙 _, Category.comp_id _⟩).trans ?_⟩⟩⟩
  rw [faces.at_eq _ (𝟙 _) (Category.comp_id _), Z.map_id, Category.comp_id]

end Faces

variable {C : Type*} [Category.{0} C] {c₀ : C} {ι : Type} {c : ι → C} {s : ∀ j, c₀ ⟶ c j}

/-- **Cells with given faces**, if restriction to the faces is a levelwise weak equivalence. -/
theorem rlp_toFaces {E : Type} [SmallCategory E] {Z : C ⥤ E ⥤ SSet.{u}}
    (hZ : IsInjectivelyFibrant (Functor.uncurry.obj Z))
    (h : ∀ e, IsWeakEquivalence ((toFaces Z s).app e)) :
    (monomorphisms (E ⥤ SSet.{u})).rlp (toFaces Z s) :=
  HigherFusion.Pants.rlp_monomorphisms_of_isWeakEquivalence _ h fun i _ hi =>
    hasLiftingProperty_toFaces hZ i hi

/-- **Cells with given faces and walls.** The maps `v` are the faces in the direction `C`, the maps
`u` are the walls, in the directions `E`, and `a` is a part of the cells. -/
theorem exists_filler {E : Type*} [Category.{0} E] {D : Type*} [Category D]
    {Z : C ⥤ E × D ⥤ SSet.{u}} (h : (monomorphisms (E × D ⥤ SSet.{u})).rlp (toFaces Z s))
    {A B : D ⥤ SSet.{u}} (i : A ⟶ B) [Mono i] {e₀ : E} {κ : Type*} {e : κ → E}
    (w : ∀ k, e₀ ⟶ e k) (a : A ⟶ (Functor.curry.obj (Z.obj c₀)).obj e₀)
    (v : ∀ j, B ⟶ (Functor.curry.obj (Z.obj (c j))).obj e₀)
    (u : ∀ k, B ⟶ (Functor.curry.obj (Z.obj c₀)).obj (e k))
    (hav : ∀ j, i ≫ v j = a ≫ (Functor.curry.map (Z.map (s j))).app e₀)
    (hau : ∀ k, i ≫ u k = a ≫ (Functor.curry.obj (Z.obj c₀)).map (w k))
    (hvu : ∀ j k, v j ≫ (Functor.curry.obj (Z.obj (c j))).map (w k) =
      u k ≫ (Functor.curry.map (Z.map (s j))).app (e k))
    (hv : ∀ {j j' d} (t : c j ⟶ d) (t' : c j' ⟶ d), s j ≫ t = s j' ≫ t' →
      v j ≫ (Functor.curry.map (Z.map t)).app e₀ = v j' ≫ (Functor.curry.map (Z.map t')).app e₀)
    (hu : ∀ {k k' d} (t : e k ⟶ d) (t' : e k' ⟶ d), w k ≫ t = w k' ≫ t' →
      u k ≫ (Functor.curry.obj (Z.obj c₀)).map t = u k' ≫ (Functor.curry.obj (Z.obj c₀)).map t') :
    ∃ x : B ⟶ (Functor.curry.obj (Z.obj c₀)).obj e₀, i ≫ x = a ∧
      (∀ j, x ≫ (Functor.curry.map (Z.map (s j))).app e₀ = v j) ∧
      ∀ k, x ≫ (Functor.curry.obj (Z.obj c₀)).map (w k) = u k := by
  let b : B ⟶ (Functor.curry.obj (faces Z s)).obj e₀ :=
    { app d :=
        { app l := ↾fun x => ⟨fun j => ((v j).app d).app l x, fun j j' _ t t' h =>
            congrArg (fun q => (q.app d).app l x) (hv t t' h)⟩
          naturality l l' θ := by
            ext x
            refine Subtype.ext (funext fun j => ?_)
            exact NatTrans.naturality_apply ((v j).app d) θ x }
      naturality d d' f := by
        ext l x
        refine Subtype.ext (funext fun j => ?_)
        exact congrArg (fun q => q.app l x) ((v j).naturality f) }
  have ext {A : D ⥤ SSet.{u}} {e : E} {f g : A ⟶ (Functor.curry.obj (faces Z s)).obj e}
      (h : ∀ j, f ≫ (Functor.curry.map (faces.proj Z s j)).app e =
        g ≫ (Functor.curry.map (faces.proj Z s j)).app e) : f = g := by
    ext d l x
    exact Subtype.ext (funext fun j => congrArg (fun q => (q.app d).app l x) (h j))
  obtain ⟨x, hx, hx', hx''⟩ := exists_lift_walls h i w a b u (ext fun j => (hav j).symm) hau
    (fun k => ext fun j => (hvu j k).symm) hu
  exact ⟨x, hx, fun j => congrArg (· ≫ (Functor.curry.map (faces.proj Z s j)).app e₀) hx', hx''⟩

end AdditionalLemmas.CircleCore

end
