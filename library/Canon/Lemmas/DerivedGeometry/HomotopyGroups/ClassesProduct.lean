import Canon.DerivedGeometry.AnimatedAlgebra
import Canon.Lemmas.SSet.MappingSpaceVertex
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Homotopy classes of maps into contractible spaces and products

For a simplicial set `K`, the components of the simplicial set of maps from `K` turn homotopy
equivalences into bijections and binary products into products.

* `DerivedGeometry.classesOfPoint`: a space equivalent to a point has one class of maps from
  `K`.
* `DerivedGeometry.bijective_classesOfProduct`: if `(f, g)` is a homotopy equivalence to a
  product, composition with `f` and `g` is a bijection to pairs of classes.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SimplicialCategory
  Opposite SSet

namespace DerivedGeometry

variable (K : SSet.{u})

/-- Composition of classes of maps from `K` with a map. -/
noncomputable abbrev classMap {X Y : SSet.{u}} (f : X ⟶ Y) :
    π₀ (sHom K X) → π₀ (sHom K Y) :=
  mapπ₀ (eHomWhiskerLeft SSet K f)

/-- The class of a map. -/
noncomputable abbrev classOf {X : SSet.{u}} (g : K ⟶ X) : π₀ (sHom K X) :=
  π₀.mk (homEquiv' K X g)

theorem classOf_surjective {X : SSet.{u}} : Function.Surjective (classOf K (X := X)) := fun c => by
  induction c using π₀.rec with
  | mk v => exact ⟨(homEquiv' K X).symm v, congrArg π₀.mk ((homEquiv' K X).apply_symm_apply v)⟩

theorem classMap_classOf {X Y : SSet.{u}} (f : X ⟶ Y) (g : K ⟶ X) :
    classMap K f (classOf K g) = classOf K (g ≫ f) :=
  congrArg π₀.mk (eHomWhiskerLeft_app_homEquiv' g f)

/-- The edge of the simplicial set of maps that a homotopy gives. -/
def mapEdge {X Y : SSet.{u}} (h : X ⊗ Δ[1] ⟶ Y) : (sHom X Y) _⦋1⦌ where
  app d a := ↾fun (x : X.obj d) =>
    (ConcreteCategory.hom (h.app d))
      ((x, (stdSimplex.objEquiv (n := ⦋1⦌) (m := d)).symm a.unop) : X.obj d × (Δ[1] : SSet.{u}).obj d)
  naturality {d e} f a := by
    ext x
    exact NatTrans.naturality_apply h f
      ((x, (stdSimplex.objEquiv (n := ⦋1⦌) (m := d)).symm a.unop) :
        X.obj d × (Δ[1] : SSet.{u}).obj d)

theorem δ_one_mapEdge {X Y : SSet.{u}} (h : X ⊗ Δ[1] ⟶ Y) :
    (sHom X Y).δ 1 (mapEdge h) = homEquiv' X Y (ι₀ ≫ h) := by
  refine Functor.functorHom_ext fun d a => ?_
  ext x
  refine congrArg (fun t => h.app d (x, t)) (stdSimplex.objEquiv.injective ?_)
  ext j
  change ((SimplexCategory.δ (1 : Fin 2)).toOrderHom (a.unop.toOrderHom j) : ℕ) = 0
  rw [show a.unop.toOrderHom j = 0 from Subsingleton.elim (α := Fin 1) _ _]
  rfl

theorem δ_zero_mapEdge {X Y : SSet.{u}} (h : X ⊗ Δ[1] ⟶ Y) :
    (sHom X Y).δ 0 (mapEdge h) = homEquiv' X Y (ι₁ ≫ h) := by
  refine Functor.functorHom_ext fun d a => ?_
  ext x
  refine congrArg (fun t => h.app d (x, t)) (stdSimplex.objEquiv.injective ?_)
  ext j
  change ((SimplexCategory.δ (0 : Fin 2)).toOrderHom (a.unop.toOrderHom j) : ℕ) = 1
  rw [show a.unop.toOrderHom j = 0 from Subsingleton.elim (α := Fin 1) _ _]
  rfl

/-- Homotopic maps have the same class. -/
theorem classOf_eq_of_homotopy {X : SSet.{u}} {f g : K ⟶ X} (H : SSet.Homotopy f g) :
    classOf K f = classOf K g :=
  π₀.sound (Edge.mk (mapEdge H.h) ((δ_one_mapEdge H.h).trans (congrArg _ H.h₀))
    ((δ_zero_mapEdge H.h).trans (congrArg _ H.h₁)))

theorem classOf_comp_eq_of_homotopy {X Y : SSet.{u}} (g : K ⟶ X) {f f' : X ⟶ Y}
    (H : SSet.Homotopy f f') : classOf K (g ≫ f) = classOf K (g ≫ f') := by
  refine π₀.sound (Edge.mk (mapEdge (g ▷ Δ[1] ≫ H.h)) ((δ_one_mapEdge _).trans (congrArg _ ?_))
    ((δ_zero_mapEdge _).trans (congrArg _ ?_)))
  · rw [← Category.assoc, ι₀_comp, Category.assoc]
    exact congrArg (g ≫ ·) H.h₀
  · rw [← Category.assoc, ι₁_comp, Category.assoc]
    exact congrArg (g ≫ ·) H.h₁

/-- A homotopy equivalence gives a bijection of classes of maps from `K`. -/
theorem bijective_classMap {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : InfinityCat.IsHomotopyEquivalence f) : Function.Bijective (classMap K f) := by
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := hf
  refine Function.bijective_iff_has_inverse.2 ⟨classMap K g, fun c => ?_, fun c => ?_⟩
  · obtain ⟨a, rfl⟩ := classOf_surjective K c
    rw [classMap_classOf, classMap_classOf, Category.assoc, classOf_comp_eq_of_homotopy K a H₁,
      Category.comp_id]
  · obtain ⟨a, rfl⟩ := classOf_surjective K c
    rw [classMap_classOf, classMap_classOf, Category.assoc, classOf_comp_eq_of_homotopy K a H₂,
      Category.comp_id]

/-- An edge of the simplicial set of maps comes from a homotopy. -/
theorem exists_mapEdge {X Y : SSet.{u}} (e : (sHom X Y) _⦋1⦌) :
    ∃ h : X ⊗ Δ[1] ⟶ Y, mapEdge h = e := by
  refine ⟨{
    app := fun d => ↾fun (xt : X.obj d × (Δ[1] : SSet.{u}).obj d) =>
      e.app d (stdSimplex.objEquiv xt.2).op xt.1
    naturality := fun d d' f => ?_ }, ?_⟩
  · ext xt
    exact ConcreteCategory.congr_hom (e.naturality f (stdSimplex.objEquiv xt.2).op) xt.1
  · refine Functor.functorHom_ext fun d a => ?_
    ext x
    change e.app d (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm a.unop)).op x = _
    rw [Equiv.apply_symm_apply]
    rfl

/-- Classes of maps into a product are pairs of classes. -/
theorem bijective_classMap_prod (X Y : SSet.{u}) :
    Function.Bijective fun c : π₀ (sHom K (X ⊗ Y)) =>
      (classMap K (fst X Y) c, classMap K (snd X Y) c) := by
  have hcong : ∀ {a a' : K ⟶ X}, classOf K a = classOf K a' → ∀ b : K ⟶ Y,
      classOf K (lift a b) = classOf K (lift a' b) := fun {a a'} h b => by
    have := (π₀.mk_eq_mk_iff _ _).1 h
    let F (v : (sHom K X) _⦋0⦌) := classOf K (lift ((homEquiv' K X).symm v) b)
    suffices ∀ v w, Relation.EqvGen π₀Rel v w → F v = F w by
      simpa [F] using this _ _ ‹Relation.EqvGen π₀Rel (homEquiv' K X a) (homEquiv' K X a')›
    intro v w hvw
    induction hvw with
    | rel v w hvw =>
      obtain ⟨E⟩ := hvw
      obtain ⟨h, hh⟩ := exists_mapEdge E.edge
      refine π₀.sound (Edge.mk (mapEdge (lift h (fst _ _ ≫ b))) ?_ ?_)
      · rw [← E.src_eq, ← hh, δ_one_mapEdge, δ_one_mapEdge, Equiv.symm_apply_apply, comp_lift,
          ι₀_fst_assoc]
      · rw [← E.tgt_eq, ← hh, δ_zero_mapEdge, δ_zero_mapEdge, Equiv.symm_apply_apply, comp_lift,
          ι₁_fst_assoc]
    | refl v => rfl
    | symm v w _ ih => exact ih.symm
    | trans v w z _ _ ih ih' => exact ih.trans ih'
  have hcong' : ∀ {b b' : K ⟶ Y}, classOf K b = classOf K b' → ∀ a : K ⟶ X,
      classOf K (lift a b) = classOf K (lift a b') := fun {b b'} h a => by
    have := (π₀.mk_eq_mk_iff _ _).1 h
    let F (v : (sHom K Y) _⦋0⦌) := classOf K (lift a ((homEquiv' K Y).symm v))
    suffices ∀ v w, Relation.EqvGen π₀Rel v w → F v = F w by
      simpa [F] using this _ _ ‹Relation.EqvGen π₀Rel (homEquiv' K Y b) (homEquiv' K Y b')›
    intro v w hvw
    induction hvw with
    | rel v w hvw =>
      obtain ⟨E⟩ := hvw
      obtain ⟨h, hh⟩ := exists_mapEdge E.edge
      refine π₀.sound (Edge.mk (mapEdge (lift (fst _ _ ≫ a) h)) ?_ ?_)
      · rw [← E.src_eq, ← hh, δ_one_mapEdge, δ_one_mapEdge, Equiv.symm_apply_apply, comp_lift,
          ι₀_fst_assoc]
      · rw [← E.tgt_eq, ← hh, δ_zero_mapEdge, δ_zero_mapEdge, Equiv.symm_apply_apply, comp_lift,
          ι₁_fst_assoc]
    | refl v => rfl
    | symm v w _ ih => exact ih.symm
    | trans v w z _ _ ih ih' => exact ih.trans ih'
  refine ⟨fun c c' h => ?_, fun ⟨c, c'⟩ => ?_⟩
  · obtain ⟨a, rfl⟩ := classOf_surjective K c
    obtain ⟨a', rfl⟩ := classOf_surjective K c'
    simp only [Prod.mk.injEq, classMap_classOf] at h
    have ea : lift (a ≫ fst X Y) (a ≫ snd X Y) = a := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    have ea' : lift (a' ≫ fst X Y) (a' ≫ snd X Y) = a' := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    rw [← ea, ← ea', hcong h.1 _, hcong' h.2 _]
  · obtain ⟨a, rfl⟩ := classOf_surjective K c
    obtain ⟨b, rfl⟩ := classOf_surjective K c'
    refine ⟨classOf K (lift a b), Prod.ext ?_ ?_⟩
    · exact (classMap_classOf K _ _).trans (congrArg _ (lift_fst _ _))
    · exact (classMap_classOf K _ _).trans (congrArg _ (lift_snd _ _))

/-- Composition of classes is functorial. -/
theorem classMap_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (c : π₀ (sHom K X)) :
    classMap K g (classMap K f c) = classMap K (f ≫ g) c := by
  obtain ⟨a, rfl⟩ := classOf_surjective K c
  rw [classMap_classOf, classMap_classOf, classMap_classOf, Category.assoc]

/-- A pair of maps that is a homotopy equivalence to the product gives a bijection from classes
to pairs of classes. -/
theorem bijective_classesOfProduct {X Y Z : SSet.{u}} {f : Z ⟶ X} {g : Z ⟶ Y}
    (h : InfinityCat.IsHomotopyEquivalence (lift f g)) :
    Function.Bijective fun c : π₀ (sHom K Z) => (classMap K f c, classMap K g c) := by
  have e : (fun c => (classMap K f c, classMap K g c)) =
      (fun c => (classMap K (fst X Y) c, classMap K (snd X Y) c)) ∘ classMap K (lift f g) := by
    funext c
    simp [classMap_comp]
  rw [e]
  exact (bijective_classMap_prod K X Y).comp (bijective_classMap K h)

/-- A space that is homotopy equivalent to a point has exactly one class of maps from `K`. -/
theorem classesOfPoint {X : SSet.{u}} (h : InfinityCat.IsHomotopyEquivalence (toUnit X)) :
    Nonempty (π₀ (sHom K X)) ∧ Subsingleton (π₀ (sHom K X)) := by
  refine ⟨⟨classOf K (toUnit K ≫ h.choose)⟩, ⟨fun c c' => (bijective_classMap K h).1 ?_⟩⟩
  obtain ⟨a, rfl⟩ := classOf_surjective K c
  obtain ⟨a', rfl⟩ := classOf_surjective K c'
  rw [classMap_classOf, classMap_classOf, toUnit_unique (a ≫ toUnit X) (a' ≫ toUnit X)]

end DerivedGeometry
