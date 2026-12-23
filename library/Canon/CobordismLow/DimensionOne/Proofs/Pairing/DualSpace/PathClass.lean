import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.Comparison
import Canon.Bridge.Proofs.HigherCat.InvertibleEdge
import Canon.Lemmas.HigherCat.EdgeClass
import Canon.Lemmas.HigherCat.HoCatSegalSpace

/-!
# Classes of paths of objects

In a Segal space, the components of a space of arrows are the morphisms of the homotopy category.
A path of objects gives an isomorphism of objects there, and moving an arrow along paths of its
ends is conjugation by these isomorphisms.

## Main definitions and results

* `CobordismLow.DimensionOne.classHom`: the morphism of a component of a space of arrows.
* `CobordismLow.DimensionOne.pathHom`: the morphism of a path of objects.
* `CobordismLow.DimensionOne.pathHom_comp_classHom`: moving along paths is conjugation.
* `CobordismLow.DimensionOne.homOfEdge_comp_pathHom`: a path of edges gives a commuting square.
* `CobordismLow.DimensionOne.map_pathHom`: naturality.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace CobordismLow.DimensionOne

variable {X Y : NUpleSimplicialSpace.{0} 1}

/-- The morphism of the homotopy category given by a component of a space of arrows. -/
noncomputable def classHom {x y : X.Obj}
    (c : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))) : hoCat.mk x ⟶ hoCat.mk y :=
  SSet.π₀.lift (fun a : (X.homSpace x y).Obj => hoCat.homMk a)
    (fun _ _ e => hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq (SSet.π₀.sound e))) c

/-- The morphism of the component of an arrow is the class of the arrow. -/
theorem classHom_mk {x y : X.Obj} (a : (X.homSpace x y).Obj) :
    classHom (SSet.π₀.mk
      (a : (mapSpace X.zeroSlice (X.objZero x) (X.objZero y)) _⦋0⦌)) = hoCat.homMk a :=
  rfl

/-- The morphism of the component of an edge with constant paths is the class of the edge. -/
theorem classHom_mk_point {x y : X.Obj} (f : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource X.zeroSlice f = X.objZero x) (ht : edgeTarget X.zeroSlice f = X.objZero y) :
    classHom (SSet.π₀.mk (mapSpace.point X.zeroSlice f hs ht)) = hoCat.homOfEdge f hs ht :=
  rfl

/-- The component of an identity arrow gives the identity. -/
theorem classHom_idPoint (x : X.Obj) :
    classHom (SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (X.objZero x))) = 𝟙 (hoCat.mk x) := by
  rw [← idHom_eq_idPoint, ← hoCat.homMk_idHom]
  rfl

/-- Composites of components give composites of morphisms. -/
theorem classHom_comp {x y z : X.Obj}
    {u : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))}
    {v : SSet.π₀ (mapSpace X.zeroSlice (X.objZero y) (X.objZero z))}
    {w : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero z))}
    (h : IsComposite X.zeroSlice u v w) : classHom u ≫ classHom v = classHom w := by
  obtain ⟨t, rfl, rfl, rfl⟩ := h
  exact hoCat.homMk_comp t

/-- A map carries the morphism of a component to that of its image. -/
theorem map_classHom (f : X ⟶ Y) {x y : X.Obj}
    (c : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))) :
    (hoCat.map f).map (classHom c) =
      classHom (x := objMap f x) (y := objMap f y)
        (SSet.mapπ₀ ((homSpaceMap f x y).app (op (zeroIndex 0))) c) := by
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
  refine (hoCat.map_map_homMk f a).trans ?_
  exact congrArg classHom (SSet.mapπ₀_mk _ _).symm

/-- In a Segal space the components of a space of arrows are the morphisms. -/
theorem classHom_bijective (hX : IsSegalSpace X.zeroSlice) (x y : X.Obj) :
    Function.Bijective (classHom (x := x) (y := y)) := by
  refine ⟨fun u v h => ?_, fun f => ?_⟩
  · obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective u
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective v
    exact hoCat.π₀_mk_eq_of_homMk_eq hX h
  · obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq hX f
    exact ⟨SSet.π₀.mk (a : (mapSpace X.zeroSlice (X.objZero x) (X.objZero y)) _⦋0⦌),
      classHom_mk a⟩

/-- Transport along a constant path of the base fixes every component of a homotopy fibre. -/
theorem pathEquiv_of_const {A Z : SSet.{0}} [SSet.KanComplex A] [SSet.KanComplex Z] (f : A ⟶ Z)
    (g : Δ[0] ⟶ Z) (γ : Δ[1] ⟶ Z) (hγ : γ = SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ g)
    (h₀ : g ≫ 𝟙 Z = intervalVertex 0 ≫ γ) (h₁ : g ≫ 𝟙 Z = intervalVertex 1 ≫ γ)
    (c : SSet.π₀ (hoPullback f g)) : hoPullback.pathEquiv f γ h₀ h₁ c = c := by
  rw [hoPullback.pathEquiv_eq_iff]
  let r := hoPullback.map (f := f) (g := γ) (f' := f) (g' := g) (𝟙 A)
    (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 Z) (by simp) (by simp [hγ])
  have hr : ∀ (i : Fin 2) (h : g ≫ 𝟙 Z = intervalVertex i ≫ γ),
      hoPullback.map (f := f) (g := g) (f' := f) (g' := γ) (𝟙 A) (intervalVertex i) (𝟙 Z)
        (by simp) h ≫ r = 𝟙 _ := fun i h =>
    hoPullback.hom_ext (by simp [r])
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by simp [r])
  have hinj : Function.Injective (SSet.mapπ₀ r) := by
    intro a b hab
    obtain ⟨a, rfl⟩ := (isWeakEquivalence_hoPullback_map_const f γ 0 h₀).bijective_mapπ₀.2 a
    obtain ⟨b, rfl⟩ := (isWeakEquivalence_hoPullback_map_const f γ 0 h₀).bijective_mapπ₀.2 b
    rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, hr] at hab
    rw [SSet.mapπ₀_id_apply, SSet.mapπ₀_id_apply] at hab
    rw [hab]
  apply hinj
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, hr, hr]

section Path

variable [SSet.KanComplex (X.zeroSlice _⦋1⦌)]
  [SSet.KanComplex (X.zeroSlice _⦋0⦌ ⊗ X.zeroSlice _⦋0⦌)]

/-- The morphism of a path of objects: the identity of its start moved along the path. -/
noncomputable def pathHom {x y : X.Obj} (p : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ p = SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero y)) : hoCat.mk x ⟶ hoCat.mk y :=
  classHom (mapSpace.pathEquiv X.zeroSlice (SSet.const (X.objZero x)) p
    (SSet.comp_const _ _) (SSet.comp_const _ _) h₀ h₁
    (SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (X.objZero x))))

omit [SSet.KanComplex (X.zeroSlice _⦋1⦌)] in
/-- Moving along constant paths fixes every component of arrows. -/
theorem pathEquiv_const [SSet.KanComplex (X.zeroSlice _⦋1⦌)] {x y : X.Obj}
    (c : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))) :
    mapSpace.pathEquiv X.zeroSlice (SSet.const (X.objZero x)) (SSet.const (X.objZero y))
      (SSet.comp_const _ _) (SSet.comp_const _ _) (SSet.comp_const _ _) (SSet.comp_const _ _)
      c = c :=
  pathEquiv_of_const _ _ _ (by simp [comp_lift, SSet.comp_const]) _ _ c

/-- A constant path gives the identity. -/
theorem pathHom_const (x : X.Obj) :
    pathHom (SSet.const (X.objZero x)) (SSet.comp_const _ _) (SSet.comp_const _ _) =
      𝟙 (hoCat.mk x) := by
  rw [pathHom, pathEquiv_const, classHom_idPoint]

variable [SSet.KanComplex (X.zeroSlice _⦋2⦌)]
  [SSet.KanComplex (X.zeroSlice _⦋0⦌ ⊗ (X.zeroSlice _⦋0⦌ ⊗ X.zeroSlice _⦋0⦌))]

/-- Moving a component along paths of its ends is conjugation by their morphisms. -/
theorem pathHom_comp_classHom (hX : IsSegalSpace X.zeroSlice) {x x' y y' : X.Obj}
    (p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (X.objZero x))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero x'))
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero y))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y'))
    (u : SSet.π₀ (mapSpace X.zeroSlice (X.objZero x) (X.objZero y))) :
    pathHom p hp₀ hp₁ ≫ classHom (mapSpace.pathEquiv X.zeroSlice p q hp₀ hp₁ hq₀ hq₁ u) =
      classHom u ≫ pathHom q hq₀ hq₁ := by
  have hl := (isComposite_pathEquiv_iff X.zeroSlice (SSet.const (X.objZero x)) p q
    (SSet.comp_const _ _) (SSet.comp_const _ _) hp₀ hp₁ hq₀ hq₁ _ u u).1
    (SegalComposition.id_left hX u)
  have hr := (isComposite_pathEquiv_iff X.zeroSlice (SSet.const (X.objZero x))
    (SSet.const (X.objZero y)) q (SSet.comp_const _ _) (SSet.comp_const _ _) (SSet.comp_const _ _)
    (SSet.comp_const _ _) hq₀ hq₁ u _ u).1 (SegalComposition.id_right hX u)
  rw [pathEquiv_const] at hr
  exact (classHom_comp hl).trans (classHom_comp hr).symm

/-- A path of edges gives a commuting square of the classes of its ends and of the paths of their
end points. -/
theorem homOfEdge_comp_pathHom (hX : IsSegalSpace X.zeroSlice) {x x' y y' : X.Obj}
    (σ : Δ[1] ⟶ X.zeroSlice _⦋1⦌) {a b : (X.zeroSlice _⦋1⦌) _⦋0⦌}
    (hσ₀ : intervalVertex 0 ≫ σ = SSet.const a) (hσ₁ : intervalVertex 1 ≫ σ = SSet.const b)
    (hs : edgeSource X.zeroSlice a = X.objZero x) (ht : edgeTarget X.zeroSlice a = X.objZero y)
    (hs' : edgeSource X.zeroSlice b = X.objZero x') (ht' : edgeTarget X.zeroSlice b = X.objZero y')
    (p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp : p = σ ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (hq : q = σ ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (X.objZero x))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero x'))
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero y))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y')) :
    hoCat.homOfEdge a hs ht ≫ pathHom q hq₀ hq₁ =
      pathHom p hp₀ hp₁ ≫ hoCat.homOfEdge b hs' ht' := by
  rw [← classHom_mk_point a hs ht, ← pathHom_comp_classHom hX p q hp₀ hp₁ hq₀ hq₁,
    Bridge.pathEquiv_mk_point X.zeroSlice σ hσ₀ hσ₁ hs ht hs' ht' p q hp hq hp₀ hp₁ hq₀ hq₁,
    classHom_mk_point]

variable [SSet.KanComplex (Y.zeroSlice _⦋1⦌)]
  [SSet.KanComplex (Y.zeroSlice _⦋0⦌ ⊗ Y.zeroSlice _⦋0⦌)]

omit [SSet.KanComplex (X.zeroSlice _⦋2⦌)]
  [SSet.KanComplex (X.zeroSlice _⦋0⦌ ⊗ (X.zeroSlice _⦋0⦌ ⊗ X.zeroSlice _⦋0⦌))] in
/-- A map carries the morphism of a path to that of the image path. -/
theorem map_pathHom (f : X ⟶ Y) {x y : X.Obj} (p : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ p = SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero y))
    (h₀' : intervalVertex 0 ≫ p ≫ (Bridge.zeroSliceMap f).app (op ⦋0⦌) =
      SSet.const (Y.objZero (objMap f x)))
    (h₁' : intervalVertex 1 ≫ p ≫ (Bridge.zeroSliceMap f).app (op ⦋0⦌) =
      SSet.const (Y.objZero (objMap f y))) :
    (hoCat.map f).map (pathHom p h₀ h₁) =
      pathHom (p ≫ (Bridge.zeroSliceMap f).app (op ⦋0⦌)) h₀' h₁' := by
  have hx : (((Bridge.zeroSliceMap f).app (op ⦋0⦌)).app (op ⦋0⦌)) (X.objZero x) =
      Y.objZero (objMap f x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (f.naturality (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op) (op ⦋0⦌)) x
  have hy : (((Bridge.zeroSliceMap f).app (op ⦋0⦌)).app (op ⦋0⦌)) (X.objZero y) =
      Y.objZero (objMap f y) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (f.naturality (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op) (op ⦋0⦌)) y
  unfold pathHom
  rw [map_classHom]
  refine congrArg classHom ?_
  refine (hoPullback.pathEquiv_mapπ₀
    (X := X.zeroSlice _⦋1⦌) (Z := X.zeroSlice _⦋0⦌ ⊗ X.zeroSlice _⦋0⦌)
    (X' := Y.zeroSlice _⦋1⦌) (Z' := Y.zeroSlice _⦋0⦌ ⊗ Y.zeroSlice _⦋0⦌)
    (g₀ := lift (SSet.const (X.objZero x)) (SSet.const (X.objZero x)))
    (g₁ := lift (SSet.const (X.objZero x)) (SSet.const (X.objZero y)))
    (g₀' := lift (SSet.const (Y.objZero (objMap f x))) (SSet.const (Y.objZero (objMap f x))))
    (g₁' := lift (SSet.const (Y.objZero (objMap f x))) (SSet.const (Y.objZero (objMap f y))))
    _ (lift (SSet.const (X.objZero x)) p)
    (by rw [Category.comp_id, comp_lift, SSet.comp_const, h₀])
    (by rw [Category.comp_id, comp_lift, SSet.comp_const, h₁]) _
    (lift (SSet.const (Y.objZero (objMap f x))) (p ≫ (Bridge.zeroSliceMap f).app (op ⦋0⦌)))
    (by rw [Category.comp_id, comp_lift, SSet.comp_const, h₀'])
    (by rw [Category.comp_id, comp_lift, SSet.comp_const, h₁'])
    ((Bridge.zeroSliceMap f).app (op ⦋1⦌))
    ((Bridge.zeroSliceMap f).app (op ⦋0⦌) ⊗ₘ (Bridge.zeroSliceMap f).app (op ⦋0⦌)) ?_ ?_
    (by rw [Category.id_comp]; ext : 1 <;> simp [SSet.const_comp, hx])
    (by rw [Category.id_comp]; ext : 1 <;> simp [SSet.const_comp, hx, hy]) _).symm.trans ?_
  · change CartesianMonoidalCategory.lift
      (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫ _ = _ ≫
      CartesianMonoidalCategory.lift (Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (Y.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
    rw [lift_map, comp_lift]
    simp only [NatTrans.naturality]
  · rw [Category.id_comp]
    ext : 1
    · simpa [SSet.const_comp] using congrArg SSet.const hx
    · simp
  · refine congrArg _ ?_
    refine (SSet.mapπ₀_mk _ _).trans ?_
    have h := objMap_homSpaceMap_idHom f x
    rw [idHom_eq_idPoint, idHom_eq_idPoint] at h
    exact congrArg SSet.π₀.mk h

end Path

end CobordismLow.DimensionOne
