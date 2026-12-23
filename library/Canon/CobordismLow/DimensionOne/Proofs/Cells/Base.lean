import Canon.CobordismLow.DimensionOne.Proofs.Pairing.Base
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.SnakeLists

/-!
# The pairing in the diagram of lists

The two points and the cap, with fixed names, give a map from the diagram of a pairing to the
diagram of families of lists.

## Main definitions

* `CobordismLow.DimensionOne.corepAt`: the map out of a corepresented diagram at a vertex.
* `CobordismLow.DimensionOne.baseToList`: the pairing in the diagram of lists.
-/

open CategoryTheory Limits Simplicial Opposite HigherCat

namespace CobordismLow.DimensionOne

open Local

variable {X : Diagram} {d d' : Index}

/-- The constant simplices at a vertex. -/
def constAt (x : (X.obj d) _⦋0⦌) (l : SimplexCategoryᵒᵖ) : (X.obj d).obj l :=
  (X.obj d).map (SimplexCategory.const l.unop ⦋0⦌ 0).op x

/-- A simplicial operator keeps constant simplices constant. -/
theorem map_constAt (x : (X.obj d) _⦋0⦌) {l l' : SimplexCategoryᵒᵖ} (f : l ⟶ l') :
    (X.obj d).map f (constAt x l) = constAt x l' := by
  rw [constAt, ← Functor.map_comp_apply]
  exact congrArg (fun g => (X.obj d).map g x) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- The maps of a diagram keep constant simplices constant. -/
theorem app_constAt (u : d ⟶ d') (x : (X.obj d) _⦋0⦌) (l : SimplexCategoryᵒᵖ) :
    (X.map u).app l (constAt x l) = constAt ((X.map u).app _ x) l :=
  NatTrans.naturality_apply (X.map u) _ x

/-- The map out of a corepresented diagram at a vertex. -/
def corepAt (x : (X.obj d) _⦋0⦌) : corep d ⟶ X where
  app d' :=
    { app := fun l => ↾fun u : d ⟶ d' => (X.map u).app l (constAt x l)
      naturality := fun l l' f => by
        ext u
        exact ((NatTrans.naturality_apply (X.map u) f _).symm.trans
          (congrArg ((X.map u).app l') (map_constAt x f))).symm }
  naturality d₁ d₂ v := by
    ext l u
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp u v) l) _

/-- Restricting the map at a vertex along a map of indices moves the vertex. -/
theorem corepMap_corepAt (u : d ⟶ d') (x : (X.obj d) _⦋0⦌) :
    corepMap u ≫ corepAt x = corepAt ((X.map u).app _ x) := by
  ext d'' l v
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp u v) l) _).trans ?_
  exact congrArg ((X.map v).app l) (app_constAt u x l)

/-- The map at a vertex takes a map of indices to the image of the vertex. -/
theorem corepAt_app (u : d ⟶ d') (x : (X.obj d) _⦋0⦌) :
    ((corepAt x).app d').app (op ⦋0⦌) u = (X.map u).app _ x := by
  change (X.map u).app _ ((X.obj d).map _ x) = _
  rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 _ from
    Quiver.Hom.unop_inj (Subsingleton.elim _ _), Functor.map_id_apply]

namespace Lists

/-- A family as a vertex of the diagram of lists. -/
noncomputable def familyVertex {m k : ℕ} (F : Family m k) :
    (listsDiagram.obj (Index.mk m k)) _⦋0⦌ :=
  ComposableArrows.mk₀ F

/-- The maps of the diagram of lists pull families back. -/
theorem map_familyVertex {m m' k k' : ℕ} (u : Index.mk m k ⟶ Index.mk m' k') (F : Family m k) :
    (listsDiagram.map u).app _ (familyVertex F) =
      familyVertex (F.pull (labelMap u.1) (u.2.unop 0).toOrderHom) :=
  ComposableArrows.ext₀ rfl

/-- The name of the positive point. -/
def posName : Name := fun _ => 0

/-- The name of the negative point. -/
def negName : Name := fun _ => 1

/-- The two names differ. -/
theorem posName_ne_negName : posName ≠ negName := fun h => zero_ne_one (congrFun h 0)

/-- The name of the third point. -/
def strandName : Name := fun _ ↦ 2

/-- The third name differs from the positive one. -/
theorem posName_ne_strandName : posName ≠ strandName := fun h ↦ by
  simpa [posName, strandName] using congrFun h 0

/-- The third name differs from the negative one. -/
theorem negName_ne_strandName : negName ≠ strandName := fun h ↦ by
  simpa [negName, strandName] using congrFun h 0

/-- A positive and a negative point. -/
abbrev pointPair : Family 2 0 :=
  capPoints posName_ne_negName

/-- The family without labels. -/
abbrev noPoint : Family 0 0 :=
  Family.empty 0 0

/-- The labels of the identity. -/
theorem labelMap_id (a : SegalGamma) : labelMap (𝟙 a) = some :=
  funext fun i => finSuccEquiv_succ i

end Lists

open Lists

/-- The pairing in the diagram of lists: two points and the cap. -/
noncomputable def baseToList : dualBase ⟶ listsDiagram :=
  pushout.desc (corepAt (familyVertex (capFamily posName_ne_negName)))
    (coprod.desc (corepAt (familyVertex pointPair)) (corepAt (familyVertex noPoint))) (by
      apply coprod.hom_ext <;>
        simp only [pairingEnds, pairingAttach, coprod.inl_desc_assoc, coprod.inr_desc_assoc,
          coprod.inl_map_assoc, coprod.inr_map_assoc, coprod.inl_desc, coprod.inr_desc,
          corepMap_corepAt, map_familyVertex]
      · exact congrArg (fun F => corepAt (familyVertex F))
          ((congrArg (fun φ => (capFamily posName_ne_negName).pull φ _) (labelMap_id _)).trans
            capFamily_face_one)
      · exact congrArg (fun F => corepAt (familyVertex F))
          ((congrArg (fun φ => (capFamily posName_ne_negName).pull φ _) (labelMap_id _)).trans
            (capFamily_face_zero.trans (Family.pull_empty _ _).symm)))

/-- The arrow of a pairing goes to the cap. -/
theorem arrow_baseToList :
    dualBase.arrow ≫ baseToList = corepAt (familyVertex (capFamily posName_ne_negName)) :=
  pushout.inl_desc _ _ _

/-- The two points of a pairing go to the two points. -/
theorem points_baseToList : dualBase.points ≫ baseToList = corepAt (familyVertex pointPair) := by
  exact (Category.assoc _ _ _).trans
    ((congrArg (coprod.inl ≫ ·) (pushout.inr_desc _ _ _)).trans (coprod.inl_desc _ _))

/-- The unit of a pairing goes to the empty family. -/
theorem unit_baseToList : dualBase.unit ≫ baseToList = corepAt (familyVertex noPoint) := by
  exact (Category.assoc _ _ _).trans
    ((congrArg (coprod.inr ≫ ·) (pushout.inr_desc _ _ _)).trans (coprod.inr_desc _ _))

/-- The value at a map of indices of a composite with the map at a vertex. -/
theorem app_points_baseToList {m k : ℕ} (u : Index.mk 2 0 ⟶ Index.mk m k) :
    (baseToList.app (Index.mk m k)).app (op ⦋0⦌) ((dualBase.points.app _).app _ u) =
      familyVertex (pointPair.pull (labelMap u.1) (u.2.unop 0).toOrderHom) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (NatTrans.congr_app points_baseToList _) _) u).trans ?_
  rw [corepAt_app, map_familyVertex]

/-- The positive point goes to one positive crossing. -/
theorem baseToList_positive :
    (baseToList.app (Index.mk 1 0)).app (op ⦋0⦌) dualBase.positive =
      familyVertex (singlePoint true posName) :=
  (app_points_baseToList _).trans (congrArg familyVertex capPoints_first)

end CobordismLow.DimensionOne
