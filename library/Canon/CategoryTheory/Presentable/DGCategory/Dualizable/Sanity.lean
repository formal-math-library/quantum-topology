import Canon.CategoryTheory.Presentable.DGCategory.Dualizable
import Canon.CategoryTheory.Presentable.DGCategory.Sanity

/-!
# Tests for right actions of monoidal data

A monoidal category that acts on a category from the right gives a right action on nerves. The
multiplication of a commutative group is a right action on its classifying space, and the triangle
rule makes its unit equal to its associativity: an element that is not the unit is no unit of an
action with trivial associativity.
-/

namespace AdditionalLemmas.DualizableSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open NerveAction DGCategorySanity MonoidalRightAction

universe u

section Nerve

variable (E D : Type u) [Category.{u} E] [MonoidalCategory E] [Category.{u} D]
  [MonoidalRightAction E D]

variable {E D} in
/-- The pentagon of a right action, read with the inverse associativity. -/
theorem right_pentagon (d : D) (x y z : E) :
    (αᵣ d x y).inv ⊵ᵣ z ≫ (αᵣ d (x ⊗ y) z).inv ≫ d ⊴ᵣ (α_ x y z).hom =
      (αᵣ (d ⊙ᵣ x) y z).inv ≫ (αᵣ d x (y ⊗ z)).inv := by
  rw [← cancel_mono (αᵣ d x (y ⊗ z)).hom, ← cancel_mono (αᵣ (d ⊙ᵣ x) y z).hom]
  simp only [Category.assoc, actionHom_associator, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    inv_hom_actionHomLeft, Category.id_comp]

variable {E D} in
/-- The triangle of a right action, read with the inverse associativity. -/
theorem right_triangle (d : D) (x : E) :
    (αᵣ d (𝟙_ E) x).inv ≫ d ⊴ᵣ (λ_ x).hom = (ρᵣ d).hom ⊵ᵣ x := by
  rw [actionHom_leftUnitor, Iso.inv_hom_id_assoc]

/-- The right action of a monoidal category, as a functor of two variables. -/
def rightActionFunctor : D × E ⥤ D where
  obj p := p.1 ⊙ᵣ p.2
  map f := f.1 ⊙ᵣₘ f.2
  map_id p := by simp

/-- The associativity of the right action of a monoidal category. -/
def rightActionAssoc : (prod.associativity D E E).inverse ⋙ (rightActionFunctor E D).prod (𝟭 E) ⋙
    rightActionFunctor E D ≅ (𝟭 D).prod (tensor E) ⋙ rightActionFunctor E D :=
  NatIso.ofComponents (fun p => (αᵣ p.1 p.2.1 p.2.2).symm)
    fun f => actionAssocIso_inv_naturality f.1 f.2.1 f.2.2

/-- The unit of the right action of a monoidal category. -/
def rightActionUnit : Prod.sectL D (𝟙_ E) ⋙ rightActionFunctor E D ≅ 𝟭 D :=
  NatIso.ofComponents (fun d => ρᵣ d)
    fun f => (congrArg (· ≫ _) (actionHom_id f _)).trans (actionUnitIso_hom_naturality f).symm

/-- The components of the associativity homotopy on nerves. -/
theorem homEquiv_rightAssoc (m : (nerve D) _⦋0⦌) (x y : (nerve E) _⦋0⦌) :
    nerve.homEquiv ((homotopyOn (nerveTriple D E E) (rightActionAssoc E D).hom rfl rfl :
      Homotopy ((α_ (nerve D) (nerve E) (nerve E)).inv ≫ nerveTwo (rightActionFunctor E D) ▷ nerve E ≫
        nerveTwo (rightActionFunctor E D)) (nerve D ◁ nerveTwo (tensor E) ≫
          nerveTwo (rightActionFunctor E D))).component (m, x, y)) =
      (αᵣ (nerveEquiv m) (nerveEquiv x) (nerveEquiv y)).inv :=
  (homEquiv_component ..).trans ((Category.id_comp _).trans (Category.comp_id _))

/-- The components of the unit homotopy on nerves. -/
theorem homEquiv_rightUnit (m : (nerve D) _⦋0⦌) :
    nerve.homEquiv ((homotopyOn (𝟙 _) (rightActionUnit E D).hom rfl rfl :
      Homotopy (lift (𝟙 (nerve D)) (const (nerveEquiv.symm (𝟙_ E))) ≫
        nerveTwo (rightActionFunctor E D)) (𝟙 (nerve D))).component m) = (ρᵣ (nerveEquiv m)).hom :=
  (homEquiv_component ..).trans ((Category.id_comp _).trans (Category.comp_id _))

/-- The right action of a monoidal category gives a right action on nerves. -/
noncomputable def nerveRightAction : (nerveMonoidal E).RightAction (nerve D) where
  act := nerveTwo (rightActionFunctor E D)
  associator := homotopyOn (nerveTriple D E E) (rightActionAssoc E D).hom rfl rfl
  unitor := homotopyOn (𝟙 _) (rightActionUnit E D).hom rfl rfl
  invertible := ⟨componentwiseInvertible_homotopyOn _ _ _ _,
    componentwiseInvertible_homotopyOn _ _ _ _⟩
  pentagon m x y z := (pentagon_nerve_iff
    ((homEquiv_mapEdge _ _ _).trans (congrArg (rightActionFunctor E D).map
      (congrArg₂ Prod.mkHom (homEquiv_rightAssoc E D m x y) (nerve.homEquiv_id z))))
    (homEquiv_rightAssoc E D m ((nerveTwo (tensor E)).app _ (x, y)) z)
    ((homEquiv_mapEdge _ _ _).trans (congrArg (rightActionFunctor E D).map
      (congrArg₂ Prod.mkHom (nerve.homEquiv_id m)
        (homEquiv_assocHomotopy (T := tensor E) (A := tensor E) (associatorNatIso E).hom x y z))))
    (homEquiv_rightAssoc E D ((nerveTwo (rightActionFunctor E D)).app _ (m, x)) y z)
    (homEquiv_rightAssoc E D m x ((nerveTwo (tensor E)).app _ (y, z)))).2 (by
      refine Eq.trans ?_ (right_pentagon (nerveEquiv m) (nerveEquiv x) (nerveEquiv y) (nerveEquiv z))
      exact congrArg₂ (· ≫ ·) (actionHom_id _ _) (congrArg (_ ≫ ·) (id_actionHom _ _)))
  triangle m x := (triangle_nerve_iff
    (homEquiv_rightAssoc E D m (nerveEquiv.symm (𝟙_ E)) x)
    ((homEquiv_mapEdge _ _ _).trans (congrArg (rightActionFunctor E D).map
      (congrArg₂ Prod.mkHom (nerve.homEquiv_id m)
        (homEquiv_leftHomotopy (leftUnitorIso E).hom x))))
    ((homEquiv_mapEdge _ _ _).trans (congrArg (rightActionFunctor E D).map
      (congrArg₂ Prod.mkHom (homEquiv_rightUnit E D m) (nerve.homEquiv_id x))))).2 (by
      refine Eq.trans ?_ ((right_triangle (nerveEquiv m) (nerveEquiv x)).trans
        (actionHom_id _ _).symm)
      exact congrArg (_ ≫ ·) (id_actionHom _ _))

end Nerve

section Group

variable {G : Type} [CommGroup G]

/-- For a right action by the multiplication of a commutative group, the unit is the associativity.
So with trivial associativity an element that is not the unit of the group gives no right action. -/
theorem element_unitor_eq_associator (A : (mulData G).RightAction (nerve (SingleObj G)))
    (h : A.act = nerveTwo (mulFunctor G)) (x : (nerve (SingleObj G) ⊗
      (nerve (SingleObj G) ⊗ nerve (SingleObj G)) : SSet) _⦋0⦌) (m : (nerve (SingleObj G)) _⦋0⦌) :
    element (A.unitor.component m) = element (A.associator.component x) := by
  obtain ⟨t, β, r, _, _, k⟩ := A
  obtain rfl : t = _ := h
  have e (y) : element (β.component y) = element (β.component x) :=
    congrArg (fun v => element (β.component v)) (Subsingleton.elim (α := _ × (_ × _)) y x)
  let y : (nerve (SingleObj G) ⊗ (nerve (SingleObj G) ⊗ nerve (SingleObj G)) : SSet) _⦋0⦌ :=
    (m, (const (mulData G).unit : nerve (SingleObj G) ⟶ _).app _ m, m)
  have p : element (.id m) * element ((mulData G).leftUnitor.component m) *
      element (β.component y) = element (r.component m) * element (.id m) :=
    (triangle_nerve_iff rfl
      (homEquiv_mapEdge (mulFunctor G) (.id m) ((mulData G).leftUnitor.component m))
      (homEquiv_mapEdge (mulFunctor G) (r.component m) (.id m))).1 (k m m)
  have i : element (.id m) = (1 : G) := nerve.homEquiv_id m
  have l : element ((mulData G).leftUnitor.component m) = (1 : G) :=
    homEquiv_leftHomotopy (scalarLeft 1) m
  rw [i, l, e y] at p
  simpa using p.symm

/-- The element `c` of a commutative group, as associativity and as unit, gives a right action. -/
theorem exists_rightAction (c : G) : ∃ A : (mulData G).RightAction (nerve (SingleObj G)),
    A.act = nerveTwo (mulFunctor G) ∧ ∀ m, element (A.unitor.component m) = c :=
  ⟨{  act := nerveTwo (mulFunctor G)
      associator := assocHomotopy (scalarAssoc c)
      unitor := rightHomotopy (scalarRight c)
      invertible := ⟨componentwiseInvertible_homotopyOn _ (asIso (scalarAssoc c)) _ _,
        componentwiseInvertible_homotopyOn _ (asIso (scalarRight c)) _ _⟩
      pentagon := fun m x y z => (pentagon_nerve_iff
        ((homEquiv_mapEdge _ _ _).trans (congrArg (mulFunctor G).map (congrArg₂ Prod.mkHom
          (homEquiv_assocHomotopy (scalarAssoc c) m x y) (nerve.homEquiv_id z))))
        (homEquiv_assocHomotopy (scalarAssoc c) m _ z)
        ((homEquiv_mapEdge _ _ _).trans (congrArg (mulFunctor G).map (congrArg₂ Prod.mkHom
          (nerve.homEquiv_id m) (homEquiv_assocHomotopy (scalarAssoc 1) x y z))))
        (homEquiv_assocHomotopy (scalarAssoc c) _ y z)
        (homEquiv_assocHomotopy (scalarAssoc c) m x _)).2 (by
          change (1 * 1) * c * (c * 1) = c * c
          simp)
      triangle := fun m x => (triangle_nerve_iff
        (homEquiv_assocHomotopy (scalarAssoc c) m (nerveEquiv.symm (SingleObj.star G)) x)
        ((homEquiv_mapEdge _ _ _).trans (congrArg (mulFunctor G).map (congrArg₂ Prod.mkHom
          (nerve.homEquiv_id m) (homEquiv_leftHomotopy (scalarLeft 1) x))))
        ((homEquiv_mapEdge _ _ _).trans (congrArg (mulFunctor G).map (congrArg₂ Prod.mkHom
          (homEquiv_rightHomotopy (scalarRight c) m) (nerve.homEquiv_id x))))).2 (by
          change (1 * 1) * c = c * 1
          simp) }, rfl, fun m => homEquiv_rightHomotopy (scalarRight c) m⟩

end Group

end AdditionalLemmas.DualizableSanity
