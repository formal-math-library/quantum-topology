import Canon.Lemmas.ComplementaryLemmas.SheafFormalism.PointRepresentation

/-!
# Equivariant sheaves on a group are modules

For sheaves of `k`-modules on discrete spaces, the equivariant sheaves on the space `G` for the group
`G` acting on itself by left multiplication are the `k`-modules: the quotient `G\G` is the point.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace ComplementaryLemmas.ModuleFamilies

variable {k : Type u} [CommRing k] {G : Type u} [Group G]

attribute [local instance] ModObj.regular

variable (k G) in
/-- The `G`-equivariant sheaves of `k`-modules on `G`. -/
abbrev TorsorSheaf : Type _ :=
  ShriekSheafFormalism.EquivariantSheaf (formalism k) (groupObj G).X (Y := (groupObj G).X) ⊤

variable (k G) in
/-- The constant equivariant sheaf on `G` of a module. -/
def constSheaf : LargeModule k ⥤ TorsorSheaf k G where
  obj V :=
    { obj :=
        { obj := fun _ => V
          hom := fun _ _ _ _ _ _ => 𝟙 V
          pullHom_hom := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
            subst_vars
            rfl
          hom_one := fun _ _ _ => rfl
          hom_comp := fun _ _ _ _ _ _ _ _ _ => rfl }
      property := trivial }
  map φ := ObjectProperty.homMk
    { hom := fun _ => φ
      comm := fun _ _ _ _ _ => rfl }

/-- An element of `G` as a point of the space `G`. -/
abbrev point (g : G) : PUnit.{u + 1} ⟶ (groupObj G).X := ↾fun _ => g

lemma point_smul_point {g x y : G} (h : g * x = y) : point g • point x = point y := by
  ext
  exact h

/-- The lifting of the action of one element on the stalks of an equivariant sheaf on `G`. -/
def stalkTrans (M : TorsorSheaf k G) (g x y : G) (h : g * x = y) : M.obj.obj x ⟶ M.obj.obj y :=
  M.obj.hom (point g) (point x) (point y) (point_smul_point h) PUnit.unit

lemma point_mul (g g' : G) : point g' * point g = point (g' * g) := by
  ext
  rfl

lemma stalkTrans_comp (M : TorsorSheaf k G) (g g' g'' x y z : G) (h : g * x = y) (h' : g' * y = z)
    (h'' : g'' * x = z) (hg : g'' = g' * g) :
    stalkTrans M g x y h ≫ stalkTrans M g' y z h' = stalkTrans M g'' x z h'' := by
  have key : ∀ (p : PUnit.{u + 1} ⟶ (groupObj G).X) (hp : p = point g' * point g)
      (hp' : p • point x = point z), M.obj.hom (point g) (point x) (point y) (point_smul_point h) ≫
        M.obj.hom (point g') (point y) (point z) (point_smul_point h') =
      M.obj.hom p (point x) (point z) hp' := by
    rintro _ rfl hp'
    exact M.obj.hom_comp _ _ _ _ _ _ _ _
  exact congrFun (key (point g'') (by rw [point_mul, hg]) (point_smul_point h'')) PUnit.unit

lemma hom_apply_eq_stalkTrans (M : TorsorSheaf k G) {Y : Type u} (g x₁ x₂ : Y ⟶ (groupObj G).X)
    (h : g • x₁ = x₂) (y : Y) :
    M.obj.hom g x₁ x₂ h y = stalkTrans M (g y) (x₁ y) (x₂ y) (ConcreteCategory.congr_hom h y) :=
  congrFun (M.obj.pullHom_hom (↾fun _ : PUnit.{u + 1} => y) g x₁ x₂ h (point (g y)) (point (x₁ y))
    (point (x₂ y)) rfl rfl rfl (point_smul_point (ConcreteCategory.congr_hom h y))) PUnit.unit

lemma stalkTrans_one (M : TorsorSheaf k G) (g x : G) (h : g * x = x) (hg : g = 1) :
    stalkTrans M g x x h = 𝟙 _ := by
  have key : ∀ (p : PUnit.{u + 1} ⟶ (groupObj G).X) (_ : p = 1) (hp : p • point x = point x),
      M.obj.hom p (point x) (point x) hp = 𝟙 _ := by
    rintro _ rfl hp
    exact M.obj.hom_one _ _
  exact congrFun (key (point g) (by rw [hg]; rfl) (point_smul_point h)) PUnit.unit

/-- An equivariant sheaf on `G` is the constant sheaf of its stalk at `1`. -/
def constSheafIso (M : TorsorSheaf k G) : (constSheaf k G).obj (M.obj.obj (1 : G)) ≅ M where
  hom := ObjectProperty.homMk
    { hom := fun x => stalkTrans M x 1 x (mul_one x)
      comm := fun _ g x₁ x₂ h => funext fun y => by
        refine (congrArg (stalkTrans M (x₁ y) 1 (x₁ y) (mul_one (x₁ y : G)) ≫ ·)
          (hom_apply_eq_stalkTrans M g x₁ x₂ h y)).trans ?_
        refine (stalkTrans_comp M _ _ (x₂ y) _ _ _ _ _ (mul_one (x₂ y : G))
          (ConcreteCategory.congr_hom h y).symm).trans (Category.id_comp _).symm }
  inv := ObjectProperty.homMk
    { hom := fun x => stalkTrans M (x : G)⁻¹ x 1 (inv_mul_cancel (x : G))
      comm := fun _ g x₁ x₂ h => funext fun y => by
        have hy : (g y : G) * (x₁ y : G) = (x₂ y : G) := ConcreteCategory.congr_hom h y
        refine (Category.comp_id (stalkTrans M (x₁ y : G)⁻¹ (x₁ y) 1
          (inv_mul_cancel (x₁ y : G)))).trans (Eq.symm ?_)
        refine (congrArg (· ≫ stalkTrans M (x₂ y : G)⁻¹ (x₂ y) 1 (inv_mul_cancel (x₂ y : G)))
          (hom_apply_eq_stalkTrans M g x₁ x₂ h y)).trans ?_
        exact stalkTrans_comp M _ _ _ _ _ _ _ _ (inv_mul_cancel (x₁ y : G))
          (eq_inv_mul_of_mul_eq (eq_mul_inv_of_mul_eq hy).symm) }
  hom_inv_id := ObjectProperty.hom_ext _ (Pseudofunctor.EquivariantObject.Hom.ext (funext fun x =>
    (stalkTrans_comp M _ _ _ _ _ _ (mul_one (x : G)) (inv_mul_cancel (x : G)) (mul_one (1 : G))
      (inv_mul_cancel (x : G)).symm).trans
      (stalkTrans_one M _ _ _ rfl)))
  inv_hom_id := ObjectProperty.hom_ext _ (Pseudofunctor.EquivariantObject.Hom.ext (funext fun x =>
    (stalkTrans_comp M _ _ _ _ _ _ (inv_mul_cancel (x : G)) (mul_one (x : G)) (one_mul (x : G))
      (mul_inv_cancel (x : G)).symm).trans
      (stalkTrans_one M _ _ _ rfl)))

instance : (constSheaf k G).EssSurj where
  mem_essImage M := ⟨M.obj.obj (1 : G), ⟨constSheafIso M⟩⟩

instance : (constSheaf k G).Faithful where
  map_injective {V W _ _} h := congrArg
    (fun φ : (constSheaf k G).obj V ⟶ (constSheaf k G).obj W => φ.hom.hom (1 : G)) h

instance : (constSheaf k G).Full where
  map_surjective {V W} f := ⟨f.hom.hom (1 : G), ObjectProperty.hom_ext _
    (Pseudofunctor.EquivariantObject.Hom.ext (funext fun x =>
      (Category.comp_id _).symm.trans ((congrFun (f.hom.comm (point (x : G)) (point 1) (point x)
        (point_smul_point (mul_one (x : G)))) PUnit.unit).trans
          (Category.id_comp (X := V) (Y := W) (f.hom.hom (x : G))))))⟩

/-- The equivariant sheaves on `G` are the modules. -/
instance : (constSheaf k G).IsEquivalence where

end ComplementaryLemmas.ModuleFamilies
