/-
The bordisms and classes of a bicategory of bordisms, read in the bordism bicategory.
-/
import Canon.Bordism.BordismBicatCells
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval
import Canon.Lemmas.Bordism.MonoidalCells

/-!
# Reading cells in the bordism bicategory

Let the cells of a symmetric monoidal bicategory `M` be bordisms (`BordismB.MonoidalCells`).  An
object whose manifold is `X` is read as the object `X` of `BordismB.BordismBicat m`, a 1-cell as
its bordism and a 2-cell as its class.  This respects identities and vertical composition, and
composites, identities and tensor products of 1-cells are compared with those of
`BordismB.BordismBicat m` by invertible 2-cells.

## Main definitions

* `BordismB.MonoidalCells.bord`, `BordismB.MonoidalCells.forget`: the bordism and the class.
* `BordismB.MonoidalCells.compIso`, `idIso`, `tensorIso`: the comparisons.

## Main results

* `BordismB.MonoidalCells.forget_hcomp`, `forget_tensor`: naturality of the comparisons.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory

noncomputable section

namespace BordismB

namespace MonoidalCells

open TwoBordism (Class)
open Oriented Oriented.CobBicat

variable {m : ℕ} {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold m}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (K : MonoidalCells m M obj hom hom₂) {a a' b b' c : M.carrier}
  {X X' Y Y' Z : (BordismBicat m).carrier}

/-- The bordism of a 1-cell between objects whose manifolds are `X` and `Y`. -/
def bord (_K : MonoidalCells m M obj hom hom₂) (hx : obj a = X) (hy : obj b = Y) (f : a ⟶ b) :
    X ⟶ Y :=
  cast (congrArg₂ BordismB hx hy) (hom f)

/-- The class of a 2-cell, between the bordisms of its source and target. -/
def forget (hx : obj a = X) (hy : obj b = Y) {f g : a ⟶ b} (η : f ⟶ g) :
    K.bord hx hy f ⟶ K.bord hx hy g := by
  subst hx hy
  exact hom₂ η

include K

/-- Identity 2-cells are read as identities. -/
theorem forget_id (hx : obj a = X) (hy : obj b = Y) (f : a ⟶ b) :
    K.forget hx hy (𝟙 f) = 𝟙 _ := by
  subst hx hy
  exact K.hom₂_id f

/-- Vertical composites are read as vertical composites. -/
@[reassoc]
theorem forget_comp (hx : obj a = X) (hy : obj b = Y) {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    K.forget hx hy (η ≫ θ) = K.forget hx hy η ≫ K.forget hx hy θ := by
  subst hx hy
  exact (K.isVComp η θ).eq_vcomp

/-- An invertible 2-cell is read as an invertible 2-cell. -/
@[simps]
def forgetIso (hx : obj a = X) (hy : obj b = Y) {f g : a ⟶ b} (e : f ≅ g) :
    K.bord hx hy f ≅ K.bord hx hy g where
  hom := K.forget hx hy e.hom
  inv := K.forget hx hy e.inv
  hom_inv_id := by rw [← forget_comp, e.hom_inv_id, forget_id]
  inv_hom_id := by rw [← forget_comp, e.inv_hom_id, forget_id]

/-- There is an isomorphism from the bordism of a composite onto the gluing of the bordisms which
respects the two pieces. -/
theorem exists_compDiffeo (f : a ⟶ b) (g : b ⟶ c) :
    ∃ p : CollarDiffeo (hom (f ≫ g)) (glue (hom f) (hom g)),
      (∀ w, p (K.inl f g w) = glueL (hom f) (hom g) w) ∧
        ∀ w, p (K.inr f g w) = glueR (hom f) (hom g) w :=
  (K.isGluing f g).exists_collarDiffeo (isGluing_glueL_glueR (hom f) (hom g))
    (CollarDiffeo.refl _) (CollarDiffeo.refl _)

/-- The isomorphism from the bordism of a composite onto the gluing of the bordisms. -/
def compDiffeo (f : a ⟶ b) (g : b ⟶ c) :
    CollarDiffeo (hom (f ≫ g)) (glue (hom f) (hom g)) :=
  (K.exists_compDiffeo f g).choose

/-- The comparison of a composite is the identity on the first piece. -/
theorem compDiffeo_inl (f : a ⟶ b) (g : b ⟶ c) (w : (hom f).carrier) :
    K.compDiffeo f g (K.inl f g w) = glueL (hom f) (hom g) w :=
  (K.exists_compDiffeo f g).choose_spec.1 w

/-- The comparison of a composite is the identity on the second piece. -/
theorem compDiffeo_inr (f : a ⟶ b) (g : b ⟶ c) (w : (hom g).carrier) :
    K.compDiffeo f g (K.inr f g w) = glueR (hom f) (hom g) w :=
  (K.exists_compDiffeo f g).choose_spec.2 w

/-- The bordism of a composite is the composite of the bordisms. -/
def compIso (hx : obj a = X) (hy : obj b = Y) (hz : obj c = Z) (f : a ⟶ b) (g : b ⟶ c) :
    K.bord hx hz (f ≫ g) ≅ K.bord hx hy f ≫ K.bord hy hz g := by
  subst hx hy hz
  exact mapCyl (X := CobBicat.of (obj a)) (Y := CobBicat.of (obj c)) (K.compDiffeo f g)

/-- Horizontal composites are read as horizontal composites. -/
theorem forget_hcomp (hx : obj a = X) (hy : obj b = Y) (hz : obj c = Z) {f f' : a ⟶ b}
    {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g') :
    K.forget hx hz ((η ▷ g) ≫ (f' ◁ θ)) ≫ (K.compIso hx hy hz f' g').hom =
      (K.compIso hx hy hz f g).hom ≫
        (K.forget hx hy η ▷ K.bord hy hz g) ≫ K.bord hx hy f' ◁ K.forget hy hz θ := by
  subst hx hy hz
  refine Eq.trans ?_ (congrArg (Class.vcomp (Class.ofDiffeo (K.compDiffeo f g)))
      (whiskerRight_comp_whiskerLeft_eq (X := CobBicat.of (obj a)) (Y := CobBicat.of (obj b))
        (Z := CobBicat.of (obj c)) (hom₂ η) (hom₂ θ)).symm)
  refine Eq.trans (congrArg (Class.vcomp · _) ((K.isHComp η θ).eq_hcomp (K.isGluing f g)
    (K.isGluing f' g'))) ?_
  exact Class.hcomp_comm_ofDiffeo _ _ _ _ (K.compDiffeo f g) (K.compDiffeo_inl f g)
    (K.compDiffeo_inr f g) (K.compDiffeo f' g') (K.compDiffeo_inl f' g') (K.compDiffeo_inr f' g')
    _ _

/-- There is an isomorphism from the bordism of an identity onto the cylinder which is the
identity in the coordinates of the products. -/
theorem exists_idDiffeo (a : M.carrier) :
    ∃ p : CollarDiffeo (hom (𝟙 a)) (cylinder (obj a)),
      (∀ q, p ((hom (𝟙 a)).inCollar q) = (cylinder (obj a)).inCollar q) ∧
        ∀ q, p ((hom (𝟙 a)).outCollar q) = (cylinder (obj a)).outCollar q := by
  obtain ⟨k, hk⟩ := K.hom_id a
  have h := isProduct_cylinderChart (obj a)
  have hi : ∀ q, (k.symm.trans (cylinderDiffeomorph (obj a)).symm) ((hom (𝟙 a)).inCollar q) =
      (cylinder (obj a)).inCollar q := fun q => by
    rw [hk.collars_eq.1, h.collars_eq.1]
    exact congrArg (cylinderDiffeomorph (obj a)).symm (k.symm_apply_apply _)
  have ho : ∀ q, (k.symm.trans (cylinderDiffeomorph (obj a)).symm) ((hom (𝟙 a)).outCollar q) =
      (cylinder (obj a)).outCollar q := by
    rintro ⟨t, x⟩
    refine (congrArg _ (hk.collars_eq.2 t x)).trans (Eq.trans ?_ (h.collars_eq.2 t x).symm)
    exact congrArg (cylinderDiffeomorph (obj a)).symm (k.symm_apply_apply _)
  exact ⟨⟨k.symm.trans (cylinderDiffeomorph (obj a)).symm,
    hk.1.diffeomorph_symm.diffeomorph_trans h.1, ⟨1, one_pos, fun q _ => hi q⟩,
    ⟨1, one_pos, fun q _ => ho q⟩⟩, hi, ho⟩

/-- The isomorphism from the bordism of an identity onto the cylinder. -/
def idDiffeo (a : M.carrier) : CollarDiffeo (hom (𝟙 a)) (cylinder (obj a)) :=
  (K.exists_idDiffeo a).choose

/-- The bordism of an identity is the identity. -/
def idIso (hx : obj a = X) : K.bord hx hx (𝟙 a) ≅ 𝟙 X := by
  subst hx
  exact mapCyl (X := CobBicat.of (obj a)) (Y := CobBicat.of (obj a)) (K.idDiffeo a)

/-- The manifold of a tensor product is the tensor product of the manifolds. -/
theorem obj_tensor_eq (hx : obj a = X) (hy : obj b = Y) :
    obj (M.monoidal.tensorObj a b) = (BordismBicat m).monoidal.tensorObj X Y := by
  subst hx hy
  exact K.obj_tensor a b

/-- The bordism of a tensor product is the tensor product of the bordisms. -/
theorem bord_tensor (hx : obj a = X) (hx' : obj a' = X') (hy : obj b = Y) (hy' : obj b' = Y')
    (f : a ⟶ b) (g : a' ⟶ b') :
    K.bord (K.obj_tensor_eq hx hx') (K.obj_tensor_eq hy hy') (M.monoidal.tensorHom f g) =
      (BordismBicat m).monoidal.tensorHom (K.bord hx hy f) (K.bord hx' hy' g) := by
  subst hx hx' hy hy'
  exact (K.hom_monoidal f g).1

/-- The bordism of a tensor product, compared with the tensor product of the bordisms. -/
def tensorIso (hx : obj a = X) (hx' : obj a' = X') (hy : obj b = Y) (hy' : obj b' = Y')
    (f : a ⟶ b) (g : a' ⟶ b') :
    K.bord (K.obj_tensor_eq hx hx') (K.obj_tensor_eq hy hy') (M.monoidal.tensorHom f g) ≅
      (BordismBicat m).monoidal.tensorHom (K.bord hx hy f) (K.bord hx' hy' g) :=
  eqToIso (K.bord_tensor hx hx' hy hy' f g)

omit K in
/-- A class read between equal bordisms with equal ends is the given class. -/
private theorem eqToHom_of_heq {U V : (BordismBicat m).carrier}
    {M₀ N₀ : (BordismBicat m).carrier} (hM : M₀ = U) (hN : N₀ = V) {S T : U ⟶ V}
    {S₀ T₀ : BordismB M₀ N₀} (hS : HEq S₀ S) (hT : HEq T₀ T) {u : Class S₀ T₀} {w : S ⟶ T}
    (h : HEq u w) {F G : U ⟶ V} (hF : F = S) (hG : G = T) {u' : F ⟶ G} (hu : HEq u' u) :
    u' ≫ (eqToIso hG).hom = (eqToIso hF).hom ≫ w := by
  subst hF hG hM hN
  obtain rfl := eq_of_heq hS
  obtain rfl := eq_of_heq hT
  obtain rfl := eq_of_heq (hu.trans h)
  exact (Category.comp_id _).trans (Category.id_comp _).symm

omit K in
/-- A class read between equal manifolds is the class. -/
private theorem forget_heq (K : MonoidalCells m M obj hom hom₂) (hx : obj a = X) (hy : obj b = Y)
    {f g : a ⟶ b} (η : f ⟶ g) :
    HEq (K.forget hx hy η) (hom₂ η) ∧ HEq (hom f) (K.bord hx hy f) := by
  subst hx hy
  exact ⟨HEq.rfl, HEq.rfl⟩

/-- Tensor products of 2-cells are read as tensor products. -/
theorem forget_tensor (hx : obj a = X) (hx' : obj a' = X') (hy : obj b = Y) (hy' : obj b' = Y')
    {f f₁ : a ⟶ b} {g g₁ : a' ⟶ b'} (η : f ⟶ f₁) (θ : g ⟶ g₁) :
    K.forget (K.obj_tensor_eq hx hx') (K.obj_tensor_eq hy hy')
        (tensorMap₂ M.monoidal.tensor η θ) ≫ (K.tensorIso hx hx' hy hy' f₁ g₁).hom =
      (K.tensorIso hx hx' hy hy' f g).hom ≫
        tensorMap₂ (BordismBicat m).monoidal.tensor (K.forget hx hy η) (K.forget hx' hy' θ) := by
  subst hx hx' hy hy'
  obtain ⟨W, hW⟩ := Quot.exists_rep (hom₂ η)
  obtain ⟨W', hW'⟩ := Quot.exists_rep (hom₂ θ)
  refine eqToHom_of_heq (K.obj_tensor a a') (K.obj_tensor b b') (K.hom_tensor f g).1
    (K.hom_tensor f₁ g₁).1 ?_ _ _ (forget_heq K _ _ _).1
  refine (K.hom₂_tensor η θ W W' hW.symm hW'.symm).trans (heq_of_eq ?_)
  exact (Class.sum_mk W W').symm.trans (congrArg₂ Class.sum hW hW')

end MonoidalCells

end BordismB
