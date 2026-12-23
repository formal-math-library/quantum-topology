import Canon.CategoryTheory.Sites.Descent.Equivariant
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

noncomputable section

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe v' u' v u

namespace DescentEquivariantSanity

open Pseudofunctor

section General

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}} {K : C} [GrpObj K] {X : C} [ModObj K X]

/-- The lifting of `g` followed by the lifting of `g⁻¹` is the identity (characterisation item 1).
Catches a definition without the unit law, whose liftings need not be invertible (idempotent
liftings satisfy the cocycle and the pullback law).
Catalogue: rt-def-group-action-complex. -/
theorem lift_comp_lift_inv (D : F.EquivariantObject K X) {Y : C} (g : Y ⟶ K)
    (x₁ x₂ : Y ⟶ X) (h : g • x₁ = x₂) :
    D.hom g x₁ x₂ h ≫
      D.hom g⁻¹ x₂ x₁ (by rw [← h, smul_smul]; simp only [inv_mul_cancel, one_smul]) = 𝟙 _ := by
  have key : ∀ (k : Y ⟶ K) (_ : k = 1) (h' : k • x₁ = x₁), D.hom k x₁ x₁ h' = 𝟙 _ := by
    rintro k rfl h'
    exact D.hom_one x₁ h'
  rw [D.hom_comp _ _ _ _ _ h _ (by simp only [inv_mul_cancel, one_smul])]
  exact key _ (by simp only [inv_mul_cancel]) _

/-- The lifting of `g⁻¹` followed by the lifting of `g` is the identity (characterisation item 1).
Catches a definition without the unit law (see `lift_comp_lift_inv`).
Catalogue: rt-def-group-action-complex. -/
theorem lift_inv_comp_lift (D : F.EquivariantObject K X) {Y : C} (g : Y ⟶ K)
    (x₁ x₂ : Y ⟶ X) (h : g • x₁ = x₂) :
    D.hom g⁻¹ x₂ x₁ (by rw [← h, smul_smul]; simp only [inv_mul_cancel, one_smul]) ≫
      D.hom g x₁ x₂ h = 𝟙 _ := by
  have key : ∀ (k : Y ⟶ K) (_ : k = 1) (h' : k • x₂ = x₂), D.hom k x₂ x₂ h' = 𝟙 _ := by
    rintro k rfl h'
    exact D.hom_one x₂ h'
  rw [D.hom_comp _ _ _ _ _ _ h (by simp only [mul_inv_cancel, ← h, smul_smul, one_mul])]
  exact key _ (by simp only [mul_inv_cancel]) _

end General

/-- Families of types: `Y ↦ (Y → Type)`, pullback by precomposition. -/
def familiesFunctor : Typeᵒᵖ ⥤ Cat.{0, 1} where
  obj Y := Cat.of (Y.unop → Type)
  map f := (Pi.comap (fun _ => Type) (fun y => f.unop y)).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The prestack of families of types on `Type`. -/
def families : Pseudofunctor (LocallyDiscrete Typeᵒᵖ) Cat.{0, 1} :=
  familiesFunctor.toPseudofunctor'

/-- The symmetric group `S₃` as a group object of `Type`. -/
abbrev S3 : Grp Type := GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of (Equiv.Perm (Fin 3)))

/-- `S₃` acts (necessarily trivially) on the point. -/
local instance : ModObj S3.X PUnit.{1} := ModObj.trivialAction _ _

/-- Over the point, every point of `S₃` carries every point of the point to every other. -/
theorem smul_point {Y : Type} (g : Y ⟶ S3.X) (x x' : Y ⟶ PUnit.{1}) : g • x = x' :=
  toUnit_unique _ _

/-- The standard action of `S₃` on `Fin 3`, as an `S₃`-equivariant family over the point.
Witness: uncited. -/
def permRep : families.EquivariantObject S3.X PUnit.{1} where
  obj := fun _ => Fin 3
  hom _ g _ _ _ := fun y => ↾(fun v : Fin 3 => (show Equiv.Perm (Fin 3) from g y) v)
  pullHom_hom _ _ _ _ _ _ _ _ _ _ _ _ _ _ := by
    subst_vars
    rfl
  hom_one _ _ _ := rfl
  hom_comp _ _ _ _ _ _ _ _ _ := rfl

/-- The diagonal action of `S₃` on `Fin 3 × Fin 3`. -/
def pairRep : families.EquivariantObject S3.X PUnit.{1} where
  obj := fun _ => Fin 3 × Fin 3
  hom _ g _ _ _ := fun y => ↾(fun v : Fin 3 × Fin 3 =>
    ((show Equiv.Perm (Fin 3) from g y) v.1, (show Equiv.Perm (Fin 3) from g y) v.2))
  pullHom_hom _ _ _ _ _ _ _ _ _ _ _ _ _ _ := by
    subst_vars
    rfl
  hom_one _ _ _ := rfl
  hom_comp _ _ _ _ _ _ _ _ _ := rfl

/-- The trivial action of `S₃` on a type `S`. -/
def trivRep (S : Type) : families.EquivariantObject S3.X PUnit.{1} where
  obj := fun _ => S
  hom _ _ _ _ _ := fun _ => 𝟙 S
  pullHom_hom _ _ _ _ _ _ _ _ _ _ _ _ _ _ := by
    subst_vars
    rfl
  hom_one _ _ _ := rfl
  hom_comp _ _ _ _ _ _ _ _ _ := rfl

/-- The diagonal `Fin 3 → Fin 3 × Fin 3`, an `S₃`-equivariant map.
Witness: uncited. -/
def diagHom : EquivariantObject.Hom permRep pairRep where
  hom := fun _ => ↾(fun v : Fin 3 => (v, v))
  comm _ _ _ _ _ := rfl

/-- The standard LEFT action of `S₃` on `Fin 3` (the lifting of `σ` is `σ`) is an equivariant
object. Catches a cocycle with the product in the wrong order (`hom g ≫ hom g' = hom (g * g')`),
which admits only right actions and so fails here because `S₃` is not abelian.
Catalogue: rt-def-group-action-complex. -/
theorem exists_equivariantObject_perm :
    ∃ D : families.EquivariantObject S3.X PUnit.{1}, D.obj = (fun _ => Fin 3) ∧
      ∀ σ : Equiv.Perm (Fin 3), HEq (D.hom (Y := PUnit.{1}) (↾fun _ => (show S3.X from σ))
        (𝟙 _) (𝟙 _) (smul_point _ _ _)) (fun _ : PUnit.{1} => (↾σ : Fin 3 ⟶ Fin 3)) :=
  ⟨{ obj := fun _ => Fin 3
     hom := fun _ g _ _ _ y => ↾(fun v : Fin 3 => (show Equiv.Perm (Fin 3) from g y) v)
     pullHom_hom := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
       subst_vars
       rfl
     hom_one := fun _ _ _ => rfl
     hom_comp := fun _ _ _ _ _ _ _ _ _ => rfl }, rfl, fun _ => HEq.rfl⟩

/-- In the families model, the lifting over a test object `Y` is, at each `y : Y`, the lifting over
the point of the value `g y` (the action is pointwise). Catches a definition without the
compatibility with pullback, whose liftings over different test objects are unrelated.
Catalogue: rt-def-group-action-complex. -/
theorem hom_apply_eq_point (D : families.EquivariantObject S3.X PUnit.{1}) {Y : Type}
    (g : Y ⟶ S3.X) (x₁ x₂ : Y ⟶ PUnit.{1}) (h : g • x₁ = x₂) (y : Y) :
    D.hom g x₁ x₂ h y = D.hom (Y := PUnit.{1}) (↾fun _ => g y) (↾fun _ => x₁ y)
      (↾fun _ => x₂ y) (smul_point _ _ _) PUnit.unit := by
  have := D.pullHom_hom (↾fun _ : PUnit.{1} => y) g x₁ x₂ h (↾fun _ => g y) (↾fun _ => x₁ y)
    (↾fun _ => x₂ y) rfl rfl rfl (smul_point _ _ _)
  refine Eq.trans ?_ (congr_fun this PUnit.unit)
  rfl

/-- Non-instance: the identity of `Fin 3` is not a morphism from the standard `S₃`-set to the
trivial one. Catches a morphism notion that forgets the commutation with the liftings.
Catalogue: rt-def-group-action-complex. -/
theorem not_hom_permRep_trivRep_id :
    ¬ ∃ φ : EquivariantObject.Hom permRep (trivRep (Fin 3)), φ.hom = 𝟙 _ := by
  rintro ⟨φ, hφ⟩
  have h := φ.comm (Y := PUnit.{1}) (↾fun _ => Equiv.swap 0 1) (𝟙 _) (𝟙 _) (smul_point _ _ _)
  rw [hφ] at h
  have h1 := ConcreteCategory.congr_hom (congr_fun h PUnit.unit) (0 : Fin 3)
  change (0 : Fin 3) = Equiv.swap (0 : Fin 3) 1 0 at h1
  simp only [Fin.isValue, Equiv.swap_apply_left, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one] at h1

/-- There is no morphism from the standard `S₃`-set `Fin 3` to the empty one in the category
`C(K\X, Ω)` (there is one the other way). Catches a category structure with the arrows reversed.
Catalogue: rt-def-group-action-complex. -/
theorem isEmpty_hom_permRep_trivRep_empty : IsEmpty (permRep ⟶ trivRep Empty) :=
  ⟨fun φ => ((show ∀ _ : PUnit.{1}, Fin 3 ⟶ Empty from EquivariantObject.Hom.hom φ)
    PUnit.unit 0).elim⟩

end DescentEquivariantSanity

namespace DescEquivFin3

open Pseudofunctor DescentEquivariantSanity

/-- `S₃` acts on `Fin 3` by evaluation, `(σ, i) ↦ σ i`. -/
local instance : ModObj S3.X (Fin 3) where
  smul := ↾fun p => (show Equiv.Perm (Fin 3) from p.1) p.2
  one_smul := rfl
  mul_smul := rfl

/-- The action of a family of permutations on a family of points is pointwise evaluation. -/
theorem smul_apply {Y : Type} (g : Y ⟶ S3.X) (x : Y ⟶ Fin 3) (y : Y) :
    (g • x) y = (show Equiv.Perm (Fin 3) from g y) (x y) :=
  rfl

/-- `S₃` acting on the family `x ↦ {s : S₃ // s 0 = x}` over `Fin 3`: the lifting of `g` at `y`
is `s ↦ g y * s`, which carries the fibre over `x₁ y` to the fibre over `g y • x₁ y = x₂ y`.
Witness: uncited. -/
def fibres : families.EquivariantObject S3.X (Fin 3) where
  obj := fun x => {s : Equiv.Perm (Fin 3) // s 0 = x}
  hom _ g x₁ x₂ h := fun y => ↾(fun s : {s : Equiv.Perm (Fin 3) // s 0 = x₁ y} =>
    (⟨(show Equiv.Perm (Fin 3) from g y) * s.1, by
      rw [Equiv.Perm.mul_apply, s.2, ← smul_apply, h]⟩ :
      {s : Equiv.Perm (Fin 3) // s 0 = x₂ y}))
  pullHom_hom _ _ _ _ _ _ _ _ _ _ _ _ _ _ := by
    subst_vars
    rfl
  hom_one _ _ _ := rfl
  hom_comp _ _ _ _ _ _ _ _ _ := rfl

/-- The constant family `S₃` over `Fin 3`, with `S₃` acting by left multiplication. -/
def constPerm : families.EquivariantObject S3.X (Fin 3) where
  obj := fun _ => Equiv.Perm (Fin 3)
  hom _ g _ _ _ := fun y => ↾(fun s : Equiv.Perm (Fin 3) =>
    (show Equiv.Perm (Fin 3) from g y) * s)
  pullHom_hom _ _ _ _ _ _ _ _ _ _ _ _ _ _ := by
    subst_vars
    rfl
  hom_one _ _ _ := rfl
  hom_comp _ _ _ _ _ _ _ _ _ := rfl

/-- The inclusion of the fibres `{s // s 0 = x}` into the constant family `S₃`, an
`S₃`-equivariant map over `Fin 3`.
Witness: uncited. -/
def incl : EquivariantObject.Hom fibres constPerm where
  hom := fun _ => ↾(fun s : {s : Equiv.Perm (Fin 3) // s 0 = _} => s.1)
  comm _ _ _ _ _ := rfl

/-- The transposition `(0 1)` carries the point `0` of `Fin 3` to the point `1`. -/
theorem swap_smul_zero :
    (↾fun _ => (show S3.X from Equiv.swap 0 1) : PUnit.{1} ⟶ S3.X) • (↾fun _ => 0) =
      (↾fun _ => 1 : PUnit.{1} ⟶ Fin 3) := by
  ext
  rfl

/-- Over `Fin 3` with `S₃` acting by evaluation, the lifting of the transposition `(0 1)` from the
point `0` to the point `1` sends the identity (in the fibre over `0`) to `(0 1)` (in the fibre over
`1`). Catches a definition that ignores the action on `X` (a lifting only over one point, or no
hypothesis `g • x₁ = x₂`): the lifting between the distinct points `0` and `1` is then not the
one that lands over `g • 0`.
Catalogue: rt-def-group-action-complex. -/
theorem fibres_hom_swap_one :
    (fibres.hom (Y := PUnit.{1}) (↾fun _ => (show S3.X from Equiv.swap 0 1)) (↾fun _ => 0)
      (↾fun _ => 1) swap_smul_zero PUnit.unit ⟨1, rfl⟩).1 = Equiv.swap 0 1 :=
  rfl

end DescEquivFin3
