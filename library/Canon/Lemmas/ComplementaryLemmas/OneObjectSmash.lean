import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Smash products on a category with one object

In a category whose objects are all isomorphic to one object `S`, and where the endomorphisms of `S`
commute, `M ∧ N = S` is an associative, commutative and closed smash product.

## Main definitions

* `ComplementaryLemmas.OneObjectSmash.smash`: the smash product.
* `ComplementaryLemmas.OneObjectSmash.function`, `ComplementaryLemmas.OneObjectSmash.collapseAdj`: its function
  objects.
* `ComplementaryLemmas.OneObjectSmash.power`: its powers.
-/

universe v u

open CategoryTheory Opposite

noncomputable section

namespace ComplementaryLemmas.OneObjectSmash

variable {C : Type u} [Category.{v} C] {S : C} (i : ∀ M : C, M ≅ S)

/-- The endomorphism of `S` of a map. -/
def value {M N : C} (f : M ⟶ N) : S ⟶ S := (i M).inv ≫ f ≫ (i N).hom

theorem value_id (M : C) : value i (𝟙 M) = 𝟙 S := by simp [value]

theorem value_comp {M N P : C} (f : M ⟶ N) (g : N ⟶ P) :
    value i (f ≫ g) = value i f ≫ value i g := by simp [value]

theorem value_comp_inv {M N : C} (f : M ⟶ N) : value i f ≫ (i N).inv = (i M).inv ≫ f := by
  simp [value]

variable (h : ∀ f g : S ⟶ S, f ≫ g = g ≫ f)

include h in
theorem value_eq (f : S ⟶ S) : value i f = f := by
  rw [value, h f, Iso.inv_hom_id_assoc]

/-- The functor with the value `S`. -/
@[simps]
def collapse : C ⥤ C where
  obj _ := S
  map f := value i f
  map_id := value_id i
  map_comp := value_comp i

/-- An endomorphism of `S` as an endomorphism of the functor with the value `S`. -/
@[simps]
def scale (c : S ⟶ S) : collapse i ⟶ collapse i where
  app _ := c
  naturality _ _ _ := h _ _

/-- `M ∧ N = S`. -/
def smash : C ⥤ C ⥤ C where
  obj _ := collapse i
  map f := scale i h (value i f)
  map_id M := NatTrans.ext (funext fun _ => value_id i M)
  map_comp f g := NatTrans.ext (funext fun _ => value_comp i f g)

/-- Maps from `S` are maps to `S`. -/
def homEquiv (M P : C) : (S ⟶ P) ≃ (M ⟶ S) where
  toFun f := (i M).hom ≫ f ≫ (i P).hom
  invFun f := (i M).inv ≫ f ≫ (i P).inv
  left_inv f := by simp
  right_inv f := by simp

theorem homEquiv_symm_comp {M M' P : C} (f : M ⟶ M') (g : M' ⟶ S) :
    (homEquiv i M P).symm (f ≫ g) = value i f ≫ (homEquiv i M' P).symm g := by
  simp [homEquiv, value]

theorem homEquiv_comp {M P P' : C} (f : S ⟶ P) (g : P ⟶ P') :
    homEquiv i M P' (f ≫ g) = homEquiv i M P f ≫ value i g := by
  simp [homEquiv, value]

/-- The functor with the value `S` is adjoint to itself. -/
def collapseAdj : collapse i ⊣ collapse i :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv i
      homEquiv_naturality_left_symm := homEquiv_symm_comp i
      homEquiv_naturality_right := homEquiv_comp i }

/-- `F(N, P) = S`. -/
def function : Cᵒᵖ ⥤ C ⥤ C where
  obj _ := collapse i
  map f := conjugateEquiv (collapseAdj i) (collapseAdj i) (scale i h (value i f.unop))
  map_id M := (congrArg (conjugateEquiv _ _) (NatTrans.ext (funext fun _ =>
    value_id i M.unop))).trans (conjugateEquiv_id (collapseAdj i))
  map_comp f g := (congrArg (conjugateEquiv _ _) (NatTrans.ext (funext fun _ =>
    value_comp i g.unop f.unop))).trans (conjugateEquiv_comp (collapseAdj i) (collapseAdj i)
      (collapseAdj i) (scale i h (value i f.unop)) (scale i h (value i g.unop))).symm

/-- `M⁰ = S`, and `Mʲ = S` for `j > 0`. -/
def power : ℕ → C ⥤ C
  | 0 => (Functor.const C).obj S
  | _ + 1 => collapse i

/-- If the endomorphisms of `S` are idempotent, then `fʲ⁺² = fʲ⁺¹ ∧ f`. -/
theorem power_map_succ (hi : ∀ f : S ⟶ S, f ≫ f = f) (j : ℕ) {M N : C} (f : M ⟶ N) :
    (power i (j + 2)).map f = ((smash i h).map ((power i (j + 1)).map f)).app M ≫
      ((smash i h).obj ((power i (j + 1)).obj N)).map f :=
  (hi _).symm.trans (congrArg (· ≫ value i f) (value_eq i h _).symm)

/-- `M¹ = M`. -/
def powerOne : power i 1 ≅ 𝟭 C :=
  NatIso.ofComponents (fun M => (i M).symm) fun f => value_comp_inv i f

/-- A map `S ∧ M → M`. -/
def unitMap (c : S ⟶ S) : collapse i ⟶ 𝟭 C where
  app M := c ≫ (i M).inv
  naturality _ N f := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (i N).inv)
    (h (value i f) c)).trans ((Category.assoc _ _ _).trans ((congrArg (c ≫ ·)
      (value_comp_inv i f)).trans (Category.assoc _ _ _).symm)))

theorem unitMap_app (c : S ⟶ S) (M : C) :
    (unitMap i h c).app S = value i ((unitMap i h c).app M) := by
  change c ≫ (i S).inv = (i S).inv ≫ (c ≫ (i M).inv) ≫ (i M).hom
  rw [h c, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end ComplementaryLemmas.OneObjectSmash
