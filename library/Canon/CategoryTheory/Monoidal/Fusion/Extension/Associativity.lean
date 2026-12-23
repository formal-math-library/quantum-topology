import Canon.CategoryTheory.Monoidal.Fusion.Extension.Obstruction
import Canon.CategoryTheory.Monoidal.QuasiTensor

/-!
# The associativity constraint of a graded extension

* `CategoryTheory.SystemOfProducts.associativityObstruction`: the class in `H⁴(G, kˣ)` of the
  scalars by which the cubes of a system of products fail to commute.
* `CategoryTheory.twistAssociator`: an associativity constraint twisted by a cochain of degree 3.
* `CategoryTheory.AssociatorsEquivalent`: two constraints that differ by a coboundary.
-/

universe w v₁ v₂ u₁ u₂ u

namespace CategoryTheory

open groupCohomology MonoidalCategory

section Cube
variable {k : Type w} [Field k] {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {G : Type u} [Group G] {C : G → Type u₂} [∀ g, Category.{v₂} (C g)] [∀ g, Preadditive (C g)]
  [∀ g, Linear k (C g)] [∀ g, MonoidalLeftAction D (C g)] [∀ g, MonoidalRightAction D (C g)]
  (P : ∀ g h l : G, g * h = l → BalancedFunctor k D (C g) (C h) (C l))
  (A : ∀ (f g h u v w : G) (hu : f * g = u) (hv : g * h = v) (hw : u * h = w) (hw' : f * v = w),
    bifunctorComp₁₂ (P f g u hu).functor (P u h w hw).functor ≅
      bifunctorComp₂₃ (P f v w hw').functor (P g h v hv).functor)

/-- The composite (58) of the faces `α_{a,b,c}` of the cube (57) at `(x, y, z, w)`, for products
`P` (the `M_{g,h}`) and isomorphisms `A` (the `α` of (54)): an automorphism of
`((x ⊗ y) ⊗ z) ⊗ w`, read right to left in (58).
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, diagram (57), eq. (58).
Catalogue: rt-con-scalar-f-g-h-k-associativity-cube. -/
def associativityCube
    (f g h l : G) (x : C f) (y : C g) (z : C h) (w : C l) :
    ((P (f * g * h) l _ rfl).functor.obj (((P (f * g) h _ rfl).functor.obj
      (((P f g _ rfl).functor.obj x).obj y)).obj z)).obj w ⟶
    ((P (f * g * h) l _ rfl).functor.obj (((P (f * g) h _ rfl).functor.obj
      (((P f g _ rfl).functor.obj x).obj y)).obj z)).obj w :=
  ((P (f * g * h) l _ rfl).functor.map
      ((((A f g h _ _ _ rfl rfl rfl (mul_assoc f g h).symm).hom.app x).app y).app z)).app w ≫
    (((A f (g * h) l _ _ _ (mul_assoc f g h).symm rfl rfl
      (by simp only [mul_assoc])).hom.app x).app (((P g h _ rfl).functor.obj y).obj z)).app w ≫
    ((P f (g * h * l) (f * g * h * l) (by simp only [mul_assoc])).functor.obj x).map
      ((((A g h l _ _ _ rfl rfl rfl (mul_assoc g h l).symm).hom.app y).app z).app w) ≫
    (((A f g (h * l) (f * g) (g * h * l) (f * g * h * l) rfl (mul_assoc g h l).symm
      (mul_assoc (f * g) h l).symm (by simp only [mul_assoc])).inv.app x).app y).app
        (((P h l _ rfl).functor.obj z).obj w) ≫
    (((A (f * g) h l _ _ _ rfl rfl rfl (mul_assoc (f * g) h l).symm).inv.app
      (((P f g _ rfl).functor.obj x).obj y)).app z).app w

/-- `ν : G⁴ → k×` is the scalar of the cube: each composite (58) is `ν_{f,g,h,k} • 𝟙`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, diagram (57), eq. (58).
Catalogue: rt-con-scalar-f-g-h-k-associativity-cube. -/
def IsAssociativityCubeScalar (ν : (Fin 4 → G) → kˣ) : Prop :=
  ∀ (a : Fin 4 → G) (x : C (a 0)) (y : C (a 1)) (z : C (a 2)) (w : C (a 3)),
    associativityCube P A (a 0) (a 1) (a 2) (a 3) x y z w = (ν a : k) • 𝟙 _

/-- `O4(c, M) = [ν] ∈ H⁴(G, k×)` (trivial action), `ν` a scalar of the cube of `M`, a cocycle.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, Definition 8.7.
Catalogue: rt-def-associativity-constraint-obstruction-class. -/
def SystemOfProducts.associativityObstruction [∀ g, Limits.HasFiniteBiproducts (C g)]
    [∀ g, BimoduleAction D D (C g)] (S : SystemOfProducts k D G C) (ν : (Fin 4 → G) → kˣ)
    (_ : IsAssociativityCubeScalar S.product S.associator ν)
    (hν : mulAutCoboundary (1 : G →* MulAut kˣ) 4 ν = 1) :
    MulCohomology (1 : G →* MulAut kˣ) 4 :=
  QuotientGroup.mk ⟨ν, MonoidHom.mem_ker.mpr hν⟩

end Cube

section Twist
variable {k : Type w} [Field k] {G : Type u} [Group G] {C : Type u₁} [Category.{v₁} C]
  [Preadditive C] [Linear k C]

/-- An isomorphism rescaled by a unit `c ∈ k×`: `c • e`, with inverse `c⁻¹ • e⁻¹`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 48, prose.
Catalogue: rt-con-twisting-associativity-constraint-3-cocycle. -/
def Iso.unitsSMul (c : kˣ) {X Y : C} (e : X ≅ Y) : X ≅ Y where
  hom := (c : k) • e.hom
  inv := ((c⁻¹ : kˣ) : k) • e.inv
  hom_inv_id := by
    simp only [Linear.comp_smul, Linear.smul_comp, Iso.hom_inv_id, smul_smul,
      Units.val_inv_eq_inv_val, inv_mul_cancel₀ (Units.ne_zero c), one_smul]
  inv_hom_id := by
    simp only [Linear.comp_smul, Linear.smul_comp, Iso.inv_hom_id, smul_smul,
      Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero c), one_smul]

/-- `α^ω_{X,Y,Z} = ω(f, g, h) α_{X,Y,Z}` for `X ∈ C_f`, `Y ∈ C_g`, `Z ∈ C_h` (`C_g = grade g`).
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 48, prose.
Catalogue: rt-con-twisting-associativity-constraint-3-cocycle. -/
def twistAssociator (F : C ⥤ C ⥤ C) (grade : G → ObjectProperty C) (ω : (Fin 3 → G) → kˣ)
    (α : ∀ X Y Z : C, (F.obj ((F.obj X).obj Y)).obj Z ≅ (F.obj X).obj ((F.obj Y).obj Z))
    {f g h : G} {X Y Z : C} (_ : grade f X) (_ : grade g Y) (_ : grade h Z) :
    (F.obj ((F.obj X).obj Y)).obj Z ≅ (F.obj X).obj ((F.obj Y).obj Z) :=
  (α X Y Z).unitsSMul (ω ![f, g, h])

variable (k) in
/-- `α, α'` are equivalent: `α' = α^ω` on homogeneous objects for some `ω ∈ B³(G, k×)`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 48, prose.
Catalogue: rt-def-equivalent-associativity-constraints. -/
def AssociatorsEquivalent (F : C ⥤ C ⥤ C) (grade : G → ObjectProperty C)
    (α α' : ∀ X Y Z : C, (F.obj ((F.obj X).obj Y)).obj Z ≅ (F.obj X).obj ((F.obj Y).obj Z)) :
    Prop :=
  ∃ ω ∈ mulCoboundaries (1 : G →* MulAut kˣ) 3, ∀ {f g h : G} {X Y Z : C} (hX : grade f X)
    (hY : grade g Y) (hZ : grade h Z), α' X Y Z = twistAssociator F grade ω α hX hY hZ

end Twist

end CategoryTheory
