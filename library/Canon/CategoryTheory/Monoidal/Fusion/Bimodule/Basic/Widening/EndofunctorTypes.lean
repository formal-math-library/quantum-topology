import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic

universe u v w

namespace CategoryTheory.BimoduleBasicEndofunctorWidening

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction
  Functor.LaxLeftLinear

/-- The regular `(C, C)`-bimodule structure on a monoidal category `C`, acting on itself on both
sides by the tensor product, with the associator as middle associator.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21), pdf p. 22.

Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
@[instance_reducible]
def regularBimodule (C : Type u) [Category.{v} C] [MonoidalCategory C] : BimoduleAction C C C where
  middleAssoc c m d := α_ c m d
  middleAssoc_naturality_left f m d := by simp
  middleAssoc_naturality_mid c m m' g := by simp
  middleAssoc_naturality_right c m d d' h := by simp
  pentagon_left c c' m d := by simp
  pentagon_right c m d d' := by simp
  triangle_left m d := by simp
  triangle_right c m := by simp

/-- Right multiplication `- × X` as an object of `Fun_C(M, M)` for `C = D = M` the category of
types, the regular bimodule: the image of `X` under the module's `BimoduleAction.rightMul`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21), pdf p. 22.
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
def rightMulTypes (X : Type w) : LeftModuleEndofunctor (Type w) (Type w) :=
  letI := regularBimodule (Type w)
  (BimoduleAction.rightMul (Type w) (Type w) (Type w)).obj X

/-- The object `- × X` of `Fun_C(M, M)` sends `m` to `m × X`, and its module structure
`c × (m × X) ≅ (c × m) × X` is the inverse associator: `(x, (y, z)) ↦ ((x, y), z)`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21), pdf p. 22.
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
theorem rightMulTypes_obj_μₗ (X Y Z : Type w) (x : Z) (y : Y) (z : X) :
    (rightMulTypes X).toFunctor.obj Y = (Y × X) ∧
      μₗ (rightMulTypes X).toFunctor Z Y (x, (y, z)) = ((x, y), z) :=
  ⟨rfl, rfl⟩

/-- In the monoidal category `Fun_C(M, M)` over the category of types, the tensor product of the
objects `- × Fin 2` and `- × Fin 3` (composition, first the former) takes the five-element type to
a type with thirty elements.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21), pdf p. 22.
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
theorem rightMulTypes_tensor_card :
    Nat.card ((rightMulTypes (Fin 2) ⊗ rightMulTypes (Fin 3)).toFunctor.obj (Fin 5)) = 30 := by
  change Nat.card ((Fin 5 × Fin 2) × Fin 3) = 30
  simp

/-- The tensorator of the tensor functor `R : D ⥤ Fun_C(M, M)` (eq. (20)) over the category of
types, at `(Fin 2, Fin 3)` and the five-element type, is the associator `((y, a), b) ↦ (y, (a, b))`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21), pdf p. 22.
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
theorem rightMul_types_μ_app (y : Fin 5) (a : Fin 2) (b : Fin 3) :
    letI := regularBimodule Type
    (Functor.LaxMonoidal.μ (BimoduleAction.rightMul Type Type Type) (Fin 2) (Fin 3)).1.app
      (Fin 5) ((y, a), b) = (y, (a, b)) :=
  rfl

/-- The source's standing assumption fails: the category of types carries no abelian structure (a
zero morphism from a point to the empty type, applied to the point, would give an element of the
empty type), so it is not abelian and no fusion category (`IsFusionCategory` takes `[Abelian C]`).

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 22, unnumbered,
equations (20)-(21), pdf p. 22.
Catalogue: rt-con-module-endofunctor-categories-fun-c-fun-d-tensor-functors-r-. -/
theorem not_nonempty_abelian_types : ¬ Nonempty (Abelian (Type u)) := by
  rintro ⟨A⟩
  exact (@OfNat.ofNat ((PUnit.{u + 1} : Type u) ⟶ PEmpty.{u + 1}) 0
    (@Zero.toOfNat0 _ (A.homGroup _ _).toZero) PUnit.unit).elim

end CategoryTheory.BimoduleBasicEndofunctorWidening
