import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic

universe u v w

namespace CategoryTheory.BimoduleBasicDualWidening

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction
  Functor.LaxRightLinear

/-- The regular `(C, C)`-bimodule structure on a monoidal category `C`, acting on itself on both
sides by the tensor product, with the associator as middle associator.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §5.1, unnumbered,
pdf p. 27.

Catalogue: rt-def-dual-fusion-category-respect-module-category. -/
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

/-- Left multiplication `X × -` as an object of `Fun(M, M)_C` for `C = M` the category of types
acting on itself on the right: the image of `X` under the module's `BimoduleAction.leftMul` for
the regular bimodule.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §5.1, unnumbered,
pdf p. 27.
Catalogue: rt-def-dual-fusion-category-respect-module-category. -/
def leftMulTypes (X : Type w) : RightModuleEndofunctor (Type w) (Type w) :=
  letI := regularBimodule (Type w)
  (BimoduleAction.leftMul (Type w) (Type w) (Type w)).obj X

/-- The object `X × -` of `Fun(M, M)_C` sends `m` to `X × m`, and its module structure
`(X × m) × c ≅ X × (m × c)` is the associator: `((x, y), z) ↦ (x, (y, z))`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §5.1, unnumbered,
pdf p. 27.
Catalogue: rt-def-dual-fusion-category-respect-module-category. -/
theorem leftMulTypes_obj_μᵣ (X Y Z : Type w) (x : X) (y : Y) (z : Z) :
    (leftMulTypes X).toFunctor.obj Y = (X × Y) ∧
      μᵣ (leftMulTypes X).toFunctor Y Z ((x, y), z) = (x, (y, z)) :=
  ⟨rfl, rfl⟩

/-- In the monoidal category `Fun(M, M)_C` over the category of types, the tensor product of the
objects `Fin 2 × -` and `Fin 3 × -` (composition, first the former) takes the five-element type to
a type with thirty elements.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §5.1, unnumbered,
pdf p. 27.
Catalogue: rt-def-dual-fusion-category-respect-module-category. -/
theorem leftMulTypes_tensor_card :
    Nat.card ((leftMulTypes (Fin 2) ⊗ leftMulTypes (Fin 3)).toFunctor.obj (Fin 5)) = 30 := by
  change Nat.card (Fin 3 × (Fin 2 × Fin 5)) = 30
  simp

/-- A morphism `Fin 2 × - ⟶ Fin 3 × -` of `Fun(M, M)_C` over the category of types, the image
under `BimoduleAction.leftMul` of the map `Fin 2 → Fin 3` that sends `i` to `i + 1`; at
`(0, y)` it gives `(1, y)`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §5.1, unnumbered,
pdf p. 27.
Catalogue: rt-def-dual-fusion-category-respect-module-category. -/
theorem leftMulTypes_map_app (Y : Type) (y : Y) :
    letI := regularBimodule Type
    ((BimoduleAction.leftMul Type Type Type).map
      (TypeCat.ofHom (fun i : Fin 2 => (Fin.succ i : Fin 3)))).1.app Y (0, y) = (1, y) :=
  rfl

/-- The source's standing assumption fails: the category of types admits no abelian
structure (a zero morphism from a point to the empty type would be an element of the empty
type), so it is no fusion category (`IsFusionCategory` takes `[Abelian C]`).

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §5.1, unnumbered,
pdf p. 27.
Catalogue: rt-def-dual-fusion-category-respect-module-category. -/
theorem not_nonempty_abelian_types : ¬ Nonempty (Abelian (Type u)) := by
  rintro ⟨A⟩
  exact (@OfNat.ofNat ((PUnit.{u + 1} : Type u) ⟶ PEmpty.{u + 1}) 0
    (@Zero.toOfNat0 _ (A.homGroup _ _).toZero) PUnit.unit).elim

end CategoryTheory.BimoduleBasicDualWidening
