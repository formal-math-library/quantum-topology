import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic

universe u v w

namespace CategoryTheory.BimoduleBasicBimoduleWidening

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction

/-- The regular `(C, C)`-bimodule structure on a monoidal category `C`, acting on itself on both
sides by the tensor product, with the associator as middle associator.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §3.1, unnumbered
(prose), pdf p. 14.
Catalogue: rt-def-bimodule-category-pair-fusion-categories. -/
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

/-- In the regular bimodule of the category of types, the middle associator
`(c × m) × d ≅ c × (m × d)` moves the brackets: `((x, y), z) ↦ (x, (y, z))`.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §3.1, unnumbered
(prose), pdf p. 14.
Catalogue: rt-def-bimodule-category-pair-fusion-categories. -/
theorem regularBimodule_types_middleAssoc (X Y Z : Type w) (x : X) (y : Y) (z : Z) :
    letI := regularBimodule (Type w)
    (BimoduleAction.middleAssoc X Y Z).hom ((x, y), z) = (x, (y, z)) :=
  rfl

/-- At the finite types with two, three and five elements, the object `(2 ⊙ 3) ⊙ 5`, formed by the
left and right self-actions of types, has thirty elements. The statement uses no field of
`regularBimodule`; it holds for any middle associator.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §3.1, unnumbered
(prose), pdf p. 14.
Catalogue: rt-def-bimodule-category-pair-fusion-categories. -/
theorem regularBimodule_types_card :
    letI := regularBimodule (Type)
    Nat.card ((Fin 2 ⊙ₗ Fin 3) ⊙ᵣ Fin 5) = 30 := by
  change Nat.card ((Fin 2 × Fin 3) × Fin 5) = 30
  simp

/-- The source's standing assumption fails: the category of types admits no preadditive
structure (a zero morphism from a point to the empty type would be an element of the empty
type), so it is not abelian and no fusion category (`IsFusionCategory` takes `[Abelian C]`).

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §3.1, unnumbered
(prose), pdf p. 14.
Catalogue: rt-def-bimodule-category-pair-fusion-categories. -/
theorem not_nonempty_preadditive_types : ¬ Nonempty (Preadditive (Type u)) := by
  rintro ⟨P⟩
  exact (@OfNat.ofNat ((PUnit.{u + 1} : Type u) ⟶ PEmpty.{u + 1}) 0
    (@Zero.toOfNat0 _ (P.homGroup _ _).toZero) PUnit.unit).elim

/-- The category of types, over which the regular bimodule above is built, is not abelian.

See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §3.1, unnumbered
(prose), pdf p. 14.
Catalogue: rt-def-bimodule-category-pair-fusion-categories. -/
theorem not_nonempty_abelian_types : ¬ Nonempty (Abelian (Type u)) :=
  fun ⟨A⟩ => not_nonempty_preadditive_types ⟨A.toPreadditive⟩

end CategoryTheory.BimoduleBasicBimoduleWidening
