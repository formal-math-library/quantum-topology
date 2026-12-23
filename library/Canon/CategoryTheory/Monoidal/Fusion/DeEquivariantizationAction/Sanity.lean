import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationAction
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Int.Order.Units
import Mathlib.Algebra.GroupWithZero.Units.Fintype

noncomputable section

universe v₁ u₁ u

namespace CategoryTheory.DeEquivariantizationActionSanity

open MonoidalCategory MonoidalLeftAction _root_.CategoryTheory.MonObj

/-- DGNO's canonical central functor `T₀ : Rep(G) ⥤ Z(Rep(G))`, `X ↦ (X, c_{-,X})`
(`Center.ofBraided` for the reverse braiding), making `Rep(G)` a tensor category over itself.

See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, §4.2.4, pdf p. 40.
Catalogue: qt-def-de-equivariantization-fiber-category-of-a-tensor-category-ov. -/
def repOnItself (k : Type) [Field k] (G : Type) [Group G] [Finite G] :
    CentralFunctor (Rep.FinDim k G) (Rep.FinDim k G) :=
  let _inst : BraidedCategory (Center (Rep.FinDim k G)) := reverseBraiding (Center _)
  have hβ : ∀ A B : Center (Rep.FinDim k G), (β_ A B).hom.f = (B.2.β A.1).inv := fun A B => by
    show inv (B.2.β A.1).hom = _
    simp
  ⟨@Center.ofBraided (Rep.FinDim k G) _ _ (reverseBraiding (Rep.FinDim k G)),
    { toMonoidal := inferInstance
      braided := fun X Y => by
        apply Center.ext
        simp only [Center.comp_f, Center.ofBraided_μ_f, Center.ofBraided_map_f, hβ]
        exact (Category.id_comp _).trans (Category.comp_id _).symm }⟩

/-- The right translation `r_{-1}` of `Fun(ℤˣ)` is not the identity: it moves `δ_1`.

See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, §4.2.4, pdf p. 40.
Catalogue: qt-def-de-equivariantization-fiber-category-of-a-tensor-category-ov. -/
theorem rightTranslation_neg_one_ne_id :
    Rep.FinDim.rightTranslation ℚ ℤˣ (-1) ≠ 𝟙 (Rep.FinDim.funAlgebra ℚ ℤˣ) := by
  intro h
  have h1 := congrArg (fun f : Rep.FinDim.funAlgebra ℚ ℤˣ ⟶ Rep.FinDim.funAlgebra ℚ ℤˣ =>
    (f.hom.hom : (ℤˣ → ℚ) → (ℤˣ → ℚ)) (Pi.single (1 : ℤˣ) (1 : ℚ)) 1) h
  change (Pi.single (1 : ℤˣ) (1 : ℚ) : ℤˣ → ℚ) (1 * -1) =
    (Pi.single (1 : ℤˣ) (1 : ℚ) : ℤˣ → ℚ) 1 at h1
  have hne : (1 : ℤˣ) * -1 ≠ 1 := by decide
  rw [Pi.single_apply, if_neg hne, Pi.single_eq_same] at h1
  exact zero_ne_one h1

/-- For `T₀` over `ℚ`, `G = ℤˣ`, the translation `T(r_{-1})` of `A = T₀(Fun(G))` is not the
identity. Catches an `algebraTranslation` that ignores `g` or forgets the image under `T`.
See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, §4.2.4, pdf p. 40.
Catalogue: qt-def-de-equivariantization-fiber-category-of-a-tensor-category-ov. -/
theorem algebraTranslation_neg_one_ne_id :
    (repOnItself ℚ ℤˣ).algebraTranslation (-1) ≠ 𝟙 _ :=
  rightTranslation_neg_one_ne_id

/-- For every central functor, if `T(r_{g⁻¹}) ≠ 𝟙` then `T_g` changes the action of `A` on the
regular module `A` (whose action is the product `μ`): its new action is `T(r_{g⁻¹}) ▷ A ≫ μ`.
Catches a translation that is the identity functor, or that does not act through `r_{g⁻¹}`.
See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, §4.2.4, pdf p. 40.
Catalogue: qt-def-de-equivariantization-fiber-category-of-a-tensor-category-ov. -/
theorem deEquivTranslate_regular_smul_ne {k : Type u} [Field k] {G : Type u} [Group G]
    [Finite G] {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
    (T : CentralFunctor (Rep.FinDim k G) D) (g : G) (hg : T.algebraTranslation g⁻¹ ≠ 𝟙 _) :
    ModObj.smul (M := T.algebra) (X := ((T.deEquivTranslate g).obj (Mod.regular T.algebra)).X) ≠
      ModObj.smul (M := T.algebra) (X := (Mod.regular T.algebra).X) := by
  intro h
  change T.algebraTranslation g⁻¹ ▷ T.algebra ≫ μ[T.algebra] = μ[T.algebra] at h
  apply hg
  have h2 : (ρ_ T.algebra).inv ≫ T.algebra ◁ η[T.algebra] ≫
      T.algebraTranslation g⁻¹ ▷ T.algebra ≫ μ[T.algebra] =
      (ρ_ T.algebra).inv ≫ T.algebra ◁ η[T.algebra] ≫ μ[T.algebra] := by
    rw [h]
  rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, MonObj.mul_one,
    Iso.inv_hom_id, Category.comp_id] at h2
  exact h2

/-- `G` acts non-trivially on `D_G`: for `T₀` over `ℚ`, `G = ℤˣ`, the translation by `-1` changes
the `A`-action of the regular module. Catches a trivial action (every `T_g` the identity).
See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, §4.2.4, pdf p. 40.
Catalogue: qt-def-de-equivariantization-fiber-category-of-a-tensor-category-ov. -/
theorem deEquivTranslate_neg_one_regular_ne :
    ModObj.smul (M := (repOnItself ℚ ℤˣ).algebra)
        (X := (((repOnItself ℚ ℤˣ).deEquivTranslate (-1)).obj
          (Mod.regular (repOnItself ℚ ℤˣ).algebra)).X) ≠
      ModObj.smul (M := (repOnItself ℚ ℤˣ).algebra)
        (X := (Mod.regular (repOnItself ℚ ℤˣ).algebra).X) := by
  refine deEquivTranslate_regular_smul_ne _ (-1) ?_
  have h : ((-1 : ℤˣ))⁻¹ = -1 := by decide
  rw [h]
  exact algebraTranslation_neg_one_ne_id

/-- The translations compose as a group action on the `A`-actions: `T_g ∘ T_h` acts on a module
through `T(r_{(gh)⁻¹})`. For every central functor and module. Catches a composition in the wrong
order or by left translations (`r_g ∘ r_h = r_{gh}` would give `T(r_{(hg)⁻¹})`, which differs for
non-commutative `G`).
See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, §4.2.4, pdf p. 40.
Catalogue: qt-def-de-equivariantization-fiber-category-of-a-tensor-category-ov. -/
theorem deEquivTranslate_comp_smul {k : Type u} [Field k] {G : Type u} [Group G]
    [Finite G] {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
    (T : CentralFunctor (Rep.FinDim k G) D) (g h : G) (M : T.DeEquivariantization) :
    ModObj.smul (M := T.algebra) (X := ((T.deEquivTranslate h ⋙ T.deEquivTranslate g).obj M).X) =
      T.algebraTranslation (g * h)⁻¹ ▷ M.X ≫ ModObj.smul (M := T.algebra) (X := M.X) := by
  change T.algebraTranslation g⁻¹ ▷ M.X ≫ T.algebraTranslation h⁻¹ ▷ M.X ≫
    ModObj.smul (M := T.algebra) (X := M.X) = _
  rw [← comp_whiskerRight_assoc, CentralFunctor.algebraTranslation_comp, mul_inv_rev]

/-- For `T₀` over `ℚ`, `G = ℤˣ`: `T_{-1} ∘ T_{-1}` gives back the regular action `μ` although
`T_{-1}` alone changes it (`deEquivTranslate_neg_one_regular_ne`). Catches a translation that is
not an involution for an element of order two.
See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, §4.2.4, pdf p. 40.
Catalogue: qt-def-de-equivariantization-fiber-category-of-a-tensor-category-ov. -/
theorem deEquivTranslate_neg_one_twice_regular :
    ModObj.smul (M := (repOnItself ℚ ℤˣ).algebra)
        (X := (((repOnItself ℚ ℤˣ).deEquivTranslate (-1) ⋙
          (repOnItself ℚ ℤˣ).deEquivTranslate (-1)).obj
            (Mod.regular (repOnItself ℚ ℤˣ).algebra)).X) =
      ModObj.smul (M := (repOnItself ℚ ℤˣ).algebra)
        (X := (Mod.regular (repOnItself ℚ ℤˣ).algebra).X) := by
  rw [deEquivTranslate_comp_smul]
  have h : ((-1 : ℤˣ) * -1)⁻¹ = 1 := by decide
  rw [h, CentralFunctor.algebraTranslation_one, MonoidalCategory.id_whiskerRight,
    Category.id_comp]

/-- `T_1` leaves the action of every module unchanged (`T(r_1) = 𝟙`). Catches `T_1` built on
`r_{-1}` or any non-identity translation.
See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, §4.2.4, pdf p. 40.
Catalogue: qt-def-de-equivariantization-fiber-category-of-a-tensor-category-ov. -/
theorem deEquivTranslate_one_smul {k : Type u} [Field k] {G : Type u} [Group G]
    [Finite G] {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
    (T : CentralFunctor (Rep.FinDim k G) D) (M : T.DeEquivariantization) :
    ModObj.smul (M := T.algebra) (X := ((T.deEquivTranslate 1).obj M).X) =
      ModObj.smul (M := T.algebra) (X := M.X) := by
  change T.algebraTranslation (1 : G)⁻¹ ▷ M.X ≫ ModObj.smul (M := T.algebra) (X := M.X) = _
  rw [inv_one, CentralFunctor.algebraTranslation_one, MonoidalCategory.id_whiskerRight,
    Category.id_comp]

end CategoryTheory.DeEquivariantizationActionSanity
