import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationLinear

noncomputable section

universe u

namespace CategoryTheory

open MonoidalCategory Limits _root_.CategoryTheory.MonObj

namespace DeEquivariantizationLinearSanity

variable (k : Type u) [Field k] (G : Type u) [Group G]

/-- DGNO's canonical central functor `T₀ : Rep(G) ⥤ Z(Rep(G))`, `X ↦ (X, c_{-,X})`
(`Center.ofBraided` for the reverse braiding), making `Rep(G)` a tensor category over itself. -/
def repCentralFunctor : CentralFunctor (Rep.FinDim k G) (Rep.FinDim k G) :=
  let _inst : BraidedCategory (Center (Rep.FinDim k G)) := reverseBraiding (Center _)
  have hβ : ∀ A B : Center (Rep.FinDim k G), (β_ A B).hom.f = (B.2.β A.1).inv := fun A B => by
    show inv (B.2.β A.1).hom = _
    simp only [IsIso.Iso.inv_hom]
  ⟨@Center.ofBraided (Rep.FinDim k G) _ _ (reverseBraiding (Rep.FinDim k G)),
    { toMonoidal := inferInstance
      braided := fun X Y => by
        apply Center.ext
        simp only [Center.comp_f, Center.ofBraided_μ_f, Center.ofBraided_map_f, hβ]
        exact (Category.id_comp _).trans (Category.comp_id _).symm }⟩

/-- Finite-dimensional representations are idempotent complete (`FDRep` has kernels and
is preadditive; `Rep.FinDim ≌ FDRep`). -/
instance isIdempotentComplete_finDim : IsIdempotentComplete (Rep.FinDim k G) :=
  Idempotents.Equivalence.isIdempotentComplete (Rep.FinDim.fdRepEquivalence k G)
    ((Idempotents.isIdempotentComplete_iff_idempotents_have_kernels _).mpr
      fun _ _ _ => inferInstance)

/-- `ℤ/2`, multiplicatively. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- The central functor at `G = ℤ/2` over `ℚ`. -/
abbrev T₂ : CentralFunctor (Rep.FinDim ℚ Z2) (Rep.FinDim ℚ Z2) := repCentralFunctor ℚ Z2

/-- The central functor at `G = 1` over `ℚ` (the least case: `A = 𝟙`, `D_G ≃ D`). -/
abbrev T₁ : CentralFunctor (Rep.FinDim ℚ PUnit.{1}) (Rep.FinDim ℚ PUnit.{1}) :=
  repCentralFunctor ℚ PUnit.{1}

/-- The regular module `A = Fun(ℤ/2)`, an object of `D_G`. -/
abbrev R₂ : T₂.DeEquivariantization := Mod.regular T₂.algebra

/-- THE INHABITANT (additivity), `G = ℤ/2`: the tensor `deEquivMonoidal T₂` of `D_G` is additive
in each variable.
Catalogue: qt-con-de-equivariantization-of-a-tensor-category-over-a-tannakian. -/
theorem monoidalPreadditive_Z2 :
    letI := CentralFunctor.deEquivMonoidal T₂; MonoidalPreadditive T₂.DeEquivariantization :=
  CentralFunctor.deEquivMonoidalPreadditive T₂

/-- THE INHABITANT (`ℚ`-linearity), `G = ℤ/2`: the tensor `deEquivMonoidal T₂` of `D_G` is
`ℚ`-linear in each variable.
Catalogue: qt-con-de-equivariantization-of-a-tensor-category-over-a-tannakian. -/
theorem monoidalLinear_Z2 :
    letI := CentralFunctor.deEquivMonoidal T₂
    haveI := CentralFunctor.deEquivMonoidalPreadditive T₂
    MonoidalLinear ℚ T₂.DeEquivariantization :=
  CentralFunctor.deEquivMonoidalLinear T₂

/-- The least case, `G = 1`: the tensor of `D_G` is additive and `ℚ`-linear there too. -/
theorem monoidalLinear_one :
    letI := CentralFunctor.deEquivMonoidal T₁
    haveI := CentralFunctor.deEquivMonoidalPreadditive T₁
    MonoidalLinear ℚ T₁.DeEquivariantization :=
  CentralFunctor.deEquivMonoidalLinear T₁

/-- VALUE, `G = ℤ/2`: sums of `A`-module maps are sums in `D` (`Mod.preadditive`); here
`𝟙 + 𝟙` of the regular module `A` is `𝟙 + 𝟙` of `Fun(ℤ/2)` in `Rep(ℤ/2)`. -/
theorem hom_add_Z2 : (𝟙 R₂ + 𝟙 R₂ : R₂ ⟶ R₂).hom = 𝟙 T₂.algebra + 𝟙 T₂.algebra :=
  rfl

/-- NONDEGENERATE, `G = ℤ/2`: the hom group `End(A)` of `D_G` is not trivial, `𝟙_A ≠ 0`
(evaluated at `δ_1 ∈ Fun(ℤ/2)`, at the point `1`: `1 ≠ 0` in `ℚ`). -/
theorem id_ne_zero_Z2 : (𝟙 R₂ : R₂ ⟶ R₂) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : R₂ ⟶ R₂ =>
    f.hom.hom.hom.toLinearMap (Pi.single (1 : Z2) (1 : ℚ)) (1 : Z2)) h
  change (1 : ℚ) = 0 at h1
  exact one_ne_zero h1

/-- VALUE, `G = ℤ/2`: with the tensor `deEquivMonoidal T₂`, whiskering `𝟙 + 𝟙` of `A` by `A`
is twice the identity of `A ⊗_A A` (additivity, `whiskerLeft_id`, and `ℚ`-linearity). -/
theorem whiskerLeft_two_Z2 :
    letI := CentralFunctor.deEquivMonoidal T₂
    R₂ ◁ (𝟙 R₂ + 𝟙 R₂) = (2 : ℚ) • 𝟙 (R₂ ⊗ R₂) := by
  let _ := CentralFunctor.deEquivMonoidal T₂
  have _ := CentralFunctor.deEquivMonoidalPreadditive T₂
  rw [MonoidalPreadditive.whiskerLeft_add, MonoidalCategory.whiskerLeft_id, two_smul]

/-- VALUE, `G = ℤ/2`: with the tensor `deEquivMonoidal T₂`, a scalar passes through the right
whisker: `(½ • 𝟙_A) ▷ A = ½ • 𝟙_{A ⊗_A A}`. -/
theorem smul_whiskerRight_Z2 :
    letI := CentralFunctor.deEquivMonoidal T₂
    ((1 / 2 : ℚ) • 𝟙 R₂) ▷ R₂ = (1 / 2 : ℚ) • 𝟙 (R₂ ⊗ R₂) := by
  let _ := CentralFunctor.deEquivMonoidal T₂
  have _ := CentralFunctor.deEquivMonoidalPreadditive T₂
  have _ := CentralFunctor.deEquivMonoidalLinear T₂
  rw [MonoidalLinear.smul_whiskerRight, MonoidalCategory.id_whiskerRight]

end DeEquivariantizationLinearSanity

end CategoryTheory

namespace CategoryTheory.DeEquivariantizationLinearSanity

open MonoidalCategory

/-- VALUE, `G = ℤ/2`: a scalar that no sum gives passes through the LEFT whisker too:
`A ◁ (½ • 𝟙_A) = ½ • 𝟙_{A ⊗_A A}` (`ℚ`-linearity; additivity gives only integer multiples). -/
theorem whiskerLeft_smul_half_Z2 :
    letI := CentralFunctor.deEquivMonoidal T₂
    R₂ ◁ ((1 / 2 : ℚ) • 𝟙 R₂) = (1 / 2 : ℚ) • 𝟙 (R₂ ⊗ R₂) := by
  let _ := CentralFunctor.deEquivMonoidal T₂
  have _ := CentralFunctor.deEquivMonoidalPreadditive T₂
  have _ := CentralFunctor.deEquivMonoidalLinear T₂
  rw [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id]

end CategoryTheory.DeEquivariantizationLinearSanity
