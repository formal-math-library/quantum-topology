import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationMonoidal

noncomputable section

universe u

namespace CategoryTheory

open MonoidalCategory Limits _root_.CategoryTheory.MonObj

namespace DeEquivariantizationMonoidalSanity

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

/-- THE INHABITANT: the data of (68) at the built term, `G = ℤ/2`, `A = Fun(ℤ/2)`.
Catalogue: qt-con-de-equivariantization-of-a-tensor-category-over-a-tannakian. -/
def targetData_Z2 :
    (CentralFunctor.𝔸 T₂).TargetData (CentralFunctor.deEquivMonoidal T₂) :=
  CentralFunctor.deEquivTargetData T₂

/-- The structure at `G = ℤ/2`, on `Mod D A`. -/
abbrev M₂ : MonoidalCategory (Mod (Rep.FinDim ℚ Z2) (CentralFunctor.𝔸 T₂).obj.1) :=
  CentralFunctor.deEquivMonoidal T₂

/-- The regular module `A = Fun(ℤ/2)`. -/
abbrev R₂ : Mod (Rep.FinDim ℚ Z2) (CentralFunctor.𝔸 T₂).obj.1 :=
  Mod.regular (CentralFunctor.𝔸 T₂).obj.1

/-- At `G = ℤ/2`, `μ A A : A ⊗ A ⟶ A ⊗_A A` is a coequalizer of the pair of (68). -/
def isColimit_Z2 :
    IsColimit (Cofork.ofπ (targetData_Z2.mu R₂ R₂) (targetData_Z2.condition R₂ R₂)) :=
  targetData_Z2.isColimit R₂ R₂

/-- At `G = ℤ/2`, `μ A A` is a split epimorphism: the pair has a split coequalizer. -/
theorem isSplitEpi_Z2 : IsSplitEpi (targetData_Z2.mu R₂ R₂) := by
  obtain ⟨s, hs⟩ := Separable.sep_D T₂
  exact targetData_Z2.isSplitEpi_μ R₂ R₂ (T₂.hasSplitCoequalizer_pair_of_sep s hs R₂ R₂)

/-- At `G = ℤ/2`, `ε = η` up to `unitIso`. -/
theorem eps_eq_Z2 :
    η[(CentralFunctor.𝔸 T₂).obj.1] ≫ targetData_Z2.unitIso.hom.hom = targetData_Z2.eps :=
  targetData_Z2.one_unitIso

/-- At `G = ℤ/2`, `A` acts on `A ⊗_A A` through the first factor (`smul_μ`). -/
theorem smul_μ_Z2 :
    letI := M₂
    (CentralFunctor.𝔸 T₂).obj.1 ◁ targetData_Z2.mu R₂ R₂ ≫
        ModObj.smul (M := (CentralFunctor.𝔸 T₂).obj.1) (X := (R₂ ⊗ R₂).X) =
      (α_ _ _ _).inv ≫ ModObj.smul (M := (CentralFunctor.𝔸 T₂).obj.1) (X := R₂.X) ▷ R₂.X ≫
        targetData_Z2.mu R₂ R₂ :=
  targetData_Z2.smul_μ R₂ R₂

/-- At `G = ℤ/2`, the action on `A ⊗_A A` is the only one making `μ` linear (`smul_eq`). -/
theorem smul_unique_Z2 (a : (CentralFunctor.𝔸 T₂).obj.1 ⊗ (letI := M₂; (R₂ ⊗ R₂).X) ⟶
      (letI := M₂; (R₂ ⊗ R₂).X))
    (ha : (CentralFunctor.𝔸 T₂).obj.1 ◁ targetData_Z2.mu R₂ R₂ ≫ a =
      (α_ _ _ _).inv ≫ ModObj.smul (M := (CentralFunctor.𝔸 T₂).obj.1) (X := R₂.X) ▷ R₂.X ≫
        targetData_Z2.mu R₂ R₂) :
    a = letI := M₂; ModObj.smul (M := (CentralFunctor.𝔸 T₂).obj.1) (X := (R₂ ⊗ R₂).X) :=
  haveI := isSplitEpi_Z2
  targetData_Z2.smul_eq R₂ R₂ a ha

/-- A value that sees `⊗_A`: `A ⊗_A A ≅ A`, at `G = ℤ/2`. -/
def regularTensor_Z2 :
    letI := M₂
    (R₂ ⊗ R₂).X ≅ T₂.algebra :=
  CentralFunctor.deEquivRegularTensorIso T₂

/-- A value that sees `⊗_A`: `(A ⊗ X) ⊗_A (A ⊗ Y) ≅ A ⊗ (X ⊗ Y)`, at `G = ℤ/2`, `X = Y = 𝟙`. -/
def freeTensor_Z2 :
    letI := M₂
    (FreeModules.toMod (CentralFunctor.𝔸 T₂)).obj ⟨𝟙_ _⟩ ⊗
        (FreeModules.toMod (CentralFunctor.𝔸 T₂)).obj ⟨𝟙_ _⟩ ≅
      (FreeModules.toMod (CentralFunctor.𝔸 T₂)).obj (⟨𝟙_ _⟩ ⊗ ⟨𝟙_ _⟩) :=
  CentralFunctor.deEquivTensorFreeIso T₂ _ _

/-- At `G = ℤ/2`, the tensor object `A ⊗ A` of `deEquivMonoidal` is the pack's (68). -/
def relativeTensor_Z2 :
    letI := M₂
    (R₂ ⊗ R₂).X ≅ @CentralFunctor.relativeTensor _ _ _ _ _ _ _ _ T₂ R₂ R₂
      (T₂.hasCoequalizer_pair R₂ R₂) :=
  CentralFunctor.deEquivTensorIso T₂ R₂ R₂

/-- THE PRINTED FORM at `G = ℤ/2`, as data: `x ⊗ a ↦ μ(x) a` makes `A ⊗_A A` a coequalizer of
the printed pair of `(A ⊗ A) ⊗_{A⊗A} A`. -/
def printedIsColimit_Z2 :
    IsColimit (Cofork.ofπ (CentralCommAlgebra.printedπ (CentralFunctor.𝔸 T₂)
        (targetData_Z2.mu R₂ R₂))
      (CentralCommAlgebra.printed_condition (targetData_Z2.mu R₂ R₂)
        (targetData_Z2.smul_μ R₂ R₂) (targetData_Z2.condition R₂ R₂))) :=
  targetData_Z2.isColimitPrinted R₂ R₂

/-- At `G = ℤ/2`, `μ A A` factors through the printed projection: `μ(x) = μ(x) · 1`. -/
theorem printedSection_Z2 :
    (ρ_ _).inv ≫ _ ◁ η[(CentralFunctor.𝔸 T₂).obj.1] ≫
        CentralCommAlgebra.printedπ (CentralFunctor.𝔸 T₂) (targetData_Z2.mu R₂ R₂) =
      targetData_Z2.mu R₂ R₂ :=
  CentralCommAlgebra.printed_section _

/-- At `G = ℤ/2`, the built term satisfies the printed form `PrintedAgreement`. -/
theorem printedAgreement_Z2 : (CentralFunctor.𝔸 T₂).PrintedAgreement targetData_Z2 :=
  CentralFunctor.deEquivPrintedAgreement T₂

/-- The central functor at `G = 1` over `ℚ`. -/
abbrev T₁ : CentralFunctor (Rep.FinDim ℚ PUnit.{1}) (Rep.FinDim ℚ PUnit.{1}) :=
  repCentralFunctor ℚ PUnit.{1}

/-- The structure at `G = 1`, on `Mod D A`. -/
abbrev M₁ : MonoidalCategory (Mod (Rep.FinDim ℚ PUnit.{1}) (CentralFunctor.𝔸 T₁).obj.1) :=
  CentralFunctor.deEquivMonoidal T₁

/-- THE ROW AT `G = 1`: `forget : (D_G, deEquivMonoidal) ⥤ D` is strong monoidal. -/
@[instance_reducible]
def forgetMonoidal_one :
    letI := M₁
    (Mod.forget (D := Rep.FinDim ℚ PUnit.{1}) (CentralFunctor.𝔸 T₁).obj.1).Monoidal :=
  CentralFunctor.deEquivForgetMonoidalTrivial T₁

/-- At `G = 1`, `μ` of the data is invertible for every pair of modules. -/
theorem isIso_mu_one (M N : Mod (Rep.FinDim ℚ PUnit.{1}) (CentralFunctor.𝔸 T₁).obj.1) :
    IsIso ((CentralFunctor.deEquivTargetData T₁).mu M N) :=
  (CentralFunctor.deEquivTargetData T₁).isIso_mu_of_pair_eq (T₁.trivial_pair_eq M N)

/-- At `A = 𝟙` (the empty-twist case), the evident structure has `TargetData`. -/
def evident_unit :
    (CentralCommAlgebra.unitAlgebra (Rep.FinDim ℚ Z2)).TargetData
      (CentralCommAlgebra.evidentMonoidal (D := Rep.FinDim ℚ Z2)) :=
  CentralCommAlgebra.evidentTargetData _

/-- At `G = 1`, the built term satisfies the printed form (the pair is one map twice). -/
theorem printedAgreement_one :
    (CentralFunctor.𝔸 T₁).PrintedAgreement (CentralFunctor.deEquivTargetData T₁) :=
  CentralFunctor.deEquivPrintedAgreement T₁

/-- At `A = 𝟙` (the empty-twist case), the evident structure satisfies the printed form. -/
theorem printedAgreement_unit :
    (CentralCommAlgebra.unitAlgebra (Rep.FinDim ℚ Z2)).PrintedAgreement evident_unit :=
  evident_unit.printedAgreement

end DeEquivariantizationMonoidalSanity

end CategoryTheory

namespace CategoryTheory.DeEquivariantizationMonoidalSanity

open MonoidalCategory _root_.CategoryTheory.MonObj

/-- An inhabitant of `Retraction` at `G = ℤ/2`: the regular module `A = Fun(ℤ/2)` is a retract
of a free module, through the Karoubi envelope and the pin of the built equivalence. -/
def retraction_Z2 :
    FiberComparison.Retraction (FreeModules.toMod (CentralFunctor.𝔸 T₂)) R₂ :=
  CentralCommAlgebra.karoubiRetraction (CentralFunctor.fiberEquiv T₂)
    (CentralFunctor.fiberEquivIso T₂) R₂

/-- An inhabitant of `FreeFacts` at `G = ℤ/2`: the product of free modules is natural,
associative and unital, and `A` acts through the first factor. -/
theorem freeFacts_Z2 : (CentralFunctor.𝔸 T₂).FreeFacts :=
  CentralCommAlgebra.freeFacts _

/-- PIN (left whisker), `G = ℤ/2`: `(P ◁ f).hom` is the only map `g` with
`μ P M ≫ g = P ◁ f ≫ μ P N` (`μ` is split epi there). -/
theorem whiskerLeft_pin_Z2 :
    letI := M₂
    ∀ (P : Mod (Rep.FinDim ℚ Z2) (CentralFunctor.𝔸 T₂).obj.1)
      {M N : Mod (Rep.FinDim ℚ Z2) (CentralFunctor.𝔸 T₂).obj.1} (f : M ⟶ N)
      (g : (P ⊗ M).X ⟶ (P ⊗ N).X),
      targetData_Z2.mu P M ≫ g = P.X ◁ f.hom ≫ targetData_Z2.mu P N → g = (P ◁ f).hom := by
  letI := M₂
  intro P M N f g hg
  obtain ⟨s, hs⟩ := Separable.sep_D T₂
  haveI := targetData_Z2.isSplitEpi_μ P M (T₂.hasSplitCoequalizer_pair_of_sep s hs P M)
  rw [← cancel_epi (targetData_Z2.mu P M), hg, targetData_Z2.μ_natural_right]

/-- PIN (left unitor), `G = ℤ/2`: `(λ_ M).hom` is the only map `g` with
`(ε ▷ M ≫ μ 𝟙 M) ≫ g = λ_M` in `D`. -/
theorem leftUnitor_pin_Z2 :
    letI := M₂
    ∀ (M : Mod (Rep.FinDim ℚ Z2) (CentralFunctor.𝔸 T₂).obj.1) (g : (𝟙_ _ ⊗ M).X ⟶ M.X),
      targetData_Z2.eps ▷ M.X ≫ targetData_Z2.mu (𝟙_ _) M ≫ g = (λ_ M.X).hom →
        g = (λ_ M).hom.hom := by
  letI := M₂
  intro M g hg
  have hi : (λ_ M).hom.hom ≫ (λ_ M).inv.hom = 𝟙 _ :=
    ((Mod.forget (D := Rep.FinDim ℚ Z2) _).mapIso (λ_ M)).hom_inv_id
  have he : targetData_Z2.eps ▷ M.X ≫ targetData_Z2.mu (𝟙_ _) M =
      (λ_ M.X).hom ≫ (λ_ M).inv.hom := by
    rw [targetData_Z2.left_unitality M, Category.assoc, Category.assoc, hi, Category.comp_id]
  have hi' : (λ_ M).inv.hom ≫ (λ_ M).hom.hom = 𝟙 _ :=
    ((Mod.forget (D := Rep.FinDim ℚ Z2) _).mapIso (λ_ M)).inv_hom_id
  have : IsIso (λ_ M).inv.hom := ⟨⟨(λ_ M).hom.hom, hi', hi⟩⟩
  have : Epi (targetData_Z2.eps ▷ M.X ≫ targetData_Z2.mu (𝟙_ _) M) := by
    rw [he]
    infer_instance
  rw [← cancel_epi (targetData_Z2.eps ▷ M.X ≫ targetData_Z2.mu (𝟙_ _) M), Category.assoc, hg,
    Category.assoc]
  exact targetData_Z2.left_unitality M

end CategoryTheory.DeEquivariantizationMonoidalSanity

