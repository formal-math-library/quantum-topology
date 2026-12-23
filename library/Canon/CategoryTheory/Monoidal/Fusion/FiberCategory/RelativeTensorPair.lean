import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory
import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory.SeparableSplit

noncomputable section

universe v₁ u₁ u

open CategoryTheory MonoidalCategory CategoryTheory.MonObj CategoryTheory.Limits
  CategoryTheory.SeparableSplit CategoryTheory.Separable

namespace CategoryTheory

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]

/-- For `A` central commutative, `m ⊗ a ↦ a m` is an associative right action. -/
theorem CentralCommAlgebra.rightAction_assoc (𝔸 : CentralCommAlgebra D) (M : Mod D 𝔸.obj.1) :
    M.X ◁ μ[𝔸.obj.1] ≫ (𝔸.obj.2.β M.X).inv ≫ ModObj.smul (M := 𝔸.obj.1) (X := M.X) =
      (α_ M.X 𝔸.obj.1 𝔸.obj.1).inv ≫
        ((𝔸.obj.2.β M.X).inv ≫ ModObj.smul (M := 𝔸.obj.1) (X := M.X)) ▷ 𝔸.obj.1 ≫
          (𝔸.obj.2.β M.X).inv ≫ ModObj.smul (M := 𝔸.obj.1) (X := M.X) := by
  have C2 : M.X ◁ μ[𝔸.obj.1] ≫ (𝔸.obj.2.β M.X).inv = (α_ _ _ _).inv ≫
      (𝔸.obj.2.β M.X).inv ▷ 𝔸.obj.1 ≫ (α_ _ _ _).hom ≫ 𝔸.obj.1 ◁ (𝔸.obj.2.β M.X).inv ≫
        (α_ _ _ _).inv ≫ μ[𝔸.obj.1] ▷ M.X := by
    rw [Iso.comp_inv_eq]; simp only [Category.assoc]; rw [𝔸.mul_central]
    simp only [Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc,
      inv_hom_whiskerRight_assoc]
  have C4 : (𝔸.obj.2.β (𝔸.obj.1 ⊗ M.X)).inv = (α_ _ _ _).hom ≫ 𝔸.obj.1 ◁ (𝔸.obj.2.β M.X).inv ≫
      (α_ _ _ _).inv ≫ (𝔸.obj.2.β 𝔸.obj.1).inv ▷ M.X ≫ (α_ _ _ _).hom := Iso.inv_ext (by
    simp only [HalfBraiding.monoidal, Category.assoc, Iso.inv_hom_id_assoc,
      whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id])
  have C5 : ModObj.smul (M := 𝔸.obj.1) (X := M.X) ▷ 𝔸.obj.1 ≫ (𝔸.obj.2.β M.X).inv =
      (𝔸.obj.2.β (𝔸.obj.1 ⊗ M.X)).inv ≫ 𝔸.obj.1 ◁ ModObj.smul (M := 𝔸.obj.1) (X := M.X) := by
    rw [Iso.comp_inv_eq, Category.assoc, HalfBraiding.naturality, Iso.inv_hom_id_assoc]
  have hm : μ[𝔸.obj.1] ▷ M.X ≫ ModObj.smul (M := 𝔸.obj.1) (X := M.X) = (α_ _ _ _).hom ≫
      𝔸.obj.1 ◁ ModObj.smul (M := 𝔸.obj.1) (X := M.X) ≫ ModObj.smul (M := 𝔸.obj.1) (X := M.X) :=
    ModObj.mul_smul (M := 𝔸.obj.1) M.X
  have hc : (𝔸.obj.2.β 𝔸.obj.1).inv ≫ μ[𝔸.obj.1] = μ[𝔸.obj.1] := 𝔸.mul_comm
  rw [reassoc_of% C2, comp_whiskerRight, Category.assoc, reassoc_of% C5, C4]
  simp only [Category.assoc]
  rw [← hm, ← comp_whiskerRight_assoc, hc]

namespace CentralFunctor

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  (T : CentralFunctor (Rep.FinDim k G) D)

/-- The right action `M ⊗ A → M` (half-braiding, then `smul`) is associative. -/
theorem rightAction_assoc' (M : T.DeEquivariantization) :
    M.X ◁ μ[T.algebra] ≫ T.rightAction M =
      (α_ M.X T.algebra T.algebra).inv ≫ T.rightAction M ▷ T.algebra ≫ T.rightAction M :=
  CentralCommAlgebra.rightAction_assoc (T.commAlgebra (Rep.FinDim.funAlgebra k G)) M

/-- The printed pair `(M₁ ⊗ A) ⊗ M₂ ⇉ M₁ ⊗ M₂` of the pack's `relativeTensor`. -/
abbrev pairL (M₁ M₂ : T.DeEquivariantization) : (M₁.X ⊗ T.algebra) ⊗ M₂.X ⟶ M₁.X ⊗ M₂.X :=
  T.rightAction M₁ ▷ M₂.X

/-- The second map of the printed pair. -/
abbrev pairR (M₁ M₂ : T.DeEquivariantization) : (M₁.X ⊗ T.algebra) ⊗ M₂.X ⟶ M₁.X ⊗ M₂.X :=
  (α_ M₁.X T.algebra M₂.X).hom ≫ M₁.X ◁ ModObj.smul (M := T.algebra) (X := M₂.X)

/-- The left section `m ⊗ n ↦ Σ m ⊗ e' ⊗ e''n` from a separability morphism `s`. -/
def sepSection (s : T.algebra ⟶ T.algebra ⊗ T.algebra) (M₁ M₂ : T.DeEquivariantization) :
    M₁.X ⊗ M₂.X ⟶ (M₁.X ⊗ T.algebra) ⊗ M₂.X :=
  M₁.X ◁ ((λ_ M₂.X).inv ≫ (η[T.algebra] ≫ s) ▷ M₂.X ≫ (α_ _ _ _).hom ≫
    T.algebra ◁ ModObj.smul (M := T.algebra) (X := M₂.X)) ≫ (α_ _ _ _).inv

/-- `t ≫ g = 𝟙` (uses only `s ≫ μ = 𝟙` and the module laws of `M₂`). -/
theorem sepSection_bottom (s : T.algebra ⟶ T.algebra ⊗ T.algebra) (hs : s ≫ μ[T.algebra] = 𝟙 _)
    (M₁ M₂ : T.DeEquivariantization) : T.sepSection s M₁ M₂ ≫ T.pairR M₁ M₂ = 𝟙 _ := by
  have key : (λ_ M₂.X).inv ≫ (η[T.algebra] ≫ s) ▷ M₂.X ≫ (α_ _ _ _).hom ≫
      T.algebra ◁ ModObj.smul (M := T.algebra) (X := M₂.X) ≫
        ModObj.smul (M := T.algebra) (X := M₂.X) = 𝟙 _ := by
    have hm : μ[T.algebra] ▷ M₂.X ≫ ModObj.smul (M := T.algebra) (X := M₂.X) =
        (α_ _ _ _).hom ≫ T.algebra ◁ ModObj.smul (M := T.algebra) (X := M₂.X) ≫
          ModObj.smul (M := T.algebra) (X := M₂.X) := ModObj.mul_smul (M := T.algebra) M₂.X
    have h1 : η[T.algebra] ▷ M₂.X ≫ ModObj.smul (M := T.algebra) (X := M₂.X) = (λ_ M₂.X).hom :=
      ModObj.one_smul (M := T.algebra) M₂.X
    rw [← hm, ← Category.assoc ((η[T.algebra] ≫ s) ▷ M₂.X), ← comp_whiskerRight,
      Category.assoc, hs, Category.comp_id, h1, Iso.inv_hom_id]
  simp only [sepSection, pairR, Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, key,
    MonoidalCategory.whiskerLeft_id]

/-- The coequalizing identity `f ≫ q = g ≫ q` for `q = t ≫ f` (bimodule laws of `s`,
centrality of `A`, `rightAction_assoc'`). -/
theorem sepSection_condition (s : T.algebra ⟶ T.algebra ⊗ T.algebra)
    (hs : IsSeparability T.algebra s) (M₁ M₂ : T.DeEquivariantization) :
    T.pairL M₁ M₂ ≫ T.sepSection s M₁ M₂ ≫ T.pairL M₁ M₂ =
      T.pairR M₁ M₂ ≫ T.sepSection s M₁ M₂ ≫ T.pairL M₁ M₂ :=
  section_condition T.algebra s hs (T.rightAction M₁) (T.rightAction_assoc' M₁)
    (ModObj.smul (M := T.algebra) (X := M₂.X)) (ModObj.mul_smul (M := T.algebra) M₂.X)

/-- The printed pair of (68) has a split coequalizer in every idempotent-complete `D`, given a
separability morphism of `A`. -/
theorem hasSplitCoequalizer_pair_of_sep [IsIdempotentComplete D]
    (s : T.algebra ⟶ T.algebra ⊗ T.algebra) (hs : IsSeparability T.algebra s)
    (M₁ M₂ : T.DeEquivariantization) : HasSplitCoequalizer (T.pairL M₁ M₂) (T.pairR M₁ M₂) :=
  hasSplitCoequalizer_of_section _ _ (T.sepSection s M₁ M₂) (T.sepSection_bottom s hs.1 M₁ M₂)
    (T.sepSection_condition s hs M₁ M₂)

/-- Hence the printed pair has a coequalizer, and `T.relativeTensor M₁ M₂` is defined. -/
theorem hasCoequalizer_pair_of_sep [IsIdempotentComplete D]
    (s : T.algebra ⟶ T.algebra ⊗ T.algebra) (hs : IsSeparability T.algebra s)
    (M₁ M₂ : T.DeEquivariantization) : HasCoequalizer (T.pairL M₁ M₂) (T.pairR M₁ M₂) :=
  haveI := T.hasSplitCoequalizer_pair_of_sep s hs M₁ M₂
  inferInstance

/-- See more: DGNO, On braided fusion categories I, §4.2.4, formula (68), and Proposition 2.53. -/
theorem hasCoequalizer_pair [IsIdempotentComplete D] (M₁ M₂ : T.DeEquivariantization) :
    HasCoequalizer (T.pairL M₁ M₂) (T.pairR M₁ M₂) := by
  obtain ⟨s, hs⟩ := sep_D T
  exact T.hasCoequalizer_pair_of_sep s hs M₁ M₂

end CentralFunctor

end CategoryTheory
