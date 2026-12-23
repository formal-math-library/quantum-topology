/-
Tensor products over an algebra of shifted regular bimodules.
-/
import Canon.Lemmas.Bimod.HalfBraidingShift
import Canon.Lemmas.Bimod.TensorFunctor

/-!
# Tensoring with a shifted regular bimodule

For an `R`-`S`-bimodule `M` and objects `U`, `V` with half-braidings, tensoring over `R` with a
shifted regular bimodule of `R`, or over `S` with one of `S`, shifts `M`:
`(U ⊗ R ⊗ V) ⊗_R M ≅ U ⊗ M ⊗ V ≅ M ⊗_S (U ⊗ S ⊗ V)`
(`Bimod.nonempty_shift_regular_tensorBimod_iso`, `Bimod.nonempty_tensorBimod_shift_regular_iso`).

* `Bimod.nonempty_tensorBimod_iso_of_retraction`: a balanced morphism out of `M ⊗ N`, linear on
  both sides, with a section that is inverse to it modulo the quotient morphism, exhibits its
  target as the tensor product over the middle algebra; no linearity of the section is needed.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- A balanced morphism `c : M ⊗ N ⟶ F`, linear on both sides, with a section `e` such that
`c ≫ e` is the identity modulo the quotient morphism onto the tensor product over the middle
algebra, exhibits `F` as that tensor product. -/
theorem nonempty_tensorBimod_iso_of_retraction {R S T : Mon C} (M : Bimod R S) (N : Bimod S T)
    (F : Bimod R T) (c : M.X ⊗ N.X ⟶ F.X) (e : F.X ⟶ M.X ⊗ N.X)
    (hbal : M.actRight ▷ N.X ≫ c = (α_ M.X S.X N.X).hom ≫ M.X ◁ N.actLeft ≫ c)
    (hcl : (α_ R.X M.X N.X).inv ≫ M.actLeft ▷ N.X ≫ c = R.X ◁ c ≫ F.actLeft)
    (hcr : (α_ M.X N.X T.X).hom ≫ M.X ◁ N.actRight ≫ c = c ▷ T.X ≫ F.actRight)
    (hec : e ≫ c = 𝟙 F.X) (hce : c ≫ e ≫ tensorπ M N = tensorπ M N) :
    Nonempty (M.tensorBimod N ≅ F) := by
  let f : (M.tensorBimod N).X ≅ F.X :=
    { hom := tensorDesc M N c hbal
      inv := e ≫ tensorπ M N
      hom_inv_id := by
        rw [← cancel_epi (tensorπ M N), tensorπ_tensorDesc_assoc, hce, Category.comp_id]
      inv_hom_id := by rw [Category.assoc, tensorπ_tensorDesc, hec] }
  refine ⟨isoOfIso f ?_ ?_⟩
  · rw [← cancel_epi (R.X ◁ tensorπ M N), whiskerLeft_tensorπ_actLeft_assoc,
      tensorπ_tensorDesc, ← whiskerLeft_comp_assoc, tensorπ_tensorDesc, hcl]
  · rw [← cancel_epi (tensorπ M N ▷ T.X), tensorπ_whiskerRight_actRight_assoc,
      tensorπ_tensorDesc, ← comp_whiskerRight_assoc, tensorπ_tensorDesc, hcr]

/-- An endomorphism of `M ⊗ N` that is the left action after a section of the right action of
the middle algebra is the identity modulo the quotient morphism. -/
theorem comp_tensorπ_of_section_right {R S T : Mon C} (M : Bimod R S) (N : Bimod S T)
    (d : M.X ⊗ N.X ⟶ M.X ⊗ N.X) (s : M.X ⊗ N.X ⟶ (M.X ⊗ S.X) ⊗ N.X)
    (hd : d = s ≫ (α_ M.X S.X N.X).hom ≫ M.X ◁ N.actLeft)
    (hs : s ≫ M.actRight ▷ N.X = 𝟙 _) : d ≫ tensorπ M N = tensorπ M N := by
  rw [hd, Category.assoc, Category.assoc, ← tensorπ_condition, ← Category.assoc, hs,
    Category.id_comp]

/-- An endomorphism of `M ⊗ N` that is the right action after a section of the left action of
the middle algebra is the identity modulo the quotient morphism. -/
theorem comp_tensorπ_of_section_left {R S T : Mon C} (M : Bimod R S) (N : Bimod S T)
    (d : M.X ⊗ N.X ⟶ M.X ⊗ N.X) (s : M.X ⊗ N.X ⟶ (M.X ⊗ S.X) ⊗ N.X)
    (hd : d = s ≫ M.actRight ▷ N.X)
    (hs : s ≫ (α_ M.X S.X N.X).hom ≫ M.X ◁ N.actLeft = 𝟙 _) :
    d ≫ tensorπ M N = tensorπ M N := by
  rw [hd, Category.assoc, tensorπ_condition, reassoc_of% hs]

variable {R S : Mon C} (M : Bimod R S)

/-- `(U ⊗ R) ⊗_R M ≅ U ⊗ M`. -/
theorem nonempty_shiftLeft_regular_tensorBimod_iso (U : Center C) :
    Nonempty ((shiftLeft U (regular R)).tensorBimod M ≅ shiftLeft U M) := by
  refine nonempty_tensorBimod_iso_of_retraction (shiftLeft U (regular R)) M (shiftLeft U M)
    ((α_ U.1 R.X M.X).hom ≫ U.1 ◁ M.actLeft)
    (U.1 ◁ ((λ_ M.X).inv ≫ η[R.X] ▷ M.X) ≫ (α_ U.1 R.X M.X).inv) ?_ ?_ ?_ ?_ ?_
  · change ((α_ U.1 R.X R.X).hom ≫ U.1 ◁ μ[R.X]) ▷ M.X ≫ _ = (α_ (U.1 ⊗ R.X) R.X M.X).hom ≫ _
    calc ((α_ U.1 R.X R.X).hom ≫ U.1 ◁ μ[R.X]) ▷ M.X ≫ (α_ U.1 R.X M.X).hom ≫ U.1 ◁ M.actLeft
        = 𝟙 _ ⊗≫ U.1 ◁ (μ[R.X] ▷ M.X ≫ M.actLeft) := by monoidal
      _ = (α_ (U.1 ⊗ R.X) R.X M.X).hom ≫ (U.1 ⊗ R.X) ◁ M.actLeft ≫
          (α_ U.1 R.X M.X).hom ≫ U.1 ◁ M.actLeft := by rw [M.left_assoc]; monoidal
  · change (α_ R.X (U.1 ⊗ R.X) M.X).inv ≫ ((α_ R.X U.1 R.X).inv ≫ (U.2.β R.X).inv ▷ R.X ≫
      (α_ U.1 R.X R.X).hom ≫ U.1 ◁ μ[R.X]) ▷ M.X ≫ _ = _ ≫ ((α_ R.X U.1 M.X).inv ≫
      (U.2.β R.X).inv ▷ M.X ≫ (α_ U.1 R.X M.X).hom ≫ U.1 ◁ M.actLeft)
    calc _ = 𝟙 _ ⊗≫ (U.2.β R.X).inv ▷ (R.X ⊗ M.X) ⊗≫ U.1 ◁ (μ[R.X] ▷ M.X ≫ M.actLeft) := by
          monoidal
      _ = 𝟙 _ ⊗≫ ((U.2.β R.X).inv ▷ (R.X ⊗ M.X) ≫ (U.1 ⊗ R.X) ◁ M.actLeft) ⊗≫
          U.1 ◁ M.actLeft := by rw [M.left_assoc]; monoidal
      _ = 𝟙 _ ⊗≫ ((R.X ⊗ U.1) ◁ M.actLeft ≫ (U.2.β R.X).inv ▷ M.X) ⊗≫
          U.1 ◁ M.actLeft := by rw [whisker_exchange]
      _ = _ := by monoidal
  · change (α_ (U.1 ⊗ R.X) M.X S.X).hom ≫ (U.1 ⊗ R.X) ◁ M.actRight ≫ _ =
      _ ≫ (α_ U.1 M.X S.X).hom ≫ U.1 ◁ M.actRight
    calc _ = 𝟙 _ ⊗≫ U.1 ◁ ((α_ R.X M.X S.X).hom ≫ R.X ◁ M.actRight ≫ M.actLeft) := by monoidal
      _ = 𝟙 _ ⊗≫ U.1 ◁ (M.actLeft ▷ S.X ≫ M.actRight) := by rw [M.middle_assoc]
      _ = _ := by monoidal
  · change (U.1 ◁ ((λ_ M.X).inv ≫ η[R.X] ▷ M.X) ≫ (α_ U.1 R.X M.X).inv) ≫
      ((α_ U.1 R.X M.X).hom ≫ U.1 ◁ M.actLeft) = 𝟙 (U.1 ⊗ M.X)
    calc _ = 𝟙 _ ⊗≫ U.1 ◁ (η[R.X] ▷ M.X ≫ M.actLeft) := by monoidal
      _ = 𝟙 _ ⊗≫ U.1 ◁ (λ_ M.X).hom := by rw [M.one_actLeft]
      _ = _ := by monoidal
  · have hs : ((α_ U.1 R.X M.X).hom ≫ U.1 ◁ M.actLeft) ≫
        (U.1 ◁ ((λ_ M.X).inv ≫ η[R.X] ▷ M.X) ≫ (α_ U.1 R.X M.X).inv) =
        (U.1 ◁ ((λ_ R.X).inv ≫ η[R.X] ▷ R.X) ≫ (α_ U.1 R.X R.X).inv) ▷ M.X ≫
          (α_ (U.1 ⊗ R.X) R.X M.X).hom ≫ (U.1 ⊗ R.X) ◁ M.actLeft := by
      calc _ = 𝟙 _ ⊗≫ U.1 ◁ (𝟙_ C ◁ M.actLeft ≫ η[R.X] ▷ M.X) ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ U.1 ◁ (η[R.X] ▷ (R.X ⊗ M.X) ≫ R.X ◁ M.actLeft) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
        _ = _ := by monoidal
    have hu : (U.1 ◁ ((λ_ R.X).inv ≫ η[R.X] ▷ R.X) ≫ (α_ U.1 R.X R.X).inv) ▷ M.X ≫
        ((α_ U.1 R.X R.X).hom ≫ U.1 ◁ μ[R.X]) ▷ M.X = 𝟙 _ := by
      calc _ = 𝟙 _ ⊗≫ (U.1 ◁ (η[R.X] ▷ R.X ≫ μ[R.X])) ▷ M.X ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ (U.1 ◁ (λ_ R.X).hom) ▷ M.X ⊗≫ 𝟙 _ := by rw [MonObj.one_mul]
        _ = _ := by monoidal
    exact (Category.assoc _ _ _).symm.trans
      (comp_tensorπ_of_section_right (shiftLeft U (regular R)) M _ _ hs hu)

/-- `M ⊗_S (S ⊗ V) ≅ M ⊗ V`. -/
theorem nonempty_tensorBimod_shiftRight_regular_iso (V : Center C) :
    Nonempty (M.tensorBimod (shiftRight (regular S) V) ≅ shiftRight M V) := by
  refine nonempty_tensorBimod_iso_of_retraction M (shiftRight (regular S) V) (shiftRight M V)
    ((α_ M.X S.X V.1).inv ≫ M.actRight ▷ V.1)
    (M.X ◁ ((λ_ V.1).inv ≫ η[S.X] ▷ V.1)) ?_ ?_ ?_ ?_ ?_
  · change M.actRight ▷ (S.X ⊗ V.1) ≫ _ = (α_ M.X S.X (S.X ⊗ V.1)).hom ≫
      M.X ◁ ((α_ S.X S.X V.1).inv ≫ μ[S.X] ▷ V.1) ≫ _
    calc _ = 𝟙 _ ⊗≫ ((α_ M.X S.X S.X).inv ≫ M.actRight ▷ S.X ≫ M.actRight) ▷ V.1 := by monoidal
      _ = 𝟙 _ ⊗≫ (M.X ◁ μ[S.X] ≫ M.actRight) ▷ V.1 := by rw [M.right_assoc]
      _ = _ := by monoidal
  · change (α_ R.X M.X (S.X ⊗ V.1)).inv ≫ M.actLeft ▷ (S.X ⊗ V.1) ≫ _ =
      _ ≫ (α_ R.X M.X V.1).inv ≫ M.actLeft ▷ V.1
    calc _ = 𝟙 _ ⊗≫ (M.actLeft ▷ S.X ≫ M.actRight) ▷ V.1 := by monoidal
      _ = 𝟙 _ ⊗≫ ((α_ R.X M.X S.X).hom ≫ R.X ◁ M.actRight ≫ M.actLeft) ▷ V.1 := by
        rw [M.middle_assoc]
      _ = _ := by monoidal
  · change (α_ M.X (S.X ⊗ V.1) S.X).hom ≫ M.X ◁ ((α_ S.X V.1 S.X).hom ≫
      S.X ◁ (V.2.β S.X).hom ≫ (α_ S.X S.X V.1).inv ≫ μ[S.X] ▷ V.1) ≫ _ =
      _ ≫ (α_ M.X V.1 S.X).hom ≫ M.X ◁ (V.2.β S.X).hom ≫ (α_ M.X S.X V.1).inv ≫
        M.actRight ▷ V.1
    calc _ = 𝟙 _ ⊗≫ (M.X ⊗ S.X) ◁ (V.2.β S.X).hom ⊗≫
          (M.X ◁ μ[S.X] ≫ M.actRight) ▷ V.1 := by monoidal
      _ = 𝟙 _ ⊗≫ ((M.X ⊗ S.X) ◁ (V.2.β S.X).hom ≫ M.actRight ▷ (S.X ⊗ V.1)) ⊗≫
          M.actRight ▷ V.1 := by rw [M.right_assoc]; monoidal
      _ = 𝟙 _ ⊗≫ (M.actRight ▷ (V.1 ⊗ S.X) ≫ M.X ◁ (V.2.β S.X).hom) ⊗≫
          M.actRight ▷ V.1 := by rw [whisker_exchange]
      _ = _ := by monoidal
  · change (M.X ◁ ((λ_ V.1).inv ≫ η[S.X] ▷ V.1)) ≫
      ((α_ M.X S.X V.1).inv ≫ M.actRight ▷ V.1) = 𝟙 (M.X ⊗ V.1)
    calc _ = 𝟙 _ ⊗≫ (M.X ◁ η[S.X] ≫ M.actRight) ▷ V.1 := by monoidal
      _ = 𝟙 _ ⊗≫ (ρ_ M.X).hom ▷ V.1 := by rw [M.actRight_one]
      _ = _ := by monoidal
  · have hs : ((α_ M.X S.X V.1).inv ≫ M.actRight ▷ V.1) ≫
        (M.X ◁ ((λ_ V.1).inv ≫ η[S.X] ▷ V.1)) =
        (M.X ◁ (S.X ◁ ((λ_ V.1).inv ≫ η[S.X] ▷ V.1)) ≫ (α_ M.X S.X (S.X ⊗ V.1)).inv) ≫
          M.actRight ▷ (S.X ⊗ V.1) := by
      calc _ = 𝟙 _ ⊗≫ (M.actRight ▷ (𝟙_ C ⊗ V.1) ≫ M.X ◁ η[S.X] ▷ V.1) := by monoidal
        _ = 𝟙 _ ⊗≫ ((M.X ⊗ S.X) ◁ η[S.X] ▷ V.1 ≫ M.actRight ▷ (S.X ⊗ V.1)) := by
          rw [whisker_exchange]
        _ = _ := by monoidal
    have hu : (M.X ◁ (S.X ◁ ((λ_ V.1).inv ≫ η[S.X] ▷ V.1)) ≫
        (α_ M.X S.X (S.X ⊗ V.1)).inv) ≫ (α_ M.X S.X (S.X ⊗ V.1)).hom ≫
          M.X ◁ ((α_ S.X S.X V.1).inv ≫ μ[S.X] ▷ V.1) = 𝟙 _ := by
      calc _ = 𝟙 _ ⊗≫ M.X ◁ ((S.X ◁ η[S.X] ≫ μ[S.X]) ▷ V.1) ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ M.X ◁ ((ρ_ S.X).hom ▷ V.1) ⊗≫ 𝟙 _ := by rw [MonObj.mul_one]
        _ = _ := by monoidal
    exact (Category.assoc _ _ _).symm.trans
      (comp_tensorπ_of_section_left M (shiftRight (regular S) V) _ _ hs hu)

/-- `(R ⊗ V) ⊗_R M ≅ M ⊗ V`. -/
theorem nonempty_shiftRight_regular_tensorBimod_iso (V : Center C) :
    Nonempty ((shiftRight (regular R) V).tensorBimod M ≅ shiftRight M V) := by
  refine nonempty_tensorBimod_iso_of_retraction (shiftRight (regular R) V) M (shiftRight M V)
    ((α_ R.X V.1 M.X).hom ≫ R.X ◁ (V.2.β M.X).hom ≫ (α_ R.X M.X V.1).inv ≫ M.actLeft ▷ V.1)
    ((V.2.β M.X).inv ≫ ((λ_ V.1).inv ≫ η[R.X] ▷ V.1) ▷ M.X) ?_ ?_ ?_ ?_ ?_
  · change ((α_ R.X V.1 R.X).hom ≫ R.X ◁ (V.2.β R.X).hom ≫ (α_ R.X R.X V.1).inv ≫
      μ[R.X] ▷ V.1) ▷ M.X ≫ _ = (α_ (R.X ⊗ V.1) R.X M.X).hom ≫ (R.X ⊗ V.1) ◁ M.actLeft ≫ _
    symm
    calc _ = 𝟙 _ ⊗≫ R.X ◁ (V.1 ◁ M.actLeft ≫ (V.2.β M.X).hom) ⊗≫ M.actLeft ▷ V.1 := by monoidal
      _ = 𝟙 _ ⊗≫ R.X ◁ ((V.2.β (R.X ⊗ M.X)).hom ≫ M.actLeft ▷ V.1) ⊗≫ M.actLeft ▷ V.1 := by
        rw [V.2.naturality]
      _ = 𝟙 _ ⊗≫ R.X ◁ (V.2.β R.X).hom ▷ M.X ⊗≫ (R.X ⊗ R.X) ◁ (V.2.β M.X).hom ⊗≫
          ((α_ R.X R.X M.X).hom ≫ R.X ◁ M.actLeft ≫ M.actLeft) ▷ V.1 := by
        rw [V.2.monoidal]; monoidal
      _ = 𝟙 _ ⊗≫ R.X ◁ (V.2.β R.X).hom ▷ M.X ⊗≫ ((R.X ⊗ R.X) ◁ (V.2.β M.X).hom ≫
          μ[R.X] ▷ (M.X ⊗ V.1)) ⊗≫ M.actLeft ▷ V.1 := by
        rw [← M.left_assoc]; monoidal
      _ = 𝟙 _ ⊗≫ R.X ◁ (V.2.β R.X).hom ▷ M.X ⊗≫ (μ[R.X] ▷ (V.1 ⊗ M.X) ≫
          R.X ◁ (V.2.β M.X).hom) ⊗≫ M.actLeft ▷ V.1 := by rw [whisker_exchange]
      _ = _ := by monoidal
  · change (α_ R.X (R.X ⊗ V.1) M.X).inv ≫ ((α_ R.X R.X V.1).inv ≫ μ[R.X] ▷ V.1) ▷ M.X ≫ _ =
      _ ≫ (α_ R.X M.X V.1).inv ≫ M.actLeft ▷ V.1
    calc _ = 𝟙 _ ⊗≫ (μ[R.X] ▷ (V.1 ⊗ M.X) ≫ R.X ◁ (V.2.β M.X).hom) ⊗≫ M.actLeft ▷ V.1 := by
          monoidal
      _ = 𝟙 _ ⊗≫ ((R.X ⊗ R.X) ◁ (V.2.β M.X).hom ≫ μ[R.X] ▷ (M.X ⊗ V.1)) ⊗≫
          M.actLeft ▷ V.1 := by rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ (R.X ⊗ R.X) ◁ (V.2.β M.X).hom ⊗≫
          (μ[R.X] ▷ M.X ≫ M.actLeft) ▷ V.1 := by monoidal
      _ = 𝟙 _ ⊗≫ (R.X ⊗ R.X) ◁ (V.2.β M.X).hom ⊗≫
          ((α_ R.X R.X M.X).hom ≫ R.X ◁ M.actLeft ≫ M.actLeft) ▷ V.1 := by rw [M.left_assoc]
      _ = _ := by monoidal
  · change (α_ (R.X ⊗ V.1) M.X S.X).hom ≫ (R.X ⊗ V.1) ◁ M.actRight ≫ _ =
      _ ≫ (α_ M.X V.1 S.X).hom ≫ M.X ◁ (V.2.β S.X).hom ≫ (α_ M.X S.X V.1).inv ≫
        M.actRight ▷ V.1
    calc _ = 𝟙 _ ⊗≫ R.X ◁ (V.1 ◁ M.actRight ≫ (V.2.β M.X).hom) ⊗≫ M.actLeft ▷ V.1 := by
          monoidal
      _ = 𝟙 _ ⊗≫ R.X ◁ ((V.2.β (M.X ⊗ S.X)).hom ≫ M.actRight ▷ V.1) ⊗≫ M.actLeft ▷ V.1 := by
        rw [V.2.naturality]
      _ = 𝟙 _ ⊗≫ R.X ◁ (V.2.β M.X).hom ▷ S.X ⊗≫ (R.X ⊗ M.X) ◁ (V.2.β S.X).hom ⊗≫
          ((α_ R.X M.X S.X).hom ≫ R.X ◁ M.actRight ≫ M.actLeft) ▷ V.1 := by
        rw [V.2.monoidal]; monoidal
      _ = 𝟙 _ ⊗≫ R.X ◁ (V.2.β M.X).hom ▷ S.X ⊗≫ ((R.X ⊗ M.X) ◁ (V.2.β S.X).hom ≫
          M.actLeft ▷ (S.X ⊗ V.1)) ⊗≫ M.actRight ▷ V.1 := by
        rw [← M.middle_assoc]; monoidal
      _ = 𝟙 _ ⊗≫ R.X ◁ (V.2.β M.X).hom ▷ S.X ⊗≫ (M.actLeft ▷ (V.1 ⊗ S.X) ≫
          M.X ◁ (V.2.β S.X).hom) ⊗≫ M.actRight ▷ V.1 := by rw [whisker_exchange]
      _ = _ := by monoidal
  · change ((V.2.β M.X).inv ≫ ((λ_ V.1).inv ≫ η[R.X] ▷ V.1) ▷ M.X) ≫
      ((α_ R.X V.1 M.X).hom ≫ R.X ◁ (V.2.β M.X).hom ≫ (α_ R.X M.X V.1).inv ≫ M.actLeft ▷ V.1) =
        𝟙 (M.X ⊗ V.1)
    calc _ = (V.2.β M.X).inv ⊗≫ (η[R.X] ▷ (V.1 ⊗ M.X) ≫ R.X ◁ (V.2.β M.X).hom) ⊗≫
          M.actLeft ▷ V.1 := by monoidal
      _ = (V.2.β M.X).inv ⊗≫ (𝟙_ C ◁ (V.2.β M.X).hom ≫ η[R.X] ▷ (M.X ⊗ V.1)) ⊗≫
          M.actLeft ▷ V.1 := by rw [whisker_exchange]
      _ = ((V.2.β M.X).inv ≫ (V.2.β M.X).hom) ⊗≫ (η[R.X] ▷ M.X ≫ M.actLeft) ▷ V.1 := by monoidal
      _ = 𝟙 _ ⊗≫ (λ_ M.X).hom ▷ V.1 := by rw [Iso.inv_hom_id, M.one_actLeft]
      _ = _ := by monoidal
  · have hs : ((α_ R.X V.1 M.X).hom ≫ R.X ◁ (V.2.β M.X).hom ≫ (α_ R.X M.X V.1).inv ≫
        M.actLeft ▷ V.1) ≫ ((V.2.β M.X).inv ≫ ((λ_ V.1).inv ≫ η[R.X] ▷ V.1) ▷ M.X) =
        ((V.2.β R.X).inv ≫ ((λ_ V.1).inv ≫ η[R.X] ▷ V.1) ▷ R.X) ▷ M.X ≫
          (α_ (R.X ⊗ V.1) R.X M.X).hom ≫ (R.X ⊗ V.1) ◁ M.actLeft := by
      calc _ = 𝟙 _ ⊗≫ R.X ◁ (V.2.β M.X).hom ⊗≫ (M.actLeft ▷ V.1 ≫ (V.2.β M.X).inv) ⊗≫
            η[R.X] ▷ (V.1 ⊗ M.X) ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ R.X ◁ (V.2.β M.X).hom ⊗≫ ((V.2.β (R.X ⊗ M.X)).inv ≫ V.1 ◁ M.actLeft) ⊗≫
            η[R.X] ▷ (V.1 ⊗ M.X) ⊗≫ 𝟙 _ := by rw [V.2.naturality_inv]
        _ = 𝟙 _ ⊗≫ R.X ◁ ((V.2.β M.X).hom ≫ (V.2.β M.X).inv) ⊗≫
            (V.2.β R.X).inv ▷ M.X ⊗≫ (𝟙_ C ◁ (V.1 ◁ M.actLeft) ≫ η[R.X] ▷ (V.1 ⊗ M.X)) ⊗≫
            𝟙 _ := by rw [V.2.monoidal_inv]; monoidal
        _ = 𝟙 _ ⊗≫ (V.2.β R.X).inv ▷ M.X ⊗≫
            (η[R.X] ▷ (V.1 ⊗ (R.X ⊗ M.X)) ≫ R.X ◁ (V.1 ◁ M.actLeft)) ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id, whisker_exchange]; monoidal
        _ = _ := by monoidal
    have hu : ((V.2.β R.X).inv ≫ ((λ_ V.1).inv ≫ η[R.X] ▷ V.1) ▷ R.X) ▷ M.X ≫
        ((α_ R.X V.1 R.X).hom ≫ R.X ◁ (V.2.β R.X).hom ≫ (α_ R.X R.X V.1).inv ≫
          μ[R.X] ▷ V.1) ▷ M.X = 𝟙 _ := by
      calc _ = (V.2.β R.X).inv ▷ M.X ⊗≫ ((η[R.X] ▷ (V.1 ⊗ R.X) ≫ R.X ◁ (V.2.β R.X).hom) ⊗≫
            μ[R.X] ▷ V.1) ▷ M.X := by monoidal
        _ = (V.2.β R.X).inv ▷ M.X ⊗≫ ((𝟙_ C ◁ (V.2.β R.X).hom ≫ η[R.X] ▷ (R.X ⊗ V.1)) ⊗≫
            μ[R.X] ▷ V.1) ▷ M.X := by rw [whisker_exchange]
        _ = ((V.2.β R.X).inv ≫ (V.2.β R.X).hom) ▷ M.X ⊗≫
            ((η[R.X] ▷ R.X ≫ μ[R.X]) ▷ V.1) ▷ M.X := by monoidal
        _ = 𝟙 _ ⊗≫ ((λ_ R.X).hom ▷ V.1) ▷ M.X := by
          rw [Iso.inv_hom_id, MonObj.one_mul]; monoidal
        _ = _ := by monoidal
    exact (Category.assoc _ _ _).symm.trans
      (comp_tensorπ_of_section_right (shiftRight (regular R) V) M _ _ hs hu)

/-- `M ⊗_S (U ⊗ S) ≅ U ⊗ M`. -/
theorem nonempty_tensorBimod_shiftLeft_regular_iso (U : Center C) :
    Nonempty (M.tensorBimod (shiftLeft U (regular S)) ≅ shiftLeft U M) := by
  refine nonempty_tensorBimod_iso_of_retraction M (shiftLeft U (regular S)) (shiftLeft U M)
    ((α_ M.X U.1 S.X).inv ≫ (U.2.β M.X).inv ▷ S.X ≫ (α_ U.1 M.X S.X).hom ≫ U.1 ◁ M.actRight)
    ((U.2.β M.X).hom ≫ M.X ◁ ((ρ_ U.1).inv ≫ U.1 ◁ η[S.X])) ?_ ?_ ?_ ?_ ?_
  · change M.actRight ▷ (U.1 ⊗ S.X) ≫ _ = (α_ M.X S.X (U.1 ⊗ S.X)).hom ≫
      M.X ◁ ((α_ S.X U.1 S.X).inv ≫ (U.2.β S.X).inv ▷ S.X ≫ (α_ U.1 S.X S.X).hom ≫
        U.1 ◁ μ[S.X]) ≫ _
    calc _ = 𝟙 _ ⊗≫ (M.actRight ▷ U.1 ≫ (U.2.β M.X).inv) ▷ S.X ⊗≫ U.1 ◁ M.actRight := by
          monoidal
      _ = 𝟙 _ ⊗≫ ((U.2.β (M.X ⊗ S.X)).inv ≫ U.1 ◁ M.actRight) ▷ S.X ⊗≫ U.1 ◁ M.actRight := by
        rw [U.2.naturality_inv]
      _ = 𝟙 _ ⊗≫ M.X ◁ (U.2.β S.X).inv ▷ S.X ⊗≫ (U.2.β M.X).inv ▷ (S.X ⊗ S.X) ⊗≫
          U.1 ◁ ((α_ M.X S.X S.X).inv ≫ M.actRight ▷ S.X ≫ M.actRight) := by
        rw [U.2.monoidal_inv]; monoidal
      _ = 𝟙 _ ⊗≫ M.X ◁ (U.2.β S.X).inv ▷ S.X ⊗≫ ((U.2.β M.X).inv ▷ (S.X ⊗ S.X) ≫
          (U.1 ⊗ M.X) ◁ μ[S.X]) ⊗≫ U.1 ◁ M.actRight := by
        rw [← M.right_assoc]; monoidal
      _ = 𝟙 _ ⊗≫ M.X ◁ (U.2.β S.X).inv ▷ S.X ⊗≫ ((M.X ⊗ U.1) ◁ μ[S.X] ≫
          (U.2.β M.X).inv ▷ S.X) ⊗≫ U.1 ◁ M.actRight := by rw [whisker_exchange]
      _ = _ := by monoidal
  · change (α_ R.X M.X (U.1 ⊗ S.X)).inv ≫ M.actLeft ▷ (U.1 ⊗ S.X) ≫ _ =
      _ ≫ (α_ R.X U.1 M.X).inv ≫ (U.2.β R.X).inv ▷ M.X ≫ (α_ U.1 R.X M.X).hom ≫ U.1 ◁ M.actLeft
    calc _ = 𝟙 _ ⊗≫ (M.actLeft ▷ U.1 ≫ (U.2.β M.X).inv) ▷ S.X ⊗≫ U.1 ◁ M.actRight := by
          monoidal
      _ = 𝟙 _ ⊗≫ ((U.2.β (R.X ⊗ M.X)).inv ≫ U.1 ◁ M.actLeft) ▷ S.X ⊗≫ U.1 ◁ M.actRight := by
        rw [U.2.naturality_inv]
      _ = 𝟙 _ ⊗≫ R.X ◁ (U.2.β M.X).inv ▷ S.X ⊗≫ (U.2.β R.X).inv ▷ (M.X ⊗ S.X) ⊗≫
          U.1 ◁ (M.actLeft ▷ S.X ≫ M.actRight) := by
        rw [U.2.monoidal_inv]; monoidal
      _ = 𝟙 _ ⊗≫ R.X ◁ (U.2.β M.X).inv ▷ S.X ⊗≫ ((U.2.β R.X).inv ▷ (M.X ⊗ S.X) ≫
          (U.1 ⊗ R.X) ◁ M.actRight) ⊗≫ U.1 ◁ M.actLeft := by
        rw [M.middle_assoc]; monoidal
      _ = 𝟙 _ ⊗≫ R.X ◁ (U.2.β M.X).inv ▷ S.X ⊗≫ ((R.X ⊗ U.1) ◁ M.actRight ≫
          (U.2.β R.X).inv ▷ M.X) ⊗≫ U.1 ◁ M.actLeft := by rw [whisker_exchange]
      _ = _ := by monoidal
  · change (α_ M.X (U.1 ⊗ S.X) S.X).hom ≫ M.X ◁ ((α_ U.1 S.X S.X).hom ≫ U.1 ◁ μ[S.X]) ≫ _ =
      _ ≫ (α_ U.1 M.X S.X).hom ≫ U.1 ◁ M.actRight
    calc _ = 𝟙 _ ⊗≫ ((M.X ⊗ U.1) ◁ μ[S.X] ≫ (U.2.β M.X).inv ▷ S.X) ⊗≫ U.1 ◁ M.actRight := by
          monoidal
      _ = 𝟙 _ ⊗≫ ((U.2.β M.X).inv ▷ (S.X ⊗ S.X) ≫ (U.1 ⊗ M.X) ◁ μ[S.X]) ⊗≫
          U.1 ◁ M.actRight := by rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ (U.2.β M.X).inv ▷ (S.X ⊗ S.X) ⊗≫ U.1 ◁ (M.X ◁ μ[S.X] ≫ M.actRight) := by
        monoidal
      _ = 𝟙 _ ⊗≫ (U.2.β M.X).inv ▷ (S.X ⊗ S.X) ⊗≫
          U.1 ◁ ((α_ M.X S.X S.X).inv ≫ M.actRight ▷ S.X ≫ M.actRight) := by rw [M.right_assoc]
      _ = _ := by monoidal
  · change ((U.2.β M.X).hom ≫ M.X ◁ ((ρ_ U.1).inv ≫ U.1 ◁ η[S.X])) ≫
      ((α_ M.X U.1 S.X).inv ≫ (U.2.β M.X).inv ▷ S.X ≫ (α_ U.1 M.X S.X).hom ≫
        U.1 ◁ M.actRight) = 𝟙 (U.1 ⊗ M.X)
    calc _ = (U.2.β M.X).hom ⊗≫ ((M.X ⊗ U.1) ◁ η[S.X] ≫ (U.2.β M.X).inv ▷ S.X) ⊗≫
          U.1 ◁ M.actRight := by monoidal
      _ = (U.2.β M.X).hom ⊗≫ ((U.2.β M.X).inv ▷ 𝟙_ C ≫ (U.1 ⊗ M.X) ◁ η[S.X]) ⊗≫
          U.1 ◁ M.actRight := by rw [whisker_exchange]
      _ = ((U.2.β M.X).hom ≫ (U.2.β M.X).inv) ⊗≫ U.1 ◁ (M.X ◁ η[S.X] ≫ M.actRight) := by
        monoidal
      _ = 𝟙 _ ⊗≫ U.1 ◁ (ρ_ M.X).hom := by rw [Iso.hom_inv_id, M.actRight_one]
      _ = _ := by monoidal
  · have hs : ((α_ M.X U.1 S.X).inv ≫ (U.2.β M.X).inv ▷ S.X ≫ (α_ U.1 M.X S.X).hom ≫
        U.1 ◁ M.actRight) ≫ ((U.2.β M.X).hom ≫ M.X ◁ ((ρ_ U.1).inv ≫ U.1 ◁ η[S.X])) =
        (M.X ◁ ((U.2.β S.X).hom ≫ S.X ◁ ((ρ_ U.1).inv ≫ U.1 ◁ η[S.X])) ≫
          (α_ M.X S.X (U.1 ⊗ S.X)).inv) ≫ M.actRight ▷ (U.1 ⊗ S.X) := by
      calc _ = 𝟙 _ ⊗≫ (U.2.β M.X).inv ▷ S.X ⊗≫ (U.1 ◁ M.actRight ≫ (U.2.β M.X).hom) ⊗≫
            (M.X ⊗ U.1) ◁ η[S.X] ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ (U.2.β M.X).inv ▷ S.X ⊗≫
            ((U.2.β (M.X ⊗ S.X)).hom ≫ M.actRight ▷ U.1) ⊗≫
            (M.X ⊗ U.1) ◁ η[S.X] ⊗≫ 𝟙 _ := by rw [U.2.naturality]
        _ = 𝟙 _ ⊗≫ ((U.2.β M.X).inv ≫ (U.2.β M.X).hom) ▷ S.X ⊗≫
            M.X ◁ (U.2.β S.X).hom ⊗≫
            ((M.actRight ▷ U.1) ▷ 𝟙_ C ≫ (M.X ⊗ U.1) ◁ η[S.X]) ⊗≫ 𝟙 _ := by
          rw [U.2.monoidal]; monoidal
        _ = 𝟙 _ ⊗≫ M.X ◁ (U.2.β S.X).hom ⊗≫
            (((M.X ⊗ S.X) ⊗ U.1) ◁ η[S.X] ≫ (M.actRight ▷ U.1) ▷ S.X) ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id, whisker_exchange]; monoidal
        _ = _ := by monoidal
    have hu : (M.X ◁ ((U.2.β S.X).hom ≫ S.X ◁ ((ρ_ U.1).inv ≫ U.1 ◁ η[S.X])) ≫
          (α_ M.X S.X (U.1 ⊗ S.X)).inv) ≫ (α_ M.X S.X (U.1 ⊗ S.X)).hom ≫
        M.X ◁ ((α_ S.X U.1 S.X).inv ≫ (U.2.β S.X).inv ▷ S.X ≫ (α_ U.1 S.X S.X).hom ≫
          U.1 ◁ μ[S.X]) = 𝟙 _ := by
      calc _ = M.X ◁ ((U.2.β S.X).hom ⊗≫ ((S.X ⊗ U.1) ◁ η[S.X] ≫ (U.2.β S.X).inv ▷ S.X) ⊗≫
            U.1 ◁ μ[S.X]) := by monoidal
        _ = M.X ◁ ((U.2.β S.X).hom ⊗≫ ((U.2.β S.X).inv ▷ 𝟙_ C ≫ (U.1 ⊗ S.X) ◁ η[S.X]) ⊗≫
            U.1 ◁ μ[S.X]) := by rw [whisker_exchange]
        _ = M.X ◁ (((U.2.β S.X).hom ≫ (U.2.β S.X).inv) ⊗≫
            U.1 ◁ (S.X ◁ η[S.X] ≫ μ[S.X])) := by monoidal
        _ = M.X ◁ (𝟙 _ ⊗≫ U.1 ◁ (ρ_ S.X).hom) := by
          rw [Iso.hom_inv_id, MonObj.mul_one]
        _ = _ := by monoidal
    exact (Category.assoc _ _ _).symm.trans
      (comp_tensorπ_of_section_left M (shiftLeft U (regular S)) _ _ hs hu)

/-- `(U ⊗ R ⊗ V) ⊗_R M ≅ U ⊗ M ⊗ V`. -/
theorem nonempty_shift_regular_tensorBimod_iso (U V : Center C) :
    Nonempty ((shift U V (regular R)).tensorBimod M ≅ shift U V M) := by
  obtain ⟨e₁⟩ := nonempty_shiftLeft_regular_tensorBimod_iso (shiftRight (regular R) V) U
  obtain ⟨e₂⟩ := nonempty_shiftRight_regular_tensorBimod_iso M V
  obtain ⟨e₃⟩ := nonempty_shiftLeft_regular_tensorBimod_iso (shiftRight M V) U
  exact ⟨(tensorRightFunctor M R).mapIso e₁.symm ≪≫ associatorBimod _ _ _ ≪≫
    (tensorLeftFunctor _ S).mapIso e₂ ≪≫ e₃⟩

/-- `M ⊗_S (U ⊗ S ⊗ V) ≅ U ⊗ M ⊗ V`. -/
theorem nonempty_tensorBimod_shift_regular_iso (U V : Center C) :
    Nonempty (M.tensorBimod (shift U V (regular S)) ≅ shift U V M) := by
  obtain ⟨e₁⟩ := nonempty_shiftLeft_regular_tensorBimod_iso (shiftRight (regular S) V) U
  obtain ⟨e₂⟩ := nonempty_tensorBimod_shiftLeft_regular_iso M U
  obtain ⟨e₃⟩ := nonempty_shiftLeft_regular_tensorBimod_iso M U
  obtain ⟨e₄⟩ := nonempty_tensorBimod_shiftRight_regular_iso M V
  obtain ⟨e₅⟩ := nonempty_shiftLeft_regular_tensorBimod_iso (shiftRight M V) U
  exact ⟨(tensorLeftFunctor M S).mapIso e₁.symm ≪≫ (associatorBimod _ _ _).symm ≪≫
    (tensorRightFunctor _ R).mapIso (e₂ ≪≫ e₃.symm) ≪≫ associatorBimod _ _ _ ≪≫
    (tensorLeftFunctor _ S).mapIso e₄ ≪≫ e₅⟩

end Bimod
