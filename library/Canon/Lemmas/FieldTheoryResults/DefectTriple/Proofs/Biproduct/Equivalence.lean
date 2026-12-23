/-
Symmetric monoidal functors on a biproduct are pairs of symmetric monoidal functors.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.TransformationCurrying
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Biproduct.Tensor
import Canon.Lemmas.FieldTheoryResults.DefectTriple.WhiskerEquivalence

/-!
# Symmetric monoidal functors on a biproduct

Let `E` be over pointed finite sets with symmetric monoidal maps from and to `C` and `D` such
that the composites at one factor are equivalent to the identity, those between the factors are
families of units, and every object of `E` is the tensor product of its two parts.  Then
restriction to both factors is an equivalence from the symmetric monoidal functors on `E` to
pairs of symmetric monoidal functors on `C` and `D`: the inverse tensors a pair.

See more: Lurie, *Higher algebra*, 3.2.4.

## Main results

* `FieldTheoryResults.DefectTriple.areNaturallyEquivalent_funTensor`
* `FieldTheoryResults.DefectTriple.isEquivalence_restrictionPair_of_isTensor`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat HomologyTheories

noncomputable section

namespace FieldTheoryResults.DefectTriple

attribute [local instance] indexQuasicategory

variable {C D E K L V X : SSet.{u}} {p : C ⟶ NFin.{u}} {p' : D ⟶ NFin.{u}} {r : E ⟶ NFin.{u}}
  {q : V ⟶ NFin.{u}} {b : X ⟶ NFin.{u}}

/-- Naturally equivalent maps have naturally equivalent images under a family of maps. -/
theorem areNaturallyEquivalentOver_whiskerRight_comp [InnerFibration q] {f g : K ⟶ X}
    (h : AreNaturallyEquivalentOver b f g) (Ψ : X ⊗ L ⟶ V) (hΨ : Ψ ≫ q = fst X L ≫ b) :
    AreNaturallyEquivalentOver q (f ▷ L ≫ Ψ) (g ▷ L ≫ Ψ) :=
  h.whiskerRight_comp Ψ (fst _ _) (by rw [hΨ, whiskerRight_fst])

/-- The evaluation of a family of symmetric monoidal functors. -/
abbrev evaluation {p : C ⟶ NFin.{u}} (f : L ⟶ (FunTensor p q : SSet.{u})) : C ⊗ L ⟶ V :=
  MonoidalClosed.uncurry (f ≫ (FunTensor p q).ι)

/-- The evaluation of a family lies over pointed finite sets. -/
theorem evaluation_comp (f : L ⟶ (FunTensor p q : SSet.{u})) :
    evaluation f ≫ q = fst C L ≫ p := by
  rw [evaluation, MonoidalClosed.uncurry_natural_left, Category.assoc, uncurry_funTensor_ι_comp,
    whiskerLeft_fst_assoc]

/-- The evaluation of a family keeps coCartesian edges at every parameter. -/
theorem isCoCartesianEdge_evaluation (f : L ⟶ (FunTensor p q : SSet.{u})) {e : C _⦋1⦌}
    (he : IsCoCartesianEdge p e) (l : L _⦋0⦌) :
    IsCoCartesianEdge q ((evaluation f).app _ (e, L.σ 0 l)) := by
  have hm : IsSymMonFunctor p q ((homVertexEquiv C V).symm (f.app _ l).1) :=
    (vertex_mem_fullSubcomplex_iff _).1 (f.app _ l).2.2
  rw [homVertexEquiv_symm_eq_atVertex_comp] at hm
  have hl : (SSet.const (X := C) l).app _ e = L.σ 0 l := const_app_one l e
  have h := hm.2 e he
  rw [NatTrans.comp_app_apply] at h
  rw [← hl]
  exact h

/-- Families of symmetric monoidal functors with naturally equivalent evaluations are naturally
equivalent. -/
theorem areNaturallyEquivalent_funTensor [InnerFibration q] [Quasicategory V]
    {f g : L ⟶ (FunTensor p q : SSet.{u})}
    (h : AreNaturallyEquivalentOver q (evaluation f) (evaluation g)) :
    AreNaturallyEquivalent f g := by
  obtain ⟨H, h₀, h₁, hH, hi⟩ := h.exists_invertibleTransformation
  rw [evaluation_comp] at hH
  obtain ⟨T, hT₀, hT₁, hT⟩ := exists_transformation_of_family H h₀ h₁ hH
  exact ⟨T, hT₀, hT₁, isInvertibleTransformation_funTensor T (by rw [hT]; exact hi)⟩

/-- Maps to a product with naturally equivalent components are naturally equivalent. -/
theorem areNaturallyEquivalent_prod {A B : SSet.{u}} {f g : L ⟶ A ⊗ B}
    (h₁ : AreNaturallyEquivalent (f ≫ fst A B) (g ≫ fst A B))
    (h₂ : AreNaturallyEquivalent (f ≫ snd A B) (g ≫ snd A B)) :
    AreNaturallyEquivalent f g := by
  obtain ⟨T, T₀, T₁, hT⟩ := h₁
  obtain ⟨U, U₀, U₁, hU⟩ := h₂
  refine ⟨lift T U, CartesianMonoidalCategory.hom_ext _ _ (by simp [T₀]) (by simp [U₀]),
    CartesianMonoidalCategory.hom_ext _ _ (by simp [T₁]) (by simp [U₁]), fun k => ?_⟩
  refine isInvertibleEdge_of_edge_eq ?_ (isInvertibleEdge_tensor (hT k) (hU k))
  rw [comp_lift]
  rfl

/-- **Symmetric monoidal functors on a biproduct are pairs of symmetric monoidal functors**, by
restriction to the two factors. -/
theorem isEquivalence_restrictionPair_of_isTensor (hq : IsSymmetricMonoidal q)
    {i₁ : C ⟶ E} {i₂ : D ⟶ E} {π₁ : E ⟶ C} {π₂ : E ⟶ D}
    (hπ₁ : IsSymMonFunctor r p π₁) (hπ₂ : IsSymMonFunctor r p' π₂)
    (hi₁ : IsSymMonFunctor p r i₁) (hi₂ : IsSymMonFunctor p' r i₂)
    (h₁₁ : AreNaturallyEquivalentOver p (i₁ ≫ π₁) (𝟙 C))
    (h₂₂ : AreNaturallyEquivalentOver p' (i₂ ≫ π₂) (𝟙 D))
    (h₁₂ : IsUnitFamily p' p (i₁ ≫ π₂)) (h₂₁ : IsUnitFamily p p' (i₂ ≫ π₁))
    (hE : IsTensor r r (𝟙 E) (π₁ ≫ i₁) (π₂ ≫ i₂))
    {R₁ : (FunTensor r q : SSet.{u}) ⟶ (FunTensor p q : SSet.{u})}
    (hR₁ : R₁ ≫ (FunTensor p q).ι = (FunTensor r q).ι ≫ (MonoidalClosed.pre i₁).app V)
    {R₂ : (FunTensor r q : SSet.{u}) ⟶ (FunTensor p' q : SSet.{u})}
    (hR₂ : R₂ ≫ (FunTensor p' q).ι = (FunTensor r q).ι ≫ (MonoidalClosed.pre i₂).app V) :
    IsEquivalence (lift R₁ R₂) := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  let F : SSet.{u} := FunTensor r q
  let P : SSet.{u} := (FunTensor p q : SSet.{u}) ⊗ (FunTensor p' q : SSet.{u})
  have : Quasicategory P := quasicategory_tensorObj _ _
  let Ψ₁ : C ⊗ P ⟶ V := evaluation (fst (FunTensor p q : SSet.{u}) (FunTensor p' q : SSet.{u}))
  let Ψ₂ : D ⊗ P ⟶ V := evaluation (snd (FunTensor p q : SSet.{u}) (FunTensor p' q : SSet.{u}))
  have ha : (π₁ ▷ P ≫ Ψ₁) ≫ q = fst E P ≫ r := by
    rw [Category.assoc, evaluation_comp, whiskerRight_fst_assoc, hπ₁.1]
  have ha' : (π₂ ▷ P ≫ Ψ₂) ≫ q = fst E P ≫ r := by
    rw [Category.assoc, evaluation_comp, whiskerRight_fst_assoc, hπ₂.1]
  obtain ⟨c, hct, hcq, hce⟩ := exists_isTensor hq ha ha'
  have hm : ∀ k : P _⦋0⦌, IsSymMonFunctor r q (atVertex k ≫ c) := fun k => by
    refine ⟨by rw [Category.assoc, hcq, lift_fst_assoc, Category.id_comp], fun e he => ?_⟩
    have hk : (SSet.const (X := E) k).app _ e = P.σ 0 k := const_app_one k e
    rw [NatTrans.comp_app_apply]
    change IsCoCartesianEdge q (c.app _ (e, (SSet.const (X := E) k).app _ e))
    rw [hk]
    refine hce _ ?_ ?_
    · exact isCoCartesianEdge_evaluation _ (hπ₁.2 e he) k
    · exact isCoCartesianEdge_evaluation _ (hπ₂.2 e he) k
  let S : P ⟶ F := Subcomplex.lift (MonoidalClosed.curry c) (range_curry_le_funTensor c hcq hm)
  have hS : evaluation S = c := by
    rw [evaluation, Subcomplex.lift_ι, MonoidalClosed.uncurry_curry]
  have hev : ∀ {W : SSet.{u}} {t : W ⟶ NFin.{u}} {L : SSet.{u}}
      (f : L ⟶ (FunTensor t q : SSet.{u})) {M : SSet.{u}} (g : M ⟶ L),
      evaluation (g ≫ f) = W ◁ g ≫ evaluation f := by
    intro W t L f M g
    rw [evaluation, Category.assoc, MonoidalClosed.uncurry_natural_left]
  have hres₁ : ∀ {M : SSet.{u}} (g : M ⟶ F), evaluation (g ≫ R₁) = i₁ ▷ M ≫ evaluation g := by
    intro M g
    rw [evaluation, Category.assoc, hR₁, ← Category.assoc, MonoidalClosed.uncurry_pre_app]
  have hres₂ : ∀ {M : SSet.{u}} (g : M ⟶ F), evaluation (g ≫ R₂) = i₂ ▷ M ≫ evaluation g := by
    intro M g
    rw [evaluation, Category.assoc, hR₂, ← Category.assoc, MonoidalClosed.uncurry_pre_app]
  refine ⟨inferInstance, this, S, ?_, ?_⟩
  · refine areNaturallyEquivalent_funTensor ?_
    have hid : IsTensor q (fst E F ≫ r) (evaluation (𝟙 F)) ((π₁ ≫ i₁) ▷ F ≫ evaluation (𝟙 F))
        ((π₂ ≫ i₂) ▷ F ≫ evaluation (𝟙 F)) := by
      have := hE.image (evaluation (𝟙 F)) (evaluation_comp _) fun e he l =>
        isCoCartesianEdge_evaluation _ he l
      rwa [id_whiskerRight, Category.id_comp] at this
    refine AreNaturallyEquivalentOver.symm_of_nerve ?_
    rw [hev, hS]
    refine IsTensor.unique hq ?_ hid
    have h := hct.precomp (E ◁ lift R₁ R₂)
    have e₁ : E ◁ lift R₁ R₂ ≫ π₁ ▷ P ≫ Ψ₁ = (π₁ ≫ i₁) ▷ F ≫ evaluation (𝟙 F) := by
      rw [whisker_exchange_assoc, ← hev, lift_fst, ← Category.id_comp R₁, hres₁,
        comp_whiskerRight_assoc]
    have e₂ : E ◁ lift R₁ R₂ ≫ π₂ ▷ P ≫ Ψ₂ = (π₂ ≫ i₂) ▷ F ≫ evaluation (𝟙 F) := by
      rw [whisker_exchange_assoc, ← hev, lift_snd, ← Category.id_comp R₂, hres₂,
        comp_whiskerRight_assoc]
    rwa [e₁, e₂, whiskerLeft_fst_assoc] at h
  · refine areNaturallyEquivalent_prod ?_ ?_
    · rw [Category.assoc, lift_fst, Category.id_comp]
      refine areNaturallyEquivalent_funTensor ?_
      rw [hres₁, hS]
      have h := hct.precomp (i₁ ▷ P)
      rw [whiskerRight_fst_assoc, hi₁.1, ← comp_whiskerRight_assoc,
        ← comp_whiskerRight_assoc] at h
      have hu : IsTensor q (fst C P ≫ p) ((i₁ ≫ π₁) ▷ P ≫ Ψ₁) ((i₁ ≫ π₁) ▷ P ≫ Ψ₁)
          ((i₁ ≫ π₂) ▷ P ≫ Ψ₂) :=
        isTensor_unit_right hq
          (by rw [Category.assoc, evaluation_comp, whiskerRight_fst_assoc, Category.assoc, hπ₁.1,
            hi₁.1])
          (h₁₂.image Ψ₂ (evaluation_comp _) fun e he l => isCoCartesianEdge_evaluation _ he l)
      have hw := areNaturallyEquivalentOver_whiskerRight_comp h₁₁ Ψ₁ (evaluation_comp _)
      rw [id_whiskerRight, Category.id_comp] at hw
      exact (IsTensor.unique hq h hu).trans_of_nerve hw
    · rw [Category.assoc, lift_snd, Category.id_comp]
      refine areNaturallyEquivalent_funTensor ?_
      rw [hres₂, hS]
      have h := hct.precomp (i₂ ▷ P)
      rw [whiskerRight_fst_assoc, hi₂.1, ← comp_whiskerRight_assoc,
        ← comp_whiskerRight_assoc] at h
      have hu : IsTensor q (fst D P ≫ p') ((i₂ ≫ π₂) ▷ P ≫ Ψ₂) ((i₂ ≫ π₁) ▷ P ≫ Ψ₁)
          ((i₂ ≫ π₂) ▷ P ≫ Ψ₂) :=
        isTensor_unit_left hq
          (by rw [Category.assoc, evaluation_comp, whiskerRight_fst_assoc, Category.assoc, hπ₂.1,
            hi₂.1])
          (h₂₁.image Ψ₁ (evaluation_comp _) fun e he l => isCoCartesianEdge_evaluation _ he l)
      have hw := areNaturallyEquivalentOver_whiskerRight_comp h₂₂ Ψ₂ (evaluation_comp _)
      rw [id_whiskerRight, Category.id_comp] at hw
      exact (IsTensor.unique hq h hu).trans_of_nerve hw

end FieldTheoryResults.DefectTriple
