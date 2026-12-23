import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Balanced
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Ends
import Canon.FurtherTheory.ExternalProduct
import Canon.Lemmas.FurtherTheory.ExternalProduct.Components
import Canon.Lemmas.FurtherTheory.ExternalProduct.Uniqueness
import Canon.Lemmas.FurtherTheory.ModuleAlong.ActionFormula
import Canon.Lemmas.FurtherTheory.MonoidalFunctorModule.RightAction
import Canon.Lemmas.FurtherTheory.RelativeTensor.RightMultiplication
import Canon.Lemmas.FoundationalLemmas.MonoidalTensorUnique

/-!
# The tensor product of a monoidal infinity-category as an exterior product

The functor out of the bar construction of a monoidal infinity-category `E` acting on itself from
both sides that inverts coCartesian edges and is the tensor product on pairs is an exterior product.
So is its composite with the map of bar constructions given by monoidal functors to `E`.

## Main results

* `FurtherTheory.SelfProduct.exists_isExterior`
* `FurtherTheory.SelfProduct.isExterior_of_isBarMultiplication`
* `FurtherTheory.SelfProduct.IsExterior.barMap_comp`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open InfinityCat

namespace FurtherTheory.SelfProduct

variable {A B C E : SSet.{u}}

/-- The images in `E` of the two edges that give an object of a bar construction whose first factor
is given by a subcomplex `S` of edges of `B`. -/
noncomputable def sides (S : ((ihom (Δ[1] : SSet.{u})).obj B).Subcomplex) (qC : C ⟶ NDelta.{u} 1)
    (f : A ⟶ B) (g : A ⟶ C) (hB : B ⟶ E) (hC : C ⟶ E) :
    pullback (pullback.fst f (S.ι ≫ arrowEnd B 1)) (leftModuleOfFunctor.toAlgebra qC g) ⟶
      (ihom (Δ[1] : SSet.{u})).obj E ⊗ (ihom (Δ[1] : SSet.{u})).obj E :=
  CartesianMonoidalCategory.lift
    (pullback.fst _ _ ≫ (pullback.snd _ _ ≫ S.ι) ≫ (ihom (Δ[1] : SSet.{u})).map hB)
    (pullback.snd _ _ ≫ leftModuleOfFunctor.arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC)

/-- The condition on the values of an exterior product. -/
def IsExterior (S : ((ihom (Δ[1] : SSet.{u})).obj B).Subcomplex) (qC : C ⟶ NDelta.{u} 1)
    (qE : E ⟶ NDelta.{u} 1) (f : A ⟶ B) (g : A ⟶ C) (hB : B ⟶ E) (hC : C ⟶ E)
    (P : pullback (pullback.fst f (S.ι ≫ arrowEnd B 1)) (leftModuleOfFunctor.toAlgebra qC g) ⟶
      (deltaUnderlying 1 qE : SSet.{u})) : Prop :=
  AreNaturallyEquivalent
    (pullback.fst (sides S qC f g hB hC) (exteriorSquares.sides qE) ≫ P ≫ (deltaUnderlying 1 qE).ι)
    (pullback.snd (sides S qC f g hB hC) (exteriorSquares.sides qE) ≫ exteriorSquares.value qE)

/-- The tensor product of two objects, computed with any functors associated to the three edges of
`[2]`. -/
theorem areNaturallyEquivalent_of_section {qE : E ⟶ NDelta.{u} 1}
    {F₀ F₁ T : (fibre qE (NDelta.pt fun _ => ⦋2⦌) : SSet.{u}) ⟶ fibre qE (NDelta.corolla 1)}
    {σ : (fibre qE (NDelta.corolla 1) : SSet.{u}) ⊗ fibre qE (NDelta.corolla 1) ⟶
      fibre qE (NDelta.pt fun _ => ⦋2⦌)}
    (hF₀ : IsAssociatedFunctor qE
      (NDelta.edgeOfHom (SimplexCategory.δ (Fin.last 2) : ⦋1⦌ ⟶ ⦋2⦌)) F₀)
    (hF₁ : IsAssociatedFunctor qE
      (NDelta.edgeOfHom (SimplexCategory.δ (0 : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌)) F₁)
    (hT : IsAssociatedFunctor qE
      (NDelta.edgeOfHom (SimplexCategory.δ (1 : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌)) T)
    (hσ : AreNaturallyEquivalent (σ ≫ CartesianMonoidalCategory.lift F₀ F₁) (𝟙 _))
    {μ : (deltaUnderlying 1 qE : SSet.{u}) ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
      (deltaUnderlying 1 qE : SSet.{u})} (hμ : IsMonoidalProduct qE μ) :
    AreNaturallyEquivalent (σ ≫ T) μ := by
  obtain ⟨hp, F₀', F₁', D, G, h₀, h₁, hD, hη, -, hG⟩ := hμ
  have hc := hp.isCoCartesianFibration
  have := hc.1
  have := quasicategory_nDelta_one.{u}
  have := fun s => quasicategory_fibre qE s
  have e₀ : NDelta.cellEdge.{u} (fun _ : Fin 1 => ⦋2⦌) (fun _ => (0 : Fin 2)) =
      NDelta.edgeOfHom (SimplexCategory.δ (Fin.last 2) : ⦋1⦌ ⟶ ⦋2⦌) := by
    refine congrArg nerve.edgeMk (congrArg Quiver.Hom.op (funext fun k => ?_))
    ext i : 3
    fin_cases i <;> rfl
  have e₁ : NDelta.cellEdge.{u} (fun _ : Fin 1 => ⦋2⦌) (fun _ => (1 : Fin 2)) =
      NDelta.edgeOfHom (SimplexCategory.δ (0 : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌) := by
    refine congrArg nerve.edgeMk (congrArg Quiver.Hom.op (funext fun k => ?_))
    ext i : 3
    fin_cases i <;> rfl
  rw [e₀] at h₀
  rw [e₁] at h₁
  have k := (h₀.areNaturallyEquivalent hc rfl hF₀).prod_lift (h₁.areNaturallyEquivalent hc rfl hF₁)
  have k' := (hD.areNaturallyEquivalent hc rfl hT)
  have a := (hη.comp_right T).comp_left σ
  have b := ((k.comp_right (G ≫ T)).comp_left σ)
  have c := hσ.comp_right (G ≫ T)
  simp only [Category.assoc, Category.id_comp] at a b c
  exact a.trans (b.trans (c.trans ((k'.symm.comp_left G).trans hG)))

/-- There is an exterior product on the bar construction of the two actions of `E` on itself that
inverts coCartesian edges and is the tensor product on pairs. -/
theorem exists_isExterior {q : E ⟶ NDelta.{u} 1} (hq : IsDeltaMonoidal 1 q)
    {S : ((ihom (Δ[1] : SSet.{u})).obj E).Subcomplex} (hS : S = rightSelfTensored q) :
    ∃ m : pullback (pullback.fst (𝟙 E) (S.ι ≫ arrowEnd E 1))
        (leftModuleOfFunctor.toAlgebra q (𝟙 E)) ⟶ (deltaUnderlying 1 q : SSet.{u}),
      IsExterior S q q (𝟙 E) (𝟙 E) (𝟙 E) (𝟙 E) m ∧
      (∀ e, IsCoCartesianEdge (barToBase q (pullback.fst (𝟙 E) (S.ι ≫ arrowEnd E 1))
          (leftModuleOfFunctor.toAlgebra q (𝟙 E))) e →
        InfinityCat.IsInvertibleEdge (Edge.mk' (m.app _ e))) ∧
      ∀ {R : (tensoredUnderlying q (pullback.fst (𝟙 E) (S.ι ≫ arrowEnd E 1)) : SSet.{u}) ⟶
          (deltaUnderlying 1 q : SSet.{u})}
        {L : (tensoredUnderlying q (leftModuleOfFunctor.toAlgebra q (𝟙 E)) : SSet.{u}) ⟶
          (deltaUnderlying 1 q : SSet.{u})}
        {μ : (deltaUnderlying 1 q : SSet.{u}) ⊗ (deltaUnderlying 1 q : SSet.{u}) ⟶
          (deltaUnderlying 1 q : SSet.{u})}
        (_ : R ≫ (deltaUnderlying 1 q).ι =
          (tensoredUnderlying q _).ι ≫ pullback.snd _ _ ≫ S.ι ≫ arrowEnd E 0)
        (_ : L ≫ (deltaUnderlying 1 q).ι =
          (tensoredUnderlying q _).ι ≫ leftModuleOfFunctor.source q (𝟙 E))
        (_ : IsMonoidalProduct q μ),
        AreNaturallyEquivalent ((fibre (barToBase q (pullback.fst (𝟙 E) (S.ι ≫ arrowEnd E 1))
            (leftModuleOfFunctor.toAlgebra q (𝟙 E))) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ m)
          (barEnds q _ _ ≫ (R ⊗ₘ L) ≫ μ) := by
  subst hS
  have hid : IsMonoidalFunctor q q (𝟙 E) := ⟨Category.id_comp q, fun _ he => he⟩
  have hc := hq.isCoCartesianFibration
  obtain ⟨m, hm⟩ := IsExteriorProduct.exists_exteriorProduct hq hid hid hid hid rfl
  refine ⟨m, hm.2.2.2.2.2, fun e he => hm.isInvertibleEdge_app hq hc hc hc he,
    fun {R L μ} hR hL hμ => ?_⟩
  obtain ⟨F₀, F₁, T, σ, hF₀, hF₁, hT, hσ, h⟩ := hm.exists_ends hq
  obtain rfl : R = functorBar.fstEnd hm.1.1 hm.2.2.1.1 :=
    (cancel_mono (deltaUnderlying 1 q).ι).1 (hR.trans (Eq.symm ((fibreMapTo_ι _ _ _).trans
      (congrArg (_ ≫ ·) (Category.comp_id (rightModuleOfFunctor.source q (𝟙 E)))))))
  obtain rfl : L = functorBar.sndEnd hm.2.1.1 hm.2.2.2.1.1 :=
    (cancel_mono (deltaUnderlying 1 q).ι).1 (hL.trans (Eq.symm ((fibreMapTo_ι _ _ _).trans
      (congrArg (_ ≫ ·) (Category.comp_id (leftModuleOfFunctor.source q (𝟙 E)))))))
  have := hc.1
  have := quasicategory_nDelta_one.{u}
  have : Quasicategory (deltaUnderlying 1 q : SSet.{u}) := quasicategory_fibre _ _
  refine h.trans ?_
  have := (areNaturallyEquivalent_of_section hF₀ hF₁ hT hσ hμ).comp_left
    (barEnds q (rightModuleOfFunctor.toAlgebra q (𝟙 E)) (leftModuleOfFunctor.toAlgebra q (𝟙 E)) ≫
      (functorBar.fstEnd hm.1.1 hm.2.2.1.1 ⊗ₘ functorBar.sndEnd hm.2.1.1 hm.2.2.2.1.1))
  simp only [Category.assoc] at this
  exact this

/-- **The multiplication is an exterior product** of the two actions of `E` on itself. -/
theorem isExterior_of_isBarMultiplication {q : E ⟶ NDelta.{u} 1} (hq : IsDeltaMonoidal 1 q)
    {m : selfBar q ⟶ (deltaUnderlying 1 q : SSet.{u})} (hm : IsBarMultiplication q m) :
    IsExterior (selfTensored (reversedMonoidal q)) q q (𝟙 E) (𝟙 E) (𝟙 E) (𝟙 E) m := by
  obtain ⟨hinv, T, e, hT, he, hmT⟩ := hm
  obtain ⟨m₀, h₀, hinv₀, hval⟩ :=
    exists_isExterior hq (ModuleReversal.rightSelfTensored_eq_selfTensored q).symm
  obtain ⟨R, hR, -⟩ := UnitBar.exists_isEquivalence_rightSource hq hq (Category.id_comp q)
  obtain ⟨L, hL⟩ : ∃ L : (tensoredUnderlying q (leftModuleOfFunctor.toAlgebra q (𝟙 E)) : SSet.{u}) ⟶
      (deltaUnderlying 1 q : SSet.{u}), L ≫ (deltaUnderlying 1 q).ι =
        (tensoredUnderlying q _).ι ≫ leftModuleOfFunctor.source q (𝟙 E) :=
    ⟨_, ModuleAlong.fibreSource_ι (Category.id_comp q) 0⟩
  have := hq.isCoCartesianFibration.1
  have := quasicategory_nDelta_one.{u}
  have := quasicategory_of_innerFibration q
  have : Quasicategory (deltaUnderlying 1 q : SSet.{u}) := quasicategory_fibre _ _
  have := mono_ι_tensorHom_ι (deltaUnderlying 1 q) (deltaUnderlying 1 q)
  obtain rfl : e = barEnds q _ _ ≫ (R ⊗ₘ L) :=
    (cancel_mono ((deltaUnderlying 1 q).ι ⊗ₘ (deltaUnderlying 1 q).ι)).1
      (he.trans (entries_eq hR hL).symm)
  have hu := areNaturallyEquivalent_of_pairs
    (LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hq.reversedMonoidal
      hq.reversedMonoidal ⟨Category.id_comp _, fun _ he => he⟩) hinv hinv₀
    ((Category.assoc _ _ T ▸ hmT).trans (hval hR hL hT).symm)
  exact ((hu.comp_right (deltaUnderlying 1 q).ι).comp_left _).trans h₀

/-- Restriction of an exterior product along a map of bar constructions. -/
theorem IsExterior.comp {S : ((ihom (Δ[1] : SSet.{u})).obj B).Subcomplex}
    {S' : ((ihom (Δ[1] : SSet.{u})).obj E).Subcomplex} {qC : C ⟶ NDelta.{u} 1}
    {q : E ⟶ NDelta.{u} 1} {F : A ⟶ B} {G : A ⟶ C} {β : B ⟶ E} {γ : C ⟶ E}
    {b : pullback (pullback.fst F (S.ι ≫ arrowEnd B 1)) (leftModuleOfFunctor.toAlgebra qC G) ⟶
      pullback (pullback.fst (𝟙 E) (S'.ι ≫ arrowEnd E 1)) (leftModuleOfFunctor.toAlgebra q (𝟙 E))}
    (h₁ : b ≫ pullback.fst _ _ ≫ pullback.snd _ _ ≫ S'.ι =
      pullback.fst _ _ ≫ pullback.snd _ _ ≫ S.ι ≫ (ihom (Δ[1] : SSet.{u})).map β)
    (h₂ : b ≫ pullback.snd _ _ ≫ leftModuleOfFunctor.arrow q (𝟙 E) =
      pullback.snd _ _ ≫ leftModuleOfFunctor.arrow qC G ≫ (ihom (Δ[1] : SSet.{u})).map γ)
    {m : pullback (pullback.fst (𝟙 E) (S'.ι ≫ arrowEnd E 1))
      (leftModuleOfFunctor.toAlgebra q (𝟙 E)) ⟶ (deltaUnderlying 1 q : SSet.{u})}
    (hm : IsExterior S' q q (𝟙 E) (𝟙 E) (𝟙 E) (𝟙 E) m) : IsExterior S qC q F G β γ (b ≫ m) := by
  have hs : b ≫ sides S' q (𝟙 E) (𝟙 E) (𝟙 E) (𝟙 E) = sides S qC F G β γ := by
    have hid : (ihom (Δ[1] : SSet.{u})).map (𝟙 E) = 𝟙 _ := (ihom _).map_id E
    simp only [sides, comp_lift, hid, Category.comp_id, Category.assoc, h₁, h₂]
  have h := AreNaturallyEquivalent.comp_left hm (pullback.map _ _ _ _ b (𝟙 (exteriorSquares q))
    (𝟙 _) ((Category.comp_id _).trans hs.symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm))
  simp only [pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.comp_id,
    Category.assoc] at h
  exact h

/-- Restriction of an exterior product along monoidal functors of both factors. -/
theorem IsExterior.barMap_comp {qB : B ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1}
    {q : E ⟶ NDelta.{u} 1} {F : A ⟶ B} {G : A ⟶ C} {φ : A ⟶ E} {β : B ⟶ E} {γ : C ⟶ E}
    (hβ : IsMonoidalFunctor qB q β) (hγ : IsMonoidalFunctor qC q γ) (hF : F ≫ β = φ ≫ 𝟙 E)
    (hG : G ≫ γ = φ ≫ 𝟙 E) {m : selfBar q ⟶ (deltaUnderlying 1 q : SSet.{u})}
    (hm : IsExterior (selfTensored (reversedMonoidal q)) q q (𝟙 E) (𝟙 E) (𝟙 E) (𝟙 E) m) :
    IsExterior (selfTensored (reversedMonoidal qB)) qC q F G β γ
      (FurtherTheory.barMap φ β γ hβ hγ hF hG ≫ m) := by
  refine IsExterior.comp (barMap_firstEdge hβ hγ hF hG) ?_ hm
  rw [leftModuleOfFunctor.arrow, leftModuleOfFunctor.arrow, Category.assoc]
  exact barMap_lastEdge hβ hγ hF hG

end FurtherTheory.SelfProduct
