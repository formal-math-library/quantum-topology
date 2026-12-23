/-
Modular objects of linear categories and modular categories with roots of the anomaly.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Category.Modular
import Canon.Lemmas.BordismPresentation.Presentation.Classification.BraidedFunctor
import Canon.Lemmas.BordismPresentation.Presentation.ModularModel
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Assembly
import Canon.Lemmas.DelignePseudomonoid.BraidedEquivalence
import Canon.Lemmas.TensorCat.Equivalence.Modular

/-!
# The rooted category of a modular object

A modular object of `LinCat^ss_k` makes a modular category of its object, and its bubble with the
twist acts on every factor by a square root of the anomaly of the factor.

* `Signature.IsRootedCategoryOfData`: a modular category with roots of the anomaly is that of
  given data.
* `Signature.exists_rootedCat_of_data`: a modular object with both hexagons has one.
* `Signature.isEquivalent_of_isRootedCategoryOfData`: any two of them are equivalent.
* `Signature.exists_data_of_rootedCat`: every modular category with roots is that of a modular
  object with both hexagons.
-/

universe uC w v u

open CategoryTheory Bicategory TensorCat

noncomputable section

namespace BordismPresentation.Signature

open FinSemisimpleLinCat DeligneSymMonBicat

variable {k : Type} [Field k] [IsAlgClosed k] {k' : Type v} [Field k'] [IsAlgClosed k']

/-- The modular category with roots `P` is made of the data `D`: a braided equivalence onto the
object of the data takes the twist to the twist of the data and every factor `s` to an object on
which the bubble with the twist acts by the root of `s`. -/
def IsRootedCategoryOfData (V : DeligneSymMonBicat.{0, 0, uC} k)
    (D : ModularObjectData V.toSymMonBicat) (P : AnomalyRootedModularCat.{0, 0, uC} k) : Prop :=
  let A : FinSemisimpleLinCat.{0, 0, uC} k := D.obj
  ∃ (E : P.carrier ≌ A.carrier) (_ : E.functor.Additive) (_ : E.functor.Linear k),
    V.IsBraidedEquivalenceOf D.mul D.unit D.assoc D.leftUnit D.rightUnit D.braid E ∧
      (∀ X, E.functor.map (P.twist.hom.app X) =
        (appIso (C := A) (D := A) D.twist (E.functor.obj X)).hom) ∧
      ∀ s : UnitFactor P.carrier,
        (NatTrans.app (show 𝟙 A ⟶ 𝟙 A from D.bubble D.twist.hom (𝟙 _))
            (E.functor.obj (s.subobject : P.carrier)) :
          E.functor.obj (s.subobject : P.carrier) ⟶ E.functor.obj (s.subobject : P.carrier)) =
          P.root s • 𝟙 (E.functor.obj (s.subobject : P.carrier))

/-- A modular object with both hexagons has a modular category with roots of the anomaly. -/
theorem exists_rootedCat_of_data (V : DeligneSymMonBicat.{0, 0, uC} k)
    (D : ModularObjectData V.toSymMonBicat) (hD : D.IsModular)
    (hH : BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators D.mul D.assoc D.braid) :
    ∃ P : AnomalyRootedModularCat.{0, 0, uC} k, IsRootedCategoryOfData V D P := by
  let A : FinSemisimpleLinCat.{0, 0, uC} k := D.obj
  obtain ⟨i, j, hR, θ, hθ, hθD, hE, -, hroot⟩ :=
    CategoryOfModularObject.exists_isMultimodular_category V D hD hH
  choose a happ hsq hloop hano using hroot
  exact ⟨{ carrier := A.carrier, twist := θ, isMultimodular := hθ, root := a, root_sq := hsq },
    CategoryTheory.Equivalence.refl, inferInstanceAs (𝟭 A.carrier).Additive,
    inferInstanceAs ((𝟭 A.carrier).Linear k), hE, fun X => hθD ▸ rfl, happ⟩

/-- Two modular categories with roots made of the same data are equivalent. -/
theorem isEquivalent_of_isRootedCategoryOfData (V : DeligneSymMonBicat.{0, 0, uC} k)
    {D : ModularObjectData V.toSymMonBicat} (hD : D.IsModular)
    (hH : BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators D.mul D.assoc D.braid)
    {P P' : AnomalyRootedModularCat.{0, 0, uC} k} (hP : IsRootedCategoryOfData V D P)
    (hP' : IsRootedCategoryOfData V D P') : P.IsEquivalent P' := by
  let A : FinSemisimpleLinCat.{0, 0, uC} k := D.obj
  obtain ⟨(i : MonoidalCategory A.carrier), (j : BraidedCategory A.carrier),
    (hR : RightRigidCategory A.carrier), (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier), -, hθD,
    (hA : V.IsBraidedEquivalenceOf D.mul D.unit D.assoc D.leftUnit D.rightUnit D.braid
      (CategoryTheory.Equivalence.refl (C := A.carrier))), -⟩ :=
    CategoryOfModularObject.exists_isMultimodular_category V D hD hH
  obtain ⟨(E : P.carrier ≌ A.carrier), (hadd : E.functor.Additive),
    (hlin : E.functor.Linear k), hE, ht, hr⟩ := hP
  obtain ⟨(E' : P'.carrier ≌ A.carrier), (hadd' : E'.functor.Additive),
    (hlin' : E'.functor.Linear k), hE', ht', hr'⟩ := hP'
  obtain ⟨hB⟩ := Classification.nonempty_braided_functor V (A := A) hA hE
  obtain ⟨hB'⟩ := Classification.nonempty_braided_functor V (A := A) hA hE'
  let _ := inverseBraided E'
  have hT : PreservesTwist E.functor P.twist θ := fun X => (ht X).trans (hθD ▸ rfl)
  have hT' : PreservesTwist E'.functor P'.twist θ := fun X => (ht' X).trans (hθD ▸ rfl)
  refine ⟨E.functor ⋙ E'.inverse, inferInstance,
    (IsTensorFunctor.of_isEquivalence E.functor).comp
      (IsTensorFunctor.of_isEquivalence E'.inverse),
    inferInstance, PreservesTwist.comp hT (PreservesTwist.inverse E' hT'), fun s s' ⟨f⟩ => ?_⟩
  let e : E.functor.obj (s.subobject : P.carrier) ≅ E'.functor.obj (s'.subobject : P'.carrier) :=
    (E'.counitIso.app _).symm ≪≫ E'.functor.mapIso f
  have hne : 𝟙 (E'.functor.obj (s'.subobject : P'.carrier)) ≠ 0 := fun h0 => by
    have := s'.simple
    refine id_nonzero (s'.subobject : P'.carrier) (E'.functor.map_injective ?_)
    rw [E'.functor.map_id, Functor.map_zero, h0]
  refine TensorCat.smul_id_injective k hne ?_
  dsimp only
  rw [← hr' s', ← cancel_epi e.hom]
  refine Eq.trans ?_ (NatTrans.naturality
    (show 𝟙 A ⟶ 𝟙 A from D.bubble D.twist.hom (𝟙 _)) e.hom).symm
  rw [hr s]
  simp

/-- A modular category with roots of the anomaly, as an object of `LinCat^ss_k`, has cells and a
modular object with both hexagons whose bubble with the twist acts on every factor by its root. -/
theorem exists_isModular_data_of_root {V : DeligneSymMonBicat.{v, v, u} k'}
    {A : FinSemisimpleLinCat.{v, v, u} k'} [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier] [RightRigidCategory A.carrier] (K : V.BraidedCells A)
    {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} (h : IsMultimodular k' θ) (a : UnitFactor A.carrier → k')
    (ha : ∀ s, a s ^ 2 = s.anomaly k' θ) :
    ∃ (Δ : A ⟶ V.monoidal.tensorObj A A) (cap : A ⟶ V.monoidal.tensorUnit.unit)
      (adjm : K.m.functor ⊣ Δ.functor) (adje : K.e.functor ⊣ cap.functor)
      (tA : LinearTrace k' A.carrier) (t₂ : LinearTrace k' (V.monoidal.tensorObj A A).carrier)
      (t₁ : LinearTrace k' V.monoidal.tensorUnit.unit.carrier),
      (ModularObjectOfCategory.data K θ adjm adje tA t₂ t₁).IsModular ∧
        BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators K.m K.α K.c ∧
        ∀ s : UnitFactor A.carrier,
          (NatTrans.app (show 𝟙 A ⟶ 𝟙 A from (ModularObjectOfCategory.data K θ adjm adje tA t₂
              t₁).bubble (twistCell θ).hom (𝟙 _)) (s.subobject : A.carrier) :
            (s.subobject : A.carrier) ⟶ s.subobject) = a s • 𝟙 (s.subobject : A.carrier) := by
  have := h.1
  have := TensorCat.SimpleClass.finite_of_isFiniteAbelian k' A.carrier
  have := Fintype.ofFinite (TensorCat.SimpleClass A.carrier)
  have hg : ∀ s : UnitFactor A.carrier,
      s.gaussSum k' θ 1 ≠ 0 ∧ s.gaussSum k' θ (-1) ≠ 0 ∧ a s ≠ 0 := fun s => by
    have hp : s.gaussSum k' θ 1 * s.gaussSum k' θ (-1) ≠ 0 :=
      (FactorScalars.gauss_mul_gauss k' θ s h.2.1 (h.2.2 s).2).trans_ne
        (FactorScalars.globalDim_ne_zero k' θ s h.2.1 (h.2.2 s).2)
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hp
    refine ⟨h1, h2, fun h0 => ?_⟩
    have := ha s
    rw [h0, zero_pow two_ne_zero] at this
    exact div_ne_zero h1 h2 this.symm
  obtain ⟨Δ, cap, adjm, adje, tA, t₂, t₁, hD, hH, happ, -⟩ :=
    ModularObjectOfCategory.exists_isModular_data K h
      (fun s => s.gaussSum k' θ 1 / a s) fun s => by
        rw [div_pow, ha s, UnitFactor.anomaly]
        field_simp [(hg s).1, (hg s).2.1]
  refine ⟨Δ, cap, adjm, adje, tA, t₂, t₁, hD, hH, fun s => (happ s).trans ?_⟩
  rw [show s.gaussSum k' θ 1 / (s.gaussSum k' θ 1 / a s) = a s by
    field_simp [(hg s).1, (hg s).2.2]]

/-- Every modular category with roots of the anomaly is that of a modular object with both
hexagons, on the category itself. -/
theorem exists_data_of_rootedCat (V : DeligneSymMonBicat.{0, 0, uC} k)
    (P : AnomalyRootedModularCat.{0, 0, uC} k) :
    ∃ D : ModularObjectData V.toSymMonBicat, D.IsModular ∧
      BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators D.mul D.assoc D.braid ∧
      IsRootedCategoryOfData V D P := by
  let A := ModularObjectOfCategory.ofModularCat P.toModularCat
  let _ : MonoidalCategory A.carrier := P.monoidalCategory
  let _ : BraidedCategory A.carrier := P.braidedCategory
  let _ : RightRigidCategory A.carrier := P.rightRigidCategory
  have hmf : IsMultifusion k A.carrier := P.isMultimodular.1
  have : MonoidalPreadditive A.carrier := IsMultitensor.monoidalPreadditiveB (k := k)
  have : MonoidalLinear k A.carrier := IsMultitensor.monoidalLinear (k := k)
  obtain ⟨K⟩ := nonempty_braidedCells V A
  obtain ⟨Δ, cap, adjm, adje, tA, t₂, t₁, hD, hH, happ⟩ :=
    exists_isModular_data_of_root (A := A) K (θ := P.twist) P.isMultimodular P.root P.root_sq
  exact ⟨_, hD, hH, CategoryTheory.Equivalence.refl, inferInstanceAs (𝟭 A.carrier).Additive,
    inferInstanceAs ((𝟭 A.carrier).Linear k), K.isBraidedEquivalenceOf_refl, fun _ => rfl,
    fun s => happ s⟩

/-- Every modular category with roots of the anomaly is that of a model of the braided presentation
whose second hexagon holds. -/
theorem exists_model_of_rootedCat (V : DeligneSymMonBicat.{0, 0, uC} k)
    (P : AnomalyRootedModularCat.{0, 0, uC} k) :
    ∃ φ : braidedPresentation.{0}.Model V.toSymMonBicat,
      BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators φ.braidedData.mul
          φ.braidedData.assoc φ.braidedData.braid ∧
        IsRootedCategoryOfData V φ.braidedData P := by
  obtain ⟨D, hD, hH, hP⟩ := exists_data_of_rootedCat V P
  have e : (modularModelOfData D hD).braidedData = D := by
    cases D
    rfl
  exact ⟨modularModelOfData D hD, by rw [e]; exact hH, e.symm ▸ hP⟩

end BordismPresentation.Signature
