/-
The anomaly-free modular object of an anomaly-free modular category.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.BubbleLaws
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Rigidity
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonRelation
import Canon.Lemmas.Semisimple.FiniteSemisimpleOfFamily
import Canon.Lemmas.TensorCat.ModularCat
import Canon.TensorCat.ModularCat

/-!
# The modular object of an anomaly-free modular category

* `ModularObjectOfCategory.exists_isModular_data`: a modular category with square roots `ν s` of
  the products of the Gauss sums of its factors gives a modular object; the bubble with the twist
  acts on a factor `s` by the positive Gauss sum divided by `ν s`.
* `ModularObjectOfCategory.exists_isAnomalyFree_data`: for the cells of an anomaly-free modular
  category in `LinCat^ss_k` there are adjoints and traces for which the data form an anomaly-free
  modular object; both hexagon equations hold.
* `ModularObjectOfCategory.ofModularCat`: the category of a modular category as an object of
  `LinCat^ss_k`.
* `ModularObjectOfCategory.exists_modularObject`: every anomaly-free modular category carries an
  anomaly-free modular object whose two hexagons hold.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits TensorCat
open scoped CategoryTheory.Prod

namespace BordismPresentation

namespace ModularObjectOfCategory

open FinSemisimpleLinCat DeligneSymMonBicat

variable {k : Type w} [Field k] [IsAlgClosed k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A] [BraidedCategory A]
  [RightRigidCategory A]

/-- The cells of a modular category, a square root `ν s` of the product of the Gauss sums of every
factor `s` and suitable adjoints and traces give a modular object which satisfies both hexagon
equations.  Its bubble with the twist acts on a factor by the positive Gauss sum divided by
`ν s`, and it is anomaly-free when `ν` is the positive Gauss sum. -/
theorem exists_isModular_data (K : V.BraidedCells A) {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    (h : TensorCat.IsMultimodular k θ) (ν : UnitFactor A.carrier → k)
    (hν : ∀ s, ν s ^ 2 = s.gaussSum k θ 1 * s.gaussSum k θ (-1)) :
    ∃ (Δ : A ⟶ V.monoidal.tensorObj A A) (cap : A ⟶ V.monoidal.tensorUnit.unit)
      (adjm : K.m.functor ⊣ Δ.functor) (adje : K.e.functor ⊣ cap.functor)
      (tA : LinearTrace k A.carrier) (t₂ : LinearTrace k (V.monoidal.tensorObj A A).carrier)
      (t₁ : LinearTrace k V.monoidal.tensorUnit.unit.carrier),
      (data K θ adjm adje tA t₂ t₁).IsModular ∧
        Bicategory.BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators K.m K.α K.c ∧
        (∀ s : UnitFactor A.carrier,
          (NatTrans.app (show 𝟙 A ⟶ 𝟙 A from
              (data K θ adjm adje tA t₂ t₁).bubble (twistCell θ).hom (𝟙 _))
              (s.subobject : A.carrier) : (s.subobject : A.carrier) ⟶ s.subobject) =
            (s.gaussSum k θ 1 / ν s) • 𝟙 (s.subobject : A.carrier)) ∧
        ((∀ s, ν s = s.gaussSum k θ 1) → (data K θ adjm adje tA t₂ t₁).IsAnomalyFree) := by
  obtain ⟨hmf, hθ, hsimples⟩ := h
  have := hmf
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := A.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := A.carrier)
  have := SimpleClass.finite_of_isFiniteAbelian k A.carrier
  have := Fintype.ofFinite (TensorCat.SimpleClass A.carrier)
  have := IsLocallyFinite.hasKernels k A.carrier
  have := UnitFactor.finite (C := A.carrier) (exists_bicone_simple k _)
  have := Fintype.ofFinite (UnitFactor A.carrier)
  have hs : ∀ s : UnitFactor A.carrier, ∃ _ : Finite s.simples, (s.sMatrix k θ).Nondegenerate :=
    fun s => (hsimples s).2
  have hν' : ∀ s : UnitFactor A.carrier, ν s ^ 2 = FactorScalars.globalDim k θ s := fun s =>
    (hν s).trans (FactorScalars.gauss_mul_gauss k θ s hθ (hs s))
  obtain ⟨Δ, ⟨adjm⟩⟩ := exists_rightAdjoint K.m
  obtain ⟨cap, ⟨adje⟩⟩ := exists_rightAdjoint K.e
  obtain ⟨tA, htA⟩ := RibbonWeights.exists_trace (k := k) (C := A.carrier) θ ν hθ hs hν'
  obtain ⟨t₂, ht₂⟩ := LinearTrace.exists_product V.box tA tA
  obtain ⟨t₁, ht₁⟩ := LinearTrace.exists_unit V
  have hbal : ∀ x y : A, NatTrans.app (twistCell θ).hom (MonoidalCategoryStruct.tensorObj x y) =
      (β_ x y).hom ≫ (β_ y x).hom ≫ MonoidalCategoryStruct.tensorHom
        (NatTrans.app (twistCell θ).hom x) (NatTrans.app (twistCell θ).hom y) :=
    fun x y => hθ.1 x y
  have hmod : (data K θ adjm adje tA t₂ t₁).IsModular :=
    ⟨isRibbon_of_laws K.pentagonLaw K.triangleLaw K.hexagonLaw K.hexagonLaw'
      (K.balanceLaw (twistCell θ) hbal) (K.twistUnitLaw (twistCell θ) hbal)
      (rigidityLaw K θ adjm adje tA t₂ t₁ hθ.1 (RibbonWeights.normalisedScalar k ν) htA ht₂)
      (ribbonLaw K θ adjm adje tA t₂ t₁ hθ)
      (biadjointLaw K θ adjm adje tA t₂ t₁)
      (pivotalityLaw K adjm adje tA t₂ t₁ hθ hs ν hν' htA ht₂ ht₁),
      modularityLaw K adjm adje tA t₂ t₁ hθ hs ν hν' htA ht₂ ht₁⟩
  refine ⟨Δ, cap, adjm, adje, tA, t₂, t₁, hmod, K.hexagonLaw', fun s => ?_, fun hν₁ =>
    ⟨hmod, anomaly_eq_id K adjm adje tA t₂ t₁ hθ hs ν hν' htA ht₂ hν₁⟩⟩
  rw [← cellScalar_bubble_twist K adjm tA t₂ hθ hs ν hν' htA ht₂ s]
  exact app_subobject (bubbleCell K adjm tA t₂ (twistCell θ).hom (𝟙 (𝟙 A))) s

/-- The cells of an anomaly-free modular category and suitable adjoints and traces give an
anomaly-free modular object which satisfies both hexagon equations. -/
theorem exists_isAnomalyFree_data (K : V.BraidedCells A) {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    (h : TensorCat.IsAnomalyFree k θ) :
    ∃ (Δ : A ⟶ V.monoidal.tensorObj A A) (cap : A ⟶ V.monoidal.tensorUnit.unit)
      (adjm : K.m.functor ⊣ Δ.functor) (adje : K.e.functor ⊣ cap.functor)
      (tA : LinearTrace k A.carrier) (t₂ : LinearTrace k (V.monoidal.tensorObj A A).carrier)
      (t₁ : LinearTrace k V.monoidal.tensorUnit.unit.carrier),
      (data K θ adjm adje tA t₂ t₁).IsAnomalyFree ∧
        Bicategory.BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators K.m K.α K.c := by
  obtain ⟨Δ, cap, adjm, adje, tA, t₂, t₁, -, hH, -, hano⟩ :=
    exists_isModular_data K h.1 (fun s => s.gaussSum k θ 1)
      fun s => by rw [← h.2 s, sq]
  exact ⟨Δ, cap, adjm, adje, tA, t₂, t₁, hano fun _ => rfl, hH⟩

omit [MonoidalCategory A] [BraidedCategory A] [RightRigidCategory A] in
/-- The category of a modular category is finite semisimple with finite-dimensional morphism
spaces. -/
theorem isFiniteSemisimple_modularCat (C : ModularCat.{w, v, u} k) :
    Linear.HomFinite k C.carrier ∧ IsFiniteSemisimpleCategory C.carrier k := by
  have := C.isMultifusion
  have := SimpleClass.finite_of_isFiniteAbelian k C.carrier
  have := IsLocallyFinite.hasFiniteBiproducts k C.carrier
  have := IsLocallyFinite.hasKernels k C.carrier
  have hfin := fun X Y : C.carrier => IsLocallyFinite.finite_hom (k := k) X Y
  exact ⟨⟨hfin⟩, isFiniteSemisimpleCategory_of_family hfin TensorCat.SimpleClass.homOrthogonal_out
    TensorCat.SimpleClass.id_out_ne_zero
    (fun i f => IsLocallyFinite.exists_eq_smul_id_of_simple k i.out inferInstance f)
    fun X => nonempty_decomposition_out k (C := C.carrier) X⟩

/-- The category of a modular category as an object of `LinCat^ss_k`. -/
noncomputable def ofModularCat (C : ModularCat.{w, v, u} k) : FinSemisimpleLinCat.{w, v, u} k where
  carrier := C.carrier
  homFinite := (isFiniteSemisimple_modularCat C).1
  finiteSemisimple := (isFiniteSemisimple_modularCat C).2

omit [MonoidalCategory A] [BraidedCategory A] [RightRigidCategory A] in
/-- An anomaly-free modular category carries, for every Deligne structure, cells and an
anomaly-free modular object with their product, unit and twist; both hexagon equations hold. -/
theorem exists_modularObject (V : DeligneSymMonBicat.{w, v, u} k) (C : ModularCat.{w, v, u} k)
    (h : TensorCat.IsAnomalyFree k C.twist) :
    letI : MonoidalCategory (ofModularCat C).carrier := C.monoidalCategory
    letI : BraidedCategory (ofModularCat C).carrier := C.braidedCategory
    ∃ (K : V.BraidedCells (ofModularCat C)) (D : Bicategory.ModularObjectData V.toSymMonBicat),
      D.IsAnomalyFree ∧
        Bicategory.BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators D.mul D.assoc
          D.braid ∧
        ∃ (Δ : ofModularCat C ⟶ V.monoidal.tensorObj (ofModularCat C) (ofModularCat C))
          (cap : ofModularCat C ⟶ V.monoidal.tensorUnit.unit)
          (adjm : K.m.functor ⊣ Δ.functor) (adje : K.e.functor ⊣ cap.functor)
          (tA : LinearTrace k (ofModularCat C).carrier)
          (t₂ : LinearTrace k
            (V.monoidal.tensorObj (ofModularCat C) (ofModularCat C)).carrier)
          (t₁ : LinearTrace k V.monoidal.tensorUnit.unit.carrier),
          D = data K C.twist adjm adje tA t₂ t₁ := by
  let _ : MonoidalCategory (ofModularCat C).carrier := C.monoidalCategory
  let _ : BraidedCategory (ofModularCat C).carrier := C.braidedCategory
  let _ : RightRigidCategory (ofModularCat C).carrier := C.rightRigidCategory
  have := C.isMultifusion
  have hp : MonoidalPreadditive (ofModularCat C).carrier :=
    IsMultitensor.monoidalPreadditiveB (k := k) (C := C.carrier)
  have hl : MonoidalLinear k (ofModularCat C).carrier :=
    IsMultitensor.monoidalLinear (k := k) (C := C.carrier)
  obtain ⟨K⟩ := nonempty_braidedCells V (ofModularCat C)
  obtain ⟨Δ, cap, adjm, adje, tA, t₂, t₁, hD, hH⟩ :=
    exists_isAnomalyFree_data (A := ofModularCat C) K h
  exact ⟨K, _, hD, hH, Δ, cap, adjm, adje, tA, t₂, t₁, rfl⟩

end ModularObjectOfCategory

end BordismPresentation
