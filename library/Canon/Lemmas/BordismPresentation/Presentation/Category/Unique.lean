/-
A modular object is determined by its balanced pseudomonoid and the composite `μ† ≫ μ`.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Category.Daggers
import Canon.Lemmas.BordismPresentation.Presentation.Category.Modular
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# Modular objects over one balanced pseudomonoid

* `CategoryOfModularObject.exists_iso_of_isModular`: two modular objects of `LinCat^ss_k` with the
  same object, product, unit, coherence cells and twist, and the same composite `μ† ≫ μ`, whose
  second hexagon holds, have isomorphic adjoints, compatibly with the cells of the adjunctions.
* `CategoryOfModularObject.exists_iso_of_isAnomalyFree`: two anomaly-free modular objects of
  `LinCat^ss_k` with the same object, product, unit, coherence cells and twist, whose second
  hexagon holds, have isomorphic adjoints, compatibly with all eight cells of the adjunctions.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace BordismPresentation

namespace CategoryOfModularObject

open FinSemisimpleLinCat DeligneSymMonBicat LinearTrace ModularObjectOfCategory FactorScalars

variable {k : Type w} [Field k] [IsAlgClosed k]

/-- Two modular objects over one balanced pseudomonoid whose second hexagon holds and whose
composites `μ† ≫ μ` agree have isomorphic adjoints, compatibly with the cells of the adjunctions. -/
theorem exists_iso_of_isModular (V : DeligneSymMonBicat.{w, v, u} k)
    (D : ModularObjectData V.toSymMonBicat) (hD : D.IsModular)
    (hH : BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators D.mul D.assoc D.braid)
    (comul : D.obj ⟶ V.toSymMonBicat.monoidal.tensorObj D.obj D.obj)
    (counit : D.obj ⟶ V.toSymMonBicat.monoidal.tensorUnit.unit)
    (eta : 𝟙 (V.toSymMonBicat.monoidal.tensorObj D.obj D.obj) ⟶ D.mul ≫ comul)
    (epsilon : comul ≫ D.mul ⟶ 𝟙 D.obj)
    (etaDagger : D.mul ≫ comul ⟶ 𝟙 (V.toSymMonBicat.monoidal.tensorObj D.obj D.obj))
    (epsilonDagger : 𝟙 D.obj ⟶ comul ≫ D.mul)
    (nu : 𝟙 V.toSymMonBicat.monoidal.tensorUnit.unit ⟶ D.unit ≫ counit)
    (mu : counit ≫ D.unit ⟶ 𝟙 D.obj)
    (nuDagger : D.unit ≫ counit ⟶ 𝟙 V.toSymMonBicat.monoidal.tensorUnit.unit)
    (muDagger : 𝟙 D.obj ⟶ counit ≫ D.unit)
    (hD' : ({ D with
        comul := comul, counit := counit, eta := eta, epsilon := epsilon,
        etaDagger := etaDagger, epsilonDagger := epsilonDagger, nu := nu, mu := mu,
        nuDagger := nuDagger, muDagger := muDagger } :
          ModularObjectData V.toSymMonBicat).IsModular)
    (hu : muDagger ≫ mu = D.muDagger ≫ D.mu) :
    ∃ (δ : D.comul ≅ comul) (γ : D.counit ≅ counit),
      (D.eta ≫ D.mul ◁ δ.hom = eta ∧ δ.hom ▷ D.mul ≫ epsilon = D.epsilon ∧
        D.epsilonDagger ≫ δ.hom ▷ D.mul = epsilonDagger ∧
        D.mul ◁ δ.hom ≫ etaDagger = D.etaDagger) ∧
      D.nu ≫ D.unit ◁ γ.hom = nu ∧ γ.hom ▷ D.unit ≫ mu = D.mu ∧
        D.muDagger ≫ γ.hom ▷ D.unit = muDagger ∧
        D.unit ◁ γ.hom ≫ nuDagger = D.nuDagger := by
  obtain ⟨i, j, hR, θ, hθ, -, hE, -, -⟩ := exists_isMultimodular_category V D hD hH
  let A : FinSemisimpleLinCat.{w, v, u} k := D.obj
  let _ : MonoidalCategory A.carrier := i
  let _ : BraidedCategory A.carrier := j
  let _ : RightRigidCategory A.carrier := hR
  have := hθ.1
  have := monoidalPreadditive (A := A) hE
  have := monoidalLinear (A := A) hE
  have := TensorCat.SimpleClass.finite_of_isFiniteAbelian k A.carrier
  have := Fintype.ofFinite (TensorCat.SimpleClass A.carrier)
  obtain ⟨hrbn, -⟩ := hD
  obtain ⟨hrbn', -⟩ := hD'
  have hrig := rigidityLaw_of_isRibbon hrbn
  have hrig' := rigidityLaw_of_isRibbon hrbn'
  have hpiv := pivotalityLaw_of_isRibbon hrbn
  have hpiv' := pivotalityLaw_of_isRibbon hrbn'
  have hbi := biadjointLaw_of_isRibbon hrbn
  have hbi' := biadjointLaw_of_isRibbon hrbn'
  obtain ⟨⟨hl₁, hr₁⟩, ⟨hl₂, hr₂⟩, ⟨hl₃, hr₃⟩, hl₄, hr₄⟩ := hbi
  obtain ⟨⟨hl₁', hr₁'⟩, ⟨hl₂', hr₂'⟩, ⟨hl₃', hr₃'⟩, hl₄', hr₄'⟩ := hbi'
  let K : V.BraidedCells A := cells hE
  let Δ : A ⟶ V.monoidal.tensorObj A A := D.comul
  let cap : A ⟶ V.monoidal.tensorUnit.unit := D.counit
  let Δ' : A ⟶ V.monoidal.tensorObj A A := comul
  let cap' : A ⟶ V.monoidal.tensorUnit.unit := counit
  let adjm : K.m.functor ⊣ Δ.functor := adjunctionFunctor D.eta D.epsilon hl₁ hr₁
  let adje : K.e.functor ⊣ cap.functor := adjunctionFunctor D.nu D.mu hl₂ hr₂
  let adjd : Δ.functor ⊣ K.m.functor :=
    adjunctionFunctor D.epsilonDagger D.etaDagger hl₃ hr₃
  let adjc : cap.functor ⊣ K.e.functor := adjunctionFunctor D.muDagger D.nuDagger hl₄ hr₄
  let adjm' : K.m.functor ⊣ Δ'.functor := adjunctionFunctor eta epsilon hl₁' hr₁'
  let adje' : K.e.functor ⊣ cap'.functor := adjunctionFunctor nu mu hl₂' hr₂'
  let adjd' : Δ'.functor ⊣ K.m.functor := adjunctionFunctor epsilonDagger etaDagger hl₃' hr₃'
  let adjc' : cap'.functor ⊣ K.e.functor := adjunctionFunctor muDagger nuDagger hl₄' hr₄'
  have hribbon : TensorCat.IsRibbon (C := A.carrier) θ := hθ.2.1
  let w : 𝟙 A ⟶ 𝟙 A := ofNatTrans (F := 𝟙 A) (G := cap ≫ K.e) adjc.unit ≫
    ofNatTrans (F := cap ≫ K.e) (G := 𝟙 A) adje.counit
  let w' : 𝟙 A ⟶ 𝟙 A := ofNatTrans (F := 𝟙 A) (G := cap' ≫ K.e) adjc'.unit ≫
    ofNatTrans (F := cap' ≫ K.e) (G := 𝟙 A) adje'.counit
  have hw := fun i hi => cellScalar_unit_comp_counit_eq_zero K adje adjc (i := i) hi
  have hw' := fun i hi => cellScalar_unit_comp_counit_eq_zero K adje' adjc' (i := i) hi
  have hσ : ∀ i, cellScalar w i = cellScalar w' i := fun i =>
    congrArg (fun x : 𝟙 A ⟶ 𝟙 A => cellScalar x i)
      (show w = w' from (show (D.muDagger ≫ D.mu) = muDagger ≫ mu from hu.symm))
  have hd := rightAdjointUniq_mul_comp_counit K adjm adjd adjm' adjd' hribbon hrig.1.1 hrig'.1.1
    hw hw' hpiv.1 hpiv'.1 fun s => hσ (unitClass s)
  have hc := unit_comp_map_rightAdjointUniq_unit K adje adjc adje' adjc' hσ
  refine ⟨Hom.isoMk (F := Δ) (G := Δ') (adjm.rightAdjointUniq adjm'),
    Hom.isoMk (F := cap) (G := cap') (adje.rightAdjointUniq adje'), ⟨?_, ?_, ?_, ?_⟩, ?_,
      ?_, ?_, ?_⟩
  · exact hom₂_ext fun X => Adjunction.unit_rightAdjointUniq_hom_app adjm adjm' X
  · exact hom₂_ext fun X => Adjunction.rightAdjointUniq_hom_app_counit adjm adjm' X
  · exact hom₂_ext fun X => unit_comp_map_rightAdjointUniq adjm adjd adjm' adjd' hd X
  · exact hom₂_ext fun X => hd X
  · exact hom₂_ext fun X => Adjunction.unit_rightAdjointUniq_hom_app adje adje' X
  · exact hom₂_ext fun X => Adjunction.rightAdjointUniq_hom_app_counit adje adje' X
  · exact hom₂_ext fun X => hc X
  · exact hom₂_ext fun X => rightAdjointUniq_comp_counit_of_unit adje adjc adje' adjc' hc X


/-- Two anomaly-free modular objects over one balanced pseudomonoid whose second hexagon holds
have isomorphic adjoints, compatibly with the cells of the adjunctions. -/
theorem exists_iso_of_isAnomalyFree (V : DeligneSymMonBicat.{w, v, u} k)
    (D : ModularObjectData V.toSymMonBicat) (hD : D.IsAnomalyFree)
    (hH : BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators D.mul D.assoc D.braid)
    (comul : D.obj ⟶ V.toSymMonBicat.monoidal.tensorObj D.obj D.obj)
    (counit : D.obj ⟶ V.toSymMonBicat.monoidal.tensorUnit.unit)
    (eta : 𝟙 (V.toSymMonBicat.monoidal.tensorObj D.obj D.obj) ⟶ D.mul ≫ comul)
    (epsilon : comul ≫ D.mul ⟶ 𝟙 D.obj)
    (etaDagger : D.mul ≫ comul ⟶ 𝟙 (V.toSymMonBicat.monoidal.tensorObj D.obj D.obj))
    (epsilonDagger : 𝟙 D.obj ⟶ comul ≫ D.mul)
    (nu : 𝟙 V.toSymMonBicat.monoidal.tensorUnit.unit ⟶ D.unit ≫ counit)
    (mu : counit ≫ D.unit ⟶ 𝟙 D.obj)
    (nuDagger : D.unit ≫ counit ⟶ 𝟙 V.toSymMonBicat.monoidal.tensorUnit.unit)
    (muDagger : 𝟙 D.obj ⟶ counit ≫ D.unit)
    (hD' : ({ D with
        comul := comul, counit := counit, eta := eta, epsilon := epsilon,
        etaDagger := etaDagger, epsilonDagger := epsilonDagger, nu := nu, mu := mu,
        nuDagger := nuDagger, muDagger := muDagger } :
          ModularObjectData V.toSymMonBicat).IsAnomalyFree) :
    ∃ (δ : D.comul ≅ comul) (γ : D.counit ≅ counit),
      (D.eta ≫ D.mul ◁ δ.hom = eta ∧ δ.hom ▷ D.mul ≫ epsilon = D.epsilon ∧
        D.epsilonDagger ≫ δ.hom ▷ D.mul = epsilonDagger ∧
        D.mul ◁ δ.hom ≫ etaDagger = D.etaDagger) ∧
      D.nu ≫ D.unit ◁ γ.hom = nu ∧ γ.hom ▷ D.unit ≫ mu = D.mu ∧
        D.muDagger ≫ γ.hom ▷ D.unit = muDagger ∧
        D.unit ◁ γ.hom ≫ nuDagger = D.nuDagger := by
  obtain ⟨i, j, hR, θ, hθ, hθD, hE, -, -⟩ := exists_isMultimodular_category V D hD.1 hH
  refine exists_iso_of_isModular V D hD.1 hH comul counit eta epsilon etaDagger epsilonDagger nu mu
    nuDagger muDagger hD'.1 ?_
  let A : FinSemisimpleLinCat.{w, v, u} k := D.obj
  let _ : MonoidalCategory A.carrier := i
  let _ : BraidedCategory A.carrier := j
  let _ : RightRigidCategory A.carrier := hR
  have := hθ.1
  have := monoidalPreadditive (A := A) hE
  have := monoidalLinear (A := A) hE
  have := TensorCat.SimpleClass.finite_of_isFiniteAbelian k A.carrier
  have := Fintype.ofFinite (TensorCat.SimpleClass A.carrier)
  obtain ⟨⟨hrbn, -⟩, hano⟩ := hD
  obtain ⟨⟨hrbn', -⟩, hano'⟩ := hD'
  obtain ⟨⟨hl₁, hr₁⟩, ⟨hl₂, hr₂⟩, ⟨hl₃, hr₃⟩, hl₄, hr₄⟩ := biadjointLaw_of_isRibbon hrbn
  obtain ⟨⟨hl₁', hr₁'⟩, ⟨hl₂', hr₂'⟩, ⟨hl₃', hr₃'⟩, hl₄', hr₄'⟩ :=
    biadjointLaw_of_isRibbon hrbn'
  let K : V.BraidedCells A := cells hE
  let Δ : A ⟶ V.monoidal.tensorObj A A := D.comul
  let cap : A ⟶ V.monoidal.tensorUnit.unit := D.counit
  let Δ' : A ⟶ V.monoidal.tensorObj A A := comul
  let cap' : A ⟶ V.monoidal.tensorUnit.unit := counit
  let adjm : K.m.functor ⊣ Δ.functor := adjunctionFunctor D.eta D.epsilon hl₁ hr₁
  let adje : K.e.functor ⊣ cap.functor := adjunctionFunctor D.nu D.mu hl₂ hr₂
  let adjd : Δ.functor ⊣ K.m.functor :=
    adjunctionFunctor D.epsilonDagger D.etaDagger hl₃ hr₃
  let adjc : cap.functor ⊣ K.e.functor := adjunctionFunctor D.muDagger D.nuDagger hl₄ hr₄
  let adjm' : K.m.functor ⊣ Δ'.functor := adjunctionFunctor eta epsilon hl₁' hr₁'
  let adje' : K.e.functor ⊣ cap'.functor := adjunctionFunctor nu mu hl₂' hr₂'
  let adjd' : Δ'.functor ⊣ K.m.functor := adjunctionFunctor epsilonDagger etaDagger hl₃' hr₃'
  let adjc' : cap'.functor ⊣ K.e.functor := adjunctionFunctor muDagger nuDagger hl₄' hr₄'
  let w : 𝟙 A ⟶ 𝟙 A := D.muDagger ≫ D.mu
  let w' : 𝟙 A ⟶ 𝟙 A := muDagger ≫ mu
  have hw := fun i hi => cellScalar_unit_comp_counit_eq_zero K adje adjc (i := i) hi
  have hw' := fun i hi => cellScalar_unit_comp_counit_eq_zero K adje' adjc' (i := i) hi
  have hribbon : TensorCat.IsRibbon (C := A.carrier) θ := hθ.2.1
  -- the values at the factors are the Gauss sums
  have hσ : ∀ s : TensorCat.UnitFactor A.carrier,
      cellScalar w (unitClass s) = cellScalar w' (unitClass s) := fun s =>
    (gaussSum_eq_cellScalar K adjm adjd (rigidityLaw_of_isRibbon hrbn).1.1 hribbon hw
      (pivotalityLaw_of_isRibbon hrbn).1 s
      (hθD.symm ▸ cellScalar_unitClass_of_anomaly K adje _ hano s)).symm.trans
    (gaussSum_eq_cellScalar K adjm' adjd' (rigidityLaw_of_isRibbon hrbn').1.1 hribbon hw'
      (pivotalityLaw_of_isRibbon hrbn').1 s
      (hθD.symm ▸ cellScalar_unitClass_of_anomaly K adje' _ hano' s))
  have hgen : GeneratesSummands fun i : TensorCat.SimpleClass A.carrier => i.out := fun x => by
    obtain ⟨d⟩ := TensorCat.nonempty_decomposition_out k (C := A.carrier) x
    exact ⟨d.n, d.idx, d.π, d.ι, d.total⟩
  refine (hgen.natTrans_ext (F := 𝟭 A.carrier) (F' := 𝟭 A.carrier) (η := w') (θ := w)
    fun i => ?_ : w' = w)
  have hi : cellScalar w i = cellScalar w' i := by
    by_cases h0 : Module.finrank k (i.out ⟶ MonoidalCategoryStruct.tensorUnit A.carrier) = 0
    · exact (hw i h0).trans (hw' i h0).symm
    · obtain ⟨s, rfl⟩ := exists_eq_unitClass k h0
      exact hσ s
  exact (app_out w' i).trans ((congrArg (· • 𝟙 i.out) hi.symm).trans (app_out w i).symm)

end CategoryOfModularObject

end BordismPresentation
