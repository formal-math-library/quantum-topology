/-
Pivotality, Modularity and Anomaly-freeness of the modular object of a category.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Data
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.ProductTrace
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonWeights

/-!
# The relations between bubbles

In the modular object of a modular category, with the trace normalised by square roots `ν` of the
dimensions of its factors, a bubble acts on a simple object by the sum of the weights of the pairs
of simple objects below it, so Pivotality, Modularity and the anomaly are identities of weights.

* `ModularObjectOfCategory.tr_bubble_out`: the value of a bubble at a simple object.
* `ModularObjectOfCategory.pivotalityLaw`, `ModularObjectOfCategory.modularityLaw`,
  `ModularObjectOfCategory.anomaly_eq_id`.
* `ModularObjectOfCategory.cellScalar_bubble_twist`: on a factor `s` the anomaly is the positive
  Gauss sum divided by `ν s`.
-/

universe w v u

open CategoryTheory Bicategory Module TensorCat
open scoped CategoryTheory.Prod

namespace BordismPresentation

namespace ModularObjectOfCategory

open FinSemisimpleLinCat DeligneSymMonBicat LinearTrace RibbonWeights FactorScalars

variable {k : Type w} [Field k]

/-- The morphisms out of an image under a left adjoint are as many as those into the image under
the right adjoint. -/
theorem finrank_adjunction {C D : FinSemisimpleLinCat.{w, v, u} k} {F : C ⟶ D} {R : D ⟶ C}
    (adj : F.functor ⊣ R.functor) (x : C) (y : D) :
    finrank k (F.functor.obj x ⟶ y) = finrank k (x ⟶ R.functor.obj y) :=
  LinearEquiv.finrank_eq
    { adj.homEquiv x y with
      map_add' := fun f g => by simp [Adjunction.homEquiv_unit]
      map_smul' := fun c f => by simp [Adjunction.homEquiv_unit] }

variable [IsAlgClosed k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A] [BraidedCategory A]
  [RightRigidCategory A] [IsMultifusion k A.carrier] [Fintype (TensorCat.SimpleClass A.carrier)]
  [Fintype (UnitFactor A.carrier)] (K : V.BraidedCells A) {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
  {Δ : A ⟶ V.monoidal.tensorObj A A} {cap : A ⟶ V.monoidal.tensorUnit.unit}
  (adjm : K.m.functor ⊣ Δ.functor) (adje : K.e.functor ⊣ cap.functor)
  (tA : LinearTrace k A.carrier) (t₂ : LinearTrace k (V.monoidal.tensorObj A A).carrier)
  (t₁ : LinearTrace k V.monoidal.tensorUnit.unit.carrier) (hθ : IsRibbon θ)
  (hs : ∀ s : UnitFactor A.carrier, ∃ _ : Finite s.simples, (s.sMatrix k θ).Nondegenerate)
  (ν : UnitFactor A.carrier → k)
  (hν : ∀ s : UnitFactor A.carrier, ν s ^ 2 = globalDim k θ s)
  (htA : ∀ (x : A) (f : x ⟶ x), tA.tr x f = normalisedScalar k ν (ribbonTrace θ f))
  (ht₂ : ∀ {x y : A} (f : x ⟶ x) (g : y ⟶ y),
    t₂.tr (V.box.pure x y) (V.box.pureHom f g) = tA.tr x f * tA.tr y g)
  (ht₁ : ∀ a : k, t₁.tr V.unitObj (a • 𝟙 V.unitObj) = a)

/-- The scalar of a cell on the identity at a class of simple objects. -/
noncomputable def cellScalar (a : 𝟙 A ⟶ 𝟙 A) (i : TensorCat.SimpleClass A.carrier) : k :=
  endScalar k (X := i.out) (NatTrans.app a i.out)

omit [MonoidalCategory A] [BraidedCategory A] [RightRigidCategory A] [IsMultifusion k A.carrier]
  [Fintype (TensorCat.SimpleClass A.carrier)] [Fintype (UnitFactor A.carrier)] in
/-- A cell on the identity acts by its scalar on a simple object. -/
theorem app_out (a : 𝟙 A ⟶ 𝟙 A) (i : TensorCat.SimpleClass A.carrier)
    [IsLocallyFinite k A.carrier] : NatTrans.app a i.out = cellScalar a i • 𝟙 i.out :=
  (endScalar_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k i.out)
    (NatTrans.app a i.out : i.out ⟶ i.out)).symm

omit [BraidedCategory A] [RightRigidCategory A] [Fintype (TensorCat.SimpleClass A.carrier)]
  [Fintype (UnitFactor A.carrier)] in
/-- A cell on the identity acts on a factor by its scalar at the class of the factor. -/
theorem app_subobject (w : 𝟙 A ⟶ 𝟙 A) (s : UnitFactor A.carrier) :
    (NatTrans.app w (s.subobject : A.carrier) : (s.subobject : A.carrier) ⟶ s.subobject) =
      cellScalar w (unitClass s) • 𝟙 (s.subobject : A.carrier) := by
  have := IsLocallyFinite.hasKernels k A.carrier
  obtain ⟨e⟩ := nonempty_unitClass_iso (C := A.carrier) s
  have h : (NatTrans.app w (unitClass s).out :
      (unitClass s).out ⟶ (unitClass s).out) ≫ e.hom =
      e.hom ≫ (NatTrans.app w (s.subobject : A.carrier) :
        (s.subobject : A.carrier) ⟶ s.subobject) := (NatTrans.naturality w e.hom).symm
  rw [app_out] at h
  rw [← cancel_epi e.hom, ← h]
  simp

omit [Fintype (TensorCat.SimpleClass A.carrier)] in
include htA in
/-- The trace of a cell at a simple object. -/
theorem tr_app_out (a : 𝟙 A ⟶ 𝟙 A) (i : TensorCat.SimpleClass A.carrier) :
    tA.tr i.out (NatTrans.app a i.out : i.out ⟶ i.out) =
      cellScalar a i * weight k θ ν i.out := by
  rw [app_out a i]
  refine (map_smul (tA.tr i.out) _ _).trans ?_
  rw [smul_eq_mul, htA]
  rfl

include hθ hs hν htA in
/-- Cells on the identity with equal traces at the simple objects are equal. -/
theorem cell_ext {a b : 𝟙 A ⟶ 𝟙 A}
    (h : ∀ i : TensorCat.SimpleClass A.carrier, tA.tr i.out (NatTrans.app a i.out : i.out ⟶ i.out) =
      tA.tr i.out (NatTrans.app b i.out : i.out ⟶ i.out)) : a = b := by
  have hgen : GeneratesSummands fun i : TensorCat.SimpleClass A.carrier => i.out := fun x => by
    obtain ⟨d⟩ := nonempty_decomposition_out k (C := A.carrier) x
    exact ⟨d.n, d.idx, d.π, d.ι, d.total⟩
  refine hgen.natTrans_ext (F := 𝟭 A.carrier) (F' := 𝟭 A.carrier) fun i => ?_
  have h1 := h i
  rw [tr_app_out tA ν htA, tr_app_out tA ν htA] at h1
  change (NatTrans.app a i.out : i.out ⟶ i.out) = NatTrans.app b i.out
  rw [app_out a i, app_out b i,
    mul_right_cancel₀ (weight_out_ne_zero k θ ν hθ hs hν i) h1]

include hθ hs hν htA ht₂ in
/-- The trace of a bubble at a simple object is a sum of weights. -/
theorem tr_bubble_out (a b : 𝟙 A ⟶ 𝟙 A) (l : TensorCat.SimpleClass A.carrier) :
    tA.tr l.out (NatTrans.app (bubbleCell K adjm tA t₂ a b) l.out : l.out ⟶ l.out) =
      bubbleSum k θ ν (cellScalar a) (cellScalar b) l := by
  have hs' : ∀ (i : TensorCat.SimpleClass A.carrier) (f : i.out ⟶ i.out),
      ∃ c : k, f = c • 𝟙 i.out :=
    fun i f => IsLocallyFinite.exists_eq_smul_id_of_simple k i.out inferInstance f
  have hd := fun x : A => nonempty_decomposition_out k (C := A.carrier) x
  have hw : ∀ i : TensorCat.SimpleClass A.carrier, tA.tr i.out (𝟙 i.out) ≠ 0 := fun i => by
    rw [htA]
    exact weight_out_ne_zero k θ ν hθ hs hν i
  have := IsLocallyFinite.hasKernels k A.carrier
  refine (tr_bubble K adjm tA t₂ a b l.out).trans ?_
  rw [LinearTrace.tr_app_pure_eq_sum V.box tA tA t₂ ht₂ TensorCat.SimpleClass.homOrthogonal_out
    TensorCat.SimpleClass.homOrthogonal_out hs' hs' hd hd hw hw
    (fun Z => (NatTrans.app (productCell V a b) Z : Z ⟶ Z))
    (fun Z Z' f => NatTrans.naturality (productCell V a b) f) (Δ.functor.obj l.out),
    bubbleSum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [app_productCell_pure, ← finrank_adjunction adjm]
  refine (congrArg (fun n => n * _) (ht₂ _ _)).trans ?_
  rw [tr_app_out tA ν htA, tr_app_out tA ν htA,
    (Linear.homCongr k (K.μ i.out j.out).symm (Iso.refl l.out)).finrank_eq]
  ring

/-- The cell `μ† ≫ μ` on the identity of `A`. -/
noncomputable def unitLoop : 𝟙 A ⟶ 𝟙 A :=
  ofNatTrans (F := 𝟙 A) (G := cap ≫ K.e) (counitDagger t₁ tA adje) ≫
    ofNatTrans (F := cap ≫ K.e) (G := 𝟙 A) adje.counit

omit [RightRigidCategory A] [Fintype (TensorCat.SimpleClass A.carrier)]
  [Fintype (UnitFactor A.carrier)] in
include ht₁ in
/-- The trace of `μ† ≫ μ` counts the morphisms to the unit object. -/
theorem tr_unitLoop (y : A) :
    tA.tr y (NatTrans.app (unitLoop K adje tA t₁) y : y ⟶ y) =
      (finrank k (y ⟶ MonoidalCategoryStruct.tensorUnit A.carrier) : k) := by
  have h : tA.tr y ((counitDagger t₁ tA adje).app y ≫ adje.counit.app y) =
      t₁.tr (cap.functor.obj y) (𝟙 _) := by
    simpa using tr_counitDagger_comp t₁ tA adje (𝟙 (cap.functor.obj y)) (𝟙 y)
  refine h.trans ?_
  rw [tr_id_unit V t₁ ht₁, ← finrank_adjunction adje,
    (Linear.homCongr k K.ν.symm (Iso.refl y)).finrank_eq, finrank_hom_comm_multifusion k]

include hθ hs hν htA ht₂ ht₁ in
/-- The Pivotality relations hold. -/
theorem pivotalityLaw : (data K θ adjm adje tA t₂ t₁).PivotalityLaw := by
  have key : ∀ l, bubbleSum k θ ν (cellScalar (unitLoop K adje tA t₁)) (cellScalar (𝟙 (𝟙 A))) l =
      weight k θ ν l.out := by
    intro l
    have h1 : cellScalar (𝟙 (𝟙 A)) = fun _ : TensorCat.SimpleClass A.carrier => (1 : k) :=
      funext fun i => endScalar_id k (TensorCat.SimpleClass.id_out_ne_zero i)
    rw [h1]
    refine bubble_unit k θ ν _ (fun i => ?_) l
    rw [mul_comm, ← tr_app_out tA ν htA, tr_unitLoop K adje tA t₁ ht₁]
  constructor
  · change bubbleCell K adjm tA t₂ (unitLoop K adje tA t₁) (𝟙 (𝟙 A)) = 𝟙 (𝟙 A)
    refine cell_ext tA hθ hs ν hν htA fun l => ?_
    rw [tr_bubble_out K adjm tA t₂ hθ hs ν hν htA ht₂, key]
    exact (htA _ _).symm
  · change bubbleCell K adjm tA t₂ (𝟙 (𝟙 A)) (unitLoop K adje tA t₁) = 𝟙 (𝟙 A)
    refine cell_ext tA hθ hs ν hν htA fun l => ?_
    rw [tr_bubble_out K adjm tA t₂ hθ hs ν hν htA ht₂, bubbleSum_comm, key]
    exact (htA _ _).symm

omit [MonoidalCategory A] [BraidedCategory A] [RightRigidCategory A] [IsMultifusion k A.carrier]
  [Fintype (TensorCat.SimpleClass A.carrier)] [Fintype (UnitFactor A.carrier)] in
/-- The scalars of the twist cell and of its inverse. -/
theorem cellScalar_twistCell (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier) [IsLocallyFinite k A.carrier] :
    cellScalar (twistCell θ).hom = (fun i => twistScalar k θ i.out) ∧
      cellScalar (twistCell θ).inv = fun i => (twistScalar k θ i.out)⁻¹ := by
  refine ⟨rfl, funext fun i => eq_inv_of_mul_eq_one_left ?_⟩
  have hbij := IsLocallyFinite.bijective_algebraMap_end k i.out
  refine (endScalar_comp hbij (θ.inv.app i.out) (θ.hom.app i.out)).symm.trans ?_
  rw [θ.inv_hom_id_app]
  exact endScalar_id k (TensorCat.SimpleClass.id_out_ne_zero i)

include hθ hs hν htA ht₂ ht₁ in
/-- The Modularity relations hold. -/
theorem modularityLaw : (data K θ adjm adje tA t₂ t₁).ModularityLaw := by
  obtain ⟨e₁, e₂⟩ := cellScalar_twistCell θ
  constructor
  · change bubbleCell K adjm tA t₂ (twistCell θ).hom (twistCell θ).inv = unitLoop K adje tA t₁
    refine cell_ext tA hθ hs ν hν htA fun l => ?_
    rw [tr_bubble_out K adjm tA t₂ hθ hs ν hν htA ht₂, e₁, e₂,
      bubble_twist_div k θ ν hθ hs hν, tr_unitLoop K adje tA t₁ ht₁]
  · change bubbleCell K adjm tA t₂ (twistCell θ).inv (twistCell θ).hom = unitLoop K adje tA t₁
    refine cell_ext tA hθ hs ν hν htA fun l => ?_
    rw [tr_bubble_out K adjm tA t₂ hθ hs ν hν htA ht₂, bubbleSum_comm, e₁, e₂,
      bubble_twist_div k θ ν hθ hs hν, tr_unitLoop K adje tA t₁ ht₁]

include hθ hs hν htA ht₂ in
/-- On a factor the bubble of a twist is the positive Gauss sum divided by the value of `ν`. -/
theorem cellScalar_bubble_twist (s : UnitFactor A.carrier) :
    cellScalar (bubbleCell K adjm tA t₂ (twistCell θ).hom (𝟙 (𝟙 A))) (unitClass s) =
      s.gaussSum k θ 1 / ν s := by
  have h1 : cellScalar (𝟙 (𝟙 A)) = fun _ : TensorCat.SimpleClass A.carrier => (1 : k) :=
    funext fun i => endScalar_id k (TensorCat.SimpleClass.id_out_ne_zero i)
  refine mul_right_cancel₀ (weight_out_ne_zero k θ ν hθ hs hν (unitClass s)) ?_
  rw [← tr_app_out tA ν htA, tr_bubble_out K adjm tA t₂ hθ hs ν hν htA ht₂,
    (cellScalar_twistCell θ).1, h1, bubble_twist k θ ν hθ hs hν]

omit [IsAlgClosed k] [RightRigidCategory A] [IsMultifusion k A.carrier]
  [Fintype (TensorCat.SimpleClass A.carrier)] [Fintype (UnitFactor A.carrier)] in
/-- The anomaly is the identity once the bubble of the twist is the identity at the unit
object. -/
theorem anomaly_eq_id_of_app_unit
    (h : (NatTrans.app (bubbleCell K adjm tA t₂ (twistCell θ).hom (𝟙 (𝟙 A)))
        (MonoidalCategoryStruct.tensorUnit A.carrier) :
        MonoidalCategoryStruct.tensorUnit A.carrier ⟶
          MonoidalCategoryStruct.tensorUnit A.carrier) = 𝟙 _) :
    (data K θ adjm adje tA t₂ t₁).anomaly = 𝟙 _ := by
  let c := bubbleCell K adjm tA t₂ (twistCell θ).hom (𝟙 (𝟙 A))
  change 𝟙 (K.e ≫ cap) ⊗≫ K.e ◁ c ▷ cap ⊗≫ 𝟙 (K.e ≫ cap) = 𝟙 (K.e ≫ cap)
  refine V.generates_unitObj.natTrans_ext (F := (K.e ≫ cap).functor)
    (F' := (K.e ≫ cap).functor) fun _ => ?_
  have hc : (NatTrans.app c (K.e.functor.obj V.unitObj) :
      K.e.functor.obj V.unitObj ⟶ K.e.functor.obj V.unitObj) = 𝟙 _ := by
    have hn : K.ν.hom ≫ NatTrans.app c (K.e.functor.obj V.unitObj) =
        (NatTrans.app c (MonoidalCategoryStruct.tensorUnit A.carrier) :
          MonoidalCategoryStruct.tensorUnit A.carrier ⟶ MonoidalCategoryStruct.tensorUnit A.carrier)
          ≫ K.ν.hom :=
      NatTrans.naturality c K.ν.hom
    rw [h, Category.id_comp] at hn
    exact (cancel_epi K.ν.hom).1 (hn.trans (Category.comp_id _).symm)
  simp only [bicategoricalComp, app_comp, app_whiskerLeft, app_whiskerRight]
  rw [hc]
  simp [app_id, app_leftUnitor_hom, app_leftUnitor_inv, app_whiskerLeft]

variable (hν₁ : ∀ s : UnitFactor A.carrier, ν s = s.gaussSum k θ 1)

include hθ hs hν htA ht₂ hν₁ in
/-- The bubble of a twist is the identity at the unit object. -/
theorem app_bubble_twist_unit :
    (NatTrans.app (bubbleCell K adjm tA t₂ (twistCell θ).hom (𝟙 (𝟙 A)))
      (MonoidalCategoryStruct.tensorUnit A.carrier) :
      MonoidalCategoryStruct.tensorUnit A.carrier ⟶ MonoidalCategoryStruct.tensorUnit A.carrier) =
        𝟙 _ := by
  let c := bubbleCell K adjm tA t₂ (twistCell θ).hom (𝟙 (𝟙 A))
  obtain ⟨d⟩ := nonempty_decomposition_out k (C := A.carrier)
    (MonoidalCategoryStruct.tensorUnit A.carrier)
  have key : ∀ j, (NatTrans.app c (d.idx j).out : (d.idx j).out ⟶ (d.idx j).out) ≫ d.ι j =
      d.ι j := by
    intro j
    by_cases h0 : finrank k ((d.idx j).out ⟶ MonoidalCategoryStruct.tensorUnit A.carrier) = 0
    · have hfin := Linear.HomFinite.finiteDimensional_hom (k := k) (C := A.carrier)
      have : Subsingleton ((d.idx j).out ⟶ MonoidalCategoryStruct.tensorUnit A.carrier) :=
        finrank_zero_iff.1 h0
      exact @Subsingleton.elim _ this _ _
    obtain ⟨s, hs'⟩ := exists_eq_unitClass k h0
    have h2 : cellScalar c (d.idx j) = 1 := by
      rw [hs', cellScalar_bubble_twist K adjm tA t₂ hθ hs ν hν htA ht₂, hν₁,
        div_self (hν₁ s ▸ normaliser_ne_zero k θ ν hθ hs hν s)]
    rw [app_out c, h2, one_smul]
    exact Category.id_comp _
  calc (NatTrans.app c (MonoidalCategoryStruct.tensorUnit A.carrier) :
        MonoidalCategoryStruct.tensorUnit A.carrier ⟶ MonoidalCategoryStruct.tensorUnit A.carrier)
      = (∑ j, d.π j ≫ d.ι j) ≫ NatTrans.app c (MonoidalCategoryStruct.tensorUnit A.carrier) := by
        rw [d.total]
        exact (Category.id_comp _).symm
    _ = ∑ j, d.π j ≫ NatTrans.app c (d.idx j).out ≫ d.ι j := by
        rw [Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Category.assoc]
        exact congrArg (d.π j ≫ ·) (NatTrans.naturality c (d.ι j))
    _ = 𝟙 _ := by
        refine (Finset.sum_congr rfl fun j _ => ?_).trans d.total
        exact congrArg (d.π j ≫ ·) (key j)

include hθ hs hν htA ht₂ hν₁ in
/-- Anomaly-freeness holds when `ν` is the positive Gauss sum. -/
theorem anomaly_eq_id : (data K θ adjm adje tA t₂ t₁).anomaly = 𝟙 _ :=
  anomaly_eq_id_of_app_unit K adjm adje tA t₂ t₁
    (app_bubble_twist_unit K adjm tA t₂ hθ hs ν hν htA ht₂ hν₁)

end ModularObjectOfCategory

end BordismPresentation
