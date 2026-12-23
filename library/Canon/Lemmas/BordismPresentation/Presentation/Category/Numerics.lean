/-
The Pivotality and Modularity relations make a category modular; Anomaly makes it anomaly-free.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Category.Bubble
import Canon.Lemmas.BordismPresentation.Presentation.Category.FactorCriterion

/-!
# Modularity from the relations between bubbles

Let the category of cells `K` be multifusion with a ribbon structure `θ` and let the left Rigidity
relation hold.

* `CategoryOfModularObject.isMultimodular_of_bubble`: if the Pivotality and Modularity relations
  hold for a cell `u` on the identity which vanishes at the simple objects without morphisms to
  the unit object, the category is modular, and the bubble with the twist has at each factor a
  square root of the anomaly for scalar.
* `CategoryOfModularObject.isAnomalyFree_of_bubble`: with Anomaly-freeness too it is anomaly-free.
* `CategoryOfModularObject.app_unit_comp_counit_eq_zero`: the composite of a unit and a counit
  for the unit 1-cell is such a cell.
-/

universe w v u

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory Module
open scoped CategoryTheory.Prod

namespace BordismPresentation

namespace CategoryOfModularObject

open FinSemisimpleLinCat DeligneSymMonBicat LinearTrace ModularObjectOfCategory TensorCat
open FactorScalars RibbonWeights

variable {k : Type w} [Field k] [IsAlgClosed k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  [RightRigidCategory A.carrier] [MonoidalPreadditive A.carrier] [MonoidalLinear k A.carrier]
  [IsMultifusion k A.carrier] [Fintype (TensorCat.SimpleClass A.carrier)]
  (K : V.BraidedCells A) {cap : A ⟶ V.monoidal.tensorUnit.unit}

omit [IsAlgClosed k] [RightRigidCategory A.carrier] [MonoidalPreadditive A.carrier]
  [MonoidalLinear k A.carrier] [IsMultifusion k A.carrier]
  [Fintype (TensorCat.SimpleClass A.carrier)] in
/-- Every morphism from a value of the unit 1-cell to an object without morphisms from the unit
object is zero, so a cell through the counit of such an adjunction vanishes there. -/
theorem app_unit_comp_counit_eq_zero (adje : K.e.functor ⊣ cap.functor)
    (adjc : cap.functor ⊣ K.e.functor) {y : A.carrier}
    (hy : ∀ f : 𝟙_ A.carrier ⟶ y, f = 0) :
    (NatTrans.app (ofNatTrans (F := 𝟙 A) (G := cap ≫ K.e) adjc.unit ≫
      ofNatTrans (F := cap ≫ K.e) (G := 𝟙 A) adje.counit) y : y ⟶ y) = 0 := by
  change adjc.unit.app y ≫ adje.counit.app y = 0
  suffices hz : adje.counit.app y = 0 by rw [hz, Limits.comp_zero]
  obtain ⟨n, j, p, t, hpt⟩ := V.generates_unitObj (cap.functor.obj y)
  refine (Category.id_comp _).symm.trans ?_
  erw [← K.e.functor.map_id, ← hpt, Functor.map_sum, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 := hy (K.ν.hom ≫ K.e.functor.map (t i) ≫ adje.counit.app y)
  erw [Functor.map_comp, Category.assoc]
  have h1 : K.e.functor.map (t i) ≫ adje.counit.app y = 0 :=
    (cancel_epi K.ν.hom).1 (h0.trans Limits.comp_zero.symm)
  erw [h1]
  simp

omit [RightRigidCategory A.carrier] [MonoidalPreadditive A.carrier] [MonoidalLinear k A.carrier]
  [Fintype (TensorCat.SimpleClass A.carrier)] in
/-- The composite of a unit and a counit for the unit 1-cell has scalar zero at a simple object
without morphisms to the unit object. -/
theorem cellScalar_unit_comp_counit_eq_zero (adje : K.e.functor ⊣ cap.functor)
    (adjc : cap.functor ⊣ K.e.functor) {i : TensorCat.SimpleClass A.carrier}
    (hi : finrank k (i.out ⟶ 𝟙_ A.carrier) = 0) :
    cellScalar (ofNatTrans (F := 𝟙 A) (G := cap ≫ K.e) adjc.unit ≫
      ofNatTrans (F := cap ≫ K.e) (G := 𝟙 A) adje.counit) i = 0 := by
  refine TensorCat.smul_id_injective k (TensorCat.SimpleClass.id_out_ne_zero i) ?_
  dsimp only
  rw [← app_out, zero_smul]
  refine app_unit_comp_counit_eq_zero K adje adjc fun f => ?_
  have := IsLocallyFinite.finite_hom (k := k) (𝟙_ A.carrier) i.out
  rw [finrank_hom_comm_multifusion k] at hi
  have := finrank_zero_iff.1 hi
  exact Subsingleton.elim f 0

variable {Δ : A ⟶ V.monoidal.tensorObj A A} (adjm : K.m.functor ⊣ Δ.functor)
  (adjd : Δ.functor ⊣ K.m.functor) (adje : K.e.functor ⊣ cap.functor)
  {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}

include adje in
omit [RightRigidCategory A.carrier] [MonoidalPreadditive A.carrier] [MonoidalLinear k A.carrier]
  [Fintype (TensorCat.SimpleClass A.carrier)] in
/-- A cell that the unit 1-cell and the cap turn into the identity is one at every factor. -/
theorem cellScalar_unitClass_of_whisker (w : 𝟙 A ⟶ 𝟙 A)
    (hw : cap.functor.map (NatTrans.app w (K.e.functor.obj V.unitObj)) = 𝟙 _)
    (s : UnitFactor A.carrier) : cellScalar w (unitClass s) = 1 := by
  have := IsLocallyFinite.hasKernels k A.carrier
  have h1 : (NatTrans.app w (K.e.functor.obj V.unitObj) :
      K.e.functor.obj V.unitObj ⟶ K.e.functor.obj V.unitObj) = 𝟙 _ := by
    refine (adje.homEquiv _ _).injective ?_
    simp only [Adjunction.homEquiv_unit]
    exact congrArg (adje.unit.app _ ≫ ·) (hw.trans (cap.functor.map_id _).symm)
  have h2 : (NatTrans.app w (𝟙_ A.carrier) : 𝟙_ A.carrier ⟶ 𝟙_ A.carrier) = 𝟙 _ := by
    have hn : K.ν.hom ≫ NatTrans.app w (K.e.functor.obj V.unitObj) =
        (NatTrans.app w (𝟙_ A.carrier) : 𝟙_ A.carrier ⟶ 𝟙_ A.carrier) ≫ K.ν.hom :=
      NatTrans.naturality w K.ν.hom
    exact (cancel_mono K.ν.hom).1 (hn.symm.trans ((congrArg (K.ν.hom ≫ ·) h1).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)))
  obtain ⟨e⟩ := nonempty_unitClass_iso (C := A.carrier) s
  have h3 : (e.hom ≫ s.subobject.arrow) ≫
      (NatTrans.app w (𝟙_ A.carrier) : 𝟙_ A.carrier ⟶ 𝟙_ A.carrier) =
      (NatTrans.app w (unitClass s).out : (unitClass s).out ⟶ (unitClass s).out) ≫
        e.hom ≫ s.subobject.arrow :=
    NatTrans.naturality w (e.hom ≫ s.subobject.arrow)
  replace h3 := ((congrArg ((e.hom ≫ s.subobject.arrow) ≫ ·) h2).trans
    (Category.comp_id _)).symm.trans h3
  refine TensorCat.smul_id_injective k (TensorCat.SimpleClass.id_out_ne_zero (unitClass s)) ?_
  dsimp only
  rw [← app_out, one_smul]
  exact (cancel_mono (e.hom ≫ s.subobject.arrow)).1 (h3.symm.trans (Category.id_comp _).symm)

include adje in
omit [RightRigidCategory A.carrier] [MonoidalPreadditive A.carrier] [MonoidalLinear k A.carrier]
  [Fintype (TensorCat.SimpleClass A.carrier)] in
/-- A cell whose anomaly on the sphere is the identity is one at every factor. -/
theorem cellScalar_unitClass_of_anomaly (w : 𝟙 A ⟶ 𝟙 A)
    (hw : bicategoricalComp (𝟙 (K.e ≫ cap)) (bicategoricalComp
      (Bicategory.whiskerLeft K.e (Bicategory.whiskerRight w cap)) (𝟙 (K.e ≫ cap))) =
        𝟙 (K.e ≫ cap))
    (s : UnitFactor A.carrier) : cellScalar w (unitClass s) = 1 := by
  refine cellScalar_unitClass_of_whisker K adje w ?_ s
  have h := congrArg (fun t => NatTrans.app t V.unitObj) hw
  simp only [bicategoricalComp, app_comp, app_whiskerLeft, app_whiskerRight] at h
  simpa [app_id, app_leftUnitor_hom, app_leftUnitor_inv, app_whiskerLeft] using h

variable (h : frobLeft K adjm ≫ frobLeftInvOf K adjd = 𝟙 _) (hθ : IsRibbon θ)
  {u : 𝟙 A ⟶ 𝟙 A}
  (hu : ∀ i : TensorCat.SimpleClass A.carrier,
    finrank k (i.out ⟶ 𝟙_ A.carrier) = 0 → cellScalar u i = 0)
  (hP : bubbleOf K adjm adjd u (𝟙 (𝟙 A)) = 𝟙 (𝟙 A))

include h hθ hu hP in
/-- Under Pivotality transposition over a simple object is the partial trace times the value of
`u` at its factor divided by its dimension. -/
theorem exists_transpose_scalar :
    ∃ c : TensorCat.SimpleClass A.carrier → k, (∀ b, c b ≠ 0) ∧
      (∀ (s : UnitFactor A.carrier) z, z ∈ s.simples →
        dimAt k θ s z.out * c z = cellScalar u (unitClass s)) ∧
      (∀ (b : TensorCat.SimpleClass A.carrier) {u u' : A.carrier} (G : u ⊗ b.out ⟶ u' ⊗ b.out),
        pureTranspose K adjm adjd G = V.box.pureHom (c b • @Pivotal.rightPartialTrace A.carrier _ _
          b.out (b.outᘁ : A.carrier) _ (twistedPairing θ b.out) u u' G) (𝟙 b.out)) ∧
      ∀ (s : UnitFactor A.carrier) (z : TensorCat.SimpleClass A.carrier) (x y : 𝟙 A ⟶ 𝟙 A),
        cellScalar (bubbleOf K adjm adjd x y) z * dimAt k θ s z.out =
          ∑ a : TensorCat.SimpleClass A.carrier, ∑ b : TensorCat.SimpleClass A.carrier,
            cellScalar x a * cellScalar y b * (dimAt k θ s a.out * (c b)⁻¹) *
              (finrank k (a.out ⊗ b.out ⟶ z.out) : k) := by
  classical
  have := IsLocallyFinite.hasKernels k A.carrier
  obtain ⟨c, hc, hG, hb⟩ := exists_bubble_scalar K adjm adjd h hθ
  have h1 : cellScalar (𝟙 (𝟙 A)) = fun _ : TensorCat.SimpleClass A.carrier => (1 : k) :=
    funext fun i => endScalar_id k (TensorCat.SimpleClass.id_out_ne_zero i)
  -- the value of `c`
  have hcz : ∀ (s : UnitFactor A.carrier) z, z ∈ s.simples →
      dimAt k θ s z.out * c z = cellScalar u (unitClass s) := by
    intro s z hz
    have e := hb s z u (𝟙 (𝟙 A))
    rw [hP, h1] at e
    simp only [one_mul, mul_one] at e
    rw [Finset.sum_eq_single (unitClass s), Finset.sum_eq_single z] at e
    · obtain ⟨i⟩ := (id hz : Nonempty ((s.subobject : A.carrier) ⊗ z.out ≅ z.out))
      obtain ⟨v⟩ := nonempty_unitClass_iso (C := A.carrier) s
      have hbij := IsLocallyFinite.bijective_algebraMap_end k z.out
      rw [(dimAt_unitClass k θ s hθ).1,
        (Linear.homCongr k (whiskerRightIso v z.out ≪≫ i) (Iso.refl z.out)).finrank_eq,
        show finrank k (z.out ⟶ z.out) = 1 from
          (LinearEquiv.ofBijective (Algebra.linearMap k (End z.out)) hbij).finrank_eq.symm.trans
            (Module.finrank_self k), Nat.cast_one, mul_one, one_mul] at e
      rw [e, mul_assoc, inv_mul_cancel₀ (hc z).1, mul_one]
    · intro b _ hbz
      by_cases hbs : b ∈ s.simples
      · obtain ⟨i⟩ := (id hbs : Nonempty ((s.subobject : A.carrier) ⊗ b.out ≅ b.out))
        obtain ⟨v⟩ := nonempty_unitClass_iso (C := A.carrier) s
        rw [(Linear.homCongr k (whiskerRightIso v b.out ≪≫ i) (Iso.refl z.out)).finrank_eq,
          finrank_hom_simple_simple_eq_zero_of_not_iso k fun e =>
            hbz (SimpleClass.eq_of_nonempty_out_iso ⟨e⟩), Nat.cast_zero, mul_zero]
      · obtain ⟨v⟩ := nonempty_unitClass_iso (C := A.carrier) s
        have h0 : Limits.IsZero ((unitClass s).out ⊗ b.out) :=
          (isZero_tensor_of_not_mem k s hbs).of_iso (whiskerRightIso v b.out)
        have : Subsingleton ((unitClass s).out ⊗ b.out ⟶ z.out) := ⟨h0.eq_of_src⟩
        rw [finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
    · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases h0 : finrank k (a.out ⟶ 𝟙_ A.carrier) = 0
      · rw [hu a h0, zero_mul, zero_mul]
      · obtain ⟨t, rfl⟩ := exists_eq_unitClass k h0
        rw [dimAt_eq_zero_of_not_mem k θ s (i := unitClass t) fun hm =>
          ha (congrArg unitClass (eq_of_unitClass_mem_simples k hm)), zero_mul, mul_zero,
          zero_mul]
    · simp
  exact ⟨c, fun b => (hc b).1, hcz, hG, hb⟩

include h hθ hu hP in
/-- Under Pivotality the value of `u` at each factor is not zero and turns the scalar of a bubble
at a simple object into a sum over pairs of products of dimensions. -/
theorem bubble_scalar_of_pivotality :
    ∀ s : UnitFactor A.carrier, cellScalar u (unitClass s) ≠ 0 ∧
      ∀ z ∈ s.simples, ∀ x y : 𝟙 A ⟶ 𝟙 A,
        cellScalar (bubbleOf K adjm adjd x y) z * dimAt k θ s z.out * cellScalar u (unitClass s) =
          ∑ a : TensorCat.SimpleClass A.carrier, ∑ b : TensorCat.SimpleClass A.carrier,
            cellScalar x a * cellScalar y b * (dimAt k θ s a.out * dimAt k θ s b.out) *
              (finrank k (a.out ⊗ b.out ⟶ z.out) : k) := by
  have := IsLocallyFinite.hasKernels k A.carrier
  obtain ⟨c, hc, hcz, -, hb⟩ := exists_transpose_scalar K adjm adjd h hθ hu hP
  intro s
  have hσ : cellScalar u (unitClass s) ≠ 0 := by
    rw [← hcz s (unitClass s) (unitClass_mem_simples k s), (dimAt_unitClass k θ s hθ).1, one_mul]
    exact hc _
  refine ⟨hσ, fun z hz x y => ?_⟩
  rw [hb, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hN : finrank k (a.out ⊗ b.out ⟶ z.out) = 0
  · simp [hN]
  have hbs : b ∈ s.simples := by
    rw [eq_factorOf k hz]
    by_contra hbz
    refine hN ?_
    rw [finrank_hom_comm_multifusion k, finrank_hom_tensor_comm k,
      finrank_tensor_eq_zero k hbz]
  rw [← hcz s b hbs]
  field_simp [hc b]

include h hθ hu hP in
/-- Under Pivotality the positive Gauss sum of a factor is the value of `u` at the factor times
that of the bubble with the twist. -/
theorem gaussSum_eq_mul_cellScalar (s : UnitFactor A.carrier) :
    s.gaussSum k θ 1 = cellScalar (bubbleOf K adjm adjd (twistCell θ).hom (𝟙 (𝟙 A))) (unitClass s) *
      cellScalar u (unitClass s) := by
  have h1 : cellScalar (𝟙 (𝟙 A)) = fun _ : TensorCat.SimpleClass A.carrier => (1 : k) :=
    funext fun i => endScalar_id k (TensorCat.SimpleClass.id_out_ne_zero i)
  have e := (bubble_scalar_of_pivotality K adjm adjd h hθ hu hP s).2 (unitClass s)
    (unitClass_mem_simples k s) (twistCell θ).hom (𝟙 (𝟙 A))
  rw [(dimAt_unitClass k θ s hθ).1, mul_one, (cellScalar_twistCell (k := k) θ).1, h1] at e
  rw [← sum_twist_bubble k θ s hθ, e]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

include h hθ hu hP in
/-- Under Pivotality and Anomaly-freeness the value of `u` at a factor is its Gauss sum. -/
theorem gaussSum_eq_cellScalar (s : UnitFactor A.carrier)
    (hA : cellScalar (bubbleOf K adjm adjd (twistCell θ).hom (𝟙 (𝟙 A))) (unitClass s) = 1) :
    s.gaussSum k θ 1 = cellScalar u (unitClass s) := by
  rw [gaussSum_eq_mul_cellScalar K adjm adjd h hθ hu hP s, hA, one_mul]

include h hθ hu hP in
/-- A ribbon category with the Pivotality and Modularity relations is modular, and at every factor
the square of the scalar of the bubble with the twist is the anomaly. -/
theorem isMultimodular_of_bubble
    (hM : bubbleOf K adjm adjd (twistCell θ).hom (twistCell θ).inv = u) :
    TensorCat.IsMultimodular k θ ∧ ∀ s : UnitFactor A.carrier,
      cellScalar (bubbleOf K adjm adjd (twistCell θ).hom (𝟙 (𝟙 A))) (unitClass s) ^ 2 =
          s.anomaly k θ ∧
        s.gaussSum k θ 1 * s.gaussSum k θ (-1) = cellScalar u (unitClass s) ^ 2 ∧
        cellScalar u (unitClass s) ≠ 0 := by
  classical
  have := IsLocallyFinite.hasKernels k A.carrier
  have hb := bubble_scalar_of_pivotality K adjm adjd h hθ hu hP
  obtain ⟨e₁, e₂⟩ := cellScalar_twistCell (k := k) θ
  obtain ⟨hmod, hprod⟩ := FactorScalars.isMultimodular_of_sum_twist_div k θ hθ
    (fun s => cellScalar u (unitClass s) ^ 2) (fun s => pow_ne_zero 2 (hb s).1) fun s l => by
    by_cases hl : l ∈ s.simples
    · have e := (hb s).2 l hl (twistCell θ).hom (twistCell θ).inv
      rw [hM, e₁, e₂] at e
      refine Eq.trans ?_ ((Eq.trans e.symm ?_))
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      split_ifs with hls
      · rw [hls, (dimAt_unitClass k θ s hθ).1, sq, mul_one]
      · rw [hu l (by
          by_contra h0
          obtain ⟨t, rfl⟩ := exists_eq_unitClass k h0
          exact hls (congrArg unitClass (eq_of_unitClass_mem_simples k hl))), zero_mul, zero_mul]
    · rw [if_neg fun hls => hl (by rw [hls]; exact unitClass_mem_simples k s)]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases has : a ∈ s.simples
      · rw [finrank_hom_comm_multifusion k, finrank_tensor_eq_zero k fun ha => hl ?_,
          Nat.cast_zero, mul_zero]
        rw [eq_factorOf k has, ← eq_factorOf k ha]
        exact mem_simples_factorOf k l
      · rw [dimAt_eq_zero_of_not_mem k θ s has, zero_mul, zero_mul, zero_mul]
  refine ⟨hmod, fun s => ⟨?_, hprod s, (hb s).1⟩⟩
  have hg := gaussSum_eq_mul_cellScalar K adjm adjd h hθ hu hP s
  have hp := hprod s
  have hne : s.gaussSum k θ (-1) ≠ 0 := fun h0 =>
    pow_ne_zero 2 (hb s).1 (by rw [← hp, h0, mul_zero])
  rw [UnitFactor.anomaly, eq_div_iff hne]
  refine mul_left_cancel₀ (hb s).1 ?_
  rw [hg] at hp ⊢
  linear_combination cellScalar (bubbleOf K adjm adjd (twistCell θ).hom (𝟙 (𝟙 A))) (unitClass s) *
    hp

include h hθ hu hP in
/-- A ribbon category with the Pivotality, Modularity and Anomaly-freeness relations is modular
and anomaly-free. -/
theorem isAnomalyFree_of_bubble
    (hM : bubbleOf K adjm adjd (twistCell θ).hom (twistCell θ).inv = u)
    (hA : ∀ s : UnitFactor A.carrier,
      cellScalar (bubbleOf K adjm adjd (twistCell θ).hom (𝟙 (𝟙 A))) (unitClass s) = 1) :
    TensorCat.IsAnomalyFree k θ := by
  obtain ⟨hmod, hroot⟩ := isMultimodular_of_bubble K adjm adjd h hθ hu hP hM
  refine ⟨hmod, fun s => mul_left_cancel₀ (hroot s).2.2 ?_⟩
  rw [← gaussSum_eq_cellScalar K adjm adjd h hθ hu hP s (hA s), (hroot s).2.1,
    gaussSum_eq_cellScalar K adjm adjd h hθ hu hP s (hA s), sq]

end CategoryOfModularObject

end BordismPresentation
