/-
The daggers of a modular object are determined by its category.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Category.AdjointPairs
import Canon.Lemmas.BordismPresentation.Presentation.Category.Numerics

/-!
# The daggers are determined by the category

Two pairs of adjoints of the cells `K`, with right adjoints `Δ`, `cap` and `Δ'`, `cap'` that the
comparison `rightAdjointUniq` identifies.

* `CategoryOfModularObject.rightAdjointUniq_mul_comp_counit`: under the left Rigidity relation and
  Pivotality with the same values at the factors, the comparison respects the counit of `Δ ⊣ m`.
* `CategoryOfModularObject.unit_comp_map_rightAdjointUniq_unit`: with the same values at the
  factors, the comparison respects the unit of `cap ⊣ e`.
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
  (K : V.BraidedCells A)

section Mul

variable {Δ Δ' : A ⟶ V.monoidal.tensorObj A A} (adjm : K.m.functor ⊣ Δ.functor)
  (adjd : Δ.functor ⊣ K.m.functor) (adjm' : K.m.functor ⊣ Δ'.functor)
  (adjd' : Δ'.functor ⊣ K.m.functor) {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} (hθ : IsRibbon θ)
  (h : frobLeft K adjm ≫ frobLeftInvOf K adjd = 𝟙 _)
  (h' : frobLeft K adjm' ≫ frobLeftInvOf K adjd' = 𝟙 _) {u u' : 𝟙 A ⟶ 𝟙 A}
  (hu : ∀ i : TensorCat.SimpleClass A.carrier,
    finrank k (i.out ⟶ 𝟙_ A.carrier) = 0 → cellScalar u i = 0)
  (hu' : ∀ i : TensorCat.SimpleClass A.carrier,
    finrank k (i.out ⟶ 𝟙_ A.carrier) = 0 → cellScalar u' i = 0)
  (hP : bubbleOf K adjm adjd u (𝟙 (𝟙 A)) = 𝟙 (𝟙 A))
  (hP' : bubbleOf K adjm' adjd' u' (𝟙 (𝟙 A)) = 𝟙 (𝟙 A))
  (hσ : ∀ s : UnitFactor A.carrier, cellScalar u (unitClass s) = cellScalar u' (unitClass s))

include hθ h h' hu hu' hP hP' hσ in
/-- Two pairs of adjoints of the product with left Rigidity and Pivotality correspond. -/
theorem rightAdjointUniq_mul_comp_counit (Q : (V.monoidal.tensorObj A A).carrier) :
    (adjm.rightAdjointUniq adjm').hom.app (K.m.functor.obj Q) ≫ adjd'.counit.app Q =
      adjd.counit.app Q := by
  have := IsLocallyFinite.hasKernels k A.carrier
  obtain ⟨c, -, hcz, hG, -⟩ := exists_transpose_scalar K adjm adjd h hθ hu hP
  obtain ⟨c', -, hcz', hG', -⟩ := exists_transpose_scalar K adjm' adjd' h' hθ hu' hP'
  have hcc : c = c' := funext fun b => by
    obtain ⟨c₀, hc₀, -⟩ := exists_bubble_scalar K adjm adjd h hθ
    refine mul_left_cancel₀ (hc₀ b).2 ?_
    rw [hcz _ b (mem_simples_factorOf k b), hcz' _ b (mem_simples_factorOf k b), hσ]
  subst hcc
  have hgenA : GeneratesSummands fun i : TensorCat.SimpleClass A.carrier => i.out := fun x => by
    obtain ⟨d⟩ := nonempty_decomposition_out k (C := A.carrier) x
    exact ⟨d.n, d.idx, d.π, d.ι, d.total⟩
  refine rightAdjointUniq_comp_counit adjm adjd adjm' adjd' (fun G => ?_) Q
  refine transpose_eq_of_generates adjm adjd adjm' adjd'
    (X := fun i : TensorCat.SimpleClass A.carrier × TensorCat.SimpleClass A.carrier =>
      V.box.pure i.1.out i.2.out) (V.box.generates_pure_of hgenA hgenA) ?_ G
  intro i i' G
  by_cases hii : i = i'
  · subst hii
    have e := (hG i.2 ((K.μ i.1.out i.2.out).hom ≫ G ≫ (K.μ i.1.out i.2.out).inv)).trans
      (hG' i.2 _).symm
    simpa [pureTranspose] using e
  · exact @Subsingleton.elim _
      ((homOrthogonal_pure V.box TensorCat.SimpleClass.homOrthogonal_out
        TensorCat.SimpleClass.homOrthogonal_out) hii) _ _

end Mul

section Unit

omit [BraidedCategory A.carrier] [RightRigidCategory A.carrier] [MonoidalPreadditive A.carrier]
  [MonoidalLinear k A.carrier] [Fintype (TensorCat.SimpleClass A.carrier)] in
/-- The morphisms from a factor to the unit object, and back, form lines. -/
theorem exists_unitClass_arrow (s : UnitFactor A.carrier) :
    ∃ (a : (unitClass s).out ⟶ 𝟙_ A.carrier) (r : 𝟙_ A.carrier ⟶ (unitClass s).out),
      a ≫ r = 𝟙 _ ∧ (∀ g, ∃ x : k, g = x • a) ∧ ∀ g, ∃ x : k, g = x • r := by
  have := IsLocallyFinite.hasKernels k A.carrier
  obtain ⟨e⟩ := nonempty_unitClass_iso (C := A.carrier) s
  obtain ⟨r, hr⟩ := UnitFactor.exists_arrow_comp_eq_id (unit_bicone k) s
  let a : (unitClass s).out ⟶ 𝟙_ A.carrier := e.hom ≫ s.subobject.arrow
  have har : a ≫ r ≫ e.inv = 𝟙 _ := by
    rw [Category.assoc, reassoc_of% hr, e.hom_inv_id]
  have ha : ∀ g, ∃ x : k, g = x • a := fun g => by
    refine ⟨s.scalar k (r ≫ e.inv ≫ g), ?_⟩
    rw [← Linear.comp_smul, ← arrow_comp k s, reassoc_of% hr, e.hom_inv_id_assoc]
  refine ⟨a, r ≫ e.inv, har, ha, ?_⟩
  have h0 : a ≠ 0 := fun h => SimpleClass.id_out_ne_zero (unitClass s)
    (har.symm.trans (by rw [h, Limits.zero_comp]))
  have h1 : finrank k ((unitClass s).out ⟶ 𝟙_ A.carrier) = 1 :=
    finrank_eq_one a h0 fun g => (ha g).imp fun _ hx => hx.symm
  rw [← finrank_hom_comm_multifusion k] at h1
  have h0' : r ≫ e.inv ≠ 0 := fun h => SimpleClass.id_out_ne_zero (unitClass s)
    (har.symm.trans (by rw [h, Limits.comp_zero]))
  exact fun g => ((finrank_eq_one_iff_of_nonzero' (r ≫ e.inv) h0').1 h1 g).imp fun _ hx => hx.symm

variable {cap cap' : A ⟶ V.monoidal.tensorUnit.unit} (adje : K.e.functor ⊣ cap.functor)
  (adjc : cap.functor ⊣ K.e.functor) (adje' : K.e.functor ⊣ cap'.functor)
  (adjc' : cap'.functor ⊣ K.e.functor)

omit [RightRigidCategory A.carrier] [MonoidalPreadditive A.carrier] [MonoidalLinear k A.carrier]
  [Fintype (TensorCat.SimpleClass A.carrier)] in
/-- A morphism from a simple object to a value of the unit 1-cell is zero when its composite
with the counit is. -/
theorem eq_zero_of_comp_counit {i : TensorCat.SimpleClass A.carrier}
    (f : i.out ⟶ K.e.functor.obj (cap'.functor.obj i.out))
    (hf : f ≫ adje'.counit.app i.out = 0) : f = 0 := by
  obtain ⟨n, j, p, t, hpt⟩ := V.generates_unitObj (cap'.functor.obj i.out)
  have hf' : f = ∑ a, (f ≫ K.e.functor.map (p a) ≫ K.ν.inv) ≫ K.ν.hom ≫
      K.e.functor.map (t a) := by
    refine (Category.comp_id f).symm.trans ?_
    erw [← K.e.functor.map_id, ← hpt]
    simp [Preadditive.comp_sum, Functor.map_sum]
  by_cases h0 : finrank k (i.out ⟶ 𝟙_ A.carrier) = 0
  · have := IsLocallyFinite.finite_hom (k := k) i.out (𝟙_ A.carrier)
    have := finrank_zero_iff.1 h0
    rw [hf']
    exact Finset.sum_eq_zero fun a _ => by
      rw [Subsingleton.elim (f ≫ K.e.functor.map (p a) ≫ K.ν.inv) 0, Limits.zero_comp]
  obtain ⟨s, rfl⟩ := exists_eq_unitClass k h0
  obtain ⟨a, r, har, ha, hr⟩ := exists_unitClass_arrow s
  choose x hx using fun b => ha (f ≫ K.e.functor.map (p b) ≫ K.ν.inv)
  have hw : f = (a ≫ K.ν.hom) ≫ K.e.functor.map (∑ b, x b • t b) := by
    rw [hf', Functor.map_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hx, Functor.map_smul, Linear.smul_comp, Linear.comp_smul, Category.assoc]
  obtain ⟨y, hy⟩ := hr (K.ν.hom ≫ K.e.functor.map (∑ b, x b • t b) ≫
    adje'.counit.app (unitClass s).out)
  have hy0 : y = 0 := by
    rw [hw, Category.assoc, Category.assoc] at hf
    erw [hy, Linear.comp_smul, har] at hf
    exact (smul_eq_zero.1 hf).resolve_right (SimpleClass.id_out_ne_zero _)
  rw [hy0, zero_smul] at hy
  have hz : (∑ b, x b • t b) = 0 := by
    refine (adje'.homEquiv _ _).symm.injective ?_
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    refine (cancel_epi K.ν.hom).1 (hy.trans ?_)
    simp
  rw [hw, hz, Functor.map_zero, Limits.comp_zero]

omit [RightRigidCategory A.carrier] [MonoidalPreadditive A.carrier]
  [MonoidalLinear k A.carrier] [Fintype (TensorCat.SimpleClass A.carrier)] in
/-- Two pairs of adjoints of the unit with the same values at the factors correspond. -/
theorem unit_comp_map_rightAdjointUniq_unit
    (hσ : ∀ i : TensorCat.SimpleClass A.carrier,
      cellScalar (ofNatTrans (F := 𝟙 A) (G := cap ≫ K.e) adjc.unit ≫
        ofNatTrans (F := cap ≫ K.e) (G := 𝟙 A) adje.counit) i =
      cellScalar (ofNatTrans (F := 𝟙 A) (G := cap' ≫ K.e) adjc'.unit ≫
        ofNatTrans (F := cap' ≫ K.e) (G := 𝟙 A) adje'.counit) i) (y : A.carrier) :
    adjc.unit.app y ≫ K.e.functor.map ((adje.rightAdjointUniq adje').hom.app y) =
      adjc'.unit.app y := by
  let η₁ : 𝟭 A.carrier ⟶ cap'.functor ⋙ K.e.functor :=
    adjc.unit ≫ Functor.whiskerRight (adje.rightAdjointUniq adje').hom K.e.functor
  suffices h : η₁ = adjc'.unit from congrArg (fun t => NatTrans.app t y) h
  have hgen : GeneratesSummands fun i : TensorCat.SimpleClass A.carrier => i.out := fun x => by
    obtain ⟨d⟩ := nonempty_decomposition_out k (C := A.carrier) x
    exact ⟨d.n, d.idx, d.π, d.ι, d.total⟩
  refine hgen.natTrans_ext fun i => sub_eq_zero.1 (eq_zero_of_comp_counit K adje' _ ?_)
  have h1 : η₁.app i.out ≫ adje'.counit.app i.out = adjc.unit.app i.out ≫
      adje.counit.app i.out := by
    simp [η₁]
  have h2 := hσ i
  rw [Preadditive.sub_comp, h1, sub_eq_zero]
  have e1 := app_out (ofNatTrans (F := 𝟙 A) (G := cap ≫ K.e) adjc.unit ≫
        ofNatTrans (F := cap ≫ K.e) (G := 𝟙 A) adje.counit) i
  have e2 := app_out (ofNatTrans (F := 𝟙 A) (G := cap' ≫ K.e) adjc'.unit ≫
        ofNatTrans (F := cap' ≫ K.e) (G := 𝟙 A) adje'.counit) i
  rw [h2] at e1
  exact e1.trans e2.symm

end Unit

end CategoryOfModularObject

end BordismPresentation
