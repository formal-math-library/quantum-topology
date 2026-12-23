import Canon.InfinityCat.AssociativeFunctor
import Canon.InfinityCat.ModuleExteriorProduct
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.FurtherTheory.ExteriorProduct.Products
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.Binary
import Canon.Lemmas.InfinityCat.FunctorModule.LeftAction
import Canon.Lemmas.InfinityCat.FunctorModuleEdges
import Canon.Lemmas.InfinityCat.ModuleExteriorProduct.Ends
import Canon.Lemmas.InfinityCat.ModuleExteriorProduct.Value
import Canon.Lemmas.InfinityCat.MonoidalPoset.ExteriorProduct
import Canon.Lemmas.InfinityCat.MonoidalProductOfSymmetric
import Canon.Lemmas.InfinityCat.Operators.TensorFunctorial
import Canon.Lemmas.InfinityCat.TensorOfUnit
import Canon.Lemmas.FurtherNotions.SelfModule.PairActions

/-!
# Tests for modules of symmetric monoidal functors and their external tensor product

Through a symmetric monoidal functor `f : V ⟶ B` the infinity-category `V` acts on `B` by
`(v, b) ↦ f v ⊗ b`.

Every commutative square of symmetric monoidal functors has an external tensor product, unique up to
natural equivalence, and as a functor it is `(b, c) ↦ hB b ⊗ hC c`, like the exterior product of the
underlying monoidal functors.  For sheaves on prestacks it is `p^* F ⊗ q^* G`, and a diagonal pulls
it back to `F ⊗ G`.  For the elements of a monoidal poset it is their product.
-/

namespace InfinityCat.ModuleExteriorProductSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  FurtherNotions

/-! ### The module of a functor -/

/-- Along the identity the module of a functor is `q` as a module over itself. -/
theorem exists_iso_selfModule {V : SSet.{u}} (q : V ⟶ NFin.{u}) :
    ∃ e : functorModule q (𝟙 V) ≅ selfModule q,
      e.hom ≫ selfModule.toBase q = functorModule.toBase q (𝟙 V) ∧
        e.hom ≫ selfModule.toAlgebra q = functorModule.toAlgebra q (𝟙 V) :=
  ⟨asIso (pullback.fst _ _), rfl, pullback.condition.trans (Category.comp_id _)⟩

/-- Without objects to act the module has no objects. -/
theorem isEmpty_functorModule {V B : SSet.{u}} (qB : B ⟶ NFin.{u}) (f : V ⟶ B)
    [IsEmpty (V _⦋0⦌)] : IsEmpty ((functorModule qB f) _⦋0⦌) :=
  ⟨fun x => isEmptyElim ((functorModule.toAlgebra qB f).app _ x)⟩

section Action

variable {V B : SSet.{u}} {qV : V ⟶ NFin.{u}} {qB : B ⟶ NFin.{u}} {f : V ⟶ B}

/-- **A module**: a symmetric monoidal functor `f : V ⟶ B` makes `B` a module over `V`. -/
theorem isCommutativeModule (hV : IsSymmetricMonoidal qV) (hB : IsSymmetricMonoidal qB)
    (hf : IsSymMonFunctor qV qB f) :
    IsCommutativeModule qV (functorModule.toBase qB f) (functorModule.toAlgebra qB f) :=
  isCommutativeModule_functorModule hV hB hf

/-- **The action** is `(v, b) ↦ f v ⊗ b`: in `w` one object `v` acts, the edge `c` forgets it and
ends at `b`, and the edge `a` lets it act and ends at a tensor product of `f v` and `b`. -/
theorem isTensorOf_action (hV : IsSymmetricMonoidal qV) (hB : IsSymmetricMonoidal qB)
    (hf : IsSymMonFunctor qV qB f) {w b t : (functorModule qB f) _⦋0⦌} {c : Edge w b} {a : Edge w t}
    (hc : IsCoCartesianEdge (functorModule.toBase qB f) c.edge)
    (ha : IsCoCartesianEdge (functorModule.toBase qB f) a.edge)
    (hc' : (functorModule.toBase qB f).app _ c.edge = (NMarked.forgetEdge Unit 1).edge)
    (ha' : (functorModule.toBase qB f).app _ a.edge = (nerve.edgeMk
      (fun _ => .marked () : MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0)).edge) :
    IsTensorOf qB ![(functorModule.toAlgebra qB f ≫ f).app _ w, (functorModule.marked qB f).app _ b]
      ((functorModule.marked qB f).app _ t) := by
  have key {x : (functorModule qB f) _⦋0⦌} {e : Edge w x}
      {φ : MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0}
      (h : (functorModule.toBase qB f).app _ e.edge = (nerve.edgeMk φ).edge) :
      qB.app _ (e.map (functorModule.marked qB f)).edge =
        (nerve.edgeMk (MarkedFin.withMarked.map φ)).edge :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (functorModule.marked_comp qB f) _) _).trans
      ((congrArg ((nerveMap MarkedFin.withMarked).app _) h).trans (nerveMap_app_mk₁ _ _))
  have hw : (functorModule.toBase qB f).app _ w = NMarked.pt 1 :=
    (c.map (functorModule.toBase qB f)).src_eq.symm.trans
      ((congrArg ((NMarked.{u} Unit).δ 1) hc').trans (NMarked.forgetEdge Unit 1).src_eq)
  obtain ⟨e, he, he', h₁, h₀⟩ := functorModule.exists_edge_toAlgebra hw
  refine ⟨(functorModule.marked qB f).app _ w, Fin.forall_fin_two.2 ⟨⟨Edge.mk e h₁ h₀, he, ?_⟩,
    ⟨c.map _, functorModule.isCoCartesianEdge_marked hV hB hf hc, (key hc').trans ?_⟩⟩,
    a.map _, functorModule.isCoCartesianEdge_marked hV hB hf ha, (key ha').trans ?_⟩
  · exact he'.trans (congrArg (fun f => (nerve.edgeMk f).edge) MarkedPos.forgetKept_one)
  all_goals
    refine congrArg (fun f => (nerve.edgeMk f).edge) (funext fun i => ?_)
    fin_cases i <;> rfl

/-- **Actions from the left**: read over `N(Δᵒᵖ)`, the module of `f` is the action from the left
through the monoidal functor `f'` that underlies `f`. -/
theorem exists_iso_leftModuleOfFunctor (hB : IsCoCartesianFibration qB) (hf : f ≫ qB = qV)
    {f' : associativeMonoidalTotal qV ⟶ associativeMonoidalTotal qB}
    (h₁ : f' ≫ Limits.pullback.fst _ _ = Limits.pullback.fst _ _ ≫ f)
    (h₂ : f' ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _) :
    ∃ e : leftModuleOfFunctor (associativeMonoidal qB) f' ≅
        commutativeModuleRestriction (functorModule.toBase qB f),
      e.hom ≫ commutativeModuleRestrictionToMonoidal qV (functorModule.toBase qB f)
          (functorModule.toAlgebra qB f) (functorModule.toAlgebra_comp hf) =
        leftModuleOfFunctor.toAlgebra (associativeMonoidal qB) f' :=
  functorModule.exists_iso_leftModuleOfFunctor hB hf h₁ h₂

end Action

/-! ### The external tensor product -/

variable {V B C T : SSet.{u}} {qV : V ⟶ NFin.{u}} {qB : B ⟶ NFin.{u}} {qC : C ⟶ NFin.{u}}
  {qT : T ⟶ NFin.{u}} {fB : V ⟶ B} {fC : V ⟶ C} {fT : V ⟶ T} {hB : B ⟶ T} {hC : C ⟶ T}
  {P P' : functorPairs qB qC fB fC ⟶ functorModule qT fT}

/-- **Existence**: every commutative square of symmetric monoidal functors has an external tensor
product. -/
theorem exists_externalTensorProduct (hqV : IsSymmetricMonoidal qV) (hqB : IsSymmetricMonoidal qB)
    (hqC : IsSymmetricMonoidal qC) (hqT : IsSymmetricMonoidal qT) (hfB : IsSymMonFunctor qV qB fB)
    (hfC : IsSymMonFunctor qV qC fC) (hhB : IsSymMonFunctor qB qT hB)
    (hhC : IsSymMonFunctor qC qT hC) (h : fB ≫ hB = fC ≫ hC) :
    ∃ P, IsExternalTensorProduct qB qC qT fB fC (fB ≫ hB) hB hC P :=
  exists_isExternalTensorProduct hqV hqB hqC hqT hfB hfC hhB hhC rfl h.symm

/-- **Uniqueness**: the external tensor products are the maps that are naturally equivalent to one
of them, over the marked sets and the infinity-category that acts. -/
theorem isExternalTensorProduct_iff (hP : IsExternalTensorProduct qB qC qT fB fC fT hB hC P) :
    IsExternalTensorProduct qB qC qT fB fC fT hB hC P' ↔
      ∃ h : IsCommutativeModule (fT ≫ qT) (functorModule.toBase qT fT)
          (functorModule.toAlgebra qT fT),
        AreNaturallyEquivalentOver h.toAlgebraOver P P' :=
  ⟨fun hP' => ⟨hP.isCommutativeModule_functorModule, hP.areNaturallyEquivalentOver hP'⟩,
    fun ⟨_, h⟩ => hP.of_areNaturallyEquivalentOver h⟩

/-- **The value** of the external tensor product at a pair `(b, c)`, with nothing that acts, is a
tensor product of `hB b` and `hC c`. -/
theorem isTensorOf_value (hP : IsExternalTensorProduct qB qC qT fB fC fT hB hC P)
    {x : (functorPairs qB qC fB fC) _⦋0⦌}
    (hx : (bilinearDomain.toBase _ _ _ _).app _ x = NMarked.pt 0) :
    IsTensorOf qT ![(bilinearDomain.fstVar _ _ _ _ ≫ functorModule.marked qB fB ≫ hB).app _ x,
        (bilinearDomain.sndVar _ _ _ _ ≫ functorModule.marked qC fC ≫ hC).app _ x]
      ((P ≫ functorModule.marked qT fT).app _ x) :=
  hP.isTensorOf hx

/-- The pairs on which nothing acts are those of an object of `B` and an object of `C`. -/
theorem isEquivalence_pairs (hP : IsExternalTensorProduct qB qC qT fB fC fT hB hC P) :
    IsEquivalence (lift (fstFamily qB qC fB fC 0) (sndFamily qB qC fB fC 0) :
      _ ⟶ (underlying qB : SSet.{u}) ⊗ (underlying qC : SSet.{u})) :=
  isEquivalence_lift_families hP.1.1 hP.1.2.1 hP.1.2.2.1 hP.2.1.1 hP.2.1.2.1

/-- **The functor** on these pairs is `(b, c) ↦ hB b ⊗ hC c`, for every tensor product `m` of
`T`. -/
theorem eq_tensor (hP : IsExternalTensorProduct qB qC qT fB fC fT hB hC P) (hb : hB ≫ qT = qB)
    (hc : hC ≫ qT = qC)
    {m : (underlying qT : SSet.{u}) ⊗ (underlying qT : SSet.{u}) ⟶ (underlying qT : SSet.{u})}
    (hm : SymmetricMonoidalInfinityCategory.IsTensorProduct ⟨T, qT, hP.1.2.2.2⟩ m) :
    AreNaturallyEquivalent
      (fibreMapOver (NMarked.relabel NMarked.keepBoth) P hP.comp_toBase (NMarked.pt 0) ≫
        functorModuleFamily qT fT 0)
      (lift (fstFamily qB qC fB fC 0) (sndFamily qB qC fB fC 0) ≫
        (fibreMap hB hb (NFin.pt 1) ⊗ₘ fibreMap hC hc (NFin.pt 1)) ≫ m) := by
  rw [lift_map_assoc]
  exact hP.areNaturallyEquivalent_tensor hP.1.2.2.2 hP.2.1.2.2.1 hP.2.1.2.2.2.1 hm

/-- An object of `B`, as a module over `V`, as a family of `B`: the images of the objects that act
and, at the end, the object of `B`. -/
noncomputable def family (qB : B ⟶ NFin.{u}) (fB : V ⟶ B) : functorModule qB fB ⟶ B :=
  pullback.fst _ _ ≫ selfModule.arrow qB ≫ arrowEnd B 0

/-- The map `P` takes the pair of `b` and `c`, on which nothing acts, to `t`. -/
def HasValue (P : functorPairs qB qC fB fC ⟶ functorModule qT fT) (b : B _⦋0⦌) (c : C _⦋0⦌)
    (t : T _⦋0⦌) : Prop :=
  ∃ x : (functorPairs qB qC fB fC) _⦋0⦌, (bilinearDomain.toBase _ _ _ _).app _ x = NMarked.pt 0 ∧
    (bilinearDomain.fstVar _ _ _ _ ≫ family qB fB).app _ x = b ∧
    (bilinearDomain.sndVar _ _ _ _ ≫ family qC fC).app _ x = c ∧ (P ≫ family qT fT).app _ x = t

section ExteriorProduct

open FurtherTheory FurtherTheory.ExteriorProduct

variable {K : SSet.{u}} {b : K ⟶ (underlying qB : SSet.{u})} {c : K ⟶ (underlying qC : SSet.{u})}
  {t t' : K ⟶ (underlying qT : SSet.{u})}

/-- On the pairs of `b` and `c`, with nothing that acts, the map `P` is `t`. -/
def HasValues (P : functorPairs qB qC fB fC ⟶ functorModule qT fT)
    (b : K ⟶ (underlying qB : SSet.{u})) (c : K ⟶ (underlying qC : SSet.{u}))
    (t : K ⟶ (underlying qT : SSet.{u})) : Prop :=
  ∃ x : K ⟶ (fibre (functorPairs.set qB qC fB fC) (NMarked.pt 0) : SSet.{u}),
    x ≫ fstFamily _ _ _ _ 0 = b ∧ x ≫ sndFamily _ _ _ _ 0 = c ∧
      x ≫ (fibre _ _).ι ≫ P ≫ family qT fT = t ≫ (underlying qT).ι

/-- The pairs of an object of `B` and an object of `C`, with objects of `V` between them: the bar
construction of the monoidal functors that underlie `fB` and `fC`. -/
noncomputable abbrev barPairs (eB : fB ≫ qB = qV) (eC : fC ≫ qC = qV) : SSet.{u} :=
  functorBar (associativeMonoidal qB) (associativeMonoidal qC) (associativeFunctor fB eB)
    (associativeFunctor fC eC)

/-- On the pairs of `b` and `c`, with nothing between them, the map `E` is `t`. -/
def HasBarValues {eB : fB ≫ qB = qV} {eC : fC ≫ qC = qV}
    (E : barPairs eB eC ⟶ (deltaUnderlying 1 (associativeMonoidal qT) : SSet.{u}))
    (b : K ⟶ (underlying qB : SSet.{u})) (c : K ⟶ (underlying qC : SSet.{u}))
    (t : K ⟶ (underlying qT : SSet.{u})) : Prop :=
  ∃ y : K ⟶ (fibre (barToBase (associativeMonoidal qV) _ _) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}),
    y ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ rightModuleOfFunctor.source _ _ ≫ pullback.fst _ _ =
        b ≫ (underlying qB).ι ∧
      y ≫ (fibre _ _).ι ≫ pullback.snd _ _ ≫ leftModuleOfFunctor.source _ _ ≫ pullback.fst _ _ =
        c ≫ (underlying qC).ι ∧
      y ≫ (fibre _ _).ι ≫ E ≫ associativeUnderlying qT = t

/-- **The exterior product** `E` of the monoidal functors that underlie `hB` and `hC` is, on pairs,
naturally equivalent to the external tensor product `P`. -/
theorem areNaturallyEquivalent_exteriorProduct
    (hP : IsExternalTensorProduct qB qC qT fB fC fT hB hC P) (gB : hB ≫ qT = qB) (gC : hC ≫ qT = qC)
    {eB : fB ≫ qB = qV} {eC : fC ≫ qC = qV}
    {E : barPairs eB eC ⟶ (deltaUnderlying 1 (associativeMonoidal qT) : SSet.{u})}
    (hE : IsExteriorProduct _ _ _ _ _ (associativeFunctor hB gB) (associativeFunctor hC gC)
      (associativeMonoidal qV) E) (ht : HasValues P b c t) (ht' : HasBarValues E b c t') :
    AreNaturallyEquivalent t t' := by
  have := isIso_associativeUnderlying qT
  have := hP.1.2.2.2.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_fibre qT (NFin.pt.{u} 1)
  have key {D : SSet.{u}} {qD : D ⟶ NFin.{u}} {h : D ⟶ T} (hD : h ≫ qT = qD)
      {z : K ⟶ (underlying qD : SSet.{u})} {w : K ⟶ associativeMonoidalTotal qD}
      (hz : w ≫ pullback.fst _ _ = z ≫ (underlying qD).ι)
      {v : K ⟶ (deltaUnderlying 1 (associativeMonoidal qT) : SSet.{u})}
      (hv : v ≫ (deltaUnderlying 1 (associativeMonoidal qT)).ι = w ≫ associativeFunctor h hD) :
      z ≫ fibreMap h hD (NFin.pt 1) = v ≫ associativeUnderlying qT := by
    refine (cancel_mono (underlying qT).ι).1 ?_
    have h₁ : associativeUnderlying qT ≫ (underlying qT).ι =
      (deltaUnderlying 1 (associativeMonoidal qT)).ι ≫ pullback.fst _ _ := Subcomplex.lift_ι _ _
    have h₂ : associativeFunctor h hD ≫ pullback.fst _ _ = pullback.fst _ _ ≫ h :=
      pullback.lift_fst _ _ _
    rw [Category.assoc, Category.assoc, h₁, reassoc_of% hv, h₂, reassoc_of% hz]
    exact congrArg (z ≫ ·) (Subcomplex.lift_ι _ _)
  obtain ⟨x, rfl, rfl, hx⟩ := ht
  obtain ⟨y, hb, hc, rfl⟩ := ht'
  obtain ⟨m, hm⟩ := FoundationalLemmas.exists_isTensorProduct ⟨T, qT, hP.1.2.2.2⟩
  obtain ⟨b, c, hb', hc'⟩ := exists_markedImages hE.1.1 hE.2.1.1 hE.2.2.1.1 hE.2.2.2.1.1
  have h := ((value_barEnds hm.isMonoidalProduct hE hb' hc').comp_left y).comp_right
    (associativeUnderlying qT)
  refine ((congrArg₂ AreNaturallyEquivalent ?_ rfl).mp ((eq_tensor hP gB gC hm).comp_left x)).trans
    ((congrArg₂ AreNaturallyEquivalent ?_ ?_).mp h)
  · refine (cancel_mono (underlying qT).ι).1 ?_
    rw [← hx]
    rfl
  · have hb := key gB (v := y ≫ barEnds _ _ _ ≫ fst _ _ ≫ b)
      (w := y ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ rightModuleOfFunctor.source _ _) hb
      (by simp only [Category.assoc, hb']; rfl)
    have hc := key gC (v := y ≫ barEnds _ _ _ ≫ snd _ _ ≫ c)
      (w := y ≫ (fibre _ _).ι ≫ pullback.snd _ _ ≫ leftModuleOfFunctor.source _ _) hc
      (by simp only [Category.assoc, hc']; rfl)
    have hx := CartesianMonoidalCategory.hom_ext
      (x ≫ lift (fstFamily _ _ _ _ 0) (sndFamily _ _ _ _ 0) ≫
        (fibreMap hB gB (NFin.pt 1) ⊗ₘ fibreMap hC gC (NFin.pt 1)))
      (y ≫ barEnds _ _ _ ≫ (b ⊗ₘ c) ≫ (associativeUnderlying qT ⊗ₘ associativeUnderlying qT))
      (by simpa using hb) (by simpa using hc)
    simpa only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] using (hx =≫ m).symm
  · simp only [Category.assoc]

end ExteriorProduct

/-! ### Examples -/

section Sheaves

open DerivedGeometry Prestack

attribute [local instance] quasicategory_dgAlgebra

variable {k : Type u} [CommRing k] [Algebra ℚ k] {S X Y Z : Prestack k}

/-- **Sheaves**: for prestacks `X` and `Y` over `S` and a prestack `Z` over both, the sheaves on `X`
and on `Y` have an external tensor product with values in the sheaves on `Z`, over those on `S`. -/
theorem exists_externalTensorProduct_sheaves (p : Z ⟶ X) (q : Z ⟶ Y) (f : X ⟶ S) (g : Y ⟶ S)
    (h : p ≫ f = q ≫ g) :
    ∃ P, IsExternalTensorProduct (qcohProj X) (qcohProj Y) (qcohProj Z) (Prestack.pullback f)
      (Prestack.pullback g) (Prestack.pullback (p ≫ f)) (Prestack.pullback p)
      (Prestack.pullback q) P := by
  have hq := isCoCartesianFamily_moduleFamilyProj k
  rw [Prestack.pullback_comp]
  exact exists_externalTensorProduct (isSymmetricMonoidal_qcohProj hq S)
    (isSymmetricMonoidal_qcohProj hq X) (isSymmetricMonoidal_qcohProj hq Y)
    (isSymmetricMonoidal_qcohProj hq Z) (isSymMonFunctor_pullback hq f)
    (isSymMonFunctor_pullback hq g) (isSymMonFunctor_pullback hq p) (isSymMonFunctor_pullback hq q)
    (by rw [← Prestack.pullback_comp, h, Prestack.pullback_comp])

/-- **The formula for sheaves**: the external tensor product of sheaves `F` on `X` and `G` on `Y` is
`p^* F ⊗ q^* G`. -/
theorem sheaves_eq_tensor {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    {P : functorPairs (qcohProj X) (qcohProj Y) (Prestack.pullback f) (Prestack.pullback g) ⟶
      functorModule (qcohProj Z) (Prestack.pullback (p ≫ f))}
    (hP : IsExternalTensorProduct _ _ _ _ _ _ (Prestack.pullback p) (Prestack.pullback q) P)
    {m : (QCoh Z : SSet.{u + 1}) ⊗ (QCoh Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})}
    (hm : SymmetricMonoidalInfinityCategory.IsTensorProduct ⟨_, qcohProj Z, hP.1.2.2.2⟩ m) :
    AreNaturallyEquivalent
      (fibreMapOver (NMarked.relabel NMarked.keepBoth) P hP.comp_toBase (NMarked.pt 0) ≫
        functorModuleFamily _ _ 0)
      (lift (fstFamily _ _ _ _ 0) (sndFamily _ _ _ _ 0) ≫
        (underlyingPullback p ⊗ₘ underlyingPullback q) ≫ m) :=
  eq_tensor hP (pullback_proj p) (pullback_proj q) hm

/-- **The diagonal** `d` of `X` pulls the external tensor product of two sheaves `F` and `G` on `X`
back to `F ⊗ G`. -/
theorem diagonal_sheaves {p q : Z ⟶ X} {f g : X ⟶ S} {d : X ⟶ Z} (hp : d ≫ p = 𝟙 X)
    (hq : d ≫ q = 𝟙 X)
    {P : functorPairs (qcohProj X) (qcohProj X) (Prestack.pullback f) (Prestack.pullback g) ⟶
      functorModule (qcohProj Z) (Prestack.pullback (p ≫ f))}
    (hP : IsExternalTensorProduct _ _ _ _ _ _ (Prestack.pullback p) (Prestack.pullback q) P)
    {m : (QCoh X : SSet.{u + 1}) ⊗ (QCoh X : SSet.{u + 1}) ⟶ (QCoh X : SSet.{u + 1})}
    (hm : SymmetricMonoidalInfinityCategory.IsTensorProduct ⟨_, qcohProj X, hP.1.2.1⟩ m) :
    AreNaturallyEquivalent
      ((fibreMapOver (NMarked.relabel NMarked.keepBoth) P hP.comp_toBase (NMarked.pt 0) ≫
        functorModuleFamily _ _ 0) ≫ underlyingPullback d)
      (lift (fstFamily _ _ _ _ 0) (sndFamily _ _ _ _ 0) ≫ m) := by
  let C : SymmetricMonoidalInfinityCategory := ⟨_, qcohProj Z, hP.1.2.2.2⟩
  let D : SymmetricMonoidalInfinityCategory := ⟨_, qcohProj X, hP.1.2.1⟩
  have := D.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (underlying D.proj : SSet.{u + 1}) := quasicategory_fibre _ _
  have : Quasicategory (QCoh X : SSet.{u + 1}) := this
  have id {r : Z ⟶ X} (hr : d ≫ r = 𝟙 X) : underlyingPullback r ≫ underlyingPullback d = 𝟙 _ := by
    rw [← cancel_mono (QCoh X).ι, Category.assoc, underlyingPullback, underlyingPullback,
      Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Category.assoc, ← Prestack.pullback_comp, hr,
      Prestack.pullback_id, Category.comp_id, Category.id_comp]
  obtain ⟨n, hn⟩ := FoundationalLemmas.exists_isTensorProduct C
  refine ((sheaves_eq_tensor hP hn).comp_right (underlyingPullback d)).trans
    ((congrArg₂ AreNaturallyEquivalent ?_ ?_).mp
      (Operators.areNaturallyEquivalent_lift_comp_tensor (C := C) (D := D)
        (isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) d) hn hm
        (fstFamily _ _ _ _ 0 ≫ underlyingPullback p)
        (sndFamily _ _ _ _ 0 ≫ underlyingPullback q)).symm)
  · rw [lift_map_assoc]
    rfl
  · refine congrArg (· ≫ m) (congrArg₂ lift ?_ ?_)
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (id hp)).trans (Category.comp_id _))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (id hq)).trans (Category.comp_id _))

/-- The external tensor products of sheaves on `X` and on `Y` over `S`, with values in the sheaves
on `Z`. -/
abbrev IsSheafProduct (p : Z ⟶ X) (q : Z ⟶ Y) (f : X ⟶ S) (g : Y ⟶ S)
    (P : functorPairs (qcohProj X) (qcohProj Y) (Prestack.pullback f) (Prestack.pullback g) ⟶
      functorModule (qcohProj Z) (Prestack.pullback (p ≫ f))) : Prop :=
  IsExternalTensorProduct _ _ _ _ _ _ (Prestack.pullback p) (Prestack.pullback q) P

/-- **The value at two sheaves** `F` on `X` and `G` on `Y` is `p^* F ⊗ q^* G`. -/
theorem isTensorOf_sheaves {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    {P : functorPairs (qcohProj X) (qcohProj Y) (Prestack.pullback f) (Prestack.pullback g) ⟶
      functorModule (qcohProj Z) (Prestack.pullback (p ≫ f))} (hP : IsSheafProduct p q f g P)
    {F : (QCohTensor X : SSet.{u + 1}) _⦋0⦌} {G : (QCohTensor Y : SSet.{u + 1}) _⦋0⦌}
    {t : (QCohTensor Z : SSet.{u + 1}) _⦋0⦌} (h : HasValue P F G t) :
    IsTensorOf (qcohProj Z) ![(Prestack.pullback p).app _ F, (Prestack.pullback q).app _ G] t := by
  obtain ⟨x, hx, rfl, rfl, rfl⟩ := h
  exact hP.isTensorOf hx

/-- **The diagonal** `d` of `X` pulls this value back to `F ⊗ G`. -/
theorem isTensorOf_diagonal {p q : Z ⟶ X} {f g : X ⟶ S} {d : X ⟶ Z} (hp : d ≫ p = 𝟙 X)
    (hq : d ≫ q = 𝟙 X)
    {P : functorPairs (qcohProj X) (qcohProj X) (Prestack.pullback f) (Prestack.pullback g) ⟶
      functorModule (qcohProj Z) (Prestack.pullback (p ≫ f))} (hP : IsSheafProduct p q f g P)
    {F G : (QCohTensor X : SSet.{u + 1}) _⦋0⦌} {t : (QCohTensor Z : SSet.{u + 1}) _⦋0⦌}
    (h : HasValue P F G t) :
    IsTensorOf (qcohProj X) ![F, G] ((Prestack.pullback d).app _ t) := by
  have key {r : Z ⟶ X} (hr : d ≫ r = 𝟙 X) (F : (QCohTensor X : SSet.{u + 1}) _⦋0⦌) :
      (Prestack.pullback d).app _ ((Prestack.pullback r).app _ F) = F := by
    rw [← NatTrans.comp_app_apply, ← Prestack.pullback_comp, hr, Prestack.pullback_id]
    rfl
  exact (congrArg (IsTensorOf _ · _) (funext (Fin.forall_fin_two.2 ⟨key hp F, key hq G⟩))).mp
    ((isTensorOf_sheaves hP h).map
      (isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) d))

end Sheaves

section Elements

open MonoidalPoset OrderedMonoidModule

variable {G : Type u} [CommMonoid G] [PartialOrder G] [MulLeftMono G]

/-- **Elements**: in a monoidal poset, over the point, the external tensor product of `b` and `c` is
`b * c`. -/
theorem value_elements {P : functorPairs (proj G) (proj G) (unitMap G) (unitMap G) ⟶
      functorModule (proj G) (unitMap G)}
    (hP : IsExternalTensorProduct (proj G) (proj G) (proj G) (unitMap G) (unitMap G) (unitMap G)
      (𝟙 _) (𝟙 _) P) (b c : G) :
    (pair b c ≫ P ≫ functorModule.marked (proj G) (unitMap G)).app _ (NMarked.pt 0) =
      point (b * c) :=
  value_pair hP b c

/-- **Units**: of the maps from the pairs of two copies of the point to a monoidal poset that are
constant at an element `t`, that of the unit alone is the external tensor product. -/
theorem isExternalTensorProduct_constant_iff (t : G) :
    IsExternalTensorProduct (𝟙 NFin.{u}) (𝟙 NFin) (proj G) (𝟙 NFin) (𝟙 NFin) (unitMap G)
      (unitMap G) (unitMap G) (PointPairs.constant t) ↔ t = 1 :=
  MonoidalPoset.isExternalTensorProduct_constant_iff t

end Elements

end InfinityCat.ModuleExteriorProductSanity
