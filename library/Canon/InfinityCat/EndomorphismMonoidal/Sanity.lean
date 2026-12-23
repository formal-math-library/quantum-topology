/-
Tests of the composition monoidal structure on endofunctors and of its action.
-/
import Canon.InfinityCat.EndomorphismMonoidal
import Canon.InfinityCat.MonoidalTensor
import Canon.Lemmas.InfinityCat.Monadicity.EndofunctorPowers
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre
import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.Thickening

/-!
# Tests of endofunctors under composition

For a quasicategory `C` the composition structure is a monoidal infinity-category whose
underlying infinity-category is `Fun(C, C)` and whose tensor product of `f` and `g` is `f ∘ g`.
The action has underlying infinity-category `C` and acts by evaluation.
-/

namespace InfinityCat

namespace EndomorphismMonoidalSanity

universe u

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
open Monadicity

noncomputable section

variable (C : SSet.{u})

/-- The object of the small `Δᵒᵖ` at a family of simplices. -/
abbrev small (I : Fin 1 → SimplexCategory) : SmallDeltaOp.{u} :=
  AsSmall.up.obj (op (DeltaN.of I))

/-- The morphism of the small `Δᵒᵖ` given by a map of simplices. -/
abbrev smallHom {I J : Fin 1 → SimplexCategory}
    (φ : DeltaN.of.{u} J ⟶ DeltaN.of I) : small.{u} I ⟶ small J :=
  AsSmall.up.map φ.op

/-- The edge of `N(Δᵒᵖ)` of a map of simplices comes from the small nerve. -/
theorem toNDelta_homEdge {I J : Fin 1 → SimplexCategory}
    (φ : DeltaN.of.{u} J ⟶ DeltaN.of I) :
    SmallDeltaOp.toNDelta.app _ (homEdge (smallHom φ)) = ComposableArrows.mk₁ φ.op :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The component at the identity of an included value is the value. -/
theorem family_valueIncl {I : Type u} [SmallCategory I] (F : I ⥤ SSet.{u}) (X : I)
    {k : SimplexCategory} (x : (F.obj X).obj (op k)) :
    (show Export.RelativeNerveSimplex F k from (valueIncl F X).app (op k) x).family k (𝟙 k) =
      x :=
  (map_eqToHom_heq F rfl _).eq.trans ((F.obj X).map_id_apply _ x)

/-! ### The underlying infinity-categories -/

/-- A family of one endofunctor is an endofunctor. -/
def powerOneIso : endofunctorPower C 1 ≅ (ihom C).obj C where
  hom := { app := fun _ => ↾fun U => U 0 }
  inv := { app := fun _ => ↾fun f _ => f }
  hom_inv_id := by
    ext k U
    exact funext fun i => congrArg U (Subsingleton.elim _ _)

/-- A family of no endofunctor carries no information. -/
def powerZeroProdIso : endofunctorPower C 0 ⊗ C ≅ C where
  hom := snd _ _
  inv := lift { app := fun _ => ↾fun _ (i : Fin 0) => Fin.elim0 i
                naturality := fun _ _ _ =>
                  ConcreteCategory.hom_ext _ _ fun _ => funext fun i : Fin 0 => Fin.elim0 i } (𝟙 C)
  hom_inv_id := by
    ext k z <;> first | rfl | exact funext fun i : Fin 0 => Fin.elim0 i
  inv_hom_id := lift_snd _ _

/-- The fibre of the composition structure over a family of simplices: the families of
endofunctors. -/
def compositionIso (I : Fin 1 → SimplexCategory) :
    endofunctorPower C (I 0).len ≅ (fibre (compositionMonoidal C) (NDelta.pt I) : SSet.{u}) :=
  fibreValueIso (compositionDiagram C) SmallDeltaOp.toNDelta (small I)

/-- The fibre of the action over a family of simplices: the families of endofunctors with a
marked entry. -/
def evaluationIso (I : Fin 1 → SimplexCategory) :
    endofunctorPower C (I 0).len ⊗ C ≅
      (fibre (evaluationAction C ≫ compositionMonoidal C) (NDelta.pt I) : SSet.{u}) :=
  fibreValueIso (evaluationDiagram C) SmallDeltaOp.toNDelta (small I)

/-- The underlying infinity-category of the composition structure is `Fun(C, C)`. -/
def endofunctorsIso :
    (ihom C).obj C ≅ (deltaUnderlying 1 (compositionMonoidal C) : SSet.{u}) :=
  (powerOneIso C).symm ≪≫ compositionIso C fun _ => ⦋1⦌

/-- The underlying infinity-category of the action is `C`. -/
def underlyingIso :
    C ≅ (tensoredUnderlying (compositionMonoidal C) (evaluationAction C) : SSet.{u}) :=
  (powerZeroProdIso C).symm ≪≫ evaluationIso C fun _ => ⦋0⦌

/-- The map to `C` of the underlying infinity-category of the action is the isomorphism. -/
theorem underlyingIso_hom_evaluationUnderlying :
    (underlyingIso C).hom ≫ evaluationUnderlying C = 𝟙 C := by
  ext k x
  exact congrArg Prod.snd (family_valueIncl (evaluationDiagram C) (small fun _ => ⦋0⦌)
    (k := k.unop) ((powerZeroProdIso C).inv.app k x))

/-! ### The monoidal structure -/

variable [Quasicategory C]


/-- The composition structure is a coCartesian fibration. -/
theorem isCoCartesianFibration_compositionMonoidal :
    IsCoCartesianFibration (compositionMonoidal C) :=
  isCoCartesianFibration_proj_comp (quasicategory_compositionDiagram C) _

/-- The functor between fibres given by composing entries over intervals. -/
def transport {I J : Fin 1 → SimplexCategory} (φ : DeltaN.of.{u} J ⟶ DeltaN.of I) :
    (fibre (compositionMonoidal C) (NDelta.pt I) : SSet.{u}) ⟶
      fibre (compositionMonoidal C) (NDelta.pt J) :=
  (compositionIso C I).inv ≫ endofunctorPowerMap C (φ 0).toOrderHom ≫ (compositionIso C J).hom

/-- Composing entries over intervals is the associated functor. -/
theorem isAssociatedFunctor_transport {I J : Fin 1 → SimplexCategory}
    (φ : DeltaN.of.{u} J ⟶ DeltaN.of I) :
    IsAssociatedFunctor (compositionMonoidal C) (nerve.edgeMk φ.op) (transport C φ) :=
  isAssociatedFunctor_fibreTransport (F := compositionDiagram C) (e := SmallDeltaOp.toNDelta)
    (smallHom φ) (quasicategory_compositionDiagram C) _ (toNDelta_homEdge φ).symm

variable {C}

/-- The product over the whole interval of length two. -/
theorem segProd_two {M : Type u} [Monoid M] (U : Fin 2 → M) :
    MonoidNerve.segProd U 0 2 = U 0 * U 1 := by
  rw [← MonoidNerve.segProd_mul U (a := 0) (b := 1) (c := 2) (by decide) (by decide),
    MonoidNerve.segProd_succ U 0 (by decide), MonoidNerve.segProd_succ U 1 (by decide)]
  rfl

omit [Quasicategory C] in
/-- The cell picks out its entry. -/
theorem barMap_cell {k : SimplexCategoryᵒᵖ} {n : ℕ} (U : Fin n → EndofunctorSimplex C k)
    (i : Fin n) (j : Fin 1) :
    MonoidNerve.barMap (SimplexCategory.mkOfSucc i).toOrderHom U j = U i := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact MonoidNerve.segProd_succ U i i.isLt

variable (C)

/-- A map into a product is invertible when its components are jointly bijective. -/
theorem isIso_piLift {ι : Type} {X : SSet.{u}} {Z : ι → SSet.{u}} (f : ∀ c, X ⟶ Z c)
    (h : ∀ k, Function.Bijective fun (x : X.obj k) c => (f c).app k x) : IsIso (Pi.lift f) := by
  have hs : ∀ k (v : ∀ c, (Z c).obj k) c,
      (f c).app k ((Equiv.ofBijective _ (h k)).symm v) = v c :=
    fun k v c => congrFun ((Equiv.ofBijective _ (h k)).apply_symm_apply v) c
  let g : ∏ᶜ Z ⟶ X :=
    { app := fun k => ↾fun z => (Equiv.ofBijective _ (h k)).symm fun c => (Pi.π Z c).app k z
      naturality := fun k l θ => ConcreteCategory.hom_ext _ _ fun z => (h l).injective <| by
        funext c
        refine (hs l _ c).trans ?_
        refine (NatTrans.naturality_apply (Pi.π Z c) θ z).trans ?_
        exact (congrArg ((Z c).map θ) (hs k (fun c => (Pi.π Z c).app k z) c)).symm.trans
          (NatTrans.naturality_apply (f c) θ _).symm }
  refine ⟨g, ?_, Pi.hom_ext _ _ fun c => ?_⟩
  · ext k x
    refine (h k).injective (funext fun c => (hs k _ c).trans ?_)
    exact congr($(NatTrans.congr_app (Pi.lift_π f c) k) x)
  · rw [Category.assoc, Pi.lift_π, Category.id_comp]
    ext k z
    exact hs k _ c

omit [Quasicategory C] in
/-- Composing entries over intervals, read on families. -/
theorem hom_transport_inv {I J : Fin 1 → SimplexCategory}
    (φ : DeltaN.of.{u} J ⟶ DeltaN.of I) :
    (compositionIso C I).hom ≫ transport C φ ≫ (compositionIso C J).inv =
      endofunctorPowerMap C (φ 0).toOrderHom := by
  rw [transport, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id]

omit [Quasicategory C] in
/-- The cells read off the entries of a family. -/
theorem cell_transport (I : Fin 1 → SimplexCategory) (c : DeltaN.Cell I) (k : SimplexCategoryᵒᵖ)
    (U : (endofunctorPower C (I 0).len).obj k) :
    (compositionIso C fun _ => ⦋1⦌).inv.app k
        ((transport C (DeltaN.cellHom I c)).app k ((compositionIso C I).hom.app k U)) =
      fun _ => U (c 0) :=
  (congr($(NatTrans.congr_app (hom_transport_inv C (DeltaN.cellHom I c)) k) U)).trans
    (funext fun j => barMap_cell U (c 0) j)

omit [Quasicategory C] in
/-- The Segal map of the composition structure is an isomorphism. -/
theorem isIso_segal (I : Fin 1 → SimplexCategory) :
    IsIso (Pi.lift fun c : DeltaN.Cell I => transport C (DeltaN.cellHom I c)) := by
  refine isIso_piLift _ fun k => ⟨fun x y hxy => ?_, fun v => ?_⟩
  · have hinj : Function.Injective ((compositionIso C I).inv.app k) :=
      ((compositionIso C I).app k).toEquiv.symm.injective
    obtain ⟨U, rfl⟩ := ((compositionIso C I).app k).toEquiv.surjective x
    obtain ⟨V, rfl⟩ := ((compositionIso C I).app k).toEquiv.surjective y
    refine congrArg _ (funext fun i => ?_)
    have h := congrArg (fun z => (compositionIso C fun _ => ⦋1⦌).inv.app k z 0)
      (congrFun hxy ((Equiv.piUnique fun k => Fin (I k).len).symm i))
    have hi := (Equiv.piUnique fun k => Fin (I k).len).apply_symm_apply i
    exact (congrArg U hi).symm.trans (((congrFun (cell_transport C I _ k U) 0).symm.trans h).trans
      ((congrFun (cell_transport C I _ k V) 0).trans (congrArg V hi)))
  · let U : (endofunctorPower C (I 0).len).obj k := fun i =>
      (compositionIso C fun _ => ⦋1⦌).inv.app k
        (v ((Equiv.piUnique fun k => Fin (I k).len).symm i)) 0
    refine ⟨(compositionIso C I).hom.app k U, funext fun c => ?_⟩
    refine ((compositionIso C fun _ => ⦋1⦌).app k).toEquiv.symm.injective ?_
    refine (cell_transport C I c k U).trans (funext fun j => ?_)
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact congrArg (fun d => (compositionIso C fun _ => ⦋1⦌).inv.app k (v d) 0)
      ((Equiv.piUnique fun k => Fin (I k).len).symm_apply_apply c)

/-- **Composition makes the endofunctors of a quasicategory a monoidal infinity-category.** -/
theorem isDeltaMonoidal_compositionMonoidal : IsDeltaMonoidal 1 (compositionMonoidal C) where
  isCoCartesianFibration := isCoCartesianFibration_compositionMonoidal C
  segal I := by
    have := (isCoCartesianFibration_compositionMonoidal C).1
    exact ⟨fun c => transport C (DeltaN.cellHom I c),
      fun c => isAssociatedFunctor_transport C (DeltaN.cellHom I c),
      @isEquivalence_of_isIso _ _ _ (isIso_segal C I) _⟩

omit [Quasicategory C] in
/-- The map of a composite of endofunctors is the composite of the maps, the right factor
first. -/
theorem homVertexEquiv_symm_mul (f g : EndofunctorSimplex C (op ⦋0⦌)) :
    (homVertexEquiv C C).symm (f * g) =
      (homVertexEquiv C C).symm g ≫ (homVertexEquiv C C).symm f := by
  ext k x
  rfl

/-- A vertex of the underlying infinity-category as an endofunctor. -/
def vertexEndofunctor (v : (deltaUnderlying 1 (compositionMonoidal C) : SSet.{u}) _⦋0⦌) : C ⟶ C :=
  (homVertexEquiv C C).symm ((endofunctorsIso C).inv.app _ v)

/-- Two maps to the endofunctors as a map to the families of two. -/
def pairMap {A : SSet.{u}} (f g : A ⟶ (ihom C).obj C) : A ⟶ endofunctorPower C 2 where
  app k := ↾fun z => ![f.app k z, g.app k z]
  naturality k l θ := ConcreteCategory.hom_ext _ _ fun z => funext fun i => by
    fin_cases i
    · exact NatTrans.naturality_apply f θ z
    · exact NatTrans.naturality_apply g θ z

/-- A pair of objects of the underlying infinity-category as an object over `[2]`. -/
def pairing :
    (deltaUnderlying 1 (compositionMonoidal C) : SSet.{u}) ⊗
        (deltaUnderlying 1 (compositionMonoidal C) : SSet.{u}) ⟶
      (fibre (compositionMonoidal C) (NDelta.pt fun _ => ⦋2⦌) : SSet.{u}) :=
  pairMap C (fst _ _ ≫ (endofunctorsIso C).inv) (snd _ _ ≫ (endofunctorsIso C).inv) ≫
    (compositionIso C fun _ => ⦋2⦌).hom

omit [Quasicategory C] in
/-- The functor of the `i`-th cell reads off the `i`-th factor of a pair. -/
theorem transport_pairing (i : Fin 2) (k : SimplexCategoryᵒᵖ)
    (z : ((deltaUnderlying 1 (compositionMonoidal C) : SSet.{u}) ⊗
      (deltaUnderlying 1 (compositionMonoidal C) : SSet.{u})).obj k) :
    (transport C (DeltaN.cellHom (fun _ => ⦋2⦌) fun _ => i)).app k ((pairing C).app k z) =
      ![z.1, z.2] i := by
  refine ((endofunctorsIso C).app k).toEquiv.symm.injective ?_
  refine (congrFun (cell_transport C _ (fun _ => i) k _) 0).trans ?_
  fin_cases i <;> rfl

omit [Quasicategory C] in
/-- The two cells recover an object over `[2]`. -/
theorem pairing_transport :
    lift (transport C (DeltaN.cellHom (fun _ => ⦋2⦌) fun _ => (0 : Fin 2)))
        (transport C (DeltaN.cellHom (fun _ => ⦋2⦌) fun _ => (1 : Fin 2))) ≫ pairing C = 𝟙 _ := by
  ext k x
  obtain ⟨U, rfl⟩ := ((compositionIso C fun _ => ⦋2⦌).app k).toEquiv.surjective x
  refine congrArg ((compositionIso C fun _ => ⦋2⦌).hom.app k) (funext fun i => ?_)
  fin_cases i
  · exact congrFun (cell_transport C (fun _ => ⦋2⦌) (fun _ => (0 : Fin 2)) k U) 0
  · exact congrFun (cell_transport C (fun _ => ⦋2⦌) (fun _ => (1 : Fin 2)) k U) 0

/-- **The tensor product is composition, the second factor first.** -/
theorem exists_isMonoidalProduct_comp :
    ∃ T, IsMonoidalProduct (compositionMonoidal C) T ∧
      ∀ a b, vertexEndofunctor C (T.app (op ⦋0⦌) (a, b)) =
        vertexEndofunctor C b ≫ vertexEndofunctor C a := by
  refine ⟨pairing C ≫ transport C (show DeltaN.of.{u} (fun _ : Fin 1 => ⦋1⦌) ⟶
      DeltaN.of fun _ => ⦋2⦌ from fun _ => SimplexCategory.δ 1),
    ⟨isDeltaMonoidal_compositionMonoidal C,
      transport C (DeltaN.cellHom (fun _ => ⦋2⦌) fun _ => (0 : Fin 2)),
      transport C (DeltaN.cellHom (fun _ => ⦋2⦌) fun _ => (1 : Fin 2)), _, pairing C,
      isAssociatedFunctor_transport C _, isAssociatedFunctor_transport C _,
      isAssociatedFunctor_transport C _, ?_, ?_, areNaturallyEquivalent_refl _⟩, fun a b => ?_⟩
  · exact (congrArg (AreNaturallyEquivalent (𝟙 _)) (pairing_transport C)).mpr
      (areNaturallyEquivalent_refl _)
  · have : pairing C ≫ lift (transport C (DeltaN.cellHom (fun _ => ⦋2⦌) fun _ => (0 : Fin 2)))
        (transport C (DeltaN.cellHom (fun _ => ⦋2⦌) fun _ => (1 : Fin 2))) = 𝟙 _ := by
      ext k z
      · exact transport_pairing C 0 k z
      · exact transport_pairing C 1 k z
    exact (congrArg (fun g => AreNaturallyEquivalent g (𝟙 _)) this).mpr
      (areNaturallyEquivalent_refl _)
  · refine Eq.trans (congrArg (homVertexEquiv C C).symm ?_) (homVertexEquiv_symm_mul C _ _)
    refine (congrFun (congr($(NatTrans.congr_app (hom_transport_inv C
      (show DeltaN.of.{u} (fun _ : Fin 1 => ⦋1⦌) ⟶ DeltaN.of fun _ => ⦋2⦌ from
        fun _ => SimplexCategory.δ 1)) _)
      ((pairMap C (fst _ _ ≫ (endofunctorsIso C).inv) (snd _ _ ≫ (endofunctorsIso C).inv)).app
        (op ⦋0⦌) (a, b)))) 0).trans ?_
    change MonoidNerve.segProd _ 0 2 = _
    exact segProd_two _

/-! ### The action -/

/-- An invertible edge of `N(Δᵒᵖ)` is degenerate. -/
theorem eq_σ_of_invStruct {a b : (NDelta.{u} 1) _⦋0⦌} {f : Edge a b} (h : Nonempty f.InvStruct) :
    f.edge = (NDelta.{u} 1).σ 0 a := by
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective b
  obtain ⟨φ, rfl⟩ := nerve.edgeMk_surjective f
  obtain ⟨J⟩ := h
  obtain ⟨ψ, hψ⟩ := nerve.edgeMk_surjective J.inv
  have h₁ : φ ≫ ψ = 𝟙 X := (nerve.nonempty_compStruct_iff φ ψ (𝟙 X)).1 (by
    rw [nerve.edgeMk_id, hψ]; exact ⟨J.homInvId⟩)
  have h₂ : ψ ≫ φ = 𝟙 Y := (nerve.nonempty_compStruct_iff ψ φ (𝟙 Y)).1 (by
    rw [nerve.edgeMk_id, hψ]; exact ⟨J.invHomId⟩)
  let i : X.unop.shape 0 ≅ Y.unop.shape 0 :=
    { hom := ψ.unop 0
      inv := φ.unop 0
      hom_inv_id := congrArg (fun g : X ⟶ X => g.unop 0) h₁
      inv_hom_id := congrArg (fun g : Y ⟶ Y => g.unop 0) h₂ }
  obtain rfl : X = Y := by
    obtain ⟨⟨I⟩⟩ := X
    obtain ⟨⟨J'⟩⟩ := Y
    exact congrArg (fun K => op (ULift.up K)) (funext fun j => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact SimplexCategory.skeletal ⟨i⟩)
  have hφ : φ = 𝟙 X := Quiver.Hom.unop_inj (funext fun j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact @SimplexCategory.eq_id_of_isIso _ _ (i.isIso_inv))
  subst hφ
  exact (nerve.σ_zero_nerveEquiv_symm X).symm

omit [Quasicategory C] in
/-- Included values are sent by the action to included families. -/
theorem valueIncl_evaluationAction (X : SmallDeltaOp.{u}) :
    valueIncl (evaluationDiagram C) X ≫ evaluationAction C =
      fst (endofunctorPower C X.len) C ≫ valueIncl (compositionDiagram C) X := by
  ext k z
  refine simplex_ext rfl fun l θ => ?_
  refine (map_eqToHom_heq (compositionDiagram C) rfl _).eq.trans ?_
  refine (congrArg Prod.fst (map_eqToHom_heq (evaluationDiagram C) rfl _).eq).trans ?_
  exact (map_eqToHom_heq (compositionDiagram C) rfl _).eq.symm

omit [Quasicategory C] in
/-- On the fibres the action forgets the marked entry. -/
theorem evaluationIso_fibreMap (I : Fin 1 → SimplexCategory) :
    (evaluationIso C I).hom ≫ fibreMap (evaluationAction C) rfl (NDelta.pt I) =
      fst (endofunctorPower C (I 0).len) C ≫ (compositionIso C I).hom := by
  rw [← cancel_mono (fibre (compositionMonoidal C) (NDelta.pt I)).ι, Category.assoc,
    Category.assoc]
  exact valueIncl_evaluationAction C (small I)

/-- The composite of the action with the projection is a coCartesian fibration. -/
theorem isCoCartesianFibration_evaluation :
    IsCoCartesianFibration (evaluationAction C ≫ compositionMonoidal C) :=
  (congrArg IsCoCartesianFibration (evaluationAction_comp C)).mpr
    (isCoCartesianFibration_proj_comp (quasicategory_evaluationDiagram C) _)

/-- The action is an inner fibration. -/
theorem innerFibration_evaluationAction : InnerFibration (evaluationAction C) :=
  innerFibration_nerveMapNat (forgetMarked C) fun _ => innerFibration_fst _ C

/-- The action is an isofibration: an invertible edge lies over a point, and lifts with its
marked entry constant. -/
theorem isIsofibration_evaluationAction : IsIsofibration (evaluationAction C) := by
  have := (isCoCartesianFibration_compositionMonoidal C).1
  have := innerFibration_evaluationAction C
  have : Quasicategory (NDelta.{u} 1) := by unfold NDelta; infer_instance
  have : Quasicategory (compositionTotal C) := quasicategory_of_innerFibration (compositionMonoidal C)
  refine ⟨quasicategory_of_innerFibration (evaluationAction C), this, inferInstance,
    fun x y f hf => ?_⟩
  let v := (compositionMonoidal C).app _ ((evaluationAction C).app _ x)
  let I : Fin 1 → SimplexCategory := (nerveEquiv v).unop.shape
  have hv : v = NDelta.pt I := ComposableArrows.ext₀ rfl
  have hfσ : (compositionMonoidal C).app _ f.edge = (NDelta.{u} 1).σ 0 (NDelta.pt I) :=
    (eq_σ_of_invStruct ⟨hf.some.map (compositionMonoidal C)⟩).trans (congrArg _ hv)
  have hmem : f.edge ∈ (fibre (compositionMonoidal C) (NDelta.pt I)).obj (op ⦋1⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, hfσ.symm⟩
  let e₀ : (fibre (compositionMonoidal C) (NDelta.pt I) : SSet.{u}) _⦋1⦌ := ⟨f.edge, hmem⟩
  obtain ⟨K⟩ := IsCoCartesianEdge.invStruct_fibre (Edge.mk' e₀)
    (isCoCartesianEdge_of_invStruct (compositionMonoidal C) ⟨hf.some.ofEq rfl⟩)
  have hxmem : x ∈ (fibre (evaluationAction C ≫ compositionMonoidal C) (NDelta.pt I)).obj
      (op ⦋0⦌) := (vertex_mem_fibre_iff _ _ _).2 hv
  let z := (evaluationIso C I).inv.app _ ⟨x, hxmem⟩
  let m : (fibre (compositionMonoidal C) (NDelta.pt I) : SSet.{u}) ⟶
      (fibre (evaluationAction C ≫ compositionMonoidal C) (NDelta.pt I) : SSet.{u}) :=
    lift (compositionIso C I).inv (SSet.const z.2) ≫ (evaluationIso C I).hom
  have hm : m ≫ fibreMap (evaluationAction C) rfl (NDelta.pt I) = 𝟙 _ := by
    rw [Category.assoc, evaluationIso_fibreMap, lift_fst_assoc, Iso.inv_hom_id]
  let E := ((Edge.mk' e₀).map m).map
    (fibre (evaluationAction C ≫ compositionMonoidal C) (NDelta.pt I)).ι
  have hsrc : ((evaluationIso C I).hom.app _ z).1 = x :=
    congrArg Subtype.val (congr($(NatTrans.congr_app (evaluationIso C I).inv_hom_id _)
      (⟨x, hxmem⟩ : (fibre (evaluationAction C ≫ compositionMonoidal C) (NDelta.pt I) : SSet.{u})
        _⦋0⦌)))
  have hd : (compositionIso C I).inv.app _
      ((fibre (compositionMonoidal C) (NDelta.pt I) : SSet.{u}).δ 1 e₀) = z.1 := by
    have h₁ : (fibre (compositionMonoidal C) (NDelta.pt I) : SSet.{u}).δ 1 e₀ =
        (fibreMap (evaluationAction C) rfl (NDelta.pt I)).app _ ((evaluationIso C I).hom.app _ z) :=
      Subtype.ext (f.src_eq.trans (congrArg ((evaluationAction C).app _) hsrc).symm)
    refine (congrArg _ (h₁.trans (congr($(NatTrans.congr_app (evaluationIso_fibreMap C I) _) z)))).trans ?_
    exact congr($(NatTrans.congr_app (compositionIso C I).hom_inv_id _) z.1)
  have hE₀ : (m.app _ ((fibre (compositionMonoidal C) (NDelta.pt I) : SSet.{u}).δ 1 e₀)).1 = x := by
    refine Eq.trans ?_ hsrc
    exact congrArg (fun w => ((evaluationIso C I).hom.app _ w).1) (Prod.ext hd (by
      change C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z.2 = z.2
      rw [SimplexCategory.hom_zero_zero (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0), op_id, C.map_id_apply]))
  refine ⟨_, Edge.mk E.edge (E.src_eq.trans hE₀) rfl, ⟨((K.map m).map _).ofEq rfl⟩, ?_⟩
  exact congrArg Subtype.val (congr($(NatTrans.congr_app hm _) e₀))

/-- Pushed edges exist at every vertex and are carried by the action to coCartesian edges. -/
theorem exists_push (x : (evaluationTotal C) _⦋0⦌) (f : (NDelta.{u} 1) _⦋1⦌)
    (hf : (NDelta.{u} 1).δ 1 f = (evaluationAction C ≫ compositionMonoidal C).app _ x) :
    ∃ e : (evaluationTotal C) _⦋1⦌, (evaluationTotal C).δ 1 e = x ∧
      (evaluationAction C ≫ compositionMonoidal C).app _ e = f ∧
      IsCoCartesianEdge (evaluationAction C ≫ compositionMonoidal C) e ∧
      IsCoCartesianEdge (compositionMonoidal C) ((evaluationAction C).app _ e) := by
  obtain ⟨P, Q, φ, rfl⟩ : ∃ (P Q : (DeltaN.{u} 1)ᵒᵖ) (φ : P ⟶ Q), f = ComposableArrows.mk₁ φ :=
    ⟨_, _, _, ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm⟩
  let X : SmallDeltaOp.{u} := AsSmall.up.obj P
  let Y : SmallDeltaOp.{u} := AsSmall.up.obj Q
  let g : X ⟶ Y := AsSmall.up.map φ
  have hx : x ∈ (fibre (Export.relativeNerve.proj (evaluationDiagram C) ≫ SmallDeltaOp.toNDelta)
      (SmallDeltaOp.toNDelta.app _ (objVertex X))).obj (op ⦋0⦌) := by
    refine (vertex_mem_fibre_iff _ _ _).2 ?_
    rw [← evaluationAction_comp]
    exact hf.symm.trans (ComposableArrows.ext₀ rfl)
  let z := (fibreValueIso (evaluationDiagram C) SmallDeltaOp.toNDelta X).inv.app _ ⟨x, hx⟩
  have hz : (valueIncl (evaluationDiagram C) X).app _ z = x :=
    congrArg Subtype.val (congr($(NatTrans.congr_app
      (fibreValueIso (evaluationDiagram C) SmallDeltaOp.toNDelta X).inv_hom_id _)
      (⟨x, hx⟩ : (fibre (Export.relativeNerve.proj (evaluationDiagram C) ≫ SmallDeltaOp.toNDelta)
        (SmallDeltaOp.toNDelta.app _ (objVertex X)) : SSet.{u}) _⦋0⦌)))
  let e := yonedaEquiv (lift (const z) (𝟙 Δ[1]) ≫ pushHom (evaluationDiagram C) g)
  have he : lift (const z) (𝟙 Δ[1]) ≫ pushHom (evaluationDiagram C) g ≫ evaluationAction C =
      lift (const z.1) (𝟙 Δ[1]) ≫ pushHom (compositionDiagram C) g := by
    ext k t
    refine simplex_ext rfl fun m θ => ?_
    refine (map_eqToHom_heq (compositionDiagram C) rfl _).eq.trans ?_
    rfl
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · refine (δ_one_component _ _).trans ?_
    rw [ι₀_pushHom]
    exact hz
  · rw [evaluationAction_comp, ← SSet.yonedaEquiv_comp, Category.assoc, ← Category.assoc (pushHom _ g),
      pushHom_proj, Category.assoc, lift_snd_assoc, Category.id_comp, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    exact toNDelta_homEdge φ.unop
  · exact (congrArg (fun q => IsCoCartesianEdge q e) (evaluationAction_comp C)).mpr
      (isCoCartesianEdge_comp_iso _ (isCoCartesianEdge_pushHom g (quasicategory_evaluationDiagram C) z))
  · refine isCoCartesianEdge_comp_iso _ ?_
    rw [← SSet.yonedaEquiv_comp, Category.assoc, he]
    exact isCoCartesianEdge_pushHom g (quasicategory_compositionDiagram C) z.1

/-- The action carries coCartesian edges to coCartesian edges: such an edge is a pushed one
followed by an invertible one. -/
theorem isCoCartesianEdge_evaluationAction (e : (evaluationTotal C) _⦋1⦌)
    (he : IsCoCartesianEdge (evaluationAction C ≫ compositionMonoidal C) e) :
    IsCoCartesianEdge (compositionMonoidal C) ((evaluationAction C).app _ e) := by
  let q := evaluationAction C ≫ compositionMonoidal C
  have hq : InnerFibration q := (isCoCartesianFibration_evaluation C).1
  have hp := (isCoCartesianFibration_compositionMonoidal C).1
  have : Quasicategory (NDelta.{u} 1) := by unfold NDelta; infer_instance
  have : Quasicategory (compositionTotal C) :=
    quasicategory_of_innerFibration (compositionMonoidal C)
  obtain ⟨e', hs, hb, hc, hc'⟩ := exists_push C ((evaluationTotal C).δ 1 e) (q.app _ e)
    (δ_naturality_apply q 1 e).symm
  obtain ⟨t, h₂, h₁, ht⟩ := hc.exists_two_simplex e hs.symm
    ((NDelta.{u} 1).σ 1 (q.app _ e))
    ((δ_comp_σ_succ_apply 1 _).trans hb.symm)
    (δ_comp_σ_self_apply 1 _)
  have hl : IsCoCartesianEdge q ((evaluationTotal C).δ 0 t) :=
    IsCoCartesianEdge.second_of_triangle hq t (by rw [h₂]; exact hc) (by rw [h₁]; exact he)
  have hd : q.app _ ((evaluationTotal C).δ 0 t) =
      (NDelta.{u} 1).σ 0 ((NDelta.{u} 1).δ 0 (q.app _ e)) := by
    rw [δ_naturality_apply, ht]
    exact δ_comp_σ_of_le_apply (n := 0) (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _
  obtain ⟨I⟩ := hl.invStruct_of_degenerate hd
  have hl' : IsCoCartesianEdge (compositionMonoidal C)
      ((compositionTotal C).δ 0 ((evaluationAction C).app _ t)) := by
    rw [← δ_naturality_apply]
    exact isCoCartesianEdge_of_invStruct _ ⟨(I.map (evaluationAction C)).ofEq rfl⟩
  have h := IsCoCartesianEdge.long_of_triangle hp ((evaluationAction C).app _ t)
    (by rw [← δ_naturality_apply, h₂]; exact hc') hl'
  rwa [← δ_naturality_apply, h₁] at h

/-- The functor between fibres of the action given by a map of simplices. -/
def actionTransport {I J : Fin 1 → SimplexCategory} (φ : DeltaN.of.{u} J ⟶ DeltaN.of I) :
    (fibre (evaluationAction C ≫ compositionMonoidal C) (NDelta.pt I) : SSet.{u}) ⟶
      fibre (evaluationAction C ≫ compositionMonoidal C) (NDelta.pt J) :=
  (evaluationIso C I).inv ≫ endofunctorMarkedMap C (φ 0).toOrderHom ≫ (evaluationIso C J).hom

/-- Composing and evaluating is the associated functor. -/
theorem isAssociatedFunctor_actionTransport {I J : Fin 1 → SimplexCategory}
    (φ : DeltaN.of.{u} J ⟶ DeltaN.of I) :
    IsAssociatedFunctor (evaluationAction C ≫ compositionMonoidal C) (nerve.edgeMk φ.op)
      (actionTransport C φ) :=
  isAssociatedFunctor_fibreTransport (F := evaluationDiagram C) (e := SmallDeltaOp.toNDelta)
    (smallHom φ) (quasicategory_evaluationDiagram C) _ (toNDelta_homEdge φ).symm

omit [Quasicategory C] in
/-- Keeping the last vertex keeps the marked entry alone. -/
theorem markedMap_last (n : ℕ) :
    endofunctorMarkedMap C (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).toOrderHom ≫
        (powerZeroProdIso C).hom = snd (endofunctorPower C n) C := by
  ext k z
  exact congrArg (fun W => EndofunctorSimplex.eval W z.2) (MonoidNerve.segProd_self z.1 n)

/-- The edge over the inclusion of the last vertex. -/
abbrev lastVertex (n : ℕ) :
    DeltaN.of.{u} (fun _ : Fin 1 => ⦋0⦌) ⟶ DeltaN.of fun _ => ⦋n⦌ :=
  fun _ => SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)

omit [Quasicategory C] in
/-- A family and its marked entry alone are the fibre over `[n]`. -/
theorem evaluationIso_segal (n : ℕ) :
    lift (fibreMap (evaluationAction C) rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌))
        (actionTransport C (lastVertex n)) =
      (evaluationIso C fun _ => ⦋n⦌).inv ≫
        ((compositionIso C fun _ => ⦋n⦌) ⊗ᵢ underlyingIso C).hom := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, Category.assoc, MonoidalCategory.tensorIso_hom]
    refine Eq.trans ?_ (congrArg ((evaluationIso C fun _ => ⦋n⦌).inv ≫ ·) (tensorHom_fst _ _)).symm
    exact ((congrArg ((evaluationIso C fun _ => ⦋n⦌).inv ≫ ·)
      (evaluationIso_fibreMap C fun _ => ⦋n⦌)).symm.trans (Iso.inv_hom_id_assoc _ _)).symm
  · rw [lift_snd, Category.assoc, MonoidalCategory.tensorIso_hom]
    refine Eq.trans ?_ (congrArg ((evaluationIso C fun _ => ⦋n⦌).inv ≫ ·) (tensorHom_snd _ _)).symm
    refine Eq.trans ?_ (congrArg (fun w => (evaluationIso C fun _ => ⦋n⦌).inv ≫
      w ≫ (underlyingIso C).hom) (markedMap_last C n))
    rw [actionTransport]
    simp only [underlyingIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id_assoc]

/-- **Evaluation makes a quasicategory left tensored over its endofunctors.** -/
theorem isLeftTensored_evaluationAction :
    IsLeftTensored (compositionMonoidal C) (evaluationAction C) where
  isDeltaMonoidal := isDeltaMonoidal_compositionMonoidal C
  isIsofibration := isIsofibration_evaluationAction C
  isCoCartesianFibration := isCoCartesianFibration_evaluation C
  isCoCartesianEdge_map := isCoCartesianEdge_evaluationAction C
  segal n := by
    refine ⟨actionTransport C (lastVertex.{u} n), isAssociatedFunctor_actionTransport C _, ?_⟩
    have := (isCoCartesianFibration_evaluation C).1
    rw [evaluationIso_segal]
    exact isEquivalence_of_isIso _

omit [Quasicategory C] in
/-- The map of an endofunctor at a vertex is its value. -/
theorem homVertexEquiv_symm_app_zero (f : EndofunctorSimplex C (op ⦋0⦌)) (x : C _⦋0⦌) :
    ((homVertexEquiv C C).symm f).app _ x = f.eval x := by
  refine congrArg (fun q => f.app q x) ?_
  exact Quiver.Hom.unop_inj (SimplexCategory.hom_zero_zero _)

omit [Quasicategory C] in
/-- The action edge of `[1]` applies the entry to the marked entry. -/
theorem markedMap_apply {k : SimplexCategoryᵒᵖ} (z : (endofunctorPower C 1 ⊗ C).obj k) :
    ((endofunctorMarkedMap C (SimplexCategory.δ (1 : Fin 2)).toOrderHom).app k z).2 =
      (z.1 0).eval z.2 :=
  congrArg (fun W => EndofunctorSimplex.eval W z.2) (MonoidNerve.segProd_succ z.1 0 Nat.one_pos)

/-- The two maps from `[0]` to `[1]`. -/
abbrev endpoint (i : Fin 2) :
    DeltaN.of.{u} (fun _ : Fin 1 => ⦋0⦌) ⟶ DeltaN.of fun _ => ⦋1⦌ :=
  fun _ => SimplexCategory.δ i

/-- The action of an endofunctor on an object. -/
def actionMap :
    (deltaUnderlying 1 (compositionMonoidal C) : SSet.{u}) ⊗
        (tensoredUnderlying (compositionMonoidal C) (evaluationAction C) : SSet.{u}) ⟶
      (tensoredUnderlying (compositionMonoidal C) (evaluationAction C) : SSet.{u}) :=
  ((compositionIso C fun _ => ⦋1⦌) ⊗ᵢ underlyingIso C).inv ≫
    endofunctorMarkedMap C (SimplexCategory.δ (1 : Fin 2)).toOrderHom ≫
      (evaluationIso C fun _ => ⦋0⦌).hom

/-- **The action is evaluation.** -/
theorem exists_isActionFunctor_eval :
    ∃ T, IsActionFunctor (compositionMonoidal C) (evaluationAction C) T ∧
      ∀ a b, (evaluationUnderlying C).app (op ⦋0⦌) (T.app (op ⦋0⦌) (a, b)) =
        (vertexEndofunctor C a).app _ ((evaluationUnderlying C).app (op ⦋0⦌) b) := by
  have hd : endpoint.{u} 0 = lastVertex.{u} 1 := funext fun _ => SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl))
  have hF := hd ▸ evaluationIso_segal C 1
  refine ⟨actionMap C,
    ⟨actionTransport C (endpoint.{u} 0), actionTransport C (endpoint.{u} 1),
      isAssociatedFunctor_actionTransport C _, isAssociatedFunctor_actionTransport C _, ?_⟩,
    fun a b => ?_⟩
  · refine (congrArg (AreNaturallyEquivalent _) ?_).mpr (areNaturallyEquivalent_refl _)
    exact (congrArg (· ≫ actionMap C) hF).trans ((Category.assoc _ _ _).trans
      (congrArg ((evaluationIso C fun _ => ⦋1⦌).inv ≫ ·) (Iso.hom_inv_id_assoc _ _)))
  · have hu : evaluationUnderlying C = (underlyingIso C).inv := by
      rw [← cancel_epi (underlyingIso C).hom, Iso.hom_inv_id,
        underlyingIso_hom_evaluationUnderlying]
    rw [hu]
    refine Eq.trans ?_ (homVertexEquiv_symm_app_zero C _ _).symm
    let z : (endofunctorPower C 1 ⊗ C) _⦋0⦌ :=
      ((compositionIso C fun _ => ⦋1⦌).inv.app _ a, (underlyingIso C).inv.app _ b)
    refine Eq.trans ?_ (markedMap_apply C z)
    exact congrArg Prod.snd (congr($(NatTrans.congr_app
      (evaluationIso C fun _ => ⦋0⦌).hom_inv_id _)
      ((endofunctorMarkedMap C (SimplexCategory.δ (1 : Fin 2)).toOrderHom).app _ z)))

omit [Quasicategory C] in
/-- The map to `C` of the underlying infinity-category of the action is an isomorphism. -/
theorem isIso_evaluationUnderlying : IsIso (evaluationUnderlying C) := by
  have hu : evaluationUnderlying C = (underlyingIso C).inv := by
    rw [← cancel_epi (underlyingIso C).hom, Iso.hom_inv_id, underlyingIso_hom_evaluationUnderlying]
  rw [hu]
  infer_instance

/-- **Composition does not commute:** the two constant endofunctors of the arrow have different
products in the two orders. -/
theorem exists_isMonoidalProduct_not_comm :
    ∃ (D : SSet.{u}) (_ : Quasicategory D)
      (T : (deltaUnderlying 1 (compositionMonoidal D) : SSet.{u}) ⊗
        (deltaUnderlying 1 (compositionMonoidal D) : SSet.{u}) ⟶
        (deltaUnderlying 1 (compositionMonoidal D) : SSet.{u})) (a b : _),
      IsMonoidalProduct (compositionMonoidal D) T ∧
        T.app (op ⦋0⦌) (a, b) ≠ T.app (op ⦋0⦌) (b, a) := by
  let D : SSet.{u} := nerve (ULift.{u} (Fin 2))
  obtain ⟨T, hT, hval⟩ := exists_isMonoidalProduct_comp D
  let pt (i : Fin 2) : D _⦋0⦌ := ComposableArrows.mk₀ ⟨i⟩
  let c (i : Fin 2) : (deltaUnderlying 1 (compositionMonoidal D) : SSet.{u}) _⦋0⦌ :=
    (endofunctorsIso D).hom.app _ (homVertexEquiv D D (SSet.const (pt i)))
  have hc : ∀ i, vertexEndofunctor D (c i) = SSet.const (pt i) := fun i =>
    (congrArg (homVertexEquiv D D).symm (congr($(NatTrans.congr_app
      (endofunctorsIso D).hom_inv_id _) _))).trans (Equiv.symm_apply_apply _ _)
  refine ⟨D, inferInstance, T, c 0, c 1, hT, fun h => ?_⟩
  have h' := congr($(congrArg (vertexEndofunctor D) h).app (op ⦋0⦌) (pt 0))
  rw [hval, hval, hc, hc] at h'
  exact absurd (congrArg (fun s : ComposableArrows (ULift.{u} (Fin 2)) 0 => (s.obj 0).down) h')
    (show (0 : Fin 2) ≠ 1 by decide)

/-- A pushed edge lies over the edge of its morphism. -/
theorem toNDelta_pushEdge {F : SmallDeltaOp.{u} ⥤ SSet.{u}} {X Y : SmallDeltaOp.{u}} (f : X ⟶ Y)
    (z : (F.obj X) _⦋0⦌) :
    SmallDeltaOp.toNDelta.app _ ((Export.relativeNerve.proj F).app _
        (yonedaEquiv (lift (const z) (𝟙 Δ[1]) ≫ pushHom F f))) =
      SmallDeltaOp.toNDelta.app _ (homEdge f) := by
  rw [← SSet.yonedaEquiv_comp, Category.assoc, pushHom_proj, lift_snd_assoc, Category.id_comp,
    Equiv.apply_symm_apply]

omit [Quasicategory C] in
/-- The edge that pushes a pair forward along the first cell ends at the first entry. -/
theorem exists_firstCell_edge (U : Fin 2 → EndofunctorSimplex C (op ⦋0⦌)) :
    ∃ e : (compositionTotal C) _⦋1⦌,
      (compositionTotal C).δ 1 e =
          (valueIncl (compositionDiagram C) (small fun _ => ⦋2⦌)).app _ U ∧
        (compositionTotal C).δ 0 e =
          (valueIncl (compositionDiagram C) (small fun _ => ⦋1⦌)).app _ (fun _ => U 0) ∧
        (compositionMonoidal C).app _ e =
          (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => (0 : Fin 2)).edge := by
  let φ := DeltaN.cellHom.{u} (fun _ : Fin 1 => ⦋2⦌) fun _ => (0 : Fin 2)
  let h := pushHom (compositionDiagram C) (smallHom φ)
  let z : (endofunctorPower C 2) _⦋0⦌ := U
  refine ⟨yonedaEquiv (lift (const z) (𝟙 Δ[1]) ≫ h), ?_, ?_, ?_⟩
  · refine (δ_one_component h z).trans ?_
    rw [ι₀_pushHom]
  · refine (δ_zero_component h z).trans ?_
    rw [ι₁_pushHom]
    exact congrArg ((valueIncl (compositionDiagram C) (small fun _ => ⦋1⦌)).app _)
      (funext fun j => barMap_cell U 0 j)
  · refine (toNDelta_pushEdge (F := compositionDiagram C) (smallHom φ) z).trans ?_
    exact toNDelta_homEdge φ

omit [Quasicategory C] in
/-- The edge that pushes a marked endofunctor forward to `[0]` along `0 ↦ 0` ends at the value. -/
theorem exists_action_edge (f : EndofunctorSimplex C (op ⦋0⦌)) (x : C _⦋0⦌) :
    ∃ e : (evaluationTotal C) _⦋1⦌,
      (evaluationTotal C).δ 1 e =
          (valueIncl (evaluationDiagram C) (small fun _ => ⦋1⦌)).app _ (fun _ => f, x) ∧
        (evaluationTotal C).δ 0 e =
          (valueIncl (evaluationDiagram C) (small fun _ => ⦋0⦌)).app _ (Fin.elim0, f.eval x) ∧
        (compositionMonoidal C).app _ ((evaluationAction C).app _ e) =
          (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))).edge := by
  let φ : DeltaN.of.{u} (fun _ : Fin 1 => ⦋0⦌) ⟶ DeltaN.of fun _ => ⦋1⦌ := endpoint.{u} 1
  let h := pushHom (evaluationDiagram C) (smallHom φ)
  let z : (endofunctorPower C 1 ⊗ C) _⦋0⦌ := (fun _ => f, x)
  refine ⟨yonedaEquiv (lift (const z) (𝟙 Δ[1]) ≫ h), ?_, ?_, ?_⟩
  · refine (δ_one_component h z).trans ?_
    rw [ι₀_pushHom]
    rfl
  · refine (δ_zero_component h z).trans ?_
    rw [ι₁_pushHom]
    exact congrArg ((valueIncl (evaluationDiagram C) (small fun _ => ⦋0⦌)).app _)
      (Prod.ext (funext fun i : Fin 0 => Fin.elim0 i) (markedMap_apply C z))
  · refine Eq.trans (congr($(NatTrans.congr_app (evaluationAction_comp C) _) _)) ?_
    refine (toNDelta_pushEdge (F := evaluationDiagram C) (smallHom φ) z).trans ?_
    exact toNDelta_homEdge φ

end

end EndomorphismMonoidalSanity

end InfinityCat
