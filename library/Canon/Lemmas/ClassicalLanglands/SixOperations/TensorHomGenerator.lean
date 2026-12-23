import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.ChartGenerator
import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.SupportedQuasiIso
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorHomCochains

/-!
# Tensoring homomorphisms out of the free module on an open

Tensor cochains with sections of `T` and follow with a map `b : T ⊗ I ⟶ J` of complexes with two
actions. At the free module on an open `U` the result is, over `U`, the map `b` on the second
action; so it is a quasi-isomorphism there when `b` is one and `T ⊗ -` is exact.

## Main definitions

* `ClassicalLanglands.RelativeBimodule.tensorHomPostcomp`

## Main results

* `ClassicalLanglands.RelativeBimodule.quasiIso_supported_map_sheafTensor`
* `ClassicalLanglands.RelativeBimodule.quasiIso_supported_tensorHomPostcomp_generator`
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite Limits SheafOfModules LanglandsStatement
  CochainComplex

universe u

namespace CochainComplex

variable {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
  (G : CochainComplex C ℤ ⥤ CochainComplex D ℤ) {K L M N : CochainComplex C ℤ}
  (a : K ⟶ L) (b : L ⟶ M) (c : M ⟶ N)

/-- A composite of three maps is a quasi-isomorphism after a functor when each is. -/
theorem quasiIso_map_comp₃ (ha : QuasiIso (G.map a)) (hb : QuasiIso (G.map b))
    (hc : QuasiIso (G.map c)) : QuasiIso (G.map (a ≫ b ≫ c)) := by
  rw [G.map_comp, G.map_comp]
  infer_instance

/-- Composing with the inverse of an isomorphism keeps quasi-isomorphisms after a functor. -/
theorem quasiIso_map_comp_inv (e : M ≅ L) (ha : QuasiIso (G.map a)) :
    QuasiIso (G.map (a ≫ e.inv)) := by
  have : IsIso (G.map e.inv) := Functor.map_isIso G _
  rw [G.map_comp]
  infer_instance

/-- The middle of three maps is a quasi-isomorphism after a functor when the outer ones and the
composite are. -/
theorem quasiIso_map_of_comp₃ (h : QuasiIso (G.map (a ≫ b ≫ c))) (ha : QuasiIso (G.map a))
    (hc : IsIso c) : QuasiIso (G.map b) := by
  have : IsIso (G.map c) := Functor.map_isIso G _
  rw [G.map_comp, G.map_comp] at h
  have := quasiIso_of_comp_left (G.map a) (G.map b ≫ G.map c)
  exact quasiIso_of_comp_right (G.map b) (G.map c)

end CochainComplex

namespace ClassicalLanglands.RelativeBimodule

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {A : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj A.obj}

/-- A map out of the tensor product is its adjunct on the values of sections. -/
theorem homEquiv_tensorValue {N : SheafOfModules.{u} A}
    {M : SheafOfModules.{u} (inverseImageRing f R.obj)} (g : T.sheafTensorOnSheaves.obj N ⟶ M)
    {U : Opens X} (t : T.carrier.obj (op U)) (x : N.val.obj (op U)) :
    g.val.app (op U) (T.tensorValue N t x) =
      (show T.homSections M.val U from
        (T.sheafTensorAdjunction.homEquiv N M g).val.app (op U) x).1 ⟨U, le_refl U⟩ t :=
  (congrArg (fun ψ => (show T.homSections M.val U from ψ.val.app (op U) x).1 ⟨U, le_refl U⟩ t)
    (T.sheafTensorAdjunction.homEquiv_unit (f := g))).symm

/-- Maps out of a tensor product agreeing on the values of sections are equal. -/
theorem sheafTensor_hom_ext {N : SheafOfModules.{u} A}
    {M : SheafOfModules.{u} (inverseImageRing f R.obj)} {g g' : T.sheafTensorOnSheaves.obj N ⟶ M}
    (h : ∀ (U : Opens X) (t : T.carrier.obj (op U)) (x : N.val.obj (op U)),
      g.val.app (op U) (T.tensorValue N t x) = g'.val.app (op U) (T.tensorValue N t x)) :
    g = g' := by
  refine (T.sheafTensorAdjunction.homEquiv N M).injective ?_
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
    (LinearMap.ext fun x => T.homSections_ext fun V t => ?_))
  have key : ∀ e : T.sheafTensorOnSheaves.obj N ⟶ M,
      (show T.homSections M.val U.unop from
          (T.sheafTensorAdjunction.homEquiv N M e).val.app U x).1 V t =
        e.val.app (op V.1) (T.tensorValue N t (resHom N (show V.1 ≤ U.unop from V.2) x)) :=
    fun e => by
      refine Eq.trans ?_ (homEquiv_tensorValue e t _).symm
      exact (congrArg (fun ψ : T.homSections M.val V.1 => ψ.1 ⟨V.1, le_refl V.1⟩ t)
        (PresheafOfModules.naturality_apply (T.sheafTensorAdjunction.homEquiv N M e).val
          (homOfLE (show V.1 ≤ U.unop from V.2)).op x)).symm
  exact (key g).trans ((h V.1 t _).trans (key g').symm)

variable (T) in
/-- An exact tensor product keeps quasi-isomorphisms over an open. -/
theorem quasiIso_supported_map_sheafTensor [PreservesFiniteLimits T.sheafTensorOnSheaves]
    [PreservesFiniteColimits T.sheafTensorOnSheaves] {U : Opens X}
    {K L : CochainComplex (SheafOfModules.{u} A) ℤ} (g : K ⟶ L)
    (hg : QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
      g)) :
    QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)).map g)) := by
  refine (quasiIso_supported_iff _).2 fun i x hx => ?_
  have h := (quasiIso_supported_iff g).1 hg i x hx
  have h' : IsIso ((stalkAb (inverseImageRing f R.obj) x).map
      (T.sheafTensorOnSheaves.map (HomologicalComplex.homologyMap g i))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (isStalkLocalAlong_sheafTensor T _ x
      ((ConcreteCategory.isIso_iff_bijective _).1 h))
  exact (NatIso.isIso_map_iff
    (Functor.isoWhiskerRight (T.sheafTensorOnSheaves.mapHomologicalComplexHomologyIso i)
      (stalkAb (inverseImageRing f R.obj) x)) g).2 h'

variable {K : Type u} [CommRing K] {α : CentralConstants K R} {γ : CentralConstants K A}
  (hT : T.HasConstants (α.pullback f) γ)
  {Q : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {E : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {φ₀ π₀ : A.obj ⟶ Q} {toE : Q ⟶ E.obj} {φ π : A ⟶ E}
  (h : IsTensorPair γ.toRingHom γ.toRingHom φ₀ π₀)
  (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)
  {I : CochainComplex (SheafOfModules.{u} E) ℤ}
  {J : CochainComplex (SheafOfModules.{u} (pairSheaf γ (α.pullback f))) ℤ}
  (b : ((secondTensor hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I ⟶ J)

/-- Tensoring cochains with sections, followed by a map of targets. -/
def tensorHomPostcomp :
    SheafHomComplex.functor (fun V => h.map_mul_comm hφ hπ V.unop) I ⋙
        T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      SheafHomComplex.functor (φ := pairFirst γ (α.pullback f))
        (ψ := pairSecond γ (α.pullback f)) (pairFirst_mul_pairSecond γ (α.pullback f)) J :=
  tensorHomComparison hT h hφ hπ I ≫
    SheafHomComplex.postcomp (pairFirst_mul_pairSecond γ (α.pullback f)) b

/-- The tensor product of the second action is the second action of the lift. -/
def secondTensorComplex :
    (T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((SheafOfModules.restrictScalars π).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ⟶
      ((SheafOfModules.restrictScalars (pairSecond γ (α.pullback f))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
          (((secondTensor hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) where
  f q := (secondTensorIso hT h hφ hπ).inv.app (I.X q)
  comm' p q _ := ((secondTensorIso hT h hφ hπ).inv.naturality (I.d p q)).symm

instance : IsIso (secondTensorComplex hT h hφ hπ (I := I)) :=
  have : ∀ q, IsIso ((secondTensorComplex hT h hφ hπ (I := I)).f q) := fun q =>
    ((secondTensorIso hT h hφ hπ).app (I.X q)).isIso_inv
  HomologicalComplex.Hom.isIso_of_components _

/-- The comparison on the value of a section is the cochain tensored with it and mapped. -/
theorem tensorHomPostcomp_tensorValue (L : CochainComplex (SheafOfModules.{u} A) ℤ) (n : ℤ)
    {W : Opens X} (t : T.carrier.obj (op W)) (z : SheafHomComplex.Sections I L n φ W) :
    (((tensorHomPostcomp hT h hφ hπ b).app (op L)).f n).val.app (op W)
        (T.tensorValue (SheafHomComplex.cochainSheaf (fun V => h.map_mul_comm hφ hπ V.unop) I L n)
          t z) =
      (SheafHomComplex.postcompApp (pairFirst_mul_pairSecond γ (α.pullback f)) b L n).val.app
        (op W) (tensorCochainValue hT h hφ hπ I L (le_refl W) z t) :=
  congrArg ((SheafHomComplex.postcompApp (pairFirst_mul_pairSecond γ (α.pullback f)) b L n).val.app
    (op W)) ((homEquiv_tensorValue ((T.sheafTensorAdjunction.homEquiv _ _).symm
      ((tensorFamily @hT h hφ hπ I).cochain L n)) t z).trans
    (congrArg (fun g => (show T.homSections _ W from g.val.app (op W) z).1 ⟨W, le_refl W⟩ t)
      ((T.sheafTensorAdjunction.homEquiv _ _).apply_symm_apply
        ((tensorFamily @hT h hφ hπ I).cochain L n))))

variable (U : Opens X)

/-- The value of `tensorHomPostcomp` on a cochain out of the free module on `U`. -/
theorem valueAt_tensorHomPostcomp {W : Opens X} (t : T.carrier.obj (op W)) {a m : ℤ}
    (hm : 0 + a = m) (z : SheafHomComplex.Sections I (SheafHomComplex.generatorComplex A U 0) a φ W)
    (x : (I.X m).val.obj (op W))
    (hz : SheafHomComplex.valueAt I W z m hm = restrictSection (I.X m) inf_le_right x) :
    SheafHomComplex.valueAt J W ((tensorCochainValue hT h hφ hπ I _ (le_refl W) z t).comp
        (HomComplex.Cochain.ofHom (SheafHomComplex.targetMap b W)) (add_zero a)) m hm =
      restrictSection (J.X m) (inf_le_right : U ⊓ W ≤ W)
        ((b.f m).val.app (op W) (show ((secondTensor hT h hφ hπ).obj (I.X m)).val.obj (op W) from
          T.tensorValue ((SheafOfModules.restrictScalars π).obj (I.X m)) t x)) := by
  let N := (SheafOfModules.restrictScalars π).obj (I.X m)
  let y : (I.X m).val.obj (op (W ⊓ U)) :=
    (z.v 0 m hm).val.app (op U) (SheafHomComplex.generator U 0)
  have hv : ((tensorCochainValue hT h hφ hπ I _ (le_refl W) z t).comp
        (HomComplex.Cochain.ofHom (SheafHomComplex.targetMap b W)) (add_zero a)).v 0 m hm =
      (z.v 0 m hm ≫ (SheafHomComplex.targetRestrict φ I (le_refl W) ≫
        tensorTarget hT h hφ hπ I t).f m) ≫ (SheafHomComplex.targetMap b W).f m := by
    rw [HomComplex.Cochain.comp_zero_cochain_v, tensorCochainValue_v, HomComplex.Cochain.ofHom_v]
  refine (congrArg (fun g : (SheafHomComplex.generatorComplex A U 0).X 0 ⟶
      (SheafHomComplex.target (pairFirst γ (α.pullback f)) J W).X m =>
    restrictSection (J.X m) (le_inf inf_le_right inf_le_left : U ⊓ W ≤ W ⊓ U)
      (g.val.app (op U) (SheafHomComplex.generator U 0))) hv).trans ?_
  refine (restrictSection_app (b.f m) _ _).trans ?_
  refine Eq.trans ?_ (restrictSection_app (b.f m) (inf_le_right : U ⊓ W ≤ W) _).symm
  refine congrArg ((b.f m).val.app (op (U ⊓ W))) ?_
  refine (resHom_tensorValue (T := T) (N := N) (le_inf inf_le_right inf_le_left : U ⊓ W ≤ W ⊓ U)
    _ _).trans ?_
  refine Eq.trans ?_ (resHom_tensorValue (T := T) (N := N) (inf_le_right : U ⊓ W ≤ W) t x).symm
  refine congrArg₂ (fun s r => T.tensorValue N s r) (T.res_comp _ _ t).symm ?_
  exact ((restrictSection_restrictSection (I.X m) _ _ y).trans hz)

/-- At the free module on `U` it is `b` on the second action. -/
theorem map_tensorHomPostcomp_generator
    (ω : reindex (((SheafOfModules.restrictScalars π).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I) 0 ⟶
      SheafHomComplex.complex (fun V => h.map_mul_comm hφ hπ V.unop) I
        (SheafHomComplex.generatorComplex A U 0))
    (hω : ω ≫ SheafHomComplex.generatorValue (fun V => h.map_mul_comm hφ hπ V.unop) I (U := U) 0 =
      reindexMap (complexToDirectImage U _) 0) :
    (T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)).map ω ≫
        (tensorHomPostcomp hT h hφ hπ b).app (op (SheafHomComplex.generatorComplex A U 0)) ≫
          SheafHomComplex.generatorValue (pairFirst_mul_pairSecond γ (α.pullback f)) J (U := U) 0 =
      reindexMap (secondTensorComplex hT h hφ hπ ≫
        ((SheafOfModules.restrictScalars (pairSecond γ (α.pullback f))).mapHomologicalComplex
          (ComplexShape.up ℤ)).map b ≫ complexToDirectImage U _) 0 := by
  refine HomologicalComplex.hom_ext _ _ fun a => sheafTensor_hom_ext fun W t x => ?_
  let gen := SheafHomComplex.generatorComplex A U 0
  let z : SheafHomComplex.Sections I gen a φ W := (ω.f a).val.app (op W) x
  have hz : SheafHomComplex.valueAt I W z (0 + a) rfl =
      restrictSection (I.X (0 + a)) inf_le_right x :=
    congrArg (fun g => g.val.app (op W) x) (congrArg (fun g => HomologicalComplex.Hom.f g a) hω)
  refine Eq.trans ?_ (valueAt_tensorHomPostcomp hT h hφ hπ b U t rfl z x hz)
  exact (congrArg (fun s => (SheafHomComplex.generatorValueX
      (pairFirst_mul_pairSecond γ (α.pullback f)) J (U := U) 0 a).val.app (op W)
        ((((tensorHomPostcomp hT h hφ hπ b).app (op gen)).f a).val.app (op W) s))
    (map_tensorValue (T := T) (ω.f a) t x)).trans
    (congrArg ((SheafHomComplex.generatorValueX (pairFirst_mul_pairSecond γ (α.pullback f)) J
      (U := U) 0 a).val.app (op W)) (tensorHomPostcomp_tensorValue hT h hφ hπ b gen a t z))

include hπ in
/-- **At the free module on `U` it is a quasi-isomorphism over `U`.** -/
theorem quasiIso_supported_tensorHomPostcomp_generator
    [PreservesFiniteLimits T.sheafTensorOnSheaves]
    [PreservesFiniteColimits T.sheafTensorOnSheaves]
    (hb : QuasiIso (((SheafOfModules.restrictScalars
      (pairSecond γ (α.pullback f))).mapHomologicalComplex (ComplexShape.up ℤ)).map b)) :
    QuasiIso (((sectionsSupportedInFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((tensorHomPostcomp hT h hφ hπ b).app (op (SheafHomComplex.generatorComplex A U 0)))) := by
  let G := (sectionsSupportedInFunctor (R := A) U).mapHomologicalComplex (ComplexShape.up ℤ)
  let G' := (sectionsSupportedInFunctor (R := inverseImageRing f R.obj) U).mapHomologicalComplex
    (ComplexShape.up ℤ)
  let v := SheafHomComplex.generatorValue (fun V => h.map_mul_comm hφ hπ V.unop) I (U := U) 0
  let v' := SheafHomComplex.generatorValue (pairFirst_mul_pairSecond γ (α.pullback f)) J
    (U := U) 0
  let I' := ((SheafOfModules.restrictScalars π).mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  have hv : IsIso v := inferInstanceAs (IsIso (SheafHomComplex.generatorValue
    (fun V => h.map_mul_comm hφ hπ V.unop) I (U := U) 0))
  have hv' : IsIso v' := inferInstanceAs (IsIso (SheafHomComplex.generatorValue
    (pairFirst_mul_pairSecond γ (α.pullback f)) J (U := U) 0))
  let ω := reindexMap (complexToDirectImage U I') 0 ≫ (@asIso _ _ _ _ v hv).inv
  have hω : ω ≫ v = reindexMap (complexToDirectImage U I') 0 :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (@asIso _ _ _ _ v hv).inv_hom_id).trans
      (Category.comp_id _))
  have h₀ : QuasiIso (G.map (reindexMap (complexToDirectImage U I') 0)) := by
    have := isIso_supported_complexToDirectImage U I'
    exact quasiIso_reindexMap (G.map (complexToDirectImage U I')) 0
  have h₁ : QuasiIso (G.map ω) :=
    quasiIso_map_comp_inv G (reindexMap (complexToDirectImage U I') 0) (@asIso _ _ _ _ v hv) h₀
  have h₂ := T.quasiIso_supported_map_sheafTensor ω h₁
  let c := ((SheafOfModules.restrictScalars (pairSecond γ (α.pullback f))).mapHomologicalComplex
    (ComplexShape.up ℤ)).map b
  have hc : QuasiIso (G'.map c) := SheafHomComplex.quasiIso_supported_map c hb
  have := isIso_supported_complexToDirectImage U (((SheafOfModules.restrictScalars
    (pairSecond γ (α.pullback f))).mapHomologicalComplex (ComplexShape.up ℤ)).obj J)
  have h₃ : QuasiIso (G'.map (secondTensorComplex hT h hφ hπ ≫ c ≫ complexToDirectImage U _)) :=
    quasiIso_map_comp₃ G' (secondTensorComplex hT h hφ hπ) c (complexToDirectImage U _)
      inferInstance hc inferInstance
  have h₄ : QuasiIso (G'.map (reindexMap
      (secondTensorComplex hT h hφ hπ ≫ c ≫ complexToDirectImage U _) 0)) :=
    @quasiIso_reindexMap _ _ _ _ _ _ 0 h₃
  rw [← map_tensorHomPostcomp_generator hT h hφ hπ b U ω hω] at h₄
  exact quasiIso_map_of_comp₃ G'
    ((T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)).map ω) _ v' h₄ h₂
    hv'

end ClassicalLanglands.RelativeBimodule

end
