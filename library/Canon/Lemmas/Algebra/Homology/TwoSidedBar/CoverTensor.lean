/-
Bar complexes as tensor products with the resolution by free modules.
-/
import Canon.Lemmas.Algebra.Homology.AugmentedResolutionTail
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.Pairing

/-!
# Bar complexes as tensor products with the resolution by free modules

The powers of the free cover resolve a module naturally, and the tensor product with a bimodule of
this resolution is the bar complex.

## Main results

* `CategoryTheory.Linear.RightModule.coverComplex`, `coverComplexAug`: the resolution, functorial.
* `CategoryTheory.Linear.RightModule.coverTensorIso`: the tensor product of a free cover.
* `CategoryTheory.Linear.RightModule.coverBarIso`: the bar complex is the tensor product of the
  resolution.
-/

universe v

open CategoryTheory Limits ComplexShape AugmentedResolution ZeroObject

noncomputable section

namespace CategoryTheory.Linear.RightModule

variable {k : Type v} [CommRing k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D]

/-- The components of a map of the resolutions. -/
def coverHom {M N : RightModule k C} (φ : M ⟶ N) :
    ∀ p, tailObj (freeCover k C) M p ⟶ tailObj (freeCover k C) N p
  | Int.negSucc n => powerMap φ (n + 2)
  | Int.ofNat 0 => powerMap φ 1
  | Int.ofNat (_ + 1) => 0

theorem coverHom_comp_tailD {M N : RightModule k C} (φ : M ⟶ N) :
    ∀ p, coverHom φ p ≫ tailD N (freeCounit k C) p =
      tailD M (freeCounit k C) p ≫ coverHom φ (p + 1)
  | Int.negSucc (n + 1) => powerMap_comp_diff φ (n + 2)
  | Int.negSucc 0 => powerMap_comp_diff φ 1
  | Int.ofNat _ => comp_zero.trans zero_comp.symm

theorem coverHom_id (M : RightModule k C) : ∀ p, coverHom (𝟙 M) p = 𝟙 _
  | Int.negSucc n => powerMap_id M (n + 2)
  | Int.ofNat 0 => powerMap_id M 1
  | Int.ofNat (_ + 1) => (isZero_zero _).eq_of_src _ _

theorem coverHom_comp {M N L : RightModule k C} (φ : M ⟶ N) (ψ : N ⟶ L) :
    ∀ p, coverHom (φ ≫ ψ) p = coverHom φ p ≫ coverHom ψ p
  | Int.negSucc n => powerMap_comp φ ψ (n + 2)
  | Int.ofNat 0 => powerMap_comp φ ψ 1
  | Int.ofNat (_ + 1) => (isZero_zero _).eq_of_src _ _

variable (k C) in
/-- **The resolution by powers of the free cover**, functorial in the module. -/
def coverComplex : RightModule k C ⥤ CochainComplex (RightModule k C) ℤ where
  obj M := tail M (freeCounit k C)
  map {_ N} φ := CochainComplex.ofHom (coverHom φ) fun p =>
    ((congrArg (coverHom φ p ≫ ·) (CochainComplex.of_d _ (tailD N (freeCounit k C)) p)).trans
      (coverHom_comp_tailD φ p)).trans
        (congrArg (· ≫ coverHom φ (p + 1)) (CochainComplex.of_d _ _ p).symm)
  map_id M := HomologicalComplex.hom_ext _ _ (coverHom_id M)
  map_comp φ ψ := HomologicalComplex.hom_ext _ _ (coverHom_comp φ ψ)

variable (k C) in
/-- Its augmentation. -/
def coverComplexAug : coverComplex k C ⟶ HomologicalComplex.single _ (up ℤ) 0 where
  app M := tailAug M (freeCounit k C)
  naturality M N φ := HomologicalComplex.to_single_hom_ext <| by
    have hN : (tailAug N (freeCounit k C)).f 0 = diff N (freeCounit k C) 0 ≫
        (HomologicalComplex.singleObjXSelf (up ℤ) 0 N).inv :=
      HomologicalComplex.mkHomToSingle_f _ _
    have hM : (tailAug M (freeCounit k C)).f 0 = diff M (freeCounit k C) 0 ≫
        (HomologicalComplex.singleObjXSelf (up ℤ) 0 M).inv :=
      HomologicalComplex.mkHomToSingle_f _ _
    have h : powerMap φ 1 ≫ diff N (freeCounit k C) 0 = diff M (freeCounit k C) 0 ≫ φ :=
      powerMap_comp_diff φ 0
    refine ((whisker_eq (powerMap φ 1) hN).trans (Category.assoc _ _ _).symm).trans
      ((eq_whisker h _).trans (Eq.trans ?_ (congrArg₂ (· ≫ ·) hM
        (HomologicalComplex.single_map_f_self (up ℤ) 0 φ)).symm))
    exact ((Category.assoc _ _ _).trans (whisker_eq _ (Iso.inv_hom_id_assoc _ _).symm)).trans
      (Category.assoc _ _ _).symm

/-- It is a resolution. -/
theorem quasiIso_coverComplexAug (M : RightModule k C) :
    QuasiIso ((coverComplexAug k C).app M) :=
  quasiIso_tailAug (isZero_zero _) (acyclic_freeResolution M)

variable (K : PreBimodule k C D) [IsLinearBimodule K]

/-- The action as a bilinear map on the summand at an object. -/
def coverApp (M : RightModule k C) (A : C) (B : D) :
    ((freeCover k C).obj M).obj.obj A →ₗ[k] (K.obj (Opposite.op A)).obj.obj B →ₗ[k]
      ((bimoduleSum K).obj M).obj.obj B :=
  TensorProduct.curry
    (actAt K M B ∘ₗ incl (fun A => K.obj (Opposite.op A)) ((freeCover k C).obj M) A B)

theorem coverApp_incl (M : RightModule k C) (A' A : C) (B : D) (x : M.obj.obj A') (f : A' ⟶ A)
    (y : (K.obj (Opposite.op A)).obj.obj B) :
    coverApp K M A B (incl (corep k) M A' A (x ⊗ₜ f)) y =
      incl _ M A' B (x ⊗ₜ (K.map f.op).hom.app B y) :=
  actAt_incl K M A' A B x f y

/-- The pairing of a free cover with the bimodule. -/
def coverPairing (M : RightModule k C) :
    Pairing K ((freeCover k C).obj M) ((bimoduleSum K).obj M) where
  app := coverApp K M
  naturality A B B' g z y := by
    classical
    refine LinearMap.congr_fun (f := (coverApp K M A B').flip
        (((K.obj (Opposite.op A)).obj.map g) y))
      (g := (((bimoduleSum K).obj M).obj.map g).hom ∘ₗ (coverApp K M A B).flip y) ?_ z
    refine DirectSum.linearMap_ext k fun A' => TensorProduct.ext' fun x f => ?_
    refine (coverApp_incl K M A' A B' x f _).trans ?_
    refine Eq.trans ?_ ((congrArg (((bimoduleSum K).obj M).obj.map g)
      (coverApp_incl K M A' A B x f y)).trans (familySum_map_incl _ M A' g x _)).symm
    exact congrArg (fun w => incl _ M A' B' (x ⊗ₜ w))
      (ConcreteCategory.congr_hom ((K.map f.op).hom.naturality g) y)
  balanced {A' A} f B z y := by
    classical
    refine LinearMap.congr_fun
      (f := (coverApp K M A B).flip y ∘ₗ (((freeCover k C).obj M).obj.map f).hom)
      (g := (coverApp K M A' B).flip ((K.map f.op).hom.app B y)) ?_ z
    refine DirectSum.linearMap_ext k fun A₂ => TensorProduct.ext' fun x g => ?_
    refine (congrArg (fun w => coverApp K M A B w y)
      (familySum_map_incl (corep k) M A₂ f x g)).trans ?_
    refine (coverApp_incl K M A₂ A B x (g ≫ f) y).trans ?_
    refine Eq.trans ?_ (coverApp_incl K M A₂ A' B x g _).symm
    exact congrArg (fun w => incl _ M A₂ B (x ⊗ₜ w))
      (ConcreteCategory.congr_hom (congrArg (fun φ => φ.hom.app B) (K.map_comp f.op g.op)) y)

theorem coverPairing_desc (M : RightModule k C) :
    (coverPairing K M).desc = actMap K M :=
  familySum_hom_ext fun A B z y => ((coverPairing K M).desc_app_incl A B z y).trans rfl

/-- The sections of the pairing. -/
def coverUnit (M : RightModule k C) (B : D) :
    ((bimoduleSum K).obj M).obj.obj B →ₗ[k]
      ((bimoduleSum K).obj ((freeCover k C).obj M)).obj.obj B :=
  open scoped Classical in
  DirectSum.toModule k C _ fun A => incl _ ((freeCover k C).obj M) A B ∘ₗ
    (TensorProduct.map (coverSection M A).hom LinearMap.id)

omit [IsLinearBimodule K] in
theorem coverUnit_incl (M : RightModule k C) (A : C) (B : D) (x : M.obj.obj A)
    (y : (K.obj (Opposite.op A)).obj.obj B) :
    coverUnit K M B (incl _ M A B (x ⊗ₜ y)) =
      incl _ ((freeCover k C).obj M) A B (incl (corep k) M A A (x ⊗ₜ 𝟙 A) ⊗ₜ y) := by
  classical
  exact DirectSum.toModule_lof _ _ _

instance (M : RightModule k C) : IsIso (coverPairing K M).descTensor := by
  refine (coverPairing K M).isIso_descTensor (coverUnit K M) (fun B t => ?_) fun A B z y => ?_
  · classical
    refine LinearMap.congr_fun
      (f := ((coverPairing K M).desc.hom.app B).hom ∘ₗ coverUnit K M B) (g := LinearMap.id) ?_ t
    refine DirectSum.linearMap_ext k fun A => TensorProduct.ext' fun x y => ?_
    show (coverPairing K M).desc.hom.app B (coverUnit K M B (incl _ M A B (x ⊗ₜ y))) =
      incl _ M A B (x ⊗ₜ y)
    rw [coverUnit_incl, coverPairing_desc]
    refine (actAt_incl K M A A B x (𝟙 A) y).trans ?_
    rw [show (𝟙 A).op = 𝟙 _ from rfl, K.map_id]
    rfl
  · classical
    refine LinearMap.congr_fun
      (f := (((tensorProj K).app _).hom.app B).hom ∘ₗ incl _ _ A B ∘ₗ
        (TensorProduct.mk k _ _).flip y)
      (g := (((tensorProj K).app _).hom.app B).hom ∘ₗ coverUnit K M B ∘ₗ
        ((coverPairing K M).app A B).flip y) ?_ z
    refine DirectSum.linearMap_ext k fun A' => TensorProduct.ext' fun x f => ?_
    change A' ⟶ A at f
    refine Eq.trans ?_ (congrArg (fun v => ((tensorProj K).app _).hom.app B (coverUnit K M B v))
      (coverApp_incl K M A' A B x f y)).symm
    refine Eq.trans ?_ (congrArg (((tensorProj K).app _).hom.app B)
      (coverUnit_incl K M A' B x _)).symm
    refine Eq.trans ?_ (tensorProj_incl_map K _ f B _ y)
    refine congrArg (fun w : ((freeCover k C).obj M).obj.obj A =>
      ((tensorProj K).app ((freeCover k C).obj M)).hom.app B (incl _ _ A B (w ⊗ₜ[k] y))) ?_
    refine Eq.trans ?_ (familySum_map_incl (corep k) M A' f x (𝟙 A')).symm
    exact congrArg (fun g => incl (corep k) M A' A (x ⊗ₜ g)) (Category.id_comp f).symm

theorem tensorProj_coverPairing (M : RightModule k C) :
    (tensorProj K).app ((freeCover k C).obj M) ≫ (coverPairing K M).descTensor = actMap K M :=
  (coverPairing K M).tensorProj_descTensor.trans (coverPairing_desc K M)

theorem tensorProj_map_coverPairing {N M : RightModule k C} (ψ : N ⟶ (freeCover k C).obj M) :
    (tensorProj K).app N ≫ (tensorWith K).map ψ ≫ (coverPairing K M).descTensor =
      (bimoduleSum K).map ψ ≫ actMap K M :=
  (Category.assoc _ _ _).symm.trans ((eq_whisker ((tensorProj K).naturality ψ).symm _).trans
    ((Category.assoc _ _ _).trans (whisker_eq _ (tensorProj_coverPairing K M))))

/-- **The tensor product of a free cover is the sum of the tensor products.** -/
def coverTensorIso : freeCover k C ⋙ tensorWith K ≅ bimoduleSum K :=
  NatIso.ofComponents (fun M => asIso (coverPairing K M).descTensor) fun {M _} φ =>
    (cancel_epi ((tensorProj K).app ((freeCover k C).obj M))).1
      ((tensorProj_map_coverPairing K ((freeCover k C).map φ)).trans
        (((bimoduleAct K).naturality φ).trans
          ((eq_whisker (tensorProj_coverPairing K M).symm _).trans (Category.assoc _ _ _))))

theorem tensorWith_map_counit_comp_coverTensor (X : RightModule k C) :
    (tensorWith K).map ((freeCounit k C).app ((freeCover k C).obj X)) ≫
        (coverTensorIso K).hom.app X =
      (coverTensorIso K).hom.app ((freeCover k C).obj X) ≫ actMap K X :=
  (cancel_epi ((tensorProj K).app ((freeCover k C).obj ((freeCover k C).obj X)))).1
    ((tensorProj_map_coverPairing K ((freeCounit k C).app ((freeCover k C).obj X))).trans
      ((bimoduleAct_assoc K X).symm.trans
        ((eq_whisker (tensorProj_coverPairing K ((freeCover k C).obj X)).symm _).trans
          (Category.assoc _ _ _))))

section General

variable (T : RightModule k C ⥤ RightModule k D) [T.Additive]
  (β : ∀ X, T.obj ((freeCover k C).obj X) ≅ (bimoduleSum K).obj X)

theorem map_step_comp_of_cover
    (hc : ∀ X, T.map ((freeCounit k C).app ((freeCover k C).obj X)) ≫ (β X).hom =
      (β ((freeCover k C).obj X)).hom ≫ actMap K X)
    (hn : ∀ {X Y} (g : X ⟶ Y), T.map ((freeCover k C).map g) ≫ (β Y).hom =
      (β X).hom ≫ (bimoduleSum K).map g)
    {X : RightModule k C} (d : (freeCover k C).obj X ⟶ X) :
    T.map (step (freeCounit k C) d) ≫ (β X).hom =
      (β ((freeCover k C).obj X)).hom ≫ (actMap K X - (bimoduleSum K).map d) := by
  have h₁ : T.map (aug (freeCounit k C) ((freeCover k C).obj X)) ≫ (β X).hom =
      (β ((freeCover k C).obj X)).hom ≫ actMap K X := hc X
  rw [AugmentedResolution.step, Functor.map_sub, Preadditive.sub_comp, Preadditive.comp_sub,
    h₁, hn d]

/-- The comparison with the bar complex in one degree. -/
def coverBarX (M : RightModule k C) :
    ∀ p, T.obj (tailObj (freeCover k C) M p) ≅ barObj K M p
  | Int.negSucc n => β (power (freeCover k C) M (n + 1))
  | Int.ofNat 0 => β (power (freeCover k C) M 0)
  | Int.ofNat (_ + 1) => (T.map_isZero (isZero_zero _)).iso (isZero_zero _)

variable
    (hc : ∀ X, T.map ((freeCounit k C).app ((freeCover k C).obj X)) ≫ (β X).hom =
      (β ((freeCover k C).obj X)).hom ≫ actMap K X)
    (hn : ∀ {X Y} (g : X ⟶ Y), T.map ((freeCover k C).map g) ≫ (β Y).hom =
      (β X).hom ≫ (bimoduleSum K).map g)

include hc hn in
theorem coverBarX_comm (M : RightModule k C) :
    ∀ p, (coverBarX K T β M p).hom ≫ barD K M p =
      T.map (tailD M (freeCounit k C) p) ≫ (coverBarX K T β M (p + 1)).hom
  | Int.negSucc (n + 1) => (map_step_comp_of_cover K T β hc hn (coverDiff M (n + 1))).symm
  | Int.negSucc 0 => (map_step_comp_of_cover K T β hc hn (coverDiff M 0)).symm
  | Int.ofNat _ => (isZero_zero _).eq_of_tgt _ _

omit [IsLinearBimodule K] in
include hn in
theorem coverBarX_naturality {M N : RightModule k C} (φ : M ⟶ N) :
    ∀ p, T.map (coverHom φ p) ≫ (coverBarX K T β N p).hom =
      (coverBarX K T β M p).hom ≫ barHom K φ p
  | Int.negSucc n => hn (powerMap φ (n + 1))
  | Int.ofNat 0 => hn (powerMap φ 0)
  | Int.ofNat (_ + 1) => (isZero_zero _).eq_of_tgt _ _

/-- A functor that turns free covers into sums of tensor products, compatibly with the two
multiplications, turns the resolution by free modules into the bar complex. -/
def mapCoverBarIso : coverComplex k C ⋙ T.mapHomologicalComplex (up ℤ) ≅ bar K :=
  NatIso.ofComponents
    (fun M => HomologicalComplex.Hom.isoOfComponents (coverBarX K T β M) <| by
      rintro p _ rfl
      exact ((whisker_eq _ (CochainComplex.of_d _ (barD K M) p)).trans
        (coverBarX_comm K T β hc hn M p)).trans (eq_whisker
          (congrArg T.map (CochainComplex.of_d _ (tailD M (freeCounit k C)) p)).symm _))
    fun φ => HomologicalComplex.hom_ext _ _ fun p => coverBarX_naturality K T β hn φ p

end General

/-- **The bar complex is the tensor product of the resolution by free modules.** -/
def coverBarIso : coverComplex k C ⋙ (tensorWith K).mapHomologicalComplex (up ℤ) ≅ bar K :=
  mapCoverBarIso K (tensorWith K) (coverTensorIso K).app
    (tensorWith_map_counit_comp_coverTensor K) fun g => (coverTensorIso K).hom.naturality g

end CategoryTheory.Linear.RightModule

end
