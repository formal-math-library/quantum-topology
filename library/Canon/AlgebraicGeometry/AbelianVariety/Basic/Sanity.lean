import Canon.AlgebraicGeometry.AbelianVariety.Basic

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite ZeroObject

namespace AlgebraicGeometry

universe u

variable {κ : Type u} [Field κ]

/-- Non-vacuity: the trivial bundle `𝒪_{X_A}`, rigidified by `e_A^*𝒪 ≅ 𝒪`, is an `A`-point of
`Pic(X)`.
Catalogue: ht-def-picard-scheme. -/
theorem unit_mem_picardFunctor (X : Over (Spec (.of κ))) [GrpObj X] (A : CommAlgCat.{u} κ) :
    ∃ c : (picardFunctor X).obj A,
      c.1 = Quotient.mk (isIsomorphicSetoid _) (SheafOfModules.unit _) :=
  ⟨⟨Quotient.mk (isIsomorphicSetoid _) (SheafOfModules.unit _), SheafOfModules.unit _, rfl,
    fun _ => ⟨⊤, trivial, ⟨Scheme.Modules.restrictUnitIso _⟩⟩,
    ⟨Scheme.Modules.pullbackUnitIso _⟩⟩, rfl⟩

/-- Test (dimension zero): the Picard functor of the one-point abelian variety `Spec κ` is a
point; every rigidified line bundle on `(Spec κ)_A = Spec A` is trivial.
Catalogue: ht-def-picard-scheme. -/
theorem picardFunctor_tensorUnit (A : CommAlgCat.{u} κ)
    (c : (picardFunctor (𝟙_ (Over (Spec (.of κ))))).obj A) :
    c.1 = Quotient.mk (isIsomorphicSetoid _) (SheafOfModules.unit _) := by
  obtain ⟨_, L, rfl, -, ⟨ψ⟩⟩ := c
  let Y := (algSpec (.of κ)).obj (op A)
  let e : Y ⟶ 𝟙_ (Over (Spec (.of κ))) ⊗ Y := unitSection (𝟙_ (Over (Spec (.of κ)))) A
  have he : IsIso e := ⟨⟨snd _ _, CartesianMonoidalCategory.lift_snd _ _, by
    apply CartesianMonoidalCategory.hom_ext
    · exact toUnit_unique _ _
    · rw [Category.assoc]
      exact (congrArg (snd _ _ ≫ ·) (CartesianMonoidalCategory.lift_snd _ _)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)⟩⟩
  have : IsIso e.left := inferInstanceAs (IsIso ((Over.forget _).map e))
  show Quotient.mk (isIsomorphicSetoid _) L = Quotient.mk _ (SheafOfModules.unit _)
  exact Quotient.sound ⟨((Scheme.Modules.pullbackId _).app L).symm ≪≫
    (Scheme.Modules.pullbackCongr (IsIso.inv_hom_id e.left).symm).app L ≪≫
    ((Scheme.Modules.pullbackComp (inv e.left) e.left).app L).symm ≪≫
    (Scheme.Modules.pullback (inv e.left)).mapIso ψ ≪≫ Scheme.Modules.pullbackUnitIso (inv e.left)⟩

/-- The dual contains its origin: the point of the trivial bundle lies in `Pic⁰(X)`.
Catalogue: nt-def-dual-abelian-variety. -/
theorem DualAbelianVariety.mem_identityComponent {X : Over (Spec (.of κ))} [GrpObj X]
    [IsAbelianVariety X] (D : DualAbelianVariety X) (x : D.picard.scheme.left)
    (hx : x ∈ Set.range D.picard.trivialPoint.left.base) : x ∈ D.identityComponent := by
  change x ∈ (D.identityComponent : Set D.picard.scheme.left)
  rw [D.coe_identityComponent x hx]
  exact mem_connectedComponent

/-- The dual is connected: `Pic⁰(X)` is a connected open subscheme of `Pic(X)`.
Catalogue: nt-def-dual-abelian-variety. -/
theorem DualAbelianVariety.isConnected_identityComponent {X : Over (Spec (.of κ))} [GrpObj X]
    [IsAbelianVariety X] (D : DualAbelianVariety X) (x : D.picard.scheme.left)
    (hx : x ∈ Set.range D.picard.trivialPoint.left.base) :
    _root_.IsConnected (D.identityComponent : Set D.picard.scheme.left) := by
  rw [D.coe_identityComponent x hx]
  exact isConnected_connectedComponent

/-- Characterisation (the definition of `trivialPoint` read back through `represents`): the
trivial point of `Pic(X)` is the `κ`-point whose bundle is the class of `𝒪_{X_κ}` (the point
that `Pic⁰(X)` is the component of, and the unit of its group law).
Catalogue: nt-def-dual-abelian-variety. -/
theorem PicardScheme.represents_trivialPoint {X : Over (Spec (.of κ))} [GrpObj X]
    (P : PicardScheme X) :
    (P.represents.hom.app (CommAlgCat.of κ κ) ⟨P.trivialPoint⟩).1 =
      Quotient.mk (isIsomorphicSetoid _) (SheafOfModules.unit _) :=
  congrArg Subtype.val (Iso.inv_hom_id_app_apply P.represents (CommAlgCat.of κ κ) _)

/-- The group law of the dual is the tensor product, and is determined by it: if the `A`-points
`a`, `b` of `Pic⁰(X)` represent `L`, `M` and `c` represents `L ⊗ M`, then `c = a * b`
(`represents` is a bijection and `Pic⁰(X) ⟶ Pic(X)` is a monomorphism).
Catalogue: nt-def-dual-abelian-variety. -/
theorem DualAbelianVariety.eq_mul_of_represents {X : Over (Spec (.of κ))} [GrpObj X]
    [IsAbelianVariety X] (D : DualAbelianVariety X) (A : CommAlgCat.{u} κ)
    (a b c : (algSpec (.of κ)).obj (op A) ⟶ D.toOver)
    (L M : ((baseChangeFunctor X).obj (op A)).left.Modules)
    (ha : (D.picard.represents.hom.app A ⟨a ≫ D.picard.overOpenι D.identityComponent⟩).1 =
      Quotient.mk (isIsomorphicSetoid _) L)
    (hb : (D.picard.represents.hom.app A ⟨b ≫ D.picard.overOpenι D.identityComponent⟩).1 =
      Quotient.mk (isIsomorphicSetoid _) M)
    (hc : (D.picard.represents.hom.app A ⟨c ≫ D.picard.overOpenι D.identityComponent⟩).1 =
      Quotient.mk (isIsomorphicSetoid _) (Scheme.Modules.tensorObj L M)) :
    c = a * b :=
  haveI : Mono (D.picard.overOpenι D.identityComponent) :=
    Over.mono_of_mono_left _ (hk := inferInstanceAs (Mono D.identityComponent.ι))
  (cancel_mono (D.picard.overOpenι D.identityComponent)).1 (congrArg ULift.down
    ((D.picard.represents.app A).toEquiv.injective
      (Subtype.ext (hc.trans (D.mul_tensorObj A a b L M ha hb).symm))))

/-- Pulling back a zero `𝒪_Y`-module gives a zero module (pullback is a left adjoint). -/
theorem Scheme.Modules.isZero_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) {M : Y.Modules}
    (hM : IsZero M) : IsZero ((Scheme.Modules.pullback f).obj M) := by
  have : (Scheme.Modules.pullback f).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isLeftAdjoint
  exact Functor.map_isZero _ hM

/-- On a nonempty scheme the structure sheaf `𝒪_X` is not the zero module. -/
theorem Scheme.Modules.not_isZero_unit_of_nonempty (X : Scheme.{u}) [Nonempty X] :
    ¬ IsZero (SheafOfModules.unit X.ringCatSheaf) := by
  intro h
  have h' := Functor.map_isZero (SheafOfModules.evaluation X.ringCatSheaf (op ⊤)) h
  rw [ModuleCat.isZero_iff_subsingleton] at h'
  have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
  exact not_subsingleton (Γ(X, ⊤)) h'

/-- Non-instance: the zero module has no multiplicative structure, since the unit of `X̃` would
frame `0 ≅ 𝒪_{Spec κ}`.
Catalogue: ht-def-multiplicative-line-bundle-2. -/
theorem MultiplicativeStructure.isEmpty_zero {X : Over (Spec (.of κ))} [GrpObj X]
    [IsAbelianVariety X] : IsEmpty (MultiplicativeStructure X 0) := by
  refine ⟨fun S => ?_⟩
  have : Nonempty (𝟙_ (Over (Spec (.of κ)))).left := inferInstanceAs (Nonempty (PrimeSpectrum κ))
  exact Scheme.Modules.not_isZero_unit_of_nonempty _
    ((Scheme.Modules.isZero_pullback _ (isZero_zero _)).of_iso
      (S.frame (1 : 𝟙_ (Over (Spec (.of κ))) ⟶ X) ⟨1, MonObj.one_comp _⟩).symm)

/-- `G_m = ker(X̃ ⟶ X)` acts through a homomorphism: `z ↦ frame(1)⁻¹ ≫ frame(z) ∈ Aut(𝒪_T)` turns
the product of the kernel into composition of automorphisms.
Catalogue: ht-def-multiplicative-line-bundle-2. -/
theorem MultiplicativeStructure.frame_mul_kernel {X : Over (Spec (.of κ))} [GrpObj X]
    [IsAbelianVariety X] {L : X.left.Modules} (S : MultiplicativeStructure X L)
    {T : Over (Spec (.of κ))} (z z' : T ⟶ S.total) (hz : z ≫ S.proj = 1)
    (hz' : z' ≫ S.proj = 1) (hzz : (z * z') ≫ S.proj = 1) :
    (S.frame (1 : T ⟶ X) ⟨1, MonObj.one_comp _⟩).inv ≫ (S.frame (1 : T ⟶ X) ⟨z * z', hzz⟩).hom =
      ((S.frame (1 : T ⟶ X) ⟨1, MonObj.one_comp _⟩).inv ≫ (S.frame (1 : T ⟶ X) ⟨z, hz⟩).hom) ≫
        ((S.frame (1 : T ⟶ X) ⟨1, MonObj.one_comp _⟩).inv ≫
          (S.frame (1 : T ⟶ X) ⟨z', hz'⟩).hom) := by
  rw [S.frame_mul (1 : T ⟶ X) z z' hz hz' hzz]
  exact (Category.assoc _ _ _).symm

/-- `X̃` is the `G_m`-torsor of `L`: a `T`-point `t` of `X` lifts to `X̃` exactly when `t^*L` is
trivial (so `X̃ ⟶ X` is not an arbitrary extension of `X`, and depends on `L`).
Catalogue: ht-def-multiplicative-line-bundle-2. -/
theorem MultiplicativeStructure.nonempty_lift_iff {X : Over (Spec (.of κ))} [GrpObj X]
    [IsAbelianVariety X] {L : X.left.Modules} (S : MultiplicativeStructure X L)
    {T : Over (Spec (.of κ))} (t : T ⟶ X) :
    (∃ e : T ⟶ S.total, e ≫ S.proj = t) ↔
      Nonempty ((Scheme.Modules.pullback t.left).obj L ≅ SheafOfModules.unit T.left.ringCatSheaf) :=
  ⟨fun ⟨e, he⟩ => ⟨S.frame t ⟨e, he⟩⟩, fun ⟨φ⟩ => ⟨((S.frame t).symm φ).1, ((S.frame t).symm φ).2⟩⟩

/-- Agreement on acyclic objects: for an injective `𝒪_X`-module `L` the higher cohomology
vanishes, so `χ(L) = dim_κ Γ(X, L)` (with the sign `+` in degree `0`).
Catalogue: ht-not-euler-characteristic-of-a-coherent-sheaf. -/
theorem Scheme.Modules.eulerChar_of_injective (X : Over (Spec (.of κ)))
    [EnoughInjectives (SheafOfModules.{u} X.left.ringCatSheaf)]
    (L : SheafOfModules.{u} X.left.ringCatSheaf) [Injective L] :
    Scheme.Modules.eulerChar X L = Module.finrank κ ((ModuleCat.restrictScalars
      (Scheme.structureRingHom X)).obj
        ((SheafOfModules.evaluation X.left.ringCatSheaf (op ⊤)).obj L)) := by
  rw [Scheme.Modules.eulerChar, GradedObject.eulerChar, finsum_eq_single _ 0]
  · simp only [ComplexShape.χ, ComplexShape.eulerCharSignsUpNat_χ, pow_zero, Units.val_one]
    exact (_root_.one_mul _).trans (congrArg (fun n : ℕ => (n : ℤ))
      (((ModuleCat.restrictScalars (Scheme.structureRingHom X)).mapIso
        (asIso ((SheafOfModules.evaluation X.left.ringCatSheaf (op ⊤)).toRightDerivedZero.app
          L))).toLinearEquiv.finrank_eq).symm)
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have : Subsingleton (Scheme.Modules.cohomology X (m + 1) L) :=
      ModuleCat.subsingleton_of_isZero ((ModuleCat.restrictScalars _).map_isZero
        (Functor.isZero_rightDerived_obj_injective_succ
          (SheafOfModules.evaluation X.left.ringCatSheaf (op ⊤)) m L))
    simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

/-- Degenerate case: the zero sheaf has Euler characteristic `0`.
Catalogue: ht-not-euler-characteristic-of-a-coherent-sheaf. -/
theorem Scheme.Modules.eulerChar_zero (X : Over (Spec (.of κ)))
    [EnoughInjectives (SheafOfModules.{u} X.left.ringCatSheaf)] :
    Scheme.Modules.eulerChar X (0 : SheafOfModules.{u} X.left.ringCatSheaf) = 0 := by
  rw [Scheme.Modules.eulerChar_of_injective]
  have := ModuleCat.subsingleton_of_isZero ((ModuleCat.restrictScalars
    (Scheme.structureRingHom X)).map_isZero
      ((SheafOfModules.evaluation X.left.ringCatSheaf (op ⊤)).map_isZero (isZero_zero _)))
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]

/-- The one-point group scheme `Spec κ` is an abelian variety (of dimension zero).
Catalogue: nt-def-abelian-variety-2. -/
instance isAbelianVariety_point : IsAbelianVariety (𝟙_ (Over (Spec (.of κ)))) := by
  have : GeometricallyReduced (𝟙 (Spec (.of κ))) := ⟨fun K _ y Z fst snd h ↦ by
    have := h.isIso_snd_of_isIso
    exact isReduced_of_isOpenImmersion snd⟩
  have : IsPrevariety (𝟙 (Spec (.of κ))) := by constructor
  have : IsAlgebraicVariety (𝟙 (Spec (.of κ))) := by constructor
  have hG : IsGroupVariety (𝟙_ (Over (Spec (.of κ)))) := { toIsAlgebraicVariety := this }
  have hP : IsProper (𝟙 (Spec (.of κ))) := inferInstance
  have hC : ConnectedSpace (Spec (.of κ)) := inferInstance
  exact { hG, hP with connectedSpace := hC }

/-- The Picard functor of `Spec κ` takes one value at every `A`.
Catalogue: ht-def-picard-scheme. -/
instance subsingleton_picardFunctor_tensorUnit (A : CommAlgCat.{u} κ) :
    Subsingleton ((picardFunctor (𝟙_ (Over (Spec (.of κ))))).obj A) :=
  ⟨fun c d => Subtype.ext ((picardFunctor_tensorUnit A c).trans
    (picardFunctor_tensorUnit A d).symm)⟩

/-- Degenerate case: `Pic(Spec κ) = Spec κ`, represented by the point.
Catalogue: ht-def-picard-scheme. -/
noncomputable def picardSchemeTensorUnit : PicardScheme (𝟙_ (Over (Spec (.of κ)))) where
  scheme := 𝟙_ (Over (Spec (.of κ)))
  represents := NatIso.ofComponents (fun A =>
    have : Subsingleton (((algSpec (.of κ)).rightOp ⋙ yoneda.obj (𝟙_ (Over (Spec (.of κ)))) ⋙
        uliftFunctor.{u + 1}).obj A) :=
      ⟨fun a b => ULift.ext _ _ (toUnit_unique _ _)⟩
    (equivOfSubsingletonOfSubsingleton
      (fun _ => (unit_mem_picardFunctor _ A).choose) (fun _ => ⟨toUnit _⟩)).toIso)
    (fun _ => by ext; exact Subsingleton.elim _ _)

/-- `L ≅ 𝒪` and `M ≅ 𝒪` give `L ⊗ M ≅ 𝒪`: the unitor of the presheaf tensor product, sheafified,
followed by the counit of sheafification at the sheaf `𝒪`. -/
noncomputable def Scheme.Modules.tensorObjIsoUnit {X : Scheme.{u}} {L M : X.Modules}
    (eL : L ≅ SheafOfModules.unit X.ringCatSheaf) (eM : M ≅ SheafOfModules.unit X.ringCatSheaf) :
    Scheme.Modules.tensorObj L M ≅ SheafOfModules.unit X.ringCatSheaf :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
    (tensorIso (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _))
      ((SheafOfModules.forget _).mapIso eL) ((SheafOfModules.forget _).mapIso eM) ≪≫
      leftUnitor (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _)) _) ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit).app
      (SheafOfModules.unit X.ringCatSheaf)

/-- The trivial commutative group law on an object with a point and at most one map from each
object. -/
@[instance_reducible] def CommGrpObj.ofSubsingletonHom {C : Type*} [Category C]
    [CartesianMonoidalCategory C] [BraidedCategory C] (T : C) (p : 𝟙_ C ⟶ T)
    (h : ∀ Y, Subsingleton (Y ⟶ T)) : CommGrpObj T where
  one := p
  mul := toUnit _ ≫ p
  one_mul := (h _).elim _ _
  mul_one := (h _).elim _ _
  mul_assoc := (h _).elim _ _
  inv := toUnit _ ≫ p
  left_inv := (h _).elim _ _
  right_inv := (h _).elim _ _
  mul_comm := (h _).elim _ _

/-- The whole of `Pic(Spec κ) = Spec κ`, as a `κ`-scheme, is subterminal. -/
theorem subsingleton_hom_overOpen_top (Y : Over (Spec (.of κ))) :
    Subsingleton (Y ⟶ (picardSchemeTensorUnit (κ := κ)).overOpen ⊤) :=
  ⟨fun f g => by
    ext1
    have : Mono ((picardSchemeTensorUnit (κ := κ)).overOpen ⊤).hom :=
      inferInstanceAs (Mono ((⊤ : (Spec (.of κ)).Opens).ι ≫ 𝟙 _))
    exact (cancel_mono ((picardSchemeTensorUnit (κ := κ)).overOpen ⊤).hom).1
      ((Over.w f).trans (Over.w g).symm)⟩

/-- The point of the open subscheme `⊤` of `Pic(Spec κ) = Spec κ`. -/
noncomputable def overOpenTopPoint :
    𝟙_ (Over (Spec (.of κ))) ⟶ (picardSchemeTensorUnit (κ := κ)).overOpen ⊤ :=
  Over.homMk (Spec (.of κ)).topIso.inv (by
    change (Spec (.of κ)).topIso.inv ≫ (⊤ : (Spec (.of κ)).Opens).ι ≫ 𝟙 _ = 𝟙 _
    rw [Category.comp_id, Scheme.toIso_inv_ι])

/-- Degenerate case: the dual of `Spec κ` is `Spec κ`, the whole (connected) Picard scheme, with
the trivial group law; the tensor law holds as every bundle in `Pic(Spec κ)` is `𝒪`.
Catalogue: nt-def-dual-abelian-variety. -/
noncomputable def dualAbelianVarietyTensorUnit :
    DualAbelianVariety (𝟙_ (Over (Spec (.of κ)))) :=
  letI : CommGrpObj ((picardSchemeTensorUnit (κ := κ)).overOpen ⊤) :=
    CommGrpObj.ofSubsingletonHom _ overOpenTopPoint subsingleton_hom_overOpen_top
  { picard := picardSchemeTensorUnit
    identityComponent := ⊤
    coe_identityComponent := fun x _ => by
      have : ConnectedSpace (picardSchemeTensorUnit (κ := κ)).scheme.left :=
        inferInstanceAs (ConnectedSpace (Spec (.of κ)))
      exact (PreconnectedSpace.connectedComponent_eq_univ x).symm
    toUnit_one_comp := toUnit_unique _ _
    mul_tensorObj := fun A a b L M hL hM => by
      have h0 := picardFunctor_tensorUnit A
      obtain ⟨eL⟩ := Quotient.exact (hL.symm.trans (h0 _))
      obtain ⟨eM⟩ := Quotient.exact (hM.symm.trans (h0 _))
      exact (h0 _).trans (Quotient.sound ⟨(Scheme.Modules.tensorObjIsoUnit eL eM).symm⟩) }

/-- Every point of a Picard scheme of `Spec κ` comes from the trivial point: an affine open
`W ≅ Spec A` is an `A`-point, and `Pic(Spec κ)` has one `A`-point. -/
theorem PicardScheme.mem_range_trivialPoint_tensorUnit
    (P : PicardScheme (𝟙_ (Over (Spec (.of κ))))) (x : P.scheme.left) :
    x ∈ Set.range P.trivialPoint.left.base := by
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (Set.mem_univ x)
  have : IsAffine (P.overOpen W).left := hW
  obtain ⟨A, ⟨e⟩⟩ := essImage_algSpec.2 this
  have hpt : ∀ f g : (algSpec (.of κ)).obj (op A.unop) ⟶ P.scheme, f = g := fun f g =>
    congrArg ULift.down ((P.represents.app A.unop).toEquiv.injective
      ((subsingleton_picardFunctor_tensorUnit A.unop).elim _ _))
  have key := hpt (e.hom ≫ P.overOpenι W)
    ((algSpec (.of κ)).map (CommAlgCat.ofHom (Algebra.ofId κ A.unop)).op ≫ P.trivialPoint)
  have key' := congrArg (fun f => f.left.base (e.inv.left.base ⟨x, hxW⟩)) key
  refine ⟨_, Eq.trans key'.symm ?_⟩
  change (e.inv ≫ e.hom ≫ P.overOpenι W).left.base ⟨x, hxW⟩ = x
  rw [Iso.inv_hom_id_assoc]
  rfl

/-- Test (dimension zero): the dual of the point `Spec κ` is all of its Picard scheme, for every
dual abelian variety of `Spec κ`.
Catalogue: nt-def-dual-abelian-variety. -/
theorem DualAbelianVariety.identityComponent_eq_top
    (D : DualAbelianVariety (𝟙_ (Over (Spec (.of κ))))) : D.identityComponent = ⊤ := by
  obtain ⟨x⟩ : Nonempty ((algSpec (.of κ)).obj (op (CommAlgCat.of κ κ))).left :=
    inferInstanceAs (Nonempty (PrimeSpectrum κ))
  have hC : ConnectedSpace ((algSpec (.of κ)).obj (op (CommAlgCat.of κ κ))).left :=
    inferInstanceAs (ConnectedSpace (Spec (.of κ)))
  have hr : Set.range D.picard.trivialPoint.left.base = Set.univ :=
    Set.eq_univ_of_forall (PicardScheme.mem_range_trivialPoint_tensorUnit D.picard)
  apply SetLike.coe_injective
  rw [D.coe_identityComponent _ ⟨x, rfl⟩, TopologicalSpace.Opens.coe_top]
  exact Set.eq_univ_of_univ_subset ((hr ▸ isConnected_range
    D.picard.trivialPoint.left.base.hom.continuous).isPreconnected.subset_connectedComponent
      (Set.mem_univ _))

/-- Degenerate witness over `κ = ℚ`: the Picard scheme of the point `Spec ℚ`.
Catalogue: ht-def-picard-scheme. -/
noncomputable def picardSchemePointRat : PicardScheme (𝟙_ (Over (Spec (.of ℚ)))) :=
  picardSchemeTensorUnit

/-- Degenerate witness over `κ = ℚ`: the dual of the point `Spec ℚ`.
Catalogue: nt-def-dual-abelian-variety. -/
noncomputable def dualAbelianVarietyPointRat : DualAbelianVariety (𝟙_ (Over (Spec (.of ℚ)))) :=
  dualAbelianVarietyTensorUnit

namespace GmWitness

/-- `(ℤ →* B) ≃ Bˣ`, evaluation at the generator. -/
def unitsEquiv (B : Type u) [CommRing B] : (Multiplicative ℤ →* B) ≃ Bˣ where
  toFun f := ⟨f (.ofAdd 1), f (.ofAdd (-1)),
    by rw [← map_mul]; simp only [Int.reduceNeg, ofAdd_neg, mul_inv_cancel, map_one],
    by rw [← map_mul]; simp only [Int.reduceNeg, ofAdd_neg, inv_mul_cancel, map_one]⟩
  invFun v := (Units.coeHom B).comp (zpowersHom Bˣ v)
  left_inv f := MonoidHom.ext_mint (by
    simp only [Int.reduceNeg, ofAdd_neg, MonoidHom.coe_comp, Function.comp_apply,
      zpowersHom_apply, toAdd_ofAdd, zpow_ofNat, pow_one, Units.coeHom_apply])
  right_inv v := Units.ext (by
    simp only [MonoidHom.coe_comp, Function.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_ofNat,
      pow_one, Units.coeHom_apply])

/-- Morphisms of `CommAlgCat` are algebra maps. -/
def homAlgEquiv (A B : CommAlgCat.{u} κ) : (A ⟶ B) ≃ (A →ₐ[κ] B) :=
  ⟨CommAlgCat.Hom.hom, CommAlgCat.ofHom, fun _ => rfl, fun _ => rfl⟩

variable (κ) in
/-- The multiplicative group `G_m = Spec κ[ℤ]` as a `κ`-scheme. -/
noncomputable abbrev gm : Over (Spec (.of κ)) :=
  (algSpec (.of κ)).obj (op (CommAlgCat.of κ (MonoidAlgebra κ (Multiplicative ℤ))))

variable (κ) in
/-- The presheaf of groups `T ↦ Γ(T, 𝒪_T)ˣ` on `κ`-schemes. -/
noncomputable def unitsFunctor : (Over (Spec (.of κ)))ᵒᵖ ⥤ CommGrpCat.{u} where
  obj T := .of Γ(T.unop.left, ⊤)ˣ
  map h := CommGrpCat.ofHom (Units.map h.unop.left.appTop.hom.toMonoidHom)
  map_id _ := by
    ext
    simp only [unop_id, Over.id_left, Scheme.Hom.id_app, CommRingCat.hom_id,
      RingHom.toMonoidHom_eq_coe, RingHom.coe_monoidHom_id, Units.map_id, CommGrpCat.ofHom_id,
      CommGrpCat.hom_id, MonoidHom.id_apply]
  map_comp _ _ := by
    ext
    simp only [unop_comp, Over.comp_left, Scheme.Hom.comp_app, TopologicalSpace.Opens.map_top,
      RingHom.toMonoidHom_eq_coe, ConcreteCategory.hom_ofHom, Units.coe_map, MonoidHom.coe_coe,
      CommGrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply]
    rfl

/-- `κ`-maps `T ⟶ G_m` are the units of `Γ(T, 𝒪_T)`. -/
noncomputable def gmEquiv (T : Over (Spec (.of κ))) :
    (T ⟶ gm κ) ≃ (((algΓ (.of κ)).obj T).unop : Type u)ˣ :=
  ((algΓAlgSpecAdjunction (.of κ)).homEquiv T _).symm.trans <|
    (opEquiv _ _).trans <| (homAlgEquiv _ _).trans <|
      (MonoidAlgebra.lift κ _ (Multiplicative ℤ)).symm.trans (unitsEquiv _)

theorem gmEquiv_comp {T T' : Over (Spec (.of κ))} (f : T ⟶ T') (g : T' ⟶ gm κ) :
    gmEquiv T (f ≫ g) = (unitsFunctor κ).map f.op (gmEquiv T' g) := by
  apply Units.ext
  change (((algΓAlgSpecAdjunction (.of κ)).homEquiv T _).symm (f ≫ g)).unop.hom _ = _
  rw [Adjunction.homEquiv_naturality_left_symm]
  rfl

/-- `G_m` represents `T ↦ Γ(T, 𝒪_T)ˣ`. -/
noncomputable def gmRepresentableBy : (unitsFunctor κ ⋙ forget _).RepresentableBy (gm κ) where
  homEquiv {T} := gmEquiv T
  homEquiv_comp f g := gmEquiv_comp f g

/-- The structure sheaf `𝒪_T` as a module over itself. -/
noncomputable abbrev oT (T : Scheme.{u}) : T.Modules := SheafOfModules.unit T.ringCatSheaf

/-- The global section `r|_U` of `𝒪_T`. -/
noncomputable def unitSection {T : Scheme.{u}} (r : Γ(T, ⊤)) : (oT T).sections where
  val U := T.presheaf.map (homOfLE le_top).op r
  property f := by
    change T.presheaf.map f (T.presheaf.map _ r) = _
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl

/-- Value at `⊤` on `1`. -/
noncomputable def endVal {T : Scheme.{u}} (e : oT T ⟶ oT T) : Γ(T, ⊤) :=
  e.val.app (op ⊤) (1 : Γ(T, ⊤))

/-- Multiplication by a global section `r`, an endomorphism of `𝒪_T`. -/
noncomputable def mulBy {T : Scheme.{u}} (r : Γ(T, ⊤)) : oT T ⟶ oT T :=
  (oT T).unitHomEquiv.symm (unitSection r)

theorem sections_ext {T : Scheme.{u}} {M : T.Modules} {s s' : M.sections}
    (h : s.val (op ⊤) = s'.val (op ⊤)) : s = s' := by
  ext U
  rw [← s.property (homOfLE le_top).op, ← s'.property (homOfLE le_top).op, h]

theorem unit_hom_ext {T : Scheme.{u}} {M : T.Modules} {f g : oT T ⟶ M}
    (h : f.val.app (op ⊤) (1 : Γ(T, ⊤)) = g.val.app (op ⊤) (1 : Γ(T, ⊤))) : f = g :=
  M.unitHomEquiv.injective (sections_ext h)

theorem mulBy_app {T : Scheme.{u}} (r : Γ(T, ⊤)) : (mulBy r).val.app (op ⊤) (1 : Γ(T, ⊤)) = r := by
  change ((oT T).unitHomEquiv (mulBy r)).val (op ⊤) = r
  rw [mulBy, Equiv.apply_symm_apply]
  change T.presheaf.map (𝟙 _) r = r
  simp only [CategoryTheory.Functor.map_id, CommRingCat.hom_id, RingHom.id_apply]

theorem endVal_mulBy {T : Scheme.{u}} (r : Γ(T, ⊤)) : endVal (mulBy r) = r := mulBy_app r

theorem mulBy_endVal {T : Scheme.{u}} (e : oT T ⟶ oT T) : mulBy (endVal e) = e :=
  unit_hom_ext (mulBy_app _)

theorem endVal_comp {T : Scheme.{u}} (e e' : oT T ⟶ oT T) :
    endVal (e ≫ e') = endVal e * endVal e' := by
  change (e'.val.app (op ⊤)).hom ((e.val.app (op ⊤)).hom (1 : Γ(T, ⊤))) = _
  let φ : Γ(T, ⊤) → Γ(T, ⊤) := fun x => (e'.val.app (op ⊤)).hom x
  have h : φ (endVal e * 1) = endVal e * φ 1 :=
    (e'.val.app (op ⊤)).hom.map_smul (endVal e) (1 : Γ(T, ⊤))
  rw [_root_.mul_one] at h
  exact h

theorem endVal_id {T : Scheme.{u}} : endVal (𝟙 (oT T)) = 1 := rfl

theorem mulBy_mul {T : Scheme.{u}} (r s : Γ(T, ⊤)) : mulBy r ≫ mulBy s = mulBy (r * s) := by
  rw [← mulBy_endVal (mulBy r ≫ mulBy s), endVal_comp, endVal_mulBy, endVal_mulBy]

theorem mulBy_one {T : Scheme.{u}} : mulBy (1 : Γ(T, ⊤)) = 𝟙 (oT T) := by
  rw [← endVal_id, mulBy_endVal]

/-- `Aut(𝒪_T) ≃ Γ(T, 𝒪_T)ˣ`. -/
noncomputable def autEquiv (T : Scheme.{u}) : (oT T ≅ oT T) ≃ Γ(T, ⊤)ˣ where
  toFun i := ⟨endVal i.hom, endVal i.inv, by rw [← endVal_comp, i.hom_inv_id, endVal_id],
    by rw [← endVal_comp, i.inv_hom_id, endVal_id]⟩
  invFun v := ⟨mulBy v, mulBy ↑v⁻¹, by rw [mulBy_mul, Units.mul_inv, mulBy_one],
    by rw [mulBy_mul, Units.inv_mul, mulBy_one]⟩
  left_inv i := Iso.ext (mulBy_endVal _)
  right_inv v := Units.ext (endVal_mulBy _)

/-- The adjunct of `α : f^*𝒪_T ⟶ 𝒪_{T'}`, evaluated on `1` over `⊤`. -/
noncomputable def adjVal {T T' : Scheme.{u}} (f : T' ⟶ T)
    (α : (Scheme.Modules.pullback f).obj (oT T) ⟶ oT T') : Γ(T', ⊤) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ α).val.app (op ⊤)
    (1 : Γ(T, ⊤))

theorem adjVal_injective {T T' : Scheme.{u}} (f : T' ⟶ T)
    {α β : (Scheme.Modules.pullback f).obj (oT T) ⟶ oT T'} (h : adjVal f α = adjVal f β) :
    α = β :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective (unit_hom_ext h)

theorem homEquiv_pullbackUnitIso {T T' : Scheme.{u}} (f : T' ⟶ T) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (Scheme.Modules.pullbackUnitIso f).hom =
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
  Equiv.apply_symm_apply _ _

theorem adjVal_pullbackUnitIso {T T' : Scheme.{u}} (f : T' ⟶ T) :
    adjVal f (Scheme.Modules.pullbackUnitIso f).hom = 1 := by
  rw [adjVal, homEquiv_pullbackUnitIso]
  exact map_one (f.app ⊤).hom

theorem adjVal_comp {T T' : Scheme.{u}} (f : T' ⟶ T)
    (α : (Scheme.Modules.pullback f).obj (oT T) ⟶ oT T') (g : oT T' ⟶ oT T') :
    adjVal f (α ≫ g) = g.val.app (op ⊤) (adjVal f α) := by
  unfold adjVal
  rw [Adjunction.homEquiv_naturality_right]
  rfl

theorem adjVal_map_comp {T T' : Scheme.{u}} (f : T' ⟶ T) (g : oT T ⟶ oT T)
    (α : (Scheme.Modules.pullback f).obj (oT T) ⟶ oT T') :
    adjVal f ((Scheme.Modules.pullback f).map g ≫ α) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ α).val.app (op ⊤)
        (g.val.app (op ⊤) (1 : Γ(T, ⊤))) := by
  unfold adjVal
  rw [Adjunction.homEquiv_naturality_left]
  rfl

theorem pullback_mulBy {T T' : Scheme.{u}} (f : T' ⟶ T) (r : Γ(T, ⊤)) :
    (Scheme.Modules.pullback f).map (mulBy r) ≫ (Scheme.Modules.pullbackUnitIso f).hom =
      (Scheme.Modules.pullbackUnitIso f).hom ≫ mulBy (f.appTop r) := by
  apply adjVal_injective f
  rw [adjVal_map_comp, adjVal_comp, adjVal_pullbackUnitIso, mulBy_app, homEquiv_pullbackUnitIso]
  exact (mulBy_app (f.appTop r)).symm

theorem pullbackUnitIso_comp {T T' T'' : Scheme.{u}} (h : T'' ⟶ T') (t : T' ⟶ T) :
    (Scheme.Modules.pullbackComp h t).inv.app (oT T) ≫
      (Scheme.Modules.pullback h).map (Scheme.Modules.pullbackUnitIso t).hom ≫
        (Scheme.Modules.pullbackUnitIso h).hom = (Scheme.Modules.pullbackUnitIso (h ≫ t)).hom := by
  apply adjVal_injective (h ≫ t)
  rw [adjVal_pullbackUnitIso]
  set δ := (Scheme.Modules.pullback h).map (Scheme.Modules.pullbackUnitIso t).hom ≫
    (Scheme.Modules.pullbackUnitIso h).hom
  have key : (Scheme.Modules.pullbackPushforwardAdjunction (h ≫ t)).homEquiv _ _
      ((Scheme.Modules.pullbackComp h t).inv.app (oT T) ≫ δ) =
      ((Scheme.Modules.pullbackPushforwardAdjunction t).comp
        (Scheme.Modules.pullbackPushforwardAdjunction h)).homEquiv _ _ δ ≫
        (Scheme.Modules.pushforwardComp h t).hom.app _ := by
    erw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
      ← unit_conjugateEquiv, Scheme.Modules.conjugateEquiv_pullbackComp_inv, Category.assoc,
      Category.assoc]
  have hδ : ((Scheme.Modules.pullbackPushforwardAdjunction t).comp
        (Scheme.Modules.pullbackPushforwardAdjunction h)).homEquiv _ _ δ =
      SheafOfModules.unitToPushforwardObjUnit t.toRingCatSheafHom ≫
        (Scheme.Modules.pushforward t).map
          (SheafOfModules.unitToPushforwardObjUnit h.toRingCatSheafHom) := by
    have e1 : (Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv _ _ δ =
        (Scheme.Modules.pullbackUnitIso t).hom ≫
          SheafOfModules.unitToPushforwardObjUnit h.toRingCatSheafHom :=
      (Adjunction.homEquiv_naturality_left _ _ _).trans
        (congrArg _ (homEquiv_pullbackUnitIso h))
    have e2 : (Scheme.Modules.pullbackPushforwardAdjunction t).homEquiv _ _
        ((Scheme.Modules.pullbackUnitIso t).hom ≫
          SheafOfModules.unitToPushforwardObjUnit h.toRingCatSheafHom) =
        SheafOfModules.unitToPushforwardObjUnit t.toRingCatSheafHom ≫
          (Scheme.Modules.pushforward t).map
            (SheafOfModules.unitToPushforwardObjUnit h.toRingCatSheafHom) :=
      (Adjunction.homEquiv_naturality_right _ _ _).trans
        (congrArg (· ≫ _) (homEquiv_pullbackUnitIso t))
    rw [Adjunction.comp_homEquiv]
    exact (congrArg _ e1).trans e2
  unfold adjVal
  rw [key, hδ]
  change (h.app _) ((t.app ⊤) 1) = 1
  rw [map_one, map_one]

theorem frame_comp_aux {T T' S : Scheme.{u}} (h : T' ⟶ T) (t : T ⟶ S) (r : Γ(T, ⊤)) :
    (Scheme.Modules.pullbackUnitIso (h ≫ t)).hom ≫ mulBy (h.appTop r) =
      (Scheme.Modules.pullbackComp h t).inv.app (oT S) ≫
        (Scheme.Modules.pullback h).map ((Scheme.Modules.pullbackUnitIso t).hom ≫ mulBy r) ≫
          (Scheme.Modules.pullbackUnitIso h).hom := by
  set pc := (Scheme.Modules.pullbackComp h t).inv.app (oT S)
  set p := (Scheme.Modules.pullback h).map (Scheme.Modules.pullbackUnitIso t).hom
  set q := (Scheme.Modules.pullbackUnitIso h).hom
  calc _ = (pc ≫ p ≫ q) ≫ mulBy (h.appTop r) :=
        congrArg (· ≫ mulBy (h.appTop r)) (pullbackUnitIso_comp h t).symm
    _ = pc ≫ p ≫ q ≫ mulBy (h.appTop r) :=
        (Category.assoc _ _ _).trans (congrArg (pc ≫ ·) (Category.assoc _ _ _))
    _ = pc ≫ (p ≫ (Scheme.Modules.pullback h).map (mulBy r)) ≫ q :=
        congrArg (pc ≫ ·) (((Category.assoc _ _ _).trans
          (congrArg (p ≫ ·) (pullback_mulBy h r))).symm)
    _ = _ := congrArg (fun x => pc ≫ x ≫ q) (Functor.map_comp _ _ _).symm

theorem frame_mul_aux {T S S' : Scheme.{u}} (f : T ⟶ S) (f' : T ⟶ S') (a b : Γ(T, ⊤)ˣ) :
    (Scheme.Modules.pullbackUnitIso f).hom ≫ mulBy (↑(a * b) : Γ(T, ⊤)) =
      ((Scheme.Modules.pullbackUnitIso f).hom ≫ mulBy (a : Γ(T, ⊤))) ≫
        (mulBy (↑(1 : Γ(T, ⊤)ˣ)⁻¹ : Γ(T, ⊤)) ≫ (Scheme.Modules.pullbackUnitIso f').inv) ≫
          (Scheme.Modules.pullbackUnitIso f').hom ≫ mulBy (b : Γ(T, ⊤)) := by
  simp only [Iso.inv_hom_id_assoc, inv_one, Units.val_one, mulBy_one, Category.id_comp,
    Units.val_mul]
  exact (congrArg (_ ≫ ·) (mulBy_mul _ _).symm).trans (Category.assoc _ _ _).symm

variable (κ) in
/-- The commutative group law of `G_m`, that of the units `Γ(T, 𝒪_T)ˣ`. -/
@[instance_reducible] noncomputable def gmCommGrpObj : CommGrpObj (gm κ) :=
  CommGrpObj.ofRepresentableBy _ (unitsFunctor κ) gmRepresentableBy

attribute [local instance] gmCommGrpObj

/-- The unit of `Γ(T, 𝒪_T)` classified by `e : T ⟶ G_m`. -/
noncomputable def gmUnit {T : Over (Spec (.of κ))} (e : T ⟶ gm κ) : Γ(T.left, ⊤)ˣ := gmEquiv T e

theorem gmUnit_comp {T T' : Over (Spec (.of κ))} (f : T ⟶ T') (g : T' ⟶ gm κ) :
    gmUnit (f ≫ g) = Units.map f.left.appTop.hom.toMonoidHom (gmUnit g) :=
  gmEquiv_comp f g

theorem gmUnit_mul {T : Over (Spec (.of κ))} (e z : T ⟶ gm κ) :
    gmUnit (e * z) = gmUnit e * gmUnit z :=
  ((yonedaGrpObjIsoOfRepresentableBy (gm κ) (unitsFunctor κ ⋙ forget₂ CommGrpCat GrpCat)
    gmRepresentableBy).hom.app (op T)).hom.map_mul e z

theorem gmUnit_one {T : Over (Spec (.of κ))} : gmUnit (1 : T ⟶ gm κ) = 1 :=
  ((yonedaGrpObjIsoOfRepresentableBy (gm κ) (unitsFunctor κ ⋙ forget₂ CommGrpCat GrpCat)
    gmRepresentableBy).hom.app (op T)).hom.map_one

/-- Precomposition with an isomorphism `P ≅ 𝒪_T`. -/
noncomputable def isoPrecomp {T : Scheme.{u}} {P : T.Modules} (i : P ≅ oT T) :
    (oT T ≅ oT T) ≃ (P ≅ oT T) where
  toFun a := i ≪≫ a
  invFun b := i.symm ≪≫ b
  left_inv a := by simp only [Iso.symm_self_id_assoc]
  right_inv b := by simp only [Iso.self_symm_id_assoc]

/-- Lifts of `t : T ⟶ X` through `fst : X ⊗ Y ⟶ X` are the maps `T ⟶ Y`. -/
noncomputable def fstLiftEquiv {X Y T : Over (Spec (.of κ))} (t : T ⟶ X) :
    {e : T ⟶ X ⊗ Y // e ≫ fst X Y = t} ≃ (T ⟶ Y) where
  toFun e := e.1 ≫ snd X Y
  invFun g := ⟨lift t g, lift_fst _ _⟩
  left_inv e := Subtype.ext (CartesianMonoidalCategory.hom_ext _ _
    (by rw [lift_fst, e.2]) (by rw [lift_snd]))
  right_inv g := lift_snd _ _

/-- The frames: a lift `e : T ⟶ X ⊗ G_m` of `t : T ⟶ X` gives `t^*𝒪_X ≅ 𝒪_T ≅ 𝒪_T`, the second
map multiplication by the unit that `e ≫ snd : T ⟶ G_m` classifies. -/
noncomputable def frameEquiv (X : Over (Spec (.of κ))) {T : Over (Spec (.of κ))} (t : T ⟶ X) :
    {e : T ⟶ X ⊗ gm κ // e ≫ fst X (gm κ) = t} ≃
      ((Scheme.Modules.pullback t.left).obj (oT X.left) ≅ oT T.left) :=
  (fstLiftEquiv t).trans <|
    (gmEquiv T).trans <| (autEquiv T.left).symm.trans (isoPrecomp
      (Scheme.Modules.pullbackUnitIso t.left))

theorem frameEquiv_hom (X : Over (Spec (.of κ))) {T : Over (Spec (.of κ))} (t : T ⟶ X)
    (e : {e : T ⟶ X ⊗ gm κ // e ≫ fst X (gm κ) = t}) :
    (frameEquiv X t e).hom =
      (Scheme.Modules.pullbackUnitIso t.left).hom ≫
        mulBy (gmUnit (e.1 ≫ snd X (gm κ)) : Γ(T.left, ⊤)) :=
  rfl

theorem frameEquiv_inv (X : Over (Spec (.of κ))) {T : Over (Spec (.of κ))} (t : T ⟶ X)
    (e : {e : T ⟶ X ⊗ gm κ // e ≫ fst X (gm κ) = t}) :
    (frameEquiv X t e).inv =
      mulBy (↑(gmUnit (e.1 ≫ snd X (gm κ)))⁻¹ : Γ(T.left, ⊤)) ≫
        (Scheme.Modules.pullbackUnitIso t.left).inv :=
  rfl

/-- The trivial bundle `𝒪_X` on a commutative abelian variety `X` is multiplicative, with
`G_m`-torsor `X̃ = X × G_m ⟶ X` the first projection: a lift `(t, g)` of `t` frames `t^*𝒪_X` by
`pullbackUnitIso` followed by multiplication by the unit `g` classifies. -/
noncomputable def multiplicativeStructureUnit (X : Over (Spec (.of κ))) [GrpObj X]
    [IsCommMonObj X] [IsAbelianVariety X] : MultiplicativeStructure X (oT X.left) where
  total := X ⊗ gm κ
  proj := fst X (gm κ)
  frame t := frameEquiv X t
  frame_comp h t e := by
    rw [frameEquiv_hom, frameEquiv_hom]
    exact (congrArg (fun v => _ ≫ mulBy (Units.val v))
      ((congrArg gmUnit (Category.assoc h e.1 _)).trans (gmUnit_comp h (e.1 ≫ snd _ _)))).trans
      (frame_comp_aux h.left t.left _)
  frame_mul t e z he hz hez := by
    rw [frameEquiv_hom, frameEquiv_hom, frameEquiv_inv, frameEquiv_hom, MonObj.mul_comp,
      gmUnit_mul, MonObj.one_comp, gmUnit_one]
    exact frame_mul_aux _ _ _ _

end GmWitness

/-- `𝒪_X` carries a multiplicative structure on every commutative abelian variety `X`,
with torsor `X̃ = X × G_m` (commutativity is a binder: an abelian variety is commutative by rigidity, which is not proved here; `proj = fst` being a surjective homomorphism from a commutative `X̃`
forces it).
Catalogue: ht-def-multiplicative-line-bundle-2. -/
theorem Scheme.Modules.exists_multiplicativeStructure_unit {X : Over (Spec (.of κ))} [GrpObj X]
    [IsCommMonObj X] [IsAbelianVariety X] :
    ∃ S : MultiplicativeStructure X (SheafOfModules.unit X.left.ringCatSheaf),
      Nonempty (S.total ≅ X ⊗ GmWitness.gm κ) :=
  ⟨GmWitness.multiplicativeStructureUnit X, ⟨Iso.refl _⟩⟩

/-- `𝒪` is multiplicative on the point `Spec κ`, with `X̃ = Spec κ × G_m`.
Catalogue: ht-def-multiplicative-line-bundle-2. -/
theorem Scheme.Modules.isMultiplicative_unit_tensorUnit :
    Scheme.Modules.IsMultiplicative (𝟙_ (Over (Spec (.of κ))))
      (SheafOfModules.unit (𝟙_ (Over (Spec (.of κ)))).left.ringCatSheaf) :=
  ⟨fun _ => ⟨⊤, trivial, ⟨Scheme.Modules.restrictUnitIso _⟩⟩,
    ⟨GmWitness.multiplicativeStructureUnit _⟩⟩

/-- Degenerate witness over `κ = ℚ`: `𝒪` on the point `Spec ℚ`, with torsor `Spec ℚ × G_m`.
Catalogue: ht-def-multiplicative-line-bundle-2. -/
noncomputable def multiplicativeStructurePointRat :
    MultiplicativeStructure (𝟙_ (Over (Spec (.of ℚ))))
      (SheafOfModules.unit (𝟙_ (Over (Spec (.of ℚ)))).left.ringCatSheaf) :=
  GmWitness.multiplicativeStructureUnit _

end AlgebraicGeometry
