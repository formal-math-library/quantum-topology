import Canon.AlgebraicGeometry.AbelianVariety.Dual
import Canon.AlgebraicGeometry.AbelianVariety.Basic.Sanity
import Canon.AlgebraicGeometry.Variety.BaseChange

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite

namespace AlgebraicGeometry

universe u

variable {K : Type u} [Field K]

/-- The tensor product of two isomorphisms of `𝒪_X`-modules. -/
noncomputable def tensorCongr {X : Scheme.{u}} {M M' N N' : X.Modules} (e : M ≅ M')
    (f : N ≅ N') : Scheme.Modules.tensorObj M N ≅ Scheme.Modules.tensorObj M' N' :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
    (MonoidalCategory.tensorIso (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _))
      ((SheafOfModules.forget _).mapIso e) ((SheafOfModules.forget _).mapIso f))

/-- `𝒪_X ⊗ 𝒪_X ≅ 𝒪_X`, the left unitor, sheafified. -/
noncomputable def tensorUnitIso (X : Scheme.{u}) :
    Scheme.Modules.tensorObj (SheafOfModules.unit X.ringCatSheaf)
      (SheafOfModules.unit X.ringCatSheaf) ≅ SheafOfModules.unit X.ringCatSheaf :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
      (MonoidalCategory.leftUnitor
        (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _))
        (SheafOfModules.unit X.ringCatSheaf).val) ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit).app
      (SheafOfModules.unit X.ringCatSheaf)

/-- The trivial bundle is its own inverse. -/
noncomputable def unitInverse (X : Scheme.{u}) :
    Scheme.Modules.TensorInverse (SheafOfModules.unit X.ringCatSheaf) :=
  ⟨_, tensorUnitIso X⟩

/-- `2_A = m ∘ Δ`: doubling is the diagonal followed by the group law. -/
theorem mulByInt_two (A : Over (Spec (.of K))) [GrpObj A] :
    mulByInt A 2 = lift (𝟙 A) (𝟙 A) ≫ μ := by
  rw [mulByInt, zpow_two]; rfl

/-- `(-1)_A` is the inversion of `A`. -/
theorem mulByInt_neg_one (A : Over (Spec (.of K))) [GrpObj A] : mulByInt A (-1) = ι[A] := by
  rw [mulByInt, zpow_neg_one]; exact Category.id_comp _

/-- `0_A` is the constant map to the identity. -/
theorem mulByInt_zero (A : Over (Spec (.of K))) [GrpObj A] :
    mulByInt A 0 = toUnit A ≫ η[A] := by
  rw [mulByInt, zpow_zero]; rfl

/-- On `T`-points, `n_A` is `x ↦ x^n` (`nx` additively). -/
theorem comp_mulByInt (A : Over (Spec (.of K))) [GrpObj A] {T : Over (Spec (.of K))}
    (x : T ⟶ A) (n : ℤ) : x ≫ mulByInt A n = x ^ n := by
  rw [mulByInt, GrpObj.comp_zpow, Category.comp_id]

/-- The identity has degree `1`. -/
theorem isogenyFunctionFieldDegree_id (A : Over (Spec (.of K))) [IrreducibleSpace A.left] :
    isogenyFunctionFieldDegree (𝟙 A) = 1 :=
  Scheme.Hom.residueDegree_id _

/-- An isomorphism has degree `1`. -/
theorem isogenyFunctionFieldDegree_of_isIso {A B : Over (Spec (.of K))} [IrreducibleSpace A.left]
    (α : A ⟶ B) [IsIso α] : isogenyFunctionFieldDegree α = 1 := by
  have : IsIso α.left := (inferInstance : IsIso ((Over.forget _).map α))
  dsimp only [isogenyFunctionFieldDegree, Scheme.Hom.residueDegree]
  have hb := ConcreteCategory.bijective_of_isIso (α.left.residueFieldMap (genericPoint A.left))
  let := (α.left.residueFieldMap (genericPoint A.left)).hom.toAlgebra
  exact (LinearEquiv.ofBijective (Algebra.linearMap _ _) (by exact hb)).finrank_eq.symm.trans
    (Module.finrank_self _)

/-- Precomposing with a map bijective on residue fields at `w` does not change the residue
degree. -/
theorem Scheme.Hom.residueDegree_comp_of_bijective {W X Y : Scheme.{u}} (g : W ⟶ X) (f : X ⟶ Y)
    (w : W) (hg : Function.Bijective (g.residueFieldMap w)) :
    (g ≫ f).residueDegree w = f.residueDegree (g w) := by
  dsimp only [Scheme.Hom.residueDegree]
  rw [Scheme.residueFieldMap_comp]
  let _ := (f.residueFieldMap (g w)).hom.toAlgebra
  let _ := ((g.residueFieldMap w).hom.comp (f.residueFieldMap (g w)).hom).toAlgebra
  let φ : X.residueField (g w) →ₗ[Y.residueField (f (g w))] W.residueField w :=
    { toFun := g.residueFieldMap w
      map_add' := map_add _
      map_smul' := fun c x => by
        simp only [Algebra.smul_def, RingHom.id_apply, map_mul]
        rfl }
  exact (LinearEquiv.ofBijective φ hg).finrank_eq.symm

set_option backward.isDefEq.respectTransparency.types false in
/-- `Spec 𝒪_{X,x} ⟶ X` induces an isomorphism `κ(x) ≅ κ(closed point)`. -/
theorem Scheme.bijective_residueFieldMap_fromSpecStalk (X : Scheme.{u}) (x : X) :
    Function.Bijective ((X.fromSpecStalk x).residueFieldMap (IsLocalRing.closedPoint _)) := by
  have hs : IsIso ((X.fromSpecStalk x).stalkMap (IsLocalRing.closedPoint _)) := by
    have h := stalkClosedPointTo_fromSpecStalk x
    rw [stalkClosedPointTo] at h
    have : (X.fromSpecStalk x).stalkMap (IsLocalRing.closedPoint _) =
        (X.presheaf.stalkCongr (by rw [fromSpecStalk_closedPoint]; rfl)).hom ≫
          (stalkClosedPointIso _).inv := by
      rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [this]; infer_instance
  have hsurj := (Scheme.residue_surjective _ _).comp (ConcreteCategory.bijective_of_isIso
        ((X.fromSpecStalk x).stalkMap (IsLocalRing.closedPoint _))).2
  refine ⟨RingHom.injective _, Function.Surjective.of_comp (g := X.residue _) ?_⟩
  rw [← RingHom.coe_comp, ← CommRingCat.hom_comp, Scheme.residue_residueFieldMap,
    CommRingCat.hom_comp, RingHom.coe_comp]
  exact hsurj

/-- The degree of the rational map of a dominant morphism `f` from an irreducible scheme
is the residue degree of `f` at the generic point. -/
theorem Scheme.RationalMap.degree_toRationalMap {X Y : Scheme.{u}} [IrreducibleSpace X]
    (f : X ⟶ Y) [f.toRationalMap.IsDominant] :
    f.toRationalMap.degree = f.residueDegree (genericPoint X) := by
  have e : f.toRationalMap.fromFunctionField = X.fromSpecStalk (genericPoint X) ≫ f :=
    Scheme.PartialMap.fromSpecStalkOfMem_toPartialMap f _
  rw [Scheme.RationalMap.degree, e, Scheme.Hom.residueDegree_comp_of_bijective _ _ _
    (Scheme.bijective_residueFieldMap_fromSpecStalk X _), Scheme.fromSpecStalk_closedPoint]

/-- For dominant `α` (an isogeny), the degree is the library's degree of the rational map
`α.left` (`RationalMap.degree`, `Canon.AlgebraicGeometry.Variety.BaseChange`), so it agrees
with Milne's definition of the degree of an isogeny. -/
theorem isogenyFunctionFieldDegree_eq_degree {A B : Over (Spec (.of K))}
    [IrreducibleSpace A.left] (α : A ⟶ B) [α.left.toRationalMap.IsDominant] :
    isogenyFunctionFieldDegree α = α.left.toRationalMap.degree :=
  (Scheme.RationalMap.degree_toRationalMap α.left).symm

/-- Degenerate case: `m^*𝒪 ⊗ p^*𝒪⁻¹ ≅ 𝒪_{A × A}`. -/
theorem mumfordBundle_unit (A : Over (Spec (.of K))) [GrpObj A] :
    Nonempty (mumfordBundle A (unitInverse A.left) ≅
      SheafOfModules.unit (A ⊗ A).left.ringCatSheaf) :=
  ⟨tensorCongr (Scheme.Modules.pullbackUnitIso _) (Scheme.Modules.pullbackUnitIso _) ≪≫
    tensorUnitIso _⟩

/-- Helper (functoriality, not a test): `m^*L ⊗ p^*L⁻¹` depends only on the isomorphism classes
of `L` and `L⁻¹`. -/
theorem mumfordBundle_congr (A : Over (Spec (.of K))) [GrpObj A] {L M : A.left.Modules}
    (L' : Scheme.Modules.TensorInverse L) (M' : Scheme.Modules.TensorInverse M) (e : L ≅ M)
    (e' : L'.obj ≅ M'.obj) : Nonempty (mumfordBundle A L' ≅ mumfordBundle A M') :=
  ⟨tensorCongr ((Scheme.Modules.pullback _).mapIso e) ((Scheme.Modules.pullback _).mapIso e')⟩

/-- Degenerate case: `Λ(𝒪) ≅ 𝒪_{A × A}`. -/
theorem threeFactorFamily_unit (A : Over (Spec (.of K))) [GrpObj A] :
    Nonempty (threeFactorFamily A (unitInverse A.left) ≅
      SheafOfModules.unit (A ⊗ A).left.ringCatSheaf) :=
  ⟨tensorCongr (tensorCongr (Scheme.Modules.pullbackUnitIso _)
      (Scheme.Modules.pullbackUnitIso _) ≪≫ tensorUnitIso _) (Scheme.Modules.pullbackUnitIso _) ≪≫
    tensorUnitIso _⟩

/-- Helper (functoriality, not a test): `Λ(L)` depends only on the isomorphism classes of `L` and
`L⁻¹`. -/
theorem threeFactorFamily_congr (A : Over (Spec (.of K))) [GrpObj A] {L M : A.left.Modules}
    (L' : Scheme.Modules.TensorInverse L) (M' : Scheme.Modules.TensorInverse M) (e : L ≅ M)
    (e' : L'.obj ≅ M'.obj) : Nonempty (threeFactorFamily A L' ≅ threeFactorFamily A M') := by
  obtain ⟨f⟩ := mumfordBundle_congr A L' M' e e'
  exact ⟨tensorCongr f ((Scheme.Modules.pullback _).mapIso e')⟩

/-- Translation by the identity is the identity: `t_0 = 𝟙` (Mathlib's `GrpObj.mulRight_one`,
restated for the morphism `(GrpObj.mulRight a).hom` used by `lineBundleHom`). -/
theorem dual_mulRight_one_hom (A : Over (Spec (.of K))) [GrpObj A] :
    (GrpObj.mulRight η[A]).hom = 𝟙 A := by
  rw [GrpObj.mulRight_one]; rfl

/-- `φ_L(0) = [t_0^*L ⊗ L⁻¹] = [𝒪_A]` for every `L`. -/
theorem lineBundleHom_one (A : Over (Spec (.of K))) [GrpObj A] {L : A.left.Modules}
    (L' : Scheme.Modules.TensorInverse L) :
    lineBundleHom A L' η[A] = Quotient.mk _ (SheafOfModules.unit A.left.ringCatSheaf) :=
  Quotient.sound ⟨tensorCongr ((Scheme.Modules.pullbackCongr
    (congrArg CommaMorphism.left (dual_mulRight_one_hom A))).app L ≪≫
      (Scheme.Modules.pullbackId _).app L) (Iso.refl _) ≪≫ L'.iso⟩

/-- `φ_{𝒪_A}(a) = [𝒪_A]` for every `a`. -/
theorem lineBundleHom_unit (A : Over (Spec (.of K))) [GrpObj A]
    (a : 𝟙_ (Over (Spec (.of K))) ⟶ A) :
    lineBundleHom A (unitInverse A.left) a =
      Quotient.mk _ (SheafOfModules.unit A.left.ringCatSheaf) :=
  Quotient.sound ⟨tensorCongr (Scheme.Modules.pullbackUnitIso _) (Iso.refl _) ≪≫ tensorUnitIso _⟩

/-- `K(𝒪_A) = A`, at every (scheme-theoretic) point. -/
theorem lineBundleKernel_unit (A : Over (Spec (.of K))) [GrpObj A] :
    lineBundleKernel A (unitInverse A.left) = Set.univ := by
  refine Set.eq_univ_of_forall fun t => ?_
  obtain ⟨e⟩ := mumfordBundle_unit A
  exact ⟨(Scheme.Modules.pullback ((Scheme.constantFamily A.hom A.hom).fiberι t)).mapIso e ≪≫
    Scheme.Modules.pullbackUnitIso _⟩

/-- Helper (functoriality, not a test): `K(L)` depends only on the isomorphism classes of `L` and
`L⁻¹`. -/
theorem lineBundleKernel_congr (A : Over (Spec (.of K))) [GrpObj A] {L M : A.left.Modules}
    (L' : Scheme.Modules.TensorInverse L) (M' : Scheme.Modules.TensorInverse M) (e : L ≅ M)
    (e' : L'.obj ≅ M'.obj) : lineBundleKernel A L' = lineBundleKernel A M' := by
  obtain ⟨f⟩ := mumfordBundle_congr A L' M' e e'
  ext t
  exact ⟨fun ⟨g⟩ => ⟨(Scheme.Modules.pullback
      ((Scheme.constantFamily A.hom A.hom).fiberι t)).mapIso f.symm ≪≫ g⟩,
    fun ⟨g⟩ => ⟨(Scheme.Modules.pullback
      ((Scheme.constantFamily A.hom A.hom).fiberι t)).mapIso f ≪≫ g⟩⟩

/-- The trivial bundle is invertible. -/
theorem isInvertible_unit (X : Scheme.{u}) :
    Scheme.Modules.IsInvertible (SheafOfModules.unit X.ringCatSheaf) :=
  fun _ => ⟨⊤, trivial, ⟨Scheme.Modules.restrictUnitIso _⟩⟩

/-- `[𝒪_A] ∈ Pic⁰(A)`. -/
theorem unit_mem_picZero (A : Over (Spec (.of K))) [GrpObj A] :
    Scheme.Pic.mk _ (isInvertible_unit A.left) ∈ picZero A :=
  ⟨_, isInvertible_unit A.left, unitInverse A.left, rfl, lineBundleKernel_unit A⟩

/-- Milne's criterion: an invertible `L` with `K(L) = A` lies in `Pic⁰(A)`, whichever `L⁻¹`. -/
theorem mk_mem_picZero (A : Over (Spec (.of K))) [GrpObj A] {L : A.left.Modules}
    (hL : L.IsInvertible) (L' : Scheme.Modules.TensorInverse L)
    (h : lineBundleKernel A L' = Set.univ) : Scheme.Pic.mk L hL ∈ picZero A :=
  ⟨L, hL, L', rfl, h⟩

/-- Membership of `[L]` in `Pic⁰(A)` is decided by `L` itself: `[L] ∈ Pic⁰(A)` iff `K(L) = A`
for some inverse of `L` (whichever representative of the class `picZero` found). -/
theorem mem_picZero_iff (A : Over (Spec (.of K))) [GrpObj A] {L : A.left.Modules}
    (hL : L.IsInvertible) : Scheme.Pic.mk L hL ∈ picZero A ↔
      ∃ L' : Scheme.Modules.TensorInverse L, lineBundleKernel A L' = Set.univ := by
  refine ⟨fun ⟨L₀, hL₀, L₀', hc, hK⟩ => ?_, fun ⟨L', h⟩ => mk_mem_picZero A hL L' h⟩
  obtain ⟨e⟩ := Quotient.exact hc
  let f : L ≅ L₀ := (ObjectProperty.ι _).mapIso e
  exact ⟨⟨L₀'.obj, tensorCongr f (Iso.refl _) ≪≫ L₀'.iso⟩,
    (lineBundleKernel_congr A _ L₀' f (Iso.refl _)).trans hK⟩

section Construction

variable {A : Over (Spec (.of K))} [GrpObj A] [IsAbelianVariety A] [CharZero K]
  {L : A.left.Modules} {L' : Scheme.Modules.TensorInverse L}

/-- The identity of `A` lies in `K(L)` (as `φ_L` is a homomorphism with kernel `K(L)`). -/
theorem DualConstruction.one_mem_lineBundleKernel (C : DualConstruction A L')
    (pt : (𝟙_ (Over (Spec (.of K)))).left) : η[A].left.base pt ∈ lineBundleKernel A L' :=
  (C.mem_lineBundleKernel_iff _).1 ⟨pt, by rw [← IsMonHom.one_hom C.quotient]; rfl⟩

/-- If `φ_L` is the zero map then `K(L) = A`. -/
theorem DualConstruction.lineBundleKernel_eq_univ (C : DualConstruction A L')
    (h : C.quotient = toUnit A ≫ η[C.dual]) : lineBundleKernel A L' = Set.univ :=
  Set.eq_univ_of_forall fun x =>
    (C.mem_lineBundleKernel_iff x).1 ⟨(toUnit A).left.base x, by rw [h]; rfl⟩

end Construction

/-- The identity of `A^∨` is the dual of the identity of `A`. -/
theorem DualAbelianVariety.DualHom.nonempty_id {A : Over (Spec (.of K))} [GrpObj A]
    [IsAbelianVariety A] (D : DualAbelianVariety A) :
    Nonempty (DualAbelianVariety.DualHom (𝟙 A) D D) :=
  ⟨{ hom := 𝟙 _
     represents_comp := fun R b M hM => by
       rw [Category.comp_id, hM]
       exact Quotient.sound ⟨((Scheme.Modules.pullbackCongr (congrArg CommaMorphism.left
         (id_whiskerRight A _))).app M ≪≫ (Scheme.Modules.pullbackId _).app M).symm⟩ }⟩

/-- A dual of `𝟙_A` fixes every `R`-point of `A^∨`, for every `K`-algebra `R`. -/
theorem DualAbelianVariety.DualHom.represents_id {A : Over (Spec (.of K))} [GrpObj A]
    [IsAbelianVariety A] {D : DualAbelianVariety A} (f : DualAbelianVariety.DualHom (𝟙 A) D D)
    (R : CommAlgCat.{u} K) (b : (algSpec (.of K)).obj (op R) ⟶ D.toOver) :
    (D.picard.represents.hom.app R ⟨(b ≫ f.hom) ≫ D.picard.overOpenι D.identityComponent⟩).1 =
      (D.picard.represents.hom.app R ⟨b ≫ D.picard.overOpenι D.identityComponent⟩).1 := by
  obtain ⟨M, hM⟩ := Quotient.exists_rep
    (D.picard.represents.hom.app R ⟨b ≫ D.picard.overOpenι D.identityComponent⟩).1
  rw [f.represents_comp R b M hM.symm, ← hM]
  exact Quotient.sound ⟨(Scheme.Modules.pullbackCongr (congrArg CommaMorphism.left
    (id_whiskerRight A _))).app M ≪≫ (Scheme.Modules.pullbackId _).app M⟩

/-- `(α ≫ β)^∨ = β^∨ ≫ α^∨`: duals compose in the opposite order. -/
theorem DualAbelianVariety.DualHom.exists_comp {A B C : Over (Spec (.of K))} [GrpObj A]
    [GrpObj B] [GrpObj C] [IsAbelianVariety A] [IsAbelianVariety B] [IsAbelianVariety C]
    {DA : DualAbelianVariety A} {DB : DualAbelianVariety B} {DC : DualAbelianVariety C}
    {α : A ⟶ B} {β : B ⟶ C} [IsMonHom α] [IsMonHom β] (f : DualAbelianVariety.DualHom α DA DB)
    (g : DualAbelianVariety.DualHom β DB DC) :
    ∃ h : DualAbelianVariety.DualHom (α ≫ β) DA DC, h.hom = g.hom ≫ f.hom :=
  ⟨{ hom := g.hom ≫ f.hom
     represents_comp := fun R b M hM => by
       rw [← Category.assoc b, f.represents_comp R (b ≫ g.hom) _ (g.represents_comp R b M hM)]
       exact Quotient.sound ⟨(Scheme.Modules.pullbackComp _ _).app M ≪≫
         (Scheme.Modules.pullbackCongr (congrArg CommaMorphism.left
           (comp_whiskerRight α β _)).symm).app M⟩ }, rfl⟩

section Ext

variable {A G : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A] [GrpObj G] [IsCommMonObj G]

/-- In an extension, `G ⟶ E ⟶ A` is the zero map. -/
theorem GroupScheme.Extension.incl_proj (E : GroupScheme.Extension A G) :
    E.incl ≫ E.proj = toUnit G ≫ η[A] :=
  E.isPullback.w

/-- Isomorphic extensions define the same class in `Ext¹`. -/
theorem GroupScheme.ExtOne.mk_eq_of_iso (E F : GroupScheme.Extension A G) (e : E.obj ≅ F.obj)
    [IsMonHom e.hom] (h₁ : E.incl ≫ e.hom = F.incl) (h₂ : e.hom ≫ F.proj = E.proj) :
    (Quot.mk _ E : GroupScheme.ExtOne A G) = Quot.mk _ F :=
  Quot.sound ⟨e, inferInstance, h₁, h₂⟩

/-- In a cartesian monoidal category, `G` is the kernel of the first projection
`A ⊗ G ⟶ A` over a point `e` of `A`, through `g ↦ (e, g)`. -/
theorem isPullback_lift_toUnit_fst {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (A G : C) (e : 𝟙_ C ⟶ A) : IsPullback (lift (toUnit G ≫ e) (𝟙 G)) (toUnit G) (fst A G) e :=
  IsPullback.of_isLimit' ⟨by simp only [lift_fst]⟩
    (PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ snd A G)
    (fun s => by
      ext
      · simp only [Category.assoc, lift_fst]
        calc s.fst ≫ snd A G ≫ toUnit G ≫ e = (s.fst ≫ snd A G ≫ toUnit G) ≫ e := by
              simp only [Category.assoc]
          _ = s.snd ≫ e := by rw [toUnit_unique (s.fst ≫ snd A G ≫ toUnit G) s.snd]
          _ = s.fst ≫ fst A G := s.condition.symm
      · simp only [comp_lift, comp_toUnit_assoc, Category.comp_id, lift_snd])
    (fun s => toUnit_unique _ _)
    (fun s m h₁ _ => by
      rw [← h₁]; simp only [comp_lift, comp_toUnit_assoc, Category.comp_id, lift_snd]))

/-- The structure morphism of a group scheme over `K` is surjective (it has the section
`η`). -/
theorem surjective_hom_of_grpObj (G : Over (Spec (.of K))) [GrpObj G] : Surjective G.hom := by
  have h : (η[G]).left ≫ G.hom = 𝟙 _ := Over.w _
  have : Surjective ((η[G]).left ≫ G.hom) := by rw [h]; infer_instance
  exact Surjective.of_comp (f := (η[G]).left) _

variable (A G) in
/-- The split extension `0 → G → A × G → A → 0` (inclusion `g ↦ (0, g)`, projection the first
factor), the zero class of `Ext¹_K(A, G)`, for all commutative group schemes `A`, `G` over `K`. -/
noncomputable def GroupScheme.Extension.split : GroupScheme.Extension A G where
  obj := A ⊗ G
  incl := lift (toUnit G ≫ η[A]) (𝟙 G)
  proj := fst A G
  isPullback := isPullback_lift_toUnit_fst A G η[A]
  surjective := by
    have := surjective_hom_of_grpObj G
    change Surjective (pullback.fst _ _)
    infer_instance
  flat := by
    change Flat (pullback.fst _ _)
    infer_instance

end Ext

/-- `𝔾_m = μ_0` is not the trivial group scheme: `𝔾_m ⟶ Spec K` is not an isomorphism
(`K → K[ℤ]` is not surjective). -/
theorem GroupScheme.not_isIso_toUnit_mu_zero :
    ¬ IsIso (toUnit (GroupScheme.mu (Spec (.of K)) 0).X) := by
  intro h
  set X := (GroupScheme.mu (Spec (.of K)) 0).X
  have h1 : IsIso X.hom := by
    have e : (toUnit X).left ≫ (𝟙_ (Over (Spec (.of K)))).hom = X.hom := Over.w _
    have : IsIso (toUnit X).left := (inferInstance : IsIso ((Over.forget _).map (toUnit X)))
    rw [← e]
    change IsIso ((toUnit X).left ≫ 𝟙 _)
    infer_instance
  set φ := CommRingCat.ofHom (algebraMap Γ(Spec (.of K), ⊤)
    (MonoidAlgebra Γ(Spec (.of K), ⊤) (Multiplicative (ZMod 0)))) with hφ
  change IsIso (pullback.snd (Spec.map φ) (Spec (.of K)).toSpecΓ) at h1
  have h4 : IsIso (Scheme.Spec.map φ.op) := by
    have : IsIso (pullback.snd (Spec.map φ) (Spec (.of K)).toSpecΓ ≫ (Spec (.of K)).toSpecΓ) :=
      IsIso.comp_isIso' h1 inferInstance
    rw [← pullback.condition] at this
    exact IsIso.of_isIso_comp_left (pullback.fst (Spec.map φ) (Spec (.of K)).toSpecΓ)
      (Spec.map φ)
  have : IsIso φ.op := isIso_of_reflects_iso φ.op Scheme.Spec
  have : IsIso φ := isIso_of_op φ
  obtain ⟨c, hc⟩ := (ConcreteCategory.bijective_of_isIso φ).2
    (MonoidAlgebra.of _ _ (Multiplicative.ofAdd (1 : ZMod 0)))
  have hc' := congrArg
    (fun f : MonoidAlgebra Γ(Spec (.of K), ⊤) (Multiplicative (ZMod 0)) =>
      f.coeff (Multiplicative.ofAdd (1 : ZMod 0))) hc
  simp only [hφ, ConcreteCategory.hom_ofHom, MonoidAlgebra.coe_algebraMap,
    Algebra.algebraMap_self, RingHom.coe_id, Function.comp_apply, id_eq,
    MonoidAlgebra.coeff_single, ne_eq, ofAdd_eq_one, one_ne_zero, not_false_eq_true,
    Finsupp.single_eq_of_ne, MonoidAlgebra.of_apply, Finsupp.single_eq_same, zero_ne_one] at hc'

/-- `Ext¹_K(A, 𝔾_m)` is `Ext¹` by a non-trivial commutative group scheme: the group `𝔾_m = μ_0`
of `extOneGm` is not the trivial group `μ_1 = Spec K`. -/
theorem GroupScheme.extOneGm_kernel_nontrivial (A : Over (Spec (.of K))) [GrpObj A]
    [IsCommMonObj A] : ∃ (G : Over (Spec (.of K))) (_ : GrpObj G) (_ : IsCommMonObj G),
      ¬ IsIso (toUnit G) ∧ GroupScheme.extOneGm A = GroupScheme.ExtOne A G :=
  ⟨_, inferInstance, inferInstance, GroupScheme.not_isIso_toUnit_mu_zero, rfl⟩

/-- Every object of `AbelianVarietyCat K` is an abelian variety. -/
theorem AbelianVarietyCat.isAbelianVariety (A : AbelianVarietyCat K) : IsAbelianVariety A.obj.X :=
  A.property

/-- Degenerate witness: `𝒪⁻¹ = 𝒪` on `Spec ℚ`.
Catalogue: nt-con-the-sheaf-m-l-p-l-1-on-a-a. -/
noncomputable def tensorInverseUnitRat :
    Scheme.Modules.TensorInverse (SheafOfModules.unit (Spec (.of ℚ)).ringCatSheaf) :=
  unitInverse _

/-- The point `Spec ℚ` has one point. -/
theorem subsingleton_tensorUnit_left_rat : Subsingleton (𝟙_ (Over (Spec (.of ℚ)))).left :=
  inferInstanceAs (Subsingleton (PrimeSpectrum ℚ))

/-- Degenerate witness: the construction of the dual for the point `A = Spec ℚ` and `L = 𝒪`:
`K(𝒪) = A` is one point, `A^∨ = A`, `φ_L = 𝟙` and `P = 𝒪`.
Catalogue: nt-con-construction-of-the-dual-picard-abelian-variety. -/
noncomputable def dualConstructionPointRat :
    DualConstruction (𝟙_ (Over (Spec (.of ℚ)))) (unitInverse (𝟙_ (Over (Spec (.of ℚ)))).left) where
  finite_lineBundleKernel := by
    have := subsingleton_tensorUnit_left_rat
    exact Set.Subsingleton.finite Set.subsingleton_of_subsingleton
  dual := 𝟙_ (Over (Spec (.of ℚ)))
  quotient := 𝟙 _
  surjective := by change Surjective (𝟙 _); infer_instance
  mem_lineBundleKernel_iff x := by
    rw [lineBundleKernel_unit]
    simp only [Set.mem_univ, iff_true]
    have := subsingleton_tensorUnit_left_rat
    obtain ⟨pt⟩ : Nonempty (Spec (.of ℚ)) := inferInstance
    exact ⟨pt, Subsingleton.elim _ _⟩
  poincare := SheafOfModules.unit _
  pullbackPoincareIso := Scheme.Modules.pullbackUnitIso _ ≪≫
    (tensorCongr (tensorCongr (Scheme.Modules.pullbackUnitIso _)
      (Scheme.Modules.pullbackUnitIso _) ≪≫ tensorUnitIso _) (Scheme.Modules.pullbackUnitIso _) ≪≫
      tensorUnitIso _).symm
  poincare_zero := Scheme.Modules.pullbackUnitIso _

/-- Degenerate witness: the dual of the identity of the point `Spec ℚ`.
Catalogue: nt-con-dual-transpose-homomorphism-of-abelian-varieties. -/
theorem nonempty_dualHom_pointRat :
    Nonempty (DualAbelianVariety.DualHom (𝟙 (𝟙_ (Over (Spec (.of ℚ)))))
      dualAbelianVarietyPointRat dualAbelianVarietyPointRat) :=
  DualAbelianVariety.DualHom.nonempty_id _

end AlgebraicGeometry
