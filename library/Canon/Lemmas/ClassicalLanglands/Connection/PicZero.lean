import Canon.ClassicalLanglands.AbelianVariety.Dual
import Canon.ClassicalLanglands.ConnectionLineBundle
import Canon.Lemmas.ClassicalLanglands.Connection.RationalPointTriviality
import Canon.Lemmas.ClassicalLanglands.Connection.Seesaw
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Line bundles with connection have their fibres in `Pic⁰`

Over an algebraically closed extension `K` of the base, a rigidified tangent-invariant line bundle
on an abelian variety is fixed by translation at every rational point, so by the seesaw theorem the
bundle `μ^*L ⊗ (p^*L ⊗ q^*L)^∨` is trivial. For any extension it is trivial as well, since
triviality descends along fields. Hence a family of line bundles with connection has its fibres in
`Pic⁰`.

## Main results

* `ClassicalLanglands.nonempty_seesawBundle_iso_unit`: over an algebraically closed field.
* `ClassicalLanglands.isPicZero_of_isTangentInvariant`: over any field.
* `ClassicalLanglands.ConnectionLineBundle.hasPicZeroFibres`: for families with connection.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry Limits

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {A T T' : Over (Spec (CommRingCat.of k))} [GrpObj A]

/-- The identity section trivialises the seesaw bundle of a bundle trivial along it. -/
theorem nonempty_seesawBundle_zeroSection {L : (A ⊗ T).left.Modules}
    (hL : Scheme.Modules.IsInvertible L)
    (hzero : Nonempty ((Scheme.Modules.pullback (zeroSection A T).left).obj L ≅
      SheafOfModules.unit _)) :
    Nonempty ((Scheme.Modules.pullback (zeroSection A (A ⊗ T)).left).obj (seesawBundle L) ≅
      SheafOfModules.unit (A ⊗ T).left.ringCatSheaf) := by
  let σ := zeroSection A (A ⊗ T)
  have hμ : σ ≫ addMap A T = 𝟙 _ := by
    ext1
    · simp [σ, addMap, zeroSection, MonObj.comp_mul, Hom.one_def]
    · simp [σ, addMap, zeroSection]
  have hp : σ ≫ A ◁ snd A T = snd A T ≫ zeroSection A T := by
    ext1
    · simp [σ, zeroSection]
    · simp [σ, zeroSection]
  have hq : σ ≫ snd A (A ⊗ T) = 𝟙 _ := lift_snd _ _
  rw [seesawBundle, Scheme.Modules.nonempty_pullback_tensorObj_dual_iso_unit_iff _ (hL.pullback _)
    ((hL.pullback _).tensorObj (hL.pullback _))]
  obtain ⟨e⟩ := Scheme.Modules.nonempty_pullback_tensorObj_iso σ.left
    (hL.pullback (A ◁ snd A T).left) (hL.pullback (snd A (A ⊗ T)).left)
  obtain ⟨z⟩ := hzero
  let e₁ : (Scheme.Modules.pullback σ.left).obj
      ((Scheme.Modules.pullback (A ◁ snd A T).left).obj L) ≅ SheafOfModules.unit _ :=
    Scheme.Modules.pullbackPullbackIso (show σ.left ≫ (A ◁ snd A T).left =
      (snd A T).left ≫ (zeroSection A T).left by rw [← Over.comp_left, hp, Over.comp_left]) L ≪≫
      ((Scheme.Modules.pullbackComp _ _).app L).symm ≪≫
      (Scheme.Modules.pullback _).mapIso z ≪≫ Scheme.Modules.pullbackUnitIso _
  exact ⟨Scheme.Modules.pullbackPullbackIso (show σ.left ≫ (addMap A T).left =
      σ.left ≫ (snd A (A ⊗ T)).left by
        rw [← Over.comp_left, ← Over.comp_left, hμ, hq]) L ≪≫
    ((Scheme.Modules.pullbackComp _ _).app L).symm ≪≫
    (Scheme.Modules.tensorUnitIso _).symm ≪≫
    Scheme.Modules.tensorMapIso e₁.symm (Iso.refl _) ≪≫ e.symm⟩

/-- A trivial seesaw bundle puts a line bundle in `Pic⁰`. -/
theorem isPicZero_of_seesawBundle {L : (A ⊗ T).left.Modules} (hL : Scheme.Modules.IsInvertible L)
    (h : Nonempty ((Scheme.Modules.pullback (α_ A A T).hom.left).obj (seesawBundle L) ≅
      SheafOfModules.unit ((A ⊗ A) ⊗ T).left.ringCatSheaf)) :
    IsPicZero A L := by
  let a := (α_ A A T).hom
  have hm : a ≫ lift (fst A (A ⊗ T)) (snd A (A ⊗ T) ≫ fst A T) = fst (A ⊗ A) T := by
    ext1 <;> simp [a]
  have hμ : a ≫ addMap A T = μ[A] ▷ T := by
    ext1
    · rw [Category.assoc, lift_fst, Hom.mul_def, ← Category.assoc, hm, whiskerRight_fst]
    · simp [a, addMap]
  have hp : a ≫ A ◁ snd A T = fst A A ▷ T := by
    ext1 <;> simp [a]
  have hq : a ≫ snd A (A ⊗ T) = snd A A ▷ T := by
    ext1 <;> simp [a]
  rw [seesawBundle, Scheme.Modules.nonempty_pullback_tensorObj_dual_iso_unit_iff _ (hL.pullback _)
    ((hL.pullback _).tensorObj (hL.pullback _))] at h
  obtain ⟨φ⟩ := h
  obtain ⟨e⟩ := Scheme.Modules.nonempty_pullback_tensorObj_iso a.left
    (hL.pullback (A ◁ snd A T).left) (hL.pullback (snd A (A ⊗ T)).left)
  exact ⟨hL, ⟨(Scheme.Modules.pullbackPullbackIso (congrArg Over.Hom.left hμ) L).symm ≪≫ φ ≪≫ e ≪≫
    Scheme.Modules.tensorMapIso (Scheme.Modules.pullbackPullbackIso (congrArg Over.Hom.left hp) L)
      (Scheme.Modules.pullbackPullbackIso (congrArg Over.Hom.left hq) L)⟩⟩

variable [IsAlgClosed k] [CharZero k] [IsAbelianVariety A] {K : Type u} [Field K] [Algebra k K]

/-- Over an algebraically closed field the seesaw bundle of a rigidified tangent-invariant line
bundle is trivial. -/
theorem nonempty_seesawBundle_iso_unit [IsAlgClosed K]
    {L : (A ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))).left.Modules}
    (hL : Scheme.Modules.IsInvertible L) (hC : IsTangentInvariant L)
    (hzero : Nonempty ((Scheme.Modules.pullback (zeroSection A _).left).obj L ≅
      SheafOfModules.unit _)) :
    Nonempty (seesawBundle L ≅ SheafOfModules.unit (A ⊗ (A ⊗ _)).left.ringCatSheaf) := by
  let T := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))
  let X := A ⊗ T
  let f : X.left ⟶ Spec (CommRingCat.of K) := (snd A T).left
  have : IsProper f :=
    MorphismProperty.of_isPullback (P := @IsProper) (IsPullback.of_hasPullback A.hom T.hom)
      inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace f
  have hA := IsAbelianVariety.bijective_appTop A
  refine nonempty_iso_unit_of_closedPoints hA (isInvertible_seesawBundle hL)
    (zeroSection A X) (lift_snd _ _) (nonempty_seesawBundle_zeroSection hL hzero) fun z hz => ?_
  let s : T ⟶ X := Over.homMk (pointOfClosedPoint f z hz) <| by
    rw [← Over.w (snd A T)]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ T.hom) (pointOfClosedPoint_comp f z hz)).trans (Category.id_comp _))
  have hs : s ≫ snd A T = 𝟙 T := Over.OverMorphism.ext (pointOfClosedPoint_comp f z hz)
  exact nonempty_seesawBundle_stalkPoint hA hL hC s hs (pointOfClosedPoint_apply f z hz _)
    (nonempty_seesawBundle_of_rationalPoint hL hC hzero s hs)

/-- A rigidified tangent-invariant line bundle on an abelian variety over an extension of the base
lies in `Pic⁰`. -/
theorem isPicZero_of_isTangentInvariant
    {L : (A ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))).left.Modules}
    (hL : Scheme.Modules.IsInvertible L) (hC : IsTangentInvariant L)
    (hzero : Nonempty ((Scheme.Modules.pullback (zeroSection A _).left).obj L ≅
      SheafOfModules.unit _)) :
    IsPicZero A L := by
  let F := CommAlgCat.of k (AlgebraicClosure K)
  let u : CommAlgCat.of k K ⟶ F :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k K (AlgebraicClosure K))
  let T := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))
  let T' := (algSpec (CommRingCat.of k)).obj (op F)
  let f : T' ⟶ T := (algSpec (CommRingCat.of k)).map u.op
  have hA := IsAbelianVariety.bijective_appTop A
  have : IsLocalRing F := inferInstanceAs (IsLocalRing (AlgebraicClosure K))
  have hflat : Flat A.hom := inferInstance
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : QuasiSeparatedSpace A.left := quasiSeparatedSpace_of_quasiSeparated A.hom
  have : IsProper (snd A A).left :=
    MorphismProperty.of_isPullback (P := @IsProper) (IsPullback.of_hasPullback A.hom A.hom)
      inferInstance
  have hw : (A ⊗ A).hom = (snd A A).left ≫ A.hom := (Over.w (snd A A)).symm
  have : IsProper (A ⊗ A).hom := by rw [hw]; infer_instance
  have hA₂ : Function.Bijective (A ⊗ A).hom.appTop := by
    rw [hw, Scheme.Hom.comp_appTop]
    exact (bijective_appTop_snd (IsPullback.of_hasPullback A.hom A.hom) hA).comp hA
  refine isPicZero_of_seesawBundle hL (nonempty_iso_unit_of_pullback_field hA₂ u
    ((isInvertible_seesawBundle hL).pullback _) ?_)
  -- the pullback to the algebraic closure
  obtain ⟨z⟩ := hzero
  obtain ⟨φ⟩ := nonempty_seesawBundle_iso_unit (hL.pullback (A ◁ f).left) (hC.pullback f)
    ⟨Scheme.Modules.pullbackPullbackIso (show (zeroSection A T').left ≫ (A ◁ f).left =
        f.left ≫ (zeroSection A T).left by
          rw [← Over.comp_left, ← Over.comp_left, ConnectionLineBundle.zeroSection_comp_map]) L ≪≫
      ((Scheme.Modules.pullbackComp _ _).app L).symm ≪≫
      (Scheme.Modules.pullback _).mapIso z ≪≫ Scheme.Modules.pullbackUnitIso _⟩
  have hg : ((A ⊗ A) ◁ f) ≫ (α_ A A T).hom = (α_ A A T').hom ≫ A ◁ (A ◁ f) :=
    associator_naturality_right A A f
  obtain ⟨ψ⟩ : Nonempty ((Scheme.Modules.pullback (A ◁ (A ◁ f)).left).obj (seesawBundle L) ≅
      SheafOfModules.unit (A ⊗ (A ⊗ T')).left.ringCatSheaf) := by
    obtain ⟨φ'⟩ := (Scheme.Modules.nonempty_tensorObj_dual_iso_unit_iff ((hL.pullback _).pullback _)
      (((hL.pullback _).pullback _).tensorObj ((hL.pullback _).pullback _))).1 ⟨φ⟩
    rw [nonempty_seesawBundle_iso_unit_iff hL]
    have hμ : (A ◁ (A ◁ f)) ≫ addMap A T = addMap A T' ≫ A ◁ f := by
      ext1
      · simp [addMap, MonObj.comp_mul]
      · simp [addMap]
    have hp : (A ◁ (A ◁ f)) ≫ A ◁ snd A T = (A ◁ snd A T') ≫ A ◁ f := by
      rw [← whiskerLeft_comp, ← whiskerLeft_comp, whiskerLeft_snd]
    have hq : (A ◁ (A ◁ f)) ≫ snd A (A ⊗ T) = snd A (A ⊗ T') ≫ A ◁ f := whiskerLeft_snd _ _
    exact ⟨(Scheme.Modules.pullbackPullbackIso (congrArg Over.Hom.left hμ.symm) L).symm ≪≫ φ' ≪≫
      Scheme.Modules.tensorMapIso
        (Scheme.Modules.pullbackPullbackIso (congrArg Over.Hom.left hp.symm) L)
        (Scheme.Modules.pullbackPullbackIso (congrArg Over.Hom.left hq.symm) L)⟩
  exact ⟨Scheme.Modules.pullbackPullbackIso (congrArg Over.Hom.left hg) (seesawBundle L) ≪≫
    ((Scheme.Modules.pullbackComp _ _).app _).symm ≪≫
    (Scheme.Modules.pullback _).mapIso ψ ≪≫ Scheme.Modules.pullbackUnitIso _⟩

omit [IsAlgClosed k] [CharZero k] [IsAbelianVariety A] in
/-- The restriction of a family of line bundles with connection to the identity is trivial. -/
theorem ConnectionLineBundle.nonempty_pullback_zeroSection (C : ConnectionLineBundle A T) :
    Nonempty ((Scheme.Modules.pullback (zeroSection A T).left).obj C.obj ≅
      SheafOfModules.unit T.left.ringCatSheaf) :=
  have := C.isIso_rigidification
  ⟨asIso (((Scheme.Modules.pullbackPushforwardAdjunction
    (zeroSection A T).left).homEquiv _ _).symm C.rigidification)⟩

/-- A family of line bundles with connection has its fibres in `Pic⁰`. -/
theorem ConnectionLineBundle.hasPicZeroFibres (C : ConnectionLineBundle A T) :
    HasPicZeroFibres C.obj := by
  intro K _ b s
  obtain ⟨φ, rfl⟩ : ∃ φ, Spec.map φ = b := ⟨Spec.preimage b, Spec.map_preimage b⟩
  let : Algebra k K := φ.hom.toAlgebra
  let s' : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ T := s
  obtain ⟨z⟩ := C.nonempty_pullback_zeroSection
  exact isPicZero_of_isTangentInvariant (C.isInvertible.pullback (A ◁ s').left)
    ((isTangentInvariant_of_connection C.connection).pullback s')
    ⟨Scheme.Modules.pullbackPullbackIso (show (zeroSection A _).left ≫ (A ◁ s').left =
        s'.left ≫ (zeroSection A T).left by
          rw [← Over.comp_left, ← Over.comp_left, ConnectionLineBundle.zeroSection_comp_map])
        C.obj ≪≫
      ((Scheme.Modules.pullbackComp _ _).app _).symm ≪≫
      (Scheme.Modules.pullback _).mapIso z ≪≫ Scheme.Modules.pullbackUnitIso _⟩

end ClassicalLanglands

end
