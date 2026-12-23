import Canon.AlgebraicGeometry.Stack.BunG.VectorBundle
import Canon.AlgebraicGeometry.Modules.VectorBundle
import Canon.AlgebraicGeometry.Shtuka.Drinfeld
import Canon.RepresentationTheory.GeometricLanglands.Laumon
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory
open Opposite AlgebraicGeometry Pseudofunctor

attribute [-instance]
  CoGrothendieck.categoryStruct

namespace VectorBundleSanity

section Fibre

variable {Y : Scheme.{u}}

/-- `O_B^r`, the free sheaf of modules on `r` generators. -/
abbrev freeMod (B : Scheme.{u}) (r : ℕ) :
    B.Modules :=
  SheafOfModules.free.{u}
    (R := B.ringCatSheaf) (ULift.{u} (Fin r))

/-- The free sheaf on no generators is a zero object. -/
lemma isZero_freeMod_zero : IsZero (freeMod Y 0) := by
  let hI : IsInitial (C := Type u) (ULift.{u} (Fin 0)) :=
    IsInitial.ofIso Types.isInitialPEmpty.{u}
      (Equiv.equivOfIsEmpty PEmpty (ULift.{u} (Fin 0))).toIso
  exact (IsInitial.isInitialObj (SheafOfModules.freeFunctor (R := Y.ringCatSheaf))
    (ULift.{u} (Fin 0)) hI).isZero

/-- The sheaf `O^r` is locally free of rank `r`, as its standard basis over the one-element
cover `{B}` shows. This breaks if the rank is off by a shift, or measures anything but the size of
the basis.
Catalogue: rt-not-moduli-stack-vector-bundles. -/
theorem isLocallyFreeOfRank_free (B : Scheme.{u}) (r : ℕ) :
    (freeMod B r).IsLocallyFreeOfRank r := by
  refine ⟨(SheafOfModules.free.generatingSections (ULift.{u} (Fin r))).localGeneratorsData,
    inferInstance, fun _ => ?_⟩
  exact ⟨Equiv.ulift⟩

/-- Degenerate: `O^0` is the zero sheaf, and it is locally free of rank `0`. This breaks if the
definition rules out rank `0` or shifts the rank.
Catalogue: rt-not-moduli-stack-vector-bundles. -/
theorem isLocallyFreeOfRank_zero (B : Scheme.{u}) :
    IsZero (freeMod B 0) ∧ (freeMod B 0).IsLocallyFreeOfRank 0 :=
  And.intro isZero_freeMod_zero (isLocallyFreeOfRank_free B 0)

/-- A free sheaf of `O_V`-modules with at least one generator is nonzero when the open `V`
is nonempty, because the section `1` of its unit summand does not vanish in `Γ(V)`. -/
lemma not_isZero_free_over (V : Y.Opens) [Nonempty V] (J : Type u) [Nonempty J] :
    ¬ IsZero (SheafOfModules.free (R := Y.ringCatSheaf.over V) J) := by
  intro hfree
  obtain ⟨k⟩ := ‹Nonempty J›
  have hunit : IsZero (SheafOfModules.unit (Y.ringCatSheaf.over V)) := by
    refine (IsZero.iff_id_eq_zero _).mpr ?_
    let hc := SheafOfModules.isColimitFreeCofan (R := Y.ringCatSheaf.over V) J
    let fold : SheafOfModules.free (R := Y.ringCatSheaf.over V) J ⟶ SheafOfModules.unit _ :=
      Cofan.IsColimit.desc hc (fun _ => 𝟙 _)
    have hfold : SheafOfModules.ιFree k ≫ fold = 𝟙 _ :=
      Cofan.IsColimit.fac hc _ k
    exact hfold.symm.trans
      (by rw [hfree.eq_of_tgt (SheafOfModules.ιFree k) 0, zero_comp])
  have hone := congrArg (fun ψ => (ψ.val.app (op (Over.mk (𝟙 V)))).hom (1 : Γ(Y, V)))
    ((IsZero.iff_id_eq_zero _).1 hunit)
  exact one_ne_zero (α := Γ(Y, V)) hone

/-- Restricting a zero sheaf of modules to an open gives a zero sheaf. -/
lemma isZero_over {E : Y.Modules} (hE : IsZero E) (V : Y.Opens) :
    IsZero (E.over V) := by
  have hid := (IsZero.iff_id_eq_zero _).1 hE
  refine Iff.mpr (IsZero.iff_id_eq_zero _) ?_
  ext A s
  exact congrArg (fun ψ => (ψ.val.app (op A.unop.left)).hom s) hid

/-- Non-instance: if the scheme is nonempty, `O^0` is not locally free of rank `1`, since a basis
with one element over a nonempty open would produce a nonzero section. This breaks if the rank
condition is omitted (then `0`, like any locally free sheaf, has all ranks), or if the basis need
only be a generating family.
Catalogue: rt-not-moduli-stack-vector-bundles. -/
theorem not_isLocallyFreeOfRank_one_zero (B : Scheme.{u}) [Nonempty B] :
    ¬ (freeMod B 0).IsLocallyFreeOfRank 1 := by
  rintro ⟨σ, hσ, hr⟩
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨D, _, ⟨a, ⟨incl⟩⟩, hb⟩ := σ.coversTop ⊤ b trivial
  have : Nonempty (σ.generators a).I := ⟨(hr a).some.symm 0⟩
  have : Nonempty (σ.X a) := Nonempty.intro ⟨b, incl.le hb⟩
  refine not_isZero_free_over (σ.X a) (σ.generators a).I
    (IsZero.of_iso ?_ (asIso (σ.generators a).π))
  exact isZero_over isZero_freeMod_zero (σ.X a)

/-- Agreement with Canon's `Scheme.Modules.IsVectorBundle`, i.e. local freeness of finite rank:
being locally free of rank `r` implies being a vector bundle. This breaks if the rank condition
lets the basis be infinite, or if local generation replaces local freeness.
Catalogue: rt-not-moduli-stack-vector-bundles. -/
theorem isVectorBundle_of_isLocallyFreeOfRank {r : ℕ} {E : Y.Modules}
    (hE : E.IsLocallyFreeOfRank r) : E.IsVectorBundle := by
  obtain ⟨σ, hσ, hr⟩ := hE
  refine ⟨σ, hσ, ?_⟩
  constructor
  intro a
  have hfin : Finite (σ.generators a).I := Finite.of_equiv _ (hr a).some.symm
  constructor
  exact hfin

/-- Agreement with Canon's `Laumon.IsLocallyFreeWithRank` for the rank function constantly `r`:
each point has an open neighbourhood on which a sheaf locally free of rank `r` becomes isomorphic
to `O^r`. Catalogue: rt-not-moduli-stack-vector-bundles. -/
theorem isLocallyFreeWithRank_of_isLocallyFreeOfRank {r : ℕ} {E : Y.Modules}
    (hE : E.IsLocallyFreeOfRank r) :
    Laumon.IsLocallyFreeWithRank (fun _ ↦ r) E := by
  obtain ⟨σ, hσ, hr⟩ := hE
  intro y
  obtain ⟨D, _, ⟨a, ⟨incl⟩⟩, hD⟩ := σ.coversTop ⊤ y trivial
  let V : Y.Opens := σ.X a
  refine ⟨V, V.ι, inferInstance, ?_, ⟨?_⟩⟩
  · rw [Scheme.Opens.range_ι]
    exact incl.le hD
  let j : (V : Scheme.{u}) ⟶ V := Y.homOfLE le_rfl
  let Φ : SheafOfModules (Y.ringCatSheaf.over V) ⥤ SheafOfModules (V : Scheme.{u}).ringCatSheaf :=
    (Scheme.Modules.overEquiv V).functor ⋙ Scheme.Modules.restrictFunctor j
  let compare : SheafOfModules.overFunctor Y.ringCatSheaf V ⋙ Φ ≅
      Scheme.Modules.restrictFunctor V.ι :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (Scheme.Modules.overFunctorEquiv _) _ ≪≫ (Scheme.Modules.restrictFunctorComp _ _).symm ≪≫
        Scheme.Modules.restrictFunctorCongr (by simp [j])
  have hπ : IsIso (σ.generators a).π := hσ.isIso a
  have : PreservesColimitsOfSize.{u, u} (Scheme.Modules.restrictFunctor j) := inferInstance
  have : PreservesColimitsOfShape (Discrete (σ.generators a).I) Φ := by
    have hΦ : PreservesColimitsOfShape (Discrete (σ.generators a).I)
      ((Scheme.Modules.overEquiv V).functor ⋙ Scheme.Modules.restrictFunctor j) := inferInstance
    exact hΦ
  exact (compare.app E).symm ≪≫ Φ.mapIso (asIso (σ.generators a).π).symm ≪≫
    (SheafOfModules.mapFreeIso Φ (σ.generators a).I (Scheme.Modules.restrictUnitIso _).symm).symm ≪≫
    SheafOfModules.freeFunctor.mapIso ((hr a).some.trans Equiv.ulift.symm).toIso

/-- Agreement with Canon's `Scheme.Modules.IsVectorBundleOfRank` (`nt-def-shtuka`):
`IsLocallyFreeOfRank` is an alias of it, so both ways of saying "locally free of rank `r`" are
definitionally equal. This breaks as soon as one side alters its rank condition or its notion of
local freeness.
Catalogue: rt-not-moduli-stack-vector-bundles. -/
theorem isLocallyFreeOfRank_iff_isVectorBundleOfRank (r : ℕ) (E : Y.Modules) :
    E.IsLocallyFreeOfRank r ↔ Scheme.Modules.IsVectorBundleOfRank r E :=
  Iff.rfl

end Fibre

section Family

variable {P B : Scheme.{u}} (q : P ⟶ B)

/-- Over `A`, the fibre of `relativeModules` consists of the modules on `P ×_B A`. This breaks if
families are taken to be modules on `A` alone or on `P` alone.
Catalogue: rt-not-moduli-stack-vector-bundles. -/
theorem relativeModules_obj (A : Over B) :
    (relativeModules q).obj ⟨op A⟩ = ((Over.pullback q).obj A).left.Modules :=
  rfl

/-- A morphism is cartesian exactly when its fibre map `M' → (1 × f)^* M` is invertible.
Catalogue: rt-not-moduli-stack-vector-bundles. -/
theorem cartesian_iff {ξ ζ : CoGrothendieck (relativeModules q)} (φ : ξ ⟶ ζ) :
    relativeModules.cartesian q φ ↔ IsIso φ.fiber :=
  Iff.rfl

/-- The endomorphism of the family `(T, F)` lying over `𝟙 T` whose fibre map is `0`. -/
def zeroHom {T : Over B} (F : (relativeModules q).obj ⟨op T⟩) :
    (⟨T, F⟩ : CoGrothendieck (relativeModules q)) ⟶ ⟨T, F⟩ :=
  CoGrothendieck.Hom.mk (𝟙 T) 0

/-- Non-instance: for `F` nonzero, the morphism over `𝟙 T` with zero fibre map `F → 1^* F` fails to
be cartesian. This breaks if all morphisms of families are declared cartesian, in which case there
is no groupoid.
Catalogue: rt-not-moduli-stack-vector-bundles. -/
theorem not_cartesian_zero {T : Over B} (F : (relativeModules q).obj ⟨op T⟩)
    (hF : ¬ IsZero F) : ¬ relativeModules.cartesian q (zeroHom q F) := by
  intro hcart
  have hiso : IsIso (0 : F ⟶ ((relativeModules q).map (𝟙 T).op.toLoc).toFunctor.obj F) := hcart
  have key :=
    IsIso.hom_inv_id (0 : F ⟶ ((relativeModules q).map (𝟙 T).op.toLoc).toFunctor.obj F)
  rw [zero_comp] at key
  exact hF ((IsZero.iff_id_eq_zero F).2 key.symm)

/-- The objects of `Bun_n` are vector bundles of rank `n` on `P ×_B T`. This breaks if `Bun_n`
admits arbitrary families of modules.
Catalogue: rt-not-moduli-stack-vector-bundles. -/
theorem bunVect_isLocallyFreeOfRank {n : ℕ} (ξ : BunVect q n) :
    Scheme.Modules.IsLocallyFreeOfRank
      (Y := ((Over.pullback q).obj ξ.obj.obj.base).left) n ξ.obj.obj.fiber :=
  ξ.property

/-- The point of `Bun_r` over `A` given by the trivial bundle `O^r` on `P ×_B A`. -/
def trivialBundle (A : Over B) (r : ℕ) : BunVect q r :=
  ⟨⟨⟨A, freeMod ((Over.pullback q).obj A).left r⟩⟩, isLocallyFreeOfRank_free _ r⟩

/-- `Bun_n` is fibred in groupoids: all of its morphisms are cartesian. This breaks if morphisms of
families that are not cartesian are retained in `Bun_n`.
Catalogue: rt-not-moduli-stack-vector-bundles. -/
theorem bunVect_hom_isIso_fiber {n : ℕ} {ξ ζ : BunVect q n} (φ : ξ ⟶ ζ) :
    IsIso φ.hom.hom.fiber :=
  φ.hom.property

/-- For every `A`, the trivial bundle `O^r` supplies a point of `Bun_r`. This breaks if the rank is
off by a shift.
Catalogue: rt-not-moduli-stack-vector-bundles. -/
theorem nonempty_bunVect (A : Over B) (r : ℕ) : Nonempty (BunVect q r) :=
  Nonempty.intro (trivialBundle q A r)

end Family

/-- The scheme `Spec ℚ`, a single point. -/
abbrev pt : Scheme.{0} :=
  Spec (CommRingCat.of ℚ)

/-- The field `ℚ`, viewed as an object of `CommRingCat`. -/
abbrev ringQ : CommRingCat.{0} :=
  CommRingCat.of ℚ

/-- The polynomial ring `ℚ[x]`, whose spectrum is the affine line. -/
abbrev ringA1 : CommRingCat.{0} :=
  CommRingCat.of (Polynomial ℚ)

/-- The structure morphism `𝔸¹_ℚ → Spec ℚ` of the affine line, our test curve. -/
abbrev affineLine :
    Spec ringA1 ⟶ Spec ringQ :=
  Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (Polynomial ℚ)

/-- `Spec ℚ` over itself, used as the test scheme `T`. -/
abbrev baseT : Over (Spec ringQ) :=
  Over.mk (𝟙 (Spec ringQ))

/-- The base change `X ×_S T`, which here is `𝔸¹_ℚ`. -/
abbrev curveT : Over (Spec ringA1) :=
  (Over.pullback affineLine).obj baseT

section Trivial

open scoped MonObj
open CartesianMonoidalCategory

variable {C : Type*} [Category C]
variable [CartesianMonoidalCategory C]

/-- The action of `H` on `H ⊗ A` that multiplies the `H`-factor on the left. -/
abbrev leftModObj (H A : C) [GrpObj H] : ModObj H (H ⊗ A) where
  smul := (α_ H H A).inv ≫ μ ▷ A
  one_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [leftUnitor_hom, MonObj.mul_eq_mul, MonObj.comp_mul, MonObj.one_eq_one,
        MonObj.comp_one]
  mul_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonObj.mul_eq_mul, MonObj.comp_mul, mul_assoc]

attribute [local instance]
  leftModObj

/-- The formula defining the left action. -/
lemma left_smul (H A : C) [GrpObj H] :
    ModObj.smul (M := H) (X := H ⊗ A) = (α_ H H A).inv ≫ μ ▷ A :=
  rfl

/-- Acting on the left does not change the `A`-coordinate. -/
lemma left_smul_snd (H A : C) [GrpObj H] :
    ModObj.smul (M := H) (X := H ⊗ A) ≫ snd H A = snd H (H ⊗ A) ≫ snd H A := by
  simp [left_smul]

/-- The shear map, sending `(g, h, y)` to `((g h, y), (h, y))`, is invertible. -/
lemma isIso_left_shear (H A : C) [GrpObj H] [HasPullbacks C] :
    IsIso (pullback.lift (ModObj.smul (M := H) (X := H ⊗ A)) (snd H (H ⊗ A))
      (left_smul_snd H A)) := by
  refine ⟨lift
    ((pullback.fst (snd H A) (snd H A) ≫ fst H A) *
      (pullback.snd (snd H A) (snd H A) ≫ fst H A)⁻¹)
    (pullback.snd _ _), ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext <;>
      simp only [lift_fst, lift_snd, Category.assoc, Category.id_comp, MonObj.comp_mul,
        GrpObj.comp_inv, pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.lift_snd]
    simp [MonObj.comp_mul, MonObj.mul_eq_mul, left_smul]
  · apply pullback.hom_ext <;>
      simp only [lift_snd, pullback.lift_fst, pullback.lift_snd, Category.assoc,
        Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext; swap
    · simp [pullback.condition, left_smul]
    · simp [MonObj.comp_mul, MonObj.mul_eq_mul, left_smul]

variable {G Y : C} [GrpObj G]

/-- A map `t : Y → G` gives the right multiplication `(g, y) ↦ (g t(y), y)`. -/
def rightMul (t : Y ⟶ G) : G ⊗ Y ⟶ G ⊗ Y :=
  lift (fst G Y * (snd G Y ≫ t)) (snd G Y)

@[reassoc (attr := simp)]
lemma rightMul_snd (t : Y ⟶ G) : rightMul t ≫ snd G Y = snd G Y := by
  rw [rightMul, lift_snd]

@[reassoc (attr := simp)]
lemma rightMul_fst (t : Y ⟶ G) : rightMul t ≫ fst G Y = fst G Y * (snd G Y ≫ t) := by
  rw [rightMul, lift_fst]

lemma rightMul_comp_inv (t : Y ⟶ G) :
    rightMul t ≫ rightMul t⁻¹ = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [rightMul, MonObj.comp_mul, GrpObj.comp_inv, mul_assoc]

instance (t : Y ⟶ G) : IsIso (rightMul t) :=
  ⟨⟨rightMul t⁻¹, rightMul_comp_inv t, by simpa using rightMul_comp_inv t⁻¹⟩⟩

/-- The left action is equivariant for right multiplication. -/
lemma smul_rightMul (t : Y ⟶ G) :
    ModObj.smul (M := G) (X := G ⊗ Y) ≫ rightMul t =
      (G ◁ rightMul t) ≫ ModObj.smul (M := G) (X := G ⊗ Y) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [left_smul, rightMul, MonObj.mul_eq_mul, MonObj.comp_mul, mul_assoc]

instance (t : Y ⟶ G) : IsModHom G (rightMul t) :=
  ⟨smul_rightMul t⟩

/-- The projection `H ×_B V → V` is surjective, being split by the unit section. -/
lemma surjective_snd {B : Scheme.{u}} (H V : Over B) [GrpObj H] :
    Surjective (snd H V).left := by
  rw [Over.snd_left]
  let s : V.left ⟶ pullback H.hom V.hom :=
    pullback.lift (V.hom ≫ (η[H]).left) (𝟙 V.left) (by simp)
  have hs : s ≫ pullback.snd H.hom V.hom = 𝟙 V.left := pullback.lift_snd _ _ _
  have : Surjective (s ≫ pullback.snd H.hom V.hom) := by
    rw [hs]
    infer_instance
  exact Surjective.of_comp s _

variable {Z : Scheme.{u}}
variable (𝒢 W : Over Z) [GrpObj 𝒢]

/-- For `𝒢` flat and locally of finite presentation, the projection `𝒢 ×_Z W → W` as the
trivial `𝒢`-torsor. -/
def trivialTorsor
    [Flat 𝒢.hom]
    [LocallyOfFinitePresentation 𝒢.hom] :
    Scheme.Torsor 𝒢 W where
  tot := 𝒢 ⊗ W
  proj := snd 𝒢 W
  smul_proj := left_smul_snd 𝒢 W
  isIso_act := isIso_left_shear 𝒢 W
  flat := by
    rw [Over.snd_left]
    infer_instance
  surjective := surjective_snd 𝒢 W
  locallyOfFinitePresentation := by
    rw [Over.snd_left]
    infer_instance

end Trivial

/-- The structure map `𝔾_m → Spec ℚ`, with `𝔾_m = torusScheme ℚ ℤ`. -/
abbrev gmHom :
    torusScheme ringQ ℤ ⟶ Spec ringQ :=
  torusScheme ringQ ℤ ↘ Spec ringQ

instance :
    GrpObj (Over.mk gmHom) :=
  instGrpObjMultiplicativeGroup ringQ

instance :
    IsCommMonObj (Over.mk gmHom) :=
  inferInstanceAs
    (IsCommMonObj
      ((Spec (.of (AddMonoidAlgebra ℚ ℤ))).asOver (Spec ringQ)))

instance : Flat gmHom := by
  change Flat <| Spec.map <| CommRingCat.ofHom <|
    algebraMap ℚ (AddMonoidAlgebra ℚ ℤ)
  rw [Flat.SpecMap_iff]
  refine RingHom.flat_algebraMap_iff.mpr ?_
  infer_instance

instance :
    LocallyOfFinitePresentation gmHom := by
  have hfp : Algebra.FinitePresentation ℚ (AddMonoidAlgebra ℚ ℤ) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  change LocallyOfFinitePresentation <| Spec.map <| CommRingCat.ofHom <|
    algebraMap ℚ (AddMonoidAlgebra ℚ ℤ)
  rewrite [LocallyOfFinitePresentation.SpecMap_iff]
  exact RingHom.finitePresentation_algebraMap.mpr hfp

/-- The group that `Pic` of `𝔸¹_ℚ` uses, namely the constant group scheme
`𝔾_m × 𝔸¹ → 𝔸¹`. -/
abbrev gmA1 :
    Over (Spec ringA1) :=
  Over.mk (pullback.snd gmHom affineLine)

instance :
    GrpObj gmA1 :=
  Over.grpObjMkPullbackSnd

instance :
    IsCommMonObj gmA1 :=
  Over.isCommMonObj_mk_pullbackSnd

instance : Flat gmA1.hom := by
  dsimp
  infer_instance

instance : LocallyOfFinitePresentation gmA1.hom := by
  dsimp
  infer_instance

/-- `𝔾_m × 𝔸¹` as the trivial `𝔾_m`-torsor over `X ×_S T = 𝔸¹_ℚ`. -/
abbrev trivialGm :
    Scheme.Torsor gmA1 curveT :=
  trivialTorsor gmA1 curveT

open scoped MonObj in
/-- For the group law on `𝔾_m = Spec K[t, t⁻¹]` that `Pic` uses, the unit is the evaluation
`K[t, t⁻¹] → K` at `t = 1`. Fails if the law is additive (its unit is `t = 0`), or if `Pic` is
built on a group scheme different from `𝔾_m`.
Catalogue: rt-con-picard-stack. -/
theorem one_multiplicativeGroup_left (K : CommRingCat.{u}) :
    η[Over.mk (torusScheme K ℤ ↘ Spec K)].left =
      Spec.map (CommRingCat.ofHom
        (LaurentPolynomial.eval₂ (RingHom.id K) 1)) := by
  refine (one_spec_asOver_spec_left
    (R := K) (A := .of (AddMonoidAlgebra K ℤ))).trans ?_
  congr 2
  ext : 1 <;> ext <;> simp

/-- The point of `Pic(𝔸¹_ℚ)` over `T = Spec ℚ` given by the trivial `𝔾_m`-torsor. -/
def trivialPic :
    Pic affineLine :=
  ⟨baseT, trivialGm⟩

/-- `Pic(𝔸¹_ℚ)` has a point: the trivial line bundle, seen as the trivial `𝔾_m`-torsor
`𝔾_m × 𝔸¹` on `𝔸¹_ℚ` over `T = Spec ℚ`. This does not determine the group of `Pic`, since every
group (also `𝔾_m²`) has a trivial torsor; for that see `exists_pic_aut_ne_id`.
Catalogue: rt-con-picard-stack. -/
theorem nonempty_pic :
    Nonempty (Pic affineLine) :=
  Nonempty.intro trivialPic

section Extension

variable {P B : Scheme.{u}} (q : P ⟶ B) {r₁ r₂ : ℕ}

/-- The map `M₁ → M` of a point of `Fl^n_{n₁,n₂}` is a monomorphism. Fails if extensions are
replaced by complexes, where just `ι ≫ π = 0` is required.
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
theorem vectExtension_mono_ι (ξ : VectExtension q r₁ r₂) :
    Mono ξ.ι :=
  ShortComplex.ShortExact.mono_f ξ.shortExact

/-- The map `M → M₂` of a point of `Fl^n_{n₁,n₂}` is an epimorphism. Fails if just `ι ≫ π = 0` is
required.
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
theorem vectExtension_epi_π (ξ : VectExtension q r₁ r₂) :
    Epi ξ.π :=
  ShortComplex.ShortExact.epi_g ξ.shortExact

/-- On `X ×_S T`, the split extension `0 → O^n → O^n → 0 → 0`, whose quotient has rank
`n₂ = 0`. -/
def trivialExtension (A : Over B) (r : ℕ) :
    VectExtension q r 0 where
  base := A
  sub := freeMod ((Over.pullback q).obj A).left r
  mid := freeMod ((Over.pullback q).obj A).left r
  quot := freeMod ((Over.pullback q).obj A).left 0
  ι := 𝟙 _
  π :=
    (0 : (freeMod ((Over.pullback q).obj A).left r :
      (relativeModules q).obj ⟨op A⟩) ⟶ _)
  zero := comp_zero
  shortExact := by
    refine ShortComplex.ShortExact.mk'
      ((ShortComplex.exact_iff_epi _ rfl).2 ?_) ?_ ?_
    · change Epi (𝟙 _)
      infer_instance
    · change Mono (𝟙 _)
      infer_instance
    · exact ⟨fun s t _ => (isZero_freeMod_zero (Y := ((Over.pullback q).obj A).left)).eq_of_src s t⟩
  sub_rank := isLocallyFreeOfRank_free _ r
  mid_rank := isLocallyFreeOfRank_free _ r
  quot_rank :=
    isLocallyFreeOfRank_free _ 0

/-- Degenerate (`n₂ = 0`): `Fl^n_{n,0}` contains `0 → O^n → O^n → 0 → 0`. Fails if rank `0` is
not allowed, or if the middle term has a rank other than `n₁ + n₂`.
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
theorem nonempty_vectExtension (A : Over B) (r : ℕ) :
    Nonempty (VectExtension q r 0) :=
  Nonempty.intro (trivialExtension q A r)

/-- The functor `p_{n₁,n₂}` sends an extension to its middle term `M`, with `T` unchanged.
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
theorem toMid_obj (ξ : VectExtension q r₁ r₂) :
    ((VectExtension.toMid q r₁ r₂).obj ξ).obj.obj =
      ⟨ξ.base, ξ.mid⟩ :=
  rfl

/-- The functor `q_{n₁,n₂}` sends an extension to its outer terms `(M₁, M₂)`, a point of
`Bun_{n₁} ×_{Sch/S} Bun_{n₂}` with `T` unchanged.
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
theorem toSubQuot_obj (ξ : VectExtension q r₁ r₂) :
    ((VectExtension.toSubQuot q r₁ r₂).obj ξ).base = ξ.base ∧
      ((VectExtension.toSubQuot q r₁ r₂).obj ξ).fst = ξ.sub ∧
      ((VectExtension.toSubQuot q r₁ r₂).obj ξ).snd = ξ.quot :=
  ⟨rfl, rfl, rfl⟩

/-- For a morphism `f`, both components of its image under `q_{n₁,n₂}` have the base map
`T' → T` of `f`. Fails if `q_{n₁,n₂}` takes values in the plain product of categories
`Bun_{n₁} × Bun_{n₂}`, where the two base maps are unrelated, and not in the fibre product over
`Sch/S`.
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
theorem toSubQuot_map_base {ξ ζ : VectExtension q r₁ r₂} (φ : ξ ⟶ ζ) :
    ((VectExtension.toSubQuot q r₁ r₂).map φ).fst.base =
        ((VectExtension.toSubQuot q r₁ r₂).map φ).snd.base ∧
      ((VectExtension.toSubQuot q r₁ r₂).map φ).snd.base = φ.mid.base :=
  And.intro (φ.sub_base.trans φ.quot_base.symm) φ.quot_base

/-- Morphisms of `Fl^n_{n₁,n₂}` are compatible with the quotient maps `π : M → M₂`. Fails if
compatibility is imposed for `ι` alone.
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
theorem hom_comm_π {ξ ζ : VectExtension q r₁ r₂} (φ : ξ ⟶ ζ) :
    CommSq (Y := ⟨ξ.base, ξ.quot⟩) (Z := ⟨ζ.base, ζ.quot⟩)
      φ.mid
      ((CoGrothendieck.ι (relativeModules q) ξ.base).map ξ.π)
      ((CoGrothendieck.ι (relativeModules q) ζ.base).map ζ.π)
      φ.quot :=
  φ.comm_π

/-- Morphisms of `Fl^n_{n₁,n₂}` are compatible with the inclusions `ι : M₁ → M`.
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
theorem hom_comm_ι {ξ ζ : VectExtension q r₁ r₂} (φ : ξ ⟶ ζ) :
    CommSq (Y := ⟨ξ.base, ξ.mid⟩) (Z := ⟨ζ.base, ζ.mid⟩)
      φ.sub
      ((CoGrothendieck.ι (relativeModules q) ξ.base).map ξ.ι)
      ((CoGrothendieck.ι (relativeModules q) ζ.base).map ζ.ι)
      φ.mid :=
  φ.comm_ι

end Extension

section Split

variable {Y : Scheme.{u}} {n : ℕ} {M : Y.Modules}

/-- `O_B` regarded as a module over itself. -/
abbrev unitMod (B : Scheme.{u}) :
    B.Modules :=
  SheafOfModules.unit B.ringCatSheaf

/-- The `k`-th basis vector of `O^n`, as a map `O → O^n`. -/
abbrev basisVec (k : Fin n) :
    unitMod Y ⟶ freeMod Y n :=
  SheafOfModules.ιFree (ULift.up k)

/-- The map `O^n → M` with prescribed values on the basis vectors. -/
def freeDesc (w : Fin n → (unitMod Y ⟶ M)) :
    freeMod Y n ⟶ M :=
  Cofan.IsColimit.desc
    (SheafOfModules.isColimitFreeCofan (R := Y.ringCatSheaf) (ULift.{u} (Fin n)))
    fun k => w k.down

@[reassoc (attr := simp)]
lemma basisVec_freeDesc (w : Fin n → (unitMod Y ⟶ M)) (k : Fin n) :
    basisVec k ≫ freeDesc w = w k :=
  Cofan.IsColimit.fac
    (SheafOfModules.isColimitFreeCofan (R := Y.ringCatSheaf) (ULift.{u} (Fin n)))
    (fun i : ULift.{u} (Fin n) => w i.down) (ULift.up k)

lemma hom_ext_free {s t : freeMod Y n ⟶ M}
    (hst : ∀ k : Fin n, basisVec k ≫ s = basisVec k ≫ t) :
    s = t :=
  Cofan.IsColimit.hom_ext
    (SheafOfModules.isColimitFreeCofan (R := Y.ringCatSheaf) (ULift.{u} (Fin n)))
    _ _ fun k => hst k.down

/-- The inclusion `O → O²` of the first basis vector. -/
def splitι :
    freeMod Y 1 ⟶ freeMod Y 2 :=
  freeDesc ![basisVec 0]

/-- The projection `O² → O` to the second coordinate. -/
def splitπ :
    freeMod Y 2 ⟶ freeMod Y 1 :=
  freeDesc ![0, basisVec 0]

/-- The projection `O² → O` to the first coordinate, which retracts `splitι`. -/
def splitr :
    freeMod Y 2 ⟶ freeMod Y 1 :=
  freeDesc ![basisVec 0, 0]

/-- The inclusion `O → O²` of the second basis vector, which is a section of `splitπ`. -/
def splits :
    freeMod Y 1 ⟶ freeMod Y 2 :=
  freeDesc ![basisVec 1]

lemma hom_ext_one {s t : freeMod Y 1 ⟶ M}
    (hst : basisVec 0 ≫ s = basisVec 0 ≫ t) :
    s = t :=
  hom_ext_free (Fin.forall_fin_one.mpr hst)

lemma hom_ext_two {s t : freeMod Y 2 ⟶ M}
    (hfst : basisVec 0 ≫ s = basisVec 0 ≫ t)
    (hsnd : basisVec 1 ≫ s = basisVec 1 ≫ t) :
    s = t :=
  hom_ext_free (Fin.forall_fin_two.mpr ⟨hfst, hsnd⟩)

lemma splitι_splitπ : splitι (Y := Y) ≫ splitπ = 0 := by
  refine hom_ext_one ?_
  simp [splitι, splitπ]

/-- The sequence `0 → O → O² → O → 0` splits, by `O² = O ⊕ O`. -/
def splitting :
    (ShortComplex.mk (splitι (Y := Y)) splitπ
      splitι_splitπ).Splitting where
  r := splitr
  s := splits
  f_r := hom_ext_one <| by
    simp [splitι, splitr]
  s_g := hom_ext_one <| by
    simp [splits, splitπ]
  id := by
    refine hom_ext_two ?_ ?_ <;>
      simp [Preadditive.comp_add, splitι, splitπ, splitr, splits]

end Split

section ExtensionPoint

variable {P B : Scheme.{u}} (q : P ⟶ B)

/-- The point of `Fl^2_{1,1}` given by the split extension `0 → O → O² → O → 0` on
`X ×_S T`. -/
def splitExtension (A : Over B) :
    VectExtension q 1 1 where
  base := A
  sub := freeMod ((Over.pullback q).obj A).left 1
  mid := freeMod ((Over.pullback q).obj A).left 2
  quot := freeMod ((Over.pullback q).obj A).left 1
  ι := splitι
  π := splitπ
  zero := splitι_splitπ
  shortExact := splitting.shortExact
  sub_rank :=
    isLocallyFreeOfRank_free _ 1
  mid_rank :=
    isLocallyFreeOfRank_free _ 2
  quot_rank :=
    isLocallyFreeOfRank_free _ 1

/-- Non-degenerate (`n₁ = n₂ = 1`): `Fl^2_{1,1}` contains the split extension
`0 → O → O² → O → 0` on `X ×_S T`. Fails if the definition does not accept split sequences as
short exact, or if the middle term has a rank other than `n₁ + n₂`.
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
theorem nonempty_vectExtension_one_one (A : Over B) :
    Nonempty (VectExtension q 1 1) :=
  Nonempty.intro (splitExtension q A)

/-- Non-instance: since `M₁ → M` has to be injective, no point of `Fl^n_{n₁,n₂}` has `ι = 0` and
`M₁ ≠ 0`. Fails if only exactness at `M`, or only `ι ≫ π = 0`, is required in place of short
exactness.
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
theorem vectExtension_ι_ne_zero {r₁ r₂ : ℕ} (ξ : VectExtension q r₁ r₂)
    (hξ : ¬ IsZero ξ.sub) :
    ξ.ι ≠ 0 := by
  intro hzero
  refine hξ ?_
  have hmono : Mono ξ.ι := vectExtension_mono_ι q ξ
  rw [hzero] at hmono
  exact IsZero.of_mono_zero _ ξ.mid

end ExtensionPoint

/-- Over `X = S = T = Spec ℚ`, the split extension `0 → ℚ² → ℚ² → 0 → 0` (degenerate, as
`n₂ = 0`).
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
def splitExtensionPt :
    VectExtension (𝟙 pt) 2 0 :=
  trivialExtension (𝟙 pt)
    (Over.mk (𝟙 pt)) 2

/-- The identity of the split extension over a point, as a morphism of extensions (degenerate,
being an identity map).
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
def splitExtensionPtId :
    VectExtension.Hom (𝟙 pt)
      splitExtensionPt splitExtensionPt :=
  VectExtension.Hom.id
    (𝟙 pt) splitExtensionPt

section Pair

variable {P B : Scheme.{u}} (q : P ⟶ B)

/-- The point of `Bun_{r₁} ×_{Sch/S} Bun_{r₂}` given by the trivial bundles `O^{r₁}` and
`O^{r₂}` on `X ×_S T`. -/
def trivialPair (A : Over B) (r₁ r₂ : ℕ) :
    BunVectPair q r₁ r₂ where
  base := A
  fst := freeMod ((Over.pullback q).obj A).left r₁
  snd := freeMod ((Over.pullback q).obj A).left r₂
  fst_rank := isLocallyFreeOfRank_free _ r₁
  snd_rank := isLocallyFreeOfRank_free _ r₂

/-- `-1 : F → F`, sent to the CoGrothendieck construction, is a cartesian morphism. -/
lemma cartesian_neg_pair {A : Over B} (F : (relativeModules q).obj ⟨op A⟩) :
    relativeModules.cartesian q
      ((CoGrothendieck.ι (relativeModules q) A).map (-𝟙 F)) := by
  have hneg : IsIso (-𝟙 F) := ⟨-𝟙 F, by simp, by simp⟩
  change IsIso ((-𝟙 F) ≫ ((relativeModules q).mapId ⟨op A⟩).inv.toNatTrans.app F)
  infer_instance

/-- Every point of `Bun_{n₁} ×_{Sch/S} Bun_{n₂}` has the automorphism `(-1, -1)` lying
over `𝟙 T`. -/
def negPairHom {r₁ r₂ : ℕ} (ξ : BunVectPair q r₁ r₂) :
    BunVectPair.Hom q ξ ξ where
  fst := (CoGrothendieck.ι (relativeModules q) ξ.base).map (-𝟙 ξ.fst)
  snd := (CoGrothendieck.ι (relativeModules q) ξ.base).map (-𝟙 ξ.snd)
  base_eq := rfl
  cartesian := ⟨cartesian_neg_pair q _, cartesian_neg_pair q _⟩

end Pair

/-- A point of `Bun_1 ×_{Sch/S} Bun_2` with both bundles nonzero: the pair `(O, O²)` of trivial
bundles of ranks `1` and `2` on the curve `X = 𝔸¹_ℚ`, for `S = T = Spec ℚ`.
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
def pairA1 :
    BunVectPair affineLine 1 2 :=
  trivialPair affineLine baseT 1 2

/-- A morphism of `Bun_1 ×_{Sch/S} Bun_2`: the automorphism `(-1, -1)` of `(O, O²)` on `𝔸¹_ℚ`. Its
two components are cartesian and share the base map `𝟙 T`.
Catalogue: rt-def-stack-extensions-fl-n-n1-n2-two-projections. -/
def pairA1Neg :
    BunVectPair.Hom affineLine
      pairA1 pairA1 :=
  negPairHom affineLine pairA1

section Induction

open scoped MonObj
open CartesianMonoidalCategory

attribute [local instance]
  leftModObj

/-- The squaring map `g ↦ g²` of `𝔾_m × 𝔸¹` (on coordinates, `t ↦ t²`). It is a
homomorphism since `𝔾_m` is commutative, and it differs from the identity. -/
abbrev sqGm :
    gmA1 ⟶ gmA1 :=
  lift (𝟙 gmA1) (𝟙 gmA1) ≫ μ

/-- The self-map `φ(g, x) = (g², x)` of the trivial `𝔾_m`-torsor. -/
abbrev sqMap :
    gmA1 ⊗ curveT ⟶ gmA1 ⊗ curveT :=
  sqGm ▷ curveT

/-- `φ` is equivariant along squaring, `φ(h · (g, x)) = h² · φ(g, x)`. -/
lemma smul_sqMap :
    ModObj.smul (M := gmA1) (X := gmA1 ⊗ curveT) ≫ sqMap =
      (sqGm ⊗ₘ sqMap) ≫
        ModObj.smul (M := gmA1) (X := gmA1 ⊗ curveT) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [left_smul, MonObj.comp_mul, MonObj.mul_eq_mul]
  rw [sqGm, ← Category.assoc, comp_lift,
    Category.comp_id, ← Hom.mul_def]
  exact mul_mul_mul_comm ..

/-- A change-of-group point along `g ↦ g²` on `𝔸¹_ℚ`, with `T = Spec ℚ`. Both `E` and `F`
are the trivial `𝔾_m`-torsor, and `φ(g, x) = (g², x)`. -/
def sqInduction :
    Bun.Induction affineLine sqGm where
  base := baseT
  torsor := trivialGm
  induced := trivialGm
  map := sqMap
  map_proj := whiskerRight_snd _ _
  smul_map := smul_sqMap

/-- There is a change-of-group point along the homomorphism `g ↦ g²` of `𝔾_m` on `𝔸¹_ℚ`, which is
not the identity: take trivial torsors and `φ(g, x) = (g², x)`. Being nonempty does not by itself
determine `smul_map` (if `g ↦ 1` took the place of `i`, the collapse `φ(g, x) = (1, x)` would be a
point); for that see `exists_induction_sqMap`. Fails if `φ` is required to lie over a map other
than that of `X_T`.
Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
theorem nonempty_induction_sq :
    Nonempty (Bun.Induction affineLine sqGm) :=
  Nonempty.intro sqInduction

/-- Some point along `g ↦ g²` consists of the trivial torsors `E = F` together with
`φ(g, x) = (g², x)`, which satisfies `φ(h · e) = h² · φ(e)`. Fails if `i` is the identity, or if
`smul_map` ignores `i` (with `g ↦ 1` in its place `φ` would have to be invariant, which
`(g, x) ↦ (g², x)` is not).
Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
theorem exists_induction_sqMap :
    ∃ ind : Bun.Induction affineLine sqGm,
      HEq ind.torsor trivialGm ∧
        HEq ind.induced trivialGm ∧
          HEq ind.map sqMap :=
  ⟨sqInduction, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- Any two endomorphisms of `Spec ℚ` agree (so each is the identity). -/
lemma spec_rat_ext (s t : Spec ringQ ⟶ Spec ringQ) :
    s = t := by
  have hst : Spec.preimage s = Spec.preimage t := by
    have hhom := RingHom.ext_rat (Spec.preimage s).hom (Spec.preimage t).hom
    ext z
    exact congrFun (congrArg DFunLike.coe hhom) z
  calc
    s = Spec.map (Spec.preimage s) := (Spec.map_preimage s).symm
    _ = Spec.map (Spec.preimage t) := congrArg Spec.map hst
    _ = t := Spec.map_preimage t

/-- Evaluation `ℚ[t, t⁻¹] → ℚ` at `t = r`, that is, the rational point `r` of `𝔾_m`. -/
def evalAt (r : ℚ) (hr : r ≠ 0) :
    CommRingCat.of (AddMonoidAlgebra ℚ ℤ) ⟶ ringQ :=
  CommRingCat.ofHom
    (LaurentPolynomial.eval₂ (RingHom.id ℚ) (Units.mk0 r hr))

/-- The section of `𝔾_m × 𝔸¹ → 𝔸¹` over `curveT` with constant value `r`. -/
def constAt (r : ℚ) (hr : r ≠ 0) :
    curveT ⟶ gmA1 :=
  Over.homMk
    (pullback.lift
      (curveT.hom ≫ affineLine ≫ Spec.map (evalAt r hr))
      curveT.hom
      (by
        rw [Category.assoc, Category.assoc,
          spec_rat_ext (Spec.map (evalAt r hr) ≫ gmHom) (𝟙 _),
          Category.comp_id]))
    (pullback.lift_snd _ _ _)

/-- The automorphism of the trivial `𝔾_m`-bundle in `Bun_{𝔾_m}`, over `𝟙 T`, that
multiplies on the right by a section `w`. -/
def mulBun (w : curveT ⟶ gmA1) :
    (⟨baseT, trivialGm⟩ :
      Bun affineLine gmA1) ⟶
        ⟨baseT, trivialGm⟩ where
  base := 𝟙 _
  tot := rightMul w
  isModHom :=
    inferInstanceAs (IsModHom gmA1 (rightMul w))
  isPullback := by
    have hinv := rightMul_comp_inv w⁻¹
    rw [inv_inv w] at hinv
    have hiso : IsIso (X := trivialGm.tot)
        (Y := trivialGm.tot) (rightMul w) :=
      ⟨rightMul w⁻¹, rightMul_comp_inv w, hinv⟩
    rw [CategoryTheory.Functor.map_id]
    exact IsPullback.of_horiz_isIso
      ⟨by simp [trivialGm, trivialTorsor]⟩

/-- The map `(g, x) ↦ (g², x)` carries right multiplication by `w` to right multiplication
by `w²`. -/
lemma sqMap_rightMul (w : curveT ⟶ gmA1) :
    sqMap ≫ rightMul (w * w) =
      rightMul w ≫ sqMap := by
  have hgroup : (sqMap ≫ rightMul (w * w)) ≫ fst gmA1 curveT =
      (rightMul w ≫ sqMap) ≫ fst gmA1 curveT := by
    simp only [Category.assoc, rightMul_fst, MonObj.comp_mul,
      sqMap, sqGm, whiskerRight_snd_assoc]
    simp [MonObj.comp_mul, MonObj.mul_eq_mul]
    exact mul_mul_mul_comm ..
  have hcurve : (sqMap ≫ rightMul (w * w)) ≫ snd gmA1 curveT =
      (rightMul w ≫ sqMap) ≫ snd gmA1 curveT := by
    simp [sqMap]
  apply CartesianMonoidalCategory.hom_ext <;> assumption

/-- An automorphism of the point `sqInduction` over `𝟙 T`, given by `(g, x) ↦ (2g, x)` on
`E` and `(g, x) ↦ (4g, x)` on `F`. These are compatible with `φ(g, x) = (g², x)`. -/
def sqInductionAut :
    Bun.Induction.Hom affineLine
      sqInduction sqInduction where
  src :=
    mulBun (constAt 2 two_ne_zero)
  tgt :=
    mulBun
      (constAt 2 two_ne_zero * constAt 2 two_ne_zero)
  base_eq := rfl
  map_comm := sqMap_rightMul _

/-- Equivariance of the identity of `G ⊗ Y` along `e` forces `e` to fix all points. -/
lemma fst_eq_fst_comp_of_smul
    {D : Type*} [Category D]
    [CartesianMonoidalCategory D]
    {G Y : D} [GrpObj G] (e : G ⟶ G)
    (he : ModObj.smul (M := G) (X := G ⊗ Y) ≫ 𝟙 _ =
      (e ⊗ₘ 𝟙 _) ≫
        ModObj.smul (M := G) (X := G ⊗ Y)) :
    fst G Y = fst G Y ≫ e := by
  -- the group coordinate of both sides at the point `(g, (1, y))`
  have hcoord := congrArg
    (fun k => lift (fst G Y) (lift 1 (snd G Y)) ≫ k ≫ fst G Y) he
  simpa [left_smul, MonObj.comp_mul, MonObj.mul_eq_mul] using hcoord

/-- The sections with constant values `2` and `3` are distinct. -/
lemma constAt_two_ne_three :
    constAt 2 two_ne_zero ≠
      constAt 3 three_ne_zero := by
  intro hconst
  -- the components in `𝔾_m` agree
  have hcomp := congrArg
    (fun w : curveT ⟶ gmA1 => w.left ≫ pullback.fst gmHom affineLine) hconst
  simp only [constAt, Over.homMk_left, pullback.lift_fst] at hcomp
  -- so they agree at the origin of the affine line
  let origin : Spec ringQ ⟶ curveT.left :=
    pullback.lift (𝟙 _)
      (Spec.map (CommRingCat.ofHom
        (Polynomial.evalRingHom 0)))
      (spec_rat_ext _ _)
  have horigin := congrArg (origin ≫ ·) hcomp
  simp only [← Category.assoc] at horigin
  rw [spec_rat_ext ((origin ≫ curveT.hom) ≫ affineLine) (𝟙 _),
    Category.id_comp, Category.id_comp] at horigin
  -- and the coordinate `t` would take the same value
  have hcoord := congrArg
    (fun k => k.hom (LaurentPolynomial.T 1)) (Spec.map_injective horigin)
  simp [evalAt, LaurentPolynomial.eval₂_T] at hcoord

/-- If right multiplication by `w` is the identity on the trivial `𝔾_m`-bundle, then
`w = 1`. -/
lemma eq_one_of_mulBun_eq_id
    {w : curveT ⟶ gmA1} (hw : mulBun w = 𝟙 _) :
    w = 1 := by
  have hright : rightMul w = 𝟙 (gmA1 ⊗ curveT) :=
    congrArg Bun.Hom.tot hw
  have hgroup := congrArg (· ≫ fst gmA1 curveT) hright
  simp only [rightMul_fst, Category.id_comp] at hgroup
  have hpull : snd gmA1 curveT ≫ w = 1 :=
    mul_eq_left.1 hgroup
  calc
    w = lift (1 : curveT ⟶ gmA1) (𝟙 curveT) ≫ snd gmA1 curveT ≫ w := by
      rw [lift_snd_assoc, Category.id_comp]
    _ = 1 := by
      rw [hpull, MonObj.comp_one]

/-- As a point of `Pic(𝔸¹_ℚ)` over `T = Spec ℚ`, the trivial line bundle on `𝔸¹_ℚ` has a
nonidentity automorphism, namely multiplication by one of the units `2`, `3`. For the statement to
typecheck, `Pic` must be `Bun` of `X × 𝔾_m`. Fails if the only morphisms of `Pic` are identities,
or if `Pic` classifies torsors under a different group such as `𝔾_m²`.
Catalogue: rt-con-picard-stack. -/
theorem exists_pic_aut_ne_id :
    ∃ α : (⟨baseT, trivialGm⟩ : Pic affineLine) ⟶
        ⟨baseT, trivialGm⟩,
      α ≠ 𝟙 _ := by
  by_contra! hall
  have hone (w : curveT ⟶ gmA1) : w = 1 :=
    eq_one_of_mulBun_eq_id (hall (mulBun w))
  exact constAt_two_ne_three ((hone _).trans (hone _).symm)

/-- The identity of the trivial `𝔾_m`-torsor does not satisfy `smul_map` along
`g ↦ g²`. -/
lemma not_smul_map_id_aux :
    ¬ (ModObj.smul (M := gmA1) (X := gmA1 ⊗ curveT) ≫
          𝟙 (gmA1 ⊗ curveT) =
        (sqGm ⊗ₘ 𝟙 (gmA1 ⊗ curveT)) ≫
          ModObj.smul (M := gmA1) (X := gmA1 ⊗ curveT)) := by
  intro hsm
  have hfix := fst_eq_fst_comp_of_smul
    (G := gmA1) (Y := curveT) sqGm hsm
  rw [sqGm, ← Category.assoc, comp_lift,
    Category.comp_id, ← Hom.mul_def] at hfix
  -- the universal point satisfies `g = g²`, hence is `1`, and with it every section
  have huniv : fst gmA1 curveT = 1 :=
    mul_eq_left.1 hfix.symm
  have hone (w : curveT ⟶ gmA1) : w = 1 :=
    calc
      w = lift w (𝟙 curveT) ≫ fst gmA1 curveT := (lift_fst w (𝟙 curveT)).symm
      _ = 1 := by rw [huniv, MonObj.comp_one]
  exact constAt_two_ne_three ((hone _).trans (hone _).symm)

/-- Non-instance: over `T = Spec ℚ`, no point of `Bun.Induction` along `g ↦ g²` has `E` and `F`
both the trivial `𝔾_m`-torsor and `φ = 𝟙`, because `φ(h · e) = h² · φ(e)` is violated. Fails if `i`
is the identity, or if `smul_map` does not involve `i`.
Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
theorem not_smul_map_id :
    ¬ ∃ ind : Bun.Induction affineLine sqGm,
      ind.base = baseT ∧
        HEq ind.torsor trivialGm ∧
          HEq ind.induced trivialGm ∧
            HEq ind.map (𝟙 (gmA1 ⊗ curveT)) := by
  rintro ⟨ind, hA, hP, hQ, hψ⟩
  obtain ⟨A, P, Q, ψ, hover, hsm⟩ := ind
  dsimp only at hA hP hQ hψ
  subst hA
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hQ
  obtain rfl : ψ = 𝟙 (gmA1 ⊗ curveT) := eq_of_heq hψ
  exact not_smul_map_id_aux hsm

/-- For a section `w`, the automorphism of `sqInduction` over `𝟙 T` given by
`(g, x) ↦ (w g, x)` on `E` and `(g, x) ↦ (w² g, x)` on `F`. -/
def sqInductionAutAt (w : curveT ⟶ gmA1) :
    sqInduction ⟶ sqInduction :=
  (⟨mulBun w, mulBun (w * w), rfl,
      sqMap_rightMul w⟩ :
    Bun.Induction.Hom affineLine _ _)

/-- The point `sqInduction` has a nonidentity automorphism: for `w = 2` or `w = 3`, the one acting
by `(g, x) ↦ (w g, x)` on `E` and `(g, x) ↦ (w² g, x)` on `F`. Fails if `Bun.Induction` has only
identity morphisms, or if the component of a morphism in `Bun_𝒫` must be the identity.
Catalogue: rt-def-forgetful-maps-pp-qp-bunp. -/
theorem exists_induction_aut_ne_id :
    ∃ α : sqInduction ⟶ sqInduction,
      α ≠ 𝟙 _ := by
  by_contra! hall
  have hone (w : curveT ⟶ gmA1) : w = 1 :=
    eq_one_of_mulBun_eq_id
      (congrArg Bun.Induction.Hom.src (hall (sqInductionAutAt w)))
  exact constAt_two_ne_three ((hone _).trans (hone _).symm)

end Induction

section HomZero

variable {P B : Scheme.{u}} (q : P ⟶ B)

/-- The inclusion `1 × t : X_t → X_T` of the fibre of `X ×_S T` at a point `t` of `T`. -/
abbrev fibreIncl (A : Over B) (a : A.left) :=
  ((Over.pullback q).map
    (Over.homMk
      (U := Over.mk (A.left.fromSpecResidueField a ≫ A.hom))
      (A.left.fromSpecResidueField a) rfl)).left

/-- `Hom_0(M, M)` contains the identity of `M_T`.
Catalogue: rt-con-open-subset-hom-0-injective-bundle-maps-map-torsion-sheaf-st. -/
theorem id_mem_injectiveBundleMaps
    (E : P.Modules) (A : Over B) :
    𝟙 _ ∈ injectiveBundleMaps q E E A :=
  fun a => by
    rw [CategoryTheory.Functor.map_id]
    infer_instance

/-- Non-instance: if the zero map belongs to `Hom_0(M, M')`, then `M_t = 0` for every `t`. Fails if
`Hom_0` imposes no condition on a map, if it asks for surjectivity in place of injectivity, or if
the condition is imposed at a single point only.
Catalogue: rt-con-open-subset-hom-0-injective-bundle-maps-map-torsion-sheaf-st. -/
theorem isZero_fibre_of_zero_mem
    {E E' : P.Modules} {A : Over B}
    (hzero : 0 ∈ injectiveBundleMaps q E E' A) (a : A.left) :
    IsZero
      ((Scheme.Modules.pullback (fibreIncl q A a)).obj
        ((Scheme.Modules.pullback
          ((Over.pullback q).obj A).hom).obj E)) := by
  have hinj := hzero a
  rw [CategoryTheory.Functor.map_zero] at hinj
  exact IsZero.of_mono_zero _
    ((Scheme.Modules.pullback (fibreIncl q A a)).obj
      ((Scheme.Modules.pullback
        ((Over.pullback q).obj A).hom).obj E'))

/-- The pullback of a zero sheaf of modules is zero, since pullback is a left adjoint. -/
lemma isZero_pullback
    {Z W : Scheme.{u}} (g : Z ⟶ W)
    {F : W.Modules} (hF : IsZero F) :
    IsZero ((Scheme.Modules.pullback g).obj F) :=
  (IsInitial.isInitialObj
    (Scheme.Modules.pullback g) F hF.isInitial).isZero

/-- When the source module is zero, the zero map belongs to `Hom_0(0, M')`: it is injective on all
fibres, for any `M'`. Fails if surjectivity is asked for in place of injectivity.
Catalogue: rt-con-open-subset-hom-0-injective-bundle-maps-map-torsion-sheaf-st. -/
theorem zero_mem_injectiveBundleMaps
    {E M' : P.Modules} (hE : IsZero E) (A : Over B) :
    0 ∈ injectiveBundleMaps q E M' A :=
  fun _ =>
    IsZero.mono (isZero_pullback _ (isZero_pullback _ hE)) _

/-- For the identity `M_T → M_T`, the quotient `π(𝟙)` vanishes. Fails if `π` sends `φ` to its
source or to its target.
Catalogue: rt-con-open-subset-hom-0-injective-bundle-maps-map-torsion-sheaf-st. -/
theorem isZero_torsionQuotient_id
    (E : P.Modules) (A : Over B) :
    IsZero
      (injectiveBundleMaps.torsionQuotient q
        ⟨𝟙 _, id_mem_injectiveBundleMaps q E A⟩) :=
  isZero_cokernel_of_epi _

/-- For the zero map `0 → M'_T`, the quotient `π(0)` is the whole of `M'_T`, so it is nonzero as
soon as `M'_T` is. Fails if `π` is `0`, the source, or the kernel (also `0` in this case).
Catalogue: rt-con-open-subset-hom-0-injective-bundle-maps-map-torsion-sheaf-st. -/
theorem torsionQuotient_zero
    {E : P.Modules} (E' : P.Modules)
    (hE : IsZero E) (A : Over B) :
    Nonempty
      (injectiveBundleMaps.torsionQuotient q
          ⟨0, zero_mem_injectiveBundleMaps q (M' := E') hE A⟩ ≅
        (Scheme.Modules.pullback
          ((Over.pullback q).obj A).hom).obj E') :=
  Nonempty.intro cokernelZeroIsoTarget

end HomZero

end VectorBundleSanity
