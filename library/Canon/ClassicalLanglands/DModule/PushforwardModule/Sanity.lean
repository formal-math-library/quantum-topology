import Canon.ClassicalLanglands.DModule.PushforwardModule
import Canon.Lemmas.ClassicalLanglands.DModule.ConjugateDirectImage
import Canon.Lemmas.ClassicalLanglands.DModule.PullbackOperator
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.ModuleEquivalence
import Canon.Lemmas.LanglandsSatake.Convolution.LiftDelta
import Canon.Lemmas.LanglandsSatake.Fibre.PushforwardIdentity
import Canon.Lemmas.LanglandsStatement.DimensionPart
import Canon.Lemmas.LanglandsStatement.Satake.SystemBiproducts
import Canon.Lemmas.FurtherNotions.DModuleExamples.LaurentModule
import Canon.Lemmas.SatakeTheory.DModuleFoundations.DeltaTransfer
import Canon.Lemmas.SatakeTheory.DModuleFunctors.Delta
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ULift

/-!
# Tests of the pushforward of D-modules

An operator on the target acts on the class of `t ⊗ m` through its action on the transfer
bimodule; sections over opens away from the image vanish; the pushforward of the functions of the
point along the identity has a non-zero section. Along an affine immersion it is the direct image
in degree zero, so along the origin of the line it does not kill the functions.

Along an open immersion it is the direct image of sheaves, so the functions on the punctured line
give the Laurent polynomials on the line.

Along the identity it is the identity functor, and along a composite of closed immersions it is the
composite. Along a closed immersion it is Kashiwara's equivalence onto the modules that vanish off
the image. At a point it takes the functions to the operators modulo the coordinates, on the affine
line to `D/Dx`; so there it is not the right adjoint of the inverse image.
-/

noncomputable section

namespace ClassicalLanglands.PushforwardModuleSanity

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry TopologicalSpace Opposite LanglandsStatement

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y)

/-- The class of an element of `D_{Y←X} ⊗ M` in the pushforward. -/
def pushClass (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (V : Y.left.Opens)
    (z : ((transferBimoduleLeft f).tensorObj M.val).obj (op ((Opens.map f.left.base).obj V))) :
    ((pushforwardDModule f).obj M).val.obj (op V) :=
  (((PresheafOfModules.sheafificationAdjunction.{u}
    (𝟙 (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj).obj)).unit.app
      ((transferBimoduleLeft f).tensorObj M.val)).app _).hom z

/-- An operator `P` on `V` sends the class of `t ⊗ m` to that of `(P t) ⊗ m`. -/
theorem smul_pushClass (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (V : Y.left.Opens)
    (P : (differentialOperatorSheaf Y).obj.obj (op V))
    (W : RelativeBimodule.Nhds (𝟙 X.left.toTopCat) ((Opens.map f.left.base).obj V))
    (t : (transferBimoduleLeft f).carrier.obj (op ((Opens.map f.left.base).obj V)))
    (m : M.val.obj (op W.1)) :
    P • pushClass f M V ((transferBimoduleLeft f).tmul W t m) =
      pushClass f M V ((transferBimoduleLeft f).tmul W
        ((formRelativeAction f).act (V := V) le_rfl P t) m) := by
  let s : (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj).obj.obj
      (op ((Opens.map f.left.base).obj V)) := toGerms (f := f.left.base) le_rfl P
  refine Eq.trans (((((PresheafOfModules.sheafificationAdjunction.{u}
    (𝟙 (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj).obj)).unit.app
      ((transferBimoduleLeft f).tensorObj M.val)).app _).hom.map_smul s
        ((transferBimoduleLeft f).tmul W t m)).symm) ?_
  refine congrArg (pushClass f M V) (((transferBimoduleLeft f).smul_tmul W s t m).trans ?_)
  exact congrArg (fun t' => (transferBimoduleLeft f).tmul W t' m)
    ((formRelativeAction f).smul_toGerms le_rfl P t)

/-- The pushforward has no sections away from the image. -/
theorem eq_zero_of_preimage_eq_bot (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (V : Y.left.Opens) (hV : (Opens.map f.left.base).obj V = ⊥)
    (z : ((pushforwardDModule f).obj M).val.obj (op V)) : z = 0 := by
  let N := (transferBimoduleLeft f).sheafTensorOnSheaves.obj M
  refine TopCat.Sheaf.eq_of_locally_eq' (X := X.left.toTopCat) (⟨N.val.presheaf, N.isSheaf⟩)
    (PEmpty.elim : PEmpty.{u + 1} → Opens X.left.toTopCat) ((Opens.map f.left.base).obj V)
    (fun i => i.elim) (fun x hx => ((hV ▸ hx : x ∈ (⊥ : Opens X.left.toTopCat))).elim) _ _
    (fun i => i.elim)

omit [CharZero k] [Smooth X.hom] in
theorem subsingleton_of_point (X : Over (Spec (CommRingCat.of k))) [IsIso X.hom] :
    Subsingleton X.left :=
  have : Subsingleton (Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  ⟨fun _ _ => X.hom.isOpenEmbedding.injective (Subsingleton.elim _ _)⟩

/-- The functions on a point, as scalars. -/
def pointScalars (X : Over (Spec (CommRingCat.of k))) [IsIso X.hom] : Γ(X.left, ⊤) ≃+* k :=
  haveI : IsIso X.hom.appTop := inferInstanceAs (IsIso (X.hom.app ⊤))
  ((asIso (X.hom.appTop)).commRingCatIsoToRingEquiv.symm).trans
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv

omit [CharZero k] [Smooth X.hom] in
theorem pointScalars_algebraMap (X : Over (Spec (CommRingCat.of k))) [IsIso X.hom] (c : k) :
    pointScalars X (algebraMap k Γ(X.left, ⊤) c) = c := by
  have h : algebraMap k Γ(X.left, ⊤) c =
      X.hom.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c) := by
    change ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appLE ⊤ ⊤ _).hom c = _
    exact congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c))
      (X.hom.appLE_eq_app (U := ⊤))
  rw [h]
  have : IsIso X.hom.appTop := inferInstanceAs (IsIso (X.hom.app ⊤))
  exact (congrArg (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv
    ((asIso X.hom.appTop).commRingCatIsoToRingEquiv.symm_apply_apply
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c))).trans
        ((Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.apply_symm_apply c)

variable (X) in
/-- The scalar of a function on an open containing the point. -/
def scalarAt [IsIso X.hom] (W : RelativeBimodule.Nhds (𝟙 X.left.toTopCat)
    (⊤ : Opens X.left.toTopCat)) : (structureModule X).val.obj (op W.1) →+ k :=
  (pointScalars X).toRingHom.toAddMonoidHom.comp
    (restrictSections X (show (⊤ : X.left.Opens) ≤ W.1 from W.2)).toRingHom.toAddMonoidHom

omit [CharZero k] [Smooth X.hom] in
theorem pullbackSections_id {U V : X.left.Opens} (h : U ≤ V) (a : Γ(X.left, V)) :
    pullbackSections (𝟙 X) (U := U) (V := V) h a = restrictSections X h a := by
  change ((𝟙 X : X ⟶ X).left.appLE V U h).hom a = (X.left.presheaf.map (homOfLE h).op).hom a
  exact congrArg (fun φ : Γ(X.left, V) ⟶ Γ(X.left, U) => φ.hom a) (Category.id_comp _)

/-- The identity operator `ω → ω` as a section of the transfer bimodule of the identity. -/
def identitySection : (formRelativeAction (𝟙 X)).toPresheafOfModules.obj
    (op (⊤ : Opens X.left.toTopCat)) :=
  (⟨fun i => restrictFormLinear X (U := i.1.1) (U' := i.1.2) i.2.2,
    fun i j hV hU η => (TopForm.restrict_restrict (show i.1.2 ≤ i.1.1 from i.2.2) hU η).trans
      (TopForm.restrict_restrict hV (show j.1.2 ≤ j.1.1 from j.2.2) η).symm,
    fun _ _ => ⟨⊤, trivial, 0, fun i _ => isOrderLE_zero_iff.2 fun a η =>
      (TopForm.restrict_smul (show i.1.2 ≤ i.1.1 from i.2.2) a η).trans
        (congrArg (· • TopForm.restrict (show i.1.2 ≤ i.1.1 from i.2.2) η)
          (pullbackSections_id (show i.1.2 ≤ i.1.1 from i.2.2) a).symm)⟩⟩ :
    (formSetting (𝟙 X)).operators ⊤)

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
theorem constantGerms_add (U : X.left.Opens) (c d : k) :
    constantGerms f (c + d) U = constantGerms f c U + constantGerms f d U :=
  ((toGerms (f := f.left.base) (U := U) (V := (⊤ : Opens Y.left)) fun _ _ => trivial).comp
    (constantOperator Y (op ⊤))).map_add c d

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
theorem constantGerms_mul (U : X.left.Opens) (c d : k) :
    constantGerms f (c * d) U = constantGerms f c U * constantGerms f d U :=
  ((toGerms (f := f.left.base) (U := U) (V := (⊤ : Opens Y.left)) fun _ _ => trivial).comp
    (constantOperator Y (op ⊤))).map_mul c d

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
theorem constantGerms_one (U : X.left.Opens) : constantGerms f 1 U = 1 :=
  ((toGerms (f := f.left.base) (U := U) (V := (⊤ : Opens Y.left)) fun _ _ => trivial).comp
    (constantOperator Y (op ⊤))).map_one

omit [CharZero k] [Smooth X.hom] in
/-- Every operator on the point is a scalar. -/
theorem exists_eq_algebraMap_point [IsIso X.hom] (r : differentialOperatorsOn X ⊤) :
    ∃ c : k, algebraMap k (differentialOperatorsOn X ⊤) c = r := by
  have hsub := subsingleton_of_point X
  refine ⟨pointScalars X (r.1 ⟨⊤, le_rfl⟩ 1), Eq.symm ?_⟩
  refine Subtype.ext (funext fun W => LinearMap.ext fun a => ?_)
  change r.1 W a = pointScalars X (r.1 ⟨⊤, le_rfl⟩ 1) • a
  obtain ⟨W, hW⟩ := W
  by_cases hne : W = ⊤
  · subst hne
    obtain ⟨b, rfl⟩ : ∃ b : k, algebraMap k Γ(X.left, ⊤) b = a :=
      ⟨pointScalars X a, (pointScalars X).injective (pointScalars_algebraMap X _)⟩
    rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_comm (pointScalars X _)]
    refine congrArg (b • ·) ((pointScalars X).injective ?_)
    rw [← Algebra.algebraMap_eq_smul_one, pointScalars_algebraMap]
  · have : W = ⊥ := eq_bot_iff.2 fun x hx => (hne (eq_top_iff.2 fun y _ =>
      hsub.elim x y ▸ hx)).elim
    subst this
    exact Subsingleton.elim _ _

omit [CharZero k] [Smooth X.hom] in
/-- A scalar operator multiplies the scalar of a function. -/
theorem scalarAt_algebraMap_smul [IsIso X.hom] (hW : (⊤ : Opens X.left.toTopCat) ≤
      (Opens.map (𝟙 X.left.toTopCat)).obj ⊤) (c : k)
    (m : (structureModule X).val.obj (op (⊤ : Opens X.left.toTopCat))) :
    scalarAt X ⟨⊤, hW⟩ (constantOperator X (op ⊤) c • m) = scalarAt X ⟨⊤, hW⟩ m * c := by
  let m' : Γ(X.left, ⊤) := m
  change pointScalars X (restrictSections X le_rfl (c • m')) =
    pointScalars X (restrictSections X le_rfl m') * c
  rw [map_smul, Algebra.smul_def, map_mul, pointScalars_algebraMap, mul_comm]

omit [Smooth Y.hom] in
/-- Scalars pass from the transfer bimodule to the functions. -/
theorem scalar_balanced [IsIso X.hom]
    (W : RelativeBimodule.Nhds (𝟙 X.left.toTopCat) (⊤ : Opens X.left.toTopCat))
    (r : (differentialOperatorSheaf X).obj.obj (op W.1))
    (t : (transferBimoduleLeft (𝟙 X)).carrier.obj (op (⊤ : Opens X.left.toTopCat)))
    (m : (structureModule X).val.obj (op W.1)) :
    constantGerms (𝟙 X) (scalarAt X W m) ⊤ •
        (transferBimoduleLeft (𝟙 X)).act W.2 (MulOpposite.op r) t =
      constantGerms (𝟙 X) (scalarAt X W (r • m)) ⊤ • t := by
  obtain ⟨W, hW⟩ := W
  obtain rfl : W = ⊤ := eq_top_iff.2 hW
  obtain ⟨c, hc⟩ := exists_eq_algebraMap_point (X := X) r
  have hr : r = constantOperator X (op ⊤) c := hc.symm
  rw [hr, scalarAt_algebraMap_smul hW c m, constantGerms_mul, mul_smul]
  exact congrArg (fun z => constantGerms (𝟙 X) (scalarAt X ⟨⊤, hW⟩ m) ⊤ • z)
    (transferAct_constantOperator (𝟙 X) hW c t)

/-- The evaluation `t ⊗ m ↦ m t` on the point. -/
def evalPoint [IsIso X.hom] :
    (transferBimoduleLeft (𝟙 X)).TensorObj (structureModule X).val (⊤ : Opens X.left.toTopCat)
      →ₛₗ[RingHom.id ((inverseImageRing (𝟙 X : X ⟶ X).left.base
        (differentialOperatorSheaf X).obj).obj.obj (op (⊤ : Opens X.left.toTopCat)))]
      (transferBimoduleLeft (𝟙 X)).carrier.obj (op (⊤ : Opens X.left.toTopCat)) :=
  (transferBimoduleLeft (𝟙 X)).lift (RingHom.id _)
    (fun W => AddMonoidHom.mk' (fun t => AddMonoidHom.mk'
        (fun m => constantGerms (𝟙 X) (scalarAt X W m) ⊤ • t)
        fun m m' => by rw [map_add, constantGerms_add, add_smul])
      fun t t' => by ext m; exact smul_add _ t t')
    (fun W s t m => by
      change constantGerms (𝟙 X) _ ⊤ • s • t = s • constantGerms (𝟙 X) _ ⊤ • t
      rw [← mul_smul, constantGerms_comm, mul_smul])
    (fun W r t m => scalar_balanced W r t m)
    (fun W W' j t m => congrArg (fun a => constantGerms (𝟙 X) (pointScalars X a) ⊤ • t)
      (restrictSections_restrictSections X j.le (show (⊤ : X.left.Opens) ≤ W'.1 from W'.2) m).symm)

omit [Smooth Y.hom] in
/-- The identity operator on forms of a point is not zero. -/
theorem identitySection_ne_zero [IsIso X.hom] [SmoothOfRelativeDimension 0 X.hom] :
    identitySection (X := X) ≠ 0 := by
  intro h1
  let η : TopForm X ⊤ := ⟨fun i => if h : i.1 = 0 then
      haveI : IsEmpty (Fin i.1) := h ▸ inferInstance
      AlternatingMap.constOfIsEmpty _ _ _ 1 else 0, fun n W W' h v => by
    dsimp only
    split_ifs with hn
    · exact map_one _
    · exact map_zero _⟩
  have h2 : TopForm.restrict (show (⊤ : X.left.Opens) ≤ ⊤ from le_rfl) η = 0 :=
    congrArg (fun φ : (formSetting (𝟙 X)).operators ⊤ =>
      φ.1 ⟨(⊤, ⊤), le_rfl, fun _ _ => trivial⟩ η) h1
  have hle : (⊤ : X.left.Opens) ≤ ⊤ ⊓ dimensionLocus X 0 := by
    rw [dimensionLocus_eq_top X 0, inf_idem]
  have h3 : (1 : Γ(X.left, ⊤)) = 0 :=
    congrArg (fun θ : TopForm X ⊤ => θ.eval 0 ⟨⊤, hle⟩ Fin.elim0) h2
  exact one_ne_zero (α := k) ((map_one (pointScalars X)).symm.trans
    ((congrArg (pointScalars X) h3).trans (map_zero _)))

omit [Smooth Y.hom] in
/-- The class of `id ⊗ 1` evaluates to the identity. -/
theorem evalPoint_identity [IsIso X.hom] :
    evalPoint ((transferBimoduleLeft (𝟙 X)).tmul ⟨⊤, le_rfl⟩ identitySection (1 : Γ(X.left, ⊤))) =
      identitySection := by
  refine ((transferBimoduleLeft (𝟙 X)).lift_tmul _ _ _ _ _ _ _ _).trans ?_
  have h1 : scalarAt X ⟨(⊤ : Opens X.left.toTopCat), le_rfl⟩ (1 : Γ(X.left, ⊤)) = 1 :=
    (congrArg (pointScalars X) (map_one (restrictSections X le_rfl))).trans
      (map_one (pointScalars X))
  change constantGerms (𝟙 X) (scalarAt X ⟨(⊤ : Opens X.left.toTopCat), le_rfl⟩ (1 : Γ(X.left, ⊤))) ⊤ •
      identitySection (X := X) = _
  rw [h1, constantGerms_one, one_smul]

omit [Smooth Y.hom] in
/-- Over a point a class is zero only if the tensor is. -/
theorem eq_zero_of_pushClass_eq_zero [IsIso X.hom]
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (z : ((transferBimoduleLeft (𝟙 X)).tensorObj M.val).obj (op (⊤ : Opens X.left.toTopCat)))
    (h : pushClass (𝟙 X) M ⊤ z = 0) : z = 0 := by
  have hsub := subsingleton_of_point X
  let N := (transferBimoduleLeft (𝟙 X)).tensorObj M.val
  have e := congrArg (fun φ => φ.app (op (⊤ : Opens X.left.toTopCat)))
    (PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app
      (𝟙 (inverseImageRing (𝟙 X : X ⟶ X).left.base (differentialOperatorSheaf X).obj).obj) N)
  have h' : (CategoryTheory.toSheafify (Opens.grothendieckTopology X.left.toTopCat) N.presheaf).app
      (op (⊤ : Opens X.left.toTopCat)) z = 0 := (ConcreteCategory.congr_hom e z).symm.trans h
  have ⟨x⟩ : Nonempty X.left :=
    have : Nonempty (Spec (CommRingCat.of k)) := inferInstanceAs (Nonempty (PrimeSpectrum k))
    ⟨(asIso X.hom).inv this.some⟩
  obtain ⟨W, i, hi, hxW⟩ := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X.left.toTopCat)
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X.left.toTopCat) N.presheaf)
    (X := op (⊤ : Opens X.left.toTopCat)) z 0 (h'.trans (map_zero _).symm) x trivial
  obtain rfl : W = ⊤ := eq_top_iff.2 fun y _ => hsub.elim x y ▸ hxW
  obtain rfl : i = 𝟙 _ := Subsingleton.elim _ _
  simp [Presheaf.equalizerSieve] at hi
  exact hi

omit [Smooth Y.hom] in
/-- On the point the class of `id ⊗ 1` is not zero. -/
theorem exists_ne_zero_point [IsIso X.hom] [SmoothOfRelativeDimension 0 X.hom] :
    ∃ z : ((pushforwardDModule (𝟙 X)).obj (structureModule X)).val.obj (op ⊤), z ≠ 0 :=
  ⟨pushClass (𝟙 X) (structureModule X) ⊤
      ((transferBimoduleLeft (𝟙 X)).tmul ⟨⊤, le_rfl⟩ identitySection (1 : Γ(X.left, ⊤))),
    fun h => identitySection_ne_zero (evalPoint_identity.symm.trans
      ((congrArg evalPoint (eq_zero_of_pushClass_eq_zero _ _ h)).trans (map_zero evalPoint)))⟩

/-- The pushforward along the identity of `Spec ℚ` does not kill the functions. -/
theorem exists_ne_zero_rat :
    haveI : CharZero (ULift.{u} ℚ) :=
      charZero_of_injective_ringHom (ULift.ringEquiv (R := ℚ)).symm.toRingHom.injective
    let X : Over (Spec (CommRingCat.of (ULift.{u} ℚ))) := Over.mk (𝟙 _)
    haveI : Smooth X.hom := inferInstanceAs (Smooth (𝟙 _))
    ∃ z : ((pushforwardDModule (𝟙 X)).obj (structureModule X)).val.obj (op ⊤), z ≠ 0 := by
  have : CharZero (ULift.{u} ℚ) :=
    charZero_of_injective_ringHom (ULift.ringEquiv (R := ℚ)).symm.toRingHom.injective
  intro X
  have : IsIso X.hom := inferInstanceAs (IsIso (𝟙 _))
  have : SmoothOfRelativeDimension 0 X.hom :=
    inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 _))
  have : Smooth X.hom := inferInstanceAs (Smooth (𝟙 _))
  exact exists_ne_zero_point

section AffineImmersion

attribute [local instance] HasDerivedCategory.standard

/-- Along an affine immersion it is the cohomology in degree zero of the direct image. -/
theorem nonempty_iso_homology_directImage [IsImmersion f.left] [IsAffineHom f.left]
    (L : SheafOfModules.{u} (differentialOperatorSheaf X)) (hL : isQuasicoherentDModule X L) :
    Nonempty ((DerivedCategory.homologyFunctor _ 0).obj ((directImage f).obj
        ((DerivedCategory.singleFunctor _ 0).obj L)) ≅ (pushforwardDModule f).obj L) :=
  nonempty_iso_homology_directImage_zero (hasTransferCharts f) hL

/-- Along the origin of the line it does not kill the functions. -/
theorem not_isZero_pushforward_origin :
    ¬ Limits.IsZero ((pushforwardDModule rationalOrigin).obj (structureModule rationalPoint)) := by
  have : IsClosedImmersion rationalOrigin.left :=
    IsClosedImmersion.spec_of_surjective _ fun a => ⟨MvPolynomial.C a, by simp⟩
  obtain ⟨e⟩ := nonempty_iso_homology_directImage rationalOrigin (structureModule rationalPoint)
    (isIntegrableConnection_functions rationalPoint).isQuasicoherentDModule
  exact fun h => not_isZero_homology_directImage_structureModule rationalOrigin (h.of_iso e)

end AffineImmersion

section OpenImmersion

open DifferentialOperatorSheafTests (specOver derivationOperator)
open Polynomial LaurentPolynomial

/-- Along an open immersion the sections over `W` are those over the part of `W` in the source, on
which an operator on `W` acts through its restriction. -/
theorem exists_sections_equiv_of_isOpenImmersion [IsOpenImmersion f.left]
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (W : Y.left.Opens) :
    ∃ e : ((pushforwardDModule f).obj M).val.obj (op W) ≃+ M.val.obj (op (f.left ⁻¹ᵁ W)),
      ∀ (P : differentialOperatorsOn Y W) (s : ((pushforwardDModule f).obj M).val.obj (op W)),
        e ((show (differentialOperatorSheaf Y).obj.obj (op W) from P) • s) =
          (show (differentialOperatorSheaf X).obj.obj (op (f.left ⁻¹ᵁ W)) from
            pullOperators f (f.left.image_preimage_le W) P) • e s :=
  exists_pushforwardDModule_equiv f M W

/-- **From the punctured line to the line the functions go to the Laurent polynomials**, with the
multiplication by polynomials and the derivative `xⁿ ↦ n xⁿ⁻¹`. -/
theorem exists_sections_equiv_laurent (k : Type u) [Field k] [CharZero k] :
    ∃ e : ((pushforwardDModule (puncturedLineInclusion k)).obj
        (structureModule (specOver k k[T;T⁻¹]))).val.obj (op ⊤) ≃+ k[T;T⁻¹],
      (∀ (p : k[X]) s, e ((show (differentialOperatorSheaf (specOver k k[X])).obj.obj (op ⊤) from
        mulOn (specOver k k[X]) ⊤ (functionsOnSpec k k[X] p)) • s) = toLaurent p * e s) ∧
      ∀ s, e ((show (differentialOperatorSheaf (specOver k k[X])).obj.obj (op ⊤) from
        derivationOperator derivative') • s) = LaurentPolynomial.derivative (e s) :=
  exists_pushforwardDModule_equiv_laurent k

end OpenImmersion

section Functoriality

/-- Along the identity it is the identity functor. -/
theorem nonempty_iso_id (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] :
    Nonempty (pushforwardDModule (𝟙 X) ≅ 𝟭 (SheafOfModules.{u} (differentialOperatorSheaf X))) :=
  LanglandsSatake.nonempty_pushforwardDModule_id_iso X

variable [IsClosedImmersion f.left]

/-- Along a composite of closed immersions it is the composite. -/
theorem nonempty_iso_comp {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] (g : Y ⟶ Z)
    [IsClosedImmersion g.left] :
    Nonempty (pushforwardDModule f ⋙ pushforwardDModule g ≅ pushforwardDModule (f ≫ g)) :=
  LanglandsSatake.nonempty_pushforwardDModule_comp_iso f g

/-- Kashiwara's equivalence, on maps: along a closed immersion the functor is fully faithful. -/
theorem bijective_map (M N : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Function.Bijective ((pushforwardDModule f).map : (M ⟶ N) → _) :=
  bijective_map_pushforwardDModule f M N

/-- Kashiwara's equivalence, on objects: along a closed immersion its values on quasi-coherent
modules are the quasi-coherent modules that vanish off the image. -/
theorem isZeroOn_compl_range_iff {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (hM : isQuasicoherentDModule Y M) :
    IsZeroOn M ⟨(Set.range f.left)ᶜ, f.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩ ↔
      ∃ N : SheafOfModules.{u} (differentialOperatorSheaf X), isQuasicoherentDModule X N ∧
        Nonempty ((pushforwardDModule f).obj N ≅ M) :=
  ⟨exists_iso_pushforwardDModule_of_isZeroOn f hM, fun ⟨N, _, ⟨e⟩⟩ =>
    IsZeroOn.of_iso e ((isZeroOn_pushforwardDModule_iff f N).2 fun U hU =>
      subsingleton_of_forall_eq (0 : DSections N U) fun _ =>
        dSections_ext_nhds fun z hz => (hU hz ⟨z, rfl⟩).elim)⟩

end Functoriality

section Delta

open SatakeTheory.DModuleFunctors

/-- At a point with coordinates `x₁, …, x_d` the pushforward of the functions has on the chart one
generator, killed exactly by `D x₁ + ⋯ + D x_d`. -/
theorem exists_delta_of_coordinates {k : Type u} [Field k] [CharZero k]
    {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] (i : Point.point k ⟶ Y)
    [IsClosedImmersion i.left] {U : Y.left.Opens} (hU : IsAffineOpen U) {d : ℕ}
    (c : CoordinateSystem k Γ(Y.left, U) (Fin 0 ⊕ Fin d))
    (hker : RingHom.ker (preimageSections i U) = c.subspaceIdeal) :
    ∃ δ : ((pushforwardDModule i).obj (structureModule (Point.point k))).val.obj (op U),
      (∀ s, ∃ P : (differentialOperatorSheaf Y).obj.obj (op U), P • δ = s) ∧
        ∀ P : (differentialOperatorSheaf Y).obj.obj (op U), P • δ = 0 ↔
          P ∈ (Submodule.span ((differentialOperatorSheaf Y).obj.obj (op U))
            (Set.range fun l => multiplication Y U (c.coord (.inr l))) : Set _) :=
  exists_delta_generator_of_coordinates i hU c hker

/-- The left ideal `D x₁ + ⋯ + D x_d` of coordinates `x₁, …, x_d`. -/
def coordinateLeftIdeal {k : Type u} [Field k] {Y : Over (Spec (CommRingCat.of k))}
    {U : Y.left.Opens} {d : ℕ} (c : CoordinateSystem k Γ(Y.left, U) (Fin 0 ⊕ Fin d)) :
    Submodule ((differentialOperatorSheaf Y).obj.obj (op U))
      ((differentialOperatorSheaf Y).obj.obj (op U)) :=
  Submodule.span _ (Set.range fun l => multiplication Y U (c.coord (.inr l)))

/-- So at a point with coordinates the functions go to `D/(D x₁ + ⋯ + D x_d)`. -/
theorem exists_delta_coordinateLeftIdeal {k : Type u} [Field k] [CharZero k]
    {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] (i : Point.point k ⟶ Y)
    [IsClosedImmersion i.left] {U : Y.left.Opens} (hU : IsAffineOpen U) {d : ℕ}
    (c : CoordinateSystem k Γ(Y.left, U) (Fin 0 ⊕ Fin d))
    (hker : RingHom.ker (preimageSections i U) = c.subspaceIdeal) :
    ∃ δ : ((pushforwardDModule i).obj (structureModule (Point.point k))).val.obj (op U),
      (∀ s, ∃ P : (differentialOperatorSheaf Y).obj.obj (op U), P • δ = s) ∧
        ∀ P : (differentialOperatorSheaf Y).obj.obj (op U),
          P • δ = 0 ↔ P ∈ coordinateLeftIdeal c :=
  exists_delta_of_coordinates i hU c hker

/-- At the origin of the affine line it takes the functions to `D/Dx`. -/
theorem exists_delta (k : Type u) [Field k] [CharZero k] :
    ∃ δ : ((pushforwardDModule (lineOrigin k)).obj (structureModule (Point.point k))).val.obj
        (op (⊤ : (affineLineOver k).left.Opens)),
      (∀ s, ∃ P : (differentialOperatorSheaf (affineLineOver k)).obj.obj (op ⊤), P • δ = s) ∧
        ∀ P : (differentialOperatorSheaf (affineLineOver k)).obj.obj (op ⊤),
          P • δ = 0 ↔ ∃ Q, Q * coordinateOperator k = P :=
  exists_delta_generator

/-- So at the origin of the line it gives a non-zero section that the coordinate kills. -/
theorem exists_delta_rat :
    ∃ (i : Over.mk (𝟙 (Spec (CommRingCat.of ℚ))) ⟶ affineLineOver ℚ)
      (δ : ((pushforwardDModule i).obj (structureModule (Over.mk (𝟙 _)))).val.obj (op ⊤)),
      pullbackSections i (U := ⊤) (V := ⊤) le_top ((affineLineCoordinate ℚ).coord 0) = 0 ∧ δ ≠ 0 ∧
        (mulOn (affineLineOver ℚ) ⊤ ((affineLineCoordinate ℚ).coord 0) :
          (differentialOperatorSheaf (affineLineOver ℚ)).obj.obj (op ⊤)) • δ = 0 := by
  have h₀ : pullbackSections (lineOrigin ℚ) (U := ⊤) (V := ⊤) le_top
      ((affineLineCoordinate ℚ).coord 0) = 0 :=
    (ker_preimageSections_lineOrigin (k := ℚ)).ge (Ideal.mem_span_singleton_self _)
  obtain ⟨δ, -, h⟩ := exists_delta ℚ
  refine ⟨lineOrigin ℚ, δ, h₀, fun hδ => ?_, (h _).2 ⟨1, one_mul _⟩⟩
  obtain ⟨Q, hQ⟩ := (h 1).1 ((congrArg _ hδ).trans (smul_zero _))
  have := smoothOfRelativeDimension_affineLineOver (k := ℚ)
  obtain ⟨e, -, he, -⟩ := exists_deltaEquiv (lineOrigin ℚ)
    (SixOperations.AffineLineExt.isAffineOpen_line ℚ) (affineLineCoordinate ℚ)
    (dimensionLocus_eq_top (affineLineOver ℚ) 1).ge le_top
  refine one_ne_zero (e.injective ?_)
  let A := (formRelativeAction (lineOrigin ℚ)).act (U := ⊤) (V := ⊤) le_top
  have h₁ : A (coordinateOperator ℚ) (e 1) = 0 :=
    (he _ 0 (h₀.trans (map_zero _).symm)).trans (by rw [map_zero, map_zero])
  have h₂ : A (Q * coordinateOperator ℚ) (e 1) = 0 := by
    rw [map_mul]
    exact (congrArg (A Q) h₁).trans (map_zero (A Q))
  rw [hQ, map_one] at h₂
  exact h₂.trans (map_zero e).symm

open MvPolynomial in
/-- In characteristic zero every polynomial in one variable is a derivative. -/
theorem exists_pderiv_eq {A : Type*} [CommRing A] [Algebra ℚ A] (q : MvPolynomial (Fin 1) A) :
    ∃ p, pderiv 0 p = q := by
  induction q using MvPolynomial.induction_on' with
  | monomial m b =>
    refine ⟨monomial (m + Finsupp.single 0 1) (((m 0 + 1 : ℕ) : ℚ)⁻¹ • b), ?_⟩
    rw [pderiv_monomial, add_tsub_cancel_right]
    congr 1
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    rw [smul_mul_assoc, mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)), one_smul]
  | add p q hp hq =>
    obtain ⟨p', rfl⟩ := hp
    obtain ⟨q', rfl⟩ := hq
    exact ⟨p' + q', map_add _ _ _⟩

/-- At the origin the coordinate maps the sections of `D_{pt→𝔸¹}` onto themselves. -/
theorem exists_transferPrecompose_eq {X : Over (Spec (CommRingCat.of ℚ))} (i : X ⟶ affineLineOver ℚ)
    (hX : IsCompact ((⊤ : X.left.Opens) : Set X.left))
    (h₀ : pullbackSections i (U := ⊤) (V := ⊤) le_top ((affineLineCoordinate ℚ).coord 0) = 0)
    (t : (functionSetting i).operators ⊤) :
    ∃ s, transferPrecompose i (U := ⊤) (V₀ := ⊤) le_top
      (mulOn (affineLineOver ℚ) ⊤ ((affineLineCoordinate ℚ).coord 0)) s = t := by
  have hV : IsAffineOpen (⊤ : (affineLineOver ℚ).left.Opens) := isAffineOpen_top (Spec _)
  obtain ⟨q, rfl⟩ :=
    (transferSection_bijective i hV (affineLineCoordinate ℚ) (W := ⊤) le_top hX).2 t
  obtain ⟨p, rfl⟩ := exists_pderiv_eq q
  refine ⟨_, (transferPrecompose_coord i hV (affineLineCoordinate ℚ) (W := ⊤) le_top 0 p).trans ?_⟩
  rw [h₀, MvPolynomial.C_0, zero_mul, zero_add]

/-- At the origin of the line it is not the right adjoint of the inverse image: that one takes the
functions to a module on which the coordinate is injective. -/
theorem exists_isEmpty_adjunction :
    ∃ i : Over.mk (𝟙 (Spec (CommRingCat.of ℚ))) ⟶ affineLineOver ℚ,
      IsEmpty ((transferBimodule i).sheafTensorOnSheaves ⊣ pushforwardDModule i) := by
  obtain ⟨i, δ, h₀, hδ, hx⟩ := exists_delta_rat
  refine ⟨i, ⟨fun adj => hδ ?_⟩⟩
  let T := transferBimodule i
  let O := structureModule (Over.mk (𝟙 (Spec (CommRingCat.of ℚ))))
  let e := (adj.rightAdjointUniq T.sheafTensorAdjunction).app O
  let δ' : T.homSections O.val ⊤ := (e.hom.val.app (op ⊤)).hom δ
  have hx' := (((e.hom.val.app (op ⊤)).hom.map_smul _ δ).symm.trans
    (congrArg (e.hom.val.app (op ⊤)).hom hx)).trans (map_zero _)
  have h : δ' = 0 := T.homSections_ext fun ⟨U, hU⟩ t => by
    obtain rfl | rfl := Point.eq_bot_or_eq_top U
    · have : Subsingleton Γ((Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))).left, ⊥) := inferInstance
      exact this.elim _ _
    · obtain ⟨s, rfl⟩ := exists_transferPrecompose_eq i (isAffineOpen_top (Spec _)).isCompact h₀ t
      exact congrArg (fun φ : T.homSections O.val ⊤ => φ.1 ⟨⊤, hU⟩ s) hx'
  have hi : (e.inv.val.app (op ⊤)).hom ((e.hom.val.app (op ⊤)).hom δ) = δ :=
    congrArg (fun g => (g.val.app (op ⊤)).hom δ) e.hom_inv_id
  exact hi.symm.trans ((congrArg (e.inv.val.app (op ⊤)).hom h).trans (map_zero _))

end Delta

end ClassicalLanglands.PushforwardModuleSanity

end
