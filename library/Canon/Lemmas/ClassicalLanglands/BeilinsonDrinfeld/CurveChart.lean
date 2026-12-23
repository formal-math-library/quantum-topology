import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.CurveLocalRing
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Over
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Affine neighbourhoods of finitely many points of a curve

Let `X` be an integral separated smooth curve over an algebraically closed field.  Finitely many
rational points lie in one affine open, and the ideal of a rational point in the functions on an
affine neighbourhood is non-zero and principal modulo its square.

A rational function that is a uniformiser up to a constant at each of the points is quasi-finite
near them, so by Zariski's main theorem they lie in an open subscheme of an affine scheme; prime
avoidance gives the affine open.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace BeilinsonDrinfeldGrassmannian

open Polynomial

/-- Finitely many points of an open subscheme of an affine scheme lie in a basic open inside
it. -/
theorem exists_basicOpen_le_of_finite {Z : Scheme.{u}} [IsAffine Z] (U : Z.Opens) {ι : Type*}
    [Finite ι] (z : ι → Z) (hz : ∀ i, z i ∈ U) :
    ∃ g : Γ(Z, ⊤), Z.basicOpen g ≤ U ∧ ∀ i, z i ∈ Z.basicOpen g := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, by simp, fun i => isEmptyElim i⟩
  let U' : (Spec Γ(Z, ⊤)).Opens := Z.isoSpec.inv ⁻¹ᵁ U
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal (R := Γ(Z, ⊤))
    ((U' : Set (Spec Γ(Z, ⊤)))ᶜ)).1 U'.2.isClosed_compl
  obtain ⟨g, hgI, hg⟩ : ∃ g ∈ I, ∀ i, g ∉ (Z.isoSpec.hom (z i)).asIdeal := by
    by_contra hne
    push Not at hne
    have hsub : (I : Set Γ(Z, ⊤)) ⊆
        ⋃ i ∈ (↑(Finset.univ : Finset ι) : Set ι), ((Z.isoSpec.hom (z i)).asIdeal : Set _) :=
      fun g hg => by
        obtain ⟨i, hi⟩ := hne g hg
        exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ i)) hi
    obtain ⟨i, -, hi⟩ := (Ideal.subset_union_prime (f := fun i => (Z.isoSpec.hom (z i)).asIdeal)
      (s := Finset.univ) (I := I) (Classical.arbitrary _) (Classical.arbitrary _)
      fun i _ _ _ => (Z.isoSpec.hom (z i)).isPrime).1 hsub
    have : Z.isoSpec.hom (z i) ∈ (U' : Set (Spec Γ(Z, ⊤)))ᶜ := hI ▸ hi
    refine this ?_
    show Z.isoSpec.inv (Z.isoSpec.hom (z i)) ∈ U
    rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
    exact hz i
  have hbasic : Z.basicOpen g = Z.isoSpec.hom ⁻¹ᵁ PrimeSpectrum.basicOpen g :=
    (Scheme.toSpecΓ_preimage_basicOpen Z g).symm
  refine ⟨g, fun x hx => ?_, fun i => ?_⟩
  · rw [hbasic] at hx
    by_contra hxU
    have : Z.isoSpec.hom x ∈ (U' : Set (Spec Γ(Z, ⊤)))ᶜ := by
      intro hmem
      apply hxU
      have hmem' : Z.isoSpec.inv (Z.isoSpec.hom x) ∈ U := hmem
      rwa [← Scheme.Hom.comp_apply, Iso.hom_inv_id] at hmem'
    have h' : Z.isoSpec.hom x ∈ PrimeSpectrum.zeroLocus (I : Set Γ(Z, ⊤)) := hI ▸ this
    exact hx (h' hgI)
  · rw [hbasic]
    exact hg i

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))]

variable (k X) in
/-- The structure map of a scheme over `k`. -/
abbrev toBase : X ⟶ Spec (CommRingCat.of k) := X ↘ Spec (CommRingCat.of k)

/-- Every open lies over the only open neighbourhood of the base point. -/
theorem le_preimage_top (U : X.Opens) : U ≤ (toBase k X) ⁻¹ᵁ ⊤ := fun _ _ => trivial

/-- The constants inside the functions on an open subscheme. -/
def sectionsHom (U : X.Opens) : k →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (toBase k X).appLE ⊤ U (le_preimage_top U)).hom

/-- The algebra structure of the functions on an open subscheme. -/
local instance sectionsAlgebra (U : X.Opens) : Algebra k Γ(X, U) := (sectionsHom U).toAlgebra

/-- Constants restrict to constants. -/
theorem map_sectionsHom {U V : X.Opens} (h : V ≤ U) (c : k) :
    X.presheaf.map (homOfLE h).op (sectionsHom U c) = sectionsHom (k := k) V c := by
  simp only [sectionsHom, CommRingCat.hom_comp, RingHom.comp_apply]
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map]

/-- The value of a function at a rational point lying in its domain. -/
def evalAt (p : Spec (CommRingCat.of k) ⟶ X) (hp : p ≫ (toBase k X) = 𝟙 _) (U : X.Opens)
    (hU : ⊤ ≤ p ⁻¹ᵁ U) : Γ(X, U) →ₐ[k] k where
  __ := (p.appLE U ⊤ hU ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom
  commutes' c := by
    show ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (toBase k X).appLE ⊤ U (le_preimage_top U) ≫ p.appLE U ⊤ hU ≫
      (Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom c = c
    rw [Scheme.Hom.appLE_comp_appLE_assoc]
    simp only [hp]
    have h2 : (Spec (CommRingCat.of k)).presheaf.map
        (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of k)).Opens) ≤ ⊤)).op = 𝟙 _ :=
      (congrArg _ (Subsingleton.elim _ (𝟙 _))).trans (CategoryTheory.Functor.map_id _ _)
    simp [Scheme.Hom.appLE]
    erw [h2]
    exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of k)) c

variable (p : Spec (CommRingCat.of k) ⟶ X) (hp : p ≫ (toBase k X) = 𝟙 _)

/-- Values at a point are compatible with restriction. -/
theorem evalAt_map {U V : X.Opens} (h : V ≤ U) (hU : ⊤ ≤ p ⁻¹ᵁ U) (hV : ⊤ ≤ p ⁻¹ᵁ V)
    (a : Γ(X, U)) : evalAt p hp V hV (X.presheaf.map (homOfLE h).op a) = evalAt p hp U hU a := by
  show ((X.presheaf.map (homOfLE h).op ≫ p.appLE V ⊤ hV) ≫ _).hom a = _
  rw [Scheme.Hom.map_appLE]
  rfl

/-- A function does not vanish at a point exactly when the point is in its basic open. -/
theorem evalAt_ne_zero_iff {U : X.Opens} (hU : ⊤ ≤ p ⁻¹ᵁ U) (a : Γ(X, U)) :
    evalAt p hp U hU a ≠ 0 ↔ ⊤ ≤ p ⁻¹ᵁ X.basicOpen a := by
  have key : (Spec (CommRingCat.of k)).basicOpen (p.appLE U ⊤ hU a) = p ⁻¹ᵁ X.basicOpen a := by
    rw [Scheme.basicOpen_appLE]
    exact top_inf_eq _
  constructor
  · intro h
    rw [← key, Scheme.basicOpen_of_isUnit]
    have h' := (IsUnit.mk0 _ h).map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv).hom
    convert h' using 1
    exact (Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of k)) _).symm
  · intro h h0
    rw [← key] at h
    have h0' : p.appLE U ⊤ hU a = 0 := by
      apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).hom).1
      rw [map_zero]
      exact h0
    rw [h0', Scheme.basicOpen_zero] at h
    exact (h (show default ∈ (⊤ : (Spec (CommRingCat.of k)).Opens) from trivial))

/-- A rational point in an affine open is determined by the values of functions at it. -/
theorem eq_of_evalAt_eq {U : X.Opens} (hU : IsAffineOpen U)
    (q : Spec (CommRingCat.of k) ⟶ X) (hq : q ≫ (toBase k X) = 𝟙 _) (hpU : ⊤ ≤ p ⁻¹ᵁ U)
    (hqU : ⊤ ≤ q ⁻¹ᵁ U) (h : evalAt p hp U hpU = evalAt q hq U hqU) : p = q := by
  have happ : p.appLE U ⊤ hpU = q.appLE U ⊤ hqU := by
    rw [← cancel_mono (Scheme.ΓSpecIso (CommRingCat.of k)).hom]
    exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom h)
  have : IsIso (isAffineOpen_top (Spec (CommRingCat.of k))).fromSpec := by
    rw [IsAffineOpen.fromSpec_top]
    infer_instance
  rw [← cancel_epi (isAffineOpen_top (Spec (CommRingCat.of k))).fromSpec,
    ← IsAffineOpen.SpecMap_appLE_fromSpec p hU _ hpU,
    ← IsAffineOpen.SpecMap_appLE_fromSpec q hU _ hqU, happ]

/-- Functions on an affine open of a scheme locally of finite type form an algebra of finite
type. -/
theorem finiteType_sections [LocallyOfFiniteType (toBase k X)] {U : X.Opens} (hU : IsAffineOpen U) :
    Algebra.FiniteType k Γ(X, U) :=
  RingHom.finiteType_algebraMap.1 <| RingHom.FiniteType.comp
    ((toBase k X).finiteType_appLE (isAffineOpen_top _) hU (le_preimage_top U))
    (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2)

/-- The functions on a basic open form a scalar tower over the constants. -/
theorem isScalarTower_sections {U V : X.Opens} (h : V ≤ U) [Algebra Γ(X, U) Γ(X, V)]
    (halg : algebraMap Γ(X, U) Γ(X, V) = (X.presheaf.map (homOfLE h).op).hom) :
    IsScalarTower k Γ(X, U) Γ(X, V) :=
  IsScalarTower.of_algebraMap_eq fun c => by rw [halg]; exact (map_sectionsHom h c).symm

/-- Every rational point of a smooth curve has an affine neighbourhood on which its ideal is
principal modulo its square and non-zero. -/
theorem exists_principal_chart [LocallyOfFiniteType (toBase k X)] [SmoothOfRelativeDimension 1 (toBase k X)] :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (hU : ⊤ ≤ p ⁻¹ᵁ U),
      RingHom.ker (evalAt p hp U hU) ≠ ⊥ ∧ ∃ t ∈ RingHom.ker (evalAt p hp U hU),
        RingHom.ker (evalAt p hp U hU) ≤
          RingHom.ker (evalAt p hp U hU) * RingHom.ker (evalAt p hp U hU) ⊔ Ideal.span {t} := by
  obtain ⟨U', -, V, hV, hxV, e, hsm⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := (toBase k X))
      (p (default : Spec (CommRingCat.of k)))
  obtain rfl : U' = ⊤ := top_le_iff.1 fun x _ => by
    rw [Subsingleton.elim x ((toBase k X) (p default))]
    exact e hxV
  have hpV : ⊤ ≤ p ⁻¹ᵁ V := fun x _ => by rw [Subsingleton.elim x default]; exact hxV
  have hsm' : (algebraMap k Γ(X, V)).IsStandardSmoothOfRelativeDimension (1 + 0) :=
    RingHom.IsStandardSmoothOfRelativeDimension.comp hsm
      (RingHom.IsStandardSmoothOfRelativeDimension.equiv
        (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv)
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap] at hsm'
  obtain ⟨g, hg⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 k Γ(X, V)
  let e₁ : k[X] ≃ₐ[k] MvPolynomial (Fin 1) k :=
    ((MvPolynomial.renameEquiv k (Equiv.ofUnique (Fin 1) PUnit.{1})).trans
      (MvPolynomial.uniqueAlgEquiv k PUnit.{1})).symm
  have hy : (Polynomial.aeval (g (e₁ Polynomial.X)) : k[X] →ₐ[k] Γ(X, V)) = g.comp e₁.toAlgHom :=
    Polynomial.algHom_ext (by simp)
  have het : (Polynomial.aeval (g (e₁ Polynomial.X)) : k[X] →ₐ[k] Γ(X, V)).toRingHom.Etale := by
    rw [hy]
    exact RingHom.Etale.stableUnderComposition _ _
      (RingHom.Etale.of_bijective e₁.bijective) hg
  have := finiteType_sections (k := k) hV
  obtain ⟨hle, hne⟩ := le_sq_sup_and_ne_bot_of_flat_of_formallyUnramified (g (e₁ Polynomial.X))
    (RingHom.Etale.iff_flat_and_formallyUnramified.1 het).1
    (RingHom.Etale.iff_flat_and_formallyUnramified.1 het).2.1 (evalAt p hp V hpV)
  exact ⟨V, hV, hpV, hne, _, by simp, hle⟩

section Integral

variable [IsIntegral X]

/-- The constants inside the function field. -/
local instance functionFieldAlgebra : Algebra k X.functionField :=
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  ((X.germToFunctionField ⊤).hom.comp (sectionsHom ⊤)).toAlgebra

/-- The germ of a restriction at the generic point. -/
theorem germToFunctionField_map {U V : X.Opens} [Nonempty U] [Nonempty V] (h : V ≤ U)
    (a : Γ(X, U)) :
    X.germToFunctionField V (X.presheaf.map (homOfLE h).op a) = X.germToFunctionField U a :=
  X.presheaf.germ_res_apply (homOfLE h) _ _ a

/-- Constants form a scalar tower up to the function field. -/
theorem isScalarTower_functionField (U : X.Opens) [Nonempty U] :
    IsScalarTower k Γ(X, U) X.functionField :=
  IsScalarTower.of_algebraMap_eq fun c => by
    have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
    show X.germToFunctionField ⊤ (sectionsHom ⊤ c) = X.germToFunctionField U (sectionsHom U c)
    rw [← map_sectionsHom (le_top : U ≤ ⊤), germToFunctionField_map]

variable [IsAlgClosed k] [IsSeparated (toBase k X)] [LocallyOfFiniteType (toBase k X)] [SmoothOfRelativeDimension 1 (toBase k X)]

/-- Finitely many rational points of a curve lie in one affine open. -/
theorem exists_affineOpen_mem {ι : Type*} [Finite ι]
    (p : ι → (Spec (CommRingCat.of k) ⟶ X)) (hp : ∀ i, p i ≫ (toBase k X) = 𝟙 _) :
    ∃ W : X.Opens, IsAffineOpen W ∧ ∀ i, ⊤ ≤ p i ⁻¹ᵁ W := by
  classical
  choose U hU hpU hne hprin using fun i => exists_principal_chart (p i) (hp i)
  have hne' : ∀ i, Nonempty (U i) := fun i => ⟨⟨p i default, hpU i trivial⟩⟩
  have := fun i => finiteType_sections (k := k) (hU i)
  have := fun i => isScalarTower_functionField (k := k) (U i)
  have := fun i => functionField_isFractionRing_of_isAffineOpen X (U i) (hU i)
  choose O hk ev t hmem hevk hev ht ht0 using fun i =>
    exists_valuationSubring (K := X.functionField) (evalAt (p i) (hp i) (U i) (hpU i))
      (hne i) (hprin i)
  obtain ⟨F, hF, hgen⟩ := exists_common_uniformizer O hk ev hevk t ht ht0
  -- representatives near the points
  choose a b hb hab using fun i => (hmem i F).1 (hF i)
  let D : ι → X.Opens := fun i => X.basicOpen (b i)
  have hDU : ∀ i, D i ≤ U i := fun i => X.basicOpen_le _
  have hpD : ∀ i, ⊤ ≤ p i ⁻¹ᵁ D i := fun i => (evalAt_ne_zero_iff _ _ _ _).1 (hb i)
  have hDne : ∀ i, Nonempty (D i) := fun i => ⟨⟨p i default, hpD i trivial⟩⟩
  have hbunit : ∀ i, IsUnit (X.presheaf.map (homOfLE (hDU i)).op (b i)) := fun i =>
    RingedSpace.isUnit_res_basicOpen _ (b i)
  let σ : ∀ i, Γ(X, D i) := fun i =>
    X.presheaf.map (homOfLE (hDU i)).op (a i) * ↑(hbunit i).unit⁻¹
  have hσb : ∀ i, σ i * X.presheaf.map (homOfLE (hDU i)).op (b i) =
      X.presheaf.map (homOfLE (hDU i)).op (a i) := fun i => by
    rw [mul_assoc, IsUnit.val_inv_mul, mul_one]
  have hσ : ∀ i, X.germToFunctionField (D i) (σ i) = F := fun i => by
    have hb0 : X.germToFunctionField (U i) (b i) ≠ 0 := fun h => hb i (by
      rw [(injective_iff_map_eq_zero _).1 (X.germToFunctionField_injective (U i)) _ h, map_zero])
    refine mul_right_cancel₀ hb0 (Eq.trans ?_ (hab i).symm)
    rw [← germToFunctionField_map (hDU i), ← map_mul, hσb, germToFunctionField_map]
    rfl
  -- glue them
  let V : X.Opens := iSup D
  obtain ⟨s, hs⟩ : ∃ s : Γ(X, V), ∀ i, X.presheaf.map (homOfLE (le_iSup D i)).op s = σ i := by
    refine (X.sheaf.existsUnique_gluing' D V (fun i => homOfLE (le_iSup D i)) le_rfl σ
      fun i j => ?_).exists
    have : Nonempty (D i ⊓ D j : X.Opens) := by
      obtain ⟨x, hx⟩ := nonempty_preirreducible_inter (D i).2 (D j).2
        ⟨p i default, hpD i trivial⟩ ⟨p j default, hpD j trivial⟩
      exact ⟨⟨x, hx⟩⟩
    apply X.germToFunctionField_injective (D i ⊓ D j)
    show X.germToFunctionField _ (X.presheaf.map (homOfLE inf_le_left).op (σ i)) =
      X.germToFunctionField _ (X.presheaf.map (homOfLE inf_le_right).op (σ j))
    rw [germToFunctionField_map, germToFunctionField_map, hσ, hσ]
  let φ : CommRingCat.of k[X] ⟶ Γ(X, V) :=
    CommRingCat.ofHom (eval₂RingHom (sectionsHom V) s)
  let v : V.toScheme ⟶ Spec (CommRingCat.of k[X]) := V.toSpecΓ ≫ Spec.map φ
  have hv : v ≫ Spec.map (CommRingCat.ofHom C) = V.ι ≫ (toBase k X) := by
    have : CommRingCat.ofHom C ≫ φ =
        (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (toBase k X).appTop ≫
          X.presheaf.map (homOfLE le_top).op := by
      ext c
      exact (eval₂_C (sectionsHom V) s).trans rfl
    rw [Category.assoc, ← Spec.map_comp, this, Spec.map_comp, Spec.map_comp, ← Category.assoc,
      ← Category.assoc, Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top, Category.assoc V.ι,
      ← Scheme.toSpecΓ_naturality]
    simp
  have : QuasiCompact v := by
    refine (quasiCompact_iff_compactSpace v).2 (isCompact_iff_compactSpace.1 ?_)
    rw [TopologicalSpace.Opens.coe_iSup]
    exact isCompact_iUnion fun i => ((hU i).basicOpen (b i)).isCompact
  have : IsSeparated (V.ι ≫ (toBase k X)) := inferInstance
  have : IsSeparated v := by
    rw [← hv] at this
    exact IsSeparated.of_comp v (Spec.map (CommRingCat.ofHom C))
  have : LocallyOfFiniteType v := by
    have h : LocallyOfFiniteType (V.ι ≫ (toBase k X)) := inferInstance
    rw [← hv] at h
    exact locallyOfFiniteType_of_comp v (Spec.map (CommRingCat.ofHom C))
  have hDV : ∀ i, D i ≤ V := le_iSup D
  let x : ι → V.toScheme := fun i => ⟨p i default, hDV i (hpD i trivial)⟩
  have hqf : ∀ i, x i ∈ v.quasiFiniteLocus := by
    intro i
    let _ : Algebra Γ(X, U i) Γ(X, D i) := (X.presheaf.map (homOfLE (hDU i)).op).hom.toAlgebra
    have := isScalarTower_sections (k := k) (hDU i) rfl
    have : IsLocalization.Away (b i) Γ(X, D i) :=
      (hU i).isLocalization_of_eq_basicOpen (b i) (homOfLE (hDU i)) rfl
    have hDa : IsAffineOpen (D i) := (hU i).basicOpen (b i)
    have := finiteType_sections (k := k) hDa
    set sU := evalAt (p i) (hp i) (U i) (hpU i)
    set sD := evalAt (p i) (hp i) (D i) (hpD i)
    have hres : ∀ c, sD (algebraMap Γ(X, U i) Γ(X, D i) c) = sU c := fun c =>
      evalAt_map _ _ (hDU i) (hpU i) (hpD i) c
    have hgood0 := le_sq_sup_of_span_eq_ker (IsFractionRing.injective Γ(X, U i) X.functionField)
      sU (O i) (hk i) (ev i) (hmem i) (hev i) (hF i) (hgen i) (hb i) (hab i)
    have hc : ev i ⟨F, hF i⟩ = sD (σ i) := by
      have h1 : algebraMap Γ(X, U i) X.functionField (a i) ∈ O i :=
        (hmem i _).2 ⟨a i, 1, by simp, by simp⟩
      have h2 : algebraMap Γ(X, U i) X.functionField (b i) ∈ O i :=
        (hmem i _).2 ⟨b i, 1, by simp, by simp⟩
      refine mul_right_cancel₀ (hb i) ?_
      rw [show sU (b i) = sD (X.presheaf.map (homOfLE (hDU i)).op (b i)) from (hres _).symm,
        ← map_mul, hσb, ← show sU (b i) = sD (X.presheaf.map (homOfLE (hDU i)).op (b i)) from
          (hres _).symm, ← hev i (b i) h2, ← map_mul,
        show sD (X.presheaf.map (homOfLE (hDU i)).op (a i)) = sU (a i) from hres _, ← hev i (a i) h1]
      exact congrArg (ev i) (Subtype.ext (hab i))
    have hgood : RingHom.ker sD ≤
        RingHom.ker sD * RingHom.ker sD ⊔ Ideal.span {σ i - algebraMap k _ (sD (σ i))} := by
      refine (le_sq_sup_of_isLocalizationAway (h := b i) sU sD hres hgood0).trans
        (sup_le_sup_left (Ideal.span_le.2 (Set.singleton_subset_iff.2 ?_)) _)
      refine Ideal.mem_span_singleton'.2 ⟨algebraMap Γ(X, U i) Γ(X, D i) (b i), ?_⟩
      rw [mul_sub, mul_comm _ (σ i),
        show σ i * algebraMap Γ(X, U i) Γ(X, D i) (b i) = algebraMap _ _ (a i) from hσb i, ← hc,
        map_sub, map_mul (algebraMap Γ(X, U i) Γ(X, D i)), ← IsScalarTower.algebraMap_apply]
      ring
    let _ : Algebra k[X] Γ(X, D i) :=
      (Polynomial.aeval (σ i) : k[X] →ₐ[k] Γ(X, D i)).toRingHom.toAlgebra
    have : IsScalarTower k k[X] Γ(X, D i) :=
      IsScalarTower.of_algebraMap_eq fun c => ((Polynomial.aeval (σ i)).commutes c).symm
    obtain ⟨r, hr, hrz⟩ := exists_smul_kaehler_eq_zero sD
      (by rw [show algebraMap k[X] Γ(X, D i) Polynomial.X = σ i from aeval_X _]; exact hgood)
    let D' := X.basicOpen r
    have hD' : D' ≤ D i := X.basicOpen_le r
    have hpD' : ⊤ ≤ p i ⁻¹ᵁ D' := (evalAt_ne_zero_iff _ _ _ _).1 hr
    let _ : Algebra Γ(X, D i) Γ(X, D') := (X.presheaf.map (homOfLE hD').op).hom.toAlgebra
    have : IsLocalization.Away r Γ(X, D') :=
      hDa.isLocalization_of_eq_basicOpen r (homOfLE hD') rfl
    let ψ : k[X] →+* Γ(X, D') := (algebraMap Γ(X, D i) Γ(X, D')).comp (algebraMap k[X] Γ(X, D i))
    let _ : Algebra k[X] Γ(X, D') := ψ.toAlgebra
    have : IsScalarTower k[X] Γ(X, D i) Γ(X, D') := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have := formallyUnramified_of_smul_kaehler_eq_zero hrz Γ(X, D')
    have : Algebra.FiniteType k[X] Γ(X, D i) := .of_restrictScalars_finiteType k k[X] _
    have : Algebra.FiniteType k[X] Γ(X, D') :=
      .trans ‹_› (IsLocalization.finiteType_of_monoid_fg (.powers r) _)
    have hle : D' ≤ V := hD'.trans (hDV i)
    have heq : X.homOfLE hle ≫ v = D'.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ) := by
      rw [← Category.assoc, ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map _ _ hle, Category.assoc,
        ← Spec.map_comp]
      congr 2
      refine CommRingCat.hom_ext (Polynomial.ringHom_ext (fun c => ?_) ?_)
      · change X.presheaf.map (homOfLE hle).op (eval₂ (sectionsHom V) s (C c)) =
          X.presheaf.map (homOfLE hD').op (aeval (σ i) (C c))
        erw [eval₂_C, aeval_C]
        exact (map_sectionsHom hle c).trans (map_sectionsHom hD' c).symm
      · change X.presheaf.map (homOfLE hle).op (eval₂ (sectionsHom V) s Polynomial.X) =
          X.presheaf.map (homOfLE hD').op (aeval (σ i) (Polynomial.X : k[X]))
        erw [eval₂_X, aeval_X]
        rw [← hs i]
        exact ((ConcreteCategory.congr_hom (X.presheaf.map_comp
          (homOfLE (hDV i)).op (homOfLE hD').op) s).symm.trans rfl).symm
    have : LocallyQuasiFinite (Spec.map (CommRingCat.ofHom ψ)) := by
      rw [HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)]
      exact RingHom.quasiFinite_algebraMap.2 inferInstance
    have : IsAffine D'.toScheme := hDa.basicOpen r
    have : IsIso D'.toSpecΓ := by
      rw [show D'.toSpecΓ = D'.toScheme.toSpecΓ ≫ Spec.map D'.topIso.inv from rfl]
      infer_instance
    have h := (D'.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ)).quasiFiniteAt
      ⟨p i default, hpD' trivial⟩
    rw [← heq] at h
    have h' := Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion.1 h
    show v.QuasiFiniteAt _
    convert h' using 1
    exact Subtype.ext (Scheme.homOfLE_apply hle ⟨p i default, hpD' trivial⟩).symm
  let j := v.quasiFiniteLocus.ι ≫ v.toNormalization
  have : IsAffine v.normalization := isAffine_of_isAffineHom v.fromNormalization
  obtain ⟨g, hgle, hgx⟩ := exists_basicOpen_le_of_finite j.opensRange
    (fun i => j ⟨x i, hqf i⟩) fun i => ⟨_, rfl⟩
  refine ⟨(v.quasiFiniteLocus.ι ≫ V.ι) ''ᵁ (j ⁻¹ᵁ v.normalization.basicOpen g),
    (((isAffineOpen_top _).basicOpen g).preimage_of_isOpenImmersion j hgle).image_of_isOpenImmersion
      _, fun i z _ => ?_⟩
  rw [Subsingleton.elim z default]
  exact ⟨⟨x i, hqf i⟩, hgx i, rfl⟩

omit [IsAlgClosed k] [IsSeparated (toBase k X)] in
/-- The ideal of a rational point in the functions on an affine neighbourhood in a curve is
non-zero and principal modulo its square. -/
theorem ker_evalAt_ne_bot_and_principal (p : Spec (CommRingCat.of k) ⟶ X)
    (hp : p ≫ (toBase k X) = 𝟙 _) {W : X.Opens} (hW : IsAffineOpen W) (hpW : ⊤ ≤ p ⁻¹ᵁ W) :
    RingHom.ker (evalAt p hp W hpW) ≠ ⊥ ∧ ∃ t ∈ RingHom.ker (evalAt p hp W hpW),
      RingHom.ker (evalAt p hp W hpW) ≤
        RingHom.ker (evalAt p hp W hpW) * RingHom.ker (evalAt p hp W hpW) ⊔ Ideal.span {t} := by
  have hWne : Nonempty W := ⟨⟨p default, hpW trivial⟩⟩
  obtain ⟨U, hU, hpU, hne, t, ht, hle⟩ := exists_principal_chart p hp
  have hUne : Nonempty U := ⟨⟨p default, hpU trivial⟩⟩
  obtain ⟨h, h', heq, hmem⟩ := exists_basicOpen_le_affine_inter hW hU (p default)
    ⟨hpW trivial, hpU trivial⟩
  set B := X.basicOpen h
  have hBW : B ≤ W := X.basicOpen_le h
  have hBU : B ≤ U := heq ▸ X.basicOpen_le h'
  have hpB : ⊤ ≤ p ⁻¹ᵁ B := fun z _ => by rw [Subsingleton.elim z default]; exact hmem
  have hBne : Nonempty B := ⟨⟨p default, hpB trivial⟩⟩
  let _ : Algebra Γ(X, W) Γ(X, B) := (X.presheaf.map (homOfLE hBW).op).hom.toAlgebra
  let _ : Algebra Γ(X, U) Γ(X, B) := (X.presheaf.map (homOfLE hBU).op).hom.toAlgebra
  have : IsLocalization.Away h Γ(X, B) :=
    hW.isLocalization_of_eq_basicOpen h (homOfLE hBW) rfl
  have : IsLocalization.Away h' Γ(X, B) :=
    hU.isLocalization_of_eq_basicOpen h' (homOfLE hBU) heq
  set sB := evalAt p hp B hpB
  have hsW : ∀ c, sB (algebraMap Γ(X, W) Γ(X, B) c) = evalAt p hp W hpW c :=
    fun c => evalAt_map _ _ hBW _ _ c
  have hsU : ∀ c, sB (algebraMap Γ(X, U) Γ(X, B) c) = evalAt p hp U hpU c :=
    fun c => evalAt_map _ _ hBU _ _ c
  have hleB := le_sq_sup_of_isLocalizationAway (h := h') _ sB hsU hle
  refine ⟨?_, exists_le_sq_sup_of_isLocalizationAway (h := h) _ sB hsW
    ⟨_, (RingHom.mem_ker.2 ((hsU t).trans (RingHom.mem_ker.1 ht))), hleB⟩⟩
  obtain ⟨j, hj, hj0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hjB : algebraMap Γ(X, U) Γ(X, B) j ≠ 0 := fun h0 => hj0 <| by
    apply X.germToFunctionField_injective U
    rw [← germToFunctionField_map hBU j, map_zero]
    exact (congrArg _ h0).trans (map_zero _)
  obtain ⟨⟨c, r⟩, hc⟩ := IsLocalization.surj (Submonoid.powers h) (algebraMap Γ(X, U) Γ(X, B) j)
  refine (Submodule.ne_bot_iff _).2 ⟨c, ?_, fun h0 => ?_⟩
  · rw [RingHom.mem_ker, ← hsW, ← hc, map_mul, hsU, RingHom.mem_ker.1 hj, zero_mul]
  · rw [h0, map_zero, (IsLocalization.map_units Γ(X, B) r).mul_left_eq_zero] at hc
    exact hjB hc

end Integral

end BeilinsonDrinfeldGrassmannian
