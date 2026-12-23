/-
The canonical bundle of a curve at the generic point and in its lattices.
-/
import Canon.ClassicalLanglands.Curve.CanonicalBundle
import Canon.Lemmas.ClassicalLanglands.Curve.DifferentialsComparison
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Lattices
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Omega.Presheaf
import Canon.Lemmas.ClassicalLanglands.CurveField.Residue.Place
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# The canonical bundle of a smooth projective curve

Its generic fibre is the module of differentials of the function field, and the lattice at a place
consists of the forms regular there.

## Main definitions

* `CurveBridge.omegaFibre`.

## Main results

* `CurveBridge.omegaFibre_toFibre_canonicalDifferential`,
  `CurveBridge.hasFrames_canonicalBundle`, `CurveBridge.mem_lattice_canonicalBundle_iff`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite AlgebraicSet Module

noncomputable section

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 f]

/-- The canonical bundle as the sheaf associated to the differentials over the constants. -/
def omegaIso : Scheme.Modules.sheafify (differentials f) ≅ Scheme.canonicalBundle f :=
  Scheme.DifferentialsComparison.relativeDifferentialsIso f

/-- A differential on an open, as a section of the canonical bundle. -/
def toOmega {U : X.Opens} (p : (differentials f).obj (op U)) :
    Γ(Scheme.canonicalBundle f, U) :=
  (omegaIso f).hom.app U ((Scheme.Modules.toSheafify (differentials f)).app (op U) p)

/-- The differential of a function in the canonical bundle. -/
theorem canonicalDifferential_eq (U : X.Opens) (a : Γ(X, U)) :
    Scheme.canonicalDifferential f U a = toOmega f (differential f a) :=
  (Scheme.DifferentialsComparison.relativeDifferentialsIso_hom_d f (op U) a).symm

/-- The map to the canonical bundle commutes with restriction. -/
theorem toOmega_map {U V : X.Opens} (h : V ≤ U) (p : (differentials f).obj (op U)) :
    toOmega f ((differentials f).map (homOfLE h).op p) =
      (Scheme.canonicalBundle f).presheaf.map (homOfLE h).op (toOmega f p) :=
  (congrArg ((omegaIso f).hom.app V) (PresheafOfModules.naturality_apply
    (Scheme.Modules.toSheafify (differentials f)) (homOfLE h).op p)).trans
      (ConcreteCategory.congr_hom ((omegaIso f).hom.mapPresheaf.naturality (homOfLE h).op) _)

/-- The canonical isomorphism commutes with frame maps. -/
theorem omegaIso_frameMap {ι : Type*} [Fintype ι] {U V : X.Opens} (h : V ≤ U)
    (e : ι → Γ(Scheme.Modules.sheafify (differentials f), U)) (a : ι → Γ(X, V)) :
    (omegaIso f).hom.app V (frameMap _ e h a) =
      frameMap _ (fun i ↦ (omegaIso f).hom.app U (e i)) h a :=
  (map_sum ((omegaIso f).hom.app V).hom _ _).trans (Finset.sum_congr rfl fun i _ ↦
    ((Scheme.Modules.Hom.app_smul (omegaIso f).hom (a i) _).trans (congrArg (a i • ·)
      (ConcreteCategory.congr_hom ((omegaIso f).hom.mapPresheaf.naturality (homOfLE h).op) _))))

variable [AlgebraicGeometry.IsIntegral X]

omit [AlgebraicGeometry.IsIntegral X] in
/-- Around every point there is an affine open whose differentials have a basis of one element. -/
theorem exists_omegaChart (x : X) : ∃ (U : X.Opens) (_ : x ∈ U), IsAffineOpen U ∧
    letI := (constants f U).toAlgebra
    Nonempty (Basis Unit Γ(X, U) Ω[Γ(X, U)⁄k]) := by
  obtain ⟨U, hU, hx, hsm⟩ := exists_standardSmooth_chart f x
  let _ := (constants f U).toAlgebra
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1 (R := k) (S := Γ(X, U))
  have h := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
    (R := k) (S := Γ(X, U)) 1
  exact ⟨U, hx, hU, ⟨Module.basisUnique Unit (Module.finrank_eq_of_rank_eq (n := 1) h)⟩⟩

omit [AlgebraicGeometry.IsIntegral X] in
/-- A basis of the differentials of an affine open gives a frame of the canonical bundle. -/
theorem isFrame_toOmega {ι : Type} [Fintype ι] {U : X.Opens} (hU : IsAffineOpen U)
    (b : letI := (constants f U).toAlgebra; Basis ι Γ(X, U) Ω[Γ(X, U)⁄k]) :
    IsFrame (Scheme.canonicalBundle f)
      fun i ↦ toOmega f (b i : (differentials f).obj (op U)) :=
  fun V h ↦ by
    have hs := isFrame_toSheafify_of_exists_nhds (P := differentials f)
      (e := fun i ↦ (b i : (differentials f).obj (op U)))
      (fun _ h _ hx ↦ exists_nhds_bijective_combination f hU b h hx) V h
    have he : (frameMap (Scheme.canonicalBundle f)
          (fun i ↦ toOmega f (b i : (differentials f).obj (op U))) h) =
        (omegaIso f).hom.app V ∘ frameMap (Scheme.Modules.sheafify (differentials f))
          (fun i ↦ (Scheme.Modules.toSheafify (differentials f)).app (op U) (b i)) h :=
      funext fun a ↦ (omegaIso_frameMap f h _ a).symm
    rw [he]
    exact (ConcreteCategory.bijective_of_isIso ((omegaIso f).hom.app V)).comp hs

omit [AlgebraicGeometry.IsIntegral X] in
/-- The canonical bundle has frames. -/
theorem hasFrames_canonicalBundle : HasFrames (Scheme.canonicalBundle f) := fun x ↦ by
  obtain ⟨U, hx, hU, ⟨b⟩⟩ := exists_omegaChart f x
  exact ⟨U, hx, 1, _, isFrame_toOmega f hU (b.reindex (Equiv.ofUnique Unit (Fin 1)))⟩

/-- The chart at the generic point. -/
abbrev omegaOpen : X.Opens :=
  (exists_omegaChart f (genericPoint X)).choose

instance nonempty_omegaOpen : Nonempty (omegaOpen f) :=
  ⟨⟨_, (exists_omegaChart f (genericPoint X)).choose_spec.choose⟩⟩

/-- The basis of the differentials of the chart at the generic point. -/
def omegaBasis :
    letI := (constants f (omegaOpen f)).toAlgebra
    Basis Unit Γ(X, omegaOpen f) Ω[Γ(X, omegaOpen f)⁄k] :=
  (exists_omegaChart f (genericPoint X)).choose_spec.choose_spec.2.some

/-- **The generic fibre of the canonical bundle: the differentials of the function field.** -/
def omegaFibre :
    letI := functionFieldAlgebra f
    GenericFibre (Scheme.canonicalBundle f) ≃ₗ[X.functionField] Ω[X.functionField⁄k] :=
  letI := functionFieldAlgebra f
  (isFrame_toOmega f (exists_omegaChart f (genericPoint X)).choose_spec.choose_spec.1
      (omegaBasis f)).fibreBasis.equiv
    (exists_basis_genericDifferential f
      (exists_omegaChart f (genericPoint X)).choose_spec.choose_spec.1 (omegaBasis f)).choose
    (Equiv.refl Unit)

/-- **The identification sends a differential to its value at the generic point.** -/
theorem omegaFibre_toFibre_toOmega (U : X.Opens) [Nonempty U]
    (p : (differentials f).obj (op U)) :
    letI := functionFieldAlgebra f
    omegaFibre f (toFibre (Scheme.canonicalBundle f) U (toOmega f p)) =
      genericDifferential f U p := by
  let _ := functionFieldAlgebra f
  set hV := (exists_omegaChart f (genericPoint X)).choose_spec.choose_spec.1
  set b := omegaBasis f
  set B := exists_basis_genericDifferential f hV b
  obtain ⟨W, hW, hxW, hbij⟩ := exists_nhds_bijective_combination f hV b
    (inf_le_right : U ⊓ omegaOpen f ≤ omegaOpen f)
    (x := genericPoint X) ⟨genericPoint_mem U, genericPoint_mem (omegaOpen f)⟩
  have : Nonempty W := ⟨⟨_, hxW⟩⟩
  obtain ⟨a, ha⟩ := hbij.2 ((differentials f).map (homOfLE (hW.trans inf_le_left)).op p)
  rw [← toFibre_res (hW.trans inf_le_left) (toOmega f p), ← toOmega_map,
    ← genericDifferential_map f (hW.trans inf_le_left) p, ← ha]
  have h1 : toOmega f (combination (differentials f) (fun i ↦ (b i : (differentials f).obj _))
      (hW.trans inf_le_right) a) = frameMap (Scheme.canonicalBundle f)
        (fun i ↦ toOmega f (b i : (differentials f).obj _)) (hW.trans inf_le_right) a :=
    (congrArg ((omegaIso f).hom.app W)
      (toSheafify_combination (differentials f) _ (hW.trans inf_le_right) a)).trans
        (omegaIso_frameMap f _ _ a)
  rw [h1, IsFrame.toFibre_frameMap, map_sum]
  refine Eq.trans ?_ (map_sum (genericDifferential f W) _ _).symm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]
  refine Eq.trans (congrArg _ ?_) (genericDifferential_smul f W _ _).symm
  refine Eq.trans ?_ (genericDifferential_map f _ _).symm
  refine Eq.trans ?_ (B.choose_spec i)
  rw [← (isFrame_toOmega f hV b).fibreBasis_apply i]
  exact Basis.equiv_apply _ _ _ _

/-- **It sends `da` to the differential of `a`.** -/
theorem omegaFibre_toFibre_canonicalDifferential (U : X.Opens) [Nonempty U] (a : Γ(X, U)) :
    letI := functionFieldAlgebra f
    omegaFibre f (toFibre _ U (Scheme.canonicalDifferential f U a)) =
      KaehlerDifferential.D k X.functionField (X.germToFunctionField U a) := by
  rw [canonicalDifferential_eq, omegaFibre_toFibre_toOmega, genericDifferential_differential]

end ClassicalLanglands.CurveBridge

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsSmoothProjectiveCurve f] [AlgebraicGeometry.IsIntegral X]

/-- **The lattice of the canonical bundle at a place: the forms regular there.** -/
theorem mem_lattice_canonicalBundle_iff
    (P : letI := functionFieldAlgebra f; Place k X.functionField)
    (v : GenericFibre (Scheme.canonicalBundle f)) :
    letI := functionFieldAlgebra f
    letI := fibreModule f (Scheme.canonicalBundle f)
    haveI := isCurveField f
    v ∈ lattice f (Scheme.canonicalBundle f) P ↔ omegaFibre f v ∈ CurveField.regularForms P := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f (Scheme.canonicalBundle f)
  have := isCurveField f
  have := fibreModule_isScalarTower f (Scheme.canonicalBundle f)
  obtain ⟨x, rfl⟩ := (placeEquiv f).surjective P
  change v ∈ lattice f _ (toPlace f x) ↔ omegaFibre f v ∈ CurveField.regularForms (toPlace f x)
  obtain ⟨U, hx, hU, ⟨b⟩⟩ := exists_omegaChart f x.1
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  have he := isFrame_toOmega f hU b
  let η := genericDifferential f U (b () : (differentials f).obj (op U))
  have hgerm : ∀ (V : X.Opens) [Nonempty V], x.1 ∈ V → ∀ a : Γ(X, V),
      X.germToFunctionField V a ∈ (toPlace f x).ring := fun V _ hxV a ↦
    (mem_toPlace_ring_iff f x _).2
      ⟨X.presheaf.germ V x.1 hxV a, Scheme.algebraMap_germ_eq_germToFunctionField X hxV a⟩
  have hfib : ∀ c : X.functionField,
      omegaFibre f (c • he.fibreBasis ()) = c • η := fun c ↦ by
    rw [map_smul, he.fibreBasis_apply]
    exact congrArg (c • ·) (omegaFibre_toFibre_toOmega f U _)
  have hreg : η ∈ CurveField.regularForms (toPlace f x) := by
    suffices h : ∀ p : (differentials f).obj (op U),
        genericDifferential f U p ∈ CurveField.regularForms (toPlace f x) from h _
    intro p
    induction p using differentials_induction with
    | hd a =>
      rw [genericDifferential_differential]
      exact CurveField.D_mem_regularForms (hgerm U hx a)
    | h0 => exact (map_zero (genericDifferential f U)).symm ▸ zero_mem _
    | hadd p q hp hq => exact (map_add (genericDifferential f U) p q).symm ▸ add_mem hp hq
    | hsmul a p hp =>
      rw [genericDifferential_smul]
      exact CurveField.smul_mem_regularForms (hgerm U hx a) hp
  obtain ⟨π, hπ0, hπ⟩ := CurveField.exists_ord_eq_one (toPlace f x)
  obtain ⟨t, ht⟩ := (mem_toPlace_ring_iff f x π).1
    (CurveField.mem_ring_of_ord_nonneg _ (by omega))
  obtain ⟨W, hxW, a, rfl⟩ := X.presheaf.exists_germ_eq t
  have : Nonempty W := ⟨⟨_, hxW⟩⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField X hxW a] at ht
  obtain ⟨w, hw, hwη⟩ : ∃ w ∈ (toPlace f x).ring,
      KaehlerDifferential.D k X.functionField π = w • η := by
    obtain ⟨W', hW', hxW', hbij⟩ := exists_nhds_bijective_combination f hU b
      (inf_le_right : W ⊓ U ≤ U) (x := x.1) ⟨hxW, hx⟩
    have : Nonempty W' := ⟨⟨_, hxW'⟩⟩
    obtain ⟨c, hc⟩ := hbij.2
      ((differentials f).map (homOfLE (hW'.trans inf_le_left)).op (differential f a))
    refine ⟨X.germToFunctionField W' (c ()), hgerm W' hxW' _, ?_⟩
    rw [← ht, ← genericDifferential_differential f W a,
      ← genericDifferential_map f (hW'.trans inf_le_left), ← hc]
    refine (map_sum (genericDifferential f W') _ _).trans ?_
    rw [Fintype.sum_unique]
    exact (genericDifferential_smul f W' _ _).trans (congrArg _ (genericDifferential_map f _ _))
  have hπne := CurveField.D_ne_zero_of_ord_eq_one (toPlace f x) hπ
  have hw0 : w ≠ 0 := fun h ↦ hπne (by rw [hwη, h, zero_smul])
  have hwi : w⁻¹ ∈ (toPlace f x).ring := by
    rw [← CurveField.smul_D_mem_regularForms_iff (toPlace f x) hπ, hwη, smul_smul,
      inv_mul_cancel₀ hw0, one_smul]
    exact hreg
  rw [lattice_eq_basisLattice f he x hx, CurveField.mem_basisLattice]
  conv_rhs => rw [← he.fibreBasis.sum_repr v, Fintype.sum_unique, hfib]
  set c := he.fibreBasis.repr v default
  constructor
  · intro h
    exact CurveField.smul_mem_regularForms (h ()) hreg
  · intro h i
    have h' := CurveField.smul_mem_regularForms hw h
    rw [smul_smul, mul_comm, ← smul_smul, ← hwη,
      CurveField.smul_D_mem_regularForms_iff (toPlace f x) hπ] at h'
    exact h'

end ClassicalLanglands.CurveBridge
