import Canon.Lemmas.ComplementaryLemmas.Localization.DiffOpQuasicoherent
import Canon.Lemmas.ComplementaryLemmas.Localization.GradedDerivation
import Canon.Lemmas.ComplementaryLemmas.Localization.LieAction
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# Derivations of a graded algebra as differential operators on Proj

Let `𝒜` be a graded algebra over `k`.  A derivation of degree zero acts on the functions on every
open subset of `Proj 𝒜`, point by point on homogeneous fractions.  So if a Lie algebra acts on `𝒜`
by derivations of degree zero, its enveloping algebra maps to the ring of global differential
operators on `Proj 𝒜`.

## Main definitions

* `ComplementaryLemmas.Localization.sectionDerivation`: the action on functions.
* `ComplementaryLemmas.Localization.projHom`: the map from the enveloping algebra.
-/

universe u

noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry HomogeneousLocalization

namespace ComplementaryLemmas.Localization

/-- The map on global functions of a map to the spectrum of a ring. -/
theorem appTop_toSpec {X : Scheme.{u}} {U : X.Opens} (e : U = ⊤) {R : CommRingCat.{u}}
    (g : R ⟶ Γ(X, U)) :
    (Scheme.ΓSpecIso R).inv ≫
        (X.topIso.inv ≫ (X.isoOfEq e).inv ≫ U.toSpecΓ ≫ Spec.map g).appTop =
      g ≫ X.presheaf.map (eqToHom e.symm).op := by
  subst e
  simp only [Scheme.Hom.comp_appTop, Category.assoc]
  rw [← Scheme.ΓSpecIso_inv_naturality_assoc, Scheme.Opens.toSpecΓ_appTop, Category.assoc,
    Iso.inv_hom_id_assoc, Scheme.isoOfEq_rfl, Iso.refl_inv, Scheme.Hom.id_appTop, Category.id_comp]
  have h := congr($(Scheme.toIso_inv_ι X).appTop)
  rw [Scheme.Hom.comp_appTop, Scheme.Opens.ι_appTop] at h
  congr 1
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · simp

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] (𝒜 : ℕ → Submodule k A)
  [GradedAlgebra 𝒜]

/-- The structure map of `Proj`. -/
abbrev projStructureMap : Proj 𝒜 ⟶ Spec (.of k) :=
  Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))

/-- The map on global functions of the structure map of `Proj`. -/
theorem appTop_projStructureMap :
    (Scheme.ΓSpecIso (.of k)).inv ≫ (projStructureMap 𝒜).appTop =
      (CommRingCat.ofHom (algebraMap k (𝒜 0)) ≫
        CommRingCat.ofHom (fromZeroRingHom 𝒜 (Submonoid.powers 1)) ≫ Proj.awayToSection 𝒜 1) ≫
        (Proj 𝒜).presheaf.map (eqToHom (Proj.basicOpen_one 𝒜).symm).op := by
  refine Eq.trans ?_ (appTop_toSpec (Proj.basicOpen_one 𝒜) _)
  congr 2
  simp only [projStructureMap, Proj.toSpecZero, Proj.basicOpenToSpec, Category.assoc, Spec.map_comp]


set_option backward.isDefEq.respectTransparency.types false in
variable {𝒜} in
/-- The value at a point of a function on an open subset of `Proj`. -/
def evalAt {U : (Proj 𝒜).Opens} (x : U) :
    Γ(Proj 𝒜, U) →+* HomogeneousLocalization.AtPrime 𝒜 x.1.asHomogeneousIdeal.toIdeal :=
  (openToLocalization 𝒜 U x.1 x.2).hom

set_option backward.isDefEq.respectTransparency.types false in
variable {𝒜} in
/-- Functions on an open subset of `Proj` are determined by their values. -/
theorem section_ext {U : (Proj 𝒜).Opens} {s t : Γ(Proj 𝒜, U)}
    (h : ∀ x : U, evalAt x s = evalAt x t) : s = t :=
  Proj.ext _ _ _ (funext h)

set_option backward.isDefEq.respectTransparency.types false in
variable {𝒜} in
/-- Restriction does not change the values of a function. -/
theorem evalAt_restrict {U V : (Proj 𝒜).Opens} (h : V ≤ U) (s : Γ(Proj 𝒜, U)) (x : V) :
    evalAt x (restrict h s) = evalAt ⟨x.1, h x.2⟩ s := rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- The value of a constant function. -/
theorem val_evalAt_functionsOver (c : k) (x : (⊤ : (Proj 𝒜).Opens)) :
    (evalAt x (functionsOver (projStructureMap 𝒜) c)).val =
      algebraMap A (Localization _) (algebraMap k A c) := by
  rw [functionsOver, appTop_projStructureMap]
  refine (ProjectiveSpectrum.Proj.awayToSection_apply 𝒜 1
    (fromZeroRingHom 𝒜 (Submonoid.powers 1) (algebraMap k (𝒜 0) c))
    ⟨x.1, (Proj.basicOpen_one 𝒜).symm.le trivial⟩).trans ?_
  change IsLocalization.map _ _ _ (Localization.mk (algebraMap k A c) 1) = _
  rw [Localization.mk_one_eq_algebraMap, IsLocalization.map_eq]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
variable {𝒜} in
/-- A derivation of degree zero takes functions on an open subset of `Proj` to functions. -/
theorem exists_sectionDerivation (D : degreeZero 𝒜) {U : (Proj 𝒜).Opens} (s : Γ(Proj 𝒜, U)) :
    ∃ t : Γ(Proj 𝒜, U), ∀ x, evalAt x t = fractionDerivation D (evalAt x s) := by
  refine ⟨(⟨fun x ↦ fractionDerivation D (evalAt x s), fun x ↦ ?_⟩ :
    (ProjectiveSpectrum.Proj.structureSheaf 𝒜).1.obj (op U)), fun _ ↦ rfl⟩
  obtain ⟨V, hx, i, n, a, b, hb, hab⟩ :=
    (show (ProjectiveSpectrum.Proj.structureSheaf 𝒜).1.obj (op U) from s).2 x
  let c (y : V) : NumDenSameDeg 𝒜 y.1.asHomogeneousIdeal.toIdeal.primeCompl := ⟨n, a, b, hb y⟩
  refine ⟨V, hx, i, n + n, (quotientRule D (c ⟨x, hx⟩)).num, (quotientRule D (c ⟨x, hx⟩)).den,
    fun y ↦ (quotientRule D (c y)).den_mem, fun y ↦ ?_⟩
  exact (congrArg (fractionDerivation D) (hab y)).trans (fractionDerivation_mk D _)

set_option backward.isDefEq.respectTransparency.types false in
variable {𝒜} in
/-- The action of a derivation of degree zero on the functions on an open subset of `Proj`. -/
def sectionDerivation (D : degreeZero 𝒜) (U : (Proj 𝒜).Opens) : AddMonoid.End Γ(Proj 𝒜, U) where
  toFun s := (exists_sectionDerivation D s).choose
  map_zero' := section_ext fun x ↦ by
    rw [(exists_sectionDerivation D _).choose_spec, map_zero, fractionDerivation_zero]
  map_add' s t := section_ext fun x ↦ by
    rw [map_add, (exists_sectionDerivation D _).choose_spec,
      (exists_sectionDerivation D _).choose_spec, (exists_sectionDerivation D _).choose_spec,
      map_add, fractionDerivation_add]

set_option backward.isDefEq.respectTransparency.types false in
variable {𝒜} in
/-- The values of the derivative of a function. -/
theorem evalAt_sectionDerivation (D : degreeZero 𝒜) {U : (Proj 𝒜).Opens} (s : Γ(Proj 𝒜, U))
    (x : U) : evalAt x (sectionDerivation D U s) = fractionDerivation D (evalAt x s) :=
  (exists_sectionDerivation D s).choose_spec x

set_option backward.isDefEq.respectTransparency.types false

/-- The product rule for functions on an open subset of `Proj`. -/
theorem sectionDerivation_mul (D : degreeZero 𝒜) (U : (Proj 𝒜).Opens) (s t : Γ(Proj 𝒜, U)) :
    sectionDerivation D U (s * t) = s * sectionDerivation D U t + t * sectionDerivation D U s :=
  section_ext fun x ↦ by
    rw [evalAt_sectionDerivation, map_mul, fractionDerivation_mul, map_add, map_mul, map_mul,
      evalAt_sectionDerivation, evalAt_sectionDerivation]

/-- The derivative of a constant function is zero. -/
theorem sectionDerivation_scalar (D : degreeZero 𝒜) (U : (Proj 𝒜).Opens) (c : k) :
    sectionDerivation D U (restrict le_top (functionsOver (projStructureMap 𝒜) c)) = 0 :=
  section_ext fun x ↦ by
    rw [evalAt_sectionDerivation, evalAt_restrict, map_zero]
    exact fractionDerivation_scalar c D _ (val_evalAt_functionsOver 𝒜 c _)

/-- The derivative commutes with restriction. -/
theorem restrict_sectionDerivation (D : degreeZero 𝒜) {U V : (Proj 𝒜).Opens} (h : V ≤ U)
    (s : Γ(Proj 𝒜, U)) :
    restrict h (sectionDerivation D U s) = sectionDerivation D V (restrict h s) :=
  section_ext fun x ↦ by
    rw [evalAt_restrict, evalAt_sectionDerivation, evalAt_sectionDerivation, evalAt_restrict]

variable {L : Type u} [LieRing L] [LieAlgebra k L] (ρ : L →ₗ⁅k⁆ degreeZero 𝒜)

/-- The map from the enveloping algebra of a Lie algebra that acts on a graded algebra to the ring
of global differential operators on `Proj`. -/
def projHom : UniversalEnvelopingAlgebra k L →+*
    (Scheme.diffOpSheaf (Proj 𝒜) (functionsOver (projStructureMap 𝒜))).obj.obj (op ⊤) :=
  envelopingHom _ (fun a ↦ sectionDerivation (ρ a)) (fun a ↦ sectionDerivation_mul 𝒜 (ρ a))
    (fun a ↦ sectionDerivation_scalar 𝒜 (ρ a))
    (fun a _ _ ↦ restrict_sectionDerivation 𝒜 (ρ a))
    (fun a b U s ↦ section_ext fun x ↦ by
      rw [map_add, map_add, evalAt_sectionDerivation, evalAt_sectionDerivation,
        evalAt_sectionDerivation, fractionDerivation_add_left])
    (fun c a U s ↦ section_ext fun x ↦ by
      rw [map_smul, map_mul, evalAt_sectionDerivation, evalAt_sectionDerivation, evalAt_restrict]
      exact fractionDerivation_smul c _ _ _ (val_evalAt_functionsOver 𝒜 c _))
    (fun a b U s ↦ section_ext fun x ↦ by
      rw [LieHom.map_lie, map_sub, evalAt_sectionDerivation, evalAt_sectionDerivation,
        evalAt_sectionDerivation, evalAt_sectionDerivation, evalAt_sectionDerivation,
        fractionDerivation_lie])

/-- An element of the Lie algebra acts on functions by its derivation. -/
theorem exists_projHom_ι (a : L) : ∃ F, projHom 𝒜 ρ (.ι k a) = familyToSection _ ⊤ F ∧
    ∀ W, F.1 W = sectionDerivation (ρ a) W.1.1 :=
  ⟨_, envelopingHom_ι .., fun _ ↦ rfl⟩

/-- A quadratic element of the enveloping algebra that kills all homogeneous fractions goes to
zero. -/
theorem projHom_quadratic {a b c : L}
    (h : ∀ (S : Submonoid A) (y : HomogeneousLocalization 𝒜 S),
      localDerivation S (ρ c).1 (localDerivation S (ρ c).1 y.val) +
        2 * (localDerivation S (ρ a).1 (localDerivation S (ρ b).1 y.val) +
          localDerivation S (ρ b).1 (localDerivation S (ρ a).1 y.val)) = 0) :
    projHom 𝒜 ρ (.ι k c * .ι k c + 2 • (.ι k a * .ι k b + .ι k b * .ι k a)) = 0 :=
  envelopingHom_quadratic _ _ _ _ _ _ _ _ fun W s ↦ section_ext fun x ↦
    HomogeneousLocalization.val_injective _ <| by
      simp only [two_nsmul, map_add, map_zero, HomogeneousLocalization.val_add,
        HomogeneousLocalization.val_zero, evalAt_sectionDerivation, val_fractionDerivation]
      rw [← two_mul]
      exact h _ _

end ComplementaryLemmas.Localization
