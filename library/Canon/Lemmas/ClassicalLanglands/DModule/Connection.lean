import Canon.ClassicalLanglands.DModule.Holonomic
import Canon.ClassicalLanglands.DModule.IntegrableConnection
import Canon.Lemmas.ClassicalLanglands.DModule.Serre
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleProjective
import Canon.Lemmas.ClassicalLanglands.LocalFrame.LocallyDomain
import Canon.Lemmas.SatakeCategory.DifferentiallySimple
import Canon.Lemmas.SatakeCategory.SmoothDifferentiallySimple

/-!
# D-modules coherent over the functions

On a smooth scheme in characteristic zero a quasi-coherent `D_X`-module whose sections on affine
opens are finite over the functions is an integrable connection: there the sections are projective,
the ideal of functions that act through a free module being stable under all derivations. So
quasi-coherent submodules and quotients of integrable connections are integrable connections.

## Main results

* `ClassicalLanglands.isIntegrableConnection_iff`.
* `ClassicalLanglands.IsIntegrableConnection.of_mono`,
  `ClassicalLanglands.IsIntegrableConnection.of_epi`.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace Opposite

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}

omit [Smooth X.hom] in
/-- The derivations of the frame of coordinates are the coordinate derivations. -/
theorem differentialFrameOn_der_apply {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (i : Fin n) (a : Γ(X.left, U)) :
    (differentialFrameOn X hU c).der i a = c.deriv i a :=
  rfl

/-- The operators of a frame satisfy the Leibniz rule on a module. -/
theorem op_smul_coeff_smul {R D : Type*} [CommRing R] [Ring D] {n : ℕ}
    (Φ : DifferentialFrame R D n) {E : Type*} [AddCommGroup E] [Module D E] (i : Fin n) (f : R)
    {b b' : D} (hb : Φ.coeff f = b) (hb' : Φ.coeff (Φ.der i f) = b') (e : E) :
    Φ.op i • b • e = b' • e + b • Φ.op i • e := by
  subst hb hb'
  rw [← mul_smul, Φ.op_coeff, add_smul, mul_smul, add_comm]

omit [Smooth X.hom] in
/-- The operators of a frame satisfy the Leibniz rule on the sections. -/
theorem op_smul_smul {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (i : Fin n) (a : Γ(X.left, U))
    (m : dSections M U) :
    (differentialFrameOn X hU c).op i • mulOn X U a • m =
      mulOn X U (c.deriv i a) • m + mulOn X U a • (differentialFrameOn X hU c).op i • m :=
  op_smul_coeff_smul (differentialFrameOn X hU c) i a (coe_differentialFrameOn_coeff X hU c a)
    ((coe_differentialFrameOn_coeff X hU c _).trans
      (congrArg _ (differentialFrameOn_der_apply hU c i a))) m

/-- On an affine open with coordinates and integral functions the sections of a D-module that are
finite over the functions are projective. -/
theorem projective_sections_of_finite {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) [IsDomain Γ(X.left, U)]
    [Module.Finite Γ(X.left, U) Γ((forgetAction X).obj M, U)] :
    Module.Projective Γ(X.left, U) Γ((forgetAction X).obj M, U) := by
  have : IsNoetherianRing Γ(X.left, U) := isNoetherianRing_sections hU
  have : Algebra.Smooth k Γ(X.left, U) := smooth_sections (k := k) hU
  refine SatakeCategory.projective_of_connection (k := k) (d := c.deriv)
    (conn := fun i => DistribSMul.toAddMonoidHom (dSections M U)
      ((differentialFrameOn X hU c).op i)) (fun I hI hst => ?_) fun i a m =>
    op_smul_smul hU c i a m
  refine SatakeCategory.eq_top_of_derivation_mem (k := k) I hI fun D a ha => ?_
  rw [c.derivation_eq_sum D]
  change Derivation.coeFnAddMonoidHom (∑ i, D (c.coord i) • c.deriv i) a ∈ I
  rw [map_sum, Finset.sum_apply]
  exact sum_mem fun i _ => I.mul_mem_left _ (hst i a ha)

/-- A quasi-coherent D-module on a smooth scheme whose sections on affine opens with coordinates
are finite over the functions is an integrable connection. -/
theorem isIntegrableConnection_of_finite_charts (hM : isQuasicoherentDModule X M)
    (h : ∀ U : X.left.Opens, IsAffineOpen U → ∀ n, CoordinateSystem k Γ(X.left, U) (Fin n) →
      Module.Finite Γ(X.left, U) Γ((forgetAction X).obj M, U)) : IsIntegrableConnection M := by
  have : ((forgetAction X).obj M).IsQuasicoherent := hM
  refine Scheme.Modules.isVectorBundle_of_projective fun x => ?_
  obtain ⟨W, hxW, hW, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem X x
  have : Algebra.Smooth k Γ(X.left, W) := smooth_sections (k := k) hW
  have : IsNoetherianRing Γ(X.left, W) := isNoetherianRing_sections hW
  let p := (hW.primeIdealOf ⟨x, hxW⟩).asIdeal
  have : IsRegularRing Γ(X.left, W) := (Algebra.smooth_iff_isRegularRing k _).1 inferInstance
  have : IsDomain (Localization.AtPrime p) := IsRegularLocalRing.isDomain _
  obtain ⟨g, hg, hdom⟩ := exists_away_isDomain p
  let V := X.left.basicOpen g
  have hxV : x ∈ V := by
    have hpre : hW.primeIdealOf ⟨x, hxW⟩ ∈ hW.fromSpec ⁻¹ᵁ V := by
      rw [hW.fromSpec_preimage_basicOpen g]
      exact hg
    have hmem : hW.fromSpec (hW.primeIdealOf ⟨x, hxW⟩) ∈ V := hpre
    rwa [hW.fromSpec_primeIdealOf] at hmem
  have : IsLocalization.Away g Γ(X.left, V) := hW.isLocalization_basicOpen g
  have := hdom Γ(X.left, V)
  have := h V (hW.basicOpen g) n (basicOpenCoordinates X hW g c)
  exact ⟨V, hxV, hW.basicOpen g, ‹_›,
    projective_sections_of_finite (hW.basicOpen g) (basicOpenCoordinates X hW g c)⟩

/-- A quasi-coherent D-module on a smooth scheme whose sections on affine opens are finite over
the functions is an integrable connection. -/
theorem isIntegrableConnection_of_finite (hM : isQuasicoherentDModule X M)
    (h : ∀ U : X.left.Opens, IsAffineOpen U →
      Module.Finite Γ(X.left, U) Γ((forgetAction X).obj M, U)) : IsIntegrableConnection M :=
  isIntegrableConnection_of_finite_charts hM fun U hU _ _ => h U hU

omit [CharZero k] [Smooth X.hom] in
/-- An integrable connection is quasi-coherent. -/
theorem IsIntegrableConnection.isQuasicoherentDModule (hM : IsIntegrableConnection M) :
    DerivedGeometry.isQuasicoherentDModule X M :=
  Scheme.Modules.IsVectorBundle.isQuasicoherent hM

/-- An integrable connection is the same as a quasi-coherent D-module whose sections on affine
opens are finite over the functions. -/
theorem isIntegrableConnection_iff : IsIntegrableConnection M ↔
    isQuasicoherentDModule X M ∧ ∀ U : X.left.Opens, IsAffineOpen U →
      Module.Finite Γ(X.left, U) Γ((forgetAction X).obj M, U) :=
  ⟨fun hM => ⟨hM.isQuasicoherentDModule, fun _ hU =>
    Scheme.Modules.IsVectorBundle.moduleFinite hM hU⟩,
    fun ⟨hM, h⟩ => isIntegrableConnection_of_finite hM h⟩

/-- A quasi-coherent submodule of an integrable connection is an integrable connection. -/
theorem IsIntegrableConnection.of_mono (hM : IsIntegrableConnection M) (f : N ⟶ M) [Mono f]
    (hN : DerivedGeometry.isQuasicoherentDModule X N) : IsIntegrableConnection N :=
  isIntegrableConnection_of_finite hN fun U hU => by
    have : IsNoetherianRing Γ(X.left, U) := isNoetherianRing_sections hU
    have : Module.Finite Γ(X.left, U) Γ((forgetAction X).obj M, U) :=
      Scheme.Modules.IsVectorBundle.moduleFinite hM hU
    let l : Γ((forgetAction X).obj N, U) →ₗ[Γ(X.left, U)] Γ((forgetAction X).obj M, U) :=
      (((forgetAction X).map f).val.app (op U)).hom
    exact Module.Finite.of_injective l (app_injective_of_mono f U)

/-- A quasi-coherent quotient of an integrable connection is an integrable connection. -/
theorem IsIntegrableConnection.of_epi (hM : IsIntegrableConnection M) (f : M ⟶ N) [Epi f]
    (hN : DerivedGeometry.isQuasicoherentDModule X N) : IsIntegrableConnection N :=
  isIntegrableConnection_of_finite hN fun U hU => by
    have : Module.Finite Γ(X.left, U) Γ((forgetAction X).obj M, U) :=
      Scheme.Modules.IsVectorBundle.moduleFinite hM hU
    let l : Γ((forgetAction X).obj M, U) →ₗ[Γ(X.left, U)] Γ((forgetAction X).obj N, U) :=
      (((forgetAction X).map f).val.app (op U)).hom
    exact Module.Finite.of_surjective l
      (app_surjective_of_epi hU f hM.isQuasicoherentDModule hN)

end ClassicalLanglands
