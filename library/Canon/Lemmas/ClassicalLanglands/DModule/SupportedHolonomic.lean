import Canon.Lemmas.ClassicalLanglands.DModule.Inequality
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Morphism
import Canon.Lemmas.ClassicalLanglands.LocalFrame.SupportedConnection

/-!
# D-modules supported on a smooth closed subset with a connection as kernel

On an affine open with coordinates let a quasi-coherent D-module be killed by powers of the
functions of an ideal with smooth quotient, the sections killed by the ideal being finitely
generated over the functions. Each point of the closed subset has a chart on which the module is
holonomic: this is the direct image of a connection along a closed immersion.

## Main results

* `ClassicalLanglands.exists_chart_hasCharDimLE_of_finite_torsion`
* `ClassicalLanglands.hasCharDimLE_dSections_of_subsingleton`: off the support there is nothing.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace Opposite

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M)
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin n))

/-- Sections that vanish are holonomic in every chart. -/
theorem hasCharDimLE_dSections_of_subsingleton [Subsingleton (dSections M U)] :
    (differentialFrameOn X hU c).HasCharDimLE (dSections M U) n := by
  have := smooth_sections (X := X) hU
  refine (topologicalKrullDim_characteristicLocus_le_iff hU c).1 ?_
  rw [characteristicLocus_eq_empty]
  exact topologicalKrullDim_eq_bot_of_isEmpty.le.trans bot_le

variable
  {I : Ideal Γ(X.left, U)} [Algebra.Smooth k (Γ(X.left, U) ⧸ I)]
  (htor : ∀ a ∈ I, ∀ m : dSections M U, ∃ p : ℕ, mulOn X U (a ^ p) • m = 0)
  (T : Finset (dSections M U)) (hT : ∀ t ∈ T, ∀ a ∈ I, mulOn X U a • t = 0)
  (hgen : ∀ m : dSections M U, (∀ a ∈ I, mulOn X U a • m = 0) →
    ∃ f : dSections M U → Γ(X.left, U), m = ∑ t ∈ T, mulOn X U (f t) • t)

include hM htor hT hgen c in
/-- **A chart for the direct image of a connection along a closed immersion.** -/
theorem exists_chart_hasCharDimLE_of_finite_torsion {x : X.left} (hx : x ∈ U)
    (hxI : I ≤ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) :
    ∃ (V : X.left.affineOpens) (d : CoordinateSystem k Γ(X.left, V.1) (Fin n)), x ∈ V.1 ∧
      (differentialFrameOn X V.2 d).HasCharDimLE (dSections M V.1) n := by
  have := smooth_sections (X := X) hU
  let e : differentialOperatorsOn X U ≃+* differentialOperators k Γ(X.left, U) :=
    (AlgEquiv.ofBijective _ (evalOperators_bijective X hU c)).toRingEquiv
  let := Module.compHom (dSections M U) e.symm.toRingHom
  have hcoeff : ∀ (a : Γ(X.left, U)) (m : dSections M U),
      c.differentialFrame.coeff a • m = mulOn X U a • m :=
    fun a m => congrArg (· • m) (coe_differentialFrameOn_coeff X hU c a)
  obtain ⟨g, hg, hchart⟩ := c.exists_forall_hasCharDimLE_of_finite_torsion
    (fun a ha m => (htor a ha m).imp fun p hp => (hcoeff _ m).trans hp) T
    (fun t ht a ha => (hcoeff a t).trans (hT t ht a ha))
    (fun m hm => (hgen m fun a ha => (hcoeff a m).symm.trans (hm a ha)).imp fun f hf =>
      hf.trans (Finset.sum_congr rfl fun t _ => (hcoeff (f t) t).symm))
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal hxI
  have hxg : x ∈ X.left.basicOpen g := by
    have hpre : hU.primeIdealOf ⟨x, hx⟩ ∈ hU.fromSpec ⁻¹ᵁ X.left.basicOpen g := by
      rw [hU.fromSpec_preimage_basicOpen g]
      exact hg
    have hmem : hU.fromSpec (hU.primeIdealOf ⟨x, hx⟩) ∈ X.left.basicOpen g := hpre
    rwa [hU.fromSpec_primeIdealOf] at hmem
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  have := isScalarTower_restriction X (X.left.basicOpen_le g)
  have : IsLocalization.Away g Γ(X.left, X.left.basicOpen g) := hU.isLocalization_basicOpen g
  let d := basicOpenCoordinates X hU g c
  let e' : differentialOperatorsOn X (X.left.basicOpen g) ≃+*
      differentialOperators k Γ(X.left, X.left.basicOpen g) :=
    (AlgEquiv.ofBijective _ (evalOperators_bijective X (hU.basicOpen g) d)).toRingEquiv
  let := Module.compHom (dSections M (X.left.basicOpen g)) e'.symm.toRingHom
  have hloc := isModuleLocalization_restriction X hU c g M hM
  refine ⟨⟨_, hU.basicOpen g⟩, d, hxg, ?_⟩
  refine DifferentialFrame.HasCharDimLE.of_ringEquiv (Φ := differentialFrameOn X (hU.basicOpen g) d)
    (Ψ := d.differentialFrame) (M := dSections M (X.left.basicOpen g)) e'
    (fun f => e'.apply_symm_apply _) (fun i => e'.apply_symm_apply _)
    (fun P m => congrArg (· • m) (e'.symm_apply_apply P)) ?_
  refine hchart Γ(X.left, X.left.basicOpen g)
    ((e'.toRingHom.comp (restrictOperators X (X.left.basicOpen_le g)).toRingHom).comp
      e.symm.toRingHom)
    _ (restrictModule X M (X.left.basicOpen_le g))
    { isLocalization := hU.isLocalization_basicOpen g
      map_coeff := fun a => (congrArg e' (hloc.map_coeff a)).trans (e'.apply_symm_apply _)
      map_op := fun i => (congrArg e' (hloc.map_op i)).trans (e'.apply_symm_apply _)
      map_smul := fun P m => (hloc.map_smul (e.symm P) m).trans
        (congrArg (· • restrictModule X M (X.left.basicOpen_le g) m)
          (e'.symm_apply_apply _).symm)
      surj := hloc.surj
      exists_of_eq_zero := hloc.exists_of_eq_zero }

end ClassicalLanglands
