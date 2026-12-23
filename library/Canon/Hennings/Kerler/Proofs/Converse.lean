/-
A factorizable ribbon Hopf algebra whose Hennings invariant is a Reshetikhin–Turaev invariant is
semisimple.
-/
import Canon.AlgebraicTopology.BettiNumber
import Canon.Bridge.Proofs.Export.Invariant.RTValueFunction
import Canon.Lemmas.FrobeniusSchur.Bantay
import Canon.Lemmas.Hennings.RoundCircle
import Canon.Lemmas.Hopf.DrinfeldMapTrace
import Canon.Lemmas.Hopf.Maschke
import Canon.Lemmas.Disproofs.LogarithmicGrowth.Surgery
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.HenningsValue
import Canon.Lemmas.ReshetikhinTuraev.Diffeomorphic
import Canon.Lemmas.ReshetikhinTuraev.SphereValue
import Canon.Lemmas.ReshetikhinTuraev.UnknotValue

/-!
# Hennings invariants that are Reshetikhin–Turaev invariants

Let `H` be a factorizable ribbon Hopf algebra with integral `λ`. On the product of the circle and
the 2-sphere the Hennings invariant is `λ(1)` and every Reshetikhin–Turaev invariant is `1`. So if
the two invariants agree up to non-zero factors, then `λ(1)` is not zero. The Drinfeld map takes `λ`
to an integral of the algebra with counit `λ(1)`, and then `H` is semisimple.

## Main results

* `Hennings.apply_one_ne_zero_of_forall_isValue`: the agreement of the invariants gives `λ(1) ≠ 0`.
* `Hennings.isSemisimpleRing_of_apply_one_ne_zero`: if `λ(1) ≠ 0`, then `H` is semisimple.
-/

open CategoryTheory TensorCat
open scoped Manifold ContDiff TensorProduct

universe u v w₁ w₂

namespace Hennings

/-- Surgery on the unknot with framing `0` gives a closed oriented 3-manifold. -/
theorem exists_isSurgery_greatCircle :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (o : Manifold.Orientation (𝓡 3) N), T2Space N ∧
      Kirby.IsSurgery (⟨Knot.SphereTube.greatCircle, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) N o := by
  obtain ⟨N, _, _, _, -, ⟨φ⟩, -⟩ := Disproofs.exists_circle_prod_sphere_isClosureSurgery
  obtain ⟨o, ho, -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph (by simp)
    (Surface.circleOrientation.prod (Manifold.sphereOrientation 2)) φ.symm
  exact ⟨N, _, _, ‹_›, o, φ.toHomeomorph.symm.t2Space,
    (Kirby.isSurgery_greatCircle_zero _).of_diffeomorphic ⟨φ.symm, ho⟩⟩

/-- If the Hennings invariant of every closed connected oriented 3-manifold is its
Reshetikhin–Turaev invariant for a modular category, up to the factors of Kerler's theorem, then
the integral does not vanish at the unit. -/
theorem apply_one_ne_zero_of_forall_isValue {k : Type u} [Field k] [IsAlgClosed k] {H : Type v}
    [Ring H] [HopfAlgebra k H] [Module.Finite k H] {ι : Type*} [Fintype ι] {lam : H →ₗ[k] k}
    {G : Hˣ} {s t : ι → H} {v : H} {C : Type w₁} [Category.{w₂} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
    {D a b : k} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
      [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M),
      ∃ h r : k, IsValue lam G s t v M o h ∧ ReshetikhinTuraev.IsInvariant k θ D M o r ∧
        h = a * b ^ (AlgebraicTopology.bettiNumber 1 M).toNat * r) : lam 1 ≠ 0 := by
  obtain ⟨N, _, _, _, o, _, hN⟩ := exists_isSurgery_greatCircle
  have := hN.compactSpace
  have := hN.connectedSpace
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  let φ := Manifold.OverHalfSpace.diffeomorph 3 N ∞
  have hφ : o.Preserves (Manifold.OverHalfSpace.orientation 3 o) φ :=
    Manifold.ModelChange.preserves_equiv _ _ _
  obtain ⟨x, r, hx, hr, rfl⟩ :=
    h (Manifold.OverHalfSpace 3 N) (Manifold.OverHalfSpace.orientation 3 o)
  obtain ⟨-, -, -, -, hv, hG, -, hlam, hne⟩ := id hx
  rw [← (FurtherProofs.KuperbergHennings.isValue_iff_eq (hN.of_diffeomorphic ⟨φ, hφ⟩)
    (isLinkValue_of_isotopicB_unknot hv hG hlam hne
      (Surgery.Unknot.greatCircle_eq_unknot_toSphere ▸ Knot.Link.IsotopicB.refl _) rfl) _).1 hx]
  refine mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ hb)) ?_
  have hr' := hr.map_diffeomorph φ.symm hφ.diffeomorph_symm finrank_euclideanSpace_fin
  obtain ⟨⟨hmod, hS⟩, hD, -⟩ := id hr'
  obtain ⟨y, hy, -⟩ := Export.exists_forall_isInvariant_iff (o := o) hmod hS hD
  have hF := hmod.1.1
  obtain ⟨hfin, -⟩ := hmod.2
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  have h1 := ReshetikhinTuraev.IsInvariant.of_isSurgeryValue hmod hS hD
    ⟨1, [], ⟨1, _, _, StatementNotions.isFramedClosure_unknot, hN⟩, ‹_›, inferInstance, rfl⟩
  rw [(hy r).1 hr', ← (hy _).1 h1, ReshetikhinTuraev.braidClosureValue_nil_one hmod.1 hD
    fun h0 => hmod.premodularDim_ne_zero k (by rw [← hD, h0, zero_pow two_ne_zero])]
  exact one_ne_zero

/-- A factorizable ribbon Hopf algebra with an integral that does not vanish at the unit is
semisimple: the Drinfeld map takes `χ` to an integral of the algebra with counit `χ(1)`. -/
theorem isSemisimpleRing_of_apply_one_ne_zero {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] {R : H ⊗[k] H} {v : H} (hv : Hopf.IsRibbonElement k R v)
    (hfac : Hopf.IsFactorizable k R) {χ : H →ₗ[k] k}
    (hχ : Canon.IsHenningsIntegral hv.toOther χ) (h1 : χ 1 ≠ 0) : IsSemisimpleRing H := by
  obtain ⟨-, hint, -, hneg⟩ := hχ
  refine Hopf.isSemisimpleRing_of_integral_of_counit_ne_zero (k := k)
    (Λ := Hopf.contractSnd k (TensorProduct.comm k H H R * R) χ) (fun x => ?_)
    ((hfac.counit_contractSnd_monodromy χ).trans_ne h1)
  obtain ⟨f, rfl⟩ := hfac.bijective.2 x
  refine (hv.toOther.rid_lTensor_monodromy_mem_center hint hneg.ne_zero _).symm.trans ?_
  refine (Hopf.contractSnd_tmul_one_mul _ f _).symm.trans ?_
  refine (congrArg (fun Q => Hopf.contractSnd k Q f)
    (hv.toOther.rid_lTensor_monodromy_tmul_one_mul hint hneg.ne_zero)).trans ?_
  exact (Hopf.contractSnd_tmul _ _ f).trans
    (congrArg (· • _) (hfac.counit_contractSnd_monodromy f).symm)

end Hennings
