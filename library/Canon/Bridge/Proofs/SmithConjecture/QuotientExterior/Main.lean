/-
The periodic exterior of a periodic map of the 3-sphere with a knotted fixed circle.
-/
import Canon.Bridge.Proofs.Knot.ExteriorAtlas
import Canon.Bridge.Proofs.Knot.ExteriorInjective
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Bridge.Proofs.SmithConjecture.QuotientExterior.Action
import Canon.Bridge.Proofs.SmithConjecture.QuotientExterior.Boundary
import Canon.Bridge.Proofs.SmithConjecture.QuotientExterior.Group
import Canon.Bridge.Proofs.SmithConjecture.QuotientExterior.Meridian
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.PeriodicQuotient
import Canon.Lemmas.Manifold3.EquivariantSphere.Descent
import Canon.Lemmas.Manifold3.Pi1InjectiveDescent

/-!
# The quotient exterior of a periodic map with a knotted fixed circle

Let `g` be an orientation-preserving map of prime period `p` of the 3-sphere whose fixed set is a
non-trivial knot and which is a rotation in a tube `T` of it.  The orbit space `M` of the exterior
of `T` is a compact, connected, orientable, irreducible smooth 3-manifold bounded by one π₁-injective
torus, the loop `m` of the torus covered `p` times by the meridian has character `1` for a
homomorphism `π₁ M → ℤ/p` whose kernel is the normal closure of `mᵖ`.

## Main results

* `Knot.Tube.exists_quotientExterior`
-/

open Metric Set Function Topology
open scoped Manifold ContDiff

noncomputable section

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace Knot.Tube

variable {K : Link (𝓡 3) S3 1} {g : S3 → S3} {p : ℕ} {ζ : ℂ}

/-- The orbit space of the exterior of an invariant tube of a knotted fixed circle is a periodic
exterior.  The projection is a local diffeomorphism for an atlas of the exterior with smooth
inclusion. -/
theorem exists_quotientExterior (T : Tube K) (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g)
    (hor : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hp : p.Prime) (hper : g^[p] = id) (hfix : fixedPoints g = K.carrier)
    (hζ : IsPrimitiveRoot ζ p) (hrot : ∀ t w, g (T 0 (t, w)) = T 0 (t, ζ * w))
    (hK : ¬ Canon.IsUnknotInSphere K.carrier) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : CompactSpace M) (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M) (π : C(↥T.exterior, M))
      (Φ : Circle × Circle ≃ₜ ↥(TopManifold.boundary 3 M)) (D : C(Circle, M))
      (φ : FundamentalGroup M (D 1) →* Multiplicative (ZMod p)),
      IsCoveringMap π ∧ Surjective π ∧ (∀ a b, π a = π b ↔ ∃ i, g^[i] (a : S3) = b) ∧
      Manifold.IsOrientableB (𝓡∂ 3) M ∧ Manifold3.IsIrreducible M ∧
      Manifold3.IsPi1Injective (TopManifold.boundary 3 M) ∧
      (∀ z w, (Φ (z, w ^ p) : M) = π (T.boundaryTorusHomeomorph (z, w))) ∧
      (∀ w, D w = Φ (1, w)) ∧ φ (Canon.curveClass D) = Multiplicative.ofAdd 1 ∧
      φ.ker = Subgroup.normalClosure {Canon.curveClass D ^ p} ∧
      ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) ↥T.exterior)
        (_ : IsManifold (𝓡∂ 3) ∞ ↥T.exterior),
        ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : ↥T.exterior → S3) ∧
        (∀ x, Bijective (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : ↥T.exterior → S3) x)) ∧
        IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ π := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  -- pass to the power turning the discs by `exp (2πi/p)`
  obtain ⟨j, hjper, hjfix, hjrot, hjorb⟩ := T.exists_iterate_rotation hp hper hζ hrot
  have hjor : ∀ i, (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g^[i] :=
    fun i => by
    induction i with
    | zero => exact Manifold.Orientation.Preserves.id _
    | succ i ih =>
      rw [iterate_succ]
      exact ih.comp hor ((hg.iterate i).mdifferentiable (by simp))
        (hg.mdifferentiable (by simp))
  obtain ⟨cs, hMX, o, f, hf, hof, hfg, hfper, hffree, hvs, hvb⟩ := T.exists_smooth_restriction (hg.iterate j)
    (hjor j) hp hjper (hjfix.trans hfix)
    ((Complex.isPrimitiveRoot_exp p hp.ne_zero).norm'_eq_one hp.ne_zero) hjrot
  have hcX : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  have : ConnectedSpace ↥T.exterior := T.connectedSpace_exterior_link
  obtain ⟨M, tM, csM, hM, act, q, hT2, hq, hqd, hact⟩ :=
    Manifold.exists_periodicQuotient p hf hfper hffree
  have hval : ∀ i x, (f^[i] x : S3) = (g^[j])^[i] x := fun i => by
    induction i with
    | zero => exact fun x => rfl
    | succ i ih =>
      intro x
      rw [iterate_succ_apply, iterate_succ_apply, ih, hfg]
  let π : C(↥T.exterior, M) := ⟨q, hq.continuous⟩
  have hfib : ∀ a b, π a = π b ↔ ∃ i, (g^[j])^[i] (a : S3) = b := fun a b => by
    refine eq_comm.trans (hq.apply_eq_iff_mem_orbit.trans ⟨?_, ?_⟩)
    · rintro ⟨k, rfl⟩
      exact ⟨k.toAdd.val, by rw [← hval, ← hact]⟩
    · rintro ⟨i, hi⟩
      refine ⟨Multiplicative.ofAdd (i : ZMod p), Subtype.ext ?_⟩
      change ((Multiplicative.ofAdd (i : ZMod p) • a : ↥T.exterior) : S3) = b
      rw [hact, hval, ← hi, toAdd_ofAdd, ZMod.val_natCast]
      exact (show IsPeriodicPt g^[j] p (a : S3) from congr_fun hjper _).iterate_mod_apply i
  obtain ⟨Φ, hΦ⟩ := T.exists_boundaryTorus_quotient π hq.isCoveringMap hq.surjective hfib
    (fun i => T.iterate_apply_of_rotation hjrot i)
  obtain ⟨U, hU, hgen⟩ := T.exists_meridian_exterior
  let D : C(Circle, M) := ⟨fun w => Φ (1, w),
    continuous_subtype_val.comp (Φ.continuous.comp (by fun_prop))⟩
  have hUD : ∀ w, q (U w) = D (w ^ p) := fun w => by
    rw [hU]
    exact (hΦ 1 w).symm
  have hone : Multiplicative.ofAdd (1 : ZMod p) • U 1 =
      U (Circle.exp (2 * Real.pi / p)) := by
    refine Subtype.ext ?_
    rw [hact, hval, toAdd_ofAdd, ZMod.val_one, iterate_one, hU, hU,
      T.coe_boundaryTorusHomeomorph, T.coe_boundaryTorusHomeomorph, hjrot, Circle.coe_one, mul_one,
      Circle.coe_exp]
    congr 3
    push_cast
    ring
  obtain ⟨φ, hφ, hker⟩ := FundamentalGroup.exists_deckCharacter hq U D hUD hone hgen
  -- the orientation descends
  have hoi : ∀ i, o.Preserves o f^[i] := fun i => by
    induction i with
    | zero => exact Manifold.Orientation.Preserves.id _
    | succ i ih =>
      rw [iterate_succ]
      exact ih.comp hof ((hf.iterate i).mdifferentiable (by simp))
        (hf.mdifferentiable (by simp))
  have hqs : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ q := hqd.contMDiff
  have hbij : ∀ x, Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) q x) := fun x =>
    ((hqd x).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hM1 : Manifold.IsOrientableB (𝓡∂ 3) M := by
    refine ⟨o.descend q (hqs.of_le (by simp)) hq.isCoveringMap.isOpenMap hq.surjective hbij
      fun x y hxy w' hw => ?_⟩
    obtain ⟨k, rfl⟩ := hq.apply_eq_iff_mem_orbit.1 hxy.symm
    have h : (fun z => k • z) = f^[k.toAdd.val] := funext (hact k)
    exact Manifold.Orientation.carriesOrientation_mfderiv_of_eventually_comp_eq
      (φ := fun z => k • z) (Filter.Eventually.of_forall fun z => hq.map_smul k)
      (h ▸ (hf.iterate _).mdifferentiableAt (by simp)) (hqs.mdifferentiableAt (by simp))
      (h ▸ hoi _ x) hw
  have hirr : Manifold3.IsIrreducible M := by
    refine Manifold3.isIrreducible_of_regular_covering hq.isCoveringMap hq.surjective
      (fun a b hab => ?_) T.isIrreducible_exterior_other.toManifold3
    obtain ⟨k, hk⟩ := hq.apply_eq_iff_mem_orbit.1 hab.symm
    have := hq.toContinuousConstSMul
    exact ⟨Homeomorph.smul k, funext fun z => hq.map_smul k, hk⟩
  have hinj : Manifold3.IsPi1Injective (TopManifold.boundary 3 M) := by
    refine Manifold3.IsPi1Injective.of_isCoveringMap hq.isCoveringMap
      (fun y _ => hq.surjective y) ?_
    rw [show q ⁻¹' TopManifold.boundary 3 M = TopManifold.boundary 3 ↥T.exterior from
      Set.ext (TopManifold.mem_boundary_iff_of_isLocalHomeomorph
        hq.isCoveringMap.isLocalHomeomorph)]
    exact T.isPi1Injective_boundary_exterior_of_not_isUnknot hK
  exact ⟨M, tM, hT2, hq.toIsQuotientMap.secondCountableTopology hq.isCoveringMap.isOpenMap,
    hq.surjective.compactSpace hq.continuous, hq.surjective.connectedSpace hq.continuous,
    csM, hM, π, Φ, D, φ, hq.isCoveringMap, hq.surjective,
    fun a b => (hfib a b).trans (hjorb _ _), hM1, hirr, hinj, hΦ, fun _ => rfl, hφ, hker,
    cs, hMX, hvs, hvb, hqd⟩

end Knot.Tube
