/-
The invariant of Reshetikhin and Turaev of closed connected oriented 3-manifolds in the two
parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Bridge.Proofs.Manifold.HomologySphere
import Canon.Bridge.Proofs.Surgery.Converse
import Canon.Bridge.Proofs.WRT.Values
import Canon.Lemmas.Diagram.FramedUnlink
import Canon.Lemmas.Kirby.SplitUnknotSphere
import Canon.Lemmas.WRT.Crossingless
import Canon.Lemmas.WRT.WittenValue
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbySingleValued
import Canon.Other.Proofs.Manifold.Surgery.Presentation.Proofs.LickorishWallace

/-!
# The values of closed connected oriented 3-manifolds

A value `WRT.IsValue` at `A = -a` of a closed oriented 3-manifold is the invariant `τ_ζ` of the
other part of the library at the fourth root `a`, so there is exactly one, it is the same for oriented
homeomorphic manifolds, and on an integral homology sphere it depends on `a⁴` only. The sums of
the unknots with framing `±1` are not zero.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Kirby

/-- A framed link that arises from the one without components by the first Kirby move is the
standard unknot with framing `±1`, up to isotopy. -/
theorem IsStabilization.exists_isotopicB_unlink_one
    {L₀ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0}
    {U : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsStabilization L₀ U) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ U.IsotopicB ⟨(Knot.unlink 1).toSphere, fun _ => ε⟩ := by
  rcases h with ⟨k, ι, -, -, -, hk, hs⟩ | ⟨k, -⟩
  swap
  · exact k.elim0
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain rfl : k = 0 := Subsingleton.elim _ _
  obtain ⟨K, A, hK, hiso⟩ := U.toLink.exists_rotate_eq_toSphere
  have hs' : IsSplitUnknot (U.toLink.rotate A) 0 := by
    obtain ⟨d, hd, hinj, himm, hb, hmiss⟩ := hs
    refine ⟨Manifold.sphereEquiv A ∘ d, ((Manifold.contMDiff_sphereEquiv A).of_le le_top).comp hd,
      (Manifold.sphereEquiv A).injective.comp_injOn hinj, fun w hw => ?_,
      fun t => congrArg (Manifold.sphereEquiv A) (hb t),
      fun j hj => absurd (Subsingleton.elim j 0) hj⟩
    rw [mfderiv_comp w
      ((Manifold.contMDiff_sphereEquiv (n := 3) A).mdifferentiableAt (by simp))
      (hd.mdifferentiableAt (by simp))]
    exact (Knot.Link.injective_mfderiv_sphereEquiv A (d w)).comp (himm w hw)
  rw [hK, isSplitUnknot_toSphere_iff] at hs'
  obtain ⟨d, hd, hinj, himm, hb, hmiss⟩ := hs'
  obtain ⟨K', hKK', hK', -⟩ := Knot.SpanningDisc.exists_isotopic_flat K 0
    (contMDiff_iff_contDiff.1 hd) hinj
    (fun w hw => by have h := himm w hw; rwa [mfderiv_eq_fderiv] at h) hb hmiss
  obtain rfl : K' = Knot.unlink 1 := by
    rw [Knot.unlink_one_eq_unknot]
    exact Knot.Link.ext fun i t => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact hK' t
  exact ⟨_, hk, Knot.IntFramedLink.isotopicB_of_toLink
    ((hiso.trans (hK ▸ Knot.Link.IsotopicB.refl _)).trans (Knot.Link.IsotopicB.toSphere hKK'))
    fun i => congrArg U.framing (Subsingleton.elim 0 i)⟩

end Kirby

namespace WRT

open Canon Diagram

variable {r : ℕ} {a : ℂˣ} {n : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- At a fourth root `a` of order `4r`, `r ≥ 2`, every framed link has exactly one sum. -/
theorem existsUnique_isLinkSum (hr : 2 ≤ r) : ∃! s, IsLinkSum r (-a) L s := by
  obtain ⟨P, o, f, hP⟩ := exists_isFramedDiagramOfSphere L
  obtain ⟨F, e, D, hL, hf, hD, -⟩ := exists_colouredSum_and_inertia_eq hP
  have h := (isLinkSum_and_isLinkValue_iff a hr hL hf hD).1
  exact ⟨_, (h _).2 rfl, fun s hs => (h s).1 hs⟩

/-- Every framed link has exactly one value at every level `r ≥ 1`. -/
theorem existsUnique_isLinkValue (hr : 1 ≤ r) : ∃! t, IsLinkValue r (-a) L t := by
  rcases eq_or_lt_of_le hr with rfl | hr'
  · exact ⟨1, isLinkValue_one_iff.2 rfl, fun t ht => isLinkValue_one_iff.1 ht⟩
  obtain ⟨P, o, f, hP⟩ := exists_isFramedDiagramOfSphere L
  obtain ⟨F, e, D, hL, hf, hD, -⟩ := exists_colouredSum_and_inertia_eq hP
  have h := (isLinkSum_and_isLinkValue_iff a hr' hL hf hD).2
  exact ⟨_, (h _).2 rfl, fun t ht => (h t).1 ht⟩

/-- The sum of an unknot with framing `±1` is not zero at a primitive `4r`-th root of unity. -/
theorem IsLinkSum.ne_zero_of_isStabilization (hr : 2 ≤ r)
    (ha : IsPrimitiveRoot (a : ℂ) (4 * r))
    {L₀ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0}
    {U : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hU : Kirby.IsStabilization L₀ U) {s : ℂ} (hs : IsLinkSum r (-a) U s) : s ≠ 0 := by
  obtain ⟨ε, hε, hiso⟩ := hU.exists_isotopicB_unlink_one
  let o : (⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
      PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, 1⟩ : PD).Orientation :=
    ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => false⟩
  have h := isLinkSum_of_isFramedDiagramOfSphere (A := -a)
    (PD.isFramedDiagramOfSphere_unknot ε o) hr
  rw [(existsUnique_isLinkSum hr).unique (hs.of_framedIsotopic hiso) h,
    colouredSum_of_numCrossings_eq_zero _ _ _ _ _ rfl]
  have hneg : IsPrimitiveRoot ((-a : ℂˣ) : ℂ) (4 * r) := by
    simpa [← mul_assoc] using Canon.LinkDiagram.isPrimitiveRoot_neg ha (by omega)
  refine Finset.prod_ne_zero_iff.2 fun c _ => ?_
  rcases hε with rfl | rfl
  exacts [colouredStabilizer_one_ne_zero _ hr hneg, colouredStabilizer_neg_one_ne_zero _ hr hneg]

/-- The values of a framed link are those of every framed link of period one that corresponds to
it, at the fourth root `a`. -/
theorem IsLinkValue.isWRTValue (hr : 2 ≤ r) {t : ℂ} (h : IsLinkValue r (-a) L t)
    {F : SpatialFramedLink} {e : Fin n ≃ Fin F.numComponents}
    (hL : L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F e).toSphere) : F.IsWRTValue r a t := by
  obtain ⟨D, hD⟩ := F.exists_representsFramed
  rw [hD.isWRTValue_iff]
  exact ((isLinkSum_and_isLinkValue_iff a hr
    (L := (Knot.IntFramedLink.ofPeriodOne F e).toSphere) (Knot.Link.IsotopicB.refl _)
    (fun _ => rfl) hD).2 t).1 (h.of_framedIsotopic hL)

variable {M M' : BordismB.ClosedOrientedManifold 3} {t t' : ℂ}

/-- A value of a closed oriented 3-manifold at a fourth root `a` is the invariant `τ_ζ` of the
other part of the library. -/
theorem IsValue.isWRTInvariant (hr : 2 ≤ r) (ha : IsPrimitiveRoot (a : ℂ) (4 * r))
    (h : IsValue r (-a) M.carrier M.orientation t) : M.toOther.IsWRTInvariant r a t := by
  obtain ⟨n, L, hS, hv⟩ := h
  obtain ⟨F, e, hL⟩ := Knot.IntFramedLink.exists_isotopicB_ofPeriodOne L
  obtain ⟨N, hN⟩ := F.exists_isSurgeryPresentation
  refine ⟨⟨by omega, ha⟩, F,
    ⟨N, hN, (hS.areOrientedHomeomorphic_of_isSurgeryPresentation hN hL).symm⟩, ?_⟩
  rw [if_neg (by omega)]
  exact hv.isWRTValue hr hL

/-- Oriented homeomorphic closed 3-manifolds have one value. -/
theorem IsValue.eq_of_areOrientedHomeomorphic
    (hr : r = 1 ∨ (2 ≤ r ∧ IsPrimitiveRoot (a : ℂ) (4 * r)))
    (h : IsValue r (-a) M.carrier M.orientation t)
    (h' : IsValue r (-a) M'.carrier M'.orientation t')
    (hM : AreOrientedHomeomorphic M.orientation.toOther M'.orientation.toOther) : t = t' := by
  rcases hr with rfl | ⟨hr, ha⟩
  · rw [(isValue_one_iff.1 h).1, (isValue_one_iff.1 h').1]
  obtain ⟨h₁, F, ⟨N, hN, hNM⟩, hv⟩ := h.isWRTInvariant hr ha
  exact ClosedOrientedManifold.IsWRTInvariant.unique (M := M'.toOther)
    ⟨h₁, F, ⟨N, hN, hNM.trans hM⟩, hv⟩ (h'.isWRTInvariant hr ha)

/-- Every closed connected oriented 3-manifold has exactly one value. -/
theorem existsUnique_isValue (hr : r = 1 ∨ (2 ≤ r ∧ IsPrimitiveRoot (a : ℂ) (4 * r)))
    (M : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier] :
    ∃! t, IsValue r (-a) M.carrier M.orientation t := by
  have : ConnectedSpace M.toOther.carrier := ‹ConnectedSpace M.carrier›
  obtain ⟨F, N, ⟨F', -, hF'⟩, hMN⟩ := lickorish_wallace_proved M.toOther
  obtain ⟨g, hg⟩ := hMN.symm
  have : ConnectedSpace N.carrier := g.symm.surjective.connectedSpace g.symm.continuous
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_homeomorph _ _ g hg
  have hS := (Kirby.isSurgery_of_isIntegralSurgery hF' (Equiv.refl _)).of_diffeomorphic
    (o' := M.orientation) ⟨Φ, (Manifold.Orientation.preserves_toOther_iff _ _ Φ).1 hΦ⟩
  obtain ⟨t, ht⟩ := exists_isValue_of_isSurgery hS (-a) (by omega : 1 ≤ r)
  exact ⟨t, ht, fun t' ht' =>
    ht'.eq_of_areOrientedHomeomorphic hr ht (AreOrientedHomeomorphic.refl _)⟩

/-- On an integral homology sphere the value depends only on the fourth power of the fourth
root. -/
theorem IsValue.eq_of_pow_four_eq {a' : ℂˣ}
    (hr : r = 1 ∨ (2 ≤ r ∧ IsPrimitiveRoot (a : ℂ) (4 * r)))
    (ha' : IsPrimitiveRoot (a' : ℂ) (4 * r)) (h4 : a' ^ 4 = a ^ 4)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier)
    (h : IsValue r (-a) M.carrier M.orientation t)
    (h' : IsValue r (-a') M.carrier M.orientation t') : t = t' := by
  rcases hr with rfl | ⟨hr, ha⟩
  · rw [(isValue_one_iff.1 h).1, (isValue_one_iff.1 h').1]
  have hi := h.isWRTInvariant hr ha
  obtain ⟨s, -, c, c', -, hd⟩ := M.toOther.exists_cyclotomicExpansion_of_singleValued
    (hM.toOther M.orientation) ⟨_, hi.2.choose_spec.1⟩
    fun _ _ _ _ => ClosedOrientedManifold.IsWRTInvariant.unique
  have hc := (hd c (Or.inl rfl)).2 r (by omega)
  rw [(hc a ha t).1 hi, (hc a' ha' t').1 (h'.isWRTInvariant hr ha'), h4,
    ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, h4]

end WRT
