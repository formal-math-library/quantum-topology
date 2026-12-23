/-
Superlevel sets bounded by copies of a closed 3-manifold.
-/
import Canon.Knot.ZeroSurgeryOfLift
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.CassonGordon.Bordism.Transfer
import Canon.Lemmas.Manifold.CutSurgeryUnique
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.OrientedBoundaryGerms
import Canon.Lemmas.Manifold.RegularSuperlevelSubdomain

/-!
# Superlevel sets bounded by copies

Let a smooth function on an oriented 4-manifold have a compact superlevel set, and let finitely
many product germs of the line with a closed oriented 3-manifold parametrise its zeros, preserve
orientation and have the function decrease along them.  Then the superlevel set is a compact
oriented manifold bounded by the copies, with a fundamental chain whose boundary is the sum of
those of the copies up to a boundary in the boundary.

## Main results

* `Knot.CassonGordon.exists_copies_superlevel`.
-/

open CategoryTheory Simplicial AlgebraicTopology Topology
open scoped Manifold ContDiff
open Set Function BordismB Knot.IsZeroSurgeryOfLift

noncomputable section

namespace Knot.CassonGordon

/-- **A superlevel set bounded by copies.** -/
theorem exists_copies_superlevel (N : ClosedOrientedManifold 3) {V : Type} [TopologicalSpace V]
    [T2Space V] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) V] [IsManifold (𝓡 4) ∞ V]
    (oV : Manifold.Orientation (𝓡 4) V) {H : V → ℝ} (hH : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ H)
    (hcpt : IsCompact {x | 0 ≤ H x}) {r : ℕ} (E : Fin r → ℝ × N.carrier → V)
    (hE : ∀ i x, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (E i) (0, x))
    (hinj : Injective fun p : Fin r × N.carrier => E p.1 (0, p.2))
    (hrange : range (fun p : Fin r × N.carrier => E p.1 (0, p.2)) = {x | H x = 0})
    (ho : ∀ i x,
      (Manifold.lineOrientation.prod N.orientation).PreservesAt oV (E i) ((0 : ℝ), x))
    (hd : ∀ i x, ∃ d < 0, HasDerivAt (fun t => H (E i (t, x))) d 0) :
    CompactSpace {x | 0 ≤ H x} ∧
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 4) {x | 0 ≤ H x})
      (_ : IsManifold (𝓡∂ 4) ∞ {x | 0 ≤ H x})
      (oW : Manifold.Orientation (𝓡∂ 4) {x | 0 ≤ H x})
      (g : Fin r → C(N.carrier, {x | 0 ≤ H x})) (z : singularChain {x | 0 ≤ H x} 4)
      (zN : singularChain N.carrier 3) (b : singularChain {x | 0 ≤ H x} 4),
      ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (Subtype.val : {x | 0 ≤ H x} → V) ∧
      (∀ w, Bijective (mfderiv (𝓡∂ 4) (𝓡 4) (Subtype.val : {x | 0 ≤ H x} → V) w)) ∧
      oW.Preserves oV (Subtype.val : {x | 0 ≤ H x} → V) ∧
      (𝓡∂ 4).boundary {x | 0 ≤ H x} = (fun w : {x | 0 ≤ H x} => H w) ⁻¹' {0} ∧
      (∀ i x, (g i x : V) = E i (0, x)) ∧
      Injective (fun x : Fin r × N.carrier => g x.1 x.2) ∧
      range (fun x : Fin r × N.carrier => g x.1 x.2) = (𝓡∂ 4).boundary {x | 0 ≤ H x} ∧
      (∀ i, ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (g i) ∧
        ∀ x, Injective (mfderiv (𝓡 3) (𝓡∂ 4) (g i) x)) ∧
      Manifold.IsFundamentalCycle oW z ∧ Manifold.IsFundamentalCycle N.orientation zN ∧
      b ∈ singularChainsIn {x | 0 ≤ H x} ((𝓡∂ 4).boundary {x | 0 ≤ H x}) 4 ∧
      singularChainBoundary {x | 0 ≤ H x} 4 z =
        (∑ i, chainImage (g i) zN) + singularChainBoundary {x | 0 ≤ H x} 4 b := by
  have hc : CompactSpace {x | 0 ≤ H x} := isCompact_iff_compactSpace.1 hcpt
  have hzero : ∀ i x, H (E i (0, x)) = 0 := fun i x =>
    hrange.subset (mem_range_self (i, x))
  have hslice : ∀ x : N.carrier, MDifferentiableAt (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun y : N.carrier => ((0 : ℝ), y)) x :=
    fun x => mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hreg : ∀ v, H v = 0 → Surjective (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) H v) := fun v hv => by
    obtain ⟨⟨i, x⟩, rfl⟩ : v ∈ range fun p : Fin r × N.carrier => E p.1 (0, p.2) :=
      hrange.symm ▸ hv
    obtain ⟨d, hd0, hd'⟩ := hd i x
    have hcurve : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun t : ℝ => (t, x)) 0 :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    have h := (((hH _).mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ)
      (((hE i x).mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ)
        hcurve.hasMFDerivAt)).mfderiv.symm.trans hd'.hasFDerivAt.hasMFDerivAt.mfderiv
    intro c
    refine ⟨(@id ℝ c / d) • mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (E i) ((0 : ℝ), x)
      (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun t : ℝ => (t, x)) 0 (1 : ℝ)), ?_⟩
    rw [map_smul]
    refine (congrArg _ ((DFunLike.congr_fun h (1 : ℝ)).trans (one_smul ℝ d))).trans ?_
    show @id ℝ c / d * d = _
    rw [div_mul_cancel₀ _ hd0.ne]
    rfl
  obtain ⟨cs, hm, hv, hvb, hbd, hlift⟩ :=
    Manifold.exists_manifold_superlevel (m := 3) (K := {x | 0 ≤ H x}) hH (fun _ => Iff.rfl) hreg
  refine ⟨hc, cs, hm, ?_⟩
  let g : Fin r → C(N.carrier, {x | 0 ≤ H x}) := fun i =>
    ⟨fun x => ⟨E i (0, x), (hzero i x).ge⟩, Continuous.subtype_mk (continuous_iff_continuousAt.2
      fun x => (hE i x).continuousAt.comp (f := fun y : N.carrier => ((0 : ℝ), y))
        (Continuous.prodMk_right _).continuousAt) _⟩
  have hg : ∀ i, ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (g i) := fun i => hlift 3 N.carrier (g i) fun x =>
    (hE i x).comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  have hgv : ∀ i x, mfderiv (𝓡 3) (𝓡 4) (Subtype.val ∘ g i) x =
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (E i) ((0 : ℝ), x)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3))) := fun i x => by
    rw [show (Subtype.val ∘ g i) = E i ∘ fun y : N.carrier => ((0 : ℝ), y) from rfl,
      mfderiv_comp x ((hE i x).mdifferentiableAt (by simp)) (hslice x), mfderiv_prod_right]
    rfl
  have hgd : ∀ i x, Injective (mfderiv (𝓡 3) (𝓡∂ 4) (g i) x) := fun i x v w hvw => by
    obtain ⟨A, hA, -⟩ := ho i x
    have h := congrArg (mfderiv (𝓡∂ 4) (𝓡 4) (Subtype.val : {x | 0 ≤ H x} → V) (g i x)) hvw
    have hc := mfderiv_comp x ((hv _).mdifferentiableAt (by simp))
      ((hg i x).mdifferentiableAt (by simp))
    have h' : mfderiv (𝓡 3) (𝓡 4) (Subtype.val ∘ g i) x v =
        mfderiv (𝓡 3) (𝓡 4) (Subtype.val ∘ g i) x w := by
      rw [hc]
      exact h
    rw [hgv] at h'
    exact congrArg Prod.snd (A.injective ((hA _).trans (Eq.trans h' (hA _).symm)))
  -- the disjoint union of the copies
  obtain ⟨P, ι, hP, hzs, hιi, hιs, hιd, hιo, hι, -⟩ := exists_copies N r
  choose ix xx hix using hιs
  have hjι : ∀ i x, g (ix (ι i x)) (xx (ι i x)) = g i x := fun i x => by
    obtain ⟨h1, h2⟩ := hιi _ _ _ _ (hix (ι i x))
    rw [h1, h2]
  have hjs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ fun y => g (ix y) (xx y) := fun y => by
    rw [← hix y]
    exact Manifold.contMDiffAt_of_eventually_comp_eq (hιd (ix y) (xx y))
      (hg (ix y) (xx y)) (Filter.Eventually.of_forall fun x => hjι _ x)
  let j : C(P.carrier, {x | 0 ≤ H x}) := ⟨fun y => g (ix y) (xx y), hjs.continuous⟩
  have hji : Injective j := fun y y' h => by
    have h2 : ((ix y, xx y) : Fin r × N.carrier) = (ix y', xx y') :=
      hinj (congrArg Subtype.val h)
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    rw [← hix y, ← hix y', h3, h4]
  have hgrange : range (fun x : Fin r × N.carrier => g x.1 x.2) =
      (𝓡∂ 4).boundary {x | 0 ≤ H x} := by
    rw [hbd]
    ext w
    constructor
    · rintro ⟨⟨i, x⟩, rfl⟩
      exact hzero i x
    · intro hw
      obtain ⟨⟨i, x⟩, hix'⟩ : (w : V) ∈ range fun p : Fin r × N.carrier => E p.1 (0, p.2) :=
        hrange.symm ▸ hw
      exact ⟨(i, x), Subtype.ext hix'⟩
  have hjr : range j = (𝓡∂ 4).boundary {x | 0 ≤ H x} := by
    rw [← hgrange]
    ext w
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(ix y, xx y), rfl⟩
    · rintro ⟨⟨i, x⟩, rfl⟩
      exact ⟨ι i x, hjι i x⟩
  let oW := oV.comap (Subtype.val : {x | 0 ≤ H x} → V) (hv.of_le (by simp)) hvb
  have hbdry : P.orientation.IsBoundary j oW :=
    Manifold.Orientation.IsBoundary.of_productGerms (H := H) _ hvb
      (hH.mdifferentiable (by simp)) (fun w => w.2) (hjs.of_le (by simp))
      (j.continuous.isClosedEmbedding hji).isEmbedding hjr (fun y => hzero (ix y) (xx y))
      (oN := N.orientation) fun y => ⟨xx y, ι (ix y), E (ix y), hix y,
        (hιd (ix y) (xx y)).mdifferentiableAt (by simp),
        hιo (ix y) (xx y), (hE _ _).mdifferentiableAt (by simp),
        Filter.Eventually.of_forall fun x => (congrArg Subtype.val (hjι (ix y) x)).symm,
        ho _ _, hd _ _⟩
  obtain ⟨zN, hzN⟩ := N.exists_isFundamentalCycle
  obtain ⟨zP, hzP⟩ := P.exists_isFundamentalCycle
  obtain ⟨z, hz, hdz⟩ := (hbdry.exists_bordism_fundamentalCycle hjs).1 zP hzP
  obtain ⟨zs, hzs', rfl⟩ := hzs zP hzP
  choose w hw using fun i => Manifold.IsFundamentalCycle.exists_boundary_eq_sub hzN (hzs' i)
  refine ⟨oW, g, z, zN, ∑ i, singularChainPush 4 (g i) (w i), hv, hvb,
    Manifold.Orientation.preserves_comap _ _ _ _, hbd, fun i x => rfl,
    fun p q h => hinj (congrArg Subtype.val h), hgrange, fun i => ⟨hg i, hgd i⟩, hz, hzN, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun i _ =>
      singularChainPush_mem_singularChainsIn_of_forall _ _ (fun x => ?_) _
    rw [← hgrange]
    exact ⟨(i, x), rfl⟩
  · rw [hdz, map_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [singularChainBoundary_singularChainPush, hw, map_sub, ← singularChainPush_comp,
      show (⟨j, j.continuous⟩ : C(P.carrier, {x | 0 ≤ H x})).comp (ι i) = g i from
        ContinuousMap.ext fun x => hjι i x]
    exact (add_sub_cancel (singularChainPush 3 (g i) zN) _).symm

end Knot.CassonGordon

end
