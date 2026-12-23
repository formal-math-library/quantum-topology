/-
The lifted commutator is open at handles fixing only central vectors.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.HandleFixed
import Canon.Goldman.Ergodicity.Proofs.Compact.Torus.ExceptionalValues
import Mathlib.Topology.Covering.Basic

/-!
# Openness of the lifted commutator

The velocities of the commutator at a pair are the values of the linearised commutator, so
together with the central vectors they are everything when the pair fixes only central vectors.
So the commutator into the quotient by the centre, and with it a lift through a covering, maps
neighbourhoods of such a pair to neighbourhoods.

## Main results

* `Goldman.CompactErgodicity.Orbit.exists_chartAd_handleMap_add_eq`: everything is reached.
* `Goldman.CompactErgodicity.Orbit.commutatorLift_image_mem_nhds`: openness at one handle.
-/

open Filter Function Set Module
open scoped Manifold ContDiff Topology commutatorElement

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

open LieGroup LieGroup.ChartCalculus

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {φ : G →* A}
  (hφ : Continuous φ) (hinj : Injective φ) {ex : E → G}
  (hex : ∀ v, φ (ex v) = NormedSpace.exp (repDeriv φ v))
  (hexs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ex) (hex0 : ex 0 = 1)
  (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)

omit [T2Space G] [CompactSpace G] in
include hB hsym hpos in
/-- At a pair fixing only central vectors the linearised commutator, turned back by the
commutator, and the central vectors span everything. -/
theorem exists_chartAd_handleMap_add_eq {a b : G}
    (hfix : ∀ y, chartAd 𝓘(ℝ, E) a y = y → chartAd 𝓘(ℝ, E) b y = y →
      y ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G) (e : E) :
    ∃ (v : E × E) (ζ : Goldman.centerSubmodule 𝓘(ℝ, E) G),
      chartAd 𝓘(ℝ, E) ⁅a, b⁆⁻¹ (handleMap (chartAdRep 𝓘(ℝ, E)) a b v) + (ζ : E) = e := by
  set z := Goldman.centerSubmodule 𝓘(ℝ, E) G
  set c : G := ⁅a, b⁆
  set β : LinearMap.BilinForm ℝ E := Bc.toBilinForm
  have hβ : β.IsSymm := LinearMap.BilinForm.isSymm_def.2 hsym
  have hz : IsCompl z (β.orthogonal z) := by
    refine LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hβ.isRefl ?_
    exact nondegenerate_of_pos fun x hx => hpos _ fun h => hx (Subtype.ext h)
  obtain ⟨ζ, hζ, r, hr, hsum⟩ :=
    Submodule.mem_sup.1 (hz.sup_eq_top ▸ Submodule.mem_top (x := chartAd 𝓘(ℝ, E) c e))
  obtain ⟨v, rfl⟩ : r ∈ LinearMap.range (handleMap (chartAdRep 𝓘(ℝ, E)) a b) := by
    rw [range_handleMap (B := β) (fun k x y => hB k x y) hβ hpos]
    exact LinearMap.BilinForm.orthogonal_le (fun y hy => hfix y (mem_ker_handleDefect.1 hy).1
      (mem_ker_handleDefect.1 hy).2) hr
  refine ⟨v, ⟨ζ, hζ⟩, ?_⟩
  have h := congrArg (chartAd 𝓘(ℝ, E) c⁻¹) hsum
  rw [map_add, chartAd_apply_of_mem_centerSubmodule _ hζ, ← ContinuousLinearMap.comp_apply,
    ← chartAd_mul, inv_mul_cancel, chartAd_one, ContinuousLinearMap.id_apply] at h
  rw [add_comm]
  exact h

include hφ hinj hex hexs hex0 hB hsym hpos in
/-- **Openness at one handle.**  A continuous lift of the commutator through a covering of the
quotient by the centre maps neighbourhoods of a pair fixing only central vectors to
neighbourhoods. -/
theorem commutatorLift_image_mem_nhds {P : Type*} [TopologicalSpace P]
    {p : P → G ⧸ Subgroup.center G} (hp : IsCoveringMap p) {c : G → G → P}
    (hc : Continuous fun x : G × G => c x.1 x.2)
    (hpc : ∀ a b, p (c a b) = ((⁅a, b⁆ : G) : G ⧸ Subgroup.center G)) {a b : G}
    (hfix : ∀ y, chartAd 𝓘(ℝ, E) a y = y → chartAd 𝓘(ℝ, E) b y = y →
      y ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G) {N : Set (G × G)} (hN : N ∈ 𝓝 (a, b)) :
    (fun x : G × G => c x.1 x.2) '' N ∈ 𝓝 (c a b) := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  set z := Goldman.centerSubmodule 𝓘(ℝ, E) G
  set T := (E × E) × z
  let X : T →L[ℝ] E := (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.fst ℝ (E × E) z)
  let Y : T →L[ℝ] E := (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.fst ℝ (E × E) z)
  let Z : T →L[ℝ] E := z.subtypeL.comp (ContinuousLinearMap.snd ℝ (E × E) z)
  let pair : T → G × G := fun q => (ex (X q) * a, ex (Y q) * b)
  let Φ : T → G := fun q => ⁅(pair q).1, (pair q).2⁆ * ex (Z q)
  have hexc := hexs.continuous
  have hpair : Continuous pair :=
    ((hexc.comp X.continuous).mul continuous_const).prodMk
      ((hexc.comp Y.continuous).mul continuous_const)
  have hpair0 : pair 0 = (a, b) := by simp [pair, hex0]
  obtain ⟨U, hU, hUinj⟩ : ∃ U ∈ 𝓝 (c a b), InjOn p U :=
    let ⟨e, he, hpe⟩ := hp.isLocalHomeomorph (c a b)
    ⟨e.source, e.open_source.mem_nhds he, fun x hx y hy h =>
      e.injOn hx hy (by rwa [← hpe])⟩
  set N' := N ∩ (fun x : G × G => c x.1 x.2) ⁻¹' U
  have hN' : N' ∈ 𝓝 (a, b) := inter_mem hN (hc.continuousAt hU)
  -- the commutator with the central exponentials fills a neighbourhood
  have hcomm : Φ '' (pair ⁻¹' N') ∈ 𝓝 (Φ 0) := by
    let F' : T →L[ℝ] E := (chartAd 𝓘(ℝ, E) ⁅a, b⁆⁻¹).comp
      ((LinearMap.toContinuousLinearMap (handleMap (chartAdRep 𝓘(ℝ, E)) a b)).comp
        (ContinuousLinearMap.fst ℝ (E × E) z)) + Z
    refine image_mem_nhds_of_hasStrictFDerivAt hφ hinj (F' := F') ?_ ?_ ?_
      (hpair.continuousAt.preimage_mem_nhds (by rwa [hpair0]))
    · refine (Continuous.mul ?_ (hexc.comp Z.continuous)).continuousAt
      simp only [pair, commutatorElement_def]
      fun_prop
    · let D : (T →L[ℝ] E) → T →L[ℝ] A := fun S => (repDeriv φ).comp S
      have hneg : ∀ v, φ (ex v)⁻¹ = NormedSpace.exp (-repDeriv φ v) := fun v => by
        have h : ex (-v) * ex v = 1 := hinj (by
          rw [map_mul, hex, hex, map_neg, ← NormedSpace.exp_add_of_commute
            ((Commute.refl _).neg_left), neg_add_cancel, NormedSpace.exp_zero, map_one])
        rw [← eq_inv_of_mul_eq_one_left h, hex, map_neg]
      have he : ∀ S : T →L[ℝ] A, HasStrictFDerivAt (fun q => NormedSpace.exp (S q)) S 0 :=
        fun S => ((show HasStrictFDerivAt NormedSpace.exp (1 : A →L[ℝ] A) (S 0) by
          rw [map_zero]; exact hasStrictFDerivAt_exp_zero).comp (0 : T)
            S.hasStrictFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun q => rfl)
      have hk : ∀ k : G, HasStrictFDerivAt (fun _ : T => φ k) (0 : T →L[ℝ] A) 0 := fun k =>
        hasStrictFDerivAt_const _ _
      have hfun : (fun q => φ ((Φ 0)⁻¹ * Φ q)) = fun q => φ ⁅a, b⁆⁻¹ *
          (NormedSpace.exp (D X q) * φ a * (NormedSpace.exp (D Y q) * φ b) *
            (φ a⁻¹ * NormedSpace.exp ((-D X) q)) * (φ b⁻¹ * NormedSpace.exp ((-D Y) q))) *
          NormedSpace.exp (D Z q) := funext fun q => by
        simp [Φ, pair, D, hex0, hex, hneg, commutatorElement_def, mul_assoc]
      have hm : ∀ (k l : G) (w : A), φ k * (φ l * w) = φ (k * l) * w := fun k l w => by
        rw [map_mul, mul_assoc]
      rw [hfun]
      refine ((((hk _).mul' (((((he _).mul' (hk _)).mul' ((he _).mul' (hk _))).mul'
        ((hk _).mul' (he _))).mul' ((hk _).mul' (he _))))).mul' (he _)).congr_fderiv
        (ContinuousLinearMap.ext fun q => ?_)
      simp [F', D, X, Y, Z, handleMap, repDeriv_chartAd hφ, commutatorElement_def, mul_assoc, hm,
        ← map_mul]
      abel
    · intro e
      obtain ⟨v, ζ, h⟩ := exists_chartAd_handleMap_add_eq Bc hB hsym hpos hfix e
      exact ⟨(v, ζ), h⟩
  rw [show Φ 0 = ⁅a, b⁆ by simp [Φ, pair, hex0]] at hcomm
  -- so the commutator is open into the quotient, and the lift through the covering
  have hq : p '' ((fun x : G × G => c x.1 x.2) '' N') ∈ 𝓝 (p (c a b)) := by
    rw [hpc]
    refine mem_of_superset (QuotientGroup.isOpenMap_coe.image_mem_nhds hcomm) ?_
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    refine ⟨_, ⟨pair q, hq, rfl⟩, (hpc _ _).trans ?_⟩
    refine QuotientGroup.eq.2 ?_
    rw [← mul_assoc, inv_mul_cancel, one_mul]
    exact Subgroup.mem_center_iff.2 fun k =>
      (commute_expMap hφ hinj hex (chartAd_apply_of_mem_centerSubmodule _ (q.2).2 k)).eq
  refine mem_of_superset (inter_mem hU (hp.continuous.continuousAt hq)) ?_
  rintro y ⟨hy, _, ⟨x, hx, rfl⟩, hxy⟩
  exact ⟨x, hx.1, hUinj hx.2 hy hxy⟩

end Goldman.CompactErgodicity.Orbit
