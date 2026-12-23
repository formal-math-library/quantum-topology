/-
Isotopies of a manifold which end at a given germ in a parametrisation.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.MorseGeneric
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Isotopies with a given germ

Let a manifold be parametrised near a point by a vector space.  A germ of diffeomorphism at the
origin whose differential joins the identity by a straight segment of isomorphisms is the end of an
isotopy of the manifold with small support, which near the point joins the identity and the germ by
straight lines.

## Main results

* `Manifold.exists_isotopy_eq_germ`: the isotopy.
* `Manifold.exists_isotopy_eq_near`: the case of the germ of a diffeomorphism of the manifold.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]

/-- **An isotopy which ends at a given germ.** -/
theorem exists_isotopy_eq_germ {q : V → M} (hq : IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ q 0)
    {g : V → V} {W : Set V} (hW : IsOpen W) (hW0 : (0 : V) ∈ W) (hg : ContDiffOn ℝ ∞ g W)
    (hg0 : g 0 = 0) (hder : ∀ s ∈ Icc (0 : ℝ) 1,
      Bijective ((1 - s) • ContinuousLinearMap.id ℝ V + s • fderiv ℝ g 0))
    {U : Set M} (hU : IsOpen U) (hqU : q 0 ∈ U) :
    ∃ (ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M) (τ : ℝ → ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => ψ z.1 z.2) ∧
      ψ 0 = Diffeomorph.refl I M ∞ ∧ τ 1 = 1 ∧ (∀ t, τ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∉ U, ∀ᶠ y in 𝓝 x, ∀ t, ψ t y = y) ∧
      ∀ᶠ y in 𝓝 (0 : V), ∀ t, ψ t (q y) = q ((1 - τ t) • y + τ t • g y) := by
  obtain ⟨Φ, hΦ0, hΦ⟩ := hq
  have hloc' : ∀ z ∈ Φ.source, IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ q z := fun z hz => ⟨Φ, hz, hΦ⟩
  set O : Set V := Φ.source ∩ q ⁻¹' U with hOdef
  have hO : IsOpen O := ContinuousOn.isOpen_inter_preimage
    (fun z hz => (hloc' z hz).contMDiffAt.continuousAt.continuousWithinAt) Φ.open_source hU
  have h0O : (0 : V) ∈ O := ⟨hΦ0, hqU⟩
  have hloc : ∀ z ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ q z := fun z hz => hloc' z hz.1
  have hinj : InjOn q O := fun z hz z' hz' h => Φ.injOn hz.1 hz'.1 (by rwa [← hΦ hz.1, ← hΦ hz'.1])
  let f : ℝ → V → V := fun s y => (1 - s) • y + s • g y
  have hfs : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W) :=
    ((contDiff_const.sub contDiff_fst).smul contDiff_snd).contDiffOn.add
      (contDiff_fst.contDiffOn.smul (hg.comp contDiff_snd.contDiffOn fun p hp => hp.2))
  have hf0 : ∀ s, f s 0 = 0 := fun s => by simp [f, hg0]
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, hτI, hnear⟩ := exists_supportedFamily_extending
    (K := {(0 : V)}) (O := O) (V := ∅) (f := f) isCompact_singleton hW
    (singleton_subset_iff.2 hW0) hfs (fun y _ => by simp [f]) hO isOpen_empty
    (fun _ y hy => hy.1.elim) (fun _ _ => injOn_singleton _ _)
    (fun s hs y hy => by
      obtain rfl : y = 0 := hy
      have hd : HasFDerivAt (f s) ((1 - s) • ContinuousLinearMap.id ℝ V + s • fderiv ℝ g 0) 0 :=
        ((hasFDerivAt_id _).const_smul (1 - s)).add
          ((((hg.differentiableOn (by simp)) _ hW0).differentiableAt
            (hW.mem_nhds hW0)).hasFDerivAt.const_smul s)
      rw [hd.fderiv]
      exact hder s hs)
    fun s _ y hy => Or.inl (by
      obtain rfl : y = 0 := hy
      rw [hf0]
      exact h0O)
  rw [nhdsSet_singleton] at hnear
  obtain ⟨-, -, -, C, hC, hCO, hid⟩ := id hΘ
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨-, -, -, C', hC', hC'O, hid'⟩ := id hΘ'
  have hs1 := contMDiff_implantOn (V := ℝ) hO hloc hinj hC hCO hΘ.1 hid fun t z hz => hΘ.mapsTo t hz
  have hs2 := contMDiff_implantOn (V := ℝ) hO hloc hinj hC' hC'O hΘ'.1 hid'
    fun t z hz => hΘ'.mapsTo t hz
  have hinv' : ∀ {A B : ℝ → V → V} (t : ℝ), IsSupportedFamily O B → (∀ z, A t (B t z) = z) →
      ∀ y, implantOn q O (A t) (implantOn q O (B t) y) = y := by
    intro A B t hB hAB y
    by_cases hy : y ∈ q '' O
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [implantOn_apply hinj _ hz, implantOn_apply hinj _ (hB.mapsTo t hz), hAB]
    · rw [implantOn_of_notMem _ hy, implantOn_of_notMem _ hy]
  let ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M := fun t =>
    { toFun := implantOn q O (Θ t)
      invFun := implantOn q O (Θ' t)
      left_inv := hinv' t hΘ fun z => (hinv t z).1
      right_inv := hinv' t hΘ' fun z => (hinv t z).2
      contMDiff_toFun := hs1.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)
      contMDiff_invFun := hs2.comp ((contMDiff_const (c := t)).prodMk contMDiff_id) }
  refine ⟨ψ, τ, hs1, Diffeomorph.ext fun x =>
    implantOn_of_notMem_image hinj (C := ∅) (h := Θ 0) (fun z _ => hΘ.2.1 z) (by simp), hτ1, hτI,
    fun x hx => ?_, ?_⟩
  · have hcl : IsClosed (q '' C) := isClosed_image_of_isLocalDiffeomorphAt hloc hC hCO
    have hmem : x ∉ q '' C := by
      rintro ⟨z, hz, rfl⟩
      exact hx (hCO hz).2
    filter_upwards [hcl.isOpen_compl.mem_nhds hmem] with y hy t
    exact implantOn_of_notMem_image hinj (hid t) hy
  · filter_upwards [hnear, hO.mem_nhds h0O] with y hy hyO t
    exact (implantOn_apply hinj _ hyO).trans (congrArg q (hy t))

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- **An isotopy which ends, near a fixed point, at a given diffeomorphism.**  Near this point it
fixes what the diffeomorphism fixes, and its differentials join the identity to that of the
diffeomorphism by a straight line. -/
theorem exists_isotopy_eq_near (g : M ≃ₘ^∞⟮I, I⟯ M) {p : M} (hp : I.IsInteriorPoint p)
    (hgp : g p = p) {L : E →L[ℝ] E} (hL : HasMFDerivAt I I g p L) (hder : ∀ s ∈ Icc (0 : ℝ) 1,
      Bijective ((1 - s) • ContinuousLinearMap.id ℝ E + s • L))
    {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ ψ : ℝ → M ≃ₘ^∞⟮I, I⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => ψ z.1 z.2) ∧
      ψ 0 = Diffeomorph.refl I M ∞ ∧ (∀ x ∉ U, ∀ᶠ y in 𝓝 x, ∀ t, ψ t y = y) ∧
      (∀ᶠ y in 𝓝 p, ψ 1 y = g y) ∧ (∀ᶠ y in 𝓝 p, g y = y → ∀ t, ψ t y = y) ∧
      ∀ t, ∃ r ∈ Icc (0 : ℝ) 1, HasMFDerivAt I I (ψ t) p
        ((1 - r) • ContinuousLinearMap.id ℝ E + r • L : E →L[ℝ] E) := by
  set e := extChartAt I p with he
  set c : E := e p with hc
  have htarget : e.target ∈ 𝓝 c := by
    have h1 := extChartAt_target_mem_nhdsWithin (I := I) p
    rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hp)] at h1
  have hrange : range I ∈ 𝓝 c := mem_interior_iff_mem_nhds.1 hp
  have hcp : e.symm c = p := by rw [hc, extChartAt_to_inv]
  -- the diffeomorphism in the chart, with the point at the origin
  let q : E → M := fun z => e.symm (c + z)
  have hq0 : q 0 = p := (congrArg e.symm (add_zero c)).trans hcp
  have hqloc : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ q 0 := by
    let T : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E :=
      ⟨Equiv.addLeft c, (contDiff_const.add contDiff_id).contMDiff,
        (contDiff_const.add contDiff_id).contMDiff⟩
    refine (T.isLocalDiffeomorph 0).comp I M ?_
    show IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ e.symm (c + 0)
    rw [add_zero]
    exact isLocalDiffeomorphAt_extChartAt_symm p (mem_interior_iff_mem_nhds.2 htarget)
  let h : E → E := fun z => e (g (q z)) - c
  have hh0 : h 0 = 0 := by
    show e (g (q 0)) - c = 0
    rw [hq0, hgp, sub_self]
  have hhd : HasFDerivAt h L 0 := by
    have h1 : HasFDerivAt (writtenInExtChartAt I I p g) L c := hL.2.hasFDerivAt hrange
    have h2 : HasFDerivAt (writtenInExtChartAt I I p g) L (c + 0) := by rwa [add_zero]
    have h3 := (h2.comp (0 : E) ((hasFDerivAt_id (0 : E)).const_add c)).sub_const c
    refine (h3.congr_fderiv (ContinuousLinearMap.comp_id L)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)
    show e (g (e.symm (c + z))) - c = extChartAt I (g p) (g (e.symm (c + z))) - c
    rw [hgp]
  -- it is smooth near the origin
  have hqs : ∀ᶠ z in 𝓝 (0 : E), ContMDiffAt 𝓘(ℝ, E) I ∞ q z := by
    obtain ⟨Φ, hΦ0, hΦ⟩ := hqloc
    exact eventually_of_mem (Φ.open_source.mem_nhds hΦ0) fun z hz =>
      IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, hz, hΦ⟩
  have hqc : ContinuousAt q 0 := hqs.self_of_nhds.continuousAt
  have hgq : Tendsto (fun z => g (q z)) (𝓝 0) (𝓝 p) := by
    have h1 := g.continuous.continuousAt.comp hqc
    rwa [ContinuousAt, comp_apply, hq0, hgp] at h1
  obtain ⟨W, hWs, hW, hW0⟩ := eventually_nhds_iff.1
    (hqs.and (hgq.eventually_mem (extChartAt_source_mem_nhds (I := I) p)))
  have hhW : ContDiffOn ℝ ∞ h W := fun z hz => by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun z => e (g (q z))) z :=
      (contMDiffAt_extChartAt' (by rw [← extChartAt_source I]; exact (hWs z hz).2)).comp z
        (g.contMDiff.contMDiffAt.comp z (hWs z hz).1)
    exact (h1.contDiffAt.sub contDiffAt_const).contDiffWithinAt
  obtain ⟨ψ, τ, hψ, hψ0, hτ1, hτI, hψU, hψq⟩ := exists_isotopy_eq_germ hqloc hW hW0 hhW hh0
    (by rwa [hhd.fderiv]) hU (by rwa [hq0])
  -- back in the manifold
  have hqe : ∀ y ∈ e.source, q (e y - c) = y := fun y hy => by
    show e.symm (c + (e y - c)) = y
    rw [add_sub_cancel, e.left_inv hy]
  have hback : Tendsto (fun y => e y - c) (𝓝 p) (𝓝 0) := by
    have h1 := (continuousAt_extChartAt (I := I) p).tendsto.sub_const c
    rwa [← he, ← hc, sub_self] at h1
  have hyy : ∀ᶠ y in 𝓝 p, y ∈ e.source ∧ g y ∈ e.source ∧ ∀ t,
      ψ t y = q ((1 - τ t) • (e y - c) + τ t • (e (g y) - c)) := by
    have hs := extChartAt_source_mem_nhds (I := I) p
    filter_upwards [hs, hback.eventually hψq, g.continuous.continuousAt.preimage_mem_nhds
      (show e.source ∈ 𝓝 (g p) by rwa [hgp])] with y hy hy' hgy
    refine ⟨hy, hgy, fun t => ?_⟩
    have h1 := hy' t
    rw [hqe y hy] at h1
    rw [h1]
    show q (_ + τ t • (e (g (q (e y - c))) - c)) = _
    rw [hqe y hy]
  refine ⟨ψ, hψ, hψ0, hψU, ?_, ?_, fun t => ⟨τ t, hτI t, ?_⟩⟩
  · filter_upwards [hyy] with y hy
    rw [hy.2.2, hτ1, sub_self, zero_smul, zero_add, one_smul, hqe _ hy.2.1]
  · filter_upwards [hyy] with y hy hgy t
    rw [hy.2.2, hgy, ← add_smul, sub_add_cancel, one_smul, hqe _ hy.1]
  · have hfix : ψ t p = p := by
      have h1 := hψq.self_of_nhds t
      rwa [hq0, hh0, smul_zero, smul_zero, add_zero, hq0] at h1
    have hd : HasFDerivAt (fun z : E => c + ((1 - τ t) • (z - c) + τ t • h (z - c)))
        ((1 - τ t) • ContinuousLinearMap.id ℝ E + τ t • L) c := by
      have h1 : HasFDerivAt (fun z : E => z - c) (ContinuousLinearMap.id ℝ E) c :=
        (hasFDerivAt_id c).sub_const c
      have h3 : HasFDerivAt (fun z : E => h (z - c)) L c :=
        (HasFDerivAt.comp (f := fun z : E => z - c) (g := h) c (by rwa [sub_self]) h1).congr_fderiv
          (ContinuousLinearMap.comp_id L)
      exact ((h1.const_smul (1 - τ t)).add (h3.const_smul (τ t))).const_add c
    refine ⟨(ψ t).continuous.continuousAt, (hd.congr_of_eventuallyEq ?_).hasFDerivWithinAt⟩
    have hz : Tendsto (fun z : E => z - c) (𝓝 c) (𝓝 0) := by
      have h1 := (continuous_sub_right c).tendsto c
      rwa [sub_self] at h1
    have hin : Tendsto (fun z : E => c + ((1 - τ t) • (z - c) + τ t • h (z - c))) (𝓝 c) (𝓝 c) := by
      have h1 := hd.continuousAt.tendsto
      rwa [sub_self, hh0, smul_zero, smul_zero, add_zero, add_zero] at h1
    filter_upwards [hz.eventually hψq, hin.eventually_mem htarget] with z hz hzt
    have h1 := hz t
    rw [show q (z - c) = e.symm z from congrArg e.symm (add_sub_cancel c z)] at h1
    show extChartAt I (ψ t p) (ψ t (e.symm z)) = _
    rw [hfix, h1]
    exact e.right_inv hzt

end Manifold

end
