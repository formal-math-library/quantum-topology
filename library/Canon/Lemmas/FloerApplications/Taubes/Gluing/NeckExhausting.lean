/-
Necks that become long.
-/
import Canon.Lemmas.FloerApplications.Taubes.Gluing.NeckSplitting

/-!
# Long necks

If the necks of a punctured surface become long, the places where functions are cut move away.

## Main result

* `FarFloer.Taubes.AreNecks.isExhausting`
-/

universe u

open Complex EmbeddedContact Filter Set
open FurtherProofs.InstantonKnot (IsExhausting)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

namespace TestSpace

variable {Y : Type*} [TopologicalSpace Y] {𝒳 : TestSpace Y}

/-- **Functions with disjoint supports**: the norm of the sum. -/
theorem norm_inFields_add_le (hd : ∀ f ∈ 𝒳.tests, ∀ x, f =ᶠ[𝓝 x] 0 → 𝒳.dbar f x = 0) {f g : 𝒳.tests}
    (h : ∀ x, f.1 =ᶠ[𝓝 x] 0 ∨ g.1 =ᶠ[𝓝 x] 0) {C : ℝ} (hf : ‖𝒳.inFields f‖ ≤ C)
    (hg : ‖𝒳.inFields g‖ ≤ C) : ‖𝒳.inFields f + 𝒳.inFields g‖ ≤ C := by
  have hC := (norm_nonneg _).trans hf
  rw [norm_le hC] at hf hg ⊢
  refine fun x => ⟨?_, ?_⟩
  · rcases h x with h1 | h1
    · have h2 : f.1 x + g.1 x = g.1 x := by rw [h1.self_of_nhds, Pi.zero_apply, zero_add]
      exact (congrArg norm h2).trans_le (hg x).1
    · have h2 : f.1 x + g.1 x = f.1 x := by rw [h1.self_of_nhds, Pi.zero_apply, add_zero]
      exact (congrArg norm h2).trans_le (hf x).1
  · rcases h x with h1 | h1
    · have h2 : 𝒳.dbar f x + 𝒳.dbar g x = 𝒳.dbar g x := by rw [hd f f.2 x h1, zero_add]
      exact (congrArg norm h2).trans_le (hg x).2
    · have h2 : 𝒳.dbar f x + 𝒳.dbar g x = 𝒳.dbar f x := by rw [hd g g.2 x h1, add_zero]
      exact (congrArg norm h2).trans_le (hf x).2

end TestSpace

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {κ : Type*} {e : κ → v.Domain} {K : κ → Set v.Domain}
  {H : κ → v.Domain → ℝ} {R : ℝ} {τ : κ → ℝ} {k : κ} {z : v.Domain}

namespace AreNecks

variable (hN : AreNecks σ l X e K H R) [Fintype κ] (hτ : ∀ k, 3 * R < τ k)
include hN hτ

/-- The cut-offs below the necks. -/
theorem neck_below (hz : z ∈ v.interior) (h : ∀ k, 3 * H k z ≤ τ k) :
    neckCos v H τ z = 1 ∧ ∀ k, neckSin v e H k (τ k) z = 0 := by
  have h0 (k : κ) : 0 < τ k := by linarith [hτ k, hN.pos]
  refine ⟨?_, fun k => ?_⟩
  · rw [neckCos, Finset.sum_eq_zero fun k _ => ?_, add_zero]
    rw [slowCos_of_le (h0 k) (h k), sub_self]
  · rw [neckSin_of_mem_interior hz, slowSin_of_le (h0 k) (h k)]

/-- The cut-offs above a neck. -/
theorem neck_above (hz : z ∈ v.interior) (h : 2 * τ k ≤ 3 * H k z) :
    neckCos v H τ z = 0 ∧ neckSin v e H k (τ k) z = 1 ∧
      ∀ j ≠ k, neckSin v e H j (τ j) z = 0 := by
  have h0 (k : κ) : 0 < τ k := by linarith [hτ k, hN.pos]
  have h1 (j : κ) (hj : j ≠ k) : 3 * H j z ≤ τ j := by
    have h2 : H j z ≤ R := not_lt.1 fun h3 => hj (hN.eq_of_lt hz h3 (by linarith [hτ k, hN.pos]))
    linarith [hτ j]
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · rw [neckCos, Finset.sum_eq_single k (fun j _ hj => by
      rw [slowCos_of_le (h0 j) (h1 j hj), sub_self]) fun h => (h (Finset.mem_univ k)).elim,
      slowCos_of_ge (h0 k) h, zero_sub, add_neg_cancel]
  · rw [neckSin_of_mem_interior hz, slowSin_of_ge (h0 k) h]
  · rw [neckSin_of_mem_interior hz, slowSin_of_le (h0 j) (h1 j hj)]

end AreNecks

namespace AreNecks

variable [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  (hX : IsSurfaceField v σ l X) (hN : AreNecks σ l X e K H R) [Fintype κ]
  (hτ : ∀ k, 3 * R < τ k) {q : ℝ × ℝ} {g : κ → ℝ × ℝ → ℂ}

/-- The factors of gluing off the punctures. -/
theorem cuts_glue_apply (hz : z ∈ v.interior) (k : κ) (c : ℂ) :
    ((hN.cuts hX hτ).glue k).m z c = neckSin v e H k (τ k) z * c ∧
      ((hN.cuts hX hτ).glue k).n z c = (tubeFactor X (e k) (chartAt ℂ (e k) (e k)) z)⁻¹ *
        neckSin v e H k (τ k) z * ((σ (e k) : ℤ) * c) :=
  ⟨((comp_motionTransfer_apply _ _ _ z c).1).trans (congrArg (· * c) (indicator_of_mem hz _)),
    (comp_motionTransfer_apply _ _ _ z c).2.1⟩

/-- The factors of cutting in the chart. -/
theorem cuts_cut_apply (h : annulus (chartAt ℂ (e k) (e k))
      ((endMotion (σ (e k)) (τ k) q).1 + (endMotion (σ (e k)) (τ k) q).2 * I) ∈
        (chartAt ℂ (e k)).target) (c : ℂ) :
    ((hN.cuts hX hτ).cut k).m q c = neckSin v e H k (τ k) (((hN.cuts hX hτ).cut k).map q) * c ∧
      ((hN.cuts hX hτ).cut k).n q c = (σ (e k) : ℤ) *
        (tubeFactor X (e k) (chartAt ℂ (e k) (e k)) (((hN.cuts hX hτ).cut k).map q) *
          neckSin v e H k (τ k) (((hN.cuts hX hτ).cut k).map q) * c) :=
  ⟨((motionTransfer_comp_apply _ _ _ q c).1).trans (congrArg (· * c) (tubeLift_of_mem h)),
    ((motionTransfer_comp_apply _ _ _ q c).2.1).trans
      (congrArg (fun a : ℂ => (σ (e k) : ℤ) * (a * c)) (tubeLift_of_mem h))⟩

/-- **Below the necks** cutting and gluing changes nothing. -/
theorem keep_glue (hz : z ∈ v.interior) (h : ∀ k, 3 * H k z ≤ τ k) (a : ℂ) (b : κ → ℂ) :
    (hN.cuts hX hτ).keep.m z ((hN.cuts hX hτ).keep.m z a +
        ∑ k, ((hN.cuts hX hτ).glue k).m z (b k)) = a ∧
      (hN.cuts hX hτ).keep.n z ((hN.cuts hX hτ).keep.n z a +
        ∑ k, ((hN.cuts hX hτ).glue k).n z (b k)) = a := by
  obtain ⟨h1, h2⟩ := hN.neck_below hτ hz h
  change (neckCos v H τ z : ℂ) * (neckCos v H τ z * a + _) = a ∧
    (neckCos v H τ z : ℂ) * (neckCos v H τ z * a + _) = a
  rw [h1, Finset.sum_eq_zero fun k _ => ?_, Finset.sum_eq_zero fun k _ => ?_]
  · simp
  · rw [(hN.cuts_glue_apply hX hτ hz k _).2, h2]
    simp
  · rw [(hN.cuts_glue_apply hX hτ hz k _).1, h2]
    simp

/-- **Above a neck** cutting and gluing changes nothing. -/
theorem cut_glue (hq : 2 * τ k ≤ 3 * (endMotion (σ (e k)) (τ k) q).1)
    (hg : ∀ s t (n : ℤ), g k (s, t + n) = g k (s, t)) (a : ℂ) :
    ((hN.cuts hX hτ).cut k).m q
        ((hN.cuts hX hτ).keep.m (((hN.cuts hX hτ).cut k).map q) a +
          ∑ j, ((hN.cuts hX hτ).glue j).m (((hN.cuts hX hτ).cut k).map q)
            (g j (((hN.cuts hX hτ).glue j).map (((hN.cuts hX hτ).cut k).map q)))) = g k q ∧
      ((hN.cuts hX hτ).cut k).n q
        ((hN.cuts hX hτ).keep.n (((hN.cuts hX hτ).cut k).map q) a +
          ∑ j, ((hN.cuts hX hτ).glue j).n (((hN.cuts hX hτ).cut k).map q)
            (g j (((hN.cuts hX hτ).glue j).map (((hN.cuts hX hτ).cut k).map q)))) = g k q := by
  obtain ⟨h1, h2, h3⟩ := hN.point k (q := endMotion (σ (e k)) (τ k) q) (by linarith [hτ k, hN.pos])
  obtain ⟨n1, n2, n3⟩ := hN.neck_above hτ h2 (h3.symm ▸ hq)
  obtain ⟨n, hn⟩ := exists_tubeCoordinate_tubePoint h1
  have h4 : ((hN.cuts hX hτ).glue k).map (((hN.cuts hX hτ).cut k).map q) =
      (q.1, q.2 + ((σ (e k) : ℤ) * n : ℤ)) :=
    (congrArg (endMotion (σ (e k)) (-((σ (e k) : ℤ) * τ k))) hn).trans (endMotion_neg_add _ _ q n)
  have h5 := hN.norm_tubeFactor (X := X) h2 (by rw [h3]; linarith [hτ k, hN.pos])
  have h6 : tubeFactor X (e k) (chartAt ℂ (e k) (e k)) (((hN.cuts hX hτ).cut k).map q) ≠ 0 :=
    norm_ne_zero_iff.1 (h5.trans_ne one_ne_zero)
  have h7 (b : κ → ℂ) : ∑ j, ((hN.cuts hX hτ).glue j).m (((hN.cuts hX hτ).cut k).map q) (b j) =
      ((hN.cuts hX hτ).glue k).m (((hN.cuts hX hτ).cut k).map q) (b k) ∧
      ∑ j, ((hN.cuts hX hτ).glue j).n (((hN.cuts hX hτ).cut k).map q) (b j) =
      ((hN.cuts hX hτ).glue k).n (((hN.cuts hX hτ).cut k).map q) (b k) := by
    refine ⟨Finset.sum_eq_single k (fun j _ hj => ?_) fun h => (h (Finset.mem_univ k)).elim,
      Finset.sum_eq_single k (fun j _ hj => ?_) fun h => (h (Finset.mem_univ k)).elim⟩
    · refine ((hN.cuts_glue_apply hX hτ h2 j _).1).trans ?_
      rw [n3 j hj, ofReal_zero, zero_mul]
    · refine ((hN.cuts_glue_apply hX hτ h2 j _).2).trans ?_
      rw [n3 j hj, ofReal_zero, mul_zero, zero_mul]
  replace h2 : ((hN.cuts hX hτ).cut k).map q ∈ v.interior := h2
  have h8 : (neckCos v H τ (((hN.cuts hX hτ).cut k).map q) : ℂ) * a = 0 := by
    rw [show neckCos v H τ (((hN.cuts hX hτ).cut k).map q) = 0 from n1, ofReal_zero, zero_mul]
  have h9 : (neckSin v e H k (τ k) (((hN.cuts hX hτ).cut k).map q) : ℂ) = 1 := by
    rw [show neckSin v e H k (τ k) (((hN.cuts hX hτ).cut k).map q) = 1 from n2, ofReal_one]
  rw [(h7 _).1, (h7 _).2, h4, hg, (hN.cuts_cut_apply hX hτ h1 _).1,
    (hN.cuts_cut_apply hX hτ h1 _).2, (hN.cuts_glue_apply hX hτ h2 k _).1,
    (hN.cuts_glue_apply hX hτ h2 k _).2, h9, mul_one, mul_one, one_mul, one_mul]
  refine ⟨(congrArg (· + g k q) h8).trans (zero_add _), ?_⟩
  refine (congrArg (fun b => ((σ (e k) : ℤ) : ℂ) * (_ * (b + _))) h8).trans ?_
  rw [zero_add, mul_inv_cancel_left₀ h6, units_mul_units_mul]

omit [Fintype κ] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
include hN in
/-- The heights are bounded where a test function does not vanish. -/
theorem exists_height_le [Finite κ] {f : v.Domain → ℂ} (hf : f ∈ surfaceTests v) :
    ∃ C, ∀ z, f =ᶠ[𝓝 z] 0 ∨ z ∈ v.interior ∧ ∀ k, H k z ≤ C := by
  have h1 : tsupport f ⊆ v.interior := fun z hz hp =>
    notMem_tsupport_iff_eventuallyEq.2 (hf.2 z hp) hz
  choose C hC using fun k => (isClosed_tsupport f).isCompact.exists_bound_of_continuousOn
    ((hN.contMDiffOn k).continuousOn.mono h1)
  obtain ⟨D, hD⟩ := (finite_range C).bddAbove
  refine ⟨D, fun z => ?_⟩
  by_cases hz : z ∈ tsupport f
  · exact .inr ⟨h1 hz, fun k => (le_abs_self _).trans ((hC k z hz).trans (hD ⟨k, rfl⟩))⟩
  · exact .inl (notMem_tsupport_iff_eventuallyEq.1 hz)

/-- Cutting and gluing does not change test functions far from the middle of the necks. -/
private theorem cutF_glueF_eq {f : (testSpace hX).tests} {g : κ → cylinderSpace.tests} {C D : ℝ}
    (hf : ∀ z, f.1 =ᶠ[𝓝 z] 0 ∨ z ∈ v.interior ∧ ∀ k, H k z ≤ C) (hC : ∀ k, 3 * C < τ k)
    (hg : ∀ k s t, D < |s| → (g k).1 (s, t) = 0) (hD : ∀ k, 3 * D < τ k) :
    (hN.cuts hX hτ).pieces.cutF ((hN.cuts hX hτ).pieces.glueF
      ((testSpace hX).inValues f, fun k => cylinderSpace.inValues (g k))) =
        ((testSpace hX).inValues f, fun k => cylinderSpace.inValues (g k)) := by
  have hR := hN.pos
  have hf0 {z : v.Domain} {k : κ} (h : τ k < 3 * H k z) : f.1 z = 0 := by
    rcases hf z with h1 | h1
    · exact h1.self_of_nhds
    · linarith [h1.2 k, hC k]
  have hper (k : κ) (s t : ℝ) (n : ℤ) : (g k).1 (s, t + n) = (g k).1 (s, t) := by
    simpa using ((g k).2.1.periodic s).int_mul n t
  have hmid {z : v.Domain} (hz : z ∈ v.interior) {k : κ} (h1 : τ k < 3 * H k z)
      (h2 : 3 * H k z < 2 * τ k) : (hN.cuts hX hτ).keep.n z (f.1 z) +
        ∑ j, ((hN.cuts hX hτ).glue j).n z ((g j).1 (((hN.cuts hX hτ).glue j).map z)) = 0 := by
    rw [hf0 h1, map_zero, zero_add]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [(hN.cuts_glue_apply hX hτ hz j _).2]
    by_cases hj : j = k
    · subst hj
      have h3 : (((hN.cuts hX hτ).glue j).map z).1 = (σ (e j) : ℤ) * (H j z - τ j) := by
        have h4 := (hN.far j hz (by linarith [hτ j])).2.1
        change (σ (e j) : ℤ) * (tubeCoordinate (e j) (chartAt ℂ (e j) (e j)) z).1 +
          -((σ (e j) : ℤ) * τ j) = _
        rw [h4]
        ring
      have h4 : D < |(((hN.cuts hX hτ).glue j).map z).1| := by
        have h5 : |((σ (e j) : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (σ (e j)) with h | h <;> simp [h]
        rw [h3, abs_mul, h5, one_mul, abs_sub_comm]
        exact lt_of_lt_of_le (by linarith [hD j]) (le_abs_self _)
      rw [hg j _ _ h4, mul_zero, mul_zero]
    · have h3 : H j z ≤ R := not_lt.1 fun h3 => hj (hN.eq_of_lt hz h3 (by linarith [hτ k]))
      rw [neckSin_of_mem_interior hz, slowSin_of_le (by linarith [hτ j]) (by linarith [hτ j]),
        ofReal_zero, mul_zero, zero_mul]
  refine Prod.ext (Subtype.ext (BoundedMap.ext fun z => ?_))
    (funext fun k => Subtype.ext (BoundedMap.ext fun q => ?_))
  · refine ((hN.cuts hX hτ).cutF_glueF_apply f g).1 z |>.trans ?_
    by_cases hz : z ∈ v.punctures
    · have h1 : f.1 z = 0 := (f.2.2 z hz).self_of_nhds
      have h2 : ∑ j, ((hN.cuts hX hτ).glue j).n z ((g j).1 (((hN.cuts hX hτ).glue j).map z)) = 0 :=
        Finset.sum_eq_zero fun j _ => (comp_motionTransfer_apply _ _ _ z _).2.1.trans
          (((hN.glue_eq_zero_or hX (hτ j) j z).resolve_right fun h => h.1 hz) _).2.1
      refine (congrArg ((hN.cuts hX hτ).keep.n z) ?_).trans ((map_zero _).trans h1.symm)
      exact (congrArg₂ (· + ·) ((congrArg _ h1).trans (map_zero _)) h2).trans (add_zero 0)
    by_cases h : ∀ k, 3 * H k z ≤ τ k
    · exact (hN.keep_glue hX hτ hz h _ _).2
    · obtain ⟨k, hk⟩ := not_forall.1 h
      rw [not_le] at hk
      refine Eq.trans ?_ (hf0 hk).symm
      by_cases h1 : 2 * τ k ≤ 3 * H k z
      · change (neckCos v H τ z : ℂ) * _ = 0
        rw [(hN.neck_above hτ hz h1).1, ofReal_zero, zero_mul]
      · exact (congrArg ((hN.cuts hX hτ).keep.n z) (hmid hz hk (not_le.1 h1))).trans (map_zero _)
  · refine ((hN.cuts hX hτ).cutF_glueF_apply f g).2 k q |>.trans ?_
    by_cases hq : 2 * τ k ≤ 3 * (endMotion (σ (e k)) (τ k) q).1
    · exact (hN.cut_glue hX hτ (g := fun k => (g k).1) hq (hper k) _).2
    · have h1 : (g k).1 q = 0 := by
        refine hg k q.1 q.2 ?_
        have h2 : -q.1 ≤ |q.1| ∧ q.1 ≤ |q.1| := ⟨neg_le_abs _, le_abs_self _⟩
        have h3 : ¬2 * τ k ≤ 3 * ((σ (e k) : ℤ) * q.1 + τ k) := hq
        rcases Int.units_eq_one_or (σ (e k)) with h | h <;> rw [h] at h3 <;> norm_num at h3 <;>
          linarith [hD k]
      refine Eq.trans ?_ h1.symm
      rcases hN.cut_eq_zero_or hX (hτ k) k (endMotion (σ (e k)) (τ k) q) with h | ⟨h2, h3, h4⟩
      · refine (motionTransfer_comp_apply _ _ _ q _).2.1.trans ?_
        rw [(h _).2.1, mul_zero]
      · have h5 : H k (((hN.cuts hX hτ).cut k).map q) = (endMotion (σ (e k)) (τ k) q).1 := by
          obtain ⟨n, hn⟩ := exists_tubeCoordinate_tubePoint h2
          have h5 := congrArg Prod.fst hn
          exact ((hN.far k h3 h4).2.1).symm.trans h5
        by_cases h6 : τ k < 3 * H k (((hN.cuts hX hτ).cut k).map q)
        · exact (congrArg (((hN.cuts hX hτ).cut k).n q)
            (hmid h3 h6 (h5.symm ▸ not_le.1 hq))).trans (map_zero _)
        · refine ((hN.cuts_cut_apply hX hτ h2 _).2).trans ?_
          have h7 : neckSin v e H k (τ k) (((hN.cuts hX hτ).cut k).map q) = 0 :=
            (neckSin_of_mem_interior h3).trans
              (slowSin_of_le (by linarith [hτ k]) (not_lt.1 h6))
          rw [h7, ofReal_zero, mul_zero, zero_mul, mul_zero]

/-- **Long necks**: the places of the cuts move away. -/
theorem isExhausting {ι : Type*} {l' : Filter ι} {τ : ι → κ → ℝ} (hτ : ∀ i k, 3 * R < τ i k)
    (hl : ∀ k, Tendsto (fun i => τ i k) l' atTop) :
    IsExhausting l' fun i => (hN.cuts hX (hτ i)).pieces := by
  obtain ⟨C, hC⟩ := hN.exists_isBoundedBy hX
  refine isExhausting_of_humps (.of_forall fun i => hC (hτ i))
    (𝒯 := (LinearMap.range (testSpace hX).inFields).prod
      (Submodule.pi univ fun _ => LinearMap.range cylinderSpace.inFields)) ?_
    (𝒮 := range (testSpace hX).inValues ×ˢ univ.pi fun _ => range cylinderSpace.inValues) ?_
    (fun w hw => ?_) fun w hw => ?_
  · exact (TestSpace.denseRange_graph (𝒳 := testSpace hX)).prod
      (dense_pi univ fun _ _ => TestSpace.denseRange_graph)
  · exact (TestSpace.denseRange_value (𝒳 := testSpace hX)).prod
      (dense_pi univ fun _ _ => TestSpace.denseRange_value)
  · obtain ⟨w₁, w₂⟩ := w
    obtain ⟨⟨f, rfl⟩, hg⟩ := hw
    choose g hg using fun k => hg k (mem_univ k)
    obtain rfl : (fun k => cylinderSpace.inValues (g k)) = w₂ := funext hg
    obtain ⟨C, hC⟩ := hN.exists_height_le f.2
    choose D hD using fun k => (g k).2.2
    obtain ⟨D', hD'⟩ := (finite_range D).bddAbove
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_all.2 fun k => (hl k).eventually_gt_atTop (3 * C),
      eventually_all.2 fun k => (hl k).eventually_gt_atTop (3 * D')] with i h1 h2
    exact (hN.cutF_glueF_eq hX (hτ i) hC h1 (fun k s t h => hD k s t ((hD' ⟨k, rfl⟩).trans_lt h))
      h2).symm
  · obtain ⟨w₁, w₂⟩ := w
    obtain ⟨⟨f, rfl⟩, hg⟩ := hw
    choose g hg using fun k => hg k (mem_univ k)
    obtain rfl : (fun k => cylinderSpace.inFields (g k)) = w₂ := funext hg
    obtain ⟨C, hC⟩ := hN.exists_height_le f.2
    choose D hD using fun k => (g k).2.2
    obtain ⟨D', hD'⟩ := (finite_range D).bddAbove
    filter_upwards [eventually_all.2 fun k => (hl k).eventually_gt_atTop (3 * C),
      eventually_all.2 fun k => (hl k).eventually_gt_atTop (3 * D')] with i h1 h2
    rintro ⟨v₁, v₂⟩ ⟨⟨f', rfl⟩, hg'⟩
    choose g' hg' using fun k => hg' k (mem_univ k)
    obtain rfl : (fun k => cylinderSpace.inFields (g' k)) = v₂ := funext hg'
    obtain ⟨f'', g'', h3, h4, h5⟩ := (hN.cuts hX (hτ i)).exists_cut_glue f' g'
    rw [h3]
    refine ⟨⟨⟨f'', rfl⟩, fun k _ => ⟨g'' k, rfl⟩⟩, ?_⟩
    set w : (testSpace hX).fields × (κ → cylinderSpace.fields) :=
      ((testSpace hX).inFields f, fun k => cylinderSpace.inFields (g k))
    set u : (testSpace hX).fields × (κ → cylinderSpace.fields) :=
      ((testSpace hX).inFields f', fun k => cylinderSpace.inFields (g' k)) -
        ((testSpace hX).inFields f'', fun k => cylinderSpace.inFields (g'' k))
    refine norm_prod_le_iff.2 ⟨?_, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_⟩
    · have h6 : (w + u).1 = (testSpace hX).inFields f + (testSpace hX).inFields (f' - f'') :=
        congrArg ((testSpace hX).inFields f + ·) (map_sub _ _ _).symm
      refine (congrArg norm h6).trans_le (TestSpace.norm_inFields_add_le (fun g _ z hg =>
        surfaceOperator_eq_zero fun _ => hg) (fun z => ?_) ((norm_fst_le w).trans (le_max_left _ _))
          ?_)
      · refine (hC z).imp_right fun ⟨hz, hz'⟩ => ?_
        have h7 : ∀ᶠ y in 𝓝 z, ∀ k, H k y < τ i k / 3 := eventually_all.2 fun k =>
          ((hN.contMDiffOn k).continuousOn.continuousAt
            (isOpen_punctured.mem_nhds hz)).eventually_lt_const ((hz' k).trans_lt (by
              linarith [h1 k]))
        filter_upwards [h7, isOpen_punctured.mem_nhds hz] with y hy hi
        have h8 : f''.1 y = f'.1 y := (h4 y).trans
          (hN.keep_glue hX (hτ i) hi (fun k => by linarith [hy k]) _ _).1
        exact sub_eq_zero.2 h8.symm
      · rw [map_sub]
        exact (norm_fst_le u).trans (le_max_right _ _)
    · have h6 : (w + u).2 k = cylinderSpace.inFields (g k) +
          cylinderSpace.inFields (g' k - g'' k) :=
        congrArg (cylinderSpace.inFields (g k) + ·) (map_sub _ _ _).symm
      refine (congrArg norm h6).trans_le (TestSpace.norm_inFields_add_le (fun g _ q hg => ?_)
        (fun q => ?_) (((norm_le_pi_norm w.2 k).trans (norm_snd_le w)).trans (le_max_left _ _)) ?_)
      · have h7 : dbarField (fun _ _ => 0) q.1 q.2 = 0 := by
          simp [dbarField, timeDerivative, circleDerivative]
        exact (dbarField_congr (f := fun s t => g (s, t)) (g := fun _ _ => 0) hg).trans h7
      · by_cases h : D' < |q.1|
        · refine .inl ?_
          filter_upwards [(continuous_fst.abs.tendsto q).eventually_const_lt h] with y hy
          exact hD k y.1 y.2 ((hD' ⟨k, rfl⟩).trans_lt hy)
        · refine .inr ?_
          have h8 : 2 * τ i k < 3 * (endMotion (σ (e k)) (τ i k) q).1 := by
            have h9 : -q.1 ≤ |q.1| ∧ q.1 ≤ |q.1| ∧ -|q.1| ≤ q.1 :=
              ⟨neg_le_abs _, le_abs_self _, neg_abs_le _⟩
            change 2 * τ i k < 3 * ((σ (e k) : ℤ) * q.1 + τ i k)
            rcases Int.units_eq_one_or (σ (e k)) with h | h <;> rw [h] <;> norm_num <;>
              linarith [h2 k]
          have h9 : Continuous fun q => 3 * (endMotion (σ (e k)) (τ i k) q).1 :=
            continuous_const.mul ((continuous_const.mul continuous_fst).add continuous_const)
          filter_upwards [(h9.tendsto q).eventually_const_lt h8] with y hy
          have h10 : (g'' k).1 y = (g' k).1 y := (h5 k y).trans
            (hN.cut_glue hX (hτ i) (g := fun k => (g' k).1) hy.le (fun s t n => by
              simpa using ((g' k).2.1.periodic s).int_mul n t) _).1
          exact sub_eq_zero.2 h10.symm
      · rw [map_sub]
        exact ((norm_le_pi_norm u.2 k).trans (norm_snd_le u)).trans (le_max_right _ _)

end AreNecks

end FarFloer.Taubes
