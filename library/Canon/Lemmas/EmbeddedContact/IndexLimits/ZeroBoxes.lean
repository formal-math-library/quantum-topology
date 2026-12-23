/-
The zeros of a section along curves that converge to a current.
-/
import Canon.Lemmas.EmbeddedContact.Index.ChernExists
import Canon.Lemmas.EmbeddedContact.Index.FrameChange
import Canon.Lemmas.EmbeddedContact.IndexLimits.DiscCount
import Canon.Lemmas.EmbeddedContact.IndexLimits.ZeroDisc
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Official
import Canon.Lemmas.EmbeddedContact.WeightedCurve.SimplePoints
import Canon.Lemmas.Manifold.TangentExtension

/-!
# Zeros of a section along a limit of curves

If the zeros of a section of the contact planes along a current are transverse and lie at simple
points, then curves near the current have as many zeros near them, with multiplicities.

## Main results

* `EmbeddedContact.IsFramedSurface.exists_hasRelativeChernNumber`: the relative Chern number for a
  section with transverse zeros.
* `EmbeddedContact.IsResolution.exists_boxes`: the zeros along curves near a current.
-/

open Filter Function Manifold3 Metric Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x}

/-- **The relative Chern number** for a section with transverse zeros along the surface. -/
theorem IsFramedSurface.exists_hasRelativeChernNumber (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) {u : Parametrisation M} (hu : IsFramedSurface α ψ u)
    (hs : ∀ z ∈ u.interior, ψ (u.map z).2 = 0 →
      zeroSign α (fun z => (u.map z).2) (fun z => ψ (u.map z).2) z ≠ 0) :
    ∃ F : Finset u.Domain, (∀ z, z ∈ F ↔ z ∈ u.interior ∧ ψ (u.map z).2 = 0) ∧
      HasRelativeChernNumber α ψ u
        (∑ z ∈ F, zeroSign α (fun z => (u.map z).2) (fun z => ψ (u.map z).2) z) := by
  have hK := hu.isCompact_zeros hα hψ.continuous
  obtain ⟨_, _, _, hus, -⟩ := id hu
  have h1 : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨(u.map z).2, ψ (u.map z).2⟩ : TangentBundle (𝓡 3) M)) u.interior :=
    hψ.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hus)
  have h2 : {z | ψ (u.map z).2 ≠ 0} ∈ codiscreteWithin {z ∈ u.interior | ψ (u.map z).2 = 0} := by
    refine mem_codiscreteWithin.2 fun z hz => disjoint_principal_right.2 ?_
    filter_upwards [eventually_ne_zero_of_zeroSign_ne_zero hα hJ (f := fun z => (u.map z).2)
      (s := fun z => ψ (u.map z).2) ((u.isOpen_interior.eventually_mem hz.1).mono fun z' hz' =>
        h1.contMDiffAt (u.isOpen_interior.mem_nhds hz')) hz.2 (hs z hz.1 hz.2)] with z' h h'
    exact h h'.1.2
  have h3 := (hK.finite_sdiff_of_mem_codiscreteWithin h2).subset
    fun z (hz : z ∈ {z ∈ u.interior | ψ (u.map z).2 = 0}) => ⟨hz, fun h => h hz.2⟩
  refine ⟨h3.toFinset, fun z => h3.mem_toFinset, hu, fun z => ψ (u.map z).2, ∅, isCompact_empty,
    empty_subset _, h1, fun z _ => hψα _, fun _ _ => rfl, h3.toFinset, h3.coe_toFinset,
    fun z hz => ?_, rfl⟩
  exact hs z (h3.mem_toFinset.1 hz).1 (h3.mem_toFinset.1 hz).2

variable [CompactSpace M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {p m : Set M →₀ ℕ}
  {𝒞 : Set (ℝ × M) →₀ ℕ} {v : ↥𝒞.support → Parametrisation M} {Z : ℕ → Set (ℝ × M)}
  {c : ℕ → (ℂ → ℝ × M) → ℤ} {a : ℕ → ℝ} {K : ℕ → Type*} [∀ n, Fintype (K n)]
  {u : ∀ n, K n → Parametrisation M} {d : ∀ n, K n → ℕ}

/-- The zeros of a section along curves near a zero along their limit. -/
theorem IsResolution.exists_box (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0)
    (hv : IsResolution α (complexStructure α J) p m 𝒞 v) (hψv : ∀ k, IsFramedSurface α ψ (v k))
    (h : TendstoCurve α (complexStructure α J) univ Z c a (currentWeight 𝒞))
    (hZ : ∀ n k, (u n k).image ⊆ Z n) (hc : ∀ n, CountsDiscs α (u n) (d n) (c n)) {q : ℝ × M}
    (hq : ψ q.2 = 0) {r : Σ k, (v k).Domain} (hr : r ∈ fibre v q)
    (hs : zeroSign α (fun z => ((v r.1).map z).2) (fun z => ψ ((v r.1).map z).2) r.2 ≠ 0)
    {O : Set (ℝ × M)} (hO : O ∈ 𝓝 q) (hOq : ∀ q' ∈ O, ψ q'.2 = 0 → ∀ r' ∈ fibre v q', r' = r) :
    ∃ B : Set (ℝ × M), IsOpen B ∧ q ∈ B ∧ B ⊆ O ∧ ∀ᶠ n in atTop,
      (∀ k, IsFramedSurface α ψ (u n k)) → ∃ y : K n → ℤ, (∀ k, HasZeroCount α ψ (u n k)
        {z ∈ (u n k).interior | raise (-a n) ((u n k).map z) ∈ B} (y k)) ∧
      ∑ k, d n k * y k = 𝒞 (r.1 : Set (ℝ × M)) *
        zeroSign α (fun z => ((v r.1).map z).2) (fun z => ψ ((v r.1).map z).2) r.2 := by
  obtain ⟨W, hW, hWq, hWO⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.2 hO)
  have hWO := hWO.trans interior_subset
  obtain ⟨hri, rfl⟩ := hr
  obtain ⟨B, D, hB, hqB, hBW, hD, hD0, hDi, hDW, hDs, hDB⟩ := exists_disc_of_zeroSign_ne_zero hα hJ
    he hψ hψα ((isStableStructure_of_isContactForm hα hJ).isTamedCurve_iff.1 (hv.isTamedCurve r.1))
    hri hq hs (mem_interior_iff_mem_nhds.1 hWq)
  -- the only zero in `W` along the limit
  have hWr : ∀ q' ∈ W, ψ q'.2 = 0 → currentWeight 𝒞 q' ≠ 0 → q' = (v r.1).map r.2 := by
    intro q' hq' h0 h1
    obtain ⟨r', hr'⟩ := hv.currentWeight_ne_zero_iff.1 h1
    obtain rfl := hOq q' (hWO hq') h0 r' hr'
    exact hr'.2.symm
  refine ⟨B, hB, hqB, hBW.trans hWO, ?_⟩
  have h1 : ∀ᶠ n in atTop, c n (fun z => raise (a n) (D z)) = 𝒞 (r.1 : Set (ℝ × M)) *
      zeroSign α (fun z => ((v r.1).map z).2) (fun z => ψ ((v r.1).map z).2) r.2 := by
    rw [← hDs, intersectionSign_comm hD0.symm]
    refine hv.eventually_eq hα hψv h hD (r := r) ⟨hri, hD0.symm⟩ (fun z hz r' hr' => ?_) ?_
    · have h1 := hDW (mem_closedBall_zero_iff.2 hz)
      obtain rfl := hOq _ (hWO h1.1) h1.2 r' hr'
      exact ⟨hDi (mem_closedBall_zero_iff.2 hz) (mem_closedBall_self zero_le_one)
        (hr'.2.symm.trans hD0.symm), rfl⟩
    · rwa [← intersectionSign_comm hD0.symm, hDs]
  have hψc : IsClosed {q : ℝ × M | ψ q.2 = 0} := isOpen_compl_iff.1
    (Manifold.isOpen_setOf_tangent_ne_zero (p := Prod.snd) (hψ.continuous.comp continuous_snd))
  have h2 : ∀ᶠ n in atTop, ∀ q' ∈ (W ∩ {q | ψ q.2 = 0}) \ B, raise (a n) q' ∉ Z n :=
    h.eventually_notMem _ ((hW.inter_right hψc).diff hB) (subset_univ _) fun q' hq' => by
      by_contra h2
      exact hq'.2 (hWr q' hq'.1.1 hq'.1.2 h2 ▸ hqB)
  have h3 : ∀ᶠ n in atTop, ∀ q' ∈ D '' sphere 0 1, raise (a n) q' ∉ Z n := by
    refine h.eventually_notMem _ ((isCompact_sphere 0 1).image hD.continuous) (subset_univ _) ?_
    rintro _ ⟨z, hz, rfl⟩
    by_contra h3
    have h4 := hDW (sphere_subset_closedBall hz)
    obtain rfl := hDi (sphere_subset_closedBall hz) (mem_closedBall_self zero_le_one)
      ((hWr _ h4.1 h4.2 h3).trans hD0.symm)
    simp at hz
  have hraise (s : ℝ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (raise s : ℝ × M → ℝ × M) := by
    have h4 : ContDiff ℝ ∞ fun t : ℝ => t + s := contDiff_id.add contDiff_const
    have h5 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => p.1 + s :=
      h4.contMDiff.comp contMDiff_fst
    exact h5.prodMk contMDiff_snd
  filter_upwards [h1, h2, h3] with n h1 h2 h3 hu
  have hDn : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun z => raise (a n) (D z) :=
    (hraise (a n)).comp hD
  have h4 (k : K n) (z : ℂ) (hz : ‖z‖ = 1) : raise (a n) (D z) ∉ (u n k).image := fun h4 =>
    h3 _ ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩ (hZ n k h4)
  obtain ⟨N, hN, h5⟩ := hc n _ hDn h4
  refine ⟨N, fun k => ?_, h5.symm.trans h1⟩
  obtain ⟨_, _, _, hus, -⟩ := id (hu k)
  have hI := (u n k).isOpen_interior
  have hr : ContinuousOn (fun z => raise (-a n) ((u n k).map z)) (u n k).interior :=
    (hraise (-a n)).continuous.comp_continuousOn hus.continuousOn
  have hO' := hr.isOpen_inter_preimage hI hB
  have h6 : {z ∈ {z ∈ (u n k).interior | raise (-a n) ((u n k).map z) ∈ B} |
      ψ ((u n k).map z).2 = 0} = {z ∈ (u n k).interior | ψ ((u n k).map z).2 = 0} ∩
        (fun z => raise (-a n) ((u n k).map z)) ⁻¹' W := by
    ext z
    refine ⟨fun h => ⟨⟨h.1.1, h.2⟩, hBW h.1.2⟩, fun h => ⟨⟨h.1.1, ?_⟩, h.1.2⟩⟩
    by_contra h6
    refine h2 _ ⟨⟨h.2, h.1.2⟩, h6⟩ (hZ n k ⟨z, h.1.1, ?_⟩)
    simp [raise]
  refine hDB (a n) (u n k) _ (N k) (hu k) hO' inter_subset_left ?_ (fun z hz _ => hz.2)
    ((hN k).restrict (hO'.prod isOpen_ball) (hI.prod isOpen_ball) (prod_mono_left inter_subset_left)
      ((hus.continuousOn.comp continuousOn_fst fun r hr => hr.1).prodMk
        (hDn.continuous.comp continuous_snd).continuousOn)
      ((hu k).isCompact_common_disc hα hDn.continuous (h4 k)) fun r hr h7 => ?_)
  · rw [h6]
    have hK := (hu k).isCompact_zeros hα hψ.continuous
    exact hK.of_isClosed_subset ((hr.mono (sep_subset _ _)).preimage_isClosed_of_isClosed
      hK.isClosed hW.isClosed) inter_subset_left
  · have h8 : raise (-a n) ((u n k).map r.1) = D r.2 := by simp [h7, raise]
    refine ⟨⟨hr.1, ?_⟩, hr.2⟩
    by_contra h9
    rw [h8] at h9
    exact h2 _ ⟨hDW (ball_subset_closedBall hr.2), h9⟩ (hZ n k ⟨r.1, hr.1, h7⟩)

/-- **The zeros of a section along curves** that converge to a current lie in small boxes about
those along the current, and there are as many of them. -/
theorem IsResolution.exists_boxes (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0)
    (hv : IsResolution α (complexStructure α J) p m 𝒞 v) (hψv : ∀ k, IsFramedSurface α ψ (v k))
    (hs : ∀ k, ∀ z ∈ (v k).interior, ψ ((v k).map z).2 = 0 →
      zeroSign α (fun z => ((v k).map z).2) (fun z => ψ ((v k).map z).2) z ≠ 0)
    (hψ1 : ∀ q : ℝ × M, ψ q.2 = 0 → (fibre v q).Subsingleton)
    (h : TendstoCurve α (complexStructure α J) univ Z c a (currentWeight 𝒞))
    (hZ : ∀ n k, (u n k).image ⊆ Z n) (hc : ∀ n, CountsDiscs α (u n) (d n) (c n))
    {x : ↥𝒞.support → ℤ} (hx : ∀ k, HasRelativeChernNumber α ψ (v k) (x k)) :
    ∃ (F : Finset (ℝ × M)) (B : ℝ × M → Set (ℝ × M)) (R : ℝ),
      (∀ q ∈ F, IsOpen (B q) ∧ ∀ p ∈ B q, |p.1| ≤ R) ∧ (F : Set (ℝ × M)).PairwiseDisjoint B ∧
      (∀ q : ℝ × M, (fibre v q).Nonempty → ψ q.2 = 0 → ∃ q' ∈ F, q ∈ B q') ∧
      ∀ᶠ n in atTop, (∀ k, IsFramedSurface α ψ (u n k)) → ∃ y : ℝ × M → K n → ℤ,
        (∀ q ∈ F, ∀ k, HasZeroCount α ψ (u n k)
          {z ∈ (u n k).interior | raise (-a n) ((u n k).map z) ∈ B q} (y q k)) ∧
        ∑ q ∈ F, ∑ k, d n k * y q k = ∑ k : ↥𝒞.support, 𝒞 (k : Set (ℝ × M)) * x k := by
  classical
  choose G hG hGx using fun k => (hψv k).exists_hasRelativeChernNumber hα hJ hψ hψα (hs k)
  -- the zeros along the current
  have h1 : {q : ℝ × M | (fibre v q).Nonempty ∧ ψ q.2 = 0}.Finite := by
    refine (finite_iUnion fun k => ((G k).finite_toSet.image (v k).map)).subset ?_
    rintro q ⟨⟨⟨k, z⟩, hz, rfl⟩, hq⟩
    exact mem_iUnion.2 ⟨k, z, (hG k z).2 ⟨hz, hq⟩, rfl⟩
  obtain ⟨F, hF⟩ := h1.exists_finset
  obtain ⟨O, hO, hOd⟩ := F.finite_toSet.t2_separation
  obtain ⟨R, hR⟩ := (F.finite_toSet.image fun q : ℝ × M => |q.1| + 1).bddAbove
  have h1 : ∀ q ∈ F, ∃ (S : Set (ℝ × M)) (σ : ℤ) (B : Set (ℝ × M)), IsOpen B ∧ q ∈ B ∧
      B ⊆ O q ∩ {p | |p.1| < |q.1| + 1} ∧ (∃ r ∈ fibre v q, S = (r.1 : Set (ℝ × M)) ∧
        σ = zeroSign α (fun z => ((v r.1).map z).2) (fun z => ψ ((v r.1).map z).2) r.2) ∧
      ∀ᶠ n in atTop, (∀ k, IsFramedSurface α ψ (u n k)) → ∃ y : K n → ℤ,
        (∀ k, HasZeroCount α ψ (u n k)
          {z ∈ (u n k).interior | raise (-a n) ((u n k).map z) ∈ B} (y k)) ∧
        ∑ k, d n k * y k = 𝒞 S * σ := by
    intro q hq
    obtain ⟨⟨r, hr⟩, hq0⟩ := (hF q).1 hq
    have hO' : O q ∩ {p | |p.1| < |q.1| + 1} ∈ 𝓝 q := inter_mem ((hO q).2.mem_nhds (hO q).1)
      ((isOpen_lt continuous_fst.abs continuous_const).mem_nhds (lt_add_one |q.1|))
    obtain ⟨B, hB, hqB, hBO, hBn⟩ := hv.exists_box hα hJ he hψ hψα hψv h hZ hc hq0 hr
      (hs r.1 r.2 hr.1 (hr.2.symm ▸ hq0)) hO' fun q' hq' h0 r' hr' => by
        have h1 : q' = q := by
          by_contra h1
          exact disjoint_left.1 (hOd ((hF q').2 ⟨⟨r', hr'⟩, h0⟩) hq h1) (hO q').1 hq'.1
        exact hψ1 q hq0 (h1 ▸ hr') hr
    exact ⟨_, _, B, hB, hqB, hBO, ⟨r, hr, rfl, rfl⟩, hBn⟩
  choose! S σ B hB hqB hBO hSσ hBn using h1
  refine ⟨F, B, R, fun q hq => ⟨hB q hq, fun p hp => (hBO q hq hp).2.le.trans
    (hR (mem_image_of_mem _ hq))⟩,
    hOd.mono_on fun q hq => (hBO q hq).trans inter_subset_left,
    fun q hq hq0 => ⟨q, (hF q).2 ⟨hq, hq0⟩, hqB q ((hF q).2 ⟨hq, hq0⟩)⟩, ?_⟩
  filter_upwards [(Finset.eventually_all F).2 hBn] with n hn hu
  choose! y hy hyd using fun q hq => hn q hq hu
  refine ⟨y, hy, (Finset.sum_congr rfl hyd).trans ?_⟩
  -- the zeros by components
  have h2 (k : ↥𝒞.support) : x k = ∑ q ∈ F with S q = k, σ q := by
    rw [(hx k).unique hα hJ (hGx k)]
    have h2 {z : (v k).Domain} (hz : z ∈ G k) : (v k).map z ∈ F ∧ S ((v k).map z) = k ∧
        zeroSign α (fun z => ((v k).map z).2) (fun z => ψ ((v k).map z).2) z =
          σ ((v k).map z) := by
      have hz := (hG k z).1 hz
      have h3 : ⟨k, z⟩ ∈ fibre v ((v k).map z) := ⟨hz.1, rfl⟩
      have h4 := (hF _).2 ⟨⟨_, h3⟩, hz.2⟩
      obtain ⟨r, hr, h5, h6⟩ := hSσ _ h4
      obtain rfl := hψ1 _ hz.2 hr h3
      exact ⟨h4, h5, h6.symm⟩
    refine Finset.sum_nbij (v k).map (fun z hz => Finset.mem_filter.2 ⟨(h2 hz).1, (h2 hz).2.1⟩)
      (fun z hz z' hz' hzz' => ?_) (fun q hq => ?_) fun z hz => (h2 hz).2.2
    · have h3 := hψ1 _ ((hG k z).1 hz).2 (show ⟨k, z⟩ ∈ fibre v ((v k).map z) from
        ⟨((hG k z).1 hz).1, rfl⟩) (show ⟨k, z'⟩ ∈ fibre v ((v k).map z) from
          ⟨((hG k z').1 hz').1, hzz'.symm⟩)
      exact eq_of_heq (Sigma.mk.inj h3).2
    · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hq
      obtain ⟨r, hr, h5, -⟩ := hSσ q h3
      obtain rfl : r.1 = k := Subtype.ext (h5.symm.trans h4)
      exact ⟨r.2, (hG _ _).2 ⟨hr.1, hr.2.symm ▸ ((hF q).1 h3).2⟩, hr.2⟩
  have h3 : ∀ q ∈ F, S q ∈ 𝒞.support := fun q hq => by
    obtain ⟨r, -, h5, -⟩ := hSσ q hq
    exact h5 ▸ r.1.2
  simp only [h2]
  rw [Finset.sum_coe_sort 𝒞.support fun S' => 𝒞 S' * ∑ q ∈ F with S q = S', σ q,
    ← Finset.sum_fiberwise_of_maps_to h3]
  refine Finset.sum_congr rfl fun S' _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.1 hq).2]

end EmbeddedContact
