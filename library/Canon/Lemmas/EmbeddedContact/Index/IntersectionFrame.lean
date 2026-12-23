/-
The relative intersection number in another frame.
-/
import Canon.Lemmas.EmbeddedContact.Index.EndPair
import Canon.Lemmas.EmbeddedContact.Index.FrameChange

/-!
# Relative intersection numbers in two frames

The relative intersection number of two surfaces is their intersection number after the second one
has been moved in the direction of the frame for a short time.  A surface that is moved in the
direction of another frame near its punctures has more intersections, all of them there.

## Main results

* `EmbeddedContact.HasRelativeIntersection.exists_isMotion`: the relative intersection number from a
  motion.
* `EmbeddedContact.eq_add_sum_of_pairs`: the intersection numbers after two motions.
* `EmbeddedContact.IsMotion.eventually_eq_add`: the intersection numbers after short motions in the
  directions of two frames.
* `EmbeddedContact.HasRelativeIntersection.eq_add`: the relative intersection numbers in two frames
  differ by the turns of one of them in the other along the common orbits at the ends.
-/

open Filter Function Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {ψ ψ' : (x : M) → TangentSpace (𝓡 3) x} {u v : Parametrisation M}

/-- The relative intersection number is the number of intersections of one surface with the other
one, moved for a short time. -/
theorem HasRelativeIntersection.exists_isMotion [T2Space M] (hα : IsContactForm o α) {q : ℤ}
    (h : HasRelativeIntersection α ψ u v q) : ∃ P, IsMotion P ψ ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      HasIntersectionNumber α (u.interior ×ˢ v.interior) u.map (v.moved (P ε)) q := by
  obtain ⟨hu, hv, P, hP, hP0, hPd, hev⟩ := h
  have hM : IsMotion P ψ := ⟨hP, hP0, hPd⟩
  obtain ⟨σ, C, hC⟩ := hu.exists_ends hα
  obtain ⟨σ', C', hC'⟩ := hv.exists_ends hα
  obtain ⟨hu1, hu2, hu3, hus, -⟩ := id hu
  obtain ⟨hv1, hv2, hv3, hvs, -⟩ := id hv
  refine ⟨P, hM, ?_⟩
  filter_upwards [hev, (Finset.eventually_all u.punctures).2 fun p hp =>
    (Finset.eventually_all v.punctures).2 fun p' hp' =>
      hM.eventually_notMem hα (hC p hp).2.1 (hC' p' hp').2.1 (hC' p' hp').2.2] with ε hε hd
  obtain ⟨g, S, hg, hS, hS0, rfl⟩ := hε
  exact hg.hasIntersectionNumber (fun p hp => (hC p hp).1) (fun p hp => (hC' p hp).1) hus
    (hP.continuous.comp (f := fun x : M => (ε, x)) (by fun_prop))
    (fun p hp p' hp' _ => hd p hp p' hp') hS hS0

variable {σ : u.Domain → ℤˣ} {C : u.Domain → Set M} {σ' : v.Domain → ℤˣ} {C' : v.Domain → Set M}

/-- **Two motions**: the intersection numbers of one surface with the other one, moved in two ways,
differ by the intersections near the punctures of a surface that is moved in the second way near its
punctures and in the first way farther away. -/
theorem eq_add_sum_of_pairs [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℂ) ω u.Domain]
    [CompactSpace u.Domain] [T2Space u.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] [CompactSpace v.Domain]
    [T2Space v.Domain] (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hu : ContinuousOn u.map u.interior) (hv : ContinuousOn v.map v.interior)
    (hC : ∀ p ∈ u.punctures, TendsToEnd (fun _ => u.map) p (σ p) (C p) ∧ IsCompact (C p))
    (hC' : ∀ p ∈ v.punctures, TendsToEnd (fun _ => v.map) p (σ' p) (C' p) ∧ IsCompact (C' p))
    {P P' : ℝ → M → M} (hP : IsMotion P ψ) (hP' : IsMotion P' ψ') {ε : ℝ} {q q' : ℤ}
    (hd : ∀ p ∈ u.punctures, ∀ p' ∈ v.punctures, σ p = σ' p' → ∀ x ∈ C' p', P ε x ∉ C p)
    (hd' : ∀ p ∈ u.punctures, ∀ p' ∈ v.punctures, σ p = σ' p' → ∀ x ∈ C' p', P' ε x ∉ C p)
    (hq : HasIntersectionNumber α (u.interior ×ˢ v.interior) u.map (v.moved (P ε)) q)
    (hq' : HasIntersectionNumber α (u.interior ×ˢ v.interior) u.map (v.moved (P' ε)) q')
    {c : u.Domain → v.Domain → ℤ} (hc : ∀ p ∈ u.punctures, ∀ p' ∈ v.punctures,
      ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ᶠ R' in 𝓝[>] (0 : ℝ),
      (∀ z ∈ puncturedDisc p R, ∀ w ∈ puncturedDisc p' R', u.map z ≠ v.moved (P ε) w) ∧
      ∀ μ : v.Domain → ℝ, Continuous μ → (∀ w, μ w ∈ Icc (0 : ℝ) 1) →
        (∀ w ∈ puncturedDisc p' R', 1 / 2 ≤ ‖discCoordinate p' R' w‖ → μ w = 0) →
        (∀ᶠ w in 𝓝 p', μ w = 1) →
        HasIntersectionNumber α (puncturedDisc p R ×ˢ puncturedDisc p' R') u.map
          (fun w => ((v.map w).1, changedMotion P P' ε (μ w) (v.map w).2)) (c p p')) :
    q' = q + ∑ p ∈ u.punctures, ∑ p' ∈ v.punctures, c p p' := by
  -- discs round the punctures of the first surface
  obtain ⟨R, ⟨⟨hR, hRd⟩, hRu⟩, hR0⟩ := ((((Finset.eventually_all u.punctures).2 fun p hp =>
    (Finset.eventually_all v.punctures).2 fun p' hp' => hc p hp p' hp').and
      (eventually_pairwiseDisjoint_puncturedDisc u.punctures)).and
        ((Finset.eventually_all u.punctures).2 fun p _ => eventually_forall_puncturedDisc
          (nhdsNE_le_cofinite p u.punctures.finite_toSet.compl_mem_cofinite))).and
            self_mem_nhdsWithin |>.exists
  obtain ⟨H, hH⟩ := exists_forall_le_of_notMem_puncturedDisc (A := u.punctures) hR0
    (f := fun z => |(u.map z).1|) (continuous_fst.abs.comp_continuousOn hu)
  -- discs round those of the second one
  have hR' := (Finset.eventually_all u.punctures).2 fun p hp =>
    (Finset.eventually_all v.punctures).2 fun p' hp' => hR p hp p' hp'
  have hvH : ∀ᶠ R' in 𝓝[>] (0 : ℝ), ∀ p' ∈ v.punctures, ∀ w ∈ puncturedDisc p' R',
      w ∉ v.punctures ∧ H < |(v.map w).1| := by
    refine (Finset.eventually_all v.punctures).2 fun p' hp' => eventually_forall_puncturedDisc ?_
    filter_upwards [nhdsNE_le_cofinite p' v.punctures.finite_toSet.compl_mem_cofinite,
      (hC' p' hp').1.height H] with w h1 h2
    refine ⟨h1, (h2 0 (left_mem_Icc.2 zero_le_one)).trans_le ?_⟩
    rcases Int.units_eq_one_or (σ' p') with h4 | h4 <;> simp [h4, le_abs_self, neg_le_abs]
  obtain ⟨R', ⟨⟨⟨hR1, hR2, hvH⟩, hRd'⟩, hRF⟩, hR0'⟩ := ((((hR'.and
    ((tendsto_two_mul.eventually hR').and (tendsto_two_mul.eventually hvH))).and
      (tendsto_two_mul.eventually (eventually_pairwiseDisjoint_puncturedDisc v.punctures))).and
        ((Finset.eventually_all v.punctures).2 fun p' _ => eventually_isClosed_disc p')).and
          self_mem_nhdsWithin).exists
  -- the function that changes the motion
  have hR0'' : 0 < R' := hR0'
  let F : Set v.Domain := ⋃ p' ∈ v.punctures,
    {w | w ∈ (chartAt ℂ p').source ∧ ‖chartAt ℂ p' w - chartAt ℂ p' p'‖ ≤ R'}
  let T : Set v.Domain := interior (⋃ p' ∈ v.punctures, insert p' (puncturedDisc p' (R' / 2)))
  have hT {w : v.Domain} (hw : w ∈ T) (hwv : w ∉ v.punctures) :
      ∃ p' ∈ v.punctures, w ∈ puncturedDisc p' (R' / 2) := by
    obtain ⟨p', hp', rfl | h⟩ := mem_iUnion₂.1 (interior_subset hw)
    exacts [absurd hp' hwv, ⟨p', hp', h⟩]
  obtain ⟨V, hV, hAV, hVT⟩ := normal_exists_closure_subset v.punctures.finite_toSet.isClosed
    (t := T) isOpen_interior fun p' hp' => mem_interior_iff_mem_nhds.2 (mem_of_superset
      (insert_mem_nhds_iff.2 (eventually_mem_puncturedDisc p' (half_pos hR0'')))
        (subset_biUnion_of_mem (u := fun p' => insert p' (puncturedDisc p' (R' / 2))) hp'))
  obtain ⟨μ, hμ0, hμ1, hμI⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl isClosed_closure (disjoint_compl_left_iff_subset.2 hVT)
  have hμp {p' : v.Domain} (hp' : p' ∈ v.punctures) : ∀ᶠ w in 𝓝 p', μ w = 1 := by
    filter_upwards [hV.mem_nhds (hAV hp')] with w hw using hμ1 (subset_closure hw)
  have hμd {p' : v.Domain} (hp' : p' ∈ v.punctures) {w : v.Domain}
      (hw : w ∈ puncturedDisc p' (2 * R'))
      (hwR : R' / 2 ≤ ‖chartAt ℂ p' w - chartAt ℂ p' p'‖) : μ w = 0 := by
    refine hμ0 fun hwT => ?_
    obtain ⟨p'', hp'', h⟩ := hT hwT (hvH p' hp' w hw).1
    obtain rfl := hRd'.elim_set hp' hp'' w hw ⟨h.1, h.2.1, h.2.2.trans (by linarith)⟩
    exact hwR.not_gt h.2.2
  let f (w : v.Domain) : ℝ × M := ((v.map w).1, changedMotion P P' ε (μ w) (v.map w).2)
  have hf0 {w : v.Domain} (hw : μ w = 0) : f w = v.moved (P ε) w := by
    simp [f, hw, changedMotion, hP'.map_zero, Parametrisation.moved]
  -- the common points near the punctures
  have hmeet {z : u.Domain} (hz : z ∈ u.interior) {p' : v.Domain} (hp' : p' ∈ v.punctures)
      {w : v.Domain} (hw : w ∈ puncturedDisc p' (2 * R')) (he : (u.map z).1 = (v.map w).1) :
      ∃ p ∈ u.punctures, z ∈ puncturedDisc p R ∧ u.map z ≠ v.moved (P ε) w := by
    have h1 : ∃ p ∈ u.punctures, z ∈ puncturedDisc p R := by
      by_contra h
      push Not at h
      have h2 := hH z hz h
      rw [he] at h2
      exact h2.not_gt (hvH p' hp' w hw).2
    obtain ⟨p, hp, hzp⟩ := h1
    exact ⟨p, hp, hzp, (hR2 p hp p' hp').1 z hzp w hw⟩
  have hFd {w : v.Domain} (hw : w ∈ F) (hwv : w ∈ v.interior) : ∃ p' ∈ v.punctures,
      w ∈ puncturedDisc p' (2 * R') ∧ ‖chartAt ℂ p' w - chartAt ℂ p' p'‖ ≤ R' := by
    obtain ⟨p', hp', h1, h2⟩ := mem_iUnion₂.1 hw
    exact ⟨p', hp', ⟨h1, fun h => hwv (h ▸ hp'), h2.trans_lt (by linarith)⟩, h2⟩
  have h0 : ∀ r ∈ u.interior ×ˢ v.interior, u.map r.1 = v.moved (P ε) r.2 → r.2 ∉ F := by
    intro r hr he hrF
    obtain ⟨p', hp', hw, -⟩ := hFd hrF hr.2
    have h1 : (u.map r.1).1 = (v.map r.2).1 := (Prod.ext_iff.1 he).1
    obtain ⟨p, -, -, h⟩ := hmeet hr.1 hp' hw h1
    exact h he
  have h1 : ∀ r ∈ u.interior ×ˢ v.interior, u.map r.1 = f r.2 → r.2 ∈ F →
      ∃ p ∈ u.punctures, ∃ p' ∈ v.punctures, r ∈ puncturedDisc p R ×ˢ puncturedDisc p' R' := by
    intro r hr he hrF
    obtain ⟨p', hp', hw, hwR⟩ := hFd hrF hr.2
    have h1 : (u.map r.1).1 = (v.map r.2).1 := (Prod.ext_iff.1 he).1
    obtain ⟨p, hp, hz, h⟩ := hmeet hr.1 hp' hw h1
    refine ⟨p, hp, p', hp', hz, hw.1, hw.2.1, hwR.lt_of_ne fun hwR' => h ?_⟩
    rw [he, hf0 (hμd hp' hw (by rw [hwR']; linarith))]
  have hΩ := u.isOpen_interior.prod v.isOpen_interior
  have hPc {Q : ℝ → M → M} {φ : (x : M) → TangentSpace (𝓡 3) x} (hQ : IsMotion Q φ) :
      Continuous (Q ε) := hQ.contMDiff.continuous.comp (f := fun x : M => (ε, x)) (by fun_prop)
  have huv {g : v.Domain → ℝ × M} (hg : ContinuousOn g v.interior) : ContinuousOn
      (fun r : u.Domain × v.Domain => (u.map r.1, g r.2)) (u.interior ×ˢ v.interior) :=
    (hu.comp continuousOn_fst fun r hr => hr.1).prodMk (hg.comp continuousOn_snd fun r hr => hr.2)
  have hadd := hq.add_sum u.isOpen_interior v.isOpen_interior (F := F) (f' := f)
    (isClosed_biUnion_finset hRF) (huv (continuousOn_moved hv (hPc hP))) ?_ (fun w hw => ?_) hRd
    (hRd'.mono_on fun p' _ w hw => ⟨hw.1, hw.2.1, hw.2.2.trans (by linarith)⟩) hRu
    (fun p' hp' w hw => ⟨?_, ?_⟩)
    (fun p hp p' hp' => (hR1 p hp p' hp').2 μ μ.continuous hμI (fun w hw h => ?_) (hμp hp')) h0 h1
  · let G (t : ℝ) (w : v.Domain) : ℝ × M :=
      ((v.map w).1, changedMotion P P' ε (1 - t + t * μ w) (v.map w).2)
    have hG0 {t : ℝ} {w : v.Domain} (h : 1 - t + t * μ w = 1) : G t w = v.moved (P' ε) w := by
      simp only [G, h, changedMotion, Parametrisation.moved, sub_self, zero_mul, one_mul,
        hP.map_zero]
    have hGc : ContinuousOn (fun q : ℝ × v.Domain => G q.1 q.2) (Icc 0 1 ×ˢ v.interior) := by
      have h2 := hv.comp (f := fun q : ℝ × v.Domain => q.2) (s := Icc 0 1 ×ˢ v.interior)
        continuousOn_snd fun q hq => hq.2
      exact h2.fst.prodMk ((continuous_changedMotion hP hP').comp_continuousOn
        (continuousOn_const.prodMk ((by fun_prop : Continuous fun q : ℝ × v.Domain =>
          1 - q.1 + q.1 * μ q.2).continuousOn.prodMk h2.snd)))
    have h2 := HasIntersectionNumber.of_tendsToEnd (α := α) (G := fun _ => u.map) (H := G)
      (hu.comp continuousOn_snd fun q hq => hq.2) hGc hC (σ' := σ')
      (C' := fun p => (fun q : ℝ × M => P' ε q.2) '' (Icc 0 1 ×ˢ C' p)) (fun p hp =>
        ⟨((hC' p hp).1.map (Q := fun _ => P' ε) ((hPc hP').comp continuous_snd)).congr ?_,
          (isCompact_Icc.prod (hC' p hp).2).image ((hPc hP').comp continuous_snd)⟩)
      (fun p hp p' hp' hσ => disjoint_left.2 (by
        rintro _ hx ⟨q, hq, rfl⟩
        exact hd' p hp p' hp' hσ q.2 hq.2 hx))
      (hq'.congr (fun _ _ => rfl) fun r _ => (hG0 (by ring)).symm)
    · have h3 : G 1 = f := funext fun w => by simp [G, f]
      rw [h3] at h2
      exact HasIntersectionNumber.unique hα he hΩ (huv (h3 ▸ hGc.comp (f := fun w => ((1 : ℝ), w))
        (by fun_prop) fun w hw => ⟨right_mem_Icc.2 zero_le_one, hw⟩)) h2 hadd
    · filter_upwards [nhdsWithin_le_nhds (hμp hp)] with w hw t _
      exact hG0 (by rw [hw]; ring)
  · convert (isCompact_setOf_eq (G := fun _ => u.map) (H := fun _ => v.moved (P ε))
      (A := u.punctures) (A' := v.punctures) (hu.comp continuousOn_snd fun q hq => hq.2)
      ((continuousOn_moved hv (hPc hP)).comp continuousOn_snd fun q hq => hq.2) hC
      (C' := fun p => (fun q : ℝ × M => P ε q.2) '' (Icc 0 1 ×ˢ C' p)) (fun p hp =>
        ⟨(hC' p hp).1.map (Q := fun _ => P ε) ((hPc hP).comp continuous_snd),
          (isCompact_Icc.prod (hC' p hp).2).image ((hPc hP).comp continuous_snd)⟩)
      fun p hp p' hp' hσ => disjoint_left.2 (by
        rintro _ hx ⟨q, hq, rfl⟩
        exact hd p hp p' hp' hσ q.2 hq.2 hx)).image continuous_snd using 1
    ext r
    exact ⟨fun hr => ⟨(0, r), ⟨left_mem_Icc.2 zero_le_one, hr.1.1, hr.1.2, hr.2⟩, rfl⟩, by
      rintro ⟨x, hx, rfl⟩
      exact ⟨⟨hx.2.1, hx.2.2.1⟩, hx.2.2.2⟩⟩
  · refine hf0 (hμ0 fun hwT => hw.2 ?_)
    obtain ⟨p', hp', h⟩ := hT hwT hw.1
    exact mem_biUnion hp' ⟨h.1, h.2.2.le.trans (by linarith)⟩
  · exact (hvH p' hp' w ⟨hw.1, hw.2.1, hw.2.2.trans (by linarith)⟩).1
  · exact mem_biUnion hp' ⟨hw.1, hw.2.2.le⟩
  · refine hμd hp' ⟨hw.1, hw.2.1, hw.2.2.trans (by linarith)⟩ ?_
    rw [discCoordinate, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0'',
      div_le_div_iff₀ two_pos hR0''] at h
    linarith

section Sums

variable {ι ι' X : Type*} [DecidableEq X] {A : Finset ι} {A' : Finset ι'} {σ : ι → ℤˣ} {C : ι → X}
  {k : ι → ℕ} {σ' : ι' → ℤˣ} {C' : ι' → X} {k' : ι' → ℕ} {d : X → ℤ}

/-- The value of a sum over the ends of one sign. -/
theorem sum_filter_single_apply (τ : ℤˣ) (x : X) :
    ((∑ p ∈ A with σ p = τ, Finsupp.single (C p) (k p)) x : ℤ) =
      ∑ p ∈ A, if σ p = τ ∧ C p = x then (k p : ℤ) else 0 := by
  rw [Finsupp.finsetSum_apply, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : σ p = τ <;> simp [h, Finsupp.single_apply]

/-- Sums over the orbits and over the pairs of ends. -/
theorem sum_mul_sub_mul {S : Finset X} (hS : ∀ p ∈ A, ∀ p' ∈ A', C p = C' p' → C p ∈ S) :
    ∑ x ∈ S, (((∑ p ∈ A with σ p = 1, Finsupp.single (C p) (k p)) x *
      (∑ p ∈ A' with σ' p = 1, Finsupp.single (C' p) (k' p)) x : ℕ) -
      ((∑ p ∈ A with σ p = -1, Finsupp.single (C p) (k p)) x *
        (∑ p ∈ A' with σ' p = -1, Finsupp.single (C' p) (k' p)) x : ℕ) : ℤ) * d x =
          ∑ p ∈ A, ∑ p' ∈ A',
            if σ p = σ' p' ∧ C p = C' p' then (σ p * (k p * k' p') * d (C p) : ℤ) else 0 := by
  have h1 (x : X) : (((∑ p ∈ A with σ p = 1, Finsupp.single (C p) (k p)) x *
      (∑ p ∈ A' with σ' p = 1, Finsupp.single (C' p) (k' p)) x : ℕ) -
      ((∑ p ∈ A with σ p = -1, Finsupp.single (C p) (k p)) x *
        (∑ p ∈ A' with σ' p = -1, Finsupp.single (C' p) (k' p)) x : ℕ) : ℤ) * d x =
      ∑ p ∈ A, ∑ p' ∈ A', if x = C p then if σ p = σ' p' ∧ C p = C' p' then
        (σ p * (k p * k' p') * d (C p) : ℤ) else 0 else 0 := by
    rw [Nat.cast_mul, Nat.cast_mul, sum_filter_single_apply, sum_filter_single_apply,
      sum_filter_single_apply, sum_filter_single_apply, Finset.sum_mul_sum, Finset.sum_mul_sum,
      ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p' _ => ?_
    by_cases hx : x = C p
    · subst hx
      by_cases h2 : C p = C' p'
      · rcases Int.units_eq_one_or (σ p) with h3 | h3 <;>
          rcases Int.units_eq_one_or (σ' p') with h4 | h4 <;> simp [h2, h3, h4]
      · simp [h2, Ne.symm h2]
    · simp [hx, Ne.symm hx]
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p' hp' => ?_
  rw [Finset.sum_ite_eq']
  split_ifs with h2 h3 h3
  · rfl
  · rfl
  · exact absurd (hS p hp p' hp' h3.2) h2
  · rfl

/-- The orbits at the ends are counted. -/
theorem mem_support_union {p : ι} (hp : p ∈ A) (hk : 0 < k p) :
    C p ∈ (∑ p ∈ A with σ p = 1, Finsupp.single (C p) (k p)).support ∪
      (∑ p ∈ A with σ p = -1, Finsupp.single (C p) (k p)).support := by
  have h1 (τ) (hτ : σ p = τ) :
      C p ∈ (∑ p ∈ A with σ p = τ, Finsupp.single (C p) (k p)).support := by
    rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply]
    intro h2
    have h3 := Finset.sum_eq_zero_iff.1 h2 p (Finset.mem_filter.2 ⟨hp, hτ⟩)
    rw [Finsupp.single_eq_same] at h3
    exact hk.ne' h3
  exact Finset.mem_union.2 ((Int.units_eq_one_or (σ p)).imp (h1 1) (h1 (-1)))

/-- Only the orbits at the ends are counted. -/
theorem exists_eq_of_mem_support_union {x : X}
    (hx : x ∈ (∑ p ∈ A with σ p = 1, Finsupp.single (C p) (k p)).support ∪
      (∑ p ∈ A with σ p = -1, Finsupp.single (C p) (k p)).support) : ∃ p ∈ A, C p = x := by
  have h1 {B : Finset ι} (hB : B ⊆ A)
      (h : x ∈ (∑ p ∈ B, Finsupp.single (C p) (k p)).support) : ∃ p ∈ A, C p = x := by
    obtain ⟨p, hp, h⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
    exact ⟨p, hB hp, (Finset.mem_singleton.1 (Finsupp.support_single_subset h)).symm⟩
  exact (Finset.mem_union.1 hx).elim (h1 (Finset.filter_subset _ _)) (h1 (Finset.filter_subset _ _))

end Sums

/-- The intersection numbers after two short motions, in the directions of two frames, differ by the
turns of one frame in the other. -/
theorem IsMotion.eventually_eq_add [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {Q Q' : ℝ → M → M}
    (hQ : IsMotion Q ψ) (hQ' : IsMotion Q' ψ') (hu : IsFramedSurface α ψ u)
    (hv : IsFramedSurface α ψ v) (hv' : IsFramedSurface α ψ' v) {P N P' N' : Set M →₀ ℕ}
    (huP : u.HasEnds α P N) (hvP : v.HasEnds α P' N') {d : Set M → ℤ}
    (hd : ∀ C ∈ (P.support ∪ N.support) ∩ (P'.support ∪ N'.support), HasTurns α J ψ ψ' C (d C)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q q' : ℤ,
      HasIntersectionNumber α (u.interior ×ˢ v.interior) u.map (v.moved (Q ε)) q →
      HasIntersectionNumber α (u.interior ×ˢ v.interior) u.map (v.moved (Q' ε)) q' →
        q' = q + ∑ C ∈ (P.support ∪ N.support) ∩ (P'.support ∪ N'.support),
          ((P C * P' C : ℕ) - (N C * N' C : ℕ) : ℤ) * d C := by
  obtain ⟨hu1, hu2, hu3, hus, hue⟩ := hu
  obtain ⟨hv1, hv2, hv3, hvs, hve⟩ := hv
  obtain ⟨-, -, -, -, hve'⟩ := hv'
  obtain ⟨σ, C, k, hC, rfl, rfl⟩ := huP
  obtain ⟨σ', C', k', hC', rfl, rfl⟩ := hvP
  have horbit {w : Parametrisation M} {p : w.Domain} {τ : ℤˣ} {B : Set M} {m : ℕ}
      (h : w.IsEnd α p τ B m) : B ∈ reebOrbits α := by
    obtain ⟨-, γ, T, -, hγ, hB, -⟩ := h
    exact ⟨γ, T, hγ, hB⟩
  have hframe {p' : v.Domain} (hp' : p' ∈ v.punctures) :
      IsFrameOn α ψ (C' p') ∧ IsFrameOn α ψ' (C' p') := by
    obtain ⟨_, _, _, h1, h2, -⟩ := hve p' hp'
    obtain ⟨_, _, _, h3, h4, -⟩ := hve' p' hp'
    obtain ⟨-, h5, -⟩ := (hC' p' hp').unique h1
    obtain ⟨-, h6, -⟩ := (hC' p' hp').unique h3
    exact ⟨h5 ▸ h2, h6 ▸ h4⟩
  have hmem {p : u.Domain} (hp : p ∈ u.punctures) {p' : v.Domain} (hp' : p' ∈ v.punctures)
      (h : C p = C' p') := Finset.mem_inter.2 ⟨mem_support_union (σ := σ) (C := C) hp (hC p hp).1,
        h ▸ mem_support_union (σ := σ') (C := C') hp' (hC' p' hp').1⟩
  have hnot {φ : (x : M) → TangentSpace (𝓡 3) x} {P : ℝ → M → M} (hP : IsMotion P φ)
      (hφ : ∀ p' ∈ v.punctures, IsFrameOn α φ (C' p')) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ u.punctures,
        ∀ p' ∈ v.punctures, ∀ x ∈ C' p', P ε x ∉ C p :=
    (Finset.eventually_all _).2 fun p hp => (Finset.eventually_all _).2 fun p' hp' =>
      hP.eventually_notMem hα (horbit (hC p hp)) (horbit (hC' p' hp')) (hφ p' hp')
  have hpair := (Finset.eventually_all u.punctures).2 fun p hp =>
    (Finset.eventually_all v.punctures).2 fun p' hp' =>
      eventually_hasIntersectionNumber_pair hα hJ hus.continuousOn hvs.continuousOn (hC p hp)
        (hC' p' hp') hQ hQ' (d := d (C p)) (k := if σ p = σ' p' ∧ C p = C' p' then
          (σ p * (k p * k' p') * d (C p) : ℤ) else 0)
        (fun h1 h2 => ⟨h2 ▸ (hframe hp').1, h2 ▸ (hframe hp').2, hd _ (hmem hp hp' h2),
          if_pos ⟨h1, h2⟩⟩) fun h => if_neg h
  filter_upwards [hnot hQ fun p hp => (hframe hp).1, hnot hQ' fun p hp => (hframe hp).2, hpair]
    with ε h3 h4 h5 q q' h1 h2
  rw [sum_mul_sub_mul fun p hp p' hp' h => hmem hp hp' h]
  exact eq_add_sum_of_pairs hα he hus.continuousOn hvs.continuousOn
    (fun p hp => ⟨(hC p hp).tendsToEnd hα, isCompact_of_mem_reebOrbits hα (horbit (hC p hp))⟩)
    (fun p hp => ⟨(hC' p hp).tendsToEnd hα, isCompact_of_mem_reebOrbits hα (horbit (hC' p hp))⟩)
    hQ hQ' (fun p hp p' hp' _ => h3 p hp p' hp') (fun p hp p' hp' _ => h4 p hp p' hp') h1 h2 h5

/-- **Relative intersection numbers in another frame.** -/
theorem HasRelativeIntersection.eq_add [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {q q' : ℤ}
    (h : HasRelativeIntersection α ψ u v q) (h' : HasRelativeIntersection α ψ' u v q')
    {P N P' N' : Set M →₀ ℕ} (hu : u.HasEnds α P N) (hv : v.HasEnds α P' N') {d : Set M → ℤ}
    (hd : ∀ C ∈ (P.support ∪ N.support) ∩ (P'.support ∪ N'.support), HasTurns α J ψ ψ' C (d C)) :
    q' = q + ∑ C ∈ (P.support ∪ N.support) ∩ (P'.support ∪ N'.support),
      ((P C * P' C : ℕ) - (N C * N' C : ℕ) : ℤ) * d C := by
  obtain ⟨Q, hQ, hq⟩ := h.exists_isMotion hα
  obtain ⟨Q', hQ', hq'⟩ := h'.exists_isMotion hα
  obtain ⟨ε, h1, h2, h3⟩ :=
    (hq.and (hq'.and (hQ.eventually_eq_add hα hJ he hQ' h.1 h.2.1 h'.2.1 hu hv hd))).exists
  exact h3 q q' h1 h2

end EmbeddedContact
