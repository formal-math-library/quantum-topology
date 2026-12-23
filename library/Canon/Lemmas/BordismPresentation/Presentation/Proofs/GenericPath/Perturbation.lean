/-
Generic families of functions relative to a neighbourhood of the boundary.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.GenericPath.Chart
import Canon.Lemmas.Manifold.CubicPerturbation
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Families with births only, relative to an open set

A family of functions on a compact manifold whose two ends have no degenerate critical point can
be changed as little as wished, at interior points only, so that every degenerate critical point
is a birth.  The change is supported away from a given open set and is made by cubic polynomials
in finitely many charts moving linearly in time.

## Main results

* `BordismPresentation.exists_mem_forall_not_isBadJet`: parameters without bad points are dense.
* `BordismPresentation.exists_family_isBirthPointOn`: the perturbation.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module Canon.BirthJet

noncomputable section

namespace BordismPresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An affine family containing the cubic polynomials moving linearly in time on each of finitely
many pieces has parameters without bad points in every non-empty open set. -/
theorem exists_mem_forall_not_isBadJet {ι : Type*} [Finite ι] {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {b : ℝ → ℝ} {V : ι → Set (ℝ × E)}
    {B : ι → ℝ × E → ℝ} {Λ : ι → P →ₗ[ℝ] ℝ × E → ℝ} (hV : ∀ i, IsOpen (V i))
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) (V i)) (hΛ : ∀ i p, ContDiffOn ℝ ∞ (Λ i p) (V i))
    (hb : ContDiff ℝ ∞ b) (hb0 : ∀ i, ∀ z ∈ V i, b z.1 ≠ 0)
    (hspan : ∀ i, ∀ z ∈ V i, ∀ q q' : Cubic E, ∃ p : P,
      Λ i p =ᶠ[𝓝 z] fun y => b y.1 * (q.eval y.2 + y.1 * q'.eval y.2))
    (hP : Nonempty ι → 0 < finrank ℝ P) {O : Set P} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ p ∈ O, ∀ i, ∀ z ∈ V i, ¬IsBadJet (B i + Λ i p) z := by
  obtain ⟨x, hx⟩ := hne
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨x, hx, fun i => isEmptyElim i⟩
  by_contra! h
  set bad : ι → Set P := fun i => {p | ∃ z ∈ V i, IsBadJet (B i + Λ i p) z}
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => dimH (bad i))
  have h1 : dimH O ≤ dimH (⋃ i, bad i) := dimH_mono fun p hp => mem_iUnion.2 (h p hp)
  rw [dimH_iUnion, ← hi, Real.dimH_of_mem_nhds (hO.mem_nhds hx)] at h1
  exact (dimH_setOf_exists_isBadJet_lt (hV i) (hB i) (hΛ i) hb (hb0 i) (hspan i) (hP hι)).not_ge h1

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

/-- **Births only, relative to an open set.**  Let `B` be a smooth family with no degenerate
critical point at the times `0` and `1`, and none on `closure S \ U` at any time between, where
`U` and `S` are open, `closure U ⊆ S`, and the points outside `U` are interior.  Then `B` can be
changed by less than `η`, without changing it on `U` or at the two times, into a family all of
whose degenerate critical points outside `U` are births. -/
theorem exists_family_isBirthPointOn [Nontrivial E] {B : ℝ → M → ℝ}
    (hB : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => B q.1 q.2)
    (h0 : ∀ x, Manifold.IsCriticalPoint I (B 0) x →
      Manifold.IsNondegenerateCriticalPointB I (B 0) x)
    (h1 : ∀ x, Manifold.IsCriticalPoint I (B 1) x →
      Manifold.IsNondegenerateCriticalPointB I (B 1) x)
    {U S : Set M} (hU : IsOpen U) (hS : IsOpen S) (hUS : closure U ⊆ S)
    (hint : ∀ x ∉ U, I.IsInteriorPoint x)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closure S \ U, Manifold.IsCriticalPoint I (B t) x →
      Manifold.IsNondegenerateCriticalPointB I (B t) x)
    {η : ℝ} (hη : 0 < η) :
    ∃ F : ℝ → M → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => F q.1 q.2) ∧
      F 0 = B 0 ∧ F 1 = B 1 ∧ (∀ t, ∀ x ∈ U, F t x = B t x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |F t x - B t x| < η) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ U, Manifold.IsCriticalPoint I (F t) x →
        ¬Manifold.IsNondegenerateCriticalPointB I (F t) x →
          t ∈ Ioo (0 : ℝ) 1 ∧ IsBirthPointOn I F t x := by
  classical
  -- finitely many charts whose cut-offs vanish near `U`
  have key : ∀ x ∈ Sᶜ, ∃ b : SmoothBumpFunction I x, tsupport b ⊆ (closure U)ᶜ := fun x hx =>
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) (c := x)).mem_iff.1
      (isClosed_closure.isOpen_compl.mem_nhds fun h => hx (hUS h)) |>.imp fun b h => h.2
  choose! b hb using key
  set φ : M → PartialEquiv M E := fun c => extChartAt I c
  set one : M → Set M := fun c => interior {x | b c x = 1}
  obtain ⟨s, hsS, hcover⟩ := hS.isClosed_compl.isCompact.elim_nhds_subcover
    (fun c => one c ∩ ((φ c).source ∩ φ c ⁻¹' interior (φ c).target)) fun c hc => by
      refine inter_mem (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2
        (b c).eventuallyEq_one)) (((continuousOn_extChartAt c).isOpen_inter_preimage
        (isOpen_extChartAt_source c) isOpen_interior).mem_nhds ⟨mem_extChartAt_source c, ?_⟩)
      exact ModelWithCorners.isInteriorPoint_iff.1
        (hint c fun h => hc (hUS (subset_closure h)))
  set ψ : s → M → E := fun j x => b j x • φ j x
  have hψ : ∀ j, ContMDiff I 𝓘(ℝ, E) ∞ (ψ j) := fun j =>
    (b j).contMDiff_smul contMDiffOn_extChartAt
  have hψU : ∀ (j : s), ∀ x ∈ U, ψ j x = 0 := fun j x hx => by
    have h0 : b j x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hb j (hsS j j.2) h (subset_closure hx)
    simp [ψ, h0]
  -- the perturbations
  obtain ⟨κ, _, L, hκ, hL, hL0, hL1, hLψ, hspan⟩ := exists_cubicPerturbation hψ
  have hK : ContMDiff (𝓘(ℝ, (κ → ℝ) × ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      fun q : ((κ → ℝ) × ℝ) × M => B q.1.2 q.2 + L q.1.1 q.1.2 q.2 :=
    (hB.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).add hL
  -- small parameters
  have hsmall : ∀ᶠ p in 𝓝 (0 : κ → ℝ), ∀ r ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set M),
      |L p r.1 r.2| < η ∧ (r.2 ∈ closure S \ U →
        Manifold.IsCriticalPoint I (fun x => B r.1 x + L p r.1 x) r.2 →
          Manifold.IsNondegenerateCriticalPointB I (fun x => B r.1 x + L p r.1 x) r.2) := by
    refine (isCompact_Icc.prod isCompact_univ).eventually_forall_of_forall_eventually
      fun r hr => ?_
    have hmap : Tendsto (fun q : (κ → ℝ) × (ℝ × M) => ((q.1, q.2.1), q.2.2))
        (𝓝 (0, r)) (𝓝 ((0, r.1), r.2)) :=
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd) |>.tendsto _
    refine (hmap.eventually ((hL.continuous.abs.tendsto ((0, r.1), r.2)).eventually
      (eventually_lt_nhds (by simpa using hη)))).and ?_
    by_cases hrS : r.2 ∈ closure S \ U
    · refine (hmap.eventually ((isOpen_setOf_interior_imp_nondegenerate
        (K := fun a : (κ → ℝ) × ℝ => fun x => B a.2 x + L a.1 a.2 x) hK).mem_nhds
        (x := ((0, r.1), r.2)) ⟨hint _ hrS.2, ?_⟩)).mono fun q hq _ => hq.2
      simpa using hreg r.1 hr.1 r.2 hrS
    · filter_upwards [(continuous_snd.comp continuous_snd).continuousAt.eventually
        (((isClosed_closure.sdiff hU).isOpen_compl).mem_nhds (x := r.2) hrS)] with q hq hq'
      exact absurd hq' hq
  obtain ⟨O, hO, hOo, h0O⟩ := eventually_nhds_iff.1 hsmall
  -- one of them has no bad points
  set Y : s → Set E := fun i => interior (φ i).target ∩ (φ i).symm ⁻¹' one i
  have hY : ∀ i, IsOpen (Ioo (0 : ℝ) 1 ×ˢ Y i) := fun i => isOpen_Ioo.prod
    (((continuousOn_extChartAt_symm (i : M)).mono interior_subset).isOpen_inter_preimage
      isOpen_interior isOpen_interior)
  have hYφ : ∀ i, Ioo (0 : ℝ) 1 ×ˢ Y i ⊆ univ ×ˢ interior (φ i).target := fun i =>
    prod_mono (subset_univ _) inter_subset_left
  let Λ : s → (κ → ℝ) →ₗ[ℝ] ℝ × E → ℝ := fun i =>
    LinearMap.pi fun y => (LinearMap.proj ((φ i).symm y.2)).comp ((LinearMap.proj y.1).comp L)
  obtain ⟨p, hpO, hp⟩ := exists_mem_forall_not_isBadJet (b := fun t => t * (1 - t))
    (B := fun (i : s) y => B y.1 ((φ i).symm y.2)) (Λ := Λ) hY
    (fun i => (contDiffOn_family_chart hB (i : M)).mono (hYφ i))
    (fun i p => (contDiffOn_family_chart (K := L p) (hL.comp ((((contDiff_const (c := p)).prodMk
      contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)) (i : M)).mono (hYφ i))
    (by fun_prop) (fun i z hz => mul_ne_zero hz.1.1.ne' (sub_pos.2 hz.1.2).ne')
    (fun i z hz q q' => by
      obtain ⟨p, hp⟩ := hspan i q q'
      refine ⟨p, ((hY i).eventually_mem hz).mono fun y hy => ?_⟩
      have hy1 : b i ((φ i).symm y.2) = 1 :=
        (interior_subset hy.2.2 : (φ i).symm y.2 ∈ {x | b i x = 1})
      have hy' : ψ i ((φ i).symm y.2) = y.2 := by
        show b i ((φ i).symm y.2) • φ i ((φ i).symm y.2) = y.2
        rw [hy1, one_smul, (φ i).right_inv (interior_subset hy.2.1)]
      show L p y.1 ((φ i).symm y.2) = _
      rw [hp, hy']
      rfl)
    (fun h => have := hκ h; finrank_pos) hOo ⟨0, h0O⟩
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × M => B q.1 q.2 + L p q.1 q.2 :=
    hK.comp ((((contDiff_const (c := p)).prodMk contDiff_id).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd)
  refine ⟨fun t x => B t x + L p t x, hF, funext fun x => by simp [hL0],
    funext fun x => by simp [hL1], fun t x hx => ?_, fun t ht x => ?_,
    fun t ht x hx hc hn => ?_⟩
  · simp [hLψ p t x fun i => hψU i x hx]
  · simpa using (hO p hpO (t, x) ⟨ht, mem_univ x⟩).1
  have hxS : x ∉ S := fun h => hn ((hO p hpO (t, x) ⟨ht, mem_univ x⟩).2
    ⟨subset_closure h, hx⟩ hc)
  have htI : t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨ht.1.lt_of_ne fun h => hn ?_, ht.2.lt_of_ne fun h => hn ?_⟩ <;> subst h
    · have e0 : (fun x => B 0 x + L p 0 x) = B 0 := funext fun x => by simp [hL0]
      simp only [e0] at hc ⊢
      exact h0 x hc
    · have e1 : (fun x => B 1 x + L p 1 x) = B 1 := funext fun x => by simp [hL1]
      simp only [e1] at hc ⊢
      exact h1 x hc
  obtain ⟨c, hcs, hx1, hxφ, hxi⟩ := mem_iUnion₂.1 (hcover hxS)
  refine ⟨htI, c, hxφ, hxi, ?_, hp ⟨c, hcs⟩ (t, φ c x) ⟨htI, hxi, ?_⟩⟩
  · exact (exists_isDegenerateJet_iff_degenerate (F := fun t x => B t x + L p t x) hF c t hxi).2
      (by rw [(extChartAt I c).left_inv hxφ]; exact ⟨hc, hn⟩)
  · show (φ c).symm (φ c x) ∈ one c
    rw [(φ c).left_inv hxφ]
    exact hx1

end BordismPresentation
