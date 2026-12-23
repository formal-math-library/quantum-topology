/-
The multiplicities of the triangle beside a generator of the winding diagram.
-/
import Canon.Lemmas.HeegaardFloer.BigonMultiplicity
import Canon.Lemmas.FloerAnalysis.SURG.DiagTriangle

/-!
# Multiplicities of the triangle beside a generator

At a point off the circles the product triangle counts, with sign one, the periods of the point
that lie in the triangle over its band.  So it is zero outside the images of the triangles, and
with `k` full turns it is `a - k` at `w` and `k - a` at `z`, cut off at zero.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.hasMultiplicity_diagDisc`: the count of the periods.
* `FloerAnalysis.Surgery.WindingFrame.hasMultiplicity_zero`: outside the triangles.
* `FloerAnalysis.Surgery.WindingFrame.hasMultiplicity_wPoint`, `hasMultiplicity_zPoint`: at the
  basepoints.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric HeegaardFloer Manifold3 SymmetricProductSpace

noncomputable section

namespace FloerAnalysis.Surgery

open Isotopy (mem_bandStrip cutTriangle)

namespace WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {d : ℕ} (F : WindingFrame S d) {a b : ℕ} {σ : Fin d → Circle} {k : ℕ}
  {Ψ : Fin d → ℂ → ℝ × ℝ} (hΨ : ∀ j, F.IsDiagTriangle a b σ k j (Ψ j))
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  (hu : ∀ z, u z = SymmetricProductSpace.mk fun j => F.band j (Ψ j z))
  (hW : IsWhitneyTriangle (torus (range ∘ F.lower)) (torus (range ∘ F.winding a b))
    (torus (range ∘ F.core))
    (SymmetricProductSpace.mk fun j =>
      F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j))
    (F.theta a b) (SymmetricProductSpace.mk fun j => F.core j (σ j)) u)

include hΨ hu hW

/-- **The count.**  At a point off the circles whose periods in the triangles are the points `P`
over the band `i`, the multiplicity is their number. -/
theorem hasMultiplicity_diagDisc {p : S} (hpl : p ∉ circleSet F.lower)
    (hpw : p ∉ circleSet (F.winding a b)) (hpc : p ∉ circleSet F.core) (i : Fin d)
    (P : Finset (ℝ × ℝ)) (hP : ∀ q, (q ∈ F.diagTriangle a b σ k i ∧ F.band i q = p) ↔ q ∈ P)
    (hother : ∀ j, j ≠ i → p ∉ F.band j '' F.diagTriangle a b σ k j) :
    HasMultiplicity SymmetricProductSpace.mk p u P.card := by
  classical
  choose g hg hgq using fun q : ↥P => (hΨ i).bijOn.surjOn ((hP q).2 q.2).1
  have hginj : Injective g := fun q q' h => Subtype.ext (by rw [← hgq q, h, hgq q'])
  have hext : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 →
      diskExtension u z = SymmetricProductSpace.mk fun j => F.band j (Ψ j z) := fun {z} hz => by
    simp [diskExtension, hz, hu]
  have hball : ∀ {z : ℂ} {j : Fin d}, z ∈ closedBall (0 : ℂ) 1 → F.band j (Ψ j z) = p →
      ‖z‖ < 1 := by
    intro z j hz he
    refine (mem_closedBall_zero_iff.1 hz).lt_of_ne fun hn => ?_
    have hpt : p ∈ points (u ⟨z, hz⟩) := by
      rw [hu]
      exact mem_points_mk.2 ⟨j, he⟩
    rcases le_total 0 z.re with hre | hre
    · exact hpl (mem_circleSet_of_mem_torus (hW.2.2.2.1 ⟨z, hz⟩ hn hre) hpt)
    rcases le_total z.im 0 with him | him
    · exact hpw (mem_circleSet_of_mem_torus (hW.2.2.2.2.1 ⟨z, hz⟩ hn hre him) hpt)
    · exact hpc (mem_circleSet_of_mem_torus (hW.2.2.2.2.2 ⟨z, hz⟩ hn hre him) hpt)
  have honly : ∀ {z : ℂ} {j : Fin d}, z ∈ closedBall (0 : ℂ) 1 → F.band j (Ψ j z) = p →
      j = i ∧ ∃ q : ↥P, g q = z := by
    intro z j hz he
    have hm := (hΨ j).bijOn.mapsTo hz
    obtain rfl : j = i := by
      by_contra hne
      exact hother j hne ⟨_, hm, he⟩
    refine ⟨rfl, ⟨_, (hP _).1 ⟨hm, he⟩⟩, (hΨ j).bijOn.injOn (hg _) hz (hgq _)⟩
  refine ⟨Finset.univ.image g, fun _ => 1, fun z hz => ?_, fun z hz => ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq, j, hj⟩
      rw [hext hz] at hq
      obtain ⟨π', hπ⟩ := (mk_eq_mk_iff q _).1 hq
      exact (honly hz (j := π'.symm j) (by
        simpa using (congrFun hπ (π'.symm j)).trans (by simp [hj]))).2
    · rintro ⟨q, rfl⟩
      exact ⟨_, (hext (hg q)).symm, i, by rw [hgq]; exact ((hP q).2 q.2).2⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hz
    have hzp : F.band i (Ψ i (g q)) = p := by rw [hgq]; exact ((hP q).2 q.2).2
    have hlt := hball (hg q) hzp
    refine ⟨hlt, fun r hr => ?_, F.band i ∘ Ψ i,
      (ContinuousLinearMap.toSpanSingleton ℂ
        (deriv (fun w => chartAt ℂ p (F.band i (Ψ i w))) (g q))).restrictScalars ℝ,
      hzp, ((hΨ i).mdifferentiableAt _ (mem_ball_zero_iff.2 hlt)).continuousAt, ?_, ?_,
      Or.inl rfl, ?_⟩
    · rw [hext (hg q)] at hr
      obtain ⟨π', hπ⟩ := (mk_eq_mk_iff r _).1 hr
      refine ⟨π' i, ?_, fun l hl => ?_⟩
      · simpa using (congrFun hπ i).symm.trans hzp
      · have hl' : F.band (π'.symm l) (Ψ (π'.symm l) (g q)) = p := by
          simpa [hl] using congrFun hπ (π'.symm l)
        rw [← (honly (hg q) hl').1, π'.apply_symm_apply]
    · filter_upwards [closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 hlt)] with w hw
      exact ⟨_, (hext hw).symm, i, rfl⟩
    · have hd : DifferentiableAt ℂ (fun w => chartAt ℂ p (F.band i (Ψ i w))) (g q) := by
        have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ p) ((F.band i ∘ Ψ i) (g q)) :=
          mdifferentiableAt_atlas (chart_mem_atlas ℂ p)
            ((show (F.band i ∘ Ψ i) (g q) = p from hzp) ▸ mem_chart_source ℂ p)
        exact mdifferentiableAt_iff_differentiableAt.1
          (h1.comp (g q) ((hΨ i).mdifferentiableAt _ (mem_ball_zero_iff.2 hlt)))
      exact hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    · rw [Int.cast_one, one_mul, ModelDisk.det_restrictScalars_toSpanSingleton]
      exact Complex.normSq_pos.2 (hzp ▸ (hΨ i).deriv_ne_zero _ (mem_ball_zero_iff.2 hlt))
  · simp [Finset.card_image_of_injective _ hginj]

/-- **Outside the triangles** the multiplicity is zero. -/
theorem hasMultiplicity_zero {p : S} (hpl : p ∉ circleSet F.lower)
    (hpw : p ∉ circleSet (F.winding a b)) (hpc : p ∉ circleSet F.core)
    (hp : ∀ j, p ∉ F.band j '' F.diagTriangle a b σ k j) :
    HasMultiplicity SymmetricProductSpace.mk p u 0 :=
  F.hasMultiplicity_diagDisc hΨ hu hW hpl hpw hpc F.μ ∅
    (fun q => ⟨fun h => absurd ⟨q, h.1, h.2⟩ (hp F.μ), fun h => absurd h (Finset.notMem_empty q)⟩)
    fun j _ => hp j

/-- On the middle radius the multiplicity counts the periods in the triangle of the meridian. -/
theorem hasMultiplicity_middle {t : ℝ} (ht : |t| ≤ 1 / 4) (ht0 : t ≠ 0) (A : Finset ℕ)
    (hA : ∀ m : ℤ, (F.s₀ - 2 * π * m, t) ∈ F.diagTriangle a b σ k F.μ ↔ ∃ n ∈ A, (n : ℤ) = m) :
    HasMultiplicity SymmetricProductSpace.mk (F.band F.μ (F.s₀, t)) u A.card := by
  classical
  have ht1 : |t| < 1 := ht.trans_lt (by norm_num)
  have hinj : Injective fun n : ℕ => (F.s₀ - 2 * π * (n : ℝ), t) := fun n n' h => by
    simpa [Real.pi_ne_zero] using (Prod.mk.inj h).1
  convert F.hasMultiplicity_diagDisc hΨ hu hW (F.notMem_lower ht1) (F.notMem_winding a b ht)
    (F.notMem_core ht1 ht0) F.μ (A.image fun n : ℕ => (F.s₀ - 2 * π * (n : ℝ), t)) (fun q => ?_)
    (fun j hj ⟨q, hq, he⟩ => hj (F.band_disjoint j F.μ q (F.s₀, t)
      (mem_bandStrip.1 ((hΨ j).subset_strip hq)) ht1 he)) using 1
  · rw [Finset.card_image_of_injective _ hinj]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨hq, he⟩
    obtain ⟨h2, m, hm⟩ := (F.isBand F.μ).injective (F.s₀, t) q ht1
      (mem_bandStrip.1 ((hΨ F.μ).subset_strip hq)) he.symm
    have hq' : q = (F.s₀ - 2 * π * (m : ℝ), t) := Prod.ext (by linarith) h2.symm
    obtain ⟨n, hn, rfl⟩ := (hA m).1 (hq' ▸ hq)
    exact ⟨n, hn, by rw [hq']; push_cast; rfl⟩
  · rintro ⟨n, hn, rfl⟩
    refine ⟨by simpa using (hA n).2 ⟨n, hn, rfl⟩, ?_⟩
    rw [show F.s₀ - 2 * π * (n : ℝ) = F.s₀ + ((-n : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      (F.isBand F.μ).periodic_int]

/-- **At `w`** the multiplicity is `a - k`. -/
theorem hasMultiplicity_wPoint (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ)
    (hk : k ≤ a + b) :
    HasMultiplicity SymmetricProductSpace.mk F.wPoint u ((a - k : ℕ) : ℤ) := by
  have h := F.hasMultiplicity_middle hΨ hu hW (t := -(1 / 4)) (by norm_num) (by norm_num)
    (Finset.Ioc k a) fun m => ?_
  · rwa [Nat.card_Ioc] at h
  obtain ⟨hL, -⟩ := F.diagLevel_mem_self hσ (a := a) (b := b) hk
  obtain ⟨hθ1, hiff, -⟩ := F.windingLevel_eq_iff a b hL
  have hanti := F.antitone_windingLevel a b
  obtain ⟨hv1, hv2⟩ := isMiddle.windingTurns_mem_middle (δ := 1 / 2) (ε := 1 / 4) a b
    (θ := -(1 / 4)) (by norm_num)
  have hC : F.windingLevel a b (-(1 / 4)) =
      F.s₀ - 2 * π * windingTurns (1 / 2) (1 / 4) a b (-(1 / 4)) := by
    rw [windingLevel, windingShift, sub_eq_add_neg]
  have hπ := Real.two_pi_pos
  obtain ⟨hq1, hq2⟩ := coreLevel_mem F.s₀ (σ F.μ)
  have hend := (hiff (bandAngle (1 / 2) (1 / 4) a b F.s₀ (F.diagLevel σ k F.μ))).2 rfl
  rw [diagTriangle, if_pos rfl, diagHeight, if_pos rfl]
  simp only [cutTriangle, mem_ofPred_eq, Finset.mem_Ioc]
  set θ := bandAngle (1 / 2) (1 / 4) a b F.s₀ (F.diagLevel σ k F.μ)
  rw [diagLevel, if_pos rfl] at hend ⊢
  constructor
  · rintro ⟨ht, hs⟩
    have hθ : θ ≤ -(1 / 4) := by
      rcases mem_uIcc.1 ht with ⟨h1, -⟩ | ⟨h1, -⟩ <;> linarith
    have hle := hend ▸ hanti hθ
    rw [uIcc_of_ge hle] at hs
    have h1 : (m : ℝ) < a + 1 := by nlinarith [hs.1]
    have h2 : (k : ℝ) < m := by nlinarith [hs.2]
    have h1' : m < (a : ℤ) + 1 := by exact_mod_cast h1
    have h2' : (k : ℤ) < m := by exact_mod_cast h2
    exact ⟨m.toNat, ⟨by omega, by omega⟩, by omega⟩
  · rintro ⟨n, ⟨hn1, hn2⟩, rfl⟩
    have hn1' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hn1
    have hn2' : (n : ℝ) ≤ a := by exact_mod_cast hn2
    have hθ : θ ≤ -(1 / 4) := by
      by_contra hne
      have := hend ▸ hanti (not_le.1 hne).le
      nlinarith
    push_cast
    refine ⟨mem_uIcc.2 (Or.inr ⟨hθ, by norm_num⟩), mem_uIcc.2 (Or.inr ⟨?_, ?_⟩)⟩ <;> nlinarith

/-- **At `z`** the multiplicity is `k - a`. -/
theorem hasMultiplicity_zPoint (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ)
    (hk : k ≤ a + b) :
    HasMultiplicity SymmetricProductSpace.mk F.zPoint u ((k - a : ℕ) : ℤ) := by
  have h := F.hasMultiplicity_middle hΨ hu hW (t := 1 / 4) (by norm_num) (by norm_num)
    (Finset.Ioc a k) fun m => ?_
  · rwa [Nat.card_Ioc] at h
  obtain ⟨hL, -⟩ := F.diagLevel_mem_self hσ (a := a) (b := b) hk
  obtain ⟨hθ1, hiff, -⟩ := F.windingLevel_eq_iff a b hL
  have hanti := F.antitone_windingLevel a b
  obtain ⟨hv1, hv2⟩ := isMiddle.windingTurns_mem_middle (δ := 1 / 2) (ε := 1 / 4) a b
    (θ := 1 / 4) (by norm_num)
  have hC : F.windingLevel a b (1 / 4) =
      F.s₀ - 2 * π * windingTurns (1 / 2) (1 / 4) a b (1 / 4) := by
    rw [windingLevel, windingShift, sub_eq_add_neg]
  have hπ := Real.two_pi_pos
  obtain ⟨hq1, hq2⟩ := coreLevel_mem F.s₀ (σ F.μ)
  have hq1' : F.s₀ - 2 * π < coreLevel F.s₀ (σ F.μ) := hq1.lt_of_ne fun h => by
    obtain ⟨i, hi⟩ := F.exists_diagLevel_mem hσ (k := k) F.μ
    refine F.level_ne i hi (-(2 + 2 * (k : ℤ))) ?_
    rw [diagLevel, if_pos rfl, ← h]
    push_cast
    ring
  have hend := (hiff (bandAngle (1 / 2) (1 / 4) a b F.s₀ (F.diagLevel σ k F.μ))).2 rfl
  rw [diagTriangle, if_pos rfl, diagHeight, if_pos rfl]
  simp only [cutTriangle, mem_ofPred_eq, Finset.mem_Ioc]
  set θ := bandAngle (1 / 2) (1 / 4) a b F.s₀ (F.diagLevel σ k F.μ)
  rw [diagLevel, if_pos rfl] at hend ⊢
  constructor
  · rintro ⟨ht, hs⟩
    have hθ : 1 / 4 ≤ θ := by
      rcases mem_uIcc.1 ht with ⟨-, h1⟩ | ⟨-, h1⟩ <;> linarith
    have hle := hend ▸ hanti hθ
    rw [uIcc_of_le hle] at hs
    have h1 : (a : ℝ) < m := by nlinarith [hs.2]
    have h2 : (m : ℝ) < k + 1 := by nlinarith [hs.1]
    have h1' : (a : ℤ) < m := by exact_mod_cast h1
    have h2' : m < (k : ℤ) + 1 := by exact_mod_cast h2
    exact ⟨m.toNat, ⟨by omega, by omega⟩, by omega⟩
  · rintro ⟨n, ⟨hn1, hn2⟩, rfl⟩
    have hn1' : (a : ℝ) + 1 ≤ n := by exact_mod_cast hn1
    have hn2' : (n : ℝ) ≤ k := by exact_mod_cast hn2
    have hθ : 1 / 4 ≤ θ := by
      by_contra hne
      have := hend ▸ hanti (not_le.1 hne).le
      nlinarith
    push_cast
    refine ⟨mem_uIcc.2 (Or.inl ⟨by norm_num, hθ⟩), mem_uIcc.2 (Or.inl ⟨?_, ?_⟩)⟩ <;> nlinarith

end WindingFrame

end FloerAnalysis.Surgery
