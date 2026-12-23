/-
The discs at the vertices beside a generator of a winding triple are seen at the test points.
-/
import Canon.Lemmas.FloerAnalysis.Stab.DiscAvoidance
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.ConfinedBands
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingDiagCount
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleLimitAtComplexStructure

/-!
# Discs at the vertices beside a generator

A holomorphic disc of `Sym^d(j)` between two families of a winding triple with an end at a vertex
beside a generator, of multiplicity zero at the test points, has one component in each band, and
the lift of each to the strip has its boundary on two of the edges.  From every point of the
region where the lift may lie a path avoids the two edges and leaves the region, so the lift is
constant.  Thus every non-constant such disc has a positive multiplicity at a test point, although
the triangle that winds round the band of the meridian may cover a region of two of the families.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.hasPositiveDiscsAt_diag_left`,
  `hasPositiveDiscsAt_diag_right`, `hasPositiveDiscsAt_diag_theta`: the discs at the three vertices.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric HeegaardFloer Manifold3 SymmetricProductSpace

noncomputable section

namespace FloerAnalysis

namespace Surgery.WindingFrame

open Isotopy (IsBand mem_bandStrip mapsTo_graphTriangle graphTriangle cutTriangle)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) {a b : ℕ} {σ : Fin d → Circle} {k : ℕ}
  (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) (hk : k ≤ a + b)

include hσ hk in
omit [RiemannSurface S] [Nonempty S] in
/-- **The lift of a confined component.**  From a point of the triangle over a band it stays at
heights of at most one half and, off the band of the meridian, in the triangle. -/
theorem exists_diagLift {j : Fin d} {f : ℂ → S} (hf : ContinuousOn f (closedBall 0 1))
    (hfK : MapsTo f (closedBall 0 1) (F.band j '' F.diagTriangle a b σ k j)) {z₀ : ℂ}
    (hz₀ : z₀ ∈ closedBall (0 : ℂ) 1) {e : ℝ × ℝ} (he : e ∈ F.diagTriangle a b σ k j)
    (hfe : F.band j e = f z₀) :
    ∃ w : ℂ → ℝ × ℝ, ContinuousOn w (closedBall 0 1) ∧ MapsTo w (closedBall 0 1) bandStrip ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, F.band j (w z) = f z) ∧ w z₀ = e ∧
      MapsTo w (closedBall 0 1)
        {p | |p.2| ≤ 1 / 2 ∧ (j ≠ F.μ → p ∈ F.diagTriangle a b σ k j)} := by
  have hT : ∀ {p : ℝ × ℝ}, p ∈ F.diagTriangle a b σ k j → |p.2| < 1 := fun hp =>
    F.abs_snd_lt_one_of_mem_diagTriangle hσ hk hp
  obtain ⟨w, hwc, hws, hwf, hwe⟩ := (F.isBand j).exists_discLift hf
    (hfK.mono_right (image_mono fun p hp => mem_bandStrip.2 (hT hp))) hz₀
    (mem_bandStrip.2 (hT he)) hfe
  have hper : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ m : ℤ,
      ((w z).1 + m * (2 * π), (w z).2) ∈ F.diagTriangle a b σ k j := fun z hz => by
    obtain ⟨p, hp, hpe⟩ := hfK hz
    obtain ⟨h2, n, hn⟩ := (F.isBand j).injective p (w z) (hT hp) (mem_bandStrip.1 (hws hz))
      (hpe.trans (hwf z hz).symm)
    exact ⟨n, by rwa [← eq_add_of_sub_eq' hn, ← h2]⟩
  refine ⟨w, hwc, hws, hwf, hwe, fun z hz => ⟨?_, fun hj => ?_⟩⟩
  · obtain ⟨m, hm⟩ := hper z hz
    have h := F.abs_snd_le_half_of_mem_diagTriangle hσ hk hm
    exact h
  · rw [diagTriangle, if_neg hj] at he hper ⊢
    exact mapsTo_graphTriangle (F.diagLevel_mem_of_ne hσ hj).1
      (convex_closedBall (0 : ℂ) 1).isPreconnected hwc hper hz₀ (hwe ▸ he) hz

variable {t : ℝ} {ht : |t| ≤ 1 / 4} {h0 : t ≠ 0}

include hσ hk in
/-- Discs at a vertex over points of the triangles are seen at the test points when every confined
lift from such a point with boundary on the two families is constant. -/
theorem hasPositiveDiscsAt_of_confined {i l : Fin 3}
    {g : (F.tripleAt a b ht h0).Generator i l} {e : Fin d → ℝ × ℝ}
    (he : ∀ j, e j ∈ F.diagTriangle a b σ k j)
    (hg : g.1 = SymmetricProductSpace.mk fun j => F.band j (e j))
    (hedge : ∀ (j : Fin d) (w : ℂ → ℝ × ℝ) (z₀ : ℂ), (z₀ = -Complex.I ∨ z₀ = Complex.I) →
      ContinuousOn w (closedBall 0 1) → MapsTo w (closedBall 0 1) bandStrip → w z₀ = e j →
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re →
        F.band j (w z) ∈ circleSet (M := S) ((F.tripleAt a b ht h0).curve i)) →
      (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 →
        F.band j (w z) ∈ circleSet (M := S) ((F.tripleAt a b ht h0).curve l)) →
      ∃ Γ : Set (ℝ × ℝ), (∀ z : ℂ, ‖z‖ = 1 → w z ∈ Γ) ∧ interior Γ = ∅ ∧
        ∀ p ∈ {p : ℝ × ℝ | |p.2| ≤ 1 / 2 ∧ (j ≠ F.μ → p ∈ F.diagTriangle a b σ k j)}, p ∉ Γ →
          ∃ Z, IsPreconnected Z ∧ p ∈ Z ∧ Disjoint Z Γ ∧
            ¬ Z ⊆ {p : ℝ × ℝ | |p.2| ≤ 1 / 2 ∧ (j ≠ F.μ → p ∈ F.diagTriangle a b σ k j)}) :
    (F.tripleAt a b ht h0).HasPositiveDiscsAt (F.diagTestPoints a b σ k ht h0) g := by
  intro q q' φ hq u hu hne
  by_contra hno
  push Not at hno
  have hoff : ∀ p : (F.tripleAt a b ht h0).Surface, p ∈ F.diagTestPoints a b σ k ht h0 → ∀ c,
      p ∉ (range ∘ (F.tripleAt a b ht h0).curve i) c ∧
        p ∉ (range ∘ (F.tripleAt a b ht h0).curve l) c := fun p hp c =>
    ⟨(F.tripleAt a b ht h0).notMem_circle (F.diagTestPoints_off hp) i c,
      (F.tripleAt a b ht h0).notMem_circle (F.diagTestPoints_off hp) l c⟩
  have hmult : ∀ p : (F.tripleAt a b ht h0).Surface, p ∈ F.diagTestPoints a b σ k ht h0 →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ (F.tripleAt a b ht h0).curve i)
        (range ∘ (F.tripleAt a b ht h0).curve l) p φ 0 := fun p hp => by
    obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (fun c => (hoff p hp c).1)
      (fun c => (hoff p hp c).2) φ
    have hle : n ≤ 0 := not_lt.1 fun h => hno p hp n h hn
    have hnn : 0 ≤ n := MultiAnalyticData.disc_multiplicity_nonneg_complexStructure hu (fun h => by
      obtain ⟨c, hc | hc⟩ := mem_iUnion.1 h
      exacts [(hoff p hp c).1 hc, (hoff p hp c).2 hc]) hn
    obtain rfl : n = 0 := le_antisymm hle hnn
    exact hn
  obtain ⟨-, hW, hφ, hhol⟩ := hu
  have havoid : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 →
      ∀ p : (F.tripleAt a b ht h0).Surface, p ∈ F.diagTestPoints a b σ k ht h0 →
        p ∉ points (u z) := fun z _ p hp =>
    Stab.notMem_points_of_multiplicity_zero (fun c => (hoff p hp c).1) (fun c => (hoff p hp c).2)
      ⟨univ, isOpen_univ, fun _ _ => trivial, fun _ _ _ _ _ => rfl⟩ hW hhol
      (hφ.symm ▸ hmult p hp) z
  obtain ⟨z₀, hz₀, hstart⟩ : ∃ z₀ : ℂ, (z₀ = -Complex.I ∨ z₀ = Complex.I) ∧
      ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = z₀ →
        u z = SymmetricProductSpace.mk fun j => F.band j (e j) := by
    rcases hq with rfl | rfl
    · exact ⟨_, Or.inl rfl, fun z hz => (hW.1 z hz).trans hg⟩
    · exact ⟨_, Or.inr rfl, fun z hz => (hW.2.1 z hz).trans hg⟩
  have hz₀b : z₀ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2
    (by rcases hz₀ with rfl | rfl <;> simp)
  choose Ψ hΨ using F.exists_isDiagTriangle hσ hk (a := a) (b := b)
  set K : Fin d → Set S := fun j => F.band j '' F.diagTriangle a b σ k j
  have hKc : ∀ j, IsCompact (K j) := fun j => by
    refine IsCompact.image ?_ (F.isBand j).contMDiff.continuous
    rw [← (hΨ j).bijOn.image_eq]
    exact (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hΨ j).continuousOn
  have hdisj : Pairwise (Function.onFun Disjoint K) := fun j j' hne => disjoint_left.2
    fun s hj hj' => by
      obtain ⟨p, hp, rfl⟩ := hj
      obtain ⟨p', hp', he'⟩ := hj'
      exact hne (F.band_disjoint j' j p' p (F.abs_snd_lt_one_of_mem_diagTriangle hσ hk hp')
        (F.abs_snd_lt_one_of_mem_diagTriangle hσ hk hp) he').symm
  change C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) at u
  have hu' : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u := hhol
  obtain ⟨f, hfc, hfK, hfd, hfu, hfp⟩ := exists_components_of_avoids hKc hdisj hu'
    (p₀ := fun j => F.band j (e j)) (fun j => ⟨_, he j, rfl⟩) hz₀b hstart
    (fun s hs => closure_mono subset_union_right
      ((F.tripleAt a b ht h0).dense_compl_curves.open_subset_closure_inter
        (F.isOpen_outsideDiag hσ hk) hs)) havoid
  have hconst : ∀ (j : Fin d) (z z' : closedBall (0 : ℂ) 1), f j z = f j z' := by
    intro j z z'
    obtain ⟨w, hwc, hws, hwf, hwe, hwM⟩ := F.exists_diagLift hσ hk (hfc j) (hfK j) hz₀b (he j)
      (hfp ⟨z₀, hz₀b⟩ _ (fun j' => ⟨_, he j', rfl⟩) (hstart ⟨z₀, hz₀b⟩ rfl) j).symm
    have hedges : ∀ {m : Fin 3} (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1),
        u ⟨z, hz⟩ ∈ torus (range ∘ (F.tripleAt a b ht h0).curve m) →
        F.band j (w z) ∈ circleSet (M := S) ((F.tripleAt a b ht h0).curve m) := fun z hz h =>
      mem_circleSet_of_mem_torus h (by rw [hfu, hwf z hz]; exact mem_points_mk.2 ⟨j, rfl⟩)
    obtain ⟨Γ, hb, hΓ, hesc⟩ := hedge j w z₀ hz₀ hwc hws hwe
      (fun z hz hre => hedges z (mem_closedBall_zero_iff.2 hz.le) (hW.2.2.1 ⟨z, _⟩ hz hre))
      (fun z hz hre => hedges z (mem_closedBall_zero_iff.2 hz.le) (hW.2.2.2 ⟨z, _⟩ hz hre))
    rw [← hwf z z.2, ← hwf z' z'.2]
    refine (F.isBand j).comp_eq_of_confined hwc hws (fun x hx => ?_) hwM hb hΓ hesc z.2 z'.2
    exact (hfd j x hx).congr_of_eventuallyEq
      (mem_of_superset (closedBall_mem_nhds_of_mem hx) hwf)
  obtain ⟨z, z', hzz⟩ := hne
  exact hzz ((hfu z).trans
    ((congrArg SymmetricProductSpace.mk (funext fun j => hconst j z z')).trans (hfu z').symm))

include hσ hk in
/-- The discs at the generator of the winding diagram are seen. -/
theorem hasPositiveDiscsAt_diag_left {x : (F.tripleAt a b ht h0).Generator 0 1}
    (hx : x.1 = SymmetricProductSpace.mk fun j =>
      F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j)) :
    (F.tripleAt a b ht h0).HasPositiveDiscsAt (F.diagTestPoints a b σ k ht h0) x := by
  refine F.hasPositiveDiscsAt_of_confined hσ hk
    (e := fun j => (F.diagLevel σ k j, F.diagHeight a b σ k j)) (fun j => ?_)
    (hx.trans (congrArg SymmetricProductSpace.mk
      (funext fun j => (F.band_diagHeight hσ hk j).symm)))
    fun j w z₀ hz₀ hwc hws hwe hA hB => ?_
  · obtain ⟨Ψ, hΨ⟩ := F.exists_isDiagTriangle hσ hk j
    exact hΨ.apply_x ▸ hΨ.bijOn.mapsTo (by simp)
  set L := F.diagLevel σ k j
  have hz₀1 : ‖z₀‖ = 1 ∧ z₀.re = 0 := by rcases hz₀ with rfl | rfl <;> simp
  have hwA : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (w z).1 = L := fun z hz hre => by
    have hs : {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} ⊆ closedBall (0 : ℂ) 1 := fun z h =>
      mem_closedBall_zero_iff.2 h.1.le
    rw [F.fst_eq_of_lower j isPreconnected_rightArc (hwc.mono hs) (hws.mono_left hs)
      (fun z h => hA z h.1 h.2) (x := z) (y := z₀) ⟨hz, hre⟩ ⟨hz₀1.1, hz₀1.2.ge⟩, hwe]
  have hup : ∀ (Γ : Set (ℝ × ℝ)) {p : ℝ × ℝ},
      (∀ r ∈ uIcc p.2 (3 / 4), (p.1, r) ∉ Γ) ∨ (∀ r ∈ uIcc p.2 (-(3 / 4)), (p.1, r) ∉ Γ) →
      ∃ Z, IsPreconnected Z ∧ p ∈ Z ∧ Disjoint Z Γ ∧
        ¬ Z ⊆ {p : ℝ × ℝ | |p.2| ≤ 1 / 2 ∧ (j ≠ F.μ → p ∈ F.diagTriangle a b σ k j)} := by
    rintro Γ p (h | h)
    all_goals
      exact exists_preconnected_escape (γ := fun r => (p.1, r))
        (continuous_const.prodMk continuous_id).continuousOn rfl h (fun h' => by norm_num at h')
  have hs : {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0} ⊆ closedBall (0 : ℂ) 1 := fun z h =>
    mem_closedBall_zero_iff.2 h.1.le
  rcases eq_or_ne j F.μ with rfl | hj
  · obtain ⟨hL, -⟩ := F.diagLevel_mem_self hσ (a := a) (b := b) hk
    have hend : F.windingLevel a b (F.diagHeight a b σ k F.μ) = L := by
      rw [diagHeight, if_pos rfl]
      exact ((F.windingLevel_eq_iff a b hL).2.1 _).2 rfl
    refine ⟨{p | p.1 = L} ∪ {p | p.1 = F.windingLevel a b p.2}, fun z hz => ?_, ?_,
      fun p hp hpΓ => ?_⟩
    · rcases le_total 0 z.re with hre | hre
      · exact Or.inl (hwA z hz hre)
      · have h := F.fst_eq_of_winding a b isPreconnected_leftArc (hwc.mono hs) (hws.mono_left hs)
          (fun z h => hB z h.1 h.2) (x := z) (y := z₀) ⟨hz, hre⟩ ⟨hz₀1.1, hz₀1.2.le⟩
        rw [hwe, hend, sub_self, sub_eq_zero] at h
        exact Or.inr h
    · rw [interior_union_isClosed_of_interior_empty
        (isClosed_eq continuous_fst continuous_const) (interior_fst_graph_eq_empty _)]
      exact interior_fst_graph_eq_empty fun _ => L
    · simp only [mem_union, mem_ofPred_eq, not_or] at hpΓ
      refine hup _ ?_
      have h3 := abs_le.1 hp.1
      rcases lt_or_gt_of_ne hpΓ.2 with h | h
      · refine Or.inr fun r hr => ?_
        rw [uIcc_of_ge (by linarith)] at hr
        simp only [mem_union, mem_ofPred_eq, not_or]
        exact ⟨hpΓ.1, (h.trans_le (F.antitone_windingLevel a b hr.2)).ne⟩
      · refine Or.inl fun r hr => ?_
        rw [uIcc_of_le (by linarith)] at hr
        simp only [mem_union, mem_ofPred_eq, not_or]
        exact ⟨hpΓ.1, (lt_of_le_of_lt (F.antitone_windingLevel a b hr.1) h).ne'⟩
  · refine ⟨{p | p.1 = L} ∪ {p | p.2 = translateHeight p.1}, fun z hz => ?_, ?_,
      fun p hp hpΓ => ?_⟩
    · rcases le_total 0 z.re with hre | hre
      · exact Or.inl (hwA z hz hre)
      · exact Or.inr (F.snd_eq_of_winding a b hj (hws (hs ⟨hz, hre⟩)) (hB z hz hre))
    · rw [interior_union_isClosed_of_interior_empty
        (isClosed_eq continuous_fst continuous_const) (interior_snd_graph_eq_empty _)]
      exact interior_fst_graph_eq_empty fun _ => L
    · simp only [mem_union, mem_ofPred_eq, not_or] at hpΓ
      refine hup _ ?_
      have h3 := abs_le.1 hp.1
      rcases lt_or_gt_of_ne hpΓ.2 with h | h
      · refine Or.inr fun r hr => ?_
        rw [uIcc_of_ge (by linarith)] at hr
        simp only [mem_union, mem_ofPred_eq, not_or]
        exact ⟨hpΓ.1, (hr.2.trans_lt h).ne⟩
      · refine Or.inl fun r hr => ?_
        rw [uIcc_of_le (by linarith)] at hr
        simp only [mem_union, mem_ofPred_eq, not_or]
        exact ⟨hpΓ.1, (h.trans_le hr.1).ne'⟩

include hσ hk in
/-- The discs at the generator of the knot's diagram are seen. -/
theorem hasPositiveDiscsAt_diag_right {v : (F.tripleAt a b ht h0).Generator 0 2}
    (hv : v.1 = SymmetricProductSpace.mk fun j => F.core j (σ j)) :
    (F.tripleAt a b ht h0).HasPositiveDiscsAt (F.diagTestPoints a b σ k ht h0) v := by
  refine F.hasPositiveDiscsAt_of_confined hσ hk
    (e := fun j => (F.diagLevel σ k j, 0)) (fun j => ?_)
    (hv.trans (congrArg SymmetricProductSpace.mk (funext fun j => (F.band_diagLevel_zero j).symm)))
    fun j w z₀ hz₀ hwc hws hwe hA hC => ?_
  · obtain ⟨Ψ, hΨ⟩ := F.exists_isDiagTriangle hσ hk j
    exact hΨ.apply_v ▸ hΨ.bijOn.mapsTo (by simp)
  set L := F.diagLevel σ k j
  have hz₀1 : ‖z₀‖ = 1 ∧ z₀.re = 0 := by rcases hz₀ with rfl | rfl <;> simp
  refine ⟨{p | p.1 = L} ∪ {p | p.2 = (fun _ : ℝ => (0 : ℝ)) p.1}, fun z hz => ?_, ?_,
    fun p hp hpΓ => ?_⟩
  · rcases le_total 0 z.re with hre | hre
    · have hs : {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} ⊆ closedBall (0 : ℂ) 1 := fun z h =>
        mem_closedBall_zero_iff.2 h.1.le
      refine Or.inl ?_
      show (w z).1 = L
      rw [F.fst_eq_of_lower j isPreconnected_rightArc (hwc.mono hs) (hws.mono_left hs)
        (fun z h => hA z h.1 h.2) (x := z) (y := z₀) ⟨hz, hre⟩ ⟨hz₀1.1, hz₀1.2.ge⟩, hwe]
    · exact Or.inr (F.snd_eq_zero_of_core j (hws (mem_closedBall_zero_iff.2 hz.le))
        (hC z hz hre))
  · exact (interior_union_isClosed_of_interior_empty (isClosed_eq continuous_fst continuous_const)
      (interior_snd_graph_eq_empty fun _ => (0 : ℝ))).trans (interior_fst_graph_eq_empty fun _ => L)
  · simp only [mem_union, mem_ofPred_eq, not_or] at hpΓ
    have h3 := abs_le.1 hp.1
    rcases lt_or_gt_of_ne hpΓ.2 with h | h
    · refine exists_preconnected_escape (γ := fun r => (p.1, r))
        (continuous_const.prodMk continuous_id).continuousOn rfl (r₁ := -(3 / 4))
        (fun r hr => ?_) (fun h' => by norm_num at h')
      rw [uIcc_of_ge (by linarith)] at hr
      simp only [mem_union, mem_ofPred_eq, not_or]
      exact ⟨hpΓ.1, (hr.2.trans_lt h).ne⟩
    · refine exists_preconnected_escape (γ := fun r => (p.1, r))
        (continuous_const.prodMk continuous_id).continuousOn rfl (r₁ := 3 / 4)
        (fun r hr => ?_) (fun h' => by norm_num at h')
      rw [uIcc_of_le (by linarith)] at hr
      simp only [mem_union, mem_ofPred_eq, not_or]
      exact ⟨hpΓ.1, (h.trans_le hr.1).ne'⟩

include hσ hk in
/-- The discs at the distinguished point are seen: over the other bands a path along a multiple of
the translate leaves the triangle at the radius of the generator. -/
theorem hasPositiveDiscsAt_diag_theta {y : (F.tripleAt a b ht h0).Generator 1 2}
    (hy : y.1 = F.theta a b) :
    (F.tripleAt a b ht h0).HasPositiveDiscsAt (F.diagTestPoints a b σ k ht h0) y := by
  refine F.hasPositiveDiscsAt_of_confined hσ hk
    (e := fun j => (F.coreVertex a b j, 0)) (fun j => ?_)
    (hy.trans (congrArg SymmetricProductSpace.mk (funext fun j => (F.band_coreVertex j).symm)))
    fun j w z₀ hz₀ hwc hws hwe hB hC => ?_
  · obtain ⟨Ψ, hΨ⟩ := F.exists_isDiagTriangle hσ hk j
    exact hΨ.apply_y ▸ hΨ.bijOn.mapsTo (by simp)
  have hz₀1 : ‖z₀‖ = 1 ∧ z₀.re = 0 := by rcases hz₀ with rfl | rfl <;> simp
  have hwC : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → (w z).2 = 0 := fun z hz hre =>
    F.snd_eq_zero_of_core j (hws (mem_closedBall_zero_iff.2 hz.le)) (hC z hz hre)
  rcases eq_or_ne j F.μ with rfl | hj
  · have hs : {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} ⊆ closedBall (0 : ℂ) 1 := fun z h =>
      mem_closedBall_zero_iff.2 h.1.le
    refine ⟨{p | p.1 = F.windingLevel a b p.2} ∪ {p | p.2 = (fun _ : ℝ => (0 : ℝ)) p.1},
      fun z hz => ?_, ?_, fun p hp hpΓ => ?_⟩
    · rcases le_total 0 z.re with hre | hre
      · have h := F.fst_eq_of_winding a b isPreconnected_rightArc (hwc.mono hs) (hws.mono_left hs)
          (fun z h => hB z h.1 h.2) (x := z) (y := z₀) ⟨hz, hre⟩ ⟨hz₀1.1, hz₀1.2.ge⟩
        rw [hwe, coreVertex, if_pos rfl, sub_self, sub_eq_zero] at h
        exact Or.inl h
      · exact Or.inr (hwC z hz hre)
    · exact (interior_union_isClosed_of_interior_empty (isClosed_eq continuous_fst
        ((F.differentiable_windingLevel a b).continuous.comp continuous_snd))
        (interior_snd_graph_eq_empty fun _ => (0 : ℝ))).trans
        (interior_fst_graph_eq_empty (F.windingLevel a b))
    · simp only [mem_union, mem_ofPred_eq, not_or] at hpΓ
      have h3 := abs_le.1 hp.1
      set c := p.1 - F.windingLevel a b p.2
      have hc : c ≠ 0 := sub_ne_zero.2 hpΓ.1
      set γ : ℝ → ℝ × ℝ := fun r => (F.windingLevel a b r + c, r)
      have hγ : Continuous γ :=
        ((F.differentiable_windingLevel a b).continuous.add continuous_const).prodMk continuous_id
      have h₀ : γ p.2 = p := Prod.ext (by simp [γ, c]) rfl
      rcases lt_or_gt_of_ne hpΓ.2 with h | h
      · refine exists_preconnected_escape (r₁ := -(3 / 4)) hγ.continuousOn h₀ (fun r hr => ?_)
          (fun h' => by norm_num [γ] at h')
        rw [uIcc_of_ge (by linarith)] at hr
        simp only [mem_union, mem_ofPred_eq, not_or, γ, add_eq_left]
        exact ⟨hc, (hr.2.trans_lt h).ne⟩
      · refine exists_preconnected_escape (r₁ := 3 / 4) hγ.continuousOn h₀ (fun r hr => ?_)
          (fun h' => by norm_num [γ] at h')
        rw [uIcc_of_le (by linarith)] at hr
        simp only [mem_union, mem_ofPred_eq, not_or, γ, add_eq_left]
        exact ⟨hc, (h.trans_le hr.1).ne'⟩
  · refine ⟨{p | p.2 = translateHeight p.1} ∪ {p | p.2 = (fun _ : ℝ => (0 : ℝ)) p.1},
      fun z hz => ?_, ?_, fun p hp hpΓ => ?_⟩
    · rcases le_total 0 z.re with hre | hre
      · exact Or.inl (F.snd_eq_of_winding a b hj (hws (mem_closedBall_zero_iff.2 hz.le))
          (hB z hz hre))
      · exact Or.inr (hwC z hz hre)
    · exact (interior_union_isClosed_of_interior_empty
        (isClosed_eq continuous_snd (translateHeight_spec.1.continuous.comp continuous_fst))
        (interior_snd_graph_eq_empty fun _ => (0 : ℝ))).trans
        (interior_snd_graph_eq_empty translateHeight)
    · simp only [mem_union, mem_ofPred_eq, not_or] at hpΓ
      obtain ⟨hL, hLπ⟩ := F.diagLevel_mem_of_ne hσ (k := k) hj
      set L := F.diagLevel σ k j
      have hpT : p ∈ graphTriangle translateHeight L := by
        have := hp.2 hj
        rwa [diagTriangle, if_neg hj] at this
      have hh : translateHeight p.1 ≠ 0 := fun h => hpΓ.2 (by simpa [h] using hpT.2)
      have hπ := Real.pi_pos
      have hsπ : p.1 ≠ π := fun h => hh (by rw [h, translateHeight, Real.sin_pi, zero_div])
      obtain ⟨s₁, hs₁, hout⟩ : ∃ s₁ : ℝ,
          uIcc p.1 s₁ ⊆ Ioo 0 (2 * π) \ {π} ∧ s₁ ∉ uIcc L π := by
        have hs := hpT.1
        rcases lt_or_gt_of_ne hLπ with h | h
        · rw [uIcc_of_le h.le] at hs
          refine ⟨L / 2, fun r hr => ?_, ?_⟩
          · rw [uIcc_of_ge (by linarith [hL.1, hs.1])] at hr
            have := lt_of_le_of_ne hs.2 hsπ
            exact ⟨⟨by linarith [hL.1, hr.1], by linarith [hr.2]⟩,
              fun hrπ : r = π => by linarith [hr.2]⟩
          · rw [uIcc_of_le h.le, mem_Icc]
            exact fun h' => by linarith [h'.1, hL.1]
        · rw [uIcc_of_ge h.le] at hs
          refine ⟨(L + 2 * π) / 2, fun r hr => ?_, ?_⟩
          · rw [uIcc_of_le (by linarith [hL.2, hs.2])] at hr
            have := lt_of_le_of_ne hs.1 hsπ.symm
            exact ⟨⟨by linarith [hr.1], by linarith [hL.2, hr.2]⟩,
              fun hrπ : r = π => by linarith [hr.1]⟩
          · rw [uIcc_of_ge h.le, mem_Icc]
            exact fun h' => by linarith [h'.2, hL.2]
      set c := p.2 / translateHeight p.1
      refine exists_preconnected_escape (γ := fun r => (r, c * translateHeight r))
        (continuous_id.prodMk (continuous_const.mul translateHeight_spec.1.continuous)).continuousOn
        (r₁ := s₁) (Prod.ext rfl (div_mul_cancel₀ _ hh)) (fun r hr => ?_) (fun h' => ?_)
      · have hr0 := translateHeight_ne_zero (hs₁ hr).1 (hs₁ hr).2
        simp only [mem_union, mem_ofPred_eq, not_or, mul_eq_zero, hr0, or_false]
        refine ⟨fun h => hpΓ.1 ?_, fun h => hpΓ.2 ?_⟩
        · rw [mul_eq_right₀ hr0] at h
          exact eq_of_div_eq_one h
        · exact ((div_eq_zero_iff.1 h).resolve_right hh)
      · have h'' := h'.2 hj
        rw [diagTriangle, if_neg hj] at h''
        exact hout h''.1

end Surgery.WindingFrame

end FloerAnalysis
