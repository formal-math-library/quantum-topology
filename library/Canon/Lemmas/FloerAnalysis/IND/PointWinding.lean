/-
The winding about the divisor of a point as a winding of glued local functions.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Basic
import Canon.Lemmas.FloerAnalysis.IND.Glued

/-!
# The winding about the divisor of a point

Let `u` be a disc in the symmetric product of a Riemann surface and `w` a point of the surface.
The lines of the divisor of `w` have in a chart `φ` around `w` a continuous vector whose first
coordinate at the point `p` is `φ p - φ w`; changing the chart multiplies it by the slope.  So
the first coordinate of a section of the lines along `u` is glued from the products of the
differences `φ w - φ p` over the points of `u`, the resultants with `w`, up to a sign.

## Main results

* `FloerAnalysis.IND.hasWindingAt_iff_of_isGlued`: the winding about the divisor of `w` is the
  winding of a function glued from the resultants with `w`.
-/

noncomputable section

namespace FloerAnalysis

namespace IND

open Set Metric SymmetricProductSpace HeegaardFloer HeegaardFloer.ModelDisk
  HeegaardFloer.DivisorLift
open scoped Manifold ContDiff Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {w p : S}
  {φ ψ : OpenPartialHomeomorph S ℂ}

open Classical in
/-- The factor from the vector of a point about `w` to one whose first coordinate is the
difference of the coordinates in the chart `φ`. -/
def pointScale (φ : OpenPartialHomeomorph S ℂ) (w p : S) : ℂ :=
  if p ∈ (chartAt ℂ w).source then chartSlope (chartAt ℂ w) φ w p else φ p - φ w

/-- The first coordinate of the scaled vector is the difference of the coordinates. -/
theorem pointScale_mul_fst : pointScale φ w p * (pointPair w p).1 = φ p - φ w := by
  unfold pointScale pointPair
  split_ifs with hp
  · exact (sub_eq_chartSlope_mul (mem_chart_source ℂ w) hp).symm
  · exact mul_one _

/-- The factor is not zero where the chart is defined. -/
theorem pointScale_ne_zero [RiemannSurface S] (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hw : w ∈ φ.source) (hp : p ∈ φ.source) : pointScale φ w p ≠ 0 := by
  unfold pointScale
  split_ifs with h
  · exact chartSlope_ne_zero (IsManifold.chart_mem_maximalAtlas w) hφ (mem_chart_source ℂ w) hw
      h hp
  · exact sub_ne_zero.2 fun e => h (φ.injOn hp hw e ▸ mem_chart_source ℂ w)

/-- Changing the chart multiplies the factor by the slope. -/
theorem pointScale_change [RiemannSurface S] (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hwφ : w ∈ φ.source) (hwψ : w ∈ ψ.source)
    (hp : p ∈ φ.source) : pointScale ψ w p = chartSlope φ ψ w p * pointScale φ w p := by
  unfold pointScale
  split_ifs with h
  · exact chartSlope_trans (IsManifold.chart_mem_maximalAtlas w) hφ hψ (mem_chart_source ℂ w) hwφ
      hwψ h hp
  · exact sub_eq_chartSlope_mul hwφ hp

/-- The scaled vector is continuous on the chart. -/
theorem continuousOn_pointScale_smul [RiemannSurface S]
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hw : w ∈ φ.source) :
    ContinuousOn (fun p => pointScale φ w p • pointPair w p) φ.source := fun p hp => by
  refine ContinuousAt.continuousWithinAt ?_
  by_cases h : p ∈ (chartAt ℂ w).source
  · have hopen := (chartAt ℂ w).open_source.inter φ.open_source
    have hc := (continuousOn_chartSlope (IsManifold.chart_mem_maximalAtlas w) hφ).comp
      (f := fun q => (w, q)) (continuous_const.prodMk continuous_id).continuousOn
      fun q (hq : q ∈ (chartAt ℂ w).source ∩ φ.source) => ⟨⟨mem_chart_source ℂ w, hw⟩, hq⟩
    refine ((hc.smul ((continuousOn_pointPair w).mono inter_subset_left)).continuousAt
      (hopen.mem_nhds ⟨h, hp⟩)).congr ?_
    filter_upwards [hopen.mem_nhds ⟨h, hp⟩] with q hq
    simp only [pointScale, if_pos hq.1]
    rfl
  · have hcore : p ∉ core w := fun hc => h (core_subset w hc)
    have hopen := φ.open_source.inter (isClosed_core w).isOpen_compl
    refine ((((φ.continuousOn.mono inter_subset_left).sub (continuousOn_const (c := φ w))).prodMk
      (continuousOn_const (c := (0 : ℂ)))).continuousAt (hopen.mem_nhds ⟨hp, hcore⟩)).congr ?_
    filter_upwards [hopen.mem_nhds ⟨hp, hcore⟩] with q hq
    refine Prod.ext (pointScale_mul_fst (φ := φ)).symm ?_
    show (0 : ℂ) = pointScale φ w q * (pointPair w q).2
    rw [pointPair]
    split_ifs with hs
    · rw [max_eq_right (by linarith [radius_lt_of_notMem_core w hs hq.2]),
        Complex.ofReal_zero, mul_zero]
    · exact (mul_zero _).symm

/-- The vector of an unordered tuple with first coordinate the product of the differences of the
coordinates in `φ`. -/
def scaledVec (φ : OpenPartialHomeomorph S ℂ) (w : S) (A : SymmetricProductSpace S d)
    (i : Fin (d + 1)) : ℂ :=
  pointsProd (fun p =>
    (pointScale φ w p • pointPair w p).1 + (i : ℕ) * (pointScale φ w p • pointPair w p).2) A

/-- On the class of a tuple it is a multiple of the vector of the tuple. -/
theorem scaledVec_mk (p : Fin d → S) :
    scaledVec φ w (mk p) = (∏ k, pointScale φ w (p k)) • coordVec w p := by
  rw [coordVec, ← tupleVec_smul]
  exact funext fun i => pointsProd_mk _ _

/-- Its first coordinate is the resultant with `w`, up to a sign. -/
theorem scaledVec_zero (A : SymmetricProductSpace S d) :
    scaledVec φ w A 0 = (-1) ^ d * resultant φ A (mk fun _ : Fin 1 => w) := by
  obtain ⟨p, rfl⟩ := mk_surjective A
  have h : ∀ k, φ (p k) - φ w = (-1) * (φ w - φ (p k)) := fun k => by ring
  simp only [scaledVec_mk, coordVec, Pi.smul_apply, smul_eq_mul, tupleVec_zero,
    ← Finset.prod_mul_distrib, pointScale_mul_fst, resultant, pairProd_mk, Fin.prod_univ_one, h]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- It is continuous where all points lie in the chart. -/
theorem continuousOn_scaledVec [RiemannSurface S]
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hw : w ∈ φ.source) :
    ContinuousOn (scaledVec (d := d) φ w) {A | ∀ x ∈ points A, x ∈ φ.source} :=
  continuousOn_pi.2 fun _ => continuousOn_pointsProd φ.open_source <|
    ((continuous_fst.comp_continuousOn (continuousOn_pointScale_smul hφ hw))).add
      (continuousOn_const.mul
        (continuous_snd.comp_continuousOn (continuousOn_pointScale_smul hφ hw)))

variable [RiemannSurface S] [Nonempty S]

omit [Nonempty S] in
/-- The first coordinate of a section of the lines along a map is glued from the resultants
with `w`. -/
theorem isGlued_apply_zero {E : Type*} [NormedAddCommGroup E] {K : Set E}
    {f : E → SymmetricProductSpace S d} (hf : ContinuousOn f K) {G : E → Fin (d + 1) → ℂ}
    (hG : ContinuousOn G K)
    (hGl : ∀ z ∈ K, ∀ p, mk p = f z → ∃ a : ℂ, a ≠ 0 ∧ G z = a • coordVec w p) :
    IsGlued K f (fun _ => mk fun _ : Fin 1 => w)
      (fun φ z => resultant φ.1 (f z) (mk fun _ : Fin 1 => w)) (fun z => G z 0) := by
  set L := fun (φ : IsManifold.maximalAtlas 𝓘(ℂ) ω S) z => scaledVec φ.1 w (f z) with hL
  set s := fun φ z => pairing (L φ z) (G z) / pairing (L φ z) (L φ z) with hs
  have hwmem : ∀ {φ : IsManifold.maximalAtlas 𝓘(ℂ) ω S} {z},
      z ∈ chartDomain f (fun _ => mk fun _ : Fin 1 => w) φ → w ∈ φ.1.source :=
    fun h => h.2 w (mem_points_mk.2 ⟨0, rfl⟩)
  have key : ∀ φ, ∀ z ∈ K, z ∈ chartDomain f (fun _ => mk fun _ : Fin 1 => w) φ →
      L φ z ≠ 0 ∧ s φ z ≠ 0 ∧ G z = s φ z • L φ z := fun φ z hz h => by
    obtain ⟨p, hp⟩ := mk_surjective (f z)
    obtain ⟨a, ha, hGa⟩ := hGl z hz p hp
    have hne : (∏ k, pointScale φ.1 w (p k)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ =>
      pointScale_ne_zero φ.2 (hwmem h) (h.1 _ (hp ▸ mem_points_mk.2 ⟨k, rfl⟩))
    have hLz : L φ z = (∏ k, pointScale φ.1 w (p k)) • coordVec w p := by
      simp only [hL, ← hp, scaledVec_mk]
    have hL0 : L φ z ≠ 0 := hLz ▸ smul_ne_zero hne (coordVec_ne_zero w p)
    have hGL : G z = (a / ∏ k, pointScale φ.1 w (p k)) • L φ z := by
      rw [hGa, hLz, smul_smul, div_mul_cancel₀ a hne]
    have hsz : s φ z = a / ∏ k, pointScale φ.1 w (p k) := by
      simp only [hs]
      rw [hGL, pairing_smul_div hL0]
    exact ⟨hL0, hsz ▸ div_ne_zero ha hne, hsz ▸ hGL⟩
  refine IsGlued.smul_loc (u := fun _ => (-1) ^ d)
    (loc := fun φ z => L φ z 0) ⟨s, fun φ z hz h => ⟨?_, (key φ z hz h).2.1⟩, ?_, ?_⟩
    continuousOn_const (fun _ _ => pow_ne_zero _ (by norm_num)) fun φ z _ _ => scaledVec_zero _
  · have hLc : ContinuousWithinAt (L φ) K z :=
      ((continuousOn_scaledVec φ.2 (hwmem h)).continuousAt
        ((isOpen_setOf_forall_mem φ.1.open_source).mem_nhds h.1)).comp_continuousWithinAt (hf z hz)
    have hi : ∀ {H : E → Fin (d + 1) → ℂ}, ContinuousWithinAt H K z →
        ContinuousWithinAt (fun y => pairing (L φ y) (H y)) K z := fun {H} hH =>
      tendsto_finsetSum _ fun i _ => (Complex.continuous_conj.continuousAt.comp_continuousWithinAt
        ((continuous_apply i).continuousAt.comp_continuousWithinAt hLc)).mul
          ((continuous_apply i).continuousAt.comp_continuousWithinAt hH)
    exact (hi (hG z hz)).div (hi hLc) (pairing_self_ne_zero (key φ z hz h).1)
  · intro φ ψ z hz h h'
    obtain ⟨hL0, -, hGφ⟩ := key φ z hz h
    obtain ⟨p, hp⟩ := mk_surjective (f z)
    have hpi : ∀ k, p k ∈ φ.1.source := fun k => h.1 _ (hp ▸ mem_points_mk.2 ⟨k, rfl⟩)
    have hLψ : L ψ z = pairSlope f (fun _ => mk fun _ : Fin 1 => w) φ ψ z • L φ z := by
      simp only [hL, pairSlope, ← hp, scaledVec_mk, smul_smul, pairProd_mk, Fin.prod_univ_one,
        ← Finset.prod_mul_distrib, chartSlope_comm φ.1 ψ.1 (p _) w,
        pointScale_change φ.2 ψ.2 (hwmem h) (hwmem h') (hpi _)]
    have h2 := hGφ.symm.trans (key ψ z hz h').2.2
    rw [hLψ, smul_smul] at h2
    exact smul_left_injective ℂ hL0 h2
  · intro φ z hz h
    exact congrFun (key φ z hz h).2.2 0

/-- The winding of a disc about the divisor of `w` is the winding of a function glued from the
resultants with `w`. -/
theorem hasWindingAt_iff_of_isGlued {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {F : ℂ → ℂ}
    (hF : IsGlued (closedBall 0 1) (diskExtension u) (fun _ => mk fun _ : Fin 1 => w)
      (fun φ z => resultant φ.1 (diskExtension u z) (mk fun _ : Fin 1 => w)) F) {n : ℤ} :
    HasWindingAt w u n ↔ HasWinding F n := by
  have hu := MultiplicityUnique.continuousOn_diskExtension u
  have key : ∀ G : ℂ → Fin (d + 1) → ℂ, ContinuousOn G (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ p, mk p = diskExtension u z →
        ∃ a : ℂ, a ≠ 0 ∧ G z = a • coordVec w p) →
      (HasWinding (fun z => G z 0) n ↔ HasWinding F n) := fun G hG hGl =>
    IsGlued.hasWinding_iff hu continuousOn_const (isGlued_apply_zero hu hG hGl) hF
  constructor
  · rintro ⟨G, hG, hGl, hn⟩
    exact (key G hG hGl).1 hn
  · intro hn
    obtain ⟨G, hG, hGl⟩ := exists_lift w isQuotientMap_mk mk_fibres
      (isCompact_closedBall (0 : ℂ) 1) (fun z hz t ht => (convex_closedBall (0 : ℂ) 1
        ).smul_mem_of_zero_mem (mem_closedBall_self zero_le_one) hz ht) hu
    exact ⟨G, hG, hGl, (key G hG hGl).2 hn⟩

end IND

end FloerAnalysis
