/-
The solutions of the linearised equation on the sides of a collar.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarLinear
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarSides
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LayerOrbit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.PeriodMap

/-!
# The solutions of the linearised equation on a side

Where a connection is critical for a word of layers, the linearised equation is linear and holds
for the covariant derivative of every function.  So on a side with the collar up to a height, a
family of solutions which takes all periods where the connection is flat spans with these all
solutions: the difference of periods is removed beside the side, and what remains has no component
along the lines of the collar in a suitable gauge, hence vanishes across the layers.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_eq_add_covDeriv_below`,
  `CollarLayers.exists_eq_add_covDeriv_above`: solutions with equal periods on the two sides.
* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_eq_velocity_add_covDeriv_below`,
  `CollarLayers.exists_eq_velocity_add_covDeriv_above`: the solutions on the two sides.
-/

noncomputable section

open InstantonFloer.Closed Set Filter
open scoped Manifold ContDiff Quaternion Topology

namespace FarTopology.InstantonClosed.Casson.CollarLayers

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A function with values in the Lie algebra smooth on an open set is near a closed subset the
restriction of one smooth everywhere. -/
private theorem exists_contMDiff_eventuallyEq_of_isClosed {R K : Set M} (hR : IsOpen R)
    (hK : IsClosed K) (hKR : K ⊆ R) {γ : M → ℍ[ℝ]}
    (hγ : ∀ x ∈ R, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ x) (hre : ∀ x ∈ R, (γ x).re = 0) :
    ∃ γ' : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ' ∧ (∀ x, (γ' x).re = 0) ∧
      ∀ x ∈ K, γ' =ᶠ[𝓝 x] γ := by
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := (⊤ : ℕ∞))
    hR.isClosed_compl hK (disjoint_compl_left_iff_subset.2 hKR)
  rw [eventually_nhdsSet_iff_forall] at hχ0 hχ1
  refine ⟨fun x => χ x • γ x, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ R
    · exact (χ.contMDiff x).smul (hγ x hx)
    · refine (contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [hχ0 x hx] with z hz
      simp only [hz, zero_smul]
  · by_cases hx : x ∈ R
    · simp [hre x hx]
    · simp [(hχ0 x hx).self_of_nhds]
  · filter_upwards [hχ1 x hx] with z hz
    simp only [hz, one_smul]

section Frame

variable {o' : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o'}

omit [CompactSpace M] [T2Space M] in
/-- A gauge which kills what remains absorbs it. -/
private theorem eq_add_covDeriv_of_eq_zero {A b v b' : Form M} {γ φ : M → ℍ[ℝ]}
    (hγ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (he : ∀ a x, b a x = v a x + covDeriv e A γ a x + b' a x) {x : M} (a : Fin 3)
    (h : b' a x + covDeriv e A φ a x = 0) :
    b a x = v a x + covDeriv e A (γ + (-1 : ℝ) • φ) a x := by
  have hφ' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) φ x := hφ.mdifferentiableAt (by simp)
  rw [covDeriv_add_apply a (hγ.mdifferentiableAt (by simp)) (hφ'.const_smul (-1 : ℝ)),
    covDeriv_smul_apply a _ hφ', he, eq_neg_of_add_eq_zero_left h, neg_one_smul]
  abel

omit [CompactSpace M] [T2Space M] in
/-- A covariant derivative vanishes on an open set where the function does. -/
private theorem covDeriv_eq_zero {A : Form M} {W : Set M} (hW : IsOpen W) {φ : M → ℍ[ℝ]}
    (hφ : ∀ y ∈ W, φ y = 0) {x : M} (hx : x ∈ W) (a : Fin 3) : covDeriv e A φ a x = 0 := by
  have hev : φ =ᶠ[𝓝 x] fun _ => 0 := eventually_of_mem (hW.mem_nhds hx) hφ
  have hd : e.deriv a (fun _ : M => (0 : ℍ[ℝ])) x = 0 := by
    simp only [OrientedFrame.deriv, Manifold.frameDeriv, mfderiv_const]
    rfl
  rw [covDeriv, deriv_congr_germ e a hev, hd, hφ x hx, Ring.lie_def, mul_zero, zero_mul, sub_zero,
    add_zero]

end Frame

variable [MeasurableSpace M] [BorelSpace M] {o o' : Manifold.Orientation (𝓡 3) M} {g N : ℕ}
  (C : CollarLayers o g) {e : OrientedFrame o'} (T : Fin N → SU2Rep.TwistCurve g)
  (s : Fin N → ℝ) {ν : Fin N → Form M → Form M}
  (hν : ∀ k B, IsConnection B →
    IsGradient e ((C.isLayer_layerMap e (T k) (layerHeight k)).datum.eval e) B (ν k B))
  {A b : Form M} (hA : IsConnection A)
include hν hA

/-- Off the layers the gradients and their derivatives vanish. -/
private theorem gradient_eq_zero_of_notMem (hb : IsConnection b) {x : M}
    (hx : ∀ k : Fin N, x ∉ C.heights (Icc (layerHeight k - 1 / 2) (layerHeight k + 1 / 2)))
    (k : Fin N) (a : Fin 3) : ν k A a x = 0 ∧ derivAlong (ν k) 1 A b a x = 0 := by
  have h : x ∉ C.layerMap e (T k) (layerHeight k) '' (univ ×ˢ Metric.closedBall 0 (1 / 2)) :=
    fun hm => by
      obtain ⟨p, σ, rfl, hσ⟩ := C.exists_height_of_mem e _ _ hm
      exact hx k (C.collar_mem_heights.2 hσ)
  exact ⟨(C.isLayer_layerMap e (T k) _).gradient_eq_zero hA (hν k A hA) h a,
    IsLayer.derivAlong_gradient_eq_zero (hν k) hA hb h a⟩

/-- At a critical point covariant derivatives solve the linearised equation. -/
theorem linearised_covDeriv {γ : M → ℍ[ℝ]} (hγ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ)
    (hre : ∀ x, (γ x).re = 0) {x : M} {a : Fin 3}
    (hcrit : starCurvature e A a x + ∑ k, s k • ν k A a x = 0) :
    starCovCurl e A (covDeriv e A γ) a x +
      ∑ k, s k • derivAlong (ν k) 1 A (covDeriv e A γ) a x = 0 := by
  rw [starCovCurl_covDeriv_eq_lie hA hγ hre, Finset.sum_congr rfl fun k _ => by
    rw [IsLayer.derivAlong_gradient_covDeriv hA hγ hre (hν k) a x]]
  have h0 : ⁅starCurvature e A a x + ∑ k, s k • ν k A a x, γ x⁆ = 0 := by
    rw [hcrit, Ring.lie_def, zero_mul, mul_zero, sub_zero]
  rw [← h0]
  simp only [Ring.lie_def, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
  abel

/-- The linearised equation is linear and holds for covariant derivatives at a critical point. -/
private theorem linearised_add_smul {b' : Form M} (hb : IsConnection b) (hb' : IsConnection b')
    {γ : M → ℍ[ℝ]} (hγ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ) (hre : ∀ x, (γ x).re = 0) (r r' : ℝ)
    {x : M} {a : Fin 3} (hcrit : starCurvature e A a x + ∑ k, s k • ν k A a x = 0)
    (h : starCovCurl e A b a x + ∑ k, s k • derivAlong (ν k) 1 A b a x = 0)
    (h' : starCovCurl e A b' a x + ∑ k, s k • derivAlong (ν k) 1 A b' a x = 0) :
    starCovCurl e A (b + r • b' + r' • covDeriv e A γ) a x +
      ∑ k, s k • derivAlong (ν k) 1 A (b + r • b' + r' • covDeriv e A γ) a x = 0 := by
  have hd := isConnection_covDeriv_of_smooth (e := e) hA hγ hre
  have hbb : IsConnection (b + r • b') := hb.add (hb'.smul r)
  have hzero := C.linearised_covDeriv T s hν hA hγ hre hcrit
  rw [starCovCurl_add_smul hbb hd, starCovCurl_add_smul hb hb',
    Finset.sum_congr rfl fun k _ => by
      rw [IsLayer.derivAlong_gradient_add_smul (hν k) hA hbb hd r' a x,
        IsLayer.derivAlong_gradient_add_smul (hν k) hA hb hb' r a x]]
  have hz := congrArg₂ (· + ·) (congrArg₂ (· + r • ·) h h') (congrArg (r' • ·) hzero)
  simp only [smul_zero, add_zero, smul_add, Finset.smul_sum] at hz
  rw [← hz]
  simp only [smul_add, Finset.sum_add_distrib, smul_comm (s _)]
  abel

section Near

variable {R R₀ K : Set M} (hR₀ : IsOpen R₀) (hK : IsClosed K) (hKR : K ⊆ R₀) (hsub : R₀ ⊆ R)
  (hoff : ∀ x ∈ R₀, ∀ k : Fin N,
    x ∉ C.heights (Icc (layerHeight k - 1 / 2) (layerHeight k + 1 / 2)))
  (hcrit : ∀ x ∈ R, ∀ a, starCurvature e A a x + ∑ k, s k • ν k A a x = 0)
  [PathConnectedSpace R₀] (x₀ : R₀) {ι : Type*} (p : ι → Path x₀ x₀)
  (hgen : Subgroup.closure (range fun i =>
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p i))) = ⊤)
  {v : Form M} (hv : IsConnection v)
  (hsolv : ∀ x ∈ R, ∀ a, starCovCurl e A v a x + ∑ k, s k • derivAlong (ν k) 1 A v a x = 0)
  (hper : ∀ i, period e A v ((p i).map continuous_subtype_val) =
    period e A b ((p i).map continuous_subtype_val))
  (hb : IsConnection b)
  (hsol : ∀ x ∈ R, ∀ a,
    starCovCurl e A b a x + ∑ k, s k • derivAlong (ν k) 1 A b a x = 0)
include hR₀ hK hKR hsub hoff hcrit hgen hv hsolv hper hb hsol

/-- Beside a side a solution is one of the family and an infinitesimal gauge transformation, up
to a solution which vanishes there. -/
private theorem exists_eq_near (hx₀ : (x₀ : M) ∈ K) :
    ∃ (γ : M → ℍ[ℝ]) (b' : Form M), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ ∧
      (∀ x, (γ x).re = 0) ∧ γ (x₀ : M) = 0 ∧ IsConnection b' ∧
      (∀ a x, b a x = v a x + covDeriv e A γ a x + b' a x) ∧
      (∀ x ∈ K, ∀ a, b' a x = 0) ∧
      ∀ x ∈ R, ∀ a, starCovCurl e A b' a x + ∑ k, s k • derivAlong (ν k) 1 A b' a x = 0 := by
  have hcl : ∀ {v : Form M}, IsConnection v →
      (∀ x ∈ R, ∀ a, starCovCurl e A v a x + ∑ k, s k • derivAlong (ν k) 1 A v a x = 0) →
      ∀ x ∈ R₀, ∀ a, starCovCurl e A v a x = 0 := fun {v} hv hP x hx a => by
    have h := hP x (hsub hx) a
    simpa [(C.gradient_eq_zero_of_notMem T hν hA hv (hoff x hx) _ a).2] using h
  have hflat : ∀ x ∈ R₀, ∀ a, starCurvature e A a x = 0 := fun x hx a => by
    have h := hcrit x (hsub hx) a
    simpa [(C.gradient_eq_zero_of_notMem T hν hA hb (hoff x hx) _ a).1] using h
  obtain ⟨γ₀, h0, hprim⟩ := exists_isPrimitiveOn_sub_of_period_eq hA hb hv hR₀ hflat (hcl hb hsol)
    (hcl hv hsolv) x₀ p hgen hper
  obtain ⟨γ, hγ, hre, hγe⟩ := exists_contMDiff_eventuallyEq_of_isClosed hR₀ hK hKR
    (fun x hx => (hprim x hx).1) fun x hx => (hprim x hx).2.1
  have hd := isConnection_covDeriv_of_smooth (e := e) hA hγ hre
  refine ⟨γ, b + (-1 : ℝ) • v + (-1 : ℝ) • covDeriv e A γ, hγ, hre,
    (hγe _ hx₀).self_of_nhds.trans h0, (hb.add (hv.smul _)).add (hd.smul _), fun a x => ?_,
    fun x hx a => ?_, fun x hx a => C.linearised_add_smul T s hν hA hb hv hγ hre _ _
      (hcrit x hx a) (hsol x hx a) (hsolv x hx a)⟩
  · simp only [Pi.add_apply, Pi.neg_apply, neg_one_smul]
    abel
  · have h := (hprim x (hKR hx)).2.2 a
    rw [covDeriv, ← deriv_congr_germ e a (hγe x hx), ← (hγe x hx).self_of_nhds] at h
    simp only [covDeriv, Pi.add_apply, Pi.neg_apply, neg_one_smul] at h ⊢
    rw [h]
    abel


end Near

/-- **Solutions with equal periods below a height** differ there by the covariant derivative of
a based function. -/
theorem exists_eq_add_covDeriv_below {l h : ℝ} (hl0 : 0 < l) (hl : l ≤ 1 / 2) (hlh : l ≤ h)
    (hcrit : ∀ x ∈ C.below h, ∀ a, starCurvature e A a x + ∑ k, s k • ν k A a x = 0)
    [PathConnectedSpace (C.below l)] (x₀ : C.below l) {ι : Type*} (p : ι → Path x₀ x₀)
    (hgen : Subgroup.closure (range fun i =>
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p i))) = ⊤)
    {v : Form M} (hv : IsConnection v)
    (hsolv : ∀ x ∈ C.below h, ∀ a,
      starCovCurl e A v a x + ∑ k, s k • derivAlong (ν k) 1 A v a x = 0)
    (hper : ∀ i, period e A v ((p i).map continuous_subtype_val) =
      period e A b ((p i).map continuous_subtype_val))
    (hb : IsConnection b)
    (hsol : ∀ x ∈ C.below h, ∀ a,
      starCovCurl e A b a x + ∑ k, s k • derivAlong (ν k) 1 A b a x = 0) :
    ∃ γ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ ∧ (∀ x, (γ x).re = 0) ∧
      γ (x₀ : M) = 0 ∧ ∀ x ∈ C.below h, ∀ a, b a x = v a x + covDeriv e A γ a x := by
  obtain ⟨d, hd0, hdl, hx₀⟩ : ∃ d, 0 < d ∧ d < l ∧ (x₀ : M) ∉ C.above d := by
    rcases x₀.2 with hU | ⟨⟨q, σ⟩, ⟨-, hσ⟩, he⟩
    · exact ⟨l / 2, half_pos hl0, half_lt_self hl0, fun hm => hm (Or.inl hU)⟩
    · have hd : 0 < max σ (l / 2) := (half_pos hl0).trans_le (le_max_right _ _)
      refine ⟨_, hd, max_lt (mem_Iio.1 hσ) (half_lt_self hl0), fun hm => ?_⟩
      rw [← he, C.collar_mem_above hd.le] at hm
      exact hm.not_ge (le_max_left _ _)
  have hKR : (C.above d)ᶜ ⊆ C.below l := fun x hx => by
    rw [above, compl_compl] at hx
    exact hx.imp_right fun ⟨z, hz, he⟩ => ⟨z, ⟨hz.1, hz.2.2.trans_lt hdl⟩, he⟩
  have hoff : ∀ x ∈ C.below l, ∀ k : Fin N,
      x ∉ C.heights (Icc (layerHeight k - 1 / 2) (layerHeight k + 1 / 2)) := by
    rintro x hx k ⟨⟨q, σ⟩, ⟨-, hσ⟩, rfl⟩
    have h1 := (C.collar_mem_below hl0).1 hx
    have h2 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    simp only [layerHeight, mem_Icc] at hσ
    linarith [hσ.1]
  have hsub : C.below l ⊆ C.below h :=
    union_subset_union_right _ (image_mono (prod_mono Subset.rfl (Iio_subset_Iio hlh)))
  obtain ⟨γ, b', hγ, hre, hγ0, hb', hdec, hzero, hsol'⟩ := C.exists_eq_near T s hν hA
    (C.isOpen_below hl0) (C.isOpen_above d).isClosed_compl hKR hsub hoff hcrit x₀ p hgen hv
    hsolv hper hb hsol hx₀
  have hlow : ∀ q, ∀ σ ≤ d, ∀ a, b' a (C.collar (q, σ)) = 0 := fun q σ hσ =>
    hzero _ fun hm => (((C.collar_mem_above hd0.le).1 hm).trans_le hσ).false
  obtain ⟨φ, hφ, hφre, hφsupp, hφline⟩ := exists_covDeriv_add_along_eq_zero (e := e)
    C.isLocalDiffeomorph C.injective hA hb' d h fun q σ hσ => by simp [alongCurve, hlow q σ hσ]
  have hd := isConnection_covDeriv_of_smooth (e := e) hA hφ hφre
  have hφ0 : ∀ x ∉ C.above d, φ x = 0 := fun x hx => by
    by_contra hne
    obtain ⟨q, σ, hσ, rfl⟩ := hφsupp x hne
    exact hx ((C.collar_mem_above hd0.le).2 hσ)
  have hW : C.below d ⊆ (C.above d)ᶜ := fun x hx => by
    rw [above, compl_compl]
    rcases hx with hx | ⟨⟨q, σ⟩, ⟨-, hσ⟩, rfl⟩
    · exact Or.inl hx
    · rcases le_total σ 0 with hs | hs
      · exact Or.inl ((C.collar_mem_left q σ).2 hs)
      · exact Or.inr (C.collar_mem_heights.2 ⟨hs, (mem_Iio.1 hσ).le⟩)
  have hin : ∀ x ∈ C.below d, ∀ a, b' a x + covDeriv e A φ a x = 0 := fun x hx a => by
    rw [hzero x (hW hx), covDeriv_eq_zero (C.isOpen_below hd0) (fun y hy => hφ0 y (hW hy)) hx,
      add_zero]
  refine ⟨γ + (-1 : ℝ) • φ, hγ.add fun x =>
    (contMDiffAt_const (I' := 𝓘(ℝ, ℝ)) (c := (-1 : ℝ))).smul (hφ x),
    fun x => by simp [hre, hφre], by simp [hγ0, hφ0 _ hx₀], fun x hx a => ?_⟩
  refine eq_add_covDeriv_of_eq_zero hγ hφ hdec a ?_
  by_cases hxd : x ∈ C.below d
  · exact hin x hxd a
  · rcases hx with hx | ⟨⟨q, σ⟩, ⟨-, hσ⟩, rfl⟩
    · exact absurd (Or.inl hx) hxd
    · have h0σ : 0 ≤ σ := hd0.le.trans (not_lt.1 fun h' => hxd ((C.collar_mem_below hd0).2 h'))
      refine C.eq_zero_of_linearised hA (hb'.add hd) isOpen_Iio (fun q' σ' hσ' => hφline q' σ' hσ')
        T s hν (l := 0) (h := σ) (c := 0) (fun r hr => hr.2.trans_lt (mem_Iio.1 hσ))
        ⟨le_rfl, h0σ⟩ (fun q' r hr a' => ?_)
        (fun q' a' => hin _ ((C.collar_mem_below hd0).2 hd0) a') q ⟨h0σ, le_rfl⟩ a
      have hm : C.collar (q', r) ∈ C.below h :=
        (C.collar_mem_below (hl0.trans_le hlh)).2 (hr.2.trans_lt (mem_Iio.1 hσ))
      have h1 := C.linearised_add_smul T s hν hA hb' hb' hφ hφre 0 1 (hcrit _ hm a')
        (hsol' _ hm a') (hsol' _ hm a')
      rwa [zero_smul, add_zero, one_smul] at h1

/-- **The solutions below a height.**  A solution on the first side with the collar below `h` is
there one of the family plus the covariant derivative of a based function. -/
theorem exists_eq_velocity_add_covDeriv_below {l h : ℝ} (hl0 : 0 < l) (hl : l ≤ 1 / 2) (hlh : l ≤ h)
    (hcrit : ∀ x ∈ C.below h, ∀ a, starCurvature e A a x + ∑ k, s k • ν k A a x = 0)
    [PathConnectedSpace (C.below l)] (x₀ : C.below l) {ι : Type*} (p : ι → Path x₀ x₀)
    (hgen : Subgroup.closure (range fun i =>
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p i))) = ⊤)
    {F : Type*} (vel : F → Form M) (hvel : ∀ u, IsConnection (vel u))
    (hsolv : ∀ u, ∀ x ∈ C.below h, ∀ a,
      starCovCurl e A (vel u) a x + ∑ k, s k • derivAlong (ν k) 1 A (vel u) a x = 0)
    (hsurj : ∀ η : ι → ℍ[ℝ], (∀ i, (η i).re = 0) →
      ∃ u, ∀ i, period e A (vel u) ((p i).map continuous_subtype_val) = η i)
    (hb : IsConnection b)
    (hsol : ∀ x ∈ C.below h, ∀ a,
      starCovCurl e A b a x + ∑ k, s k • derivAlong (ν k) 1 A b a x = 0) :
    ∃ (u : F) (γ : M → ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ ∧ (∀ x, (γ x).re = 0) ∧
      γ (x₀ : M) = 0 ∧ ∀ x ∈ C.below h, ∀ a, b a x = vel u a x + covDeriv e A γ a x := by
  obtain ⟨u, hu⟩ := hsurj (fun i => period e A b ((p i).map continuous_subtype_val))
    fun i => re_period _
  exact ⟨u, C.exists_eq_add_covDeriv_below T s hν hA hl0 hl hlh hcrit x₀ p hgen (hvel u)
    (hsolv u) hu hb hsol⟩

/-- **Solutions with equal periods above a height** differ there by the covariant derivative of
a based function. -/
theorem exists_eq_add_covDeriv_above {m r : ℝ} (hr0 : 0 ≤ r) (hrm : r ≤ m)
    (hm : 2 * N - 1 / 2 ≤ m)
    (hcrit : ∀ x ∈ C.above r, ∀ a, starCurvature e A a x + ∑ k, s k • ν k A a x = 0)
    [PathConnectedSpace (C.above m)] (x₀ : C.above m) {ι : Type*} (p : ι → Path x₀ x₀)
    (hgen : Subgroup.closure (range fun i =>
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p i))) = ⊤)
    {v : Form M} (hv : IsConnection v)
    (hsolv : ∀ x ∈ C.above r, ∀ a,
      starCovCurl e A v a x + ∑ k, s k • derivAlong (ν k) 1 A v a x = 0)
    (hper : ∀ i, period e A v ((p i).map continuous_subtype_val) =
      period e A b ((p i).map continuous_subtype_val))
    (hb : IsConnection b)
    (hsol : ∀ x ∈ C.above r, ∀ a,
      starCovCurl e A b a x + ∑ k, s k • derivAlong (ν k) 1 A b a x = 0) :
    ∃ γ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ ∧ (∀ x, (γ x).re = 0) ∧
      γ (x₀ : M) = 0 ∧ ∀ x ∈ C.above r, ∀ a, b a x = v a x + covDeriv e A γ a x := by
  have hm0 : 0 ≤ m := hr0.trans hrm
  obtain ⟨d, hmd, hx₀⟩ : ∃ d, m < d ∧ (x₀ : M) ∉ C.below d := by
    by_cases hx : (x₀ : M) ∈ range C.collar
    · obtain ⟨⟨q, σ⟩, he⟩ := hx
      have hσ : m < σ := (C.collar_mem_above hm0).1 (he ▸ x₀.2)
      refine ⟨(m + σ) / 2, by linarith, fun hb => ?_⟩
      rw [← he, C.collar_mem_below (by linarith)] at hb
      linarith
    · exact ⟨m + 1, lt_add_one m, fun hb =>
        hb.elim (fun hU => x₀.2 (Or.inl hU)) fun hh => hx (image_subset_range _ _ hh)⟩
  have hd0 : 0 < d := hm0.trans_lt hmd
  have hKR : (C.below d)ᶜ ⊆ C.above m := fun x hx hx' =>
    hx (hx'.imp_right fun ⟨z, hz, he⟩ => ⟨z, ⟨hz.1, hz.2.2.trans_lt hmd⟩, he⟩)
  have hoff : ∀ x ∈ C.above m, ∀ k : Fin N,
      x ∉ C.heights (Icc (layerHeight k - 1 / 2) (layerHeight k + 1 / 2)) := by
    rintro x hx k ⟨⟨q, σ⟩, ⟨-, hσ⟩, rfl⟩
    have h1 := (C.collar_mem_above hm0).1 hx
    have h2 : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.2
    simp only [layerHeight, mem_Icc] at hσ
    linarith [hσ.2]
  have hsub : C.above m ⊆ C.above r := compl_subset_compl.2
    (union_subset_union_right _ (image_mono (prod_mono Subset.rfl (Icc_subset_Icc_right hrm))))
  obtain ⟨γ, b', hγ, hre, hγ0, hb', hdec, hzero, hsol'⟩ := C.exists_eq_near T s hν hA
    (C.isOpen_above m) (C.isOpen_below hd0).isClosed_compl hKR hsub hoff hcrit x₀ p hgen hv
    hsolv hper hb hsol hx₀
  -- the collar turned over
  have hflip : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞
      fun z : C.surface × ℝ => C.collar (z.1, -z.2) := fun z => by
    let sw : (C.surface × ℝ) ≃ₘ^∞⟮(𝓡 2).prod 𝓘(ℝ), (𝓡 2).prod 𝓘(ℝ)⟯ (C.surface × ℝ) :=
      (Diffeomorph.refl (𝓡 2) C.surface ∞).prodCongr
        (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph
    exact IsLocalDiffeomorphAt.comp (𝓡 3) M (sw.isLocalDiffeomorph z) (C.isLocalDiffeomorph _)
  obtain ⟨φ, hφ, hφre, hφsupp, hφline⟩ := exists_covDeriv_add_along_eq_zero (e := e)
    (collar := fun z : C.surface × ℝ => C.collar (z.1, -z.2)) hflip
    (fun z z' hz => Prod.ext (congrArg Prod.fst (C.injective (hz : C.collar _ = C.collar _)) :)
      (neg_injective (congrArg Prod.snd (C.injective (hz : C.collar _ = C.collar _))) :))
    hA hb' (-d) (-r) fun q σ hσ => by
      have h0 : ∀ a, b' a (C.collar (q, -σ)) = 0 := hzero _ fun hh => by
        linarith [(C.collar_mem_below hd0).1 hh]
      simp [alongCurve, h0]
  have hd := isConnection_covDeriv_of_smooth (e := e) hA hφ hφre
  have hφ0 : ∀ x ∉ C.below d, φ x = 0 := fun x hx => by
    by_contra hne
    obtain ⟨q, σ, hσ, rfl⟩ := hφsupp x hne
    exact hx ((C.collar_mem_below hd0).2 (by linarith))
  have hW : C.above d ⊆ (C.below d)ᶜ := fun x hx hx' => by
    rcases hx' with hU | ⟨⟨q, σ⟩, ⟨-, hσ⟩, rfl⟩
    · exact hx (Or.inl hU)
    · exact ((C.collar_mem_above hd0.le).1 hx).not_gt (mem_Iio.1 hσ)
  have hin : ∀ x ∈ C.above d, ∀ a, b' a x + covDeriv e A φ a x = 0 := fun x hx a => by
    rw [hzero x (hW hx), covDeriv_eq_zero (C.isOpen_above d) (fun y hy => hφ0 y (hW hy)) hx,
      add_zero]
  refine ⟨γ + (-1 : ℝ) • φ, hγ.add fun x =>
    (contMDiffAt_const (I' := 𝓘(ℝ, ℝ)) (c := (-1 : ℝ))).smul (hφ x),
    fun x => by simp [hre, hφre], by simp [hγ0, hφ0 _ hx₀], fun x hx a => ?_⟩
  refine eq_add_covDeriv_of_eq_zero hγ hφ hdec a ?_
  by_cases hxd : x ∈ C.above d
  · exact hin x hxd a
  · obtain ⟨⟨q, σ⟩, ⟨-, hσ⟩, rfl⟩ := ((notMem_compl_iff.1 hxd).resolve_left fun hU =>
      hx (Or.inl hU) : x ∈ C.heights (Icc 0 d))
    have hrσ : r < σ := (C.collar_mem_above hr0).1 hx
    have hσd : σ ≤ d + 1 := hσ.2.trans (lt_add_one d).le
    refine C.eq_zero_of_linearised hA (hb'.add hd) isOpen_Ioi (fun q' σ' hσ' => ?_)
      T s hν (l := σ) (h := d + 1) (c := d + 1) (fun τ hτ => hrσ.trans_le hτ.1) ⟨hσd, le_rfl⟩
      (fun q' τ hτ a' => ?_)
      (fun q' a' => hin _ ((C.collar_mem_above hd0.le).2 (lt_add_one d)) a') q ⟨le_rfl, hσd⟩ a
    · have h1 := hφline q' (-σ') (neg_lt_neg hσ')
      rw [show (fun τ => C.collar (q', -τ)) = fun τ => C.collar (q', 0 + (-1) * τ) from
        funext fun τ => by rw [zero_add, neg_one_mul],
        alongCurve_comp_affine (C.contMDiff_line q')] at h1
      simpa using h1
    · have hmem : C.collar (q', τ) ∈ C.above r :=
        (C.collar_mem_above hr0).2 (hrσ.trans_le hτ.1)
      have h1 := C.linearised_add_smul T s hν hA hb' hb' hφ hφre 0 1 (hcrit _ hmem a')
        (hsol' _ hmem a') (hsol' _ hmem a')
      rwa [zero_smul, add_zero, one_smul] at h1

/-- **The solutions above a height.**  A solution on what is left above `r` is there one of the
family plus the covariant derivative of a based function. -/
theorem exists_eq_velocity_add_covDeriv_above {m r : ℝ} (hr0 : 0 ≤ r) (hrm : r ≤ m)
    (hm : 2 * N - 1 / 2 ≤ m)
    (hcrit : ∀ x ∈ C.above r, ∀ a, starCurvature e A a x + ∑ k, s k • ν k A a x = 0)
    [PathConnectedSpace (C.above m)] (x₀ : C.above m) {ι : Type*} (p : ι → Path x₀ x₀)
    (hgen : Subgroup.closure (range fun i =>
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p i))) = ⊤)
    {F : Type*} (vel : F → Form M) (hvel : ∀ u, IsConnection (vel u))
    (hsolv : ∀ u, ∀ x ∈ C.above r, ∀ a,
      starCovCurl e A (vel u) a x + ∑ k, s k • derivAlong (ν k) 1 A (vel u) a x = 0)
    (hsurj : ∀ η : ι → ℍ[ℝ], (∀ i, (η i).re = 0) →
      ∃ u, ∀ i, period e A (vel u) ((p i).map continuous_subtype_val) = η i)
    (hb : IsConnection b)
    (hsol : ∀ x ∈ C.above r, ∀ a,
      starCovCurl e A b a x + ∑ k, s k • derivAlong (ν k) 1 A b a x = 0) :
    ∃ (u : F) (γ : M → ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ ∧ (∀ x, (γ x).re = 0) ∧
      γ (x₀ : M) = 0 ∧ ∀ x ∈ C.above r, ∀ a, b a x = vel u a x + covDeriv e A γ a x := by
  obtain ⟨u, hu⟩ := hsurj (fun i => period e A b ((p i).map continuous_subtype_val))
    fun i => re_period _
  exact ⟨u, C.exists_eq_add_covDeriv_above T s hν hA hr0 hrm hm hcrit x₀ p hgen (hvel u)
    (hsolv u) hu hb hsol⟩

end FarTopology.InstantonClosed.Casson.CollarLayers

end
