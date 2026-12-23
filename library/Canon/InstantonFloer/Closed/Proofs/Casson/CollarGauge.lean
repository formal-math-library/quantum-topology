/-
A gauge transformation between critical connections passes up a collar.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarLinear
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarTransport
import Canon.Lemmas.InstantonFloer.Closed.HolonomyWeight

/-!
# Propagation of a gauge transformation up a collar

Two connections which solve the equation of a word of layers below a height and differ by a gauge
transformation below the first layer differ by it, continued along the heights, below that
height: over a layer it conjugates the holonomies of the loops, so the two curvatures, and off
the layers both vanish.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.starCurvature_layerMap`: the curvature over
  a layer.
* `FarTopology.InstantonClosed.Casson.CollarLayers.eq_gaugeTransform_on_heights`: propagation.
-/

noncomputable section

open Set Metric Filter InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion Topology

namespace FarTopology.InstantonClosed.Casson.CollarLayers

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o o' : Manifold.Orientation (𝓡 3) M} {g N : ℕ} (C : CollarLayers o g)
  {e : OrientedFrame o'} {T : Fin N → SU2Rep.TwistCurve g} {s : Fin N → ℝ}

/-- A connection whose curvature is in the direction of the loops has no curvature over planes
which contain it. -/
theorem layerCurvature_loop_eq_zero {φ : ℝ × EuclideanSpace ℝ (Fin 2) → M}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ) {X : Form M}
    (hX : IsConnection X) {t : ℝ × EuclideanSpace ℝ (Fin 2)} {P : ℍ[ℝ]}
    (h : ∀ a, starCurvature e X a (φ t) = layerCoeff e φ t (layerVec 0) a • P)
    (v : ℝ × EuclideanSpace ℝ (Fin 2)) : layerCurvature e φ X t v (layerVec 0) = 0 := by
  rw [layerCurvature_eq hφ hX]
  simp only [h, smul_smul, ← Finset.sum_smul]
  rw [show ∑ a : Fin 3, layerMinor e φ t v (layerVec 0) a * layerCoeff e φ t (layerVec 0) a = 0
    from ?_, zero_smul]
  simp only [layerMinor, Fin.sum_univ_three, show (0 : Fin 3) + 1 = 1 from rfl,
    show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl]
  ring

/-- The pull-back of a layer on the direction of the heights. -/
theorem layerPullback_layerMap_height (X : Form M) (T : SU2Rep.TwistCurve g) (c : ℝ)
    (t : ℝ × EuclideanSpace ℝ (Fin 2)) :
    layerPullback e (C.layerMap e T c) X t (layerVec 2) = C.bandSign e T •
      alongCurve e X (fun h => C.collar ((C.band T).band (t.1, t.2 0), h))
        (c + C.bandSign e T * t.2 1) := by
  have hl : HasDerivAt (fun v : ℝ => (t.1, t.2 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      v • EuclideanSpace.single (1 : Fin 2) 1)) (layerVec 2) (t.2 1) :=
    HasDerivAt.prodMk (hasDerivAt_const _ t.1)
      ((((hasDerivAt_id _).smul_const _).const_add _).congr_deriv (one_smul ℝ _))
  have ht : (t.1, t.2 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      t.2 1 • EuclideanSpace.single (1 : Fin 2) 1) = t := by
    refine Prod.ext rfl ?_
    ext j
    fin_cases j <;> simp
  have h1 := alongCurve_comp (e := e) (A := X) (C.isLocalDiffeomorph_layerMap e T c).contMDiff hl
  rw [ht] at h1
  rw [← h1, show C.layerMap e T c ∘ (fun v : ℝ => (t.1,
      t.2 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        v • EuclideanSpace.single (1 : Fin 2) 1)) = fun v =>
      C.collar ((C.band T).band (t.1, t.2 0), c + C.bandSign e T * v) from
    funext fun v => by simp [C.layerMap_eq], alongCurve_comp_affine (C.contMDiff_line _)]

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {X : Form M}
  {ν : Fin N → Form M}
  (hν : ∀ k : Fin N,
    IsGradient e ((C.isLayer_layerMap e (T k) (layerHeight k)).datum.eval e) X (ν k))
  (hX : IsConnection X)
include hν hX

/-- Off the discs of the layers the equation says that the curvature vanishes. -/
theorem starCurvature_eq_zero_of_notMem {x : M}
    (heq : ∀ a, starCurvature e X a x + ∑ k, s k • ν k a x = 0)
    (hx : ∀ k : Fin N, x ∉ C.layerMap e (T k) (layerHeight k) '' (univ ×ˢ closedBall 0 (1 / 2)))
    (a : Fin 3) : starCurvature e X a x = 0 := by
  have h0 : ∀ k, ν k a x = 0 := fun k =>
    (C.isLayer_layerMap e (T k) _).gradient_eq_zero hX (hν k) (hx k) a
  simpa [h0] using heq a

/-- **The curvature over a layer**: the times, the density and the imaginary part of the holonomy
of the loop, in the direction of the loop. -/
theorem starCurvature_layerMap (k : Fin N) {t : ℝ × EuclideanSpace ℝ (Fin 2)}
    (heq : ∀ a, starCurvature e X a (C.layerMap e (T k) (layerHeight k) t) +
      ∑ l, s l • ν l a (C.layerMap e (T k) (layerHeight k) t) = 0)
    (ht : |t.2 1| < 1) (a : Fin 3) :
    starCurvature e X a (C.layerMap e (T k) (layerHeight k) t) =
      layerCoeff e (C.layerMap e (T k) (layerHeight k)) t (layerVec 0) a •
        ((-(s k * layerDensity t.2) / layerJacobian e (C.layerMap e (T k) (layerHeight k)) t) •
          imPart (layerHolonomy e (C.layerMap e (T k) (layerHeight k)) X t)) := by
  set φ := C.layerMap e (T k) (layerHeight k)
  have hothers : ∀ l, l ≠ k → ν l a (φ t) = 0 := fun l hl => by
    refine (C.isLayer_layerMap e (T l) _).gradient_eq_zero hX (hν l) (fun hm => ?_) a
    obtain ⟨p, h', he', hh'⟩ := C.exists_height_of_mem e _ _ hm
    rw [show φ t = _ from C.layerMap_eq e (T k) _ t] at he'
    have hh := congrArg Prod.snd (C.injective he')
    dsimp only at hh
    have h2 : |C.bandSign e (T k) * t.2 1| < 1 := by
      have hs : |C.bandSign e (T k)| = 1 := by unfold bandSign; split_ifs <;> norm_num
      rwa [abs_mul, hs, one_mul]
    have h3 := two_le_abs_layerHeight_sub (Fin.val_injective.ne hl)
    have h4 : |layerHeight l - layerHeight k| < 2 := by
      have := abs_lt.1 h2
      rw [abs_lt]
      constructor <;> linarith [hh'.1, hh'.2]
    linarith
  have h := heq a
  rw [Finset.sum_eq_single k (fun l _ hl => by rw [hothers l hl, smul_zero])
    fun h => absurd (Finset.mem_univ k) h] at h
  rw [eq_neg_of_add_eq_zero_left h]
  by_cases hn : ‖t.2‖ < 1
  · rw [(C.isLayer_layerMap e (T k) _).gradient_apply hX (hν k) hn a]
    simp only [smul_smul, ← neg_smul]
    congr 1
    ring
  · rw [(C.isLayer_layerMap e (T k) _).gradient_eq_zero hX (hν k) (fun hm => ?_) a,
      layerDensity_eq_zero (by linarith [not_lt.1 hn])]
    · simp
    · obtain ⟨t', ⟨-, ht'⟩, he'⟩ := hm
      have := (C.injective_layerMap e (T k) _ he').1
      rw [mem_closedBall_zero_iff, this] at ht'
      linarith [not_lt.1 hn]

omit hν hX

/-- **Propagation**: below the height `H` a gauge transformation along the heights which carries
one solution to the other below the first layer does so. -/
theorem eq_gaugeTransform_on_heights {H : ℝ} {A B : Form M} (hA : IsConnection A)
    (hB : IsConnection B) {νA νB : Fin N → Form M}
    (hνA : ∀ k : Fin N,
      IsGradient e ((C.isLayer_layerMap e (T k) (layerHeight k)).datum.eval e) A (νA k))
    (hνB : ∀ k : Fin N,
      IsGradient e ((C.isLayer_layerMap e (T k) (layerHeight k)).datum.eval e) B (νB k))
    (heqA : ∀ x ∈ C.heights (Iio H), ∀ a, starCurvature e A a x + ∑ k, s k • νA k a x = 0)
    (heqB : ∀ x ∈ C.heights (Iio H), ∀ a, starCurvature e B a x + ∑ k, s k • νB k a x = 0)
    {k : M → ℍ[ℝ]} (hk : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ k (range C.collar))
    (hkn : ∀ x, ‖k x‖ = 1)
    (hline : ∀ p h, alongCurve e (gaugeTransform e k A) (fun r => C.collar (p, r)) h =
      alongCurve e B (fun r => C.collar (p, r)) h)
    (h0 : ∀ x ∈ C.heights (Iio (1 / 2)), ∀ a, B a x = gaugeTransform e k A a x) :
    ∀ x ∈ C.heights (Iio H), ∀ a, B a x = gaugeTransform e k A a x := by
  have hopen : IsOpen (range C.collar) := C.isLocalDiffeomorph.isOpen_range
  suffices key : ∀ (n : ℕ) p h, h < H → h < 2 * n + 1 / 2 → ∀ a,
      B a (C.collar (p, h)) = gaugeTransform e k A a (C.collar (p, h)) by
    rintro _ ⟨⟨p, h⟩, ⟨-, hh⟩, rfl⟩ a
    obtain ⟨n, hn⟩ := exists_nat_gt h
    exact key n p h hh (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) a
  intro n
  induction n with
  | zero =>
    intro p h _ hh
    exact h0 _ (C.collar_mem_heights.2 (by simpa using hh))
  | succ n ih =>
    intro p h hH hh
    by_cases hlow : h < 2 * n + 1 / 2
    · exact ih p h hH hlow
    push Not at hlow
    -- the gauge transformation conjugates the curvature below the new heights
    have hcurv : ∀ q σ, σ < H → σ < 2 * (n : ℝ) + 5 / 2 → ∀ a,
        starCurvature e B a (C.collar (q, σ)) = star (k (C.collar (q, σ))) *
          starCurvature e A a (C.collar (q, σ)) * k (C.collar (q, σ)) := by
      intro q σ hσH hσn a
      have hm := C.collar_mem_heights (p := q).2 (mem_Iio.2 hσH)
      by_cases hl : ∃ (l : Fin N) (t : ℝ × EuclideanSpace ℝ (Fin 2)), ‖t.2‖ ≤ 1 / 2 ∧
          C.layerMap e (T l) (layerHeight l) t = C.collar (q, σ)
      · obtain ⟨l, t, ht, he⟩ := hl
        set φ := C.layerMap e (T l) (layerHeight l)
        set sg := C.bandSign e (T l)
        have hsg : sg * sg = 1 := C.bandSign_mul_self e (T l)
        have ht1 : |t.2 1| ≤ 1 / 2 := (PiLp.norm_apply_le t.2 1).trans ht
        have hσ' : σ = layerHeight l + sg * t.2 1 := by
          rw [show φ t = _ from C.layerMap_eq e (T l) _ t] at he
          exact (congrArg Prod.snd (C.injective he)).symm
        have hsg1 : |sg * t.2 1| ≤ 1 / 2 := by
          have : |sg| = 1 := by simp only [sg, bandSign]; split_ifs <;> norm_num
          rwa [abs_mul, this, one_mul]
        have hln : ((l : ℕ) : ℝ) ≤ n := by
          have h1 : ((l : ℕ) : ℝ) < (n : ℝ) + 1 := by
            simp only [layerHeight] at hσ'
            linarith [(abs_le.1 hsg1).1]
          have h2 : (l : ℕ) < n + 1 := by exact_mod_cast h1
          exact_mod_cast Nat.lt_succ_iff.1 h2
        -- on the loop through the point the connections agree
        have hloop : ∀ r : ℝ, layerPullback e φ B (t.1 + r, t.2) (layerVec 0) =
            layerPullback e φ (gaugeTransform e k A) (t.1 + r, t.2) (layerVec 0) := by
          intro r
          set t₀ : ℝ × EuclideanSpace ℝ (Fin 2) :=
            (t.1 + r, t.2 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
          set v : ℝ × EuclideanSpace ℝ (Fin 2) := sg • layerVec 2
          have hpt : ∀ w : ℝ, φ (t₀ + w • v) =
              C.collar ((C.band (T l)).band (t.1 + r, t.2 0), layerHeight l + w) := fun w => by
            rw [show φ (t₀ + w • v) = _ from C.layerMap_eq e (T l) _ _]
            congr 1
            refine Prod.ext ?_ ?_
            · simp [t₀, v, layerVec]
            · simp [t₀, v, layerVec, sg, mul_left_comm, C.bandSign_mul_self e (T l)]
          have h2 : ∀ w : ℝ, (t₀ + w • v).2 1 = sg * w := fun w => by
            simp [t₀, v, layerVec, mul_comm]
          have hend : t₀ + (sg * t.2 1) • v = (t.1 + r, t.2) := by
            refine Prod.ext (by simp [t₀, v, layerVec]) ?_
            ext j
            fin_cases j <;> simp [t₀, v, layerVec, smul_smul, mul_right_comm, hsg]
          rw [← hend]
          refine (layerPullback_eq_along_line (e := e) (A := A) (B := B)
            (C.isLocalDiffeomorph_layerMap e (T l) _).contMDiff hA hB hopen hk (fun y _ => hkn y)
            (fun w _ => ⟨_, (hpt w).symm⟩) (fun t' _ => ?_) (fun w hw => ?_) ?_
            (l := -(3 / 4)) (h := sg * t.2 1)
            ⟨by linarith [(abs_le.1 hsg1).1], le_rfl⟩).symm
          · simp only [v, layerPullback_smul, C.layerPullback_layerMap_height, hline]
          · have hw1 : |(t₀ + w • v).2 1| < 1 := by
              have hw' := (abs_le.1 hsg1).2
              have habs : |sg| = 1 := by simp only [sg, bandSign]; split_ifs <;> norm_num
              rw [h2, abs_mul, habs, one_mul, abs_lt]
              constructor <;> linarith [hw.1, hw.2]
            have hwm : φ (t₀ + w • v) ∈ C.heights (Iio H) := by
              rw [hpt]
              exact C.collar_mem_heights.2 (mem_Iio.2 (by linarith [hw.2]))
            rw [layerCurvature_loop_eq_zero
                (C.isLocalDiffeomorph_layerMap e (T l) _).contMDiff hB
                (C.starCurvature_layerMap hνB hB l (heqB _ hwm) hw1),
              layerCurvature_loop_eq_zero
                (C.isLocalDiffeomorph_layerMap e (T l) _).contMDiff hA
                (C.starCurvature_layerMap hνA hA l (heqA _ hwm) hw1), mul_zero, zero_mul]
          · refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
            show gaugeTransform e k A c (φ _) = B c (φ _)
            rw [hpt]
            refine (ih _ _ ?_ ?_ c).symm
            · linarith [(abs_le.1 hsg1).1]
            · simp only [layerHeight]
              linarith
        have hhol : layerHolonomy e φ B t =
            star (k (φ t)) * layerHolonomy e φ A t * k (φ t) :=
          layerHolonomy_eq_conj (C.isLocalDiffeomorph_layerMap e (T l) _).contMDiff
            (C.periodic_layerMap e (T l) _) hA hB
            (fun r => (hk.contMDiffAt (hopen.mem_nhds (by
              rw [C.layerMap_eq]
              exact mem_range_self _))).mdifferentiableAt (by simp))
            (fun r => hkn _) hloop
        rw [← he] at hm ⊢
        rw [C.starCurvature_layerMap hνB hB l (heqB _ hm) (by linarith) a,
          C.starCurvature_layerMap hνA hA l (heqA _ hm) (by linarith) a, hhol]
        have hc : ∀ (u : ℍ[ℝ]) (x : ℍ[ℝ]), imPart (star u * x * u) = star u * imPart x * u :=
          fun u x => by simpa only [star_star] using imPart_conj (star u) x
        rw [hc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
      · push Not at hl
        have hoff : ∀ l : Fin N, C.collar (q, σ) ∉
            C.layerMap e (T l) (layerHeight l) '' (univ ×ˢ closedBall 0 (1 / 2)) := by
          rintro l ⟨t, ⟨-, ht⟩, he⟩
          exact hl l t (mem_closedBall_zero_iff.1 ht) he
        rw [C.starCurvature_eq_zero_of_notMem hνB hB (heqB _ hm) hoff,
          C.starCurvature_eq_zero_of_notMem hνA hA (heqA _ hm) hoff, mul_zero, zero_mul]
    obtain ⟨f, hf, -, hf0⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 2)) p
    have hψ := C.isLocalDiffeomorph_heightMap hf
    have hz : ∀ σ : ℝ, C.heightMap f
        ((0 : ℝ × EuclideanSpace ℝ (Fin 2)) + σ • layerVec 0) = C.collar (p, σ) := fun σ => by
      simp [heightMap, layerVec, hf0]
    have hdir : ∀ i, layerPullback e (C.heightMap f) (gaugeTransform e k A)
          ((0 : ℝ × EuclideanSpace ℝ (Fin 2)) + h • layerVec 0) (layerVec i) =
        layerPullback e (C.heightMap f) B
          ((0 : ℝ × EuclideanSpace ℝ (Fin 2)) + h • layerVec 0) (layerVec i) := fun i => by
      refine layerPullback_eq_along_line (e := e) (A := A) (B := B) hψ.contMDiff hA hB hopen hk
        (fun y _ => hkn y) (fun σ _ => hz σ ▸ mem_range_self _) (fun t' _ => ?_)
        (fun σ hσ => ?_) ?_ (l := 2 * (n : ℝ) + 1 / 4) (h := h) ⟨by linarith, le_rfl⟩
      · exact ((C.layerPullback_heightMap e hf.contMDiff _ t'.1 t'.2).trans (hline _ _)).trans
          (C.layerPullback_heightMap e hf.contMDiff _ t'.1 t'.2).symm
      · rw [layerCurvature_eq hψ.contMDiff hB, layerCurvature_eq hψ.contMDiff hA, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hz, hcurv p σ (hσ.2.trans_lt hH)
          (by push_cast at hh; linarith [hσ.2]) a, mul_smul_comm, smul_mul_assoc]
      · refine Finset.sum_congr rfl fun c _ => congrArg _ ?_
        rw [hz]
        exact (ih p _ (by linarith) (by linarith) c).symm
    intro a
    have h1 := eq_zero_of_layerPullback (b := fun c x => B c x - gaugeTransform e k A c x)
      (layerJacobian_ne_zero e hψ ((0 : ℝ × EuclideanSpace ℝ (Fin 2)) + h • layerVec 0))
      (fun i => ?_) a
    · rw [hz] at h1
      exact sub_eq_zero.1 h1
    · have := hdir i
      simp only [layerPullback] at this ⊢
      simp only [smul_sub, Finset.sum_sub_distrib, this, sub_self]

end FarTopology.InstantonClosed.Casson.CollarLayers

end
