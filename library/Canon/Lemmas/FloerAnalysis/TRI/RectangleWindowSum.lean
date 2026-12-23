/-
The count at the basepoint over charts of a sequence of rectangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.DiscWindowCount
import Canon.Lemmas.FloerAnalysis.TRI.Positivity
import Canon.Lemmas.FloerAnalysis.TRI.RectangleModels
import Canon.Lemmas.FloerAnalysis.TRI.RectangleMultiplicity
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSquares
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedPoints

/-!
# The count over charts of rectangles

Let holomorphic rectangles with winding `M` about the only basepoint converge in finitely many
charts from the strip, which are eventually apart, off finitely many points of concentration to
maps of the disc with boundary on the tori.  Then the windings of the limits and the numbers of
points of concentration sum to at most `M`.

## Main results

* `FloerAnalysis.stripInv_stripShift`: translations in the coordinate of the strip.
* `FloerAnalysis.MultiAnalyticData.sum_winding_add_ncard_le_of_rectangles`: the count.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

/-- A translation of a point of the closed disc off `±i` adds to its coordinate in the strip. -/
theorem stripInv_stripShift (s : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) (h : z ≠ -I) (h' : z ≠ I) :
    stripInv (stripShift s z) = stripInv z + s * I := by
  have hre := re_stripInv_mem hz h h'
  have e : stripMap (stripInv z + s * I) = stripShift s (stripMap (stripInv z)) :=
    stripMap_add_mul_I s hre.1 hre.2
  rw [stripMap_stripInv_of_ne hz h h'] at e
  rw [← e, stripInv_stripMap (by simpa using hre)]

namespace MultiAnalyticData

open SymmetricProductSpace (points)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

variable {Δ} in
/-- Being met near a point depends on the maps only on the closed strip. -/
theorem MeetsNear.congr {w₀ : D.Surface} {f g : ℕ → ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    {z : ℝ × ℝ} (h : Δ.MeetsNear w₀ f z) (hfg : ∀ n, EqOn (g n) (f n) (Icc (0 : ℝ) 1 ×ˢ univ)) :
    Δ.MeetsNear w₀ g z := fun P hP hne δ hδ =>
  (h P hP hne δ hδ).mono fun n ⟨y, hy, p, hp, hpy⟩ => ⟨y, hy, p, hp, (hfg n hy.2).symm ▸ hpy⟩

/-- A disc between two tori has its circle on tori. -/
theorem exists_mem_torus_of_isWhitneyDisk {a b : Fin N}
    {x y : SymmetricProductSpace D.Surface D.d}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw : IsWhitneyDisk (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)) x y w)
    (z : ℂ) (hz : ‖z‖ = 1) : ∃ a, diskExtension w z ∈ torus (range ∘ D.curve a) := by
  have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
  rw [StripDisc.diskExtension_apply hzb]
  rcases le_total 0 z.re with hre | hre
  exacts [⟨_, hw.2.2.1 ⟨z, hzb⟩ hz hre⟩, ⟨_, hw.2.2.2 ⟨z, hzb⟩ hz hre⟩]

/-- A triangle between three tori has its circle on tori. -/
theorem exists_mem_torus_of_isWhitneyTriangle {a b c : Fin N}
    {x y y' : SymmetricProductSpace D.Surface D.d}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw : IsWhitneyTriangle (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve c)) x y y' w)
    (z : ℂ) (hz : ‖z‖ = 1) : ∃ a, diskExtension w z ∈ torus (range ∘ D.curve a) := by
  have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
  rw [StripDisc.diskExtension_apply hzb]
  rcases le_total 0 z.re with hre | hre
  · exact ⟨_, hw.2.2.2.1 ⟨z, hzb⟩ hz hre⟩
  rcases le_total z.im 0 with him | him
  exacts [⟨_, hw.2.2.2.2.1 ⟨z, hzb⟩ hz hre him⟩, ⟨_, hw.2.2.2.2.2 ⟨z, hzb⟩ hz hre him⟩]

variable {i j l o : Fin N}

/-- **The count.**  The windings of the limits in charts that are eventually apart and the numbers
of points of concentration are together at most the winding of the rectangles. -/
theorem sum_winding_add_ncard_le_of_rectangles [Subsingleton (Fin D.k)] (m : Fin D.k)
    {h : ℕ → ℝ} (hpos : ∀ n, 0 < h n)
    {J : ℕ → ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hI : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ∀ x ∈ Δ.nearDiagonal, ∀ a : Fin D.d → ℂ,
      J n z x a = Complex.I • a)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) (h n) (J n) (diskExtension (u n)))
    {p₀ p₁ p₂ p₃ : SymmetricProductSpace D.Surface D.d}
    (hbd : ∀ n, BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h n))
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) p₀ p₁ p₂ p₃) (u n))
    {M : ℤ} (hM : ∀ n,
      HasRectangleWinding (D.w m) (rectangleClassAt (tanh_heights (hpos n)) (u n) (hbd n)) M)
    {W : Type*} [UniformSpace W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : Topology.IsInducing e) {κ : Type*} [Fintype κ] {Φ : ℕ → κ → ℂ → ℂ}
    (hΦc : ∀ n q, ContinuousOn (Φ n q) (Complex.re ⁻¹' Icc 0 1))
    (hΦS : ∀ n q, MapsTo (Φ n q) (Complex.re ⁻¹' Icc 0 1) (closedBall 0 1))
    (hΦe : ∀ n q (w : ℂ), w.re = 0 ∨ w.re = 1 → ‖Φ n q w‖ = 1)
    (hΦd : ∀ n q, DifferentiableOn ℂ (Φ n q) (Complex.re ⁻¹' Ioo 0 1))
    (hΦb : ∀ n q, MapsTo (Φ n q) (Complex.re ⁻¹' Ioo 0 1) (ball 0 1))
    (hΦi : ∀ n q, InjOn (Φ n q) (Complex.re ⁻¹' Ioo 0 1))
    {X B : κ → Set (ℝ × ℝ)} (hX : ∀ q, (X q).Finite)
    (hXΩ : ∀ q, Disjoint (X q) (Ioo (0 : ℝ) 1 ×ˢ univ)) (hB : ∀ q, (B q).Finite)
    (hBS : ∀ q, B q ⊆ Icc (0 : ℝ) 1 ×ˢ univ \ X q)
    {v : κ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : ∀ q, Bubble.IsHolomorphicIn Δ.nearDiagonal (v q))
    (hvb : ∀ q (z : ℂ), ‖z‖ = 1 → ∃ a, diskExtension (v q) z ∈ torus (range ∘ D.curve a))
    {Mo : κ → ℤ}
    (hMo : ∀ q, HasDiscWinding SymmetricProductSpace.mk (D.w m) (diskExtension (v q)) (Mo q))
    (hmeets : ∀ q, ∀ z ∈ B q, ∃ w' ∈ range D.w, Δ.MeetsNear w'
      (fun n y => diskExtension (u n) (Φ n q (y.1 + y.2 * I))) z)
    (hlim : ∀ q, TendstoLocallyUniformlyOn
      (fun n z => e (diskExtension (u n) (Φ n q (z.1 + z.2 * I))))
      (fun z => e (diskExtension (v q) (stripMap (z.1 + z.2 * I)))) atTop
      (Icc (0 : ℝ) 1 ×ˢ univ \ (B q ∪ X q)))
    (hsep : ∀ K : κ → Set (ℝ × ℝ), (∀ q, IsCompact (K q)) →
      (∀ q, K q ⊆ Icc (0 : ℝ) 1 ×ˢ univ \ X q) → ∀ᶠ n in atTop,
        InjOn (fun s : Σ _ : κ, ℝ × ℝ => Φ n s.1 (s.2.1 + s.2.2 * I))
          {s | s.2 ∈ K s.1 ∩ Ioo (0 : ℝ) 1 ×ˢ univ}) :
    ∑ q, (Mo q + (B q).ncard) ≤ M := by
  classical
  obtain ⟨hV, -, -, -⟩ := Δ.data_conditions
  obtain ⟨G, hGo, hwG, hGoff, hGcomp, hGV, -, -⟩ := Δ.exists_nhds_marked (Δ.w_mem m)
  have hoff : ∀ p, p ∉ ⋃ a, familySet D.curve a → ∀ a k, p ∉ (range ∘ D.curve a) k :=
    fun p hp a k => D.notMem_circle hp a k
  have hGc : ∀ p ∈ G, ∀ a k, p ∉ (range ∘ D.curve a) k := fun p hp => hoff p (hGoff p hp)
  have hedge : ∀ n (z : ℂ), ‖z‖ = 1 → ∃ a, diskExtension (u n) z ∈ torus (range ∘ D.curve a) :=
    fun n z hz => by
      rcases (hu n).mem_edge hz with ((h' | h') | h') | h'
      exacts [⟨i, h'⟩, ⟨j, h'⟩, ⟨l, h'⟩, ⟨o, h'⟩]
  -- the winding is that about each point near the marked one
  have hspread : ∀ {F : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {n : ℤ},
      (∀ z : ℂ, ‖z‖ = 1 → ∃ a, diskExtension F z ∈ torus (range ∘ D.curve a)) →
      HasDiscWinding SymmetricProductSpace.mk (D.w m) (diskExtension F) n →
      ∀ p ∈ G, HasDiscWinding SymmetricProductSpace.mk p (diskExtension F) n := by
    intro F n hF hn p hp
    refine HasDiscWinding.of_isPreconnected SymmetricProductSpace.isQuotientMap_mk
      SymmetricProductSpace.mk_eq_mk_iff (MultiplicityUnique.continuousOn_diskExtension F)
      isPreconnected_connectedComponentIn (fun r hr z hz P hP k hk => ?_)
      (mem_connectedComponentIn
        (show D.w m ∈ (⋃ a, familySet D.curve a)ᶜ from Δ.marked_finite_and_off.2 _ (Δ.w_mem m)))
      (hGcomp hp) hn
    obtain ⟨a, ha⟩ := hF z (mem_sphere_zero_iff_norm.1 hz)
    exact notMem_points_of_mem_torus (hoff r (connectedComponentIn_subset _ _ hr) a) ha
      (hP ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, hk⟩)
  have hwin : ∀ n, ∀ p ∈ G,
      HasDiscWinding SymmetricProductSpace.mk p (diskExtension (u n)) M := fun n =>
    hspread (hedge n) ((hasRectangleWinding_rectangleClassAt_iff (D.w_notMem_circle' m i)
      (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) (D.w_notMem_circle' m o) _ (hbd n)).1
        (hM n))
  -- the count on each divisor
  have hdom : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, z ∈ closedBall (0 : ℂ) 1 \ rectangleCorners (h n) :=
    fun n z hz => ⟨ball_subset_closedBall hz,
      disjoint_left.1 (disjoint_ball_rectangleCorners _) hz⟩
  have hhol : ∀ n, Bubble.IsHolomorphicIn Δ.nearDiagonal (u n) := fun n =>
    ⟨(hu n).smooth.mono (hdom n),
      fun z hz hzV => ((hu n).holomorphic z hz).trans (hI n z hz _ hzV _)⟩
  have hcount : ∀ n, ∀ p ∈ G,
      {z ∈ ball (0 : ℂ) 1 | p ∈ points (diskExtension (u n) z)}.Finite ∧
        ({z ∈ ball (0 : ℂ) 1 | p ∈ points (diskExtension (u n) z)}.ncard : ℤ) ≤ M := by
    intro n p hp
    obtain ⟨S, hS, hSl, hSw⟩ := hwin n p hp
    refine Polygon.finite_and_ncard_le_of_hasWinding hV ?_ (hI n) (hhol n).contMDiffOn
      (fun z hz _ => (hu n).holomorphic z hz) (fun z hz => ?_) hS hSl hSw
    · rintro _ ⟨t, ht, rfl⟩
      exact hGV p hp t ht
    · rintro ⟨t, ⟨r, hr⟩, ht⟩
      obtain ⟨a, ha⟩ := hedge n z hz
      rw [diskExtension, dif_pos z.2] at ha
      exact notMem_points_of_mem_torus (hGc p hp a) ha
        (ht ▸ SymmetricProductSpace.mem_points_mk.2 ⟨r, hr⟩)
  have hscont : ContinuousOn stripMap (Complex.re ⁻¹' Icc (0 : ℝ) 1) := fun w hw =>
    (hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero hw.1 hw.2)).continuousAt.continuousWithinAt
  have hsum := Δ.sum_winding_add_le_of_charts (b := M.toNat) hGo hwG hGcomp hGV he hhol
    (fun n z hz p hp => (hedge n z hz).elim fun a ha => notMem_points_of_mem_torus (hGc p hp a) ha)
    (fun n p hp => ⟨(hcount n p hp).1, Int.ofNat_le.1
      ((hcount n p hp).2.trans (Int.self_le_toNat M))⟩)
    hΦc hΦS hΦe hΦd hΦb hΦi hX hXΩ hB hBS
    (g := fun q z => diskExtension (v q) (stripMap (z.1 + z.2 * I)))
    (fun q => (StripDisc.continuousOn_diskExtension.comp (hscont.comp
      (Continuous.continuousOn (by fun_prop)) fun z hz' => by simpa using hz'.1)
      fun z hz' => StripDisc.stripMap_mem_closedBall (by simpa using hz'.1)).mono sdiff_subset)
    hlim hsep hv
    (fun q z hz' => (hvb q z hz').elim fun a ha => Δ.nodup_points_of_mem_torus ha)
    (fun q z hz' p hp => (hvb q z hz').elim fun a ha =>
      notMem_points_of_mem_torus (hGc p hp a) ha)
    (fun q => hspread (hvb q) (hMo q)) (Ψ := fun _ => stripMap)
    (fun _ => ⟨fun w hw => mem_ball_zero_iff.2 (norm_stripMap_lt hw.1 hw.2),
      fun w hw w' hw' e' => by
        rw [← stripInv_stripMap (Ioo_subset_Icc_self hw),
          ← stripInv_stripMap (Ioo_subset_Icc_self hw'), e'],
      fun w hw =>
        have hw' := mem_ball_zero_iff.1 hw
        ⟨stripInv w, ⟨re_stripInv_pos hw', re_stripInv_lt_one hw'⟩, stripMap_stripInv hw'⟩⟩)
    fun _ _ _ => rfl
  have hall : ∀ q, {z ∈ B q | Δ.MeetsNear (D.w m)
      (fun n y => diskExtension (u n) (Φ n q (y.1 + y.2 * I))) z} = B q := fun q =>
    sep_eq_self_iff_mem_true.2 fun z hz' => by
      obtain ⟨_, ⟨m', rfl⟩, hm'⟩ := hmeets q z hz'
      rwa [Subsingleton.elim m' m] at hm'
  have hM0 : 0 ≤ M := (Nat.cast_nonneg _).trans (hcount 0 (D.w m) hwG).2
  rw [Int.toNat_of_nonneg hM0, Finset.sum_congr rfl fun q _ => by rw [hall q]] at hsum
  exact hsum

end MultiAnalyticData

end FloerAnalysis

end
