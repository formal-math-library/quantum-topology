/-
The three upper families of the surgery triangle cross one another transversally and simply.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleThin

/-!
# The upper families of the surgery triangle

The meridian family, the middle family and the third family meet pairwise in a band where two of
the graphs agree, transversally, and on the torus in one point each, `(0, h 0)`, `(0, 0)` and
`(h 0, 0)` for the height `h` of the middle curve, where `h 0 = 3 ε / 10`.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.crosses_upper`: they cross.
* `FloerAnalysis.Surgery.TriangleFrame.mem_meridian_middle`, `mem_meridian_longitude`,
  `mem_middle_longitude`: their common points.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FloerAnalysis.Surgery

/-- The middle curve meets the axes at the height `3 ε / 10`. -/
theorem middleHeight_zero {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    middleHeight hε hε' 0 = 3 / 10 * ε := by
  have h0 : squeeze (1 / 8) ε 0 = 0 := by
    rw [squeeze_of_abs_le (by norm_num) (by norm_num) (m := 0) (by norm_num)]
    simp
  have h := diagonalHeight_squeeze (η := 1 / 8) (by norm_num) (by norm_num) hε hε' (3 / 10) 0
  rw [h0, sub_zero, squeeze_of_abs_le (by norm_num) (by norm_num) (m := 0) (by norm_num [abs_lt])]
    at h
  rw [middleHeight, h]
  push_cast
  ring

/-- The slope of the middle curve does not vanish. -/
theorem deriv_middleHeight_ne_zero {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (u : ℝ) :
    deriv (middleHeight hε hε') u ≠ 0 := by
  intro h0
  have hd : ∀ v, DifferentiableAt ℝ (middleHeight hε hε') v := fun v =>
    (contDiff_diagonalHeight _ _ hε hε' _).differentiable (by simp) v
  have h := ((hd (middleHeight hε hε' u)).hasDerivAt.comp u (hd u).hasDerivAt).deriv
  rw [h0, mul_zero, show middleHeight hε hε' ∘ middleHeight hε hε' = id from
    funext fun v => diagonalHeight_diagonalHeight _ _ hε hε' _ v, deriv_id] at h
  exact one_ne_zero h

namespace TriangleFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)

/-- A point of two systems of graphs and curves of the torus is where two graphs agree, or on both
curves of the torus. -/
theorem mem_graphs_inter {h₁ h₂ : ℝ → ℝ} (hper : Periodic h₂ (2 * Real.pi))
    (hs₁ : ∀ s, |h₁ s| < 1) (hs₂ : ∀ s, |h₂ s| < 1) {T₁ T₂ : Set S}
    (hT₁ : T₁ ⊆ F.torus '' cross F.radius) (hT₂ : T₂ ⊆ F.torus '' cross F.radius) {p : S}
    (h : p ∈ ((⋃ i, range fun s => F.band i (s, h₁ s)) ∪ T₁) ∩
      ((⋃ i, range fun s => F.band i (s, h₂ s)) ∪ T₂)) :
    (∃ i s, h₁ s = h₂ s ∧ p = F.band i (s, h₁ s)) ∨ p ∈ T₁ ∩ T₂ := by
  rcases h.1 with h1 | h1
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h1
    exact Or.inl ⟨i, s, (F.band_mem_iff i hper hs₂ hT₂ (x := (s, h₁ s)) (hs₁ s)).1 h.2, rfl⟩
  · rcases h.2 with h2 | h2
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h2
      obtain ⟨y, hy, he⟩ := hT₁ h1
      exact absurd he.symm (F.band_ne_torus i _ (hs₂ s) y hy)
    · exact Or.inr ⟨h1, h2⟩

/-- The curves of the torus lie in the cross. -/
theorem range_torus_subset {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hr : ε ≤ F.radius) :
    (range fun v => F.torus (0, v)) ⊆ F.torus '' cross F.radius ∧
      (range fun u => F.torus (u, 0)) ⊆ F.torus '' cross F.radius ∧
      (range fun u => F.torus (u, middleHeight hε hε' u)) ⊆ F.torus '' cross F.radius :=
  ⟨range_subset_iff.2 fun v => ⟨_, F.meridian_mem_cross v, rfl⟩,
    range_subset_iff.2 fun u => ⟨_, F.longitude_mem_cross u, rfl⟩,
    range_subset_iff.2 fun u => ⟨_, diagonalHeight_mem_cross _ _ hε hε' (by norm_num) (by norm_num)
      hr u, rfl⟩⟩

/-- Adding integers to the coordinates does nothing. -/
theorem torus_eq_of_sub {x y : ℝ × ℝ} (h₁ : ∃ m : ℤ, x.1 - y.1 = m)
    (h₂ : ∃ n : ℤ, x.2 - y.2 = n) : F.torus x = F.torus y := by
  obtain ⟨m, hm⟩ := h₁
  obtain ⟨n, hn⟩ := h₂
  rw [← F.torus_periodic y m n]
  congr 1
  exact Prod.ext (by linarith) (by linarith)

section Common

variable {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (hr : ε ≤ F.radius)

include hr in
/-- The common points of the meridian family and the middle family. -/
theorem mem_meridian_middle {p : S}
    (h : p ∈ circleSet F.meridianSystem ∩ circleSet (F.middleSystem hε (by linarith))) :
    (∃ i s, Real.sin s = 0 ∧ p = F.band i (s, 0)) ∨ p = F.torus (0, 3 / 10 * ε) := by
  obtain ⟨hm, -, hd⟩ := F.range_torus_subset hε (by linarith) hr
  rw [circleSet_meridianSystem, circleSet_middleSystem] at h
  rcases F.mem_graphs_inter (h₁ := fun _ => 0) (fun s => by simp) (fun _ => by simp)
    (abs_middleGraph_lt hε (by linarith)) hm hd h with ⟨i, s, he, rfl⟩ | ⟨⟨v, rfl⟩, u, hu⟩
  · exact Or.inl ⟨i, s, (mul_eq_zero.1 he.symm).resolve_left hε.ne', rfl⟩
  · right
    obtain ⟨⟨m, hm'⟩, n, hn⟩ := F.torus_injective _ (diagonalHeight_mem_cross _ _ hε _
      (by norm_num) (by norm_num) hr u) _ (F.meridian_mem_cross v) hu
    simp only at hm' hn
    rw [sub_zero] at hm'
    subst hm'
    have h0 := diagonalHeight_add_intCast (η := 1 / 8) (by norm_num) (by norm_num) hε
      (by linarith : ε ≤ 1) (3 / 10) 0 m
    rw [zero_add] at h0
    refine F.torus_eq_of_sub ⟨0, by simp⟩ ⟨-m - n, ?_⟩
    rw [← middleHeight_zero hε (by linarith : ε ≤ 1), middleHeight]
    push_cast
    linarith

/-- The common points of the meridian family and the third family. -/
theorem mem_meridian_longitude {p : S}
    (h : p ∈ circleSet F.meridianSystem ∩ circleSet (F.longitudeSystem ε)) (hε : 0 < ε)
    (hε' : ε < 1 / 2) :
    (∃ i s, Real.sin (s - Real.pi / 3) = 0 ∧ p = F.band i (s, 0)) ∨ p = F.torus (0, 0) := by
  rw [circleSet_meridianSystem, circleSet_longitudeSystem] at h
  rcases F.mem_graphs_inter (h₁ := fun _ => 0) (fun s => by
      rw [show s + 2 * Real.pi - Real.pi / 3 = s - Real.pi / 3 + 2 * Real.pi by ring,
        Real.sin_add_two_pi]) (fun _ => by simp) (abs_longitudeGraph_lt hε hε')
    (range_subset_iff.2 fun v => ⟨_, F.meridian_mem_cross v, rfl⟩)
    (range_subset_iff.2 fun u => ⟨_, F.longitude_mem_cross u, rfl⟩) h with
    ⟨i, s, he, rfl⟩ | ⟨⟨v, rfl⟩, u, hu⟩
  · exact Or.inl ⟨i, s, (mul_eq_zero.1 he.symm).resolve_left (by linarith), rfl⟩
  · right
    obtain ⟨-, n, hn⟩ := F.torus_injective _ (F.longitude_mem_cross u) _ (F.meridian_mem_cross v) hu
    refine F.torus_eq_of_sub ⟨0, by simp⟩ ⟨-n, ?_⟩
    simp only at hn
    push_cast
    linarith

include hr in
/-- The common points of the middle and the third family. -/
theorem mem_middle_longitude {p : S}
    (h : p ∈ circleSet (F.middleSystem hε (by linarith)) ∩ circleSet (F.longitudeSystem ε)) :
    (∃ i s, Real.cos s = 0 ∧ p = F.band i (s, ε * Real.sin s)) ∨ p = F.torus (3 / 10 * ε, 0) := by
  obtain ⟨-, hl, hd⟩ := F.range_torus_subset hε (by linarith) hr
  rw [circleSet_middleSystem, circleSet_longitudeSystem] at h
  rcases F.mem_graphs_inter (h₁ := fun s => ε * Real.sin s) (fun s => by
      rw [show s + 2 * Real.pi - Real.pi / 3 = s - Real.pi / 3 + 2 * Real.pi by ring,
        Real.sin_add_two_pi]) (abs_middleGraph_lt hε (by linarith)) (abs_longitudeGraph_lt hε hε')
    hd hl h with ⟨i, s, he, rfl⟩ | ⟨⟨u, rfl⟩, w, hw⟩
  · refine Or.inl ⟨i, s, ?_, rfl⟩
    rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three] at he
    have h3 : Real.sqrt 3 * ε ≠ 0 := mul_ne_zero (by norm_num) hε.ne'
    exact (mul_eq_zero.1 (show Real.sqrt 3 * ε * Real.cos s = 0 by linarith)).resolve_left h3
  · right
    obtain ⟨⟨m, hm'⟩, n, hn⟩ := F.torus_injective _ (F.longitude_mem_cross w) _
      (diagonalHeight_mem_cross _ _ hε _ (by norm_num) (by norm_num) hr u) hw
    simp only at hm' hn
    have hu := diagonalHeight_diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε
      (by linarith : ε ≤ 1) (3 / 10) u
    have h0 := diagonalHeight_add_intCast (η := 1 / 8) (by norm_num) (by norm_num) hε
      (by linarith : ε ≤ 1) (3 / 10) 0 (-n)
    push_cast at h0
    rw [show diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε (by linarith : ε ≤ 1)
      (3 / 10) u = 0 + -(n : ℝ) by linarith, h0] at hu
    refine F.torus_eq_of_sub ⟨n, ?_⟩ ⟨-n, by push_cast; linarith⟩
    rw [← middleHeight_zero hε (by linarith : ε ≤ 1), middleHeight]
    linarith

end Common

variable [RiemannSurface S]

/-- The velocity of a closed curve that runs as `G ∘ q`. -/
theorem velocity_eq_bandDeriv {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) {G : ℝ × ℝ → S}
    {q : ℝ → ℝ × ℝ} {θ : ℝ} {v : ℝ × ℝ} (hG : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (q θ))
    (hq : HasDerivAt q v θ) (he : ∀ φ, c (Circle.exp φ) = G (q φ)) :
    velocity c (Circle.exp θ) = Isotopy.bandDeriv G (q θ) v := by
  rw [← RegionIndex.curveVelocity_comp_exp hc θ]
  exact curveVelocity_comp hG hq (Eventually.of_forall he)

/-- Two systems of graphs and curves of the torus cross when their graphs cross and their curves
of the torus have independent velocities at common points. -/
theorem crosses_snoc {a b : Fin (t + 1) → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) {h₁ h₂ : ℝ → ℝ} {q₁ q₂ v₁ v₂ : ℝ → ℝ × ℝ}
    (ha₁ : ∀ i φ, a (Fin.castSucc i) (Circle.exp φ) = F.band i (φ, h₁ φ))
    (hb₁ : ∀ i φ, b (Fin.castSucc i) (Circle.exp φ) = F.band i (φ, h₂ φ))
    (ha₂ : ∀ φ, a (Fin.last t) (Circle.exp φ) = F.torus (q₁ φ))
    (hb₂ : ∀ φ, b (Fin.last t) (Circle.exp φ) = F.torus (q₂ φ))
    (hh₁ : ∀ s, DifferentiableAt ℝ h₁ s) (hh₂ : ∀ s, DifferentiableAt ℝ h₂ s)
    (hp₂ : Periodic h₂ (2 * Real.pi)) (hs₁ : ∀ s, |h₁ s| < 1) (hs₂ : ∀ s, |h₂ s| < 1)
    (hq₁ : ∀ φ, HasDerivAt q₁ (v₁ φ) φ ∧ q₁ φ ∈ cross F.radius)
    (hq₂ : ∀ φ, HasDerivAt q₂ (v₂ φ) φ ∧ q₂ φ ∈ cross F.radius)
    (hgraph : ∀ s, h₁ s = h₂ s → deriv h₁ s ≠ deriv h₂ s)
    (htorus : ∀ θ φ, (∃ m : ℤ, (q₁ θ).1 - (q₂ φ).1 = m) → (∃ n : ℤ, (q₁ θ).2 - (q₂ φ).2 = n) →
      (v₁ θ).1 * (v₂ φ).2 - (v₁ θ).2 * (v₂ φ).1 ≠ 0) :
    Crosses a b := by
  intro i j s u h
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective u
  induction i using Fin.lastCases with
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      rw [ha₁, hb₂] at h
      exact absurd h (F.band_ne_torus i _ (hs₁ θ) _ (hq₂ φ).2)
    | cast j =>
      rw [ha₁, hb₁] at h
      obtain rfl := F.band_disjoint i j _ _ (hs₁ θ) (hs₂ φ) h
      obtain ⟨h2, k, hk⟩ := (F.isBand i).injective _ _ (hs₁ θ) (hs₂ φ) h
      simp only at h2 hk
      have hθφ : θ = φ + k * (2 * Real.pi) := by linarith
      have he : Circle.exp φ = Circle.exp θ := Circle.exp_eq_exp.2 ⟨-k, by push_cast; linarith⟩
      have h12 : h₁ θ = h₂ θ := by rw [h2, hθφ, hp₂.int_mul k φ]
      rw [he]
      have d₁ := ((hasDerivAt_id' θ).prodMk (hh₁ θ).hasDerivAt)
      have d₂ := ((hasDerivAt_id' θ).prodMk (hh₂ θ).hasDerivAt)
      rw [velocity_eq_bandDeriv (ha.contMDiff _)
          (((F.isBand i).contMDiff _).mdifferentiableAt (by simp)) d₁ (ha₁ i),
        velocity_eq_bandDeriv (hb.contMDiff _)
          (((F.isBand i).contMDiff _).mdifferentiableAt (by simp)) d₂ (hb₁ i),
        ← h12, im_conj_mul_eq_signedArea, Isotopy.signedArea_map]
      refine mul_ne_zero ?_ (Isotopy.signedArea_unit_ne_zero
        ((F.isBand i).bandDeriv_injective (hs₁ θ)))
      simpa [sub_eq_zero] using fun e => hgraph θ h12 e.symm
  | last =>
    induction j using Fin.lastCases with
    | cast j =>
      rw [ha₂, hb₁] at h
      exact absurd h.symm (F.band_ne_torus j _ (hs₂ φ) _ (hq₁ θ).2)
    | last =>
      rw [ha₂, hb₂] at h
      obtain ⟨⟨m, hm⟩, n, hn⟩ := F.torus_injective _ (hq₁ θ).2 _ (hq₂ φ).2 h
      rw [velocity_eq_bandDeriv (ha.contMDiff _)
          ((F.torus_isLocalDiffeomorphAt _ (hq₁ θ).2).mdifferentiableAt (by simp)) (hq₁ θ).1 ha₂,
        velocity_eq_bandDeriv (hb.contMDiff _)
          ((F.torus_isLocalDiffeomorphAt _ (hq₂ φ).2).mdifferentiableAt (by simp)) (hq₂ φ).1 hb₂,
        F.bandDeriv_torus_translate (hq₂ φ).2 m n
          (show q₁ θ = ((q₂ φ).1 + m, (q₂ φ).2 + n) from Prod.ext (by linarith) (by linarith)),
        im_conj_mul_eq_signedArea, Isotopy.signedArea_map]
      exact mul_ne_zero (htorus θ φ ⟨m, hm⟩ ⟨n, hn⟩) (Isotopy.signedArea_unit_ne_zero
        ((F.torus_isLocalDiffeomorphAt _ (hq₂ φ).2).bijective_mfderiv (by simp)).1)

/-- **The upper families cross one another.** -/
theorem crosses_upper {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (hr : ε ≤ F.radius) :
    Crosses F.meridianSystem (F.middleSystem hε (by linarith)) ∧
      Crosses F.meridianSystem (F.longitudeSystem ε) ∧
      Crosses (F.middleSystem hε (by linarith)) (F.longitudeSystem ε) := by
  have hβ := F.isCurveFamily_meridianSystem
  have hγ := Diag.isCurveFamily_of_isSmoothEmbedding
    (F.isSmoothEmbedding_middleSystem hε (by linarith) hr)
    (F.disjoint_middleSystem hε (by linarith) hr)
  have hδ := Diag.isCurveFamily_of_isSmoothEmbedding (F.isSmoothEmbedding_longitudeSystem hε hε')
    (F.disjoint_longitudeSystem hε hε')
  have hε1 : ε ≤ 1 := by linarith
  have hpγ : Periodic (fun s => ε * Real.sin s) (2 * Real.pi) := fun s => by simp
  have hpδ : Periodic (fun s => 2 * ε * Real.sin (s - Real.pi / 3)) (2 * Real.pi) := fun s => by
    simp only
    rw [show s + 2 * Real.pi - Real.pi / 3 = s - Real.pi / 3 + 2 * Real.pi by ring,
      Real.sin_add_two_pi]
  have hβ₁ : ∀ i φ, F.meridianSystem (Fin.castSucc i) (Circle.exp φ) = F.band i (φ, 0) :=
    fun i φ => by
      simp only [meridianSystem, Fin.snoc_castSucc, graphCircle]
      exact circleDescent_exp ((F.isBand i).periodic_graph (h := 0) fun _ => rfl) φ
  have hβ₂ : ∀ φ, F.meridianSystem (Fin.last t) (Circle.exp φ) =
      F.torus (0, φ / (2 * Real.pi)) := fun φ => by
    simp only [meridianSystem, Fin.snoc_last, graphCircle]
    exact circleDescent_exp F.periodic_meridianChart φ
  have hγ₁ : ∀ i φ, F.middleSystem hε hε1 (Fin.castSucc i) (Circle.exp φ) =
      F.band i (φ, ε * Real.sin φ) := fun i φ => by
    simp only [middleSystem, Fin.snoc_castSucc, graphCircle]
    exact circleDescent_exp ((F.isBand i).periodic_graph hpγ) φ
  have hγ₂ : ∀ φ, F.middleSystem hε hε1 (Fin.last t) (Circle.exp φ) =
      F.torus (φ / (2 * Real.pi), middleHeight hε hε1 (φ / (2 * Real.pi))) := fun φ => by
    simp only [middleSystem, Fin.snoc_last, graphCircle]
    exact circleDescent_exp (F.periodic_longitudeChart fun u => ⟨-1, by
      have := diagonalHeight_add_intCast (η := 1 / 8) (by norm_num) (by norm_num) hε hε1
        (3 / 10) u 1
      push_cast at this ⊢
      linarith⟩) φ
  have hδ₁ : ∀ i φ, F.longitudeSystem ε (Fin.castSucc i) (Circle.exp φ) =
      F.band i (φ, 2 * ε * Real.sin (φ - Real.pi / 3)) := fun i φ => by
    simp only [longitudeSystem, Fin.snoc_castSucc, graphCircle]
    exact circleDescent_exp ((F.isBand i).periodic_graph hpδ) φ
  have hδ₂ : ∀ φ, F.longitudeSystem ε (Fin.last t) (Circle.exp φ) =
      F.torus (φ / (2 * Real.pi), 0) := fun φ => by
    simp only [longitudeSystem, Fin.snoc_last, graphCircle]
    exact circleDescent_exp F.periodic_longitude φ
  set c : ℝ := (2 * Real.pi)⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero Real.two_pi_pos.ne'
  have hlin : ∀ φ : ℝ, HasDerivAt (fun φ => φ / (2 * Real.pi)) c φ := fun φ => by
    simpa [hc, one_div] using (hasDerivAt_id' φ).div_const (2 * Real.pi)
  have qβ : ∀ φ : ℝ, HasDerivAt (fun φ : ℝ => ((0 : ℝ), φ / (2 * Real.pi))) ((0 : ℝ), c) φ ∧
      ((0 : ℝ), φ / (2 * Real.pi)) ∈ cross F.radius := fun φ =>
    ⟨(hasDerivAt_const _ _).prodMk (hlin φ), F.meridian_mem_cross _⟩
  have qγ : ∀ φ : ℝ, HasDerivAt
      (fun φ : ℝ => (φ / (2 * Real.pi), middleHeight hε hε1 (φ / (2 * Real.pi))))
        (c, deriv (middleHeight hε hε1) (φ / (2 * Real.pi)) * c) φ ∧
      (φ / (2 * Real.pi), middleHeight hε hε1 (φ / (2 * Real.pi))) ∈ cross F.radius := fun φ =>
    ⟨(hlin φ).prodMk ((((contDiff_diagonalHeight _ _ hε hε1 _).differentiable (by simp)
      _).hasDerivAt).comp φ (hlin φ)),
      diagonalHeight_mem_cross _ _ hε hε1 (by norm_num) (by norm_num) hr _⟩
  have qδ : ∀ φ : ℝ, HasDerivAt (fun φ : ℝ => (φ / (2 * Real.pi), (0 : ℝ))) (c, (0 : ℝ)) φ ∧
      (φ / (2 * Real.pi), (0 : ℝ)) ∈ cross F.radius := fun φ =>
    ⟨(hlin φ).prodMk (hasDerivAt_const _ _), F.longitude_mem_cross _⟩
  have dγ : ∀ s, deriv (fun s => ε * Real.sin s) s = ε * Real.cos s := fun s => by
    rw [deriv_const_mul_field, Real.deriv_sin]
  have dδ : ∀ s, deriv (fun s => 2 * ε * Real.sin (s - Real.pi / 3)) s =
      2 * ε * Real.cos (s - Real.pi / 3) := fun s => by
    rw [deriv_const_mul_field, deriv_comp_sub_const (f := Real.sin), Real.deriv_sin]
  refine ⟨F.crosses_snoc hβ hγ hβ₁ hγ₁ hβ₂ hγ₂ (fun _ => differentiableAt_const _)
      (fun _ => by fun_prop) hpγ (fun _ => by simp) (abs_middleGraph_lt hε (by linarith)) qβ qγ
      (fun s h0 => ?_) (fun _ _ _ _ => by simp [hc0]),
    F.crosses_snoc hβ hδ hβ₁ hδ₁ hβ₂ hδ₂ (fun _ => differentiableAt_const _)
      (fun _ => by fun_prop) hpδ (fun _ => by simp) (abs_longitudeGraph_lt hε hε') qβ qδ
      (fun s h0 => ?_) (fun _ _ _ _ => by simp [hc0]),
    F.crosses_snoc hγ hδ hγ₁ hδ₁ hγ₂ hδ₂ (fun _ => by fun_prop) (fun _ => by fun_prop) hpδ
      (abs_middleGraph_lt hε (by linarith)) (abs_longitudeGraph_lt hε hε') qγ qδ
      (fun s h0 => ?_) (fun _ _ _ _ => by
        simp [hc0, deriv_middleHeight_ne_zero hε hε1])⟩
  · rw [deriv_const, dγ]
    intro h1
    have hs : Real.sin s = 0 := (mul_eq_zero.1 h0.symm).resolve_left hε.ne'
    have hcs : Real.cos s = 0 := (mul_eq_zero.1 h1.symm).resolve_left hε.ne'
    nlinarith [Real.sin_sq_add_cos_sq s]
  · rw [deriv_const, dδ]
    intro h1
    have hs : Real.sin (s - Real.pi / 3) = 0 :=
      (mul_eq_zero.1 h0.symm).resolve_left (by linarith)
    have hcs : Real.cos (s - Real.pi / 3) = 0 :=
      (mul_eq_zero.1 h1.symm).resolve_left (by linarith)
    nlinarith [Real.sin_sq_add_cos_sq (s - Real.pi / 3)]
  · rw [dγ, dδ]
    simp only [Real.sin_sub, Real.cos_sub, Real.sin_pi_div_three, Real.cos_pi_div_three] at h0 ⊢
    intro h1
    have h3 : Real.sqrt 3 * ε ≠ 0 := mul_ne_zero (by norm_num) hε.ne'
    have hcs : Real.cos s = 0 :=
      (mul_eq_zero.1 (show Real.sqrt 3 * ε * Real.cos s = 0 by linarith)).resolve_left h3
    have hs : Real.sin s = 0 :=
      (mul_eq_zero.1 (show Real.sqrt 3 * ε * Real.sin s = 0 by linarith)).resolve_left h3
    nlinarith [Real.sin_sq_add_cos_sq s]

end TriangleFrame

end FloerAnalysis.Surgery
