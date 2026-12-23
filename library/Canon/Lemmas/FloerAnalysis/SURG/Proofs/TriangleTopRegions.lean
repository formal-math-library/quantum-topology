/-
The small triangles at the tops of the surgery triangle and their classes.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleEdgeRegions
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleTopTorus
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTopThird
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTops

/-!
# The triangles at the tops

In every tunnel the core, the middle graph and the third graph bound a small triangle at the three
tops, and on the torus they are joined by either of the two triangles of the three straight lines.
With each of these two the regions in the tunnels give a class of triangles of index zero at the
tops, whose domain is non-negative, zero off the regions and without jumps elsewhere.

## Main definitions

* `FloerAnalysis.Surgery.TriangleFrame.TopRegions`: the regions and their data.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.nonempty_topRegions`: they exist.
* `FloerAnalysis.Surgery.TriangleFrame.TopRegions.exists_class`: the class and its domain.
-/

open Set Metric Function HeegaardFloer HeegaardFloer.ClassMaslov Manifold Manifold3
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Surgery.TriangleFrame

open Isotopy (waveTriangle IsEdgeTurns wave)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}

/-- The third graph as a wave. -/
theorem wave_third (ε s : ℝ) :
    wave (ε, -(√3 * ε)) s = 2 * ε * Real.sin (s - π / 3) := by
  rw [wave, Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring

/-- The regions at the tops with the triangle of the corner `m` on the torus. -/
structure TopRegions (F : TriangleFrame S t) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (σ m c : ℝ)
    extends EdgeRegions F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε) where
  /-- In a tunnel the region lies in the triangle of the graphs. -/
  subset_band : ∀ i : Fin t, K i.castSucc ⊆ F.band i '' waveTriangle ε (ε, -(√3 * ε))
  /-- On the torus it lies in the triangle of the corner. -/
  subset_torus : K (Fin.last t) ⊆ F.squeezedTorus ε '' cornerTriangle σ m c
  /-- The vertex of the first and second family. -/
  top₁ : F.topFirst ε = SymmetricProductSpace.mk fun k => Ψ k (-Complex.I)
  /-- The vertex of the second and third family. -/
  top₂ : F.topSecond ε = SymmetricProductSpace.mk fun k => Ψ k (-1)
  /-- The vertex of the first and third family. -/
  top₃ : F.topThird = SymmetricProductSpace.mk fun k => Ψ k Complex.I

variable {F : TriangleFrame S t} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}

/-- A point of a triangle of the graphs has height at most `ε`. -/
theorem abs_le_of_mem_waveTriangle (hε : 0 < ε) (hε1 : ε < 1) {p : ℝ × ℝ}
    (hp : p ∈ waveTriangle ε (ε, -(√3 * ε))) : p.1 ∈ Icc 0 π ∧ |p.2| ≤ ε := by
  obtain ⟨h1, h2, -⟩ := Isotopy.mem_waveTriangle_spec hε hε1
    (by simpa using mul_pos (by positivity : (0 : ℝ) < √3) hε) hp
  exact ⟨h1, h2⟩

/-- The triangles of the corners lie in the bands about the axes. -/
theorem mem_bands_of_mem_cornerTriangle {σ : ℝ} {m : ℤ} {c : ℝ} (h : IsCorner σ m c) {x : ℝ × ℝ}
    (hx : x ∈ cornerTriangle σ m c) : x ∈ TorusModel.bands (1 / 8) := by
  obtain ⟨hσ2, hσc, -, hc1⟩ := h.facts
  obtain ⟨p, ⟨h1, h2, h3⟩, rfl⟩ := hx
  have habsσ : ∀ x : ℝ, |σ * x| = |x| := fun x => by
    rcases mul_self_eq_one_iff.1 hσ2 with e | e <;> simp [e]
  by_cases hh : c - p.1 < 3 / 8
  · refine Or.inl ⟨m, ?_⟩
    rw [show (cornerCoord σ m p).1 - (m : ℝ) = σ * (p.1 - c) by
      simp only [cornerCoord]; linarith, habsσ, abs_lt]
    constructor <;> linarith
  · refine Or.inr ⟨m, ?_⟩
    rw [show (cornerCoord σ m p).2 - (m : ℝ) = σ * (p.2 - p.1) by
      simp only [cornerCoord]; ring, habsσ, abs_lt]
    constructor <;> linarith

variable [RiemannSurface S] [PreconnectedSpace S]

/-- **The regions exist.** -/
theorem nonempty_topRegions (F : TriangleFrame S t) (hε : 0 < ε) (hε' : ε ≤ 1) (hε4 : ε < 1 / 4)
    (hr : ε ≤ F.radius) {σ : ℝ} {m : ℤ} {c : ℝ} (hσmc : IsCorner σ m c) :
    Nonempty (F.TopRegions hε hε' σ m c) := by
  obtain ⟨Φ₀, Ψ₀, φ₀, K₀, σa₀, σb₀, σc₀, La₀, Lb₀, Lc₀, hreg₀, hsub₀, hφ₀, hsrc₀, hx₀, hy₀, hv₀,
    hedge₀⟩ := F.exists_cornerTriangle hε (by linarith) hr hσmc
  set u : ℝ × ℝ := (ε, -(√3 * ε)) with hu
  have h3 : √3 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
  have h30 : 0 < √3 := by positivity
  have hu2 : u.2 < 0 := by simpa [hu] using mul_pos h30 hε
  have hu1 : |u.1| + |u.2| < 1 := by
    simp only [hu, abs_neg, abs_of_pos hε, abs_of_pos (mul_pos h30 hε)]
    nlinarith
  have hw₂ : ∀ s, wave (ε, 0) s = ε * Real.sin s := fun s => by simp [wave]
  have hper₃ : Periodic (fun s => 2 * ε * Real.sin (s - π / 3)) (2 * π) := fun s => by
    simp only
    rw [show s + 2 * π - π / 3 = s - π / 3 + 2 * π by ring, Real.sin_add_two_pi]
  obtain ⟨hm, hl, hd⟩ := F.range_torus_subset hε hε' hr
  have h2 : ε < 1 / 2 := by linarith
  choose Φ Ψ φ σa σb σc La Lb Lc hreg hφ hsrc hx hv hy hedge using fun i =>
    (F.isBand i).exists_waveTriangle (F.isPositiveAt_band i) hε (by linarith) hu2 hu1
      (A := circleSet F.meridianSystem)
      (B := circleSet (F.middleSystem hε hε') ∪ circleSet (F.longitudeSystem ε))
      (fun p hp hA => by
        rw [circleSet_meridianSystem] at hA
        exact (F.band_mem_iff i (h := fun _ => 0) (fun _ => rfl) (fun _ => by simp) hm hp).1 hA)
      (fun p hp hB => hB.imp
        (fun hB => by
          rw [circleSet_middleSystem] at hB
          rw [hw₂]
          exact (F.band_mem_iff i (h := fun s => ε * Real.sin s) (fun s => by simp)
            (abs_middleGraph_lt hε (by linarith)) hd hp).1 hB)
        fun hB => by
          rw [circleSet_longitudeSystem] at hB
          rw [wave_third]
          exact (F.band_mem_iff i hper₃ (abs_longitudeGraph_lt hε h2) hl hp).1 hB)
      (ca := F.meridianSystem i.castSucc) (cb := F.middleSystem hε hε' i.castSucc)
      (cc := F.longitudeSystem ε i.castSucc) (σ := 1) (b := 0) (one_mul 1)
      (fun s => by
        rw [one_mul, add_zero]
        simp only [meridianSystem, Fin.snoc_castSucc, graphCircle]
        exact circleDescent_exp ((F.isBand i).periodic_graph (h := 0) fun _ => rfl) s)
      (fun s => by
        rw [one_mul, add_zero, hw₂]
        simp only [middleSystem, Fin.snoc_castSucc, graphCircle]
        exact circleDescent_exp ((F.isBand i).periodic_graph fun s => by simp) s)
      (fun s => by
        rw [one_mul, add_zero, wave_third]
        simp only [longitudeSystem, Fin.snoc_castSucc, graphCircle]
        exact circleDescent_exp ((F.isBand i).periodic_graph hper₃) s)
  have harg₁ : Isotopy.waveArg 0 u = π / 3 := by
    have e : (⟨(u - 0).1, -(u - 0).2⟩ : ℂ) =
        (2 * ε : ℝ) * (Complex.cos (π / 3 : ℝ) + Complex.sin (π / 3 : ℝ) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
        Real.sin_pi_div_three]
      refine Complex.ext ?_ ?_
      · simp [hu]
        ring
      · simp [hu]
        ring
    rw [Isotopy.waveArg, e, Complex.arg_mul_cos_add_sin_mul_I (by positivity)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
  have harg₂ : Isotopy.waveArg (ε, 0) u = π / 2 := by
    rw [Isotopy.waveArg, Complex.arg_eq_pi_div_two_iff]
    simp [hu, mul_pos h30 hε]
  refine ⟨{
    K := Fin.snoc (α := fun _ => Set S) (fun i => F.band i '' waveTriangle ε u) K₀
    Φ := Fin.snoc (α := fun _ => S → ℂ) Φ Φ₀
    Ψ := Fin.snoc (α := fun _ => ℂ → S) Ψ Ψ₀
    φ := Fin.snoc (α := fun _ => OpenPartialHomeomorph S ℂ) φ φ₀
    σa := fun s => Fin.snoc (α := fun _ => Circle) (fun i => σa i s) (σa₀ s)
    σb := fun s => Fin.snoc (α := fun _ => Circle) (fun i => σb i s) (σb₀ s)
    σc := fun s => Fin.snoc (α := fun _ => Circle) (fun i => σc i s) (σc₀ s)
    La := fun s => Fin.snoc (α := fun _ => ℝ) (fun i => La i s) (La₀ s)
    Lb := fun s => Fin.snoc (α := fun _ => ℝ) (fun i => Lb i s) (Lb₀ s)
    Lc := fun s => Fin.snoc (α := fun _ => ℝ) (fun i => Lc i s) (Lc₀ s)
    region := Fin.lastCases ?_ fun i => ?_
    subset_band := fun i => by simp only [Fin.snoc_castSucc, hu]; exact subset_rfl
    subset_torus := by simpa only [Fin.snoc_last] using hsub₀
    chart_mem := Fin.lastCases ?_ fun i => ?_
    subset_source := Fin.lastCases ?_ fun i => ?_
    top₁ := congrArg SymmetricProductSpace.mk (funext (Fin.lastCases ?_ fun i => ?_))
    top₂ := congrArg SymmetricProductSpace.mk (funext (Fin.lastCases ?_ fun i => ?_))
    top₃ := congrArg SymmetricProductSpace.mk (funext (Fin.lastCases ?_ fun i => ?_))
    edges := Fin.lastCases ?_ fun i => ?_ }⟩ <;>
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
  exacts [hreg₀, hreg i, hφ₀, hφ i, hsrc₀, hsrc i, hedge₀, hedge i, hx₀.symm, (hx i).symm,
    hy₀.symm, by rw [hy, harg₂, hw₂, Real.sin_pi_div_two, mul_one], hv₀.symm,
    by rw [hv, harg₁]]

namespace TopRegions

variable {σ : ℝ} {m : ℤ} {c : ℝ} (T : F.TopRegions hε hε' σ m c)

omit [RiemannSurface S] [PreconnectedSpace S] in
/-- A point of a region is in a thin band or on the thin cross. -/
theorem mem_inner (hε4 : ε < 1 / 4) (hr : ε ≤ F.radius) (hσmc : IsCorner σ m c) {k : Fin (t + 1)}
    {x : S} (hx : x ∈ T.K k) :
    x ∈ (⋃ i, F.band i '' {p | |p.2| < 1 / 2}) ∪ F.torus '' cross (F.radius / 2) := by
  induction k using Fin.lastCases with
  | cast i =>
    obtain ⟨p, hp, rfl⟩ := T.subset_band i hx
    have h := (abs_le_of_mem_waveTriangle hε (by linarith) hp).2
    exact Or.inl (mem_iUnion.2 ⟨i, p, show |p.2| < 1 / 2 by linarith, rfl⟩)
  | last =>
    obtain ⟨p, hp, rfl⟩ := T.subset_torus hx
    exact Or.inr ⟨_, squeezePair_mem_cross hε (by linarith)
      (mem_bands_of_mem_cornerTriangle hσmc hp), rfl⟩

omit [RiemannSurface S] [PreconnectedSpace S] in
/-- The regions are pairwise disjoint. -/
theorem disjoint (hε4 : ε < 1 / 4) (hr : ε ≤ F.radius) (hσmc : IsCorner σ m c) :
    Pairwise (Function.onFun Disjoint T.K) := by
  have hband : ∀ {i : Fin t} {x : S}, x ∈ T.K i.castSucc →
      ∃ p : ℝ × ℝ, |p.2| < 1 ∧ F.band i p = x := fun {i x} hx => by
    obtain ⟨p, hp, rfl⟩ := T.subset_band i hx
    exact ⟨p, by linarith [(abs_le_of_mem_waveTriangle hε (by linarith) hp).2], rfl⟩
  have htorus : ∀ {i : Fin t} {x : S}, x ∈ T.K i.castSucc → x ∉ T.K (Fin.last t) := by
    intro i x hx hx'
    obtain ⟨p, hp, rfl⟩ := hband hx
    obtain ⟨q, hq, e⟩ := T.subset_torus hx'
    exact F.band_ne_squeezedTorus i hp
      (squeezePair_mem_cross hε (by linarith) (mem_bands_of_mem_cornerTriangle hσmc hq)) e.symm
  intro k l hkl
  refine disjoint_left.2 fun x hx hx' => ?_
  induction k using Fin.lastCases with
  | last =>
    induction l using Fin.lastCases with
    | last => exact hkl rfl
    | cast j => exact htorus hx' hx
  | cast i =>
    induction l using Fin.lastCases with
    | last => exact htorus hx hx'
    | cast j =>
      obtain ⟨p, hp, rfl⟩ := hband hx
      obtain ⟨q, hq, e⟩ := hband hx'
      exact hkl (congrArg _ (F.band_disjoint i j p q hp hq e.symm))

omit [RiemannSurface S] [PreconnectedSpace S] in
/-- The basepoint is off the regions. -/
theorem base_notMem (hε4 : ε < 1 / 4) (hr : ε ≤ F.radius) (hσmc : IsCorner σ m c)
    (k : Fin (t + 1)) : F.base ∉ T.K k :=
  fun hk => F.base_outside (T.mem_inner hε4 hr hσmc hk)

variable {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}

omit [PreconnectedSpace S] in
/-- **The class at the tops.**  The product of the regions gives a class at the tops that avoids
the basepoint and has index zero; its domain is non-negative and zero off the regions. -/
theorem exists_class [Nonempty S] [CompactSpace S] (h : F.IsSmall Q K circ lo hi ch q hε hε')
    (hε4 : ε < 1 / 4)
    (hσmc : IsCorner σ m c) :
    ∃ (ψ : TriangleClass (HeegaardFloer.torus (range ∘ F.meridianSystem))
        (HeegaardFloer.torus (range ∘ F.middleSystem hε hε'))
        (HeegaardFloer.torus (range ∘ F.longitudeSystem ε))
        (F.topFirst ε) (F.topSecond ε) F.topThird) (f : S → ℤ),
      IsWFreeTriangle (fun _ : Fin 1 => F.base) ψ ∧
      IsTriangleIndex (range ∘ F.meridianSystem) (range ∘ F.middleSystem hε hε')
        (range ∘ F.longitudeSystem ε) ψ 0 ∧
      HS.IsTriangleDomain F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε)
        (F.topFirst ε) (F.topSecond ε) F.topThird f ∧
      (∀ p, p ∉ circleSet F.meridianSystem → p ∉ circleSet (F.middleSystem hε hε') →
        p ∉ circleSet (F.longitudeSystem ε) →
          0 ≤ f p ∧ ((∀ k, p ∉ T.K k) → f p = 0) ∧
            ∀ n, IsTriangleMultiplicity p ψ n ↔ n = f p) := by
  have hfa := F.isCurveFamily_meridianSystem
  have hfb := Diag.isCurveFamily_of_isSmoothEmbedding
    (F.isSmoothEmbedding_middleSystem hε (by linarith) h.le_radius)
    (F.disjoint_middleSystem hε (by linarith) h.le_radius)
  have hfc := Diag.isCurveFamily_of_isSmoothEmbedding
    (F.isSmoothEmbedding_longitudeSystem hε h.lt_half) (F.disjoint_longitudeSystem hε h.lt_half)
  obtain ⟨n₀, n₁, n₂, n₃⟩ := h.base_notMem
  obtain ⟨ψ, f, hμ, hzero, hf, hp⟩ := T.toEdgeRegions.exists_class hfa hfb hfc
    (T.disjoint hε4 h.le_radius hσmc) T.top₁ T.top₂ T.top₃
  refine ⟨ψ, f, fun i n => ⟨fun hn => ?_, ?_⟩, hμ, hf, hp⟩
  · exact isTriangleMultiplicity_unique (fun k =>
      ⟨fun e => n₁ (mem_iUnion.2 ⟨k, e⟩), fun e => n₂ (mem_iUnion.2 ⟨k, e⟩),
        fun e => n₃ (mem_iUnion.2 ⟨k, e⟩)⟩) hn
      (hzero _ (T.base_notMem hε4 h.le_radius hσmc))
  · rintro rfl
    exact hzero _ (T.base_notMem hε4 h.le_radius hσmc)

end TopRegions

end FloerAnalysis.Surgery.TriangleFrame

end
