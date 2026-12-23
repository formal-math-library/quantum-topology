/-
The tops of the surgery triangle are cycles.
-/
import Canon.FloerAnalysis.CountsInNiceDiagrams.Proofs
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisation
import Canon.Lemmas.FloerAnalysis.HAT.Proofs.RealisationOne
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.ISO.LensTable
import Canon.Lemmas.FloerAnalysis.SURG.TriangleInstance
import Canon.Lemmas.FloerAnalysis.SURG.TriangleProfiles
import Canon.Lemmas.FloerAnalysis.SURG.TriangleUpperLenses
import Canon.Lemmas.FloerAnalysis.TR.DiagramFacts

/-!
# The cycles of the surgery triangle

The meridian family with the middle family, and the middle family with the third one, bound two
lenses in each tunnel and every other region holds the basepoint.  So both diagrams are nice, and
for generic paths, which count as in a nice diagram, their hat differentials vanish; so the tops
are cycles.

## Main results

* `FloerAnalysis.Isotopy.LensTable.holdsForGenericPath_eq_zero`: a table of lenses makes the
  differential vanish for generic paths.
* `FloerAnalysis.Surgery.TriangleFrame.IsSmall.exists_lensTable_first`,
  `FloerAnalysis.Surgery.TriangleFrame.IsSmall.exists_lensTable_second`: the tables.
* `FloerAnalysis.Surgery.TriangleFrame.IsSmall.holdsForGenericPath_topFirst`,
  `FloerAnalysis.Surgery.TriangleFrame.IsSmall.holdsForGenericPath_topSecond`: the cycles.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Manifold HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FloerAnalysis.Isotopy.LensTable

/-- A diagram with a table of lenses, one pair for each circle but one, has differential zero
for generic paths. -/
theorem holdsForGenericPath_eq_zero (D : PointedDiagram) {n : ℕ} (hn : 0 < n → 2 ≤ D.d)
    (T : RegionTable (range ∘ D.lower) (range ∘ D.upper) (range D.w) (Fin n × Bool)
      ((Fin n × Bool) ⊕ Unit))
    (hq : ∀ c j, T.quarter (.inl c) j = (lensQuarter c.2 j).map (Prod.mk c.1))
    (hq' : ∀ j, T.quarter (.inr ()) j = none) (A : AnalyticData D) :
    A.HoldsForGenericPath fun J => D.hatDifferential J = 0 := by
  have hne : ∀ c ∉ range (Sum.inl : Fin n × Bool → (Fin n × Bool) ⊕ Unit), ∀ j,
      T.quarter c j = none := fun c hc j => by
    rcases c with c | ⟨⟩
    exacts [absurd ⟨c, rfl⟩ hc, hq' j]
  have hnice := LensTable.isNiceDiagram Sum.inl_injective hq hne
  obtain ⟨G, hG, hdense, hP⟩ := counts_in_nice_diagrams_polygonDomain D A hnice
  exact ⟨G, hG, hdense, fun J hJ => LensTable.hatDifferential_eq_zero Sum.inl_injective hq hne
    (fun x y φ => ⟨TR.existsUnique_isMaslovIndex φ,
      fun _ _ hμ hf => D.maslovIndex_eq_measures x y hμ hf⟩)
    (fun ⟨i⟩ x y v _ hK => D.exists_isDomain_of_hasCorners
      (hn (lt_of_le_of_lt (Nat.zero_le _) i.isLt)) x y
      (fun p hp q hq => T.spread_constant v p hp q hq) hK)
    (CodeCells.indexOneDomainsArePolygons hnice) fun x y φ hw hμ =>
      ⟨fun f hf hp => ((hP J hJ x y φ hw hμ).1 f hf hp).2, (hP J hJ x y φ hw hμ).2⟩⟩

end FloerAnalysis.Isotopy.LensTable

namespace FloerAnalysis.Surgery

open Isotopy

/-- A wave crosses twice in a period. -/
theorem isTwoCrossing_mul_sin_sub {k : ℝ} (hk : 0 < k) (a : ℝ) :
    IsTwoCrossing (fun s => k * Real.sin (s - a)) a (a + π) := by
  have hd : ∀ s, deriv (fun s => k * Real.sin (s - a)) s = k * Real.cos (s - a) := fun s => by
    exact ((((hasDerivAt_id s).sub_const a).sin.const_mul k).congr_deriv (by simp)).deriv
  refine ⟨by fun_prop, fun s => by simp [show s + 2 * π - a = s - a + 2 * π by ring],
    by linarith [Real.pi_pos], by linarith [Real.pi_pos], by simp, by simp, by rw [hd]; simp [hk.ne'],
    by rw [hd]; simp [hk.ne'], fun s hs => ?_, fun s hs => ?_⟩
  · exact mul_pos hk (Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2]))
  · have := Real.sin_neg_of_neg_of_neg_pi_lt (x := s - a - 2 * π) (by linarith [hs.2])
      (by linarith [hs.1])
    rw [Real.sin_sub_two_pi] at this
    exact mul_neg_of_pos_of_neg hk this

/-- The points of the torus on the meridian or the middle curve lift to the lines of the grid. -/
theorem TriangleFrame.torus_mem_iff_graphGrid {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {t : ℕ} (F : TriangleFrame S t) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hr : ε ≤ F.radius)
    {z : ℝ × ℝ} (hz : z ∈ cross F.radius) :
    (F.torus z ∈ (range fun v => F.torus (0, v)) ∪
        (range fun u => F.torus (u, middleHeight hε hε' u)) ↔
      z ∈ graphGrid (middleHeight hε hε')) ∧
    (F.torus z ∈ (range fun u => F.torus (u, middleHeight hε hε' u)) ∪
        (range fun u => F.torus (u, 0)) ↔
      z ∈ Prod.swap ⁻¹' graphGrid (middleHeight hε hε')) := by
  set d := middleHeight hε hε'
  have hper : ∀ (u : ℝ) (m : ℤ), d (u + m) = d u - m :=
    diagonalHeight_add_intCast _ _ hε hε' _
  have hinv : ∀ u : ℝ, d (d u) = u := diagonalHeight_diagonalHeight _ _ hε hε' _
  have hmem : ∀ u, (u, d u) ∈ cross F.radius :=
    diagonalHeight_mem_cross _ _ hε hε' (by norm_num) (by norm_num) hr
  have hmid : F.torus z ∈ (range fun u => F.torus (u, d u)) ↔ ∃ k : ℤ, z.2 - d z.1 = k := by
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨⟨m, hm⟩, n, hn⟩ := F.torus_injective _ (hmem u) z hz hu
      simp only at hm hn
      refine ⟨-n - m, ?_⟩
      rw [show z.1 = u + (-m : ℤ) by push_cast; linarith, hper]
      push_cast
      linarith
    · rintro ⟨k, hk⟩
      exact ⟨z.1, F.torus_eq_of_sub ⟨0, by simp⟩ ⟨-k, by push_cast; linarith⟩⟩
  have hsymm : (∃ k : ℤ, z.2 - d z.1 = k) ↔ ∃ k : ℤ, z.1 - d z.2 = k := by
    constructor <;> rintro ⟨k, hk⟩
    · refine ⟨k, ?_⟩
      rw [show z.2 = d z.1 + k by linarith, hper, hinv]
      ring
    · refine ⟨k, ?_⟩
      rw [show z.1 = d z.2 + k by linarith, hper, hinv]
      ring
  constructor
  · refine or_congr ⟨?_, ?_⟩ hmid
    · rintro ⟨v, hv⟩
      obtain ⟨⟨m, hm⟩, -⟩ := F.torus_injective _ (F.meridian_mem_cross v) z hz hv
      simp only at hm
      exact ⟨-m, by push_cast; linarith⟩
    · rintro ⟨m, hm⟩
      exact ⟨z.2, F.torus_eq_of_sub ⟨-m, by push_cast; linarith⟩ ⟨0, by simp⟩⟩
  · rw [union_comm]
    refine or_congr ⟨?_, ?_⟩ (hmid.trans hsymm)
    · rintro ⟨v, hv⟩
      obtain ⟨-, m, hm⟩ := F.torus_injective _ (F.longitude_mem_cross v) z hz hv
      simp only at hm
      exact ⟨-m, by simp only [Prod.fst_swap]; push_cast; linarith⟩
    · rintro ⟨m, hm⟩
      simp only [Prod.fst_swap] at hm
      exact ⟨z.1, F.torus_eq_of_sub ⟨0, by simp⟩ ⟨-m, by push_cast; linarith⟩⟩

namespace TriangleFrame.IsSmall

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ} {hε : 0 < ε}
  {hε' : ε ≤ 1} (h : F.IsSmall Q K circ lo hi ch q hε hε')
  (hε4 : ε < 1 / 4) (hεr : ε ≤ F.radius / 2)
include h hε4 hεr

omit [Nonempty S] in
/-- The table of the meridian family and the middle family. -/
theorem exists_lensTable_first [CompactSpace S] :
    ∃ T : RegionTable (range ∘ F.meridianSystem) (range ∘ F.middleSystem hε hε')
        (range fun _ : Fin 1 => F.base) (Fin t × Bool) ((Fin t × Bool) ⊕ Unit),
      (∀ c j, T.quarter (.inl c) j = (lensQuarter c.2 j).map (Prod.mk c.1)) ∧
      ∀ j, T.quarter (.inr ()) j = none := by
  have hm := F.isSmoothEmbedding_meridianSystem
  have hd := F.isSmoothEmbedding_middleSystem hε (by linarith) h.le_radius
  have hsmall : ∀ s, |ε * Real.sin s| < 1 / 2 := fun s => by
    rw [abs_mul, abs_of_pos hε]
    nlinarith [Real.abs_sin_le_one s, abs_nonneg (Real.sin s)]
  obtain ⟨hq₁, -⟩ := F.torus_mem_middle hε hε'
  simp only [middleSystem, Fin.snoc_last] at hq₁
  rw [F.range_longitude_graph fun u => ⟨-1, by
    have := diagonalHeight_add_intCast (η := 1 / 8) (by norm_num) (by norm_num) hε hε' (3 / 10) u 1
    push_cast at this ⊢
    linarith⟩] at hq₁
  refine F.exists_lensTable F.isCurveFamily_meridianSystem
    (Diag.isCurveFamily_of_isSmoothEmbedding hd (F.disjoint_middleSystem hε (by linarith)
      h.le_radius)) (h.crosses 1 2 (by decide))
    (fun k => ((hm k).contMDiff.comp contMDiff_circleExp).of_le (by simp))
    (fun k => ((hd k).contMDiff.comp contMDiff_circleExp).of_le (by simp))
    (f := fun _ => 0) (g := fun s => ε * Real.sin s) contDiff_const (by fun_prop) (fun _ => rfl)
    (fun s => by simp) (fun _ => by norm_num) hsmall
    (c := 0) (c' := 0 + π) ?_ ?_ ?_ F.circleSet_meridianSystem
    (F.circleSet_middleSystem hε hε') (isClosed_graphGrid (contDiff_diagonalHeight _ _ hε hε'
      _).continuous) (fun z hz => (F.torus_mem_iff_graphGrid hε hε' h.le_radius hz).1)
    (fun z hz => exists_cell (contDiff_diagonalHeight _ _ hε hε' _).continuous F.radius_lt hz)
    (q := F.torus (0, 3 / 10 * ε)) ⟨⟨_, rfl⟩, hq₁⟩ fun x hx => ?_
  · convert isTwoCrossing_mul_sin_sub (k := 2 * ε) (by linarith) 0 using 1
    funext s
    simp only [sub_zero]
    ring
  · exact range_subset_iff.2 fun v =>
      ⟨_, mem_cross.2 (Or.inl ⟨0, by simpa using F.radius_pos⟩), rfl⟩
  · exact range_subset_iff.2 fun u => ⟨_, diagonalHeight_mem_cross _ _ hε hε' (by norm_num)
      (by norm_num) hεr u, rfl⟩
  · rcases F.mem_meridian_middle hε h.lt_half h.le_radius hx with ⟨i, s, hs, rfl⟩ | rfl
    · exact Or.inl ⟨i, s, by simp [hs], rfl⟩
    · exact Or.inr rfl

omit [Nonempty S] in
/-- The table of the middle family and the third family. -/
theorem exists_lensTable_second [CompactSpace S] :
    ∃ T : RegionTable (range ∘ F.middleSystem hε hε') (range ∘ F.longitudeSystem ε)
        (range fun _ : Fin 1 => F.base) (Fin t × Bool) ((Fin t × Bool) ⊕ Unit),
      (∀ c j, T.quarter (.inl c) j = (lensQuarter c.2 j).map (Prod.mk c.1)) ∧
      ∀ j, T.quarter (.inr ()) j = none := by
  have hd := F.isSmoothEmbedding_middleSystem hε (by linarith) h.le_radius
  have hl := F.isSmoothEmbedding_longitudeSystem hε h.lt_half
  have hsmall : ∀ s, |ε * Real.sin s| < 1 / 2 := fun s => by
    rw [abs_mul, abs_of_pos hε]
    nlinarith [Real.abs_sin_le_one s, abs_nonneg (Real.sin s)]
  have hsmall' : ∀ s, |2 * ε * Real.sin (s - π / 3)| < 1 / 2 := fun s => by
    rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * ε)]
    nlinarith [Real.abs_sin_le_one (s - π / 3), abs_nonneg (Real.sin (s - π / 3))]
  have hper : Periodic (fun s => 2 * ε * Real.sin (s - π / 3)) (2 * π) := fun s => by
    simp [show s + 2 * π - π / 3 = s - π / 3 + 2 * π by ring]
  obtain ⟨-, hq₂⟩ := F.torus_mem_middle hε hε'
  simp only [middleSystem, Fin.snoc_last] at hq₂
  rw [F.range_longitude_graph fun u => ⟨-1, by
    have := diagonalHeight_add_intCast (η := 1 / 8) (by norm_num) (by norm_num) hε hε' (3 / 10) u 1
    push_cast at this ⊢
    linarith⟩] at hq₂
  refine F.exists_lensTable (Diag.isCurveFamily_of_isSmoothEmbedding hd
      (F.disjoint_middleSystem hε (by linarith) h.le_radius))
    (Diag.isCurveFamily_of_isSmoothEmbedding hl (F.disjoint_longitudeSystem hε h.lt_half))
    (h.crosses 2 3 (by decide))
    (fun k => ((hd k).contMDiff.comp contMDiff_circleExp).of_le (by simp))
    (fun k => ((hl k).contMDiff.comp contMDiff_circleExp).of_le (by simp))
    (f := fun s => ε * Real.sin s) (g := fun s => 2 * ε * Real.sin (s - π / 3)) (by fun_prop)
    (by fun_prop) (fun s => by simp) hper hsmall hsmall'
    (c := π / 2) (c' := π / 2 + π) ?_ ?_ ?_ (F.circleSet_middleSystem hε hε')
    (F.circleSet_longitudeSystem ε) ((isClosed_graphGrid (contDiff_diagonalHeight _ _ hε hε'
      _).continuous).preimage continuous_swap)
    (fun z hz => (F.torus_mem_iff_graphGrid hε hε' h.le_radius hz).2)
    (fun z hz => exists_cell_swap (contDiff_diagonalHeight _ _ hε hε' _).continuous F.radius_lt hz)
    (q := F.torus (3 / 10 * ε, 0)) ⟨hq₂, ⟨_, rfl⟩⟩ fun x hx => ?_
  · convert isTwoCrossing_mul_sin_sub (k := 2 * (√3 * ε)) (by positivity) (π / 2) using 1
    funext s
    rw [mul_assoc 2 (√3 * ε), ← longitudeGraph_sub_middleGraph]
    ring
  · exact range_subset_iff.2 fun u => ⟨_, diagonalHeight_mem_cross _ _ hε hε' (by norm_num)
      (by norm_num) hεr u, rfl⟩
  · exact range_subset_iff.2 fun u =>
      ⟨_, mem_cross.2 (Or.inr ⟨0, by simpa using F.radius_pos⟩), rfl⟩
  · rcases F.mem_middle_longitude hε h.lt_half h.le_radius hx with ⟨i, s, hs, rfl⟩ | rfl
    · refine Or.inl ⟨i, s, ?_, rfl⟩
      have h3 := longitudeGraph_sub_middleGraph ε s
      rw [Real.sin_sub_pi_div_two, hs, neg_zero, mul_zero] at h3
      linarith
    · exact Or.inr rfl

variable (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)

variable (Δ : MultiAnalyticData (F.quadruple h hS hc))

/-- **The first top is a cycle** for a generic path. -/
theorem holdsForGenericPath_topFirst :
    (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun J =>
      ((F.quadruple h hS hc).pair 1 2 (by decide)).hatDifferential J
        (Finsupp.single (h.topFirst hS hc) 1) = 0 := by
  have : CompactSpace S := hS.compactSpace
  obtain ⟨T, hT, hT'⟩ := h.exists_lensTable_first hε4 hεr
  obtain ⟨G, hG, hd, hP⟩ := LensTable.holdsForGenericPath_eq_zero
    ((F.quadruple h hS hc).pair 1 2 (by decide)) (fun hn => Nat.succ_le_succ hn) T hT hT'
    (Δ.pairData 1 2 (by decide))
  exact ⟨G, hG, hd, fun J hJ => LinearMap.congr_fun (hP J hJ) _⟩

/-- **The second top is a cycle** for a generic path. -/
theorem holdsForGenericPath_topSecond :
    (Δ.pairData 2 3 (by decide)).HoldsForGenericPath fun J =>
      ((F.quadruple h hS hc).pair 2 3 (by decide)).hatDifferential J
        (Finsupp.single (h.topSecond hS hc) 1) = 0 := by
  have : CompactSpace S := hS.compactSpace
  obtain ⟨T, hT, hT'⟩ := h.exists_lensTable_second hε4 hεr
  obtain ⟨G, hG, hd, hP⟩ := LensTable.holdsForGenericPath_eq_zero
    ((F.quadruple h hS hc).pair 2 3 (by decide)) (fun hn => Nat.succ_le_succ hn) T hT hT'
    (Δ.pairData 2 3 (by decide))
  exact ⟨G, hG, hd, fun J hJ => LinearMap.congr_fun (hP J hJ) _⟩

end TriangleFrame.IsSmall

end FloerAnalysis.Surgery
