/-
The classes of discs of the meridian family with either other upper family at the tops.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisation
import Canon.Lemmas.FloerAnalysis.CLS.Juxtaposition
import Canon.Lemmas.FloerAnalysis.CLS.MaslovSplice
import Canon.Lemmas.FloerAnalysis.HS.DomainCorners
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleTopCycles
import Canon.Lemmas.FloerAnalysis.SURG.TriangleInstance
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTopBands
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTopTable
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTops
import Canon.Lemmas.FloerAnalysis.SURG.TriangleUpperLenses

/-!
# Discs of the upper families at the tops

In the shifted bands the lenses are all the regions off the basepoint.  So the meridian and the
middle family have at the first top a class of index zero for every vector of values on the upper
lenses, with the opposite values on the lower ones.  And a class of index zero of the meridian
and the third family that avoids the basepoint and starts at the third top ends there, with
opposite values on the two lenses of every tunnel.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.IsSmall.exists_periodicClass_topFirst`.
* `FloerAnalysis.Surgery.TriangleFrame.IsSmall.exists_domain_topThird`.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Manifold HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FloerAnalysis.Surgery.TriangleFrame.IsSmall

open Isotopy

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ} {hε : 0 < ε}
  {hε' : ε ≤ 1} (h : F.IsSmall Q K circ lo hi ch q hε hε') (hε16 : ε < 1 / 16)
  (hεr : ε ≤ F.radius / 2)
include h hε16 hεr

omit [Nonempty S] in
/-- The table of the meridian family and the middle family in the thinned bands. -/
theorem exists_table_topFirst [CompactSpace S] :
    ∃ T : RegionTable (range ∘ F.meridianSystem) (range ∘ F.middleSystem hε hε')
        (range fun _ : Fin 1 => F.base) (Fin t × Bool) ((Fin t × Bool) ⊕ Unit),
      (∀ c : Fin t × Bool, T.region c = bandLenses (F.topBand 0 (4 * ε) c.1) c.2) ∧
      (∀ c : Fin t × Bool,
        (T.crossing (.inl c) : S) = F.band c.1 (Isotopy.cornerAngle c.2, 0)) ∧
      (T.crossing (.inr ()) : S) = F.torus (0, 3 / 10 * ε) ∧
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
  obtain ⟨T, hreg, hcr, hcq, hT, hT'⟩ := F.exists_lensTable_of_bands F.isCurveFamily_meridianSystem
    (Diag.isCurveFamily_of_isSmoothEmbedding hd (F.disjoint_middleSystem hε (by linarith)
      h.le_radius)) (h.crosses 1 2 (by decide))
    (fun k => ((hm k).contMDiff.comp contMDiff_circleExp).of_le (by simp))
    (fun k => ((hd k).contMDiff.comp contMDiff_circleExp).of_le (by simp))
    (f := fun _ => 0) (g := fun s => ε * Real.sin s) (fun _ => rfl) (fun s => by simp)
    (fun _ => by norm_num) hsmall
    (range_subset_iff.2 fun v =>
      ⟨_, mem_cross.2 (Or.inl ⟨0, by simpa using F.radius_pos⟩), rfl⟩)
    (range_subset_iff.2 fun u => ⟨_, diagonalHeight_mem_cross _ _ hε hε' (by norm_num)
      (by norm_num) hεr u, rfl⟩)
    F.circleSet_meridianSystem (F.circleSet_middleSystem hε hε')
    (isClosed_graphGrid (contDiff_diagonalHeight _ _ hε hε' _).continuous)
    (fun z hz => (F.torus_mem_iff_graphGrid hε hε' h.le_radius hz).1)
    (fun z hz => exists_cell (contDiff_diagonalHeight _ _ hε hε' _).continuous F.radius_lt hz)
    (q := F.torus (0, 3 / 10 * ε)) ⟨⟨_, rfl⟩, hq₁⟩ (fun x hx => by
      rcases F.mem_meridian_middle hε h.lt_half h.le_radius hx with ⟨i, s, hs, rfl⟩ | rfl
      · exact Or.inl ⟨i, s, by simp [hs], rfl⟩
      · exact Or.inr rfl)
    (H := F.topBand 0 (4 * ε)) (F.isBandFamily_topBand (by linarith) (by linarith))
    (F.isPositiveAt_topBand (by linarith)) (fun i => by simp [topBand])
    (fun i => by
      refine congrArg Set.range (funext fun u => ?_)
      simp only [topBand, lensHeight, add_zero]
      ring_nf)
    fun i s y hy => ⟨(s, y / (4 * ε)), by
      have := abs_sub_left_of_mem_uIcc hy
      simp only [sub_zero, abs_mul, abs_of_pos hε] at this
      rw [abs_div, abs_of_pos (by linarith : 0 < 4 * ε), div_lt_iff₀ (by linarith)]
      nlinarith [Real.abs_sin_le_one s], by simp [topBand, mul_div_cancel₀ _ (show 4 * ε ≠ 0 by
        linarith)]⟩
  exact ⟨T, hreg, fun c => (hcr c).trans (by simp [topBand]), hcq, hT, hT'⟩

omit [Nonempty S] hεr in
/-- The table of the meridian family and the third family in the shifted bands. -/
theorem exists_table_topThird [CompactSpace S] :
    ∃ T : RegionTable (range ∘ F.meridianSystem) (range ∘ F.longitudeSystem ε)
        (range fun _ : Fin 1 => F.base) (Fin t × Bool) ((Fin t × Bool) ⊕ Unit),
      (∀ c : Fin t × Bool, T.region c = bandLenses (F.topBand (π / 3) (8 * ε) c.1) c.2) ∧
      (∀ c : Fin t × Bool,
        (T.crossing (.inl c) : S) = F.band c.1 (Isotopy.cornerAngle c.2 + π / 3, 0)) ∧
      (T.crossing (.inr ()) : S) = F.torus (0, 0) ∧
      (∀ c j, T.quarter (.inl c) j = (lensQuarter c.2 j).map (Prod.mk c.1)) ∧
      ∀ j, T.quarter (.inr ()) j = none := by
  have hm := F.isSmoothEmbedding_meridianSystem
  have hl := F.isSmoothEmbedding_longitudeSystem hε h.lt_half
  have hsmall : ∀ s, |2 * ε * Real.sin (s - π / 3)| < 1 / 2 := fun s => by
    rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * ε)]
    nlinarith [Real.abs_sin_le_one (s - π / 3), abs_nonneg (Real.sin (s - π / 3))]
  have hper : Periodic (fun s => 2 * ε * Real.sin (s - π / 3)) (2 * π) := fun s => by
    simp [show s + 2 * π - π / 3 = s - π / 3 + 2 * π by ring]
  have hgrid : ∀ z ∈ cross F.radius,
      (F.torus z ∈ (range fun v => F.torus (0, v)) ∪ (range fun u => F.torus (u, 0)) ↔
        z ∈ graphGrid fun _ => 0) := fun z hz => by
    refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rintro ⟨v, hv⟩
      obtain ⟨⟨m, hm⟩, -⟩ := F.torus_injective _ (F.meridian_mem_cross v) z hz hv
      simp only at hm
      exact ⟨-m, by push_cast; linarith⟩
    · rintro ⟨m, hm⟩
      exact ⟨z.2, F.torus_eq_of_sub ⟨-m, by push_cast; linarith⟩ ⟨0, by simp⟩⟩
    · rintro ⟨v, hv⟩
      obtain ⟨-, m, hm⟩ := F.torus_injective _ (F.longitude_mem_cross v) z hz hv
      simp only at hm
      exact ⟨-m, by push_cast; linarith⟩
    · rintro ⟨m, hm⟩
      exact ⟨z.1, F.torus_eq_of_sub ⟨0, by simp⟩ ⟨-m, by simp only at hm; push_cast; linarith⟩⟩
  obtain ⟨T, hreg, hcr, hcq, hT, hT'⟩ := F.exists_lensTable_of_bands F.isCurveFamily_meridianSystem
    (Diag.isCurveFamily_of_isSmoothEmbedding hl (F.disjoint_longitudeSystem hε h.lt_half))
    (h.crosses 1 3 (by decide))
    (fun k => ((hm k).contMDiff.comp contMDiff_circleExp).of_le (by simp))
    (fun k => ((hl k).contMDiff.comp contMDiff_circleExp).of_le (by simp))
    (f := fun _ => 0) (g := fun s => 2 * ε * Real.sin (s - π / 3)) (fun _ => rfl) hper
    (fun _ => by norm_num) hsmall
    (range_subset_iff.2 fun v =>
      ⟨_, mem_cross.2 (Or.inl ⟨0, by simpa using F.radius_pos⟩), rfl⟩)
    (range_subset_iff.2 fun u =>
      ⟨_, mem_cross.2 (Or.inr ⟨0, by simpa using F.radius_pos⟩), rfl⟩)
    F.circleSet_meridianSystem (F.circleSet_longitudeSystem ε)
    (isClosed_graphGrid continuous_const) hgrid
    (fun z hz => exists_cell continuous_const F.radius_lt hz)
    (q := F.torus (0, 0)) ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩ (fun x hx => by
      rcases F.mem_meridian_longitude hx hε h.lt_half with ⟨i, s, hs, rfl⟩ | rfl
      · exact Or.inl ⟨i, s, by simp [hs], rfl⟩
      · exact Or.inr rfl)
    (H := F.topBand (π / 3) (8 * ε)) (F.isBandFamily_topBand (by linarith) (by linarith))
    (F.isPositiveAt_topBand (by linarith))
    (fun i => by
      simp only [topBand, mul_zero]
      exact (Surjective.range_comp (f := fun u : ℝ => u + π / 3) (fun v => ⟨v - π / 3, by simp⟩)
        fun s => F.band i (s, 0)))
    (fun i => by
      rw [show (fun u => F.topBand (π / 3) (8 * ε) i (u, lensHeight u)) =
          (fun s => F.band i (s, 2 * ε * Real.sin (s - π / 3))) ∘ fun u => u + π / 3 from
        funext fun u => by simp only [topBand, lensHeight, comp_apply, add_sub_cancel_right];
                           ring_nf]
      exact Surjective.range_comp (fun v => ⟨v - π / 3, by simp⟩) _)
    fun i s y hy => ⟨(s - π / 3, y / (8 * ε)), by
      have := abs_sub_left_of_mem_uIcc hy
      simp only [sub_zero, abs_mul, abs_two, abs_of_pos hε] at this
      rw [abs_div, abs_of_pos (by linarith : 0 < 8 * ε), div_lt_iff₀ (by linarith)]
      nlinarith [Real.abs_sin_le_one (s - π / 3)], by
      simp [topBand, mul_div_cancel₀ _ (show 8 * ε ≠ 0 by linarith)]⟩
  exact ⟨T, hreg, fun c => (hcr c).trans (by simp [topBand]), hcq, hT, hT'⟩

variable (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)

include hS hc

/-- **Periodic classes at the first top.**  For values `n` there is a class of index zero from the
first top to itself whose domain is `n` on the upper lenses, `-n` on the lower ones and zero
elsewhere. -/
theorem exists_periodicClass_topFirst (n : Fin t → ℤ) :
    ∃ (φ : WhitneyClass (HeegaardFloer.torus (range ∘ F.meridianSystem))
        (HeegaardFloer.torus (range ∘ F.middleSystem hε hε')) (F.topFirst ε) (F.topFirst ε))
      (f : S → ℤ), IsDomain (range ∘ F.meridianSystem) (range ∘ F.middleSystem hε hε') φ f ∧
      IsMaslovIndex (range ∘ F.meridianSystem) (range ∘ F.middleSystem hε hε') φ 0 ∧
      f F.base = 0 ∧
      (∀ i u y, |y| < 1 → f (F.band i (u, y)) = if 0 < y ∧ y < ε * Real.sin u then n i
        else if ε * Real.sin u < y ∧ y < 0 then -n i else 0) ∧
      ∀ x, (∀ i (p : ℝ × ℝ), |p.2| < 1 → F.band i p ≠ x) → f x = 0 := by
  have : CompactSpace S := hS.compactSpace
  obtain ⟨T, hreg, hcr, hcq, hT, hT'⟩ := h.exists_table_topFirst hε16 hεr
  set D := (F.quadruple h hS hc).pair 1 2 (by decide)
  set x : D.Generator := ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩
  set v : Fin t × Bool → ℤ := fun c => if c.2 then n c.1 else -n c.1 with hv
  have hpv : ∀ i, pairValue v i = 0 := fun i => by simp [hv, pairValue]
  obtain ⟨φ, hφ⟩ : ∃ φ, IsDomain (range ∘ F.meridianSystem) (range ∘ F.middleSystem hε hε')
      (φ : WhitneyClass (HeegaardFloer.torus (range ∘ F.meridianSystem))
        (HeegaardFloer.torus (range ∘ F.middleSystem hε hε')) (F.topFirst ε) (F.topFirst ε))
      (T.spread v) := by
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      set ι := (WhitneyPath.classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _)
      obtain ⟨f, hf⟩ := exists_isDomain ι
      refine ⟨ι, fun p hp m => ?_⟩
      have h0 : (0 : ℤ) = f p := (hf p hp 0).1 (hasClassMultiplicity_refl
        SymmetricProductSpace.mk_eq_mk_iff (notMem_of_mem_offCurves hp).1 x.2
        (Equiv.apply_symm_apply _ _))
      have hz : T.spread v p = 0 := dif_neg fun ⟨c, _⟩ => c.1.elim0
      rw [hz, h0]
      exact hf p hp m
    · exact D.exists_isDomain_of_hasCorners (Nat.succ_le_succ ht) x x
        (fun p hp q hq => T.spread_constant v p hp q hq)
        (LensTable.hasCorners_of_pairValue_eq_zero hT hT' hpv _)
  have hx : F.topFirst ε = LensTable.choiceTuple T fun _ => true := by
    simp [LensTable.choiceTuple, TriangleFrame.topFirst, hcr, hcq, Isotopy.cornerAngle]
  obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex (D := D) (x := x) (y := x) φ
  have hf := D.maslovIndex_eq_measures x x hμ hφ
  have h4 : (μ : ℚ) = ((∑ i, pairValue v i : ℤ) : ℚ) := hf.trans (by
    show eulerMeasure (range ∘ F.meridianSystem) (range ∘ F.middleSystem hε hε') (T.spread v) +
      pointMeasure (range ∘ F.meridianSystem) (range ∘ F.middleSystem hε hε') (T.spread v)
        (F.topFirst ε) + pointMeasure (range ∘ F.meridianSystem) (range ∘ F.middleSystem hε hε')
        (T.spread v) (F.topFirst ε) = _
    rw [hx]
    exact LensTable.measures_choiceTuple hT hT' v _ _)
  obtain rfl : μ = 0 := by simpa [hpv] using h4
  refine ⟨φ, T.spread v, hφ, hμ, T.spread_eq_zero v (mem_range_self (0 : Fin 1))
    (mem_connectedComponentIn (D.w_notMem (0 : Fin 1))), fun i u y hy => ?_,
    fun x hx => F.spread_off_bands hreg (by linarith) (by linarith) v hx⟩
  rw [F.spread_band hreg (by linarith) (by linarith) v i hy, sub_zero,
    mul_div_cancel_left₀ ε (by norm_num : (4 : ℝ) ≠ 0)]
  simp [hv]

omit hεr in
/-- **A class at the third top.**  A class of index zero from the third top that avoids the
basepoint ends there, and its domain has opposite values on the two lenses of every tunnel and is
zero elsewhere. -/
theorem exists_domain_topThird {z : SymmetricProductSpace S (t + 1)}
    (hz : z ∈ HeegaardFloer.torus (range ∘ F.meridianSystem) ∩
      HeegaardFloer.torus (range ∘ F.longitudeSystem ε))
    {φ : WhitneyClass (HeegaardFloer.torus (range ∘ F.meridianSystem))
      (HeegaardFloer.torus (range ∘ F.longitudeSystem ε)) F.topThird z} {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ F.meridianSystem) (range ∘ F.longitudeSystem ε) φ μ)
    (hμ0 : μ = 0) {f : S → ℤ}
    (hf : IsDomain (range ∘ F.meridianSystem) (range ∘ F.longitudeSystem ε) φ f)
    (hw : f F.base = 0) :
    z = F.topThird ∧ ∃ m : Fin t → ℤ,
      (∀ i u y, |y| < 1 → F.band i (u, y) ∈ offCurves (range ∘ F.meridianSystem)
          (range ∘ F.longitudeSystem ε) → f (F.band i (u, y)) =
        if 0 < y ∧ y < 2 * ε * Real.sin (u - π / 3) then m i
        else if 2 * ε * Real.sin (u - π / 3) < y ∧ y < 0 then -m i else 0) ∧
      ∀ p ∈ offCurves (range ∘ F.meridianSystem) (range ∘ F.longitudeSystem ε),
        (∀ i (p' : ℝ × ℝ), |p'.2| < 1 → F.band i p' ≠ p) → f p = 0 := by
  have : CompactSpace S := hS.compactSpace
  obtain ⟨T, hreg, hcr, hcq, hT, hT'⟩ := h.exists_table_topThird hε16
  set D := (F.quadruple h hS hc).pair 1 3 (by decide)
  have hfa := F.isCurveFamily_meridianSystem
  have hfc := Diag.isCurveFamily_of_isSmoothEmbedding
    (F.isSmoothEmbedding_longitudeSystem hε h.lt_half) (F.disjoint_longitudeSystem hε h.lt_half)
  have hconst : ∀ p ∉ curveUnion (range ∘ F.meridianSystem) ∪
      curveUnion (range ∘ F.longitudeSystem ε), ∀ r ∈ connectedComponentIn
        (curveUnion (range ∘ F.meridianSystem) ∪ curveUnion (range ∘ F.longitudeSystem ε))ᶜ p,
        f r = f p :=
    fun p hp r hr => hf.eq_of_mem_connectedComponentIn hfa.isClosed_range hfc.isClosed_range hp hr
  have heq := T.eqOn_spread hconst (forall_mem_range.2 fun _ => hw)
  set v := fun c => regionValue f (T.region c)
  have hfv : IsDomain (range ∘ F.meridianSystem) (range ∘ F.longitudeSystem ε) φ (T.spread v) :=
    fun p hp n => by rw [← heq hp]; exact hf p hp n
  have hmeridian : ∀ c : Fin t × Bool,
      (T.crossing (.inl c) : S) ∈ range (F.meridianSystem c.1.castSucc) := fun c => by
    rw [hcr]
    simp only [meridianSystem, Fin.snoc_castSucc]
    exact F.mem_range_graphCircle_band c.1 (fun _ => rfl) rfl
  have hlast : (T.crossing (.inr ()) : S) ∈ range (F.meridianSystem (Fin.last t)) := by
    rw [hcq, meridianSystem, Fin.snoc_last, range_meridian]
    exact ⟨0, rfl⟩
  obtain ⟨s, rfl⟩ := LensTable.exists_eq_choiceTuple T
    (a := range ∘ F.meridianSystem) (fun k l hkl => D.lower_disjoint hkl) hmeridian hlast hz
  have htop : F.topThird = LensTable.choiceTuple T fun _ => true := by
    simp [LensTable.choiceTuple, TriangleFrame.topThird, hcr, hcq, Isotopy.cornerAngle]
  set x : D.Generator := ⟨F.topThird, F.topThird_mem ε⟩
  set y : D.Generator := ⟨LensTable.choiceTuple T s, hz⟩
  have hcor := IsDomain.hasCorners hfa hfc (h.crosses 1 3 (by decide)) hfv
  rw [htop] at hcor
  have hpv : ∀ i, pairValue v i = 1 - if s i then 1 else 0 := fun i => by
    have h1 := LensTable.pairValue_of_hasCorners (s := fun _ => true) (s' := s) hT
      hcor i
    simpa using h1
  have h4 : (μ : ℚ) = ((∑ i, pairValue v i : ℤ) : ℚ) :=
    (D.maslovIndex_eq_measures x y hμ hfv).trans (by
      show eulerMeasure (range ∘ F.meridianSystem) (range ∘ F.longitudeSystem ε) (T.spread v) +
        pointMeasure (range ∘ F.meridianSystem) (range ∘ F.longitudeSystem ε) (T.spread v)
          F.topThird + pointMeasure (range ∘ F.meridianSystem) (range ∘ F.longitudeSystem ε)
          (T.spread v) (LensTable.choiceTuple T s) = _
      rw [htop]
      exact LensTable.measures_choiceTuple hT hT' v _ _)
  have hsum : ∑ i, pairValue v i = 0 := by
    rw [hμ0] at h4
    exact_mod_cast h4.symm
  have hs : ∀ i, s i = true := fun i => by
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ pairValue v j := fun j _ => by
      rw [hpv]
      split_ifs <;> norm_num
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum i (Finset.mem_univ i)
    rw [hpv] at this
    by_contra hsi
    rw [if_neg hsi] at this
    norm_num at this
  refine ⟨by rw [htop]; exact congrArg _ (funext hs), fun i => v (i, true), fun i u y hy hp => ?_,
    fun p hp hpb => ?_⟩
  · have hneg : v (i, false) = -v (i, true) := by
      have := hpv i
      rw [hs i, if_pos rfl, pairValue] at this
      omega
    rw [heq hp, F.spread_band hreg (by linarith) (by linarith) v i hy, hneg,
      show 8 * ε / 4 = 2 * ε by ring]
  · rw [heq hp, F.spread_off_bands hreg (by linarith) (by linarith) v hpb]

end FloerAnalysis.Surgery.TriangleFrame.IsSmall

end
