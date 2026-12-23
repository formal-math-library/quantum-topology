/-
The window of a part of a line.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.LineWindow
import Canon.Lemmas.BarNatan.EmbeddedLocal.TubeSurface

/-!
# Parts of a line

A line that crosses a surface has a window in which the surface consists of parallel planes.  The
part of the line between two crossings has a window of the same kind, in which tubes and handles are
the same.  So the line sum is additive.

## Main results

* `RefinedNotions.EmbeddedLocal.exists_partWindow`: the window of a part.
* `RefinedNotions.EmbeddedLocal.TubeTheory.exists_lineSum_eq_add`: the line sum is the sum over two
  parts.
-/

open Set Function Metric Topology FurtherNotions FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-- The line is embedded into the interval from `0` to `n + 2`, increasing and without moving the
points whose distance to the ends is at least `1 / 2`. -/
theorem exists_squeeze_interval (n : ℕ) : ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ (∀ y, 0 < deriv s y) ∧
    (∀ y, s y ∈ Ioo (0 : ℝ) (n + 2)) ∧ ∀ y ∈ Icc (1 / 2 : ℝ) (n + 3 / 2), s y = y := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  obtain ⟨s, hs, hsi, hsd, hsR, hsr⟩ := exists_embedding_ball (((n : ℝ) + 2) / 2)
    (r := ((n : ℝ) + 1) / 2) (R := ((n : ℝ) + 2) / 2) (by positivity) (by linarith)
  rw [Real.ball_eq_Ioo, sub_self, add_halves] at hsR
  rw [Real.closedBall_eq_Icc] at hsr
  have hid : ∀ y ∈ Icc (1 / 2 : ℝ) (n + 3 / 2), s y = y := fun y hy =>
    hsr y ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ⟨s, hs, fun y => ?_, fun y => hsR ⟨y, rfl⟩, hid⟩
  have h1 : StrictMono s := by
    refine (hs.continuous.strictMono_of_inj hsi).resolve_right fun h => ?_
    have h3 := h (by linarith : (1 / 2 : ℝ) < n + 3 / 2)
    rw [hid _ ⟨by linarith, le_rfl⟩, hid _ ⟨le_rfl, by linarith⟩] at h3
    linarith
  refine h1.monotone.deriv_nonneg.lt_of_ne fun h => ?_
  have h2 : fderiv ℝ s y 1 = fderiv ℝ s y 0 := by simp [← h]
  exact one_ne_zero ((hsd y).1 h2)

/-- A change of the coordinate along the real axis is a window. -/
theorem isWindow_alongAxis {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (hs' : ∀ x, 0 < deriv s x) :
    IsWindow univ fun q : ℂ × ℝ => ((s q.1.re : ℂ) + q.1.im * Complex.I, q.2) := by
  have h1 : IsWindow univ fun q : ℂ × ℝ => (id q.1, s q.2) := by
    refine isWindow_of_fderiv_pos contDiff_id injective_id (fun b => ?_)
      (hs.comp contDiff_snd) (fun q => ?_) fun _ => mem_univ _
    · rw [fderiv_id]
      exact bijective_id
    · have h2 := hasDerivAt_vertical q.1 (y := q.2) (f := fun q : ℂ × ℝ => s q.2)
        ((hs.comp contDiff_snd).differentiable (by simp) _)
      rw [← h2.deriv]
      exact hs' q.2
  have h2 : IsWindow univ swapAxes := IsWindow.comp_of_inverse (e := id)
    ⟨contDiff_id, injective_id, fun q => by rw [fderiv_id]; exact bijective_id, subset_univ _⟩
    swapAxes.contDiff swapAxes.contDiff swapAxes_swapAxes swapAxes_swapAxes
  have h3 := ComparisonTheorems.WehrliEmbedded.isWindow_comp
    (h1.comp_of_inverse swapAxes.contDiff swapAxes.contDiff swapAxes_swapAxes swapAxes_swapAxes)
    isOpen_univ h2.contDiff.contDiffOn h2.injective.injOn (fun x _ => h2.bijective_fderiv x)
    (mapsTo_univ _ univ)
  refine (funext fun q => ?_ : _ = fun q : ℂ × ℝ => ((s q.1.re : ℂ) + q.1.im * Complex.I, q.2)) ▸ h3
  simp [swapAxes_apply]

/-- What is put in by a window that is restricted to a part of space is put in by the window. -/
theorem implant_restrict {f σ : ℂ × ℝ → ℂ × ℝ} {U M M' : Set (ℂ × ℝ)} (hf : Injective f)
    (hσ : Injective σ) (hM : ∀ q, σ q ∈ M ↔ q ∈ M') (h : ∀ q ∉ range σ, q ∈ M ↔ f q ∈ U) :
    implant (f ∘ σ) U M' = implant f U M := by
  ext p
  by_cases hp : p ∈ range f
  · obtain ⟨q, rfl⟩ := hp
    rw [mem_implant hf]
    by_cases hq : q ∈ range σ
    · obtain ⟨y, rfl⟩ := hq
      rw [hM]
      exact mem_implant (e := f ∘ σ) (hf.comp hσ)
    · rw [h q hq, mem_implant_of_notMem]
      rintro ⟨y, hy⟩
      exact hq ⟨y, hf hy⟩
  · rw [mem_implant_of_notMem hp,
      mem_implant_of_notMem fun h' => hp (range_comp_subset_range _ _ h')]

/-- **The window of a part of a line.**  The window `g` sees only the planes `re z = j + 1, …,
j + n + 1` of the window `f`, and what is put in near the axis is the same. -/
theorem exists_partWindow {Ω U : Set (ℂ × ℝ)} {f : ℂ × ℝ → ℂ × ℝ} {m j n : ℕ} (hf : IsWindow Ω f)
    (h : f ⁻¹' U = planes (m + 1)) (hjn : j + n ≤ m) :
    ∃ g, IsWindow Ω g ∧ g ⁻¹' U = planes (n + 1) ∧
      (∀ q : ℂ × ℝ, q.1.re ∈ Icc (1 / 2 : ℝ) (n + 3 / 2) → g q = f (q.1 + j, q.2)) ∧
      (∀ i < n, implant g U (tubedPlanes (n + 1) i) = implant f U (tubedPlanes (m + 1) (j + i))) ∧
      ∀ i ≤ n, implant g U (handledPlanes (n + 1) i) =
        implant f U (handledPlanes (m + 1) (j + i)) := by
  obtain ⟨s, hs, hs', hsI, hsid⟩ := exists_squeeze_interval n
  have hsi : Injective s := (strictMono_of_deriv_pos hs').injective
  have hself : ∀ x, s x ∈ Icc (1 / 2 : ℝ) (n + 3 / 2) → s x = x := fun x hx => hsi (hsid _ hx)
  set σ : ℂ × ℝ → ℂ × ℝ := fun q => (((j + s q.1.re : ℝ) : ℂ) + q.1.im * Complex.I, q.2) with hσ
  have hσw : IsWindow univ σ := isWindow_alongAxis (contDiff_const.add hs) fun x => by
    rw [deriv_const_add]
    exact hs' x
  have hre : ∀ q, (σ q).1.re = j + s q.1.re := fun q => by simp [hσ]
  have him : ∀ q, (σ q).1.im = q.1.im := fun q => by simp [hσ]
  -- the planes that are seen
  have hpl : ∀ (q : ℂ × ℝ) (k : ℕ), (σ q).1.re = k + 1 ↔
      ∃ i ≤ n, k = j + i ∧ q.1.re = i + 1 := fun q k => by
    rw [hre]
    constructor
    · intro hk
      have h1 : (j : ℝ) < k + 1 := by linarith [(hsI q.1.re).1]
      have h2 : (k : ℝ) + 1 < j + n + 2 := by linarith [(hsI q.1.re).2]
      have h3 : j < k + 1 := by exact_mod_cast h1
      have h4 : k + 1 < j + n + 2 := by exact_mod_cast h2
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 h3)
      have h5 : (i : ℝ) ≤ n := by exact_mod_cast (by omega : i ≤ n)
      have h6 : s q.1.re = i + 1 := by
        push_cast at hk
        linarith
      refine ⟨i, by omega, rfl, ?_⟩
      rw [← h6, hself]
      rw [h6]
      constructor <;> linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
    · rintro ⟨i, hi, rfl, hq⟩
      have h5 : (i : ℝ) ≤ n := by exact_mod_cast hi
      rw [hq, hsid]
      · push_cast
        ring
      · constructor <;> linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
  have hout : ∀ q ∉ range σ, ¬ q.1.re - j ∈ Icc (1 / 2 : ℝ) (n + 3 / 2) := fun q hq hq' =>
    hq ⟨(((q.1.re - j : ℝ) : ℂ) + q.1.im * Complex.I, q.2), by
      have : s (q.1.re - j) = q.1.re - j := hsid _ hq'
      refine Prod.ext (Complex.ext ?_ ?_) rfl <;> simp [hσ, this]⟩
  have hfU : ∀ q, f q ∈ U ↔ ∃ k < m + 1, q.1.re = (k : ℕ) + 1 := fun q => by
    rw [← mem_preimage, h]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, k.2, hk⟩, fun ⟨k, hk, hq⟩ => ⟨⟨k, hk⟩, hq⟩⟩
  have hsome : ∀ {P P' : ℕ → Prop}, (∀ i, P (j + i) ↔ P' i) →
      ∀ q, σ q ∈ somePlanes (m + 1) P ↔ q ∈ somePlanes (n + 1) P' := fun hP q => by
    constructor
    · rintro ⟨k, hk, hq⟩
      obtain ⟨i, hi, hik, hq⟩ := (hpl q k).1 hq
      exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, (hP i).1 (hik ▸ hk), hq⟩
    · rintro ⟨i, hi, hq⟩
      exact ⟨⟨j + i, by omega⟩, (hP i).2 hi, (hpl q _).2 ⟨i, Nat.lt_succ_iff.1 i.2, rfl, hq⟩⟩
  -- outside the part nothing is put in
  have hfar : ∀ {P : ℕ → Prop} {Q : Prop} {q}, q ∉ range σ → (∀ k, ¬ P k → k - j ≤ n ∧ j ≤ k) →
      (Q → q.1.re - j ∈ Icc (1 / 2 : ℝ) (n + 3 / 2)) →
        (q ∈ somePlanes (m + 1) P ∨ Q ↔ f q ∈ U) := fun {P Q q} hq hP hQ => by
    rw [or_iff_left fun h => hout q hq (hQ h), hfU]
    constructor
    · rintro ⟨k, -, hk⟩
      exact ⟨k, k.2, hk⟩
    · rintro ⟨k, hk, hqk⟩
      refine ⟨⟨k, hk⟩, by_contra fun h => hout q hq ?_, hqk⟩
      obtain ⟨h1, h2⟩ := hP k h
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h2
      have h3 : (i : ℝ) ≤ n := by exact_mod_cast (by omega : i ≤ n)
      rw [hqk]
      push_cast
      constructor <;> linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
  refine ⟨f ∘ σ, ?_, ?_, fun q hq => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · exact ⟨hf.contDiff.comp hσw.contDiff, hf.injective.comp hσw.injective, fun q => by
      rw [fderiv_comp q (hf.contDiff.differentiable (by simp) _)
        (hσw.contDiff.differentiable (by simp) q), ContinuousLinearMap.coe_comp]
      exact (hf.bijective_fderiv _).comp (hσw.bijective_fderiv q),
      (range_comp_subset_range _ _).trans hf.range_subset⟩
  · ext q
    show f (σ q) ∈ U ↔ _
    rw [hfU]
    constructor
    · rintro ⟨k, -, hk⟩
      obtain ⟨i, hi, -, hq⟩ := (hpl q k).1 hk
      exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, hq⟩
    · rintro ⟨i, hq⟩
      exact ⟨j + i, by omega, (hpl q _).2 ⟨i, Nat.lt_succ_iff.1 i.2, rfl, hq⟩⟩
  · refine congrArg f (Prod.ext (Complex.ext ?_ ?_) rfl)
    · rw [hre, hsid _ hq]
      simp [add_comm]
    · simp [him]
  · have h0 : (0 : ℝ) ≤ i := i.cast_nonneg
    have h1 : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    have hin : ∀ {x : ℝ}, x - i ∈ Icc (1 : ℝ) 2 → x ∈ Icc (1 / 2 : ℝ) (n + 3 / 2) := fun hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [tubedPlanes_eq, tubedPlanes_eq]
    refine implant_restrict hf.injective hσw.injective (fun q => ?_) fun q hq => ?_
    · refine or_congr (hsome (fun k => by omega) q) ?_
      have h2 : s q.1.re = q.1.re → ((σ q).1 - ((j + i : ℕ) : ℂ), (σ q).2) = (q.1 - i, q.2) :=
        fun h => Prod.ext (Complex.ext (by simp [hre, h]) (by simp [him])) rfl
      constructor <;> intro h3
      · have h4 := re_mem_Icc_of_mem_tube h3
        rw [mem_preimage, ← h2 (hself _ (hin ?_))]
        · exact h3
        · simpa [hre] using h4
      · have h4 := re_mem_Icc_of_mem_tube h3
        rw [mem_preimage, h2 (hsid _ (hin ?_))]
        · exact h3
        · simpa using h4
    · refine hfar hq (fun k hk => by omega) fun h => hin ?_
      have h4 := re_mem_Icc_of_mem_tube h
      simpa [sub_sub] using h4
  · have h0 : (0 : ℝ) ≤ i := i.cast_nonneg
    have h1 : (i : ℝ) ≤ n := by exact_mod_cast hi
    have hin : ∀ {x : ℝ} {z : ℂ}, (z, 2 * (x - (i + 1))) ∈ handle →
        x ∈ Icc (1 / 2 : ℝ) (n + 3 / 2) := fun hx => by
      have h2 := abs_le.1 (not_lt.1 fun h => notMem_handle h hx)
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    rw [handledPlanes_eq, handledPlanes_eq]
    refine implant_restrict hf.injective hσw.injective (fun q => ?_) fun q hq => ?_
    · refine or_congr (hsome (fun k => by omega) q) ?_
      have h2 : toPlane (j + i) (σ q) = ((toPlane i q).1, 2 * (s q.1.re - (i + 1))) := by
        refine Prod.ext (by simp [toPlane, hσ]) ?_
        simp only [toPlane, hre]
        push_cast
        ring
      rw [mem_preimage, mem_preimage, h2]
      constructor <;> intro h3
      · rwa [hself _ (hin h3)] at h3
      · rwa [hsid _ (hin h3)]
    · refine hfar hq (fun k hk => by omega) fun h => hin (z := (toPlane (j + i) q).1) ?_
      have h2 : toPlane (j + i) q = ((toPlane (j + i) q).1, 2 * (q.1.re - j - (i + 1))) := by
        refine Prod.ext rfl ?_
        simp only [toPlane]
        push_cast
        ring
      rwa [mem_preimage, h2] at h

/-- **The line sum is additive.**  It is the sum of the line sums of the two parts into which a
crossing cuts the line. -/
theorem TubeTheory.exists_lineSum_eq_add {Ω U : Set (ℂ × ℝ)} {V : Type*} [AddCommGroup V]
    (L : TubeTheory Ω V) {f : ℂ × ℝ → ℂ × ℝ} {j n : ℕ} (hf : IsWindow Ω f)
    (h : f ⁻¹' U = planes (j + n + 1)) :
    ∃ g g', (IsWindow Ω g ∧ g ⁻¹' U = planes (j + 1) ∧
        ∀ x ∈ Icc (1 / 2 : ℝ) (j + 3 / 2), g ((x : ℂ), (0 : ℝ)) = f ((x : ℂ), (0 : ℝ))) ∧
      (IsWindow Ω g' ∧ g' ⁻¹' U = planes (n + 1) ∧ ∀ x ∈ Icc (1 / 2 : ℝ) (n + 3 / 2),
        g' ((x : ℂ), (0 : ℝ)) = f (((x + j : ℝ) : ℂ), (0 : ℝ))) ∧
      L.lineSum f U (j + n) = L.lineSum g U j + L.lineSum g' U n := by
  obtain ⟨g, hg, hgU, hgf, hgt, hgh⟩ := exists_partWindow (j := 0) (n := j) hf h (by omega)
  obtain ⟨g', hg', hgU', hgf', hgt', hgh'⟩ := exists_partWindow (j := j) (n := n) hf h le_rfl
  refine ⟨g, g', ⟨hg, hgU, fun x hx => ?_⟩, ⟨hg', hgU', fun x hx => ?_⟩, ?_⟩
  · simpa using hgf ((x : ℂ), (0 : ℝ)) (by simpa using hx)
  · simpa using hgf' ((x : ℂ), (0 : ℝ)) (by simpa using hx)
  · rw [TubeTheory.lineSum, Finset.sum_range_add]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i hi => ?_) (Finset.sum_congr rfl fun i hi => ?_)
    · have hi := Finset.mem_range.1 hi
      rw [hgt i hi, hgh i hi.le, zero_add]
    · have hi := Finset.mem_range.1 hi
      rw [hgt' i hi, hgh' i hi.le]

end RefinedNotions.EmbeddedLocal
