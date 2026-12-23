/-
The diagram of a tangle with a braid word inserted in a band of straight strands.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Delta.BandWord
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Delta.Chart
import Canon.Lemmas.Tangle.FramedTurn

/-!
# Reading an inserted braid word

A map of the box which is the identity outside a window in a band of straight strands and
carries these, reparametrised, onto the strands of a braid word changes the word of the diagram by
inserting the slabs of the braid word.

## Main results

* `FiniteTypeFoundations.WindowInsertion.hasBandStrands`.
* `FiniteTypeFoundations.WindowInsertion.exists_blackboard`.
-/

open Set Metric Topology TangleB
open Autonomous.WordCat (Slab)
open Canon (BraidWord)
open Canon.BraidWord (Layer strand)
open Real (smoothTransition)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {a c n : ℕ} {ε ζ η δ : ℝ} {l r : List Bool} {colm : Fin n → Bool}

/-- The straight strands of a band, as the strands of the empty word. -/
theorem bandStrand_nil (p₀ i : ℕ) (z : ℝ) :
    bandStrand ε ζ δ p₀ ([] : BraidWord n) i z = (windowPlace ε p₀ n i, 0) := by
  by_cases h : p₀ ≤ i ∧ i < p₀ + n
  · rw [bandStrand, dif_pos h]
    simp [Layer.ofWord, Layer.x, Layer.y, windowPlace, if_pos h.1, if_neg (not_le.2 h.2),
      Nat.cast_sub h.1]
    ring
  · exact bandStrand_out h z

/-- A point of a line of the window in the box. -/
theorem chartPoint_line (p₀ : ℕ) (p : Fin n) (z : ℝ) :
    chartPoint (ε * ((p₀ : ℝ) + 1)) ε ζ δ !₂[(p : ℝ) + 1, 0, z] =
      (windowPlace ε p₀ n (p₀ + p), 0, ζ + δ * z) := by
  simp [chartPoint, windowPlace, not_le.2 p.2]
  ring

/-- The drawn strand is the strand of the word in window coordinates. -/
theorem chartPoint_strand (hδ : δ ≠ 0) (w : BraidWord n) (p₀ : ℕ) (p : Fin n) (z : ℝ) :
    chartPoint (ε * ((p₀ : ℝ) + 1)) ε ζ δ (strand w p ((z - ζ) / δ)) =
      ((bandStrand ε ζ δ p₀ w (p₀ + p) z).1, (bandStrand ε ζ δ p₀ w (p₀ + p) z).2, z) := by
  rw [bandStrand_mid]
  simp [chartPoint, strand, Layer.x_ofWord, Layer.y_ofWord]
  field_simp
  ring

/-- The velocity of the drawn strand is that of the strand of the word in window coordinates. -/
theorem chartVec_deriv_strand (hδ : δ ≠ 0) (w : BraidWord n) (p₀ : ℕ) (p : Fin n) (z : ℝ) :
    chartVec ε δ (deriv (strand w p) ((z - ζ) / δ)) =
      δ • ((deriv (bandStrand ε ζ δ p₀ w (p₀ + p)) z).1,
        (deriv (bandStrand ε ζ δ p₀ w (p₀ + p)) z).2, (1 : ℝ)) := by
  have h1 : HasDerivAt (fun z => chartPoint (ε * ((p₀ : ℝ) + 1)) ε ζ δ (strand w p ((z - ζ) / δ)))
      (chartVec ε δ ((1 / δ) • deriv (strand w p) ((z - ζ) / δ))) z :=
    (hasFDerivAt_chartPoint _).comp_hasDerivAt z
      (((contDiff_strand w p).differentiable (by simp) _).hasDerivAt.scomp z
        (((hasDerivAt_id' z).sub_const ζ).div_const δ))
  have h2 := ((contDiff_bandStrand (ε := ε) (ζ := ζ) (δ := δ) (p₀ := p₀) (w := w)
    (p₀ + p)).differentiable (by simp) z).hasDerivAt
  have h3 : HasDerivAt (fun z => ((bandStrand ε ζ δ p₀ w (p₀ + p) z).1,
      (bandStrand ε ζ δ p₀ w (p₀ + p) z).2, z))
      ((deriv (bandStrand ε ζ δ p₀ w (p₀ + p)) z).1,
        (deriv (bandStrand ε ζ δ p₀ w (p₀ + p)) z).2, (1 : ℝ)) z :=
    h2.fst.prodMk (h2.snd.prodMk (hasDerivAt_id' z))
  rw [h3.unique (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y =>
    (chartPoint_strand hδ w p₀ p y).symm)), map_smul, smul_smul, mul_one_div_cancel hδ, one_smul]

/-- Outside the word a strand is straight. -/
theorem deriv_strand_of_notMem (w : BraidWord n)
    (hbot : ∀ p, Layer.bottom (Layer.ofWord w) p = p) (p : Fin n) {s : ℝ}
    (hs : s ∉ Icc (0 : ℝ) 1) : deriv (strand w p) s = !₂[(0 : ℝ), 0, 1] := by
  have e : strand w p =ᶠ[𝓝 s] fun y => !₂[(p : ℝ) + 1, 0, 0] + y • !₂[(0 : ℝ), 0, 1] := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hs] with y hy
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hy
    have hxy : Layer.x (Layer.ofWord w) p (w.length * (1 - y)) = (p : ℝ) + 1 ∧
        Layer.y (Layer.ofWord w) p (w.length * (1 - y)) = 0 := by
      rcases hy with hy | hy
      · have hu : ((Layer.ofWord w).length : ℝ) ≤ w.length * (1 - y) := by
          rw [Layer.ofWord, List.length_map]
          exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
        exact ⟨by rw [Layer.x_below _ _ hu, hbot], Layer.y_below _ _ hu⟩
      · have hu : (w.length : ℝ) * (1 - y) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
        exact ⟨Layer.x_above _ _ hu, Layer.y_above _ _ hu⟩
    rw [Layer.x_ofWord, Layer.y_ofWord] at hxy
    ext i
    fin_cases i <;> simp [strand, hxy.1, hxy.2]
  exact ((((hasDerivAt_id' s).smul_const !₂[(0 : ℝ), 0, 1]).const_add _).congr_of_eventuallyEq
    e).deriv.trans (one_smul _ _)

/-- Straight strands in a band read no slab. -/
theorem isWordIn_nil_of_lines {T : TangleB a c} (hn : 1 ≤ n) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hεW : ε * (((l ++ List.ofFn colm ++ r).length : ℝ) + 4) ≤ T.width)
    (hlines : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), |q.1.2.2 - ζ| < η →
      (q ∈ T.orientedCarrier ↔ ∃ i : Fin (l ++ List.ofFn colm ++ r).length, ∃ k : ℝ, 0 < k ∧
        q = ((windowPlace ε l.length (List.ofFn colm).length i, 0, q.1.2.2),
          (0, 0, if (l ++ List.ofFn colm ++ r)[i] then -k else k))))
    {z₀ z₁ : ℝ} (h01 : z₀ < z₁) (h0' : ζ - η < z₀) (h1 : z₁ < ζ + η) :
    T.IsWordIn 0 T.width z₀ z₁ [] [] := by
  have key : HasBandStrands T ε ((2 * z₀ + z₁) / 3) ((z₁ - z₀) / 3) l.length ([] : BraidWord n)
      (l ++ List.ofFn colm ++ r) := by
    intro q hq
    obtain ⟨hq0, hq1⟩ := hq
    rw [hlines q (abs_lt.2 ⟨by linarith, by linarith⟩)]
    refine exists_congr fun i => exists_congr fun k => and_congr_right fun _ => ?_
    have e : bandStrand ε ((2 * z₀ + z₁) / 3) ((z₁ - z₀) / 3) l.length ([] : BraidWord n) i =
        fun _ => (windowPlace ε l.length n i, (0 : ℝ)) := funext (bandStrand_nil _ _)
    rw [e, deriv_const]
    simp [List.length_ofFn]
    split_ifs <;> rfl
  have := key.isWordIn hn hε hε2 hεW (by linarith)
  rwa [show (2 * z₀ + z₁) / 3 - (z₁ - z₀) / 3 = z₀ by ring,
    show (2 * z₀ + z₁) / 3 + 2 * ((z₁ - z₀) / 3) = z₁ by ring] at this

/-- The words below and above a band of straight strands are read outside the band. -/
theorem isWordIn_outside_band {T : TangleB a c} (hn : 1 ≤ n) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hεW : ε * (((l ++ List.ofFn colm ++ r).length : ℝ) + 4) ≤ T.width)
    (hlines : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), |q.1.2.2 - ζ| < η →
      (q ∈ T.orientedCarrier ↔ ∃ i : Fin (l ++ List.ofFn colm ++ r).length, ∃ k : ℝ, 0 < k ∧
        q = ((windowPlace ε l.length (List.ofFn colm).length i, 0, q.1.2.2),
          (0, 0, if (l ++ List.ofFn colm ++ r)[i] then -k else k))))
    (hη : 0 < η) (hηζ : η < ζ) (hηH : ζ + η < T.height) {W₁ W₂ : List (Slab RibbonCat.sig)}
    (h₁ : T.IsWordIn 0 T.width 0 ζ [] W₁) (h₂ : T.IsWordIn 0 T.width ζ T.height [] W₂) :
    T.IsWordIn 0 T.width 0 (ζ - η / 4) [] W₁ ∧
      T.IsWordIn 0 T.width (ζ + 2 * (η / 4)) T.height [] W₂ := by
  have hlev : ∀ {z₀ z₁ z : ℝ}, T.IsWordIn 0 T.width z₀ z₁ [] [] → z ∈ Icc z₀ z₁ →
      ∃ l, T.IsLevelWord 0 T.width z l := fun h hz =>
    (h.isLevelWord_or_isLayerAt hz).resolve_right fun ⟨s, hs, _⟩ => List.not_mem_nil hs
  have hb₁ : T.IsWordIn 0 T.width (ζ - η / 4) ζ [] [] :=
    isWordIn_nil_of_lines hn hε hε2 hεW hlines (by linarith) (by linarith) (by linarith)
  have hb₂ : T.IsWordIn 0 T.width ζ (ζ + 2 * (η / 4)) [] [] :=
    isWordIn_nil_of_lines hn hε hε2 hεW hlines (by linarith) (by linarith) (by linarith)
  obtain ⟨l₁, hl₁⟩ := hlev hb₁ (left_mem_Icc.2 (by linarith))
  obtain ⟨l₂, hl₂⟩ := hlev hb₂ (right_mem_Icc.2 (by linarith))
  obtain ⟨u₁, u₂, rfl, hu₁, hu₂⟩ :=
    h₁.exists_split (b' := ζ - η / 4) (by linarith) (by linarith) hl₁ (by simp)
  obtain ⟨v₁, v₂, rfl, hv₁, hv₂⟩ :=
    h₂.exists_split (b' := ζ + 2 * (η / 4)) (by linarith) (by linarith) hl₂ (by simp)
  obtain rfl := hu₂.unique hb₁
  obtain rfl := hv₁.unique hb₂
  exact ⟨by rwa [List.append_nil], by rwa [List.nil_append]⟩

/-- A map of the box which inserts the strands of a word in a band of straight strands of a
tangle `T`, and the tangle `S` carried by it. -/
structure WindowInsertion (T S : TangleB a c) (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (ε ζ η : ℝ)
    (l r : List Bool) (colm : Fin n → Bool) (w : BraidWord n) (σ : Fin n → ℝ → ℝ) : Prop where
  eps_pos : 0 < ε
  eta_pos : 0 < η
  contDiff : ContDiff ℝ ∞ Φ
  bottom : ∀ p, Layer.bottom (Layer.ofWord w) p = p
  incr : ∀ p, IsIncrDiffeo (σ p) ∧ ∀ z ∉ Ioo (-1 : ℝ) 2, σ p z = z
  arc_eq : ∀ i t, S.arc i t = Φ (T.arc i t)
  circle_eq : ∀ j t, S.circle j t = Φ (T.circle j t)
  lines : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), |q.1.2.2 - ζ| < η →
    (q ∈ T.orientedCarrier ↔ ∃ i : Fin (l ++ List.ofFn colm ++ r).length, ∃ k : ℝ, 0 < k ∧
      q = ((windowPlace ε l.length (List.ofFn colm).length i, 0, q.1.2.2),
        (0, 0, if (l ++ List.ofFn colm ++ r)[i] then -k else k)))
  out : ∀ q, chartCoord (ε * ((l.length : ℝ) + 1)) ε ζ (η / 4) q ∉ window n → Φ q = q
  line : ∀ (p : Fin n) (z : ℝ),
    Φ (chartPoint (ε * ((l.length : ℝ) + 1)) ε ζ (η / 4) !₂[(p : ℝ) + 1, 0, z]) =
      chartPoint (ε * ((l.length : ℝ) + 1)) ε ζ (η / 4) (strand w p (σ p z))

namespace WindowInsertion

variable {T S : TangleB a c} {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {w : BraidWord n}
  {σ : Fin n → ℝ → ℝ}

/-- A point of the tangle is on a line or outside the closed window. -/
theorem cases (h : WindowInsertion T S Φ ε ζ η l r colm w σ)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ T.orientedCarrier) :
    (∃ (p : Fin n) (z k : ℝ),
      q.1 = chartPoint (ε * ((l.length : ℝ) + 1)) ε ζ (η / 4) !₂[(p : ℝ) + 1, 0, z] ∧
      |q.1.2.2 - ζ| < η ∧ k ≠ 0 ∧ q.2 = (0, 0, k)) ∨
      chartCoord (ε * ((l.length : ℝ) + 1)) ε ζ (η / 4) q.1 ∉ closedWindow n :=
  band_cases (mid := List.ofFn colm) List.length_ofFn h.eps_pos h.eta_pos rfl rfl h.lines hq

/-- Outside the closed window the map is the identity to first order. -/
theorem fderiv_out (h : WindowInsertion T S Φ ε ζ η l r colm w σ) {p : ℝ × ℝ × ℝ}
    (hp : chartCoord (ε * ((l.length : ℝ) + 1)) ε ζ (η / 4) p ∉ closedWindow n) :
    Φ p = p ∧ fderiv ℝ Φ p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
  have he : Φ =ᶠ[𝓝 p] id := by
    filter_upwards [((isClosed_closedWindow n).isOpen_compl.preimage
      contDiff_chartCoord.continuous).mem_nhds hp] with y hy
    exact h.out y fun hm => hy (window_subset_closedWindow n hm)
  exact ⟨he.eq_of_nhds, by rw [he.fderiv_eq, fderiv_id]⟩

/-- The velocity of a line is carried to that of its strand. -/
theorem fderiv_line (h : WindowInsertion T S Φ ε ζ η l r colm w σ) (p : Fin n) (z k : ℝ) :
    fderiv ℝ Φ (chartPoint (ε * ((l.length : ℝ) + 1)) ε ζ (η / 4) !₂[(p : ℝ) + 1, 0, z])
        (0, 0, k) =
      (k / (η / 4) * deriv (σ p) z) • chartVec ε (η / 4) (deriv (strand w p) (σ p z)) := by
  have hδ : (0 : ℝ) < η / 4 := div_pos h.eta_pos (by norm_num)
  have hℓ : HasDerivAt (fun y : ℝ => (!₂[(p : ℝ) + 1, 0, y] : Space)) !₂[(0 : ℝ), 0, 1] z := by
    refine (((hasDerivAt_id z).smul_const !₂[(0 : ℝ), 0, 1]).const_add
      !₂[(p : ℝ) + 1, 0, 0]).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
        |>.congr_deriv (one_smul _ _)
    ext i
    fin_cases i <;> simp
  have h1 := (h.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z
    ((hasFDerivAt_chartPoint (a := ε * ((l.length : ℝ) + 1)) (ε := ε) (ζ := ζ) (δ := η / 4)
      _).comp_hasDerivAt z hℓ)
  have h2 : HasDerivAt
      (fun y => chartPoint (ε * ((l.length : ℝ) + 1)) ε ζ (η / 4) (strand w p (σ p y)))
      (chartVec ε (η / 4) (deriv (σ p) z • deriv (strand w p) (σ p z))) z :=
    (hasFDerivAt_chartPoint _).comp_hasDerivAt z
      (((contDiff_strand w p).differentiable (by simp) _).hasDerivAt.scomp z
        ((h.incr p).1.contDiff.differentiable (by simp) z).hasDerivAt)
  simp only [Function.comp_def] at h1
  have e : ((0 : ℝ), (0 : ℝ), k) =
      (k / (η / 4)) • chartVec ε (η / 4) !₂[(0 : ℝ), 0, 1] := by
    simp [hδ.ne']
  rw [e, map_smul, h1.unique (h2.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => h.line p y)), map_smul, smul_smul]

/-- The oriented image of the carried tangle. -/
theorem mem_orientedCarrier (h : WindowInsertion T S Φ ε ζ η l r colm w σ)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    q ∈ S.orientedCarrier ↔
      ∃ q' ∈ T.orientedCarrier, q = (Φ q'.1, fderiv ℝ Φ q'.1 q'.2) := by
  have hA : ∀ i t, deriv (S.arc i) t = fderiv ℝ Φ (T.arc i t) (deriv (T.arc i) t) := fun i t => by
    rw [show S.arc i = fun t => Φ (T.arc i t) from funext (h.arc_eq i),
      deriv_comp_eq_fderiv h.contDiff (T.arc_contDiff i)]
  have hC : ∀ j t, deriv (S.circle j) t = fderiv ℝ Φ (T.circle j t) (deriv (T.circle j) t) :=
    fun j t => by
      rw [show S.circle j = fun t => Φ (T.circle j t) from funext (h.circle_eq j),
        deriv_comp_eq_fderiv h.contDiff (T.circle_contDiff j)]
  constructor
  · rintro (⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩)
    · exact ⟨_, Or.inl ⟨i, t, ht, k, hk, rfl⟩, by rw [h.arc_eq, hA, map_smul]⟩
    · exact ⟨_, Or.inr ⟨j, t, k, hk, rfl⟩, by rw [h.circle_eq, hC, map_smul]⟩
  · rintro ⟨_, (⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩), rfl⟩
    · exact Or.inl ⟨i, t, ht, k, hk, by rw [h.arc_eq, hA, map_smul]⟩
    · exact Or.inr ⟨j, t, k, hk, by rw [h.circle_eq, hC, map_smul]⟩

/-- A parameter goes into the band exactly if it is in it. -/
theorem sigma_mem_iff (h : WindowInsertion T S Φ ε ζ η l r colm w σ) (p : Fin n) (z : ℝ) :
    (σ p z ∈ Icc (-1 : ℝ) 2 ↔ z ∈ Icc (-1 : ℝ) 2) ∧
      (σ p z ∈ Ioo (-1 : ℝ) 2 ↔ z ∈ Ioo (-1 : ℝ) 2) := by
  obtain ⟨hσ, hid⟩ := h.incr p
  have h0 : σ p (-1) = -1 := hid _ fun h => lt_irrefl _ h.1
  have h1 : σ p 2 = 2 := hid _ fun h => lt_irrefl _ h.2
  have hm : StrictMono (σ p) := hσ.strictMono
  constructor
  · conv_lhs => rw [mem_Icc, ← h0, ← h1, hm.le_iff_le, hm.le_iff_le]
    rfl
  · conv_lhs => rw [mem_Ioo, ← h0, ← h1, hm.lt_iff_lt, hm.lt_iff_lt]
    rfl

/-- The horizontal place of a strand of the band lies in the window exactly if it is in the
middle. -/
theorem notMem_closedWindow (h : WindowInsertion T S Φ ε ζ η l r colm w σ) {i : ℕ}
    (hi : ¬(l.length ≤ i ∧ i < l.length + n)) (z : ℝ) :
    chartCoord (ε * ((l.length : ℝ) + 1)) ε ζ (η / 4) (windowPlace ε l.length n i, 0, z) ∉
      closedWindow n := by
  have hε := h.eps_pos
  intro hm
  have h0 : (windowPlace ε l.length n i - ε * ((l.length : ℝ) + 1)) / ε ∈
      Icc (0 : ℝ) ((n : ℝ) + 1) := by
    simpa [chartCoord] using hm.1
  rw [mem_Icc, le_div_iff₀ hε, div_le_iff₀ hε] at h0
  simp only [windowPlace] at h0
  rcases lt_or_ge i l.length with h' | h'
  · rw [if_neg (by omega), if_neg (by omega)] at h0
    have : (i : ℝ) + 1 ≤ l.length := by exact_mod_cast h'
    nlinarith [h0.1]
  · have h'' : l.length + n ≤ i := by omega
    rw [if_pos h', if_pos h''] at h0
    have : (l.length : ℝ) + n ≤ i := by exact_mod_cast h''
    nlinarith [h0.2]

/-- **The band of the carried tangle** consists of the strands of the word. -/
theorem hasBandStrands (h : WindowInsertion T S Φ ε ζ η l r colm w σ) :
    HasBandStrands S ε ζ (η / 4) l.length w (l ++ List.ofFn colm ++ r) := by
  have hε := h.eps_pos
  have hη := h.eta_pos
  have hδ : (0 : ℝ) < η / 4 := by positivity
  have hlen : (List.ofFn colm).length = n := List.length_ofFn
  intro q hqz
  rw [h.mem_orientedCarrier]
  constructor
  · rintro ⟨q', hq', rfl⟩
    rcases h.cases hq' with ⟨p, z, k, e1, hb, hk, e2⟩ | ho
    · obtain ⟨i, k', hk', e⟩ := (h.lines q' hb).1 hq'
      have ex : windowPlace ε l.length n i = windowPlace ε l.length n (l.length + p) := by
        have h1 := congrArg (fun q => q.1.1) e
        have h2 := congrArg (fun q => q.1) e1
        rw [chartPoint_line] at h2
        simp only [hlen] at h1 h2
        rw [← h1, h2]
      have hi : (i : ℕ) = l.length + p := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h' | h' <;> linarith [windowPlace_lt hε l.length n h']
      have hk'' : k = if (l ++ List.ofFn colm ++ r)[i] then -k' else k' := by
        have h1 := congrArg (fun q => q.2.2.2) e
        rw [e2] at h1
        exact h1
      have hc : (Φ q'.1).2.2 = ζ + η / 4 * σ p z := by
        rw [e1, h.line p z]
        simp [chartPoint, strand]
      have hs : σ p z = ((Φ q'.1).2.2 - ζ) / (η / 4) := by
        rw [hc, add_sub_cancel_left, mul_div_cancel_left₀ _ hδ.ne']
      refine ⟨i, k' * deriv (σ p) z, mul_pos hk' ((h.incr p).1.deriv_pos z), Prod.ext ?_ ?_⟩
      · simp only
        rw [hi, ← chartPoint_strand hδ.ne' w l.length p, ← hs, e1, h.line p z]
      · simp only
        rw [hi, e1, e2, h.fderiv_line p z k]
        conv_lhs => rw [hs, e1]
        rw [chartVec_deriv_strand hδ.ne' w l.length p, smul_smul, hk'']
        congr 1
        split_ifs <;> field_simp
    · obtain ⟨e1, e2⟩ := h.fderiv_out ho
      simp only [e1, e2, ContinuousLinearMap.id_apply] at hqz ⊢
      obtain ⟨i, k', hk', e⟩ := (h.lines q'
        (abs_lt.2 ⟨by linarith [hqz.1], by linarith [hqz.2]⟩)).1 hq'
      have hp1 : q'.1 = (windowPlace ε l.length n i, 0, q'.1.2.2) := by
        simpa only [hlen] using congrArg Prod.fst e
      have hi : ¬(l.length ≤ (i : ℕ) ∧ (i : ℕ) < l.length + n) := fun hi => by
        apply ho
        rw [hp1]
        obtain ⟨p, hp⟩ : ∃ p : Fin n, (i : ℕ) = l.length + p :=
          ⟨⟨i - l.length, by omega⟩, by simp; omega⟩
        have h0 : windowPlace ε l.length n i = ε * ((l.length : ℝ) + 1) + ε * ((p : ℝ) + 1) := by
          rw [hp, windowPlace, if_pos (Nat.le_add_right _ _), if_neg (by omega)]
          push_cast
          ring
        have hpn : (p : ℝ) + 1 ≤ n := by exact_mod_cast p.2
        refine ⟨?_, by simp [chartCoord], ?_⟩
        · simp [chartCoord, h0, hε.ne']
          positivity
        · simp only [chartCoord, mem_Icc]
          simp
          rw [le_div_iff₀ hδ, div_le_iff₀ hδ]
          constructor <;> linarith [hqz.1, hqz.2]
      refine ⟨i, k', hk', Prod.ext ?_ ?_⟩
      · simp only [bandStrand_out hi]
        exact hp1
      · have hb : bandStrand ε ζ (η / 4) l.length w i =
            fun _ => (windowPlace ε l.length n i, (0 : ℝ)) := funext (bandStrand_out hi)
        simp only [hb, deriv_const]
        rw [congrArg Prod.snd e]
        simp
        split_ifs <;> rfl
  · rintro ⟨i, k, hk, e⟩
    by_cases hi : l.length ≤ (i : ℕ) ∧ (i : ℕ) < l.length + n
    · obtain ⟨p, hp⟩ : ∃ p : Fin n, (i : ℕ) = l.length + p :=
        ⟨⟨i - l.length, by omega⟩, by simp; omega⟩
      obtain ⟨z, hz⟩ := (h.incr p).1.2.2 ((q.1.2.2 - ζ) / (η / 4))
      have hzI : z ∈ Icc (-1 : ℝ) 2 := by
        rw [← (h.sigma_mem_iff p z).1, hz, mem_Icc, le_div_iff₀ hδ, div_le_iff₀ hδ]
        constructor <;> linarith [hqz.1, hqz.2]
      have hd := (h.incr p).1.deriv_pos z
      refine ⟨(chartPoint (ε * ((l.length : ℝ) + 1)) ε ζ (η / 4) !₂[(p : ℝ) + 1, 0, z],
        (0, 0, if (l ++ List.ofFn colm ++ r)[i] then -(k / deriv (σ p) z) else
          k / deriv (σ p) z)), (h.lines _ ?_).2 ⟨i, k / deriv (σ p) z, div_pos hk hd, ?_⟩, ?_⟩
      · rw [chartPoint_line]
        simp only
        exact abs_lt.2 ⟨by nlinarith [hzI.1], by nlinarith [hzI.2]⟩
      · simp only [chartPoint_line, hlen, hp]
      · rw [e, Prod.mk.injEq]
        simp only
        generalize (l ++ List.ofFn colm ++ r)[i] = b
        constructor
        · rw [hp, ← chartPoint_strand hδ.ne' w l.length p, ← hz, h.line p z]
        · rw [hp, h.fderiv_line p z, hz, chartVec_deriv_strand hδ.ne' w l.length p, smul_smul]
          congr 1
          split_ifs <;> field_simp
    · have hi' := h.notMem_closedWindow hi q.1.2.2
      obtain ⟨e1, e2⟩ := h.fderiv_out hi'
      refine ⟨((windowPlace ε l.length n i, 0, q.1.2.2),
        (0, 0, if (l ++ List.ofFn colm ++ r)[i] then -k else k)),
        (h.lines _ (abs_lt.2 ⟨by simp; linarith [hqz.1], by simp; linarith [hqz.2]⟩)).2
          ⟨i, k, hk, by simp [hlen]⟩, ?_⟩
      have hb : bandStrand ε ζ (η / 4) l.length w i =
          fun _ => (windowPlace ε l.length n i, (0 : ℝ)) := funext (bandStrand_out hi)
      rw [e1, e2, e, Prod.mk.injEq]
      simp [hb]
      split_ifs <;> rfl

/-- Outside the band the oriented image is not changed. -/
theorem orientedCarrier_iff (h : WindowInsertion T S Φ ε ζ η l r colm w σ)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hq : q.1.2.2 ≤ ζ - η / 4 ∨ ζ + 2 * (η / 4) ≤ q.1.2.2) :
    q ∈ S.orientedCarrier ↔ q ∈ T.orientedCarrier := by
  have hδ : (0 : ℝ) < η / 4 := div_pos h.eta_pos (by norm_num)
  have key : ∀ q' ∈ T.orientedCarrier,
      ((Φ q'.1).2.2 ≤ ζ - η / 4 ∨ ζ + 2 * (η / 4) ≤ (Φ q'.1).2.2) ∨
        (q'.1.2.2 ≤ ζ - η / 4 ∨ ζ + 2 * (η / 4) ≤ q'.1.2.2) →
      Φ q'.1 = q'.1 ∧ ∃ k : ℝ, 0 < k ∧ fderiv ℝ Φ q'.1 q'.2 = k • q'.2 := by
    intro q' hq' hz'
    rcases h.cases hq' with ⟨p, z, k, e1, hb, hk, e2⟩ | ho
    · have hc : (Φ q'.1).2.2 = ζ + η / 4 * σ p z := by
        rw [e1, h.line p z]
        simp [chartPoint, strand]
      have hc' : q'.1.2.2 = ζ + η / 4 * z := by
        rw [e1]
        simp [chartPoint]
      have hnot : ∀ y, (ζ + η / 4 * y ≤ ζ - η / 4 ∨ ζ + 2 * (η / 4) ≤ ζ + η / 4 * y) →
          y ∉ Ioo (-1 : ℝ) 2 := fun y hy hm => by
        rcases hy with hy | hy <;> nlinarith [hm.1, hm.2]
      have hzn : z ∉ Ioo (-1 : ℝ) 2 := by
        rcases hz' with h' | h'
        · rw [← (h.sigma_mem_iff p z).2]
          exact hnot _ (hc ▸ h')
        · exact hnot _ (hc' ▸ h')
      have hσ := (h.incr p).2 z hzn
      have hd := (h.incr p).1.deriv_pos z
      refine ⟨?_, deriv (σ p) z, hd, ?_⟩
      · rw [e1]
        refine h.out _ fun hm => hzn ?_
        rw [chartCoord_chartPoint h.eps_pos.ne' hδ.ne'] at hm
        simpa using hm.2.2
      · have hz01 : z ∉ Icc (0 : ℝ) 1 := fun hm =>
          hzn ⟨by linarith [hm.1], by linarith [hm.2]⟩
        rw [e1, e2, h.fderiv_line p z k, hσ, deriv_strand_of_notMem w h.bottom p hz01]
        simp
        field_simp
        exact div_self h.eta_pos.ne'
    · obtain ⟨e1, e2⟩ := h.fderiv_out ho
      exact ⟨e1, 1, one_pos, by rw [e2, one_smul]; rfl⟩
  constructor
  · rw [h.mem_orientedCarrier]
    rintro ⟨q', hq', rfl⟩
    obtain ⟨e1, k, hk, e2⟩ := key q' hq' (Or.inl hq)
    rw [e1, e2]
    exact T.smul_mem_orientedCarrier hq' hk
  · intro hq'
    obtain ⟨e1, k, hk, e2⟩ := key q hq' (Or.inr hq)
    rw [h.mem_orientedCarrier]
    refine ⟨(q.1, k⁻¹ • q.2), T.smul_mem_orientedCarrier hq' (inv_pos.2 hk), Prod.ext e1.symm ?_⟩
    simp only
    rw [map_smul, e2, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]

/-- A horizontal vector is not tangent to the carried tangle, outside the window if it is the
blackboard vector there. -/
theorem ne_smul_fderiv (h : WindowInsertion T S Φ ε ζ η l r colm w σ)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ T.orientedCarrier)
    (hT : ∀ x : ℝ, ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) ≠ x • q.2) {u : ℝ × ℝ × ℝ} (hu : u ≠ 0)
    (hu2 : u.2.2 = 0)
    (hout : chartCoord (ε * ((l.length : ℝ) + 1)) ε ζ (η / 4) q.1 ∉ closedWindow n →
      u = (0, -1, 0)) (x : ℝ) : u ≠ x • fderiv ℝ Φ q.1 q.2 := by
  intro e
  rcases h.cases hq with ⟨p, z, k, e1, -, hk, e2⟩ | ho
  · rw [e1, e2, h.fderiv_line p z k] at e
    have h2 := congrArg (fun v => v.2.2) e
    simp only [Prod.smul_snd, chartVec_apply, deriv_strand_two, smul_eq_mul, hu2] at h2
    have : x = 0 := by
      simpa [h.eta_pos.ne', hk, ((h.incr p).1.deriv_pos z).ne'] using h2
    rw [this, zero_smul] at e
    exact hu e
  · rw [(h.fderiv_out ho).2, hout ho] at e
    exact hT x e

end WindowInsertion

/-- **The inserted word.**  A framed tangle with a blackboard member with a band, carried by an
insertion, has the blackboard tangle on the same curves; this reads the word with the slabs of
the braid word inserted, and is isotopic to the carried one if no framing is turned by a whole
turn. -/
theorem WindowInsertion.exists_blackboard {T S : FramedTangleB a c}
    {Φ E : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {w : BraidWord n} {σ θ : Fin n → ℝ → ℝ} {τ : Fin n → ℤ}
    (h : WindowInsertion T.toTangleB S.toTangleB Φ ε ζ η l r colm w σ)
    (hn : 1 ≤ n) (hb : T.IsBlackboard) (hv : T.toTangleB.HasVerticalEnds)
    (hw : S.width = T.width) (hh : S.height = T.height) (hε2 : ε ≤ 1 / 2)
    (hεW : ε * (((l ++ List.ofFn colm ++ r).length : ℝ) + 4) ≤ T.width)
    (hηζ : η < ζ) (hηH : ζ + η < T.height) {W₁ W₂ : List (Slab RibbonCat.sig)}
    (h₁ : T.toTangleB.IsWordIn 0 T.width 0 ζ [] W₁)
    (h₂ : T.toTangleB.IsWordIn 0 T.width ζ T.height [] W₂)
    (hframe : (∀ i t, S.arcFrame i t = T.arcFrame i t + E (T.arc i t)) ∧
      ∀ j t, S.circleFrame j t = T.circleFrame j t + E (T.circle j t))
    (hEout : ∀ q, chartCoord (ε * ((l.length : ℝ) + 1)) ε ζ (η / 4) q ∉ window n → E q = 0)
    (hθ : ∀ p, ContDiff ℝ ∞ (θ p) ∧ (∀ z ≤ -1, θ p z = 0) ∧
      ∀ z ≥ 2, θ p z = τ p * (2 * Real.pi))
    (hEline : ∀ (p : Fin n) (z : ℝ),
      E (chartPoint (ε * ((l.length : ℝ) + 1)) ε ζ (η / 4) !₂[(p : ℝ) + 1, 0, z]) =
        (Real.sin (θ p z), 1 - Real.cos (θ p z), 0)) :
    ∃ B : FramedTangleB a c, B.IsBlackboard ∧ B.toTangleB.HasVerticalEnds ∧
      B.toTangleB = S.toTangleB ∧ B.botWord = T.botWord ∧
      B.toTangleB.IsMorseWord (W₁ ++ braidSlabs l r w colm ++ W₂) ∧
      ((∀ p, τ p = 0) → S.FixedEndIsotopic B) := by
  have hε := h.eps_pos
  have hη := h.eta_pos
  have hδ : (0 : ℝ) < η / 4 := by positivity
  let C := chartCoord (ε * ((l.length : ℝ) + 1)) ε ζ (η / 4)
  have hA : ∀ i t, deriv (S.arc i) t = fderiv ℝ Φ (T.arc i t) (deriv (T.arc i) t) := fun i t => by
    rw [show S.arc i = fun t => Φ (T.arc i t) from funext (h.arc_eq i),
      deriv_comp_eq_fderiv h.contDiff (T.arc_contDiff i)]
  have hC : ∀ j t, deriv (S.circle j) t = fderiv ℝ Φ (T.circle j t) (deriv (T.circle j) t) :=
    fun j t => by
      rw [show S.circle j = fun t => Φ (T.circle j t) from funext (h.circle_eq j),
        deriv_comp_eq_fderiv h.contDiff (T.circle_contDiff j)]
  have hqA : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (T.arc i t, deriv (T.arc i) t) ∈ T.toTangleB.orientedCarrier :=
    fun i t ht => Or.inl ⟨i, t, ht, 1, one_pos, by rw [one_smul]⟩
  have hqC : ∀ j t, (T.circle j t, deriv (T.circle j) t) ∈ T.toTangleB.orientedCarrier :=
    fun j t => Or.inr ⟨j, t, 1, one_pos, by rw [one_smul]⟩
  have hntA : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ {u : ℝ × ℝ × ℝ}, u ≠ 0 → u.2.2 = 0 →
      (C (T.arc i t) ∉ closedWindow n → u = (0, -1, 0)) →
      ∀ x : ℝ, u ≠ x • deriv (S.arc i) t := fun i t ht u hu hu2 ho x => by
    rw [hA]
    exact h.ne_smul_fderiv (hqA i t ht)
      (fun x => hb.1 i t ht ▸ T.arcFrame_not_tangent i t ht x) hu hu2 ho x
  have hntC : ∀ j t, ∀ {u : ℝ × ℝ × ℝ}, u ≠ 0 → u.2.2 = 0 →
      (C (T.circle j t) ∉ closedWindow n → u = (0, -1, 0)) →
      ∀ x : ℝ, u ≠ x • deriv (S.circle j) t := fun j t u hu hu2 ho x => by
    rw [hC]
    exact h.ne_smul_fderiv (hqC j t)
      (fun x => hb.2 j t ▸ T.circleFrame_not_tangent j t x) hu hu2 ho x
  have hbb : ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) ≠ 0 := by simp
  let B : FramedTangleB a c :=
    { S.toTangleB with
      arcFrame := fun _ _ => (0, -1, 0)
      circleFrame := fun _ _ => (0, -1, 0)
      arcFrame_not_tangent := fun i t ht => hntA i t ht hbb rfl fun _ => rfl
      arcFrame_zero := fun _ => rfl
      arcFrame_one := fun _ => rfl
      arcFrame_contDiff := fun _ => contDiff_const
      circleFrame_not_tangent := fun j t => hntC j t hbb rfl fun _ => rfl
      circleFrame_periodic := fun _ _ => rfl
      circleFrame_contDiff := fun _ => contDiff_const }
  have hCz : ∀ q : ℝ × ℝ × ℝ, (q.2.2 < ζ - η / 4 ∨ ζ + 2 * (η / 4) < q.2.2) →
      C q ∉ closedWindow n := fun q hq hm => by
    have h2 : (q.2.2 - ζ) / (η / 4) ∈ Icc (-1 : ℝ) 2 := by simpa [C, chartCoord] using hm.2.2
    rw [mem_Icc, le_div_iff₀ hδ, div_le_iff₀ hδ] at h2
    rcases hq with hq | hq <;> linarith [h2.1, h2.2]
  have hendC : ∀ e : Fin a × Bool, C (T.endPoint e) ∉ closedWindow n := fun e => by
    refine hCz _ ?_
    rcases (T.toTangleB.endPoint_mem_endLines e).2.2.2 with hz | hz
    · exact Or.inl (by rw [hz]; linarith)
    · exact Or.inr (by rw [hz]; linarith)
  have hend : ∀ e : Fin a × Bool, S.endPoint e = T.endPoint e := fun e =>
    (h.arc_eq e.1 _).trans (h.fderiv_out (hendC e)).1
  have hBv : B.toTangleB.HasVerticalEnds := fun i => by
    obtain ⟨e, he, hev⟩ := hv i
    have key : ∀ b : Bool, ∀ᶠ t in 𝓝 (if b then (1 : ℝ) else 0),
        C (T.arc i t) ∉ closedWindow n := fun b =>
      ((contDiff_chartCoord.continuous.comp (T.arc_contDiff i).continuous).tendsto _
        ((isClosed_closedWindow n).isOpen_compl.mem_nhds (hendC (i, b))))
    obtain ⟨d₀, hd₀, h₀⟩ := Metric.eventually_nhds_iff.1 (key false)
    obtain ⟨d₁, hd₁, h₁'⟩ := Metric.eventually_nhds_iff.1 (key true)
    refine ⟨min e (min (d₀ / 2) (d₁ / 2)), lt_min he (lt_min (half_pos hd₀) (half_pos hd₁)),
      fun t ht => ?_⟩
    have hle := min_le_left e (min (d₀ / 2) (d₁ / 2))
    have hle₀ := (min_le_right e (min (d₀ / 2) (d₁ / 2))).trans (min_le_left _ _)
    have hle₁ := (min_le_right e (min (d₀ / 2) (d₁ / 2))).trans (min_le_right _ _)
    have hev' := hev t (ht.imp (fun h => ⟨h.1, h.2.trans hle⟩)
      fun h => ⟨by linarith [h.1], h.2⟩)
    have ho : C (T.arc i t) ∉ closedWindow n := by
      rcases ht with ht | ht
      · exact h₀ (by simp [abs_lt]; constructor <;> linarith [ht.1, ht.2])
      · exact h₁' (by simp [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    show (deriv (S.arc i) t).1 = 0 ∧ (deriv (S.arc i) t).2.1 = 0
    rw [hA, (h.fderiv_out ho).2]
    exact hev'
  have hBbot : B.botWord = T.botWord := by
    have he : B.toTangleB.endPoint = T.toTangleB.endPoint := funext hend
    simp only [TangleB.botWord, TangleB.faceWord, TangleB.endSign, TangleB.IsTopEnd, he]
    rw [show B.height = T.height from hh]
    congr!
  refine ⟨B, ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩, hBv, rfl, hBbot, ?_, fun hτ => ?_⟩
  · obtain ⟨k₁, k₂⟩ := isWordIn_outside_band hn hε hε2 hεW h.lines hη hηζ hηH h₁ h₂
    have hkeep : ∀ {z₀ z₁ : ℝ} {u : List (Slab RibbonCat.sig)}, 0 ≤ z₀ → z₁ ≤ T.height →
        (z₁ ≤ ζ - η / 4 ∨ ζ + 2 * (η / 4) ≤ z₀) →
        T.toTangleB.IsWordIn 0 T.width z₀ z₁ [] u →
        S.toTangleB.IsWordIn 0 T.width z₀ z₁ [] u := fun {z₀ z₁ u} h0 h1 hz hu => by
      have := IsWordIn.of_orientedCarrier (S := S.toTangleB) (d := 0) hu h0 h1 fun p v p0 p1 => by
        rw [show p + ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = p from add_zero p]
        exact (h.orientedCarrier_iff (q := (p, v)) (hz.imp p1.trans fun h => h.trans p0)).symm
      simpa using this
    have hmid := h.hasBandStrands.isWordIn hn hε hε2 (hw ▸ hεW) hδ
    rw [hw] at hmid
    show S.toTangleB.IsWordIn 0 S.width 0 S.height [] _
    rw [hw, hh]
    exact IsWordIn.append (by linarith) (by linarith)
      (IsWordIn.append (by linarith) (by linarith)
        (hkeep le_rfl (by linarith) (Or.inl le_rfl) k₁) hmid)
      (hkeep (by linarith) le_rfl (Or.inr le_rfl) k₂)
  · obtain ⟨E', hE', hEout', hEline'⟩ := exists_windowTurn (a := ε * ((l.length : ℝ) + 1))
      (ζ := ζ) hε hδ (fun p => (hθ p).1) (fun p => (hθ p).2.1) fun p => (hθ p).2.2
    have hE1 : ∀ q ∈ T.toTangleB.orientedCarrier, E' 1 q.1 = E q.1 := fun q hq => by
      rcases h.cases hq with ⟨p, z, k, e, -⟩ | ho
      · rw [e, hEline' 1 p z, hEline p z, one_mul]
      · have ho' : C q.1 ∉ window n := fun hm => ho (window_subset_closedWindow n hm)
        rw [hEout' 1 (Or.inl rfl) _ ho', hEout _ ho']
    have hE0 : ∀ q ∈ T.toTangleB.orientedCarrier, E' 0 q.1 = 0 := fun q hq => by
      rcases h.cases hq with ⟨p, z, k, e, -⟩ | ho
      · rw [e, hEline' 0 p z, zero_mul, Real.sin_zero, Real.cos_zero, sub_self]
        rfl
      · exact hEout' 0 (Or.inr hτ) _ fun hm => ho (window_subset_closedWindow n hm)
    have hu : ∀ (s : ℝ), ∀ q ∈ T.toTangleB.orientedCarrier,
        ((0, -1, 0) + E' s q.1 : ℝ × ℝ × ℝ) ≠ 0 ∧
          ((0, -1, 0) + E' s q.1 : ℝ × ℝ × ℝ).2.2 = 0 ∧
          (C q.1 ∉ closedWindow n → (0, -1, 0) + E' s q.1 = ((0 : ℝ), (-1 : ℝ), (0 : ℝ))) := by
      intro s q hq
      rcases h.cases hq with ⟨p, z, k, e, -⟩ | ho
      · have ev : ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + E' s q.1 =
            (Real.sin (s * θ p z), -Real.cos (s * θ p z), 0) := by
          rw [e, hEline']
          simp [sub_eq_add_neg]
        rw [ev]
        refine ⟨fun h0 => ?_, rfl, fun ho => ?_⟩
        · simp at h0
          have := Real.sin_sq_add_cos_sq (s * θ p z)
          rw [h0.1, h0.2] at this
          norm_num at this
        · rw [← ev, hEout' s (Or.inr hτ) _ fun hm => ho (window_subset_closedWindow n hm),
            add_zero]
      · rw [hEout' s (Or.inr hτ) _ fun hm => ho (window_subset_closedWindow n hm), add_zero]
        exact ⟨hbb, rfl, fun _ => rfl⟩
    have hends : ∀ (s : ℝ) (e : Fin a × Bool), E' s (T.endPoint e) = 0 := fun s e =>
      hEout' s (Or.inr hτ) _ fun hm => hendC e (window_subset_closedWindow n hm)
    have hd : ∀ (γ : ℝ → ℝ × ℝ × ℝ), ContDiff ℝ ∞ γ →
        ContDiff ℝ ∞ fun x : ℝ × ℝ => (0, -1, 0) + E' (1 - smoothTransition x.1) (γ x.2) :=
      fun γ hγ => contDiff_const.add (hE'.comp ((contDiff_const.sub
        (smoothTransition.contDiff.comp contDiff_fst)).prodMk (hγ.comp contDiff_snd)))
    let F : ℝ → FramedTangleB a c := fun s =>
      { S.toTangleB with
        arcFrame := fun i t => (0, -1, 0) + E' (1 - smoothTransition s) (T.arc i t)
        circleFrame := fun j t => (0, -1, 0) + E' (1 - smoothTransition s) (T.circle j t)
        arcFrame_not_tangent := fun i t ht => hntA i t ht (hu _ _ (hqA i t ht)).1
          (hu _ _ (hqA i t ht)).2.1 (hu _ _ (hqA i t ht)).2.2
        arcFrame_zero := fun i => by
          rw [show T.arc i 0 = T.endPoint (i, false) from rfl, hends, add_zero]
        arcFrame_one := fun i => by
          rw [show T.arc i 1 = T.endPoint (i, true) from rfl, hends, add_zero]
        arcFrame_contDiff := fun i =>
          (hd _ (T.arc_contDiff i)).comp (contDiff_const.prodMk contDiff_id)
        circleFrame_not_tangent := fun j t => hntC j t (hu _ _ (hqC j t)).1
          (hu _ _ (hqC j t)).2.1 (hu _ _ (hqC j t)).2.2
        circleFrame_periodic := fun j t => by
          show _ + E' _ (T.circle j (t + 1)) = _
          rw [T.circle_periodic j t]
        circleFrame_contDiff := fun j =>
          (hd _ (T.circle_contDiff j)).comp (contDiff_const.prodMk contDiff_id) }
    refine ⟨F, ⟨TangleB.isSmoothFamily_const S.toTangleB, fun i => hd _ (T.arc_contDiff i),
      fun j => hd _ (T.circle_contDiff j)⟩, TangleB.hasFixedEnds_const S.toTangleB,
      FramedTangleB.isReparam_of_eqOn rfl rfl (fun _ _ _ => rfl) (fun _ _ => rfl)
        (fun i t ht => ?_) fun j t => ?_,
      FramedTangleB.isReparam_of_eqOn rfl rfl (fun _ _ _ => rfl) (fun _ _ => rfl)
        (fun i t ht => ?_) fun j t => ?_⟩
    · show (0, -1, 0) + E' (1 - smoothTransition 0) (T.arc i t) = S.arcFrame i t
      rw [smoothTransition.zero, sub_zero, hE1 _ (hqA i t ht), hframe.1, hb.1 i t ht]
    · show (0, -1, 0) + E' (1 - smoothTransition 0) (T.circle j t) = S.circleFrame j t
      rw [smoothTransition.zero, sub_zero, hE1 _ (hqC j t), hframe.2, hb.2 j t]
    · show ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) = (0, -1, 0) + E' (1 - smoothTransition 1) (T.arc i t)
      rw [smoothTransition.one, sub_self, hE0 _ (hqA i t ht), add_zero]
    · show ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) = (0, -1, 0) + E' (1 - smoothTransition 1) (T.circle j t)
      rw [smoothTransition.one, sub_self, hE0 _ (hqC j t), add_zero]

end FiniteTypeFoundations

end
