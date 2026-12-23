/-
The loops of the swept surface form a basis of its first homology.
-/
import Canon.Bridge.Proofs.Knot.LiscaChessboard.Disc
import Canon.Bridge.Proofs.Knot.LiscaChessboard.Loop
import Canon.Lemmas.NormalSurfaces.SeifertClass.CrosscapLoops
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv

/-!
# The swept surface as a disc with bands

The swept surface is its disc part with one band for every interval between saddles, the middle
of the turned strip.  So its fundamental group is free on the bands, and the core loop of an
interval passes through its band alone, once and upwards.

## Main results

* `Knot.SliceRibbon.Lisca.Chessboard.surface_eq_union_bands`
* `Knot.SliceRibbon.Lisca.Chessboard.exists_coreLoop_basis`: the surface is connected and the
  core loops represent a basis of its abelianised fundamental group.
-/

open scoped ContDiff Topology unitInterval
open Set Real MulOpposite
open Canon.PlatModel (twistTurn bandCentre)
open NormalSurfaces.SeifertClass.Crosscap (segmentPath segmentPath_apply value_segmentPath_comp
  value_segmentPath_mul representsLoop_value)

noncomputable section

namespace Knot.SliceRibbon.Lisca.Chessboard

variable {n : ℕ} {c : Fin n → ℤ}

/-! ### Points between two saddles in the coordinates of the side -/

theorem exists_sidePoint (h : Bool) (p : EuclideanSpace ℝ (Fin 3)) :
    ∃ q, p = sidePoint h q (p 2) := by
  refine ⟨if h then (-p 1, p 0) else (p 0, p 1), ?_⟩
  ext j
  cases h <;> fin_cases j <;> simp [sidePoint, bandCoord]

theorem sidePoint_inj {h : Bool} {q q' : ℝ × ℝ} {u u' : ℝ}
    (e : sidePoint h q u = sidePoint h q' u') : q = q' ∧ u = u' := by
  have e2 : u = u' := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e
  have e01 : bandCoord h q = bandCoord h q' := by
    rw [← sidePoint_coords h q u, e, sidePoint_coords]
  refine ⟨?_, e2⟩
  cases h <;> simp only [bandCoord, Bool.false_eq_true, if_false, if_true] at e01
  · exact e01
  · obtain ⟨e0, e1⟩ := Prod.ext_iff.1 e01
    exact Prod.ext (neg_injective e1) e0

theorem bandMap_sidePoint (i : ℕ) (q : ℝ × ℝ) (u : ℝ) :
    bandMap n c i (sidePoint (bandSide n i) q u) =
      sidePoint (bandSide n i) (twistTurn (1, 0) (bandTurn c i u) q) u := by
  rw [sidePoint, sidePoint, ← twistTurn_bandCoord]
  rfl

/-- The turns fix the strip that is not turned. -/
theorem twistTurn_left (θ b : ℝ) : twistTurn (1, 0) θ (-1, b) = (-1, b) := by
  have : Canon.PlatModel.twistCutoff ((-1 - 1) ^ 2 + b ^ 2) = 0 :=
    smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by norm_num))
  simp [twistTurn, this]

/-- The turned strip is turned rigidly. -/
theorem twistTurn_right (θ : ℝ) {b : ℝ} (hb : b ^ 2 ≤ 1) :
    twistTurn (1, 0) θ (1, b) = (1 - sin θ * b, cos θ * b) := by
  have : Canon.PlatModel.twistCutoff (b ^ 2) = 1 :=
    smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)
  simp [twistTurn, this]
  ring

theorem mem_offMiddle_of_slab {i : ℕ} {u : ℝ} (hu : u ∈ Set.Icc (i : ℝ) (i + 1))
    (h : u - i ∉ Ioo (1 / 3 : ℝ) (2 / 3)) : u ∈ offMiddle n := fun j _ hm => by
  rcases Nat.lt_trichotomy j i with h' | rfl | h'
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h'
    linarith [hm.2, hu.1]
  · exact h ⟨by linarith [hm.1], by linarith [hm.2]⟩
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h'
    linarith [hm.1, hu.2]

/-- In the middle between two saddles the disc part is the left strip and its ends. -/
theorem sidePoint_mem_discPart_iff {i : ℕ} (hi : i < n) (q : ℝ × ℝ) {u : ℝ}
    (hu : u ∈ Set.Icc ((i : ℝ) + 1 / 3) (i + 2 / 3)) :
    sidePoint (bandSide n i) q u ∈ discPart n ↔
      q.1 ^ 2 = 1 ∧ q.2 ^ 2 ≤ 1 ∧ (u = i + 1 / 3 ∨ u = i + 2 / 3 ∨ q.1 = -1) := by
  have hu' : u ∈ Set.Icc (i : ℝ) (i + 1) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨hl, hr⟩ := level_rim_sidePoint hi q hu'
  have hD : slabValue (u - i) = 1 := by
    rw [slabValue, step_of_ge (by linarith [hu.1]), step_of_ge (by linarith [hu.2]), one_mul]
  have hpat : pattern n u = sideValue (bandSide n i) := by
    rw [pattern_slab hi hu', hD, mul_one]
  have hleft : leftness n (sidePoint (bandSide n i) q u) = q.1 := by
    rw [leftness, sidePoint_apply_two, spineX, spineY, hpat]
    cases bandSide n i <;> simp [sidePoint, bandCoord, sideValue] <;> norm_num
  have hstd : sidePoint (bandSide n i) q u ∈ standardSurface n ↔ q.1 ^ 2 = 1 ∧ q.2 ^ 2 ≤ 1 := by
    show level n _ = 0 ∧ rim n _ ≤ 0 ↔ _
    rw [hl, hr, hD, mul_eq_zero, or_iff_right (sideValue_ne_zero _)]
    simp only [levelAt]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hoff : u ∈ offMiddle n ↔ u = i + 1 / 3 ∨ u = i + 2 / 3 := by
    constructor
    · intro h
      by_contra hne
      rw [not_or] at hne
      exact h i hi ⟨lt_of_le_of_ne hu.1 (Ne.symm hne.1), lt_of_le_of_ne hu.2 hne.2⟩
    · rintro (rfl | rfl) <;> refine mem_offMiddle_of_slab hu' fun h => ?_ <;>
        simp at h
  show sidePoint (bandSide n i) q u ∈ standardSurface n ∧ _ ↔ _
  rw [hstd, Set.mem_ofPred_eq, sidePoint_apply_two, hoff, hleft, and_assoc, or_assoc]
  refine and_congr_right fun h1 => and_congr_right fun _ => or_congr_right <| or_congr_right ?_
  rcases sq_eq_one_iff.1 h1 with e | e <;> norm_num [e]

/-- A point of the standard surface between two saddles lies on one of the two strips. -/
theorem exists_strip {i : ℕ} (hi : i < n) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ standardSurface n)
    (hu : p 2 ∈ Set.Icc ((i : ℝ) + 1 / 3) (i + 2 / 3)) :
    ∃ a b, (a = 1 ∨ a = -1) ∧ b ^ 2 ≤ 1 ∧ p = sidePoint (bandSide n i) (a, b) (p 2) := by
  obtain ⟨⟨a, b⟩, he⟩ := exists_sidePoint (bandSide n i) p
  obtain ⟨hl, hr⟩ := level_rim_sidePoint hi (a, b) (u := p 2)
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [← he] at hl hr
  rw [hp.1, slabValue, step_of_ge (by linarith [hu.1]), step_of_ge (by linarith [hu.2]),
    one_mul, eq_comm, mul_eq_zero, or_iff_right (sideValue_ne_zero _), levelAt] at hl
  have hr' := hp.2
  rw [hr] at hr'
  simp only at hl hr'
  exact ⟨a, b, sq_eq_one_iff.1 (by linarith), by linarith, he⟩

/-! ### The bands -/

/-- The middle of the turned strip between the saddles `i` and `i + 1`. -/
def band (n : ℕ) (c : Fin n → ℤ) (i : Fin n) : C(I × I, (EuclideanSpace ℝ (Fin 3))) where
  toFun p := bandMap n c i
    (sidePoint (bandSide n i) (1, 2 * (p.1 : ℝ) - 1) (i + (1 + (p.2 : ℝ)) / 3))
  continuous_toFun := by
    refine (bandMap n c i).continuous.comp ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j => ?_))
    cases hb : bandSide n i <;> fin_cases j <;> simp [bandCoord] <;> fun_prop

theorem band_apply (i : Fin n) (p : I × I) :
    band n c i p = sidePoint (bandSide n i)
      (twistTurn (1, 0) (bandTurn c i (i + (1 + (p.2 : ℝ)) / 3)) (1, 2 * (p.1 : ℝ) - 1))
      (i + (1 + (p.2 : ℝ)) / 3) :=
  bandMap_sidePoint _ _ _

theorem band_height_mem (i : Fin n) (t : I) :
    (i : ℝ) + (1 + (t : ℝ)) / 3 ∈ Set.Icc ((i : ℝ) + 1 / 3) (i + 2 / 3) :=
  ⟨by linarith [t.2.1], by linarith [t.2.2]⟩

theorem band_injective (i : Fin n) : Function.Injective (band n c i) := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ e
  obtain ⟨e1, e2⟩ := sidePoint_inj ((bandMap n c i).injective e)
  have := (Prod.ext_iff.1 e1).2
  exact Prod.ext (Subtype.ext (by linarith)) (Subtype.ext (by linarith))

theorem band_disjoint (i j : Fin n) (h : i ≠ j) :
    Disjoint (range (band n c i)) (range (band n c j)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨p', e⟩
  have e' := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) e
  simp only [band_apply, sidePoint_apply_two] at e'
  have := band_height_mem i p.2
  have := band_height_mem j p'.2
  rcases lt_or_gt_of_ne h with h' | h'
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast Fin.lt_def.1 h'
    linarith [(band_height_mem i p.2).2, (band_height_mem j p'.2).1]
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast Fin.lt_def.1 h'
    linarith [(band_height_mem i p.2).1, (band_height_mem j p'.2).2]

/-- A band meets the disc part in its two ends. -/
theorem band_mem_discPart_iff (i : Fin n) (p : I × I) :
    band n c i p ∈ discPart n ↔ p.2 = 0 ∨ p.2 = 1 := by
  obtain ⟨s, t⟩ := p
  have hb : (2 * (s : ℝ) - 1) ^ 2 ≤ 1 := by nlinarith [s.2.1, s.2.2]
  rw [band_apply, sidePoint_mem_discPart_iff i.2 _ (band_height_mem i t),
    twistTurn_right _ hb]
  constructor
  · rintro ⟨-, -, h | h | h⟩
    · exact Or.inl (Subtype.ext (by simp only [Icc.coe_zero]; linarith))
    · exact Or.inr (Subtype.ext (by simp only [Icc.coe_one]; linarith))
    · simp only at h
      nlinarith [abs_le.1 (abs_sin_le_one (bandTurn c i ((i : ℝ) + (1 + (t : ℝ)) / 3))),
        s.2.1, s.2.2]
  · intro h
    have hph : ∃ k : ℤ, bandTurn c i ((i : ℝ) + (1 + (t : ℝ)) / 3) = k * π := by
      rcases h with rfl | rfl
      · exact ⟨0, by rw [bandTurn, phase_of_le (by simp), mul_zero]; simp⟩
      · exact ⟨turns c i, by rw [bandTurn, phase_of_ge (by norm_num), mul_one]⟩
    obtain ⟨k, hk⟩ := hph
    have hcos : cos (k * π) ^ 2 ≤ 1 := cos_sq_le_one _
    simp only [hk, sin_int_mul_pi, zero_mul, sub_zero, one_pow, true_and]
    refine ⟨by nlinarith, ?_⟩
    rcases h with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (by norm_num))

/-- **The surface is its disc part with the bands.** -/
theorem surface_eq_union_bands (n : ℕ) (c : Fin n → ℤ) :
    surface n c = discPart n ∪ ⋃ i, range (band n c i) := by
  refine Subset.antisymm (fun p hp => ?_) (union_subset (fun p hp => ?_) ?_)
  · by_cases hoff : p 2 ∈ offMiddle n
    · exact Or.inl ⟨(mem_surface_iff_of_notMem hoff).1.1 hp, Or.inl hoff⟩
    simp only [offMiddle, Set.mem_ofPred_eq, not_forall, not_not] at hoff
    obtain ⟨i, hi, hm⟩ := hoff
    obtain ⟨p', hp', e⟩ := (mem_surface_iff_of_slab
      ⟨by linarith [hm.1], by linarith [hm.2]⟩).1.1 hp
    have h2 : p' 2 = p 2 := by rw [← e, bandMap_apply_two]
    have hI : p' 2 ∈ Set.Icc ((i : ℝ) + 1 / 3) (i + 2 / 3) := h2 ▸ Ioo_subset_Icc_self hm
    obtain ⟨a, b, ha, hb, e'⟩ := exists_strip hi hp' hI
    rcases ha with rfl | rfl
    · refine Or.inr (mem_iUnion.2 ⟨⟨i, hi⟩, (⟨(b + 1) / 2, ?_, ?_⟩, ⟨3 * (p' 2 - i) - 1, ?_, ?_⟩),
        ?_⟩) <;> try nlinarith [hI.1, hI.2, sq_nonneg (b - 1), sq_nonneg (b + 1)]
      rw [← e]
      conv_rhs => rw [e']
      show bandMap n c i (sidePoint _ _ _) = _
      congr 2 <;> push_cast <;> ring_nf
    · refine Or.inl ?_
      rw [← e, e', bandMap_sidePoint, twistTurn_left,
        sidePoint_mem_discPart_iff hi _ hI]
      exact ⟨by norm_num, hb, Or.inr (Or.inr rfl)⟩
  · obtain ⟨hstd, hC⟩ := hp
    by_cases hoff : p 2 ∈ offMiddle n
    · exact (mem_surface_iff_of_notMem hoff).1.2 hstd
    have hoff' := hoff
    simp only [offMiddle, Set.mem_ofPred_eq, not_forall, not_not] at hoff
    obtain ⟨i, hi, hm⟩ := hoff
    obtain ⟨a, b, -, -, e⟩ := exists_strip hi hstd (Ioo_subset_Icc_self hm)
    have hp' : p ∈ discPart n := ⟨hstd, hC⟩
    rw [e] at hp' ⊢
    obtain ⟨-, -, h | h | h⟩ :=
      (sidePoint_mem_discPart_iff hi _ (Ioo_subset_Icc_self hm)).1 hp'
    · linarith [hm.1]
    · linarith [hm.2]
    · simp only at h
      subst h
      rw [sidePoint_mem_surface_iff_of_fixed ⟨by linarith [hm.1], by linarith [hm.2]⟩
        fun θ => twistTurn_left θ b, ← e]
      exact hstd
  · refine iUnion_subset fun i => ?_
    rintro _ ⟨⟨s, t⟩, rfl⟩
    have hu := band_height_mem i t
    refine (mem_surface_iff_of_slab ⟨?_, ?_⟩).1.2 ⟨_, ?_, rfl⟩
    · simp only [band_apply, sidePoint_apply_two]
      linarith [hu.1]
    · simp only [band_apply, sidePoint_apply_two]
      linarith [hu.2]
    · obtain ⟨hl, hr⟩ := level_rim_sidePoint i.2 (1, 2 * (s : ℝ) - 1)
        (u := (i : ℝ) + (1 + (t : ℝ)) / 3) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      refine ⟨?_, ?_⟩
      · rw [hl, slabValue, step_of_ge (by linarith [hu.1]), step_of_ge (by linarith [hu.2])]
        simp [levelAt]
      · rw [hr]
        nlinarith [s.2.1, s.2.2]

/-! ### The core loops -/

/-- The parts of a loop outside its band lie in the disc part. -/
theorem loopPoint_mem_discPart {i : ℕ} (hi : i < n) {t : ℝ}
    (h : loopPlace t ∉ Ioo (1 / 3 : ℝ) (2 / 3) ∨ sin t ≤ 0) :
    loopPoint n i t ∈ discPart n := by
  obtain ⟨hl, hr⟩ := loopPoint_mem_standard hi t
  have hm := loopPlace_mem t
  by_cases h' : loopPlace t ∈ Ioo (1 / 3 : ℝ) (2 / 3)
  · have hs : sin t ≤ 0 := h.resolve_left (not_not.2 h')
    have hx : loopX t = -1 := by
      rcases sq_eq_one_iff.1
        (loopX_sq_middle (t := t) ⟨by linarith [h'.1], by linarith [h'.2]⟩) with e | e
      · linarith [loopX_nonpos hs]
      · exact e
    rw [loopPoint, sidePoint_mem_discPart_iff hi _ ⟨by linarith [h'.1], by linarith [h'.2]⟩, hx]
    norm_num
  · refine ⟨⟨hl, hr.le⟩, Or.inl ?_⟩
    refine mem_offMiddle_of_slab (i := i) ?_ ?_
    · simp only [loopPoint, sidePoint_apply_two]
      exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    · simpa [loopPoint] using h'

/-- A multiplicative value of paths that counts the bands takes the generator on a core loop. -/
theorem value_coreLoop {S : Set (EuclideanSpace ℝ (Fin 3))}
    {Ψ : ∀ a b : S, Path a b → (FreeGroup (Fin n))ᵐᵒᵖ}
    (hmul : ∀ {a b d : S} (p : Path a b) (r : Path b d),
      Ψ _ _ (p.trans r) = Ψ _ _ p * Ψ _ _ r)
    (hhom : ∀ {a b : S} (p r : Path a b), p.Homotopic r → Ψ _ _ p = Ψ _ _ r)
    (hC : ∀ {a b : S} (p : Path a b),
      (∀ t, (p t : EuclideanSpace ℝ (Fin 3)) ∈ discPart n) → Ψ _ _ p = 1)
    (hband : ∀ (i : Fin n) (s : I) {a b : S} (p : Path a b),
      (∀ t, (p t : EuclideanSpace ℝ (Fin 3)) = band n c i (s, t)) → Ψ _ _ p = op (FreeGroup.of i))
    (hS : ∀ i, range (band n c i) ⊆ S) (i : Fin n) (l : C(Circle, S))
    (hl : ∀ t, (l (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = loopPoint n i t) :
    Ψ _ _ (FundamentalGroup.circleLoop l) = op (FreeGroup.of i) := by
  set F : C(ℝ, S) := l.comp ⟨Circle.exp, Circle.exp.continuous⟩ with hF
  have hFv : ∀ t, (F t : EuclideanSpace ℝ (Fin 3)) = loopPoint n i t := fun t => hl t
  rw [VanKampen.congr_of_forall_eq Ψ (FundamentalGroup.circleLoop l) (segmentPath F 0 (2 * π))
    fun t => ?_]
  swap
  · rw [segmentPath_apply]
    show l _ = l _
    congr 2
    ring
  have hlo : (-1 : ℝ) ≤ 1 / 3 := by norm_num
  have hlo' : (-1 : ℝ) ≤ -(1 / 3) := by norm_num
  set t₁ := arccos (1 / 3) with ht₁
  set t₂ := arccos (-(1 / 3)) with ht₂
  have hc₁ : cos t₁ = 1 / 3 := cos_arccos hlo (by norm_num)
  have hc₂ : cos t₂ = -(1 / 3) := cos_arccos hlo' (by norm_num)
  have h1 : 0 ≤ t₁ := arccos_nonneg _
  have h12 : t₁ ≤ t₂ := arccos_le_arccos (by norm_num)
  have h2 : t₂ ≤ π := arccos_le_pi _
  rw [← value_segmentPath_mul Ψ hhom hmul F 0 t₂ (2 * π),
    ← value_segmentPath_mul Ψ hhom hmul F 0 t₁ t₂]
  have hin : ∀ x : I, ∀ a b : ℝ, a ≤ b → a + (x : ℝ) * (b - a) ∈ Set.Icc a b := fun x a b hab =>
    ⟨by nlinarith [x.2.1], by nlinarith [x.2.2]⟩
  have hA : Ψ _ _ (segmentPath F 0 t₁) = 1 := hC _ fun x => by
    rw [segmentPath_apply, hFv]
    have hx := hin x 0 t₁ h1
    refine loopPoint_mem_discPart i.2 (Or.inl fun h => ?_)
    have : cos t₁ ≤ cos (0 + (x : ℝ) * (t₁ - 0)) :=
      cos_le_cos_of_nonneg_of_le_pi hx.1 (by linarith) hx.2
    rw [loopPlace] at h
    linarith [h.1]
  have hB : Ψ _ _ (segmentPath F t₂ (2 * π)) = 1 := hC _ fun x => by
    rw [segmentPath_apply, hFv]
    have hx := hin x t₂ (2 * π) (by linarith)
    set t := t₂ + (x : ℝ) * (2 * π - t₂)
    refine loopPoint_mem_discPart i.2 ?_
    rcases le_or_gt t π with ht | ht
    · refine Or.inl fun h => ?_
      have : cos t ≤ cos t₂ := cos_le_cos_of_nonneg_of_le_pi (by linarith) ht hx.1
      rw [loopPlace] at h
      linarith [h.2]
    · refine Or.inr ?_
      rw [← sin_sub_two_pi]
      exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hx.2]) (by linarith)
  let G : C(ℝ, S) := ⟨fun τ => ⟨band n c i (⟨1 / 2, by norm_num, by norm_num⟩,
      projIcc 0 1 zero_le_one τ), hS i (mem_range_self _)⟩,
    ((band n c i).continuous.comp (by fun_prop)).subtype_mk _⟩
  let φ : C(ℝ, ℝ) := ⟨fun t => 3 * loopPlace t - 1, by unfold loopPlace; fun_prop⟩
  have hM : Ψ _ _ (segmentPath F t₁ t₂) = op (FreeGroup.of i) := by
    rw [value_segmentPath_comp Ψ hhom F G φ (a := t₁) (b := t₂) fun t ht => ?_]
    · refine hband i ⟨1 / 2, by norm_num, by norm_num⟩ _ fun x => ?_
      rw [segmentPath_apply]
      have e1 : φ t₁ = 0 := by
        show 3 * loopPlace t₁ - 1 = 0
        rw [loopPlace, hc₁]; norm_num
      have e2 : φ t₂ = 1 := by
        show 3 * loopPlace t₂ - 1 = 1
        rw [loopPlace, hc₂]; norm_num
      rw [e1, e2]
      show band n c i (_, projIcc 0 1 zero_le_one _) = _
      rw [zero_add, sub_zero, mul_one, projIcc_val]
    · rw [uIcc_of_le h12] at ht
      have ha : cos t ≤ cos t₁ := cos_le_cos_of_nonneg_of_le_pi h1 (by linarith [ht.2]) ht.1
      have hb : cos t₂ ≤ cos t := cos_le_cos_of_nonneg_of_le_pi (by linarith [ht.1]) h2 ht.2
      have hpl : loopPlace t ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) := by
        rw [loopPlace]
        constructor <;> linarith
      apply Subtype.ext
      rw [hFv]
      show _ = band n c i (_, projIcc 0 1 zero_le_one (3 * loopPlace t - 1))
      rw [band_apply, projIcc_of_mem zero_le_one ⟨by linarith [hpl.1], by linarith [hpl.2]⟩]
      have hx : loopX t = 1 := by
        rcases sq_eq_one_iff.1
          (loopX_sq_middle (t := t) ⟨by linarith [hpl.1], by linarith [hpl.2]⟩) with e | e
        · exact e
        · linarith [loopX_nonneg (t := t) (sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
            (by linarith [ht.2]))]
      simp only [loopPoint, hx, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num,
        twistTurn_loopX _ (Or.inl rfl)]
      ring_nf
  rw [hA, hM, hB, one_mul, mul_one]

/-- **The core loops give a basis.** -/
theorem exists_coreLoop_basis (n : ℕ) (c : Fin n → ℤ) :
    IsConnected (surface n c) ∧ ∃ (x₀ : surface n c) (g : Fin n → FundamentalGroup (surface n c) x₀)
      (v : Module.Basis (Fin n) ℤ (Additive (Abelianization (FundamentalGroup (surface n c) x₀)))),
      (∀ i, FundamentalGroup.RepresentsLoop (g i) (coreLoop n c i)) ∧
        ∀ i, v i = Additive.ofMul (Abelianization.of (g i)) := by
  suffices h : ∀ (S : Set (EuclideanSpace ℝ (Fin 3))), S = discPart n ∪ ⋃ i, range (band n c i) →
      ∀ (l : Fin n → C(Circle, S)),
      (∀ i t, (l i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = loopPoint n i t) →
      IsConnected S ∧ ∃ (x₀ : S) (g : Fin n → FundamentalGroup S x₀)
        (v : Module.Basis (Fin n) ℤ (Additive (Abelianization (FundamentalGroup S x₀)))),
        (∀ i, FundamentalGroup.RepresentsLoop (g i) (l i)) ∧
          ∀ i, v i = Additive.ofMul (Abelianization.of (g i)) from
    h _ (surface_eq_union_bands n c) (coreLoop n c) fun i t => coreLoop_exp i t
  intro S hS l hl
  subst hS
  have hCsc := isSimplyConnected_discPart n
  obtain ⟨a₀, ha₀⟩ := hCsc.isPathConnected.nonempty
  have hqC : ∀ i, range (band n c i) ∩ discPart n = band n c i '' {p | p.2 = 0 ∨ p.2 = 1} :=
    fun i => by
    ext x
    constructor
    · rintro ⟨⟨p, rfl⟩, hp⟩
      exact ⟨p, (band_mem_discPart_iff i p).1 hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, rfl⟩, (band_mem_discPart_iff i p).2 hp⟩
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  have hpc : IsPathConnected (discPart n ∪ ⋃ i, range (band n c i)) := by
    refine ⟨a₀, Or.inl ha₀, fun {x} hx => ?_⟩
    rcases hx with hx | hx
    · exact (hCsc.isPathConnected.joinedIn _ ha₀ x hx).mono subset_union_left
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact (((hCsc.isPathConnected.union (isPathConnected_range (band n c i).continuous)
        ⟨band n c i (0, 0), (band_mem_discPart_iff i _).2 (Or.inl rfl), mem_range_self _⟩).joinedIn
          _ (Or.inl ha₀) x (Or.inr hi))).mono
          (union_subset_union_right _ (subset_iUnion (fun i => range (band n c i)) i))
  have := isPathConnected_iff_pathConnectedSpace.1 hpc
  obtain ⟨ψ, Ψ, hmul, hhom, hC, hband, hψ⟩ :=
    FundamentalGroup.exists_mulEquiv_freeGroup_of_disc_bands (isCompact_discPart n) hCsc
      (band n c) band_injective band_disjoint hqC ha₀
  let e : FreeAbelianGroup (Fin n) ≃+ Additive (Abelianization (FundamentalGroup
      ↥(discPart n ∪ ⋃ i, range (band n c i)) ⟨a₀, mem_union_left _ ha₀⟩)) :=
    MulEquiv.toAdditive ψ.symm.abelianizationCongr
  refine ⟨hpc.isConnected, _, fun i => ψ.symm (FreeGroup.of i),
    (FreeAbelianGroup.basis (Fin n)).map e.toIntLinearEquiv, fun i => ?_, fun i => ?_⟩
  · have h := representsLoop_value ψ hmul hhom hψ (l i)
    rwa [value_coreLoop hmul hhom hC hband
      (fun j => (subset_iUnion (fun j => range (band n c j)) j).trans subset_union_right) i (l i)
      (hl i), MulOpposite.unop_op] at h
  · rw [Module.Basis.map_apply]
    have e' : FreeAbelianGroup.basis (Fin n) i = FreeAbelianGroup.of i := by
      apply (FreeAbelianGroup.basis (Fin n)).repr.injective
      rw [Module.Basis.repr_self]
      simp [FreeAbelianGroup.basis]
    rw [e']
    rfl

end Knot.SliceRibbon.Lisca.Chessboard
