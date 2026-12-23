/-
Geometric braids that represent a braid: first properties and examples.
-/
import Canon.Braid.Representative
import Canon.Braid.Box
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.Braid.GeometricIsotopy
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Braid.Generators

/-!
# Geometric braids that represent a braid: properties and examples

* The geometric braid of a word represents the braid of the word
  (`Braid.isGeometricBraidOf_geometricBraid`).
* A braid that represents an element of the braid group lies in the box, meets its top and its
  bottom in the standard points and every level in `n` points
  (`Braid.IsGeometricBraidOf.subset_braidBox`, `Braid.IsGeometricBraidOf.mem_top_iff`,
  `Braid.IsGeometricBraidOf.mem_bottom_iff`, `Braid.IsGeometricBraidOf.ncard_level`).
* Braids on one strand that are not drawn from a word, and the margins of the box
  (`Braid.isGeometricBraidOf_one_swing_iff`, `Braid.swing_ne_geometricBraid`).
* On two strands a braid represents only one element of the braid group
  (`Braid.IsGeometricBraidOf.eq_of_two`), the geometric braid of a word exactly the braid of the
  word (`Braid.isGeometricBraidOf_two_iff`); so the full twist does not represent the trivial
  braid (`Braid.not_isGeometricBraidOf_one_fullTwist`).
-/

open scoped ContDiff

namespace Braid

variable {n : ℕ}

/-- The first member of a deformation that starts at the geometric braid of a word consists of
the strands of the word, run through within one unit of depth. -/
theorem strand_of_geometricBraid_eq {w : List (Fin (n - 1) × Bool)} {Γ : ℝ → Fin n → ℝ → ℂ}
    (hc : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 k p.2)
    (hends : ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ k, Γ v k 0 = (k.val : ℂ) ∧ Γ v k 1 = Γ 0 k 1)
    (hgeo : geometricBraid w = {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
      p = !₂[(Γ 0 k s).re, (Γ 0 k s).im, 1 - s]})
    (k : Fin n) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : Γ 0 k s = strand w k (w.length * s) :=
  eq_strand_of_geometricBraid_eq
    (fun j => (hc j).continuous.comp (continuous_const.prodMk continuous_id))
    (fun j => (hends 0 ⟨le_rfl, zero_le_one⟩ j).1) hgeo k hs.1 hs.2

/-- The geometric braid of a word is a geometric braid that represents the braid of the word. -/
theorem isGeometricBraidOf_geometricBraid (w : List (Fin (n - 1) × Bool)) :
    IsGeometricBraidOf (BraidGroup.mk n (FreeGroup.mk w)) (geometricBraid w) := by
  refine ⟨w, fun _ k s => strand w k (w.length * s), rfl, fun k => ?_,
    fun v _ k => ⟨?_, rfl⟩, fun v _ s _ => strand_injective w _, fun v _ s _ k => ?_, rfl, rfl⟩
  · exact (contDiff_strand w k).comp (contDiff_const.mul contDiff_snd)
  · show strand w k (w.length * 0) = _
    rw [mul_zero, strand_zero]
  · have h1 := strand_re_mem w k (w.length * s)
    have h2 := strand_abs_im_le w k (w.length * s)
    refine ⟨by linarith [h1.1], by linarith [h1.2], by linarith⟩

/-- The geometric braid of any word for the braid `b` represents `b`. -/
theorem isGeometricBraidOf_of_mk_eq {w : List (Fin (n - 1) × Bool)} {b : BraidGroup n}
    (h : BraidGroup.mk n (FreeGroup.mk w) = b) : IsGeometricBraidOf b (geometricBraid w) :=
  h ▸ isGeometricBraidOf_geometricBraid w

/-- A geometric braid lies in the standard box. -/
theorem IsGeometricBraidOf.subset_braidBox {b : BraidGroup n}
    {β : Set (EuclideanSpace ℝ (Fin 3))} (h : IsGeometricBraidOf b β) : β ⊆ braidBox n := by
  obtain ⟨w, Γ, -, -, -, -, hbox, -, rfl⟩ := h
  rintro p ⟨k, s, h0, h1, rfl⟩
  obtain ⟨h2, h3, h4⟩ := hbox 1 ⟨zero_le_one, le_rfl⟩ s ⟨h0, h1⟩ k
  rw [abs_lt] at h4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith

/-- There is no geometric braid without strands but the empty set. -/
theorem IsGeometricBraidOf.eq_empty_of_zero {b : BraidGroup 0}
    {β : Set (EuclideanSpace ℝ (Fin 3))} (h : IsGeometricBraidOf b β) : β = ∅ := by
  obtain ⟨w, Γ, -, -, -, -, -, -, rfl⟩ := h
  rw [Set.eq_empty_iff_forall_notMem]
  rintro p ⟨k, -⟩
  exact k.elim0

/-- The points of a geometric braid on the top plane are the `n` points `(k, 0, 1)`. -/
theorem IsGeometricBraidOf.mem_top_iff {b : BraidGroup n} {β : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsGeometricBraidOf b β) {p : EuclideanSpace ℝ (Fin 3)} :
    (p ∈ β ∧ p 2 = 1) ↔ ∃ k : Fin n, p = !₂[(k.val : ℝ), 0, 1] := by
  obtain ⟨w, Γ, -, -, hends, -, -, -, rfl⟩ := h
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  constructor
  · rintro ⟨⟨k, s, h0, h1', rfl⟩, h2⟩
    have hs : s = 0 := by
      have : (1 : ℝ) - s = 1 := by simpa using h2
      linarith
    subst hs
    exact ⟨k, by simp [(hends 1 h1 k).1]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨⟨k, 0, le_rfl, zero_le_one, by simp [(hends 1 h1 k).1]⟩, by simp⟩

/-- The points of a geometric braid on the bottom plane are the `n` points `(k, 0, 0)`. -/
theorem IsGeometricBraidOf.mem_bottom_iff {b : BraidGroup n}
    {β : Set (EuclideanSpace ℝ (Fin 3))} (h : IsGeometricBraidOf b β)
    {p : EuclideanSpace ℝ (Fin 3)} :
    (p ∈ β ∧ p 2 = 0) ↔ ∃ k : Fin n, p = !₂[(k.val : ℝ), 0, 0] := by
  obtain ⟨w, Γ, -, hc, hends, -, -, hgeo, rfl⟩ := h
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 := strand_of_geometricBraid_eq hc hends hgeo
  have hend : ∀ k, Γ 1 k 1 = ((strandPerm w k).val : ℂ) := fun k => by
    rw [(hends 1 h1 k).2, h0 k 1 h1, mul_one, strand_length]
  constructor
  · rintro ⟨⟨k, s, hs0, hs1, rfl⟩, h2⟩
    have hs : s = 1 := by
      have : (1 : ℝ) - s = 0 := by simpa using h2
      linarith
    subst hs
    exact ⟨strandPerm w k, by simp [hend]⟩
  · rintro ⟨k, rfl⟩
    refine ⟨⟨(strandPerm w).symm k, 1, zero_le_one, le_rfl, ?_⟩, by simp⟩
    simp [hend]

/-- In a geometric braid that represents `b`, the strand that starts at the top point `k` is a
path in the braid to the bottom point `σ⁻¹ k`, where `σ` is the permutation of `b`. -/
theorem IsGeometricBraidOf.exists_path {b : BraidGroup n} {β : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsGeometricBraidOf b β) (k : Fin n) :
    ∃ f : ℝ → EuclideanSpace ℝ (Fin 3), Continuous f ∧ f 0 = !₂[(k.val : ℝ), 0, 1] ∧
      f 1 = !₂[((((BraidGroup.toPerm n b)⁻¹ k).val : ℕ) : ℝ), 0, 0] ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, f s ∈ β := by
  obtain ⟨w, Γ, hmk, hc, hends, -, -, hgeo, rfl⟩ := h
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 := strand_of_geometricBraid_eq hc hends hgeo
  have hend : Γ 1 k 1 = ((strandPerm w k).val : ℂ) := by
    rw [(hends 1 h1 k).2, h0 k 1 h1, mul_one, strand_length]
  have hcont : Continuous fun s : ℝ => Γ 1 k s :=
    (hc k).continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨fun s => !₂[(Γ 1 k s).re, (Γ 1 k s).im, 1 - s], ?_, ?_, ?_,
    fun s hs => ⟨k, s, hs.1, hs.2, rfl⟩⟩
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_re.comp hcont
    · exact Complex.continuous_im.comp hcont
    · exact continuous_const.sub continuous_id
  · simp [(hends 1 h1 k).1]
  · simp only [hend, strandPerm_eq_toPerm_inv, hmk]
    simp

/-- A horizontal plane between the bottom and the top of the box meets a geometric braid on `n`
strands in exactly `n` points. -/
theorem IsGeometricBraidOf.ncard_level {b : BraidGroup n} {β : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsGeometricBraidOf b β) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    {p | p ∈ β ∧ p 2 = z}.ncard = n := by
  obtain ⟨w, Γ, -, -, -, hinj, -, -, rfl⟩ := h
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hs : (1 - z) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have himg : {p : EuclideanSpace ℝ (Fin 3) | p ∈ {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
      p = !₂[(Γ 1 k s).re, (Γ 1 k s).im, 1 - s]} ∧ p 2 = z} =
      Set.range fun k : Fin n => (!₂[(Γ 1 k (1 - z)).re, (Γ 1 k (1 - z)).im, z] :
        EuclideanSpace ℝ (Fin 3)) := by
    ext p
    constructor
    · rintro ⟨⟨k, s, hs0, hs1, rfl⟩, h2⟩
      have e : s = 1 - z := by
        have : (1 : ℝ) - s = z := by simpa using h2
        linarith
      subst e
      exact ⟨k, by simp⟩
    · rintro ⟨k, rfl⟩
      exact ⟨⟨k, 1 - z, hs.1, hs.2, by simp⟩, by simp⟩
  rw [himg, Set.ncard_range_of_injective, Nat.card_fin]
  intro k k' hkk
  have hre := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hkk
  have him := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hkk
  simp at hre him
  exact hinj 1 h1 (1 - z) hs (Complex.ext hre him)

/-- The curves of a braid are determined by the braid as a set: two families of `n` continuous
curves over the heights from `1` to `0` which start at the same points, consist of distinct
points at every height and make up the same set are equal. -/
theorem eq_of_strands_eq {γ γ' : Fin n → ℝ → ℂ} (hγ : ∀ k, Continuous (γ k))
    (hγ' : ∀ k, Continuous (γ' k)) (h0 : ∀ k, γ k 0 = γ' k 0)
    (hinj : ∀ s ∈ Set.Icc (0 : ℝ) 1, Function.Injective fun k => γ' k s)
    (h : {p : EuclideanSpace ℝ (Fin 3) | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
        p = !₂[(γ k s).re, (γ k s).im, 1 - s]} =
      {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧ p = !₂[(γ' k s).re, (γ' k s).im, 1 - s]})
    (k : Fin n) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : γ k s = γ' k s := by
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ j : Fin n, γ k t = γ' j t := by
    intro t ht
    have h1 : (!₂[(γ k t).re, (γ k t).im, 1 - t] : EuclideanSpace ℝ (Fin 3)) ∈
        {p : EuclideanSpace ℝ (Fin 3) | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
          p = !₂[(γ' k s).re, (γ' k s).im, 1 - s]} := by
      rw [← h]
      exact ⟨k, t, ht.1, ht.2, rfl⟩
    obtain ⟨j, t', -, -, hp⟩ := h1
    have e0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) hp
    have e1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) hp
    have e2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) hp
    simp at e0 e1 e2
    obtain rfl : t = t' := by linarith
    exact ⟨j, Complex.ext e0 e1⟩
  have hcl : ∀ j : Fin n, IsClosed {t : ℝ | γ k t = γ' j t} := fun j =>
    isClosed_eq (hγ k) (hγ' j)
  have hcl' : IsClosed (⋃ j ∈ {j : Fin n | j ≠ k}, {t : ℝ | γ k t = γ' j t}) :=
    Set.Finite.isClosed_biUnion (Set.toFinite _) fun j _ => hcl j
  have hcover : Set.Icc (0 : ℝ) 1 ⊆ {t : ℝ | γ k t = γ' k t} ∪
      ⋃ j ∈ {j : Fin n | j ≠ k}, {t : ℝ | γ k t = γ' j t} := by
    intro t ht
    obtain ⟨j, hj⟩ := hmem t ht
    by_cases hjk : j = k
    · left
      rw [hjk] at hj
      exact hj
    · right
      exact Set.mem_biUnion hjk hj
  by_contra hne
  have h2 : (Set.Icc (0 : ℝ) 1 ∩ ⋃ j ∈ {j : Fin n | j ≠ k}, {t : ℝ | γ k t = γ' j t}).Nonempty := by
    rcases hcover hs with h' | h'
    · exact absurd h' hne
    · exact ⟨s, hs, h'⟩
  have h1 : (Set.Icc (0 : ℝ) 1 ∩ {t : ℝ | γ k t = γ' k t}).Nonempty :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, h0 k⟩
  obtain ⟨t, ht, ht1, ht2⟩ :=
    (isPreconnected_closed_iff.1 isPreconnected_Icc) _ _ (hcl k) hcl' hcover h1 h2
  obtain ⟨j, hjk, hj⟩ := Set.mem_iUnion₂.1 ht2
  have ht1' : γ k t = γ' k t := ht1
  have hj' : γ k t = γ' j t := hj
  exact hjk (hinj t ht (hj'.symm.trans ht1'))

/-- On two strands a braid represents only one element of the braid group: the angle by which
the two strands turn about each other is read off the braid, and it does not change in a
deformation through braids with fixed end points. -/
theorem IsGeometricBraidOf.eq_of_two {b b' : BraidGroup 2} {β : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsGeometricBraidOf b β) (h' : IsGeometricBraidOf b' β) : b = b' := by
  obtain ⟨w, Γ, rfl, hc, hends, hinj, -, hgeo, hβ⟩ := h
  obtain ⟨w', Γ', rfl, hc', hends', hinj', -, hgeo', hβ'⟩ := h'
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hstr := strand_of_geometricBraid_eq hc hends hgeo
  have hstr' := strand_of_geometricBraid_eq hc' hends' hgeo'
  have hcv : ∀ (Λ : ℝ → Fin 2 → ℝ → ℂ), (∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => Λ p.1 k p.2) →
      ∀ k, Continuous (Λ 1 k) := fun Λ hΛ k =>
    (hΛ k).continuous.comp (continuous_const.prodMk continuous_id)
  -- the two deformations end at the same strands
  have hsame : ∀ k, ∀ s ∈ Set.Icc (0 : ℝ) 1, Γ 1 k s = Γ' 1 k s := fun k s hs =>
    eq_of_strands_eq (hcv Γ hc) (hcv Γ' hc')
      (fun j => by rw [(hends 1 h11 j).1, (hends' 1 h11 j).1]) (hinj' 1 h11)
      (hβ.symm.trans hβ') k hs
  -- the clamped depth
  have hcl : ∀ s : ℝ, max 0 (min 1 s) ∈ Set.Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcl' : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → max 0 (min 1 s) = s := fun s hs0 hs1 => by
    rw [min_eq_right hs1, max_eq_right hs0]
  have hclc : Continuous fun p : ℝ × ℝ => max 0 (min 1 p.2) :=
    continuous_const.max (continuous_const.min continuous_snd)
  -- the first deformation followed by the second one run backwards
  set Δ : ℝ → Fin 2 → ℝ → ℂ := fun v k s =>
    if v ≤ 1 / 2 then Γ (2 * v) k (max 0 (min 1 s)) else Γ' (2 - 2 * v) k (max 0 (min 1 s))
    with hΔ
  have hΔle : ∀ v k s, v ≤ 1 / 2 → Δ v k s = Γ (2 * v) k (max 0 (min 1 s)) := fun v k s hv => by
    rw [hΔ]
    exact if_pos hv
  have hΔge : ∀ v k s, 1 / 2 ≤ v → Δ v k s = Γ' (2 - 2 * v) k (max 0 (min 1 s)) := by
    intro v k s hv
    rcases hv.eq_or_lt with rfl | hlt
    · rw [hΔle _ k s le_rfl]
      norm_num
      exact hsame k _ (hcl s)
    · rw [hΔ]
      exact if_neg (not_le.2 hlt)
  have hcΔ : ∀ k, Continuous fun p : ℝ × ℝ => Δ p.1 k p.2 := by
    intro k
    refine Continuous.if_le ((hc k).continuous.comp
      ((continuous_const.mul continuous_fst).prodMk hclc))
      ((hc' k).continuous.comp ((continuous_const.sub
        (continuous_const.mul continuous_fst)).prodMk hclc)) continuous_fst continuous_const ?_
    intro p hp
    simp only [hp]
    norm_num
    exact hsame k _ (hcl p.2)
  have hmem : ∀ v : ℝ, 0 ≤ v → v ≤ 1 / 2 → 2 * v ∈ Set.Icc (0 : ℝ) 1 := fun v h0 h1 =>
    ⟨by linarith, by linarith⟩
  have hmem' : ∀ v : ℝ, 1 / 2 ≤ v → v ≤ 1 → 2 - 2 * v ∈ Set.Icc (0 : ℝ) 1 := fun v h0 h1 =>
    ⟨by linarith, by linarith⟩
  have hbot : ∀ k, Γ' 0 k 1 = Γ 0 k 1 := fun k => by
    rw [← (hends' 1 h11 k).2, ← hsame k 1 h11, (hends 1 h11 k).2]
  have key := twistAngle_eq_of_isotopy (w := w) (w' := w') hcΔ
    (fun v hv0 hv1 s => by
      rcases le_total v (1 / 2) with hv | hv
      · simp only [hΔle v _ s hv]
        exact hinj _ (hmem v hv0 hv) _ (hcl s)
      · simp only [hΔge v _ s hv]
        exact hinj' _ (hmem' v hv hv1) _ (hcl s))
    (fun v hv0 hv1 k => by
      have e0 : Δ 0 k 1 = Γ 0 k 1 := by
        rw [hΔle 0 k 1 (by norm_num), mul_zero, hcl' 1 zero_le_one le_rfl]
      rcases le_total v (1 / 2) with hv | hv
      · rw [hΔle v k 0 hv, hΔle v k 1 hv, hcl' 0 le_rfl zero_le_one, hcl' 1 zero_le_one le_rfl,
          e0]
        exact hends _ (hmem v hv0 hv) k
      · rw [hΔge v k 0 hv, hΔge v k 1 hv, hcl' 0 le_rfl zero_le_one, hcl' 1 zero_le_one le_rfl,
          e0, ← hbot k]
        exact hends' _ (hmem' v hv hv1) k)
    (fun k s hs0 hs1 => by
      rw [hΔle 0 k s (by norm_num), mul_zero, hcl' s hs0 hs1]
      exact hstr k s ⟨hs0, hs1⟩)
    (fun k s hs0 hs1 => by
      rw [hΔge 1 k s (by norm_num), hcl' s hs0 hs1]
      norm_num
      exact hstr' k s ⟨hs0, hs1⟩)
  rw [twistAngle_of_length_le w le_rfl, twistAngle_of_length_le w' le_rfl] at key
  have key' := mul_left_cancel₀ Real.pi_ne_zero (neg_inj.1 key)
  have key'' : ((w.countP fun a => a.2 : ℕ) : ℤ) - ((w.countP fun a => !a.2 : ℕ) : ℤ) =
      ((w'.countP fun a => a.2 : ℕ) : ℤ) - ((w'.countP fun a => !a.2 : ℕ) : ℤ) := by
    exact_mod_cast key'
  apply BraidGroup.twoEquivInt.injective
  rw [BraidGroup.twoEquivInt_apply, BraidGroup.twoEquivInt_apply]
  apply Multiplicative.toAdd.injective
  rw [BraidGroup.toAdd_exponentSum_mk, BraidGroup.toAdd_exponentSum_mk]
  simpa using key''

/-- On two strands, the geometric braid of a word represents exactly the braid of the word. -/
theorem isGeometricBraidOf_two_iff {b : BraidGroup 2} {w : List (Fin (2 - 1) × Bool)} :
    IsGeometricBraidOf b (geometricBraid w) ↔ BraidGroup.mk 2 (FreeGroup.mk w) = b :=
  ⟨fun h => (isGeometricBraidOf_geometricBraid w).eq_of_two h, isGeometricBraidOf_of_mk_eq⟩

/-- On two strands, a braid that is the geometric braid of a word `w'` represents only braids
with the exponent sum of `w'`. -/
theorem IsGeometricBraidOf.exponentSum_eq_of_two {b : BraidGroup 2}
    {w' : List (Fin (2 - 1) × Bool)} (h : IsGeometricBraidOf b (geometricBraid w')) :
    BraidGroup.exponentSum 2 b =
      BraidGroup.exponentSum 2 (BraidGroup.mk 2 (FreeGroup.mk w')) := by
  rw [isGeometricBraidOf_two_iff.1 h]

/-- The full twist of two strands, drawn as the geometric braid of the square of the generator,
is not a geometric braid that represents the trivial braid, although its strands end under
their starting points. -/
theorem not_isGeometricBraidOf_one_fullTwist :
    ¬ IsGeometricBraidOf (1 : BraidGroup 2)
      (geometricBraid ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))) := by
  intro h
  have h1 := h.exponentSum_eq_of_two
  have h2 := congrArg Multiplicative.toAdd h1
  rw [BraidGroup.toAdd_exponentSum_mk] at h2
  simp at h2

/-- The geometric braid of the generator on two strands does not represent the inverse of the
generator. -/
theorem not_isGeometricBraidOf_inv_gen :
    ¬ IsGeometricBraidOf (BraidGroup.mk 2 (FreeGroup.mk [(0, false)]))
      (geometricBraid ([(0, true)] : List (Fin (2 - 1) × Bool))) := by
  intro h
  have h2 := congrArg Multiplicative.toAdd h.exponentSum_eq_of_two
  rw [BraidGroup.toAdd_exponentSum_mk, BraidGroup.toAdd_exponentSum_mk] at h2
  simp at h2

/-- A generator followed by its inverse is a word of the trivial braid. -/
theorem mk_gen_inv (i : Fin (n - 1)) :
    BraidGroup.mk n (FreeGroup.mk [(i, true), (i, false)]) = 1 := by
  have h : (FreeGroup.mk [(i, true), (i, false)] : FreeGroup (Fin (n - 1))) =
      FreeGroup.of i * (FreeGroup.of i)⁻¹ := rfl
  rw [h, mul_inv_cancel, map_one]

/-- The middle point of the swinging strand. -/
theorem mid_mem_swing (a c : ℝ) : (!₂[a, c, 1 / 2] : EuclideanSpace ℝ (Fin 3)) ∈
    {p : EuclideanSpace ℝ (Fin 3) | ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      p = !₂[a * Real.sin (Real.pi * s), c * Real.sin (Real.pi * s), 1 - s]} := by
  refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  rw [mul_one_div, Real.sin_pi_div_two]
  norm_num

/-- A braid on one strand need not be drawn from a word: the strand that swings out to the side
and out of the plane of the picture, over the points `a sin (π s) + c sin (π s) i` of the plane,
represents the trivial braid exactly when it stays strictly inside the box, that is, when
`|a| < 1/2` and `|c| < 1`. -/
theorem isGeometricBraidOf_one_swing_iff (a c : ℝ) :
    IsGeometricBraidOf (1 : BraidGroup 1)
      {p : EuclideanSpace ℝ (Fin 3) | ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
        p = !₂[a * Real.sin (Real.pi * s), c * Real.sin (Real.pi * s), 1 - s]} ↔ |a| < 1 / 2 ∧ |c| < 1 := by
  constructor
  · rintro ⟨w, Γ, -, -, -, -, hbox, -, hβ⟩
    have hmem := mid_mem_swing a c
    rw [hβ] at hmem
    obtain ⟨k, s, h0, h1, hp⟩ := hmem
    have e0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) hp
    have e1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) hp
    simp at e0 e1
    obtain ⟨h2, h3, h4⟩ := hbox 1 ⟨zero_le_one, le_rfl⟩ s ⟨h0, h1⟩ k
    rw [← e0] at h2 h3
    rw [← e1] at h4
    refine ⟨abs_lt.2 ⟨by linarith, ?_⟩, h4⟩
    have h5 : (((1 : ℕ) : ℝ)) = 1 := Nat.cast_one
    rw [h5] at h3
    linarith
  · rintro ⟨ha, hc⟩
    have hsin : ∀ (v x s : ℝ), v ∈ Set.Icc (0 : ℝ) 1 → |v * (x * Real.sin (Real.pi * s))| ≤ |x| := by
      intro v x s hv
      rw [abs_mul, abs_mul, abs_of_nonneg hv.1]
      have h2 : |Real.sin (Real.pi * s)| ≤ 1 := Real.abs_sin_le_one _
      have h3 : 0 ≤ |x| := abs_nonneg x
      have h4 : 0 ≤ |Real.sin (Real.pi * s)| := abs_nonneg _
      have h5 : |x| * |Real.sin (Real.pi * s)| ≤ |x| := by nlinarith
      have h6 : 0 ≤ |x| * |Real.sin (Real.pi * s)| := mul_nonneg h3 h4
      nlinarith [hv.1, hv.2]
    have hre : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I).re = x := fun x y => by simp
    have him : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I).im = y := fun x y => by simp
    refine ⟨[], fun v _ s => ((v * (a * Real.sin (Real.pi * s)) : ℝ) : ℂ) +
        ((v * (c * Real.sin (Real.pi * s)) : ℝ) : ℂ) * Complex.I, rfl, fun k => ?_,
      fun v _ k => ⟨?_, ?_⟩,
      fun v _ s _ => Function.injective_of_subsingleton _, fun v hv s _ k => ?_, ?_, ?_⟩
    · have hsm : ∀ x : ℝ, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
          ((p.1 * (x * Real.sin (Real.pi * p.2)) : ℝ) : ℂ) := fun x =>
        Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul
          (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))))
      exact (hsm a).add ((hsm c).mul contDiff_const)
    · simp
    · simp
    · have h1 := abs_le.1 (hsin v a s hv)
      have h2 := hsin v c s hv
      have ha' := abs_lt.1 ha
      rw [hre, him]
      have h5 : (((1 : ℕ) : ℝ)) = 1 := Nat.cast_one
      rw [h5]
      exact ⟨by linarith [h1.1, abs_nonneg a], by linarith [h1.2, abs_nonneg a], by linarith⟩
    · rw [geometricBraid_nil]
      ext p
      have hk : ∀ k : Fin 1, ((k.val : ℕ) : ℝ) = 0 := fun k => by simp
      simp only [Set.mem_ofPred_eq, hre, him, zero_mul, hk]
    · ext p
      simp only [Set.mem_ofPred_eq, hre, him, one_mul]
      exact ⟨fun ⟨s, h0, h1, hp⟩ => ⟨0, s, h0, h1, hp⟩, fun ⟨_, s, h0, h1, hp⟩ => ⟨s, h0, h1, hp⟩⟩

/-- A swinging strand that leaves the vertical line over the point `0` to the side is not the
geometric braid of a word. -/
theorem swing_ne_geometricBraid {a : ℝ} (ha : a ≠ 0) (c : ℝ) (w : List (Fin (1 - 1) × Bool)) :
    {p : EuclideanSpace ℝ (Fin 3) | ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      p = !₂[a * Real.sin (Real.pi * s), c * Real.sin (Real.pi * s), 1 - s]} ≠ geometricBraid w := by
  intro h
  have hmem := mid_mem_swing a c
  rw [h] at hmem
  have h2 := (geometricBraid_subset_box hmem).1
  simp at h2
  exact ha (le_antisymm h2.2 h2.1)

end Braid
