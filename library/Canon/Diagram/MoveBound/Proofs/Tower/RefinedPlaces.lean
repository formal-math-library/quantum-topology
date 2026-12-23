/-
Subdividing the edges of polygons near their vertices.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Image
import Canon.Diagram.MoveBound.Proofs.Tower.Positions
import Canon.Lemmas.Reidemeister.Regular
import Mathlib.Data.Finset.Sort

/-!
# Subdivided polygons

Every edge gets a new vertex at the same small fraction from each of its ends, and the first edge
gets as many more vertices next to its start as wanted.  The new polygons run along the old ones
with all new vertices off their double points.

## Main definitions

* `LowDimensionalTopology.Tower.IsSubdivision`: places cutting every edge at the fraction `δ` from both ends.

## Main results

* `LowDimensionalTopology.Tower.exists_isSubdivision`: there are such places with any large enough number of
  vertices.
* `LowDimensionalTopology.Tower.IsSubdivision.isImage`, `LowDimensionalTopology.Tower.IsSubdivision.regular`.
-/

open Set Reidemeister

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k m M : ℕ}

/-- A finite set of parameters in one period, repeated, gives places. -/
theorem exists_isPlaces_range [NeZero M] (S : Finset ℝ) (hS : ∀ x ∈ S, x ∈ Ico (0 : ℝ) m)
    (hcard : S.card = M) :
    ∃ p : ℤ → ℝ, IsPlaces m M p ∧ ∀ x, x ∈ range p ↔ ∃ z : ℤ, x + z * m ∈ S := by
  have hM : (0 : ℤ) < M := by exact_mod_cast NeZero.pos M
  let e := S.orderEmbOfFin hcard
  let r : ℤ → Fin M := fun j => ⟨(j % M).toNat, by
    have := Int.emod_lt_of_pos j hM; have := Int.emod_nonneg j hM.ne'; omega⟩
  have he : ∀ j, e (r j) ∈ Ico (0 : ℝ) m := fun j => hS _ (S.orderEmbOfFin_mem hcard _)
  refine ⟨fun j => e (r j) + (j / M : ℤ) * m, ⟨fun a b hab => ?_, fun j => ?_⟩, fun x => ?_⟩
  · rcases (Int.ediv_le_ediv hM hab.le).lt_or_eq with h | h
    · have : ((a / M : ℤ) : ℝ) + 1 ≤ ((b / M : ℤ) : ℝ) := by exact_mod_cast h
      nlinarith [(he a).2, (he b).1]
    · have hr : r a < r b := by
        show (a % M).toNat < (b % M).toNat
        have h1 := Int.emod_add_mul_ediv a M
        have h2 := Int.emod_add_mul_ediv b M
        have := Int.emod_nonneg a hM.ne'
        rw [h] at h1
        omega
      simp only [h]
      linarith [e.strictMono hr]
  · have h1 : r (j + M) = r j := Fin.ext (by simp [r])
    have h2 : (j + M) / (M : ℤ) = j / M + 1 := Int.add_ediv_of_dvd_right dvd_rfl |>.trans
      (by rw [Int.ediv_self hM.ne'])
    simp only [h1, h2]
    push_cast
    ring
  · constructor
    · rintro ⟨j, rfl⟩
      refine ⟨-(j / M), ?_⟩
      have := S.orderEmbOfFin_mem hcard (r j)
      convert this using 1
      push_cast
      ring
    · rintro ⟨z, hz⟩
      obtain ⟨a, ha⟩ := (Finset.range_orderEmbOfFin S hcard).ge hz
      refine ⟨(a : ℕ) + -z * M, ?_⟩
      have h1 : r ((a : ℕ) + -z * M) = a := Fin.ext (by
        simp [r, Int.emod_eq_of_lt (show (0 : ℤ) ≤ (a : ℕ) by omega)
          (show ((a : ℕ) : ℤ) < M by exact_mod_cast a.2)])
      have h2 : ((a : ℕ) + -z * M) / (M : ℤ) = -z := by
        rw [Int.add_mul_ediv_right _ _ hM.ne', Int.ediv_eq_zero_of_lt (by omega)
          (by exact_mod_cast a.2), zero_add]
      simp only [h1, h2, show e a = x + z * m from ha]
      push_cast
      ring

/-- The places cut every edge at the fraction `δ` from both ends, have every vertex among them,
and otherwise only parameters that are less than `2 δ` past a vertex. -/
structure IsSubdivision (m M : ℕ) (δ : ℝ) (p : ℤ → ℝ) : Prop extends IsPlaces m M p where
  /-- The fraction is small. -/
  delta_mem : δ ∈ Ioo (0 : ℝ) (1 / 4)
  /-- Every vertex is among the places. -/
  intCast_mem : ∀ n : ℤ, (n : ℝ) ∈ range p
  /-- So are the parameters next to it. -/
  intCast_add_mem : ∀ n : ℤ, (n : ℝ) + δ ∈ range p ∧ (n : ℝ) - δ ∈ range p
  /-- All places are there or next to a vertex. -/
  fract_mem : ∀ j, Int.fract (p j) = 0 ∨ Int.fract (p j) ∈ Ico δ (2 * δ) ∨
    Int.fract (p j) = 1 - δ

/-- There are subdivisions with any number of vertices from three times the number of edges. -/
theorem exists_isSubdivision [NeZero M] (hM : 3 * m ≤ M) [NeZero m] {δ : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 4)) : ∃ p, IsSubdivision m M δ p := by
  classical
  obtain ⟨hδ0, hδ4⟩ := hδ
  set e := M - 3 * m with he
  let base : Fin 3 → ℝ := ![0, δ, 1 - δ]
  let S₁ : Finset ℝ := (Finset.univ : Finset (Fin m × Fin 3)).image fun a => (a.1 : ℕ) + base a.2
  let S₂ : Finset ℝ := (Finset.univ : Finset (Fin e)).image fun l : Fin e =>
    δ + δ * (((l : ℕ) : ℝ) + 1) / (e + 1)
  have hbase : ∀ b, base b ∈ Ico (0 : ℝ) 1 := fun b => by
    fin_cases b <;> simp [base] <;> constructor <;> linarith
  have hfract : ∀ (n : ℕ) b, Int.fract ((n : ℝ) + base b) = base b := fun n b => by
    rw [Int.fract_natCast_add, Int.fract_eq_self.2 (hbase b)]
  have hinj : Function.Injective fun a : Fin m × Fin 3 => ((a.1 : ℕ) : ℝ) + base a.2 := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have hb : base b = base b' := by
      have := congrArg Int.fract h
      simpa only [hfract] using this
    have hbb : b = b' := by
      fin_cases b <;> fin_cases b' <;> first | rfl | (simp [base] at hb; exfalso; linarith)
    subst hbb
    simpa [Fin.ext_iff] using h
  have hS₂ : ∀ x ∈ S₂, δ < x ∧ x < 2 * δ := by
    intro x hx
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
    have hl : ((l : ℕ) : ℝ) + 1 ≤ e := by exact_mod_cast l.2
    refine ⟨lt_add_of_pos_right δ (by positivity), ?_⟩
    rw [two_mul, add_lt_add_iff_left, div_lt_iff₀ (by positivity)]
    nlinarith
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.2 fun x hx hx' => by
    obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.1 hx
    have h2 := hS₂ _ hx'
    have h1 := hfract a b
    rw [Int.fract_eq_self.2 ⟨by linarith, by linarith⟩] at h1
    rw [h1] at h2
    fin_cases b <;> simp [base] at h2 <;> linarith
  have hcard : (S₁ ∪ S₂).card = M := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
      Finset.card_image_of_injective]
    · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; omega
    · intro l l' h
      simp only [add_right_inj, div_left_inj' (show (e : ℝ) + 1 ≠ 0 by positivity),
        mul_right_inj' hδ0.ne', add_left_inj, Nat.cast_inj] at h
      exact Fin.ext h
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.one_le
  obtain ⟨p, hp, hrange⟩ := exists_isPlaces_range (M := M) (m := m) (S₁ ∪ S₂) (fun x hx => by
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.1 hx
      have : ((a : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast a.2
      exact ⟨add_nonneg (Nat.cast_nonneg _) (hbase b).1, by linarith [(hbase b).2]⟩
    · exact ⟨by linarith [hS₂ x hx], by linarith [hS₂ x hx]⟩) hcard
  have hmem : ∀ (n : ℤ) b, (n : ℝ) + base b ∈ range p := fun n b => by
    have hm0 : (0 : ℤ) < m := by exact_mod_cast NeZero.pos m
    have h1 := Int.emod_lt_of_pos n hm0
    have h0 := Int.emod_nonneg n hm0.ne'
    refine (hrange _).2 ⟨-(n / m), Finset.mem_union_left _ (Finset.mem_image.2
      ⟨(⟨(n % m).toNat, by omega⟩, b), Finset.mem_univ _, ?_⟩)⟩
    have e1 : (((n % m).toNat : ℕ) : ℝ) = n - ((n / m : ℤ) : ℝ) * m := by
      have e2 : (((n % m).toNat : ℕ) : ℤ) = n - n / m * m := by
        rw [Int.toNat_of_nonneg h0]
        linarith [Int.emod_add_mul_ediv n m, mul_comm (m : ℤ) (n / m)]
      exact_mod_cast e2
    simp only [e1]
    push_cast
    ring
  refine ⟨p, hp, ⟨hδ0, hδ4⟩, fun n => by simpa [base] using hmem n 0, fun n => ⟨?_, ?_⟩,
    fun j => ?_⟩
  · simpa [base] using hmem n 1
  · have := hmem (n - 1) 2
    simp [base] at this
    obtain ⟨l, hl⟩ := this
    exact ⟨l, hl.trans (by ring)⟩
  · obtain ⟨z, hz⟩ := (hrange _).1 ⟨j, rfl⟩
    rw [← Int.fract_add_intCast (p j) (z * m), Int.cast_mul, Int.cast_natCast]
    rcases Finset.mem_union.1 hz with hx | hx
    · obtain ⟨⟨a, b⟩, -, e⟩ := Finset.mem_image.1 hx
      rw [← e, hfract]
      fin_cases b <;> simp [base]
      exact Or.inr (Or.inl (by linarith))
    · obtain ⟨h1, h2⟩ := hS₂ _ hx
      rw [Int.fract_eq_self.2 ⟨by linarith, by linarith⟩]
      exact Or.inr (Or.inl ⟨h1.le, h2⟩)

variable {δ : ℝ} {p : ℤ → ℝ}

/-- No place is strictly between an integer and its neighbouring new vertices. -/
theorem IsSubdivision.neighbours (h : IsSubdivision m M δ p) {j : ℤ} {n : ℤ} (hj : p j = n) :
    p (j + 1) = n + δ ∧ p (j - 1) = n - δ := by
  obtain ⟨hδ0, hδ4⟩ := h.delta_mem
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h.intCast_add_mem n
  have h1 := h.strictMono (lt_add_one j)
  have h2 := h.strictMono (sub_one_lt j)
  constructor
  · refine le_antisymm ((h.strictMono.monotone (?_ : j + 1 ≤ a)).trans ha.le) ?_
    · have := h.strictMono.lt_iff_lt.1 (show p j < p a by linarith)
      omega
    · by_contra hlt
      push Not at hlt
      have hf : Int.fract (p (j + 1)) = p (j + 1) - n := by
        rw [Int.fract, Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩]
      rcases h.fract_mem (j + 1) with e | e | e
      · linarith
      · linarith [e.1]
      · linarith
  · refine le_antisymm ?_ (hb.ge.trans (h.strictMono.monotone (?_ : b ≤ j - 1)))
    · by_contra hgt
      push Not at hgt
      have hf : Int.fract (p (j - 1)) = p (j - 1) - n + 1 := by
        rw [Int.fract, show ⌊p (j - 1)⌋ = n - 1 from Int.floor_eq_iff.2
          ⟨by push_cast; linarith, by push_cast; linarith⟩]
        push_cast
        ring
      rcases h.fract_mem (j - 1) with e | e | e
      · linarith
      · linarith [e.2]
      · linarith
    · have := h.strictMono.lt_iff_lt.1 (show p b < p j by linarith)
      omega

/-- No vertex of the old polygons is inside a new edge. -/
theorem IsSubdivision.mem_Icc (h : IsSubdivision m M δ p) (j : ℤ) :
    p (j + 1) ≤ ⌊p j⌋ + 1 := by
  obtain ⟨a, ha⟩ := h.intCast_mem (⌊p j⌋ + 1)
  push_cast at ha
  rw [← ha]
  refine h.strictMono.monotone ?_
  have := h.strictMono.lt_iff_lt.1 (show p j < p a by linarith [Int.lt_floor_add_one (p j)])
  omega

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : Fin k × ZMod m → E}

/-- A point of a new edge is a point of the old edge. -/
theorem IsSubdivision.edgePoint_poly (h : IsSubdivision m M δ p) (i : Fin k) (j : ℤ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s) • polyCurve v i (p j) + s • polyCurve v i (p (j + 1)) =
      polyCurve v i ((1 - s) * p j + s * p (j + 1)) := by
  have h1 := h.strictMono (lt_add_one j)
  have h2 := h.mem_Icc j
  have h0 := Int.floor_le (p j)
  rw [polyCurve_eq_add_stepVec v i (n := ⌊p j⌋) ⟨h0, by linarith⟩,
    polyCurve_eq_add_stepVec v i (n := ⌊p j⌋) ⟨by linarith, h2⟩,
    polyCurve_eq_add_stepVec v i (n := ⌊p j⌋) (x := (1 - s) * p j + s * p (j + 1))
      ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩]
  module

/-- The subdivided polygons have the image of the old ones. -/
theorem IsSubdivision.isImage [NeZero M] {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    (h : IsSubdivision m M δ p) : IsImage id v (poly (m' := M) v fun _ => p) := by
  intro i
  have hval : ∀ x, polyPath p x = (1 - Int.fract x) * p ⌊x⌋ + Int.fract x * p (⌊x⌋ + 1) :=
    fun x => by
    rw [polyPath_of_mem p (Int.floor_le x) (Int.lt_floor_add_one x).le, Int.fract, smul_eq_mul]
    ring
  have hmem : ∀ x, p ⌊x⌋ ≤ polyPath p x ∧ polyPath p x < p (⌊x⌋ + 1) := fun x => by
    have h1 := h.strictMono (lt_add_one ⌊x⌋)
    rw [hval]
    constructor <;> nlinarith [Int.fract_nonneg x, Int.fract_lt_one x]
  refine ⟨polyPath p, continuous_polyPath p, fun x y hxy => ?_, fun t => ?_, fun t => ?_⟩
  · rcases (Int.floor_le_floor hxy.le).lt_or_eq with hlt | heq
    · exact (hmem x).2.trans_le ((h.strictMono.monotone hlt).trans (hmem y).1)
    · rw [hval, hval, ← heq]
      have h1 := h.strictMono (lt_add_one ⌊x⌋)
      have h2 : Int.fract x < Int.fract y := by
        rw [Int.fract, Int.fract, ← heq]; linarith
      nlinarith
  · rw [hval, hval, Int.floor_add_natCast, Int.fract_add_natCast,
      show ⌊t⌋ + (M : ℤ) + 1 = ⌊t⌋ + 1 + M by ring, h.add_period, h.add_period]
    ring
  · rw [polyCurve_eq_edgePoint, LowDimensionalTopology.Tower.edgePoint_poly (fun _ => h.toIsPlaces),
      h.edgePoint_poly i _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, id, hval]

/-- The parameters next to vertices at which subdivided polygons may have vertices avoid the
double points, if the fraction is small. -/
theorem exists_delta_avoid [NeZero m] (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) :
    ∃ δ ∈ Ioo (0 : ℝ) (1 / 4), ∀ a b, ∀ x,
      x = crossParam (cyclicNext (Fin k) m) v a b → 0 < x → x < 1 → 2 * δ < x ∧ x < 1 - δ := by
  let f : (Fin k × ZMod m) × (Fin k × ZMod m) → ℝ := fun c =>
    let x := crossParam (cyclicNext (Fin k) m) v c.1 c.2
    if 0 < x ∧ x < 1 then min x (1 - x) else 1
  obtain ⟨δ, hδ, hle⟩ : ∃ δ > 0, ∀ c, δ ≤ f c := by
    refine ⟨((Finset.univ.image f) ∪ {1}).min' (by simp), ?_, fun c => Finset.min'_le _ _ (by simp)⟩
    rw [gt_iff_lt, Finset.lt_min'_iff]
    intro y hy
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hy
    rcases hy with ⟨c, rfl⟩ | rfl
    · simp only [f]
      split_ifs with hc
      · exact lt_min hc.1 (by linarith [hc.2])
      · exact one_pos
    · exact one_pos
  refine ⟨min δ 1 / 5, ⟨by positivity, by linarith [min_le_right δ 1]⟩, fun a b x hx h0 h1 => ?_⟩
  have := hle (a, b)
  simp only [f, ← hx, h0, h1, and_self, if_true] at this
  constructor <;> linarith [min_le_left δ 1, min_le_left x (1 - x), min_le_right x (1 - x)]

/-- The subdivided polygons are in regular position. -/
theorem IsSubdivision.regular [NeZero m] [NeZero M] (hM : 2 ≤ M)
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)} (h : IsSubdivision m M δ p)
    (hv : IsEmbedded (cyclicNext (Fin k) m) v) (hr : Regular (cyclicNext (Fin k) m) v)
    (hδ : ∀ a b, ∀ x, x = crossParam (cyclicNext (Fin k) m) v a b → 0 < x → x < 1 →
      2 * δ < x ∧ x < 1 - δ) :
    Regular (cyclicNext (Fin k) M) (poly v fun _ => p) := by
  have hC : HasCorners v fun _ : Fin k => p := fun i x ⟨n, hn, _⟩ => hn ▸ h.intCast_mem n
  have hemb := isEmbedded_poly hM hv (fun _ => h.toIsPlaces) hC
  -- the old edge and parameter below a point of a new edge
  have hold : ∀ a : Fin k × ZMod M, ∀ s ∈ Ico (0 : ℝ) 1, ∃ (b : Fin k × ZMod m) (σ d : ℝ),
      σ ∈ Ico (0 : ℝ) 1 ∧ 0 < d ∧
      edgePoint (cyclicNext (Fin k) M) (poly v fun _ => p) a s =
        edgePoint (cyclicNext (Fin k) m) v b σ ∧
      edgeVec (cyclicNext (Fin k) M) (poly v fun _ => p) a =
        d • edgeVec (cyclicNext (Fin k) m) v b ∧
      (s = 0 → σ = 0 ∨ σ ∈ Ico δ (2 * δ) ∨ σ = 1 - δ) := by
    rintro ⟨i, a⟩ s hs
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective a
    have h1 := h.strictMono (lt_add_one j)
    have h2 := h.mem_Icc j
    have h0 := Int.floor_le (p j)
    refine ⟨(i, (⌊p j⌋ : ℤ)), (1 - s) * p j + s * p (j + 1) - ⌊p j⌋, p (j + 1) - p j,
      ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩, sub_pos.2 h1, ?_, ?_, fun hs0 => ?_⟩
    · rw [LowDimensionalTopology.Tower.edgePoint_poly (fun _ => h.toIsPlaces),
        h.edgePoint_poly i j (Ico_subset_Icc_self hs), ← polyCurve_intCast_add v i _
          ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩]
      rw [add_sub_cancel]
    · have e := polyCurve_sub_eq v i (n := ⌊p j⌋) (x := p j) (y := p (j + 1)) ⟨h0, by linarith⟩
        ⟨by linarith, h2⟩
      simp only [edgeVec, cyclicNext, stepVec, Int.cast_add, Int.cast_one] at e ⊢
      rw [show ((j : ZMod M) + 1) = ((j + 1 : ℤ) : ZMod M) by push_cast; ring,
        poly_intCast (fun _ => h.toIsPlaces), poly_intCast (fun _ => h.toIsPlaces), e]
    · subst hs0
      have hx : (1 - (0 : ℝ)) * p j + 0 * p (j + 1) - ⌊p j⌋ = Int.fract (p j) := by
        rw [Int.fract]; ring
      rw [hx]
      exact h.fract_mem j
  refine ⟨fun a b s hs t ht hst => ?_, fun a b c s hs t ht u hu hst hsu => ?_⟩
  · obtain ⟨a', σ, d, hσ, hd, ea, eva, ha0⟩ := hold a s hs
    obtain ⟨b', τ, d', hτ, hd', eb, evb, hb0⟩ := hold b t ht
    rw [ea, eb] at hst
    rcases hr.pair a' b' σ hσ τ hτ hst with ⟨hab, hστ⟩ | ⟨hσ0, hτ0, hdet⟩
    · exact Or.inl (hemb a b s hs t ht (by rw [ea, eb, hab, hστ]))
    · refine Or.inr ⟨hs.1.lt_of_ne fun hs0 => ?_, ht.1.lt_of_ne fun ht0 => ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := hδ a' b' σ (eq_crossParam_of_shadowEq hst hdet) hσ0 hσ.2
        rcases ha0 hs0.symm with e | e | e
        · linarith
        · linarith [e.2]
        · linarith
      · obtain ⟨h1, h2⟩ := hδ b' a' τ (eq_crossParam_of_shadowEq (shadowEq_comm.1 hst)
          (by rw [hdet_swap]; exact neg_ne_zero.2 hdet)) hτ0 hτ.2
        rcases hb0 ht0.symm with e | e | e
        · linarith
        · linarith [e.2]
        · linarith
      · rw [eva, evb, hdet_smul_left, hdet_swap, hdet_smul_left, hdet_swap]
        exact mul_ne_zero hd.ne' (neg_ne_zero.2 (mul_ne_zero hd'.ne' (neg_ne_zero.2 hdet)))
  · obtain ⟨a', σ, -, hσ, -, ea, -, -⟩ := hold a s hs
    obtain ⟨b', τ, -, hτ, -, eb, -, -⟩ := hold b t ht
    obtain ⟨c', υ, -, hυ, -, ec, -, -⟩ := hold c u hu
    rw [ea, eb] at hst
    rw [ea, ec] at hsu
    have same : ∀ {a b : Fin k × ZMod M} {s t : ℝ}, s ∈ Ico (0 : ℝ) 1 → t ∈ Ico (0 : ℝ) 1 →
        ∀ {a' b' : Fin k × ZMod m} {σ τ : ℝ}, σ ∈ Ico (0 : ℝ) 1 → τ ∈ Ico (0 : ℝ) 1 →
        edgePoint (cyclicNext (Fin k) M) (poly v fun _ => p) a s =
          edgePoint (cyclicNext (Fin k) m) v a' σ →
        edgePoint (cyclicNext (Fin k) M) (poly v fun _ => p) b t =
          edgePoint (cyclicNext (Fin k) m) v b' τ →
        ShadowEq (edgePoint (cyclicNext (Fin k) m) v a' σ)
          (edgePoint (cyclicNext (Fin k) m) v b' τ) → a' = b' → a = b := by
      intro a b s t hs ht a' b' σ τ hσ hτ ea eb hst hab
      subst hab
      rcases hr.pair a' a' σ hσ τ hτ hst with ⟨-, hστ⟩ | ⟨-, -, hdet⟩
      · exact (hemb a b s hs t ht (by rw [ea, eb, hστ])).1
      · exact absurd (hdet_self _) hdet
    rcases hr.triple a' b' c' σ hσ τ hτ υ hυ hst hsu with e | e | e
    · exact Or.inl (same hs ht hσ hτ ea eb hst e)
    · exact Or.inr (Or.inl (same hs hu hσ hυ ea ec hsu e))
    · exact Or.inr (Or.inr (same ht hu hτ hυ eb ec ((shadowEq_comm.1 hst).trans hsu) e))

end LowDimensionalTopology.Tower
