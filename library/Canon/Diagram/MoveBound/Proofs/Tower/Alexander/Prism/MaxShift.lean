/-
Increasing maps of the line that carry given points to given points.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Pieces
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Radial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Largest shifts

The largest of the maps `x ↦ c j + κ (x - b j)`, with `κ` of slope `1 / M` above zero and `M`
below, is increasing and carries each `b f` to `c f` as soon as the differences of the targets
are between `1 / M` and `M` times those of the sources.  It needs no order of the points and has
few affine pieces in all the data together.  Two far points that stay fixed make it the identity
outside an interval.

## Main definitions

* `LowDimensionalTopology.Tower.bendShift`, `maxShift`, `pinShift`, `squeezeShift`.

## Main results

* `LowDimensionalTopology.Tower.pinShift_apply`, `pinShift_eq_self`: the values at given and at far points.
* `LowDimensionalTopology.Tower.bijective_of_eq_self`: such maps are bijective.
-/

open Set Function

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The slope is `1 / M` above zero and `M` below. -/
def bendShift (M r : ℝ) : ℝ :=
  min (r / M) (M * r)

variable {M : ℝ}

/-- The shift is below anything that is above both parts. -/
theorem bendShift_le {r d : ℝ} (h₁ : 0 ≤ r → r / M ≤ d) (h₂ : r ≤ 0 → M * r ≤ d) :
    bendShift M r ≤ d := by
  rcases le_total 0 r with h | h
  exacts [(min_le_left _ _).trans (h₁ h), (min_le_right _ _).trans (h₂ h)]

/-- The shift is below a multiple by a factor between the slopes. -/
theorem bendShift_le_mul {r q : ℝ} (hq : q ∈ Icc M⁻¹ M) : bendShift M r ≤ q * r :=
  bendShift_le (fun h => by rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right hq.1 h)
    fun h => mul_le_mul_of_nonpos_right hq.2 h

/-- Strictly so off zero when the factor is strictly between. -/
theorem bendShift_lt_mul {r q : ℝ} (hr : r ≠ 0) (hq : q ∈ Ioo M⁻¹ M) :
    bendShift M r < q * r := by
  rcases hr.lt_or_gt with h | h
  · exact (min_le_right _ _).trans_lt (mul_lt_mul_of_neg_right hq.2 h)
  · refine (min_le_left _ _).trans_lt ?_
    rw [div_eq_inv_mul]
    exact mul_lt_mul_of_pos_right hq.1 h

/-- The shift fixes zero. -/
@[simp]
theorem bendShift_zero : bendShift M 0 = 0 := by
  simp [bendShift]

/-- The shift stretches every interval by a factor between the slopes. -/
theorem bendShift_sub_le (hM : 1 ≤ M) {x y : ℝ} (h : y ≤ x) :
    (x - y) / M ≤ bendShift M x - bendShift M y ∧
      bendShift M x - bendShift M y ≤ M * (x - y) := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hMM : (x - y) / M ≤ M * (x - y) :=
    (div_le_self (sub_nonneg.2 h) hM).trans (le_mul_of_one_le_left (sub_nonneg.2 h) hM)
  have e₁ : x / M - y / M = (x - y) / M := (sub_div x y M).symm
  constructor
  · rw [le_sub_iff_add_le, bendShift, bendShift]
    refine le_min ?_ ?_
    · linarith [min_le_left (y / M) (M * y)]
    · linarith [min_le_right (y / M) (M * y)]
  · rw [sub_le_iff_le_add, bendShift, bendShift, ← min_add_add_left]
    exact le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans (by linarith))

variable {α : Type*} [Fintype α]

section Largest

variable [Nonempty α]

/-- The largest of the shifts. -/
def maxShift (M : ℝ) (b c : α → ℝ) (x : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j => c j + bendShift M (x - b j)

/-- Each shift is below the largest. -/
theorem le_maxShift (b c : α → ℝ) (x : ℝ) (j : α) :
    c j + bendShift M (x - b j) ≤ maxShift M b c x :=
  Finset.le_sup' (fun j => c j + bendShift M (x - b j)) (Finset.mem_univ j)

/-- The largest shift is one of them. -/
theorem exists_maxShift_eq (b c : α → ℝ) (x : ℝ) :
    ∃ j, maxShift M b c x = c j + bendShift M (x - b j) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun j => c j + bendShift M (x - b j)
  exact ⟨j, hj⟩

/-- The largest shift stretches every interval by a factor between the slopes. -/
theorem maxShift_sub_le (hM : 1 ≤ M) (b c : α → ℝ) {x y : ℝ} (h : y ≤ x) :
    (x - y) / M ≤ maxShift M b c x - maxShift M b c y ∧
      maxShift M b c x - maxShift M b c y ≤ M * (x - y) := by
  have key : ∀ j, (x - y) / M ≤ bendShift M (x - b j) - bendShift M (y - b j) ∧
      bendShift M (x - b j) - bendShift M (y - b j) ≤ M * (x - y) := fun j => by
    have := bendShift_sub_le hM (sub_le_sub_right h (b j))
    rwa [sub_sub_sub_cancel_right] at this
  obtain ⟨i, hi⟩ := exists_maxShift_eq (M := M) b c x
  obtain ⟨j, hj⟩ := exists_maxShift_eq (M := M) b c y
  constructor
  · linarith [(key j).1, le_maxShift (M := M) b c x j]
  · linarith [(key i).2, le_maxShift (M := M) b c y i]

/-- The largest shift takes a source to its target when the other shifts stay below. -/
theorem maxShift_apply (b c : α → ℝ) (f : α)
    (h : ∀ j, c j + bendShift M (b f - b j) ≤ c f) : maxShift M b c (b f) = c f :=
  le_antisymm (Finset.sup'_le _ _ fun j _ => h j)
    ((le_of_eq (by simp)).trans (le_maxShift b c (b f) f))

end Largest

/-! ### Two far points fixed -/

/-- The largest shift with `- R` and `R` fixed as well, continued by the identity. -/
def pinShift (M R : ℝ) (b c : α → ℝ) (x : ℝ) : ℝ :=
  x + (maxShift M (Sum.elim b fun e : Bool => if e then R else -R)
    (Sum.elim c fun e => if e then R else -R) (max (-R) (min x R)) - max (-R) (min x R))

variable {R B : ℝ} {b c : α → ℝ}

/-- The two far points stay fixed. -/
theorem maxShift_far (hM : 2 ≤ M) (hR : 3 * B ≤ R) (hR0 : 0 ≤ R)
    (hB : ∀ j, |b j| ≤ B ∧ c j ≤ B) (e : Bool) :
    maxShift M (Sum.elim b fun e : Bool => if e then R else -R)
      (Sum.elim c fun e => if e then R else -R) (if e then R else -R) = if e then R else -R := by
  have hM0 : 0 < M := two_pos.trans_le hM
  refine maxShift_apply (Sum.elim b fun e : Bool => if e then R else -R)
    (Sum.elim c fun e => if e then R else -R) (Sum.inr e) ?_
  rintro (j | d)
  · obtain ⟨hb, hc⟩ := hB j
    obtain ⟨hb₁, hb₂⟩ := abs_le.1 hb
    simp only [Sum.elim_inl, Sum.elim_inr]
    cases e <;> simp only [if_true, Bool.false_eq_true, if_false]
    · have := min_le_right ((-R - b j) / M) (M * (-R - b j))
      rw [bendShift]
      nlinarith
    · have := min_le_left ((R - b j) / M) (M * (R - b j))
      have h2 : (R - b j) / M ≤ (R - b j) / 2 :=
        div_le_div_of_nonneg_left (by linarith) two_pos hM
      rw [bendShift]
      linarith
  · simp only [Sum.elim_inr]
    cases d <;> cases e <;> simp only [if_true, Bool.false_eq_true, if_false, sub_self,
      bendShift_zero, add_zero, le_refl]
    · have := min_le_left ((R - -R) / M) (M * (R - -R))
      have h2 : (R - -R) / M ≤ R - -R := div_le_self (by linarith) (by linarith)
      rw [bendShift]
      linarith
    · have := min_le_right ((-R - R) / M) (M * (-R - R))
      rw [bendShift]
      nlinarith

/-- Outside the far points nothing moves. -/
theorem pinShift_eq_self (hM : 2 ≤ M) (hR : 3 * B ≤ R) (hR0 : 0 ≤ R)
    (hB : ∀ j, |b j| ≤ B ∧ c j ≤ B) {x : ℝ} (hx : R ≤ |x|) : pinShift M R b c x = x := by
  rcases le_abs.1 hx with h | h
  · rw [pinShift, min_eq_right h, max_eq_right (by linarith)]
    have := maxShift_far hM hR hR0 hB true
    simp only [if_true] at this
    rw [this, sub_self, add_zero]
  · rw [pinShift, max_eq_left ((min_le_left _ _).trans (by linarith))]
    have := maxShift_far hM hR hR0 hB false
    simp only [Bool.false_eq_true, if_false] at this
    rw [this, sub_self, add_zero]

/-- The pinned shift stretches every interval by a factor between the slopes. -/
theorem pinShift_sub_le (hM : 1 ≤ M) (b c : α → ℝ) {x y : ℝ} (h : y ≤ x) :
    (x - y) / M ≤ pinShift M R b c x - pinShift M R b c y ∧
      pinShift M R b c x - pinShift M R b c y ≤ M * (x - y) := by
  set u := max (-R) (min x R)
  set v := max (-R) (min y R)
  have huv : v ≤ u := max_le_max le_rfl (min_le_min h le_rfl)
  have hdiff : u - v ≤ x - y := by
    have h₁ : min x R ≤ min y R + (x - y) := by
      rcases le_total y R with hy | hy
      · rw [min_eq_left hy]
        linarith [min_le_left x R]
      · rw [min_eq_right hy]
        linarith [min_le_right x R]
    have h₂ : u ≤ v + (x - y) :=
      max_le (by linarith [le_max_left (-R) (min y R)]) (by linarith [le_max_right (-R) (min y R)])
    linarith
  obtain ⟨k₁, k₂⟩ := maxShift_sub_le hM (Sum.elim b fun e : Bool => if e then R else -R)
    (Sum.elim c fun e => if e then R else -R) huv
  have hd : (x - y) / M - (u - v) / M ≤ (x - y) - (u - v) := by
    rw [← sub_div]
    exact div_le_self (by linarith) hM
  have hm : (x - y) - (u - v) ≤ M * (x - y) - M * (u - v) := by
    rw [← mul_sub]
    exact le_mul_of_one_le_left (by linarith) hM
  simp only [pinShift]
  constructor <;> linarith

/-- The pinned shift is strictly increasing. -/
theorem strictMono_pinShift (hM : 1 ≤ M) (b c : α → ℝ) : StrictMono (pinShift M R b c) :=
  fun y x h => by
    have := (pinShift_sub_le (R := R) hM b c h.le).1
    have : 0 < (x - y) / M := div_pos (sub_pos.2 h) (zero_lt_one.trans_le hM)
    linarith

/-- The pinned shift takes a source to its target when the other shifts stay below. -/
theorem pinShift_apply (hM : 2 ≤ M) (hR : 3 * B ≤ R) {f : α} (hb : |b f| ≤ B) (hc : -B ≤ c f)
    (h : ∀ j, c j + bendShift M (b f - b j) ≤ c f) : pinShift M R b c (b f) = c f := by
  obtain ⟨hb₁, hb₂⟩ := abs_le.1 hb
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hb
  rw [pinShift, min_eq_left (by linarith), max_eq_right (by linarith)]
  have : maxShift M (Sum.elim b fun e : Bool => if e then R else -R)
      (Sum.elim c fun e => if e then R else -R) (b f) = c f := by
    refine maxShift_apply (Sum.elim b fun e : Bool => if e then R else -R)
      (Sum.elim c fun e => if e then R else -R) (Sum.inl f) ?_
    rintro (j | e)
    · simpa using h j
    · simp only [Sum.elim_inl, Sum.elim_inr]
      cases e <;> simp only [if_true, Bool.false_eq_true, if_false]
      · have := min_le_left ((b f - -R) / M) (M * (b f - -R))
        have h2 : (b f - -R) / M ≤ (b f - -R) / 2 :=
          div_le_div_of_nonneg_left (by linarith) two_pos hM
        rw [bendShift]
        linarith
      · have := min_le_right ((b f - R) / M) (M * (b f - R))
        rw [bendShift]
        nlinarith
  rw [this, add_sub_cancel]

/-- The pinned shift moves no point further than twice the far points. -/
theorem abs_pinShift_sub_le (hM : 2 ≤ M) (hR : 3 * B ≤ R) (hR0 : 0 ≤ R)
    (hB : ∀ j, |b j| ≤ B ∧ c j ≤ B) (x : ℝ) : |pinShift M R b c x - x| ≤ 2 * R := by
  rcases le_or_gt R |x| with h | h
  · rw [pinShift_eq_self hM hR hR0 hB h]
    simpa using hR0
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  have hmono := (strictMono_pinShift (R := R) (one_le_two.trans hM) b c).monotone
  have k₁ := pinShift_eq_self hM hR hR0 hB (x := R) (le_abs.2 (Or.inl le_rfl))
  have k₂ := pinShift_eq_self hM hR hR0 hB (x := -R) (le_abs.2 (Or.inr (by simp)))
  have := hmono h₁.le
  have := hmono h₂.le
  rw [abs_le]
  constructor <;> linarith

/-! ### Limited shifts -/

/-- A map kept within `ρ` of the identity. -/
def squeezeShift (ρ v x : ℝ) : ℝ :=
  max (x - ρ) (min (x + ρ) v)

/-- A map moving no point further than `ρ` is kept. -/
theorem squeezeShift_eq {ρ v x : ℝ} (h : |v - x| ≤ ρ) : squeezeShift ρ v x = v := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  rw [squeezeShift, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- Within zero only the identity is left. -/
@[simp]
theorem squeezeShift_zero (v x : ℝ) : squeezeShift 0 v x = x := by
  simp [squeezeShift]

/-- A fixed point stays fixed. -/
theorem squeezeShift_self {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ℝ) : squeezeShift ρ x x = x :=
  squeezeShift_eq (by simpa using hρ)

/-- An increasing map stays increasing. -/
theorem strictMono_squeezeShift (ρ : ℝ) {f : ℝ → ℝ} (hf : StrictMono f) :
    StrictMono fun x => squeezeShift ρ (f x) x := fun y x h =>
  max_lt_max (by linarith) (min_lt_min (by linarith) (hf h))

/-- A continuous increasing map that is the identity far out is bijective. -/
theorem bijective_of_eq_self {f : ℝ → ℝ} (hf : StrictMono f) (hc : Continuous f) {R : ℝ}
    (hR : ∀ x, R ≤ |x| → f x = x) : Bijective f := by
  refine ⟨hf.injective, fun y => ?_⟩
  set r := max R |y| with hr
  have h₁ : f r = r := hR r ((le_max_left _ _).trans (le_abs_self _))
  have h₂ : f (-r) = -r := hR (-r) ((le_max_left _ _).trans (le_abs.2 (Or.inr (by rw [neg_neg]))))
  have hy : |y| ≤ r := le_max_right _ _
  obtain ⟨h₃, h₄⟩ := abs_le.1 hy
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show -r ≤ r by linarith) hc.continuousOn
    (show y ∈ Icc (f (-r)) (f r) from ⟨h₂.symm ▸ h₃, h₁.symm ▸ h₄⟩)
  exact ⟨x, hx⟩

/-! ### Pieces and continuity -/

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {K L N : ℕ} {X : Set V}

/-- A map that is at each point one of two maps has the pieces of both. -/
theorem hasPiecesOn_of_or {f g h : V → W} (hg : HasPiecesOn K g X) (hh : HasPiecesOn L h X)
    (hf : ∀ x ∈ X, f x = g x ∨ f x = h x) : HasPiecesOn (K + L) f X := by
  have hX : X = {x ∈ X | f x = g x} ∪ {x ∈ X | f x = h x} :=
    Set.ext fun x => ⟨fun hx => (hf x hx).imp (fun e => ⟨hx, e⟩) fun e => ⟨hx, e⟩,
      fun hx => hx.elim And.left And.left⟩
  rw [hX]
  exact ((hg.mono_set (Set.sep_subset _ _)).congr fun x hx => hx.2.symm).union
    ((hh.mono_set (Set.sep_subset _ _)).congr fun x hx => hx.2.symm)

/-- An affine function of two maps has the products of their pieces. -/
theorem hasPiecesOn_affine₂ {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {f : V → W}
    {g : V → U} (hf : HasPiecesOn K f X) (hg : HasPiecesOn L g X) {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (A : W × U →ᵃ[ℝ] Z) :
    HasPiecesOn (K * L) (fun x => A (f x, g x)) X :=
  ((hasPiecesOn_affine A univ).comp (hf.prodMk hg) (mapsTo_univ _ _)).mono (by simp)

/-- The pieces of a sum. -/
theorem hasPiecesOn_add {f g : V → ℝ} (hf : HasPiecesOn K f X) (hg : HasPiecesOn L g X) :
    HasPiecesOn (K * L) (fun x => f x + g x) X :=
  (hasPiecesOn_affine₂ hf hg
    (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).toAffineMap).congr fun _ _ => rfl

/-- The pieces of a difference. -/
theorem hasPiecesOn_sub {f g : V → ℝ} (hf : HasPiecesOn K f X) (hg : HasPiecesOn L g X) :
    HasPiecesOn (K * L) (fun x => f x - g x) X :=
  (hasPiecesOn_affine₂ hf hg
    (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).toAffineMap).congr fun _ _ => rfl

/-- The pieces of a multiple. -/
theorem hasPiecesOn_const_mul {f : V → ℝ} (r : ℝ) (hf : HasPiecesOn K f X) :
    HasPiecesOn K (fun x => r * f x) X :=
  ((hasPiecesOn_affine (r • LinearMap.id : ℝ →ₗ[ℝ] ℝ).toAffineMap univ).comp hf
    (mapsTo_univ _ _)).mono (by simp)

/-- A constant has one piece. -/
theorem hasPiecesOn_const (r : W) : HasPiecesOn 1 (fun _ : V => r) X :=
  ⟨fun _ => AffineMap.const ℝ V r, fun _ _ => ⟨0, rfl⟩⟩

/-- The pieces of the larger of two functions. -/
theorem hasPiecesOn_max {f g : V → ℝ} (hf : HasPiecesOn K f X) (hg : HasPiecesOn L g X) :
    HasPiecesOn (K + L) (fun x => max (f x) (g x)) X :=
  hasPiecesOn_of_or hf hg fun _ _ => max_choice _ _

/-- The pieces of the smaller of two functions. -/
theorem hasPiecesOn_min {f g : V → ℝ} (hf : HasPiecesOn K f X) (hg : HasPiecesOn L g X) :
    HasPiecesOn (K + L) (fun x => min (f x) (g x)) X :=
  hasPiecesOn_of_or hf hg fun _ _ => min_choice _ _

/-- The pieces of a clamped function. -/
theorem hasPiecesOn_clampReal {f : V → ℝ} (R : ℝ) (hf : HasPiecesOn K f X) :
    HasPiecesOn (K + 2) (fun x => max (-R) (min (f x) R)) X :=
  (hasPiecesOn_max (hasPiecesOn_const (-R)) (hasPiecesOn_min hf (hasPiecesOn_const R))).mono
    (by omega)

/-- The pieces of a limited shift. -/
theorem hasPiecesOn_squeezeShift {ρ v x : V → ℝ} {A : ℕ} (hρ : HasPiecesOn K ρ X)
    (hv : HasPiecesOn L v X) (hx : HasPiecesOn A x X) :
    HasPiecesOn (2 * (A * K) + L) (fun q => squeezeShift (ρ q) (v q) (x q)) X :=
  (hasPiecesOn_max (hasPiecesOn_sub hx hρ) (hasPiecesOn_min (hasPiecesOn_add hx hρ) hv)).mono
    (by omega)

/-- The pieces of a pinned shift, jointly in the data. -/
theorem hasPiecesOn_pinShift {Lb Lc Lx : ℕ} {b c : V → α → ℝ} {x : V → ℝ}
    (hb : ∀ j, HasPiecesOn Lb (fun q => b q j) X) (hc : ∀ j, HasPiecesOn Lc (fun q => c q j) X)
    (hx : HasPiecesOn Lx x X) (hb0 : 0 < Lb) (hc0 : 0 < Lc) :
    HasPiecesOn (2 * (Fintype.card α + 2) * Lc * Lb * ((Lx + 2) * (Lx + 2) * Lx))
      (fun q => pinShift M R (b q) (c q) (x q)) X := by
  have hu := hasPiecesOn_clampReal R hx
  have hpin : ∀ (f : V → α → ℝ) (n : ℕ), 0 < n → (∀ j, HasPiecesOn n (fun q => f q j) X) →
      ∀ j : α ⊕ Bool,
        HasPiecesOn n (fun q => Sum.elim (f q) (fun e => if e then R else -R) j) X := by
    rintro f n hn hf (j | e)
    exacts [hf j, (hasPiecesOn_const (if e then R else -R)).mono hn]
  have hterm : ∀ j : α ⊕ Bool, HasPiecesOn (Lc * (2 * ((Lx + 2) * Lb)))
      (fun q => Sum.elim (c q) (fun e => if e then R else -R) j + bendShift M
        (max (-R) (min (x q) R) - Sum.elim (b q) (fun e => if e then R else -R) j)) X := fun j => by
    have hs := hasPiecesOn_sub hu (hpin b Lb hb0 hb j)
    refine hasPiecesOn_add (hpin c Lc hc0 hc j) ?_
    refine ((hasPiecesOn_min (hasPiecesOn_const_mul M⁻¹ hs) (hasPiecesOn_const_mul M hs)).congr
      fun q _ => ?_).mono (le_of_eq (two_mul _).symm)
    simp [bendShift, div_eq_inv_mul]
  have hmax := hasPiecesOn_of_cover (f := fun q => maxShift M
    (Sum.elim (b q) fun e : Bool => if e then R else -R)
    (Sum.elim (c q) fun e => if e then R else -R) (max (-R) (min (x q) R))) _ (fun _ => X) hterm
    fun q hq => (exists_maxShift_eq _ _ _).imp fun _ e => ⟨hq, e⟩
  refine ((hasPiecesOn_add hx (hasPiecesOn_sub hmax hu)).congr fun q _ => rfl).mono (le_of_eq ?_)
  simp only [Fintype.card_sum, Fintype.card_bool]
  ring

/-- Continuity of a pinned shift, jointly in the data. -/
theorem continuous_pinShift {Y : Type*} [TopologicalSpace Y] {b c : Y → α → ℝ} {x : Y → ℝ}
    (hb : Continuous b) (hc : Continuous c) (hx : Continuous x) :
    Continuous fun q => pinShift M R (b q) (c q) (x q) := by
  refine hx.add ((Continuous.finset_sup'_apply _ fun j _ => ?_).sub (by fun_prop))
  rcases j with j | e <;> simp only [Sum.elim_inl, Sum.elim_inr, bendShift] <;> fun_prop

/-- Continuity of a limited shift. -/
theorem continuous_squeezeShift {Y : Type*} [TopologicalSpace Y] {ρ v x : Y → ℝ}
    (hρ : Continuous ρ) (hv : Continuous v) (hx : Continuous x) :
    Continuous fun q => squeezeShift (ρ q) (v q) (x q) := by
  unfold squeezeShift
  fun_prop

end LowDimensionalTopology.Tower
