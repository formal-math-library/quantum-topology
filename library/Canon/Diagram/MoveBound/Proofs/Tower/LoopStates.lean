/-
States of closed polygons and the insertion of a point on an edge.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Follows
import Canon.Diagram.MoveBound.Proofs.Tower.SlideSequence
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Polygons under a piecewise linear map

A state is a family of closed polygons with any numbers of vertices.  Two states are related with
count `n` when both or neither are simple, the numbers of vertices differ by at most `n`, and any
two polygons on a common large number of vertices running along their images under the map `h`
are joined by boundedly many slides for each count.  The insertion of a point on an edge keeps
the curve up to the parameter.

## Main definitions

* `LowDimensionalTopology.Tower.Loops`, `LowDimensionalTopology.Tower.Loops.insert`.
* `LowDimensionalTopology.Tower.Moves`.

## Main results

* `LowDimensionalTopology.Tower.Moves.of_isReparam`, `LowDimensionalTopology.Tower.Moves.trans`,
  `LowDimensionalTopology.Tower.Moves.symm`.
* `LowDimensionalTopology.Tower.Loops.isReparam_insert`: an inserted point.
-/

open Set Reidemeister

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k M : ℕ} {E : Type*}

/-- A family of closed polygons, each given by a periodic sequence of vertices. -/
structure Loops (k : ℕ) (E : Type*) where
  /-- The number of vertices of each polygon. -/
  len : Fin k → ℕ
  /-- There are vertices. -/
  len_pos : ∀ i, 0 < len i
  /-- The vertices of each polygon, repeated periodically. -/
  pt : Fin k → ℤ → E
  /-- The sequences have the periods `len`. -/
  periodic : ∀ i j, pt i (j + len i) = pt i j

/-- The period of a polygon as a curve. -/
def Loops.per (P : Loops k E) (i : Fin k) : ℝ := P.len i

theorem Loops.per_pos (P : Loops k E) (i : Fin k) : 0 < P.per i :=
  Nat.cast_pos.2 (P.len_pos i)

theorem Loops.ext' {P P' : Loops k E} (h : P.len = P'.len) (h' : P.pt = P'.pt) : P = P' := by
  obtain ⟨⟩ := P
  obtain ⟨⟩ := P'
  cases h
  cases h'
  rfl

/-- The polygon of component `i₀` gets the vertex `z` between its vertices `p` and `p + 1`. -/
def Loops.insert (P : Loops k E) (i₀ : Fin k) (p : ℕ) (z : E) : Loops k E where
  len := Function.update P.len i₀ (P.len i₀ + 1)
  len_pos i := by
    rcases eq_or_ne i i₀ with rfl | h
    · simp
    · simpa [h] using P.len_pos i
  pt i j := if i = i₀ then
      if (j - (p + 1)) % ((P.len i₀ + 1 : ℕ) : ℤ) = 0 then z
      else P.pt i (p + (j - (p + 1)) % ((P.len i₀ + 1 : ℕ) : ℤ))
    else P.pt i j
  periodic i j := by
    rcases eq_or_ne i i₀ with rfl | h
    · simp only [Function.update_self, if_true, add_sub_right_comm j, Int.add_emod_right]
    · simpa [h] using P.periodic i j

theorem Loops.insert_pt_mid (P : Loops k E) (i₀ : Fin k) (p : ℕ) (z : E) (w : ℤ) :
    (P.insert i₀ p z).pt i₀ (p + 1 + w * (P.len i₀ + 1 : ℕ)) = z := by
  simp [Loops.insert]

theorem Loops.insert_pt_other (P : Loops k E) (i₀ : Fin k) (p : ℕ) (z : E) {r : ℕ} (w : ℤ)
    (h₁ : 1 ≤ r) (h₂ : r ≤ P.len i₀) :
    (P.insert i₀ p z).pt i₀ (p + 1 + r + w * (P.len i₀ + 1 : ℕ)) = P.pt i₀ (p + r) := by
  have h : ((p : ℤ) + 1 + r + w * (P.len i₀ + 1 : ℕ) - (p + 1)) % ((P.len i₀ + 1 : ℕ) : ℤ) = r := by
    rw [show (p : ℤ) + 1 + r + w * (P.len i₀ + 1 : ℕ) - (p + 1) = r + w * (P.len i₀ + 1 : ℕ) by
      ring, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (by omega)]
  simp only [Loops.insert, if_true, h]
  rw [if_neg (by omega)]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The curve of one polygon of a family. -/
def Loops.curve (P : Loops k E) (i : Fin k) : ℝ → E := polyPath (P.pt i)

theorem Loops.curve_add_mul (P : Loops k E) (i : Fin k) (t : ℝ) (z : ℤ) :
    P.curve i (t + z * P.len i) = P.curve i t := by
  refine Function.Periodic.int_mul (f := P.curve i) (fun x => ?_) z t
  exact_mod_cast polyPath_add_intCast _ (P.len i : ℤ) (P.periodic i) x

theorem Loops.curve_edge (P : Loops k E) (i : Fin k) (j : ℤ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.curve i (j + t) = P.pt i j + t • (P.pt i (j + 1) - P.pt i j) := by
  rw [Loops.curve, polyPath_of_mem _ (by linarith [ht.1]) (by linarith [ht.2])]
  simp

/-- The curves of the family pass through no point twice. -/
def Loops.IsSimple (P : Loops k E) : Prop := SimpleFamily P.curve P.per

/-- One family has the same curves as another, up to increasing reparametrisation. -/
def Loops.IsReparam (P P' : Loops k E) : Prop := Follows id P.curve P.per P'.curve P'.per

/-- The polygon `u` runs along the image of the family under `f`. -/
def Loops.IsImageUnder (P : Loops k E) (f : E → E) (u : Fin k × ZMod M → E) : Prop :=
  Follows f P.curve P.per (polyCurve u) fun _ => (M : ℝ)

/-- The vertices read off at break points form an image. -/
theorem Loops.isImageUnder_of_breaks (P : Loops k E) (f : E → E) (T : Fin k → ℤ → ℝ)
    (hT : ∀ i, StrictMono (T i)) (hTp : ∀ i j, T i (j + M) = T i j + P.len i)
    (hf : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, f (P.curve i (T i j + t * (T i (j + 1) - T i j))) =
      f (P.curve i (T i j)) + t • (f (P.curve i (T i (j + 1))) - f (P.curve i (T i j))))
    (u : Fin k × ZMod M → E) (hu : ∀ i (j : ℤ), u (i, (j : ZMod M)) = f (P.curve i (T i j))) :
    P.IsImageUnder f u := fun i => by
  obtain ⟨φ, hc, hm, hp, hφ⟩ := exists_follows_of_breaks f (P.curve i) (T i) (hT i) (hTp i)
    (fun j => f (P.curve i (T i j))) (hf i)
  exact ⟨φ, hc, hm, hp, fun t => by rw [polyCurve, funext (hu i), hφ]⟩

/-- The regions cut by the functions of `s` are carried affinely by `h`. -/
def IsAffineOnRegions (h : E → E) (s : Finset (E →ᵃ[ℝ] ℝ)) : Prop :=
  ∀ p q : E, (∀ g ∈ s, 0 ≤ g p ∧ 0 ≤ g q ∨ g p ≤ 0 ∧ g q ≤ 0) →
    ∀ t ∈ Icc (0 : ℝ) 1, h (p + t • (q - p)) = h p + t • (h q - h p)

/-- Break points of all components at once. -/
theorem Loops.exists_breaks (P : Loops k E) {h : E → E} {s : Finset (E →ᵃ[ℝ] ℝ)}
    (hh : IsAffineOnRegions h s) (X : Fin k → Finset ℝ)
    (hX : ∀ i, ↑(X i) ⊆ Ico (0 : ℝ) (P.len i))
    (hM : ∀ i, P.len i * (s.card + 1) + (X i).card ≤ M) :
    ∃ T : Fin k → ℤ → ℝ, (∀ i, StrictMono (T i)) ∧ (∀ i j, T i (j + M) = T i j + P.len i) ∧
      (∀ i, ∀ e ∈ X i, ∃ j, T i j = e) ∧ (∀ i, ∀ z : ℤ, ∃ j, T i j = z) ∧
      (∀ i (p : ℕ), p + 1 < P.len i → (∀ g ∈ s, 0 ≤ g (P.pt i p) * g (P.pt i (p + 1))) →
        ∀ j, (p : ℝ) < T i j → T i j < p + 1 → T i j ∈ X i) ∧
      ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, h (P.curve i (T i j + t * (T i (j + 1) - T i j))) =
        h (P.curve i (T i j)) + t • (h (P.curve i (T i (j + 1))) - h (P.curve i (T i j))) := by
  choose S hSc hSI hSX hSint hSedge hSaff using fun i =>
    Tower.exists_breaks h s hh (P.len_pos i) (P.pt i) (P.periodic i) (X i) (hX i) (hM i)
  have hne : ∀ i, (S i).Nonempty := fun i => ⟨_, hSint i 0 (P.len_pos i)⟩
  choose T hT hTp hTmem hTsurj using fun i => exists_enumeration (S i) (hSI i) (hne i)
  refine ⟨T, hT, fun i j => by rw [← hSc i]; exact hTp i j,
    fun i e he => (hTsurj i e (hSX i he) 0).imp fun j hj => by simpa using hj,
    fun i z => ?_, fun i p hp hsign j hj hj' => ?_, fun i j => ?_⟩
  · have hn : (0 : ℤ) < P.len i := by exact_mod_cast P.len_pos i
    have h0 := Int.emod_nonneg z hn.ne'
    have h1 := Int.emod_lt_of_pos z hn
    obtain ⟨j, hj⟩ := hTsurj i _ (hSint i (z % P.len i).toNat (by omega)) (z / P.len i)
    refine ⟨j, hj.trans ?_⟩
    have h2 := Int.emod_add_mul_ediv z (P.len i : ℤ)
    rw [show (((z % P.len i).toNat : ℕ) : ℝ) = ((z % P.len i : ℤ) : ℝ) by
      exact_mod_cast Int.toNat_of_nonneg h0]
    exact_mod_cast (by rw [mul_comm]; exact h2 : z % P.len i + z / P.len i * P.len i = z)
  · obtain ⟨e, he, z, hz⟩ := hTmem i j
    have he' := hSI i he
    have hp' : ((p + 1 : ℕ) : ℝ) + 1 ≤ P.len i := by exact_mod_cast hp
    push_cast at hp'
    have hz0 : z = 0 := by
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have : (z : ℝ) + 1 ≤ 0 := by exact_mod_cast hlt
        nlinarith [he'.2, (p.cast_nonneg : (0 : ℝ) ≤ p)]
      · have : (1 : ℝ) ≤ z := by exact_mod_cast hgt
        nlinarith [he'.1]
    rw [hz0] at hz
    simp only [Int.cast_zero, zero_mul, add_zero] at hz
    rcases hSedge i e he p hp (hz ▸ hj) (hz ▸ hj') with hX' | ⟨g, hg, hneg⟩
    · exact hz ▸ hX'
    · exact absurd (hsign g hg) (not_le.2 hneg)
  · refine hSaff i _ _ (hT i (lt_add_one j)) fun e he z hz => ?_
    obtain ⟨l, hl⟩ := hTsurj i e he z
    rw [← hl] at hz
    have h1 := (hT i).lt_iff_lt.1 hz.1
    have h2 := (hT i).lt_iff_lt.1 hz.2
    omega

/-- A large enough number of vertices suffices for an image. -/
theorem Loops.exists_isImageUnder [NeZero M] (P : Loops k E) {h : E → E}
    {s : Finset (E →ᵃ[ℝ] ℝ)} (hh : IsAffineOnRegions h s)
    (hM : ∀ i, P.len i * (s.card + 1) ≤ M) :
    ∃ u : Fin k × ZMod M → E, P.IsImageUnder h u := by
  obtain ⟨T, hT, hTp, -, -, -, hTa⟩ :=
    P.exists_breaks (M := M) hh (fun _ => ∅) (fun _ => by simp) (by simpa using hM)
  refine ⟨fun x => h (P.curve x.1 (T x.1 x.2.val)),
    P.isImageUnder_of_breaks h T hT hTp hTa _ fun i j => congrArg h ?_⟩
  show P.curve i (T i ((j : ZMod M).val : ℤ)) = _
  rw [ZMod.val_intCast]
  conv_rhs => rw [← Int.emod_add_mul_ediv j M, mul_comm]
  rw [show T i (j % M + j / M * M) = T i (j % M) + (j / M : ℤ) * P.len i from ?_,
    P.curve_add_mul]
  generalize j % (M : ℤ) = a
  generalize j / (M : ℤ) = b
  induction b using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show a + ((n : ℤ) + 1) * M = a + n * M + M by ring, hTp, ih]
    push_cast
    ring
  | pred n ih =>
    have := hTp i (a + (-(n : ℤ) - 1) * M)
    rw [show a + (-(n : ℤ) - 1) * M + M = a + -(n : ℤ) * M by ring, ih] at this
    push_cast at this ⊢
    linarith

/-- Two states joined with count `n`, seen through `h`: both or neither are simple, the numbers of
vertices differ by at most `n`, and polygons along the images of simple states with room for the
break points are joined by `n * K` slides. -/
def Moves (h : E → E) (s : Finset (E →ᵃ[ℝ] ℝ)) (M K n : ℕ) (P P' : Loops k E) : Prop :=
  (P.IsSimple ↔ P'.IsSimple) ∧ (∀ i, P'.len i ≤ P.len i + n ∧ P.len i ≤ P'.len i + n) ∧
    (P.IsSimple → (∀ i, (P.len i + P'.len i + n) * (s.card + 1) + 2 ≤ M) →
      ∀ u u' : Fin k × ZMod M → E, P.IsImageUnder h u → P'.IsImageUnder h u' →
        SlidesWithin (cyclicNext (Fin k) M) (n * K) u u')

variable {h : E ≃ₜ E} {s : Finset (E →ᵃ[ℝ] ℝ)} {K n n' : ℕ}

theorem Moves.symm {P P' : Loops k E} (hP : Moves h s M K n P P') : Moves h s M K n P' P :=
  ⟨hP.1.symm, fun i => ⟨(hP.2.1 i).2, (hP.2.1 i).1⟩, fun hs hM u u' hu hu' =>
    (hP.2.2 (hP.1.2 hs) (fun i => by rw [add_comm (P.len i)]; exact hM i) u' u hu' hu).symm⟩

theorem Moves.mono {P P' : Loops k E} (hP : Moves h s M K n P P') (hn : n ≤ n') :
    Moves h s M K n' P P' := by
  refine ⟨hP.1, fun i => ⟨(hP.2.1 i).1.trans (by omega), (hP.2.1 i).2.trans (by omega)⟩,
    fun hs hM u u' hu hu' => (hP.2.2 hs (fun i => le_trans ?_ (hM i)) u u' hu hu').mono
      (Nat.mul_le_mul_right K hn)⟩
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 2

theorem Moves.trans [NeZero M] {P Q R : Loops k E} (hh : IsAffineOnRegions h s)
    (h₁ : Moves h s M K n P Q) (h₂ : Moves h s M K n' Q R) :
    Moves h s M K (n + n') P R := by
  refine ⟨h₁.1.trans h₂.1, fun i => ?_, fun hs hM u u'' hu hu'' => ?_⟩
  · have := h₁.2.1 i; have := h₂.2.1 i
    omega
  have hQ : ∀ i, Q.len i * (s.card + 1) ≤ M := fun i => by
    have := h₁.2.1 i
    have := hM i
    have : Q.len i * (s.card + 1) ≤ (P.len i + R.len i + (n + n')) * (s.card + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨u', hu'⟩ := Q.exists_isImageUnder hh hQ
  rw [add_mul]
  refine (h₁.2.2 hs (fun i => le_trans ?_ (hM i)) u u' hu hu').trans
    (h₂.2.2 (h₁.1.1 hs) (fun i => le_trans ?_ (hM i)) u' u'' hu' hu'')
  · have := h₂.2.1 i
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 2
  · have := h₁.2.1 i
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 2

/-- Any two images of a simple state are joined by `K` slides: what the moves take for granted. -/
def CanGlue (M K : ℕ) (k : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ {m₀ : ℕ} [NeZero m₀] (w : Fin k × ZMod m₀ → E), m₀ < M →
    IsEmbedded (cyclicNext (Fin k) m₀) w → ∀ u u' : Fin k × ZMod M → E,
    Follows id (polyCurve w) (fun _ => (m₀ : ℝ)) (polyCurve u) (fun _ => (M : ℝ)) →
    Follows id (polyCurve w) (fun _ => (m₀ : ℝ)) (polyCurve u') (fun _ => (M : ℝ)) →
    SlidesWithin (cyclicNext (Fin k) M) K u u'

theorem Loops.IsImageUnder.slidesWithin {P : Loops k E} (hM2 : 2 ≤ M) (hg : CanGlue M K k E)
    (hh : IsAffineOnRegions h s) (hP : P.IsSimple)
    (hM : ∀ i, P.len i * (s.card + 1) + 1 ≤ M) {u u' : Fin k × ZMod M → E}
    (hu : P.IsImageUnder h u) (hu' : P.IsImageUnder h u') :
    SlidesWithin (cyclicNext (Fin k) M) K u u' := by
  have : NeZero (M - 1) := ⟨by omega⟩
  obtain ⟨w, hw⟩ := P.exists_isImageUnder (M := M - 1) hh fun i => by have := hM i; omega
  have hback := Follows.reverse (g := h.symm) h.symm_apply_apply P.per_pos hw
  have hid : (h : E → E) ∘ h.symm = id := funext h.apply_symm_apply
  exact hg w (by omega) ((isEmbedded_iff_simpleFamily w).2 (hw.simpleFamily h.injective hP)) u u'
    (hid ▸ hback.trans hu) (hid ▸ hback.trans hu')

theorem Moves.of_isReparam (hM2 : 2 ≤ M) (hg : CanGlue M K k E) (hh : IsAffineOnRegions h s)
    {P P' : Loops k E} (hP : P.IsReparam P')
    (hlen : ∀ i, P'.len i ≤ P.len i + n ∧ P.len i ≤ P'.len i + n) (hn : 1 ≤ n) :
    Moves h s M K n P P' := by
  have hback := Follows.reverse (g := id) (fun _ => rfl) P.per_pos hP
  refine ⟨⟨hP.simpleFamily Function.injective_id, hback.simpleFamily Function.injective_id⟩, hlen,
    fun hs hM u u' hu hu' => ?_⟩
  refine (Loops.IsImageUnder.slidesWithin hM2 hg hh hs (fun i => ?_) hu (hP.trans hu')).mono
    (Nat.le_mul_of_pos_left K hn)
  have := hM i
  have : P.len i * (s.card + 1) ≤ (P.len i + P'.len i + n) * (s.card + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

section Insert

variable (P : Loops k E) (i₀ : Fin k) (p : ℕ)

theorem Loops.curve_insert_of_ne (z : E) {i : Fin k} (hi : i ≠ i₀) :
    (P.insert i₀ p z).curve i = P.curve i := by
  simp [Loops.curve, Loops.insert, hi]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Loops.per_insert_of_ne (z : E) {i : Fin k} (hi : i ≠ i₀) :
    (P.insert i₀ p z).per i = P.per i := by
  simp [Loops.per, Loops.insert, hi]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Loops.len_insert_self (z : E) : (P.insert i₀ p z).len i₀ = P.len i₀ + 1 := by
  simp [Loops.insert]

/-- Away from the new vertex and its two edges the curve is the old one, shifted by one. -/
theorem Loops.curve_insert_shift (z : E) {t : ℝ}
    (ht : t ∈ Icc ((p : ℝ) + 1) (p + P.len i₀)) :
    (P.insert i₀ p z).curve i₀ (t + 1) = P.curve i₀ t := by
  obtain ⟨h1, h2⟩ := ht
  rcases h2.eq_or_lt with rfl | h2
  · rw [show (p : ℝ) + P.len i₀ + 1 = ((p + 1 + P.len i₀ : ℕ) : ℤ) by push_cast; ring,
      show (p : ℝ) + P.len i₀ = ((p + P.len i₀ : ℕ) : ℤ) by push_cast; ring]
    rw [Loops.curve, Loops.curve, polyPath_intCast, polyPath_intCast]
    simpa using P.insert_pt_other i₀ p z (r := P.len i₀) 0 (P.len_pos i₀) le_rfl
  · have hf1 : ((p : ℤ) + 1) ≤ ⌊t⌋ := Int.le_floor.2 (by push_cast; exact h1)
    have hf2 : ⌊t⌋ < (p : ℤ) + P.len i₀ := Int.floor_lt.2 (by push_cast; exact h2)
    obtain ⟨r, hr⟩ : ∃ r : ℕ, ⌊t⌋ = p + r :=
      ⟨(⌊t⌋ - p).toNat, by rw [Int.toNat_of_nonneg (by omega)]; ring⟩
    have key : ∀ r : ℕ, 1 ≤ r → r ≤ P.len i₀ →
        (P.insert i₀ p z).pt i₀ (p + 1 + r) = P.pt i₀ (p + r) := fun r h₁ h₂ => by
      simpa using P.insert_pt_other i₀ p z (r := r) 0 h₁ h₂
    simp only [Loops.curve, polyPath, Int.fract_add_one, Int.floor_add_one, hr]
    rw [show (p : ℤ) + r + 1 + 1 = p + 1 + (r + 1 : ℕ) by push_cast; ring,
      show (p : ℤ) + r + 1 = p + 1 + r by ring, key r (by omega) (by omega),
      key (r + 1) (by omega) (by omega)]
    push_cast
    rw [show (p : ℤ) + (r + 1) = p + 1 + r by ring]

/-- On the two new edges the curve is linear. -/
theorem Loops.curve_insert_window (z : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (P.insert i₀ p z).curve i₀ (p + t) = P.pt i₀ p + t • (z - P.pt i₀ p) ∧
      (P.insert i₀ p z).curve i₀ (p + 1 + t) = z + t • (P.pt i₀ (p + 1) - z) := by
  have hmid : (P.insert i₀ p z).pt i₀ (p + 1) = z := by
    simpa using P.insert_pt_mid i₀ p z 0
  refine ⟨?_, ?_⟩
  · have h0 : (P.insert i₀ p z).pt i₀ p = P.pt i₀ p := by
      have := P.insert_pt_other i₀ p z (r := P.len i₀) (-1) (P.len_pos i₀) le_rfl
      rw [P.periodic] at this
      rw [← this]
      congr 1
      push_cast
      ring
    have := (P.insert i₀ p z).curve_edge i₀ p ht
    push_cast at this
    rw [this, h0, hmid]
  · have h2 : (P.insert i₀ p z).pt i₀ (p + 1 + 1) = P.pt i₀ (p + 1) := by
      simpa using P.insert_pt_other i₀ p z (r := 1) 0 le_rfl (P.len_pos i₀)
    have := (P.insert i₀ p z).curve_edge i₀ (p + 1) ht
    push_cast at this
    rw [this, hmid, h2]

/-- **Inserting a point of an edge keeps the curves.** -/
theorem Loops.isReparam_insert (hp : p + 1 < P.len i₀) {z : E}
    (hz : z ∈ openSegment ℝ (P.pt i₀ p) (P.pt i₀ (p + 1))) :
    P.IsReparam (P.insert i₀ p z) := by
  intro i
  rcases ne_or_eq i i₀ with hi | rfl
  · rw [P.curve_insert_of_ne i₀ p z hi, P.per_insert_of_ne i₀ p z hi]
    exact ⟨id, continuous_id, strictMono_id, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨u, α, hu, hα, huα, hz⟩ := hz
  have hα1 : α < 1 := by linarith
  have hz' : z = P.pt i p + α • (P.pt i (p + 1) - P.pt i p) := by
    rw [← hz, show u = 1 - α by linarith]; module
  set n := P.len i
  have hn : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by positivity
  let res : ℤ → ℤ := fun j => (j - (p + 1)) % ((n + 1 : ℕ) : ℤ)
  let quo : ℤ → ℤ := fun j => (j - (p + 1)) / ((n + 1 : ℕ) : ℤ)
  let T : ℤ → ℝ := fun j =>
    (if res j = 0 then (p : ℝ) + α else (p : ℝ) + res j) + quo j * n
  have hres : ∀ j, 0 ≤ res j ∧ res j ≤ n := fun j => by
    have h0 := Int.emod_nonneg (j - (p + 1)) hn.ne'
    have h1 := Int.emod_lt_of_pos (j - (p + 1)) hn
    refine ⟨h0, ?_⟩
    show (j - (p + 1)) % _ ≤ _
    omega
  have hsucc : ∀ j, res j < n ∧ res (j + 1) = res j + 1 ∧ quo (j + 1) = quo j ∨
      res j = n ∧ res (j + 1) = 0 ∧ quo (j + 1) = quo j + 1 := fun j => by
    have hd := Int.emod_add_mul_ediv (j - (p + 1)) ((n + 1 : ℕ) : ℤ)
    have := hres j
    simp only [res, quo] at *
    rw [show j + 1 - (↑p + 1) = (j - (↑p + 1)) % ((n + 1 : ℕ) : ℤ) + 1 +
      ((n + 1 : ℕ) : ℤ) * ((j - (↑p + 1)) / ((n + 1 : ℕ) : ℤ)) by linarith]
    rw [Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ hn.ne']
    rcases lt_or_eq_of_le this.2 with hlt | heq
    · exact .inl ⟨hlt, Int.emod_eq_of_lt (by omega) (by omega),
        by rw [Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]⟩
    · refine .inr ⟨heq, ?_, ?_⟩ <;> rw [heq] <;> push_cast
      · exact Int.emod_self
      · rw [Int.ediv_self (by omega)]; ring
  have hint : ∀ m : ℤ, P.curve i m = P.pt i m := fun m => polyPath_intCast _ m
  have hval : ∀ j, (P.insert i p z).pt i j = P.curve i (T j) := fun j => by
    simp only [T]
    rw [P.curve_add_mul]
    simp only [Loops.insert, if_true, res, n]
    split_ifs with h0
    · have := P.curve_edge i p (t := α) ⟨hα.le, hα1.le⟩
      push_cast at this
      rw [this, hz']
    · rw [← hint]
      push_cast
      rfl
  have haff : ∀ a b : ℝ, ∀ K : ℤ, (K : ℝ) ≤ a → a ≤ K + 1 → (K : ℝ) ≤ b → b ≤ K + 1 →
      ∀ t ∈ Icc (0 : ℝ) 1,
        P.curve i (a + t * (b - a)) = P.curve i a + t • (P.curve i b - P.curve i a) := by
    intro a b K ha ha' hb hb' t ht
    simp only [Loops.curve]
    rw [polyPath_of_mem _ ha ha', polyPath_of_mem _ hb hb',
      polyPath_of_mem (P.pt i) (k := K) (x := a + t * (b - a)) (by nlinarith [ht.1, ht.2])
        (by nlinarith [ht.1, ht.2])]
    module
  have hTm : StrictMono T := by
    refine strictMono_int_of_lt_succ fun j => ?_
    have h1 : (res j : ℝ) ≤ n := by exact_mod_cast (hres j).2
    rcases hsucc j with ⟨hlt, hr, hq⟩ | ⟨heq, hr, hq⟩ <;> simp only [T, hr, hq]
    · have : ((res j + 1 : ℤ) : ℝ) = res j + 1 := by push_cast; ring
      rw [if_neg (show res j + 1 ≠ 0 by have := (hres j).1; omega), this]
      split_ifs with h0
      · rw [h0]; push_cast; linarith
      · linarith
    · have hn1 : (res j : ℝ) = n := by exact_mod_cast heq
      rw [if_neg (show res j ≠ 0 by omega), hn1]
      simp only [if_true]
      push_cast
      linarith
  have hTp : ∀ j, T (j + (n + 1 : ℕ)) = T j + n := by
    intro j
    have hq : quo (j + (n + 1 : ℕ)) = quo j + 1 := by
      simp only [quo]
      rw [show j + ((n + 1 : ℕ) : ℤ) - (p + 1) = j - (p + 1) + 1 * ((n + 1 : ℕ) : ℤ) by ring,
        Int.add_mul_ediv_right _ _ hn.ne']
    have hr : res (j + (n + 1 : ℕ)) = res j := by
      simp only [res]
      rw [add_sub_right_comm, Int.add_emod_right]
    simp only [T, hq, hr]
    push_cast
    ring
  have hW : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, id (P.curve i (T j + t * (T (j + 1) - T j))) =
      (P.insert i p z).pt i j +
        t • ((P.insert i p z).pt i (j + 1) - (P.insert i p z).pt i j) := by
    intro j t ht
    rw [hval, hval, id_eq]
    have h0 := (hres j).1
    have h1 : (res j : ℝ) ≤ n := by exact_mod_cast (hres j).2
    rcases hsucc j with ⟨hlt, hr, hq⟩ | ⟨heq, hr, hq⟩
    · have h2 : (res j : ℝ) + 1 ≤ n := by exact_mod_cast hlt
      by_cases hz0 : res j = 0
      · refine haff _ _ (p + quo j * n) ?_ ?_ ?_ ?_ t ht <;>
          simp only [T, hr, hq, hz0, zero_add, one_ne_zero, if_false, if_true] <;> push_cast <;>
          linarith
      · refine haff _ _ (p + res j + quo j * n) ?_ ?_ ?_ ?_ t ht <;>
          simp only [T, hr, hq, hz0, show res j + 1 ≠ 0 by omega, if_false] <;> push_cast <;>
          linarith
    · have hn1 : (res j : ℝ) = n := by exact_mod_cast heq
      refine haff _ _ (p + n + quo j * n) ?_ ?_ ?_ ?_ t ht <;>
        simp only [T, hr, hq, heq, show (n : ℤ) ≠ 0 by omega, if_false, if_true] <;> push_cast <;>
        linarith
  obtain ⟨φ, hc, hm, hp', hφ⟩ := exists_follows_of_breaks (id : E → E) (P.curve i)
    (M := n + 1) T hTm hTp ((P.insert i p z).pt i) hW
  refine ⟨φ, hc, hm, fun t => ?_, hφ⟩
  simp [Loops.per, P.len_insert_self, ← hp', n]

end Insert

end LowDimensionalTopology.Tower
