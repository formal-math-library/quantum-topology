import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.BasedMap
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Based maps of the line with a point at infinity

Based maps `ℝ ∪ ∞ → ℝ ∪ ∞` are described by functions on the interval `(-1, 1)`, to which the line
is homeomorphic. The two halves of the pinch map are homotopic to the identity, and the fold of
one half with the reflection of the other is homotopic to the constant map.
-/

open Topology OnePoint Set

namespace ComplementaryLemmas.EquivariantStems

/-- The homeomorphism from the line onto the interval `(-1, 1)`. -/
noncomputable def squash (s : ℝ) : ℝ := s / (1 + |s|)

/-- The inverse of `squash`. -/
noncomputable def unsquash (w : ℝ) : ℝ := w / (1 - |w|)

lemma abs_squash (s : ℝ) : |squash s| = |s| / (1 + |s|) := by
  rw [squash, abs_div, abs_of_pos (by positivity : 0 < 1 + |s|)]

lemma abs_squash_lt (s : ℝ) : |squash s| < 1 := by
  rw [abs_squash, div_lt_one (by positivity)]
  linarith

lemma unsquash_squash (s : ℝ) : unsquash (squash s) = s := by
  have h : 0 < 1 + |s| := by positivity
  rw [unsquash, abs_squash, squash]
  field_simp
  ring

lemma squash_unsquash {w : ℝ} (h : |w| < 1) : squash (unsquash w) = w := by
  have h' : 0 < 1 - |w| := by linarith
  rw [squash, unsquash, abs_div, abs_of_pos h']
  field_simp
  ring

lemma squash_neg (s : ℝ) : squash (-s) = -squash s := by
  rw [squash, squash, abs_neg, neg_div]

lemma continuous_squash : Continuous squash :=
  continuous_id.div₀ (by fun_prop) fun s => by positivity

lemma continuousOn_unsquash : ContinuousOn unsquash {w | |w| < 1} :=
  continuousOn_id.div₀ (by fun_prop) fun w (hw : |w| < 1) => by linarith

lemma isOpenEmbedding_squash : IsOpenEmbedding squash := by
  refine .of_continuous_injective_isOpenMap continuous_squash
    (Function.LeftInverse.injective unsquash_squash) fun U hU => ?_
  have e : squash '' U = {w | |w| < 1} ∩ unsquash ⁻¹' U := by
    ext w
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨abs_squash_lt s, by simpa [unsquash_squash] using hs⟩
    · rintro ⟨h, h'⟩
      exact ⟨unsquash w, h', squash_unsquash h⟩
  rw [e]
  exact continuousOn_unsquash.isOpen_inter_preimage
    (isOpen_lt continuous_abs continuous_const) hU

namespace BasedMap

/-- The based map of the line that corresponds to a function `φ` on the interval `(-1, 1)`; the
points that leave the interval go to `∞`. -/
noncomputable def ofInterval (φ : ℝ → ℝ) : BasedMap ℝ ℝ :=
  ⟨fun s => if |φ (squash s)| < 1 then ((unsquash (φ (squash s)) : ℝ) : OnePoint ℝ) else ∞⟩

lemma ofInterval_of_lt {φ : ℝ → ℝ} {s : ℝ} (h : |φ (squash s)| < 1) :
    ofInterval φ s = (unsquash (φ (squash s)) : ℝ) := if_pos h

lemma ofInterval_of_le {φ : ℝ → ℝ} {s : ℝ} (h : 1 ≤ |φ (squash s)|) : ofInterval φ s = ∞ :=
  if_neg h.not_gt

lemma ofInterval_id : ofInterval id = 1 := ext fun s => by
  rw [ofInterval_of_lt (abs_squash_lt s), id, unsquash_squash]; rfl

lemma ofInterval_neg : ofInterval (fun w => -w) = ofFun fun s => -s := ext fun s => by
  rw [ofInterval_of_lt (by simpa using abs_squash_lt s), ← squash_neg, unsquash_squash]; rfl

lemma ofInterval_mul {φ ψ : ℝ → ℝ} (h : ∀ w, 1 ≤ |w| → 1 ≤ |φ w|) :
    ofInterval φ * ofInterval ψ = ofInterval (φ ∘ ψ) := ext fun s => by
  rw [mul_apply]
  by_cases hs : |ψ (squash s)| < 1
  · rw [ofInterval_of_lt hs, extend_coe]
    simp only [ofInterval, squash_unsquash hs, Function.comp_apply]
  · rw [ofInterval_of_le (not_lt.1 hs), extend_infty]
    exact (ofInterval_of_le (φ := φ ∘ ψ) (h _ (not_lt.1 hs))).symm

lemma isFamily_ofInterval {T : Type*} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    {φ : T → ℝ → ℝ} (hφ : Continuous fun p : T × ℝ => φ p.1 p.2)
    (h : ∀ t w, |w| = 1 → 1 ≤ |φ t w|) : IsFamily fun t => ofInterval (φ t) := by
  have e (S : Set ℝ) : {p : T × ℝ | ofInterval (φ p.1) p.2 ∈ ((↑) '' S : Set (OnePoint ℝ))} =
      Prod.map id squash ⁻¹' {p : T × ℝ | φ p.1 p.2 ∈ squash '' S} := by
    ext ⟨t, s⟩
    simp only [mem_ofPred_eq, mem_preimage, Prod.map_apply, id]
    by_cases hs : |φ t (squash s)| < 1
    · rw [ofInterval_of_lt hs, coe_injective.mem_set_image]
      exact ⟨fun h => ⟨_, h, squash_unsquash hs⟩, fun ⟨u, hu, hu'⟩ => by
        rwa [← hu', unsquash_squash]⟩
    · rw [ofInterval_of_le (not_lt.1 hs)]
      exact iff_of_false (by simp) fun ⟨u, _, hu⟩ => hs (hu ▸ abs_squash_lt u)
  have hi : IsOpenEmbedding (Prod.map id squash : T × ℝ → T × ℝ) :=
    IsOpenEmbedding.id.prodMap isOpenEmbedding_squash
  rw [isFamily_iff]
  refine ⟨fun U hU => ?_, fun K hK => ?_⟩
  · rw [e]
    exact ((isOpenEmbedding_squash.isOpenMap _ hU).preimage hφ).preimage hi.continuous
  · have hK' := hK.image continuous_squash
    have e' : {p : T × ℝ | ofInterval (φ p.1) p.2 ∈ ((↑) '' K : Set (OnePoint ℝ))} =
        Prod.map id squash ⁻¹' ((univ ×ˢ Icc (-1) 1) ∩ {p : T × ℝ | φ p.1 p.2 ∈ squash '' K}) := by
      rw [e]
      ext ⟨t, s⟩
      have := abs_lt.1 (abs_squash_lt s)
      simp [this.1.le, this.2.le]
    rw [e']
    refine (hi.isInducing.isCompact_preimage_iff ?_).2
      ((isCompact_univ.prod isCompact_Icc).inter_right (hK'.isClosed.preimage hφ))
    rintro ⟨t, w⟩ ⟨⟨-, hw⟩, u, hu, hu'⟩
    have h1 : |w| < 1 := by
      refine lt_of_le_of_ne (abs_le.2 hw) fun h2 => ?_
      exact (h t w h2).not_gt (hu' ▸ abs_squash_lt u)
    exact ⟨(t, unsquash w), by simp [squash_unsquash h1]⟩

/-- The first half of the pinch map: the positive half line is stretched over the line, the other
points go to `∞`. -/
noncomputable def pinchRight : BasedMap ℝ ℝ := ofInterval fun w => 2 * w - 1

/-- The second half of the pinch map: the negative half line is stretched over the line, the other
points go to `∞`. -/
noncomputable def pinchLeft : BasedMap ℝ ℝ := ofInterval fun w => 2 * w + 1

lemma pinch_disj : Disj pinchRight pinchLeft := fun s => by
  rcases le_total (squash s) 0 with h | h
  · exact Or.inl (ofInterval_of_le (by rw [abs_of_neg] <;> linarith))
  · exact Or.inr (ofInterval_of_le (by rw [abs_of_pos] <;> linarith))

/-- The homotopy from the identity to `pinchRight`. -/
noncomputable def pinchRightHomotopy (t : unitInterval) : BasedMap ℝ ℝ :=
  ofInterval fun w => (1 + t) * w - t

lemma isFamily_pinchRightHomotopy : IsFamily pinchRightHomotopy := by
  refine isFamily_ofInterval (by fun_prop) fun t w hw => ?_
  have := t.2.1
  rcases (abs_eq zero_le_one).1 hw with rfl | rfl
  · simp
  · rw [abs_of_neg] <;> linarith

lemma pinchRightHomotopy_zero : pinchRightHomotopy 0 = 1 := by
  simp only [pinchRightHomotopy, Icc.coe_zero, add_zero, one_mul, sub_zero]
  exact ofInterval_id

lemma pinchRightHomotopy_one : pinchRightHomotopy 1 = pinchRight := by
  norm_num [pinchRightHomotopy, pinchRight]

/-- The homotopy from the identity to `pinchLeft`. -/
noncomputable def pinchLeftHomotopy (t : unitInterval) : BasedMap ℝ ℝ :=
  ofInterval fun w => (1 + t) * w + t

lemma isFamily_pinchLeftHomotopy : IsFamily pinchLeftHomotopy := by
  refine isFamily_ofInterval (by fun_prop) fun t w hw => ?_
  have := t.2.1
  rcases (abs_eq zero_le_one).1 hw with rfl | rfl
  · rw [abs_of_pos] <;> linarith
  · rw [abs_of_neg] <;> linarith

lemma pinchLeftHomotopy_zero : pinchLeftHomotopy 0 = 1 := by
  simp only [pinchLeftHomotopy, Icc.coe_zero, add_zero, one_mul]
  exact ofInterval_id

lemma pinchLeftHomotopy_one : pinchLeftHomotopy 1 = pinchLeft := by
  norm_num [pinchLeftHomotopy, pinchLeft]

/-- The homotopy from the fold of the pinch map with one half reflected to the constant map. -/
noncomputable def foldHomotopy (t : unitInterval) : BasedMap ℝ ℝ :=
  ofInterval fun w => 2 * |w| - 1 + 2 * t

lemma isFamily_foldHomotopy : IsFamily foldHomotopy := by
  refine isFamily_ofInterval (by fun_prop) fun t w hw => ?_
  have := t.2.1
  rw [hw, abs_of_pos] <;> linarith

lemma foldHomotopy_zero :
    foldHomotopy 0 = pinchRight.union ((ofFun fun s => -s).comp pinchLeft) := ext fun s => by
  have h : (ofFun fun s => -s).comp pinchLeft = ofInterval fun w => -(2 * w + 1) := by
    rw [← ofInterval_neg]
    exact ofInterval_mul fun w hw => by simpa using hw
  rw [h]
  have := abs_lt.1 (abs_squash_lt s)
  rcases le_total (squash s) 0 with h | h
  · have h1 : pinchRight s = ∞ := ofInterval_of_le (by rw [abs_of_neg] <;> linarith)
    rw [union_of_left h1]
    simp only [foldHomotopy, ofInterval, Icc.coe_zero, abs_of_nonpos h]
    ring_nf
  · have h1 : ofInterval (fun w => -(2 * w + 1)) s = ∞ :=
      ofInterval_of_le (by rw [abs_of_neg] <;> linarith)
    rw [union_of_right h1]
    simp only [foldHomotopy, ofInterval, Icc.coe_zero, abs_of_nonneg h, pinchRight]
    ring_nf

lemma foldHomotopy_one : foldHomotopy 1 = 0 := ext fun s => by
  refine ofInterval_of_le ?_
  have := abs_nonneg (squash s)
  rw [Icc.coe_one, abs_of_pos] <;> linarith

/-! ### Rotations of the plane -/

/-- The rotation of the plane by `t` right angles. -/
noncomputable def rotate (t : unitInterval) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos (t * (Real.pi / 2)) * p.1 + Real.sin (t * (Real.pi / 2)) * p.2,
    -Real.sin (t * (Real.pi / 2)) * p.1 + Real.cos (t * (Real.pi / 2)) * p.2)

lemma isFamily_rotate : IsFamily fun t => ofFun (rotate t) := by
  refine isFamily_ofFun_of_leftInverse (g := fun t p =>
    (Real.cos (t * (Real.pi / 2)) * p.1 - Real.sin (t * (Real.pi / 2)) * p.2,
      Real.sin (t * (Real.pi / 2)) * p.1 + Real.cos (t * (Real.pi / 2)) * p.2))
    (by unfold rotate; fun_prop) (by fun_prop) fun t p => ?_
  have := Real.sin_sq_add_cos_sq (t * (Real.pi / 2))
  refine Prod.ext ?_ ?_
  · simp only [rotate]; linear_combination p.1 * this
  · simp only [rotate]; linear_combination p.2 * this

lemma rotate_zero : rotate 0 = id := funext fun p => by simp [rotate]

lemma rotate_one (p : ℝ × ℝ) : rotate 1 p = (p.2, -p.1) := by simp [rotate]

end BasedMap

end ComplementaryLemmas.EquivariantStems
