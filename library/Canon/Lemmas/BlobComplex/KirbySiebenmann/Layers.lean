/-
Homeomorphisms of a disc times a torus, cut along a wall and moved.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Isotopic
import Canon.Lemmas.PL.SelectionAlgebra

/-!
# Layers

A piecewise-linear homeomorphism of a disc times a torus that fixes a wall across the disc is the
product of its parts on the two sides, and a part can be moved along the disc.  So a layer that is
inserted into a homeomorphism changes its isotopy class by the class of the layer.

## Main definitions

* `KirbySiebenmann.shift i r g`: the homeomorphism `g` moved along the direction `i`.

## Main results

* `KirbySiebenmann.exists_cut`: the part of a homeomorphism below a wall that it fixes.
* `KirbySiebenmann.isIsotopic_one_of_layer`: a layer that makes no difference is isotopic to the
  identity.
-/

open Set PL

namespace KirbySiebenmann

variable {ι : Type*} [Finite ι] {T : Set ι} {i : ι}

/-- Isotopies between products with fixed factors on both sides. -/
theorem IsIsotopic.mul_mul {f g a b : (ι → ℝ) ≃ₜ (ι → ℝ)} (h : IsIsotopic T f g)
    (ha : a ∈ torusGroup T) (hb : b ∈ torusGroup T) : IsIsotopic T (a * f * b) (a * g * b) :=
  h.mul ha.1 hb.1 fun _ he => mul_mem (mul_mem ha he) hb

/-- A homeomorphism that fixes a wall preserves its sides. -/
theorem apply_le_iff (hi : i ∉ T) {g : (ι → ℝ) ≃ₜ (ι → ℝ)} (hg : g ∈ torusGroup T) {a : ℝ}
    (ha : 0 < a) (hw : ∀ x : ι → ℝ, x i = a → g x = x) (x : ι → ℝ) : g x i ≤ a ↔ x i ≤ a := by
  have key {g : (ι → ℝ) ≃ₜ (ι → ℝ)} (hg : g ∈ torusGroup T) (hw : ∀ x : ι → ℝ, x i = a → g x = x)
      {x : ι → ℝ} (hx : x i < a) : g x i < a := by
    by_contra! h
    have h0 : g 0 = 0 := hg.2.2 0 i hi (by simp)
    have hs : Convex ℝ {x : ι → ℝ | x i < a} :=
      convex_halfSpace_lt (LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).isLinear a
    obtain ⟨y, hy, hya⟩ := hs.isPreconnected.intermediate_value (f := fun x => g x i) (a := 0)
      (b := x) ha hx (by fun_prop) ⟨by simpa [h0] using ha.le, h⟩
    exact hy.ne ((congrFun (g.injective (hw _ hya)) i).symm.trans hya)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h.lt_or_eq with h | h
    · have := key (inv_mem hg) (fun x hx => g.symm_apply_eq.2 (hw x hx).symm) h
      exact ((congrFun (g.symm_apply_apply x) i).symm.trans_lt this).le
    · exact (congrFun (g.injective (hw _ h)) i).symm.trans_le h.le
  · rcases h.lt_or_eq with h | h
    · exact (key hg hw h).le
    · rw [hw x h, h]

/-- The part of a homeomorphism below a wall that it fixes. -/
theorem exists_cut (hi : i ∉ T) {g : (ι → ℝ) ≃ₜ (ι → ℝ)} (hg : g ∈ torusGroup T) {a : ℝ}
    (ha : 0 < a) (hw : ∀ x : ι → ℝ, x i = a → g x = x) :
    ∃ e ∈ torusGroup T, (∀ x : ι → ℝ, x i ≤ a → e x = g x) ∧ ∀ x : ι → ℝ, a < x i → e x = x := by
  have h := apply_le_iff hi hg ha hw
  have h' (x : ι → ℝ) : g.symm x i ≤ a ↔ x i ≤ a := by rw [← h, g.apply_symm_apply]
  have hw' (x : ι → ℝ) (hx : x i = a) : g.symm x = x := g.symm_apply_eq.2 (hw x hx).symm
  have hc {f : (ι → ℝ) → ι → ℝ} (hf : Continuous f) (hw : ∀ x : ι → ℝ, x i = a → f x = x) :
      Continuous fun x : ι → ℝ => if x i ≤ a then f x else x :=
    hf.if_le continuous_id (continuous_apply i) continuous_const hw
  refine ⟨⟨⟨fun x => if x i ≤ a then g x else x, fun x => if x i ≤ a then g.symm x else x,
    fun x => ?_, fun x => ?_⟩, hc g.continuous hw, hc g.symm.continuous hw'⟩, ⟨fun x => ?_,
      fun v x hv => ?_, fun x j hj hx => ?_⟩, fun x hx => if_pos hx, fun x hx => if_neg hx.not_ge⟩
  · by_cases hx : x i ≤ a <;> simp [hx, h]
  · by_cases hx : x i ≤ a <;> simp [hx, h']
  · exact (hg.1 x).ite (isAffineSelectionAt_affine (.id ℝ _)) _
  · change (if (x + fun j => (v j : ℝ)) i ≤ a then g _ else _) = (if x i ≤ a then g x else x) + _
    rw [hg.2.1 v x hv, Pi.add_apply, hv i hi, Int.cast_zero, add_zero]
    split_ifs <;> rfl
  · exact ite_eq_right_iff.2 fun _ => hg.2.2 x j hj hx

/-- The homeomorphism moved along the direction `i`. -/
noncomputable def shift [DecidableEq ι] (i : ι) (r : ℝ) (g : (ι → ℝ) ≃ₜ (ι → ℝ)) :
    (ι → ℝ) ≃ₜ (ι → ℝ) :=
  .addRight (Pi.single i r) * g * .addRight (-Pi.single i r)

omit [Finite ι] in
/-- The values of the moved homeomorphism. -/
theorem shift_apply [DecidableEq ι] (r : ℝ) (g : (ι → ℝ) ≃ₜ (ι → ℝ)) (x : ι → ℝ) :
    shift i r g x = g (x - Pi.single i r) + Pi.single i r := by
  rw [sub_eq_add_neg]
  rfl

/-- A homeomorphism with support below `b` stays in the group if it is moved upwards. -/
theorem shift_mem [DecidableEq ι] (hi : i ∉ T) {g : (ι → ℝ) ≃ₜ (ι → ℝ)} (hg : g ∈ torusGroup T)
    {b r : ℝ} (hb : ∀ x : ι → ℝ, b ≤ x i → g x = x) (hr : 0 ≤ r) (hbr : b + r ≤ 1) :
    shift i r g ∈ torusGroup T := by
  refine ⟨fun x => ?_, fun v x hv => ?_, fun x j hj hx => ?_⟩
  · have h : IsAffineSelectionAt id (fun x : ι → ℝ => x - Pi.single i r) x :=
      (isAffineSelectionAt_affine (ι := id) (.id ℝ (ι → ℝ))).sub (isAffineSelectionAt_const _)
    have h2 := ((hg.1 _).comp h (by fun_prop)).add (isAffineSelectionAt_const (Pi.single i r))
    exact h2.congr_of_eventuallyEq (.of_forall fun y => shift_apply r g y)
  · rw [shift_apply, shift_apply, add_sub_right_comm, hg.2.1 v _ hv]
    abel
  · have h : g (x - Pi.single i r) = x - Pi.single i r := by
      by_cases hji : j = i
      · subst hji
        by_cases h : x j ≤ 0
        · exact hg.2.2 _ j hj fun h' => by
            have := h'.1
            simp at this
            linarith
        · have : 1 ≤ x j := le_of_not_gt fun h' => hx ⟨lt_of_not_ge h, h'⟩
          exact hb _ (by simp; linarith)
      · exact hg.2.2 _ j hj (by simpa [hji] using hx)
    rw [shift_apply, h, sub_add_cancel]

/-- A homeomorphism with support below `b` can be moved upwards. -/
theorem isIsotopic_shift [DecidableEq ι] (hi : i ∉ T) {g : (ι → ℝ) ≃ₜ (ι → ℝ)}
    (hg : g ∈ torusGroup T) {b r : ℝ} (hb : ∀ x : ι → ℝ, b ≤ x i → g x = x) (hr : 0 ≤ r)
    (hbr : b + r ≤ 1) : IsIsotopic T g (shift i r g) := by
  let θ (t : ℝ) : ℝ := max 0 (min t 1) * r
  have hθ (t : ℝ) : θ t ∈ Icc 0 r :=
    ⟨by positivity, mul_le_of_le_one_left hr (max_le zero_le_one (min_le_right _ _))⟩
  have hc : Continuous fun p : ℝ × (ι → ℝ) => (Pi.single i (θ p.1) : ι → ℝ) :=
    (continuous_single i).comp (by fun_prop)
  refine isIsotopic_iff.2 ⟨fun p => g (p.2 - Pi.single i (θ p.1)) + Pi.single i (θ p.1),
    (g.continuous.comp (continuous_snd.sub hc)).add hc, fun p => ?_, fun t => ⟨_, shift_mem hi hg hb
      (hθ t).1 (by linarith [(hθ t).2]), shift_apply _ _⟩, fun x => ?_, fun x => ?_⟩
  · have h1 : IsAffineSelectionAt id (fun p : ℝ × (ι → ℝ) => p.1) p :=
      isAffineSelectionAt_affine (ι := id) (AffineMap.fst : ℝ × (ι → ℝ) →ᵃ[ℝ] ℝ)
    have h2 : IsAffineSelectionAt id (fun p : ℝ × (ι → ℝ) => p.2) p :=
      isAffineSelectionAt_affine (ι := id) (AffineMap.snd : ℝ × (ι → ℝ) →ᵃ[ℝ] ι → ℝ)
    have h3 : IsAffineSelectionAt id (fun p : ℝ × (ι → ℝ) => (Pi.single i (θ p.1) : ι → ℝ)) p :=
      (((isAffineSelectionAt_const 0).max (h1.min (isAffineSelectionAt_const 1))).mul_const
        r).linear (LinearMap.single ℝ (fun _ : ι => ℝ) i)
    exact ((hg.1 _).comp (h2.sub h3) (continuous_snd.sub hc).continuousAt).add h3
  · simp [θ]
  · simp [θ, shift_apply]

/-- The end of an isotopy lies in the group. -/
theorem IsIsotopic.mem_right {f g : (ι → ℝ) ≃ₜ (ι → ℝ)} (h : IsIsotopic T f g) :
    g ∈ torusGroup T := by
  obtain ⟨F, -, -, hT, -, h1⟩ := isIsotopic_iff.1 h
  obtain ⟨e, he, h⟩ := hT 1
  rwa [← show e = g from Homeomorph.ext fun x => (h x).trans (h1 x)]

/-- **Cancellation.**  Let `g` and `g'` be isotopic to the identity and agree below a wall that they
fix, and let `g'` be `f` in a layer above the wall and `g` beyond it.  Then `f` is isotopic to the
identity. -/
theorem isIsotopic_one_of_layer [DecidableEq ι] (hi : i ∉ T) {f g g' : (ι → ℝ) ≃ₜ (ι → ℝ)}
    (hf : f ∈ torusGroup T) (hg : IsIsotopic T 1 g) (hg' : IsIsotopic T 1 g') {a ε : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (haε : a + ε < 1) (hfε : ∀ x : ι → ℝ, ε ≤ x i → f x = x)
    (hw : ∀ x : ι → ℝ, x i = a → g x = x) (h1 : ∀ x : ι → ℝ, x i ≤ a → g' x = g x)
    (h2 : ∀ x : ι → ℝ, x i ∈ Icc a (a + ε) → g' x = shift i a f x)
    (h3 : ∀ x : ι → ℝ, a + ε ≤ x i → g' x = shift i ε g x) : IsIsotopic T 1 f := by
  have hgm := hg.mem_right
  have hgm' := hg'.mem_right
  have hw' (x : ι → ℝ) (hx : x i = a) : g' x = x := (h1 x hx.le).trans (hw x hx)
  obtain ⟨A, hA, hA1, hA2⟩ := exists_cut hi hgm ha hw
  have hB (x : ι → ℝ) (hx : x i ≤ a) : (A⁻¹ * g) x = x := A.symm_apply_eq.2 (hA1 x hx).symm
  have hB' (x : ι → ℝ) (hx : x i ≤ a) : (A⁻¹ * g') x = x :=
    A.symm_apply_eq.2 ((h1 x hx).trans (hA1 x hx).symm)
  have hC (x : ι → ℝ) (hx : a < x i) : (A⁻¹ * g) x = g x := A.symm_apply_eq.2
    (hA2 _ (lt_of_not_ge fun h => hx.not_ge ((apply_le_iff hi hgm ha hw x).1 h))).symm
  have hC' (x : ι → ℝ) (hx : a < x i) : (A⁻¹ * g') x = g' x := A.symm_apply_eq.2
    (hA2 _ (lt_of_not_ge fun h => hx.not_ge ((apply_le_iff hi hgm' ha hw' x).1 h))).symm
  have hBm := mul_mem (inv_mem hA) hgm
  have hb (x : ι → ℝ) (hx : 1 - ε ≤ x i) : (A⁻¹ * g) x = x := by
    have h := h3 (x + Pi.single i ε) (by simp; linarith)
    rw [hgm'.2.2 _ i hi (by simp; intro; linarith), shift_apply, add_sub_cancel_right] at h
    rw [hC x (by linarith), ← add_right_cancel h]
  have key : A⁻¹ * g' = shift i a f * shift i ε (A⁻¹ * g) := by
    ext1 x
    change _ = shift i a f (shift i ε (A⁻¹ * g) x)
    rcases le_or_gt (x i) (a + ε) with hx | hx
    · have h4 : shift i ε (A⁻¹ * g) x = x := by
        rw [shift_apply, hB _ (by simp; linarith), sub_add_cancel]
      rw [h4]
      rcases le_or_gt (x i) a with hx' | hx'
      · rw [hB' x hx', shift_apply, hf.2.2 _ i hi (by simp [hx']), sub_add_cancel]
      · rw [hC' x hx', h2 x ⟨hx'.le, hx⟩]
    · have h4 : a < (x - Pi.single i ε : ι → ℝ) i := by simp; linarith
      have h5 := lt_of_not_ge fun h => h4.not_ge ((apply_le_iff hi hgm ha hw _).1 h)
      have h6 : shift i ε (A⁻¹ * g) x = shift i ε g x := by rw [shift_apply, shift_apply, hC _ h4]
      rw [hC' x (by linarith), h3 x hx.le, h6, shift_apply a, hfε _ (by
        rw [shift_apply]; simp; linarith), sub_add_cancel]
  have h4 : IsIsotopic T (A⁻¹ * g) (A⁻¹ * g') := by
    simpa using (hg.symm.trans hg').mul_mul (inv_mem hA) (one_mem _)
  have h5 := isIsotopic_shift hi hBm hb hε.le (by linarith)
  have h6 := (h4.symm.trans h5).mul_mul (one_mem _) (inv_mem h5.mem_right)
  rw [key, one_mul, mul_inv_cancel_right, one_mul, mul_inv_cancel] at h6
  exact h6.symm.trans (isIsotopic_shift hi hf hfε ha.le (by linarith)).symm

omit [Finite ι] in
/-- The moved homeomorphism in stretched coordinates. -/
theorem toCover_shift [DecidableEq ι] (c : ℝˣ) (r : ℝ) (g : (ι → ℝ) ≃ₜ (ι → ℝ)) :
    toCover (Pi.mulSingle i c) (shift i r g) = shift i (r / c) (toCover (Pi.mulSingle i c) g) := by
  have h (x : ι → ℝ) : stretch (Pi.mulSingle i c) (x - Pi.single i (r / c)) =
      stretch (Pi.mulSingle i c) x - Pi.single i r := by
    ext j
    by_cases hj : j = i
    · subst hj
      have := c.ne_zero
      simp [mul_sub]
      field_simp
    · simp [hj]
  have h' (x : ι → ℝ) : stretch (Pi.mulSingle i c)⁻¹ (x + Pi.single i r) =
      stretch (Pi.mulSingle i c)⁻¹ x + Pi.single i (r / c) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [mul_add, div_eq_inv_mul]
    · simp [hj]
  ext1 x
  rw [toCover_apply, shift_apply, shift_apply, toCover_apply, h', h]

end KirbySiebenmann
