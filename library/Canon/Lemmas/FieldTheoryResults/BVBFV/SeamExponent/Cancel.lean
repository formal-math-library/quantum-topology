/-
Cancelling the pairs at many residual coordinates of one piece.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Induction
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamExponent.Stripped

/-!
# Cancelling the pairs at many residual coordinates

Let `U P Q` be a family of functions of two lists, such that cancelling the pairs at an entry `y` of
the first side changes `U P Q` into members with one more entry in `P` or `Q`, plus the product with
a functional of one entry.  If `U P Q` vanishes at each order for long `P ++ Q`, then cancelling the
pairs at many entries of the first side gives zero at each order.  So the sum of `U [] []` over the
divisions of a list has the quadratic function of the pairs as exponent.

## Main results

* `FieldTheoryResults.BVBFV.coeff_strippedAll_inl_eq_zero`
* `FieldTheoryResults.BVBFV.hasExponent_of_family`: **the exponent from a family of functions.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV

section General

variable {W₁ W₂ : GradedSpace.{0}} {S : W₁.Point → W₂.Point → StateRing}

/-- Cancelling at entries of the first side is linear. -/
theorem strippedAll_inl_add_smul (xs : List W₁.Point) (r : StateRing)
    (w w' : List W₁.Point → List W₂.Point → StateRing) :
    strippedAll S (xs.map Sum.inl) (r • w + w') =
      r • strippedAll S (xs.map Sum.inl) w + strippedAll S (xs.map Sum.inl) w' := by
  induction xs generalizing w w' with
  | nil => rfl
  | cons y xs ih =>
    exact (congrArg (strippedAll S (xs.map Sum.inl)) (strippedLeft_add_smul S y r w w')).trans
      (ih _ _)

/-- Cancelling at entries of the first side commutes with a product on this side. -/
theorem exists_strippedAll_outerLeft {d : ℤ} {φ : W₁.Point → StateRing} (hφ : IsLinearOfParity d φ)
    {xs : List W₁.Point} (hxs : ∀ y ∈ xs, φ y = 0)
    (w : List W₁.Point → List W₂.Point → StateRing) :
    ∃ r : StateRing, strippedAll S (xs.map Sum.inl) (outerLeft φ w) =
      r • outerLeft φ (strippedAll S (xs.map Sum.inl) w) := by
  induction xs generalizing w with
  | nil => exact ⟨1, (one_smul _ _).symm⟩
  | cons y xs ih =>
    obtain ⟨hy, hxs⟩ := List.forall_mem_cons.1 hxs
    obtain ⟨r, hr⟩ := ih hxs (strippedLeft S y w)
    set k := koszulSign StateRing (W₁.degree y.1) d
    refine ⟨k * r, ?_⟩
    have h := strippedAll_inl_add_smul (S := S) xs (k - 1) (outerLeft φ (strippedLeft S y w))
      (outerLeft φ (strippedLeft S y w))
    have h1 (v : List W₁.Point → List W₂.Point → StateRing) : (k - 1) • v + v = k • v := by
      rw [sub_smul, one_smul, sub_add_cancel]
    rw [h1, h1, hr, smul_smul] at h
    exact (congrArg (strippedAll S (xs.map Sum.inl)) (strippedLeft_outerLeft hφ hy w)).trans h

variable {U : List W₁.Point → List W₂.Point → List W₁.Point → List W₂.Point → StateRing}
  {p₁ e q : W₁.Point → Prop} {p₂ : W₂.Point → Prop}

/-- **Cancelling the pairs at many entries of the first side gives zero at each order**, in front of
a given list on the second side. -/
theorem coeff_strippedAll_inl_eq_zero (he : ∀ y, e y → p₁ y)
    (hrule : ∀ P Q y, (∀ x ∈ P, p₁ x) → (∀ x ∈ Q, p₂ x) → e y →
      ∃ (z : W₂.Point) (r : StateRing) (d : ℤ) (φ : W₁.Point → StateRing), p₂ z ∧
      IsLinearOfParity d φ ∧ (∀ y', e y' → φ y' = 0) ∧
        strippedLeft S y (U P Q) = U (P ++ [y]) Q + outerLeft φ (U P Q) + r • U P (Q ++ [z]))
    {c : List W₂.Point} {C b g : ℕ} {f : W₁.Point → ℕ}
    (hU : ∀ P Q, (∀ x ∈ P, p₁ x) → (∀ x ∈ Q, p₂ x) → ∀ K a, (∀ x ∈ a, q x) →
      C * K + (a.map f).sum + b < P.length + Q.length + g → PowerSeries.coeff K (U P Q a c) = 0)
    {xs : List W₁.Point} (hxs : ∀ y ∈ xs, e y) {P : List W₁.Point} {Q : List W₂.Point}
    (hP : ∀ x ∈ P, p₁ x) (hQ : ∀ x ∈ Q, p₂ x) {K : ℕ} {a : List W₁.Point} (ha : ∀ x ∈ a, q x)
    (h : C * K + (a.map f).sum + a.length + b < P.length + Q.length + xs.length + g) :
    PowerSeries.coeff K (strippedAll S (xs.map Sum.inl) (U P Q) a c) = 0 := by
  induction xs generalizing P Q K a with
  | nil => exact hU P Q hP hQ K a ha (by simp only [List.length_nil] at h; omega)
  | cons y xs ih =>
    obtain ⟨hy, hxs⟩ := List.forall_mem_cons.1 hxs
    obtain ⟨z, r, d, φ, hz, hd, h0, hr⟩ := hrule P Q y hP hQ hy
    obtain ⟨u, hu⟩ := exists_strippedAll_outerLeft (S := S) hd (fun x hx => h0 x (hxs x hx)) (U P Q)
    rw [List.length_cons] at h
    have key : strippedAll S ((y :: xs).map Sum.inl) (U P Q) =
        r • strippedAll S (xs.map Sum.inl) (U P (Q ++ [z])) +
          ((1 : StateRing) • strippedAll S (xs.map Sum.inl) (U (P ++ [y]) Q) +
            u • outerLeft φ (strippedAll S (xs.map Sum.inl) (U P Q))) := by
      rw [← hu, ← strippedAll_inl_add_smul, ← strippedAll_inl_add_smul, one_smul, add_comm, ← hr]
      rfl
    have hsmul : ∀ (s : StateRing) (v : StateRing),
        (∀ K' ≤ K, PowerSeries.coeff K' v = 0) → PowerSeries.coeff K (s * v) = 0 := fun s v hv => by
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [hv x.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx; omega), mul_zero]
    have hK : ∀ K' ≤ K, C * K' ≤ C * K := fun K' => Nat.mul_le_mul_left C
    rw [key]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add]
    rw [hsmul r _ fun K' hK' => ?_, hsmul 1 _ fun K' hK' => ?_, hsmul u _ fun K' hK' => ?_,
      add_zero, add_zero]
    · classical
      have hK' := hK K' hK'
      set V := strippedAll S (xs.map Sum.inl) (U P Q) with hV
      have hcut : outerLeft φ V a c =
          mul (linearPart φ) (fun a' => if ∀ x ∈ a', q x then V a' c else 0) a :=
        congrArg List.sum (List.map_congr_left fun s hs =>
          congrArg (fun v => s.2.2 * (linearPart φ s.1 * v))
            (if_pos fun x hx => ha x (mem_of_mem_splits_snd hs x hx)).symm)
      rw [hcut]
      refine coeff_mul_linearPart_eq_zero (C := C) φ _ K'
        (P.length + Q.length + xs.length + g) a f b (fun K'' a' _ h' => ?_) (by omega)
      split_ifs with hq
      · exact ih hxs hP hQ hq h'
      · exact map_zero _
    · have hK' := hK K' hK'
      refine ih hxs (List.forall_mem_append.2 ⟨hP, by simpa using he y hy⟩) hQ ha ?_
      rw [List.length_append, List.length_singleton]
      omega
    · have hK' := hK K' hK'
      refine ih hxs hP (List.forall_mem_append.2 ⟨hQ, by simpa using hz⟩) ha ?_
      rw [List.length_append, List.length_singleton]
      omega

end General

/-- **The exponent from a family of functions.**  Let cancelling the pairs of a real form at a
residual coordinate of the first piece change a member of the family into members with one more
entry, plus the product with a functional of one entry, and let the members vanish at each order
when the entries and the residual coordinates of the second piece are many.  Then the quadratic
function of the form is the exponent of the sum of `U [] []` over the divisions of the variables. -/
theorem hasExponent_of_family {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M}
    {ι ρ₁ ρ₂ : Type} {deg₁ : ρ₁ → ℕ} {deg₂ : ρ₂ → ℕ}
    {S : (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point →
      (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing}
    (hdeg : ∀ y z, S y z ≠ 0 → (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).degree y.1 +
      (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).degree z.1 = 0)
    (hbi : IsBiformal (pairEntries S)) (hreal : ∀ y z, S y z ∈ LinearMap.range actionCoeff)
    (hres : ∀ y z, S y z ≠ 0 → y.1.isLeft ∧ z.1.isLeft)
    {U : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point →
      List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point →
      List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point →
      List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing}
    (hU : IsBiformal (U [] []))
    {p₂ : (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point → Prop}
    {p₁ : (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → Prop}
    (hp : ∀ y, y.1.isLeft → p₂ y)
    (hrule : ∀ P Q y, (∀ x ∈ P, p₂ x) → (∀ x ∈ Q, p₁ x) → y.1.isLeft →
      ∃ (z : (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point) (r : StateRing) (d : ℤ)
        (φ : (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point → StateRing), p₁ z ∧
        IsLinearOfParity d φ ∧ (∀ y', y'.1.isLeft → φ y' = 0) ∧
          strippedLeft S y (U P Q) = U (P ++ [y]) Q + outerLeft φ (U P Q) + r • U P (Q ++ [z]))
    {C : ℕ} {f₂ : (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point → ℕ}
    {f₁ : (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → ℕ}
    (hbound : ∀ P Q, (∀ x ∈ P, p₂ x) → (∀ x ∈ Q, p₁ x) → ∀ K a ys c, (∀ x ∈ a, ¬ x.1.isLeft) →
      (∀ z ∈ ys, z.1.isLeft) → (∀ x ∈ c, ¬ x.1.isLeft) →
        C * K + (a.map f₂).sum + (c.map f₁).sum < P.length + Q.length + ys.length →
          PowerSeries.coeff K (U P Q a (ys ++ c)) = 0) :
    HasExponent (fun x => Sum.isLeft x.1)
      (pairSum (variableOnFirst G deg₂ deg₁ ι) (variableOnSecond G deg₂ deg₁ ι) (pairEntries S))
      (pairSum (variableOnFirst G deg₂ deg₁ ι) (variableOnSecond G deg₂ deg₁ ι) (U [] [])) := by
  refine hasExponent_of_stripped hdeg hbi hreal hres hU (fun a c ha hc K =>
    ⟨C * K + (a.map f₂).sum + a.length + (c.map f₁).sum, fun xs ys hxs hys h => ?_⟩)
    fun xs ys hxs hys h => ?_
  · refine coeff_strippedAll_inl_eq_zero (q := fun x => ¬ Sum.isLeft x.1) (f := f₂) (C := C)
      (b := (c.map f₁).sum) (g := ys.length) hp hrule (fun P Q hP hQ K a ha h =>
        hbound P Q hP hQ K a ys c ha hys hc h) hxs (by simp) (by simp) ha ?_
    simp only [List.length_nil]
    omega
  · refine coeff_strippedAll_inl_eq_zero (q := fun x => ¬ Sum.isLeft x.1) (f := f₂) (C := C)
      (b := 0) (g := ys.length) hp hrule (fun P Q hP hQ K a ha h => ?_) hxs (by simp) (by simp)
        (by simp) ?_
    · simpa using hbound P Q hP hQ K a ys [] ha hys (by simp) (by simpa using h)
    · have h' : 0 < xs.length ∨ 0 < ys.length := by
        simp only [List.length_pos_iff]
        tauto
      simp only [List.length_nil, List.map_nil, List.sum_nil]
      omega

end FieldTheoryResults.BVBFV
