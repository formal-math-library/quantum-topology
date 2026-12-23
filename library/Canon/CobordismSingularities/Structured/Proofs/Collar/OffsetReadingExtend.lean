import Canon.CobordismSingularities.Structured.Proofs.Collar.Offsets
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothFamilies
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.StandardSequences
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Continuation of offsets across the corners of the doubles

A map given for vectors of a link is continued to all signs of the radial coordinates: these are
first pushed to zero where they are small and made positive where they are not, and the values
get the signs back, a small coordinate being its own value.  The continuation is smooth and
commutes with the reflections everywhere.

## Main definitions

* `CobordismSingularities.Collar.cornerSign c`: a smooth odd sign vanishing near zero.
* `CobordismSingularities.Collar.cornerExtend c d Ψ`: the continuation of `Ψ`.

## Main results

* `cornerExtend_update`: it is equivariant.
* `cornerExtend_apply_of_le`, `cornerExtend_apply_of_small`, `cornerExtend_apply_of_large`.
* `IsSmoothFamily.cornerExtend`: it keeps smooth families.
-/

open Set Canon.Bordism
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Collar

variable {c : ℝ} {d M r : ℕ}

/-- A smooth odd sign, zero below `c / 4` and `±1` from `c / 2` on. -/
def cornerSign (c t : ℝ) : ℝ :=
  Real.smoothTransition ((t - c / 4) / (c / 4)) - Real.smoothTransition ((-t - c / 4) / (c / 4))

/-- The sign is odd. -/
theorem cornerSign_neg (c t : ℝ) : cornerSign c (-t) = -cornerSign c t := by
  simp [cornerSign]

/-- The sign is smooth. -/
theorem contDiff_cornerSign (c : ℝ) : ContDiff ℝ ∞ (cornerSign c) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.neg.sub contDiff_const).div_const _))

/-- The sign of a nonnegative number lies between zero and one. -/
theorem cornerSign_mem_Icc (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) : cornerSign c t ∈ Icc (0 : ℝ) 1 := by
  rw [cornerSign, Real.smoothTransition.zero_of_nonpos (x := (-t - c / 4) / (c / 4))
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), sub_zero]
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The sign from `c / 2` on. -/
theorem cornerSign_of_le (hc : 0 < c) {t : ℝ} (ht : c / 2 ≤ t) : cornerSign c t = 1 := by
  rw [cornerSign, Real.smoothTransition.zero_of_nonpos (x := (-t - c / 4) / (c / 4))
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), sub_zero,
    Real.smoothTransition.one_of_one_le]
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The radial coordinate pushed to zero where it is small and made positive elsewhere. -/
def cornerShrink (c t : ℝ) : ℝ :=
  t * cornerSign c t

/-- Pushing does not see signs. -/
theorem cornerShrink_neg (c t : ℝ) : cornerShrink c (-t) = cornerShrink c t := by
  simp [cornerShrink, cornerSign_neg]

/-- A pushed coordinate sees only the absolute value. -/
theorem cornerShrink_abs (c t : ℝ) : cornerShrink c |t| = cornerShrink c t := by
  rcases abs_choice t with h | h <;> rw [h]
  exact cornerShrink_neg c t

/-- Pushing lands between zero and the absolute value. -/
theorem cornerShrink_mem_Icc (hc : 0 < c) (t : ℝ) : cornerShrink c t ∈ Icc 0 |t| := by
  rw [← cornerShrink_abs]
  obtain ⟨h₀, h₁⟩ := cornerSign_mem_Icc hc (abs_nonneg t)
  exact ⟨mul_nonneg (abs_nonneg t) h₀, mul_le_of_le_one_right (abs_nonneg t) h₁⟩

/-- From `c / 2` on only the sign is forgotten. -/
theorem cornerShrink_of_le (hc : 0 < c) {t : ℝ} (ht : c / 2 ≤ |t|) : cornerShrink c t = |t| := by
  rw [← cornerShrink_abs, cornerShrink, cornerSign_of_le hc ht, mul_one]

/-- The vector with the first `d` coordinates pushed. -/
def shrinkVector (c : ℝ) (d : ℕ) (e : Fin M → ℝ) : Fin M → ℝ :=
  fun q ↦ if (q : ℕ) < d then cornerShrink c (e q) else e q

/-- The continuation of `Ψ` to all signs of the first `d` coordinates. -/
def cornerExtend (c : ℝ) (d : ℕ) (Ψ : (Fin M → ℝ) → (Fin r → ℝ)) (e : Fin M → ℝ) : Fin r → ℝ :=
  fun p ↦ if (p : ℕ) < d then
      HigherBord.extendZero M e p + cornerSign c (HigherBord.extendZero M e p) *
        (Ψ (shrinkVector c d e) p - cornerShrink c (HigherBord.extendZero M e p))
    else Ψ (shrinkVector c d e) p

variable {Ψ : (Fin M → ℝ) → (Fin r → ℝ)} {e : Fin M → ℝ}

/-- The continuation away from the signed coordinates. -/
theorem cornerExtend_apply_of_le {p : Fin r} (hp : d ≤ (p : ℕ)) :
    cornerExtend c d Ψ e p = Ψ (shrinkVector c d e) p :=
  if_neg (not_lt.2 hp)

/-- A small coordinate which the map only moves is its own value. -/
theorem cornerExtend_apply_of_small {p : Fin r} (hp : (p : ℕ) < d)
    (h : Ψ (shrinkVector c d e) p = cornerShrink c (HigherBord.extendZero M e p)) :
    cornerExtend c d Ψ e p = HigherBord.extendZero M e p := by
  simp [cornerExtend, hp, h]

/-- A large coordinate gets its sign back. -/
theorem cornerExtend_apply_of_large (hc : 0 < c) {p : Fin r} (hp : (p : ℕ) < d)
    (h : c / 2 ≤ |HigherBord.extendZero M e p|) :
    cornerExtend c d Ψ e p =
      if 0 ≤ HigherBord.extendZero M e p then Ψ (shrinkVector c d e) p
      else -Ψ (shrinkVector c d e) p := by
  rw [cornerExtend, if_pos hp, cornerShrink_of_le hc h]
  generalize HigherBord.extendZero M e p = t at h ⊢
  split_ifs with ht
  · rw [abs_of_nonneg ht] at h ⊢
    rw [cornerSign_of_le hc h]
    ring
  · rw [not_le] at ht
    rw [abs_of_neg ht] at h ⊢
    have := cornerSign_of_le hc h
    rw [cornerSign_neg] at this
    rw [show cornerSign c t = -1 by linarith]
    ring

/-- **The continuation is equivariant.** -/
theorem cornerExtend_update {q : Fin M} (hq : (q : ℕ) < d) (hqr : (q : ℕ) < r) :
    cornerExtend c d Ψ (Function.update e q (-e q)) =
      Function.update (cornerExtend c d Ψ e) ⟨q, hqr⟩ (-cornerExtend c d Ψ e ⟨q, hqr⟩) := by
  have hs : shrinkVector c d (Function.update e q (-e q)) = shrinkVector c d e := by
    funext p
    by_cases hp : p = q
    · subst hp; simp [shrinkVector, hq, cornerShrink_neg]
    · simp [shrinkVector, hp]
  funext p
  by_cases hp : (p : ℕ) = (q : ℕ)
  · obtain rfl : p = ⟨q, hqr⟩ := Fin.ext hp
    simp only [cornerExtend, hs, if_pos hq, Function.update_self]
    simp [HigherBord.extendZero, cornerSign_neg, cornerShrink_neg]
    ring
  · rw [Function.update_of_ne fun h ↦ hp (congrArg Fin.val h)]
    have he : HigherBord.extendZero M (Function.update e q (-e q)) p =
        HigherBord.extendZero M e p := by
      unfold HigherBord.extendZero
      split_ifs with h
      · exact Function.update_of_ne (fun h' ↦ hp (congrArg Fin.val h')) _ _
      · rfl
    simp only [cornerExtend, hs, he]

/-- **The continuation keeps smooth families.** -/
theorem _root_.CobordismSingularities.IsSmoothFamily.cornerExtend {A : Type} [TopologicalSpace A]
    {U : Set A} {Ψ : A → (Fin M → ℝ) → (Fin r → ℝ)} (h : IsSmoothFamily U Ψ) (c : ℝ) (d : ℕ) :
    IsSmoothFamily U fun x ↦ Collar.cornerExtend c d (Ψ x) := by
  have hS : ContDiff ℝ ∞ fun t ↦ cornerShrink c t := contDiff_id.mul (contDiff_cornerSign c)
  have hsh : ContDiff ℝ ∞ (shrinkVector (M := M) c d) := contDiff_pi.2 fun q ↦ by
    unfold shrinkVector
    split_ifs
    exacts [hS.comp (contDiff_apply ℝ ℝ q), contDiff_apply ℝ ℝ q]
  let G : (Fin M → ℝ) × (Fin r → ℝ) → (Fin r → ℝ) := fun z p ↦ if (p : ℕ) < d then
      HigherBord.extendZero M z.1 p + cornerSign c (HigherBord.extendZero M z.1 p) *
        (z.2 p - cornerShrink c (HigherBord.extendZero M z.1 p))
    else z.2 p
  have hG : ContDiff ℝ ∞ G := contDiff_pi.2 fun p ↦ by
    have he : ContDiff ℝ ∞ fun z : (Fin M → ℝ) × (Fin r → ℝ) ↦
        HigherBord.extendZero M z.1 p := by
      unfold HigherBord.extendZero
      split_ifs
      exacts [(contDiff_apply ℝ ℝ _).comp contDiff_fst, contDiff_const]
    have h₂ : ContDiff ℝ ∞ fun z : (Fin M → ℝ) × (Fin r → ℝ) ↦ z.2 p :=
      (contDiff_apply ℝ ℝ p).comp contDiff_snd
    simp only [G]
    split_ifs
    exacts [he.add (((contDiff_cornerSign c).comp he).mul (h₂.sub (hS.comp he))), h₂]
  refine isSmoothFamily_iff_subtype.2 ?_
  have hΨ := isSmoothFamily_iff_subtype.1 (h.comp (IsSmoothFamily.of_contDiff hsh))
  have hpair : IsSmoothAlongFibres
      (fun q : (Fin M → ℝ) × U ↦ (q.1, Ψ q.2 (shrinkVector c d q.1))) univ :=
    isSmoothAlongFibres_iff_forall.2 fun i ↦
      ((IsSmoothAlongFibres.of_contDiffOn_fst (g := id) isOpen_univ contDiff_id.contDiffOn
        fun _ _ ↦ mem_univ _).contDiffAlongFibres i).prodMk (hΨ.contDiffAlongFibres i)
  exact (IsSmoothAlongFibres.of_contDiffOn_fst (g := G) isOpen_univ hG.contDiffOn
    fun _ _ ↦ mem_univ _).comp hpair isOpen_univ isOpen_univ (mapsTo_univ _ _)

end CobordismSingularities.Collar
