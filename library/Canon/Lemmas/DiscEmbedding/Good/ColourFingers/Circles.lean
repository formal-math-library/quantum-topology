/-
Free loops read as meridians.
-/
import Canon.Lemmas.SimplyConnectedFour.Position.FingerClass

/-!
# Free loops as meridians

`SimplyConnectedFour.meridianClasses S x₀ e` only sees the loop `t ↦ e (exp (2πit), 0)` and is the
set of classes it represents freely.  Every loop is of this form, and freely homotopic loops have
the same classes.  So whatever is known about meridian classes is known about free loops: in a
colour commutation the loops of the lifted stage are followed in this way.

## Main results

* `DiscEmbedding.meridianClasses_subset_of_square`: free homotopy keeps the classes.
* `DiscEmbedding.exists_forall_eq_apply_circle`: every loop is read on the circle.
* `DiscEmbedding.eq_one_of_mem_meridianClasses`: one trivial class makes all trivial.
-/

open Set unitInterval SimplyConnectedFour
open scoped Real

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- **Free homotopy keeps the classes.** -/
theorem meridianClasses_subset_of_square (x₀ : S) {e e' : ℂ × ℂ → M} (F : C(I × I, M))
    (hFS : ∀ q, F q ∈ S)
    (h0 : ∀ t : I, F (0, t) = e (Complex.exp (2 * π * t * Complex.I), 0))
    (h1 : ∀ t : I, F (1, t) = e' (Complex.exp (2 * π * t * Complex.I), 0))
    (hloop : ∀ s, F (s, 0) = F (s, 1)) :
    meridianClasses S x₀ e ⊆ meridianClasses S x₀ e' := by
  rintro _ ⟨b, p, γ, hp, rfl⟩
  let F' : C(I × I, S) := ⟨fun q => ⟨F q, hFS q⟩, F.continuous.subtype_mk _⟩
  have hb : b = F' (0, 0) := Subtype.ext <| by
    show (b : M) = F (0, 0)
    rw [h0, ← hp, p.source]
  let δ : Path b (F' (1, 0)) :=
    ⟨⟨fun s => F' (s, 0), F'.continuous.comp (by fun_prop)⟩, hb.symm, rfl⟩
  let q : Path (F' (1, 0)) (F' (1, 0)) :=
    ⟨⟨fun t => F' (1, t), F'.continuous.comp (by fun_prop)⟩, rfl,
      Subtype.ext (hloop 1).symm⟩
  have h := transport_eq_of_square F' δ p q (fun _ => rfl)
    (fun s => Subtype.ext (hloop s)) (fun t => Subtype.ext ((hp t).trans (h0 t).symm))
    fun _ => rfl
  refine ⟨_, q, δ.symm.trans γ, fun t => h1 t, ?_⟩
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, ← h,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]

/-- **Every loop is read on the circle**, by a map with the same range. -/
theorem exists_forall_eq_apply_circle {b : M} (l : Path b b) :
    ∃ e : ℂ × ℂ → M, range e ⊆ range l ∧
      ∀ t : I, l t = e (Complex.exp (2 * π * t * Complex.I), 0) := by
  classical
  refine ⟨fun z => if h : ∃ t : I, Complex.exp (2 * π * t * Complex.I) = z.1 then l h.choose
    else l 0, ?_, fun t => ?_⟩
  · rintro _ ⟨z, rfl⟩
    dsimp only
    split <;> exact mem_range_self _
  · have h : ∃ t' : I, Complex.exp (2 * π * t' * Complex.I) =
        Complex.exp (2 * π * t * Complex.I) := ⟨t, rfl⟩
    simp only [dif_pos h]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h.choose_spec
    have hne : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    have he : (h.choose : ℝ) = (t : ℝ) + n := by
      refine Complex.ofReal_injective (mul_right_cancel₀ hne ?_)
      push_cast
      linear_combination hn
    generalize h.choose = s at he ⊢
    rcases lt_trichotomy n 0 with hlt | rfl | hgt
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.2 hlt
      rw [show s = 0 from Subtype.ext (by rw [Icc.coe_zero]; linarith [s.2.1, t.2.2]),
        show t = 1 from Subtype.ext (by rw [Icc.coe_one]; linarith [s.2.1, t.2.2]),
        l.source, l.target]
    · rw [show s = t from Subtype.ext (by simpa using he)]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hgt
      rw [show s = 1 from Subtype.ext (by rw [Icc.coe_one]; linarith [s.2.2, t.2.1]),
        show t = 0 from Subtype.ext (by rw [Icc.coe_zero]; linarith [s.2.2, t.2.1]),
        l.source, l.target]

/-- If the loop is null homotopic, all its classes are trivial. -/
theorem eq_one_of_mem_meridianClasses {x₀ : S} {e : ℂ × ℂ → M}
    (h1 : (1 : FundamentalGroup S x₀) ∈ meridianClasses S x₀ e) {x₁ : S}
    {g : FundamentalGroup S x₁} (hg : g ∈ meridianClasses S x₁ e) : g = 1 := by
  obtain ⟨b, p, γ, hp, he⟩ := h1
  obtain ⟨b', p', γ', hp', rfl⟩ := hg
  have hb : b' = b := Subtype.ext (by rw [← p.source, ← p'.source, hp, hp'])
  subst hb
  obtain rfl : p' = p := by
    ext t
    rw [hp, hp']
  have : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p') = 1 :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).injective (by rw [← he, map_one])
  rw [this, map_one]

end DiscEmbedding
