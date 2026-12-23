/-
Braids in the sense of tangles have exactly one class in the braid group.
-/
import Canon.Lemmas.Braid.GeometricBraidSet
import Canon.Lemmas.Checks.GeometricBraid.Class
import Canon.Lemmas.Checks.GeometricBraid.Height

/-!
# The class of a braid that is given as a tangle

The page defines a braid as a tangle of `n` intervals whose tangent vectors are never horizontal,
`TangleB.IsBraidSet`.  This file shows that these are, up to the scale of the first coordinate, the
sets that represent an element of the braid group in the sense of `Braid.IsGeometricBraidOf`, that
the element is unique, and that it induces the permutation of the braid.

## Main statements

* `Checks.GeometricBraid.isBraidSet_iff`: the subsets of space that are braids.
* `Checks.GeometricBraid.exists_class_of_isBraidSet`: the class of a braid.
-/

open Function Set Braid
open scoped ContDiff

noncomputable section

namespace Checks.GeometricBraid

variable {n : ℕ}

/-- Squeezing the first coordinate is injective. -/
theorem squeeze_injective (k : Fin n) : Injective (squeeze n) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.pos.ne'
  intro p q h
  obtain ⟨h0, h1, h2⟩ : (p 0 + 1 / 2) / n = (q 0 + 1 / 2) / n ∧ p 1 = q 1 ∧ p 2 = q 2 := by
    simpa [squeeze] using h
  ext i
  fin_cases i
  · exact add_right_cancel ((div_left_inj' hn).1 h0)
  · exact h1
  · exact h2

/-- A tangle of `n` intervals whose tangent vectors are never horizontal consists of the strands of
a geometric braid. -/
theorem exists_isStrands {σ : Equiv.Perm (Fin n)} {β : Set (EuclideanSpace ℝ (Fin 3))}
    (h : TangleB.IsBraidSet 0 1 0 1 (fun k : Fin n => ((k.val : ℝ) + 1 / 2) / n) σ
      (squeeze n '' β)) :
    ∃ γ : Fin n → ℝ → ℂ, IsStrands γ ∧ β = strandSet γ ∧ ∀ k, γ k 1 = ((σ k).val : ℂ) := by
  obtain ⟨-, T, hw, hh, hcar, hends, hdir⟩ := h
  simp only [Prod.mk_zero_zero, add_zero, image_id', sub_zero] at hw hh hcar hends
  choose g hg hg0 hg1 him using fun i => exists_graph (T.arc_contDiff i) (hdir i)
    (p := (((i.val : ℝ) + 1 / 2) / n, 0)) (q := ((((σ i).val : ℝ) + 1 / 2) / n, 0)) (hends i)
  have hn : ∀ k : Fin n, (n : ℝ) ≠ 0 := fun k => Nat.cast_ne_zero.2 k.pos.ne'
  let γ : Fin n → ℝ → ℂ := fun i s => ⟨n * (g i s).1 - 1 / 2, (g i s).2⟩
  have hsq : ∀ i s,
      squeeze n !₂[(γ i s).re, (γ i s).im, 1 - s] = ((g i s).1, (g i s).2, 1 - s) := by
    intro i s
    have := hn i
    simp [squeeze, γ, this]
  have hpt : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
      T.arc i t = ((g i s).1, (g i s).2, 1 - s) :=
    fun i s hs => (him i).superset (mem_image_of_mem _ hs)
  have hbox : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 < (g i s).1 ∧ (g i s).1 < 1 ∧ |(g i s).2| < 1 := by
    intro i s hs
    obtain ⟨t, ht, e⟩ := hpt i s hs
    have hE : ∀ p ∈ TangleB.endLines T.width T.height, 0 < p.1 ∧ p.1 < 1 ∧ |p.2.1| < 1 :=
      fun p hp => ⟨hp.1, hw ▸ hp.2.1, by rw [hp.2.2.1]; simp⟩
    have key : 0 < (T.arc i t).1 ∧ (T.arc i t).1 < 1 ∧ |(T.arc i t).2.1| < 1 := by
      rcases eq_or_ne t 0 with rfl | h0
      · exact hE _ (T.arc_zero_mem i)
      rcases eq_or_ne t 1 with rfl | h1
      · exact hE _ (T.arc_one_mem i)
      obtain ⟨h1, h2, h3, h4, -⟩ := T.arc_mem_openBox i t
        ⟨lt_of_le_of_ne ht.1 h0.symm, lt_of_le_of_ne ht.2 h1⟩
      exact ⟨h1, hw ▸ h2, abs_lt.2 ⟨h3, h4⟩⟩
    rwa [e] at key
  have hnat : ∀ (i : Fin n) (s : ℝ) (j : Fin n), g i s = (((j.val : ℝ) + 1 / 2) / n, 0) →
      γ i s = (j.val : ℂ) := fun i s j e => by
    have := hn i
    refine Complex.ext ?_ ?_
    · simp only [γ, e, Complex.natCast_re]
      field_simp
      ring
    · simp [γ, e]
  refine ⟨γ, ⟨fun i => ?_, fun i => hnat i 0 i (hg0 i), fun i => ⟨σ i, hnat i 1 (σ i) (hg1 i)⟩,
    fun s hs => ⟨fun i j hij => ?_, fun i => ?_⟩⟩, ?_, fun i => hnat i 1 (σ i) (hg1 i)⟩
  · have e : γ i = fun s => ((n * (g i s).1 - 1 / 2 : ℝ) : ℂ) + ((g i s).2 : ℂ) * Complex.I :=
      funext fun s => Complex.mk_eq_add_mul_I _ _
    rw [e]
    exact (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (contDiff_fst.comp (hg i))).sub
      contDiff_const)).add ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp (hg i))).mul
        contDiff_const)
  · obtain ⟨t, ht, et⟩ := hpt i s hs
    obtain ⟨t', ht', et'⟩ := hpt j s hs
    have e : γ i s = γ j s := hij
    refine (T.arc_injective i j t ht t' ht' ?_).1
    rw [et, et', ← hsq i s, ← hsq j s, e]
  · obtain ⟨h1, h2, h3⟩ := hbox i s hs
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
    refine ⟨?_, ?_, h3⟩
    · show -1 / 2 < n * (g i s).1 - 1 / 2
      have := mul_pos hn' h1
      linarith
    · show n * (g i s).1 - 1 / 2 < n - 1 / 2
      nlinarith
  · apply Subset.antisymm
    · intro p hp
      have hpc : squeeze n p ∈ T.carrier := hcar ▸ mem_image_of_mem _ hp
      rcases hpc with hpc | hpc
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hpc
        obtain ⟨s, hs, e⟩ := (him i).subset hi
        exact ⟨i, s, hs.1, hs.2, squeeze_injective i ((hsq i s).trans e).symm⟩
      · exact (mem_iUnion.1 hpc).choose.elim0
    · rintro p ⟨i, s, hs0, hs1, rfl⟩
      obtain ⟨t, ht, e⟩ := hpt i s ⟨hs0, hs1⟩
      have hpc : squeeze n !₂[(γ i s).re, (γ i s).im, 1 - s] ∈ T.carrier := by
        rw [hsq, ← e]
        exact Or.inl (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)
      rw [← hcar] at hpc
      obtain ⟨q, hq, e'⟩ := hpc
      exact squeeze_injective i e' ▸ hq

/-- The tangle of the strands of a geometric braid, with the first coordinate squeezed. -/
def strandTangle {γ : Fin n → ℝ → ℂ} (h : IsStrands γ) : TangleB n 0 :=
  have hc : ∀ k, ContDiff ℝ ∞ fun t : ℝ =>
      ((((γ k t).re + 1 / 2) / n, (γ k t).im, 1 - t) : ℝ × ℝ × ℝ) := fun k =>
    (((Complex.reCLM.contDiff.comp (h.contDiff k)).add contDiff_const).div_const _).prodMk
      ((Complex.imCLM.contDiff.comp (h.contDiff k)).prodMk (contDiff_const.sub contDiff_id))
  have hbox : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, 0 < ((γ k t).re + 1 / 2) / n ∧
      ((γ k t).re + 1 / 2) / n < 1 ∧ -1 < (γ k t).im ∧ (γ k t).im < 1 := fun k t ht => by
    obtain ⟨h1, h2, h3⟩ := (h.mem t ht).2 k
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 k.pos
    exact ⟨div_pos (by linarith) hn, (div_lt_one hn).2 (by linarith), abs_lt.1 h3⟩
  { width := 1
    height := 1
    width_pos := one_pos
    height_pos := one_pos
    arc := fun k t => (((γ k t).re + 1 / 2) / n, (γ k t).im, 1 - t)
    circle := fun j => j.elim0
    arc_contDiff := hc
    circle_contDiff := fun j => j.elim0
    circle_periodic := fun j => j.elim0
    arc_deriv_ne_zero := fun k t _ e => by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (0 : ℝ × ℝ × ℝ).2.2 t :=
        e ▸ ((hc k).differentiable (by simp) t).hasDerivAt.snd.snd
      have h2 := h1.unique ((hasDerivAt_id t).const_sub 1)
      norm_num at h2
    circle_deriv_ne_zero := fun j => j.elim0
    arc_injective := fun k k' t ht t' _ e => by
      have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.pos.ne'
      obtain ⟨h1, h2, h3⟩ : ((γ k t).re + 1 / 2) / n = ((γ k' t').re + 1 / 2) / n ∧
        (γ k t).im = (γ k' t').im ∧ 1 - t = 1 - t' := by simpa using e
      obtain rfl : t = t' := by linarith
      exact ⟨(h.mem t ht).1 (Complex.ext (add_right_cancel ((div_left_inj' hn).1 h1)) h2), rfl⟩
    circle_injective := fun j => j.elim0
    arc_ne_circle := fun _ j => j.elim0
    arc_mem_openBox := fun k t ht => by
      obtain ⟨h1, h2, h3, h4⟩ := hbox k t (Ioo_subset_Icc_self ht)
      exact ⟨h1, h2, h3, h4, sub_pos.2 ht.2, sub_lt_self _ ht.1⟩
    circle_mem_openBox := fun j => j.elim0
    arc_zero_mem := fun k => by
      obtain ⟨h1, h2, -⟩ := hbox k 0 ⟨le_rfl, zero_le_one⟩
      exact ⟨h1, h2, by simp [h.top], Or.inr (sub_zero 1)⟩
    arc_one_mem := fun k => by
      obtain ⟨h1, h2, -⟩ := hbox k 1 ⟨zero_le_one, le_rfl⟩
      obtain ⟨j, hj⟩ := h.bottom k
      exact ⟨h1, h2, by simp [hj], Or.inl (sub_self 1)⟩ }

/-- The strands of a geometric braid form a tangle of `n` intervals whose tangent vectors are never
horizontal. -/
theorem isBraidSet_strandSet {γ : Fin n → ℝ → ℂ} (h : IsStrands γ) {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ k, γ k 1 = ((σ k).val : ℂ)) :
    TangleB.IsBraidSet 0 1 0 1 (fun k : Fin n => ((k.val : ℝ) + 1 / 2) / n) σ
      (squeeze n '' strandSet γ) := by
  refine ⟨sub_zero 1, strandTangle h, (sub_zero 1).symm, (sub_zero 1).symm, ?_, fun k => ?_,
    fun k t _ => ?_⟩
  · simp only [Prod.mk_zero_zero, add_zero, image_id']
    ext q
    simp only [TangleB.carrier, strandTangle, mem_union, mem_iUnion, mem_image, mem_range,
      IsEmpty.exists_iff, or_false]
    constructor
    · rintro ⟨p, ⟨k, s, hs0, hs1, rfl⟩, rfl⟩
      exact ⟨k, s, ⟨hs0, hs1⟩, by simp [squeeze]⟩
    · rintro ⟨k, t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨_, ⟨k, t, ht0, ht1, rfl⟩, by simp [squeeze]⟩
  · simp [strandTangle, h.top, hσ]
  · have h1 : HasDerivAt (fun t : ℝ => 1 - t) (deriv ((strandTangle h).arc k) t).2.2 t :=
      (((strandTangle h).arc_contDiff k).differentiable (by simp) t).hasDerivAt.snd.snd
    rw [h1.unique ((hasDerivAt_id t).const_sub 1)]
    norm_num

/-- The ends of the strands of a geometric braid are permuted. -/
theorem exists_perm {γ : Fin n → ℝ → ℂ} (h : IsStrands γ) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k, γ k 1 = ((σ k).val : ℂ) := by
  choose j hj using h.bottom
  have hinj : Injective j := fun k k' e => (h.mem 1 ⟨zero_le_one, le_rfl⟩).1
    ((hj k).trans ((congrArg (fun i : Fin n => (i.val : ℂ)) e).trans (hj k').symm))
  exact ⟨Equiv.ofBijective j (Finite.injective_iff_bijective.1 hinj), hj⟩

/-- **The sets that represent an element of the braid group are the braids**: the tangles of `n`
intervals whose tangent vectors are never horizontal. -/
theorem isBraidSet_iff {β : Set (EuclideanSpace ℝ (Fin 3))} :
    (∃ σ, TangleB.IsBraidSet 0 1 0 1 (fun k : Fin n => ((k.val : ℝ) + 1 / 2) / n) σ
      (squeeze n '' β)) ↔ ∃ b : BraidGroup n, IsGeometricBraidOf b β := by
  constructor
  · rintro ⟨σ, h⟩
    obtain ⟨γ, hγ, rfl, -⟩ := exists_isStrands h
    exact (existsUnique_isGeometricBraidOf hγ).exists
  · rintro ⟨b, hb⟩
    obtain ⟨w, Γ, -, hΓ, -, rfl⟩ := isGeometricBraidOf_iff.1 hb
    have h1 := hΓ.isStrands 1 ⟨zero_le_one, le_rfl⟩
    obtain ⟨σ, hσ⟩ := exists_perm h1
    exact ⟨σ, isBraidSet_strandSet h1 hσ⟩

/-- **Every braid represents exactly one element of the braid group**, and the permutation of the
braid is inverse to that of the element. -/
theorem exists_class_of_isBraidSet {σ : Equiv.Perm (Fin n)} {β : Set (EuclideanSpace ℝ (Fin 3))}
    (h : TangleB.IsBraidSet 0 1 0 1 (fun k : Fin n => ((k.val : ℝ) + 1 / 2) / n) σ
      (squeeze n '' β)) :
    ∃ b : BraidGroup n, (∀ b', IsGeometricBraidOf b' β ↔ b' = b) ∧ BraidGroup.toPerm n b = σ⁻¹ := by
  obtain ⟨γ, hγ, rfl, hσ⟩ := exists_isStrands h
  obtain ⟨b, hb, huniq⟩ := existsUnique_isGeometricBraidOf hγ
  refine ⟨b, fun b' => ⟨huniq b', fun e => e ▸ hb⟩, ?_⟩
  obtain ⟨w, Γ, rfl, hΓ, hgeo, hset⟩ := isGeometricBraidOf_iff.1 hb
  have h0 := hΓ.isStrands 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hΓ.isStrands 1 ⟨zero_le_one, le_rfl⟩
  have hend : ∀ {γ γ' : Fin n → ℝ → ℂ}, IsStrands γ → IsStrands γ' → strandSet γ = strandSet γ' →
      ∀ k, γ k 1 = γ' k 1 := fun h h' e k =>
    eq_of_strands_eq (fun k => (h.contDiff k).continuous) (fun k => (h'.contDiff k).continuous)
      (fun k => (h.top k).trans (h'.top k).symm) (fun s hs => (h'.mem s hs).1) e k
      ⟨zero_le_one, le_rfl⟩
  rw [← inv_inj, inv_inv, ← strandPerm_eq_toPerm_inv]
  refine Equiv.ext fun k => Fin.ext (Nat.cast_injective (R := ℂ) ?_)
  rw [← hσ k, hend hγ h1 hset k, hΓ.bottom 1 ⟨zero_le_one, le_rfl⟩ k,
    ← hend (isStrands_word w) h0 hgeo k, mul_one, strand_length]

end Checks.GeometricBraid
