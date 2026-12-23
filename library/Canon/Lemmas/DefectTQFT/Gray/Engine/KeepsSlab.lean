import Canon.Lemmas.DefectTQFT.Gray.Engine.KeepsMarks
import Canon.Lemmas.DefectTQFT.Gray.Engine.MarkPieces

/-!
# Marks kept across a slab

Whether a piecewise affine homeomorphism keeps marks can be tested on the pieces of a cover by
zero sets, each with a homeomorphism that agrees with it there. In particular on a set that
meets a slab of heights only over the complement of an open square it can be tested below the
slab, above it and over that complement.

## Main results

* `DefectTQFT.KeepsMarks.of_cover`, `DefectTQFT.KeepsMarks.of_slab`.
* `DefectTQFT.KeepsMarks.congr_left`.
-/

open Set

noncomputable section

universe u

namespace DefectTQFT

variable {L : Fin 4 → Type u} {T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {X : Set (Fin 3 → ℝ)}
  {μ ν μ' : (Fin 3 → ℝ) → Mark L}

/-- Marks equal on the set are kept alike. -/
theorem KeepsMarks.congr_left (hT : KeepsMarks T X μ μ') (h : EqOn ν μ X) :
    KeepsMarks T X ν μ' where
  isPiecewiseAffine := hT.isPiecewiseAffine
  isPiecewiseAffine_symm := hT.isPiecewiseAffine_symm
  stratum_eq v hv := by rw [hT.stratum_eq v hv, h hv]
  pos := by
    intro σ k q hq h0
    rcases k with _ | k
    · simp [markVolume] at h0
    have he : (fun _ : Fin (k + 1) => ((k : ℝ) + 1)⁻¹) ∈ stdSimplex ℝ (Fin (k + 1)) :=
      ⟨fun _ => by positivity, by simp; field_simp⟩
    have e : markVolume ν (fun _ => []) (k + 1) q = markVolume μ (fun _ => []) (k + 1) q := by
      simp only [markVolume, h (hq _ he).1]
    rw [e] at h0 ⊢
    exact hT.pos σ (k + 1) q
      (fun w hw => ⟨(hq w hw).1, h (hq w hw).1 ▸ (hq w hw).2.1, (hq w hw).2.2⟩) h0

/-- Marks are kept if they are kept on the pieces of a cover by zero sets. -/
theorem KeepsMarks.of_cover (hT : IsPiecewiseAffine T) (hT' : IsPiecewiseAffine T.symm)
    {κ : Type*} [Fintype κ] {g : κ → (Fin 3 → ℝ) → ℝ} (hg : ∀ a, IsPiecewiseAffine (g a))
    (hcov : ∀ v ∈ X, ∃ a, g a v = 0)
    (hpc : ∀ a, ∃ S, KeepsMarks S (X ∩ {q | g a q = 0}) μ μ' ∧
      ∀ q ∈ X, g a q = 0 → T q = S q)
    (hvol : IsVolume X (markLabel μ) (markVolume μ fun _ => []))
    (hvol' : IsVolume (T '' X) (markLabel μ') (markVolume μ' fun _ => [])) :
    KeepsMarks T X μ μ' where
  isPiecewiseAffine := hT
  isPiecewiseAffine_symm := hT'
  stratum_eq v hv := by
    obtain ⟨a, ha⟩ := hcov v hv
    obtain ⟨S, hS, e⟩ := hpc a
    rw [e v hv ha]
    exact hS.stratum_eq v ⟨hv, ha⟩
  pos := by
    classical
    intro σ k q hq h0
    rcases k with _ | k
    · simp [markVolume] at h0
    have he : (fun _ : Fin (k + 1) => ((k : ℝ) + 1)⁻¹) ∈ stdSimplex ℝ (Fin (k + 1)) :=
      ⟨fun _ => by positivity, by simp; field_simp⟩
    have hF : IsPiecewiseAffine fun (w : Fin (k + 1) → ℝ) a => g a (∑ b, w b • q b) := by
      let l := (Fintype.linearCombination ℝ q : (Fin (k + 1) → ℝ) →ₗ[ℝ] Fin 3 → ℝ)
      exact IsPiecewiseAffine.pi fun a => (hg a).comp
        (IsPiecewiseAffine.of_affine l.toAffineMap l.continuous_of_finiteDimensional)
    obtain ⟨A, hA⟩ := hF.exists_finset
    obtain ⟨r, u, hdet, hr⟩ := exists_affine_piece (Nat.succ_pos k)
      (fun w : stdSimplex ℝ (Fin (k + 1)) => fun a => g a (∑ b, w.1 b • q b)) Finset.univ
      (fun _ v hv => absurd (Finset.mem_univ v) hv) (hF.continuous.comp continuous_subtype_val)
      fun x => ⟨univ, Filter.univ_mem, A, fun y _ => hA y.1⟩
    have hrpos : ∀ i j, 0 < (r i).1 j := fun i j => by
      obtain ⟨x, hx, hx1, -, -⟩ := hr _ (single_mem_stdSimplex ℝ i)
      obtain rfl : x = r i := Subtype.ext (by
        rw [hx1, Finset.sum_eq_single i (fun l _ hl => by simp [Pi.single_eq_of_ne hl])
          (fun h => absurd (Finset.mem_univ i) h)]
        simp)
      exact hx j
    set W : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun i j => (r i).1 j with hW
    set p : Fin (k + 1) → Fin 3 → ℝ := fun i => ∑ j, W i j • q j
    -- the hull of the smaller tuple lies in one piece
    obtain ⟨x₀, -, -, -, hx₀⟩ := hr _ he
    obtain ⟨a, ha⟩ := hcov _ (hq _ x₀.2).1
    obtain ⟨S, hS, eS⟩ := hpc a
    have hTp : ∀ i, T (p i) = ∑ j, W i j • T (q j) := fun i => (hq _ (r i).2).2.2
    have hull : ∀ w ∈ stdSimplex ℝ (Fin (k + 1)),
        ((∑ b, w b • p b) ∈ X ∧ g a (∑ b, w b • p b) = 0) ∧
        (μ (∑ b, w b • p b)).stratum = σ ∧ T (∑ b, w b • p b) = ∑ b, w b • T (p b) := by
      intro w hw
      obtain ⟨x, -, e1, -, hxu⟩ := hr w hw
      have e : ∑ b, w b • p b = ∑ j, x.1 j • q j := by
        rw [e1]; exact sum_smul_sum w W q
      rw [e]
      refine ⟨⟨(hq _ x.2).1, not_not.1 fun h => (hx₀ a).2 ((hxu a).1 h) ha⟩, (hq _ x.2).2.1, ?_⟩
      rw [(hq _ x.2).2.2, e1]
      simp only [hTp]
      exact (sum_smul_sum w W fun j => T (q j)).symm
    have hpS : ∀ b, T (p b) = S (p b) := fun b => by
      have h := (hull _ (single_mem_stdSimplex ℝ b)).1
      rw [Finset.sum_eq_single b (fun c _ hc => by simp [Pi.single_eq_of_ne hc])
        (fun h' => absurd (Finset.mem_univ b) h'), Pi.single_eq_same, one_smul] at h
      exact eS _ h.1 h.2
    have v₁ : markVolume μ (fun _ => []) (k + 1) p =
        W.det * markVolume μ (fun _ => []) (k + 1) q :=
      hvol σ (k + 1) q W (fun w hw _ => ⟨(hq w hw).1, congrArg some (hq w hw).2.1⟩)
        (fun i => (r i).2.2) hrpos
    have v₂ : markVolume μ' (fun _ => []) (k + 1) (fun i => T (p i)) =
        W.det * markVolume μ' (fun _ => []) (k + 1) fun j => T (q j) := by
      simp only [hTp]
      refine hvol' σ (k + 1) (fun j => T (q j)) W (fun w hw _ => ?_) (fun i => (r i).2.2) hrpos
      obtain ⟨h1, h2, h3⟩ := hq w hw
      rw [← h3]
      obtain ⟨b, hb⟩ := hcov _ h1
      obtain ⟨S', hS', eS'⟩ := hpc b
      refine ⟨mem_image_of_mem _ h1, congrArg some ?_⟩
      rw [eS' _ h1 hb, hS'.stratum_eq _ ⟨h1, hb⟩, h2]
    have h := hS.pos σ (k + 1) p (fun w hw => ⟨(hull w hw).1, (hull w hw).2.1, by
      rw [← eS _ (hull w hw).1.1 (hull w hw).1.2, (hull w hw).2.2]
      simp only [hpS]⟩) (v₁ ▸ mul_ne_zero hdet h0)
    simp only [← hpS] at h
    rw [v₁, v₂, mul_mul_mul_comm] at h
    exact pos_of_mul_pos_right h (mul_self_nonneg _)

/-- The distance by which a height leaves an interval and a point of the plane enters an open
square. -/
def slabSide (a b c : ℝ) (q : Fin 3 → ℝ) : ℝ :=
  max 0 (max (a - q 2) (q 2 - b)) +
    max 0 (min (min (q 0 - c) (1 - c - q 0)) (min (q 1 - c) (1 - c - q 1)))

theorem slabSide_eq_zero {a b c : ℝ} {q : Fin 3 → ℝ} : slabSide a b c q = 0 ↔
    q 2 ∈ Icc a b ∧ ¬(q 0 ∈ Ioo c (1 - c) ∧ q 1 ∈ Ioo c (1 - c)) := by
  rw [slabSide, add_eq_zero_iff_of_nonneg (le_max_left _ _) (le_max_left _ _), max_eq_left_iff,
    max_eq_left_iff, max_le_iff, sub_nonpos, sub_nonpos, mem_Icc, ← not_lt (a := (0 : ℝ))]
  simp only [lt_min_iff, sub_pos, mem_Ioo]

theorem isPiecewiseAffine_slabSide (a b c : ℝ) : IsPiecewiseAffine (slabSide a b c) := by
  have h : ∀ i : Fin 3, IsPiecewiseAffine fun q : Fin 3 → ℝ => q i :=
    fun i => IsPiecewiseAffine.id.apply i
  have k := IsPiecewiseAffine.const (E := Fin 3 → ℝ) (F := ℝ)
  exact ((k 0).max (((k a).sub (h 2)).max ((h 2).sub (k b)))).add ((k 0).max
    ((((h 0).sub (k c)).min ((k (1 - c)).sub (h 0))).min
      (((h 1).sub (k c)).min ((k (1 - c)).sub (h 1)))))

/-- Marks are kept on a set that avoids the open square at the heights inside a slab if they are
kept below the slab, above it and outside the square within it. -/
theorem KeepsMarks.of_slab (hT : IsPiecewiseAffine T) (hT' : IsPiecewiseAffine T.symm) {a b c : ℝ}
    (hX : ∀ q ∈ X, q 2 ∈ Ioo a b → ¬(q 0 ∈ Ioo c (1 - c) ∧ q 1 ∈ Ioo c (1 - c)))
    (hvol : IsVolume X (markLabel μ) (markVolume μ fun _ => []))
    (hvol' : IsVolume (T '' X) (markLabel μ') (markVolume μ' fun _ => []))
    (lo : ∃ S, KeepsMarks S (X ∩ {q | q 2 ≤ a}) μ μ' ∧ ∀ q ∈ X, q 2 ≤ a → T q = S q)
    (side : ∃ S, KeepsMarks S (X ∩ {q | slabSide a b c q = 0}) μ μ' ∧
      ∀ q ∈ X, slabSide a b c q = 0 → T q = S q)
    (hi : ∃ S, KeepsMarks S (X ∩ {q | b ≤ q 2}) μ μ' ∧ ∀ q ∈ X, b ≤ q 2 → T q = S q) :
    KeepsMarks T X μ μ' := by
  have h2 : IsPiecewiseAffine fun q : Fin 3 → ℝ => q 2 := IsPiecewiseAffine.id.apply 2
  refine KeepsMarks.of_cover hT hT' (κ := Fin 3)
    (g := ![fun q => max 0 (q 2 - a), slabSide a b c, fun q => max 0 (b - q 2)]) (fun i => ?_)
    (fun q hq => ?_) (fun i => ?_) hvol hvol'
  · fin_cases i
    exacts [(IsPiecewiseAffine.const 0).max (h2.sub (IsPiecewiseAffine.const a)),
      isPiecewiseAffine_slabSide a b c,
      (IsPiecewiseAffine.const 0).max ((IsPiecewiseAffine.const b).sub h2)]
  · by_cases h : q 2 ≤ a
    · exact ⟨0, by simp [h]⟩
    by_cases h' : b ≤ q 2
    · exact ⟨2, by simp [h']⟩
    rw [not_le] at h h'
    exact ⟨1, slabSide_eq_zero.2 ⟨⟨h.le, h'.le⟩, hX q hq ⟨h, h'⟩⟩⟩
  · fin_cases i
    · simpa using lo
    · simpa using side
    · simpa using hi

end DefectTQFT

end
