/-
The standard parabolic subgroups of GL(2) in the modified kernel of the trace formula.
-/
import Canon.Lemmas.ComplementaryLemmas.ModifiedKernel.GLTwo
import Canon.NumberTheory.Automorphic.TraceFormula.RootDatum

/-!
# The standard parabolic subgroups of `GL(2)`

The set of simple roots of `GL(2)` has two subsets `Θ`: the empty set belongs to the Borel subgroup
of upper triangular matrices, the full set to `GL(2)` itself.  For a field `k` and an algebra `A`
over it, for instance the rational numbers and their ring of adeles, the standard parabolic
subgroup, its Levi subgroup and its unipotent radical over `k` are subgroups of `GL(2, A)`.

## Main definitions

* `ComplementaryLemmas.ModifiedKernel.blocks`: the block sizes that belong to `Θ`.
* `ComplementaryLemmas.ModifiedKernel.points`: the image in `GL(2, A)` of a subgroup of `GL(2, k)`.
* `ComplementaryLemmas.ModifiedKernel.unipotentClass`: the unipotent elements of `GL(2, k)`.
* `ComplementaryLemmas.ModifiedKernel.haar`: the measure on the unipotent radical over `A`.
-/

namespace ComplementaryLemmas.ModifiedKernel

open Matrix Matrix.GeneralLinearGroup MeasureTheory

open Classical in
/-- The sizes of the diagonal blocks of the standard parabolic subgroup of `GL(2)` that belongs to
the set `Θ` of simple roots: `(1, 1)` for `Θ = ∅` and `(2)` for the full set. -/
noncomputable def blocks (Θ : Set (standardBase 2).support) : Composition 2 :=
  if Θ = ∅ then Composition.ones 2 else Composition.single 2 two_pos

theorem index_blocks_empty : (blocks ∅).index 0 < (blocks ∅).index 1 := by
  have h (i : Fin 2) : ((Composition.ones 2).index i : ℕ) = i := by
    have h := (Composition.ones 2).index_embedding ⟨i, by rw [Composition.ones_length]; exact i.2⟩
      ⟨0, by rw [Composition.ones_blocksFun]; exact one_pos⟩
    rw [Composition.ones_embedding] at h
    exact congrArg Fin.val h
  rw [blocks, if_pos rfl, Fin.lt_def, h, h]
  exact one_pos

theorem index_blocks {Θ : Set (standardBase 2).support} (hΘ : Θ ≠ ∅) (i j : Fin 2) :
    (blocks Θ).index i = (blocks Θ).index j := by
  have h1 : (blocks Θ).length = 1 := by
    rw [blocks, if_neg hΘ, Composition.single_length]
  exact Fin.ext (by omega)

variable {R : Type*} [CommRing R]

theorem mem_standardParabolic_empty {g : GL (Fin 2) R} :
    g ∈ standardParabolic (blocks ∅) R ↔ g 1 0 = 0 := by
  refine ⟨fun h => h index_blocks_empty, fun h i j hij => ?_⟩
  fin_cases i <;> fin_cases j
  · exact absurd hij (lt_irrefl _)
  · exact absurd hij index_blocks_empty.not_gt
  · exact h
  · exact absurd hij (lt_irrefl _)

theorem mem_standardLevi_empty {g : GL (Fin 2) R} :
    g ∈ standardLevi (blocks ∅) R ↔ (g : Matrix (Fin 2) (Fin 2) R).IsDiag := by
  refine ⟨fun h i j hij => h i j ?_, fun h i j hij => h fun e => hij (congrArg _ e)⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact index_blocks_empty.ne
  · exact index_blocks_empty.ne'
  · exact absurd rfl hij

theorem mem_standardLevi {Θ : Set (standardBase 2).support} (hΘ : Θ ≠ ∅) (g : GL (Fin 2) R) :
    g ∈ standardLevi (blocks Θ) R := fun i j hij => absurd (index_blocks hΘ i j) hij

theorem mem_standardUnipotentRadical_empty {g : GL (Fin 2) R} :
    g ∈ standardUnipotentRadical (blocks ∅) R ↔ ∃ a : R, upperRightHom a = g := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨g 0 1, Units.ext (Matrix.ext fun i j => ?_)⟩
    have h00 := h2 0 0 rfl
    have h11 := h2 1 1 rfl
    have h10 := h1 index_blocks_empty
    fin_cases i <;> fin_cases j <;> simp_all
  · rintro ⟨a, rfl⟩
    refine ⟨mem_standardParabolic_empty.2 (by simp), fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j
    · simp
    · exact absurd hij index_blocks_empty.ne
    · exact absurd hij index_blocks_empty.ne'
    · simp

theorem eq_one_of_mem_standardUnipotentRadical {Θ : Set (standardBase 2).support} (hΘ : Θ ≠ ∅)
    {g : GL (Fin 2) R} (hg : g ∈ standardUnipotentRadical (blocks Θ) R) : g = 1 :=
  Units.ext (Matrix.ext fun i j => hg.2 i j (index_blocks hΘ i j))

section Points

variable (k A : Type*) [Field k] [CommRing A] [Algebra k A]

/-- The image in `GL(2, A)` of a subgroup `H` of `GL(2, k)`. -/
abbrev points (H : Subgroup (GL (Fin 2) k)) : Subgroup (GL (Fin 2) A) :=
  H.map (GeneralLinearGroup.map (algebraMap k A))

/-- The unipotent elements of `GL(2, k)`, in `GL(2, A)`. -/
def unipotentClass : Set (GL (Fin 2) A) :=
  {g | g ∈ points k A ⊤ ∧ ((g : Matrix (Fin 2) (Fin 2) A) - 1) ^ 2 = 0}

variable {k A}

/-- The identity is the only unipotent element of the Levi subgroup of the Borel subgroup. -/
theorem eq_one_of_mem_levi [Nontrivial A] {g : GL (Fin 2) A}
    (hg : g ∈ points k A (standardLevi (blocks ∅) k)) (hu : g ∈ unipotentClass k A) : g = 1 := by
  obtain ⟨d, hd, rfl⟩ := hg
  rw [eq_one_of_isDiag (mem_standardLevi_empty.1 hd), map_one]
  have hinj : Function.Injective (RingHom.mapMatrix (m := Fin 2) (algebraMap k A)) :=
    Matrix.map_injective (algebraMap k A).injective
  refine hinj ?_
  rw [map_pow, map_sub, map_one, map_zero]
  exact hu.2

theorem one_mem_unipotentClass : (1 : GL (Fin 2) A) ∈ unipotentClass k A :=
  ⟨one_mem _, by simp⟩

theorem conj_mem_unipotentClass {p g : GL (Fin 2) A} (hp : p ∈ points k A ⊤) :
    p * g * p⁻¹ ∈ unipotentClass k A ↔ g ∈ unipotentClass k A := by
  have key : ∀ {p g : GL (Fin 2) A}, p ∈ points k A ⊤ → g ∈ unipotentClass k A →
      p * g * p⁻¹ ∈ unipotentClass k A := by
    rintro p g hp ⟨hg, hu⟩
    refine ⟨mul_mem (mul_mem hp hg) (inv_mem hp), ?_⟩
    have h : ((p * g * p⁻¹ : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) - 1 =
        (p : Matrix (Fin 2) (Fin 2) A) * ((g : Matrix (Fin 2) (Fin 2) A) - 1) *
          (p⁻¹ : GL (Fin 2) A).1 := by
      rw [mul_sub, sub_mul, mul_one, Units.mul_inv]
      rfl
    rw [h, Units.conj_pow, hu, mul_zero, zero_mul]
  refine ⟨fun h => ?_, key hp⟩
  have := key (inv_mem hp) h
  rwa [inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right] at this

theorem points_radical_le (Θ : Set (standardBase 2).support) :
    points k A (standardUnipotentRadical (blocks Θ) k) ≤ standardUnipotentRadical (blocks Θ) A := by
  rintro _ ⟨g, hg, rfl⟩
  rcases eq_or_ne Θ ∅ with rfl | hΘ
  · obtain ⟨a, rfl⟩ := mem_standardUnipotentRadical_empty.1 hg
    refine mem_standardUnipotentRadical_empty.2 ⟨algebraMap k A a, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [eq_one_of_mem_standardUnipotentRadical hΘ hg, map_one]
    exact one_mem _

end Points

section Haar

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace (GL (Fin 2) A)] [BorelSpace (GL (Fin 2) A)]

open Classical in
/-- The measure on the unipotent radical over `A` that a measure `ν` on `A` gives: `ν` itself for
the upper triangular unipotent matrices, and the unit mass for the trivial group. -/
noncomputable def haar (ν : Measure A) (Θ : Set (standardBase 2).support) :
    Measure (standardUnipotentRadical (blocks Θ) A) :=
  if h : Θ = ∅ then radicalMeasure ν fun a => h ▸ mem_standardUnipotentRadical_empty.2 ⟨a, rfl⟩
  else Measure.dirac 1

theorem integral_haar_empty (ν : Measure A) (φ : GL (Fin 2) A → ℂ) :
    ∫ n, φ n ∂haar ν ∅ = ∫ a, φ (upperRightHom a) ∂ν := by
  rw [haar, dif_pos rfl]
  exact integral_radicalMeasure ν _ fun n => φ n

omit [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] [BorelSpace A]
  [BorelSpace (GL (Fin 2) A)] in
theorem integral_haar (ν : Measure A) {Θ : Set (standardBase 2).support} (hΘ : Θ ≠ ∅)
    (φ : GL (Fin 2) A → ℂ) : ∫ n, φ n ∂haar ν Θ = φ 1 := by
  have h (n : standardUnipotentRadical (blocks Θ) A) : φ n = φ 1 :=
    congrArg φ (eq_one_of_mem_standardUnipotentRadical hΘ n.2)
  rw [haar, dif_neg hΘ]
  simp only [h, integral_const, probReal_univ, one_smul]

/-- The measure on the unipotent radical is invariant under translations from both sides. -/
theorem map_haar (ν : Measure A) [ν.IsAddLeftInvariant] (Θ : Set (standardBase 2).support)
    (g : standardUnipotentRadical (blocks Θ) A) :
    (haar ν Θ).map (g * ·) = haar ν Θ ∧ (haar ν Θ).map (· * g) = haar ν Θ := by
  rcases eq_or_ne Θ ∅ with rfl | hΘ
  · rw [haar, dif_pos rfl]
    exact map_radicalMeasure ν _ (fun _ => mem_standardUnipotentRadical_empty.1) g
  · obtain rfl : g = 1 := Subtype.ext (eq_one_of_mem_standardUnipotentRadical hΘ g.2)
    simp only [one_mul, mul_one]
    exact ⟨Measure.map_id, Measure.map_id⟩

end Haar

end ComplementaryLemmas.ModifiedKernel
