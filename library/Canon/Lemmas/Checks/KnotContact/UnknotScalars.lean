/-
The differentials of the chords of degree one of an unknot.
-/
import Canon.Lemmas.Checks.KnotContact.CoefficientValues
import Canon.Lemmas.KnotContact.BoundaryOrder.Invariance
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.UnknotRing

/-!
# The scalars of an unknot

On an unknot without chords of degree zero the differentials of the chords of degree one are
scalars.  They generate the ideal of `U + λ + μ + λ μ`, because the algebra has an augmentation over
a ring exactly where this element vanishes.

## Main results

* `Checks.ConormalDGA.span_scalars_unknot`
* `Checks.ConormalDGA.span_scalars_of_isFramedDifferential`
-/

noncomputable section

namespace Checks.ConormalDGA

open KnotContact NgDGA Windows

/-- The element `U + λ + μ + λ μ` by the units `λ`, `μ` and `U`. -/
theorem unknotScalar_eq : unknotScalar = (coefficientUnit 2 : Coefficient) + coefficientUnit 0 +
    coefficientUnit 1 + coefficientUnit 0 * coefficientUnit 1 := by
  have h (v : Fin 3 → ℤ) (i : Fin 3) (hv : v = Pi.single i 1) : monomial v = coefficientUnit i := by
    subst hv
    simp [monomial, coefficientUnit]
  have h1 : monomial ![1, 1, 0] = monomial ![1, 0, 0] * monomial ![0, 1, 0] := by
    rw [monomial, monomial, monomial, AddMonoidAlgebra.single_mul_single]
    congr 1
    ext i
    fin_cases i <;> simp
  rw [unknotScalar, h1, h _ 2 (by decide), h _ 0 (by decide), h _ 1 (by decide)]

section Words

variable {R X : Type*} [CommRing R] {deg : X → ℕ}

/-- Without generators of degree zero the elements of degree zero are scalars. -/
theorem exists_algebraMap_eq (h0 : ∀ x, deg x ≠ 0) {p : FreeAlgebra R X}
    (hp : p ∈ homog R deg 0) : ∃ r, algebraMap R _ r = p := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rcases w with - | ⟨y, w⟩
    · exact ⟨1, by simp⟩
    · rw [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at hw
      exact absurd hw.1 (h0 y)
  | zero => exact ⟨0, map_zero _⟩
  | add a b _ _ ha hb =>
    obtain ⟨r, rfl⟩ := ha
    obtain ⟨s, rfl⟩ := hb
    exact ⟨r + s, map_add _ _ _⟩
  | smul r a _ ha =>
    obtain ⟨s, rfl⟩ := ha
    exact ⟨r * s, by rw [map_mul, Algebra.smul_def]⟩

/-- The map that kills the generators kills the elements of positive degree. -/
theorem lift_zero_eq_zero {S : Type*} [CommRing S] [Algebra R S] {k : ℕ} (hk : k ≠ 0)
    {p : FreeAlgebra R X} (hp : p ∈ homog R deg k) :
    FreeAlgebra.lift R (fun _ => (0 : S)) p = 0 := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rcases w with - | ⟨y, w⟩
    · exact absurd hw.symm hk
    · simp
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, ha, smul_zero]

end Words

/-- The differential of a generator of the braid with one strand. -/
private theorem differentialGen_unknot (lam μ U V : Coefficientˣ) :
    differentialGen 1 lam μ U V [] (.c 0 0) =
      algebraMap Coefficient _ ((U - μ : Coefficient) - lam * (1 - V * μ)) := by
  simp [differentialGen, triangleMatrix, leftMatrix, longitudeDiagonal, ← FreeGroup.one_eq_mk]

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}
  {d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)}

/-- The scalars of an algebra that is that of the unknot. -/
private theorem span_scalars_eq (hd' : IsSemifree ReebChord.degree d)
    (hiso : IsStableTameIsomorphic ReebChord.degree d Generator.degree
      (differentialGen 1 (-coefficientUnit 0) (-coefficientUnit 1) (coefficientUnit 2) 1 []))
    (h0 : ∀ c : ReebChord K, c.degree ≠ 0) :
    Ideal.span {r : Coefficient | ∃ c : ReebChord K, c.degree = 1 ∧ d c = algebraMap _ _ r} =
      Ideal.span {unknotScalar} := by
  have hD := isSemifree_unknot (-coefficientUnit 0) (-coefficientUnit 1) (coefficientUnit 2) 1
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 (Set.singleton_subset_iff.2 ?_))
  · rintro r ⟨c, -, hr⟩
    have h1 := (isAugmentation_unknot (S := Coefficient ⧸ Ideal.span {unknotScalar})
      (-coefficientUnit 0) (-coefficientUnit 1) (coefficientUnit 2) 1 ?_).exists hD hd'
        (isStableTameIsomorphic_symm hiso)
    · obtain ⟨g, hg⟩ := h1
      have h2 := hg.map_d c
      rw [hr, AlgHom.commutes] at h2
      exact Ideal.Quotient.eq_zero_iff_mem.1 h2
    · refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
      convert Ideal.mem_span_singleton_self unknotScalar using 1
      rw [unknotScalar_eq]
      simp only [Units.val_neg, Units.val_one]
      ring
  · set I := Ideal.span {r : Coefficient | ∃ c : ReebChord K, c.degree = 1 ∧ d c = algebraMap _ _ r}
    have h1 : IsAugmentation ReebChord.degree d
        (FreeAlgebra.lift Coefficient fun _ => (0 : Coefficient ⧸ I)) := by
      refine ⟨fun _ _ => FreeAlgebra.lift_ι_apply .., fun c => ?_⟩
      have h2 := hd'.mem_homog c
      by_cases hc : c.degree = 1
      · rw [hc] at h2
        obtain ⟨r, hr⟩ := exists_algebraMap_eq h0 h2
        rw [← hr, AlgHom.commutes]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨c, hc, hr.symm⟩)
      · have := h0 c
        exact lift_zero_eq_zero (by omega) h2
    obtain ⟨g, hg⟩ := h1.exists hd' hD hiso
    have h2 := hg.map_d (.c 0 0)
    rw [differentialGen_unknot, AlgHom.commutes] at h2
    have h3 := Ideal.Quotient.eq_zero_iff_mem.1 h2
    simp only [Units.val_neg, Units.val_one] at h3
    refine SetLike.mem_coe.2 ?_
    convert h3 using 1
    rw [unknotScalar_eq]
    ring

/-- **The scalars of an unknot** for a differential by frames. -/
theorem span_scalars_of_isFramedDifferential (hf : IsFramedDifferential K J d)
    (hK : K.IsotopicB Knot.unknot) (h0 : ∀ c : ReebChord K, c.degree ≠ 0) :
    Ideal.span {r : Coefficient | ∃ c : ReebChord K, c.degree = 1 ∧ d c = algebraMap _ _ r} =
      Ideal.span {unknotScalar} :=
  span_scalars_eq hf.isSemifree (isStableTameIsomorphic_unknot hK hf) h0

/-- **The scalars of an unknot.** -/
theorem span_scalars_unknot (hd : IsConormalDifferential K J d) (hK : K.IsotopicB Knot.unknot)
    (h0 : ∀ c : ReebChord K, c.degree ≠ 0) :
    Ideal.span {r : Coefficient | ∃ c : ReebChord K, c.degree = 1 ∧ d c = algebraMap _ _ r} =
      Ideal.span {unknotScalar} :=
  have ⟨_, hf⟩ := hd.exists_isFramedDifferential
  span_scalars_eq (Supplements.isSemifree_conormalDifferential hd)
    (Supplements.isStableTameIsomorphic_differentialGen_of_turnWords hd
      ⟨one_pos, fun i j => Subsingleton.elim i j ▸ .rfl⟩ (isStableTameIsomorphic_unknot hK hf)) h0

end Checks.ConormalDGA

end
