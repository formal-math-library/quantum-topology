/-
The completed enveloping algebra of the Drinfeld–Kohno Lie algebra and chord diagrams.
-/
import Canon.ChordDiagram.DrinfeldKohnoEnveloping
import Canon.Lemmas.ChordDiagram.DrinfeldKohnoComul
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# The completed enveloping algebra of the Drinfeld–Kohno Lie algebra and chord diagrams

The isomorphism of the enveloping algebra with the horizontal chord diagrams carries the degrees
of the enveloping algebra to the numbers of chords, and those of its tensor square to the total
degrees of pairs of diagrams.

## Main results

* `ChordDiagram.DrinfeldKohnoLieAlgebra.map_envelopingPart`, `map_squarePart`.
* `ChordDiagram.DrinfeldKohnoLieAlgebra.envelopingEquiv`.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct
open Finset.HasAntidiagonal (antidiagonal mem_antidiagonal)

noncomputable section

namespace ChordDiagram.DrinfeldKohnoLieAlgebra

variable (K : Type*) [CommRing K] (n : ℕ)

/-- The enveloping algebra as chord diagrams. -/
def chordsEquiv :
    UniversalEnvelopingAlgebra K (DrinfeldKohnoLieAlgebra K n) ≃ₐ[K] HorizontalAlgebra K n :=
  AlgEquiv.ofBijective _ (bijective_lift_toChords K)

/-- The tensor square of the enveloping algebra as pairs of chord diagrams. -/
def squareEquiv :
    UniversalEnvelopingAlgebra K (DrinfeldKohnoLieAlgebra K n) ⊗[K]
        UniversalEnvelopingAlgebra K (DrinfeldKohnoLieAlgebra K n) ≃ₐ[K]
      HorizontalAlgebra K n ⊗[K] HorizontalAlgebra K n :=
  Algebra.TensorProduct.congr (chordsEquiv K n) (chordsEquiv K n)

variable {K n}

/-- A generator goes to its chord. -/
theorem chordsEquiv_genChord (c : Chord n) :
    chordsEquiv K n (UniversalEnvelopingAlgebra.ι K (genChord K c)) = HorizontalAlgebra.ι K c := by
  obtain ⟨i, j, h, rfl⟩ := Chord.exists_eq_mk c
  change UniversalEnvelopingAlgebra.lift K (toChords K n)
    (UniversalEnvelopingAlgebra.ι K (gen K i j h)) = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply, toChords_gen]
  rfl

/-- The enveloping part of degree `d` is the part of the diagrams with `d` chords. -/
theorem map_envelopingPart (d : ℕ) :
    (envelopingPart K n d).map (chordsEquiv K n).toAlgHom.toLinearMap =
      HorizontalAlgebra.gradedPart K n d := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · induction d with
    | zero =>
      rw [envelopingPart, pow_zero, Submodule.map_one]
      exact Submodule.one_le.2 SetLike.GradedOne.one_mem
    | succ d ih =>
      rw [envelopingPart, pow_succ, Submodule.map_mul]
      refine Submodule.mul_le.2 fun a ha b hb => SetLike.GradedMul.mul_mem (ih ha) ?_
      rw [envelopingGens, Submodule.map_span] at hb
      refine Submodule.span_le.2 ?_ hb
      rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨[c], rfl, ?_⟩
      rw [AlgHom.toLinearMap_apply, AlgEquiv.coe_toAlgHom, chordsEquiv_genChord]
      simp [HorizontalAlgebra.ofWord]
  · rintro _ ⟨w, rfl, rfl⟩
    induction w with
    | nil => exact ⟨1, SetLike.GradedOne.one_mem, by simp [HorizontalAlgebra.ofWord]⟩
    | cons c w ih =>
      obtain ⟨u, hu, hu'⟩ := ih
      refine ⟨UniversalEnvelopingAlgebra.ι K (genChord K c) * u, ?_, ?_⟩
      · rw [SetLike.mem_coe, List.length_cons, add_comm, envelopingPart, pow_add, pow_one]
        exact Submodule.mul_mem_mul (Submodule.subset_span ⟨c, rfl⟩) hu
      · rw [AlgHom.toLinearMap_apply, AlgEquiv.coe_toAlgHom] at hu' ⊢
        rw [map_mul, chordsEquiv_genChord, hu']
        simp [HorizontalAlgebra.ofWord]

/-- The isomorphism respects the degrees. -/
theorem chordsEquiv_mem_iff {d : ℕ}
    {u : UniversalEnvelopingAlgebra K (DrinfeldKohnoLieAlgebra K n)} :
    chordsEquiv K n u ∈ HorizontalAlgebra.gradedPart K n d ↔ u ∈ envelopingPart K n d := by
  rw [← map_envelopingPart]
  exact ⟨fun ⟨v, hv, e⟩ => (chordsEquiv K n).injective e ▸ hv, fun h => ⟨u, h, rfl⟩⟩

/-- The isomorphism sends each degree into the same number of chords. -/
theorem chordsEquiv_mem (d : ℕ) :
    ∀ u ∈ envelopingPart K n d, (chordsEquiv K n).toAlgHom u ∈ HorizontalAlgebra.gradedPart K n d :=
  fun _ h => chordsEquiv_mem_iff.2 h

/-- The inverse isomorphism sends each number of chords into the same degree. -/
theorem chordsEquiv_symm_mem (d : ℕ) : ∀ a ∈ HorizontalAlgebra.gradedPart K n d,
    (chordsEquiv K n).symm.toAlgHom a ∈ envelopingPart K n d :=
  fun a h => chordsEquiv_mem_iff.1 ((congrArg (· ∈ _) ((chordsEquiv K n).apply_symm_apply a)).mpr h)

variable (K n) in
/-- The completed enveloping algebra as completed chord diagrams. -/
def envelopingEquiv :
    GradedCompletion (envelopingPart K n) ≃ₐ[K]
      GradedCompletion (HorizontalAlgebra.gradedPart K n) :=
  AlgEquiv.ofAlgHom
    (GradedCompletion.map (chordsEquiv K n).toAlgHom chordsEquiv_mem)
    (GradedCompletion.map (chordsEquiv K n).symm.toAlgHom chordsEquiv_symm_mem)
    (AlgHom.ext fun y => GradedCompletion.ext fun d => by
      rw [AlgHom.comp_apply, GradedCompletion.component_map, GradedCompletion.component_map]
      exact AlgEquiv.apply_symm_apply _ _)
    (AlgHom.ext fun y => GradedCompletion.ext fun d => by
      rw [AlgHom.comp_apply, GradedCompletion.component_map, GradedCompletion.component_map]
      exact AlgEquiv.symm_apply_apply _ _)

/-- The terms of the image. -/
theorem component_envelopingEquiv (d : ℕ) (y : GradedCompletion (envelopingPart K n)) :
    GradedCompletion.component (HorizontalAlgebra.gradedPart K n) d (envelopingEquiv K n y) =
      chordsEquiv K n (GradedCompletion.component (envelopingPart K n) d y) :=
  GradedCompletion.component_map (chordsEquiv K n).toAlgHom chordsEquiv_mem d y

/-- The isomorphism respects the filtrations by degree. -/
theorem envelopingEquiv_mem_degreeGE_iff (m : ℕ) (y : GradedCompletion (envelopingPart K n)) :
    envelopingEquiv K n y ∈ GradedCompletion.degreeGE (HorizontalAlgebra.gradedPart K n) m ↔
      y ∈ GradedCompletion.degreeGE (envelopingPart K n) m := by
  rw [GradedCompletion.mem_degreeGE, GradedCompletion.mem_degreeGE]
  simp only [component_envelopingEquiv, map_eq_zero_iff _ (chordsEquiv K n).injective]

/-- The part of total degree `d` of the tensor square is that of pairs of diagrams. -/
theorem map_squarePart (d : ℕ) :
    (squarePart K n d).map (squareEquiv K n).toAlgHom.toLinearMap =
      ⨆ p ∈ antidiagonal d, Submodule.map₂ (TensorProduct.mk K _ _)
        (HorizontalAlgebra.gradedPart K n p.1) (HorizontalAlgebra.gradedPart K n p.2) := by
  set P : ℕ → Submodule K (HorizontalAlgebra K n ⊗[K] HorizontalAlgebra K n) := fun d =>
    ⨆ p ∈ antidiagonal d, Submodule.map₂ (TensorProduct.mk K _ _)
      (HorizontalAlgebra.gradedPart K n p.1) (HorizontalAlgebra.gradedPart K n p.2)
  have hmem : ∀ {i j d : ℕ}, i + j = d → ∀ {a b : HorizontalAlgebra K n}, a ∈ HorizontalAlgebra.gradedPart K n i →
      b ∈ HorizontalAlgebra.gradedPart K n j → a ⊗ₜ[K] b ∈ P d := fun {i j d} h {a b} ha hb => by
    simp only [P]
    refine Submodule.mem_iSup_of_mem (i, j) (Submodule.mem_iSup_of_mem ?_ ?_)
    · exact mem_antidiagonal.2 h
    · exact Submodule.apply_mem_map₂ (TensorProduct.mk K _ _) ha hb
  refine le_antisymm ?_ (iSup₂_le fun p hp => Submodule.map₂_le.2 fun a ha b hb => ?_)
  · induction d with
    | zero =>
      rw [squarePart, pow_zero, Submodule.map_one]
      exact Submodule.one_le.2 (hmem (i := 0) (j := 0) rfl SetLike.GradedOne.one_mem
        SetLike.GradedOne.one_mem)
    | succ d ih =>
      rw [squarePart, pow_succ, Submodule.map_mul]
      refine Submodule.mul_le.2 fun u hu g hg => ?_
      suffices h : P d ≤ (P (d + 1)).comap (LinearMap.mulRight K g) from h (ih hu)
      refine iSup₂_le fun p hp => Submodule.map₂_le.2 fun a ha b hb => ?_
      rw [mem_antidiagonal] at hp
      rw [Submodule.mem_comap, LinearMap.mulRight_apply, TensorProduct.mk_apply]
      suffices h : (squareGens K n).map (squareEquiv K n).toAlgHom.toLinearMap ≤
          (P (d + 1)).comap (LinearMap.mulLeft K (a ⊗ₜ[K] b)) from h hg
      rw [squareGens, Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp]
      refine sup_le ?_ ?_ <;> rw [envelopingGens, Submodule.map_span, Submodule.span_le] <;>
        rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩ <;>
        simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply,
          LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, AlgEquiv.coe_toAlgHom, squareEquiv,
          Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, chordsEquiv_genChord,
          map_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      · exact hmem (i := p.1 + 1) (j := p.2) (by omega) (SetLike.GradedMul.mul_mem ha
          (Submodule.subset_span ⟨[c], rfl, by simp [HorizontalAlgebra.ofWord]⟩)) hb
      · exact hmem (i := p.1) (j := p.2 + 1) (by omega) ha (SetLike.GradedMul.mul_mem hb
          (Submodule.subset_span ⟨[c], rfl, by simp [HorizontalAlgebra.ofWord]⟩))
  · obtain ⟨u, hu, rfl⟩ := (map_envelopingPart p.1).ge ha
    obtain ⟨v, hv, rfl⟩ := (map_envelopingPart p.2).ge hb
    refine ⟨u ⊗ₜ[K] v, ?_, by simp [squareEquiv]⟩
    rw [← mem_antidiagonal.1 hp, ← mul_one u, ← one_mul v, ← Algebra.TensorProduct.tmul_mul_tmul,
      SetLike.mem_coe, squarePart, pow_add]
    exact Submodule.mul_mem_mul (map_envelopingPart_le (includeLeft_mem K n) p.1 hu)
      (map_envelopingPart_le (includeRight_mem K n) p.2 hv)

/-- The isomorphism carries the comultiplication to that of chord diagrams. -/
theorem squareEquiv_comul (u : UniversalEnvelopingAlgebra K (DrinfeldKohnoLieAlgebra K n)) :
    squareEquiv K n (UniversalEnvelopingAlgebra.hopfAlgebra.comul K _ u) =
      chordsComul K n (chordsEquiv K n u) :=
  (chordsComul_lift u).symm

end ChordDiagram.DrinfeldKohnoLieAlgebra

end
