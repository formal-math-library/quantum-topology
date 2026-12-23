/-
The part of a piece's residual fields that is annihilated by a complement on the seam.
-/
import Canon.FieldTheory.BVBFV.SeamSplitting

/-!
# Splittings of the classes on the seam

Sections of the restrictions to the seam and complements in their images exist.  The complements
split off from the classes on a piece those that do not come from the glued manifold.  On the
classes of the other kind that are orthogonal to them extension by zero is injective, and these give
all classes that are extended by zero.

## Main results

* `BVBFV.SeamSplitting.isCompl_map_sectionA`, `isCompl_map_sectionB`
* `BVBFV.SeamSplitting.eq_zero_of_extendA`, `eq_zero_of_extendB`
* `BVBFV.SeamSplitting.exists_extendA_eq`, `exists_extendB_eq`
-/

open BVBFV.BoundaryGluing

set_option maxSynthPendingDepth 3

namespace BVBFV.SeamSplitting

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P} {p q : ℕ}

/-- **Sections and complements can be chosen.** -/
instance : Nonempty (SeamSplitting G) := by
  choose sA hsA using fun p => (G.seamA p).rangeRestrict.exists_rightInverse_of_surjective
    (G.seamA p).range_rangeRestrict
  choose sB hsB using fun q => (G.seamB q).rangeRestrict.exists_rightInverse_of_surjective
    (G.seamB q).range_rangeRestrict
  choose cA hcA using fun p => Submodule.exists_isCompl
    ((G.orthogonalA p).comap (LinearMap.range (G.seamA p)).subtype)
  choose cB hcB using fun q => Submodule.exists_isCompl
    ((G.orthogonalB q).comap (LinearMap.range (G.seamB q)).subtype)
  exact ⟨⟨sA, fun p x => congrArg Subtype.val (LinearMap.congr_fun (hsA p) x), sB,
    fun q y => congrArg Subtype.val (LinearMap.congr_fun (hsB q) y), cA, fun p => (hcA p).symm, cB,
    fun q => (hcB q).symm⟩⟩

/-- A section of a linear map takes a complement of a subspace to one of its preimage. -/
theorem isCompl_comap_map {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] {r : X →ₗ[ℝ] Y} {s : Y →ₗ[ℝ] X} (h : ∀ y, r (s y) = y) {T U : Submodule ℝ Y}
    (hc : IsCompl T U) : IsCompl (U.comap r) (T.map s) := by
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
  · rintro _ hu ⟨t, ht, rfl⟩
    rw [Submodule.mem_comap, h] at hu
    rw [Submodule.disjoint_def.1 hc.1 t ht hu, map_zero]
  · obtain ⟨t, ht, u, hu, e⟩ := Submodule.mem_sup.1
      ((codisjoint_iff.1 hc.2).ge (Submodule.mem_top (x := r x)))
    refine Submodule.mem_sup.2 ⟨x - s t, ?_, _, ⟨t, ht, rfl⟩, sub_add_cancel _ _⟩
    rwa [Submodule.mem_comap, map_sub, h, ← e, add_sub_cancel_left]

variable (C : SeamSplitting G)

/-- The section of the complement in `L₁` is a complement of the classes on `M₁` that come from `M`.
-/
theorem isCompl_map_sectionA (p : ℕ) : IsCompl (G.unpairedA p) ((C.crossA p).map (C.sectionA p)) :=
  isCompl_comap_map (r := (G.seamA p).rangeRestrict) (fun x => Subtype.ext (C.seamA_sectionA p x))
    (C.isCompl_crossA p)

/-- The section of the complement in `L₂` is a complement of the classes on `M₂` that come from `M`.
-/
theorem isCompl_map_sectionB (q : ℕ) : IsCompl (G.unpairedB q) ((C.crossB q).map (C.sectionB q)) :=
  isCompl_comap_map (r := (G.seamB q).rangeRestrict) (fun y => Subtype.ext (C.seamB_sectionB q y))
    (C.isCompl_crossB q)

/-- A class on the second piece is in `H(M₂, ∂₁M₂)°` if the integrals of its products with
`σ₂(L₂^×)` are zero. -/
theorem mem_annihilatorA {x : P₂.cohomologyA p} : x ∈ C.annihilatorA p ↔
    ∀ q, ∀ y ∈ C.crossB q, classPairing P₂ p q (C.sectionB q y) x = 0 := by
  simp only [annihilatorA, Submodule.mem_iInf, LinearMap.mem_ker]

/-- A class on the first piece is in `H(M₁, ∂₂M₁)°` if the integrals of its products with
`σ₁(L₁^×)` are zero. -/
theorem mem_annihilatorB {y : P₁.cohomologyB q} : y ∈ C.annihilatorB q ↔
    ∀ p, ∀ x ∈ C.crossA p, classPairing P₁ p q y (C.sectionA p x) = 0 := by
  simp only [annihilatorB, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.flip_apply]

/-- Extension by zero from the second piece is injective on the classes that are orthogonal to the
image of the complement. -/
theorem eq_zero_of_extendA {x : P₂.cohomologyA p} (hx : x ∈ C.annihilatorA p)
    (h : G.extendA p x = 0) : x = 0 := by
  by_cases hp : p ≤ n + 1
  swap
  · exact P₂.cohomologyA_eq_zero (by omega) _
  refine eq_zero_of_classPairing_left P₂ (q := n + 1 - p) (by omega) _ fun y => ?_
  obtain ⟨y', hy', _, ⟨d, hd, rfl⟩, rfl⟩ := Submodule.mem_sup.1
    ((codisjoint_iff.1 (C.isCompl_map_sectionB (n + 1 - p)).2).ge (Submodule.mem_top (x := y)))
  obtain ⟨z, rfl⟩ := G.exists_restrictB_eq_iff.2 hy'
  rw [map_add, LinearMap.add_apply, C.mem_annihilatorA.1 hx _ d hd, add_zero,
    ← G.classPairing_extendA, h, map_zero]

/-- Extension by zero from the first piece is injective on the classes that are orthogonal to the
image of the complement. -/
theorem eq_zero_of_extendB {y : P₁.cohomologyB q} (hy : y ∈ C.annihilatorB q)
    (h : G.extendB q y = 0) : y = 0 := by
  by_cases hq : q ≤ n + 1
  swap
  · exact P₁.cohomologyB_eq_zero (by omega) _
  refine eq_zero_of_classPairing_right P₁ (p := n + 1 - q) (by omega) _ fun x => ?_
  obtain ⟨x', hx', _, ⟨c, hc, rfl⟩, rfl⟩ := Submodule.mem_sup.1
    ((codisjoint_iff.1 (C.isCompl_map_sectionA (n + 1 - q)).2).ge (Submodule.mem_top (x := x)))
  obtain ⟨z, rfl⟩ := G.exists_restrictA_eq_iff.2 hx'
  rw [map_add, C.mem_annihilatorB.1 hy _ c hc, add_zero, ← G.classPairing_extendB, h, map_zero,
    LinearMap.zero_apply]

/-- Every class extended by zero from the second piece is the extension of one that is orthogonal to
the image of the complement. -/
theorem exists_extendA_eq (x : P₂.cohomologyA p) :
    ∃ x' ∈ C.annihilatorA p, G.extendA p x' = G.extendA p x := by
  by_cases hp : p ≤ n + 1
  swap
  · exact ⟨0, zero_mem _, congrArg _ (P₂.cohomologyA_eq_zero (by omega) _).symm⟩
  have hc := C.isCompl_map_sectionB (n + 1 - p)
  obtain ⟨x', hx'⟩ := surjective_classPairing_flip P₂ (p := p) (q := n + 1 - p) (by omega)
    (((classPairing P₂ p (n + 1 - p)).flip x).comp (Submodule.projection _ _ hc))
  have hx'' : ∀ y, classPairing P₂ p (n + 1 - p) y x' =
      classPairing P₂ p (n + 1 - p) (Submodule.projection _ _ hc y) x := LinearMap.congr_fun hx'
  refine ⟨x', C.mem_annihilatorA.2 fun q y hy => ?_, ?_⟩
  · by_cases hq : q = n + 1 - p
    · subst hq
      rw [hx'', Submodule.projection_apply_of_mem_right hc ⟨y, hy, rfl⟩, map_zero,
        LinearMap.zero_apply]
    · rw [classPairing_eq_zero P₂ (by omega), LinearMap.zero_apply, LinearMap.zero_apply]
  · refine sub_eq_zero.1 (eq_zero_of_classPairing_left P (q := n + 1 - p) (by omega) _ fun y => ?_)
    rw [map_sub, G.classPairing_extendA, G.classPairing_extendA, hx'',
      Submodule.projection_apply_of_mem_left hc (G.exists_restrictB_eq_iff.1 ⟨y, rfl⟩), sub_self]

/-- Every class extended by zero from the first piece is the extension of one that is orthogonal to
the image of the complement. -/
theorem exists_extendB_eq (y : P₁.cohomologyB q) :
    ∃ y' ∈ C.annihilatorB q, G.extendB q y' = G.extendB q y := by
  by_cases hq : q ≤ n + 1
  swap
  · exact ⟨0, zero_mem _, congrArg _ (P₁.cohomologyB_eq_zero (by omega) _).symm⟩
  have hc := C.isCompl_map_sectionA (n + 1 - q)
  obtain ⟨y', hy'⟩ := surjective_classPairing P₁ (p := n + 1 - q) (q := q) (by omega)
    ((classPairing P₁ (n + 1 - q) q y).comp (Submodule.projection _ _ hc))
  have hy'' : ∀ x, classPairing P₁ (n + 1 - q) q y' x =
      classPairing P₁ (n + 1 - q) q y (Submodule.projection _ _ hc x) := LinearMap.congr_fun hy'
  refine ⟨y', C.mem_annihilatorB.2 fun p x hx => ?_, ?_⟩
  · by_cases hp : p = n + 1 - q
    · subst hp
      rw [hy'', Submodule.projection_apply_of_mem_right hc ⟨x, hx, rfl⟩, map_zero]
    · rw [classPairing_eq_zero P₁ (by omega), LinearMap.zero_apply, LinearMap.zero_apply]
  · refine sub_eq_zero.1 (eq_zero_of_classPairing_right P (p := n + 1 - q) (by omega) _ fun x => ?_)
    rw [map_sub, LinearMap.sub_apply, G.classPairing_extendB, G.classPairing_extendB, hy'',
      Submodule.projection_apply_of_mem_left hc (G.exists_restrictA_eq_iff.1 ⟨x, rfl⟩), sub_self]

end BVBFV.SeamSplitting
