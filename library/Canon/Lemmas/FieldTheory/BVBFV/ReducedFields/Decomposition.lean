/-
The decomposition of the classes on a glued piece by their restrictions to the seam.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ReducedFields.Splitting

/-!
# Decomposition of the classes on a piece

A splitting along the seam decomposes the classes on the first piece into those of `σ₁(L₁ ∩ L₂^⊥)`,
those of `σ₁(L₁^×)` and those that vanish on the seam.  The first and the last together are the
classes that are not matched on the seam.  The classes of the other kind on that piece are the linear
forms on this space.  Those in `H(M₁, ∂₂M₁)°` are the sums of a form on the first summand and one on
the last, and they are the dual of the classes that are not matched.  The same holds on the second
piece.

## Main results

* `Supplements.SeamSplitting.existsUnique_decompositionA`, `existsUnique_decompositionB`
* `Supplements.SeamSplitting.mem_unpairedA_iff`, `mem_unpairedB_iff`
* `Supplements.SeamSplitting.bijective_annihilatorB`, `bijective_annihilatorA`
-/

open Function BVBFV BVBFV.BoundaryGluing Module

set_option maxSynthPendingDepth 3

namespace Supplements.SeamSplitting

section Linear

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (r : X →ₗ[ℝ] Y) (s : LinearMap.range r →ₗ[ℝ] X) (hs : ∀ y, r (s y) = y)
  {T U : Submodule ℝ (LinearMap.range r)} (hc : IsCompl T U)

include hs hc

/-- A section `s` of a linear map `r` over its image, and a decomposition of the image, decompose
the source: every vector is a sum of one over the first part, one over the second part and one in the
kernel. -/
theorem existsUnique_sum (x : X) :
    ∃! v : LinearMap.range r × LinearMap.range r × X,
      v.1 ∈ U ∧ v.2.1 ∈ T ∧ r v.2.2 = 0 ∧ s v.1 + s v.2.1 + v.2.2 = x := by
  obtain ⟨t, ht, u, hu, e⟩ := Submodule.mem_sup.1
    ((codisjoint_iff.1 hc.2).ge (Submodule.mem_top (x := r.rangeRestrict x)))
  have e' : (t : Y) + u = r x := congrArg Subtype.val e
  refine ⟨(u, t, x - (s u + s t)), ⟨hu, ht, ?_, add_sub_cancel _ _⟩, ?_⟩
  · rw [map_sub, map_add, hs, hs, ← e', add_comm, sub_self]
  · rintro ⟨u', t', k⟩ ⟨hu', ht', hk, rfl⟩
    dsimp only at hu' ht' hk e' ⊢
    rw [map_add, map_add, hs, hs, hk, add_zero] at e'
    have h : t - t' = u' - u := Subtype.ext <| by
      rw [Submodule.coe_sub, Submodule.coe_sub, sub_eq_sub_iff_add_eq_add, e']
    have h0 : t - t' = 0 := Submodule.disjoint_def.1 hc.1 _ (T.sub_mem ht ht')
      (h ▸ U.sub_mem hu' hu)
    obtain rfl := sub_eq_zero.1 h0
    obtain rfl : u' = u := sub_eq_zero.1 (h ▸ h0)
    rw [add_sub_cancel_left]

omit hc in
/-- The vectors that go to the part `U` of the image are the sums of one in the section over `U` and
one in the kernel. -/
theorem mem_comap_iff {V : Submodule ℝ Y} {x : X} : r x ∈ V ↔
    ∃ u ∈ V.comap (Submodule.subtype (LinearMap.range r)), ∃ k, r k = 0 ∧ s u + k = x := by
  constructor
  · intro h
    refine ⟨r.rangeRestrict x, h, x - s (r.rangeRestrict x), ?_, add_sub_cancel _ _⟩
    rw [map_sub, hs]
    exact sub_self _
  · rintro ⟨u, hu, k, hk, rfl⟩
    rw [map_add, hs, hk, add_zero]
    exact hu

end Linear

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P} {p q : ℕ}
  (C : SeamSplitting G)

/-- **Every class on the first piece is, in one way, a sum** of a class in `σ₁(L₁ ∩ L₂^⊥)`, one in
`σ₁(L₁^×)` and one that vanishes on the seam. -/
theorem existsUnique_decompositionA (x : P₁.cohomologyA p) :
    ∃! v : LinearMap.range (G.seamA p) × LinearMap.range (G.seamA p) × P₁.cohomologyA p,
      v.1 ∈ (G.orthogonalA p).comap (Submodule.subtype _) ∧ v.2.1 ∈ C.crossA p ∧
        G.seamA p v.2.2 = 0 ∧ C.sectionA p v.1 + C.sectionA p v.2.1 + v.2.2 = x :=
  existsUnique_sum _ _ (C.seamA_sectionA p) (C.isCompl_crossA p) x

/-- **Every class on the second piece is, in one way, a sum** of a class in `σ₂(L₁^⊥ ∩ L₂)`, one in
`σ₂(L₂^×)` and one that vanishes on the seam. -/
theorem existsUnique_decompositionB (y : P₂.cohomologyB q) :
    ∃! v : LinearMap.range (G.seamB q) × LinearMap.range (G.seamB q) × P₂.cohomologyB q,
      v.1 ∈ (G.orthogonalB q).comap (Submodule.subtype _) ∧ v.2.1 ∈ C.crossB q ∧
        G.seamB q v.2.2 = 0 ∧ C.sectionB q v.1 + C.sectionB q v.2.1 + v.2.2 = y :=
  existsUnique_sum _ _ (C.seamB_sectionB q) (C.isCompl_crossB q) y

/-- The classes `H(M₁, ∂₁M₁)'` are the sums of one in `σ₁(L₁ ∩ L₂^⊥)` and one that vanishes on the
seam. -/
theorem mem_unpairedA_iff {x : P₁.cohomologyA p} : x ∈ G.unpairedA p ↔
    ∃ u ∈ (G.orthogonalA p).comap (Submodule.subtype (LinearMap.range (G.seamA p))), ∃ k,
      G.seamA p k = 0 ∧ C.sectionA p u + k = x :=
  mem_comap_iff _ _ (C.seamA_sectionA p) (V := G.orthogonalA p)

/-- The classes `H(M₂, ∂₂M₂)'` are the sums of one in `σ₂(L₁^⊥ ∩ L₂)` and one that vanishes on the
seam. -/
theorem mem_unpairedB_iff {y : P₂.cohomologyB q} : y ∈ G.unpairedB q ↔
    ∃ u ∈ (G.orthogonalB q).comap (Submodule.subtype (LinearMap.range (G.seamB q))), ∃ k,
      G.seamB q k = 0 ∧ C.sectionB q u + k = y :=
  mem_comap_iff _ _ (C.seamB_sectionB q) (V := G.orthogonalB q)

/-- **The classes `H(M₁, ∂₂M₁)°` are the dual of `H(M₁, ∂₁M₁)'`** under integration of products. -/
theorem bijective_annihilatorB (h : q + p = n + 1) : Bijective
    ((classPairing P₁ p q).compl₁₂ (C.annihilatorB q).subtype (G.unpairedA p).subtype) := by
  have hc := C.isCompl_map_sectionA p
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => Subtype.ext ?_, fun g => ?_⟩
  · refine eq_zero_of_classPairing_right P₁ h _ fun x => ?_
    obtain ⟨x', hx', _, ⟨c, hc', rfl⟩, rfl⟩ := Submodule.mem_sup.1
      ((codisjoint_iff.1 hc.2).ge (Submodule.mem_top (x := x)))
    rw [map_add, C.mem_annihilatorB.1 y.2 _ c hc', add_zero]
    exact LinearMap.congr_fun hy ⟨x', hx'⟩
  · obtain ⟨y, hy⟩ := surjective_classPairing P₁ h
      (g ∘ₗ Submodule.projectionOnto _ _ hc)
    have hy' : ∀ x, classPairing P₁ p q y x = g (Submodule.projectionOnto _ _ hc x) :=
      LinearMap.congr_fun hy
    refine ⟨⟨y, C.mem_annihilatorB.2 fun p' x hx => ?_⟩, LinearMap.ext fun x => ?_⟩
    · by_cases hp : p' = p
      · subst hp
        rw [hy', Submodule.projectionOnto_apply_of_mem_right hc ⟨x, hx, rfl⟩, map_zero]
      · rw [classPairing_eq_zero P₁ (by omega), LinearMap.zero_apply, LinearMap.zero_apply]
    · exact (hy' x).trans (congrArg g (Submodule.projectionOnto_apply_left hc x))

/-- **The classes `H(M₂, ∂₁M₂)°` are the dual of `H(M₂, ∂₂M₂)'`** under integration of products. -/
theorem bijective_annihilatorA (h : q + p = n + 1) : Bijective
    ((classPairing P₂ p q).flip.compl₁₂ (C.annihilatorA p).subtype (G.unpairedB q).subtype) := by
  have hc := C.isCompl_map_sectionB q
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_, fun g => ?_⟩
  · refine eq_zero_of_classPairing_left P₂ h _ fun y => ?_
    obtain ⟨y', hy', _, ⟨d, hd, rfl⟩, rfl⟩ := Submodule.mem_sup.1
      ((codisjoint_iff.1 hc.2).ge (Submodule.mem_top (x := y)))
    rw [map_add, LinearMap.add_apply, C.mem_annihilatorA.1 x.2 _ d hd, add_zero]
    exact LinearMap.congr_fun hx ⟨y', hy'⟩
  · obtain ⟨x, hx⟩ := surjective_classPairing_flip P₂ h
      (g ∘ₗ Submodule.projectionOnto _ _ hc)
    have hx' : ∀ y, classPairing P₂ p q y x = g (Submodule.projectionOnto _ _ hc y) :=
      LinearMap.congr_fun hx
    refine ⟨⟨x, C.mem_annihilatorA.2 fun q' y hy => ?_⟩, LinearMap.ext fun y => ?_⟩
    · by_cases hq : q' = q
      · subst hq
        rw [hx', Submodule.projectionOnto_apply_of_mem_right hc ⟨y, hy, rfl⟩, map_zero]
      · rw [classPairing_eq_zero P₂ (by omega), LinearMap.zero_apply, LinearMap.zero_apply]
    · exact (hx' y).trans (congrArg g (Submodule.projectionOnto_apply_left hc y))

end Supplements.SeamSplitting
