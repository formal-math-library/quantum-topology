/-
The class of integral one and the connectedness of the triangulated Fermat surface.
-/
import Canon.Lemmas.CassonGordon.CyclicSurface.Degree

/-!
# The class of integral one of the Fermat surface

## Main results

* `Knot.CassonGordon.CyclicSurface.instPathConnectedSpace`: the surface is connected.
* `Knot.CassonGordon.CyclicSurface.topClass`, `totalDegree_topClass`: the class of integral one,
  which spans the classes of degree two (`eq_totalDegree_smul_topClass`).
-/

open Set Function AlgebraicTopology

noncomputable section

namespace Knot.CassonGordon.CyclicSurface

variable {N : ℕ} [NeZero N]

/-- Two points of one star are joined. -/
theorem joined_of_mem_star {k : Fin 3} {x : ZMod N} {p q : CyclicSurface N} (hp : p ∈ star k x)
    (hq : q ∈ star k x) : Joined p q := by
  obtain ⟨t, ht⟩ := exists_star_eq_face k x
  obtain ⟨H, hH⟩ := exists_contraction {k} (Finset.singleton_nonempty k) t
  rw [ht] at hp hq
  have hj : ∀ z (hz : z ∈ face {k} t.vertex),
      Joined z (faceCentre {k} (Finset.singleton_nonempty k) t) := fun z hz =>
    ⟨{ toFun := fun s => H (s, ⟨z, hz⟩)
       continuous_toFun := by fun_prop
       source' := congrArg Subtype.val (hH ⟨z, hz⟩).1
       target' := (hH ⟨z, hz⟩).2 }⟩
  exact (hj p hp).trans (hj q hq).symm

omit [NeZero N] in
/-- Vertices of different colours have a common neighbour. -/
theorem exists_mem_star_inter {i j : Fin 3} (h : i ≠ j) (x y : ZMod N) :
    ∃ p : CyclicSurface N, p ∈ star i x ∧ p ∈ star j y := by
  obtain ⟨k, hk | hk⟩ : ∃ k, (fstColour k = i ∧ sndColour k = j) ∨
      (fstColour k = j ∧ sndColour k = i) := by
    revert h
    revert i j
    decide
  · obtain ⟨t, h₁, h₂⟩ := exists_vertex_eq k (x, y)
    have := faceCentre_mem {fstColour k, sndColour k} (Finset.insert_nonempty _ _) t
    rw [← edgeStar_eq_face h₁ h₂, edgeStar, hk.1, hk.2] at this
    exact ⟨_, this.1, this.2⟩
  · obtain ⟨t, h₁, h₂⟩ := exists_vertex_eq k (y, x)
    have := faceCentre_mem {fstColour k, sndColour k} (Finset.insert_nonempty _ _) t
    rw [← edgeStar_eq_face h₁ h₂, edgeStar, hk.1, hk.2] at this
    exact ⟨_, this.2, this.1⟩

/-- **The surface is connected.** -/
instance instPathConnectedSpace : PathConnectedSpace (CyclicSurface N) where
  nonempty := ⟨faceCentre Finset.univ Finset.univ_nonempty ((0, 0), false)⟩
  joined p q := by
    obtain ⟨k, x, hp⟩ := exists_mem_star p
    obtain ⟨j, y, hq⟩ := exists_mem_star q
    obtain ⟨i, hik, hij⟩ := (show ∀ k j : Fin 3, ∃ i, i ≠ k ∧ i ≠ j by decide) k j
    obtain ⟨z, hz, hz'⟩ := exists_mem_star_inter hik 0 x
    obtain ⟨w, hw, hw'⟩ := exists_mem_star_inter hij 0 y
    exact ((joined_of_mem_star hp hz').trans (joined_of_mem_star hz hw)).trans
      (joined_of_mem_star hw' hq)

variable [Fact (1 < N)]

open Classical in
/-- A class of integral one exists. -/
theorem exists_totalDegree_eq_one :
    ∃ x : singularCohomologyB ℚ (CyclicSurface N) ℚ 2, totalDegree x = 1 := by
  let t₀ : Triangle N := ((0, 0), false)
  let u : singularCochain (CyclicSurface N) ℚ 0 := triangleCochain (Pi.single t₀ 1)
  let δu := singularCoboundary ℚ (CyclicSurface N) ℚ 0 u
  let f₂ : singularCochain (CyclicSurface N) ℚ 1 := fun τ =>
    if ∀ t, SingularSimplex.toMap τ t ∈ colourSet 0 then 0 else -δu τ
  have hu : IsVanishingOn δu (tripleSet (N := N)) := by
    rw [tripleSet_eq]
    exact isVanishingOn_coboundary_pieceCochain (s := triangleStar)
      (fun t => isOpen_face Finset.univ t.vertex) pairwise_disjoint_triangleStar (Pi.single t₀ 1)
  have h12 : IsVanishingOn (-δu - f₂) (colourSet 1 ∩ colourSet 2) := fun σ hσ => by
    simp only [Pi.sub_apply, Pi.neg_apply, f₂]
    split_ifs with h
    · rw [hu σ fun t => ⟨⟨h t, (hσ t).1⟩, (hσ t).2⟩]
      simp
    · ring
  have h02 : IsVanishingOn (0 - f₂) (colourSet 0 ∩ colourSet 2) := fun σ hσ => by
    simp only [Pi.sub_apply, Pi.zero_apply, f₂]
    rw [if_pos fun t => (hσ t).1]
    ring
  obtain ⟨φ, hφ, ζ, hζ, hζ', h0, h1, h2⟩ := exists_cocycle_cover (R := ℚ)
    (isOpen_colourSet 0) (isOpen_colourSet 1) (isOpen_colourSet 2) colourSet_union
    0 (-δu) f₂ (by simp [δu, singularCoboundary_sq_apply, isVanishingOn_zero])
    (h02.singularCoboundary ℚ) (h12.singularCoboundary ℚ)
  refine ⟨Submodule.Quotient.mk ⟨φ, mem_singularCocycles_iff.2 hφ⟩, ?_⟩
  have hd : HasTriangleData (Submodule.Quotient.mk ⟨φ, mem_singularCocycles_iff.2 hφ⟩)
      (Pi.single t₀ 1) := by
    refine ⟨_, ![0, -δu, f₂ + ζ], ![u, 0, 0], rfl, fun k => ?_, fun k => ?_, ?_⟩
    · fin_cases k
      exacts [h0, h1, h2]
    · fin_cases k
      · simp [fstColour, sndColour, δu, isVanishingOn_zero]
      · simpa [fstColour, sndColour, edgeSet, ← sub_sub] using h12.sub hζ'
      · simpa [fstColour, sndColour, edgeSet, ← sub_sub, sub_eq_add_neg, add_comm] using
          h02.sub hζ
    · simp [u, isVanishingOn_zero]
  rw [totalDegree_eq hd]
  show ∑ t, triangleSign t * Pi.single (M := fun _ => ℚ) t₀ 1 t = 1
  simp [Pi.single_apply, t₀, triangleSign]

/-- **The class of integral one.** -/
def topClass : singularCohomologyB ℚ (CyclicSurface N) ℚ 2 :=
  exists_totalDegree_eq_one.choose

/-- The integral of the top class. -/
theorem totalDegree_topClass : totalDegree (topClass (N := N)) = 1 :=
  exists_totalDegree_eq_one.choose_spec

/-- Every class is a multiple of the top class. -/
theorem eq_totalDegree_smul_topClass (x : singularCohomologyB ℚ (CyclicSurface N) ℚ 2) :
    x = totalDegree x • topClass :=
  sub_eq_zero.1 (eq_zero_of_totalDegree (by simp [totalDegree_topClass]))

end Knot.CassonGordon.CyclicSurface
