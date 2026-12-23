/-
The unit cube of four-space cut into simplices and read through a continuous map: its boundary,
its class at the centre, and the cup product of two point cochains on it.
-/
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique
import Canon.Lemmas.Manifold.TorusCubeCycle
import Canon.Lemmas.Manifold.TorusCubeCup
import Canon.Lemmas.Duality.Support

/-!
# The cube as a singular chain of any space

The unit cube of `ℝᵈ` is the union of the `d!` simplices `1 ≥ x_{π 0} ≥ ⋯ ≥ x_{π (d - 1)} ≥ 0`
of the permutations `π` of the coordinates (`Manifold.FlatTorus.cubeVertex`).  The sum of these
simplices with the signs of the permutations, read through a continuous map `g` of `ℝᵈ` to a
space `Y`, is the singular chain `AlgebraicTopology.boxChain g`; read through the covering of
the torus it is the cube cycle of `Canon/Lemmas/Manifold/TorusCubeCycle.lean`, and the
computations here follow that file with an arbitrary `g` in place of the covering.

## Main definitions

* `AlgebraicTopology.boxChain g`: the cube cut into its signed simplices, read through `g`.

## Main results

* `AlgebraicTopology.singularChainBoundary_boxChain`: the faces inside the cube cancel in pairs;
  the boundary of the cube is the sum of the faces opposite to the first vertices of the
  simplices, which lie in the walls `x_{π 0} = 1`, and of the faces opposite to their last
  vertices, which lie in the walls `x_{π (d - 1)} = 0`.
* `AlgebraicTopology.singularChainBoundary_boxChain_mem`: in dimension four, if `g` sends the
  walls of the first two coordinates to `A` and the walls of the last two to `B`, the boundary
  of the cube is a sum of a chain carried by `A` and a chain carried by `B`.
* `AlgebraicTopology.homologousRel_boxChain`: if the only preimage of `p₀` is the barycentre of
  the simplex of the identity, the cube is homologous to that simplex relative to the
  complement of `p₀`: the other simplices miss the barycentre.
* `AlgebraicTopology.linearCombination_cochainCup_boxChain`: if `g` is a product of a map `g₁`
  of the first two coordinates and a map `g₂` of the last two, and `α`, `β` are `2`-cochains
  vanishing off the images of the points `(4/5, 3/5)` and `(2/5, 1/5)`, the cup products of
  their pull-backs, in both orders, take on the cube the product of the values of `α` and `β`
  on the triangle `(0, 0), (1, 0), (1, 1)`.  A front or back triangle of a simplex of the cube,
  projected to two coordinates, is degenerate, or it is the triangle `y ≥ x`, or it is the
  triangle `x ≥ y`; only the last one contains a point with `1 > x > y > 0`, and this happens
  for one permutation only: the identity for `α ∪ β`, the product of the transpositions
  `(0 2)` and `(1 3)`, of sign `1`, for `β ∪ α`.
-/

open CategoryTheory Simplicial Opposite Module
open scoped Manifold ContDiff

noncomputable section

namespace AlgebraicTopology

section Box

open Manifold.FlatTorus

variable {Y : Type} [TopologicalSpace Y]

/-- The cube `[0, 1]^d`, cut into the `d!` simplices of the permutations with their signs, read
through a continuous map `g`. -/
def boxChain {d : ℕ} (g : C(EuclideanSpace ℝ (Fin d), Y)) : singularChain Y d :=
  ∑ π : Equiv.Perm (Fin d),
    ((Equiv.Perm.sign π : ℤˣ) : ℤ) • affineChain g (Manifold.FlatTorus.cubeVertex π)

/-- The chains of the faces opposite to an inner vertex of the simplices of the cube, read
through any continuous map, cancel in pairs. -/
theorem sum_sign_smul_affineChain_cubeVertex_inner {m : ℕ}
    (g : C(EuclideanSpace ℝ (Fin (m + 1)), Y)) (i : Fin m) :
    ∑ π : Equiv.Perm (Fin (m + 1)), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
      affineChain g (cubeVertex π ∘ (i.castSucc.succ : Fin (m + 2)).succAbove) = 0 := by
  have hne : (i.castSucc : Fin (m + 1)) ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  have h1 := Equiv.sum_comp (Equiv.mulRight (Equiv.swap i.castSucc i.succ))
    (fun π : Equiv.Perm (Fin (m + 1)) => ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
      affineChain g (cubeVertex π ∘ (i.castSucc.succ : Fin (m + 2)).succAbove))
  have h2 : ∀ π : Equiv.Perm (Fin (m + 1)),
      ((Equiv.Perm.sign (Equiv.mulRight (Equiv.swap i.castSucc i.succ) π) : ℤˣ) : ℤ) •
        affineChain g (cubeVertex (Equiv.mulRight (Equiv.swap i.castSucc i.succ) π) ∘
            (i.castSucc.succ : Fin (m + 2)).succAbove) =
      -(((Equiv.Perm.sign π : ℤˣ) : ℤ) • affineChain g
        (cubeVertex π ∘ (i.castSucc.succ : Fin (m + 2)).succAbove)) := by
    intro π
    rw [Equiv.coe_mulRight, cubeVertex_mul_swap_comp_succAbove, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap hne]
    simp
  rw [Finset.sum_congr rfl fun π _ => h2 π, Finset.sum_neg_distrib] at h1
  exact self_eq_neg.1 h1.symm

/-- The boundary of the cube read through a continuous map: the faces opposite to the first
vertices of its simplices and the faces opposite to their last vertices. -/
theorem singularChainBoundary_boxChain {m : ℕ} (g : C(EuclideanSpace ℝ (Fin (m + 1)), Y)) :
    singularChainBoundary Y (m + 1) (boxChain g) =
      ∑ π : Equiv.Perm (Fin (m + 1)), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
          affineChain g (cubeVertex π ∘ (0 : Fin (m + 2)).succAbove) +
        (-1 : ℤ) ^ (m + 1) • ∑ π : Equiv.Perm (Fin (m + 1)), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
          affineChain g (cubeVertex π ∘ (Fin.last (m + 1)).succAbove) := by
  have hb : singularChainBoundary Y (m + 1) (boxChain g) =
      ∑ j : Fin (m + 2), (-1 : ℤ) ^ (j : ℕ) • ∑ π : Equiv.Perm (Fin (m + 1)),
        ((Equiv.Perm.sign π : ℤˣ) : ℤ) • affineChain g (cubeVertex π ∘ j.succAbove) := by
    rw [boxChain, map_sum]
    simp only [map_zsmul, singularChainBoundary_affineChain, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun π _ => smul_comm _ _ _
  rw [hb, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hinner : ∑ i : Fin m, (-1 : ℤ) ^ ((i.castSucc.succ : Fin (m + 2)) : ℕ) •
      ∑ π : Equiv.Perm (Fin (m + 1)), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
        affineChain g (cubeVertex π ∘ (i.castSucc.succ : Fin (m + 2)).succAbove) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [sum_sign_smul_affineChain_cubeVertex_inner, smul_zero]
  rw [hinner, zero_add, Fin.succ_last]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_last]

/-- On the face opposite to the first vertex of the simplex of `π` the coordinate `π 0` is `1`. -/
theorem affine_cubeVertex_comp_succAbove_zero_apply {m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    (s : stdSimplex ℝ (Fin (m + 1))) :
    SingularSimplex.affine (cubeVertex π ∘ (0 : Fin (m + 2)).succAbove) s (π 0) = 1 := by
  rw [affine_apply_coord]
  have h : ∀ k : Fin (m + 1), (cubeVertex π ∘ (0 : Fin (m + 2)).succAbove) k (π 0) = 1 := by
    intro k
    simp [cubeVertex_apply]
  simp only [h, mul_one]
  exact s.2.2

/-- On the face opposite to the last vertex of the simplex of `π` the coordinate of the last
index is `0`. -/
theorem affine_cubeVertex_comp_succAbove_last_apply {m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    (s : stdSimplex ℝ (Fin (m + 1))) :
    SingularSimplex.affine (cubeVertex π ∘ (Fin.last (m + 1)).succAbove) s (π (Fin.last m)) =
      0 := by
  rw [affine_apply_coord]
  have h : ∀ k : Fin (m + 1), (cubeVertex π ∘ (Fin.last (m + 1)).succAbove) k (π (Fin.last m)) =
      0 := by
    intro k
    have hk : (k : ℕ) ≤ m := Nat.lt_succ_iff.1 k.2
    simp [cubeVertex_apply, hk]
  simp only [h, mul_zero, Finset.sum_const_zero]

/-- **The boundary of the cube of dimension four.**  If `g` sends the walls `x₀, x₁ ∈ {0, 1}`
of the cube to `A` and the walls `x₂, x₃ ∈ {0, 1}` to `B`, the boundary of the cube read through
`g` is the sum of a chain carried by `A` and a chain carried by `B`. -/
theorem singularChainBoundary_boxChain_mem (g : C(EuclideanSpace ℝ (Fin 4), Y)) {A B : Set Y}
    (hA : ∀ q : EuclideanSpace ℝ (Fin 4), (q 0 = 0 ∨ q 0 = 1 ∨ q 1 = 0 ∨ q 1 = 1) → g q ∈ A)
    (hB : ∀ q : EuclideanSpace ℝ (Fin 4), (q 2 = 0 ∨ q 2 = 1 ∨ q 3 = 0 ∨ q 3 = 1) → g q ∈ B) :
    singularChainBoundary Y 4 (boxChain g) ∈ singularChainsIn Y A 3 ⊔ singularChainsIn Y B 3 := by
  have hface : ∀ (p : Fin 4 → EuclideanSpace ℝ (Fin 4)) (j : Fin 4) (c : ℝ),
      (c = 0 ∨ c = 1) → (∀ s, SingularSimplex.affine p s j = c) →
        affineChain g p ∈ singularChainsIn Y A 3 ⊔ singularChainsIn Y B 3 := by
    intro p j c hc h
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
      fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl | rfl
    · refine Submodule.mem_sup_left (affineChain_mem_singularChainsIn g p fun s => hA _ ?_)
      rcases hc with rfl | rfl
      · exact Or.inl (h s)
      · exact Or.inr (Or.inl (h s))
    · refine Submodule.mem_sup_left (affineChain_mem_singularChainsIn g p fun s => hA _ ?_)
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl (h s)))
      · exact Or.inr (Or.inr (Or.inr (h s)))
    · refine Submodule.mem_sup_right (affineChain_mem_singularChainsIn g p fun s => hB _ ?_)
      rcases hc with rfl | rfl
      · exact Or.inl (h s)
      · exact Or.inr (Or.inl (h s))
    · refine Submodule.mem_sup_right (affineChain_mem_singularChainsIn g p fun s => hB _ ?_)
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl (h s)))
      · exact Or.inr (Or.inr (Or.inr (h s)))
  rw [singularChainBoundary_boxChain (m := 3) g]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun π _ => Submodule.smul_mem _ _ ?_)
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun π _ => Submodule.smul_mem _ _ ?_))
  · exact hface _ (π 0) 1 (Or.inr rfl) fun s => affine_cubeVertex_comp_succAbove_zero_apply π s
  · exact hface _ (π (Fin.last 3)) 0 (Or.inl rfl) fun s =>
      affine_cubeVertex_comp_succAbove_last_apply π s

/-- **The cube at its centre.**  If the only point that `g` sends to `p₀` is the barycentre of
the simplex of the identity permutation, the cube read through `g` is homologous, relative to
the complement of `p₀`, to that simplex: the simplices of the other permutations miss the
barycentre. -/
theorem homologousRel_boxChain (g : C(EuclideanSpace ℝ (Fin 4), Y)) {p₀ : Y}
    (hg : ∀ q, g q = p₀ → q = Manifold.FlatTorus.cubeCentre 4) :
    HomologousRel {p₀}ᶜ (boxChain g)
      (affineChain g (Manifold.FlatTorus.cubeVertex (1 : Equiv.Perm (Fin 4)))) := by
  classical
  have hsum := Finset.add_sum_erase (Finset.univ : Finset (Equiv.Perm (Fin 4)))
    (fun π => ((Equiv.Perm.sign π : ℤˣ) : ℤ) • affineChain g (cubeVertex π)) (Finset.mem_univ 1)
  refine ⟨0, -∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))).erase 1,
    ((Equiv.Perm.sign π : ℤˣ) : ℤ) • affineChain g (cubeVertex π), ?_, ?_⟩
  · refine Submodule.neg_mem _ (Submodule.sum_mem _ fun π hπ => Submodule.smul_mem _ _ ?_)
    refine affineChain_mem_singularChainsIn g _ fun s hs => Finset.ne_of_mem_erase hπ ?_
    have h1 := hg _ (Set.mem_singleton_iff.1 hs)
    exact eq_one_of_forall_tailSum_eq (s := s) fun j => by
      rw [← affine_cubeVertex_apply, h1]
  · rw [map_zero, boxChain, ← hsum]
    simp only [Equiv.Perm.sign_one, Units.val_one, one_smul]
    abel

/-- The value of a real cochain on the cube read through a continuous map. -/
theorem linearCombination_boxChain {d : ℕ} (g : C(EuclideanSpace ℝ (Fin d), Y))
    (χ : singularCochain Y ℝ d) :
    Finsupp.linearCombination ℤ χ (boxChain g) =
      ∑ π : Equiv.Perm (Fin d), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
        χ (SingularSimplex.affineSimplex g (cubeVertex π)) := by
  rw [boxChain, map_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [map_zsmul, affineChain, Finsupp.linearCombination_single, one_smul]

/-- Two coordinates of a point of an affine simplex of `ℝᵈ` are the coordinates of the point of
the affine simplex of the plane on the projected vertices. -/
theorem affine_pair_apply {d n : ℕ} (P : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (i j : Fin d)
    (s : stdSimplex ℝ (Fin (n + 1))) :
    SingularSimplex.affine (fun k => !₂[P k i, P k j]) s =
      !₂[SingularSimplex.affine P s i, SingularSimplex.affine P s j] := by
  ext l
  fin_cases l
  · simp [affine_apply_coord]
  · simp [affine_apply_coord]

/-- An affine simplex of `ℝᵈ` read through `g` and pushed forward by a map that reads two
coordinates through `g₁` is the affine simplex of the plane on the projected vertices, read
through `g₁`. -/
theorem map_affineSimplex_pair {d n : ℕ} {Y₁ : Type} [TopologicalSpace Y₁]
    (g : C(EuclideanSpace ℝ (Fin d), Y)) (p : C(Y, Y₁)) (g₁ : C(EuclideanSpace ℝ (Fin 2), Y₁))
    (i j : Fin d) (h : ∀ q, p (g q) = g₁ !₂[q i, q j])
    (P : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    (TopCat.toSSet.map (TopCat.ofHom p)).app (op ⦋n⦌) (SingularSimplex.affineSimplex g P) =
      SingularSimplex.affineSimplex g₁ (fun k => !₂[P k i, P k j]) := by
  refine SingularSimplex.ext_toMap fun s => ?_
  change p (SingularSimplex.toMap (SingularSimplex.affineSimplex g P) s) =
    SingularSimplex.toMap (SingularSimplex.affineSimplex g₁ (fun k => !₂[P k i, P k j])) s
  rw [SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap, SingularSimplex.affineSimplex,
    SingularSimplex.toMap_ofMap]
  change p (g (SingularSimplex.affine P s)) =
    g₁ (SingularSimplex.affine (fun k => !₂[P k i, P k j]) s)
  rw [h, affine_pair_apply]

/-- The coordinates of a point of the triangle of the first three vertices of the simplex of
`π`. -/
theorem affine_cubeVertex_front_apply (π : Equiv.Perm (Fin 4)) (s : stdSimplex ℝ (Fin 3))
    (l : Fin 4) :
    SingularSimplex.affine ![cubeVertex π 0, cubeVertex π 1, cubeVertex π 2] s l =
      s 1 * (if ((π.symm l : Fin 4) : ℕ) < 1 then 1 else 0) +
        s 2 * (if ((π.symm l : Fin 4) : ℕ) < 2 then 1 else 0) := by
  rw [affine_apply_coord, Fin.sum_univ_three]
  simp [cubeVertex_apply]

/-- The coordinates of a point of the triangle of the last three vertices of the simplex of
`π`. -/
theorem affine_cubeVertex_back_apply (π : Equiv.Perm (Fin 4)) (s : stdSimplex ℝ (Fin 3))
    (l : Fin 4) :
    SingularSimplex.affine ![cubeVertex π 2, cubeVertex π 3, cubeVertex π 4] s l =
      s 0 * (if ((π.symm l : Fin 4) : ℕ) < 2 then 1 else 0) +
        s 1 * (if ((π.symm l : Fin 4) : ℕ) < 3 then 1 else 0) + s 2 := by
  rw [affine_apply_coord, Fin.sum_univ_three]
  have h4 : ((π.symm l : Fin 4) : ℕ) < 4 := (π.symm l).2
  simp [cubeVertex_apply, h4]

/-- A point of the front triangle of the simplex of `π` whose coordinates `i` and `j` are
`a > b > 0`: then `i = π 0` and `j = π 1`. -/
theorem symm_eq_of_affine_cubeVertex_front (π : Equiv.Perm (Fin 4)) {i j : Fin 4}
    {s : stdSimplex ℝ (Fin 3)} {a b : ℝ} (hb : 0 < b) (hab : b < a)
    (hi : SingularSimplex.affine ![cubeVertex π 0, cubeVertex π 1, cubeVertex π 2] s i = a)
    (hj : SingularSimplex.affine ![cubeVertex π 0, cubeVertex π 1, cubeVertex π 2] s j = b) :
    π.symm i = 0 ∧ π.symm j = 1 := by
  have h1 : 0 ≤ (s : Fin 3 → ℝ) 1 := s.2.1 1
  rw [affine_cubeVertex_front_apply] at hi hj
  obtain ⟨u, hu⟩ : ∃ u : Fin 4, π.symm i = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin 4, π.symm j = v := ⟨_, rfl⟩
  rw [hu] at hi ⊢
  rw [hv] at hj ⊢
  fin_cases u <;> fin_cases v <;> simp at hi hj ⊢ <;> linarith

/-- A point of the back triangle of the simplex of `π` whose coordinates `i` and `j` are
`1 > a > b`: then `i = π 2` and `j = π 3`. -/
theorem symm_eq_of_affine_cubeVertex_back (π : Equiv.Perm (Fin 4)) {i j : Fin 4}
    {s : stdSimplex ℝ (Fin 3)} {a b : ℝ} (hab : b < a) (ha : a < 1)
    (hi : SingularSimplex.affine ![cubeVertex π 2, cubeVertex π 3, cubeVertex π 4] s i = a)
    (hj : SingularSimplex.affine ![cubeVertex π 2, cubeVertex π 3, cubeVertex π 4] s j = b) :
    π.symm i = 2 ∧ π.symm j = 3 := by
  have h1 : 0 ≤ (s : Fin 3 → ℝ) 1 := s.2.1 1
  have hsum : (s : Fin 3 → ℝ) 0 + (s : Fin 3 → ℝ) 1 + (s : Fin 3 → ℝ) 2 = 1 := by
    have := s.2.2
    rwa [Fin.sum_univ_three] at this
  rw [affine_cubeVertex_back_apply] at hi hj
  obtain ⟨u, hu⟩ : ∃ u : Fin 4, π.symm i = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin 4, π.symm j = v := ⟨_, rfl⟩
  rw [hu] at hi ⊢
  rw [hv] at hj ⊢
  fin_cases u <;> fin_cases v <;> simp at hi hj ⊢ <;> linarith

/-- A cochain of the plane-parametrised space `Y₁` that vanishes off the point `y₁`, whose only
preimage under `g₁` is `c`, vanishes on every affine simplex that misses `c`. -/
theorem apply_affineSimplex_eq_zero_of_forall_ne {Y₁ : Type} [TopologicalSpace Y₁] {n : ℕ}
    (g₁ : C(EuclideanSpace ℝ (Fin 2), Y₁)) {y₁ : Y₁} {c : EuclideanSpace ℝ (Fin 2)}
    (hy₁ : ∀ u, g₁ u = y₁ → u = c) {α : singularCochain Y₁ ℝ n} (hα : IsVanishingOn α {y₁}ᶜ)
    (Q : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (hQ : ∀ s, SingularSimplex.affine Q s ≠ c) :
    α (SingularSimplex.affineSimplex g₁ Q) = 0 := by
  refine hα _ fun t ht => hQ t (hy₁ _ ?_)
  rw [SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap] at ht
  exact ht

/-- **The cup product of two point cochains on the cube.**  Let the map `g` of `ℝ⁴` be read
through `p₁` as `g₁` of the coordinates `i, j` and through `p₂` as `g₂` of the coordinates
`k, l`, let `α` vanish off a point whose only preimage under `g₁` is `c₁`, and `β` off a point
whose only preimage under `g₂` is `c₂`, where both `c₁` and `c₂` lie in the open triangle
`1 > x > y > 0`.  If `ρ` is the permutation with `ρ 0 = i`, `ρ 1 = j`, `ρ 2 = k`, `ρ 3 = l`,
only the simplex of `ρ` contributes to the cup product of the pull-backs of `α` and `β` on the
cube, and its contribution is the sign of `ρ` times the product of the values of `α` and `β` on
the triangle `(0, 0), (1, 0), (1, 1)`. -/
theorem linearCombination_cochainCup_boxChain_of_symm {Y₁ Y₂ : Type} [TopologicalSpace Y₁]
    [TopologicalSpace Y₂] (g : C(EuclideanSpace ℝ (Fin 4), Y)) (p₁ : C(Y, Y₁)) (p₂ : C(Y, Y₂))
    (g₁ : C(EuclideanSpace ℝ (Fin 2), Y₁)) (g₂ : C(EuclideanSpace ℝ (Fin 2), Y₂))
    {i j k l : Fin 4}
    (h₁ : ∀ q, p₁ (g q) = g₁ !₂[q i, q j]) (h₂ : ∀ q, p₂ (g q) = g₂ !₂[q k, q l])
    {y₁ : Y₁} {y₂ : Y₂} {c₁ c₂ : EuclideanSpace ℝ (Fin 2)}
    (hc₁ : 0 < c₁ 1 ∧ c₁ 1 < c₁ 0 ∧ c₁ 0 < 1) (hc₂ : 0 < c₂ 1 ∧ c₂ 1 < c₂ 0 ∧ c₂ 0 < 1)
    (hy₁ : ∀ u, g₁ u = y₁ → u = c₁) (hy₂ : ∀ u, g₂ u = y₂ → u = c₂)
    {α : singularCochain Y₁ ℝ 2} {β : singularCochain Y₂ ℝ 2} (hα : IsVanishingOn α {y₁}ᶜ)
    (hβ : IsVanishingOn β {y₂}ᶜ) (ρ : Equiv.Perm (Fin 4))
    (hρ : ρ.symm i = 0 ∧ ρ.symm j = 1 ∧ ρ.symm k = 2 ∧ ρ.symm l = 3) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2
        (singularCochainMap ℝ ℝ 2 p₁ α) (singularCochainMap ℝ ℝ 2 p₂ β)) (boxChain g) =
      ((Equiv.Perm.sign ρ : ℤˣ) : ℤ) •
        (α (SingularSimplex.affineSimplex g₁ ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) *
          β (SingularSimplex.affineSimplex g₂ ![!₂[0, 0], !₂[1, 0], !₂[1, 1]])) := by
  -- the value on the simplex of `π`
  have hterm : ∀ π : Equiv.Perm (Fin 4),
      cochainCup (LinearMap.mul ℝ ℝ) 2 2 (singularCochainMap ℝ ℝ 2 p₁ α)
          (singularCochainMap ℝ ℝ 2 p₂ β) (SingularSimplex.affineSimplex g (cubeVertex π)) =
        α (SingularSimplex.affineSimplex g₁ (fun m =>
            !₂[(![cubeVertex π 0, cubeVertex π 1, cubeVertex π 2] : Fin 3 → _) m i,
              (![cubeVertex π 0, cubeVertex π 1, cubeVertex π 2] : Fin 3 → _) m j])) *
          β (SingularSimplex.affineSimplex g₂ (fun m =>
            !₂[(![cubeVertex π 2, cubeVertex π 3, cubeVertex π 4] : Fin 3 → _) m k,
              (![cubeVertex π 2, cubeVertex π 3, cubeVertex π 4] : Fin 3 → _) m l])) := by
    intro π
    rw [Manifold.FlatTorus.cochainCup_two_two_affineSimplex, singularCochainMap_apply,
      singularCochainMap_apply, map_affineSimplex_pair g p₁ g₁ i j h₁,
      map_affineSimplex_pair g p₂ g₂ k l h₂]
  -- the front triangle hits `c₁` only if `π 0 = i` and `π 1 = j`
  have hfront : ∀ π : Equiv.Perm (Fin 4), ¬(π.symm i = 0 ∧ π.symm j = 1) →
      α (SingularSimplex.affineSimplex g₁ (fun m =>
          !₂[(![cubeVertex π 0, cubeVertex π 1, cubeVertex π 2] : Fin 3 → _) m i,
            (![cubeVertex π 0, cubeVertex π 1, cubeVertex π 2] : Fin 3 → _) m j])) = 0 := by
    intro π hπ
    refine apply_affineSimplex_eq_zero_of_forall_ne g₁ hy₁ hα _ fun s hs => hπ ?_
    rw [affine_pair_apply] at hs
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hs
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hs
    exact symm_eq_of_affine_cubeVertex_front π hc₁.1 hc₁.2.1 h0 h1
  -- the back triangle hits `c₂` only if `π 2 = k` and `π 3 = l`
  have hback : ∀ π : Equiv.Perm (Fin 4), ¬(π.symm k = 2 ∧ π.symm l = 3) →
      β (SingularSimplex.affineSimplex g₂ (fun m =>
          !₂[(![cubeVertex π 2, cubeVertex π 3, cubeVertex π 4] : Fin 3 → _) m k,
            (![cubeVertex π 2, cubeVertex π 3, cubeVertex π 4] : Fin 3 → _) m l])) = 0 := by
    intro π hπ
    refine apply_affineSimplex_eq_zero_of_forall_ne g₂ hy₂ hβ _ fun s hs => hπ ?_
    rw [affine_pair_apply] at hs
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hs
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hs
    exact symm_eq_of_affine_cubeVertex_back π hc₂.2.1 hc₂.2.2 h0 h1
  -- the triangles of `ρ`
  have hρf : (fun m : Fin 3 =>
      !₂[(![cubeVertex ρ 0, cubeVertex ρ 1, cubeVertex ρ 2] : Fin 3 → _) m i,
        (![cubeVertex ρ 0, cubeVertex ρ 1, cubeVertex ρ 2] : Fin 3 → _) m j]) =
      ![!₂[0, 0], !₂[1, 0], !₂[1, 1]] := by
    funext m
    fin_cases m <;> ext x <;> fin_cases x <;> simp [cubeVertex_apply, hρ.1, hρ.2.1]
  have hρb : (fun m : Fin 3 =>
      !₂[(![cubeVertex ρ 2, cubeVertex ρ 3, cubeVertex ρ 4] : Fin 3 → _) m k,
        (![cubeVertex ρ 2, cubeVertex ρ 3, cubeVertex ρ 4] : Fin 3 → _) m l]) =
      ![!₂[0, 0], !₂[1, 0], !₂[1, 1]] := by
    funext m
    fin_cases m <;> ext x <;> fin_cases x <;> simp [cubeVertex_apply, hρ.2.2.1, hρ.2.2.2]
  rw [linearCombination_boxChain, Finset.sum_eq_single ρ]
  · rw [hterm, hρf, hρb]
  · intro π _ hπ
    rw [hterm]
    by_cases hf : π.symm i = 0 ∧ π.symm j = 1
    · by_cases hb : π.symm k = 2 ∧ π.symm l = 3
      · exfalso
        refine hπ (Equiv.ext fun x => ?_)
        have e : ∀ (τ : Equiv.Perm (Fin 4)) (y z : Fin 4), τ.symm y = z → τ z = y :=
          fun τ y z h => by rw [← h, Equiv.apply_symm_apply]
        fin_cases x
        · exact (e π i 0 hf.1).trans (e ρ i 0 hρ.1).symm
        · exact (e π j 1 hf.2).trans (e ρ j 1 hρ.2.1).symm
        · exact (e π k 2 hb.1).trans (e ρ k 2 hρ.2.2.1).symm
        · exact (e π l 3 hb.2).trans (e ρ l 3 hρ.2.2.2).symm
      · rw [hback π hb, mul_zero, smul_zero]
    · rw [hfront π hf, zero_mul, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ ρ) h

/-- **The cup product of two point cochains on the cube of dimension four.**  Let `g` be read
through `p₁` as `g₁` of the first two coordinates and through `p₂` as `g₂` of the last two, let
the only preimage of `y₁` under `g₁` be `(4/5, 3/5)` and the only preimage of `y₂` under `g₂` be
`(2/5, 1/5)`, and let the `2`-cochains `α`, `β` vanish off `y₁`, `y₂`.  Then the cup products of
the pull-backs of `α` and `β`, in either order, take on the cube the product of the values of
`α` and `β` on the triangle `(0, 0), (1, 0), (1, 1)` read through `g₁` and `g₂`. -/
theorem linearCombination_cochainCup_boxChain {Y₁ Y₂ : Type} [TopologicalSpace Y₁]
    [TopologicalSpace Y₂] (g : C(EuclideanSpace ℝ (Fin 4), Y)) (p₁ : C(Y, Y₁)) (p₂ : C(Y, Y₂))
    (g₁ : C(EuclideanSpace ℝ (Fin 2), Y₁)) (g₂ : C(EuclideanSpace ℝ (Fin 2), Y₂))
    (h₁ : ∀ q, p₁ (g q) = g₁ !₂[q 0, q 1]) (h₂ : ∀ q, p₂ (g q) = g₂ !₂[q 2, q 3])
    {y₁ : Y₁} {y₂ : Y₂} (hy₁ : ∀ u, g₁ u = y₁ → u = !₂[4 / 5, 3 / 5])
    (hy₂ : ∀ u, g₂ u = y₂ → u = !₂[2 / 5, 1 / 5])
    {α : singularCochain Y₁ ℝ 2} {β : singularCochain Y₂ ℝ 2} (hα : IsVanishingOn α {y₁}ᶜ)
    (hβ : IsVanishingOn β {y₂}ᶜ) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2
        (singularCochainMap ℝ ℝ 2 p₁ α) (singularCochainMap ℝ ℝ 2 p₂ β)) (boxChain g) =
        α (SingularSimplex.affineSimplex g₁ ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) *
          β (SingularSimplex.affineSimplex g₂ ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) ∧
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2
        (singularCochainMap ℝ ℝ 2 p₂ β) (singularCochainMap ℝ ℝ 2 p₁ α)) (boxChain g) =
        α (SingularSimplex.affineSimplex g₁ ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) *
          β (SingularSimplex.affineSimplex g₂ ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) := by
  have hc₁ : (0 : ℝ) < (!₂[4 / 5, 3 / 5] : EuclideanSpace ℝ (Fin 2)) 1 ∧
      (!₂[4 / 5, 3 / 5] : EuclideanSpace ℝ (Fin 2)) 1 <
        (!₂[4 / 5, 3 / 5] : EuclideanSpace ℝ (Fin 2)) 0 ∧
      (!₂[4 / 5, 3 / 5] : EuclideanSpace ℝ (Fin 2)) 0 < 1 := by
    norm_num
  have hc₂ : (0 : ℝ) < (!₂[2 / 5, 1 / 5] : EuclideanSpace ℝ (Fin 2)) 1 ∧
      (!₂[2 / 5, 1 / 5] : EuclideanSpace ℝ (Fin 2)) 1 <
        (!₂[2 / 5, 1 / 5] : EuclideanSpace ℝ (Fin 2)) 0 ∧
      (!₂[2 / 5, 1 / 5] : EuclideanSpace ℝ (Fin 2)) 0 < 1 := by
    norm_num
  constructor
  · have h := linearCombination_cochainCup_boxChain_of_symm g p₁ p₂ g₁ g₂ h₁ h₂ hc₁ hc₂ hy₁ hy₂
      hα hβ 1 ⟨rfl, rfl, rfl, rfl⟩
    rw [h, Equiv.Perm.sign_one, Units.val_one, one_smul]
  · have hρ : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)).symm 2 = 0 ∧
        (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)).symm 3 = 1 ∧
        (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)).symm 0 = 2 ∧
        (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)).symm 1 = 3 := by
      decide
    have h := linearCombination_cochainCup_boxChain_of_symm g p₂ p₁ g₂ g₁ h₂ h₁ hc₂ hc₁ hy₂ hy₁
      hβ hα (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) hρ
    rw [h, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    simp only [mul_neg, mul_one, neg_neg, Units.val_one, one_smul]
    exact mul_comm _ _

end Box

end AlgebraicTopology
