import Canon.Jacobi.VogelElements
import Canon.Jacobi.VogelAlgebra
import Canon.Jacobi.Truncation
import Canon.Lemmas.Jacobi.VogelLadder

/-!
# Checks for Vogel's elements `t` and `x_k`

The element `t` is the class of the triangle of the lemma library. It is not zero, a permutation
of the legs multiplies it by its sign, so that it is an element of Vogel's algebra, it has three
trivalent vertices, and the weight system of the alternating tensor on three colours takes the
value `-1` on it.

The elements `x_k` are tested against Vogel's identities `x_1 = 2 t` and `x_2 = t ^ 2`, which
fix the orders at the vertices and the places of the legs, and on `x_3`, the first element of the
family in the range of the source: the weight system of the alternating tensor takes the value
`-4` on it. For every `k` the class `x_k` has `2 k + 1` trivalent vertices and changes sign when
the first two legs are exchanged.

The family made of `t` and the `x_k` with `k ≥ 3` is tested by
its members and non-members `x_1`, `x_2`, by these two weights, by the numbers of vertices and by
the sign under the exchange of two legs.
-/

namespace Jacobi

namespace VogelElementsSanity

open Diagram Equiv VogelAlgebra

/-- A class of a graph whose number of trivalent vertices is not `d` has no part with `d`
trivalent vertices. -/
theorem vertexProj_cls_of_ne {V : Type} [Fintype V] (D : Diagram V (Fin 3)) {d : ℕ}
    (h : Fintype.card V ≠ d) : Space.vertexProj ℚ (Fin 3) d (D.cls ℚ) = 0 := by
  rw [Diagram.cls, Space.vertexProj_of, if_neg h]

/-- A class of a graph with `d` trivalent vertices is its own part with `d` trivalent
vertices. -/
theorem vertexProj_cls_of_eq {V : Type} [Fintype V] (D : Diagram V (Fin 3)) {d : ℕ}
    (h : Fintype.card V = d) : Space.vertexProj ℚ (Fin 3) d (D.cls ℚ) = D.cls ℚ := by
  rw [Diagram.cls, Space.vertexProj_of, if_pos h]

/-! ### The element `t` -/

/-- The element `t` is the class of the triangle `Jacobi.Diagram.triangle` of the lemma library,
whose class is known to be antisymmetric and not zero. -/
theorem vogelT_val : (vogelT : Space ℚ (Fin 3)) = triangle.cls ℚ := rfl

/-- The weight system of the alternating tensor on three colours takes the value `-1` on `t`,
for the legs coloured `0`, `1`, `2`. -/
theorem epsilonWeight_vogelT :
    Space.epsilonWeight ℚ (fun l : Fin 3 => l) (vogelT : Space ℚ (Fin 3)) = -1 := by
  rw [vogelT_val, Space.epsilonWeight_cls, stateSum_epsilonInt_triangle]
  norm_num

/-- The element `t` is not zero. -/
theorem vogelT_ne_zero : vogelT ≠ 0 := by
  intro h
  have h1 : (vogelT : Space ℚ (Fin 3)) = 0 := by rw [h]; rfl
  exact cls_triangle_ne_zero ℚ h1

/-- A permutation of the three legs multiplies `t` by its sign. -/
theorem relabelLegs_vogelT (σ : Perm (Fin 3)) :
    Space.relabelLegs ℚ σ (vogelT : Space ℚ (Fin 3)) = Perm.sign σ • (vogelT : Space ℚ (Fin 3)) :=
  relabelLegs_triangle_cls ℚ σ

/-- Exchanging the first two legs, the reflection of the picture in the vertical axis, changes
the sign of `t`. -/
theorem relabelLegs_swap_vogelT :
    Space.relabelLegs ℚ (swap 0 1) (vogelT : Space ℚ (Fin 3)) = -(vogelT : Space ℚ (Fin 3)) :=
  relabelLegs_swap_triangle_cls ℚ (by decide)

/-- The element `t` lies in the space `Λ` of the antisymmetric elements. -/
theorem vogelT_mem_lambda : (vogelT : Space ℚ (Fin 3)) ∈ Lambda :=
  triangle_cls_mem_lambda

/-- The element `t` is the class of exactly one element of Vogel's algebra. -/
theorem existsUnique_vogelAlgebra_vogelT :
    ∃! t : VogelAlgebra, Lambda.val (toLambda t) = vogelT :=
  ⟨toLambda.symm ⟨vogelT, vogelT_mem_lambda⟩, rfl,
    fun _ hs => toLambda.injective (Subtype.ext hs)⟩

/-- The element `t` is a class of a graph with three trivalent vertices: with its three legs the
graph has six vertices, and `t` has degree `3`. -/
theorem vogelT_mem_trivalentPart :
    (vogelT : Space ℚ (Fin 3)) ∈ Space.trivalentPart ℚ (Fin 3) 3 :=
  Space.cls_mem_trivalentPart ℚ vogelTriangle

/-- The element `t` is not a multiple of the class of the tripod, the unit of Vogel's algebra:
the tripod has one trivalent vertex and the triangle has three. -/
theorem vogelT_ne_smul_tripod (c : ℚ) : (vogelT : Space ℚ (Fin 3)) ≠ c • tripod.cls ℚ := by
  intro h
  have h1 := congrArg (Space.vertexProj ℚ (Fin 3) 3) h
  rw [map_smul, vertexProj_cls_of_ne tripod (by decide), smul_zero, vogelT_val,
    vertexProj_cls_of_eq triangle (by decide)] at h1
  exact cls_triangle_ne_zero ℚ h1

/-! ### The elements `x_k` -/

/-- A ladder with `k` rungs has `2 k + 1` trivalent vertices. -/
theorem card_ladderVertex (k : ℕ) : Fintype.card (LadderVertex k) = 2 * k + 1 :=
  Diagram.card_ladderVertex k

/-- The value for `k = 0`, outside the range of the source, is zero. -/
theorem vogelX_zero : vogelX 0 = 0 :=
  Subtype.ext cls_vogelLadder_zero

/-- Vogel's identity `x_1 = 2 t`. -/
theorem vogelX_one : vogelX 1 = 2 • vogelT :=
  Subtype.ext cls_vogelLadder_one

/-- The element `x_2` is the class of the triangle with a triangle in place of a vertex. -/
theorem vogelX_two_val : (vogelX 2 : Space ℚ (Fin 3)) = triangleSquare.cls ℚ :=
  cls_vogelLadder_two

/-- Vogel's identity `x_2 = t ^ 2`, in Vogel's algebra. -/
theorem vogelX_two (t : VogelAlgebra) (ht : Lambda.val (toLambda t) = vogelT) :
    Lambda.val (toLambda (t ^ 2)) = vogelX 2 := by
  have h : toLambda t = ⟨triangle.cls ℚ, triangle_cls_mem_lambda⟩ := Subtype.ext ht
  have h2 : toLambda (t * t) = toLambda t * toLambda t := Lambda.mul_comm (toLambda t) (toLambda t)
  rw [pow_two, h2, h, val_triangle_mul_triangle, vogelX_two_val]

/-- The weight system of the alternating tensor on three colours takes the value `-2` on `x_1`,
for the legs coloured `0`, `1`, `2`. -/
theorem epsilonWeight_vogelX_one :
    Space.epsilonWeight ℚ (fun l : Fin 3 => l) (vogelX 1 : Space ℚ (Fin 3)) = -2 := by
  rw [vogelX_one]
  change Space.epsilonWeight ℚ (fun l : Fin 3 => l) (2 • (vogelT : Space ℚ (Fin 3))) = -2
  rw [map_nsmul, epsilonWeight_vogelT]
  norm_num

/-- The weight system of the alternating tensor on three colours takes the value `1` on `x_2`,
for the legs coloured `0`, `1`, `2`. -/
theorem epsilonWeight_vogelX_two :
    Space.epsilonWeight ℚ (fun l : Fin 3 => l) (vogelX 2 : Space ℚ (Fin 3)) = 1 := by
  rw [vogelX_two_val, Space.epsilonWeight_cls, stateSum_epsilonInt_triangleSquare]
  norm_num

/-- The weight system of the alternating tensor on three colours takes the value `-4` on `x_3`,
the first element of the family in the range of the source, for the legs coloured `0`, `1`,
`2`. -/
theorem epsilonWeight_vogelX_three :
    Space.epsilonWeight ℚ (fun l : Fin 3 => l) (vogelX 3 : Space ℚ (Fin 3)) = -4 := by
  change Space.epsilonWeight ℚ (fun l : Fin 3 => l) ((vogelLadder 3).cls ℚ) = -4
  rw [Space.epsilonWeight_cls, stateSum_epsilonInt_vogelLadder_three]
  norm_num

/-- The element `x_3` is not zero. -/
theorem vogelX_three_ne_zero : vogelX 3 ≠ 0 := by
  intro h
  have h1 := epsilonWeight_vogelX_three
  rw [h] at h1
  change Space.epsilonWeight ℚ (fun l : Fin 3 => l) (0 : Space ℚ (Fin 3)) = -4 at h1
  rw [map_zero] at h1
  norm_num at h1

/-- The element `x_k` is a class of a graph with `2 k + 1` trivalent vertices: with its three
legs the graph has `2 k + 4` vertices, and `x_k` has degree `k + 2`. -/
theorem vogelX_mem_trivalentPart (k : ℕ) :
    (vogelX k : Space ℚ (Fin 3)) ∈ Space.trivalentPart ℚ (Fin 3) (2 * k + 1) := by
  have h := Space.cls_mem_trivalentPart ℚ (vogelLadder k)
  rwa [Diagram.card_ladderVertex] at h

/-- Exchanging the first two legs, the reflection of the picture in the vertical axis, changes
the sign of `x_k`: the reflection reverses the order at each of the `2 k + 1` vertices. -/
theorem relabelLegs_swap_vogelX (k : ℕ) :
    Space.relabelLegs ℚ (swap 0 1) (vogelX k : Space ℚ (Fin 3)) = -(vogelX k : Space ℚ (Fin 3)) :=
  relabelLegs_swap_cls_vogelLadder k

/-- The element `x_1` is not `t`, and `x_2` is neither `x_1` nor `t`. -/
theorem vogelX_one_ne_vogelT : vogelX 1 ≠ vogelT ∧ vogelX 2 ≠ vogelX 1 ∧ vogelX 2 ≠ vogelT := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 := epsilonWeight_vogelX_one
    rw [h, epsilonWeight_vogelT] at h1
    norm_num at h1
  · have h1 := epsilonWeight_vogelX_two
    rw [h, epsilonWeight_vogelX_one] at h1
    norm_num at h1
  · have h1 := epsilonWeight_vogelX_two
    rw [h, epsilonWeight_vogelT] at h1
    norm_num at h1

/-- The element `x_3` is not a multiple of `t`: the graph of `x_3` has seven trivalent vertices
and the triangle has three. -/
theorem vogelX_three_ne_smul_vogelT (c : ℚ) : vogelX 3 ≠ c • vogelT := by
  intro h
  have h0 : (vogelX 3 : Space ℚ (Fin 3)) = c • (vogelT : Space ℚ (Fin 3)) := by rw [h]; rfl
  have h1 := congrArg (Space.vertexProj ℚ (Fin 3) 7) h0
  rw [map_smul, vogelT_val, vertexProj_cls_of_ne triangle (by decide), smul_zero] at h1
  change Space.vertexProj ℚ (Fin 3) 7 ((vogelLadder 3).cls ℚ) = 0 at h1
  rw [vertexProj_cls_of_eq (vogelLadder 3) (Diagram.card_ladderVertex 3)] at h1
  exact vogelX_three_ne_zero (Subtype.ext h1)

/-! ### The family -/

/-- The element `t` and the first ladder in the range of the source are in the family. -/
theorem vogelT_mem_vogelFamily : vogelT ∈ vogelFamily ∧ vogelX 3 ∈ vogelFamily :=
  ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ ⟨3, Set.self_mem_Ici, rfl⟩⟩

/-- Every ladder in the range of the source is in the family. -/
theorem vogelX_mem_vogelFamily (k : ℕ) : vogelX (k + 3) ∈ vogelFamily :=
  Set.mem_insert_of_mem _ ⟨k + 3, Set.mem_Ici.2 (Nat.le_add_left 3 k), rfl⟩

/-- The weight system of the alternating tensor on three colours takes the values `-1` and `-4`
on the family. -/
theorem exists_epsilonWeight_vogelFamily :
    (∃ y ∈ vogelFamily,
        Space.epsilonWeight ℚ (fun l : Fin 3 => l) (y : Space ℚ (Fin 3)) = -1) ∧
      ∃ y ∈ vogelFamily,
        Space.epsilonWeight ℚ (fun l : Fin 3 => l) (y : Space ℚ (Fin 3)) = -4 :=
  ⟨⟨vogelT, vogelT_mem_vogelFamily.1, epsilonWeight_vogelT⟩,
    ⟨vogelX 3, vogelT_mem_vogelFamily.2, epsilonWeight_vogelX_three⟩⟩

/-- A member of the family other than `t` is a class of a graph with an odd number, at least
seven, of trivalent vertices: its degree is at least five. -/
theorem exists_trivalentPart_of_mem_vogelFamily {y : connSubmodule ℚ (Fin 3)}
    (hy : y ∈ vogelFamily) (ht : y ≠ vogelT) :
    ∃ k, 3 ≤ k ∧ (y : Space ℚ (Fin 3)) ∈ Space.trivalentPart ℚ (Fin 3) (2 * k + 1) := by
  rcases hy with rfl | ⟨k, hk, rfl⟩
  · exact absurd rfl ht
  · exact ⟨k, hk, vogelX_mem_trivalentPart k⟩

/-- Exchanging the first two legs changes the sign of every member of the family. -/
theorem relabelLegs_swap_of_mem_vogelFamily {y : connSubmodule ℚ (Fin 3)}
    (hy : y ∈ vogelFamily) :
    Space.relabelLegs ℚ (swap 0 1) (y : Space ℚ (Fin 3)) = -(y : Space ℚ (Fin 3)) := by
  rcases hy with rfl | ⟨k, -, rfl⟩
  · exact relabelLegs_swap_vogelT
  · exact relabelLegs_swap_vogelX k

/-- The first two members of the family, `t` and `x_3`, are linearly independent. -/
theorem linearIndependent_vogelT_vogelX_three : LinearIndependent ℚ ![vogelT, vogelX 3] :=
  (LinearIndependent.pair_iff' vogelT_ne_zero).2 fun c h => vogelX_three_ne_smul_vogelT c h.symm

/-- The element `x_1` is not in the family: it has as many vertices as `t`, the other members
have more, and it is twice `t`. -/
theorem vogelX_one_notMem_vogelFamily : vogelX 1 ∉ vogelFamily := by
  rintro (h | ⟨k, hk, h⟩)
  · exact vogelX_one_ne_vogelT.1 h
  · have hk' : 3 ≤ k := hk
    have h0 : ((vogelLadder k).cls ℚ : Space ℚ (Fin 3)) = (vogelLadder 1).cls ℚ :=
      congrArg Subtype.val h
    have h1 := congrArg (Space.vertexProj ℚ (Fin 3) 3) h0
    rw [vertexProj_cls_of_ne (vogelLadder k) (by rw [Diagram.card_ladderVertex]; omega),
      vertexProj_cls_of_eq (vogelLadder 1) (Diagram.card_ladderVertex 1)] at h1
    have h2 := epsilonWeight_vogelX_one
    change Space.epsilonWeight ℚ (fun l : Fin 3 => l) ((vogelLadder 1).cls ℚ) = -2 at h2
    rw [← h1, map_zero] at h2
    norm_num at h2

/-- The element `x_2`, with five vertices, is not in the family. -/
theorem vogelX_two_notMem_vogelFamily : vogelX 2 ∉ vogelFamily := by
  rintro (h | ⟨k, hk, h⟩)
  · exact vogelX_one_ne_vogelT.2.2 h
  · have hk' : 3 ≤ k := hk
    have h0 : ((vogelLadder k).cls ℚ : Space ℚ (Fin 3)) = (vogelLadder 2).cls ℚ :=
      congrArg Subtype.val h
    have h1 := congrArg (Space.vertexProj ℚ (Fin 3) 5) h0
    rw [vertexProj_cls_of_ne (vogelLadder k) (by rw [Diagram.card_ladderVertex]; omega),
      vertexProj_cls_of_eq (vogelLadder 2) (Diagram.card_ladderVertex 2)] at h1
    have h2 := epsilonWeight_vogelX_two
    change Space.epsilonWeight ℚ (fun l : Fin 3 => l) ((vogelLadder 2).cls ℚ) = 1 at h2
    rw [← h1, map_zero] at h2
    norm_num at h2

/-! ### The names of the vertices -/

/-- The element `t` does not depend on the names of the vertices of the triangle: the triangle
with its vertices renamed by any bijection has the same class. -/
theorem cls_relabel_vogelTriangle {W : Type} [Fintype W] (f : Fin 3 ≃ W) :
    (vogelTriangle.relabel f).cls ℚ = (vogelT : Space ℚ (Fin 3)) :=
  cls_relabel _ f

/-- The element `x_k` does not depend on the names of the vertices of the ladder: the ladder
with its vertices renamed by any bijection has the same class. -/
theorem cls_relabel_vogelLadder (k : ℕ) {W : Type} [Fintype W] (f : LadderVertex k ≃ W) :
    ((vogelLadder k).relabel f).cls ℚ = (vogelX k : Space ℚ (Fin 3)) :=
  cls_relabel _ f

end VogelElementsSanity

end Jacobi
