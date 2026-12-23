import Canon.Lemmas.FareySet.FlipAdjacency
import Canon.Lemmas.FareySet.FlipExistence
import Canon.Lemmas.FareySet.FlipUnique

/-!
# When the diagonal of a square separates two different faces of the surface

The two lifted faces of a square lie over the same face of the surface exactly when an element of
the group carries one of them to the other, with its cusps cyclically permuted. This file shows
that this happens exactly when a side of the square is a lift of the same edge as the diagonal,
so that the squares whose diagonal separates two different faces are those that can be exchanged.

## Main results

* `FareySet.IdealTriangulation.IsLiftedSquare.exists_smul_rotate_iff`: the two faces have the
  same image in the surface exactly when some side of the square has the index of the diagonal.
* `FareySet.IdealTriangulation.IsLiftedSquare.exists_isFlip_iff_separates`: the diagonal can be
  exchanged exactly when it separates two different faces.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}
variable {T : IdealTriangulation G p cusp ι} {v₁ v₂ v₃ v₄ : C} {i : ι}

/-- An element of the group that rotates the cusps of a triangle fixes each of them. -/
theorem false_of_smul_rotate [IsFareyAction G C] {g : G} {a b c : C} (hab : a ≠ b)
    (h1 : g • a = b) (h2 : g • b = c) (h3 : g • c = a) : False := by
  have ha : (g ^ 3) • a = a := by rw [pow_succ, pow_two, mul_smul, mul_smul, h1, h2, h3]
  have hb : (g ^ 3) • b = b := by rw [pow_succ, pow_two, mul_smul, mul_smul, h2, h3, h1]
  have h := IsFareyAction.eq_one_of_smul_eq (g ^ 3) a b hab ha hb
  have hg := IsFareyAction.eq_one_of_pow_eq_one C g 3 (by norm_num) h
  rw [hg, one_smul] at h1
  exact hab h1

/-- If one of the two sides of the first face of a square has the index of the diagonal, then an
element of the group carries the second face to that face, cyclically permuted. -/
theorem IsLiftedSquare.exists_smul_of_side_eq [IsFareyAction G C]
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hi : T.label s(v₂, v₄) = some i)
    (h : T.label s(v₂, v₃) = some i ∨ T.label s(v₃, v₄) = some i) :
    ∃ g : G, (g • v₄, g • v₁, g • v₂) = (v₃, v₄, v₂) ∨
      (g • v₄, g • v₁, g • v₂) = (v₄, v₂, v₃) := by
  obtain ⟨f1, -⟩ := hq.sbtw_faces
  obtain ⟨-, -, -, e23, e34, -, e24⟩ := id hq
  have e42 : T.IsEdge s(v₄, v₂) := T.isEdge_comm.mp e24
  rcases h with h | h
  · obtain ⟨g, ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩⟩ := hq.exists_smul_face hi f1 h e34 e42
    · exact ⟨g, Or.inl (by rw [g1, g2, g3])⟩
    · exact (false_of_smul_rotate e23.ne g2 g3 g1).elim
  · obtain ⟨g, ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩⟩ := hq.exists_smul_face hi f1.cyclic_left h e42 e23
    · exact ⟨g, Or.inr (by rw [g1, g2, g3])⟩
    · exact (false_of_smul_rotate e24.ne g2 g1 g3).elim

/-- The two faces of a square lie over one face of the surface, that is, an element of the group
carries the second face to the first with its cusps cyclically permuted, exactly when one of the
sides of the square has the index of the diagonal. -/
theorem IsLiftedSquare.exists_smul_rotate_iff [IsFareyAction G C]
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hi : T.label s(v₂, v₄) = some i) :
    (∃ g : G, (g • v₄, g • v₁, g • v₂) = (v₂, v₃, v₄) ∨
        (g • v₄, g • v₁, g • v₂) = (v₃, v₄, v₂) ∨
        (g • v₄, g • v₁, g • v₂) = (v₄, v₂, v₃)) ↔
      T.label s(v₁, v₂) = some i ∨ T.label s(v₂, v₃) = some i ∨ T.label s(v₃, v₄) = some i ∨
        T.label s(v₄, v₁) = some i := by
  constructor
  · rintro ⟨g, h⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨g4, -, g2⟩ | ⟨g4, -, g2⟩ | ⟨g4, -, g2⟩
    · exact (hq.not_smul_swap g g2 g4).elim
    · have := T.label_smul_mk g v₂ v₄
      rw [g2, g4, hi] at this
      exact Or.inr (Or.inl this)
    · have := T.label_smul_mk g v₂ v₄
      rw [g2, g4, hi] at this
      exact Or.inr (Or.inr (Or.inl this))
  · intro h
    have hi' : T.label s(v₄, v₂) = some i := by rw [Sym2.eq_swap]; exact hi
    by_cases hs : T.label s(v₂, v₃) = some i ∨ T.label s(v₃, v₄) = some i
    · obtain ⟨g, hg | hg⟩ := hq.exists_smul_of_side_eq hi hs
      · exact ⟨g, Or.inr (Or.inl hg)⟩
      · exact ⟨g, Or.inr (Or.inr hg)⟩
    · obtain ⟨g, hg⟩ := hq.rotate.exists_smul_of_side_eq hi' (by tauto)
      refine ⟨g⁻¹, ?_⟩
      simp only [Prod.mk.injEq] at hg ⊢
      rcases hg with ⟨g2, g3, g4⟩ | ⟨g2, g3, g4⟩
      · exact Or.inr (Or.inr ⟨(inv_smul_eq_iff.2 g4.symm), (inv_smul_eq_iff.2 g2.symm),
          (inv_smul_eq_iff.2 g3.symm)⟩)
      · exact Or.inr (Or.inl ⟨(inv_smul_eq_iff.2 g3.symm), (inv_smul_eq_iff.2 g4.symm),
          (inv_smul_eq_iff.2 g2.symm)⟩)

/-- The diagonal of a square can be exchanged exactly when it separates two different faces of
the surface: no element of the group carries one face of the square to the other. -/
theorem IsLiftedSquare.exists_isFlip_iff_separates [IsFareyAction G C]
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hi : T.label s(v₂, v₄) = some i) :
    (∃ T' : IdealTriangulation G p cusp ι, T.IsFlip T' i) ↔
      ¬ ∃ g : G, (g • v₄, g • v₁, g • v₂) = (v₂, v₃, v₄) ∨
        (g • v₄, g • v₁, g • v₂) = (v₃, v₄, v₂) ∨
        (g • v₄, g • v₁, g • v₂) = (v₄, v₂, v₃) := by
  rw [hq.exists_smul_rotate_iff hi]
  constructor
  · rintro ⟨T', hf⟩
    obtain ⟨n1, n2, n3, n4⟩ := hf.label_side_ne hq hi
    tauto
  · intro h
    simp only [not_or] at h
    obtain ⟨T', hf, -⟩ := hq.exists_isFlip hi h.1 h.2.1 h.2.2.1 h.2.2.2
    exact ⟨T', hf⟩

end IdealTriangulation

end FareySet
