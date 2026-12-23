import Canon.Lemmas.FareySet.CornerMap
import Canon.Lemmas.FareySet.FlipCover

/-!
# Existence of diagonal exchanges

Let `a b c d` be a square of an ideal triangulation `T` of a surface, lifted to its Farey set,
cut by the diagonal `b d`, a lift of the edge `k`, and suppose that no side of the square is a
lift of the edge `k`. This file constructs the diagonal exchange of `T` in the edge `k`: the
triangulation of the same surface, in the same universal cover, whose lifts of the edge `k` are
the translates of the other diagonal `a c`, all other edges being those of `T`.

## Main results

* `FareySet.IdealTriangulation.IsFlippableSquare.exists_isFlip`,
  `FareySet.IdealTriangulation.IsLiftedSquare.exists_isFlip`: the diagonal exchange exists.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {C : Type*} [CircularOrder C] {G : Type*} [Group G]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} [IsFareyAction G C] {ι : Type*}
  {T : IdealTriangulation G p cusp ι} {k : ι} {a b c d : C}

namespace IsFlippableSquare

/-- A square that can be exchanged is exchanged by some triangulation: there is a triangulation
that differs from `T` by a diagonal exchange in the edge `k`, the other diagonal of the square
being a lift of its edge `k`. -/
theorem exists_isFlip (h : T.IsFlippableSquare k a b c d) :
    ∃ T' : IdealTriangulation G p cusp ι, T.IsFlip T' k ∧ T'.label s(a, c) = some k := by
  have hac : a ≠ c := by
    rintro rfl
    exact sbtw_irrefl_left_right h.1.1
  let T' : IdealTriangulation G p cusp ι :=
    T.withLabel (label := T.flipLabel k a c)
      (exists_surface := h.isLiftOfSurface_flipLabel)
      (label_smul := flipLabel_map_smul T k a c)
      (exists_smul_eq := by
        intro s t i hs ht
        rcases (h.flipLabel_eq_some_iff s i).mp hs with ⟨⟨g, rfl⟩, hik⟩ | ⟨hik, hs'⟩
        · rcases (h.flipLabel_eq_some_iff t i).mp ht with ⟨⟨g', rfl⟩, -⟩ | ⟨hik', -⟩
          · exact ⟨g' * g⁻¹, by rw [Sym2.map_mk, mul_smul, mul_smul, inv_smul_smul,
              inv_smul_smul]⟩
          · exact absurd hik hik'
        · rcases (h.flipLabel_eq_some_iff t i).mp ht with ⟨-, hik'⟩ | ⟨-, ht'⟩
          · exact absurd hik' hik
          · exact T.exists_smul_eq s t i hs' ht')
      (exists_label_eq := by
        intro i
        by_cases hik : i = k
        · subst hik
          exact ⟨s(a, c), flipLabel_of_exists ⟨1, by rw [one_smul, one_smul]⟩⟩
        · obtain ⟨s, hs⟩ := T.exists_label_eq i
          exact ⟨s, (h.flipLabel_eq_some_iff s i).mpr (Or.inr ⟨hik, hs⟩)⟩)
      (label_eq_none_of_isDiag := by
        intro s hs
        have hex : ¬ ∃ g : G, s = s(g • a, g • c) := by
          rintro ⟨g, rfl⟩
          rw [Sym2.mk_isDiag_iff] at hs
          exact hac (smul_left_cancel g hs)
        have hn := T.label_eq_none_of_isDiag s hs
        rw [flipLabel_of_label_ne hex (by rw [hn]; exact Option.some_ne_none k |>.symm), hn])
      (not_crosses := by
        intro s t hs ht hc
        rcases (h.isSome_flipLabel_iff s).mp hs with ⟨g, rfl⟩ | ⟨hs1, hs2⟩
        · rcases (h.isSome_flipLabel_iff t).mp ht with ⟨g', rfl⟩ | ⟨ht1, ht2⟩
          · have h1 := (crosses_map_smul_iff g⁻¹).mpr hc
            rw [Sym2.map_mk, Sym2.map_mk, inv_smul_smul, inv_smul_smul, ← mul_smul,
              ← mul_smul] at h1
            exact h.not_crosses_smul _ h1
          · have h1 := (h.smul g).eq_of_isEdge_of_crosses ht1 hc.symm
            rw [h1, T.label_smul_mk] at ht2
            exact ht2 h.2.1
        · rcases (h.isSome_flipLabel_iff t).mp ht with ⟨g', rfl⟩ | ⟨ht1, ht2⟩
          · have h1 := (h.smul g').eq_of_isEdge_of_crosses hs1 hc
            rw [h1, T.label_smul_mk] at hs2
            exact hs2 h.2.1
          · exact hs1.not_crosses ht1 hc)
      (finite_crosses := h.finite_crosses_flipLabel)
      (exists_crosses := fun s hs hn => h.exists_crosses_of_flipLabel_eq_none hs hn)
  have hT' : ∀ s, T'.label s = T.flipLabel k a c s := fun s => rfl
  have hnew : T'.label s(a, c) = some k := by
    rw [hT']
    exact flipLabel_of_exists ⟨1, by rw [one_smul, one_smul]⟩
  refine ⟨T', ⟨?_, fun s j hj => ?_⟩, hnew⟩
  · intro heq
    have h1 : T.label s(a, c) = some k := by rw [heq]; exact hnew
    have h2 := h.not_isEdge_smul 1
    rw [one_smul, one_smul] at h2
    exact h2 (T.isEdge_of_label_eq_some h1)
  · rw [hT', h.flipLabel_eq_some_iff]
    constructor
    · intro h1
      exact Or.inr ⟨hj, h1⟩
    · rintro (⟨-, h1⟩ | ⟨-, h1⟩)
      · exact absurd h1 hj
      · exact h1

end IsFlippableSquare

/-- A square of a triangulation cut by a lift of the edge `k`, none of whose sides is a lift of
the edge `k`, is exchanged by some triangulation: there is a diagonal exchange of the
triangulation in the edge `k`, and the other diagonal of the square is a lift of its edge `k`. -/
theorem IsLiftedSquare.exists_isFlip {v₁ v₂ v₃ v₄ : C}
    (hq : T.IsLiftedSquare v₁ v₂ v₃ v₄) (hk : T.label s(v₂, v₄) = some k)
    (h₁ : T.label s(v₁, v₂) ≠ some k) (h₂ : T.label s(v₂, v₃) ≠ some k)
    (h₃ : T.label s(v₃, v₄) ≠ some k) (h₄ : T.label s(v₄, v₁) ≠ some k) :
    ∃ T' : IdealTriangulation G p cusp ι, T.IsFlip T' k ∧ T'.label s(v₁, v₃) = some k :=
  IsFlippableSquare.exists_isFlip ⟨hq, hk, h₁, h₂, h₃, h₄⟩

end IdealTriangulation

end FareySet
