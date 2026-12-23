/-
A lifted triangulation has countably many faces and countably many cusps.
-/
import Canon.Lemmas.FareySet.DualTree
import Canon.Lemmas.FareySet.LiftedCusp
import Mathlib.Data.Set.Countable

/-!
# Countably many faces and cusps

Let `label` give an index to some pairs of points of a cyclically ordered set `C`, the lifts of
the edges of an ideal triangulation, with the laws of `Canon/Lemmas/FareySet/DualTree.lean`, and
let `corner f` list every face once.  The faces form a tree in which every face has at most
three neighbours and lies at a finite distance (`FareySet.faceRank`) from a fixed face.  So
there are countably many faces, and countably many cusps, every cusp being a vertex of a face:
the Farey set of a surface is a countable cyclically ordered set, as a subset of the circle
that consists of the ends of the lifts of finitely many arcs must be.

## Main statements

* `FareySet.countable_faces`: a family that lists every face once is countable.
* `FareySet.countable_cusps`: the set of cusps is countable.
-/

namespace FareySet

open IdealTriangulation

section Tree

variable {C : Type*} [CircularOrder C] {ι : Type*} {label : Sym2 C → Option ι} {F : Type*}
  {corner : F → C × C × C}

variable (hdiag : ∀ s : Sym2 C, s.IsDiag → label s = none)
  (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
  (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
  (exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
    ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t)
  (hc : ∀ f, IsCorner label (corner f).1 (corner f).2.1 (corner f).2.2)
  (hinj : ∀ (f g : F) (k l : Fin 3), cornerAt (corner f) k = cornerAt (corner g) l → f = g)
  (hsurj : ∀ v x y : C, IsCorner label v x y →
    ∃ (f : F) (k : Fin 3), cornerAt (corner f) k = (v, x, y))

include hdiag not_crosses finite_crosses exists_crosses hc hinj hsurj in
/-- **Countably many faces.**  A family of corners that lists every face of a lifted
triangulation once is countable: the faces at the distance `n + 1` from a fixed face are
neighbours, across one of three sides, of the faces at the distance `n`. -/
theorem countable_faces : Countable F := by
  rcases isEmpty_or_nonempty F with hF | ⟨⟨f₀⟩⟩
  · infer_instance
  have hS : ∀ n : ℕ, {f : F | faceRank label corner f₀ f = n}.Countable := by
    intro n
    induction n with
    | zero =>
      refine (Set.countable_singleton f₀).mono fun f hf => ?_
      by_contra hne
      obtain ⟨g, k, l, -, hr⟩ := exists_faceRank_eq_add_one hdiag not_crosses finite_crosses
        exists_crosses hc hinj hsurj (f₀ := f₀) (f := f) hne
      simp only [Set.mem_ofPred_eq] at hf
      omega
    | succ n ih =>
      have hsub : {f : F | faceRank label corner f₀ f = n + 1} ⊆
          ⋃ q ∈ {g : F | faceRank label corner f₀ g = n} ×ˢ (Set.univ : Set (Fin 3)),
            {f : F | f ≠ q.1 ∧ ∃ k, cornerSide (corner f) k = cornerSide (corner q.1) q.2} := by
        intro f hf
        simp only [Set.mem_ofPred_eq] at hf
        have hne : f ≠ f₀ := by
          rintro rfl
          rw [faceRank_self hc] at hf
          omega
        obtain ⟨g, k, l, hside, hr⟩ := exists_faceRank_eq_add_one hdiag not_crosses
          finite_crosses exists_crosses hc hinj hsurj (f₀ := f₀) (f := f) hne
        refine Set.mem_biUnion (x := (g, l)) ⟨?_, Set.mem_univ _⟩ ⟨?_, k, hside⟩
        · simp only [Set.mem_ofPred_eq]
          omega
        · rintro rfl
          omega
      refine ((ih.prod Set.countable_univ).biUnion fun q _ => ?_).mono hsub
      refine Set.Subsingleton.countable ?_
      rintro f ⟨hf, k, hk⟩ f' ⟨hf', k', hk'⟩
      rcases sideLeTwo_cornerSide not_crosses hc hinj (f, k) q (f', k') hk (hk'.symm) with
        e | e | e
      · exact absurd (congrArg Prod.fst e) hf
      · exact absurd (congrArg Prod.fst e).symm hf'
      · exact congrArg Prod.fst e
  have huniv : (Set.univ : Set F) = ⋃ n : ℕ, {f : F | faceRank label corner f₀ f = n} := by
    ext f
    simp
  exact Set.countable_univ_iff.mp (huniv ▸ Set.countable_iUnion hS)

include hdiag not_crosses finite_crosses exists_crosses hc hinj hsurj in
/-- **Countably many cusps.**  In a lifted triangulation with at least three cusps every cusp is
a vertex of a face, and there are countably many faces: the set of cusps is countable. -/
theorem countable_cusps (exists_three : ∃ a b c : C, a ≠ b ∧ b ≠ c ∧ a ≠ c) : Countable C := by
  have := countable_faces hdiag not_crosses finite_crosses exists_crosses hc hinj hsurj
  refine Function.Surjective.countable (f := fun q : F × Fin 3 => cornerVertex (corner q.1) q.2)
    fun c => ?_
  obtain ⟨v, x, y, hvxy, hcv⟩ := exists_isCorner_of_cusp not_crosses finite_crosses
    exists_crosses exists_three c
  obtain ⟨f, k, hfk⟩ := hsurj v x y hvxy
  have e0 : cornerVertex (corner f) k = v := congrArg Prod.fst hfk
  have e1 : cornerVertex (corner f) (k + 1) = x := congrArg (fun q : C × C × C => q.2.1) hfk
  have e2 : cornerVertex (corner f) (k + 2) = y := congrArg (fun q : C × C × C => q.2.2) hfk
  rcases hcv with rfl | rfl | rfl
  · exact ⟨(f, k), e0⟩
  · exact ⟨(f, k + 1), e1⟩
  · exact ⟨(f, k + 2), e2⟩

end Tree

section Lifted

variable {C : Type*} [CircularOrder C] {ι : Type*} {label : Sym2 C → Option ι} {G F : Type*}
  [Group G] [MulAction G C]

end Lifted

end FareySet
