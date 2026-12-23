import Canon.AlgebraicTopology.Quasicategory.Algebra.Associative

namespace CategoryTheory

/-- In a list without repetition, `i` precedes `i'` in the reversed list iff `i'` precedes `i` in
the list: reversing the list that encodes a linear order gives the opposite order. A lemma for
`Canon.AlgebraicTopology.Quasicategory.Algebra.Associative`.
Catalogue: ht-def-reverse-of-a-fibration-over-the-associative-operad. -/
theorem Ass.precedes_reverse_iff {α : Type*} {l : List α} (_hl : l.Nodup) (i i' : α) :
    List.Sublist [i, i'] l.reverse ↔ List.Sublist [i', i] l := by
  simpa using (List.reverse_sublist (l₁ := [i', i]) (l₂ := l))

/-- The fibre orders of `σ f` are the opposite orders of the fibres of `f`: a relation holds
pairwise along a fibre of `σ f` iff its converse holds pairwise along that fibre of `f`. A lemma
for `Canon.AlgebraicTopology.Quasicategory.Algebra.Associative`.
Catalogue: ht-def-reverse-of-a-fibration-over-the-associative-operad. -/
theorem Ass.Hom.pairwise_fibre_reverse {m n : ℕ} (f : Ass.Hom m n) (j : Fin n)
    (R : Fin m → Fin m → Prop) :
    ((Ass.Hom.reverse f).fibre j).Pairwise R ↔ (f.fibre j).Pairwise fun a b => R b a :=
  List.pairwise_reverse

/-- `σ` is an involution on maps: reversing the fibre orders twice gives back `f`. A lemma for
`Canon.AlgebraicTopology.Quasicategory.Algebra.Associative`.
Catalogue: ht-def-reverse-of-a-fibration-over-the-associative-operad. -/
theorem Ass.Hom.reverse_reverse {m n : ℕ} (f : Ass.Hom m n) :
    Ass.Hom.reverse (Ass.Hom.reverse f) = f :=
  Ass.Hom.ext rfl (funext fun j => List.reverse_reverse (f.fibre j))

/-- The functor `σ` reverses every fibre order: `i` precedes `i'` in the fibre of `σ(f)` over `j`
iff `i'` precedes `i` in the fibre of `f` over `j`. A lemma for
`Canon.AlgebraicTopology.Quasicategory.Algebra.Associative`.
Catalogue: ht-def-reverse-of-a-fibration-over-the-associative-operad. -/
theorem Ass.reverse_map_precedes_iff {m n : ℕ} (f : Ass.Hom m n) (j : Fin n) (i i' : Fin m) :
    List.Sublist [i, i'] ((Ass.reverse.map (X := m) (Y := n) f).fibre j) ↔
      List.Sublist [i', i] (f.fibre j) :=
  Ass.precedes_reverse_iff (f.nodup j) i i'

end CategoryTheory
