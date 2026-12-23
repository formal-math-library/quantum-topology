import Canon.HigherCat.Adjoints
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.AdditionalLemmas.PBordSegal.Change

/-!
# The intervals of the cells of a bordism

The cells of a space of bordisms in two neighbouring directions have any intervals in these two
directions and fixed ones in all others.

## Main definitions

* `AdditionalLemmas.cellIntervals`: the intervals of the cells.

## Main results

* `AdditionalLemmas.cellIntervals_fst`, `AdditionalLemmas.cellIntervals_snd`,
  `AdditionalLemmas.cellIntervals_of_ne`: their boxes and cuts.
-/

open CategoryTheory Simplicial HigherBord HigherCat AdditionalLemmas.PBordSegal

namespace AdditionalLemmas

variable {m N l : ℕ} {i : Fin N}

/-- The first of the two directions has any number of intervals. -/
theorem cellIndexFunctor_fst (h : (i : ℕ) + 1 = m) :
    cellIndexFunctor m N ⋙ Pi.eval _ i = CategoryTheory.Prod.fst _ _ := by
  rw [cellIndexFunctor, Functor.pi'_eval, if_neg (by omega), if_pos h]

/-- The second of the two directions has any number of intervals. -/
theorem cellIndexFunctor_snd (h : (i : ℕ) = m) :
    cellIndexFunctor m N ⋙ Pi.eval _ i = CategoryTheory.Prod.snd _ _ := by
  rw [cellIndexFunctor, Functor.pi'_eval, if_neg (by omega), if_neg (by omega), if_pos h]

/-- The other directions do not change. -/
theorem isIso_cellIndexFunctor_map (h : (i : ℕ) + 1 ≠ m) (h' : (i : ℕ) ≠ m)
    {K K' : SimplexCategory × SimplexCategory} (g : K' ⟶ K) :
    IsIso ((cellIndexFunctor m N).map g i) := by
  obtain ⟨c, e⟩ : ∃ c, cellIndexFunctor m N ⋙ Pi.eval _ i = (Functor.const _).obj c := by
    rw [cellIndexFunctor, Functor.pi'_eval]
    split_ifs
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  have : IsIso (((Functor.const _).obj c).map g) := inferInstanceAs (IsIso (𝟙 c))
  change IsIso ((cellIndexFunctor m N ⋙ Pi.eval _ i).map g)
  rw [Functor.congr_hom e g]
  infer_instance

/-- Intervals that are selected along an isomorphism span the same box and have the same cuts. -/
theorem reindex_isIso {x y : SimplexCategory} (φ : x ⟶ y) [IsIso φ] (I : IntSimplex y.len l)
    (s : ExtSimplex l) : (I.reindex φ.toOrderHom).a 0 s = I.a 0 s ∧
      (I.reindex φ.toOrderHom).b (Fin.last _) s = I.b (Fin.last _) s ∧
      cuts (I.reindex φ.toOrderHom) s = cuts I s := by
  let e := SimplexCategory.orderIsoOfIso (asIso φ)
  have he : ∀ c, φ.toOrderHom c = e c := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [IntSimplex.reindex_a, he]
    exact congrArg (I.a · s) e.map_bot
  · rw [IntSimplex.reindex_b, he]
    exact congrArg (I.b · s) e.map_top
  · exact e.surjective.iUnion_comp fun c => Set.Icc (I.a c s) (I.b c s)

/-- The intervals of the cells: `A` and `B` in the two directions, and the fixed intervals `J` in
the others. -/
noncomputable def cellIntervals
    (J : ∀ i, IntSimplex ((cellIndexFunctor m N).obj (⦋1⦌, ⦋0⦌) i).len l)
    {K : SimplexCategory × SimplexCategory} (A : IntSimplex K.1.len l) (B : IntSimplex K.2.len l)
    (i : Fin N) : IntSimplex ((cellIndexFunctor m N).obj K i).len l :=
  if h : (i : ℕ) + 1 = m then A.reindex ((eqToHom (cellIndexFunctor_fst h)).app K).toOrderHom
  else if h : (i : ℕ) = m then B.reindex ((eqToHom (cellIndexFunctor_snd h)).app K).toOrderHom
  else (J i).reindex ((cellIndexFunctor m N).map
    ((K.1.const ⦋1⦌ 0, K.2.const ⦋0⦌ 0) : K ⟶ (⦋1⦌, ⦋0⦌)) i).toOrderHom

variable {J : ∀ i, IntSimplex ((cellIndexFunctor m N).obj (⦋1⦌, ⦋0⦌) i).len l}
  {K K' : SimplexCategory × SimplexCategory} {A : IntSimplex K.1.len l} {B : IntSimplex K.2.len l}

/-- Selecting intervals of the cells. -/
theorem cellIntervals_reindex (g : K' ⟶ K) (i : Fin N) :
    (cellIntervals J A B i).reindex ((cellIndexFunctor m N).map g i).toOrderHom =
      cellIntervals J (A.reindex g.1.toOrderHom) (B.reindex g.2.toOrderHom) i := by
  rw [cellIntervals, cellIntervals]
  split_ifs with h h'
  · exact congrArg (fun φ => A.reindex (SimplexCategory.Hom.toOrderHom φ))
      ((eqToHom (cellIndexFunctor_fst h)).naturality g)
  · exact congrArg (fun φ => B.reindex (SimplexCategory.Hom.toOrderHom φ))
      ((eqToHom (cellIndexFunctor_snd h')).naturality g)
  · exact congrArg (fun φ => (J i).reindex (SimplexCategory.Hom.toOrderHom φ))
      (congrFun ((cellIndexFunctor m N).map_comp g
        ((K.1.const ⦋1⦌ 0, K.2.const ⦋0⦌ 0) : K ⟶ (⦋1⦌, ⦋0⦌))) i).symm

/-- Restricting the intervals of the cells along a map of simplices. -/
theorem cellIntervals_spatial {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) (i : Fin N) :
    (cellIntervals J A B i).spatial f =
      cellIntervals (fun j => (J j).spatial f) (K := K) (A.spatial f) (B.spatial f) i := by
  rw [cellIntervals, cellIntervals]
  split_ifs <;> rfl

/-- The intervals in the first of the two directions. -/
theorem cellIntervals_fst (h : (i : ℕ) + 1 = m) (s : ExtSimplex l) :
    (cellIntervals J A B i).a 0 s = A.a 0 s ∧
      (cellIntervals J A B i).b (Fin.last _) s = A.b (Fin.last _) s ∧
      cuts (cellIntervals J A B i) s = cuts A s := by
  rw [cellIntervals, dif_pos h]
  exact reindex_isIso _ _ _

/-- The intervals in the second of the two directions. -/
theorem cellIntervals_snd (h : (i : ℕ) = m) (s : ExtSimplex l) :
    (cellIntervals J A B i).a 0 s = B.a 0 s ∧
      (cellIntervals J A B i).b (Fin.last _) s = B.b (Fin.last _) s ∧
      cuts (cellIntervals J A B i) s = cuts B s := by
  rw [cellIntervals, dif_neg (by omega), dif_pos h]
  exact reindex_isIso _ _ _

/-- The intervals in the other directions. -/
theorem cellIntervals_of_ne (h : (i : ℕ) + 1 ≠ m) (h' : (i : ℕ) ≠ m) (s : ExtSimplex l) :
    (cellIntervals J A B i).a 0 s = (J i).a 0 s ∧
      (cellIntervals J A B i).b (Fin.last _) s = (J i).b (Fin.last _) s ∧
      cuts (cellIntervals J A B i) s = cuts (J i) s := by
  rw [cellIntervals, dif_neg h, dif_neg h']
  have := isIso_cellIndexFunctor_map h h'
    ((K.1.const ⦋1⦌ 0, K.2.const ⦋0⦌ 0) : K ⟶ (⦋1⦌, ⦋0⦌))
  exact reindex_isIso _ _ _

end AdditionalLemmas
