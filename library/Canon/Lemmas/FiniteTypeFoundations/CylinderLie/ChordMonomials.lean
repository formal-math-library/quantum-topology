/-
Bracketings, trees and renamed strands.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ChordTrees
import Canon.Lemmas.Jacobi.TreeOfWord

/-!
# Bracketings, trees and renamed strands

Every bracketing read from a root outside it is the element of a tree, and renaming the strands
by an injection carries it to the bracketing in the renamed letters. Together with
`ChordRoot.lie_fromRoot_gen`, which adds a letter at the end of a chain of brackets, this puts
the classes of iterated commutators of clasps among the elements of trees.

## Main results

* `ChordRoot.exists_tree_word_eq`: a tree for a bracketing and a root.
* `ChordRoot.exists_rename`: renaming strands.
* `ChordRoot.exists_bracketing_lie_gen`: adding a letter at the end of a chain.
-/

noncomputable section

namespace FiniteTypeFoundations.ChordRoot

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra

variable {R : Type*} [CommRing R]

/-- A bracketing and a letter outside it give a tree whose legs have these letters, one each,
and which is read from the leg of that letter as the bracketing. -/
theorem exists_tree_word_eq {X : Type} [DecidableEq X] {S : Finset X}
    {K : FreeLieAlgebra R X} (hK : Bracketing S K) {j : X} (hj : j ∉ S) :
    ∃ (D : Jacobi.TangleDiagram X) (l : D.L), D.IsTree ∧ D.site l = j ∧
      Function.Injective D.site ∧ Set.range D.site = ↑(insert j S) ∧
      D.graph.word R D.site (Sum.inr l) = K := by
  open Jacobi Jacobi.TangleDiagram Jacobi.Diagram in
  induction hK generalizing j with
  | of p =>
    have hjp : j ≠ p := by simpa using hj
    refine ⟨SmallDiagram.strandChord j p, (0 : Fin 2), SmallDiagram.strandChord_isTree j p,
      SmallDiagram.strandChord_site_zero j p, ?_, ?_, ?_⟩
    · intro (x : Fin 2) (y : Fin 2) h
      fin_cases x <;> fin_cases y <;>
        first
        | rfl
        | exact absurd ((SmallDiagram.strandChord_site_zero j p).symm.trans
            (h.trans (SmallDiagram.strandChord_site_one j p))) hjp
        | exact absurd ((SmallDiagram.strandChord_site_zero j p).symm.trans
            (h.symm.trans (SmallDiagram.strandChord_site_one j p))) hjp
    · ext y
      simp only [Set.mem_range, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨(x : Fin 2), rfl⟩
        fin_cases x
        · exact Or.inl (SmallDiagram.strandChord_site_zero j p)
        · exact Or.inr (SmallDiagram.strandChord_site_one j p)
      · rintro (rfl | rfl)
        · exact ⟨(0 : Fin 2), SmallDiagram.strandChord_site_zero y p⟩
        · exact ⟨(1 : Fin 2), SmallDiagram.strandChord_site_one j y⟩
    · rw [word_of_pair_eq_inr _ _ (show (SmallDiagram.strandChord j p).graph.pair
          (Sum.inr (0 : Fin 2)) = Sum.inr (1 : Fin 2) from rfl),
        SmallDiagram.strandChord_site_one]
  | @lie S T J K hST hJ hK ihJ ihK =>
    simp only [Finset.mem_union, not_or] at hj
    obtain ⟨A, p, hA, hpj, hAi, hAr, hAw⟩ := ihJ hj.1
    obtain ⟨B, q, hB, hqj, hBi, hBr, hBw⟩ := ihK hj.2
    obtain ⟨hne, hT⟩ := isTree_fuse_stack hA hB p q
    have hA' : ∀ a, A.site a ∈ insert j S := fun a => by
      have := Set.mem_range_self (f := A.site) a
      rwa [hAr] at this
    have hB' : ∀ b, b ≠ q → B.site b ∈ T := fun b hb => by
      have := Set.mem_range_self (f := B.site) b
      rw [hBr, Finset.mem_coe, Finset.mem_insert] at this
      exact this.resolve_left fun e => hb (hBi (e.trans hqj.symm))
    have hdis : ∀ a b, b ≠ q → A.site a ≠ B.site b := fun a b hb e => by
      rcases Finset.mem_insert.mp (hA' a) with h | h
      · exact hj.2 (h ▸ e ▸ hB' b hb)
      · exact Finset.disjoint_left.mp hST h (e ▸ hB' b hb)
    refine ⟨(A.stack B).fuse (Sum.inl p) (Sum.inr q) Sum.inl_ne_inr,
      (⟨Sum.inl p, Sum.inl_ne_inr⟩ : {l : A.L ⊕ B.L // l ≠ Sum.inr q}), hT, ?_, ?_, ?_, ?_⟩
    · exact (fuse_site (A.stack B) Sum.inl_ne_inr _).trans ((stack_site_inl A B p).trans hpj)
    · intro (x : {l : A.L ⊕ B.L // l ≠ Sum.inr q}) (y : {l : A.L ⊕ B.L // l ≠ Sum.inr q}) h
      have h' : (A.stack B).site x.1 = (A.stack B).site y.1 :=
        (fuse_site (A.stack B) Sum.inl_ne_inr x).symm.trans
          (h.trans (fuse_site (A.stack B) Sum.inl_ne_inr y))
      obtain ⟨x | x, hx⟩ := x <;> obtain ⟨y | y, hy⟩ := y <;>
        simp only [stack_site_inl, stack_site_inr] at h'
      · exact Subtype.ext (congrArg Sum.inl (hAi h'))
      · exact absurd h' (hdis x y fun e => hy (congrArg Sum.inr e))
      · exact absurd h'.symm (hdis y x fun e => hx (congrArg Sum.inr e))
      · exact Subtype.ext (congrArg Sum.inr (hBi h'))
    · ext y
      simp only [Set.mem_range, Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff,
        Set.mem_union, Finset.mem_coe]
      constructor
      · rintro ⟨(x : {l : A.L ⊕ B.L // l ≠ Sum.inr q}), rfl⟩
        rw [fuse_site (A.stack B) Sum.inl_ne_inr x]
        obtain ⟨x | x, hx⟩ := x
        · rw [stack_site_inl]
          rcases Finset.mem_insert.mp (hA' x) with h | h
          exacts [Or.inl h, Or.inr (Or.inl h)]
        · rw [stack_site_inr]
          exact Or.inr (Or.inr (hB' x fun e => hx (congrArg Sum.inr e)))
      · intro hy
        rcases hy with hy | hy | hy
        · exact ⟨(⟨Sum.inl p, Sum.inl_ne_inr⟩ : {l : A.L ⊕ B.L // l ≠ Sum.inr q}),
            (fuse_site (A.stack B) Sum.inl_ne_inr _).trans
              ((stack_site_inl A B p).trans (hpj.trans hy.symm))⟩
        · obtain ⟨a, ha⟩ : y ∈ Set.range A.site := by rw [hAr]; simp [hy]
          exact ⟨(⟨Sum.inl a, Sum.inl_ne_inr⟩ : {l : A.L ⊕ B.L // l ≠ Sum.inr q}),
            (fuse_site (A.stack B) Sum.inl_ne_inr _).trans ((stack_site_inl A B a).trans ha)⟩
        · obtain ⟨b, hb⟩ : y ∈ Set.range B.site := by rw [hBr]; simp [hy]
          have hbq : b ≠ q := fun e => hj.2 (by rw [← hqj, ← e, hb]; exact hy)
          exact ⟨(⟨Sum.inr b, fun e => hbq (Sum.inr_injective e)⟩ :
              {l : A.L ⊕ B.L // l ≠ Sum.inr q}),
            (fuse_site (A.stack B) Sum.inl_ne_inr _).trans ((stack_site_inr A B b).trans hb)⟩
    · have hs := not_hasCycle_stack hA.2 hB.2
      exact (word_fuse_leg (A.stack B) Sum.inl_ne_inr R hs hne (A.stack B).site _
          (fun l => fuse_site (A.stack B) Sum.inl_ne_inr l)).trans
        (congrArg₂ (⁅·, ·⁆) ((word_stack_inl hs R p).trans hAw)
          ((word_stack_inr hs R q).trans hBw))

/-- An injective renaming of the letters carries bracketings to bracketings. -/
theorem bracketing_map {X Y : Type*} [DecidableEq X] [DecidableEq Y] {f : X → Y}
    (hf : Function.Injective f) {S : Finset X} {K : FreeLieAlgebra R X} (hK : Bracketing S K) :
    Bracketing (S.image f)
      (FreeLieAlgebra.lift R (fun p => FreeLieAlgebra.of R (f p)) K) := by
  induction hK with
  | of p =>
    rw [Finset.image_singleton, FreeLieAlgebra.lift_of_apply]
    exact Bracketing.of _
  | lie hST _ _ ihJ ihK =>
    rw [Finset.image_union, LieHom.map_lie]
    exact Bracketing.lie ((Finset.disjoint_image hf).mpr hST) ihJ ihK

variable {n m : ℕ}

/-- Renaming the strands by an injection. -/
theorem exists_rename {f : Fin n → Fin m} (hf : Function.Injective f) :
    ∃ φ : DrinfeldKohnoLieAlgebra R n →ₗ⁅R⁆ DrinfeldKohnoLieAlgebra R m,
      (∀ p q, φ (genFamily R p q) = genFamily R (f p) (f q)) ∧
      ∀ (v : Fin n) (K : FreeLieAlgebra R (Fin n)), φ (fromRoot (genFamily R) v K) =
        fromRoot (genFamily R) (f v)
          (FreeLieAlgebra.lift R (fun p => FreeLieAlgebra.of R (f p)) K) := by
  obtain ⟨φ, hφ⟩ := exists_lieHom R (fun p q => genFamily R (f p) (f q))
    (fun p q _ => genFamily_comm R _ _)
    (fun p q r s h1 h2 h3 h4 h5 h6 => lie_genFamily_of_disjoint R _ _ _ _ (hf.ne h1) (hf.ne h2)
      (hf.ne h3) (hf.ne h4) (hf.ne h5) (hf.ne h6))
    (fun p q r h1 h2 h3 => lie_genFamily_add R _ _ _ (hf.ne h1) (hf.ne h2) (hf.ne h3))
  have hgen : ∀ p q, φ (genFamily R p q) = genFamily R (f p) (f q) := fun p q => by
    rcases eq_or_ne p q with rfl | h
    · simp [genFamily]
    · rw [genFamily_of_ne R h, hφ p q h]
  refine ⟨φ, hgen, fun v K => ?_⟩
  refine LieHom.congr_fun (FreeLieAlgebra.hom_ext (F₁ := φ.comp (fromRoot (genFamily R) v))
    (F₂ := (fromRoot (genFamily R) (f v)).comp
      (FreeLieAlgebra.lift R fun p => FreeLieAlgebra.of R (f p))) fun p => ?_) K
  simp only [LieHom.comp_apply, FreeLieAlgebra.lift_of_apply, hgen]

/-- A chain of brackets with one more generator at its root is again read from a root. -/
theorem exists_bracketing_lie_gen {v w : Fin n} (hvw : v ≠ w) {S : Finset (Fin n)}
    {K : FreeLieAlgebra R (Fin n)} (hK : Bracketing S K) (hv : v ∉ S) (hw : w ∉ S) :
    ∃ K', Bracketing (R := R) (insert v S) K' ∧
      ⁅fromRoot (genFamily R) v K, genFamily R v w⁆ = fromRoot (genFamily R) w K' := by
  refine ⟨⁅FreeLieAlgebra.of R v, K⁆, ?_,
    lie_fromRoot_gen isInfinitesimalBraid_genFamily hvw hK hv hw⟩
  rw [Finset.insert_eq]
  exact Bracketing.lie (Finset.disjoint_singleton_left.mpr hv) (Bracketing.of v) hK

end FiniteTypeFoundations.ChordRoot
