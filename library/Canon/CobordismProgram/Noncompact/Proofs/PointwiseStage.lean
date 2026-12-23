import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Deformation

/-!
# Deformations inside a class decided at single parameters

A class of bordisms with fields decided at single parameters has pullbacks along maps of
parameters.  So a smaller such class includes by weak equivalences when every family of the larger
one deforms into the smaller one, all members staying in the larger class and those over the
boundary in the smaller.

## Main results

* `CobordismProgram.Noncompact.isWeakEquivalence_homOfLE_of_deformations`
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Generic (atParam)
open CobordismLow.Opens (fieldBord)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Noncompact

variable {D : FieldType 2} {B : Local.Sub (fieldBord D)}
  (hB : ∀ {d : Local.Index 2} {l : ℕ} (x : ((fieldBord D).obj d) _⦋l⦌), B.Mem x ↔
    ∀ s : TopologicalSimplex l, B.Mem
      ((Stage.fieldPullbacks D).pull (ContinuousMap.const (TopologicalSimplex 0) s) x))

include hB in
/-- Pullbacks keep a class decided at single parameters. -/
theorem mem_pull {d : Local.Index 2} {a c : ℕ}
    (v : C(TopologicalSimplex a, TopologicalSimplex c)) {z : ((fieldBord D).obj d) _⦋c⦌}
    (h : B.Mem z) : B.Mem ((Stage.fieldPullbacks D).pull v z) :=
  (hB _).2 fun s ↦ by
    rw [(Stage.fieldPullbacks D).pull_pull, ContinuousMap.comp_const]
    exact (hB z).1 h (v s)

/-- Pullbacks of a class decided at single parameters. -/
def subPullbacks : Local.Pullbacks B.toDiagram where
  pull {_ _ _} v z := ⟨(Stage.fieldPullbacks D).pull v z.1, mem_pull hB v z.2⟩
  pull_map α z := Subtype.ext ((Stage.fieldPullbacks D).pull_map α z.1)
  pull_pull v u z := Subtype.ext ((Stage.fieldPullbacks D).pull_pull v u z.1)
  map_pull f _ _ v z := Subtype.ext ((Stage.fieldPullbacks D).map_pull f v z.1)

include hB in
/-- **A smaller class includes by weak equivalences** at a level when both are decided at single
parameters and every family in the larger class whose members over the boundary are in the smaller
deforms into the smaller, keeping these members there and all members in the larger. -/
theorem isWeakEquivalence_homOfLE_of_deformations {A : Local.Sub (fieldBord D)} (hle : A ≤ B)
    {d : Local.Index 2}
    (hA : ∀ {l : ℕ} (x : ((fieldBord D).obj d) _⦋l⦌), A.Mem x ↔ ∀ s : TopologicalSimplex l,
      A.Mem ((Stage.fieldPullbacks D).pull (ContinuousMap.const (TopologicalSimplex 0) s) x))
    (h : ∀ {l : ℕ} (x : ((fieldBord D).obj d) _⦋l⦌), B.Mem x →
      (∀ s : TopologicalSimplex l, (∃ i, s i = 0) → A.Mem
        ((Stage.fieldPullbacks D).pull (ContinuousMap.const (TopologicalSimplex 0) s) x)) →
      ∃ (y : ((fieldBord D).obj d) _⦋l⦌)
        (G : Tower.Deformation (b := ⦋l⦌) (x : StructuredFamily (fieldStructure D) _ _ _) y),
        (∀ s r, B.Mem (d := d) (l := op ⦋0⦌) (G.member s r)) ∧
        (∀ s, (∃ i, s i = 0) → ∀ r, A.Mem (d := d) (l := op ⦋0⦌) (G.member s r)) ∧ A.Mem y) :
    HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE hle).app d) := by
  have : SSet.KanComplex ((fieldBord D).obj d) :=
    Canon.kanComplex_fieldStructure D (Bridge.toCanonGamma.obj d.1, d.2)
  have : SSet.KanComplex (A.set d : SSet.{0}) :=
    (Stage.fieldPullbacks D).kanComplex_of_pointwise _ hA
  have : SSet.KanComplex (B.toDiagram.obj d) :=
    (Stage.fieldPullbacks D).kanComplex_of_pointwise _ hB
  let A' : Local.Sub B.toDiagram := Local.Sub.preimage B.ι A
  let e : (A.set d : SSet.{0}) ⟶ (A'.set d : SSet.{0}) :=
    { app := fun L ↦ ↾fun z ↦ ⟨⟨z.1, hle z.1 z.2⟩, z.2⟩
      naturality := fun _ _ _ ↦ rfl }
  have : IsIso e :=
    ⟨{ app := fun L ↦ ↾fun z ↦ ⟨z.1.1, z.2⟩
       naturality := fun _ _ _ ↦ rfl }, rfl, rfl⟩
  have : SSet.KanComplex (A'.set d : SSet.{0}) :=
    (subPullbacks hB).kanComplex_of_pointwise A' fun {l} x ↦ (hA (l := l) x.1 : _)
  refine (isWeakEquivalence_of_isIso e).comp
    ((subPullbacks hB).isWeakEquivalence_ι_of_deformations A' fun {l} x hx ↦ ?_)
  have hbd : ∀ s : TopologicalSimplex l, (∃ i, s i = 0) → A.Mem
      ((Stage.fieldPullbacks D).pull (ContinuousMap.const (TopologicalSimplex 0) s) x.1) := by
    rintro s ⟨i, hi⟩
    cases l with
    | zero =>
      have h₁ := s.2.2
      rw [Fin.sum_univ_one, Subsingleton.elim (α := Fin 1) 0 i] at h₁
      exact absurd (hi.symm.trans h₁) zero_ne_one
    | succ l =>
      obtain ⟨u, rfl⟩ := Canon.TopologicalSimplex.exists_map_δ_eq i s hi
      have h₂ : A.Mem (((fieldBord D).obj d).map (SimplexCategory.δ i).op x.1) :=
        hx (SimplexCategory.δ i) fun hs ↦ by
          obtain ⟨j, hj⟩ := hs i
          exact Fin.succAbove_ne i j hj
      rw [← (Stage.fieldPullbacks D).pull_map (a := l) (b := l + 1)
        (SimplexCategory.δ i) x.1] at h₂
      have h₃ := (hA _).1 h₂ u
      rw [(Stage.fieldPullbacks D).pull_pull] at h₃
      exact h₃
  obtain ⟨y, G, hGB, hG, hy⟩ := h x.1 x.2 hbd
  let Ψ : ∀ {a : ℕ}, C(TopologicalSimplex a, I × TopologicalSimplex l) →
      ((fieldBord D).obj d) _⦋a⦌ :=
    fun {a} w ↦ G.family ⦋a⦌ (ContinuousMap.snd.comp w) (ContinuousMap.fst.comp w)
  have hlarge : ∀ {a : ℕ} (w : C(TopologicalSimplex a, I × TopologicalSimplex l)),
      B.Mem (Ψ w) := fun {a} w ↦ (hB _).2 fun t ↦ by
    change B.Mem (d := d) (l := op ⦋0⦌) (atParam (G.family ⦋a⦌ _ _) t)
    rw [G.atParam_family]
    exact hGB _ _
  refine ⟨fun {a} w ↦ ⟨Ψ w, hlarge w⟩,
    fun {a a'} α w ↦ Subtype.ext ((DimensionOne.pullField_map α _).symm.trans
      (G.natural _ _ (TopologicalSimplex.map α))),
    fun u ↦ Subtype.ext (G.start (a := _) _ _ fun _ ↦ rfl), fun {a} w hw ↦ (hA _).2 fun t ↦ ?_⟩
  change A.Mem (d := d) (l := op ⦋0⦌) (atParam (G.family ⦋a⦌ _ _) t)
  rw [G.atParam_family]
  rcases hw t with h' | h'
  · rw [show ContinuousMap.fst.comp w t = 1 from h', G.member_one]
    exact (hA y).1 hy _
  · exact hG _ h' _

end CobordismProgram.Noncompact
