import Canon.FiniteTypeFoundations.BottomTopTangle.Surgery
import Canon.FiniteTypeFoundations.QTangleIntegral.Presents
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.SurgeryExamples
import Canon.Lemmas.FiniteTypeFoundations.BottomTopTangle.Trivial
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.SmallLinks
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.Tangle.Family
import Canon.Lemmas.Tangle.FramedIsotopy
import Canon.Lemmas.Tangle.LevelWords
import Mathlib.Analysis.Convex.Contractible

/-!
# The empty tangle in the cube

The box without components presents the empty tangle in the cube, the diagram without points
presents the box, and the cube is a homology cube.
-/

noncomputable section

namespace FiniteTypeFoundations.LMOExamples

open AlgebraicTopology

/-- The cube is a homology cube. -/
theorem isHomologyCube_emptyTangle : emptyTangle.toCobordism.IsHomologyCube := by
  have : ContractibleSpace cubeCobordism.carrier :=
    convex_standardCube.contractibleSpace (nonempty_interior_standardCube.mono interior_subset)
  let A := ModuleCat.of ℤ (ULift.{0} ℤ)
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨(singularHomologyZeroLinearEquivOfPathConnected A cubeCobordism.carrier).trans
      (singularHomologyZeroLinearEquivOfPathConnected A Unit).symm⟩
  · have : Subsingleton (singularHomology ℤ n Unit) :=
      subsingleton_singularHomology_of_contractibleSpace A hn Unit
    have : Subsingleton (singularHomology ℤ n cubeCobordism.carrier) :=
      subsingleton_singularHomology_of_contractibleSpace A hn _
    have : Subsingleton (singularHomology ℤ n emptyTangle.carrier) :=
      ‹Subsingleton (singularHomology ℤ n cubeCobordism.carrier)›
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- The box without components presents the empty tangle. -/
theorem isSurgeryPresentation_emptyTangle :
    IsSurgeryOn (g := 0) (f := 0) emptyFramedTangle emptyTangle := by
  refine ⟨fun a => isEmptyElim a, fun j => j.elim0, ⟨fun a => isEmptyElim a, fun j => j.elim0,
    fun a => isEmptyElim a, fun a => isEmptyElim a, fun j => j.elim0, fun p => isEmptyElim p.1,
    fun p => p.1.elim0, fun a => isEmptyElim a⟩,
    ⟨fun q => ⟨q.1, q.2.1⟩, continuous_subtype_val.subtype_mk _⟩, fun j => j.elim0,
    fun q q' e => Subtype.ext (congrArg (fun x : ↥standardCube => (x : Space)) e),
    fun p => p.1.elim0, ?_, fun q j => j.elim0, fun q q' e => Subtype.ext e,
    fun q a => isEmptyElim a, fun q j => j.elim0⟩
  exact Set.eq_univ_of_forall fun (x : ↥standardCube) => Or.inl
    ⟨⟨(x : Space), x.2, by simp⟩, rfl⟩

/-- The diagram without points presents the box without components. -/
theorem presents_noStrands : noStrands.Presents
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 0)) :
      ArcIndex 0 0 ⊕ Fin 0 ≃ Fin (0 + 0) ⊕ Fin 0) emptyFramedTangle := by
  have hlev : ∀ z : ℝ, emptyFramedTangle.IsLevelWord 0 2 z [] := fun z =>
    ⟨emptyFramedTangle.toTangleB.isClearLevel_zero_width z, [],
      fun j => ⟨fun h => absurd h List.not_mem_nil, fun h => by
        rcases h.1 with ⟨i, -⟩ | ⟨i, -⟩ <;> exact i.elim0⟩,
      by simp, by simp, by simp [TangleB.jetSigns]⟩
  have hwin : ∀ a b : ℝ, emptyFramedTangle.IsWordIn 0 2 a b [] [] := fun a b =>
    ⟨[], [], List.Pairwise.nil, by simp, List.Forall₂.nil, rfl,
      fun z _ _ => ⟨⟨_, hlev z⟩, by simp⟩⟩
  refine ⟨_, _, ⟨fun i => Fin.elim0 i, fun j => j.elim0⟩,
    ⟨fun x => isEmptyElim x, fun _ => 1, fun j hj => absurd hj (Nat.not_lt_zero j),
      show (0 : ℝ) < 1 from one_pos, show (1 : ℝ) < 2 from one_lt_two, hwin _ _, hwin _ _,
      fun j => j.elim0, fun j => ⟨?_, fun x => isEmptyElim x⟩⟩,
    FramedTangleB.IsRescaling.refl _, fun _ => emptyFramedTangle,
    FramedTangleB.isSmoothFamily_const _, ?_, ?_⟩
  · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
    exact hlev 1
  all_goals exact ⟨fun _ t => t, fun j => j.elim0,
    ⟨rfl, rfl, fun _ => ⟨TangleB.isIncrDiffeo_id, rfl, rfl, fun _ _ => rfl⟩, fun j => j.elim0⟩,
    fun _ _ _ => rfl, fun j => j.elim0⟩

end FiniteTypeFoundations.LMOExamples

end
