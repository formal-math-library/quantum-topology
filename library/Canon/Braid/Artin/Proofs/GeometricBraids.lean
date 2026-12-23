import Canon.Braid.Artin.Statements
import Canon.Lemmas.ConfigurationSpace.GeometricBraidLoops

/-!
# Geometric braids are loops of configurations

The graph of a loop of configurations of the plane at `{1, …, n}` is a geometric braid, and this
correspondence is an isomorphism of the fundamental group with the group of geometric braids.
-/

open Function MulOpposite unitInterval UnorderedConfigurationSpace

namespace Braid

variable {n : ℕ}

/-- The strands of a loop at `{1, …, n}` form a family of strands of a geometric braid. -/
theorem exists_strandFamily_loopGraph (γ : Path (planeBase n) (planeBase n)) :
    ∃ f : Fin n → I → ℂ, IsStrandFamily f ∧ strandGraph f = loopGraph γ := by
  obtain ⟨f, hf, -, hg, hp⟩ := exists_strands γ (w₀ := orderedBase n) rfl
  refine ⟨fun i => f i, ⟨fun i => (f i).continuous, hf, ?_, ?_⟩, hg.symm⟩
  · exact (hp 0).symm.trans (congrArg points γ.source)
  · exact (hp 1).symm.trans (congrArg points γ.target)

/-- The geometric braid of a loop: its graph. -/
def loopBraid (γ : Path (planeBase n) (planeBase n)) : PlaneBraid n :=
  ⟨loopGraph γ, exists_strandFamily_loopGraph γ⟩

/-- Loops are homotopic exactly when their braids can be deformed into each other. -/
theorem homotopic_loopBraid_iff (γ δ : Path (planeBase n) (planeBase n)) :
    γ.Homotopic δ ↔ (loopBraid γ).Homotopic (loopBraid δ) := by
  refine (homotopic_iff_exists_deformation (w₀ := orderedBase n) γ δ).trans ⟨?_, ?_⟩
  · rintro ⟨g, hg, hends, h0, h1⟩
    have hrange : ∀ f : Fin n → ℂ, Injective f → (∀ i, f i ∈ Set.range (orderedBase n).1) →
        Set.range f = braidEnds n := fun f hf h =>
      congrArg points (mk_eq_of_forall_mem (w := ⟨f, hf⟩) (w₀ := orderedBase n) h)
    refine ⟨fun i => g i, fun i => (g i).continuous, fun s => ⟨fun i => ?_, fun t => hg _, ?_, ?_⟩,
      h0.symm, h1.symm⟩
    · exact (g i).continuous.comp (continuous_const.prodMk continuous_id)
    · exact hrange _ (hg _) fun i => (hends s i).1
    · exact hrange _ (hg _) fun i => (hends s i).2
  · rintro ⟨g, hc, hg, h0, h1⟩
    exact ⟨fun i => ⟨g i, hc i⟩, fun p => (hg p.1).injective p.2,
      fun s i => ⟨(hg s).range_zero.subset ⟨i, rfl⟩, (hg s).range_one.subset ⟨i, rfl⟩⟩,
      h0.symm, h1.symm⟩

/-- The braid of a product of loops is the stack of their braids. -/
theorem loopBraid_trans (γ δ : Path (planeBase n) (planeBase n)) :
    loopBraid (γ.trans δ) = (loopBraid γ).stack (loopBraid δ) := by
  refine PlaneBraid.ext (Set.ext fun ⟨z, t⟩ => ?_)
  show z ∈ points ((γ.trans δ) t) ↔ if (t : ℝ) ≤ 1 / 2 then z ∈ points (γ (PlaneBraid.firstHalf t))
    else z ∈ points (δ (PlaneBraid.secondHalf t))
  rw [Path.trans_apply]
  split_ifs with h
  · rw [PlaneBraid.firstHalf, Set.projIcc_of_mem _ ((mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩)]
  · rw [PlaneBraid.secondHalf,
      Set.projIcc_of_mem _ (two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.2.2⟩)]

/-- Every geometric braid is the graph of a loop. -/
theorem exists_loopBraid_eq (β : PlaneBraid n) :
    ∃ γ : Path (planeBase n) (planeBase n), loopBraid γ = β := by
  obtain ⟨f, hf, e⟩ := β.exists_strands
  exact ⟨strandPath (w₀ := orderedBase n) (fun i => ⟨f i, hf.continuous i⟩) hf.injective
    (fun i => hf.range_zero.subset ⟨i, rfl⟩) (fun i => hf.range_one.subset ⟨i, rfl⟩),
    PlaneBraid.ext e⟩

/-- Taking graphs, from the fundamental group to the group of geometric braids. -/
noncomputable def graphHom (n : ℕ) : ConfigBraidGroup n →* PlaneBraidGroup n :=
  MonoidHom.mk'
    (fun a => Quotient.lift (fun γ => PlaneBraidGroup.mk (loopBraid γ))
      (fun γ δ h => PlaneBraidGroup.mk_eq_mk_iff.2 ((homotopic_loopBraid_iff γ δ).1 h))
      (FundamentalGroup.toPath a.unop))
    fun a b => by
      induction a using MulOpposite.rec' with
      | h a =>
      induction b using MulOpposite.rec' with
      | h b =>
      induction a using Path.Homotopic.Quotient.ind with
      | mk γ =>
      induction b using Path.Homotopic.Quotient.ind with
      | mk δ =>
      exact congrArg PlaneBraidGroup.mk (loopBraid_trans γ δ)

/-- For `n ≥ 1` the graph of a loop of configurations at `{1, …, n}` is a geometric braid, and
taking graphs is an isomorphism.

Route: the source states this without proof.  The ordered configurations cover the unordered ones
(`UnorderedConfigurationSpace.isCoveringMap_mk`).  Loops lift to strands along this covering
(`UnorderedConfigurationSpace.exists_strands`), and homotopies lift to deformations of strands
(`UnorderedConfigurationSpace.homotopic_iff_exists_deformation`).  No other result is used. -/
theorem configBraidGroup_equiv_planeBraidGroup_proved (n : ℕ) (_hn : 1 ≤ n) :
    ∃ e : ConfigBraidGroup n ≃* PlaneBraidGroup n, ∀ γ : Path (planeBase n) (planeBase n),
      ∃ β : PlaneBraid n, β.carrier = loopGraph γ ∧
        e (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
          PlaneBraidGroup.mk β := by
  refine ⟨MulEquiv.ofBijective (graphHom n) ⟨?_, ?_⟩, fun γ => ⟨loopBraid γ, rfl, rfl⟩⟩
  · intro a b h
    induction a using MulOpposite.rec' with
    | h a =>
    induction b using MulOpposite.rec' with
    | h b =>
    induction a using Path.Homotopic.Quotient.ind with
    | mk γ =>
    induction b using Path.Homotopic.Quotient.ind with
    | mk δ =>
    exact congrArg op (Path.Homotopic.Quotient.eq.2
      ((homotopic_loopBraid_iff γ δ).2 (PlaneBraidGroup.mk_eq_mk_iff.1 h)))
  · rintro ⟨β⟩
    obtain ⟨γ, rfl⟩ := exists_loopBraid_eq β
    exact ⟨op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)), rfl⟩

end Braid
