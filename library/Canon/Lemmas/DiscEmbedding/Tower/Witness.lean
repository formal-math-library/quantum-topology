/-
The circles under a storey die in it.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Loops
import Canon.Lemmas.DiscEmbedding.Grope.StoreyLoops.Induction

/-!
# A storey is a witness that its circles die

A storey on framed circles contracts each of them: a cap is the image of a disc, embedded or
not, so its rim dies in it; and the lines of the tori of a stage are the circles under the
storeys on its sockets, so they die, and with them all loops of the stage. Nothing is asked of
the double point loops of the caps.

## Main results

* `DiscEmbedding.IsStorey.homotopic_refl_core`: the circles die.
-/

open Set Function Metric
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- **The circles under a storey die in it**, in any set holding the storey in which small loops
die. -/
theorem IsStorey.homotopic_refl_core [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]
    {X : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M} (h : IsStorey J X C n P S)
    {W : Set M}
    (hWX : ∀ x : ↥W, ∃ V ∈ 𝓝 x, ∀ (a : ↥W) (l : Path a a), (∀ t, l t ∈ V) →
      l.Homotopic (Path.refl a))
    (hSW : S ⊆ W) (k : κ) {x : ↥W} (γ : Path x x)
    (hγ : ∀ t : I, (γ t : M) = C k (((t : ℝ) : ℂ), 0)) : γ.Homotopic (Path.refl x) := by
  refine homotopic_refl_of_forall_transport γ fun G _ τ => ?_
  induction h generalizing x with
  | @caps X κ _ C D hX hC hD =>
    obtain ⟨δ, hδ, hcol⟩ := hC k
    have key : ∀ s : ℝ, D.toFun k (Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I), 0) =
        C k ((s : ℂ), 0) := fun s => by
      have e := hcol s 0 0 (by simpa using hδ) (by simpa using hδ)
      simpa [Complex.ext_iff, show (⟨s, 0⟩ : ℂ) = (s : ℂ) from rfl,
        show (⟨0, 0⟩ : ℂ) = 0 from rfl] using e
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    let f : C(closedBall (0 : ℂ) 1, ↥W) :=
      ⟨fun z => ⟨D.toFun k (z, 0), hSW (mem_iUnion.2 ⟨k, z, z.2, rfl⟩)⟩,
        ((D.contMDiffOn k).continuousOn.comp_continuous (by fun_prop) fun z =>
          ⟨closedBall_subset_ball one_lt_two z.2, by simpa using D.radius_pos⟩).subtype_mk _⟩
    let z₀ : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
    let l : Path z₀ z₀ :=
      { toFun := fun t => ⟨Complex.exp ((2 * Real.pi * (t : ℝ) : ℝ) * Complex.I),
          mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le⟩
        continuous_toFun := Continuous.subtype_mk (by fun_prop) _
        source' := Subtype.ext (by simp [z₀])
        target' := Subtype.ext (by simp [z₀, Complex.exp_two_pi_mul_I]) }
    rw [τ.toFun_congr γ (l.map f.continuous) fun t => Subtype.ext ((hγ t).trans (key t).symm),
      τ.map_homotopic ((SimplyConnectedSpace.paths_homotopic l (Path.refl z₀)).map f)]
    exact (τ.toFun_congr _ (Path.refl _) fun _ => rfl).trans (PathTransport.map_refl τ _)
  | @stage X κ _ C n A B capsA capsB T hX hC hoff _ hA hB ihA ihB =>
    have hAW : A ⊆ W := (subset_union_right.trans subset_union_left).trans hSW
    have hBW : B ⊆ W := subset_union_right.trans hSW
    have hstageW : T.stage k ⊆ W :=
      ((subset_iUnion T.stage k).trans (subset_union_left.trans subset_union_left)).trans hSW
    refine (T.isPotentialPiece_stage τ hWX k hstageW fun pq hpq _ y δ w hw hδ => ?_).toFun_eq_one
      γ fun t => ?_
    · have hline : ∀ t : I, (δ t : M) = T.socket (decide (w = 1)) ⟨pq, hpq⟩ (((t : ℝ) : ℂ), 0) := by
        intro t
        rw [hδ t, T.socket_core_apply]
        refine ((T.isTube_torus pq hpq).eq_iff _ _).2 ⟨rfl, mem_gaussLattice.2 ?_⟩
        have hI : Complex.I ≠ 1 := fun h => by simpa using congrArg Complex.re h
        rcases hw with rfl | rfl
        · exact ⟨⟨1, by simp; ring⟩, 1, by simp; ring⟩
        · exact ⟨⟨1, by simp [hI]; ring⟩, 1, by simp [hI]; ring⟩
      by_cases h1 : w = 1
      · simp only [h1, decide_true] at hline
        exact ihA hAW _ δ hline
      · simp only [h1, decide_false] at hline
        exact ihB hBW _ δ hline
    · have hy : C k (((t : ℝ) : ℂ), 0) ∈ T.rim k := (hC k).rim_eq.symm ▸ ⟨(t : ℝ), rfl⟩
      rw [← T.stage_inter_eq_rim hX hoff k] at hy
      rw [mem_preimage, hγ t]
      exact hy.1

end DiscEmbedding

end
