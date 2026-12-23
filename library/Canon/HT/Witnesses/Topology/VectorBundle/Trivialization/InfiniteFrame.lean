import Canon.Topology.VectorBundle.Trivialization
import Canon.Topology.VectorBundle.Trivialization.Widening.InfiniteFamily

open Bundle

noncomputable section

namespace Bundle

def hilbertFrameWider :
    {s : ℕ → (b : ℝ) → Trivial ℝ (lp (fun _ : ℕ => ℝ) 2) b //
      IsNowhereDependent ℝ (lp (fun _ : ℕ => ℝ) 2) (E := Trivial ℝ (lp (fun _ : ℕ => ℝ) 2)) s} :=
  ⟨fun i _ => (default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ => ℝ) 2)) i,
    Bundle.NowhereDependentWidening.isNowhereDependent_hilbertBasis⟩

theorem not_finite_hilbertFrameWider :
    ¬ (Set.range fun i : ℕ => hilbertFrameWider.1 i 0).Finite :=
  Set.infinite_range_of_injective (hilbertFrameWider.2.linearIndependent 0).injective

end Bundle
