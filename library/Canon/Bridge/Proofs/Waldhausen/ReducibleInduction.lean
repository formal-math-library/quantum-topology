/-
Reducible free splittings have diagonal systems.
-/
import Canon.Bridge.Proofs.Waldhausen.CrossingPairs
import Canon.Bridge.Proofs.Waldhausen.GenusOne.DiagonalOne
import Canon.Bridge.Proofs.Waldhausen.SummandFree
import Canon.Bridge.Proofs.Waldhausen.SummandGenus
import Canon.Bridge.Proofs.Waldhausen.SummandPairs

/-!
# Diagonal systems by induction on the genus

If free splittings of genus at least two are reducible, a reducing curve divides such a splitting
into two free splittings of smaller positive genus, whose diagonal systems make one of the whole.

## Main results

* `WaldhausenSphere.nonempty_diagonalSystem_of_isReducible`.
-/

open Set Metric Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [SimplyConnectedSpace N]

/-- A free splitting has a diagonal system of as many pairs as its genus if all of genus at least
two are reducible and spheres off a point bound balls off it. -/
theorem nonempty_diagonalSystem_of_isReducible (o : ManifoldOrientation (𝓡 3) N)
    (hball : ∀ x : N, SpheresBoundBalls ({x}ᶜ : Set N))
    (hred : ∀ (h : N → ℝ) (g : ℕ), IsFreeSplitting h → HasGenus h g → 2 ≤ g → IsReducible h)
    {h : N → ℝ} {g : ℕ} (hf : IsFreeSplitting h) (hg : HasGenus h g) :
    Nonempty (DiagonalSystem h g) := by
  induction g using Nat.strong_induction_on generalizing h with
  | _ g ih => ?_
  rcases Nat.lt_or_ge g 2 with hlt | h2
  · interval_cases g
    · exact ⟨diagonalSystemOfPairs hf.contMDiff hf.regular hf.isCompactSide.isCompact_zeros hg
        Fin.elim0 Fin.elim0 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
        (fun i => i.elim0) (fun i => i.elim0) fun i => i.elim0⟩
    · exact nonempty_diagonalSystem_one o hf hg
  obtain ⟨c, hess, hna, hnb⟩ := hred h g hf hg h2
  obtain ⟨R, hrim⟩ := exists_reducingCut hf.isCompactSide c hna
  have hrim' : (fun z : ℂ => R.flip.chart (z, (0 : ℝ))) '' sphere 0 1 = c.core := by
    simpa [ReducingCut.flip_chart] using hrim
  obtain ⟨f, hs⟩ := R.exists_isSummand hf
  obtain ⟨f', hs'⟩ := R.flip.exists_isSummand hf
  obtain ⟨D⟩ := R.exists_parallelDisc hf hs c hrim hnb
  obtain ⟨D'⟩ := R.flip.exists_parallelDisc hf hs' c hrim' hnb
  obtain ⟨hd, -⟩ := D.exists_parallelSplit hf hs
  obtain ⟨hd', -⟩ := D'.exists_parallelSplit hf hs'
  obtain ⟨g₁, hg₁⟩ := exists_hasGenus o hs.isCompactSide hs.isConnected_zeros
  obtain ⟨g₂, hg₂⟩ := exists_hasGenus o hs'.isCompactSide hs'.isConnected_zeros
  have h₁ := ReducingCut.one_le_genus hs hd c hess hrim hg₁
  have h₂ := ReducingCut.one_le_genus hs' hd' c hess hrim' hg₂
  obtain rfl := ReducingCut.genus_add hf hd hs hs' hg hg₁ hg₂
  obtain ⟨S₁⟩ := ih g₁ (by omega) (hs.isFreeSplitting hf hball D) hg₁
  obtain ⟨S₂⟩ := ih g₂ (by omega) (hs'.isFreeSplitting hf hball D') hg₂
  obtain ⟨a, b, hna₁, hnb₁, ha, hb, hab, hcr, hside⟩ := ReducingCut.exists_pairs hf hs D S₁
  obtain ⟨a', b', hna₂, hnb₂, ha', hb', hab', hcr', hside'⟩ :=
    ReducingCut.exists_pairs hf hs' D' S₂
  have cross : ∀ {u v : Band h}, u.core ⊆ R.side → v.core ⊆ R.flip.side →
      Disjoint u.core v.core := fun hu hv => hd.mono hu hv
  refine ⟨diagonalSystemOfPairs hf.contMDiff hf.regular hf.isCompactSide.isCompact_zeros hg
    (Fin.append a a') (Fin.append b b') (fun i => ?_) (fun i => ?_) (fun i j hij => ?_)
    (fun i j hij => ?_) (fun i j hij => ?_) fun i => ?_⟩
  · induction i using Fin.addCases <;> simp [hna₁, hna₂]
  · induction i using Fin.addCases <;> simp [hnb₁, hnb₂]
  · induction i using Fin.addCases with
    | left i => induction j using Fin.addCases with
      | left j => simpa using ha (fun e => hij (by rw [e]))
      | right j => simpa using cross (hside i).1 (hside' j).1
    | right i => induction j using Fin.addCases with
      | left j => simpa using (cross (hside j).1 (hside' i).1).symm
      | right j => simpa using ha' (fun e => hij (by rw [e]))
  · induction i using Fin.addCases with
    | left i => induction j using Fin.addCases with
      | left j => simpa using hb (fun e => hij (by rw [e]))
      | right j => simpa using cross (hside i).2 (hside' j).2
    | right i => induction j using Fin.addCases with
      | left j => simpa using (cross (hside j).2 (hside' i).2).symm
      | right j => simpa using hb' (fun e => hij (by rw [e]))
  · induction i using Fin.addCases with
    | left i => induction j using Fin.addCases with
      | left j => simpa using hab i j (fun e => hij (by rw [e]))
      | right j => simpa using cross (hside i).1 (hside' j).2
    | right i => induction j using Fin.addCases with
      | left j => simpa using (cross (hside j).2 (hside' i).1).symm
      | right j => simpa using hab' i j (fun e => hij (by rw [e]))
  · induction i using Fin.addCases <;> simp [hcr, hcr']

end WaldhausenSphere
