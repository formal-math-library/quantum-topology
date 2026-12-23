/-
The canonical homology orientation on a copy of the manifold.
-/
import Canon.Bridge.Proofs.CGP.Torsion.EulerOrientation.Capped
import Canon.Bridge.Proofs.CGP.Torsion.EulerOrientation.Fundamental
import Canon.Bridge.Proofs.CGP.Torsion.EulerOrientation.Graded
import Canon.Lemmas.HomologyOrientation.Scaling
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CanonicalOrientationExists

/-!
# The canonical homology orientation across a copy

The point, loops, dual surfaces and fundamental class that give the canonical homology
orientation of the other part of the library on a copy of a connected closed 3-manifold are carried to a
graded basis with Poincaré dual halves, so bases of one orientation on the copy are carried to
bases that determine the canonical orientation.

## Main results

* `AlgebraicTopology.exists_selfDualBasis_copy`: the carried basis.
* `Manifold.IsCanonicalHomologyOrientation.exists_isCanonical_copy`: the comparison.
-/

noncomputable section

universe u

open CategoryTheory DirectSum Module Set
open scoped Manifold ContDiff

namespace AlgebraicTopology

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  [ConnectedSpace N]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  [ConnectedSpace N] in
/-- The real chain of the carried cycle is the carried real chain. -/
theorem singularChainToReal_mapHomeomorph {n : ℕ} (e : N ≃ₜ M) (c : Canon.singularChains N n) :
    singularChainToReal M n (singularChainMapHomeomorph e n ((otherChainEquiv N n).symm c)) =
      intPush ℝ ⟨e, e.continuous⟩ n c :=
  eq_of_forall_singularChainEval_eq fun φ => by
    rw [singularChainEval_singularChainToReal, linearCombination_mapHomeomorph,
      singularChainEval_intPush]

/-- **The dual halves on the copy.**  The canonical cycles of the copy give an orientation of
the other part of the library and are carried to a graded basis with Poincaré dual halves. -/
theorem exists_selfDualBasis_copy {oN : Canon.ManifoldOrientation (𝓡 3) N}
    {o : Manifold.Orientation (𝓡 3) M} (e : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    (he : Canon.IsOrientationPreserving oN o.toOther e) :
    ∃ (k : ℕ → ℕ) (_ : ∀ i, 3 < i → k i = 0)
      (g : ∀ i, Basis (Fin (k i)) ℝ ((Canon.singularChainsOver ℝ N).homology i))
      (hsum : ∑ i : Fin (3 + 1), k i = Module.finrank ℝ (Canon.TotalRealHomology N))
      (B : Basis (Fin (Module.finrank ℝ (Canon.TotalRealHomology N))) ℝ
        (Canon.TotalRealHomology N)),
      Canon.IsCanonicalHomologyOrientation oN B.orientation ∧
      (∀ (i : Fin (3 + 1)) (j : Fin (k i)), B (finCongr hsum (finSigmaFinEquiv ⟨i, j⟩)) =
        DirectSum.of (fun n => ((Canon.singularChainsOver ℝ N).homology n : Type)) i (g i j)) ∧
      Manifold.IsCanonicalHomologyOrientation.IsSelfDualBasis o
        fun i => (g i).map (homologyCopy ℝ e.toHomeomorph i) := by
  classical
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have := Canon.addGroup_fg_singularHomology_one
    (Canon.hasConvexNhds_of_modelWithCorners (𝓡 3) (M := N))
  obtain ⟨c, hc⟩ := Canon.exists_isFundamentalCycle (m := 2) oN
  obtain ⟨r, h, f, hf, hh, hspan⟩ := Canon.exists_dualCocycles (X := N)
  obtain ⟨x₀⟩ := (ConnectedSpace.toNonempty : Nonempty N)
  have hp : Function.Bijective fun _ : Fin 1 => ConnectedComponents.mk x₀ :=
    ⟨fun i j _ => Subsingleton.elim i j, fun q => ⟨0, Subsingleton.elim _ q⟩⟩
  obtain ⟨hN, B, hB⟩ := Canon.exists_basis_dualCycleList hp hc hf hh hspan
  let k : ℕ → ℕ := fun i =>
    if i = 0 then 1 else if i = 1 then r else if i = 2 then r else if i = 3 then 1 else 0
  have hk : ∀ i, 3 < i → k i = 0 := fun i hi => by
    simp [k, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega]
  have hsum : ∑ i : Fin (3 + 1), k i = Module.finrank ℝ (Canon.TotalRealHomology N) := by
    rw [Fin.sum_univ_eq_sum_range k (3 + 1)]
    simp [k, Finset.sum_range_succ]
    omega
  obtain ⟨ε, hε, hε'⟩ := Canon.exists_degreeListing hk hsum
  have hpart : Canon.chainPart (Set.univ : Set N) 3 c = c := by
    refine DFunLike.congr_fun (Canon.singularChains_addHom_ext
      (f := Canon.chainPart (Set.univ : Set N) 3) (g := AddMonoidHom.id _) fun σ => ?_) c
    simp [Canon.chainPart]
  -- the cycles behind the listed vectors
  have key : ∀ (i : ℕ) (w : Canon.singularChains N i) (a : Fin (Module.finrank ℝ
      (Canon.TotalRealHomology N))), Canon.IsRealClassOf ⟨i, w⟩ (B a) →
      ∃ z : (Canon.singularChainsOver ℝ N).cycles i,
        ((Canon.singularChainsOver ℝ N).iCycles i).hom z = Canon.coeffChain ℝ i w ∧
        B a = DirectSum.of (fun n => ((Canon.singularChainsOver ℝ N).homology n : Type)) i
          (((Canon.singularChainsOver ℝ N).homologyπ i).hom z) := fun i w a ha => ha
  have hpos : ∀ (a : Fin (1 + r + r + 1)) (i : ℕ) (j : Fin (k i)),
      (a : ℕ) = ∑ l ∈ Finset.range i, k l + j → finCongr hN a = ε ⟨i, j⟩ := fun a i j ha =>
    Fin.ext (by rw [hε, finCongr_apply, Fin.val_cast, ha])
  have h0 : ∀ j : Fin (k 0), Canon.IsRealClassOf ⟨0, Canon.Hurewicz.pointChain x₀⟩
      (B (ε ⟨0, j⟩)) := fun j => by
    have h := hB (Fin.castAdd 1 (Fin.castAdd r (Fin.castAdd r (0 : Fin 1))))
    rw [hpos _ 0 j (by have := j.2; simp [k] at this; simp)] at h
    simpa [Canon.dualCycleList] using h
  have h1 : ∀ j : Fin (k 1), Canon.IsRealClassOf ⟨1, h j⟩ (B (ε ⟨1, j⟩)) := fun j => by
    have h' := hB (Fin.castAdd 1 (Fin.castAdd r (Fin.natAdd 1 (j : Fin r))))
    rw [hpos _ 1 j (by simp [k])] at h'
    simpa [Canon.dualCycleList] using h'
  have h2 : ∀ j : Fin (k 2), Canon.IsRealClassOf ⟨2, Canon.capOne (f j) 2 c⟩ (B (ε ⟨2, j⟩)) :=
    fun j => by
    have h' := hB (Fin.castAdd 1 (Fin.natAdd (1 + r) (j : Fin r)))
    rw [hpos _ 2 j (by simp [k, Finset.sum_range_succ])] at h'
    simpa [Canon.dualCycleList] using h'
  have h3 : ∀ j : Fin (k 3), Canon.IsRealClassOf ⟨3, c⟩ (B (ε ⟨3, j⟩)) := fun j => by
    have h' := hB (Fin.natAdd (1 + r + r) (0 : Fin 1))
    rw [hpos _ 3 j (by
      have := j.2; simp [k] at this; simp [k, Finset.sum_range_succ])] at h'
    simpa [Canon.dualCycleList, PreconnectedSpace.connectedComponent_eq_univ, hpart] using h'
  choose z0 hz0 hv0 using fun j => key 0 _ _ (h0 j)
  choose z1 hz1 hv1 using fun j => key 1 _ _ (h1 j)
  choose z2 hz2 hv2 using fun j => key 2 _ _ (h2 j)
  choose z3 hz3 hv3 using fun j => key 3 _ _ (h3 j)
  let v : ∀ i, Fin (k i) → ((Canon.singularChainsOver ℝ N).homology i : Type)
    | 0, j => ((Canon.singularChainsOver ℝ N).homologyπ 0).hom (z0 j)
    | 1, j => ((Canon.singularChainsOver ℝ N).homologyπ 1).hom (z1 j)
    | 2, j => ((Canon.singularChainsOver ℝ N).homologyπ 2).hom (z2 j)
    | 3, j => ((Canon.singularChainsOver ℝ N).homologyπ 3).hom (z3 j)
    | i + 4, j => (Fin.cast (hk (i + 4) (by omega)) j).elim0
  have hv : ∀ i j, B (ε ⟨i, j⟩) =
      DirectSum.of (fun n => ((Canon.singularChainsOver ℝ N).homology n : Type)) i (v i j)
    | 0, j => hv0 j
    | 1, j => hv1 j
    | 2, j => hv2 j
    | 3, j => hv3 j
    | i + 4, j => (Fin.cast (hk (i + 4) (by omega)) j).elim0
  obtain ⟨g, hg⟩ := Canon.exists_gradedBasis B ε v hv
  have hgM : ∀ i j, (g i).map (homologyCopy ℝ e.toHomeomorph i) j =
      homologyCopy ℝ e.toHomeomorph i (v i j) := fun i j =>
    congrArg (homologyCopy ℝ e.toHomeomorph i) (hg i j)
  refine ⟨k, hk, g, hsum, B,
    ⟨1, fun _ => x₀, c, r, h, f, hN, B, hp, hc, hf, rfl, hB⟩, fun i j => ?_, ?_⟩
  · exact (congrArg B (hε' i j).symm).trans ((hv i j).trans (congrArg _ (hg i j).symm))
  -- duality of the carried halves
  have hμ := Manifold.IsFundamentalCycle.of_copy e he hc
  have hμ0 : singularChainBoundary M 3 (singularChainMapHomeomorph e.toHomeomorph 3
      ((otherChainEquiv N 3).symm c)) = 0 := by
    have hc0 : Canon.singularBoundary N 2 c = 0 := hc.isSingularCycle
    rw [singularChainBoundary_mapHomeomorph]
    show singularChainMapHomeomorph e.toHomeomorph 2
      (singularChainBoundary N (2 + 1) ((otherChainEquiv N 3).symm c)) = 0
    rw [← otherChainEquiv_symm_boundary, hc0, map_zero, map_zero]
  refine ⟨rfl, rfl, ⟨_, fun _ => constCocycle M 1, hμ, fun j => ?_, fun i j => ?_⟩,
    ⟨_, fun j => ⟨copyCochain e.toHomeomorph (f j),
      copyCochain_mem_singularCocycles e.toHomeomorph (hf.1 j)⟩, hμ, fun j => ?_, fun i j => ?_⟩⟩
  · have hcyc : IsCycle ℝ (singularChainComplexB ℝ M) 3 (singularChainToReal M 3
        (singularChainMapHomeomorph e.toHomeomorph 3 ((otherChainEquiv N 3).symm c))) := by
      rw [singularChainToReal_mapHomeomorph]
      exact isCycle_intPush _ (hz3 j)
    obtain ⟨d, hd, hd'⟩ := exists_cycles_eval_eq_cup_of_const (μ := singularChainMapHomeomorph
      e.toHomeomorph 3 ((otherChainEquiv N 3).symm c)) hcyc
      (constCocycle M 1 : singularCochain M ℝ 0) 1 fun _ => rfl
    refine ⟨d, hd.trans ?_, hd'⟩
    rw [one_smul, singularChainToReal_mapHomeomorph]
    exact (homologyCopy_homologyπ_coeffChain _ (hz3 _)).symm.trans (hgM 3 _).symm
  · have : Subsingleton (Fin (k 0)) := ⟨fun a b => Fin.ext (by
      have := a.2; have := b.2; simp only [k, if_pos] at *; omega)⟩
    rw [if_pos (Subsingleton.elim i j)]
    refine (congrArg _ (hgM 0 i)).trans ((kronecker_homologyCopy _ (hz0 i) _).trans ?_)
    exact Canon.evalChain_toChain _ _
  · exact (congrArg (Manifold.IsCanonicalHomologyOrientation.IsCapClass _ _) (hgM 2 _)).mpr
      (isCapClass_homologyCopy_capOne _ _ hμ0 (hz2 _))
  · refine (congrArg _ (hgM 1 i)).trans ((kronecker_homologyCopy _ (hz1 i) _).trans ?_)
    simp only [copyCochain_ofMap]
    rw [Canon.evalChain_intCast, hf.2]
    split_ifs <;> simp

end AlgebraicTopology

namespace Manifold.IsCanonicalHomologyOrientation

open AlgebraicTopology

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  [ConnectedSpace N]

/-- **The canonical orientation across a copy.**  There is a canonical homology orientation of
the copy such that every basis of that orientation, read in the manifold degree by degree,
determines the canonical homology orientation of the manifold. -/
theorem exists_isCanonical_copy {oN : Canon.ManifoldOrientation (𝓡 3) N}
    {o : Manifold.Orientation (𝓡 3) M} {ωM : AlgebraicTopology.HomologyOrientation M}
    (hωM : Manifold.IsCanonicalHomologyOrientation o ωM) (e : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    (he : Canon.IsOrientationPreserving oN o.toOther e) :
    ∃ η : Canon.HomologyOrientation N, Canon.IsCanonicalHomologyOrientation oN η ∧
      ∀ (m : ℕ) (k : ℕ → ℕ), (∀ i, m < i → k i = 0) →
      ∀ (hS : ∀ i, Basis (Fin (k i)) ℝ ((singularChainComplexB ℝ M).homology i))
        (hN : ∑ i : Fin (m + 1), k i = Module.finrank ℝ (Canon.TotalRealHomology N))
        (b : Basis (Fin (Module.finrank ℝ (Canon.TotalRealHomology N))) ℝ
          (Canon.TotalRealHomology N)),
        b.orientation = η →
        (∀ (i : Fin (m + 1)) (j : Fin (k i)), b (finCongr hN (finSigmaFinEquiv ⟨i, j⟩)) =
          DirectSum.of (fun n => ((Canon.singularChainsOver ℝ N).homology n : Type)) i
            ((homologyCopy ℝ e.toHomeomorph i).symm (hS i j))) →
        ωM.IsPositive hS := by
  classical
  obtain ⟨k₀, hk₀, g, hsum₀, B, hη, hB, hdual⟩ := exists_selfDualBasis_copy e he
  refine ⟨B.orientation, hη, fun m k hk hS hN b hbo hb => ?_⟩
  have hpos := hωM.2.2.2.2 _ _ hdual
  obtain rfl : k = k₀ := HomologyOrientation.card_eq_of_bases hS
    fun i => (g i).map (homologyCopy ℝ e.toHomeomorph i)
  obtain ⟨ε, hε, hε'⟩ := Canon.exists_degreeListing hk hN
  obtain ⟨ε₀, hε₀, hε₀'⟩ := Canon.exists_degreeListing hk₀ hsum₀
  have hεε : ε = ε₀ := Equiv.ext fun ⟨i, j⟩ => Fin.ext ((hε i j).trans (hε₀ i j).symm)
  let L : Canon.TotalRealHomology N ≃ₗ[ℝ] ⨁ i, ((singularChainComplexB ℝ M).homology i : Type u) :=
    DFinsupp.mapRange.linearEquiv fun i => homologyCopy ℝ e.toHomeomorph i
  have hL : ∀ i (x : ((Canon.singularChainsOver ℝ N).homology i : Type)),
      L (DirectSum.of (fun n => ((Canon.singularChainsOver ℝ N).homology n : Type)) i x) =
        DirectSum.of (fun n => ((singularChainComplexB ℝ M).homology n : Type u)) i
          (homologyCopy ℝ e.toHomeomorph i x) := fun i x =>
    DFinsupp.mapRange_single (hf := fun i => map_zero (homologyCopy ℝ e.toHomeomorph i))
  refine HomologyOrientation.IsPositive.of_orientation_eq hpos ε B b L (fun i j => ?_)
    (fun i j => ?_) hbo.symm
  · have hi : i < 3 + 1 := by
      by_contra hcon
      exact (Fin.cast (hk₀ i (by omega)) j).elim0
    rw [hεε]
    refine (congrArg (fun a => L (B a)) (hε₀' ⟨i, hi⟩ j)).trans ?_
    rw [hB ⟨i, hi⟩ j, hL]
    rfl
  · have hi : i < m + 1 := by
      by_contra hcon
      exact (Fin.cast (hk i (by omega)) j).elim0
    refine (congrArg (fun a => L (b a)) (hε' ⟨i, hi⟩ j)).trans ?_
    rw [hb ⟨i, hi⟩ j, hL, LinearEquiv.apply_symm_apply]
    rfl

end Manifold.IsCanonicalHomologyOrientation
