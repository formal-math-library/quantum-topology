/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.SystemValue
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.ClosedStateSum
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.SystemMoves
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.SystemSingular
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.SystemTriangulation
import Canon.Lemmas.HQFT.StateSum.PatternIdentities

/-!
# The closed state sum on glued systems

Any glued oriented system in a closed cobordism has the state sum of a triangulation, with the
degrees of paths at its vertices, and so the value of the state sum theory.

## Main results

* `DefectTQFT.SurgeryHQFT.stateSumValue_eq_systemSum`: the value.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum
open scoped Manifold ContDiff

universe w w' v' v₁ u₁

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {X : Type v'} [TopologicalSpace X] {x : X}
  {φ : FundamentalGroup.Concat X x ≃* G} {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (hγ : γ.IsGFusion k) {n : G → ℕ} {S : ∀ a, Fin (n a) → C}
  (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))

/-- A signed fundamental cycle of a closed cobordism orients its triangulation. -/
theorem exists_orientation_of_isFundamentalCycle {W : XCobordism.{0} X x 2} [IsEmpty W.xBase₀.M]
    [IsEmpty W.xBase₁.M] (U : TriangulationB W.W) {ε : U.Simplex 3 → ℤˣ}
    (hε : Manifold.IsFundamentalCycle W.orientation.toOrientation (U.signedChain ε)) :
    ∃ oT : U.Orientation 3, oT.sign = ε := by
  classical
  have hz : AlgebraicTopology.singularChainBoundary W.W 3 (U.signedChain ε) = 0 := by
    refine AlgebraicTopology.eq_zero_of_mem_singularChainsIn_of_disjoint ?_ hε.2.1 hε.2.1
    rw [boundary_eq_empty W]
    exact Set.empty_disjoint _
  refine ⟨⟨ε, fun t ht => ?_⟩, rfl⟩
  rw [finsum_eq_sum_of_fintype]
  by_cases h3 : t.card = 3
  · rw [TriangulationB.singularChainBoundary_signedChain] at hz
    have h := DFunLike.congr_fun hz (TriangulationB.Simplex.toSSet (⟨t, ht, h3⟩ : U.Simplex 2))
    rwa [Finsupp.finsetSum_apply, Finset.sum_eq_single (⟨t, ht, h3⟩ : U.Simplex 2)
      (fun u _ hu => Finsupp.single_eq_of_ne fun e =>
        hu (TriangulationB.Simplex.injective_toSSet e).symm)
      (fun h => absurd (Finset.mem_univ _) h), Finsupp.single_eq_same] at h
  · refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun i _ => if_neg fun e => h3 ?_
    rw [← e]
    exact (Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem s.1 s.2.2 i)).trans
      (congrArg (· - 1) s.2.2)

/-- **The value of a state sum theory on a closed manifold is the state sum of every glued
oriented system**, for the degrees of a map homotopic to the characteristic map in any gauge. -/
theorem stateSumValue_eq_systemSum [Nonempty (Reps.ofFamily hγ n S hS).Label]
    (hdim : ∑ i, _root_.StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2 ≠ 0)
    {H : HQFT.{0} X x 2 k} (hH : IsStateSumTheory (gradedSimples hS) γ φ H)
    (W : WeightedXCobordism X x) (h₀ : IsEmpty W.toXCobordism.xBase₀.M)
    (h₁ : IsEmpty W.toXCobordism.xBase₁.M) (δ : ∀ z, Path x z) (l : W.toXCobordism.W → G)
    {g : C(W.toXCobordism.W, X)} (hg : W.toXCobordism.charMap.Homotopic g)
    {B : Set W.toXCobordism.W} (hB₀ : B = ∅) {T : TetraSystem W.toXCobordism.W B}
    (hT : T.IsGlued) (hor : T.IsOriented W.toXCobordism.orientation.toOrientation) :
    (ExtendedHQFT.ofHQFT H).value W h₀ h₁ =
      systemSum ((mapDegree φ δ g).gauge l) T (Reps.ofFamily hγ n S hS).gp
        (Reps.ofFamily hγ n S hS).gn
        (Reps.ofFamily hγ n S hS).labelsOfDegree
        (fun a b c => Finset.range ((Reps.ofFamily hγ n S hS).rank a b c))
        (Reps.ofFamily hγ n S hS).weight (PivotalCategoryB.categoryDim k (S 1)) := by
  classical
  set R := Reps.ofFamily hγ n S hS
  have : PathConnectedSpace X := ⟨⟨x⟩, fun p q => ⟨(δ p).symm.trans (δ q)⟩⟩
  replace hdim : ∀ (m : ℕ) (I : Fin m → C), γ.IsRepresentativeSimples k 1 I →
      ∑ i, _root_.StateSum.sphericalTrace k (I i) (𝟙 _) ^ 2 ≠ 0 := fun m I hI =>
    sum_sphericalTrace_sq_eq (hS 1) hI ▸ hdim
  obtain ⟨a⟩ := nonempty_mark W.toXCobordism.xBase₀
  obtain ⟨b⟩ := nonempty_mark W.toXCobordism.xBase₁
  obtain ⟨F⟩ := nonempty_filling W.toXCobordism a b
  let c₀ : a.Col φ R := (a.nonempty_unique_col φ R h₀).some.default
  let c₁ : b.Col φ R := (b.nonempty_unique_col φ R h₁).some.default
  refine (hH.closed_value_eq_filling hγ hS h₀ h₁ F c₁ c₀).trans ?_
  obtain ⟨T', N, num, hnum, hT', hor', hsum⟩ := exists_vertexNumbering_systemSum
    W.toXCobordism.orientation.toOrientation ((mapDegree φ δ g).gauge l) hB₀
    (fun a => Finset.univ_nonempty_iff.2 ⟨⟨0, (hS a).nonempty⟩⟩ |>.map) (fun P hP hPsub => R.isPatternIdentity hγ (R.categoryDim_ne_zero hdim) ⟨_, hP⟩
      ⟨0, Finset.mem_compl.2 fun h => by simpa using hPsub h⟩) hT hor
  refine Eq.trans ?_ hsum
  obtain ⟨U, σ, hσ, hcover⟩ := hnum.exists_triangulation hT'
  rw [systemSum_eq_positionalSum hσ _ _ _ _ hT' hcover
    (fun _ _ _ _ _ _ i₀ i₁ i₂ i₃ hh => R.gp_eq_zero_of_rank_le (by simpa using hh))
    (fun _ _ _ _ _ _ i₀ i₁ i₂ i₃ hh => R.gn_eq_zero_of_rank_le (by simpa using hh))]
  set ε : U.Simplex 3 → ℤˣ := fun s => if T'.positive (σ.symm s) then -1 else 1
  have hchain : U.signedChain ε = T'.chain := by
    refine (σ.sum_comp _).symm.trans (Finset.sum_congr rfl fun t _ => ?_)
    simp only [ε, Equiv.symm_apply_apply, TriangulationB.Simplex.toSSet, hσ]
    cases T'.positive t <;> rfl
  have hε : Manifold.IsFundamentalCycle W.toXCobordism.orientation.toOrientation
      (U.signedChain ε) :=
    (congrArg (Manifold.IsFundamentalCycle W.toXCobordism.orientation.toOrientation) hchain).mpr
      hor'
  obtain ⟨γ₀, hγ₀⟩ := exists_paths_gauge_onEdges φ g δ l U
  obtain ⟨Hh⟩ := hg
  let γ' : ∀ u, Path (W.toXCobordism.charMap (U.vertex u)) x := fun u =>
    (Hh.evalAt (U.vertex u)).trans (γ₀ u)
  have hdeg : edgeDegree φ U W.toXCobordism.charMap γ' =
      ((mapDegree φ δ g).gauge l).onEdges U := by
    refine Eq.trans ?_ hγ₀
    funext u w
    exact edgeDegree_trans_paths φ (fun m => Hh.evalAt m)
      (fun _ _ p => Path.Homotopic.map_trans_evalAt Hh p) U γ₀ u w
  have : IsEmpty W.toXCobordism.xBase₀.M := h₀
  have : IsEmpty W.toXCobordism.xBase₁.M := h₁
  have := boundarylessManifold W.toXCobordism
  obtain ⟨oT₀, hoT⟩ := F.exists_orientation
  have hf₀ : Manifold.IsFundamentalCycle W.toXCobordism.orientation.toOrientation
      oT₀.singularChain := by
    rw [← oT₀.signedChain_sign, hoT]
    exact F.isFundamentalCycle
  obtain ⟨oT, hoU⟩ := exists_orientation_of_isFundamentalCycle U hε
  have hf : Manifold.IsFundamentalCycle W.toXCobordism.orientation.toOrientation
      oT.singularChain := by
    rw [← oT.signedChain_sign, hoU]
    exact hε
  have hK : U.complex.toPreAbstractSimplicialComplex.IsSingularManifold :=
    isSingularManifold_of_isGlued hσ hT' (fun a => T'.exists_mate hB₀ a) hcover
  refine Eq.trans (b := R.degreeSum U.complex.toPreAbstractSimplicialComplex
    (U.signedOrderings fun s => -ε s) (((mapDegree φ δ g).gauge l).onEdges U)) ?_ ?_
  · refine Eq.trans (R.degreeSum_eq_of_gauge φ hγ (R.categoryDim_ne_zero hdim)
      W.toXCobordism.orientation.toOrientation oT₀ oT F.isSingularManifold hK hf₀ hf
      W.toXCobordism.charMap F.path γ' (z := F.value φ R c₁ c₀) fun l => by
        rw [hoT]
        exact F.degreeSum_gaugeDeg_eq_value φ R hγ hdim c₁ c₀ l).symm ?_
    rw [hoU, hdeg]
  rw [Reps.degreeSum, ncard_vertices]
  refine congrArg (_ * ·) (congrArg (_root_.StateSum.positionalSum _ _ ∅ · _ _ _)
    (funext fun u => funext fun v => funext fun j => ?_))
  obtain ⟨a, i⟩ := j
  rw [Reps.degreeWeight]
  split_ifs with h h' h'
  · rfl
  · subst h
    exact absurd (Finset.mem_map_of_mem _ (Finset.mem_univ i)) h'
  · obtain ⟨i', -, e⟩ := Finset.mem_map.1 h'
    exact absurd (congrArg Sigma.fst e).symm h
  · rfl

end DefectTQFT.SurgeryHQFT

end
