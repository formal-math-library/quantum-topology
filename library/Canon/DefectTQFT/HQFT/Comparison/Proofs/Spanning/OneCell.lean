/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.JoinOriented
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.Manifold.RealFundamentalClass
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedCells

/-!
# Systems of one tetrahedron

A homeomorphism of the tetrahedron onto a manifold that carries its sides onto the boundary is a
glued system of one tetrahedron, with the four sides free.  The homeomorphism need not be smooth
anywhere: near an inner point the tetrahedron generates the local homology, so it is a local cycle
of either orientation with one of the two signs, and this sign orients the system.

## Main definitions

* `FieldTheoryResults.RimSystem.oneCell`: the system.

## Main results

* `FieldTheoryResults.RimSystem.exists_isOriented_oneCell`: one of its signs is oriented.
-/

open Function Set AlgebraicTopology Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.RimSystem

open DefectTQFT DefectTQFT.TetraSystem

variable {W : Type} [TopologicalSpace W] {B : Set W} (e : stdSimplex ℝ (Fin 4) ≃ₜ W)
  (hB : ∀ y : stdSimplex ℝ (Fin 4), e y ∈ B ↔ ∃ j, y j = 0)

/-- The system of one tetrahedron of either sign. -/
def oneCell (pos : Bool) : TetraSystem W B where
  card := 1
  cell _ := ⟨e, e.continuous⟩
  positive _ := pos
  mate _ := none
  mate_symm := by simp
  mate_ne := by simp
  cell_face := by simp
  direction := by simp
  cell_injective t t' y y' _ h := Or.inl ⟨Subsingleton.elim t t', e.injective h⟩
  cell_surjective p := ⟨0, e.symm p, e.apply_symm_apply p⟩
  mem_boundary _ y _ := (hB y).trans (exists_congr fun _ => (and_iff_left rfl).symm)

/-- The system of one tetrahedron is glued. -/
theorem isGlued_oneCell (pos : Bool) : (oneCell e hB pos).IsGlued := fun p p' h => by
  obtain rfl : p = p' := Prod.ext (Fin.ext (by
    have h₁ : (p.1 : ℕ) < 1 := p.1.isLt
    have h₂ : (p'.1 : ℕ) < 1 := p'.1.isLt
    omega)) (e.injective h)
  exact Relation.EqvGen.refl p

/-- All sides of the tetrahedron are free. -/
theorem freeFaces_oneCell (pos : Bool) :
    Orbifold.freeFaces (oneCell e hB pos) =
      range fun j : Fin 4 => fun q => e (stdSimplex.map j.succAbove q) := by
  ext f
  simp only [Orbifold.freeFaces, mem_image, mem_range]
  exact ⟨fun ⟨a, _, h⟩ => ⟨a.2, h⟩, fun ⟨j, h⟩ => ⟨((0 : Fin 1), j), rfl, h⟩⟩

/-- **One of the two signs orients the tetrahedron.** -/
theorem exists_isOriented_oneCell [ChartedSpace (EuclideanHalfSpace 3) W]
    [IsManifold (𝓡∂ 3) ∞ W] [T2Space W] (o : Manifold.Orientation (𝓡∂ 3) W)
    (hbd : B = (𝓡∂ 3).boundary W) : ∃ pos, (oneCell e hB pos).IsOriented o := by
  obtain ⟨b, hb, hloc⟩ := exists_stdSimplex_point_forall_homologousRel.{0} 2
  set σ : C(stdSimplex ℝ (Fin 4), W) := ⟨e, e.continuous⟩
  obtain ⟨-, hgen⟩ := hloc σ e.isEmbedding
    (by rw [show range σ = univ from e.surjective.range_eq]; exact Filter.univ_mem)
  have hinner : (𝓡∂ 3).interior W = e '' {y | ∀ i, 0 < y i} := by
    ext p
    obtain ⟨y, rfl⟩ := e.surjective p
    rw [e.injective.mem_set_image, ← (𝓡∂ 3).compl_boundary, mem_compl_iff, ← hbd, hB, not_exists]
    exact forall_congr' fun i =>
      ⟨fun h => (stdSimplex.zero_le y i).lt_of_ne (Ne.symm h), fun h => h.ne'⟩
  have hx : (𝓡∂ 3).IsInteriorPoint (e b) := by
    show e b ∈ (𝓡∂ 3).interior W
    exact hinner ▸ mem_image_of_mem e hb
  obtain ⟨N, hN, -, -, ⟨z₀, hz₀b, hz₀⟩, -⟩ := Manifold.exists_nhds_isLocalCycleAt o
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) hx Filter.univ_mem
  have hz₀x : Manifold.IsLocalCycleAt o z₀ (e b) := hz₀ _ (mem_of_mem_nhds hN)
  obtain ⟨m, hm⟩ := hgen z₀
    (singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 (mem_of_mem_nhds hN)))
      _ hz₀b)
  have hchain : ∀ pos, (oneCell e hB pos).chain =
      Finsupp.single (SingularSimplex.ofMap σ) (if pos then (-1 : ℤ) else 1) := fun pos =>
    Fin.sum_univ_one _
  have hσb : singularChainBoundary W 3 (Finsupp.single (SingularSimplex.ofMap σ) (1 : ℤ)) ∈
      singularChainsIn W {e b}ᶜ 2 := by
    refine singularChainsIn_mono (S := B) (fun p hp => ?_) 2 ?_
    · rintro rfl
      obtain ⟨i, hi⟩ := (hB b).1 hp
      exact (hb i).ne' hi
    · have h := (oneCell e hB false).boundary_chain_mem
        (hbd ▸ (𝓡∂ 3).isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0))
      rwa [hchain] at h
  obtain ⟨n, hn⟩ :=
    hz₀x.exists_homologousRel_zsmul (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) hx hσb
  have hnm : n * m = 1 := by
    have h₁ := hm.zsmul n
    rw [Finsupp.smul_single, smul_eq_mul] at h₁
    have h₂ := (hn.symm.trans h₁).sub_zero
    rw [← Finsupp.single_sub] at h₂
    exact sub_eq_zero.1 ((hloc σ e.isEmbedding
      (by rw [show range σ = univ from e.surjective.range_eq]; exact Filter.univ_mem)).1 _ h₂)
  have hsign : (if decide (m = -1) then (-1 : ℤ) else 1) = m := by
    rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one_right n hnm) with rfl | rfl <;> simp
  refine ⟨decide (m = -1), isOriented_of_isLocalCycleAt hbd ?_ (x := e b) hx ?_⟩
  · rw [hinner]
    refine IsPreconnected.image ?_ e e.continuous.continuousOn
    rw [← (Topology.IsInducing.subtypeVal).isPreconnected_image]
    refine Convex.isPreconnected ?_
    rw [show Subtype.val '' {y : stdSimplex ℝ (Fin 4) | ∀ i, 0 < y i} =
      stdSimplex ℝ (Fin 4) ∩ ⋂ i, {v : Fin 4 → ℝ | 0 < v i} from ?_]
    · exact (convex_stdSimplex ℝ (Fin 4)).inter
        (convex_iInter fun i => convex_halfSpace_gt (LinearMap.proj i).isLinear 0)
    · ext v
      simp only [mem_image, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      exact ⟨fun ⟨y, hy, h⟩ => h ▸ ⟨y.2, hy⟩, fun ⟨hv, h⟩ => ⟨⟨v, hv⟩, h, rfl⟩⟩
  · rw [hchain, hsign]
    exact hz₀x.of_homologousRel hm

end FieldTheoryResults.RimSystem

end
