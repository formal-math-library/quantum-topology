/-
Level parts of networks are framed upwards without changing the figures.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Reframed
import Canon.DefectTQFT.Proofs.FRS.NormalForm.SliceMove
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.Level

/-!
# Level parts framed upwards

The framings of a level part are moved inside their classes to the upward vector over a closed set
inside it.  The figures do not change, so the fillings which carry the network carry the new one.

## Main results

* `DefectTQFT.FRS.Network.IsLevelIn.exists_upright`: the new framings.
-/

open CategoryTheory Set
open RibbonGraphB (level)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}
  {U K : Set X.carrier}

/-- The upward field along a ribbon is continuous. -/
theorem continuousOn_upright (r : Fin N.graph.ribbons) :
    ContinuousOn (fun s => (⟨N.strand r s, ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))⟩ :
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ))) (Icc 0 1) := by
  have hc := (N.strand_contMDiffOn r).continuousOn
  have h1 : ContinuousOn (fun s : ℝ => (⟨(N.strand r s).1, 0⟩ :
      TangentBundle (𝓡∂ 2) X.carrier)) (Icc 0 1) :=
    (Bundle.contMDiff_zeroSection ℝ (fun x : X.carrier => TangentSpace (𝓡∂ 2) x)
      (F := EuclideanSpace ℝ (Fin 2)) (IB := 𝓡∂ 2) (n := ∞)).continuous.comp_continuousOn hc.fst
  have h2 : ContinuousOn (fun s : ℝ => (⟨(N.strand r s).2, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ))
      (Icc 0 1) :=
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp_continuousOn
      (hc.snd.prodMk continuousOn_const) :)
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡∂ 2) (M := X.carrier)
    (I' := 𝓘(ℝ, ℝ)) (M' := ℝ) (n := ∞)).continuous.comp_continuousOn (h1.prodMk h2)

/-- **Level parts framed upwards**, over a closed set inside: the figures are the same. -/
theorem IsLevelIn.exists_upright (hN : N.IsLevelIn U) (hU : IsOpen U) (hK : IsClosed K)
    (hKU : K ⊆ U) :
    ∃ ν hcont hind hend, (∀ h, (N.reframed ν hcont hind hend).strandFigure h = N.strandFigure h) ∧
      ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.framing r s = (0, 1) ∨ (N.strand r s).1 ∈ K) →
        (ν r s : EuclideanSpace ℝ (Fin 2) × ℝ) = (0, 1) := by
  classical
  obtain ⟨φ, hφ0, hφ1, hφI⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl hK
    (disjoint_left.2 fun x hx hxK => hx (hKU hxK))
  let up : EuclideanSpace ℝ (Fin 2) × ℝ := (0, 1)
  let ν : Fin N.graph.ribbons → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun r s =>
    (1 - φ (N.strand r s).1) • (N.framing r s : EuclideanSpace ℝ (Fin 2) × ℝ) +
      φ (N.strand r s).1 • up
  have hclass : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∃ β γ : ℝ, 0 < β ∧
      ν r s = β • (N.framing r s : EuclideanSpace ℝ (Fin 2) × ℝ) +
        γ • (curveVelocity (N.strand r) s : EuclideanSpace ℝ (Fin 2) × ℝ) := by
    intro r s hs
    obtain ⟨h0, h1⟩ := hφI (N.strand r s).1
    by_cases hz : φ (N.strand r s).1 = 0
    · exact ⟨1, 0, one_pos, by simp [ν, hz]⟩
    obtain ⟨β, γ, hβ, hf⟩ := hN.framing r s hs (by_contra fun hx => hz (hφ0 hx))
    have hf' : (N.framing r s : EuclideanSpace ℝ (Fin 2) × ℝ) = β • up +
      γ • (curveVelocity (N.strand r) s : EuclideanSpace ℝ (Fin 2) × ℝ) := hf
    refine ⟨(1 - φ (N.strand r s).1) + φ (N.strand r s).1 / β, -(φ (N.strand r s).1 * γ / β),
      add_pos_of_nonneg_of_pos (sub_nonneg.2 h1) (div_pos (h0.lt_of_ne' hz) hβ), ?_⟩
    simp only [ν, hf']
    match_scalars <;> field_simp
    ring
  have hcont : ∀ r, ContinuousOn (fun s => (⟨N.strand r s, ν r s⟩ :
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ))) (Icc 0 1) := by
    intro r s hs
    obtain ⟨hb, ht⟩ := (FiberBundle.continuousWithinAt_totalSpace
      (EuclideanSpace ℝ (Fin 2) × ℝ) _).1 (N.framing_continuousOn r s hs)
    obtain ⟨-, hu⟩ := (FiberBundle.continuousWithinAt_totalSpace
      (EuclideanSpace ℝ (Fin 2) × ℝ) _).1 (N.continuousOn_upright r s hs)
    refine (FiberBundle.continuousWithinAt_totalSpace (EuclideanSpace ℝ (Fin 2) × ℝ) _).2 ⟨hb, ?_⟩
    set e := trivializationAt (EuclideanSpace ℝ (Fin 2) × ℝ)
      (TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) (N.strand r s) with he
    have hφc : ContinuousWithinAt (fun t => φ (N.strand r t).1) (Icc 0 1) s :=
      φ.continuous.continuousAt.comp_continuousWithinAt hb.fst
    refine ((((continuousWithinAt_const (b := (1 : ℝ))).sub hφc).smul ht).add
      (hφc.smul hu)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hb.preimage_mem_nhdsWithin
        (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _))] with t ht'
      exact ((e.linear ℝ ht').map_add _ _).trans
        (congrArg₂ (· + ·) ((e.linear ℝ ht').map_smul _ _) ((e.linear ℝ ht').map_smul _ _))
    · have hl := e.linear ℝ (mem_baseSet_trivializationAt _ _ (N.strand r s))
      exact (hl.map_add _ _).trans (congrArg₂ (· + ·) (hl.map_smul _ _) (hl.map_smul _ _))
  have hind : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![curveVelocity (N.strand r) s, ν r s] := by
    intro r s hs
    obtain ⟨β, γ, hβ, e⟩ := hclass r s hs
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (N.framing_independent r s hs) (a + b * γ)
      (b * β) (by
        refine Eq.trans ?_ hab
        rw [show ν r s = _ from e]
        module)
    obtain rfl := (mul_eq_zero.1 h2).resolve_right hβ.ne'
    exact ⟨by simpa using h1, rfl⟩
  have hone : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.framing r s = (0, 1) ∨ (N.strand r s).1 ∈ K) →
      ν r s = (0, 1) := by
    intro r s hs hor
    rcases hor with h | h
    · simp only [ν, up, show (N.framing r s : EuclideanSpace ℝ (Fin 2) × ℝ) = (0, 1) from h]
      module
    · simp [ν, up, show φ (N.strand r s).1 = 1 from hφ1 h]
  have hend : ∀ r e, ¬ N.graph.IsFree (r, e) → ν r (level e) = (0, 1) := by
    intro r e hf
    refine hone r _ (by cases e <;> simp [level]) (Or.inl ?_)
    simp only [RibbonGraphB.IsFree, N.annular_eq, true_and, not_forall, not_not] at hf
    obtain ⟨c, top, hb⟩ := hf
    exact N.framing_of_mem_legs hb
  refine ⟨ν, hcont, hind, hend, fun h => Set.ext fun z => ?_, hone⟩
  constructor
  · rintro ⟨r, s, hs, hlt, a, ha, b, hb, c, rfl⟩
    obtain ⟨β, γ, hβ, e⟩ := hclass r s hs
    refine ⟨r, s, hs, hlt, a, ha, b * β, mul_pos hb hβ, b * γ + c, ?_⟩
    refine figurePoint_ext rfl rfl ?_
    show b • ν r s + c • (curveVelocity (N.strand r) s : EuclideanSpace ℝ (Fin 2) × ℝ) =
      (b * β) • N.framing r s + (b * γ + c) • curveVelocity (N.strand r) s
    rw [e]
    module
  · rintro ⟨r, s, hs, hlt, a, ha, b, hb, c, rfl⟩
    obtain ⟨β, γ, hβ, e⟩ := hclass r s hs
    refine ⟨r, s, hs, hlt, a, ha, b / β, div_pos hb hβ, c - b / β * γ, ?_⟩
    refine figurePoint_ext rfl rfl ?_
    show b • N.framing r s + c • curveVelocity (N.strand r) s =
      (b / β) • ν r s + (c - b / β * γ) • (curveVelocity (N.strand r) s :
        EuclideanSpace ℝ (Fin 2) × ℝ)
    rw [e]
    match_scalars <;> field_simp
    ring

end DefectTQFT.FRS.Network

end
