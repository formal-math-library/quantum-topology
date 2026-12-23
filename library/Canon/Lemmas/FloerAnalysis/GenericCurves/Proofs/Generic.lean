/-
For a generic motion of the circles of a diagram all discs are regular.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.Proofs.MovedCokernel
import Canon.Lemmas.FloerAnalysis.GenericCurves.Proofs.NullSingular
import Canon.Lemmas.FloerAnalysis.GenericCurves.Residual

/-!
# Regular discs for a generic motion

The parameters of a moving family with finitely many non-zero coefficients are dense.  Near each of
them finitely many directions make the singular parameters null.  So for a generic parameter all
discs of the moved structure that are not constant are regular.

## Main result

* `FloerAnalysis.GenericCurves.IsMovingFamily.eventually_isRegularDisc`
-/

open Set Metric Filter HeegaardFloer FarFloer FloerAnalysis.TR FarFloer.Based.TR
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.GenericCurves

/-- The square summable sequences with finitely many non-zero terms are dense. -/
theorem dense_setOf_finite {ι : Type*} :
    Dense {c : lp (fun _ : ι => ℝ) 2 | {i | c i ≠ 0}.Finite} := by
  classical
  intro c
  refine mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top c) (.of_forall fun s => ?_)
  refine s.finite_toSet.subset fun i hi => ?_
  by_contra his
  refine hi ?_
  rw [lp.coeFn_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun j hj => lp.single_apply_ne 2 j _ fun h => his (h ▸ hj)

variable {D : Based.BasedDiagram} {A : Based.AnalyticData D} {n : ℕ}
  {a b : Fin n → Circle → D.Surface} {φ : OpenPartialHomeomorph D.Surface ℂ}
  {w : crossings a b × ℤˣ × ℕ → ℝ} {Λ : ℂ → Parameters a b →L[ℝ] ℂ} {U : Set (Parameters a b)}
  {Θ : Parameters a b → SymmetricProductSpace D.Surface D.d
    ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace D.Surface D.d}
  {G : Parameters a b → A.PathsOf}

/-- **For a generic parameter** all discs that are not constant are regular. -/
theorem IsMovingFamily.eventually_isRegularDisc (H : IsMovingFamily A φ Λ U Θ G)
    (hΛ : IsMotionSum a b φ w Λ) (hφ : IsFlat a b φ) (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hDa : ∀ i, D.lower i ∈ range a)
    (hDb : ∀ i, D.upper i ∈ range b) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) :
    ∀ᶠ c in residual (Parameters a b), c ∈ U → ∀ (x y : D.Generator)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      Based.TR.IsDisc A (G c) x y u → (∃ z z', u z ≠ u z') →
        IsRegularDisc p (G c).1 (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 u := by
  classical
  obtain ⟨N, emb, T⟩ := A.exists_isStripTarget
  have := Based.compactSpace_symmetricProduct D
  have := Based.secondCountableTopology_diskMaps D
  have hsmooth := hasSmoothDiscs A
  have hG : ContinuousOn G U := Topology.IsInducing.subtypeVal.continuousOn_iff.2
    (continuousOn_smoothFamily H.isOpen H.contDiffOn_coefficients)
  have hq : ((2, 0) : ℝ × ℝ) ∉ strip := fun h => absurd h.1.2 (by norm_num)
  have hcl : IsClosed strip := isClosed_Icc.prod isClosed_univ
  have hgen := eventually_forall_regular_of_dense H.isOpen dense_setOf_finite hG
    (isSeqCompactFamily_diagramPiece (A := A) T)
    (isRegularityOpen_diagramPiece hp hp' (A.hasDiscIndex hp hp') (fun J x y => hsmooth x y J) emb)
    (fun i : crossings a b × ℤˣ × ℕ => (lp.single 2 i (1 : ℝ) : Parameters a b))
    fun k c hc u hu => by
      refine exists_finset_isNullSingularAt_of_cokernel hp hp' H.isOpen H.contDiffOn_coefficients
        (fun i => (lp.single 2 i (1 : ℝ) : Parameters a b)) hc.2 k hu ?_
      intro x y hd Φ Ψ V W ρ R hΦ ξ hξ l hl hl'
      refine H.eq_zero_of_cokernel hΛ hφ ha hb hDa hDb hp hp' hc.2 hc.1 hd hΦ hξ (.inl hq)
        (fun η _ => hl η) fun i => ⟨0, ?_, hl' i⟩
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hcl.isOpen_compl.mem_nhds hq)] with q h h'
      exact absurd h h'
  filter_upwards [hgen] with c hc hcU x y u hu hne
  obtain ⟨hsm, hends⟩ := hsmooth x y (G c) u hu
  obtain ⟨k, hk⟩ :=
    exists_mem_diagramPiece T.contMDiff T.isClosedEmbedding.injective hu hsm hends hne
  obtain ⟨x', y', hu', hr⟩ := hc hcU k u hk
  obtain ⟨rfl, rfl⟩ := hu.generators_eq hu'
  exact hr

end FloerAnalysis.GenericCurves
