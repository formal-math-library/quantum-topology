/-
For a generic motion of the circles of a diagram the curves of rigid discs are smooth.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.GenericCurves.Proofs.Generic
import Canon.Lemmas.FloerAnalysis.GenericCurves.Proofs.NullUnclean

/-!
# Clean curves for a generic motion

The discs of index one without constant strands, with a point of the strip and a point of the moved
tuple there, are exhausted by countably many compact families.  That the curve of the disc is smooth
at this point is an open condition, and near the parameters with finitely many non-zero coefficients
it fails for null sets of parameters only.  So it holds for a generic parameter.

## Main definitions

* `FloerAnalysis.GenericCurves.curvePiece`: the compact families.

## Main results

* `FloerAnalysis.GenericCurves.IsMovingFamily.eventually_isCleanAt`
-/

open Set Metric MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients Filter
open Complex.HadamardThreeLines FloerAnalysis.TR FarFloer SymmetricProductSpace
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {D : Based.BasedDiagram}

/-- Whitney discs near a given one have no other Maslov index. -/
theorem eventually_hasMaslovIndex {x y : D.Generator}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyDisk (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 u) :
    ∀ᶠ v in 𝓝 u, IsWhitneyDisk (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 v → ∀ μ,
      HasMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) x.1 y.1 v μ →
      HasMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) x.1 y.1 u μ := by
  have : IsManifold 𝓘(ℂ, Fin D.d → ℂ) 1 (SymmetricProductSpace D.Surface D.d) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨ν, hν, -⟩ := ClassMaslov.exists_maslovIndex_family SymmetricProductSpace.contMDiff_mk
    SymmetricProductSpace.mk_eq_mk_iff (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp)
    D.isCurveFamily_lower D.isCurveFamily_upper (ContinuousMap.HomotopicWith.refl u hu)
  filter_upwards [Based.TR.eventually_class_eq hu] with v hv hv' μ hμ
  rwa [(Based.TR.existsUnique_isMaslovIndex (Quot.mk _ ⟨u, hu⟩)).unique ⟨v, hv', hv hv', hμ⟩
    ⟨u, hu, rfl, hν⟩]

variable {A : Based.AnalyticData D} {n : ℕ}
  {a b : Fin n → Circle → D.Surface} {φ : OpenPartialHomeomorph D.Surface ℂ}
  {w : crossings a b × ℤˣ × ℕ → ℝ} {Λ : ℂ → Parameters a b →L[ℝ] ℂ}
  {U : Set (Parameters a b)}
  {Θ : Parameters a b → SymmetricProductSpace D.Surface D.d
    ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace D.Surface D.d}
  {G : Parameters a b → A.PathsOf} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The discs of index one from `x` to `y` in the piece of level `k` that are in `F`, with a point
of the strip in `K` and a point of the moved tuple there, for parameters in `B`. -/
def curvePiece (e : SymmetricProductSpace D.Surface D.d → W)
    (Θ : Parameters a b → SymmetricProductSpace D.Surface D.d
      ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace D.Surface D.d)
    (G : Parameters a b → A.PathsOf) (x y : D.Generator) (B : Set (Parameters a b)) (K : Set ℂ)
    (F : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) (k : ℕ)
    (c : Parameters a b) :
    Set (C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) × ℂ × D.Surface) :=
  {o | c ∈ B ∧ o.2.1 ∈ K ∧ o.1 ∈ F ∧ o.1 ∈ Based.TR.diagramPiece A e k (G c) ∧
    Based.TR.IsDisc A (G c) x y o.1 ∧
    HasMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) x.1 y.1 o.1 1 ∧
    o.2.2 ∈ points (Θ c (stripForm o.1 (o.2.1.re, o.2.1.im)))}

variable {e : SymmetricProductSpace D.Surface D.d → W} {x y : D.Generator}
  {B : Set (Parameters a b)} {K : Set ℂ}
  {F : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

/-- The pieces form compact families. -/
theorem IsMovingFamily.isSeqCompactFamily_curvePiece (H : IsMovingFamily A φ Λ U Θ G)
    [FiniteDimensional ℝ W]
    (T : IsStripTarget (E := Fin D.d → ℂ) (Based.TR.upperTorus D) (Based.TR.lowerTorus D) e)
    (hB : IsClosed B) (hBU : B ⊆ U) (hK : IsCompact K) (hKs : K ⊆ verticalStrip 0 1)
    (hF : IsClosed F) (k : ℕ) : IsSeqCompactFamily (curvePiece e Θ G x y B K F k) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ D.Surface
  intro J J₀ hJ o ho
  have hJ₀ : J₀ ∈ B := hB.mem_of_tendsto hJ (.of_forall fun n => (ho n).1)
  obtain ⟨ψ, u, hψ, hu, hlim⟩ := Based.TR.isSeqCompactFamily_diagramPiece T k _ _
    ((H.continuousOn.continuousAt (H.isOpen.mem_nhds (hBU hJ₀))).tendsto.comp hJ)
    (fun n => (o n).1) fun n => (ho n).2.2.2.1
  obtain ⟨q, hq, χ, hχ, hlim'⟩ := (hK.prod isCompact_univ).tendsto_subseq
    (x := fun n => (o (ψ n)).2) fun n => ⟨(ho _).2.1, mem_univ _⟩
  have hlim₁ := hlim.comp hχ.tendsto_atTop
  obtain ⟨x', y', hd⟩ := Based.TR.exists_isDisc_of_mem_diagramPiece hu
  obtain ⟨m, hm, hm'⟩ := ((hlim₁.eventually (Based.TR.eventually_ends_eq hd.1)).and
    (hlim₁.eventually (eventually_hasMaslovIndex hd.1))).exists
  obtain ⟨rfl, rfl⟩ := hm x y (ho _).2.2.2.2.1.1
  refine ⟨ψ ∘ χ, (u, q), hψ.comp hχ, ⟨hJ₀, hq.1, hF.mem_of_tendsto hlim (.of_forall fun n =>
    (ho _).2.2.1), hu, hd, hm' (ho _).2.2.2.2.1.1 1 (ho _).2.2.2.2.2.1, ?_⟩,
      hlim₁.prodMk_nhds hlim'⟩
  have h := (H.continuousAt_curve (hBU hJ₀) u (hKs hq.1)).tendsto.comp
    (((hJ.comp hψ.tendsto_atTop).comp hχ.tendsto_atTop).prodMk_nhds
      (hlim₁.prodMk_nhds ((continuous_fst.tendsto q).comp hlim')))
  exact isClosed_setOf_snd_mem_points.mem_of_tendsto
    (h.prodMk_nhds ((continuous_snd.tendsto q).comp hlim'))
    (.of_forall fun n => (ho _).2.2.2.2.2.2)

/-- Clean points are stable in the pieces. -/
theorem IsMovingFamily.isRegularityOpen_curvePiece (H : IsMovingFamily A φ Λ U Θ G)
    (hBU : B ⊆ U) (hKs : K ⊆ verticalStrip 0 1) (k : ℕ) (z : D.Surface) :
    IsRegularityOpen (curvePiece e Θ G x y B K F k) fun c o =>
      IsCleanPoint z (fun ζ => Θ c (stripForm o.1 (ζ.re, ζ.im))) o.2.1 o.2.2 := by
  intro J J₀ hJ o o₀ ho ho₀ hlim hreg
  have hmem := (isOpen_Ioo.preimage Complex.continuous_re).eventually_mem (hKs ho₀.2.1)
  have h1 := ((continuous_fst.tendsto o₀).comp hlim)
  refine hreg.eventually ?_ ?_ ?_ ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp
    hlim) ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hlim)
  · filter_upwards [hmem] with ζ hζ
    refine ⟨(H.contMDiffAt_curve (hBU ho₀.1) ho₀.2.2.2.2.1.2 hζ).continuousAt, ?_⟩
    exact (H.continuousAt_curve (hBU ho₀.1) o₀.1 hζ).tendsto.comp
      ((hJ.comp tendsto_fst).prodMk_nhds ((h1.comp tendsto_fst).prodMk_nhds tendsto_snd))
  · exact (H.contMDiffAt_curve (hBU ho₀.1) ho₀.2.2.2.2.1.2 hmem.self_of_nhds).mdifferentiableAt
      (by simp)
  · filter_upwards [tendsto_snd.eventually hmem] with q hq
    exact (H.contMDiffAt_curve (hBU (ho _).1) (ho _).2.2.2.2.1.2 hq).mdifferentiableAt (by simp)

/-- The discs without constant strands are open. -/
theorem isOpen_setOf_strands (s : SymmetricProductSpace D.Surface D.d) :
    IsOpen {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) |
      ∀ e ∈ points s, ∃ q ∈ strip, e ∉ points (stripForm u q)} := by
  have h : {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) |
      ∀ e ∈ points s, ∃ q ∈ strip, e ∉ points (stripForm u q)} =
        ⋂ e ∈ {e | e ∈ points s}, ⋃ q ∈ strip, {u | e ∉ points (stripForm u q)} := by
    ext u
    simp
  rw [h]
  refine (Multiset.finite_toSet _).isOpen_biInter fun e _ => isOpen_biUnion fun q hq => ?_
  refine (isClosed_setOf_mem_points e).isOpen_compl.preimage ((continuous_eval_const ⟨_,
    StripDisc.stripMap_mem_closedBall (w := q.1 + q.2 * Complex.I) ?_⟩).congr fun u =>
      (StripDisc.diskExtension_apply _).symm)
  simpa using hq.1

/-- For a generic parameter the points of one piece are clean. -/
theorem IsMovingFamily.eventually_isCleanPoint (H : IsMovingFamily A φ Λ U Θ G)
    (hΛ : IsMotionSum a b φ w Λ) (hφ : IsFlat a b φ) (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hDa : ∀ i, D.lower i ∈ range a)
    (hDb : ∀ i, D.upper i ∈ range b) [FiniteDimensional ℝ W]
    (T : IsStripTarget (E := Fin D.d → ℂ) (Based.TR.upperTorus D) (Based.TR.lowerTorus D) e)
    (hB : IsClosed B) (hBU : B ⊆ U) (hK : IsCompact K) (hKs : K ⊆ verticalStrip 0 1)
    (hF : IsClosed F)
    (hFs : ∀ u ∈ F, ∀ e ∈ points x.1, ∃ q ∈ strip, e ∉ points (stripForm u q)) (z : D.Surface)
    (k : ℕ) :
    ∀ᶠ c in residual (Parameters a b), c ∈ U → ∀ o ∈ curvePiece e Θ G x y B K F k c,
      IsCleanPoint z (fun ζ => Θ c (stripForm o.1 (ζ.re, ζ.im))) o.2.1 o.2.2 := by
  classical
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ D.Surface
  have := Based.compactSpace_symmetricProduct D
  have := Based.secondCountableTopology_diskMaps D
  have h := eventually_forall_regular_of_dense H.isOpen dense_setOf_finite continuousOn_id
    (fun k => H.isSeqCompactFamily_curvePiece T hB hBU hK hKs hF k)
    (fun k => H.isRegularityOpen_curvePiece (e := e) (x := x) (y := y) (F := F) hBU hKs k z)
    (fun i : crossings a b × ℤˣ × ℕ => (lp.single 2 i (1 : ℝ) : Parameters a b))
    fun k c hc o ho => ?_
  · exact h.mono fun c hc hcU => hc hcU k
  obtain ⟨Ys, N, hN, h⟩ := H.isNullNear_unclean hΛ hφ ha hb hDa hDb hc.2 hc.1 ho.2.2.2.2.1
    (hFs _ ho.2.2.1) (hKs ho.2.1) ho.2.2.2.2.2.2 z
  refine ⟨Ys, N, hN, fun {m} i hi v hv => ?_⟩
  have hL (t : EuclideanSpace ℝ (Fin m)) : (∑ j, (EuclideanSpace.proj j).smulRight
      (lp.single 2 (i j) (1 : ℝ)) : EuclideanSpace ℝ (Fin m) →L[ℝ] Parameters a b) t =
        ∑ j, t j • lp.single 2 (i j) 1 := by
    simp
  obtain ⟨N', hN', δ, hδ, h0⟩ := h _ (fun j hj => by
    obtain ⟨l, rfl⟩ := hi hj
    exact ⟨EuclideanSpace.single l 1, (hL _).trans (by simp)⟩) v ⟨hv.2, hv.1.2.2.2.2.1⟩
  refine ⟨N', hN', δ, hδ, measure_mono_null ?_ h0⟩
  rintro t ⟨ht, o', ho', hnot⟩
  refine ⟨ht, o', ?_, ho'.2⟩
  rw [hL]
  exact ⟨ho'.1.2.2.2.2.1, ho'.1.2.2.2.2.2.1, ho'.1.2.2.2.2.2.2, hnot⟩

/-- **For a generic parameter** the curves of the discs of index one without constant strands are
clean. -/
theorem IsMovingFamily.eventually_isCleanAt (H : IsMovingFamily A φ Λ U Θ G)
    (hΛ : IsMotionSum a b φ w Λ) (hφ : IsFlat a b φ) (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hDa : ∀ i, D.lower i ∈ range a)
    (hDb : ∀ i, D.upper i ∈ range b) (z : D.Surface) :
    ∀ᶠ c in residual (Parameters a b), c ∈ U → ∀ (x y : D.Generator)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      Based.TR.IsDisc A (G c) x y u →
      HasMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) x.1 y.1 u 1 →
      (∀ e ∈ points x.1, ∃ q ∈ strip, e ∉ points (stripForm u q)) →
      ∀ ζ₀ ∈ verticalStrip 0 1,
        IsCleanAt z (fun ζ => Θ c (stripForm u (ζ.re, ζ.im))) ζ₀ := by
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  have := Based.compactSpace_symmetricProduct D
  have := Based.secondCountableTopology_diskMaps D
  have := D.finite_generator
  have hopen : IsOpen (verticalStrip 0 1) := isOpen_Ioo.preimage Complex.continuous_re
  have := hopen.locallyCompactSpace
  obtain ⟨B, hB, hBU⟩ := H.isOpen.isClosed_compl.isGδ.eq_iInter_nat
  obtain ⟨K, hK, hKs⟩ : IsSigmaCompact (verticalStrip 0 1) :=
    isSigmaCompact_iff_sigmaCompactSpace.2 inferInstance
  choose F hF hFs using fun x : D.Generator =>
    (isOpen_setOf_strands x.1).isClosed_compl.isGδ.eq_iInter_nat
  have h := eventually_countable_forall.2
    fun i : (D.Generator × D.Generator) × ℕ × ℕ × ℕ × ℕ => H.eventually_isCleanPoint hΛ hφ ha hb hDa
      hDb T (x := i.1.1) (y := i.1.2) (hB i.2.1).isClosed_compl
      (compl_subset_comm.1 (hBU ▸ iInter_subset B i.2.1)) (hK i.2.2.1)
      (hKs ▸ subset_iUnion K i.2.2.1) (hF i.1.1 i.2.2.2.1).isClosed_compl
      (compl_subset_comm.1 (hFs i.1.1 ▸ iInter_subset (F i.1.1) i.2.2.2.1)) z i.2.2.2.2
  filter_upwards [h] with c hc hcU x y u hu hμ hs ζ₀ hζ₀ p hp
  have h₁ : c ∉ ⋂ i, B i := hBU ▸ not_not.2 hcU
  have h₂ : u ∉ ⋂ i, F x i := hFs x ▸ not_not.2 hs
  obtain ⟨i, hi⟩ := not_forall.1 (mem_iInter.not.1 h₁)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hKs ▸ hζ₀)
  obtain ⟨l, hl⟩ := not_forall.1 (mem_iInter.not.1 h₂)
  obtain ⟨hsm, hends⟩ := Based.TR.hasSmoothDiscs A x y (G c) u hu
  obtain ⟨k, hk⟩ := Based.TR.exists_mem_diagramPiece T.contMDiff T.isClosedEmbedding.injective hu
    hsm hends (GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      x.2 ⟨u, hu.1, rfl, hμ⟩ one_ne_zero hu.1 rfl)
  exact hc ((x, y), i, j, l, k) hcU (u, ζ₀, p) ⟨hi, hj, hl, hk, hu, hμ, hp⟩

end FloerAnalysis.GenericCurves
