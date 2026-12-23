/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.ArcTrace
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.CollectionPosition
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.Core
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.EdgeIsotopy
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.LoopPath
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.ModelTrace
import Canon.Lemmas.Cluster.Farey.EdgeCriterion
import Canon.Lemmas.Cluster.Farey.EvaluationMap
import Canon.Lemmas.MarkedSurface.BandGraph.WeightedVariable
import Canon.Lemmas.MarkedSurface.SnakeGraph.CrossingVariable

/-!
# The values of curves in all models

With independent weights of the arcs of a triangulation and of the boundary segments, every arc
has the value of the snake graph of a crossing sequence and every essential loop that of the band
graph of a closed path.  Every triangulated model realises these values: the trace of the model
embeds its classical skein algebra and sends each curve to its value.

## Main results

* `MarkedSurface.Realisation.exists_isRealisedValue`
-/

noncomputable section

open Set Function FareySet FareySet.IdealTriangulation
open scoped Manifold ContDiff

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}

namespace Realisation

variable {R : Realisation o T}

omit [T2Space S] [CompactSpace S] [ConnectedSpace S] in
/-- A diagram of one curve that meets the marked points is an arc. -/
theorem isArc_of_image_inter_marked (m : TriangulatedModel R)
    {D : Canon.MarkedSurface.CurveDiagram m.X} (hn : D.numCurves = 1)
    (h : ((m.h '' D.image) ∩ ↑M).Nonempty) (j : Fin D.numCurves) : D.isArc j = true := by
  by_contra hf
  rw [Bool.not_eq_true] at hf
  obtain ⟨_, ⟨x, hx, rfl⟩, hxM⟩ := h
  rw [← m.image_marked, m.h.injective.mem_set_image] at hxM
  obtain ⟨k, hk⟩ := mem_iUnion.1 hx
  obtain rfl : k = j := Fin.ext (by omega)
  exact eq_empty_iff_forall_notMem.1
    ((Canon.MarkedSurface.CurveDiagram.component_inter_marked_eq_empty_iff k).2 hf) x ⟨hk, hxM⟩

open Canon Canon.MarkedSurface in
/-- **The values of curves are realised in every model.** -/
theorem exists_isRealisedValue (R : Realisation o T) (hb : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S)
    (hM : 2 ≤ M.card) (hT : Injective T) :
    ∃ (K : Type) (_ : Field K) (w : Fin n ⊕ Fin R.segmentCount → K) (val : R.CurveKind → K),
      AlgebraicIndependent ℤ w ∧ R.IsRealisedValue val ∧
      (∀ i, val (Sum.inl (Sum.inl (T i))) = w (Sum.inl i)) ∧
      (∀ s, val (Sum.inr s) = w (Sum.inr s)) ∧
      (∀ γ ∉ range T, ∃ (d : ℕ) (c : CrossingPath R.triangulation.side d),
        c.IsCrossingSequence γ ∧ val (Sum.inl (Sum.inl γ)) = c.snakeValue w) ∧
      ∀ ℓ, ∃ (d : ℕ) (c : CrossingPath R.triangulation.side d),
        c.RunsAround ℓ ∧ val (Sum.inl (Sum.inr ℓ)) = c.bandValue w := by
  classical
  let σ := Fin n ⊕ Fin R.segmentCount
  let A₀ := MvPolynomial σ ℤ
  let K := FractionRing A₀
  let w : σ → K := fun l => algebraMap A₀ K (MvPolynomial.X l)
  let _ : Algebra ℤ K := Ring.toIntAlgebra K
  have hw : AlgebraicIndependent ℤ w := by
    rw [algebraicIndependent_iff_injective_aeval]
    have : ((MvPolynomial.aeval w : A₀ →ₐ[ℤ] K) : A₀ →+* K) = algebraMap A₀ K :=
      MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun l => by simp [w]
    intro x y h
    exact IsFractionRing.injective A₀ K (this ▸ h)
  choose dc cc hcc using fun (γ : Arc (𝓡∂ 2) M) (hγ : γ ∉ range T) =>
    exists_isCrossingSequence (R := R) hγ
  choose dl cl hcl using fun ℓ => exists_followsLoop R hb ℓ
  let val : R.CurveKind → K := Sum.elim (Sum.elim
    (fun γ => if h : γ ∈ range T then w (Sum.inl h.choose) else (cc γ h).snakeValue w)
    fun ℓ => (cl ℓ).bandValue w) fun s => w (Sum.inr s)
  refine ⟨K, inferInstance, w, val, hw, fun m => ?_, fun i => ?_, fun s => rfl,
    fun γ hγ => ⟨_, cc γ hγ, hcc γ hγ, dif_neg hγ⟩, fun ℓ => ⟨_, cl ℓ, hcl ℓ, rfl⟩⟩
  swap
  · show dite _ _ _ = _
    rw [dif_pos (mem_range_self i)]
    exact congrArg (fun j => w (Sum.inl j)) (hT (mem_range_self (f := T) i).choose_spec)
  -- the trace of the model
  have hmem : ∀ x : m.X.carrier, x ∈ m.X.marked ↔ m.h x ∈ M := fun x => by
    rw [← Finset.mem_coe, ← Finset.mem_coe, ← m.image_marked, m.h.injective.mem_set_image]
  have hbm : m.X.BoundaryMarked := fun x hx => by
    have h := hb _ ((hmem x).1 hx)
    rw [← TopManifold.boundary_eq_modelBoundary,
      TopManifold.mem_boundary_iff_of_isOpenEmbedding m.h.isOpenEmbedding,
      TopManifold.boundary_eq_modelBoundary] at h
    exact h
  have : ConnectedSpace m.X.carrier := m.h.symm.surjective.connectedSpace m.h.symm.continuous
  have hX₁ : ¬ m.X.HasOncePuncturedSphereComponent := by
    rintro ⟨y, -, hy⟩
    rw [PreconnectedSpace.connectedComponent_eq_univ, univ_inter,
      ← ncard_image_of_injective _ m.h.injective, m.image_marked, ncard_coe_finset] at hy
    omega
  obtain ⟨L', _, _, Θ, W, hΘ, hwσ, hedge, hloop⟩ := m.exists_trace_bandValue hb hX₁
  let φ : K →+* L' :=
    IsFractionRing.lift (g := (MvPolynomial.aeval W : A₀ →ₐ[ℤ] L').toRingHom)
      (algebraicIndependent_iff_injective_aeval.1 hwσ)
  have hφw : ∀ l, φ (w l) = W l := fun l => by
    refine (IsFractionRing.lift_algebraMap _ _).trans ?_
    simp
  refine ⟨L', inferInstance, Θ, φ, hΘ, fun D k hn hD hk => ?_⟩
  have himg : ∀ e, m.h '' (m.U.edge (m.edgeEquiv e)).image =
      closure (Subtype.val '' R.triangulation.edgeSet e) :=
    fun e => IdealTriangulation.image_edge_eq_closure (m.image_inner e)
  have hT' : ∀ i, (∀ j, D.isArc j = true) →
      _root_.MarkedSurface.AmbientIsotopic (↑M)
        (closure (Subtype.val '' R.triangulation.edgeSet (Sum.inl i))) (m.h '' D.image) →
      Θ (ClassicalSkeinAlgebra.mk D) = φ (w (Sum.inl i)) := fun i harc h => by
    rw [hφw]
    exact hedge _ hD.flatLink (IdealTriangulation.isEdgeLink_flatLink_of_ambientIsotopic
      m.image_marked hn harc hD
      (himg (Sum.inl i) ▸ _root_.MarkedSurface.exists_isotopy_symm h))
  -- the lift, its chart and the evaluation without coefficients
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, π, -, hπ, hL, -, -⟩ := R.exists_lift_arcsAt
  have := L.isFareyAction
  have : ConnectedSpace {x : S // x ∉ (↑M : Set S)} := connectedSpace_notMem M
  let T₀ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin R.faceCount) σ :=
    R.triangulation
  obtain ⟨Mod⟩ := Cluster.Farey.exists_cuspModel T₀.side_le_two (some : σ → Option σ)
    (reflTransGen_faceLinked_of_connectedSpace T₀)
    (⟨L.label_smul, L.exists_smul_eq, L.label_eq_none_of_isDiag,
      L.not_crosses, L.finite_crosses, L.exists_crosses, L.exists_three⟩ : IsLabelling G L.label) hπ
  obtain ⟨Ev, hx, hy⟩ := Cluster.Farey.exists_evaluation_coefficientFree T₀.side_le_two hw
  have hP : ∀ q : ClusterAlgebra.TropicalSemifield Empty, q = 1 := fun q => Subsingleton.elim _ _
  have hxF : ∀ e, Ev.toF ((Cluster.Farey.sideChart T₀.side_le_two (some : σ → Option σ)).x e) =
      w (R.triangulation.side e.1 e.2) := fun e => by
    have h := hx e
    simpa only [Cluster.Farey.Chart.Evaluation.normalized, Ev.toP_x, map_one, div_one] using h
  have hglue : ∀ {d : ℕ} (c : CrossingPath R.triangulation.side d) j,
      (Cluster.Farey.sideChart T₀.side_le_two (some : σ → Option σ)).glue (c.exitDart j) =
        c.entryDart j := fun c j =>
    Cluster.Farey.partner_eq_of_glued T₀.side_le_two
      ⟨(c.side_exit j).trans (c.side_entry j).symm, c.exit_ne_entry j⟩
  rcases k with (γ | ℓ) | s
  · -- an arc
    have harc : ∀ j, D.isArc j = true := fun j => by
      obtain ⟨⟨⟨f, -, hf, hf0, -, -, -⟩, -⟩, -⟩ := id hk
      exact isArc_of_image_inter_marked m hn ⟨f 0, hf ▸ mem_range_self 0, hf0⟩ j
    by_cases hγ : γ ∈ range T
    · obtain ⟨i, hi⟩ := id hγ
      rw [hT' i harc (Arc.IsRepresentative.ambientIsotopic (hi ▸ R.isRepresentative i) hk)]
      show _ = φ (dite _ _ _)
      rw [dif_pos hγ]
      exact congrArg (fun j => φ (w (Sum.inl j))) (hT (hi.trans hγ.choose_spec.symm))
    · show _ = φ (dite _ _ _)
      rw [dif_neg hγ]
      have hd := (hcc γ hγ).one_le hγ
      obtain ⟨a, b, -, hab, hvar⟩ :=
        (hcc γ hγ).exists_clusterVar_eq_strip Mod Ev hγ hd hπ hL
      obtain ⟨t, ht, hti, hts⟩ := (arcOrbit L γ).2
      obtain ⟨g, hg⟩ := Quotient.exact (ht.trans hab)
      have hin : IsInnerPair s(a, b) := hg ▸ hti.map g
      have hsim : IsSimplePair G s(a, b) := hg ▸ hts.map g
      rw [MarkedSurface.apply_mk_eq_clusterVar hbm m.image_marked L hπ hL m.edgeEquiv himg Θ
        (w := fun e => φ (w e)) (fun e D' hD' => by rw [hφw]; exact hedge _ D' hD') Mod
        (Ev.mapField φ) hP (fun d => by rw [Cluster.Farey.Chart.Evaluation.normalized_mapField, hx])
        hn harc hD hk (hin := hin) (hsim := hsim) (Subtype.ext hab)]
      refine (Ev.clusterVar_mapField φ _ _ _).trans (congrArg φ (hvar.trans ?_))
      exact (cc γ hγ).clusterVar_eq_snakeValue Ev hd rfl (hglue _) hP hxF
  · -- a loop
    have harc : ∀ i, D.isArc i = false := fun i => by
      by_contra hf
      rw [Bool.not_eq_false] at hf
      obtain ⟨f, -, hr, hoff, -⟩ := hk.1
      have h1 := (CurveDiagram.start_mem i hf).1
      have h2 := (CurveDiagram.start_mem i hf).2
      obtain ⟨z, hz⟩ : m.h (D.curve i 0) ∈ range f :=
        hr ▸ mem_image_of_mem m.h (subset_iUnion D.component i h1)
      exact (hoff z).1 (hz ▸ (hmem _).1 h2)
    obtain ⟨B, cD, hc, d, q, hq, hfol⟩ := m.exists_strandPath hb hn hD hk
    rw [hloop B D cD hc hn harc d q hq,
      show W = φ ∘ w from funext fun l => (hφw l).symm, ← q.map_bandValue]
    refine congrArg φ ?_
    show q.bandValue w = (cl ℓ).bandValue w
    have hw0 : ∀ l, w l ≠ 0 := fun l => hw.ne_zero l
    rw [← q.loopVar_eq_bandValue Ev hfol.1 hfol.1.1 rfl (hglue q) hP hxF hw0,
      ← (cl ℓ).loopVar_eq_bandValue Ev (hcl ℓ).1 (hcl ℓ).1.1 rfl (hglue _) hP hxF hw0]
    exact ((hcl ℓ).loopVar_eq Ev hfol (hcl ℓ).1.1 hfol.1.1 rfl (hglue _) (hglue q) hπ hL Mod)
  · -- a boundary segment
    refine (hedge (Sum.inr s) hD.flatLink (m.isEdgeLink_of_isSegmentCurve hn hD hk)).trans ?_
    exact (hφw _).symm

end Realisation

end MarkedSurface

end
