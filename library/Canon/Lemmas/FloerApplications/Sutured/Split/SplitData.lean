/-
Outer stabilisations with a holomorphic overlap are split.
-/
import Canon.Lemmas.FloerApplications.Sutured.Split.CrossDiagram
import Canon.Lemmas.FloerApplications.Sutured.Split.OverlapRegions
import Canon.Lemmas.FloerApplications.Sutured.SplitStabilisation
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The split data of an outer stabilisation

When the surfaces of a stabilisation in an outer region are biholomorphic outside the ball and
the new circles are axes of a coordinate, the stabilisation is split.  The piece of the new
surface is cut out by a small open set around the ball that meets the old surface in a connected
subset of the outer region; its part off the new circles is connected, because nothing whose
closure is compact is bounded by these two circles.

## Main results

* `FarFloer.Sutured.exists_isSplitStabilisation_of_overlap`: the data.
-/

open scoped Manifold ContDiff Topology
open Set Sutured Sutured.BalancedDiagram
open Manifold3 (circleSet)

noncomputable section

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D D' : BalancedDiagram γ}

/-- The circles of a family outside the ball pass over the overlap onto those of the larger
family that are outside. -/
theorem image_circles_overlap {B : Set M} {j : OpenPartialHomeomorph D.Surface D'.Surface}
    (hjs : j.source = D.inclusion ⁻¹' Bᶜ)
    (hjι : ∀ x ∈ j.source, D'.inclusion (j x) = D.inclusion x) {n m : ℕ}
    {c : Fin n → Circle → D.Surface} {c' : Fin m → Circle → D'.Surface}
    (σ : Option (Fin n) ≃ Fin m)
    (hold : ∀ i, Disjoint (range (D.inclusion ∘ c i)) B ∧
      range (D'.inclusion ∘ c' (σ (some i))) = range (D.inclusion ∘ c i))
    (hnew : range (D'.inclusion ∘ c' (σ none)) ⊆ interior B) :
    (∀ i, range (c i) ⊆ j.source ∧ j '' range (c i) = range (c' (σ (some i)))) ∧
      range (c' (σ none)) ⊆ D'.inclusion ⁻¹' interior B ∧
      ∀ x ∈ j.source, j x ∈ circleSet c' ↔ x ∈ circleSet c := by
  have hsub : ∀ i, range (c i) ⊆ j.source := fun i => by
    rintro _ ⟨u, rfl⟩
    rw [hjs]
    exact fun hu => disjoint_left.1 (hold i).1 ⟨u, rfl⟩ hu
  have himg : ∀ i, j '' range (c i) = range (c' (σ (some i))) := fun i => by
    refine D'.isEmbedding.injective.image_injective ?_
    rw [image_image, image_congr (fun x hx => hjι x (hsub i hx)), ← range_comp, ← range_comp]
    exact (hold i).2.symm
  have hn : range (c' (σ none)) ⊆ D'.inclusion ⁻¹' interior B := by
    rintro _ ⟨u, rfl⟩
    exact hnew ⟨u, rfl⟩
  refine ⟨fun i => ⟨hsub i, himg i⟩, hn, fun x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h
    obtain ⟨k, rfl⟩ := σ.surjective k
    cases k with
    | none =>
      refine absurd (interior_subset (hn hk)) ?_
      rw [hjι x hx]
      rwa [hjs] at hx
    | some i =>
      obtain ⟨y, hy, hxy⟩ := (himg i).symm.subset hk
      exact mem_iUnion.2 ⟨i, j.injOn (hsub i hy) hx hxy ▸ hy⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨σ (some i), (himg i).subset (mem_image_of_mem j hi)⟩

/-- A family of closed curves has a range with empty interior. -/
theorem interior_range_eq_empty (D : BalancedDiagram γ) {n : ℕ} {c : Fin n → Circle → D.Surface}
    (hc : HeegaardFloer.CurveFamily.IsCurveFamily c) (i : Fin n) : interior (range (c i)) = ∅ :=
  subset_empty_iff.1 ((interior_mono (subset_iUnion (fun k => range (c k)) i)).trans
    (interior_eq_empty_iff_dense_compl.2 (FloerAnalysis.dense_compl_iUnion_range hc)).subset)

/-- **Outer stabilisations with a holomorphic overlap are split.**  A stabilisation whose disc is
outer, with a biholomorphic overlap outside the ball and a coordinate with the new circles as axes,
is split, with a relatively compact piece. -/
theorem exists_isSplitStabilisation_of_overlap {h : D'.size = D.size + 1} {B : Set M}
    (hB : BalancedDiagram.IsInteriorBall B)
    (hd : BalancedDiagram.IsDiscReplacement (range D.inclusion) (range D'.inclusion) B)
    (hP : D.inclusion ⁻¹' B ⊆ D.outerRegions) {a b : Fin (D.size + 1) ≃ Fin (D.size + 1)}
    (hold : ∀ i : Fin D.size, Disjoint (range (D.lowerInM i)) B ∧
      Disjoint (range (D.upperInM i)) B ∧
      range (D'.lowerInM (Fin.cast h.symm (a i.castSucc))) = range (D.lowerInM i) ∧
      range (D'.upperInM (Fin.cast h.symm (b i.castSucc))) = range (D.upperInM i))
    (hnew : BalancedDiagram.MeetOnceInside B
      (range (D'.lowerInM (Fin.cast h.symm (a (Fin.last _)))))
      (range (D'.upperInM (Fin.cast h.symm (b (Fin.last _))))))
    {j : OpenPartialHomeomorph D.Surface D'.Surface} (hjs : j.source = D.inclusion ⁻¹' Bᶜ)
    (hjt : j.target = D'.inclusion ⁻¹' Bᶜ)
    (hjι : ∀ x ∈ j.source, D'.inclusion (j x) = D.inclusion x)
    (hj : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω j j.source)
    (hj' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω j.symm j.target)
    {c : D'.Surface} {φ : OpenPartialHomeomorph D'.Surface ℂ}
    (hφ : FloerAnalysis.Stab.IsCrossingCoord φ univ
      (range (D'.lower (Fin.cast h.symm (a (Fin.last _)))))
      (range (D'.upper (Fin.cast h.symm (b (Fin.last _))))) c) :
    ∃ (e : OpenPartialHomeomorph D.Surface D'.Surface) (W : Set D'.Surface)
      (σ τ : Option (Fin D.size) ≃ Fin D'.size),
      IsSplitStabilisation D D' e W σ τ c ∧ IsCompact (closure W) := by
  classical
  have hBc : IsClosed B := hB.isClosed
  have hBi : B ⊆ (𝓡∂ 3).interior M := fun z hz => by
    obtain ⟨Φ, c', r, -, hsub, rfl⟩ := hB.exists_flat
    obtain ⟨u, hu, rfl⟩ := hz
    exact Manifold.isInteriorPoint_of_mem_flat_source (Φ.map_target' (hsub hu))
  obtain ⟨hne, hPc, hPp, hPsep⟩ := D.exists_disc_of_replacement hd.1
  have : T2Space D.Surface := D.t2Space_surface
  have : T2Space D'.Surface := D'.t2Space_surface
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have : LocallyConnectedSpace D'.Surface := ChartedSpace.locallyConnectedSpace ℂ D'.Surface
  -- the circles
  set σ : Option (Fin D.size) ≃ Fin D'.size :=
    finSuccEquivLast.symm.trans (a.trans (finCongr h.symm))
  set τ : Option (Fin D.size) ≃ Fin D'.size :=
    finSuccEquivLast.symm.trans (b.trans (finCongr h.symm))
  have hσn : σ none = Fin.cast h.symm (a (Fin.last _)) := by simp [σ]
  have hτn : τ none = Fin.cast h.symm (b (Fin.last _)) := by simp [τ]
  obtain ⟨hl, hln, hlA⟩ := image_circles_overlap hjs hjι (c := D.lower) (c' := D'.lower) σ
    (fun i => ⟨(hold i).1, by simp [σ]; exact (hold i).2.2.1⟩) (by rw [hσn]; exact hnew.1)
  obtain ⟨hu, hun, huA⟩ := image_circles_overlap hjs hjι (c := D.upper) (c' := D'.upper) τ
    (fun i => ⟨(hold i).2.1, by simp [τ]; exact (hold i).2.2.2⟩) (by rw [hτn]; exact hnew.2.1)
  set A := circleSet D.lower ∪ circleSet D.upper
  have hAs : A ⊆ j.source := union_subset (iUnion_subset fun i => (hl i).1)
    (iUnion_subset fun i => (hu i).1)
  have hAc : IsClosed A := (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (D.isCurveFamily_lower.continuous i)).isClosed).union
      (isClosed_iUnion_of_finite fun i =>
        (isCompact_range (D.isCurveFamily_upper.continuous i)).isClosed)
  have hPA : D.inclusion ⁻¹' B ⊆ Aᶜ := fun z hz => (hP hz).1
  -- the region of the disc
  obtain ⟨θ⟩ := hd.1
  obtain ⟨x₀, hx₀⟩ : (D.inclusion ⁻¹' B).Nonempty := by
    obtain ⟨⟨x, hx⟩, hxB⟩ := (θ.symm ⟨0, by simp⟩).2
    exact ⟨x, show D.inclusion x ∈ B from hx ▸ hxB⟩
  set R := connectedComponentIn Aᶜ x₀
  have hRo : IsOpen R := hAc.isOpen_compl.connectedComponentIn
  have hPR : D.inclusion ⁻¹' B ⊆ R := hPp.subset_connectedComponentIn hx₀ hPA
  have hRout : R ⊆ D.outerRegions := fun z hz =>
    ⟨connectedComponentIn_subset _ _ hz, connectedComponentIn_eq hz ▸ (hP hx₀).2⟩
  -- open sets around the ball
  have hclosure : ∀ {S : Set D.Surface}, IsOpen S → ∀ z ∈ S,
      D.inclusion z ∉ closure (D.inclusion '' Sᶜ) := fun {S} hS z hz hmem => by
    have := (D.isEmbedding.isInducing.closure_eq_preimage_closure_image Sᶜ).symm.subset hmem
    rw [hS.isClosed_compl.closure_eq] at this
    exact this hz
  have hball : ∀ {S : Set D.Surface}, IsOpen S → D.inclusion ⁻¹' B ⊆ S →
      B ⊆ (closure (D.inclusion '' Sᶜ))ᶜ := fun {S} hS hBS q hq hmem => by
    obtain ⟨z, rfl⟩ : q ∈ range D.inclusion := by
      rw [D.range_inclusion]
      refine ⟨hBi hq, closure_minimal ?_
        ((isClosed_singleton (x := (0 : ℝ))).preimage D.isGradientLike.2.1.continuous) hmem⟩
      rintro _ ⟨z, -, rfl⟩
      exact (D.range_inclusion.subset (mem_range_self z)).2
    exact hclosure hS z (hBS hq) hmem
  obtain ⟨L, hL, hBL, hLU⟩ := exists_compact_between hBc.isCompact
    ((Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).inter isClosed_closure.isOpen_compl)
    (subset_inter hBi (hball hRo hPR))
  have hLi : L ⊆ (𝓡∂ 3).interior M := hLU.trans inter_subset_left
  have hLR : D.inclusion ⁻¹' L ⊆ R := fun z hz =>
    by_contra fun hzR => (hLU hz).2 (subset_closure (mem_image_of_mem _ hzR))
  set O := D.inclusion ⁻¹' interior L
  set Q := connectedComponentIn O x₀
  have hPO : D.inclusion ⁻¹' B ⊆ O := preimage_mono hBL
  have hOo : IsOpen O := isOpen_interior.preimage D.isEmbedding.continuous
  have hQo : IsOpen Q := hOo.connectedComponentIn
  have hPQ : D.inclusion ⁻¹' B ⊆ Q := hPp.subset_connectedComponentIn hx₀ hPO
  set O₁ := interior L ∩ (closure (D.inclusion '' Qᶜ))ᶜ
  have hBO₁ : B ⊆ O₁ := subset_inter hBL (hball hQo hPQ)
  have hO₁ : ∀ z, D.inclusion z ∈ O₁ ↔ z ∈ Q := fun z => ⟨fun hz =>
    by_contra fun hzQ => hz.2 (subset_closure (mem_image_of_mem _ hzQ)),
    fun hz => ⟨connectedComponentIn_subset O x₀ hz, hclosure hQo z hz⟩⟩
  set W := D'.inclusion ⁻¹' O₁
  have hWo : IsOpen W := (isOpen_interior.inter isClosed_closure.isOpen_compl).preimage
    D'.isEmbedding.continuous
  -- the overlap off the compact set
  have hso : IsOpen (D.inclusion ⁻¹' Lᶜ) :=
    hL.isClosed.isOpen_compl.preimage D.isEmbedding.continuous
  have hBsubL : B ⊆ L := hBL.trans interior_subset
  set e := j.restrOpen (D.inclusion ⁻¹' Lᶜ) hso
  have hes : e.source = D.inclusion ⁻¹' Lᶜ := by
    rw [OpenPartialHomeomorph.restrOpen_source, hjs]
    exact inter_eq_right.2 fun z hz hzB => hz (hBsubL hzB)
  have hjsymm : ∀ q ∈ j.target, D.inclusion (j.symm q) = D'.inclusion q := fun q hq => by
    rw [← hjι _ (j.map_target hq), j.right_inv hq]
  have het : e.target = D'.inclusion ⁻¹' Lᶜ := by
    ext q
    show q ∈ j.target ∩ j.symm ⁻¹' (D.inclusion ⁻¹' Lᶜ) ↔ D'.inclusion q ∉ L
    refine ⟨fun hq => hjsymm q hq.1 ▸ hq.2, fun hq => ?_⟩
    have hqt : q ∈ j.target := by
      rw [hjt]
      exact fun hqB => hq (hBsubL hqB)
    exact ⟨hqt, by rw [mem_preimage, mem_preimage, hjsymm q hqt]; exact hq⟩
  have hsep : ∀ x ∉ A, IsPreconnected (connectedComponentIn Aᶜ x ∩ j.source) := fun x _ => by
    rw [hjs]
    by_cases hmeet : (D.inclusion ⁻¹' B ∩ connectedComponentIn Aᶜ x).Nonempty
    · obtain ⟨z, hzB, hzx⟩ := hmeet
      refine hPsep _ hAc.isOpen_compl.connectedComponentIn isPreconnected_connectedComponentIn ?_
      rw [connectedComponentIn_eq hzx]
      exact hPp.subset_connectedComponentIn hzB hPA
    · rw [inter_eq_left.2 (show connectedComponentIn Aᶜ x ⊆ D.inclusion ⁻¹' Bᶜ from
        fun w hw hwB => hmeet ⟨w, hwB, hw⟩)]
      exact isPreconnected_connectedComponentIn
  have houter : ∀ x ∈ j.source, j x ∈ D'.outerRegions ↔ x ∈ D.outerRegions := fun x hx =>
    mem_outerRegions_overlap_iff hBc hBi hjs hjι (fun y hy => or_congr (hlA y hy) (huA y hy))
      hAs hsep
      (fun y hy hyout z hz => by
        rw [hjs]
        exact fun hzB => hyout ⟨hy, connectedComponentIn_eq hz ▸ (hP hzB).2⟩) hx
  -- the piece without the new circles
  set N := range (D'.lower (σ none)) ∪ range (D'.upper (τ none)) with hNdef
  have hNB : N ⊆ D'.inclusion ⁻¹' B :=
    union_subset (hln.trans (preimage_mono interior_subset))
      (hun.trans (preimage_mono interior_subset))
  have hNc : IsClosed N := ((isCompact_range (D'.isCurveFamily_lower.continuous _)).union
    (isCompact_range (D'.isCurveFamily_upper.continuous _))).isClosed
  have hWout : W ∩ j.target = j '' (Q ∩ j.source) := by
    ext q
    constructor
    · rintro ⟨hqW, hqt⟩
      refine ⟨j.symm q, ⟨(hO₁ _).1 ?_, j.map_target hqt⟩, j.right_inv hqt⟩
      rw [hjsymm q hqt]
      exact hqW
    · rintro ⟨z, hz, rfl⟩
      exact ⟨show D'.inclusion (j z) ∈ O₁ from (hjι z hz.2).symm ▸ (hO₁ z).2 hz.1,
        j.map_source hz.2⟩
  have hQs : IsPreconnected (Q ∩ j.source) := by
    rw [hjs]
    exact hPsep Q hQo isPreconnected_connectedComponentIn hPQ
  have hconn : IsPreconnected (W \ N) := by
    obtain ⟨y, hy, hyB⟩ := D.not_component_subset hBc hBi hOo hPO (hPO hx₀)
    have hys : y ∈ j.source := by rw [hjs]; exact hyB
    have hsubout : W ∩ j.target ⊆ W \ N := fun q hq =>
      ⟨hq.1, fun hqN => by have h1 := hq.2; rw [hjt] at h1; exact h1 (hNB hqN)⟩
    refine isPreconnected_of_forall (j y) fun q hq => ?_
    set C := connectedComponentIn (W \ N) q
    have hCW : C ⊆ W \ N := connectedComponentIn_subset _ _
    have hWNo : IsOpen (W \ N) := hWo.sdiff hNc
    obtain ⟨w, hwC, hwt⟩ : (C ∩ j.target).Nonempty := by
      by_contra hCt
      have hCB : C ⊆ D'.inclusion ⁻¹' B := fun z hz => by_contra fun hzB =>
        hCt ⟨z, hz, by rw [hjt]; exact hzB⟩
      have hclC : closure C ⊆ D'.inclusion ⁻¹' B :=
        closure_minimal hCB (hBc.preimage D'.isEmbedding.continuous)
      refine not_bounded_of_crossingCoord D' hφ (inter_eq_singleton_of_meetOnceInside D' hnew hφ) C
        hWNo.connectedComponentIn ⟨q, mem_connectedComponentIn hq⟩
        ((isCompact_preimage_of_subset_interior D' hBc hBi).of_isClosed_subset isClosed_closure
          hclC)
        ?_ ?_
      · rw [← hσn, ← hτn]
        exact disjoint_left.2 fun z hz => (hCW hz).2
      · rw [← hσn, ← hτn, hWNo.connectedComponentIn.frontier_eq]
        rintro z ⟨hz, hzC⟩
        by_contra hzN
        refine hzC ((((isPreconnected_connectedComponentIn (x := q) (F := W \ N))).subset_closure
          (subset_insert z C) (insert_subset hz subset_closure)).subset_connectedComponentIn
            (mem_insert_of_mem _ (mem_connectedComponentIn hq)) (insert_subset ?_ hCW)
            (mem_insert _ _))
        exact ⟨hBO₁ (hclC hz), hzN⟩
    refine ⟨W ∩ j.target ∪ C, union_subset hsubout hCW, Or.inl ?_,
      Or.inr (mem_connectedComponentIn hq), IsPreconnected.union w ⟨(hCW hwC).1, hwt⟩ hwC
        (hWout ▸ hQs.image j (j.continuousOn.mono inter_subset_right))
        isPreconnected_connectedComponentIn⟩
    rw [hWout]
    exact mem_image_of_mem j ⟨hy, hys⟩
  have hescape : ∀ C ⊆ W, IsCompact C → ¬ W \ N ⊆ C := by
    intro C hCW hC hsub
    obtain ⟨z, hz, hzQ⟩ : ∃ z ∈ closure Q, z ∉ Q := by
      by_contra hall
      push Not at hall
      have hQc : IsClosed Q := closure_subset_iff_isClosed.1 hall
      have hQk : IsCompact Q :=
        (isCompact_preimage_of_subset_interior D hL.isClosed hLi).of_isClosed_subset
        hQc ((connectedComponentIn_subset O x₀).trans (preimage_mono interior_subset))
      obtain ⟨y, hy, hyQ⟩ := D.not_component_subset
        (B := D.inclusion '' Q) (hQk.image D.isEmbedding.continuous).isClosed
        (fun _ ⟨w, _, hw⟩ => hw ▸ (D.range_inclusion.subset (mem_range_self w)).1) isOpen_univ
        (subset_univ _) (mem_univ x₀)
      rw [connectedComponentIn_univ] at hy
      exact hyQ (mem_image_of_mem _ (IsClopen.connectedComponent_subset ⟨hQc, hQo⟩
        (mem_connectedComponentIn (hPO hx₀)) hy))
    have hzs : z ∈ j.source := by
      rw [hjs]
      exact fun hzB => hzQ (hPQ hzB)
    have hjz : j z ∈ closure (j '' (Q ∩ j.source)) := by
      refine ContinuousWithinAt.mem_closure_image ((j.continuousAt hzs).continuousWithinAt) ?_
      exact j.open_source.inter_closure ⟨hzs, hz⟩ |> closure_mono (inter_comm _ _).subset
    have hjzC : j z ∈ C := closure_minimal ((hWout ▸ fun q hq =>
      hsub ⟨hq.1, fun hqN => by have h1 := hq.2; rw [hjt] at h1; exact h1 (hNB hqN)⟩))
        hC.isClosed hjz
    exact hzQ ((hO₁ z).1 (hjι z hzs ▸ hCW hjzC))
  -- the core
  have hinner : D.outerRegionsᶜ ⊆ D.inclusion ⁻¹' Lᶜ := fun z hz hzL => hz (hRout (hLR hzL))
  obtain ⟨K, hK, hKout, hKs⟩ := exists_compact_between (isCompact_compl_outerRegions D) hso hinner
  have hint : interior N = ∅ := by
    rw [hNdef, interior_union_isClosed_of_interior_empty
      (isCompact_range (D'.isCurveFamily_lower.continuous _)).isClosed
      (interior_range_eq_empty D' D'.isCurveFamily_upper _),
      interior_range_eq_empty D' D'.isCurveFamily_lower _]
  have hc : range (D'.lower (σ none)) ∩ range (D'.upper (τ none)) = {c} := by
    rw [hσn, hτn]
    exact inter_eq_singleton_of_meetOnceInside D' hnew hφ
  refine ⟨e, W, σ, τ,
    { contMDiffOn := hj.mono fun z hz => hz.1
      contMDiffOn_symm := hj'.mono fun z hz => hz.1
      disjoint := ?_
      isOpen := hWo
      lower_old := fun k => ⟨?_, (hl k).2⟩
      upper_old := fun k => ⟨?_, (hu k).2⟩
      lower_new := fun q hq => hBO₁ (interior_subset (hln hq))
      upper_new := fun q hq => hBO₁ (interior_subset (hun hq))
      inter_eq := hc
      interior_eq := hint
      isPreconnected := hconn
      not_subset_compact := hescape
      exists_crossingCoord := ⟨φ.restrOpen W hWo, ?_⟩
      exists_core := ⟨K, hK, hes ▸ hKs, ?_, ?_, fun p hp => ?_⟩
      outer_of_notMem := fun q hq => ?_
      mem_outer_iff := fun p hp => houter p hp.1
      exists_mem_target := fun q hq => ?_ }, ?_⟩
  · rw [het]
    exact disjoint_left.2 fun q hq hqW => hq (interior_subset hqW.1)
  · rw [hes]
    exact fun z hz => hinner fun hout => hout.1 (Or.inl (mem_iUnion.2 ⟨k, hz⟩))
  · rw [hes]
    exact fun z hz => hinner fun hout => hout.1 (Or.inr (mem_iUnion.2 ⟨k, hz⟩))
  · have hcW : c ∈ W := hBO₁ (hNB (Or.inl (hc.symm.subset rfl).1))
    exact
      { mem_source := ⟨hφ.mem_source, hcW⟩
        apply_self := hφ.apply_self
        source_subset := fun z hz => hz.2
        contMDiffOn := hφ.contMDiffOn.mono fun z hz => hz.1
        contMDiffOn_symm := hφ.contMDiffOn_symm.mono fun z hz => hz.1
        mem_left_iff := fun z hz => by rw [hσn]; exact hφ.mem_left_iff z hz.1
        mem_right_iff := fun z hz => by rw [hτn]; exact hφ.mem_right_iff z hz.1 }
  · exact fun z hz => hKout fun hout => hout.1 hz
  · exact compl_subset_comm.1 (hKout.trans interior_subset)
  · obtain ⟨z, hz, hzK⟩ := inter_compl_compact_nonempty D hp
      (hK.union (isCompact_preimage_of_subset_interior D hL.isClosed hLi))
    exact ⟨z, hz, hes ▸ fun hzL => hzK (Or.inr hzL), fun h' => hzK (Or.inl h')⟩
  · have hqL : D'.inclusion q ∈ L := by_contra fun hn => hq (Or.inl (het ▸ hn))
    have hqt : q ∈ j.target := by
      rw [hjt]
      exact fun hqB => hq (Or.inr (hBO₁ hqB))
    rw [← j.right_inv hqt, houter _ (j.map_target hqt)]
    exact hRout (hLR (show D.inclusion (j.symm q) ∈ L from (hjsymm q hqt).symm ▸ hqL))
  · obtain ⟨r, hr, hrb⟩ := hq.2
    obtain ⟨_, hyL, y, hy, rfl⟩ := mem_closure_iff.1 hr _ hL.isClosed.isOpen_compl fun hrL =>
      ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint r).1 (hLi hrL) hrb
    exact ⟨y, hy, het ▸ hyL⟩
  · exact (isCompact_preimage_of_subset_interior D' hL.isClosed hLi).of_isClosed_subset
      isClosed_closure (closure_minimal
        (fun q hq => show D'.inclusion q ∈ L from interior_subset hq.1)
        (hL.isClosed.preimage D'.isEmbedding.continuous))

end FarFloer.Sutured

end
