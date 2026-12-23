/-
The signature of the difference of the interiors of two parts of bounding manifolds.
-/
import Canon.Lemmas.Bordism.SeamSignature
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Double
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Interior
import Canon.Lemmas.BordismPresentation.Signature.FourBound.SignatureHom
import Canon.Lemmas.BordismPresentation.Signature.LocalCycleDense
import Canon.Lemmas.BordismPresentation.Signature.SeamClosed
import Canon.Lemmas.BordismPresentation.Signature.SignatureIn
import Canon.Lemmas.Manifold.SignatureNeg

/-!
# Signatures of differences of interiors

Glued to a copy of itself a bounding manifold lies in a closed manifold, so its signature is that
of its interior as an open part; squeezing along the collar puts this open manifold into any
closed manifold which contains a filling by the interior.  Cutting the double of
two interiors between these parts gives the difference of the signatures.

## Main results

* `BordismPresentation.Signature.signature_eq_signatureIn_image`
* `BordismPresentation.Signature.signature_double_eq_sub`: the double of two bounding manifolds.
* `BordismPresentation.Signature.signatureHom_delta_eq_sub_of_isInterior`
* `BordismPresentation.Signature.signatureHom_delta_eq_zero_of_isInterior`
-/

open scoped Manifold ContDiff Topology
open Set Function Module TopologicalSpace AlgebraicTopology
open BordismB (ClosedOrientedManifold BordismGroup Bounding)
open BordismPresentation.SignatureLayer (signatureIn signatureIn_univ signatureIn_univ_eq_add
  signatureIn_range_eq mapsOrientation_of_dense)

noncomputable section

namespace BordismPresentation.Signature

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P} {Y : ClosedOrientedManifold 3} [Nonempty Y.carrier]

/-- A bounding manifold, with either orientation, lies in a closed manifold over its model, its
interior mapped with the orientation kept. -/
theorem exists_closed_containing {W : Bounding I P o}
    {oW : Manifold.Orientation ((𝓡∂ 1).prod I) W.carrier}
    (hoW : oW = W.orientation ∨ oW = -W.orientation) :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : T2Space V) (_ : CompactSpace V)
      (_ : ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) V)
      (_ : IsManifold ((𝓡∂ 1).prod I) ∞ V) (oV : Manifold.Orientation ((𝓡∂ 1).prod I) V)
      (k : C(W.carrier, V)), (∀ v : V, ((𝓡∂ 1).prod I).IsInteriorPoint v) ∧ Injective k ∧
      ∀ w ∈ W.core, IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ k w ∧
        oW.PreservesAt oV k w := by
  have : BoundarylessManifold I P := ⟨W.isInteriorPoint_boundary⟩
  obtain ⟨V, _, _, _, _, _, hV, oV, k, k', ⟨hc, hc'⟩, ⟨hi, hi'⟩, -, hl, hl', -⟩ :=
    W.exists_isSeamGluing W (Diffeomorph.refl I P ∞) (Manifold.Orientation.Preserves.id o)
  have hoff : ∀ w ∈ W.core, ∀ p : EuclideanHalfSpace 1 × P, p.1.1 0 = 0 → W.collar p ≠ w :=
    fun w hw p hp h => hw (W.boundary_eq.ge ⟨p, hp, h⟩)
  rcases hoW with rfl | rfl
  · exact ⟨V, _, ‹_›, ‹_›, _, ‹_›, oV, ⟨k, hc⟩, fun v => hV.isInteriorPoint' v, hi,
      fun w hw => hl w fun ⟨p, hp, h⟩ => hoff w hw p hp h⟩
  · exact ⟨V, _, ‹_›, ‹_›, _, ‹_›, oV, ⟨k', hc'⟩, fun v => hV.isInteriorPoint' v, hi',
      fun w hw => hl' w fun ⟨p, hp, h⟩ => hoff w hw (p.1, p.2) hp h⟩

/-- The signature of a bounding manifold is that of the image, in a closed manifold, of its
interior short of the height one. -/
theorem signature_eq_signatureIn_image (hE : finrank ℝ E = 3) {W : Bounding I P o}
    {oW : Manifold.Orientation ((𝓡∂ 1).prod I) W.carrier} {e : Y.carrier → P} (he : Surjective e)
    {A : Filling Y} {oA : Manifold.Orientation (𝓡 4) A.carrier} {j : A.carrier → W.carrier}
    (hjd : IsLocalDiffeomorph (𝓡 4) ((𝓡∂ 1).prod I) ∞ j) (hji : Injective j)
    (hjo : oA.Preserves oW j) (hjr : range j = W.core)
    (hend : ∀ t y, j (A.endMap (t, y)) = W.collar (Manifold.halfLineMk (Real.exp (-t)), e y))
    {M : ClosedOrientedManifold 4} {ι : A.carrier → M.carrier}
    (hιd : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ ι) (hιi : Injective ι)
    (hιo : oA.Preserves M.orientation ι) (hoW : oW = W.orientation ∨ oW = -W.orientation) {s : ℤ}
    (hs : Manifold.IsSignature 1 oW s) :
    s = signatureIn (isOrientation_four M) (k := 1 + 1) rfl
      (ι '' (A.endMap '' {p | 0 ≤ p.1})ᶜ) := by
  have := W.compactSpace_boundary
  obtain ⟨Φ, hmono, hlow, hR⟩ := Manifold.exists_diffeomorph_shift_eq_id one_pos
  have hΦ0 : Φ 0 = 1 := by rw [hlow 0 zero_le_one, zero_add]
  have h0 : (0 : ℝ) ≤ Φ 0 := hΦ0.ge.trans' zero_le_one
  have hnn : ∀ t, 0 ≤ t → 0 ≤ Φ t := fun t ht => h0.trans (hmono.monotone ht)
  let S := Manifold.collarTwist W.collar Φ
  have hSc : Continuous S := (Manifold.contMDiff_collarTwist W.isLocalDiffeomorph_collar
    W.injective_collar Φ.contMDiff.contDiff hnn hR).continuous
  have hSi : Injective S :=
    Manifold.injective_collarTwist W.injective_collar hnn hmono.injective.injOn
  have hSr : range S = (W.collar '' {q | Manifold.halfLineCoord q.1 < 1})ᶜ := by
    rw [← hΦ0]
    exact Manifold.range_collarTwist_of_strictMono W.injective_collar Φ hmono h0
  have hScore : ∀ w, S w ∈ W.core := fun w hw => by
    obtain ⟨q, hq, hqw⟩ := W.boundary_eq.le hw
    exact (hSr.le (mem_range_self w)) ⟨q, show _ < (1 : ℝ) from
      (show Manifold.halfLineCoord q.1 = 0 from hq).trans_lt zero_lt_one, hqw⟩
  let G : W.carrier → M.carrier := ι ∘ invFun j
  have hGj : ∀ a, G (j a) = ι a := fun a => congrArg ι (leftInverse_invFun hji a)
  have hG : ∀ w ∈ W.core, IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) (𝓡 4) ∞ G w ∧
      oW.PreservesAt M.orientation G w := fun w hw => by
    obtain ⟨a, rfl⟩ := hjr.ge hw
    have hl := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hjd a) (hιd a)
      (Filter.Eventually.of_forall hGj)
    refine ⟨hl, Manifold.Orientation.PreservesAt.of_comp_right (hjo a) ?_
      (hl.mdifferentiableAt (by simp)) ((hjd a).mdifferentiableAt (by simp))⟩
    rw [show G ∘ j = ι from funext hGj]
    exact hιo a
  have hGi : InjOn G W.core := fun w hw w' hw' h => by
    obtain ⟨a, rfl⟩ := hjr.ge hw
    obtain ⟨a', rfl⟩ := hjr.ge hw'
    rw [hGj, hGj] at h
    rw [hιi h]
  let k : C(W.carrier, M.carrier) := ⟨G ∘ S, continuous_iff_continuousAt.2 fun w =>
    ((hG _ (hScore w)).1.contMDiffAt.continuousAt).comp hSc.continuousAt⟩
  have hd : ∀ w ∈ W.core, IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) (𝓡 4) ∞ k w ∧
      oW.PreservesAt M.orientation k w := fun w hw => by
    have hw' : w ∉ W.collar '' {q | Manifold.halfLineCoord q.1 = 0} := fun h =>
      hw (W.boundary_eq.ge h)
    have h₁ := Manifold.isLocalDiffeomorphAt_collarTwist_of_notMem_zero
      W.isLocalDiffeomorph_collar W.injective_collar Φ hmono h0 hR hw'
    exact ⟨IsLocalDiffeomorphAt.comp (𝓡 4) M.carrier h₁ (hG _ (hScore w)).1,
      Manifold.Orientation.PreservesAt.comp (g := G) (f := S) (hG _ (hScore w)).2
        (oW.preservesAt_collarTwist_of_notMem_zero W.isLocalDiffeomorph_collar
          W.injective_collar Φ hmono h0 hR hw')
        ((hG _ (hScore w)).1.mdifferentiableAt (by simp)) (h₁.mdifferentiableAt (by simp))⟩
  have himg : k '' W.core = ι '' (A.endMap '' {p | 0 ≤ p.1})ᶜ := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨a, ha⟩ := hjr.ge (hScore w)
      refine ⟨a, ?_, (hGj a).symm.trans (congrArg G ha)⟩
      rintro ⟨⟨t, y⟩, ht, rfl⟩
      rw [hend] at ha
      by_cases hq : w ∈ range W.collar
      · obtain ⟨q, rfl⟩ := hq
        rw [show S (W.collar q) = W.collar (Manifold.halfLineMap Φ q.1, q.2) from
          Manifold.collarTwist_apply W.injective_collar Φ q] at ha
        have hc := congrArg (fun p => Manifold.halfLineCoord p.1) (W.injective_collar ha)
        simp only [Manifold.halfLineCoord_mk_of_nonneg (Real.exp_pos _).le,
          Manifold.halfLineCoord_map (hnn _ (Manifold.halfLineCoord_nonneg q.1))] at hc
        have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 ht)
        rw [hc, ← hΦ0, hmono.le_iff_le] at hle
        exact hw ((W.collar_mem_boundary_iff q.1 q.2).2
          (le_antisymm hle (Manifold.halfLineCoord_nonneg q.1)))
      · rw [show S w = w from Manifold.collarTwist_of_notMem_range hq Φ] at ha
        exact hq ⟨_, ha⟩
    · rintro ⟨a, ha, rfl⟩
      have hend' : ∀ q, j a = W.collar q → 1 < Manifold.halfLineCoord q.1 := fun q hq => by
        by_contra hlt
        obtain ⟨y, hy⟩ := he q.2
        have hpos : 0 < Manifold.halfLineCoord q.1 :=
          (Manifold.halfLineCoord_nonneg q.1).lt_of_ne fun h =>
            hjr.le (mem_range_self a) (hq ▸ (W.collar_mem_boundary_iff q.1 q.2).2 h.symm)
        refine ha ⟨(-Real.log (Manifold.halfLineCoord q.1), y), ?_, hji ?_⟩
        · exact neg_nonneg.2 (Real.log_nonpos hpos.le (not_lt.1 hlt))
        · rw [hend, neg_neg, Real.exp_log hpos, Manifold.halfLineMk_coord, hy, hq]
      obtain ⟨w, hw⟩ : j a ∈ range S := hSr.ge fun ⟨q, hq, hqa⟩ =>
        (hend' q hqa.symm).not_gt hq
      refine ⟨w, fun hwb => ?_, (congrArg G hw).trans (hGj a)⟩
      obtain ⟨q, hq, rfl⟩ := W.boundary_eq.le hwb
      rw [show S (W.collar q) = W.collar (Manifold.halfLineMap Φ q.1, q.2) from
        Manifold.collarTwist_apply W.injective_collar Φ q] at hw
      have h1 := hend' _ hw.symm
      rw [Manifold.halfLineCoord_map (hnn _ (Manifold.halfLineCoord_nonneg q.1)),
        show Manifold.halfLineCoord q.1 = 0 from hq, hΦ0] at h1
      exact lt_irrefl _ h1
  obtain ⟨V, _, _, _, _, _, oV, kV, hVi, hkVi, hdV⟩ := exists_closed_containing hoW
  have hOV : IsOrientation fun (z : singularChain V 4) x => Manifold.IsLocalCycleAt oV z x :=
    Manifold.isOrientation_isLocalCycleAt oV (BordismB.Bounding.finrank_model hE) (by norm_num) hVi
  have hV₁ := W.signature_eq_sigPos_sub_sigNeg hE hVi hOV oW kV hkVi hdV hs
  -- the interior as an open manifold of its own
  let C : Opens W.carrier :=
    ⟨W.core, (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isOpen_compl⟩
  have hCi : ∀ w : C, ((𝓡∂ 1).prod I).IsInteriorPoint w := fun w =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2
      ((ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_right w.2)
  have hOC : IsOrientation fun (z : singularChain C 4) x =>
      Manifold.IsLocalCycleAt (oW.restrictOpens C) z x :=
    Manifold.isOrientation_isLocalCycleAt _ (BordismB.Bounding.finrank_model hE) (by norm_num) hCi
  have hval : ∀ w : C, IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞
      (Subtype.val : C → W.carrier) w := fun w => Manifold.isLocalDiffeomorph_subtype_val C w
  have : IsManifold ((𝓡∂ 1).prod I) 1 C := IsManifold.of_le (n := ∞) (by simp)
  have : LocallyConnectedSpace C := C.2.locallyConnectedSpace
  let c₁ : C(C, V) := ⟨fun w => kV w, kV.continuous.comp continuous_subtype_val⟩
  let c₂ : C(C, M.carrier) := ⟨fun w => k w, k.continuous.comp continuous_subtype_val⟩
  have hl₁ : IsLocalDiffeomorph ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ c₁ := fun w =>
    IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod I) V (hval w) (hdV _ w.2).1
  have hl₂ : IsLocalDiffeomorph ((𝓡∂ 1).prod I) (𝓡 4) ∞ c₂ := fun w =>
    IsLocalDiffeomorphAt.comp (𝓡 4) M.carrier (hval w) (hd _ w.2).1
  have hι₁ : Topology.IsOpenEmbedding c₁ := .of_continuous_injective_isOpenMap c₁.continuous
    (fun a b h => Subtype.ext (hkVi h)) hl₁.isOpenMap
  have hι₂ : Topology.IsOpenEmbedding c₂ := .of_continuous_injective_isOpenMap c₂.continuous
    (fun a b h => Subtype.ext (hSi (hGi (hScore _) (hScore _) h))) hl₂.isOpenMap
  have hor₁ := mapsOrientation_of_dense (o := oW.restrictOpens C) (o' := oV) (n := 4)
    (BordismB.Bounding.finrank_model hE) (BordismB.Bounding.finrank_model hE) (by norm_num) hCi
    hVi hι₁ dense_univ fun w _ => ⟨(hl₁ w).mdifferentiableAt (by simp),
      Manifold.Orientation.PreservesAt.comp (g := kV) (f := Subtype.val) (hdV _ w.2).2
        (oW.restrictOpens_preserves C w) ((hdV _ w.2).1.mdifferentiableAt (by simp))
        ((hval w).mdifferentiableAt (by simp))⟩
  have hor₂ := mapsOrientation_of_dense (o := oW.restrictOpens C) (o' := M.orientation) (n := 4)
    (BordismB.Bounding.finrank_model hE) finrank_euclideanSpace_fin (by norm_num) hCi
    (fun _ => BoundarylessManifold.isInteriorPoint) hι₂ dense_univ fun w _ =>
      ⟨(hl₂ w).mdifferentiableAt (by simp),
      Manifold.Orientation.PreservesAt.comp (g := k) (f := Subtype.val) (hd _ w.2).2
        (oW.restrictOpens_preserves C w) ((hd _ w.2).1.mdifferentiableAt (by simp))
        ((hval w).mdifferentiableAt (by simp))⟩
  have h := signatureIn_range_eq hOV (isOrientation_four M) hOC (by norm_num) (k := 1 + 1) rfl
    even_two hι₁ hor₁ hι₂ hor₂
  rw [show range c₂ = k '' W.core from (image_eq_range k W.core).symm, himg,
    show range c₁ = kV '' W.core from (image_eq_range kV W.core).symm] at h
  exact hV₁.trans h

variable {P' : Type} [TopologicalSpace P'] [ChartedSpace H P'] [IsManifold I ∞ P']
  {o' : Manifold.Orientation I P'}

omit [Nonempty Y.carrier] in
/-- The interior of a part, read in the part. -/
theorem exists_restrict_interior {W : Bounding I P o} {U : Opens W.carrier}
    (hU : IsClosed (U : Set W.carrier)) {e : Y.carrier → P}
    (hUe : ∀ x, x ∈ W.boundaryPart U ↔ x ∈ range e) {A : Filling Y} {j : A.carrier → W.carrier}
    (hA : IsInterior W U e A j) :
    ∃ (e₀ : Y.carrier → W.boundaryPart U) (j₀ : A.carrier → (W.restrict U hU).carrier),
      Surjective e₀ ∧ IsLocalDiffeomorph (𝓡 4) ((𝓡∂ 1).prod I) ∞ j₀ ∧ Injective j₀ ∧
      A.orientation.Preserves (W.restrict U hU).orientation j₀ ∧
      range j₀ = (W.restrict U hU).core ∧ ∀ t y, j₀ (A.endMap (t, y)) =
        (W.restrict U hU).collar (Manifold.halfLineMk (Real.exp (-t)), e₀ y) := by
  have hmem : ∀ a, j a ∈ U := fun a => (hA.range_eq.le (mem_range_self a)).1
  let j₀ : A.carrier → U := fun a => ⟨j a, hmem a⟩
  have hd : IsLocalDiffeomorph (𝓡 4) ((𝓡∂ 1).prod I) ∞ j₀ := fun a =>
    Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt (f := j₀)
      (Manifold.isLocalDiffeomorph_subtype_val U _) (hA.isLocalDiffeomorph a)
      (hA.isLocalDiffeomorph.contMDiff.continuous.subtype_mk hmem).continuousAt
  have ho : A.orientation.Preserves (W.orientation.restrictOpens U) j₀ := fun a =>
    Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
      (W.orientation.restrictOpens_preserves U _) (hA.preserves a)
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
      ((hd a).mdifferentiableAt (by simp))
  refine ⟨fun y => ⟨e y, (hUe _).2 (mem_range_self y)⟩, j₀, fun x => ?_, hd,
    fun a b h => hA.injective (congrArg Subtype.val h), ho, ?_,
    fun t y => Subtype.ext (hA.apply_endMap t y)⟩
  · obtain ⟨y, hy⟩ := (hUe x).1 x.2
    exact ⟨y, Subtype.ext hy⟩
  · show range j₀ = (((𝓡∂ 1).prod I).boundary U)ᶜ
    rw [ModelWithCorners.boundary_open]
    ext w
    constructor
    · rintro ⟨a, rfl⟩ h
      exact (hA.range_eq.le (mem_range_self a)).2 h
    · intro hw
      obtain ⟨a, ha⟩ := hA.range_eq.ge ⟨w.2, hw⟩
      exact ⟨a, Subtype.ext ha⟩

/-- **The double of two interiors** has as signature the difference of the signatures of the
bounding manifolds, whose models may differ. -/
theorem signature_double_eq_sub_of_range_core {E' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {P' : Type} [TopologicalSpace P'] [ChartedSpace H' P']
    [IsManifold I' ∞ P'] {o' : Manifold.Orientation I' P'} (hE : finrank ℝ E = 3)
    (hE' : finrank ℝ E' = 3) {W : Bounding I P o} {W' : Bounding I' P' o'} {e₁ : Y.carrier → P}
    {e₂ : Y.carrier → P'} (he₁ : Surjective e₁)
    (he₂ : Surjective e₂) {A B : Filling Y} {j₁ : A.carrier → W.carrier}
    {j₂ : B.carrier → W'.carrier} (hd₁ : IsLocalDiffeomorph (𝓡 4) ((𝓡∂ 1).prod I) ∞ j₁)
    (hi₁ : Injective j₁) (ho₁ : A.orientation.Preserves W.orientation j₁)
    (hr₁ : range j₁ = W.core)
    (hend₁ : ∀ t y, j₁ (A.endMap (t, y)) =
      W.collar (Manifold.halfLineMk (Real.exp (-t)), e₁ y))
    (hd₂ : IsLocalDiffeomorph (𝓡 4) ((𝓡∂ 1).prod I') ∞ j₂) (hi₂ : Injective j₂)
    (ho₂ : B.orientation.Preserves W'.orientation j₂) (hr₂ : range j₂ = W'.core)
    (hend₂ : ∀ t y, j₂ (B.endMap (t, y)) =
      W'.collar (Manifold.halfLineMk (Real.exp (-t)), e₂ y))
    {s s' : ℤ} (hs : Manifold.IsSignature 1 W.orientation s)
    (hs' : Manifold.IsSignature 1 W'.orientation s') :
    signature (A.double B) = s - s' := by
  let D := A.doubleGluing B
  set O := isOrientation_four (A.double B)
  have h₁ := signature_eq_signatureIn_image hE he₁ hd₁ hi₁ ho₁ hr₁ hend₁
    (A.isLocalDiffeomorph_inl_double B) D.inl_injective (A.preserves_inl_double B) (.inl rfl) hs
  have h₂ := signature_eq_signatureIn_image hE' he₂ hd₂ hi₂
    (Manifold.Orientation.preserves_neg_neg_iff.2 ho₂) hr₂ hend₂
    (A.isLocalDiffeomorph_inr_double B) D.inr_injective (A.preserves_inr_double B) (.inr rfl)
    hs'.neg_orientation
  let UA : Set (A.double B).carrier := D.inl '' (A.endMap '' {p | 0 ≤ p.1})ᶜ
  let UB : Set (A.double B).carrier := D.inr '' (B.endMap '' {p | 0 ≤ p.1})ᶜ
  have hUA : IsOpen UA :=
    D.isOpenEmbedding_inl.isOpenMap _ (A.isClosed_image_ge 0).isOpen_compl
  have hUB : IsOpen UB :=
    D.isOpenEmbedding_inr.isOpenMap _ (B.isClosed_image_ge 0).isOpen_compl
  let c : ℝ × Y.carrier → (A.double B).carrier := D.inl ∘ A.endMap
  have hc : Topology.IsOpenEmbedding c := D.isOpenEmbedding_inl.comp A.isOpenEmbedding_endMap
  have hdisj : Disjoint UA UB := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    obtain ⟨⟨⟨t, y⟩, rfl⟩, hσ⟩ := D.inl_eq_inr_iff.1 hab.symm
    obtain rfl : B.endMap (-t, y) = b := (A.flipMap_endMap B t y).symm.trans hσ
    rcases le_total 0 t with ht | ht
    · exact ha ⟨(t, y), ht, rfl⟩
    · exact hb ⟨(-t, y), neg_nonneg.2 ht, rfl⟩
  have hcov : UA ∪ UB ∪ range c = univ := eq_univ_of_forall fun x => by
    obtain ⟨a | b, rfl⟩ := D.surjective_proj x
    · by_cases h : a ∈ range A.endMap
      · obtain ⟨p, rfl⟩ := h
        exact .inr ⟨p, rfl⟩
      · exact .inl (.inl ⟨a, fun ⟨p, _, hp⟩ => h ⟨p, hp⟩, rfl⟩)
    · by_cases h : b ∈ range B.endMap
      · obtain ⟨⟨t, y⟩, rfl⟩ := h
        refine .inr ⟨(-t, y), ?_⟩
        show D.inl (A.endMap (-t, y)) = D.inr (B.endMap (t, y))
        rw [← A.inr_endMap B (-t) y, neg_neg]
      · exact .inl (.inr ⟨b, fun ⟨p, _, hp⟩ => h ⟨p, hp⟩, rfl⟩)
  let f := hc.isEmbedding.toHomeomorph
  let G : C(unitInterval × range c, (A.double B).carrier) :=
    ⟨fun q => c ((1 - (q.1 : ℝ)) * (f.symm q.2).1 - (q.1 : ℝ), (f.symm q.2).2),
      hc.continuous.comp (by fun_prop)⟩
  have hG0 : ∀ x : range c, G (0, x) = x := fun x => by
    show c _ = x.1
    simp only [Set.Icc.coe_zero, sub_zero, one_mul]
    exact congrArg Subtype.val (f.apply_symm_apply x)
  have hG1 : ∀ x : range c, G (1, x) ∈ UA ∪ UB := fun x => by
    refine .inl ⟨A.endMap (-1, (f.symm x).2), ?_, ?_⟩
    · rintro ⟨p, hp, hpe⟩
      rw [A.injective_endMap hpe] at hp
      exact absurd (show (0 : ℝ) ≤ -1 from hp) (by norm_num)
    · show c _ = c _
      simp
  have hsum := signatureIn_univ_eq_add O (by norm_num) (k := 1 + 1) rfl even_two hUA hUB
    hc.isOpen_range hcov hdisj G hG0 hG1
  rw [signatureIn_univ O (by norm_num) (k := 1 + 1) rfl even_two, ← h₁, ← h₂] at hsum
  refine (signature_eq_sigPos_sub_sigNeg _).trans ?_
  refine hsum.trans ?_
  omega

/-- **The interiors of two parts differ by a class whose signature is the difference of their
signatures.** -/
theorem signatureHom_delta_eq_sub_of_isInterior {W : Bounding I P o} {W' : Bounding I P' o'}
    (hE : finrank ℝ E = 3) {U : Opens W.carrier} (hU : IsClosed (U : Set W.carrier))
    {U' : Opens W'.carrier} (hU' : IsClosed (U' : Set W'.carrier)) {e : Y.carrier → P}
    {e' : Y.carrier → P'} (hUe : ∀ x, x ∈ W.boundaryPart U ↔ x ∈ range e)
    (hUe' : ∀ x, x ∈ W'.boundaryPart U' ↔ x ∈ range e') {A B : Filling Y}
    {j : A.carrier → W.carrier} {j' : B.carrier → W'.carrier} (hA : IsInterior W U e A j)
    (hB : IsInterior W' U' e' B j') {s s' : ℤ}
    (hs : Manifold.IsSignature 1 (W.orientation.restrictOpens U) s)
    (hs' : Manifold.IsSignature 1 (W'.orientation.restrictOpens U') s') :
    signatureHom (A.delta B) = s - s' := by
  obtain ⟨e₁, j₁, he₁, hd₁, hi₁, ho₁, hr₁, hend₁⟩ := exists_restrict_interior hU hUe hA
  obtain ⟨e₂, j₂, he₂, hd₂, hi₂, ho₂, hr₂, hend₂⟩ := exists_restrict_interior hU' hUe' hB
  exact (signatureHom_mk _).trans (signature_double_eq_sub_of_range_core hE hE he₁ he₂
    hd₁ hi₁ ho₁ hr₁ hend₁ hd₂ hi₂ ho₂ hr₂ hend₂ hs hs')

/-- **Interiors of parts with equal signatures differ by a class of signature zero.** -/
theorem signatureHom_delta_eq_zero_of_isInterior {W : Bounding I P o} {W' : Bounding I P' o'}
    (hE : finrank ℝ E = 3) {U : Opens W.carrier} (hU : IsClosed (U : Set W.carrier))
    {U' : Opens W'.carrier} (hU' : IsClosed (U' : Set W'.carrier)) {e : Y.carrier → P}
    {e' : Y.carrier → P'} (hUe : ∀ x, x ∈ W.boundaryPart U ↔ x ∈ range e)
    (hUe' : ∀ x, x ∈ W'.boundaryPart U' ↔ x ∈ range e') {A B : Filling Y}
    {j : A.carrier → W.carrier} {j' : B.carrier → W'.carrier} (hA : IsInterior W U e A j)
    (hB : IsInterior W' U' e' B j') {s : ℤ}
    (hs : Manifold.IsSignature 1 (W.orientation.restrictOpens U) s)
    (hs' : Manifold.IsSignature 1 (W'.orientation.restrictOpens U') s) :
    signatureHom (A.delta B) = 0 := by
  rw [signatureHom_delta_eq_sub_of_isInterior hE hU hU' hUe hUe' hA hB hs hs', sub_self]

/-- The case of whole bounding manifolds of one three-manifold. -/
theorem signature_double_eq_sub {W W' : Bounding (𝓡 3) Y.carrier Y.orientation} {A B : Filling Y}
    {j : A.carrier → W.carrier} {j' : B.carrier → W'.carrier} (hA : IsInterior W univ id A j)
    (hB : IsInterior W' univ id B j') {s s' : ℤ} (hs : Manifold.IsSignature 1 W.orientation s)
    (hs' : Manifold.IsSignature 1 W'.orientation s') :
    signature (A.double B) = s - s' :=
  signature_double_eq_sub_of_range_core finrank_euclideanSpace_fin finrank_euclideanSpace_fin
    surjective_id surjective_id
    hA.isLocalDiffeomorph hA.injective hA.preserves
    (hA.range_eq.trans (compl_eq_univ_sdiff _).symm) hA.apply_endMap
    hB.isLocalDiffeomorph hB.injective hB.preserves
    (hB.range_eq.trans (compl_eq_univ_sdiff _).symm) hB.apply_endMap hs hs'

end BordismPresentation.Signature

end
