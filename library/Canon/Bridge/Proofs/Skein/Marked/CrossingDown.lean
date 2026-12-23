/-
Crossings of links are crossings of tangles.
-/
import Canon.Bridge.Proofs.Skein.Marked.CrossingBack
import Canon.Bridge.Proofs.Skein.Marked.CrossingColumn
import Canon.Bridge.Proofs.Skein.Marked.TripleGood
import Canon.Bridge.Proofs.Skein.Marked.TrivialLoop
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Triple

/-!
# Crossings of links are crossings of tangles

The ball of a skein triple is moved onto the exact box of a column, where the crossing has an axis
which is vertical along both strands.  Its lowered axis is a crossing in the column; the curves of
its two smoothings there, in the profile of the standard smoothings, are by surgery the axes of
the other two links.

## Main results

* `Skein.MarkedBridge.over_closedBox_of_agrees`: pictures which are axial outside the middle.
* `Skein.MarkedBridge.exists_smoothingAxis`: the link of a smoothing of the lowered crossing.
* `Skein.MarkedBridge.exists_kauffmanTriple_of_isSkeinTriple`.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open Skein.OtherBridge (smoothingCores)
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

open KRel

section Pictures

variable {S : Canon.MarkedSurface} {ψ : EuclideanSpace ℝ (Fin 2) → S.punctured} {r₀ r : ℝ}
  {K : Set (FramedPoint S.punctured)} {E E' : Set ((S.punctured × ℝ) × ℤˣ)}
  {M M' : Set (EuclideanSpace ℝ (Fin 3))} {α β : Canon.Skein.StatedTangle S.punctured}

/-- A low point is in the open cube or outside the middle. -/
theorem mem_modelBox_or_far {q : EuclideanSpace ℝ (Fin 3)} (h2 : |q 2| ≤ 1 / 8) :
    q ∈ modelBox ∨ 3 / 4 < |q 0| ∨ 3 / 4 < |q 1| := by
  by_cases h : 3 / 4 < |q 0| ∨ 3 / 4 < |q 1|
  · exact .inr h
  rw [not_or, not_lt, not_lt] at h
  refine .inl fun i => ?_
  fin_cases i
  exacts [h.1.trans_lt (by norm_num), h.2.trans_lt (by norm_num), h2.trans_lt (by norm_num)]

/-- **Two pictures in a column which are axial outside the middle**: over the closed box the
second tangle is its picture and away from it the two tangles are one. -/
theorem over_closedBox_of_agrees (hψ : IsPlaneChartMap ψ)
    (hK : IsColumn (ψ ∘ planePoint) modelBox r₀ r K) (hM : IsAxialOutside M)
    (hM' : IsAxialOutside M')
    (hα : AgreesInColumn (ψ ∘ planePoint) modelBox r₀ r K E M ∅ α)
    (hβ : AgreesInColumn (ψ ∘ planePoint) modelBox r₀ r K E' M' ∅ β)
    (hover : α.support ∩ Bundle.TotalSpace.proj ⁻¹' (column (ψ ∘ planePoint) r₀ r '' closedBox) =
      columnPoint ψ r₀ r '' (M ∩ closedBox)) :
    β.support ∩ Bundle.TotalSpace.proj ⁻¹' (column (ψ ∘ planePoint) r₀ r '' closedBox) =
        columnPoint ψ r₀ r '' (M' ∩ closedBox) ∧
      β.support \ Bundle.TotalSpace.proj ⁻¹' (column (ψ ∘ planePoint) r₀ r '' closedBox) =
        α.support \ Bundle.TotalSpace.proj ⁻¹' (column (ψ ∘ planePoint) r₀ r '' closedBox) := by
  set P := Bundle.TotalSpace.proj (E := (TangentSpace thickeningModel : S.punctured × ℝ → Type _))
    ⁻¹' (column (ψ ∘ planePoint) r₀ r '' closedBox)
  have hinj := column_injective (c := r₀) hψ hK.1.ne'
  have hP : ∀ q ∈ closedBox, columnPoint ψ r₀ r q ∈ P := fun q hq => ⟨q, hq, rfl⟩
  have hsub : modelBox ⊆ closedBox := fun q hq i => (hq i).le
  have hpiece : ∀ N : Set (EuclideanSpace ℝ (Fin 3)),
      columnPiece (ψ ∘ planePoint) r₀ r (N ∩ modelBox) ⊆ P := by
    intro N
    rw [columnPiece_eq]
    rintro _ ⟨q, hq, rfl⟩
    exact hP q (hsub hq.2)
  refine ⟨Subset.antisymm ?_ ?_, ?_⟩
  · rintro z ⟨hz, hzP⟩
    rcases hβ.1.subset hz with hzK | hz'
    · obtain ⟨q, hq, rfl⟩ := hover.subset ⟨hα.1.symm.subset (.inl hzK), hzP⟩
      refine ⟨q, ⟨?_, hq.2⟩, rfl⟩
      rcases mem_modelBox_or_far (hM.1 q hq.1) with h | h
      · exact absurd ⟨_, ⟨_, hzK, rfl⟩, q, h, rfl⟩ (not_disjoint_iff.2 · hK.2.2.2)
      · exact (hM'.2 q h).2 ((hM.2 q h).1 hq.1)
    · rw [columnPiece_eq] at hz'
      obtain ⟨q, hq, rfl⟩ := hz'
      exact ⟨q, ⟨hq.1, hsub hq.2⟩, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨hβ.1.symm.subset ?_, hP q hq.2⟩
    by_cases h : q ∈ modelBox
    · exact .inr (mem_image_of_mem (columnPoint ψ r₀ r) ⟨hq.1, h⟩)
    have hf := (mem_modelBox_or_far (hM'.1 q hq.1)).resolve_left h
    have hz := (hover.symm.subset ⟨q, ⟨(hM.2 q hf).2 ((hM'.2 q hf).1 hq.1), hq.2⟩, rfl⟩).1
    rcases hα.1.subset hz with hzK | hz'
    · exact .inl hzK
    · rw [columnPiece_eq] at hz'
      obtain ⟨q', hq', e⟩ := hz'
      exact absurd (hinj (congrArg Bundle.TotalSpace.proj e) ▸ hq'.2) h
  · rw [hβ.1, hα.1, union_sdiff_distrib, union_sdiff_distrib, sdiff_eq_empty.2 (hpiece M'),
      sdiff_eq_empty.2 (hpiece M)]

end Pictures

/-- The sign of a smoothing is one of the two. -/
theorem smoothingSign_mem (η : Bool) :
    (if η then (-1 : ℝ) else 1) = 1 ∨ (if η then (-1 : ℝ) else 1) = -1 := by
  cases η <;> simp

variable {S : Canon.MarkedSurface} {B : Set S.carrier}

/-- A tangle with the signed ends of one with ends over `B` has ends over `B`. -/
theorem EndsOver.of_statedEnds_eq {α β : Canon.Skein.StatedTangle S.punctured}
    (h : EndsOver S B α) (e : β.statedEnds = α.statedEnds) : EndsOver S B β := fun p => by
  obtain ⟨q, hq⟩ := e.subset ⟨p, rfl⟩
  show ((β.endPoint p).proj.1 : S.carrier) ∈ B
  have hp : (α.endPoint q).proj = (β.endPoint p).proj := congrArg Prod.fst hq
  exact hp ▸ h q

variable {ψ : EuclideanSpace ℝ (Fin 2) → S.punctured} {r₀ r : ℝ}

/-- A raised point is over a point of the box exactly when the point is in the column. -/
theorem proj_raise_eq_boxChart_iff (hr : 0 < r) (h0 : 0 ≤ r₀ - 4 * r) (h1 : r₀ + 4 * r ≤ 1)
    {z : FramedPoint S.punctured} (hz : z.height ∈ Ioo (0 : ℝ) 1)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : |q 2| ≤ 1) :
    (raisePoint (inclPoint z)).proj = boxChart ψ r₀ r q ↔
      z.proj = column (ψ ∘ planePoint) r₀ r q := by
  rw [← injective_squashMap.eq_iff, squashMap_boxChart hr h0 h1 hq]
  refine (iff_of_eq (congrArg (· = _)
    (congrArg Bundle.TotalSpace.proj (squashPoint_raisePoint_inclPoint hz)))).trans
      ⟨fun e => ?_, fun e => congrArg (inclMap S.punctured) e⟩
  exact Prod.ext (Subtype.ext (congrArg (fun y : S.carrier × ℝ => y.1) e))
    (congrArg (fun y : S.carrier × ℝ => y.2) e)

variable {T : MarkedCurves S.carrier B} {c : Fin T.numLoops → ℝ × ℝ → S.carrier × ℝ}
  {a : Fin T.numArcs → ℝ × ℝ → S.carrier × ℝ} {ι : Fin 2 → Fin T.numLoops ⊕ Fin T.numArcs}
  {τ v e : Fin 2 → ℝ}

/-- **The link of a smoothing of the lowered crossing.** -/
theorem exists_smoothingAxis [T2Space S.carrier] [CompactSpace S.carrier] (hB : IsDual S B)
    (o : Manifold.Orientation (𝓡∂ 2) S.carrier) (hψ : IsPlaneChartMap ψ)
    (hχ : IsVerticalChart o (boxChart ψ r₀ r)) (hr : 0 < r) (h0 : 0 ≤ r₀ - 4 * r)
    (h1 : r₀ + 4 * r ≤ 1) (hg : IsGoodParam B c a)
    (hmid : ∀ j b, (a j (endTime b, 0)).1 ∈ B) (hT : IsAxis B c a T.loop T.arc)
    (hw : ∀ k, IsCrossWindow c a (boxChart ψ r₀ r ∘ cubeMap (1 / 3)) k (ι k) (τ k) (v k) (e k))
    (hvec : ∀ k, ∀ X ∈ Icc (-3 : ℝ) 3, curveVector T.loop T.arc (ι k) (τ k + v k * X) =
      (0, r / squashSpeed ((boxChart ψ r₀ r ∘ cubeMap (1 / 3)) (crossStrip k (X, 0))).2))
    (hset : bandSystemSet c a ∩ (boxChart ψ r₀ r ∘ cubeMap (1 / 3)) '' standardBall =
      (boxChart ψ r₀ r ∘ cubeMap (1 / 3)) '' (crossingTangle ∩ standardBall))
    {K : Set (FramedPoint S.punctured)} {E : Set ((S.punctured × ℝ) × ℤˣ)}
    (hK : IsColumn (ψ ∘ planePoint) modelBox r₀ r K)
    (hα : AgreesInColumn (ψ ∘ planePoint) modelBox r₀ r K E crossingModel ∅ (T.toTangle hB))
    (η : Bool) {γ : Canon.Skein.StatedTangle S.punctured}
    (hγ : AgreesInColumn (ψ ∘ planePoint) modelBox r₀ r K E
      (profileModel (if η then (-1 : ℝ) else 1) (cubeExcess (1 / 3)) (cubePlane (1 / 3))) ∅ γ)
    (eγ : EndsOver S B γ) :
    ∃ (c' : Fin γ.numLoops → ℝ × ℝ → S.carrier × ℝ) (a' : Fin γ.numArcs → ℝ × ℝ → S.carrier × ℝ),
      IsGoodParam B c' a' ∧ IsAxis B c' a' (curvesOf hB γ eγ).loop (curvesOf hB γ eγ).arc ∧
      bandSystemSet c' a' = smoothedSet c a (boxChart ψ r₀ r ∘ cubeMap (1 / 3)) η := by
  set G := boxChart ψ r₀ r ∘ cubeMap (1 / 3)
  set M := profileModel (if η then (-1 : ℝ) else 1) (cubeExcess (1 / 3)) (cubePlane (1 / 3))
  set P := Bundle.TotalSpace.proj (E := (TangentSpace thickeningModel : S.punctured × ℝ → Type _))
    ⁻¹' (column (ψ ∘ planePoint) r₀ r '' closedBox)
  have hk : (1 : ℝ) / 8 ≤ 1 / 3 := by norm_num
  have hinj : Injective (boxChart ψ r₀ r) := hχ.1.1.injective
  obtain ⟨hin, hout⟩ := over_closedBox_of_agrees hψ hK isAxialOutside_crossingModel
    (isAxialOutside_profileModel (smoothingSign_mem η) hk le_rfl) hα hγ
    (toTangle_over_closedBox hB hr h0 h1 hg hmid hT hw hvec hset hinj)
  -- the ball is the closed box
  have hball : G '' standardBall = boxChart ψ r₀ r '' closedBox := by
    rw [image_comp, cubeMap_image_standardBall hk]
    norm_num [closedBox]
  have hcores : cubeMap (1 / 3) '' (smoothingCores (if η then (-1 : ℝ) else 1) ∩ standardBall) =
      M ∩ closedBox := by
    rw [image_inter (bijective_cubeMap hk).1, cubeMap_image_smoothingCores (by norm_num),
      cubeMap_image_standardBall hk]
    norm_num [closedBox, M]
  have hGs : ContMDiff (𝓡 3) thickeningModel ∞ G :=
    hχ.1.2.1.comp (contDiff_cubeMap _).contMDiff
  have hGb : ∀ p, Bijective (mfderiv (𝓡 3) thickeningModel G p) := fun p => by
    rw [mfderiv_comp p (hχ.1.2.1.mdifferentiableAt (by simp))
      ((contDiff_cubeMap _).contMDiff.mdifferentiableAt (n := ∞) (by simp))]
    exact (hχ.1.bijective_mfderiv _).comp ((isPositiveEmbedding_cubeMap hk).bijective_mfderiv p)
  have H : IsBallCrossing c a G := by
    refine ⟨hg.1.1, hχ.1.1.comp (isPositiveEmbedding_cubeMap hk).1, hGs, hGb, fun p => ?_,
      fun k => ?_, hset⟩
    · exact isInteriorPoint_prod_real_iff.1 ((hGs.mdifferentiableAt (x := p) (by simp))
        |>.isInteriorPoint_of_surjective_mfderiv (hGb p).2 BoundarylessManifold.isInteriorPoint)
    · obtain ⟨hv, he, h⟩ := hw k
      cases hi : ι k with
      | inl i =>
        rw [hi] at h
        exact .inl ⟨i, τ k, v k, e k, hv, he, fun X hX s hs => (h X hX s hs).2⟩
      | inr j =>
        rw [hi] at h
        exact .inr ⟨j, τ k, v k, e k, hv, he, fun X hX s hs =>
          ⟨(h X hX s hs).1.1, (h X hX s hs).1.2, (h X hX s hs).2⟩⟩
  -- the framed points
  have hfs : framedSet (curvesOf hB γ eγ).loop (curvesOf hB γ eγ).arc =
      (fun z => raisePoint (inclPoint z)) '' γ.support := support_curvesOf hB γ eγ
  have hmemP : ∀ {z : FramedPoint S.punctured}, z.height ∈ Ioo (0 : ℝ) 1 →
      ((raisePoint (inclPoint z)).proj ∈ G '' standardBall ↔ z ∈ P) := by
    intro z hz
    rw [hball]
    exact ⟨fun ⟨q, hq, e⟩ => ⟨q, hq,
      ((proj_raise_eq_boxChart_iff hr h0 h1 hz (hq 2)).1 e.symm).symm⟩, fun ⟨q, hq, e⟩ => ⟨q, hq,
      ((proj_raise_eq_boxChart_iff hr h0 h1 hz (hq 2)).2 e.symm).symm⟩⟩
  have hraise : ∀ {z : FramedPoint S.punctured} {x : Fin T.numLoops ⊕ Fin T.numArcs} {t : ℝ},
      z.height ∈ Ioo (0 : ℝ) 1 → inclPoint z = squashPoint (Sum.elim T.loop T.arc x t) →
      raisePoint (inclPoint z) = Sum.elim T.loop T.arc x t := fun hz e =>
    injective_squashPoint ((squashPoint_raisePoint_inclPoint hz).trans e)
  have houtT : ∀ z ∈ γ.support, z ∉ P → ∃ x, ∃ t ∈ coreDom x,
      raisePoint (inclPoint z) = Sum.elim T.loop T.arc x t := by
    intro z hz hzP
    obtain ⟨x, t, ht, e⟩ := exists_inclPoint_eq_squashPoint hB (hout.subset ⟨hz, hzP⟩).1
    exact ⟨x, t, ht, hraise (height_mem_of_mem_support hz) e⟩
  have hfT : ∀ x, ∀ t ∈ coreDom x, Sum.elim T.loop T.arc x t ∈ T.support := by
    rintro (i | j) t ht
    exacts [.inl (mem_iUnion.2 ⟨i, mem_range_self t⟩),
      .inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ ht⟩)]
  suffices h : ∃ (c' : Fin γ.numLoops → ℝ × ℝ → S.carrier × ℝ)
      (a' : Fin γ.numArcs → ℝ × ℝ → S.carrier × ℝ),
      IsGoodParam B c' a' ∧ IsAxis B c' a' (curvesOf hB γ eγ).loop (curvesOf hB γ eγ).arc ∧
      (∀ j b, (a' j (endTime b, 0)).1 ∈ B) ∧
      bandSystemSet c' a' = bandSystemSet c a \ G '' standardBall ∪
        G '' ((if (if η then (-1 : ℝ) else 1) = 1 then zeroSmoothing else inftySmoothing) ∩
          standardBall) by
    obtain ⟨c', a', hg', hT', -, hs⟩ := h
    refine ⟨c', a', hg', hT', hs.trans ?_⟩
    cases η <;> norm_num [smoothedSet, smoothingPicture]
  refine H.exists_surgery o (T' := curvesOf hB γ eγ) hg hT hmid (smoothingSign_mem η) ?_ ?_ ?_
  · rw [support_curvesOf hB γ eγ]
    refine Subset.antisymm ?_ ?_
    · rintro y ⟨hy, hb⟩
      obtain ⟨x, t, ht, rfl⟩ : ∃ x, ∃ t ∈ coreDom x, Sum.elim T.loop T.arc x t = y := by
        rcases hy with h | h <;> obtain ⟨i, t, hi⟩ := mem_iUnion.1 h
        exacts [⟨.inl i, t, mem_univ _, hi⟩, ⟨.inr i, t, hi.1, hi.2⟩]
      obtain ⟨z, hz, e⟩ := exists_mem_support_toTangle hB ht
      have e' := hraise (height_mem_of_mem_support hz) e
      have hzP : z ∉ P := fun h => hb (by
        rw [mem_preimage, ← e']
        exact (hmemP (height_mem_of_mem_support hz)).2 h)
      exact ⟨⟨z, (hout.symm.subset ⟨hz, hzP⟩).1, e'⟩, hb⟩
    · rintro _ ⟨⟨z, hz, rfl⟩, hb⟩
      obtain ⟨x, t, ht, e⟩ := houtT z hz fun h => hb ((hmemP (height_mem_of_mem_support hz)).2 h)
      refine ⟨?_, hb⟩
      show raisePoint (inclPoint z) ∈ T.support
      rw [e]
      exact hfT x t ht
  · intro p hp
    rw [support_curvesOf hB γ eγ]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, e⟩
      obtain ⟨q, hq, rfl⟩ := hin.subset
        ⟨hz, (hmemP (height_mem_of_mem_support hz)).1 ⟨p, hp, e.symm⟩⟩
      obtain ⟨p', hp', rfl⟩ := hcores.symm.subset hq
      have e' := ((proj_raise_eq_boxChart_iff (ψ := ψ) hr h0 h1 (height_mem_of_mem_support hz)
        (hq.2 2)).2 rfl).symm.trans e
      obtain rfl : p' = p := (bijective_cubeMap hk).1 (hinj e')
      exact hp'.1
    · intro hc
      have hq : cubeMap (1 / 3) p ∈ M ∩ closedBox := hcores.subset (mem_image_of_mem _ ⟨hc, hp⟩)
      obtain ⟨hz, -⟩ := hin.symm.subset ⟨_, hq, rfl⟩
      exact ⟨_, ⟨_, hz, rfl⟩,
        (proj_raise_eq_boxChart_iff hr h0 h1 (height_mem_of_mem_support hz) (hq.2 2)).2 rfl⟩
  · rw [support_curvesOf hB γ eγ]
    rintro _ ⟨z, hz, rfl⟩ p hp e
    obtain ⟨q, -, rfl⟩ := hin.subset
      ⟨hz, (hmemP (height_mem_of_mem_support hz)).1 ⟨p, hp, e.symm⟩⟩
    obtain ⟨d, hd, e'⟩ := exists_mfderiv_cubeMap_vertical hχ hk p
    refine ⟨r / squashSpeed (G p).2 / d,
      div_ne_zero (div_ne_zero hr.ne' (squashSpeed_pos _).ne') hd.ne', ?_⟩
    refine Eq.trans (Prod.ext (smul_zero _).symm ?_)
      (congrArg (fun u : Vec3 => (r / squashSpeed (G p).2 / d) • u) e').symm
    show _ = r / squashSpeed (G p).2 / d * d
    rw [div_mul_cancel₀ _ hd.ne', ← e]
    rfl

omit T c a in
/-- **A skein triple of links gives a Kauffman triple of tangles** which correspond to it. -/
theorem exists_kauffmanTriple_of_isSkeinTriple [T2Space S.carrier] [CompactSpace S.carrier]
    (o : Manifold.Orientation (𝓡∂ 2) S.carrier) (ho : S.orientation = o.toOther)
    (hB : IsDual S B) {e : MarkedLinkClass (𝓡∂ 2) B ≃* (S.linkClasses)ᵐᵒᵖ}
    (he : IsAxisCorrespondence hB e) {Lp L0 Li : MarkedLink (𝓡∂ 2) B}
    (h : MarkedLink.IsSkeinTriple o Lp L0 Li) :
    ∃ α αA αB, CorrespondsTo e Lp α ∧ CorrespondsTo e L0 αA ∧ CorrespondsTo e Li αB ∧
      IsStatedKauffmanTriple S.puncturedOrientation α αA αB := by
  obtain ⟨φ, Lp', L0', Li', hφ, hcp, hc0, hci, ⟨n, m, c, a, hg, hmid, hLp, hov, hun⟩, hpar, sp,
    s0, si, d0, di⟩ := exists_goodTriple o hB.finite h
  obtain ⟨n₀, m₀, c₀, a₀, hg₀, -, hL0⟩ := hpar L0' (by simp)
  obtain ⟨n₁, m₁, c₁, a₁, hg₁, -, hLi⟩ := hpar Li' (by simp)
  rw [hLp] at sp d0 di
  obtain ⟨φ', ψ, r₀, r, Ψ, C, hφ', hψ, hr, h0, h1, hχ, hΨs, hΨb, hΨ0, -, hCi, hfix, hΨ, hg',
    hmid', L, R, ι, τ, v, ε, hax, hw, hvert⟩ :=
    exists_vertical_column o S.punctured hB.interior_subset_punctured hφ hg hmid hov hun sp hg₀ hg₁
      (hL0 ▸ s0) (hLi ▸ si) (hL0 ▸ d0) (hLi ▸ di)
  set G := boxChart ψ r₀ r ∘ cubeMap (1 / 3)
  have hψ' : IsPositivePlaneChart S.puncturedOrientation ψ := by
    rw [show S.puncturedOrientation = o.toOther.restrict S.punctured by
      rw [MarkedSurface.puncturedOrientation, ho]]
    exact hψ
  -- the pictures of the moved links
  have hφball : φ' '' standardBall = φ '' standardBall := by
    rcases hφ' with rfl | rfl
    exacts [rfl, image_comp_crossingTurn_standardBall φ]
  have hφpic : ∀ {Q : Set (EuclideanSpace ℝ (Fin 3))}, (∀ p ∈ Q, crossingTurn p ∈ Q) →
      φ' '' (Q ∩ standardBall) = φ '' (Q ∩ standardBall) := fun hQ => by
    rcases hφ' with rfl | rfl
    exacts [rfl, image_comp_crossingTurn_inter φ hQ]
  have hpic : ∀ {Q : Set (EuclideanSpace ℝ (Fin 3))} {Y : Set (S.carrier × ℝ)},
      (∀ p ∈ Q, crossingTurn p ∈ Q) → Y ∩ φ '' standardBall = φ '' (Q ∩ standardBall) →
      Ψ 1 '' Y ∩ G '' standardBall = G '' (Q ∩ standardBall) := fun {Q Y} hQ hY => by
    have e : ∀ U ⊆ standardBall, Ψ 1 '' (φ' '' U) = G '' U := fun U hU => by
      rw [← image_comp]
      exact EqOn.image_eq fun p hp => hΨ p (hU hp)
    rw [← e _ Subset.rfl, hφball, ← image_inter (hΨb 1).1.1, hY, ← hφpic hQ,
      e _ inter_subset_right]
  have hout : ∀ {Y : Set (S.carrier × ℝ)},
      bandSystemSet c a \ φ '' standardBall = Y \ φ '' standardBall →
      Ψ 1 '' bandSystemSet c a \ G '' standardBall = Ψ 1 '' Y \ G '' standardBall := by
    intro Y hY
    have e : G '' standardBall = Ψ 1 '' (φ '' standardBall) := by
      rw [← hφball, ← image_comp]
      exact (EqOn.image_eq fun p hp => hΨ p hp).symm
    rw [e, ← image_sdiff (hΨb 1).1.1, ← image_sdiff (hΨb 1).1.1, hY]
  have hset : bandSystemSet (fun i q => Ψ 1 (c i q)) (fun j q => Ψ 1 (a j q)) =
      Ψ 1 '' bandSystemSet c a := TangleStack.bandSystemSet_comp (Ψ 1) c a
  have hcr := hpic (fun p hp => crossingTurn_mem_crossingTangle hp) sp
  rw [← hset] at hcr
  -- the stretched axis
  have hax' := isAxis_scale hg' hax (k := 32) (by norm_num)
  let T : MarkedCurves S.carrier B :=
    ⟨n, m, fun i t => scalePoint 32 (L i t), fun j t => scalePoint 32 (R j t), hax'.1⟩
  have hvec : ∀ k, ∀ X ∈ Icc (-3 : ℝ) 3, curveVector T.loop T.arc (ι k) (τ k + v k * X) =
      (0, r / squashSpeed (G (crossStrip k (X, 0))).2) := by
    intro k X hX
    have hk : curveVector T.loop T.arc (ι k) (τ k + v k * X) =
        (32 : ℝ) • curveVector L R (ι k) (τ k + v k * X) := by cases ι k <;> rfl
    rw [hk, hvert k X hX, mfderiv_boxCube_vertical hχ hr h0 h1 (abs_crossStrip_two_le k X),
      Prod.smul_mk, smul_zero, smul_eq_mul]
    refine Prod.ext rfl ?_
    have := (squashSpeed_pos (G (crossStrip k (X, 0))).2).ne'
    change (32 : ℝ) * (r / (32 * squashSpeed (G (crossStrip k (X, 0))).2)) =
      r / squashSpeed (G (crossStrip k (X, 0))).2
    field_simp
  have hinj : Injective (boxChart ψ r₀ r) := hχ.1.1.injective
  obtain ⟨K, hK, hα⟩ := exists_agreesInColumn_crossing (T := T) hB hr h0 h1 hg' hmid' hax' hw hvec
    hψ'.isPlaneChartMap hcr hinj
  obtain ⟨αA, αB, hA, hB', htriple⟩ := exists_smoothings hψ' hK hα
  set α := T.toTangle hB
  have hlink : S.IsLink α := T.isLink_toTangle hB
  -- the smoothings
  have key : ∀ (η : Bool) {L₂ : MarkedLink (𝓡∂ 2) B} {γ : Canon.Skein.StatedTangle S.punctured},
      AgreesInColumn (ψ ∘ Canon.Skein.planePoint) modelBox r₀ r K α.statedEnds
        (profileModel (if η then (-1 : ℝ) else 1) bendExcess 0) ∅ γ →
      L₂.1 ∩ φ '' standardBall = φ '' (smoothingPicture η ∩ standardBall) →
      bandSystemSet c a \ φ '' standardBall = L₂.1 \ φ '' standardBall →
      CorrespondsTo e L₂ γ := by
    intro η L₂ γ hγ hin hd
    have hQ := isProfile_cube (k := 1 / 3) (by norm_num) le_rfl
    have hends : ∀ {δ : Canon.Skein.StatedTangle S.punctured}
        {Q : Set (EuclideanSpace ℝ (Fin 3))},
        AgreesInColumn (ψ ∘ Canon.Skein.planePoint) modelBox r₀ r K α.statedEnds Q ∅ δ →
          δ.statedEnds = α.statedEnds := fun h => h.2.trans (by simp [columnEnds])
    have eγ : EndsOver S B γ := (T.endsOver_toTangle hB).of_statedEnds_eq (hends hγ)
    obtain ⟨δ, hδ, eδ, -⟩ := exists_smoothingMove hψ'.isPlaneChartMap hK (smoothingSign_mem η)
      isProfile_bendExcess hQ hγ eγ
    have hiso : γ.IsIsotopic δ := isIsotopic_of_profiles hψ'.isPlaneChartMap hK
      (smoothingSign_mem η) isProfile_bendExcess hQ hγ hδ
    obtain ⟨c', a', hgs, haxs, hsets⟩ := exists_smoothingAxis (T := T) hB o hψ'.isPlaneChartMap hχ
      hr h0 h1 hg' hmid' hax' hw hvec hcr hK hα η hδ eδ
    obtain ⟨L₃, hL₃, hcl⟩ := exists_markedLink_image hΨs hΨb hΨ0 hCi hfix L₂
    have hturn : ∀ p ∈ smoothingPicture η, crossingTurn p ∈ smoothingPicture η := by
      intro p hp
      cases η
      exacts [crossingTurn_mem_zeroSmoothing hp, crossingTurn_mem_inftySmoothing hp]
    have hL₃' : L₃.1 = bandSystemSet c' a' := by
      rw [hsets, smoothedSet, hset, hout hd, ← hpic hturn hin, ← hL₃, sdiff_union_inter]
    have hδl : S.IsLink δ := hlink.of_statedEnds_eq (hends hδ)
    have hc := correspondsTo_of_isAxis he (T := curvesOf hB δ eδ) (L := L₃) hgs haxs hL₃'
      (hlink.of_statedEnds_eq (hends hγ))
      ((Relation.EqvGen.rel _ _ (isotopyStep_toTangle_curvesOf hB δ eδ hδl.1)).trans _ _ _
        (hiso.symm _ _))
    exact ⟨hc.1, hcl ▸ hc.2⟩
  have hp : CorrespondsTo e Lp' α := by
    obtain ⟨L₃, hL₃, hcl⟩ := exists_markedLink_image hΨs hΨb hΨ0 hCi hfix Lp'
    have hc := correspondsTo_of_isAxis he (T := T) (L := L₃) hg' hax'
      (by rw [hL₃, hLp]; exact hset.symm) hlink (.refl _)
    exact ⟨hc.1, hcl ▸ hc.2⟩
  have hA' := key false (L₂ := L0') (γ := αA) (by
    rw [if_neg Bool.false_ne_true, ← smoothingModel_eq_profileModel,
      ← OtherBridge.smoothingModelA_eq]
    exact hA) s0 d0
  have hB'' := key true (L₂ := Li') (γ := αB) (by
    rw [if_pos rfl, ← smoothingModel_eq_profileModel, ← OtherBridge.smoothingModelB_eq]
    exact hB') si di
  exact ⟨α, αA, αB, ⟨hp.1, hcp ▸ hp.2⟩, ⟨hA'.1, hc0 ▸ hA'.2⟩, ⟨hB''.1, hci ▸ hB''.2⟩, htriple⟩

end Skein.MarkedBridge
