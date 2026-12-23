/-
Surgery at a crossing: the link of a smoothing.
-/
import Canon.Bridge.Proofs.Skein.Marked.SurgeryPieces
import Canon.Bridge.Proofs.Skein.Marked.StrandFrame

/-!
# Surgery at a crossing

Good bands cross exactly in a ball, and framed curves follow their axis outside the ball and the
middle lines of a smoothing inside, framed off the plane of the ball there.  Then the curves are
the axis of good bands which are the bands outside the ball and the smoothing inside.

## Main results

* `Skein.MarkedBridge.IsBallCrossing.exists_smoothedLink`: the bands of a smoothing.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

open KRel

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ} {φ : (EuclideanSpace ℝ
      (Fin 3)) → F × ℝ}
  {B : Set F}

/-- The points of a system of framed curves, with their vectors. -/
def framedSet (loop : Fin n → ℝ → FramedPoint F) (arc : Fin m → ℝ → FramedPoint F) :
    Set (FramedPoint F) :=
  (⋃ i, range (loop i)) ∪ ⋃ j, arc j '' Icc 0 1

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- An axis is off the bands at its points. -/
theorem frameVol_axis_ne_zero [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F)
    (h : IsGoodParam B c a) (hend : ∀ j b, (a j (endTime b, 0)).1 ∈ B)
    {loop : Fin n → ℝ → FramedPoint F} {arc : Fin m → ℝ → FramedPoint F}
    (hT : IsAxis B c a loop arc) {z : FramedPoint F} (hz : z ∈ framedSet loop arc) :
    frameVol o c a z.proj z.vector ≠ 0 := by
  rcases hz with hz | hz
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
    rw [hT.2.1 i t, frameVol_loop o h.1.1 i (by simp)]
    exact mul_ne_zero (chartSign_ne_zero o _) (det3_ne_zero_of_linearIndependent (hT.2.2.1 i t))
  · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hz
    have h0 : coreLevel B (a j) = fun _ => 0 := coreLevel_eq_zero (h.1.2.2.1 j) (hend j)
    rw [hT.2.2.2.1 j t ht, frameVol_arc o h.1.1 j (by rw [h0]; exact ⟨ht, by norm_num⟩)]
    exact mul_ne_zero (chartSign_ne_zero o _)
      (det3_ne_zero_of_linearIndependent ((hT.2.2.2.2 j).2.1 t ht))

namespace IsBallCrossing

variable (H : IsBallCrossing c a φ)

include H

/-- A vector off the plane of the ball is off the bands at the straight ends of the strands. -/
theorem frameVol_ne_zero_of_faceVol [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F) {w : Fin 2}
    {X : ℝ} (hX : 1 ≤ |X|) (hX' : |X| ≤ 3) {v : Vec3}
    (hv : faceVol o φ (crossStrip w (X, 0)) v ≠ 0) :
    frameVol o c a (φ (crossStrip w (X, 0))) v ≠ 0 := by
  have hd : ∀ p, Injective (mfderiv (𝓡 3) thickeningModel φ p) := fun p => (H.bijective p).1
  have hsub : ∀ w, ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      φ (crossStrip w (t, s)) ∈ bandSystemSet c a := fun w t ht s hs => by
    obtain ⟨x, t₀, u, e, -, he, hw⟩ := H.exists_strand w
    obtain ⟨hd, he2⟩ := hw t ht s hs
    rw [← he2]
    exact RibbonSurgery.elim_mem_bandSystemSet hd
      (sign_mul_mem_Icc ((abs_eq zero_le_one).1 he) hs)
  intro h0
  refine hv ?_
  rcases Fin.exists_fin_two.1 ⟨w, rfl⟩ with rfl | rfl
  · obtain ⟨r, -, hr⟩ := exists_faceVol_overStrip o H.smooth hd H.bands (hsub 0)
    rw [crossStrip_zero, hr X (abs_le.1 hX') (.inr hX) v, ← crossStrip_zero, h0, mul_zero]
  · obtain ⟨r, -, hr⟩ := exists_faceVol_underStrip o H.smooth hd H.bands (hsub 1)
    rw [crossStrip_one, hr X (abs_le.1 hX') (.inr hX) v, ← crossStrip_one, h0, mul_zero]

omit H in
/-- The velocities of a corner span the plane of the ball. -/
theorem linearIndependent_corner (o : ManifoldOrientation (𝓡∂ 2) F)
    (hφ : ContMDiff (𝓡 3) thickeningModel ∞ φ) (η : Bool) (l : Fin 2) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) {v : Vec3} (hv : faceVol o φ (smoothingCorner η l (x, 0)) v ≠ 0) :
    LinearIndependent ℝ ![bandVel (φ ∘ smoothingCorner η l) (x, 0),
      bandAcross (φ ∘ smoothingCorner η l) (x, 0), v] := by
  have hp : ((x, 0) : ℝ × ℝ) ∈ bandRect := ⟨hx, by norm_num⟩
  set S := smoothingCorner η l
  set L := fderiv ℝ S (x, 0)
  have hS : DifferentiableAt ℝ S (x, 0) := (contDiff_smoothingCorner η l).differentiable (by simp) _
  have h2 : ∀ u, L u 2 = 0 := fun u => by
    have h := ((EuclideanSpace.proj (2 : Fin 3) : (EuclideanSpace ℝ (Fin 3)) →L[ℝ]
        ℝ).hasFDerivAt.comp (x, (0 : ℝ))
      hS.hasFDerivAt).fderiv
    rw [show ((EuclideanSpace.proj (2 : Fin 3) : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ) ∘ S) = fun _
        => (0 : ℝ) from
      funext fun q => smoothingCorner_two η l q, fderiv_fun_const] at h
    exact (DFunLike.congr_fun h u).symm
  have hL : ∀ u, L u = L u 0 • axisVec 0 + L u 1 • axisVec 1 := fun u => by
    ext i
    fin_cases i <;> simp [axisVec, h2]
  refine linearIndependent_of_vol_ne_zero o (x := ((φ ∘ S) (x, 0)).1) ?_
  rw [vol_comp_ball o hφ (contDiff_smoothingCorner η l) hp (u := (L (1, 0) 0, L (1, 0) 1))
    (v := (L (0, 1) 0, L (0, 1) 1)) (hL _) (hL _)]
  refine mul_ne_zero (fun h0 => ?_) hv
  simp only at h0
  have hinj := injective_fderiv_smoothingCorner η l hp
  have key : ∀ α β : ℝ, α * L (1, 0) 0 + β * L (0, 1) 0 = 0 →
      α * L (1, 0) 1 + β * L (0, 1) 1 = 0 → α = 0 ∧ β = 0 := fun α β e0 e1 => by
    have h : L (α, β) = L 0 := by
      rw [map_zero, show ((α, β) : ℝ × ℝ) = α • (1, 0) + β • (0, 1) by simp, map_add, map_smul,
        map_smul]
      ext i
      fin_cases i <;> simp [h2, e0, e1]
    exact ⟨congrArg Prod.fst (hinj h), congrArg Prod.snd (hinj h)⟩
  obtain ⟨k0, k1⟩ := key (L (0, 1) 1) (-L (1, 0) 1) (by linarith) (by ring)
  obtain ⟨k2, k3⟩ := key (L (0, 1) 0) (-L (1, 0) 0) (by ring) (by linarith)
  exact one_ne_zero (key 1 0 (by linarith) (by linarith)).1

/-- **The link of a smoothing.** -/
theorem exists_smoothedLink [T2Space F] [CompactSpace F] (o : ManifoldOrientation (𝓡∂ 2) F)
    (h : IsGoodParam B c a) (hend : ∀ j b, (a j (endTime b, 0)).1 ∈ B)
    {loop : Fin n → ℝ → FramedPoint F} {arc : Fin m → ℝ → FramedPoint F}
    (hT : IsAxis B c a loop arc) (η : Bool)
    {loop' : Fin n' → ℝ → FramedPoint F} {arc' : Fin m' → ℝ → FramedPoint F}
    (hT' : IsMarkedCurves B loop' arc')
    (hcore : Bundle.TotalSpace.proj '' framedSet loop' arc' = smoothedCores c a φ η)
    (hin : ∀ z ∈ framedSet loop' arc', ∀ p ∈ standardBall, z.proj = φ p →
      faceVol o φ p z.vector ≠ 0)
    (hout : ∀ z ∈ framedSet loop' arc', z.proj ∉ φ '' standardBall →
      ∃ w ∈ framedSet loop arc, w.proj = z.proj ∧ ∃ d : ℝ, d ≠ 0 ∧ z.vector = d • w.vector) :
    ∃ (c' : Fin n' → ℝ × ℝ → F × ℝ) (a' : Fin m' → ℝ × ℝ → F × ℝ),
      IsGoodParam B c' a' ∧ IsAxis B c' a' loop' arc' ∧
      (∀ j b, (a' j (endTime b, 0)).1 ∈ B) ∧
      bandSystemSet c' a' = smoothedSet c a φ η := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hq := H.isPieceFamily η
  have hmem : ∀ z ∈ framedSet loop' arc', z.proj ∈ smoothedCores c a φ η :=
    fun z hz => hcore ▸ mem_image_of_mem _ hz
  have hproj : Continuous (Bundle.TotalSpace.proj : FramedPoint F → F × ℝ) :=
    (Bundle.contMDiff_proj (IB := thickeningModel) (n := ∞)
      (TangentSpace thickeningModel : F × ℝ → Type _)).continuous
  have hrun : ∀ {Q : Set ℝ} {γ : ℝ → FramedPoint F}, (Q = univ ∨ Q = Icc 0 1) →
      ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ γ Q → (∀ u ∈ Q, velOn Q γ u ≠ 0) →
      (∀ u ∈ Q, γ u ∈ framedSet loop' arc') →
      RunsOnPieces (surgeryPiece c a φ η) (surgeryLengths c a φ) Q γ := by
    intro Q γ hQ hs hv hγ
    refine ⟨hQ, hs, hv, fun u hu => ?_, ?_⟩
    · obtain ⟨k, hk⟩ := H.cover (η := η) (hmem _ (hγ u hu))
      have hc : ContinuousWithinAt (fun v => (γ v).proj) Q u :=
        hproj.continuousAt.comp_continuousWithinAt (hs.continuousOn u hu)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hc.eventually hk)
      refine ⟨k, ε / 2, by positivity, fun v hv' hvu => hball ⟨?_, hv'⟩ (hmem _ (hγ v hv'))⟩
      rw [Metric.mem_ball, Real.dist_eq]
      linarith
    · rintro (k | l) x hx u hu hxu
      · refine linearIndependent_bandWindow o H.bands k hx.1 ?_
        show frameVol o c a (bandWindow c a k (x, 0)) (γ u).vector ≠ 0
        have hxu' : bandWindow c a k (x, 0) = (γ u).proj := hxu
        rw [hxu']
        by_cases hb : (γ u).proj ∈ φ '' standardBall
        · rw [← hxu'] at hb
          obtain ⟨w, X, ε, hX, -, hsec⟩ := H.exists_section_eq (windowParam_mem hx.1) h0 hb
          have e := hsec 0 h0
          rw [mul_zero] at e
          have hX1 : 7 / 4 ≤ |X| := le_abs_of_notMem_midBox fun hm => hx.2 ⟨_, hm, e.symm⟩
          have hp : crossStrip w (X, 0) ∈ standardBall :=
            (crossStrip_mem_picture η w hX1 hX h0).1
          rw [← hxu', show bandWindow c a k (x, 0) = _ from e]
          exact H.frameVol_ne_zero_of_faceVol o (by linarith) hX
            (hin _ (hγ u hu) _ hp (hxu'.symm.trans e))
        · obtain ⟨w, hw, hwp, d, hd, hwv⟩ := hout _ (hγ u hu) hb
          rw [← hwp, hwv, frameVol, vol_smul_right]
          exact mul_ne_zero hd (frameVol_axis_ne_zero o h hend hT hw)
      · exact linearIndependent_corner o H.smooth η l hx
          (hin _ (hγ u hu) _ (smoothingCorner_mem η l (p := (x, 0)) ⟨hx, h0⟩).1 hxu.symm)
  have hvl : ∀ i, ∀ u ∈ (univ : Set ℝ), velOn univ (loop' i) u ≠ 0 := fun i u _ => by
    rw [velOn, mfderivWithin_univ]
    exact (hT'.loops.independent i u).ne_zero 0
  have hva : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, velOn (Icc 0 1) (arc' j) u ≠ 0 := fun j u hu =>
    (hT'.independent j u hu).ne_zero 0
  have hbd : ∀ (k : ((Fin n × Fin 4) ⊕ Fin m) ⊕ Fin 2), ∀ x ∈ surgeryLengths c a φ k,
      (𝓡∂ 2).IsBoundaryPoint (surgeryPiece c a φ η k (x, 0)).1 →
      ∃ j, k = .inl (.inr j) ∧ (x = 0 ∨ x = 1) := by
    rintro (k | l) x hx hb
    · obtain ⟨j, rfl, he⟩ := exists_of_bandWindow_boundary H.bands hx.1 hb
      exact ⟨j, rfl, he⟩
    · exact absurd hb ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1 (H.interior _))
  have hp : IsPiecesFor B (surgeryPiece c a φ η) (surgeryLengths c a φ) loop' arc' := by
    refine ⟨hq, fun i => hrun (.inl rfl) ((hT'.loops.smooth i).contMDiffOn) (hvl i)
      (fun u _ => .inl (mem_iUnion.2 ⟨i, mem_range_self u⟩)),
      fun j => hrun (.inr rfl) (hT'.smooth j) (hva j)
      (fun u hu => .inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ hu⟩)), ?_, ?_, ?_, ?_⟩
    · rintro (k | l) x hx s hs
      · exact bandWindow_boundary_iff H.bands k hx.1 hs
      · exact iff_of_false ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1 (H.interior _))
          ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1 (H.interior _))
    · intro k x hx hb s hs
      obtain ⟨j, rfl, he⟩ := hbd k x hx hb
      exact h.1.2.1 j (x, s) ⟨hx.1, hs⟩ (x, 0) ⟨hx.1, h0⟩ rfl he
    · intro k x hx hb s hs hB
      obtain ⟨j, rfl, he⟩ := hbd k x hx hb
      have hx' : x ∈ ({0, 1} : Set ℝ) := he
      refine congrArg Prod.snd ((h.1.2.2.1 j x hx').unique (y₁ := (x, s)) (y₂ := (x, 0))
        ⟨⟨hx.1, hs⟩, rfl, hB⟩ ⟨⟨hx.1, h0⟩, rfl, ?_⟩)
      rcases he with rfl | rfl
      exacts [hend j false, hend j true]
    · intro k x hx hb s hs
      obtain ⟨j, rfl, he⟩ := hbd k x hx hb
      exact h.2 j (x, s) ⟨hx.1, hs⟩ he
  obtain ⟨c', a', hg, hax, he, hset⟩ := exists_isGoodParam_of_pieces o hT' hp
  refine ⟨c', a', hg, hax, he, hset.trans ?_⟩
  rw [← H.iUnion_sections (η := η), ← hcore, framedSet, image_union, image_iUnion, image_iUnion]
  simp only [← range_comp, image_image]
  rfl

end IsBallCrossing

end Skein.MarkedBridge
