/-
A crossing of a marked link moved into a column with vertical framing.
-/
import Canon.Bridge.Proofs.Skein.Marked.BallColumn
import Canon.Bridge.Proofs.Skein.Marked.FaceUp
import Canon.Bridge.Proofs.Skein.Marked.VerticalAxis
import Canon.Lemmas.Skein.CrossingChange

/-!
# A crossing moved into a column

Let a good centred link and good parametrisations of two links be a crossing and its smoothings
in a ball.  The ball, turned over if needed, is carried into a column by an isotopy with compact
support in the interior, and the moved link has an axis which on both strands is the vertical of
the chart of the column.

## Main results

* `Skein.MarkedBridge.isGoodParam_image`, `Skein.MarkedBridge.isAxis_image`: a good link and its
  axis moved by an isotopy with compact support in the interior.
* `Skein.MarkedBridge.exists_vertical_column`: the crossing moved into a column.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {B : Set F} {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
  {a : Fin m → ℝ × ℝ → F × ℝ} {Ψ : ℝ → F × ℝ → F × ℝ} {C : Set (F × ℝ)}
  {loop : Fin n → ℝ → FramedPoint F} {arc : Fin m → ℝ → FramedPoint F}

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- The velocities of a moved band are the moved velocities. -/
theorem bandDir_image {f : F × ℝ → F × ℝ} (hf : ContMDiff thickeningModel thickeningModel ∞ f)
    {g : ℝ × ℝ → F × ℝ} (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g bandRect) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) (v : ℝ × ℝ) :
    bandDir (f ∘ g) v p = mfderiv thickeningModel thickeningModel f (g p) (bandDir g v p) :=
  congrFun (congrArg DFunLike.coe (mfderiv_comp_mfderivWithin p (hf.mdifferentiableAt (by simp))
    (hg.mdifferentiableOn (by simp) p hp) (TangleStack.uniqueMDiffOn_bandRect p hp))) v

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Near the boundary an isotopy with compact support in the interior is the identity. -/
theorem mfderiv_eq_id_of_fixed (hC : IsCompact C) (hCi : ∀ x ∈ C, (𝓡∂ 2).IsInteriorPoint x.1)
    (hfix : ∀ u, ∀ x ∉ C, Ψ u x = x) (u : ℝ) {y : F × ℝ} (hy : (𝓡∂ 2).IsBoundaryPoint y.1)
    (w : Vec3) :
    (mfderiv thickeningModel thickeningModel (Ψ u) y w : Vec3) = w := by
  have hy' : y ∉ C := fun h =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hCi y h) hy
  have h : Ψ u =ᶠ[𝓝 y] id := by
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hy'] with x hx
    exact hfix u x hx
  rw [h.mfderiv_eq, mfderiv_id]
  rfl

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- The ends of a moved link are unchanged. -/
theorem image_end_eq (hCi : ∀ x ∈ C, (𝓡∂ 2).IsInteriorPoint x.1)
    (hfix : ∀ u, ∀ x ∉ C, Ψ u x = x) (h : IsMarkedLinkParam (𝓡∂ 2) B c a) (u : ℝ) (j : Fin m)
    {p : ℝ × ℝ}
    (hp : p ∈ bandRect) (he : p.1 = 0 ∨ p.1 = 1) :
    Ψ u (a j p) = a j p ∧ (𝓡∂ 2).IsBoundaryPoint (a j p).1 := by
  have hb' := TangleStack.mem_boundary_prod_real_iff.1 ((h.1.2.2.2.2.1 j p hp).2 he)
  exact ⟨hfix u _ fun h' => (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
    (hCi _ h') hb', hb'⟩

section Image

variable (hs : ContMDiff (𝓘(ℝ).prod thickeningModel) thickeningModel ∞
    fun q : ℝ × F × ℝ => Ψ q.1 q.2)
  (hb : ∀ u, Bijective (Ψ u) ∧ ∀ x, Bijective (mfderiv thickeningModel thickeningModel (Ψ u) x))
  (h0 : ∀ x, Ψ 0 x = x) (hC : IsCompact C) (hCi : ∀ x ∈ C, (𝓡∂ 2).IsInteriorPoint x.1)
  (hfix : ∀ u, ∀ x ∉ C, Ψ u x = x)
include hs hb h0 hC hCi hfix

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A good link moved by an isotopy with compact support in the interior is good. -/
theorem isGoodParam_image (h : IsGoodParam B c a) (u : ℝ) :
    IsGoodParam B (fun i q => Ψ u (c i q)) fun j q => Ψ u (a j q) := by
  refine ⟨isMarkedLinkParam_image hs hb h0 hCi hfix h.1 u, fun j p hp he => ?_⟩
  have hsu : ContMDiff thickeningModel thickeningModel ∞ (Ψ u) :=
    hs.comp (contMDiff_const.prodMk contMDiff_id)
  show (bandDir (Ψ u ∘ a j) (1, 0) p).1 0 ≠ 0
  rw [bandDir_image hsu (h.1.1.2.1 j) hp, mfderiv_eq_id_of_fixed hC hCi hfix u
    (image_end_eq hCi hfix h.1 u j hp he).2]
  exact h.2 j p hp he

/-- **An axis moved by an isotopy** with compact support in the interior is an axis. -/
theorem isAxis_image (h : IsGoodParam B c a) (hmid : ∀ j b, (a j (endTime b, 0)).1 ∈ B)
    (hT : IsAxis B c a loop arc) :
    IsAxis B (fun i q => Ψ 1 (c i q)) (fun j q => Ψ 1 (a j q))
      (fun i t => tangentMap thickeningModel thickeningModel (Ψ 1) (loop i t))
      fun j t => tangentMap thickeningModel thickeningModel (Ψ 1) (arc j t) := by
  have hsu : ContMDiff thickeningModel thickeningModel ∞ (Ψ 1) :=
    hs.comp (contMDiff_const.prodMk contMDiff_id)
  have htm := hsu.contMDiff_tangentMap (m := ∞) le_rfl
  have hg := isGoodParam_image hs hb h0 hC hCi hfix h 1
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ((t, 0) : ℝ × ℝ) ∈ bandRect := fun t ht => ⟨ht, by norm_num⟩
  have hend : ∀ j b, Ψ 1 (a j (endTime b, 0)) = a j (endTime b, 0) ∧
      (𝓡∂ 2).IsBoundaryPoint (a j (endTime b, 0)).1 := fun j b =>
    image_end_eq hCi hfix h.1 1 j (hmem _ (endTime_mem b))
      (by cases b <;> simp [endTime])
  have hz : ∀ j, coreLevel B (a j) = fun _ => 0 := fun j =>
    coreLevel_eq_zero (h.1.2.2.1 j) (hmid j)
  have hz' : ∀ j, coreLevel B (fun q => Ψ 1 (a j q)) = fun _ => 0 := fun j =>
    coreLevel_eq_zero (hg.1.2.2.1 j) fun b => by
      show (Ψ 1 (a j (endTime b, 0))).1 ∈ B
      rw [(hend j b).1]; exact hmid j b
  have hap : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (arc j t).proj = a j (t, 0) := fun j t ht => by
    rw [hT.2.2.2.1 j t ht, hz j]
  have hvec : ∀ p : FramedPoint F,
      FramedPoint.vector (tangentMap thickeningModel thickeningModel (Ψ 1) p) =
      mfderiv thickeningModel thickeningModel (Ψ 1) p.proj p.vector := fun _ => rfl
  refine isAxis_of_fields hg (fun i => htm.comp (hT.1.loops.smooth i))
    (fun i t => congrArg (Ψ 1) (hT.2.1 i t)) (fun i t => ?_) (fun i t => ?_)
    (fun j t ht => by rw [hz' j]; exact congrArg (Ψ 1) (hap j t ht)) fun j => ?_
  · show FramedPoint.vector (tangentMap thickeningModel thickeningModel (Ψ 1) (loop i (t + 1))) = _
    rw [show loop i (t + 1) = loop i t from hT.1.loops.periodic i t]
    rfl
  · set L : Vec3 →L[ℝ] Vec3 := mfderiv thickeningModel thickeningModel (Ψ 1) (c i (t, 0))
    have hd : ∀ v, (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (fun q => Ψ 1 (c i q)) (t, 0) v : Vec3) =
        L (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (c i) (t, 0) v) := fun v =>
      congrFun (congrArg DFunLike.coe (mfderiv_comp (g := Ψ 1) (t, (0 : ℝ))
        (hsu.mdifferentiableAt (by simp)) ((h.1.1.1.1 i).mdifferentiableAt (by simp)))) v
    have hl := (hT.2.2.1 i t).map' L.toLinearMap (LinearMap.ker_eq_bot.2 ((hb 1).2 _).1)
    have e : L.toLinearMap ∘ ![loopVel (c i) (t, 0), loopAcross (c i) (t, 0), (loop i t).vector] =
        ![loopVel (fun q => Ψ 1 (c i q)) (t, 0), loopAcross (fun q => Ψ 1 (c i q)) (t, 0),
          (FramedPoint.vector (tangentMap thickeningModel thickeningModel (Ψ 1) (loop i t)))] := by
      funext k
      fin_cases k
      · exact (hd _).symm
      · exact (hd _).symm
      · show L (loop i t).vector = _
        rw [hvec, hT.2.1 i t]
        rfl
    exact e ▸ hl
  · have hn := hT.2.2.2.2 j
    rw [hz j] at hn
    rw [hz' j]
    refine ⟨(htm.comp_contMDiffOn (hT.1.smooth j)).congr fun t ht =>
      framedPoint_ext (congrArg (Ψ 1) (hap j t ht)).symm rfl, fun t ht => ?_, fun b => ?_⟩
    · set L : Vec3 →L[ℝ] Vec3 := mfderiv thickeningModel thickeningModel (Ψ 1) (a j (t, 0))
      have hd : ∀ v, bandDir (fun q => Ψ 1 (a j q)) v (t, 0) = L (bandDir (a j) v (t, 0)) :=
        fun v => bandDir_image hsu (h.1.1.2.1 j) (hmem t ht) v
      have hl := (hn.2.1 t ht).map' L.toLinearMap (LinearMap.ker_eq_bot.2 ((hb 1).2 _).1)
      have e : L.toLinearMap ∘ ![bandVel (a j) (t, 0), bandAcross (a j) (t, 0), (arc j t).vector] =
          ![bandVel (fun q => Ψ 1 (a j q)) (t, 0), bandAcross (fun q => Ψ 1 (a j q)) (t, 0),
            (FramedPoint.vector (tangentMap thickeningModel thickeningModel (Ψ 1) (arc j t)))] := by
        funext k
        fin_cases k
        · exact (hd _).symm
        · exact (hd _).symm
        · show L (arc j t).vector = _
          rw [hvec, hap j t ht]
          rfl
      exact e ▸ hl
    · obtain ⟨r, hr, e⟩ := hn.2.2 b
      refine ⟨r, hr, ?_⟩
      show FramedPoint.vector
        (tangentMap thickeningModel thickeningModel (Ψ 1) (arc j (endTime b))) = _
      rw [hvec, hap j _ (endTime_mem b), mfderiv_eq_id_of_fixed hC hCi hfix 1 (hend j b).2]
      exact e

end Image

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The upper side is carried along by maps. -/
theorem isUpAt_congr {φ φ' : EuclideanSpace ℝ (Fin 3) → F × ℝ} {f : F × ℝ → F × ℝ}
    (hf : ContMDiff thickeningModel thickeningModel ∞ f)
    (hφ : ContMDiff (𝓡 3) thickeningModel ∞ φ) {q : EuclideanSpace ℝ (Fin 3)}
    (he : φ' =ᶠ[𝓝 q] f ∘ φ) {u : Vec3} (h : IsUpAt φ q u) :
    IsUpAt φ' q (mfderiv thickeningModel thickeningModel f (φ q) u : Vec3) := by
  obtain ⟨z, hz, h2⟩ := h
  refine ⟨z, ?_, h2⟩
  rw [← hz, he.mfderiv_eq]
  exact congrFun (congrArg DFunLike.coe (mfderiv_comp q (hf.mdifferentiableAt (by simp))
    (hφ.mdifferentiableAt (by simp)))) z

omit [T2Space F] in
/-- In a column the ball of the crossing has the vertical of the thickened surface. -/
theorem exists_mfderiv_cubeMap_vertical {o : Manifold.Orientation (𝓡∂ 2) F}
    {Φ : EuclideanSpace ℝ (Fin 3) → F × ℝ} (hΦ : IsVerticalChart o Φ) {k : ℝ} (hk : 1 / 8 ≤ k)
    (p : EuclideanSpace ℝ (Fin 3)) :
    ∃ d > (0 : ℝ),
      (mfderiv (𝓡 3) thickeningModel (Φ ∘ cubeMap k) p vertical : Vec3) = (0, d) := by
  obtain ⟨r, hr, e⟩ := exists_fderiv_cubeMap_vertical hk p
  obtain ⟨d, hd, e'⟩ := hΦ.2 (cubeMap k p)
  refine ⟨r * d, mul_pos hr hd, ?_⟩
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] Vec3 := mfderiv (𝓡 3) thickeningModel Φ (cubeMap k p)
  have h := congrFun (congrArg DFunLike.coe ((hΦ.1.2.1.mdifferentiableAt
    (by simp)).hasMFDerivAt.comp p ((contDiff_cubeMap k).differentiable (by simp)
      p).hasFDerivAt.hasMFDerivAt).mfderiv) vertical
  refine h.trans ?_
  show L (fderiv ℝ (cubeMap k) p vertical) = _
  rw [e, map_smul, show L vertical = (0, d) from e', Prod.smul_mk, smul_zero, smul_eq_mul]

/-- **A crossing moved into a column with vertical framing.**  The ball `φ'` is `φ` or `φ`
turned over. -/
theorem exists_vertical_column [CompactSpace F] (o : Manifold.Orientation (𝓡∂ 2) F)
    (U : TopologicalSpace.Opens F) (hU : (𝓡∂ 2).interior F ⊆ U)
    {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ} (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (h : IsGoodParam B c a) (hmid : ∀ j b, (a j (endTime b, 0)).1 ∈ B)
    (hover : IsCrossStrip c φ overStrip ∨ IsArcCrossStrip a φ overStrip)
    (hunder : IsCrossStrip c φ underStrip ∨ IsArcCrossStrip a φ underStrip)
    (hcr : bandSystemSet c a ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {n₀ m₀ n₁ m₁ : ℕ} {c₀ : Fin n₀ → ℝ × ℝ → F × ℝ} {a₀ : Fin m₀ → ℝ × ℝ → F × ℝ}
    {c₁ : Fin n₁ → ℝ × ℝ → F × ℝ} {a₁ : Fin m₁ → ℝ × ℝ → F × ℝ}
    (hg₀ : IsGoodParam B c₀ a₀) (hg₁ : IsGoodParam B c₁ a₁)
    (hs₀ : bandSystemSet c₀ a₀ ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall))
    (hs₁ : bandSystemSet c₁ a₁ ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall))
    (hd₀ : bandSystemSet c a \ φ '' standardBall = bandSystemSet c₀ a₀ \ φ '' standardBall)
    (hd₁ : bandSystemSet c a \ φ '' standardBall = bandSystemSet c₁ a₁ \ φ '' standardBall) :
    ∃ (φ' : EuclideanSpace ℝ (Fin 3) → F × ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → U) (r₀ r : ℝ)
      (Ψ : ℝ → F × ℝ → F × ℝ) (C : Set (F × ℝ)),
      (φ' = φ ∨ φ' = φ ∘ crossingTurn) ∧
      Canon.Skein.IsPositivePlaneChart (o.toOther.restrict U) ψ ∧ 0 < r ∧ 0 ≤ r₀ - 4 * r ∧
      r₀ + 4 * r ≤ 1 ∧ IsVerticalChart o (boxChart ψ r₀ r) ∧
      ContMDiff (𝓘(ℝ).prod thickeningModel) thickeningModel ∞ (fun q : ℝ × F × ℝ => Ψ q.1 q.2) ∧
      (∀ u, Bijective (Ψ u) ∧
        ∀ x, Bijective (mfderiv thickeningModel thickeningModel (Ψ u) x)) ∧
      (∀ x, Ψ 0 x = x) ∧ IsCompact C ∧ (∀ x ∈ C, (𝓡∂ 2).IsInteriorPoint x.1) ∧
      (∀ u, ∀ x ∉ C, Ψ u x = x) ∧
      (∀ p ∈ standardBall, Ψ 1 (φ' p) = boxChart ψ r₀ r (cubeMap (1 / 3) p)) ∧
      IsGoodParam B (fun i q => Ψ 1 (c i q)) (fun j q => Ψ 1 (a j q)) ∧
      (∀ j b, (Ψ 1 (a j (endTime b, 0))).1 ∈ B) ∧
      ∃ (loop : Fin n → ℝ → FramedPoint F) (arc : Fin m → ℝ → FramedPoint F)
        (ι : Fin 2 → Fin n ⊕ Fin m) (τ v e : Fin 2 → ℝ),
        IsAxis B (fun i q => Ψ 1 (c i q)) (fun j q => Ψ 1 (a j q)) loop arc ∧
        (∀ k, IsCrossWindow (fun i q => Ψ 1 (c i q)) (fun j q => Ψ 1 (a j q))
          (boxChart ψ r₀ r ∘ cubeMap (1 / 3)) k (ι k) (τ k) (v k) (e k)) ∧
        ∀ k, ∀ X ∈ Icc (-3 : ℝ) 3, curveVector loop arc (ι k) (τ k + v k * X) =
          mfderiv (𝓡 3) thickeningModel (boxChart ψ r₀ r ∘ cubeMap (1 / 3))
            (crossStrip k (X, 0)) vertical := by
  have hbij : ∀ p, Bijective (mfderiv (𝓡 3) thickeningModel φ p) := fun p =>
    IsOrientedBall.bijective_mfderiv hφ p
  obtain ⟨loop, arc, hT⟩ := exists_isAxis o.toOther h
  have hw : ∀ k, ∃ i t₀ v e, IsCrossWindow c a φ k i t₀ v e :=
    Fin.forall_fin_two.2 ⟨exists_crossWindow hover, exists_crossWindow hunder⟩
  choose ι τ v e hw using hw
  have hap : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (arc j t).proj = a j (t, 0) := fun j t ht => by
    rw [hT.2.2.2.1 j t ht, coreLevel_eq_zero (h.1.2.2.1 j) (hmid j)]
  obtain ⟨loop', hT', hup⟩ := exists_axis_up o.toOther h hmid hT hφ.1 hbij hw fun hsame => by
    -- the point of the axis over the middle of a window
    let z : Fin 2 → FramedPoint F := fun k => Sum.elim loop arc (ι k) (τ k)
    have hz : ∀ k, (z k).proj = φ (crossStrip k (0, 0)) ∧
        (z k).vector = curveVector loop arc (ι k) (τ k) := fun k => by
      have h1 := (hw k).curvePoint_eq (X := 0) (by norm_num)
      have h2 := ((hw k).2.2 0 (by norm_num) 0 (by norm_num)).1
      simp only [mul_zero, add_zero] at h1 h2
      cases hk : ι k with
      | inl i =>
        simp only [z, hk, Sum.elim_inl] at h1 ⊢
        exact ⟨(hT.2.1 i _).trans h1, rfl⟩
      | inr j =>
        rw [hk] at h2
        simp only [z, hk, Sum.elim_inr] at h1 ⊢
        exact ⟨(hap j _ h2).trans h1, rfl⟩
    have hz0 : (z 0).proj = φ (overStrip (0, 0)) := (hz 0).1
    have hz1 : (z 1).proj = φ (underStrip (0, 0)) := (hz 1).1
    have hmem : (∃ i, z 0 ∈ range (loop i) ∧ z 1 ∈ range (loop i)) ∨
        ((∃ j, z 0 ∈ arc j '' Icc 0 1) ∧ ∃ j, z 1 ∈ arc j '' Icc 0 1) := by
      have harc : ∀ k, (ι k).isRight → ∃ j, z k ∈ arc j '' Icc 0 1 := fun k hk => by
        have h2 := ((hw k).2.2 0 (by norm_num) 0 (by norm_num)).1
        simp only [mul_zero, add_zero] at h2
        cases hi : ι k with
        | inl i => simp [hi] at hk
        | inr j =>
          rw [hi] at h2
          exact ⟨j, τ k, h2, by simp [z, hi]⟩
      cases hi : ι 0 with
      | inl i =>
        refine .inl ⟨i, ⟨τ 0, by simp [z, hi]⟩, τ 1, ?_⟩
        rcases hsame with he | ⟨he, -⟩
        · simp [z, ← he, hi]
        · simp [hi] at he
      | inr j =>
        refine .inr ⟨harc 0 (by simp [hi]), harc 1 ?_⟩
        rcases hsame with he | ⟨-, he⟩
        exacts [by simp [← he, hi], he]
    have hf := faceVol_mul_pos o.toOther hφ.1 (fun p => (hbij p).1) hφ.2.2 h hmid hT hover hunder
      hcr hg₀ hg₁ hs₀ hs₁ hd₀ hd₁ hz0 hz1 hmem
    rw [(hz 0).2, (hz 1).2] at hf
    exact isUpAt_iff_of_faceVol_mul_pos o.toOther hφ.1 (fun p => (hbij p).1) hf
  -- the ball, turned over if the axis points down
  obtain ⟨φ', ι', τ', v', e', hφ'o, hchoice, hw', hup'⟩ : ∃ (φ' : EuclideanSpace ℝ (Fin 3) → F × ℝ)
      (ι' : Fin 2 → Fin n ⊕ Fin m) (τ' v' e' : Fin 2 → ℝ),
      IsOrientedBall (thickenedOrientation o) φ' ∧ (φ' = φ ∨ φ' = φ ∘ crossingTurn) ∧
      (∀ k, IsCrossWindow c a φ' k (ι' k) (τ' k) (v' k) (e' k)) ∧
      ∀ k, IsWindowUp φ' loop' arc k (ι' k) (τ' k) := by
    rcases hup with hup | hup
    · exact ⟨φ, ι, τ, v, e, hφ, .inl rfl, hw, hup⟩
    · exact ⟨_, ι ∘ Fin.rev, τ ∘ Fin.rev, v ∘ Fin.rev, e ∘ Fin.rev,
        isOrientedBall_comp_crossingTurn hφ, .inr rfl, fun k => (hw k.rev).turn, hup⟩
  obtain ⟨ψ, r₀, r, Ψ, hψ, hr, hr0, hr1, hchart, hs, hb, h0, ⟨C, hC, hCi, hfix⟩, hball⟩ :=
    exists_isotopy_ball_box o U hU hφ'o
  set G := boxChart ψ r₀ r ∘ cubeMap (1 / 3)
  have hsu : ContMDiff thickeningModel thickeningModel ∞ (Ψ 1) :=
    hs.comp (contMDiff_const.prodMk contMDiff_id)
  have hg := isGoodParam_image hs hb h0 hC hCi hfix h 1
  have hmid' : ∀ j b, (Ψ 1 (a j (endTime b, 0))).1 ∈ B := fun j b => by
    rw [(image_end_eq hCi hfix h.1 1 j (p := (endTime b, 0))
      ⟨endTime_mem b, by norm_num⟩ (by cases b <;> simp [endTime])).1]
    exact hmid j b
  have hGs : ContMDiff (𝓡 3) thickeningModel ∞ G :=
    hchart.1.2.1.comp (contDiff_cubeMap _).contMDiff
  have hGb : ∀ p, Bijective (mfderiv (𝓡 3) thickeningModel G p) := fun p => by
    rw [mfderiv_comp p (hchart.1.2.1.mdifferentiableAt (by simp))
      ((contDiff_cubeMap _).contMDiff.mdifferentiableAt (n := ∞) (by simp))]
    exact (hchart.1.bijective_mfderiv _).comp
      ((isPositiveEmbedding_cubeMap (k := 1 / 3) (by norm_num)).bijective_mfderiv p)
  have hGi : InjOn G standardBall :=
    (hchart.1.1.injective.comp (bijective_cubeMap (k := 1 / 3) (by norm_num)).1).injOn
  have hwin : ∀ k, IsCrossWindow (fun i q => Ψ 1 (c i q)) (fun j q => Ψ 1 (a j q)) G k (ι' k)
      (τ' k) (v' k) (e' k) := fun k => ⟨(hw' k).1, (hw' k).2.1, fun X hX s hs' => by
    obtain ⟨h1, h2⟩ := (hw' k).2.2 X hX s hs'
    refine ⟨h1, ?_⟩
    have hq : crossStrip k (X, s) ∈ standardBall := by
      fin_cases k
      exacts [overStrip_mem_standardBall (abs_le.2 hX) hs',
        underStrip_mem_standardBall (abs_le.2 hX) hs']
    rw [show Sum.elim (fun i q => Ψ 1 (c i q)) (fun j q => Ψ 1 (a j q)) (ι' k)
        (τ' k + v' k * X, e' k * s) = Ψ 1 (Sum.elim c a (ι' k) (τ' k + v' k * X, e' k * s)) by
      cases ι' k <;> rfl, h2]
    exact hball _ hq⟩
  have hT'' := isAxis_image hs hb h0 hC hCi hfix h hmid hT'
  have hupG : ∀ k, IsWindowUp G (fun i t => tangentMap thickeningModel thickeningModel (Ψ 1)
      (loop' i t)) (fun j t => tangentMap thickeningModel thickeningModel (Ψ 1) (arc j t)) k
      (ι' k) (τ' k) := fun k => by
    have he : G =ᶠ[𝓝 (crossStrip k (0, 0))] Ψ 1 ∘ φ' := by
      have ho : IsOpen {p : EuclideanSpace ℝ (Fin 3) | ∀ i, |p i| < 3} := by
        simp only [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
      filter_upwards [ho.mem_nhds fun i => abs_crossStrip_lt (by norm_num) (by norm_num)
        (by norm_num) i] with p hp
      exact (hball p fun i => (hp i).le).symm
    have hu := isUpAt_congr hsu hφ'o.1 he (hup' k)
    have h1 := (hw' k).curvePoint_eq (X := 0) (by norm_num)
    have h2 := ((hw' k).2.2 0 (by norm_num) 0 (by norm_num)).1
    simp only [mul_zero, add_zero] at h1 h2
    unfold IsWindowUp at *
    revert h1 h2 hu
    cases ι' k with
    | inl i =>
      intro hu h1 _
      show IsUpAt G _ (mfderiv thickeningModel thickeningModel (Ψ 1) (loop' i _).proj _ : Vec3)
      rw [hT'.2.1 i]
      rw [show c i (τ' k, 0) = φ' (crossStrip k (0, 0)) from h1]
      exact hu
    | inr j =>
      intro hu h1 h2
      show IsUpAt G _ (mfderiv thickeningModel thickeningModel (Ψ 1) (arc j _).proj _ : Vec3)
      rw [hap j _ h2]
      rw [show a j (τ' k, 0) = φ' (crossStrip k (0, 0)) from h1]
      exact hu
  obtain ⟨L, R, hLR, hvl⟩ := exists_axis_vertical o.toOther hg hmid' hT'' hGs hGb hGi
    (fun p _ => exists_mfderiv_cubeMap_vertical hchart (by norm_num) p) hwin hupG
  exact ⟨φ', ψ, r₀, r, Ψ, C, hchoice, hψ, hr, hr0, hr1, hchart, hs, hb, h0, hC, hCi, hfix, hball,
    hg, hmid', L, R, ι', τ', v', e', hLR, hwin, hvl⟩

end Skein.MarkedBridge
