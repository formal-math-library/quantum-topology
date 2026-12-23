/-
Frames of a spin threefold along the boundary of a holomorphic curve that close up.
-/
import Canon.Lemmas.BareCurves.Linear.BoundaryCircles
import Canon.Lemmas.BareCurves.Linear.Leibniz
import Canon.Lemmas.BareCurves.Linear.Sign
import Canon.Lemmas.BareCurves.Linear.Summand
import Canon.Lemmas.BareCurves.Linear.TangentLines
import Canon.Lemmas.BareCurves.Linear.ThreefoldFrames

/-!
# Frames along the boundary

A compact holomorphic curve with boundary on an oriented threefold has smooth frames of the
threefold along its boundary that begin with the direction of the boundary.  The second vector is
constant in a trivial bundle, in general position, the third one comes from a partition of unity,
and a turn along each boundary circle makes the frames close up in a spin structure.

## Main results

* `BareCurves.IsBorderedCurve.exists_boundaryFrames`: frames that begin with the direction of the
  boundary.
* `BareCurves.IsBorderedCurve.exists_closingFrames`: frames that close up.
-/

open Filter Function Manifold Module Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}

/-- The whole tangent spaces along a curve are a bundle. -/
theorem IsBorderedCurve.isSubbundle_id (hu : IsBorderedCurve J i u) :
    IsSubbundle J i u fun _ => .id ℝ E where
  isSmoothAlong _ hw := hw
  apply_apply _ _ := rfl
  map_structure _ _ := rfl
  isTotallyReal p _ m hm v w h := by
    rw [← hm] at h
    rw [hu.isTotallyReal m v w h, map_zero, map_zero]

/-- Two real dimensions of the threefold are transverse to the curve at the boundary. -/
theorem IsBorderedCurve.two_le_finrank_range [IsManifold (𝓡∂ 2) ∞ S] (hu : IsBorderedCurve J i u)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] V}
    {p : S} (hp : p ∈ (𝓡∂ 2).boundary S) {m : M} (hm : i m = u p)
    (h : ∀ v, Φ v = 0 → threefoldDeriv (E := E) i m v ∈ range (curveDeriv (E := E) u p)) :
    2 ≤ finrank ℝ (LinearMap.range Φ.toLinearMap) := by
  obtain ⟨v₀, hv₀⟩ := hu.exists_threefoldDeriv_eq hp hm
  have h1 : LinearMap.ker Φ.toLinearMap ≤ Submodule.span ℝ {v₀} := fun v hv => by
    obtain ⟨w, hw⟩ := h v hv
    obtain ⟨s, t, rfl⟩ := exists_eq_smul_add_smul_turn (x := EuclideanSpace.single 1 1) (by
      simp) w
    rw [map_add, map_smul, map_smul, hu.isHolomorphic, ← hv₀, ← hm] at hw
    have h2 := hu.isTotallyReal m (v - s • v₀) (t • v₀) (by
      rw [map_sub, map_smul, map_smul, map_smul, ← hw]
      abel)
    exact Submodule.mem_span_singleton.2 ⟨s, (sub_eq_zero.1 h2).symm⟩
  have h2 := Φ.toLinearMap.finrank_range_add_finrank_ker
  have h3 := (Submodule.finrank_mono h1).trans (finrank_span_le_card {v₀})
  rw [finrank_euclideanSpace_fin] at h2
  rw [toFinset_singleton, Finset.card_singleton] at h3
  omega

variable [FiniteDimensional ℝ E] [BorderedRiemannSurface S] [CompactSpace S]

/-- **A field of the threefold that is transverse to the curve** along the boundary. -/
theorem IsBorderedCurve.exists_transverseField (hu : IsBorderedCurve J i u) :
    ∃ w : S → E, IsSmoothAlong u w ∧ ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, i m = u p →
      w p ∈ range (threefoldDeriv (E := E) i m) ∧ w p ∉ range (curveDeriv (E := E) u p) := by
  obtain ⟨n, a, b, ha, hb, hab, -, hreal⟩ := exists_isSummand hu hu.isSubbundle_id
  have hai : ∀ p, Injective (a p) := fun p e e' h =>
    (hab p e).1.symm.trans ((congrArg (b p) h).trans (hab p e').1)
  obtain ⟨T, hT, hTp⟩ := exists_tangentProjection hu ha (fun p e => (hab p e).2.2) hai
  obtain ⟨K, φ, hφ, hφs, -, -⟩ := exists_boundaryCircles S
  let r : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ) := .pi fun k => Complex.ofRealCLM.comp (.proj k)
  let R : S → (Fin n → ℝ) →L[ℝ] (Fin n → ℂ) := fun p =>
    ((1 - T p).restrictScalars ℝ).comp ((a p).comp ((b p).comp r))
  have hR : ∀ x, ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ fun p => R p x := fun x => by
    have h1 := ha _ (hb (fun _ => r x) contMDiff_const)
    have h2 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ fun p => T p (a p (b p (r x))) :=
      (isBoundedBilinearMap_apply (𝕜 := ℂ)).contDiff.restrict_scalars ℝ
        |>.contMDiff.comp (hT.prodMk_space h1)
    exact h1.sub h2
  have hd : ∀ k, ∀ z ∈ (univ : Set Circle), finrank ℝ (EuclideanSpace ℝ (Fin 1)) <
      finrank ℝ (LinearMap.range (R (φ k z)).toLinearMap) := fun k z _ => by
    obtain ⟨m, hm⟩ := hu.mapsTo (φ k z).2
    rw [finrank_euclideanSpace_fin]
    let Φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin n → ℂ) :=
      ((1 - T (φ k z)).restrictScalars ℝ).comp ((a (φ k z)).comp (threefoldDeriv i m))
    refine one_lt_two.trans_le ((hu.two_le_finrank_range (Φ := Φ) (φ k z).2 hm
      fun v hv => ?_).trans (Submodule.finrank_mono ?_))
    · obtain ⟨w, hw⟩ := (hTp (φ k z)).1 (a (φ k z) (threefoldDeriv (E := E) i m v))
      exact ⟨w, hai _ (hw.symm.trans (sub_eq_zero.1 hv).symm)⟩
    · rintro _ ⟨v, rfl⟩
      refine ⟨fun j => (a (φ k z) (threefoldDeriv (E := E) i m v) j).re,
        congrArg (fun e : E => (1 - T (φ k z)) (a (φ k z) e)) (Eq.trans (congrArg (b (φ k z))
          (funext fun j => ?_)) (hab (φ k z) (threefoldDeriv i m v)).1)⟩
      exact Complex.ext rfl ((hreal _ (φ k z).2 m hm).1 v j).symm
  obtain ⟨x, hx⟩ := (dense_setOf_forall_ne (I := 𝓡 1) isOpen_univ
    (ModelWithCorners.interior_eq_univ (I := 𝓡 1) (M := Circle)).ge
    (L := fun k z => R (φ k z)) (z := fun _ _ => 0)
    (fun k c => (((hR c).comp (hφ k)).of_le (by simp)).contMDiffOn) (fun _ => contMDiffOn_const)
    hd).nonempty
  refine ⟨fun p => b p (r x), hb _ contMDiff_const, fun p hp m hm => ⟨?_, ?_⟩⟩
  · obtain ⟨v, hv⟩ := (hreal p hp m hm).2 x
    exact ⟨v, hv.symm⟩
  · rintro ⟨v, hv⟩
    obtain ⟨k, z, hz⟩ := hφs ⟨p, hp⟩
    refine hx k z trivial ?_
    have h1 := (hTp p).2 v
    rw [hv] at h1
    rw [hz]
    exact sub_eq_zero.2 h1.symm

variable [IsManifold (𝓡 3) ∞ M]

/-- **Frames along the boundary** that begin with its direction. -/
theorem IsBorderedCurve.exists_boundaryFrames (hu : IsBorderedCurve J i u)
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (w : Fin 3 → S → E) (f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)),
      (∀ k, IsSmoothAlong u (w k)) ∧
      (∀ p ∈ (𝓡∂ 2).boundary S, ∃ r > 0, w 0 p = curveDeriv u p (EuclideanSpace.single 1 r)) ∧
      ∀ p, i (f p).1.1 = u p ∧ ∀ k, frameVector i (f p) k = w k p := by
  obtain ⟨n, a, b, ha, hb, hab, -, hreal⟩ := exists_isSummand hu hu.isSubbundle_id
  obtain ⟨v, hv, hvb⟩ := exists_boundaryField (S := S)
  obtain ⟨w₁, hw₁, hw₁b⟩ := hu.exists_transverseField
  let w₀ : S → E := fun p => curveDeriv u p (v p)
  have hw₀b : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, i m = u p →
      w₀ p ∈ range (threefoldDeriv (E := E) i m) := fun p hp m hm => by
    obtain ⟨r, -, hr⟩ := hvb p hp
    obtain ⟨v₀, hv₀⟩ := hu.exists_threefoldDeriv_eq hp hm
    refine ⟨r • v₀, ?_⟩
    show _ = curveDeriv u p (v p)
    rw [hr, map_smul, hv₀, ← map_smul]
    congr 1
    ext k
    fin_cases k <;> simp
  let c : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ) := .pi fun k => Complex.ofRealCLM.comp (.proj k)
  let W : (S → Fin n → ℝ) → Fin 3 → S → E := fun y => ![w₀, w₁, fun p => b p (c (y p))]
  have hW : ∀ y p k, W y k p = (![w₀ p, w₁ p, b p (c (y p))] : Fin 3 → E) k := fun y p k => by
    fin_cases k <;> rfl
  have hWs : ∀ {y}, ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℝ) ∞ y → ∀ k, IsSmoothAlong u (W y k) :=
    fun hy k => by
      fin_cases k
      exacts [isSmoothAlong_curveDeriv hu.contMDiff hv, hw₁, hb _ (c.contDiff.contMDiff.comp hy)]
  let t : S → Set (Fin n → ℝ) := fun p => {y | p ∈ (𝓡∂ 2).boundary S →
    ∃ F : OrientedFrameBundle o, i F.1.1 = u p ∧
      ∀ k, frameVector i F k = (![w₀ p, w₁ p, b p (c y)] : Fin 3 → E) k}
  have ht : ∀ p, Convex ℝ (t p) := fun p y hy y' hy' s s' hs hs' hss hp => by
    have h1 := hu.convex_setOf_frame (o := o) (u p) (w₀ p) (w₁ p) (hy hp) (hy' hp) hs hs' hss
    have h2 : s • b p (c y) + s' • b p (c y') = b p (c (s • y + s' • y')) := by
      rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    rwa [h2] at h1
  obtain ⟨y, hy⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (𝓡∂ 2) (n := ⊤) ht
    fun p₀ => by
      by_cases hp₀ : p₀ ∈ (𝓡∂ 2).boundary S
      · obtain ⟨m, hm⟩ := hu.mapsTo hp₀
        obtain ⟨v₀, hv₀⟩ := hw₀b p₀ hp₀ m hm
        obtain ⟨⟨v₁, hv₁⟩, h1⟩ := hw₁b p₀ hp₀ m hm
        have h2 : LinearIndependent ℝ ![v₀, v₁] := by
          have h3 : v₀ ≠ 0 := fun h3 => by
            obtain ⟨r, hr, h4⟩ := hvb p₀ hp₀
            have h5 : v p₀ = 0 := hu.injective p₀ (by rw [map_zero, ← map_zero (threefoldDeriv i m),
              ← h3, hv₀])
            simpa [h4, hr.ne'] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h5
          refine (LinearIndependent.pair_iff' h3).2 fun s h => h1 ⟨s • v p₀, ?_⟩
          rw [← hv₁, ← h, map_smul, map_smul, hv₀]
        obtain ⟨v₂, F, rfl, hF⟩ := exists_frame (E := E) i o (m := m) h2
        let y₀ : Fin n → ℝ := fun j => (a p₀ (threefoldDeriv (E := E) i F.1.1 v₂) j).re
        have h3 : c y₀ = a p₀ (threefoldDeriv (E := E) i F.1.1 v₂) :=
          funext fun j => Complex.ext rfl ((hreal p₀ hp₀ _ hm).1 v₂ j).symm
        refine ⟨y₀, (hu.eventually_exists_frame (o := o) (hWs (contMDiff_const (c := y₀)))
          (fun p hp => ?_) hp₀ ⟨F, hm, fun k => (hF k).trans ?_⟩).mono fun p hp hpS => ?_⟩
        · obtain ⟨m, hm⟩ := hu.mapsTo hp
          refine ⟨m, hm, fun k => ?_⟩
          fin_cases k
          · exact hw₀b p hp m hm
          · exact (hw₁b p hp m hm).1
          · obtain ⟨v, hv⟩ := (hreal p hp m hm).2 _
            exact ⟨v, hv.symm⟩
        · fin_cases k
          exacts [hv₀, hv₁, ((congrArg (b p₀) h3).trans (hab p₀ _).1).symm]
        · simpa only [hW] using hp hpS
      · have hB : IsClosed ((𝓡∂ 2).boundary S) := (𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)
        exact ⟨0, mem_of_superset (hB.isOpen_compl.mem_nhds hp₀) fun q hq hqS => absurd hqS hq⟩
  obtain ⟨f, hf⟩ := hu.exists_frames (o := o) (hWs y.contMDiff) fun p hp => by
    simpa only [hW] using hy p hp
  refine ⟨_, f, hWs y.contMDiff, fun p hp => ?_, hf⟩
  obtain ⟨r, hr, h⟩ := hvb p hp
  exact ⟨r, hr, congrArg (curveDeriv (E := E) u p) h⟩

variable {o : Manifold.Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}

omit [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] in
/-- The vectors of a frame whose last two vectors are turned. -/
theorem frameVector_rotationLoop (i : M → X) (F : OrientedFrameBundle o)
    (h : finCongr finrank_euclideanSpace_fin.symm (1 : Fin 3) ≠
      finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm 2) (z : Circle) (k : Fin 3) :
    frameVector (E := E) i (OrientedFrameBundle.rotationLoop F _ _ h z) k =
      (![frameVector i F 0, (z : ℂ).re • frameVector i F 1 + (z : ℂ).im • frameVector i F 2,
        -(z : ℂ).im • frameVector i F 1 + (z : ℂ).re • frameVector i F 2] : Fin 3 → E) k := by
  have h1 : ∀ {k l : Fin 3}, k ≠ l → finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm k ≠
    finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm l := fun h => (Equiv.injective _).ne h
  have h2 : ∀ s t : ℝ, threefoldDeriv (E := E) i F.1.1 (s • F.vec (finCongr
      finrank_euclideanSpace_fin.symm 1) + t • F.vec (finCongr finrank_euclideanSpace_fin.symm 2) :
        EuclideanSpace ℝ (Fin 3)) = s • frameVector i F 1 + t • frameVector i F 2 := fun s t =>
    (map_add (threefoldDeriv (E := E) i F.1.1) _ _).trans
      (congrArg₂ (· + ·) (map_smul _ s _) (map_smul _ t _))
  have h3 : ∀ x : EuclideanSpace ℝ (Fin 3), OrientedFrameBundle.rotatedVec F _ _ z
      (finCongr finrank_euclideanSpace_fin.symm k) = x → frameVector (E := E) i
        (OrientedFrameBundle.rotationLoop F _ _ h z) k = threefoldDeriv i F.1.1 x := fun x hx =>
    congrArg (threefoldDeriv (E := E) i F.1.1) hx
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · exact h3 _ ((if_neg (h1 (by simp))).trans (if_neg (h1 (by simp))))
  · exact (h3 _ (if_pos rfl)).trans (h2 _ _)
  · exact (h3 _ ((if_neg (h1 (by simp))).trans (if_pos rfl))).trans (h2 _ _)

/-- **Frames along the boundary that close up.** -/
theorem IsBorderedCurve.exists_closingFrames (hu : IsBorderedCurve J i u)
    (hc : IsSpinTest closes) :
    ∃ (w : Fin 3 → S → E) (f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)),
      (∀ k, IsSmoothAlong u (w k)) ∧
      (∀ p ∈ (𝓡∂ 2).boundary S, ∃ r > 0, w 0 p = curveDeriv u p (EuclideanSpace.single 1 r)) ∧
      (∀ p, i (f p).1.1 = u p ∧ ∀ k, frameVector i (f p) k = w k p) ∧
      ∀ γ : C(Circle, (𝓡∂ 2).boundary S), closes (f.comp γ) := by
  classical
  obtain ⟨w, f, hw, hw0, hf⟩ := hu.exists_boundaryFrames o
  obtain ⟨K, φ, hφ, hφs, hγ, hext⟩ := exists_boundaryCircles S
  let c : Fin K → ℤ := fun k => if closes (f.comp (φ k)) then 0 else 1
  have hzc (k) : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle => ((z ^ c k : Circle) : ℂ) := by
    by_cases h : closes (f.comp (φ k))
    · simpa only [c, if_pos h, zpow_zero] using contMDiff_const
    · have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
      have h1 : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle => (z : ℂ) :=
        contMDiff_coe_sphere (E := ℂ) (n := 1)
      simpa only [c, if_neg h, zpow_one] using h1
  obtain ⟨A, hA, hAφ⟩ := hext (fun k z => ((z ^ c k : Circle) : ℂ).re) fun k =>
    Complex.reCLM.contDiff.contMDiff.comp (hzc k)
  obtain ⟨B, hB, hBφ⟩ := hext (fun k z => ((z ^ c k : Circle) : ℂ).im) fun k =>
    Complex.imCLM.contDiff.contMDiff.comp (hzc k)
  let w' : Fin 3 → S → E := ![w 0, fun p => A p • w 1 p + B p • w 2 p,
    fun p => -B p • w 1 p + A p • w 2 p]
  have hw' : ∀ k, IsSmoothAlong u (w' k) := fun k => by
    fin_cases k
    exacts [hw 0, contMDiff_field_add (isSmoothAlong_smul hA (hw 1)) (isSmoothAlong_smul hB (hw 2)),
      contMDiff_field_add (isSmoothAlong_smul hB.neg (hw 1)) (isSmoothAlong_smul hA (hw 2))]
  let e : Fin 3 → Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) :=
    finCongr finrank_euclideanSpace_fin.symm
  have he : e 1 ≠ e 2 := by simp [e]
  have hrot : ∀ k z l, frameVector (E := E) i
      (OrientedFrameBundle.rotationLoop (f (φ k z)) (e 1) (e 2) he (z ^ c k)) l =
        w' l (φ k z) := fun k z l => by
    rw [frameVector_rotationLoop, (hf _).2, (hf _).2, (hf _).2, ← hAφ, ← hBφ]
    fin_cases l <;> rfl
  obtain ⟨f', hf'⟩ := hu.exists_frames (o := o) hw' fun p hp => by
    obtain ⟨k, z, hz⟩ := hφs ⟨p, hp⟩
    refine ⟨OrientedFrameBundle.rotationLoop (f (φ k z)) (e 1) (e 2) he (z ^ c k), ?_, fun l => ?_⟩
    · rw [← show ((φ k z : (𝓡∂ 2).boundary S) : S) = p from congrArg Subtype.val hz]
      exact (hf _).1
    · rw [← show ((φ k z : (𝓡∂ 2).boundary S) : S) = p from congrArg Subtype.val hz]
      exact hrot k z l
  have hcl : ∀ k, closes (f'.comp (φ k)) := fun k => by
    refine (hc.turn (f.comp (φ k)) (f'.comp (φ k)) (c k) fun z => ?_).2 ?_
    · exact hu.frame_eq (f' (φ k z)) ((hf' _).1.trans (hf _).1.symm) (v := fun l =>
        OrientedFrameBundle.rotatedVec (f (φ k z)) (e 1) (e 2) (z ^ c k) (e l)) fun l =>
          ((hf' _).2 l).trans (hrot k z l).symm
    · by_cases h : closes (f.comp (φ k))
      · simp [c, h]
      · simp [c, h]
  refine ⟨w', f', hw', hw0, hf', fun γ => ?_⟩
  obtain ⟨k, m, h⟩ := hγ γ
  exact hc.of_homotopic _ _ ((ContinuousMap.Homotopic.refl f').comp h.symm) (hc.pow _ m (hcl k))

end BareCurves
