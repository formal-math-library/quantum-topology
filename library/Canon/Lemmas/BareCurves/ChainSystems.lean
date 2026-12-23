/-
Lemmas only: four-chains for all vector fields near a given one.
-/
import Canon.Lemmas.BareCurves.ChainTilt
import Canon.Lemmas.BareCurves.HitChains
import Canon.Lemmas.FactorizationHomology.OpensEmbedding
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.OutwardTransfer

/-!
# Chains for all fields near a given one

The parts of a threefold bound four-chains, which leave it in the directions `J v` and `-J v`.
Small displacements of six-space turn these chains, so that they leave the threefold along any field
near `v`.

## Main result

* `BareCurves.exists_chainSystem`: the system of these chains.
-/

open Filter Function Manifold Metric Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {room : X → Room}
  {U : Opens R3} {i : U → X} {J : EndoField E X}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The derivative of the threefold on a part of it. -/
theorem mfderiv_on_opens (hi : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ i) {P : Opens R3} (hP : P ≤ U)
    (m : P) : (show R3 →L[ℝ] E from mfderiv (𝓡 3) 𝓘(ℝ, E) (fun m : P => i ⟨m, hP m.2⟩) m) =
      (show R3 →L[ℝ] E from mfderiv (𝓡 3) 𝓘(ℝ, E) i ⟨m, hP m.2⟩) := by
  rw [show (fun m : P => i ⟨m, hP m.2⟩) = i ∘ Opens.inclusion hP from rfl,
    mfderiv_comp m (hi.mdifferentiableAt (by simp))
      ((contMDiff_inclusion (n := ∞) hP).mdifferentiableAt (by simp)),
    FactorizationHomology.mfderiv_opens_inclusion]
  rfl

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The derivative of a part of the threefold in six-space. -/
private theorem mfderiv_room_part (hi : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (hrs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Room) ∞ room) {P : Opens R3} (hP : P ≤ U) (m : P) :
    (show R3 →L[ℝ] Room from mfderiv (𝓡 3) 𝓘(ℝ, Room) (fun m : P => room (i ⟨m, hP m.2⟩)) m) =
      (show E →L[ℝ] Room from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Room) room (i ⟨m, hP m.2⟩)).comp
        (show R3 →L[ℝ] E from mfderiv (𝓡 3) 𝓘(ℝ, E) i ⟨m, hP m.2⟩) := by
  rw [← mfderiv_on_opens hi hP m]
  exact mfderiv_comp (g := room) (f := fun m : P => i ⟨m, hP m.2⟩) m
    (hrs.mdifferentiableAt (by simp))
    ((hi.comp (contMDiff_inclusion hP)).mdifferentiableAt (by simp))

variable [FiniteDimensional ℝ E]

/-- A part of a totally real threefold in six-space. -/
private theorem isCore_piece (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (hr : IsOpenEmbedding room)
    (hrs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Room) ∞ room) (hJ : IsAlmostComplexStructure J)
    (hro : (almostComplexOrientation hJ).Preserves roomOrientation room)
    (hL : ∀ m (x y : R3), (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m x) =
      (show E from J (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m y)) → x = 0)
    (hN : ContMDiff (𝓡 3) 𝓘(ℝ, R3 →L[ℝ] Room) ∞ (normalMap room J i)) {P : Opens R3}
    (hP : P ≤ U) :
    IsCore (fun m : P => room (i ⟨m, hP m.2⟩)) fun m => normalMap room J i ⟨m, hP m.2⟩ where
  contMDiff := (hrs.comp hi.contMDiff).comp (contMDiff_inclusion hP)
  isEmbedding := (hr.isEmbedding.comp hi.isEmbedding).comp
    (Topology.IsEmbedding.inclusion hP)
  contMDiff_normal := hN.comp (contMDiff_inclusion hP)
  det_neg m := by
    rw [mfderiv_room_part hi.contMDiff hrs hP m]
    exact det_halves_comp_neg hJ (hro (i ⟨m, hP m.2⟩)) (hL ⟨m, hP m.2⟩) rfl

/-- A displaced point of six-space lies on the threefold only if the point does. -/
private theorem mem_of_add_mem {T : Room → R3 →L[ℝ] Room} {L : Set Room} {r : Room} {η : R3}
    (hT : ∀ s ∈ L, ‖T r‖ ≤ ‖r - s‖ / 2) (hη : η ∈ ball 0 1) (h : r + T r η ∈ L) : r ∈ L := by
  have h1 := hT _ h
  rw [sub_add_cancel_left, norm_neg] at h1
  have h2 : ‖T r η‖ ≤ ‖T r‖ :=
    ((T r).le_of_opNorm_le_of_le le_rfl (mem_ball_zero_iff.1 hη).le).trans (mul_one _).le
  have h3 : T r η = 0 := norm_le_zero_iff.1 (by linarith)
  rwa [h3, add_zero] at h

omit [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] in
/-- Only the points of the threefold are carried to it. -/
private theorem eq_of_displaced_eq (hr : IsOpenEmbedding room) {T : Room → R3 →L[ℝ] Room}
    (hT0 : ∀ m : U, T (room (i m)) = 0)
    (hT1 : ∀ r ∈ range room, ∀ s ∈ range (room ∘ i), ‖T r‖ ≤ ‖r - s‖ / 2) {η : R3}
    (hη : η ∈ ball 0 1) {x : X} {m : U} (h : room x + T (room x) η = room (i m)) : x = i m := by
  obtain ⟨n, hn⟩ := mem_of_add_mem (hT1 _ (mem_range_self x)) hη ⟨m, h.symm⟩
  have h1 : T (room x) = 0 := by
    rw [← hn]
    exact hT0 n
  rw [h1, zero_apply, add_zero] at h
  exact hr.injective h

/-- **The displaced chain** leaves the threefold in the turned directions. -/
private theorem isWall_displaced (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (hr : IsOpenEmbedding room) (hrs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Room) ∞ room) {P : Opens R3}
    (hP : P ≤ U) {v : R3 → R3} {v' : ∀ m : P, TangentSpace (𝓡 3) m} (hv : ∀ m, v' m = v m)
    (C : FourChain J (fun m : P => i ⟨m, hP m.2⟩)
      ((Manifold.Orientation.euclidean 3).restrictOpens P) v')
    {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
    (φ : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ C.carrier) (hφ : o.Preserves C.orientation φ)
    {T : Room → R3 →L[ℝ] Room} (hT : ContDiffOn ℝ ∞ T (range room)) {ρ : R3 → ℝ}
    (hT0 : ∀ m : U, T (room (i m)) = 0 ∧
      fderiv ℝ T (room (i m)) (normalMap room J i m (v m)) = ρ m • normalMap room J i m)
    (hT1 : ∀ r ∈ range room, ∀ s ∈ range (room ∘ i), ‖T r‖ ≤ ‖r - s‖ / 2) {η : R3}
    (hη : η ∈ ball 0 1) {V : P → R3} (hV : ∀ m : P, V m = v m + ρ m • η) :
    IsWall (fun m : P => room (i ⟨m, hP m.2⟩)) (fun m => normalMap room J i ⟨m, hP m.2⟩) univ V o
      (φ.symm ∘ C.edge) fun w => room (C.toFun (φ w)) + T (room (C.toFun (φ w))) η := by
  have h1 : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Room) ∞ fun w => room (C.toFun (φ w)) :=
    hrs.comp (C.isFourChain.contMDiff.comp φ.contMDiff)
  have h2 : ContMDiff (𝓡∂ 4) 𝓘(ℝ, R3 →L[ℝ] Room) ∞ fun w => T (room (C.toFun (φ w))) :=
    hT.contMDiffOn.comp_contMDiff h1 fun w => mem_range_self _
  have hg := h1.add (h2.clm_apply (contMDiff_const (c := η)))
  refine ⟨hg, C.isFourChain.isBoundary.of_diffeomorph rfl
    ⟨φ.toEquiv, φ.contMDiff.of_le (by simp), φ.symm.contMDiff.of_le (by simp)⟩ hφ, fun m => ?_,
    fun w hw => ?_, fun m _ => ?_⟩
  · rw [comp_apply, φ.apply_symm_apply, C.isFourChain.apply_edge]
    simp [(hT0 _).1]
  · obtain ⟨m, -, hm⟩ := hw
    have h3 : C.toFun (φ w) = i ⟨m, hP m.2⟩ :=
      eq_of_displaced_eq hr (fun m => (hT0 m).1) hT1 hη hm.symm
    obtain ⟨m', hm'⟩ := C.isFourChain.mem_range (φ w) ⟨m, h3.symm⟩
    exact ⟨m', (congrArg φ.symm hm').trans (φ.symm_apply_apply w)⟩
  · obtain ⟨ν, hν, hd⟩ := C.isFourChain.exists_ray m
    let n : P := Sum.elim id id m
    let A : R3 →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i ⟨n, hP n.2⟩
    let K : E →L[ℝ] E := J (i ⟨n, hP n.2⟩)
    -- the two sides
    obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, (show E from mfderiv (𝓡∂ 4) 𝓘(ℝ, E) C.toFun (C.edge m) ν) =
        s • K (A (v n)) ∧ (Sum.elim (fun m : P => -normalMap room J i ⟨m, hP m.2⟩ (V m))
          (fun m : P => normalMap room J i ⟨m, hP m.2⟩ (V m)) m : Room) =
        s • normalMap room J i ⟨n, hP n.2⟩ (V n) := by
      have h3 (m : P) : turnedField J (fun m : P => i ⟨m, hP m.2⟩) v' m =
          (show E →L[ℝ] E from J (i ⟨m, hP m.2⟩))
            ((show R3 →L[ℝ] E from mfderiv (𝓡 3) 𝓘(ℝ, E) i ⟨m, hP m.2⟩) (v m)) := by
        rw [← mfderiv_on_opens hi.contMDiff hP m, ← hv m]
        rfl
      rcases m with m | m
      · exact ⟨-1, by rw [hd, neg_one_smul]; exact congrArg Neg.neg (h3 m), (neg_one_smul _ _).symm⟩
      · exact ⟨1, by rw [hd, one_smul]; exact h3 m, (one_smul _ _).symm⟩
    refine ⟨mfderiv (𝓡∂ 4) (𝓡∂ 4) φ.symm (C.edge m) ν, ?_, ?_⟩
    · refine hν.map_mfderiv (φ.symm.mdifferentiable (by simp) _)
        (hφ.diffeomorph_symm _).bijective_mfderiv ?_
      exact (Set.ext_iff.1 (φ.symm.preimage_boundary (by simp)) (C.edge m)).2 hν.1
    · have hx : C.toFun (C.edge m) = i ⟨n, hP n.2⟩ := C.isFourChain.apply_edge m
      let B : E →L[ℝ] Room := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Room) room (C.toFun (C.edge m))
      have hB : B = (show E →L[ℝ] Room from
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Room) room (i ⟨n, hP n.2⟩)) := by
        rw [← hx]
      have hN : B (K (A (v n))) = normalMap room J i ⟨n, hP n.2⟩ (v n) := by rw [hB]; rfl
      have hT2 := hT0 ⟨n, hP n.2⟩
      rw [← hx] at hT2
      have hTd : HasFDerivAt T (fderiv ℝ T (room (C.toFun (C.edge m))))
          (room (C.toFun (C.edge m))) :=
        ((hT.contDiffAt (hr.isOpen_range.mem_nhds (mem_range_self _))).differentiableAt
          (by simp)).hasFDerivAt
      have hG := ((hasFDerivAt_id (𝕜 := ℝ) (room (C.toFun (C.edge m)))).add
        (hTd.clm_apply (hasFDerivAt_const η _))).hasMFDerivAt
      have h3 := mfderiv_comp (C.edge m) (hg.mdifferentiableAt (x := φ.symm (C.edge m)) (by simp))
        (φ.symm.mdifferentiable (by simp) (C.edge m))
      have h4 := (hG.comp (C.edge m) ((hrs.mdifferentiableAt (by simp)).hasMFDerivAt.comp (C.edge m)
        ((C.isFourChain.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt))).mfderiv
      have h5 : ((fun w => room (C.toFun (φ w)) + T (room (C.toFun (φ w))) η) ∘ φ.symm) =
          (fun r => id r + T r η) ∘ (room ∘ C.toFun) := funext fun w => by simp
      let Q (f : C.carrier → Room) : EuclideanSpace ℝ (Fin 4) →L[ℝ] Room :=
        mfderiv (𝓡∂ 4) 𝓘(ℝ, Room) f (C.edge m)
      have h6 := (show _ = Q _ from h3.symm).trans ((congrArg Q h5).trans h4)
      rw [hs']
      refine (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] Room => L ν) h6).trans ?_
      have h7 : B (show E from mfderiv (𝓡∂ 4) 𝓘(ℝ, E) C.toFun (C.edge m) ν) =
          s • normalMap room J i ⟨n, hP n.2⟩ (v n) := by
        rw [hs, map_smul, hN]
      have h8 (y : Room) (hy : y = s • normalMap room J i ⟨n, hP n.2⟩ (v n)) :
          y + ((T (room (C.toFun (C.edge m)))).comp (0 : Room →L[ℝ] R3) +
            (fderiv ℝ T (room (C.toFun (C.edge m)))).flip η) y =
          s • normalMap room J i ⟨n, hP n.2⟩ (V n) := by
        subst hy
        simp [hT2.2, hV, smul_add]
      exact h8 _ h7

omit [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] [ChartedSpace E X] in
/-- Displaced chains are proper. -/
private theorem exists_isCompact_displaced (hr : IsOpenEmbedding room) {W : Type}
    [TopologicalSpace W] {c : ℝ → W → X} (hc : IsProperMap fun q : ℝ × W => (q.1, c q.1 q.2))
    {T : ℝ × Room → R3 →L[ℝ] Room}
    (hT : ∀ t, ∀ r ∈ range room, ‖T (t, r)‖ ≤ 1 ∧ ∀ s ∉ range room, ‖T (t, r)‖ ≤ ‖r - s‖ / 2)
    {S : Set ℝ} (hS : IsCompact S) {Z : Set Room} (hZ : Z ⊆ range room) (hZ' : IsCompact Z) :
    ∃ Y, IsCompact Y ∧ ∀ t ∈ S, ∀ η ∈ ball (0 : R3) 1, ∀ w,
      room (c t w) + T (t, room (c t w)) η ∈ Z → w ∈ Y := by
  obtain ⟨Y, hYO, hY, h⟩ := exists_isCompact_of_norm_le hr.isOpen_range hZ' hZ
  refine ⟨_, (hc.isCompact_preimage (hS.prod (hr.isInducing.isCompact_preimage' hY hYO))).image
    continuous_snd, fun t ht η hη w hw => ⟨(t, w), ⟨ht, h _ _ ?_ (fun s hs => ?_) hw⟩, rfl⟩⟩
  all_goals
    have h1 : ‖T (t, room (c t w)) η‖ ≤ ‖T (t, room (c t w))‖ :=
      ((T (t, room (c t w))).le_of_opNorm_le_of_le le_rfl (mem_ball_zero_iff.1 hη).le).trans
        (mul_one _).le
  · exact h1.trans (hT t _ (mem_range_self _)).1
  · exact h1.trans ((hT t _ (mem_range_self _)).2 s hs)

omit [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] in
/-- Displaced chains depend smoothly on the time and on the direction. -/
private theorem contMDiff_displaced (hrs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Room) ∞ room) {W : Type}
    [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] {c : ℝ → W → X}
    (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, E) ∞ fun q : ℝ × W => c q.1 q.2)
    {T : ℝ × Room → R3 →L[ℝ] Room} (hT : ContDiffOn ℝ ∞ T (univ ×ˢ range room)) :
    ContMDiff (𝓘(ℝ, ℝ × R3).prod (𝓡∂ 4)) 𝓘(ℝ, Room) ∞ fun q : (ℝ × R3) × W =>
      room (c q.1.1 q.2) + T (q.1.1, room (c q.1.1 q.2)) q.1.2 := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ × R3).prod (𝓡∂ 4)) 𝓘(ℝ, Room) ∞
      fun q : (ℝ × R3) × W => room (c q.1.1 q.2) :=
    hrs.comp (hc.comp ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
  have h2 := hT.contMDiffOn.comp_contMDiff
    ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk_space h1)
    fun q => ⟨mem_univ _, mem_range_self _⟩
  exact h1.add (h2.clm_apply (contDiff_snd.contMDiff.comp contMDiff_fst))

/-- A smooth family of vector fields as a function. -/
private theorem exists_field {v : ℝ → ∀ m : U, TangentSpace (𝓡 3) m}
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞
      fun q : ℝ × U => (⟨q.2, v q.1 q.2⟩ : TangentBundle (𝓡 3) U)) :
    ∃ V : ℝ × R3 → R3, ContDiffOn ℝ ∞ V (univ ×ˢ U) ∧ ∀ t (m : U), V (t, m) = v t m := by
  refine exists_contDiffOn_eq (g := fun q => v q.1 q.2) ?_
  have h1 := (contMDiff_snd_tangentBundle_modelSpace R3 (𝓡 3)).comp
    (((contMDiff_subtype_val (U := U) (n := ∞)).contMDiff_tangentMap (m := ∞) (by simp)).comp hv)
  refine h1.congr fun q => ?_
  show _ = mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → R3) q.2 (v q.1 q.2)
  rw [mfderiv_opens_subtype_val]
  rfl

variable {F : Set ℂ} {ι : Type} {part : R3 → ι}

/-- **Chains for all fields near a given one.**  From four-chains that move smoothly with the time
one gets chains that leave the threefold along all vector fields near the given ones. -/
theorem exists_chainSystem {J : ℝ → EndoField E X} {i : thickening F → X}
    (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (hic : IsClosed (range i)) (hJ : ∀ t, IsSmoothFamily J t)
    (hL : ∀ t m (x y : R3), (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m x) =
      (show E from J t (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m y)) → x = 0)
    (hr : IsOpenEmbedding room) (hrs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Room) ∞ room)
    (hro : ∀ t (h : IsAlmostComplexStructure (J t)),
      (almostComplexOrientation h).Preserves roomOrientation room)
    {v : ℝ → ∀ m : thickening F, TangentSpace (𝓡 3) m}
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞
      fun q : ℝ × thickening F => (⟨q.2, v q.1 q.2⟩ : TangentBundle (𝓡 3) (thickening F)))
    (hv0 : ∀ t m, v t m ≠ 0) {piece : ι → Opens R3}
    (hp : ∀ k, piece k ≤ thickening F)
    (hp' : ∀ m ∈ thickening F, ∀ k, m ∈ piece k ↔ part m = k)
    (C : ∀ k t, FourChain (J t) (fun m : piece k => i ⟨m, hp k m.2⟩)
      ((Manifold.Orientation.euclidean 3).restrictOpens (piece k)) (restrictField (v t) (hp k)))
    (φ : ∀ k t, (C k 0).carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ (C k t).carrier)
    (hφ : ∀ k t, (C k 0).orientation.Preserves (C k t).orientation (φ k t))
    (hC : ∀ k, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, E) ∞
      fun q : ℝ × (C k 0).carrier => (C k q.1).toFun (φ k q.1 q.2))
    (hC' : ∀ k, IsProperMap fun q : ℝ × (C k 0).carrier => (q.1, (C k q.1).toFun (φ k q.1 q.2)))
    (hd : ∀ k t w (m : thickening F), part m ≠ k → (C k t).toFun w ≠ i m) :
    ∃ S : ChainSystem part J i, S.room = room ∧
      (∀ t (m : thickening F), S.direction (t, 0) m = v t m) ∧
      ∀ (t : ℝ) (u : BareMap (range i)) (K : Set u.carrier) (k : ι), S.hits k (t, 0) u K =
        hitNumber (C k t).orientation K (room ∘ u.toFun) (room ∘ (C k t).toFun) := by
  have hs := hi.contMDiff
  have hri (x : X) : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Room) room x) :=
    (hro 0 (hJ 0).isAlmostComplexStructure x).bijective_mfderiv.1
  -- the vector fields as functions
  obtain ⟨V, hV, hV'⟩ := exists_field hv
  have hV0 : ∀ t, ∀ m ∈ thickening F, V (t, m) ≠ 0 := fun t m hm => by
    rw [hV' t ⟨m, hm⟩]
    exact hv0 t ⟨m, hm⟩
  obtain ⟨ρ, T, hρ, hT, h1, h2⟩ := exists_chainTilt hi hic hr hrs hri hJ hL hV hV0
  classical
  let sc (z : ℝ × R3) : ℝ := if z.2 ∈ thickening F then ρ z else 1
  have hsc (t : ℝ) (m : R3) (hm : m ∈ thickening F) : sc (t, m) = ρ (t, m) := if_pos hm
  have hsep (t : ℝ) : ∀ r ∈ range room, ∀ s ∈ range (room ∘ i), ‖T (t, r)‖ ≤ ‖r - s‖ / 2 :=
    fun r hr s hs => (h2 t r hr).2 s (Or.inl hs)
  have hJt (t : ℝ) := (hJ t).isAlmostComplexStructure
  let S : ChainSystem part J i :=
    { room := room
      piece := piece
      piece_le := hp
      scale := sc
      direction := fun q m => V (q.1, m) + sc (q.1, m) • q.2
      carrier := fun k => (C k 0).carrier
      orientation := fun k => (C k 0).orientation
      edge := fun k t => (φ k t).symm ∘ (C k t).edge
      toFun := fun k q w => room ((C k q.1).toFun (φ k q.1 w)) +
        T (q.1, room ((C k q.1).toFun (φ k q.1 w))) q.2
      isOpenEmbedding_room := hr
      contMDiff_room := hrs
      mem_piece_iff := hp'
      isCore := fun t k => isCore_piece hi hr hrs (hJt t) (hro t (hJt t)) (hL t)
        ((contMDiff_normalMap hs hrs hJ).comp (contMDiff_const.prodMk contMDiff_id)) (hp k)
      scale_pos := fun z => by
        by_cases hz : z.2 ∈ thickening F
        · exact ((h1 z.1 ⟨z.2, hz⟩).1).trans_eq (hsc z.1 z.2 hz).symm
        · simp [sc, hz]
      contDiffOn_scale := hρ.congr fun z hz => hsc z.1 z.2 hz.2
      direction_eq := fun t η m => by simp
      direction_ne_zero := fun t η hη m hm h => by
        have h3 := (h1 t ⟨m, hm⟩).2.1
        simp only [hsc t m hm] at h
        rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_smul,
          Real.norm_of_nonneg (h1 t ⟨m, hm⟩).1.le] at h3
        exact lt_irrefl _ (h3.trans_le (mul_le_of_le_one_right (h1 t ⟨m, hm⟩).1.le
          (mem_ball_zero_iff.1 hη).le))
      contDiffOn_direction := hV.congr fun z hz => by simp
      isWall := fun k t η hη => isWall_displaced hi hr hrs (hp k) (v := fun m => V (t, m))
        (fun m => (hV' t ⟨m, hp k m.2⟩).symm) (C k t) (φ k t) (hφ k t)
        (T := fun r => T (t, r)) (hT.comp (contDiff_prodMk_right t).contDiffOn
          fun r hr => ⟨mem_univ _, hr⟩) (ρ := fun m => ρ (t, m)) (fun m => (h1 t m).2.2) (hsep t) hη
        fun m => by simp [hsc t m (hp k m.2)]
      contMDiffOn_toFun := fun k => (contMDiff_displaced
        (c := fun t w => (C k t).toFun (φ k t w)) hrs (hC k) hT).contMDiffOn
      notMem := fun k t η hη w m hm h => hd k t _ m hm
        (eq_of_displaced_eq (T := fun r => T (t, r)) hr (fun m => (h1 t m).2.2.1) (hsep t) hη h)
      exists_isCompact := fun k S hS Z hZ hZ' =>
        exists_isCompact_displaced (c := fun t w => (C k t).toFun (φ k t w)) hr (hC' k)
          (fun t r hr => ⟨(h2 t r hr).1, fun s hs => (h2 t r hr).2 s (Or.inr hs)⟩) hS hZ hZ' }
  refine ⟨S, rfl, fun t m => (show V (t, m) + sc (t, m) • (0 : R3) = v t m by
    rw [smul_zero, add_zero, hV']), fun t u K k => ?_⟩
  have h3 : (fun w => room ((C k t).toFun (φ k t w)) +
      T (t, room ((C k t).toFun (φ k t w))) 0) = (room ∘ (C k t).toFun) ∘ φ k t :=
    funext fun w => by simp
  have h4 : HasHits (C k 0).orientation K (room ∘ u.toFun) ((room ∘ (C k t).toFun) ∘ φ k t) =
      HasHits (C k t).orientation K (room ∘ u.toFun) (room ∘ (C k t).toFun) :=
    funext fun n => propext (hasHits_comp_iff (φ k t) (hφ k t))
  exact (congrArg (hitNumber (C k 0).orientation K (room ∘ u.toFun)) h3).trans
    (congrArg (fun P : ℤ → Prop => if h : ∃ n, P n then h.choose else 0) h4)

end BareCurves
