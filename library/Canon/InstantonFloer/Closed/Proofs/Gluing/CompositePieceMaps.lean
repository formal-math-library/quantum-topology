/-
The maps of the pieces of a composite, and the fields of spliced paths in composite frames.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingModel
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeEndPieces
import Canon.InstantonFloer.Closed.Proofs.Gluing.EndWeightExponent
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedCorrections
import Canon.InstantonFloer.Closed.Proofs.Gluing.PieceGlue
import Canon.InstantonFloer.Closed.Proofs.Gluing.SectionPoint

/-!
# The maps of a composite

The maps of the two pieces of a composite are constant where the data rest and agree in the middle,
and glued they are the maps of the composite.  The fields of a spliced path in composite frames are
the spliced fields, the path solves the equation of the composite data far outside, and the fields
bound the components uniformly in the length.

## Main results

* `FarTopology.InstantonClosed.exists_compositePieceMaps`: the maps of the pieces.
* `FarTopology.InstantonClosed.isPieceMaps_composite`: the maps of the composite.
* `FarTopology.InstantonClosed.map_fields_composite`: the fields of a spliced path.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π') (K : Homotopy P' π' P π)

/-- Composite frames are those of a piece wherever it counts. -/
theorem compositeFrame_eq_sides {T : ℝ} {F : ℝ → OrientedFrame o}
    (hl : ∀ t ≤ 0, F t = H.frame (t + T)) (hr : ∀ t, 0 ≤ t → F t = K.frame (t - T)) (hT : 2 ≤ T)
    (t : ℝ) : (t < 1 → F t = H.frame (t + T)) ∧ (-1 < t → F t = K.frame (t - T)) := by
  constructor <;> intro h
  · rcases le_total t 0 with ht | ht
    · exact hl t ht
    · rw [hr t ht, K.frame_left _ (by linarith), H.frame_right _ (by linarith)]
  · rcases le_total 0 t with ht | ht
    · exact hr t ht
    · rw [hl t ht, K.frame_left _ (by linarith), H.frame_right _ (by linarith)]

variable [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- **The maps of the pieces of a composite**: constant on the rays and equal in the middle. -/
theorem exists_compositePieceMaps {n : ℕ} (hn : 2 ≤ n) :
    ∃ (Φ Φ' : ℝ → Completion (PairFields e) → Completion (PairFields e))
      (Λ Z Λ' Z' : ℝ → Completion (PairFields e) →L[ℝ]
        Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsPieceMaps H.frame H.baseGradient H.smooth_frame
        (fun t _ hb => isConnection_baseGradient H t hb) n Φ Λ Z ∧
      IsPieceMaps K.frame (reversedGradient K) (isSmoothFamily_reversedFrame K)
        (fun t _ hb => isConnection_reversedGradient K t hb) n Φ' Λ' Z' ∧
      (∀ s, 1 ≤ s → Φ s = Φ 1 ∧ Λ s = Λ 1 ∧ Z s = Z 1) ∧
      (∀ s, s ≤ 0 → Φ s = Φ 0 ∧ Λ s = Λ 0 ∧ Z s = Z 0) ∧
      (∀ s, 1 ≤ s → Φ' s = Φ' 1 ∧ Λ' s = Λ' 1 ∧ Z' s = Z' 1) ∧
      (∀ s, s ≤ 0 → Φ' s = Φ' 0 ∧ Λ' s = Λ' 0 ∧ Z' s = Z' 0) ∧
      (Φ' 0 = Φ 1 ∧ Λ' 0 = Λ 1 ∧ Z' 0 = Z 1) := by
  refine (exists_gradientMaps H hn).elim fun Ψ hΨ => ?_
  refine (exists_reversedGradientMaps K hn).elim fun Ψ' hΨ' => ?_
  obtain ⟨Φ, Λ, Z, h⟩ := exists_pieceMaps (hF := H.smooth_frame)
    (hG := fun t _ hb => isConnection_baseGradient H t hb) hn (R := 1)
    (fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl])
    hΨ.1 hΨ.2.1 hΨ.2.2.1 hΨ.2.2.2.1
  obtain ⟨Φ', Λ', Z', h'⟩ := exists_pieceMaps (hF := isSmoothFamily_reversedFrame K)
    (hG := fun t _ hb => isConnection_reversedGradient K t hb) hn (R := 1)
    (fun t ht => by rw [K.frame_left t (by linarith), K.frame_left (-1) (by norm_num)])
    (fun t ht => by rw [K.frame_right t ht, K.frame_right 1 le_rfl])
    hΨ'.1 hΨ'.2.1 hΨ'.2.2.1 hΨ'.2.2.2.1
  have hB := baseGradient_eq_of_rays H
  have hB' : ∀ s, 1 ≤ s → reversedGradient K s = reversedGradient K 1 := fun s hs => by
    funext A
    simp only [reversedGradient, (baseGradient_eq_of_rays K).1 s hs]
  have hB'' : ∀ s, s ≤ 0 → reversedGradient K s = reversedGradient K 0 := fun s hs => by
    funext A
    simp only [reversedGradient, (baseGradient_eq_of_rays K).2 s hs]
  have hlo : ∀ {s : ℝ}, s ≤ 0 → s ∈ closure (Iio (0 : ℝ)) := fun hs => by
    rwa [closure_Iio, mem_Iic]
  have hhi : ∀ {s : ℝ}, 1 ≤ s → s ∈ closure (Ioi (1 : ℝ)) := fun hs => by
    rwa [closure_Ioi, mem_Ici]
  have r1 := fun s (hs : 1 ≤ s) => h.eq_of_rest isOpen_Ioi (hhi le_rfl)
    (fun u hu v hv => by rw [H.frame_right u (mem_Ioi.1 hu).le, H.frame_right v (mem_Ioi.1 hv).le])
    (fun u hu v hv => by rw [hB.1 u (mem_Ioi.1 hu).le, hB.1 v (mem_Ioi.1 hv).le]) (hhi hs)
  have r0' := fun s (hs : s ≤ 0) => h'.eq_of_rest isOpen_Iio (hlo le_rfl)
    (fun u hu v hv => by rw [K.frame_left u (mem_Iio.1 hu).le, K.frame_left v (mem_Iio.1 hv).le])
    (fun u hu v hv => by rw [hB'' u (mem_Iio.1 hu).le, hB'' v (mem_Iio.1 hv).le]) (hlo hs)
  refine ⟨Φ, Φ', Λ, Z, Λ', Z', h, h', r1, fun s hs => h.eq_of_rest isOpen_Iio (hlo le_rfl)
      (fun u hu v hv => by
        rw [H.frame_left u (mem_Iio.1 hu).le, H.frame_left v (mem_Iio.1 hv).le])
      (fun u hu v hv => by rw [hB.2 u (mem_Iio.1 hu).le, hB.2 v (mem_Iio.1 hv).le]) (hlo hs),
    fun s hs => h'.eq_of_rest isOpen_Ioi (hhi le_rfl)
      (fun u hu v hv => by
        rw [K.frame_right u (mem_Ioi.1 hu).le, K.frame_right v (mem_Ioi.1 hv).le])
      (fun u hu v hv => by rw [hB' u (mem_Ioi.1 hu).le, hB' v (mem_Ioi.1 hv).le]) (hhi hs),
    r0', ?_⟩
  have hd : driftTerm e H.frame 2 = driftTerm e K.frame (-1) := by
    rw [driftTerm_eq_zero H.frame ((eventually_gt_nhds one_lt_two).mono fun u hu => by
        rw [H.frame_right u hu.le, H.frame_right 2 one_le_two]),
      driftTerm_eq_zero K.frame ((eventually_lt_nhds (show (-1 : ℝ) < 0 by norm_num)).mono
        fun u hu => by rw [K.frame_left u hu.le, K.frame_left (-1) (by norm_num)])]
  obtain ⟨e1, e2, e3⟩ := h.congr h' hd
    (by rw [H.frame_right 2 one_le_two, K.frame_left (-1) (by norm_num)])
    (reversedGradient_eq_baseGradient H K (by norm_num) one_le_two).symm
  obtain ⟨a1, a2, a3⟩ := r1 2 one_le_two
  obtain ⟨b1, b2, b3⟩ := r0' (-1) (by norm_num)
  exact ⟨b1.symm.trans (e1.symm.trans a1), b2.symm.trans (e2.symm.trans a2),
    b3.symm.trans (e3.symm.trans a3)⟩

variable {α η γ : Form M} {L N : ℝ → Form M}

omit [T2Space M] [ConnectedSpace M] in
/-- **The fields of a spliced path in composite frames** combine those of the pieces, for maps
which may depend on the frame. -/
theorem map_fields_composite {X : Type*} [AddCommGroup X] [Module ℝ X]
    (Φ : OrientedFrame o → PairFields e →ₗ[ℝ] X) (b : X) {T : ℝ} {F : ℝ → OrientedFrame o}
    (hl : ∀ t ≤ 0, F t = H.frame (t + T)) (hr : ∀ t, 0 ≤ t → F t = K.frame (t - T)) (hT : 2 ≤ T)
    (hη : IsConnection η) (hL : ∀ t, IsConnection (L t)) (hN : ∀ t, IsConnection (N t)) (t : ℝ) :
    Φ (F t) (frameFields e (F t)
        (formField (F t) (preglue η L N T t) (isConnection_preglue hη hL hN T t))) =
      preglue b (fun u => Φ (H.frame u) (frameFields e (H.frame u)
          (formField (H.frame u) (L u) (hL u))))
        (fun u => Φ (K.frame u) (frameFields e (K.frame u)
          (formField (K.frame u) (N u) (hN u)))) T t := by
  obtain ⟨h₁, h₂⟩ := compositeFrame_eq_sides H K hl hr hT t
  rw [map_fields_preglue (Φ (F t)) hη hL hN (f := F t) (f₁ := H.frame (t + T))
    (f₂ := K.frame (t - T)) (fun h => (h₁ h).symm) (fun h => (h₂ h).symm), preglue]
  rcases le_or_gt 1 t with h | h
  · rw [h₂ (by linarith), spliceCutOff_of_ge h]
    module
  rcases le_or_gt t (-1) with h' | h'
  · rw [h₁ h, spliceCutOff_of_le h']
    module
  rw [show Φ (H.frame (t + T)) = Φ (F t) by rw [h₁ h],
    show Φ (K.frame (t - T)) = Φ (F t) by rw [h₂ h']]
  module

omit [ConnectedSpace M] in
/-- The gauge rows of the spliced fields are the spliced gauge rows. -/
theorem preglue_gaugeRow_composite (n : ℕ) {T : ℝ} {F : ℝ → OrientedFrame o}
    (hl : ∀ t ≤ 0, F t = H.frame (t + T)) (hr : ∀ t, 0 ≤ t → F t = K.frame (t - T)) (hT : 2 ≤ T)
    (hη : IsConnection η) (hL : ∀ t, IsConnection (L t)) (hN : ∀ t, IsConnection (N t)) (t : ℝ) :
    preglue (0 : Completion (PairFields e))
        (fun u => (trivialScale e).embed n
          (formPart (frameHessian e (H.frame u)
              (frameFields e (H.frame u) (formField (H.frame u) (L u) (hL u)))) -
            frameHessian e (H.frame u)
              (frameFields e (H.frame u) (formField (H.frame u) (L u) (hL u)))))
        (fun u => (trivialScale e).embed n
          (formPart (frameHessian e (K.frame u)
              (frameFields e (K.frame u) (formField (K.frame u) (N u) (hN u)))) -
            frameHessian e (K.frame u)
              (frameFields e (K.frame u) (formField (K.frame u) (N u) (hN u))))) T t =
      (trivialScale e).embed n
        (formPart (frameHessian e (F t) (frameFields e (F t)
            (formField (F t) (preglue η L N T t) (isConnection_preglue hη hL hN T t)))) -
          frameHessian e (F t) (frameFields e (F t)
            (formField (F t) (preglue η L N T t) (isConnection_preglue hη hL hN T t)))) :=
  (map_fields_composite H K (fun f => (trivialScale e).embed n ∘ₗ
    (formPart ∘ₗ frameHessian e f - frameHessian e f)) 0 hl hr hT hη hL hN t).symm

variable {T : ℝ}

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- Far enough on both sides the spliced path solves the equation of the composite data. -/
theorem deriv_preglue_composite (hL : H.IsFlowLine α η L) (hN : K.IsFlowLine η γ N)
    {F : ℝ → OrientedFrame o} (hl : ∀ t ≤ 0, F t = H.frame (t + T))
    (hr : ∀ t, 0 ≤ t → F t = K.frame (t - T)) {t : ℝ} (ht : T + 2 ≤ |t|) (hT : 0 ≤ T) (a : Fin 3)
    (x : M) :
    deriv (fun s => preglue η L N T s a x) t =
      pathField e F (concatGradient H K T) t (preglue η L N T t) a x := by
  rcases abs_choice t with h | h <;> rw [h] at ht
  · rw [show (fun s => preglue η L N T s a x) = fun s => preglue η L N T (s + 0) a x by simp,
      (deriv_preglue_comp a x).2 (by linarith), add_zero, deriv_eq_pathField_reversed K hN,
      preglue_of_ge η L N T (by linarith),
      pathField_comp_add (F' := K.frame) (G' := reversedGradient K) (c := -T)
        ((eventually_gt_nhds (show (0 : ℝ) < t by linarith)).mono fun s hs => by
          rw [hr s hs.le, sub_eq_add_neg])
        (by rw [concatGradient_eq_gluedField, gluedField, if_neg (by linarith), sub_eq_add_neg]),
      sub_eq_add_neg]
  · rw [show (fun s => preglue η L N T s a x) = fun s => preglue η L N T (s + 0) a x by simp,
      (deriv_preglue_comp a x).1 (by linarith), add_zero, hL.2.2.1,
      preglue_of_le η L N T (by linarith),
      pathField_comp_add (F' := H.frame) (G' := H.baseGradient) (c := T)
        ((eventually_lt_nhds (show t < 0 by linarith)).mono fun s hs => hl s hs.le)
        (by rw [concatGradient_eq_gluedField, gluedField, if_pos (by linarith)]),
      pathField_homotopy]

/-- The bounds at one time are uniform in the length. -/
theorem exists_norm_le_compositeFields {n : ℕ} (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (F : ℝ → OrientedFrame o), (∀ t ≤ 0, F t = H.frame (t + T)) →
      (∀ t, 0 ≤ t → F t = K.frame (t - T)) → ∀ (u : smoothPaths M) t x,
      ‖((u : PairPath M) t).1 x‖ ≤ C * ‖(trivialScale e).embed n (pathPairFields e F u t)‖ ∧
      ∀ i, ‖e.deriv i ((u : PairPath M) t).1 x‖ ≤
          C * ‖(trivialScale e).embed n (pathPairFields e F u t)‖ ∧
        ‖((u : PairPath M) t).2 i x‖ ≤
          C * ‖(trivialScale e).embed n (pathPairFields e F u t)‖ := by
  obtain ⟨C, hC, hb⟩ := exists_norm_le_embed_pathPairFields H.smooth_frame (R₀ := 1)
    (fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl]) hn
  obtain ⟨C', hC', hb'⟩ := exists_norm_le_embed_pathPairFields (isSmoothFamily_reversedFrame K)
    (R₀ := 1) (fun t ht => by rw [K.frame_left t (by linarith), K.frame_left (-1) (by norm_num)])
    (fun t ht => by rw [K.frame_right t ht, K.frame_right 1 le_rfl]) hn
  refine ⟨C + C', by positivity, fun T F hl hr u t x => ?_⟩
  -- the pair of the time, held for all times, in the frames of a piece
  let c : smoothPaths M := ⟨fun _ => (u : PairPath M) t,
    ⟨(isSmoothPair_slice u.2 t).1.comp contMDiff_snd,
      fun a => ((isSmoothPair_slice u.2 t).2.2 a).1.comp contMDiff_snd⟩, fun _ y => u.2.2 t y⟩
  have key : ∀ {G : ℝ → OrientedFrame o} {s : ℝ}, F t = G s →
      pathPairFields e G c s = pathPairFields e F u t := fun {G s} h => by
    show frameFields e (G s) (smoothField (G s) c s) = frameFields e (F t) (smoothField (F t) u t)
    rw [h]
    exact congrArg _ (toPair_injective (by simp [c]))
  have hmono : ∀ {r D : ℝ}, D ≤ C + C' → r ≤
      D * ‖(trivialScale e).embed n (pathPairFields e F u t)‖ →
      r ≤ (C + C') * ‖(trivialScale e).embed n (pathPairFields e F u t)‖ := fun hD h =>
    h.trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  rcases le_total t 0 with ht | ht
  · obtain ⟨h1, h2⟩ := hb c (t + T) x
    rw [key (hl t ht)] at h1 h2
    exact ⟨hmono (le_add_of_nonneg_right hC') h1, fun i =>
      ⟨hmono (le_add_of_nonneg_right hC') (h2 i).1, hmono (le_add_of_nonneg_right hC') (h2 i).2.1⟩⟩
  · obtain ⟨h1, h2⟩ := hb' c (t - T) x
    rw [key (hr t ht)] at h1 h2
    exact ⟨hmono (le_add_of_nonneg_left hC) h1, fun i =>
      ⟨hmono (le_add_of_nonneg_left hC) (h2 i).1, hmono (le_add_of_nonneg_left hC) (h2 i).2.1⟩⟩

omit [ConnectedSpace M] in
/-- **The maps of a composite** are the glued maps of its pieces. -/
theorem isPieceMaps_composite {Φ Φ' : ℝ → Completion (PairFields e) → Completion (PairFields e)}
    {Λ Z Λ' Z' : ℝ → Completion (PairFields e) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {n : ℕ}
    (h : IsPieceMaps H.frame H.baseGradient H.smooth_frame
      (fun t _ hb => isConnection_baseGradient H t hb) n Φ Λ Z)
    (h' : IsPieceMaps K.frame (reversedGradient K) (isSmoothFamily_reversedFrame K)
      (fun t _ hb => isConnection_reversedGradient K t hb) n Φ' Λ' Z')
    (r1 : ∀ s, 1 ≤ s → Φ s = Φ 1 ∧ Λ s = Λ 1 ∧ Z s = Z 1)
    (r0 : ∀ s, s ≤ 0 → Φ' s = Φ' 0 ∧ Λ' s = Λ' 0 ∧ Z' s = Z' 0)
    (hmid : Φ' 0 = Φ 1 ∧ Λ' 0 = Λ 1 ∧ Z' 0 = Z 1) {F : ℝ → OrientedFrame o}
    {hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b}
    {hG : ∀ t b, IsConnection b → IsConnection (concatGradient H K T t b)} (hT : 2 ≤ T)
    (hl : ∀ t ≤ 0, F t = H.frame (t + T)) (hr : ∀ t, 0 ≤ t → F t = K.frame (t - T)) :
    IsPieceMaps F (concatGradient H K T) hF hG n (gluedField Φ Φ' T) (gluedField Λ Λ' T)
      (gluedField Z Z' T) := by
  have hsides := compositeFrame_eq_sides H K hl hr hT
  refine IsPieceMaps.glue h h' r1 (fun s hs => ?_) (by linarith)
    (fun t ht => (eventually_lt_nhds (show t < 1 by linarith)).mono fun s hs => (hsides s).1 hs)
    (fun t ht => (eventually_gt_nhds (show -1 < t by linarith)).mono fun s hs => by
      rw [(hsides s).2 hs, sub_eq_add_neg])
    (fun t ht => by rw [concatGradient_eq_gluedField, gluedField, if_pos ht])
    (fun t ht => by
      rw [concatGradient_eq_gluedField, gluedField, if_neg (not_le.2 ht), sub_eq_add_neg])
  obtain ⟨a, b, c⟩ := r0 s (by linarith)
  exact ⟨a.trans hmid.1, b.trans hmid.2.1, c.trans hmid.2.2⟩

omit [ConnectedSpace M] in
/-- The moving Hessian of composite frames is glued. -/
theorem gluedField_movingOrderHessian (n : ℕ) {F : ℝ → OrientedFrame o}
    (hl : ∀ t ≤ 0, F t = H.frame (t + T)) (hr : ∀ t, 0 ≤ t → F t = K.frame (t - T)) :
    gluedField (movingOrderHessian e H.frame n) (movingOrderHessian e K.frame n) T =
      movingOrderHessian e F n := funext fun t => by
  unfold gluedField
  split_ifs with ht
  · simp only [movingOrderHessian, hl t ht]
  · simp only [movingOrderHessian, hr t (not_le.1 ht).le]

/-- Glued sums are the sums of the glued. -/
theorem gluedField_add {W : Type*} [Add W] (f g f' g' : ℝ → W) (T t : ℝ) :
    gluedField (fun s => f s + g s) (fun s => f' s + g' s) T t =
      gluedField f f' T t + gluedField g g' T t := by
  unfold gluedField
  split <;> rfl

/-- Weak equations see their term time by time. -/
theorem isWeakPath_congr_term {S X : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {i : S →ₗ[ℝ] X} {A : ℝ → S →ₗ[ℝ] X} {B B' : ℝ → X →L[ℝ] X}
    {f u : ℝ → X} (hB : ∀ t, B t = B' t) (h : IsWeakPath i A B f u) : IsWeakPath i A B' f u := by
  rwa [← funext hB]

/-- The term of a linearised equation at equal points with equal brackets. -/
theorem neg_linearTerm_congr {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : X → X)
    {l l' : X →L[ℝ] X →L[ℝ] X} {x y : X} (hx : x = y) (hl : l = l') :
    -(fderiv ℝ f x + l x) = -(fderiv ℝ f y + l' y) := by
  rw [hx, hl]

omit K [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The weights of a composite grow away from the middle, with a loss linear in the length. -/
theorem le_compositeWeight {δ : ℝ} (hδ : 0 ≤ δ) (T t : ℝ) :
    0 ≤ weightExponent (-δ) 0 (t + T) + weightExponent 0 δ (t - T) ∧
      δ * |t| - (δ * T + δ) ≤ weightExponent (-δ) 0 (t + T) + weightExponent 0 δ (t - T) := by
  obtain ⟨D, -, hD⟩ := exists_weightExponent_end_bounds
  obtain ⟨-, h1, h2, -⟩ := (hD δ hδ (t + T)).1
  obtain ⟨-, h3, h4, -⟩ := (hD δ hδ (t - T)).2.1
  refine ⟨add_nonneg h1 h3, ?_⟩
  rcases abs_choice t with h | h <;> rw [h] <;> linarith

end FarTopology.InstantonClosed

end
