/-
Pictures of tangles in the standard box.
-/
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Closing
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Round

/-!
# Pictures of tangles in the standard box

A tangle in normal position is carried onto a drawing by a homeomorphism. When a diffeomorphism that
fixes the boundary of the box carries one tangle onto another one, their drawings belong to isotopic
pictures.

## Main results

* `Checks.BoxTangle.IsBoxDrawing.isotopic`: drawings that are carried onto each other.
* `Checks.BoxTangle.isotopic_of_isDrawnBy`: isotopic tangles have isotopic pictures.
* `Checks.BoxTangle.exists_isDrawnBy`: tangles in normal position are drawn.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy
open scoped ContDiff

noncomputable section

namespace Checks.BoxTangle

/-- A homeomorphism of the plane that fixes the frontier of a compact convex set maps the set onto
itself. -/
theorem image_eq_of_fix_frontier {Q : Set ℂ} (hc : Convex ℝ Q) (hk : IsCompact Q) {φ : ℂ ≃ₜ ℂ}
    (hf : ∀ z ∈ frontier Q, φ z = z) : φ '' Q = Q := by
  have key : ∀ φ : ℂ ≃ₜ ℂ, (∀ z ∈ frontier Q, φ z = z) → φ '' Q ⊆ Q := by
    rintro φ hf _ ⟨z, hz, rfl⟩
    by_contra hw
    -- the ray from `φ z` away from `z` does not meet `Q`
    have h1 : ∀ t : ℝ, 1 ≤ t → z + t * (φ z - z) ∉ Q := fun t ht h => hw (by
      have ht0 : 0 < t := by linarith
      have h2 := hc hz h (a := 1 - t⁻¹) (b := t⁻¹) (sub_nonneg.2 (inv_le_one_of_one_le₀ ht))
        (by positivity) (by ring)
      rwa [show (1 - t⁻¹) • z + t⁻¹ • (z + t * (φ z - z)) = φ z by
        have : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
        simp only [Complex.real_smul]
        push_cast
        field_simp
        ring] at h2)
    have h2 : frontier (φ '' Q) ⊆ Q := by
      rw [← φ.image_frontier]
      rintro _ ⟨q, hq, rfl⟩
      rw [hf q hq]
      exact hk.isClosed.frontier_subset hq
    have h3 : IsPreconnected ((fun t : ℝ => z + t * (φ z - z)) '' Ici 1) :=
      isPreconnected_Ici.image _ (by fun_prop)
    have h4 : (fun t : ℝ => z + t * (φ z - z)) '' Ici 1 ⊆ interior (φ '' Q) := by
      refine h3.subset_left_of_subset_union isOpen_interior
        (hk.image φ.continuous).isClosed.isOpen_compl
        (disjoint_left.2 fun _ h h' => h' (interior_subset h)) ?_ ⟨φ z, ?_, ?_⟩
      · rintro _ ⟨t, ht, rfl⟩
        by_contra! h
        rw [mem_union, not_or, mem_compl_iff, not_not] at h
        exact h1 t ht (h2 ⟨subset_closure h.2, h.1⟩)
      · exact ⟨1, self_mem_Ici, by simp⟩
      · by_contra h
        exact hw (h2 ⟨subset_closure (mem_image_of_mem φ hz), h⟩)
    obtain ⟨C, hC⟩ := (hk.image φ.continuous).isBounded.exists_norm_le
    have h5 : 0 < ‖φ z - z‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hw (by rwa [h]))
    obtain ⟨t, ht, ht'⟩ : ∃ t : ℝ, 1 ≤ t ∧ C + ‖z‖ < t * ‖φ z - z‖ :=
      ⟨max 1 ((C + ‖z‖) / ‖φ z - z‖ + 1), le_max_left _ _, by
        refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) h5.le)
        rw [add_mul, div_mul_cancel₀ _ h5.ne']
        linarith⟩
    have h6 := hC _ (interior_subset (h4 ⟨t, ht, rfl⟩))
    have h7 := norm_sub_le (z + t * (φ z - z)) z
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h7
    linarith
  refine (key φ hf).antisymm fun z hz => ⟨φ.symm z, ?_, φ.apply_symm_apply z⟩
  exact key φ.symm (fun z hz => by rw [φ.symm_apply_eq, hf z hz]) (mem_image_of_mem _ hz)

/-- A homeomorphism that preserves a set and fixes its frontier may be replaced by the identity
outside. -/
theorem exists_eq_outside {Q : Set ℂ} {φ : ℂ ≃ₜ ℂ} (hφ : φ '' Q = Q)
    (hf : ∀ z ∈ frontier Q, φ z = z) :
    ∃ φ' : ℂ ≃ₜ ℂ, (∀ z ∈ Q, φ' z = φ z) ∧ ∀ z ∉ interior Q, φ' z = z := by
  classical
  have hf' : ∀ z ∈ frontier Q, φ.symm z = z := fun z hz => by rw [φ.symm_apply_eq, hf z hz]
  have hmem : ∀ z, φ z ∈ Q ↔ z ∈ Q := fun z => by
    conv_lhs => rw [← hφ, φ.injective.mem_set_image]
  refine ⟨⟨⟨Q.piecewise φ id, Q.piecewise φ.symm id, fun z => ?_, fun z => ?_⟩,
    φ.continuous.piecewise hf continuous_id, φ.symm.continuous.piecewise hf' continuous_id⟩,
    fun z hz => piecewise_eq_of_mem _ _ _ hz, fun z hz => ?_⟩
  · by_cases hz : z ∈ Q
    · rw [piecewise_eq_of_mem _ _ _ hz, piecewise_eq_of_mem _ _ _ ((hmem z).2 hz),
        φ.symm_apply_apply]
    · rw [piecewise_eq_of_notMem _ _ _ hz, id, piecewise_eq_of_notMem _ _ _ hz, id]
  · by_cases hz : z ∈ Q
    · have h1 : φ.symm z ∈ Q := by rwa [← hmem, φ.apply_symm_apply]
      rw [piecewise_eq_of_mem _ _ _ hz, piecewise_eq_of_mem _ _ _ h1, φ.apply_symm_apply]
    · rw [piecewise_eq_of_notMem _ _ _ hz, id, piecewise_eq_of_notMem _ _ _ hz, id]
  · by_cases hz' : z ∈ Q
    · exact (piecewise_eq_of_mem _ _ _ hz').trans (hf z ⟨subset_closure hz', hz⟩)
    · exact piecewise_eq_of_notMem _ _ _ hz'

/-- Homeomorphisms of the plane that move only points of disjoint sets act at once. -/
theorem exists_eq_on_disjoint {ι : Type*} [Finite ι] {g : ι → ℂ ≃ₜ ℂ} {D : ι → Set ℂ}
    (hD : Pairwise fun i j => Disjoint (D i) (D j)) (hg : ∀ i, ∀ z ∉ D i, g i z = z) :
    ∃ G : ℂ ≃ₜ ℂ, (∀ i, ∀ z ∈ D i, G z = g i z) ∧ ∀ z, (∀ i, z ∉ D i) → G z = z := by
  classical
  have := Fintype.ofFinite ι
  have hgD : ∀ i, ∀ z ∈ D i, g i z ∈ D i := fun i z hz => by
    by_contra h
    rw [(g i).injective (hg i _ h)] at h
    exact h hz
  suffices h : ∀ s : Finset ι, ∃ G : ℂ ≃ₜ ℂ, (∀ i ∈ s, ∀ z ∈ D i, G z = g i z) ∧
      ∀ z, (∀ i ∈ s, z ∉ D i) → G z = z by
    obtain ⟨G, h1, h2⟩ := h Finset.univ
    exact ⟨G, fun i => h1 i (Finset.mem_univ i), fun z hz => h2 z fun i _ => hz i⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl ℂ, by simp, fun z _ => rfl⟩
  | insert j s hj ih =>
    obtain ⟨G, h1, h2⟩ := ih
    refine ⟨G.trans (g j), fun i hi z hz => ?_, fun z hz => ?_⟩
    · rw [Homeomorph.trans_apply]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [h2 z fun k hk hk' => disjoint_left.1 (hD (ne_of_mem_of_not_mem hk hj)) hk' hz]
      · rw [h1 i hi z hz, hg j _ (disjoint_left.1 (hD (ne_of_mem_of_not_mem hi hj)) (hgD i z hz))]
    · rw [Homeomorph.trans_apply, h2 z fun i hi => hz i (Finset.mem_insert_of_mem hi),
        hg j z (hz j (Finset.mem_insert_self j s))]

/-- The spokes are kept by dilations about the centre. -/
theorem add_mul_mem_spokes_iff {m : ℕ} {q : ℂ} {t : ℝ} (ht : 0 < t) :
    centre m + t * (q - centre m) ∈ spokes m ↔ q ∈ spokes m := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  simp only [spokes, mem_iUnion, spoke, mem_ofPred_eq]
  refine exists_congr fun j => ⟨fun ⟨r, hr, h⟩ => ⟨t⁻¹ * r, by positivity, ?_⟩,
    fun ⟨r, hr, h⟩ => ⟨t * r, by positivity, ?_⟩⟩
  · rw [add_right_inj] at h
    rw [Complex.ofReal_mul, mul_assoc, ← h, Complex.ofReal_inv, inv_mul_cancel_left₀ ht',
      add_sub_cancel]
  · rw [h, add_sub_cancel_left, Complex.ofReal_mul, mul_assoc]

/-- Intervals of a circle in coordinates. -/
theorem add_mul_mem_connectedComponentIn_iff {v : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {S C : Set ℂ}
    (h : ∀ z ∈ sphere (0 : ℂ) 1, v + ρ * z ∈ S ↔ z ∈ C) {z z' : ℂ}
    (hz : z ∈ sphere (0 : ℂ) 1 \ C) :
    v + ρ * z' ∈ connectedComponentIn (sphere v ρ \ S) (v + ρ * z) ↔
      z' ∈ connectedComponentIn (sphere 0 1 \ C) z := by
  set B := PlaneDiffeo.affineHomeomorph (0 : ℂ) v ρ hρ.ne' with hB
  have hBz : ∀ z, B z = v + ρ * z := fun z => by
    rw [hB, PlaneDiffeo.affineHomeomorph_apply, sub_zero, Complex.real_smul]
  have h1 : B '' (sphere 0 1 \ C) = sphere v ρ \ S := by
    ext p
    obtain ⟨q, rfl⟩ := B.surjective p
    rw [B.injective.mem_set_image, hBz, Set.mem_sdiff, Set.mem_sdiff, IsSameDisc.mem_sphere_iff hρ]
    exact and_congr_right fun hq => not_congr (h q hq).symm
  rw [← hBz, ← hBz, ← h1, ← B.image_connectedComponentIn hz, B.injective.mem_set_image]

/-- The standard box is compact and convex. -/
theorem isCompact_convex_standardBox (k : ℕ) :
    IsCompact (standardBox k) ∧ Convex ℝ (standardBox k) := by
  rw [standardBox_eq]
  exact ⟨isCompact_of_isClosed_isBounded (isClosed_Icc.reProdIm isClosed_Icc)
    ((isBounded_Icc _ _).reProdIm (isBounded_Icc _ _)),
    ((convex_Icc _ _).linear_preimage Complex.reLm).inter
      ((convex_Icc _ _).linear_preimage Complex.imLm)⟩

section Pictures

variable {ι : Type} {k : ℕ} {J : ℕ → ℂ ≃ₜ ℂ} {s : ℕ → ℝ} {X : ι → ShadedPlanar.Colour}
  {u u' : List (ShadedPlanar.Slice ι)} {A A' : Set ℂ} {c c' : ι → ℂ ≃ₜ ℂ} {v v' : ι → ℂ}
  {ρ ρ' : ι → ℝ} {S S' : Set ℂ} {θ θ' : ℂ ≃ₜ ℂ}

/-- **Drawings in the standard box that are carried onto each other have isotopic pictures.** -/
theorem IsBoxDrawing.isotopic {T T' : ShadedPlanar.Picture X (false, k)}
    (hT : T.word = ShadedPlanar.mins 0 k ++ u) (hT' : T'.word = ShadedPlanar.mins 0 k ++ u')
    (hS : IsBoxDrawing X k u v ρ S) (hS' : IsBoxDrawing X k u' v' ρ' S') {ψ : ℂ ≃ₜ ℂ}
    (hfix : ∀ z ∉ interior (standardBox k), ψ z = z)
    (hball : ∀ i, ψ '' closedBall (v i) (ρ i) = closedBall (v' i) (ρ' i))
    (hmem : ∀ z ∈ interior (standardBox k), (∀ i, z ∉ ball (v i) (ρ i)) → (z ∈ S ↔ ψ z ∈ S'))
    (hmark : ∀ i, ∀ z ∈ sphere (0 : ℂ) 1 ∩ cone (2 * (X i).2), ψ (v i + ρ i * z) = v' i + ρ' i * z)
    (hgap : ∀ i, ∀ z ∈ sphere (0 : ℂ) 1 \ cone (2 * (X i).2), ∃ z' ∈ connectedComponentIn
      (sphere 0 1 \ cone (2 * (X i).2)) z, ψ (v i + ρ i * z) = v' i + ρ' i * z') :
    ShadedPlanar.Isotopic T T' := by
  obtain ⟨b, l, R, R', hl, hnorm, hR, hR', hin, hout⟩ := hS.exists_isRoundDrawing hT hT' hS'
  set a := PlaneDiffeo.affineHomeomorph (0 : ℂ) b l hl.ne' with ha
  have haz : ∀ z, a z = b + l * z := fun z => by
    rw [ha, PlaneDiffeo.affineHomeomorph_apply, sub_zero, Complex.real_smul]
  have hψ : ∀ z, (a.symm.trans (ψ.trans a)) (b + l * z) = b + l * ψ z := fun z => by
    rw [← haz, ← haz, Homeomorph.trans_apply, a.symm_apply_apply, Homeomorph.trans_apply]
  have hsurj : ∀ w : ℂ, ∃ z, b + l * z = w := fun w => ⟨a.symm w, by rw [← haz, a.apply_symm_apply]⟩
  have hdist : ∀ v z : ℂ, dist (b + l * z) (b + l * v) = l * dist z v := fun v z => by
    rw [dist_add_left, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hl.le]
  have hcb : ∀ (v : ℂ) (r : ℝ), a '' closedBall v r = closedBall (b + l * v) (l * r) := by
    intro v r
    ext w
    obtain ⟨z, rfl⟩ := hsurj w
    rw [← haz z, a.injective.mem_set_image, haz, mem_closedBall, mem_closedBall, hdist,
      mul_le_mul_iff_right₀ hl]
  have hone : ∀ w, 1 ≤ ‖w‖ → (a.symm.trans (ψ.trans a)) w = w ∧ (w ∈ R ↔ w ∈ R') := fun w hw => by
    obtain ⟨z, rfl⟩ := hsurj w
    have hz : z ∉ interior (standardBox k) := fun h => (hnorm z (interior_subset h)).not_ge hw
    rw [hψ, hfix z hz]
    exact ⟨rfl, hout z hz⟩
  have hpt : ∀ (v z : ℂ) (r : ℝ), b + l * v + (l * r : ℝ) * z = b + l * (v + r * z) := by
    intro v z r
    push_cast
    ring
  have key : IsPictureMap (fun i => b + l * v i) (fun i => l * ρ i) R (fun i => b + l * v' i)
      (fun i => l * ρ' i) R' (a.symm.trans (ψ.trans a)) := by
    refine ⟨(image_ball_of_forall_eq fun w hw => (hone w hw).1).2, fun i => ?_, fun w hw => ?_,
      fun w hw _ => (hone w (mem_sphere_zero_iff_norm.1 hw).ge).1, fun w hw hwR => ?_,
      fun i z hz hzR => ?_, fun i z hz hzR => ?_⟩
    · change a ∘ ψ ∘ a.symm '' _ = _
      rw [← hcb, ← hcb, image_comp, image_comp, ← image_comp a.symm, a.symm_comp_self, image_id,
        hball]
    · obtain ⟨z, rfl⟩ := hsurj w
      by_cases hz : z ∈ interior (standardBox k)
      · have hψz : ψ z ∈ interior (standardBox k) := by
          by_contra h
          exact h (by rwa [ψ.injective (hfix _ h)])
        rw [hψ, (hin z hz).1, (hin _ hψz).2]
        refine hmem z hz fun i hi => hw.2 (mem_iUnion.2 ⟨i, ?_⟩)
        rw [mem_ball, hdist]
        exact mul_lt_mul_of_pos_left hi hl
      · rw [hψ, hfix z hz]
        exact hout z hz
    · obtain ⟨h1, h2⟩ := hone w (mem_sphere_zero_iff_norm.1 hw).ge
      rw [h1]
      exact mem_connectedComponentIn ⟨hw, fun h => hwR (h2.2 h)⟩
    · have h1 := (hR.add_mul_mem_iff i hz).1 hzR
      rw [hpt, hψ, hmark i z ⟨hz, h1⟩, ← hpt]
    · have h1 : z ∈ sphere (0 : ℂ) 1 \ cone (2 * (X i).2) :=
        ⟨hz, fun h => hzR ((hR.add_mul_mem_iff i hz).2 h)⟩
      obtain ⟨z', hz', he⟩ := hgap i z h1
      rw [hpt (v i), hψ, he, ← hpt]
      exact (add_mul_mem_connectedComponentIn_iff (mul_pos hl (hS'.pos i))
        (fun z hz => hR'.add_mul_mem_iff i hz) h1).2 hz'
  obtain ⟨r, hr, hr'⟩ := key.exists_carries hR hR'
  exact isotopic_iff.2 (isoIn_of_carries (valid_iff.1 T.valid).1 (valid_iff.1 T'.valid).1 T.nodup
    T'.nodup (fun i => iff_of_true (T.mem i) (T'.mem i)) hr hr')

/-- The inner boxes are carried onto the discs, without and with their boundaries. -/
theorem IsDrawnBy.image_interior_frontier {m : ι → ℕ} (hθ : IsDrawnBy k J A m c v ρ S θ)
    (hρ : ∀ i, 0 < ρ i) (i : ι) : θ '' (c i '' interior (standardBox (m i))) = ball (v i) (ρ i) ∧
      θ '' (c i '' frontier (standardBox (m i))) = sphere (v i) (ρ i) := by
  rw [(c i).image_interior, θ.image_interior, (c i).image_frontier, θ.image_frontier,
    hθ.image_inner, interior_closedBall _ (hρ i).ne', frontier_closedBall _ (hρ i).ne']
  exact ⟨rfl, rfl⟩

/-- The points of a drawing on the boundary circle of a disc. -/
theorem IsBoxDrawing.add_mul_mem_iff (hS : IsBoxDrawing X k u v ρ S) (i : ι) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) 1) : v i + ρ i * z ∈ S ↔ z ∈ cone (2 * (X i).2) := by
  rw [hS.mem_iff i, add_sub_cancel_left, mul_mem_cone_iff (hS.pos i)]
  rw [mem_closedBall, IsSameDisc.dist_eq (hS.pos i), mem_sphere_zero_iff_norm.1 hz]
  linarith [hS.pos i]

/-- **Tangles in the standard box that are carried onto each other have isotopic pictures**: a
homeomorphism that fixes the boundary of the box carries strings onto strings, boxes onto boxes and
marked points onto marked points. On each box it is a diffeomorphism. -/
theorem isotopic_of_isDrawnBy (hJ : ∀ m, IsTurn m (s m) (J m))
    {T T' : ShadedPlanar.Picture X (false, k)} (hT : T.word = ShadedPlanar.mins 0 k ++ u)
    (hT' : T'.word = ShadedPlanar.mins 0 k ++ u') (hc : ∀ i, IsOrientedDiffeo (c i))
    (hc' : ∀ i, IsOrientedDiffeo (c' i)) (hS : IsBoxDrawing X k u v ρ S)
    (hS' : IsBoxDrawing X k u' v' ρ' S') (hθ : IsDrawnBy k J A (fun i => (X i).2) c v ρ S θ)
    (hθ' : IsDrawnBy k J A' (fun i => (X i).2) c' v' ρ' S' θ') {φ : ℂ ≃ₜ ℂ}
    (hφ : ∀ i, ∃ ψ : ℂ ≃ₜ ℂ, IsOrientedDiffeo ψ ∧ EqOn φ ψ (c i '' standardBox (X i).2))
    (hφk : ∀ z ∈ frontier (standardBox k), φ z = z)
    (hφA : φ '' (A ∩ standardBox k) = A' ∩ standardBox k)
    (hφc : ∀ i, φ '' (c i '' standardBox (X i).2) = c' i '' standardBox (X i).2)
    (hφm : ∀ i j, φ (c i (standardBoxMark (X i).2 j)) = c' i (standardBoxMark (X i).2 j)) :
    ShadedPlanar.Isotopic T T' := by
  obtain ⟨hkc, hkv⟩ := isCompact_convex_standardBox k
  have hφQ := image_eq_of_fix_frontier hkv hkc hφk
  obtain ⟨φ', hφ', hφi⟩ := exists_eq_outside hφQ hφk
  -- the map of the drawings
  obtain ⟨ψ, hψ, hψi⟩ : ∃ ψ : ℂ ≃ₜ ℂ, (∀ z ∈ standardBox k, ψ (θ z) = θ' (φ z)) ∧
      ∀ z ∉ interior (standardBox k), ψ z = z := by
    refine ⟨θ.symm.trans (φ'.trans θ'), fun z hz => ?_, fun z hz => ?_⟩
    · rw [Homeomorph.trans_apply, θ.symm_apply_apply, Homeomorph.trans_apply, hφ' z hz]
    · rw [Homeomorph.trans_apply, θ.symm_apply_eq.2 (hθ.fix z hz).symm, Homeomorph.trans_apply,
        hφi z hz, hθ'.fix z hz]
  -- the boxes lie in the open box
  have hin : ∀ i, ∀ q ∈ standardBox (X i).2, c i q ∈ interior (standardBox k) := fun i q hq => by
    by_contra h
    have h1 : θ (c i q) ∈ closedBall (v i) (ρ i) := by
      rw [← hθ.image_inner i]
      exact mem_image_of_mem θ (mem_image_of_mem (c i) hq)
    rw [hθ.fix _ h] at h1
    exact h (hS.subset i (closedBall_subset_closedBall (by linarith [hS.pos i]) h1))
  have hψc : ∀ i, ∀ q ∈ standardBox (X i).2, ψ (θ (c i q)) = θ' (φ (c i q)) := fun i q hq =>
    hψ _ (interior_subset (hin i q hq))
  refine hS.isotopic hT hT' hS' hψi (fun i => ?_) (fun z hz hzb => ?_) (fun i z hz => ?_)
    fun i z hz => ?_
  · rw [← hθ.image_inner i, ← hθ'.image_inner i, ← hφc i]
    simp only [image_image]
    exact image_congr fun q hq => hψc i q hq
  · obtain ⟨p, rfl⟩ := θ.surjective z
    have hp : p ∈ interior (standardBox k) := by
      by_contra h
      exact h (by rwa [hθ.fix p h] at hz)
    have hφp : φ p ∈ standardBox k := hφQ.le (mem_image_of_mem φ (interior_subset hp))
    have h1 : ∀ i, p ∉ c i '' interior (standardBox (X i).2) := fun i hi =>
      hzb i ((hθ.image_interior_frontier hS.pos i).1.le (mem_image_of_mem θ hi))
    have h2 : ∀ i, φ p ∉ c' i '' interior (standardBox (X i).2) := fun i hi => h1 i (by
      rwa [(c' i).image_interior, ← hφc i, ← φ.image_interior, φ.injective.mem_set_image,
        ← (c i).image_interior] at hi)
    rw [hψ p (interior_subset hp), ← hθ.mem_iff p (interior_subset hp) h1, ← hθ'.mem_iff _ hφp h2]
    have h3 : φ p ∈ φ '' (A ∩ standardBox k) ↔ φ p ∈ A' ∩ standardBox k := by rw [hφA]
    rwa [φ.injective.mem_set_image, mem_inter_iff, mem_inter_iff,
      and_iff_left (interior_subset hp), and_iff_left hφp] at h3
  · obtain ⟨j, hj, rfl⟩ := exists_eq_markDir hz
    have h1 := hψc i _ (standardBoxMark_mem (X i).2 ⟨j, hj⟩)
    rwa [hφm, hθ.mark i ⟨j, hj⟩, hθ'.mark i ⟨j, hj⟩] at h1
  · -- the interval of `z` in the first drawing
    obtain ⟨_, ⟨w, hw, rfl⟩, hwz⟩ := (hθ.image_interior_frontier hS.pos i).2.ge
      ((IsSameDisc.mem_sphere_iff (hS.pos i)).2 hz.1)
    have hwQ := (isCompact_convex_standardBox (X i).2).1.isClosed.frontier_subset hw
    have hwm : w ∉ range (standardBoxMark (X i).2) := by
      rintro ⟨j, rfl⟩
      rw [hθ.mark i j] at hwz
      have h1 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hS.pos i).ne') (add_left_cancel hwz)
      exact hz.2 (h1 ▸ Or.inr ⟨j, j.2, 1, zero_le_one, by rw [Complex.ofReal_one, one_mul]⟩)
    have h1 := hθ.gap i w hw hwm
    -- the diffeomorphism in the charts of the boxes
    obtain ⟨κ, hκ, hκz⟩ : ∃ κ : ℂ ≃ₜ ℂ, IsOrientedDiffeo κ ∧
        ∀ q ∈ standardBox (X i).2, c' i (κ q) = φ (c i q) := by
      obtain ⟨ψ', hψ', hφψ⟩ := hφ i
      refine ⟨(c i).trans (ψ'.trans (c' i).symm), ?_, fun q hq => ?_⟩
      · have h2 := isOrientedDiffeo_iff.1 (hc i)
        exact isOrientedDiffeo_iff.2 (h2.trans ((isOrientedDiffeo_iff.1 hψ').trans
          (isOrientedDiffeo_iff.1 (hc' i)).symm))
      · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, (c' i).apply_symm_apply,
          hφψ (mem_image_of_mem _ hq)]
    have hκQ : κ '' standardBox (X i).2 = standardBox (X i).2 := by
      refine (c' i).injective.image_injective ?_
      rw [← hφc i, image_image, image_image]
      exact image_congr hκz
    have hκm : ∀ j, κ (standardBoxMark (X i).2 j) = standardBoxMark (X i).2 j := fun j =>
      (c' i).injective ((hκz _ (standardBoxMark_mem _ j)).trans (hφm i j))
    have hκw : κ w ∈ frontier (standardBox (X i).2) := by
      rw [← hκQ, ← κ.image_frontier]
      exact mem_image_of_mem κ hw
    have hκw' : κ w ∉ range (standardBoxMark (X i).2) := fun ⟨j, hj⟩ =>
      hwm ⟨j, κ.injective ((hκm j).trans hj)⟩
    have h2 := hθ'.gap i (κ w) hκw hκw'
    have h3 := (hJ _).mem_connectedComponentIn hκ hκQ hκm hw hwm
    obtain ⟨z', he, -⟩ := IsSameDisc.exists_eq (hS'.pos i) (v' i) (θ' (c' i (κ w)))
    -- all intervals are read on the unit circle
    have h4 : J (X i).2 w / ‖J (X i).2 w‖ ∈ sphere (0 : ℂ) 1 \ cone (2 * (X i).2) :=
      connectedComponentIn_nonempty_iff.1 ⟨_, h3⟩
    have h5 := connectedComponentIn_subset _ _ h3
    rw [hwz, add_mul_mem_connectedComponentIn_iff (hS.pos i)
      (fun z hz => hS.add_mul_mem_iff i hz) h4] at h1
    rw [← he, add_mul_mem_connectedComponentIn_iff (hS'.pos i)
      (fun z hz => hS'.add_mul_mem_iff i hz) h5] at h2
    refine ⟨z', ?_, ?_⟩
    · rwa [← connectedComponentIn_eq h1, connectedComponentIn_eq h3]
    · rw [← hwz, hψc i w hwQ, ← hκz w hwQ, he]

/-- **A tangle in normal position is drawn by the drawing that shows it**: in the disc of every box
the turned box is made round. -/
theorem exists_isDrawnBy [Finite ι] (hJ : ∀ m, IsTurn m (s m) (J m))
    (hA : IsNormal k J A (fun i => (X i).2) c) (hS : IsBoxDrawing X k u v ρ S)
    (hθ : IsShownBy k J A (fun i => (X i).2) c v ρ S θ) :
    ∃ θ', IsDrawnBy k J A (fun i => (X i).2) c v ρ S θ' := by
  choose G hG hGQ hGf hGr _ using fun i => (hJ (X i).2).exists_round
  obtain ⟨M, hM, hM'⟩ := exists_eq_on_disjoint (g := fun i => ((c i).symm.trans (G i)).trans (c i))
    hA.disjoint fun i z hz => by
      change c i (G i ((c i).symm z)) = z
      rw [hG i, (c i).apply_symm_apply]
      by_contra! h
      exact hz ⟨_, (by linarith : ‖J (X i).2 ((c i).symm z)‖ ≤ 3), (c i).apply_symm_apply z⟩
  have hMc : ∀ i z, ‖J (X i).2 z‖ ≤ 3 → M (c i z) = c i (G i z) := fun i z hz => by
    rw [hM i _ ⟨z, hz, rfl⟩, Homeomorph.trans_apply, Homeomorph.trans_apply,
      (c i).symm_apply_apply]
  have hQ : ∀ i, ∀ z ∈ standardBox (X i).2, ‖J (X i).2 z‖ ≤ 3 := fun i z hz => by
    have h1 := mem_ball_zero_iff.1 ((hJ (X i).2).subset (mem_image_of_mem _ hz))
    linarith
  have hone : ∀ i, ∀ z ∉ interior (standardBox (X i).2), 1 ≤ ‖J (X i).2 (G i z)‖ := fun i z hz => by
    by_contra! h
    have h1 : {p | ‖J (X i).2 (G i p)‖ < 1} ⊆ interior (standardBox (X i).2) :=
      interior_maximal (fun p hp => (hGQ i p).2 (le_of_lt hp)) (isOpen_lt
        (((J (X i).2).continuous.comp (G i).continuous).norm) continuous_const)
    exact hz (h1 h)
  have hfr : ∀ i, ∀ z ∈ frontier (standardBox (X i).2),
      M.trans θ (c i z) = v i + ρ i * (J (X i).2 z / ‖J (X i).2 z‖) := fun i z hz => by
    have hzQ := (isCompact_convex_standardBox (X i).2).1.isClosed.frontier_subset hz
    rw [Homeomorph.trans_apply, hMc i z (hQ i z hzQ), hθ.inner i _ ((hGQ i z).1 hzQ), hGf i z hz]
  refine ⟨M.trans θ, fun z hz => ?_, fun i => ?_, fun z hz hzc => ?_, fun i j => ?_,
    fun i z hz hzm => ?_⟩
  · obtain ⟨C, hC, -, hC'⟩ := hθ.isInside
    rw [Homeomorph.trans_apply, hM' z fun i ⟨q, hq, h⟩ => hz (h ▸ hA.inside i q hq),
      hC' z fun h => hz (hC h)]
  · ext w
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [Homeomorph.trans_apply, hMc i z (hQ i z hz), hθ.inner i _ ((hGQ i z).1 hz),
        mem_closedBall, IsSameDisc.dist_eq (hS.pos i)]
      exact mul_le_of_le_one_right (hS.pos i).le ((hGQ i z).1 hz)
    · intro hw
      obtain ⟨y, rfl, hy⟩ := IsSameDisc.exists_eq (hS.pos i) (v i) w
      rw [mem_closedBall, hy, mul_le_iff_le_one_right (hS.pos i)] at hw
      obtain ⟨z, rfl⟩ := ((G i).trans (J (X i).2)).surjective y
      have hz := (hGQ i z).2 hw
      refine ⟨_, ⟨z, hz, rfl⟩, ?_⟩
      rw [Homeomorph.trans_apply, hMc i z (hQ i z hz)]
      exact hθ.inner i _ hw
  · have hball : ∀ j p, θ p ∈ ball (v j) (ρ j) → ∃ q, ‖J (X j).2 q‖ < 1 ∧ c j q = p := by
      intro j p hp
      obtain ⟨y, hy, hyn⟩ := IsSameDisc.exists_eq (hS.pos j) (v j) (θ p)
      obtain ⟨q, rfl⟩ := (J (X j).2).surjective y
      rw [mem_ball, hyn, mul_lt_iff_lt_one_right (hS.pos j)] at hp
      exact ⟨q, hp, θ.injective ((hθ.inner j q hp.le).trans hy)⟩
    by_cases h : ∃ i q, ‖J (X i).2 q‖ ≤ 3 ∧ c i q = z
    · obtain ⟨i, q, hq, rfl⟩ := h
      -- the ring about the box `i`
      have h1 := hone i q fun h => hzc i (mem_image_of_mem _ h)
      have h3 : ‖J (X i).2 (G i q)‖ ≤ 3 := by
        by_contra! h3
        rw [(G i).injective (hG i _ (by linarith))] at h3
        exact h3.not_ge hq
      obtain ⟨t, ht, htq⟩ := hGr i q
      rw [Homeomorph.trans_apply, hMc i q hq, ← hθ.mem_iff _ (interior_subset (hA.inside i _ h3)),
        hA.inner i q hq, hA.inner i _ h3, htq, add_mul_mem_spokes_iff (by linarith), ← htq]
      · refine and_congr_right fun _ => iff_of_true (fun h4 => hzc i (mem_image_of_mem _ h4))
          fun h4 => h1.not_gt (mem_ball_zero_iff.1 ((hJ _).subset
            (mem_image_of_mem _ (interior_subset h4))))
      · intro j hj
        obtain ⟨p, hp, he⟩ := hball j _ hj
        by_cases hij : i = j
        · subst hij
          rw [(c i).injective he] at hp
          exact h1.not_gt hp
        · exact disjoint_left.1 (hA.disjoint hij) ⟨_, h3, rfl⟩ ⟨p, (by linarith : ‖_‖ ≤ 3), he⟩
    · push Not at h
      rw [Homeomorph.trans_apply, hM' z fun i ⟨q, hq, he⟩ => h i q hq he]
      refine hθ.mem_iff z hz fun j hj => ?_
      obtain ⟨q, hq, he⟩ := hball j z hj
      exact h j q (by linarith) he
  · rw [hfr i _ (standardBoxMark_mem_frontier _ j), (hJ _).div_norm_mark]
  · have hzQ := (isCompact_convex_standardBox (X i).2).1.isClosed.frontier_subset hz
    have h1 : J (X i).2 (G i z) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2
      (((hGQ i z).1 hzQ).antisymm (hone i z hz.2))
    rw [hfr i z hz, ← hGf i z hz]
    refine mem_connectedComponentIn ⟨(IsSameDisc.mem_sphere_iff (hS.pos i)).2 h1, fun h => hzm ?_⟩
    obtain ⟨j, hj, he⟩ := exists_eq_markDir ⟨h1, (hS.add_mul_mem_iff i h1).1 h⟩
    refine ⟨⟨j, hj⟩, (G i).injective ((J (X i).2).injective ?_)⟩
    rw [he, hGf i _ (standardBoxMark_mem_frontier _ _), (hJ _).div_norm_mark]

end Pictures

end Checks.BoxTangle
