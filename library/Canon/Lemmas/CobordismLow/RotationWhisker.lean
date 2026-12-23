import Canon.CobordismLow.Framed.Whiskering
import Canon.Lemmas.CobordismLow.CurveRotation

/-!
# Rotations of composites

Rotations and turnings of one factor of a composite of framed 1-bordisms, extended by whole turns
over the other factor, are rotations and whiskerings of turnings of the composite.

## Main results

* `CobordismLow.FramedBordism.rotate_comp`, `CobordismLow.FramedBordism.comp_rotate`.
* `CobordismLow.FramedBordism.isWhiskerLeft_turning`,
  `CobordismLow.FramedBordism.isWhiskerRight_turning`.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

namespace FramedBordism

variable {X Y Z : FramedPoints}

/-- Equal rotations of one vector pair, unless the pair is zero. -/
theorem recombine_rotation2_congr {S : FramedSurface} {q : SurfaceSpace} {θ θ' : ℝ}
    (h : q ∈ S.carrier → IsWholeTurn (θ - θ')) :
    recombine (rotation2 θ) (S.frame q) = recombine (rotation2 θ') (S.frame q) := by
  by_cases hq : q ∈ S.carrier
  · rw [rotation2_eq_of_sub (h hq)]
  · rw [S.frame_eq_zero q hq, recombine_zero, recombine_zero]

/-- A rotation through whole turns keeps a frame. -/
theorem recombine_rotation2_eq_self {S : FramedSurface} {q : SurfaceSpace} {θ : ℝ}
    (h : q ∈ S.carrier → IsWholeTurn θ) : recombine (rotation2 θ) (S.frame q) = S.frame q := by
  rw [recombine_rotation2_congr (θ' := 0) fun hq ↦ by simpa using h hq, rotation2_zero,
    recombine_one2]

variable {χ χ' : ℝ × Ambient → ℝ}

/-- A rotation of the first factor followed by a bordism is a rotation of the composite. -/
theorem rotate_comp (M : FramedBordism X Y) (N : FramedBordism Y Z)
    (hχ : ContDiffOn ℝ ∞ χ M.curve) (h : M.IsWholeNearEnds χ)
    (hχ' : ContDiffOn ℝ ∞ χ' (M.comp N).curve) (h' : (M.comp N).IsWholeNearEnds χ')
    (hlow : ∀ x ∈ M.curve, x.1 ≤ M.length → IsWholeTurn (χ' x - χ x))
    (hhigh : ∀ x ∈ (M.comp N).curve, M.length < x.1 → IsWholeTurn (χ' x)) :
    (M.rotate χ hχ h).comp N = (M.comp N).rotate χ' hχ' h' := by
  refine FramedBordism.ext rfl (FramedSurface.eq_of_agreeOn_univ fun q _ ↦ ?_)
  rcases le_or_gt q.2.1 M.length with ht | ht
  · have h1 := agreeOn_comp_of_le (M.rotate χ hχ h) N q ht
    have h2 := agreeOn_comp_of_le M N q ht
    refine ⟨h1.1.trans h2.1.symm, h1.2.trans ?_⟩
    change recombine (rotation2 (χ q.2)) (M.toSurface.frame q) =
      recombine (rotation2 (χ' q.2)) ((M.comp N).toSurface.frame q)
    rw [h2.2, recombine_rotation2_congr fun hq ↦ ?_]
    rw [← neg_sub]
    exact (hlow _ ((M.mem_curve_iff q).2 hq) ht).neg
  · have h1 := agreeOn_comp_of_gt (M.rotate χ hχ h) N q ht
    have h2 := agreeOn_comp_of_gt M N q ht
    refine ⟨h1.1.trans h2.1.symm, h1.2.trans ?_⟩
    change _ = recombine (rotation2 (χ' q.2)) ((M.comp N).toSurface.frame q)
    rw [recombine_rotation2_eq_self fun hq ↦ hhigh _ (((M.comp N).mem_curve_iff q).2 hq) ht, h2.2]
    rfl

/-- A bordism followed by a rotation of the second factor is a rotation of the composite. -/
theorem comp_rotate (M : FramedBordism X Y) (N : FramedBordism Y Z)
    (hχ : ContDiffOn ℝ ∞ χ N.curve) (h : N.IsWholeNearEnds χ)
    (hχ' : ContDiffOn ℝ ∞ χ' (M.comp N).curve) (h' : (M.comp N).IsWholeNearEnds χ')
    (hlow : ∀ x ∈ (M.comp N).curve, x.1 ≤ M.length → IsWholeTurn (χ' x))
    (hhigh : ∀ x ∈ (M.comp N).curve, M.length < x.1 →
      IsWholeTurn (χ' x - χ (x.1 - M.length, x.2))) :
    M.comp (N.rotate χ hχ h) = (M.comp N).rotate χ' hχ' h' := by
  refine FramedBordism.ext rfl (FramedSurface.eq_of_agreeOn_univ fun q _ ↦ ?_)
  rcases le_or_gt q.2.1 M.length with ht | ht
  · have h1 := agreeOn_comp_of_le M (N.rotate χ hχ h) q ht
    have h2 := agreeOn_comp_of_le M N q ht
    refine ⟨h1.1.trans h2.1.symm, h1.2.trans ?_⟩
    change _ = recombine (rotation2 (χ' q.2)) ((M.comp N).toSurface.frame q)
    rw [recombine_rotation2_eq_self fun hq ↦ hlow _ (((M.comp N).mem_curve_iff q).2 hq) ht, h2.2]
  · have h1 := agreeOn_comp_of_gt M (N.rotate χ hχ h) q ht
    have h2 := agreeOn_comp_of_gt M N q ht
    refine ⟨h1.1.trans h2.1.symm, h1.2.trans ?_⟩
    set p := q - ((0 : ℝ), (M.length, (0 : Ambient)))
    change recombine (rotation2 (χ p.2)) (N.toSurface.frame p) =
      recombine (rotation2 (χ' q.2)) ((M.comp N).toSurface.frame q)
    rw [h2.2]
    change _ = recombine (rotation2 (χ' q.2)) (N.toSurface.frame p)
    refine recombine_rotation2_congr fun hp ↦ ?_
    have hx := hhigh q.2 (((M.comp N).mem_curve_iff q).2 (h2.1.2 hp)) ht
    have hp2 : p.2 = (q.2.1 - M.length, q.2.2) := by ext <;> simp [p]
    rw [hp2, ← neg_sub]
    exact hx.neg

variable {θ θ' : SurfaceSpace → ℝ}

/-- Whiskering a turning on the left gives a turning of the composite. -/
theorem isWhiskerLeft_turning (M : FramedBordism X Y) (N : FramedBordism Y Z)
    (hθ : ContDiffOn ℝ ∞ θ N.toSurface.carrier)
    (hθ' : ContDiffOn ℝ ∞ θ' (M.comp N).toSurface.carrier)
    {P Q : FramedBordism Y Z} {S : FramedTwoBordism P Q}
    {U : FramedTwoBordism (M.comp P) (M.comp Q)} (hS : S.toSurface = N.turningSurface θ hθ)
    (hU : U.toSurface = (M.comp N).turningSurface θ' hθ') {η : ℝ} (hη : 0 < η)
    (hlow : ∀ q ∈ (M.comp N).toSurface.carrier, q.2.1 < M.length + η → IsWholeTurn (θ' q))
    (hhigh : ∀ q ∈ (M.comp N).toSurface.carrier, M.length - η < q.2.1 →
      IsWholeTurn (θ' q - θ (q.1, (q.2.1 - M.length, q.2.2)))) :
    FramedTwoBordism.IsWhiskerLeft M S U := by
  obtain ⟨δ, hδ, hM, hN⟩ := M.exists_agreeOn_comp N
  refine ⟨min η δ, lt_min hη hδ, fun q hq ↦ ?_, fun q hq ↦ ?_⟩ <;> rw [hU]
  · have hq' : q.2.1 < M.length + min η δ := hq
    obtain ⟨hm, hf⟩ := hM q (show q.2.1 < M.length + δ by linarith [min_le_right η δ])
    refine ⟨hm, ?_⟩
    change recombine (rotation2 (θ' q)) ((M.comp N).toSurface.frame q) = _
    rw [recombine_rotation2_eq_self fun h ↦ hlow q h (by linarith [min_le_left η δ]), hf]
  · have hq' : M.length - min η δ < q.2.1 := hq
    obtain ⟨hm, hf⟩ := hN q (show M.length - δ < q.2.1 by linarith [min_le_right η δ])
    rw [hS]
    refine ⟨hm, ?_⟩
    set p := q - ((0 : ℝ), (M.length, (0 : Ambient)))
    change recombine (rotation2 (θ' q)) ((M.comp N).toSurface.frame q) =
      recombine (rotation2 (θ p)) (N.toSurface.frame p)
    rw [hf]
    change recombine (rotation2 (θ' q)) (N.toSurface.frame p) = _
    refine recombine_rotation2_congr fun hp ↦ ?_
    rw [show p = (q.1, (q.2.1 - M.length, q.2.2)) by ext <;> simp [p]]
    exact hhigh q (hm.2 hp) (by linarith [min_le_left η δ])

/-- Whiskering on the right a turning between bordisms of equal lengths gives a turning of the
composite. -/
theorem isWhiskerRight_turning (M : FramedBordism X Y) (N : FramedBordism Y Z)
    (hθ : ContDiffOn ℝ ∞ θ M.toSurface.carrier)
    (hθ' : ContDiffOn ℝ ∞ θ' (M.comp N).toSurface.carrier)
    {P Q : FramedBordism X Y} (hP : P.length = M.length) (hQ : Q.length = M.length)
    {S : FramedTwoBordism P Q} {U : FramedTwoBordism (P.comp N) (Q.comp N)}
    (hS : S.toSurface = M.turningSurface θ hθ)
    (hU : U.toSurface = (M.comp N).turningSurface θ' hθ') {η : ℝ} (hη : 0 < η)
    (hend : ∀ q ∈ M.toSurface.carrier, M.length - η < q.2.1 → IsWholeTurn (θ q))
    (hlow : ∀ q ∈ (M.comp N).toSurface.carrier, q.2.1 < M.length + η → IsWholeTurn (θ' q - θ q))
    (hhigh : ∀ q ∈ (M.comp N).toSurface.carrier, M.length - η < q.2.1 → IsWholeTurn (θ' q)) :
    FramedTwoBordism.IsWhiskerRight S N U := by
  obtain ⟨δ, hδ, hM, hN⟩ := M.exists_agreeOn_comp N
  obtain ⟨δ', hδ', -, hY⟩ := M.exists_collar
  set ε := min η (min δ δ')
  have hεη : ε ≤ η := min_le_left _ _
  have hεδ : ε ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hεδ' : ε ≤ δ' := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨fun _ ↦ M.length, fun _ ↦ 0, ε, lt_min hη (lt_min hδ hδ'),
    ⟨contDiff_const, fun _ ↦ M.length_nonneg, 0, fun _ _ ↦ hP.symm, fun _ _ ↦ hQ.symm⟩,
    contDiff_const, fun _ _ ↦ rfl, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have hq' : M.length - ε < q.2.1 := hq
    obtain ⟨hm, hf⟩ := hY q (show M.length - δ' < q.2.1 by linarith)
    rw [hS]
    refine ⟨hm, ?_⟩
    change recombine (rotation2 (θ q)) (M.toSurface.frame q) = _
    rw [recombine_rotation2_eq_self fun h ↦ hend q h (by linarith), hf]
  · have hq' : q.2.1 < M.length + ε := hq
    obtain ⟨hm, hf⟩ := hM q (show q.2.1 < M.length + δ by linarith)
    rw [hU, hS]
    refine ⟨hm, ?_⟩
    change recombine (rotation2 (θ' q)) ((M.comp N).toSurface.frame q) =
      recombine (rotation2 (θ q)) (M.toSurface.frame q)
    rw [hf]
    exact recombine_rotation2_congr fun hp ↦ hlow q (hm.2 hp) (by linarith)
  · have hq' : M.length - ε < q.2.1 := hq
    obtain ⟨hm, hf⟩ := hN q (show M.length - δ < q.2.1 by linarith)
    have hun : FramedSurface.unshear (fun _ ↦ M.length) q =
        q - ((0 : ℝ), (M.length, (0 : Ambient))) := by
      ext <;> simp [FramedSurface.unshear]
    rw [hU]
    refine ⟨by rw [hun]; exact hm, ?_⟩
    change recombine (rotation2 (θ' q)) ((M.comp N).toSurface.frame q) = _
    rw [recombine_rotation2_eq_self fun h ↦ hhigh q h (by linarith), hf]
    funext i
    simp only [FramedSurface.shearFrame, hun, zero_mul, Prod.mk_zero_zero, add_zero]
    rfl

end FramedBordism

end CobordismLow
