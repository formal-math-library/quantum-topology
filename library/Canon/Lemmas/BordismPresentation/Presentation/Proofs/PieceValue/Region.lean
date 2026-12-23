/-
A compact band of a height function with one critical point, as a bordism.
-/
import Canon.Lemmas.Bordism.BicollarRegion
import Canon.Lemmas.Bordism.MorseChart
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold
import Canon.Lemmas.Manifold.MorseInvariance
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation
import Canon.Lemmas.Manifold.RegularLevelTube.Tube
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.PieceValue.Model
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.UpperDisc

/-!
# Bordisms from bands of height functions

Let a height function on a manifold of dimension three without boundary have compact bands, one
critical point near the band from `-1` to `1`, quadratic in a chart, and a bicollar of the level
`-1` by a given surface `L`.  Then the band is a bordism from `L` with a Morse function with one
critical point.

## Main results

* `BordismPresentation.Trace.exists_bordism_of_height`: the bordism.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function BordismB Topology
open Manifold (halfLineMk halfLineCoord)
open BordismPresentation.Surgery

noncomputable section

namespace BordismPresentation.Trace

/-- A critical point of a composite with a local diffeomorphism, whatever the two models, lies
over a critical point. -/
theorem isCriticalPoint_of_comp {E E' H H' A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [TopologicalSpace A]
    [ChartedSpace H A] [TopologicalSpace B] [ChartedSpace H' B] {φ : A → B} {a : A}
    (hφ : IsLocalDiffeomorphAt I J ∞ φ a) {f : B → ℝ}
    (hf : MDifferentiableAt J 𝓘(ℝ, ℝ) f (φ a))
    (h : Manifold.IsCriticalPoint I (f ∘ φ) a) : Manifold.IsCriticalPoint J f (φ a) := by
  have hd : MDifferentiableAt I J φ a := hφ.mdifferentiableAt (by simp)
  refine ⟨hf, ContinuousLinearMap.ext fun w => ?_⟩
  obtain ⟨u, rfl⟩ := (hφ.mfderivToContinuousLinearEquiv (by simp)).surjective w
  have h1 := (mfderiv_comp a hf hd).symm.trans h.2
  exact congrArg (fun L : TangentSpace I a →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (f (φ a)) => L u) h1

/-- **The band of a height function is a bordism with one critical point.** -/
theorem exists_bordism_of_height {X : Type} [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
    [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 2))) X]
    [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ X] [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 2)) 1 X]
    (o : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 2)) X) (L : ClosedOrientedManifold 2)
    (β : ℝ × L.carrier → X) {F : X → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ F) (hK : IsCompact (F ⁻¹' Icc (-2) 2))
    (hβ : ∀ q : ℝ × L.carrier, |q.1| < 1 / 2 →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ β q)
    (hinj : InjOn β {q | |q.1| < 1 / 2})
    (hβo : ∀ q : ℝ × L.carrier, |q.1| < 1 / 2 →
      (Manifold.lineOrientation.prod L.orientation).PreservesAt o β q)
    (hFβ : ∀ q : ℝ × L.carrier, |q.1| < 1 / 2 → F (β q) = -1 + q.1)
    (hcover : ∀ x, |F x + 1| < 1 / 2 → x ∈ β '' {q | |q.1| < 1 / 2})
    {σ : ℝ} (hσ : σ ≠ 0) {φ : Model → X}
    (hφ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ φ 0)
    (hFφ : ∀ᶠ z in 𝓝 (0 : Model), F (φ z) = modelQuad σ z)
    (hcrit : ∀ x, F x ∈ Icc (-2) 2 →
      Manifold.IsCriticalPoint (𝓘(ℝ, ℝ).prod (𝓡 2)) F x → x = φ 0)
    {k l : ℕ} (i : EuclideanSpace ℝ (Fin l) →L[ℝ] Model)
    (hi : ∀ v, modelQuad σ (i v) = ‖v‖ ^ 2) (i' : EuclideanSpace ℝ (Fin k) →L[ℝ] Model)
    (hi' : ∀ v, modelQuad σ (i' v) = -‖v‖ ^ 2) :
    ∃ (M : ClosedOrientedManifold 2) (W : BordismB L M) (f : W.carrier → ℝ) (p : W.carrier)
      (j : W.carrier → X),
      IsMorseFunctionOn W f (-1) 1 ∧ {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} = {p} ∧
      HasIndexAt (𝓡∂ (2 + 1)) f p k l ∧ IsEmbedding j ∧ range j = F ⁻¹' Icc (-1) 1 ∧
      (∀ y, j (W.inEnd y) = β (0, y)) ∧ j p = φ 0 := by
  classical
  -- the manifold over the half space
  let Y := Manifold.RealProdOverHalfSpace 2 X
  let Δ : X ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓡∂ (2 + 1)⟯ Y :=
    Manifold.RealProdOverHalfSpace.diffeomorph 2 X ∞
  have : IsManifold (𝓡∂ (2 + 1)) 1 Y := IsManifold.of_le (n := ∞) (by simp)
  have : T2Space Y := Δ.toHomeomorph.t2Space
  have : SigmaCompactSpace Y := Δ.toHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  let oY : Manifold.Orientation (𝓡∂ (2 + 1)) Y := Manifold.RealProdOverHalfSpace.orientation 2 o
  let G : Y → ℝ := F ∘ Δ.symm
  have hG : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ G := hF.comp Δ.symm.contMDiff
  have hGΔ : ∀ x, G (Δ x) = F x := fun x => congrArg F (Δ.symm_apply_apply x)
  have hcritY : ∀ y, G y ∈ Icc (-2) 2 → Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) G y →
      y = Δ (φ 0) := fun y hy hc => by
    have h1 := isCriticalPoint_of_comp (f := F) (Δ.symm.isLocalDiffeomorph y)
      ((hF _).mdifferentiableAt (by simp)) hc
    rw [← hcrit _ hy h1, Δ.apply_symm_apply]
  have hKY : IsCompact (G ⁻¹' Icc (-2) 2) :=
    Δ.toHomeomorph.symm.isCompact_preimage.2 hK
  -- the model chart
  let φ' : Model → Y := Δ ∘ φ
  have hφ' : IsLocalDiffeomorphAt 𝓘(ℝ, Model) (𝓡∂ (2 + 1)) ∞ φ' 0 :=
    isLocalDiffeomorphAt_model
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Y hφ (Δ.isLocalDiffeomorph (φ 0)))
  have hGφ : ∀ᶠ z in 𝓝 (0 : Model), G (φ' z) = modelQuad σ z :=
    hFφ.mono fun z hz => (hGΔ _).trans hz
  have hG0 : G (φ' 0) = 0 := by rw [hGφ.self_of_nhds, modelQuad_zero]
  -- the bicollar of the lower level
  let β₁ : ℝ × L.carrier → Y := Δ ∘ β
  have hβ₁ : ∀ q : ℝ × L.carrier, |q.1| < 1 / 2 →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ β₁ q := fun q hq =>
    IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Y (hβ q hq) (Δ.isLocalDiffeomorph _)
  have hβ₁o : ∀ q : ℝ × L.carrier, |q.1| < 1 / 2 →
      (Manifold.lineOrientation.prod L.orientation).PreservesAt oY β₁ q := fun q hq =>
    (Manifold.ModelChange.preservesAt_equiv_comp_iff _ _
      ((hβ q hq).mdifferentiableAt (by simp))).2 (hβo q hq)
  have hGβ : ∀ q : ℝ × L.carrier, |q.1| < 1 / 2 → G (β₁ q) = -1 + q.1 := fun q hq =>
    (hGΔ _).trans (hFβ q hq)
  -- the tube of the upper level
  let g : Fin 1 → Y → ℝ := fun _ y => 1 - G y
  have hgs : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ fun y => 1 - G y := contMDiff_const.sub hG
  have hreg : Manifold.IsRegularZeroSet (𝓡∂ (2 + 1)) 2 g := by
    refine ⟨fun _ => hgs, fun x _ => BoundarylessManifold.isInteriorPoint,
      finrank_euclideanSpace_fin, fun x hx w => ?_⟩
    have hx1 : G x = 1 := by linarith [show 1 - G x = 0 from hx 0]
    have hd := (hgs x).mdifferentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
    have hne : ¬ Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (fun y => 1 - G y) x := fun hc => by
      have h1 := hcritY x (by rw [hx1]; norm_num) ((Manifold.isCriticalPoint_const_sub_iff _).1 hc)
      rw [h1] at hx1
      exact zero_ne_one (hG0.symm.trans hx1)
    let D : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] ℝ :=
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (fun y => 1 - G y) x
    have hD : D ≠ 0 := fun h0 => hne ⟨hd, h0⟩
    obtain ⟨u, hu⟩ : ∃ u, D u ≠ 0 := not_forall.1 fun h => hD (ContinuousLinearMap.ext h)
    refine ⟨(w 0 / D u) • u, fun m => ?_⟩
    rw [Subsingleton.elim m 0]
    show D ((w 0 / D u) • u) = w 0
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hu]
  have hKg : IsCompact {y | ∀ m, |g m y| ≤ 1 / 2} := by
    refine hKY.of_isClosed_subset ?_ fun y hy => ?_
    · rw [ofPred_forall]
      exact isClosed_iInter fun m => isClosed_le hgs.continuous.abs continuous_const
    · obtain ⟨h1, h2⟩ := abs_le.1 (show |1 - G y| ≤ 1 / 2 from hy 0)
      exact ⟨by linarith, by linarith⟩
  let _ := hreg.chartedSpace
  have := hreg.isManifold
  obtain ⟨η, T, hη, hη', -, -, hTd, hTi, hTim, hTg⟩ := hreg.exists_tube one_half_pos hKg
    fun x _ => BoundarylessManifold.isInteriorPoint
  have : CompactSpace (Manifold.zeroSet g) := isCompact_iff_compactSpace.1
    (hKg.of_isClosed_subset hreg.isClosed fun y hy m => by
      show |g m y| ≤ 1 / 2
      rw [show g m y = 0 from hy m, abs_zero]; norm_num)
  have : LocallyConnectedSpace (Manifold.zeroSet g) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) (Manifold.zeroSet g)
  let e : ℝ ≃L[ℝ] (Fin 1 → ℝ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  obtain ⟨w₁, hw₁, -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph
    (n := ∞) (by simp) Manifold.lineOrientation e.toDiffeomorph
  obtain ⟨R, hR⟩ := Manifold.Orientation.exists_preservesAt_cube_prod (-oY) w₁ hη hTd
  let M : ClosedOrientedManifold 2 := { carrier := Manifold.zeroSet g, orientation := R }
  let Φ : (ℝ × M.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)⟯
      ((Fin 1 → ℝ) × M.carrier) := e.toDiffeomorph.prodCongr (Diffeomorph.refl _ _ _)
  let β₂ : ℝ × M.carrier → Y := T ∘ Φ
  have hcube : ∀ q : ℝ × M.carrier, |q.1| < η → ∀ m, |(Φ q).1 m| < η := fun q hq m => hq
  have hβ₂ : ∀ q : ℝ × M.carrier, |q.1| < η →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ β₂ q := fun q hq =>
    IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Y (Φ.isLocalDiffeomorph q) (hTd _ (hcube q hq))
  have hΦo : ∀ q : ℝ × M.carrier,
      (Manifold.lineOrientation.prod R).PreservesAt (w₁.prod R) Φ q := fun q =>
    (hw₁ q.1).prodMap (Manifold.Orientation.preservesAt_id R q.2)
      ((e.toDiffeomorph.mdifferentiable (by simp)) q.1) mdifferentiableAt_id
  have hβ₂o : ∀ q : ℝ × M.carrier, |q.1| < η →
      (Manifold.lineOrientation.prod R).PreservesAt (-oY) β₂ q := fun q hq =>
    Manifold.Orientation.PreservesAt.comp (g := T) (f := Φ) (hR _ (hcube q hq)) (hΦo q)
      ((hTd _ (hcube q hq)).mdifferentiableAt (by simp)) ((Φ.mdifferentiable (by simp)) q)
  have hGβ₂ : ∀ q : ℝ × M.carrier, |q.1| < η → G (β₂ q) = 1 - q.1 := fun q hq => by
    have h : 1 - G (T (Φ q)) = q.1 := hTg (Φ q) (hcube q hq) 0
    show G (T (Φ q)) = _
    linarith
  have hcover₂ : ∀ y, |1 - G y| < η → ∃ q : ℝ × M.carrier, |q.1| < η ∧ β₂ q = y := fun y hy => by
    have h1 : y ∈ {y | ∀ m, |g m y| < η} := fun _ => hy
    rw [← hTim] at h1
    obtain ⟨q, hq, rfl⟩ := h1
    exact ⟨Φ.symm q, hq 0, congrArg T (Φ.apply_symm_apply q)⟩
  -- the band
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ δ ≤ η :=
    ⟨min (1 / 2) η, lt_min one_half_pos hη, min_le_left _ _, min_le_right _ _⟩
  have habs : ∀ q : EuclideanHalfSpace 1, q.1 0 < δ → |q.1 0| < δ := fun q hq =>
    (abs_of_nonneg q.2).trans_lt hq
  let P : Set Y := G ⁻¹' Icc (-1) 1
  have hP₁ : ∀ q : ℝ × L.carrier, |q.1| < δ → (β₁ q ∈ P ↔ 0 ≤ q.1) := fun q hq => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hq
    show G (β₁ q) ∈ Icc (-1) 1 ↔ _
    rw [hGβ q (hq.trans_le hδ1)]
    exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by linarith⟩⟩
  have hP₂ : ∀ q : ℝ × M.carrier, |q.1| < δ → (β₂ q ∈ P ↔ 0 ≤ q.1) := fun q hq => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hq
    show G (β₂ q) ∈ Icc (-1) 1 ↔ _
    rw [hGβ₂ q (hq.trans_le hδ2)]
    exact ⟨fun h => by linarith [h.2], fun h => ⟨by linarith, by linarith⟩⟩
  have hlow : ∀ y, G y = -1 → ∃ x : L.carrier, y = β₁ (0, x) := fun y hy => by
    have h0 : F (Δ.symm y) = -1 := hy
    obtain ⟨q, hq, hqy⟩ := hcover (Δ.symm y) (by rw [h0]; norm_num)
    have hq0 : q.1 = 0 := by
      have := hFβ q hq
      rw [hqy, h0] at this
      linarith
    refine ⟨q.2, ?_⟩
    rw [← hq0, Prod.mk.eta, ← Δ.apply_symm_apply y, ← hqy]
    rfl
  have htop : ∀ y, G y = 1 → ∃ z : M.carrier, y = β₂ (0, z) := fun y hy => by
    obtain ⟨q, hq, rfl⟩ := hcover₂ y (by rw [hy, sub_self, abs_zero]; exact hη)
    have hq0 : q.1 = 0 := by linarith [hGβ₂ q hq]
    exact ⟨q.2, by rw [← hq0]⟩
  obtain ⟨W, j, hjs, hjinj, hjr, hjd, -, ε, hε, hjin, hjout⟩ :=
    BordismB.exists_of_bicollars oY L M β₁ β₂ P hδ
      (hKY.of_isClosed_subset (isClosed_Icc.preimage hG.continuous)
        (preimage_mono (Icc_subset_Icc (by norm_num) (by norm_num))))
      (fun x _ => BoundarylessManifold.isInteriorPoint)
      (fun q hq => hβ₁ q (hq.trans_le hδ1)) (fun q hq => hβ₂ q (hq.trans_le hδ2))
      (fun q hq r hr h => hinj (show |q.1| < 1 / 2 from (show |q.1| < δ from hq).trans_le hδ1)
        (show |r.1| < 1 / 2 from (show |r.1| < δ from hr).trans_le hδ1) (Δ.injective h))
      (fun q hq r hr h => Φ.injective (hTi (hcube q ((show |q.1| < δ from hq).trans_le hδ2))
        (hcube r ((show |r.1| < δ from hr).trans_le hδ2)) h))
      (disjoint_left.2 fun y ⟨q, hq, hqy⟩ ⟨r, hr, hry⟩ => by
        have hq' : |q.1| < 1 / 2 := (show |q.1| < δ from hq).trans_le hδ1
        have hr' : |r.1| < η := (show |r.1| < δ from hr).trans_le hδ2
        have h1 := hGβ q hq'
        have h2 := hGβ₂ r hr'
        rw [hqy] at h1
        rw [hry] at h2
        linarith [abs_lt.1 hq', abs_lt.1 hr', hη'])
      (fun q hq => Manifold.Orientation.PreservesAt.halfCollar
        (hβ₁o _ ((habs q.1 hq).trans_le hδ1))
        ((hβ₁ _ ((habs q.1 hq).trans_le hδ1)).mdifferentiableAt (by simp)))
      (fun q hq => Manifold.Orientation.PreservesAt.halfCollar
        (hβ₂o _ ((habs q.1 hq).trans_le hδ2))
        ((hβ₂ _ ((habs q.1 hq).trans_le hδ2)).mdifferentiableAt (by simp)))
      hP₁ hP₂ fun y hy => by
        obtain ⟨hy1, hy2⟩ : y ∈ P ∧ y ∉ interior P :=
          ⟨(isClosed_Icc.preimage hG.continuous).frontier_subset hy, hy.2⟩
        by_contra hne
        rw [mem_union, not_or] at hne
        refine hy2 (interior_maximal (preimage_mono Ioo_subset_Icc_self)
          (isOpen_Ioo.preimage hG.continuous) ⟨lt_of_le_of_ne hy1.1 fun h => ?_,
            lt_of_le_of_ne hy1.2 fun h => ?_⟩)
        · obtain ⟨x, rfl⟩ := hlow y h.symm
          exact hne.1 ⟨(0, x), rfl, rfl⟩
        · obtain ⟨z, rfl⟩ := htop y h
          exact hne.2 ⟨(0, z), rfl, rfl⟩
  have hcoord : (halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hin0 : ∀ x, j (W.inEnd x) = β₁ (0, x) := fun x => by
    have := hjin (halfLineMk 0, x) (by rw [hcoord]; exact hε)
    rwa [hcoord] at this
  have hout0 : ∀ z, j (W.outEnd z) = β₂ (0, z) := fun z => by
    have := hjout (halfLineMk 0, z) (by rw [hcoord]; exact hε)
    rwa [hcoord] at this
  let f : W.carrier → ℝ := G ∘ j
  have hf : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ f := hG.comp hjs
  have hfP : ∀ w, f w ∈ Icc (-1) 1 := fun w => (hjr ▸ mem_range_self w : j w ∈ P)
  have hfin : ∀ q : EuclideanHalfSpace 1 × L.carrier, q.1.1 0 < min ε δ →
      f (W.inCollar q) = -1 + q.1.1 0 := fun q hq => by
    show G (j (W.inCollar q)) = _
    rw [hjin q (hq.trans_le (min_le_left _ _))]
    exact hGβ _ ((habs q.1 (hq.trans_le (min_le_right _ _))).trans_le hδ1)
  have hfout : ∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < min ε δ →
      f (W.outCollar q) = 1 - q.1.1 0 := fun q hq => by
    show G (j (W.outCollar q)) = _
    rw [hjout q (hq.trans_le (min_le_left _ _))]
    exact hGβ₂ _ ((habs q.1 (hq.trans_le (min_le_right _ _))).trans_le hδ2)
  have hopen : ∀ {A : Type} [TopologicalSpace A],
      IsOpen {q : EuclideanHalfSpace 1 × A | halfLineCoord q.1 < min ε δ} := fun {A} _ =>
    isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
  have hbd : ∀ w, Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f w →
      w ∉ (𝓡∂ (2 + 1)).boundary W.carrier := fun w hw hb => by
    rw [W.boundary_eq] at hb
    rcases hb with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have hq' : q.1.1 0 < min ε δ := lt_of_eq_of_lt hq (lt_min hε hδ)
      refine Manifold.not_isCriticalPoint_of_comp_eventuallyEq (a := -1) one_ne_zero
        (W.isLocalDiffeomorph_inCollar.contMDiff.mdifferentiable (by simp) q)
        (eventually_of_mem (hopen.mem_nhds hq') fun q' hq' => ?_) hw
      show f (W.inCollar q') = -1 + 1 * q'.1.1 0
      rw [one_mul]
      exact hfin q' hq'
    · have hq' : q.1.1 0 < min ε δ := lt_of_eq_of_lt hq (lt_min hε hδ)
      refine Manifold.not_isCriticalPoint_of_comp_eventuallyEq (a := 1) (neg_ne_zero.2 one_ne_zero)
        (W.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (by simp) q)
        (eventually_of_mem (hopen.mem_nhds hq') fun q' hq' => ?_) hw
      show f (W.outCollar q') = 1 + -1 * q'.1.1 0
      rw [neg_one_mul, ← sub_eq_add_neg]
      exact hfout q' hq'
  have hint : ∀ w, w ∉ (𝓡∂ (2 + 1)).boundary W.carrier →
      w ∈ (𝓡∂ (2 + 1)).interior W.carrier := fun w hw => by
    rw [← ModelWithCorners.compl_boundary] at *
    exact hw
  -- the point
  obtain ⟨p, hp⟩ : Δ (φ 0) ∈ range j := by
    rw [hjr]
    show G (φ' 0) ∈ Icc (-1) 1
    rw [hG0]
    norm_num
  have hpb : p ∉ (𝓡∂ (2 + 1)).boundary W.carrier := fun hb => by
    rw [W.boundary_eq] at hb
    rcases hb with ⟨⟨t, x⟩, ht, rfl⟩ | ⟨⟨t, x⟩, ht, rfl⟩
    · have ht0 : t = halfLineMk 0 := (Manifold.halfLineMk_coord t).symm.trans (congrArg _ ht)
      subst ht0
      have h := hGβ (0, x) (by norm_num)
      rw [← hin0 x, show W.inEnd x = W.inCollar (halfLineMk 0, x) from rfl, hp] at h
      linarith [show G (Δ (φ 0)) = 0 from hG0]
    · have ht0 : t = halfLineMk 0 := (Manifold.halfLineMk_coord t).symm.trans (congrArg _ ht)
      subst ht0
      have h := hGβ₂ (0, x) (by simpa using hη)
      rw [← hout0 x, show W.outEnd x = W.outCollar (halfLineMk 0, x) from rfl, hp] at h
      linarith [show G (Δ (φ 0)) = 0 from hG0]
  have hjp := (hjd p (hint p hpb)).1
  -- the quadratic coordinates at the point
  let ψ : Model → W.carrier := hjp.localInverse ∘ φ'
  have hφ0 : j p = φ' 0 := hp
  have hinv : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ hjp.localInverse (φ' 0) :=
    hφ0 ▸ hjp.localInverse_isLocalDiffeomorphAt
  have hψ : IsLocalDiffeomorphAt 𝓘(ℝ, Model) (𝓡∂ (2 + 1)) ∞ ψ 0 :=
    IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) W.carrier hφ' hinv
  have hψ0 : ψ 0 = p := by
    show hjp.localInverse (φ' 0) = p
    rw [← hφ0]
    exact hjp.localInverse_left_inv hjp.localInverse_mem_target
  have hfψ : f ∘ ψ =ᶠ[𝓝 0] modelQuad σ := by
    have h1 : ∀ᶠ z in 𝓝 (0 : Model), j (hjp.localInverse (φ' z)) = φ' z :=
      hφ'.contMDiffAt.continuousAt.eventually (hφ0 ▸ hjp.localInverse_eventuallyEq_right :
        ∀ᶠ y in 𝓝 (φ' 0), j (hjp.localInverse y) = y)
    filter_upwards [h1, hGφ] with z hz hz'
    show G (j (hjp.localInverse (φ' z))) = _
    rw [hz, hz']
  have hdisc : ∀ {n : ℕ} (h : Model → ℝ) (F' : W.carrier → ℝ)
      (a : EuclideanSpace ℝ (Fin n) →L[ℝ] Model), h 0 = 0 → (∀ v, h (a v) = ‖v‖ ^ 2) →
      F' ∘ ψ =ᶠ[𝓝 0] h → IsUpDisc (𝓡∂ (2 + 1)) F' p (ψ ∘ a) := fun {n} h F' a h0 ha he => by
    have h1 : IsUpDisc 𝓘(ℝ, Model) h 0 a := by
      simpa using isUpDisc_symm_comp (I := 𝓘(ℝ, Model)) (f := h)
        (χ := OpenPartialHomeomorph.refl Model) (mem_univ (0 : Model)) rfl contMDiffOn_id a
        fun v _ => by simp [h0, ha]
    have h2 := (h1.congr he).comp (F := F') (hψ.mdifferentiableAt (by simp))
      (by
        obtain ⟨Θ, hΘ, he⟩ := hψ
        exact eventually_of_mem (Θ.open_source.mem_nhds hΘ) fun z hz =>
          (show IsLocalDiffeomorphAt 𝓘(ℝ, Model) (𝓡∂ (2 + 1)) ∞ ψ z from
            ⟨Θ, hz, he⟩).contMDiffAt.continuousAt)
    rwa [hψ0] at h2
  have hidx : HasIndexAt (𝓡∂ (2 + 1)) f p k l :=
    ⟨⟨_, hdisc _ f i (modelQuad_zero σ) hi hfψ⟩,
      ⟨_, hdisc (fun z => -modelQuad σ z) (fun w => -f w) i' (by simp [modelQuad_zero])
        (fun v => by simp [hi']) hfψ.neg⟩⟩
  have hnd : Manifold.IsNondegenerateCriticalPointB (𝓡∂ (2 + 1)) f p := by
    have hι : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, Model) ∞ hψ.localInverse p :=
      hψ0 ▸ hψ.localInverse_isLocalDiffeomorphAt
    have hι0 : hψ.localInverse p = 0 :=
      hψ0 ▸ hψ.localInverse_left_inv hψ.localInverse_mem_target
    refine Manifold.isNondegenerateCriticalPoint_of_eventuallyEq_comp
      ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint p |>.2 hpb)
      (hι.contMDiffAt.of_le (by norm_cast))
      (hι.mfderivToContinuousLinearEquiv (by simp)).bijective
      ((contDiff_modelQuad σ).contDiffAt.of_le (by norm_cast))
      (by rw [hι0]; exact (fderiv_modelQuad_eq_zero_iff hσ).2 rfl)
      (fun u hu => exists_fderiv_fderiv_modelQuad_ne_zero hσ _ hu) ?_
    have h1 : ∀ᶠ w in 𝓝 p, ψ (hψ.localInverse w) = w :=
      hψ0 ▸ hψ.localInverse_eventuallyEq_right
    have h2 := hι.contMDiffAt.continuousAt.eventually
      (p := fun z => f (ψ z) = modelQuad σ z) (by rw [hι0]; exact hfψ)
    filter_upwards [h1, h2] with w hw hw'
    show f w = modelQuad σ _
    rw [← hw', hw]
  have honly : ∀ w, Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f w → w = p := fun w hw => by
    have hwj := (hjd w (hint w (hbd w hw))).1
    have h1 := (Manifold.isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt hwj
      ((hG _).mdifferentiableAt (by simp))).1 hw
    exact hjinj ((hcritY _ (Icc_subset_Icc (by norm_num) (by norm_num) (hfP w)) h1).trans hp.symm)
  refine ⟨M, W, f, p, Δ.symm ∘ j,
    ⟨hf, by norm_num, ⟨min ε δ, lt_min hε hδ, hfin⟩, ⟨min ε δ, lt_min hε hδ, hfout⟩,
      fun w hw => ⟨lt_of_le_of_ne (hfP w).1 fun h => hw ?_,
        lt_of_le_of_ne (hfP w).2 fun h => hw ?_⟩, fun w hw => honly w hw ▸ hnd⟩,
    Subset.antisymm honly fun w hw => (hw : w = p) ▸ hnd.2.1, hidx,
    Δ.symm.toHomeomorph.isEmbedding.comp (hjs.continuous.isClosedEmbedding hjinj).isEmbedding,
    ?_, fun y => (congrArg Δ.symm (hin0 y)).trans (Δ.symm_apply_apply _),
    (congrArg Δ.symm hp).trans (Δ.symm_apply_apply _)⟩
  · obtain ⟨x, hx⟩ := hlow _ h.symm
    rw [W.boundary_eq]
    exact Or.inl ⟨(halfLineMk 0, x), hcoord, hjinj ((hin0 x).trans hx.symm)⟩
  · obtain ⟨z, hz⟩ := htop _ h
    rw [W.boundary_eq]
    exact Or.inr ⟨(halfLineMk 0, z), hcoord, hjinj ((hout0 z).trans hz.symm)⟩
  · rw [range_comp, hjr]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · exact fun hx => ⟨Δ x, show G (Δ x) ∈ Icc (-1) 1 by rw [hGΔ]; exact hx,
        Δ.symm_apply_apply x⟩

end BordismPresentation.Trace
