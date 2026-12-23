/-
A fusion of two sectors seen on the vacuum circle of the middle net.
-/
import Canon.ConformalNet.Fusion
import Canon.Lemmas.ConformalNet.Dual.AnnulusStandard
import Canon.Lemmas.ConformalNet.Dual.CircleSplit
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectVacuum.Resolution

/-!
# A fusion of sectors on the vacuum circle of the middle net

Read in the coordinate `(3 x + 1) / 2` the black intervals of a first sector that stay off `0` and
`2`, and in `3 (y + 1) / 2` the white intervals of a second one, are arcs of the vacuum circle of
`B` on which the gluing interval is the lower, resp. the upper half. So both spaces are resolved
into the vacuum space compatibly with the gluing interval, and hence so is the fusion, the entries
of `a ⊠ b` being the products of those of `a` and of `b`.

## Main results

* `FieldTheoryResults.ConformalNets.exists_resolution_black`, `exists_resolution_white`: the two factors.
* `FieldTheoryResults.ConformalNets.exists_fusion_model`: the fusion.
-/

open Set VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B C : Net} {D D' : BicolouredNet A B} {E E' : BicolouredNet B C} {V : B.CircleRep}

/-- The black intervals of a sector that stay off the defect points are resolved into arcs of the
vacuum circle, read in the coordinate `(3 x + 1) / 2`. -/
theorem exists_resolution_black (hB : B.IsConformal) (hV : V.IsVacuum) (H : Sector D D') :
    ∃ (α : Type) (T : α → (H.space →L[ℂ] V.space)), IsResolution T ∧
      ∀ (J J' : Interval) (hJ : J.IsBlack) (hJ' : J'.hi - J'.lo < 4), 1 / 6 ≤ J.lo →
        J.hi ≤ 23 / 12 → J'.lo = (3 * J.lo + 1) / 2 → J'.hi = (3 * J.hi + 1) / 2 →
          ∀ i x v, T i (H.black J hJ x v) =
            V.act J' hJ' (B.map (Interval.affine J J') x) (T i v) := by
  let L : Interval := ⟨1 / 6, 23 / 12, by norm_num⟩
  let L' : Interval := ⟨3 / 4, 27 / 8, by norm_num⟩
  have hL : L.IsBlack := ⟨by norm_num [L], by norm_num [L]⟩
  have hL' : L'.hi - L'.lo < 4 := by norm_num [L']
  let π₀ := (V.act L' hL').comp
    (B.mapHom (Interval.affine L L') (Interval.isPreserving_affine L L'))
  obtain ⟨α, T, hT, hTπ⟩ := exists_resolution (H.black L hL) (H.black_normal L hL) π₀
    ((V.act_normal L' hL').comp (B.normalMapHom _ (Interval.isPreserving_affine L L')))
    ((hV.act_injective hB L' hL').comp (B.map_injective _))
  refine ⟨α, T, hT, fun J J' hJ hJ' h₁ h₂ hlo hhi i x v => ?_⟩
  rw [← H.black_incl hJ hL h₁ h₂ x]
  refine (DFunLike.congr_fun (hTπ i _) v).trans ?_
  show π₀ _ (T i v) = _
  refine congrArg (fun Z : V.space →L[ℂ] V.space => Z (T i v)) ?_
  show V.act L' hL' (B.map (Interval.affine L L') (B.map (Interval.Emb.incl h₁ h₂) x)) = _
  rw [← B.map_comp]
  refine V.act_map_eq hJ' hL' _ _ (fun t => ?_) x
  show L'.lo + (L'.hi - L'.lo) / (L.hi - L.lo) * ((t : ℝ) - L.lo) = _
  rw [Interval.coe_affine_apply, hlo, hhi]
  have h0 : J.hi - J.lo ≠ 0 := (sub_pos.2 J.lt).ne'
  simp only [L, L']
  field_simp
  ring

/-- The white intervals of a sector that stay off the defect points are resolved into arcs of the
vacuum circle, read in the coordinate `3 (y + 1) / 2`. -/
theorem exists_resolution_white (hB : B.IsConformal) (hV : V.IsVacuum) (K : Sector E E') :
    ∃ (β : Type) (T : β → (K.space →L[ℂ] V.space)), IsResolution T ∧
      ∀ (J J' : Interval) (hJ : J.IsWhite) (hJ' : J'.hi - J'.lo < 4), -(23 / 12) ≤ J.lo →
        J.hi ≤ -(1 / 6) → J'.lo = 3 * (J.lo + 1) / 2 → J'.hi = 3 * (J.hi + 1) / 2 →
          ∀ i x v, T i (K.white J hJ x v) =
            V.act J' hJ' (B.map (Interval.affine J J') x) (T i v) := by
  let L : Interval := ⟨-(23 / 12), -(1 / 6), by norm_num⟩
  let L' : Interval := ⟨-(11 / 8), 5 / 4, by norm_num⟩
  have hL : L.IsWhite := ⟨by norm_num [L], by norm_num [L]⟩
  have hL' : L'.hi - L'.lo < 4 := by norm_num [L']
  let π₀ := (V.act L' hL').comp
    (B.mapHom (Interval.affine L L') (Interval.isPreserving_affine L L'))
  obtain ⟨β, T, hT, hTπ⟩ := exists_resolution (K.white L hL) (K.white_normal L hL) π₀
    ((V.act_normal L' hL').comp (B.normalMapHom _ (Interval.isPreserving_affine L L')))
    ((hV.act_injective hB L' hL').comp (B.map_injective _))
  refine ⟨β, T, hT, fun J J' hJ hJ' h₁ h₂ hlo hhi i x v => ?_⟩
  rw [← K.white_incl hJ hL h₁ h₂ x]
  refine (DFunLike.congr_fun (hTπ i _) v).trans ?_
  show π₀ _ (T i v) = _
  refine congrArg (fun Z : V.space →L[ℂ] V.space => Z (T i v)) ?_
  show V.act L' hL' (B.map (Interval.affine L L') (B.map (Interval.Emb.incl h₁ h₂) x)) = _
  rw [← B.map_comp]
  refine V.act_map_eq hJ' hL' _ _ (fun t => ?_) x
  show L'.lo + (L'.hi - L'.lo) / (L.hi - L.lo) * ((t : ℝ) - L.lo) = _
  rw [Interval.coe_affine_apply, hlo, hhi]
  have h0 : J.hi - J.lo ≠ 0 := (sub_pos.2 J.lt).ne'
  simp only [L, L']
  field_simp
  ring

/-- **The fusion of two sectors on the vacuum circle.** Both factors and their fusion are resolved
into the vacuum space, and the entries of `a ⊠ b` are the products of those of `a` and of `b`. -/
theorem exists_fusion_model (hB : B.IsConformal) (hV : V.IsVacuum) {H : Sector D D'}
    {K : Sector E E'} (G : Sector.Gluing H K) :
    ∃ (α β : Type) (Tα : α → (H.space →L[ℂ] V.space)) (Tβ : β → (K.space →L[ℂ] V.space))
      (T : α × β → (G.space →L[ℂ] V.space)),
      IsResolution Tα ∧ IsResolution Tβ ∧ IsResolution T ∧
      (∀ (J J' : Interval) (hJ : J.IsBlack) (hJ' : J'.hi - J'.lo < 4), 1 / 6 ≤ J.lo →
        J.hi ≤ 23 / 12 → J'.lo = (3 * J.lo + 1) / 2 → J'.hi = (3 * J.hi + 1) / 2 →
          ∀ i x v, Tα i (H.black J hJ x v) =
            V.act J' hJ' (B.map (Interval.affine J J') x) (Tα i v)) ∧
      (∀ (J J' : Interval) (hJ : J.IsWhite) (hJ' : J'.hi - J'.lo < 4), -(23 / 12) ≤ J.lo →
        J.hi ≤ -(1 / 6) → J'.lo = 3 * (J.lo + 1) / 2 → J'.hi = 3 * (J.hi + 1) / 2 →
          ∀ i x v, Tβ i (K.white J hJ x v) =
            V.act J' hJ' (B.map (Interval.affine J J') x) (Tβ i v)) ∧
      ∀ (a : H.space →L[ℂ] H.space) (ha) (b : K.space →L[ℂ] K.space) (hb) (p q : α × β) v,
        T p (G.product.mapFirst G.product a ha
            (G.product.mapSecond G.product b hb ((T q).adjoint v))) =
          Tα p.1 (a ((Tα q.1).adjoint (Tβ p.2 (b ((Tβ q.2).adjoint v))))) := by
  obtain ⟨α, Tα, hTα, hα⟩ := exists_resolution_black hB hV H
  obtain ⟨β, Tβ, hTβ, hβ⟩ := exists_resolution_white hB hV K
  obtain ⟨S, U₀, hS, hSR⟩ := hV.exists_standardForm_affine gluingInterval
  obtain ⟨U₁, hU₁, -, hU₁R, -⟩ := G.std.exists_unitary S
  let U : G.std.space ≃ₗᵢ[ℂ] V.space := U₁.trans U₀
  have hU : ∀ x v, U (G.std.rep x v) = V.act upperHalf Net.upperHalf_length
      (B.map (Interval.affine gluingInterval upperHalf) x) (U v) := fun x v =>
    (congrArg U₀ (hU₁ x v)).trans (hS x _)
  have hUR : ∀ x v, U ((G.std.right x).unop v) = V.act Net.lowerHalf Net.lowerHalf_length
      (B.map (Net.toLowerHalf.comp (Interval.affine gluingInterval upperHalf)) x) (U v) :=
    fun x v => (congrArg U₀ (hU₁R x v)).trans (hSR x _)
  obtain ⟨T, hT, hf⟩ := exists_resolution_fusion G.product U hTα (fun i y v => by
      refine U.injective ?_
      rw [U.apply_symm_apply, hUR, U.apply_symm_apply]
      refine (hα gluingBlack Net.lowerHalf isBlack_gluingBlack Net.lowerHalf_length
        (by norm_num [gluingBlack]) (by norm_num [gluingBlack])
        (by norm_num [gluingBlack, Net.lowerHalf]) (by norm_num [gluingBlack, Net.lowerHalf])
        i (B.map toGluingBlack y) v).trans ?_
      refine congrArg (fun z => V.act Net.lowerHalf Net.lowerHalf_length z (Tα i v)) ?_
      rw [← B.map_comp]
      refine B.map_congr (fun t => ?_) y
      show Net.lowerHalf.lo + (Net.lowerHalf.hi - Net.lowerHalf.lo) /
          (gluingBlack.hi - gluingBlack.lo) * ((1 - (t : ℝ)) - gluingBlack.lo) =
        2 - (upperHalf.lo + (upperHalf.hi - upperHalf.lo) /
          (gluingInterval.hi - gluingInterval.lo) * ((t : ℝ) - gluingInterval.lo))
      norm_num [gluingBlack, gluingInterval, Net.lowerHalf, upperHalf]
      ring) hTβ fun j n w => by
      refine U.injective ?_
      rw [U.apply_symm_apply, hU, U.apply_symm_apply]
      refine (hβ gluingWhite upperHalf isWhite_gluingWhite Net.upperHalf_length
        (by norm_num [gluingWhite]) (by norm_num [gluingWhite])
        (by norm_num [gluingWhite, upperHalf]) (by norm_num [gluingWhite, upperHalf])
        j (B.map toGluingWhite n) w).trans ?_
      refine congrArg (fun z => V.act upperHalf Net.upperHalf_length z (Tβ j w)) ?_
      rw [← B.map_comp]
      refine B.map_congr (fun t => ?_) n
      show upperHalf.lo + (upperHalf.hi - upperHalf.lo) /
          (gluingWhite.hi - gluingWhite.lo) * (((t : ℝ) + -1) - gluingWhite.lo) =
        upperHalf.lo + (upperHalf.hi - upperHalf.lo) /
          (gluingInterval.hi - gluingInterval.lo) * ((t : ℝ) - gluingInterval.lo)
      norm_num [gluingWhite, gluingInterval, upperHalf]
      ring
  exact ⟨α, β, Tα, Tβ, T, hTα, hTβ, hT, hα, hβ, hf⟩

end FieldTheoryResults.ConformalNets

end
