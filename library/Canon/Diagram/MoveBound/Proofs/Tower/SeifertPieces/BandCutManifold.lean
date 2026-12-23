/-
A level cut along a band is an irreducible manifold.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Depth.Push
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandFibre
import Canon.Lemmas.TopManifold.Basic
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain

/-!
# The cut of a level along a band

Taking the open middle out of a band of a level leaves a manifold: beside the two sides it is an
annulus times an interval.  A ball of the level bounded by a sphere of the piece misses the band,
which is connected and reaches the frontier.

## Main results

* `LowDimensionalTopology.Tower.IsSeifertBand.isTopologicalManifold_seifertCut`
* `LowDimensionalTopology.Tower.IsSeifertBand.isIrreducible_seifertCut`

This file contains auxiliary lemmas only.
-/

open Set Metric Topology Real

noncomputable section

namespace LowDimensionalTopology.Tower

/-- An angle off the middle sixth equals an angle of that sixth only at the ends. -/
theorem eq_of_exp_eq_exp_third {θ s : ℝ} (hθ : θ ∈ Icc (π / 3) (5 * π / 3))
    (hs : s ∈ Icc (-1 : ℝ) 1) (h : Circle.exp θ = Circle.exp (s * (π / 3))) :
    s = 1 ∧ θ = π / 3 ∨ s = -1 ∧ θ = 5 * π / 3 := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hπ := Real.pi_pos
  have h0 : 0 ≤ (m : ℝ) * (2 * π) := by nlinarith [hθ.1, hs.2]
  have h1 : (m : ℝ) * (2 * π) ≤ 1 * (2 * π) := by nlinarith [hθ.2, hs.1]
  have hm0 : (0 : ℝ) ≤ m := nonneg_of_mul_nonneg_left h0 (by positivity)
  have hm1 : (m : ℝ) ≤ 1 := le_of_mul_le_mul_right h1 (by positivity)
  have : m = 0 ∨ m = 1 := by
    have a : 0 ≤ m := by exact_mod_cast hm0
    have b : m ≤ 1 := by exact_mod_cast hm1
    omega
  rcases this with rfl | rfl
  · refine Or.inl ⟨?_, ?_⟩ <;> push_cast at hm <;> nlinarith [hθ.1, hs.2]
  · refine Or.inr ⟨?_, ?_⟩ <;> push_cast at hm <;> nlinarith [hθ.2, hs.1]

namespace IsSeifertBand

variable {t : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x}
  {β : Circle × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The middle of a band is a part of the wide box. -/
theorem middle_subset_seifertBandBox : (univ ×ˢ Icc 0 1 ×ˢ Ioo (-1) 1 : Set (Circle × ℝ × ℝ)) ⊆
    seifertBandBox 2 :=
  prod_mono subset_rfl (prod_mono subset_rfl
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num))))

/-- A point of the middle on the frontier lies on one of the two tori. -/
theorem middle_inter_frontier_subset (hb : IsSeifertBand X h β) :
    β '' (univ ×ˢ Icc 0 1 ×ˢ Ioo (-1) 1) ∩ frontier X ⊆
      connectedComponentIn (frontier X) (β (1, 0, 0)) ∪
        connectedComponentIn (frontier X) (β (1, 1, 0)) := by
  rintro _ ⟨⟨⟨z, u, s⟩, hq, rfl⟩, hfr⟩
  have hs := (middle_subset_seifertBandBox hq).2.2
  rcases (hb.mem_frontier_iff _ (middle_subset_seifertBandBox hq)).1 hfr with hu | hu <;>
    simp only at hu <;> subst hu
  · exact Or.inl (hb.end_mem_component (Or.inl rfl) z hs)
  · exact Or.inr (hb.end_mem_component (Or.inr rfl) z hs)

/-- Beside a side the piece is an annulus times an interval. -/
theorem exists_chart_side (hb : IsSeifertBand X h β) (z : Circle) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
    (x : seifertCut X β) (hx : (x : EuclideanSpace ℝ (Fin 3)) = β (z, u, σ)) :
    ∃ Φ : OpenPartialHomeomorph (seifertCut X β) (EuclideanHalfSpace 3), x ∈ Φ.source := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let q : (unitInterval × Circle) × unitInterval → Circle × ℝ × ℝ :=
    fun p => (p.1.2, (p.1.1 : ℝ), σ * (1 + p.2))
  have hq : ∀ p, q p ∈ seifertBandBox 2 := fun p => by
    refine ⟨trivial, p.1.1.2, ?_⟩
    show σ * (1 + (p.2 : ℝ)) ∈ Icc (-2) 2
    rcases hσ with rfl | rfl <;> constructor <;> linarith [p.2.2.1, p.2.2.2]
  have hqc : Continuous q := by fun_prop
  have hqinj : Function.Injective q := fun p p' e => by
    simp only [q, Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3⟩ := e
    have e4 : (p.2 : ℝ) = p'.2 := by
      linear_combination σ * e3 - ((p.2 : ℝ) - p'.2) * hσσ
    exact Prod.ext (Prod.ext (Subtype.ext e2) e1) (Subtype.ext e4)
  have hemb : IsEmbedding (β ∘ q) :=
    ((hb.continuousOn.comp_continuous hqc hq).isClosedEmbedding
      fun p p' e => hqinj (hb.injOn (hq p) (hq p') e)).isEmbedding
  have hcut : ∀ p, β (q p) ∈ seifertCut X β := fun p => by
    refine ⟨hb.mapsTo (hq p), ?_⟩
    rintro ⟨w, hw, e⟩
    obtain rfl := hb.injOn (middle_subset_seifertBandBox hw) (hq p) e
    have h3 : σ * (1 + (p.2 : ℝ)) ∈ Ioo (-1 : ℝ) 1 := hw.2.2
    rcases hσ with rfl | rfl <;> linarith [h3.1, h3.2, p.2.2.1]
  let U : Set ((unitInterval × Circle) × unitInterval) := {p | (p.2 : ℝ) < 1}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  let g : U → seifertCut X β := fun p => ⟨β (q p), hcut p⟩
  have hge : IsEmbedding g := (hemb.comp IsEmbedding.subtypeVal).codRestrict _ _
  -- its image is the open band without the other side
  obtain ⟨O, hO, hOX⟩ := hb.exists_isOpen
  let K : Set (EuclideanSpace ℝ (Fin 3)) := β '' (seifertBandBox 2 ∩ {p | σ * p.2.2 ≤ -1})
  have hK : IsClosed K := (((isCompact_seifertBandBox 2).inter_right
    (isClosed_le (by fun_prop) continuous_const)).image_of_continuousOn
      (hb.continuousOn.mono inter_subset_left)).isClosed
  have hgr : range g = Subtype.val ⁻¹' (O \ K) := by
    refine Subset.antisymm (range_subset_iff.2 fun p => ⟨?_, ?_⟩) fun y hy => ?_
    · refine (hOX.superset ⟨q p, ⟨trivial, p.1.1.1.2, ?_⟩, rfl⟩).1
      show σ * (1 + ((p.1).2 : ℝ)) ∈ Ioo (-2) 2
      have h1 : ((p.1).2 : ℝ) < 1 := p.2
      rcases hσ with rfl | rfl <;> constructor <;> linarith [p.1.2.2.1]
    · rintro ⟨w, ⟨hw, hw'⟩, e⟩
      obtain rfl := hb.injOn hw (hq p.1) e
      have h3 : σ * (σ * (1 + (p.1.2 : ℝ))) ≤ -1 := hw'
      rw [← mul_assoc, hσσ, one_mul] at h3
      linarith [p.1.2.2.1]
    · obtain ⟨⟨w, v, s⟩, ⟨-, hv, hs⟩, e⟩ := hOX.subset ⟨hy.1, y.2.1⟩
      have hv' : v ∈ Icc (0 : ℝ) 1 := hv
      have hs2 : s ∈ Ioo (-2 : ℝ) 2 := hs
      have h1 : -1 < σ * s := lt_of_not_ge fun hle =>
        hy.2 ⟨(w, v, s), ⟨⟨trivial, hv', Ioo_subset_Icc_self hs2⟩, hle⟩, e⟩
      have h2 : s ∉ Ioo (-1 : ℝ) 1 := fun hlt => y.2.2 ⟨(w, v, s), ⟨trivial, hv', hlt⟩, e⟩
      have h4 : 1 ≤ σ * s := le_of_not_gt fun hlt => h2 (by
        rcases hσ with rfl | rfl <;> constructor <;> linarith)
      have h3 : σ * s - 1 ∈ Ico (0 : ℝ) 1 := by
        rcases hσ with rfl | rfl <;> constructor <;> linarith [hs2.1, hs2.2]
      refine ⟨⟨((⟨v, hv'⟩, w), ⟨σ * s - 1, Ico_subset_Icc_self h3⟩), h3.2⟩, Subtype.ext ?_⟩
      show β (w, v, σ * (1 + (σ * s - 1))) = y
      rw [add_sub_cancel, ← mul_assoc, hσσ, one_mul, e]
  have hgo : IsOpenEmbedding g := ⟨hge, hgr ▸ (hO.sdiff hK).preimage continuous_subtype_val⟩
  let p₀ : U := ⟨((⟨u, hu⟩, z), 0), by show ((0 : unitInterval) : ℝ) < 1; simp⟩
  have hp₀ : g p₀ = x := Subtype.ext (by
    show β (z, u, σ * (1 + ((0 : unitInterval) : ℝ))) = x
    simp [hx])
  obtain ⟨Φ, hΦ⟩ := ((TopManifold.isTopologicalManifold_annulus.prod_one
    TopManifold.isTopologicalManifold_unitInterval).of_isOpen hU).exists_halfSpace_chart p₀
  have : Nonempty U := ⟨p₀⟩
  refine ⟨(hgo.toOpenPartialHomeomorph g).symm.trans Φ, ?_⟩
  rw [← hp₀]
  simpa [hgo.toOpenPartialHomeomorph_left_inv] using hΦ

/-- **The piece left by a band is a manifold.** -/
theorem isTopologicalManifold_seifertCut (hX : IsSeifertLevel t X h)
    (hb : IsSeifertBand X h β) : TopManifold.IsTopologicalManifold 3 (seifertCut X β) := by
  refine TopManifold.isTopologicalManifold_of_forall_exists_chart fun x => ?_
  by_cases hx : (x : EuclideanSpace ℝ (Fin 3)) ∈ β '' seifertBandBox 1
  · obtain ⟨⟨z, u, σ⟩, ⟨-, hu, hσ⟩, e⟩ := hb.inter_seifertCut.subset ⟨x.2, hx⟩
    exact hb.exists_chart_side z hu hσ x e.symm
  · have hB : IsClosed (β '' seifertBandBox 1) := ((isCompact_seifertBandBox
      1).image_of_continuousOn (hb.continuousOn.mono (seifertBandBox_mono one_le_two))).isClosed
    let U : Set (seifertCut X β) := Subtype.val ⁻¹' (β '' seifertBandBox 1)ᶜ
    have hU : IsOpen U := hB.isOpen_compl.preimage continuous_subtype_val
    let g : U → X := fun y => ⟨y.1.1, y.1.2.1⟩
    have hgo : IsOpenEmbedding g := by
      refine ⟨(IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict _ _, ?_⟩
      rw [show range g = Subtype.val ⁻¹' (β '' seifertBandBox 1)ᶜ from ?_]
      · exact hB.isOpen_compl.preimage continuous_subtype_val
      refine Subset.antisymm (range_subset_iff.2 fun y => y.2) fun y hy => ?_
      exact ⟨⟨⟨y, y.2, fun hm => hy (image_mono (prod_mono subset_rfl (prod_mono subset_rfl
        Ioo_subset_Icc_self)) hm)⟩, hy⟩, rfl⟩
    obtain ⟨Φ, hΦ⟩ := hX.isManifold.exists_halfSpace_chart (g ⟨x, hx⟩)
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    refine ⟨(hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).symm.trans
      ((hgo.toOpenPartialHomeomorph g).trans Φ), ?_⟩
    have e : (hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).symm x =
        (⟨x, hx⟩ : U) :=
      hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv Subtype.val (x := ⟨x, hx⟩)
    simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, e]
    exact ⟨⟨⟨x, hx⟩, trivial, rfl⟩, trivial, hΦ⟩

/-- **A ball bounded by a sphere of the piece left by a band misses the band**, so spheres bound
balls there. -/
theorem isIrreducible_seifertCut (hX : IsSeifertLevel t X h) (hb : IsSeifertBand X h β) :
    Manifold3.IsIrreducible (seifertCut X β) := by
  intro c hc
  -- the collared sphere lies in the interior
  have hψ : ∀ ρ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → EuclideanSpace ℝ (Fin 3),
      Continuous ρ → Function.Injective ρ → IsOpen (range ρ) := by
    intro ρ hρ hρi
    let v₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    let w : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun v =>
      if hv : v = 0 then v₀ else
        ⟨‖v‖⁻¹ • v, by simp [norm_smul, hv]⟩
    have hw : ∀ v ≠ 0, (w v : EuclideanSpace ℝ (Fin 3)) = ‖v‖⁻¹ • v := fun v hv => by
      simp [w, hv]
    have himg : (fun v => ρ (w v, Real.log ‖v‖)) '' {v | v ≠ 0} = range ρ := by
      refine Subset.antisymm (image_subset_iff.2 fun v _ => mem_range_self _) ?_
      rintro _ ⟨⟨s, r⟩, rfl⟩
      have hn : ‖(s : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 s.2
      have hne : Real.exp r • (s : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
        rw [← norm_ne_zero_iff, norm_smul, hn, mul_one, norm_ne_zero_iff]
        exact (Real.exp_pos r).ne'
      refine ⟨_, hne, ?_⟩
      have hn' : ‖Real.exp r • (s : EuclideanSpace ℝ (Fin 3))‖ = Real.exp r := by
        rw [norm_smul, hn, mul_one, Real.norm_of_nonneg (Real.exp_pos r).le]
      have h1 : w (Real.exp r • (s : EuclideanSpace ℝ (Fin 3))) = s := Subtype.ext (by
        rw [hw _ hne, hn', inv_smul_smul₀ (Real.exp_pos r).ne'])
      simp only [h1, hn', Real.log_exp]
    rw [← himg]
    refine Canon.isOpen_image_of_continuousOn_injOn isOpen_ne ?_ fun v hv v' hv' e => ?_
    · refine hρ.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
      · refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
        refine ((continuous_norm.continuousOn.inv₀ fun v hv => norm_ne_zero_iff.2 hv).smul
          continuousOn_id).congr fun v hv => hw v hv
      · exact continuous_norm.continuousOn.log fun v hv => norm_ne_zero_iff.2 hv
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hρi e)
      have hn : ‖v‖ = ‖v'‖ := Real.log_injOn_pos (norm_pos_iff.2 hv) (norm_pos_iff.2 hv') e2
      have e3 := congrArg Subtype.val e1
      simp only [hw v hv, hw v' hv', hn] at e3
      exact smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.2 hv')) e3
  let C : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => c p
  have hCopen : IsOpen (range C) :=
    hψ C (by fun_prop) (Subtype.val_injective.comp hc.injective)
  have hCcut : range C ⊆ seifertCut X β := range_subset_iff.2 fun p => (c p).2
  let cX : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → X := fun p => ⟨C p, (c p).2.1⟩
  have hcX : IsOpenEmbedding cX := by
    refine ⟨(IsEmbedding.subtypeVal.comp hc.isEmbedding).codRestrict X fun p => (c p).2.1, ?_⟩
    rw [show range cX = Subtype.val ⁻¹' range C from Subset.antisymm
      (range_subset_iff.2 fun p => mem_range_self p) fun y ⟨p, hp⟩ => ⟨p, Subtype.ext hp⟩]
    exact hCopen.preimage continuous_subtype_val
  obtain ⟨f, hf, -, hfS⟩ := hX.isIrreducible cX hcX
  -- the open ball is open in space
  classical
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v =>
    if hv : v ∈ closedBall 0 1 then f ⟨v, hv⟩ else 0
  have hFf : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, F p = f p := fun p => dif_pos p.2
  have hFc : ContinuousOn F (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp hf.continuous).congr fun p => (hFf p).symm
  have hBopen : IsOpen (F '' ball 0 1) := by
    refine Canon.isOpen_image_of_continuousOn_injOn isOpen_ball
      (hFc.mono ball_subset_closedBall) fun v hv v' hv' e => ?_
    rw [hFf ⟨v, ball_subset_closedBall hv⟩, hFf ⟨v', ball_subset_closedBall hv'⟩] at e
    exact congrArg Subtype.val (hf.injective (Subtype.ext e))
  have hBint : F '' ball 0 1 ⊆ interior X := interior_maximal (by
    rintro _ ⟨v, hv, rfl⟩
    rw [hFf ⟨v, ball_subset_closedBall hv⟩]
    exact (f _).2) hBopen
  set M := β '' (univ ×ˢ Icc 0 1 ×ˢ Ioo (-1) 1) with hM
  have hsplit : ∀ p, (f p : EuclideanSpace ℝ (Fin 3)) ∈ F '' ball 0 1 ∨
      (f p : EuclideanSpace ℝ (Fin 3)) ∈ range C := fun p => by
    rcases (mem_closedBall_zero_iff.1 p.2).lt_or_eq with hlt | heq
    · exact Or.inl ⟨p, mem_ball_zero_iff.2 hlt, hFf p⟩
    · obtain ⟨s, hs⟩ := hfS.subset (mem_image_of_mem f heq)
      exact Or.inr ⟨(s, 0), congrArg Subtype.val hs⟩
  have hMB : ∀ p, (f p : EuclideanSpace ℝ (Fin 3)) ∉ M := by
    let A : Set (EuclideanSpace ℝ (Fin 3)) := range fun p => (f p : EuclideanSpace ℝ (Fin 3))
    have hA : IsClosed A :=
      (isCompact_range (continuous_subtype_val.comp hf.continuous)).isClosed
    have hcov : M ⊆ Aᶜ ∪ F '' ball 0 1 := fun y hy => by
      by_cases hyA : y ∈ A
      · obtain ⟨p, rfl⟩ := hyA
        exact Or.inr ((hsplit p).resolve_right fun hC => (hCcut hC).2 hy)
      · exact Or.inl hyA
    have hMc : IsPreconnected M :=
      ((isPreconnected_univ).prod (isPreconnected_Icc.prod isPreconnected_Ioo)).image β
        (hb.continuousOn.mono middle_subset_seifertBandBox)
    have hp : β (1, 0, 0) ∈ M := ⟨(1, 0, 0), by simp, rfl⟩
    have hp' : β (1, 0, 0) ∈ Aᶜ := (hcov hp).resolve_right fun hB =>
      ((hb.mem_frontier_iff (1, 0, 0) (by simp [seifertBandBox])).2 (Or.inl rfl)).2 (hBint hB)
    have hsub : M ⊆ Aᶜ := hMc.subset_left_of_subset_union hA.isOpen_compl hBopen
      (disjoint_left.2 fun y hy ⟨v, hv, e⟩ => hy ⟨⟨v, ball_subset_closedBall hv⟩, by
        rw [← e, hFf ⟨v, ball_subset_closedBall hv⟩]⟩) hcov ⟨_, hp, hp'⟩
    exact fun p hpM => hsub hpM ⟨p, rfl⟩
  let f' : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → seifertCut X β :=
    fun p => ⟨f p, (f p).2, hMB p⟩
  refine ⟨f', (IsEmbedding.subtypeVal.comp hf).codRestrict (seifertCut X β)
    fun p => ⟨(f p).2, hMB p⟩, ?_, ?_⟩
  · rw [show f' '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} =
      Subtype.val ⁻¹' (F '' ball 0 1) from ?_]
    · exact hBopen.preimage continuous_subtype_val
    refine Subset.antisymm (image_subset_iff.2 fun p hp =>
      ⟨p, mem_ball_zero_iff.2 hp, hFf p⟩) fun y ⟨v, hv, e⟩ => ?_
    exact ⟨⟨v, ball_subset_closedBall hv⟩, mem_ball_zero_iff.1 hv,
      Subtype.ext ((hFf ⟨v, ball_subset_closedBall hv⟩).symm.trans e)⟩
  · refine image_injective.2 Subtype.val_injective ?_
    have e := congrArg (image (Subtype.val : X → EuclideanSpace ℝ (Fin 3))) hfS
    rw [image_image, ← range_comp] at e
    rw [image_image, ← range_comp]
    exact e

end IsSeifertBand

end LowDimensionalTopology.Tower
