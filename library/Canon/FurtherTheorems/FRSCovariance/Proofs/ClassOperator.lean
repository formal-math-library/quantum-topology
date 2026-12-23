/-
The operator of the lift of an isomorphism of world sheets depends on its class only.
-/
import Canon.DefectTQFT.FRS.Isotopy
import Canon.DefectTQFT.Proofs.FRS.Covariance
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Isotopy
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Operator
import Canon.FurtherTheorems.FRSCovariance.Proofs.LiftFamily
import Canon.FurtherTheorems.FRSCovariance.Proofs.RayIsotopy

/-!
# The operator of a class of isomorphisms of world sheets

The lifts of isotopic isomorphisms of world sheets have the same operators on the state spaces of
the doubles.  So every class `[f]` of isomorphisms has exactly one operator.

## Main results

* `FurtherTheorems.FRSCovariance.map_eq_of_isotopy`: isotopic diffeomorphisms of decorated
  surfaces have one operator.
* `FurtherTheorems.FRSCovariance.operator_eq_of_isIsotopic`: so have the lifts of isotopic
  isomorphisms of world sheets.
-/

open CategoryTheory MonoidalCategory MonObj Set DGGPR
open DefectTQFT DefectTQFT.FRS DefectTQFT.MappingCylinder
open scoped ContDiff Manifold

noncomputable section

universe v u

namespace FurtherTheorems.FRSCovariance

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]
  {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {ν : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {unit : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map ν unit)

include hZ

/-- **Isotopic diffeomorphisms have one operator**, if every stage of the isotopy carries the marked
points and the rays of their framings. -/
theorem map_eq_of_isotopy {S T : DecoratedSurface C}
    {G : ℝ → S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × S.surface.carrier => G p.1 p.2)
    (hr : ∀ t, SameRays (MarkedPoint.map (G t) '' S.marks) T.marks)
    {M₀ M₁ : DecoratedCobordism S T} (h0 : M₀.IsMappingCylinder (G 0))
    (h1 : M₁.IsMappingCylinder (G 1)) : map M₀ = map M₁ := by
  have hmark : ∀ t, ∀ p ∈ S.marks, ∃ q ∈ T.marks, q.pt = G t p.pt ∧ ∃ c > (0 : ℝ),
      (q.vec : EuclideanSpace ℝ (Fin 2)) =
        c • (mfderiv (𝓡 2) (𝓡 2) (G t) p.pt p.vec : EuclideanSpace ℝ (Fin 2)) := fun t p hp => by
    obtain ⟨q, hq, hpt, -, -, h⟩ := (hr t).1 _ (mem_image_of_mem _ hp)
    exact ⟨q, hq, hpt, h⟩
  have hfix : ∀ t, ∀ p ∈ S.marks, G t p.pt = G 0 p.pt := fun t p hp => by
    have hc : Continuous fun s : ℝ => G s p.pt := hG.continuous.comp (Continuous.prodMk_left p.pt)
    have hfin : (range fun s : ℝ => G s p.pt).Finite :=
      (T.finite_marks.image MarkedPoint.pt).subset (by
        rintro _ ⟨s, rfl⟩
        obtain ⟨q, hq, hpt, -⟩ := hmark s p hp
        exact ⟨q, hq, hpt⟩)
    have hsub : (range fun s : ℝ => G s p.pt).Subsingleton :=
      not_nontrivial_iff.1 fun h => (isPreconnected_range hc).infinite_of_nontrivial h hfin
    exact hsub (mem_range_self t) (mem_range_self 0)
  have hA := isMappingCylinder_reframeOut (T := T) (S.finite_marks.image _)
    (rayTarget T (G 0)).injOn_pt (hr 0).symm h0
  have hA' := of_isotopy (T := rayTarget T (G 0)) G hA hG rfl hfix fun t p hp => by
    obtain ⟨q, hq, hpt, c, hc, e⟩ := hmark t p hp
    obtain ⟨q₀, hq₀, hpt₀, c₀, hc₀, e₀⟩ := hmark 0 p hp
    obtain rfl : q = q₀ := T.injOn_pt hq hq₀ (by rw [hpt, hpt₀, hfix t p hp])
    refine ⟨c₀ / c, div_pos hc₀ hc, ?_⟩
    have key : ∀ x y z : EuclideanSpace ℝ (Fin 2), z = c • x → z = c₀ • y → x = (c₀ / c) • y := by
      rintro x y z h h'
      rw [div_eq_inv_mul, mul_smul, ← h', h, inv_smul_smul₀ hc.ne']
    exact key _ _ _ e e₀
  have hB := isMappingCylinder_reframeOut (T := rayTarget T (G 0)) T.finite_marks T.injOn_pt (hr 0)
    hA'
  refine Eq.trans ?_ (map_eq_of_isMappingCylinder hZ h1 hB).symm
  exact (hZ.map_congr _ _ (isDiffeomorphic_reframeOut_reframeOut (T := T) (S.finite_marks.image _)
    (rayTarget T (G 0)).injOn_pt (hr 0).symm M₀)).symm

variable [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] {A : C} [FrobeniusObj A] {X Y : WorldSheet k A}
  {D : Double X} {D' : Double Y}

omit hZ [RightRigidCategory C] in
/-- The frames above the bulk insertions, for a lift which carries rays. -/
theorem upper_of_sameRays {f : WorldSheet.Iso X Y}
    {g : D.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ D'.surface.surface.carrier}
    (hg : D.IsLift D' f g)
    (hr : SameRays (MarkedPoint.map g '' D.surface.marks) D'.surface.marks) {b : X.Bulk}
    {m : MarkedPoint C D.surface.surface} (hm : m ∈ D.surface.marks)
    {q : MarkedPoint C D'.surface.surface} (hq : q ∈ D'.surface.marks)
    (hmb : (D.incl m.pt).1 = X.bulkPt b) (hqm : q.pt = g m.pt) :
    ∃ c > (0 : ℝ), (mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph (X.bulkPt b)
      (show EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) m.pt m.vec) : EuclideanSpace ℝ (Fin 2)) =
      c • (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D'.incl y).1) q.pt q.vec :
        EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨q', hq', hpt, -, -, c, hc, e⟩ := hr.1 _ (mem_image_of_mem _ hm)
  obtain rfl : q' = q := D'.surface.injOn_pt hq' hq (hpt.trans hqm.symm)
  refine ⟨c⁻¹, inv_pos.2 hc, ?_⟩
  obtain ⟨qpt, qpos, qvec, qne, qc⟩ := q'
  dsimp only at hqm e ⊢
  subst hqm
  have e₁ : (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D'.incl y).1) (g m.pt) qvec :
      EuclideanSpace ℝ (Fin 2)) = c • (mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph (D.incl m.pt).1
        (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) m.pt m.vec) :
          EuclideanSpace ℝ (Fin 2)) :=
    (congrArg (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D'.incl y).1) (g m.pt)) e).trans
      (((mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D'.incl y).1) (g m.pt)).map_smul c _).trans
        (congrArg (c • ·) (hg.mfderiv_fst_apply m.pt m.vec)))
  have key : ∀ (x : X.carrier) (z : EuclideanSpace ℝ (Fin 2)), x = X.bulkPt b →
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph (X.bulkPt b) z : EuclideanSpace ℝ (Fin 2)) =
        mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph x z := by
    rintro x z rfl
    rfl
  exact (key _ _ hmb).trans ((inv_smul_smul₀ hc.ne' _).symm.trans (congrArg (c⁻¹ • ·) e₁.symm))

omit hZ [RightRigidCategory C] in
/-- Isomorphisms isotopic to one isomorphism are isotopic. -/
theorem isIsotopic_of_isIsotopic {f f₁ f₂ : WorldSheet.Iso X Y} (h₁ : f.IsIsotopic f₁)
    (h₂ : f.IsIsotopic f₂) : f₁.IsIsotopic f₂ := by
  obtain ⟨F₁, h10, h11, hF₁⟩ := h₁
  obtain ⟨F₂, h20, h21, hF₂⟩ := h₂
  let s : ℝ → ℝ := Real.smoothTransition
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff
  let H : ℝ → WorldSheet.Iso X Y := fun t =>
    if t ≤ 1 / 2 then F₁ (1 - s (3 * t)) else F₂ (s (3 * t - 2))
  have hH₁ : ∀ t < 2 / 3, H t = F₁ (1 - s (3 * t)) := fun t ht => by
    by_cases h : t ≤ 1 / 2
    · exact if_pos h
    · have e₁ : s (3 * t) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have e₂ : s (3 * t - 2) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp only [H, if_neg h, e₁, e₂, sub_self, h10, h20]
  have hH₂ : ∀ t > 1 / 3, H t = F₂ (s (3 * t - 2)) := fun t ht => by
    by_cases h : t ≤ 1 / 2
    · have e₁ : s (3 * t) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have e₂ : s (3 * t - 2) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp only [H, if_pos h, e₁, e₂, sub_self, h10, h20]
    · exact if_neg h
  refine ⟨H, ?_, ?_, fun p => ?_⟩
  · rw [hH₁ 0 (by norm_num)]
    simp [s, h11]
  · rw [hH₂ 1 (by norm_num), show s (3 * 1 - 2) = 1 from
      Real.smoothTransition.one_of_one_le (by norm_num), h21]
  · rcases lt_or_ge p.1 (2 / 3) with h | h
    · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
          fun p : ℝ × X.carrier => (F₁ (1 - s (3 * p.1))).toDiffeomorph p.2 :=
        hF₁.comp (((contDiff_const.sub (hs.comp (contDiff_const.mul contDiff_id))).contMDiff.comp
          contMDiff_fst).prodMk contMDiff_snd)
      refine (h1 p).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually_lt_const h] with q hq
      rw [hH₁ q.1 hq]
    · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
          fun p : ℝ × X.carrier => (F₂ (s (3 * p.1 - 2))).toDiffeomorph p.2 :=
        hF₂.comp (((hs.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff.comp
          contMDiff_fst).prodMk contMDiff_snd)
      refine (h1 p).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually_const_lt
        (show 1 / 3 < p.1 by linarith)] with q hq
      rw [hH₂ q.1 hq]

/-- **The operator depends on the class only.**  Operators of the lifts of isotopic isomorphisms of
world sheets are equal. -/
theorem operator_eq_of_isIsotopic {f₁ f₂ : WorldSheet.Iso X Y} (h : f₁.IsIsotopic f₂)
    {g₁ g₂ : D.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ D'.surface.surface.carrier}
    (hg₁ : D.IsLift D' f₁ g₁) (hg₂ : D.IsLift D' f₂ g₂) {φ₁ φ₂ : obj D.surface ⟶ obj D'.surface}
    (hφ₁ : IsCylinderOperator map g₁ φ₁) (hφ₂ : IsCylinderOperator map g₂ φ₂) : φ₁ = φ₂ := by
  obtain ⟨M₁, hM₁, rfl⟩ := hφ₁
  obtain ⟨M₂, hM₂, rfl⟩ := hφ₂
  have hr₁ := sameRays_of_isMappingCylinder hM₁
  have hr₂ := sameRays_of_isMappingCylinder hM₂
  obtain ⟨F, hF0, hF1, hF⟩ := h
  -- let the isotopy rest outside the unit interval
  let F' : ℝ → WorldSheet.Iso X Y := fun t => F (Real.smoothTransition t)
  have hF' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      fun p : ℝ × X.carrier => (F' p.1).toDiffeomorph p.2 :=
    hF.comp ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have h0 : ∀ t ≤ 0, F' t = f₁ := fun t ht => by
    simp only [F', Real.smoothTransition.zero_of_nonpos ht, hF0]
  have h1 : ∀ t, 1 ≤ t → F' t = f₂ := fun t ht => by
    simp only [F', Real.smoothTransition.one_of_one_le ht, hF1]
  have hrest : ∀ t, t ∉ Ioo (0 : ℝ) 1 → F' t = F' 0 ∨ F' t = F' 1 := fun t ht => by
    rcases le_or_gt t 0 with h | h
    · exact Or.inl ((h0 t h).trans (h0 0 le_rfl).symm)
    · exact Or.inr ((h1 t (not_lt.1 fun h' => ht ⟨h, h'⟩)).trans (h1 1 le_rfl).symm)
  -- the marked points above the bulk insertions
  choose m hm hmpt hmpos hmcol hmpair using fun b => D.marks_bulk b true
  choose q hq hqpt hqpos hqcol hqpair using fun b => D'.marks_bulk ((F' 0).bulkEquiv b) true
  simp only [if_true] at hmpt hmpair hqpt hqpair
  have hqm : ∀ {f : WorldSheet.Iso X Y} {g}, f.bulkEquiv = (F' 0).bulkEquiv → D.IsLift D' f g →
      ∀ b, (q b).pt = g (m b).pt := fun {f g} hf hg b => by
    obtain ⟨r, hr, hsqrt, happ, -⟩ := hg.exists_incl_apply
    refine D'.injective_incl ?_
    rw [hqpt, happ, hmpt, ← hf, ← f.map_bulkPt, hsqrt]
    exact Prod.ext rfl (mul_left_comm _ _ _)
  have hb : ∀ t, (F' t).bulkEquiv = (F' 0).bulkEquiv := bulkEquiv_eq hF'
  have hb₁ : f₁.bulkEquiv = (F' 0).bulkEquiv := by rw [h0 0 le_rfl]
  have hb₂ : f₂.bulkEquiv = (F' 0).bulkEquiv := by rw [← hb 1, h1 1 le_rfl]
  obtain ⟨F₂, h20, h21, hF₂s, hF₂⟩ := exists_rayIsotopy D' hF' hrest hmpair hqpair
    (fun b => by
      rw [h0 0 le_rfl]
      exact upper_of_sameRays hg₁ hr₁ (hm b) (hq b) (by rw [hmpt]) (hqm hb₁ hg₁ b))
    (fun b => by
      rw [h1 1 le_rfl]
      exact upper_of_sameRays hg₂ hr₂ (hm b) (hq b) (by rw [hmpt]) (hqm hb₂ hg₂ b))
  choose G hG using fun t => (Double.existsUnique_isLift D D' (F₂ t)).exists
  have hG0 : G 0 = g₁ := (Double.existsUnique_isLift D D' (F₂ 0)).unique (hG 0)
    (by rwa [h20, h0 0 le_rfl])
  have hG1 : G 1 = g₂ := (Double.existsUnique_isLift D D' (F₂ 1)).unique (hG 1)
    (by rwa [h21, h1 1 le_rfl])
  refine map_eq_of_isotopy hZ (contMDiff_lifts hF₂s hG) (fun t => ?_) (hG0 ▸ hM₁) (hG1 ▸ hM₂)
  have hbt : (F₂ t).bulkEquiv = (F' 0).bulkEquiv := (bulkEquiv_eq hF₂s t).trans (by rw [h20])
  refine Double.sameRays_of_upper (hG t) fun b m' hm' q' hq' hbm hpos hgq => ?_
  have hm2 : (D.incl m'.pt).2 = Real.sqrt (D.height (X.bulkPt b)) := by
    rw [← hbm]
    rcases D.snd_eq_or m'.pt with h | h
    · exact h
    · exact absurd (h ▸ hpos) (not_lt.2 (neg_nonpos.2 (Real.sqrt_nonneg _)))
  obtain rfl : m' = m b := D.mark_ext hm' (hm b) (by
    rw [hmpt]
    exact Prod.ext hbm (hm2.trans (_root_.one_mul _).symm))
  obtain rfl : q' = q b := D'.surface.injOn_pt hq' (hq b) (hgq.trans (hqm hbt (hG t) b).symm)
  obtain ⟨c, hc, e⟩ := hF₂ t b
  refine ⟨c, hc, Eq.trans ?_ e⟩
  have key : ∀ (x : X.carrier) (z : EuclideanSpace ℝ (Fin 2)), x = X.bulkPt b →
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (F₂ t).toDiffeomorph x z : EuclideanSpace ℝ (Fin 2)) =
        mfderiv (𝓡∂ 2) (𝓡∂ 2) (F₂ t).toDiffeomorph (X.bulkPt b) z := by
    rintro x z rfl
    rfl
  exact key _ _ hbm

end FurtherTheorems.FRSCovariance

end
