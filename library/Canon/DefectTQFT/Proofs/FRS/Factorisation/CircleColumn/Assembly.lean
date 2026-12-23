/-
The filling on the surgery along a cut circle.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.Local
import Canon.DefectTQFT.Proofs.FRS.Factorisation.FillingHomeomorphism
import Canon.DefectTQFT.Proofs.FRS.Factorisation.GluingUnique.Stretch
import Canon.Lemmas.DefectTQFT.FRS.Filling.Component
import Canon.DefectTQFT.RT.Theory

/-!
# The glued filling on the surgery along the circle

Let a filling `G` of the double of a sheet be a quotient of the connecting manifold of the sheet
cut along a circle with the fibres of the handle, smooth across the glued discs in the signed
depth.  If the collar of that manifold stands vertically over the caps and corresponds through the
rest to the collar of the connecting manifold of the sheet, then the fold makes `G` a filling on
the surgery along the tube over the circle, whose graph is the image figure; its vector is the
image of the vector of the filling that was glued.

## Main results

* `DefectTQFT.FRS.CircleColumn.eventually_foldGlue_outCollar`: the collars away from the circle.
* `DefectTQFT.FRS.CircleColumn.exists_surgeryFilling`: the filling.
* `DefectTQFT.FRS.CircleColumn.fillingVector_of_glued`: its vector.
-/

open CategoryTheory MonoidalCategory Set Filter Function DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.CircleColumn

open CircleFold

section Filling

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ} {i j i' j' : C} {φ : bulkFields k A i j}
  {φ' : bulkFields k A i' j'} {Y : CircleCut X f r i j i' j' φ φ'} {D : Double X}
  {D' : Double Y.sheet}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {eX : W.carrier → X.carrier × ℝ} {τ : Circle × ℂ → W.carrier} {S : RT.TubeSurgery W τ}
  {W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface}
  {eY : W'.carrier → Y.sheet.carrier × ℝ}
  {θ : 𝟭 C ≅ 𝟭 C} {e₁ : i ≅ i'ᘁ} {e₂ : j ≅ j'ᘁ}
  {P : ArcPairs D'.surface} {glue : D'.surface.surface.carrier → D.surface.surface.carrier}
  (hf : IsCircleCollar X f r) (he : D.IsConnectingManifold W eX)
  (hτ : ∀ p, eX (τ p) = circlePoint f r D.height p)
  (hh : ∀ x ∉ f '' equator, D'.height (Y.rest x) = D.height x)
  (he' : D'.IsConnectingManifold W' eY) (hH : Y.IsFoldedData θ e₁ e₂ D D' P glue) {d : ℝ}

include hf hH in
/-- Off the closed caps a point of the double of the cut sheet lies over the rest. -/
theorem exists_rest_of_notMem_closedCaps {y : D'.surface.surface.carrier}
    (hy : y ∉ P.closedCaps) : ∃ x ∉ f '' equator, (D'.incl y).1 = Y.rest x := by
  obtain ⟨h2, hcap, -⟩ := hH
  obtain ⟨hr, -⟩ := hf.width
  rcases Y.cover (D'.incl y).1 with ⟨x, hx, hyx⟩ | ⟨b, p, hp, hyp⟩
  · exact ⟨x, hx, hyx.symm⟩
  by_cases hneg : side b * p.2.2 < 0
  · have hann : p ∈ equatorialAnnulus r := ⟨hp.1, by
      rw [← abs_side_mul' b]
      exact abs_lt.2 ⟨hp.2, hneg.trans hr⟩⟩
    have hx : f p ∉ f '' equator := fun ⟨q, hq, e⟩ => by
      obtain rfl := hf.injOn (equator_subset_equatorialAnnulus hr hq) hann e
      simp [hq.2] at hneg
    exact ⟨f p, hx, hyp.symm.trans ((Y.overlap _ hx b p hp).2 ⟨hneg, rfl⟩).symm⟩
  refine absurd ?_ hy
  have hph : p ∈ hemisphere b := ⟨hp.1, not_lt.1 hneg⟩
  have hq : (p.1, -p.2.1, p.2.2) ∈ hemisphere b := by
    refine ⟨?_, hph.2⟩
    show p.1 ^ 2 + (-p.2.1) ^ 2 + p.2.2 ^ 2 = 1
    rw [neg_sq]
    exact hp.1
  have hsq : (D'.incl y).2 ^ 2 = √(D'.height (Y.cap b p)) ^ 2 := by
    rw [Real.sq_sqrt (D'.isBoundaryDefining.nonneg _), hyp]
    exact (D'.range_incl ▸ mem_range_self y :
      D'.incl y ∈ {a : _ × ℝ | a.2 ^ 2 = D'.height a.1})
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · rw [show y = P.cap (Fin.cast h2.symm 0) b p from
      D'.injective_incl ((Prod.ext hyp.symm h).trans (hcap b p hph).1.symm)]
    exact P.cap_mem_closedCaps _ hph
  · rw [show y = P.cap (Fin.cast h2.symm 1) b (p.1, -p.2.1, p.2.2) from
      D'.injective_incl ((Prod.ext hyp.symm h).trans
        (by rw [(hcap b _ hq).2, neg_neg]))]
    exact P.cap_mem_closedCaps _ hq

variable (hd : 0 < d)
  (hrest : ∀ σ ∈ Icc 0 d, ∀ y z, (D.incl z).1 ∉ f '' equator →
    (D'.incl y).1 = Y.rest (D.incl z).1 → (D'.incl y).2 = (D.incl z).2 →
      (eX (W.outCollar (Manifold.halfLineMk σ, z))).1 ∉ f '' equator ∧
        eY (W'.outCollar (Manifold.halfLineMk σ, y)) =
          (Y.rest (eX (W.outCollar (Manifold.halfLineMk σ, z))).1,
            (eX (W.outCollar (Manifold.halfLineMk σ, z))).2))

include hf he hh hH hd hrest

/-- **Away from the circle the map carries the collar to the collar.** -/
theorem eventually_foldGlue_outCollar {z₀ : D.surface.surface.carrier}
    (hz₀ : (D.incl z₀).1 ∉ f '' equatorialAnnulus (r / 4)) :
    ∃ ρ > (0 : ℝ), ∀ᶠ z in 𝓝 z₀, ∀ y ∉ P.closedCaps, glue y = z → ∀ t, 0 ≤ t → t < ρ →
      foldGlue Y D D' eX S eY (W'.outCollar (Manifold.halfLineMk t, y)) =
        S.manifold.outCollar (Manifold.halfLineMk t, z) := by
  obtain ⟨hr, -⟩ := hf.width
  set K : Set (ℝ × ℝ × ℝ) := {q | q ∈ roundSphere ∧ |q.2.2| ≤ r / 4 / 2} with hK
  have hKc : IsClosed (f '' K) := by
    obtain ⟨O, -, hsub, hs⟩ := hf.contMDiffOn
    exact ((isCompact_narrowBand (r / 4)).image_of_continuousOn (hs.continuousOn.mono
      fun q hq => hsub ⟨hq.1, hq.2.trans_lt (by linarith)⟩)).isClosed
  set F : ℝ × D.surface.surface.carrier → X.carrier :=
    fun a => (eX (W.outCollar (Manifold.halfLineMk a.1, a.2))).1
  have hF : Continuous F := (he.contMDiff.continuous.comp
    (W.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
      ((Manifold.continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd))).fst
  have h0 : F (0, z₀) ∈ (f '' K)ᶜ := by
    have hF0 : F (0, z₀) = (D.incl z₀).1 := congrArg Prod.fst (he.outEnd z₀)
    rw [hF0]
    exact fun h => hz₀ (image_mono (fun q hq =>
      (⟨hq.1, hq.2.trans_lt (by linarith)⟩ : q ∈ equatorialAnnulus (r / 4))) h)
  have hev := hF.continuousAt.eventually (hKc.isOpen_compl.mem_nhds h0)
  rw [nhds_prod_eq, eventually_prod_iff] at hev
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := hev
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.eventually_nhds_iff.1 hpa
  refine ⟨min ρ₀ (min d (S.shrink / 8)),
    lt_min hρ₀ (lt_min hd (by linarith [S.shrink_pos])), hpb.mono ?_⟩
  intro z hz y hy hyz t ht0 ht
  simp only [lt_min_iff] at ht
  obtain ⟨htρ, htd, hts⟩ := ht
  have hyo : y ∉ P.openCaps := fun h => hy (P.openCaps_subset_closedCaps h)
  obtain ⟨x, hx, hyx⟩ := exists_rest_of_notMem_closedCaps hf hH hy
  have hincl : D.incl z = (x, (D'.incl y).2) := hyz ▸ incl_glue_of_rest hh hH hyo hx hyx
  obtain ⟨-, hcol⟩ := hrest t ⟨ht0, htd.le⟩ y z (by rw [hincl]; exact hx)
    (by rw [hincl]; exact hyx) (by rw [hincl])
  have hout : (eX (W.outCollar (Manifold.halfLineMk t, z))).1 ∉
      f '' equatorialAnnulus (r / 8) := fun h =>
    hab (hball (show dist t 0 < ρ₀ by rwa [Real.dist_eq, sub_zero, abs_of_nonneg ht0])) hz
      (image_mono (fun q hq => (⟨hq.1, by linarith [hq.2]⟩ : q ∈ K)) h)
  rw [foldGlue_of_rest hf hh hout (by rw [hcol]), hcol, liftCarry_apply he, S.outCollar_eq,
    Canon.Manifold.shrinkCoord_of_le S.shrink_pos
      (show Manifold.halfLineCoord (Manifold.halfLineMk t) ≤ S.shrink / 8 by
        rw [Manifold.halfLineCoord_mk_of_nonneg ht0]; exact hts.le)]

include hτ he' in
/-- **A quotient with the fibres of the handle becomes a filling on the surgery.** -/
theorem exists_surgeryFilling
    (hv : ∀ σ ∈ Icc 0 d, ∀ y, (∃ b, ∃ p ∈ hemisphere b, (D'.incl y).1 = Y.cap b p) →
      eY (W'.outCollar (Manifold.halfLineMk σ, y)) = ((D'.incl y).1, (1 - σ) * (D'.incl y).2))
    (hbulk : ∀ b, X.bulkPt b ∉ f '' equatorialAnnulus (r / 4))
    (hglue : ∀ z, ∃ y ∉ P.openCaps, glue y = z)
    (G : DecoratedCobordism DecoratedSurface.empty D.surface)
    {Q : W'.carrier → G.toBordismB.carrier} (hQc : Continuous Q) (hQs : Surjective Q)
    (hQfib : ∀ a a', Q a = Q a' ↔
      a = a' ∨ ∃ y y', a = W'.outEnd y ∧ a' = W'.outEnd y' ∧ P.Identified y y')
    (hQout : ∀ y ∉ P.openCaps, Q (W'.outEnd y) = G.toBordismB.outEnd (glue y))
    (hQmarks : ∀ p ∈ D.surface.marks, ∃ ρ > (0 : ℝ), ∀ᶠ z in 𝓝 p.pt, ∃ y, y ∉ P.closedCaps ∧
      glue y = z ∧ ∀ t, 0 ≤ t → t < ρ →
        Q (W'.outCollar (Manifold.halfLineMk t, y)) =
          G.toBordismB.outCollar (Manifold.halfLineMk t, z))
    (hQreg : ∀ x ∈ G.graph.support, x ∉ (𝓡∂ (2 + 1)).boundary G.toBordismB.carrier →
      (∃ a, (𝓡∂ (2 + 1)).IsInteriorPoint a ∧ Q a = x ∧
        IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ Q a) ∨
      ∃ (n : Fin P.num) (a : ℝ × EuclideanSpace ℝ (Fin 2)),
        |a.1| < d ∧ |a.1| < 1 ∧ a.2 0 ^ 2 + a.2 1 ^ 2 < 3 / 4 ∧
          Q (W'.outCollar (Manifold.halfLineMk |a.1|,
            P.capCoord n (decide (0 ≤ a.1)) a.2)) = x ∧
          IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡∂ (2 + 1)) ∞
            (fun z => Q (W'.outCollar (Manifold.halfLineMk |z.1|,
              P.capCoord n (decide (0 ≤ z.1)) z.2))) a) :
    ∃ (E : G.toBordismB.carrier ≃ₜ S.manifold.carrier)
      (Γ : CobordismGraph (S := DecoratedSurface.empty) (S' := D.surface) S.manifold),
      (∀ a, E (Q a) = foldGlue Y D D' eX S eY a) ∧
      G.IsDiffeomorphic ⟨S.manifold, Γ, G.weight⟩ ∧ Γ.figure = G.graph.figure.map E := by
  set E₀ : G.toBordismB.carrier → S.manifold.carrier :=
    fun x => foldGlue Y D D' eX S eY (surjInv hQs x) with hE₀
  have hfib : ∀ a a', foldGlue Y D D' eX S eY a = foldGlue Y D D' eX S eY a' ↔ Q a = Q a' :=
    fun a a' => by
      rw [hQfib, foldGlue_eq_iff hf he hτ hh he' hH]
      exact or_congr_right ⟨fun ⟨y, y', h, e, e'⟩ => ⟨y, y', e.symm, e'.symm, h⟩,
        fun ⟨y, y', e, e', h⟩ => ⟨y, y', h, e.symm, e'.symm⟩⟩
  have hEQ : ∀ a, E₀ (Q a) = foldGlue Y D D' eX S eY a :=
    fun a => (hfib _ _).2 (surjInv_eq hQs (Q a))
  have hEc : Continuous E₀ :=
    (hQc.isClosedMap.isQuotientMap hQc hQs).continuous_iff.2
      (by rw [show E₀ ∘ Q = _ from funext hEQ]; exact continuous_foldGlue hf he hτ hh he')
  have hEb : Bijective E₀ := by
    refine ⟨fun x x' hxx => ?_, fun m => ?_⟩
    · rw [← surjInv_eq hQs x, ← surjInv_eq hQs x']
      exact (hfib _ _).1 hxx
    · obtain ⟨a, rfl⟩ := surjective_foldGlue hf he hτ hh he' m
      exact ⟨Q a, hEQ a⟩
  let E : G.toBordismB.carrier ≃ₜ S.manifold.carrier :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective E₀ hEb) hEc
  have hE : ∀ a, E (Q a) = foldGlue Y D D' eX S eY a := hEQ
  have hreg : ∀ x ∈ G.graph.support, x ∉ (𝓡∂ (2 + 1)).boundary G.toBordismB.carrier →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ E x := by
    intro x hx hxb
    rcases hQreg x hx hxb with ⟨a, ha, rfl, hQa⟩ | ⟨n, a, ha, ha1, haw, rfl, hQa⟩
    · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq hQa
        (isLocalDiffeomorphAt_foldGlue hf he hτ hh he' ha) (Eventually.of_forall hE)
    · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (ψ := E)
        (j := fun z => Q (W'.outCollar (Manifold.halfLineMk |z.1|,
          P.capCoord n (decide (0 ≤ z.1)) z.2))) (w := a) hQa
        (isLocalDiffeomorphAt_foldGlue_signed hf he hτ hH hv n ha ha1 haw)
        (Eventually.of_forall fun z => hE _)
  have hout : ∀ z, E (G.toBordismB.outEnd z) = S.manifold.outEnd z := fun z => by
    obtain ⟨y, hy, rfl⟩ := hglue z
    rw [← hQout y hy, hE, foldGlue_outEnd hf he hτ hh he' hH hy]
  have hpout : ∀ p ∈ D.surface.marks, ∃ ρ > (0 : ℝ), ∀ᶠ z in 𝓝 p.pt, ∀ t, 0 ≤ t → t < ρ →
      E (G.toBordismB.outCollar (Manifold.halfLineMk t, z)) =
        S.manifold.outCollar (Manifold.halfLineMk t, z) := by
    intro p hp
    have hz₀ : (D.incl p.pt).1 ∉ f '' equatorialAnnulus (r / 4) := by
      rcases D.marks_over p hp with ⟨b, hb⟩ | ⟨b, hb⟩
      · exact hb ▸ hbulk b
      · rintro ⟨q, hq, hqb⟩
        have hint : X.bdryPt b ∈ (𝓡∂ 2).interior X.carrier :=
          hb.trans hqb.symm ▸ hf.interior ⟨q,
            equatorialAnnulus_mono (by linarith [hf.width.1]) hq, rfl⟩
        exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hint
          (X.bdryPt_boundary b)
    obtain ⟨ρ₁, hρ₁, h₁⟩ := hQmarks p hp
    obtain ⟨ρ₂, hρ₂, h₂⟩ := eventually_foldGlue_outCollar hf he hh hH hd hrest hz₀
    refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, ?_⟩
    filter_upwards [h₁, h₂] with z ⟨y, hy, hyz, h⟩ h' t ht0 ht
    rw [← h t ht0 (ht.trans_le (min_le_left _ _)), hE]
    exact h' y hy hyz t ht0 (ht.trans_le (min_le_right _ _))
  have hmeet : ∀ x, ∃ z, G.toBordismB.outEnd z ∈ connectedComponent x := fun x => by
    obtain ⟨a, rfl⟩ := hQs x
    obtain ⟨y, hy⟩ := he'.exists_outEnd_mem_connectedComponent a
    have hy' : Q (W'.outEnd y) ∈ connectedComponent (Q a) :=
      hQc.image_connectedComponent_subset a (mem_image_of_mem _ hy)
    by_cases ho : y ∈ P.openCaps
    swap
    · exact ⟨glue y, hQout y ho ▸ hy'⟩
    -- a path in the cap to its rim
    simp only [ArcPairs.openCaps, mem_iUnion] at ho
    obtain ⟨n, b, p, ⟨hp, hz⟩, rfl⟩ := ho
    set path : ℝ → ℝ × ℝ × ℝ := fun u =>
      ((1 - u) * p.1 + u, (1 - u) * p.2.1,
        side b * √(1 - (((1 - u) * p.1 + u) ^ 2 + ((1 - u) * p.2.1) ^ 2))) with hpath
    have hpathmem : ∀ u ∈ Icc (0 : ℝ) 1, path u ∈ hemisphere b := by
      intro u hu
      have h1 : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := hp.1
      have hs := side_mul_self b
      have hle : ((1 - u) * p.1 + u) ^ 2 + ((1 - u) * p.2.1) ^ 2 ≤ 1 := by
        have h3 : (1 - u) * p.2.2 ^ 2 = (1 - u) * (1 - p.1 ^ 2 - p.2.1 ^ 2) := by
          linear_combination (1 - u) * h1
        nlinarith [mul_nonneg (mul_nonneg hu.1 (sub_nonneg.2 hu.2))
          (add_nonneg (sq_nonneg (p.1 - 1)) (sq_nonneg p.2.1)),
          mul_nonneg (sub_nonneg.2 hu.2) (sq_nonneg p.2.2)]
      refine (hemisphere_eq b _).2 ⟨?_, ?_⟩
      · show ((1 - u) * p.1 + u) ^ 2 + ((1 - u) * p.2.1) ^ 2 + (side b * _) ^ 2 = 1
        rw [mul_pow (side b), Real.sq_sqrt (by linarith), pow_two (side b), hs, one_mul]
        ring
      · show 0 ≤ side b * (side b * _)
        rw [← mul_assoc, hs, one_mul]
        exact Real.sqrt_nonneg _
    have hpath0 : path 0 = p := by
      have h1 : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := hp.1
      have hnn : 0 ≤ side b * p.2.2 := ((hemisphere_eq b p).1 hp).2
      refine Prod.ext (by simp [hpath]) (Prod.ext (by simp [hpath]) ?_)
      show side b * √(1 - (((1 - 0) * p.1 + 0) ^ 2 + ((1 - 0) * p.2.1) ^ 2)) = p.2.2
      have h4 : 1 - (((1 - 0) * p.1 + 0) ^ 2 + ((1 - 0) * p.2.1) ^ 2) = (side b * p.2.2) ^ 2 := by
        linear_combination -h1 - p.2.2 ^ 2 * side_mul_self b
      rw [h4, Real.sqrt_sq hnn, ← mul_assoc, side_mul_self, one_mul]
    have hrim : P.cap n b (path 1) ∉ P.openCaps :=
      P.notMem_openCaps_of_equator (hpathmem 1 (right_mem_Icc.2 zero_le_one)) (by simp [hpath])
    obtain ⟨O, -, hO, hs⟩ := P.contMDiffOn_cap n b
    have hc : ContinuousOn (fun u => Q (W'.outEnd (P.cap n b (path u)))) (Icc 0 1) :=
      (hQc.comp (map_continuous W'.outEnd)).comp_continuousOn
        ((hs.continuousOn.mono hO).comp (by fun_prop) hpathmem)
    have hconn := (isPreconnected_Icc.image _ hc).subset_connectedComponent
      (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
      (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one))
    rw [hpath0, connectedComponent_eq hy' |>.symm] at hconn
    exact ⟨glue (P.cap n b (path 1)), hQout _ hrim ▸ hconn⟩
  obtain ⟨Γ, hΓ, hfig⟩ := exists_filling_of_homeomorph G S.manifold E hout hreg hpout hmeet
  exact ⟨E, Γ, hE, hΓ, hfig⟩

end Filling

section Vector

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {dim : k} (Z : RTTheory k θ dim)
  {S T : DecoratedSurface C}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A filling diffeomorphic to a glued one has the image of the vector of the piece. -/
theorem fillingVector_of_glued {M : DecoratedCobordism DecoratedSurface.empty S}
    {N : DecoratedCobordism S T} {G V : DecoratedCobordism DecoratedSurface.empty T}
    (hG : M.IsGluing N G) (hV : G.IsDiffeomorphic V) :
    fillingVector Z.map Z.unit V = (Z.map N).hom (fillingVector Z.map Z.unit M) := by
  have hc : Z.map V = Z.map M ≫ Z.map N :=
    (Z.isGraphTQFT.1.map_congr G V hV).symm.trans (Z.isGraphTQFT.1.map_comp M N G hG)
  change (Z.unit.hom ≫ Z.map V).hom (1 : k) = _
  rw [hc]
  rfl

end Vector

end DefectTQFT.FRS.CircleColumn

end
