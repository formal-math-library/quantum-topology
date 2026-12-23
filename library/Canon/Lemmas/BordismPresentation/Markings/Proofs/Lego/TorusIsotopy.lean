/-
Curves of one class in the torus less a point: isotopies fixing a neighbourhood of the point.
-/
import Canon.Lemmas.BordismPresentation.Markings.CurveComplex.Proofs.Ambient
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.OpenCurveIsotopy
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.TorusCurves
import Canon.Lemmas.Surface.TorusType
import Canon.Surface.Basic.Witnesses.TorusNotSphere

/-!
# Isotopy of curves of one class in the torus less a point

Two simple closed curves of the torus of the same class up to sign, not null-homotopic, avoiding
the point `p`, are moved one onto the other by an isotopy which is the identity near `p`.  After
smoothing, an isotopy `G` of the torus carries one onto the other; translating each stage so that
`p` stays put, and sliding the translation of the last stage back along a path in the complement
of the curve, gives a homotopy in the complement of `p`, and there homotopic curves are isotopic
with compact support.

## Main result

* `BordismPresentation.Markings.exists_family_image_eq_of_loopClass`: the isotopy.
-/

noncomputable section

open Set Function Filter Topology Surface
open scoped Manifold ContDiff unitInterval
open Torus (loopClass)

namespace BordismPresentation.Markings

open Canon (SimpleClosedCurve)

/-- A curve with all its points in an open subset is a curve of that subset. -/
private theorem exists_lift_curve {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    {W : TopologicalSpace.Opens F} (x : SimpleClosedCurve (𝓡 2) F) (h : ∀ t, x t ∈ W) :
    ∃ c : SimpleClosedCurve (𝓡 2) W, ∀ t, (c t : F) = x t := by
  let f : ℝ → W := fun t => ⟨x t, h t⟩
  have hf : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ f := fun t =>
    (ContMDiffAt.subtypeVal_comp_iff W f t).1 (x.contMDiff_toFun t)
  exact ⟨{ toFun := f
           contMDiff_toFun := hf
           periodic := fun t => Subtype.ext (x.periodic t)
           injective_mod := fun s t e => x.injective_mod s t (congrArg Subtype.val e)
           immersion := fun t hz => x.immersion t (by
             rw [show x.toFun = Subtype.val ∘ f from rfl,
               mfderiv_comp t ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
                 (hf.mdifferentiableAt (n := ∞) (by simp))]
             show mfderiv (𝓡 2) (𝓡 2) Subtype.val _ (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) _ t (1 : ℝ)) = 0
             rw [hz, map_zero]) }, fun t => rfl⟩

variable (Θ : standard 1 ≃ₜ Circle × Circle)

/-- A loop of the torus, read on the standard surface with period one. -/
private def loopLine (γ : C(Circle, Circle × Circle)) (s : ℝ) : standard 1 :=
  Θ.symm (γ (Circle.exp (2 * Real.pi * s)))

private theorem continuous_loopLine (γ : C(Circle, Circle × Circle)) :
    Continuous (loopLine Θ γ) := by
  unfold loopLine
  fun_prop

private theorem periodic_loopLine (γ : C(Circle, Circle × Circle)) :
    Periodic (loopLine Θ γ) 1 := fun s => by
  simp [loopLine, mul_add, Circle.exp_add]

private theorem loopLine_injective_mod {γ : C(Circle, Circle × Circle)} (hγ : Injective γ)
    (s t : ℝ) (h : loopLine Θ γ s = loopLine Θ γ t) : ∃ k : ℤ, t = s + k := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hγ (Θ.symm.injective h))
  refine ⟨-m, mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) ?_⟩
  push_cast
  linarith

private theorem range_loopLine (γ : C(Circle, Circle × Circle)) :
    range (loopLine Θ γ) = Θ.symm '' range γ := by
  refine Subset.antisymm (range_subset_iff.2 fun s => ⟨_, mem_range_self _, rfl⟩) ?_
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  obtain ⟨a, rfl⟩ := Circle.exp_surjective z
  exact ⟨a / (2 * Real.pi), by simp [loopLine, mul_div_cancel₀ a Real.two_pi_pos.ne']⟩

/-- A curve is made smooth by an isotopy fixing a neighbourhood of a point off it. -/
private theorem exists_smooth [CompactSpace (standard 1)] {γ : C(Circle, Circle × Circle)}
    (hγ : Injective γ) {q : standard 1} (hq : q ∉ Θ.symm '' range γ) :
    ∃ (x : SimpleClosedCurve (𝓡 2) (standard 1)) (G : I → standard 1 ≃ₜ standard 1)
      (γ' : C(Circle, Circle × Circle)),
      Continuous (fun w : I × standard 1 => G w.1 w.2) ∧ G 0 = Homeomorph.refl _ ∧
      (∃ N ∈ 𝓝 q, ∀ t, ∀ z ∈ N, G t z = z) ∧ G 1 '' (Θ.symm '' range γ) = x.range ∧
      (∀ t, x t ≠ q) ∧ Injective γ' ∧ x.range = Θ.symm '' range γ' ∧
      loopClass γ' = loopClass γ := by
  have hC : IsClosed (Θ.symm '' range γ) :=
    ((isCompact_range γ.continuous).image Θ.symm.continuous).isClosed
  obtain ⟨N, hN, hNc, hNC⟩ := exists_mem_nhds_isClosed_subset (hC.isOpen_compl.mem_nhds hq)
  obtain ⟨x, G, hG, hG0, hGN, hG1⟩ := exists_isotopy_image_eq_smooth hNc
    (IsSimpleClosedCurve.image ⟨γ, (γ.continuous.isClosedEmbedding hγ).isEmbedding, rfl⟩
      Θ.symm.isEmbedding)
    (disjoint_right.2 fun z hz hzC => hNC hz hzC)
  refine ⟨x, G, ⟨fun z => Θ (G 1 (Θ.symm (γ z))), by fun_prop⟩, hG, hG0, ⟨N, hN, hGN⟩, hG1,
    fun t ht => ?_, Θ.injective.comp ((G 1).injective.comp (Θ.symm.injective.comp hγ)), ?_, ?_⟩
  · obtain ⟨y, hy, hyt⟩ : q ∈ G 1 '' (Θ.symm '' range γ) := hG1.symm ▸ ⟨t, ht⟩
    exact hq ((G 1).injective (hyt.trans (hGN 1 q (mem_of_mem_nhds hN)).symm) ▸ hy)
  · rw [← hG1, ← range_comp, ← range_comp, ← range_comp]
    exact congrArg range (funext fun z => by simp)
  · refine Torus.loopClass_eq_of_homotopic (ContinuousMap.Homotopic.symm ⟨
      { toFun := fun w => Θ (G w.1 (Θ.symm (γ w.2)))
        continuous_toFun := Θ.continuous.comp (hG.comp (continuous_fst.prodMk
          (Θ.symm.continuous.comp (γ.continuous.comp continuous_snd))))
        map_zero_left := fun z => by simp [hG0]
        map_one_left := fun z => rfl }⟩)

/-- Simple closed curves of one class up to sign, read on the standard surface, are homotopic in
the complement of a point which they avoid. -/
private theorem exists_isHomotopicTo {q : standard 1}
    {x y : SimpleClosedCurve (𝓡 2) (standard 1)} (hx : ∀ t, x t ≠ q) (hy : ∀ t, y t ≠ q)
    {γ δ : C(Circle, Circle × Circle)} (hγ : Injective γ) (hδ : Injective δ)
    (hne : ¬ γ.Nullhomotopic) (hxr : x.range = Θ.symm '' range γ)
    (hyr : y.range = Θ.symm '' range δ) (hcl : loopClass γ = loopClass δ) :
    ∃ (a c : SimpleClosedCurve (𝓡 2) (⟨{q}ᶜ, isOpen_compl_singleton⟩ :
        TopologicalSpace.Opens (standard 1))),
      (∀ z, ¬ LoopHomotopic a.toFun fun _ => z) ∧ a.IsHomotopicTo c ∧
      Subtype.val '' a.range = x.range ∧ Subtype.val '' c.range = y.range := by
  let o := (standardOrientation 1).toOther
  have hx1 : IsPreconnected x.rangeᶜ := by
    rw [hxr, ← Θ.symm.image_compl]
    exact (TorusCurves.isPathConnected_compl_range hγ hne).isConnected.isPreconnected.image _
      Θ.symm.continuous.continuousOn
  have hxn := x.not_loopHomotopic_const o hx1
  -- an isotopy of the closed surface
  have hhom : x.IsHomotopicTo y := by
    obtain ⟨ε₁, hε₁, h1⟩ := LoopHomotopic.of_range_subset_range (continuous_loopLine Θ γ)
      (periodic_loopLine Θ γ) (loopLine_injective_mod Θ hγ) x.contMDiff_toFun.continuous
      x.periodic x.injective_mod ((range_loopLine Θ γ).trans hxr.symm).subset
    obtain ⟨ε₂, hε₂, h2⟩ := LoopHomotopic.of_range_subset_range (continuous_loopLine Θ δ)
      (periodic_loopLine Θ δ) (loopLine_injective_mod Θ hδ) y.contMDiff_toFun.continuous
      y.periodic y.injective_mod ((range_loopLine Θ δ).trans hyr.symm).subset
    obtain ⟨H⟩ := TorusCurves.homotopic_of_loopClass_eq hcl
    have h3 : LoopHomotopic (loopLine Θ γ) (loopLine Θ δ) :=
      ⟨fun p => Θ.symm (H (projIcc 0 1 zero_le_one p.1, Circle.exp (2 * Real.pi * p.2))),
        by fun_prop, fun t => by simp [loopLine, projIcc_left],
        fun t => by simp [loopLine, projIcc_right],
        fun u t => by simp [mul_add, Circle.exp_add]⟩
    have h4 := ((h1.symm.trans h3).trans h2).comp_mul hε₁
    have hεε : ε₁ * ε₁ = 1 := by rcases hε₁ with rfl | rfl <;> norm_num
    refine ⟨ε₂ * ε₁, by rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> norm_num, ?_⟩
    simp only [← mul_assoc, hεε, one_mul] at h4
    exact h4
  obtain ⟨G, hG, hG0, hG1⟩ :=
    CurveComplex.exists_family_of_isHomotopicTo o hxn (Canon.SimpleClosedCurve.IsHomotopicTo.symm
      hhom)
  -- the homotopy off the point
  set W : TopologicalSpace.Opens (standard 1) := ⟨{q}ᶜ, isOpen_compl_singleton⟩
  obtain ⟨a, ha⟩ := exists_lift_curve (W := W) x hx
  obtain ⟨c, hc⟩ := exists_lift_curve (W := W) y hy
  have haR : Subtype.val '' a.range = x.range := by
    show Subtype.val '' range a.toFun = range x.toFun
    rw [← range_comp]
    exact congrArg range (funext ha)
  have hcR : Subtype.val '' c.range = y.range := by
    show Subtype.val '' range c.toFun = range y.toFun
    rw [← range_comp]
    exact congrArg range (funext hc)
  refine ⟨a, c, fun z hz => hxn z (by
    have := hz.comp continuous_subtype_val
    rwa [show Subtype.val ∘ a.toFun = x.toFun from funext ha] at this), ?_, haR, hcR⟩
  have hGx : ∀ s, G 1 (x s) ∈ y.range := fun s => hG1.subset ⟨x s, ⟨s, rfl⟩, rfl⟩
  set r : Circle × Circle := Θ (G 1 q)
  set p : Circle × Circle := Θ q
  have hr : r ∈ (range δ)ᶜ := by
    rintro ⟨z, hz⟩
    have h1 : G 1 q ∈ y.range := hyr.symm ▸ ⟨δ z, ⟨z, rfl⟩, by rw [hz]; exact Θ.symm_apply_apply _⟩
    rw [← hG1] at h1
    obtain ⟨w, ⟨s, rfl⟩, hw⟩ := h1
    exact hx s ((G 1).injective hw)
  have hp : p ∈ (range δ)ᶜ := by
    rintro ⟨z, hz⟩
    obtain ⟨s, hs⟩ : q ∈ y.range :=
      hyr.symm ▸ ⟨δ z, ⟨z, rfl⟩, by rw [hz]; exact Θ.symm_apply_apply _⟩
    exact hy s hs
  have hδn : ¬ δ.Nullhomotopic := by
    rwa [← Torus.loopClass_eq_zero_iff, ← hcl, Torus.loopClass_eq_zero_iff]
  obtain ⟨ρ, hρ⟩ := (TorusCurves.isPathConnected_compl_range hδ hδn).joinedIn r hr p hp
  have key : ∀ (w z : Circle × Circle), w ≠ z → Θ.symm (p * w⁻¹ * z) ≠ q := fun w z hwz e => by
    refine hwz ?_
    have e' : p * w⁻¹ * z = p := by simpa [p] using congrArg Θ e
    rw [mul_assoc] at e'
    exact (inv_mul_eq_one.1 (mul_eq_left.1 e'))
  have h5 : ∀ u s, Θ (G u q) ≠ Θ (G u (x s)) := fun u s e =>
    hx s ((G u).injective (Θ.injective e)).symm
  have h6 : ∀ u s, ρ.extend u ≠ Θ (G 1 (x s)) := fun u s e => by
    obtain ⟨w, hw, hwe⟩ := hyr.subset (hGx s)
    obtain ⟨v, hv⟩ : ρ.extend u ∈ range ρ := ρ.extend_range ▸ mem_range_self u
    exact hρ v (hv ▸ e ▸ hwe ▸ (Θ.apply_symm_apply w).symm ▸ hw)
  let μ : ℝ → W := fun s => ⟨G 1 (x s), fun e => by
    obtain ⟨t, ht⟩ := hGx s
    exact hy t (ht.trans e)⟩
  let ν : ℝ → W := fun s => ⟨Θ.symm (p * r⁻¹ * Θ (G 1 (x s))), key _ _ (h5 1 s)⟩
  have hμc : Continuous μ :=
    ((G 1).continuous.comp x.contMDiff_toFun.continuous).subtype_mk _
  have e1 : LoopHomotopic a.toFun ν := by
    refine ⟨fun w => ⟨Θ.symm (p * (Θ (G (projIcc 0 1 zero_le_one w.1) q))⁻¹ *
        Θ (G (projIcc 0 1 zero_le_one w.1) (x w.2))), key _ _ (h5 _ _)⟩, ?_, fun t => ?_,
      fun t => ?_, fun u t => ?_⟩
    · refine Continuous.subtype_mk (Θ.symm.continuous.comp ((continuous_const.mul
        (Θ.continuous.comp (hG.comp
          (((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_fst).prodMk
          continuous_const))).inv).mul (Θ.continuous.comp (hG.comp
          (((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_fst).prodMk
            (x.contMDiff_toFun.continuous.comp continuous_snd)))))) _
    · refine Subtype.ext ?_
      simp [hG0, p, ha]
    · exact Subtype.ext (by simp [ν, r, projIcc_right])
    · exact Subtype.ext (by simp only [x.periodic t])
  have e2 : LoopHomotopic ν μ := by
    refine ⟨fun w => ⟨Θ.symm (p * (ρ.extend w.1)⁻¹ * Θ (G 1 (x w.2))), key _ _ (h6 _ _)⟩, ?_,
      fun t => ?_, fun t => ?_, fun u t => ?_⟩
    · refine Continuous.subtype_mk (Θ.symm.continuous.comp ((continuous_const.mul
        (ρ.continuous_extend.comp continuous_fst).inv).mul
        (Θ.continuous.comp ((G 1).continuous.comp
          (x.contMDiff_toFun.continuous.comp continuous_snd))))) _
    · exact Subtype.ext (by simp [ν])
    · exact Subtype.ext (by simp [μ])
    · exact Subtype.ext (by simp only [x.periodic t])
  obtain ⟨ε, hε, e3⟩ := LoopHomotopic.of_range_subset_range hμc
    (fun s => Subtype.ext (congrArg (G 1) (x.periodic s)))
    (fun s t e => x.injective_mod s t ((G 1).injective (congrArg Subtype.val e)))
    c.contMDiff_toFun.continuous c.periodic c.injective_mod (by
      rintro _ ⟨s, rfl⟩
      obtain ⟨t, ht⟩ := hGx s
      exact ⟨t, Subtype.ext ((hc t).trans ht)⟩)
  exact ⟨ε, hε, (e1.trans e2).trans e3⟩

/-- Curves of one class up to sign in the torus less a point `p` are carried to each other by an
isotopy of the torus which is the identity near `p`. -/
theorem exists_family_image_eq_of_loopClass {p : Circle × Circle}
    {γ δ : C(Circle, Circle × Circle)} (hγ : Injective γ) (hδ : Injective δ)
    (hpγ : p ∉ range γ) (hpδ : p ∉ range δ) (hne : ¬ γ.Nullhomotopic)
    (h : loopClass δ = loopClass γ ∨ loopClass δ = -loopClass γ) :
    ∃ G : I → Circle × Circle ≃ₜ Circle × Circle,
      Continuous (fun w : I × (Circle × Circle) => G w.1 w.2) ∧ G 0 = Homeomorph.refl _ ∧
      (∃ N ∈ 𝓝 p, ∀ t, ∀ z ∈ N, G t z = z) ∧ G 1 '' range γ = range δ := by
  obtain ⟨e⟩ := isOfType_torus.nonempty_homeomorph_standard
  let Θ : standard 1 ≃ₜ Circle × Circle := e.symm
  have : CompactSpace (standard 1) := e.compactSpace
  -- run `δ` so that the classes agree
  obtain ⟨δ₁, hδ₁, hδr, hcl⟩ : ∃ δ₁ : C(Circle, Circle × Circle), Injective δ₁ ∧
      range δ₁ = range δ ∧ loopClass δ₁ = loopClass γ := by
    rcases h with h | h
    · exact ⟨δ, hδ, rfl, h⟩
    · let inv : Circle ≃ₜ Circle := Homeomorph.inv Circle
      refine ⟨δ.comp (inv : C(Circle, Circle)), hδ.comp inv.injective,
        inv.surjective.range_comp δ, ?_⟩
      have hd : Circle.degree (inv : C(Circle, Circle)) = -1 := by
        rw [show (inv : C(Circle, Circle)) = ⟨fun z => z ^ (-1 : ℤ), continuous_zpow _⟩ from
          ContinuousMap.ext fun z => by simp [inv]]
        exact Circle.degree_zpow _
      rw [← neg_neg (loopClass γ), ← h]
      ext i
      fin_cases i <;>
        simp [Torus.loopClass_zero, Torus.loopClass_one, ← ContinuousMap.comp_assoc,
          Circle.degree_comp, hd]
  set q := Θ.symm p
  have hq : ∀ α : C(Circle, Circle × Circle), p ∉ range α → q ∉ Θ.symm '' range α :=
    fun α hα => fun ⟨w, hw, hwq⟩ => hα (Θ.symm.injective hwq ▸ hw)
  obtain ⟨x, F, γ', hF, hF0, ⟨N, hN, hFN⟩, hF1, hx, hγ', hxr, hγc⟩ :=
    exists_smooth Θ hγ (hq γ hpγ)
  obtain ⟨y, F', δ', hF', hF'0, ⟨N', hN', hF'N⟩, hF'1, hy, hδ', hyr, hδc⟩ :=
    exists_smooth Θ hδ₁ (hq δ₁ (hδr ▸ hpδ))
  have hne' : ¬ γ'.Nullhomotopic := by
    rwa [← Torus.loopClass_eq_zero_iff, hγc, Torus.loopClass_eq_zero_iff]
  obtain ⟨a, c, ha, hac, haR, hcR⟩ := exists_isHomotopicTo Θ hx hy hγ' hδ' hne' hxr hyr
    (by rw [hγc, hδc, hcl])
  obtain ⟨D, hD, hD0, ⟨K, hK, hKW, hDK⟩, hD1⟩ :=
    exists_family_supported_of_isHomotopicTo (standardOrientation 1) ha hac
  rw [haR, hcR] at hD1
  refine ⟨fun t => Θ.symm.trans (((F t).trans ((D t).trans ((F' 1).symm.trans
    (F' (σ t))))).trans Θ), ?_, ?_, ?_, ?_⟩
  · exact Θ.continuous.comp (hF'.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      ((F' 1).symm.continuous.comp (hD.comp (continuous_fst.prodMk
        (hF.comp (continuous_fst.prodMk (Θ.symm.continuous.comp continuous_snd))))))))
  · ext w : 1
    simp [hF0, hD0]
  · refine ⟨Θ.symm ⁻¹' (N ∩ N' ∩ Kᶜ), Θ.symm.continuous.continuousAt.preimage_mem_nhds
      (inter_mem (inter_mem hN hN') (hK.isClosed.isOpen_compl.mem_nhds
        fun hqK => hKW hqK rfl)), fun t w hw => ?_⟩
    obtain ⟨⟨hw1, hw2⟩, hw3⟩ := hw
    have h' : (F' 1).symm (Θ.symm w) = Θ.symm w :=
      (F' 1).injective (((F' 1).apply_symm_apply _).trans (hF'N 1 _ hw2).symm)
    simp [hFN t _ hw1, hDK t _ hw3, h', hF'N _ _ hw2]
  · rw [← hδr]
    simp only [unitInterval.symm_one, hF'0]
    show (fun w => Θ ((F' 1).symm (D 1 (F 1 (Θ.symm w))))) '' range γ = range δ₁
    rw [← image_image Θ, ← image_image (F' 1).symm, ← image_image (D 1),
      ← image_image (F 1) Θ.symm, hF1, hD1, ← hF'1]
    simp [image_image]

end BordismPresentation.Markings

end
