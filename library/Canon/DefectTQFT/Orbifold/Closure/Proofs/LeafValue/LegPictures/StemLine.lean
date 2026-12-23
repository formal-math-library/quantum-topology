/-
The stem under a layer as a thread of the figure.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.LayerMates
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.LegPictures.Shown
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.Arcs
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.StemLegs

/-!
# The stem as a thread

Beyond the old leg of a layer the time of the leg of the core falls strictly until the height is
under one half, so above the level of one half the leg is a thread over its times: a figure that
reads the layers shows it there, directed as the strand of the region.

## Main results

* `FurtherProofs.Orbifold.LayerSeparation.ReadsLayers.exists_stemLine`: the stem as a thread.
-/

open Set Filter Function Topology DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open CategoryTheory MonoidalCategory
open Canon.HandlebodyProfile (edge)
open Canon.StandardSurface (sign)
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {hδ : IsRegionPattern g δ} {hK : IsRegionChart (reference_le g) δ (referenceChart g N)}
  {μ : ℝ} {cl : ℝ → ℝ} {A : RegionCollar hδ hK} {Ks ε η r₀ d w₁ w₂ σ : ℝ}
  {P : LayerPosition A N Ks ε η r₀} (S : LayerSeparation P d w₁ w₂ σ)
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace LayerSeparation

/-- A leg seen from the other side of its face runs backwards. -/
theorem legView_mate {R : ℝ × ℝ → ℝ × ℝ} (hc : IsBandLevel g μ cl)
    {a b : Fin (doubleCollar hδ hK).card × Fin 4} (h : (doubleCollar hδ hK).mate a = some b)
    (u : ℝ) :
    S.legHeight b u = S.legHeight a (2 - u) ∧
      S.legView R hc b u = S.legView R hc a (2 - u) ∧
      deriv (S.legView R hc b) u = -deriv (S.legView R hc a) (2 - u) := by
  have e : S.legView R hc b = fun u => S.legView R hc a (2 - u) :=
    funext fun u => congrArg (fun z => frameRead N R hc (S.move z)) (P.legPlace_mate h u)
  refine ⟨?_, congrFun e u, by rw [e, deriv_comp_const_sub]⟩
  rw [legHeight, legHeight, P.legPlace_mate h u]

/-- **The stem as a thread**: under the old leg of a layer a figure that reads the layers shows
the leg over its times from the face down to the level. -/
theorem ReadsLayers.exists_stemLine {R : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hR : IsPlanePath fanDomain R) {hc : IsBandLevel g μ cl} {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {F : Figure C} {T : C} (sl : Fin g → C) {fin : ℝ}
    (h : S.ReadsLayers (R 1) hc Φ F T fin) (x : RegionIndex g) (c : Bool)
    {b : Fin (doubleCollar hδ hK).card × Fin 4}
    (hb : (doubleCollar hδ hK).mate (layerTetrahedron hδ hK x c, oldLeg x) = some b)
    {ρ u₁ : ℝ} (hu₁ : u₁ ∈ Ioc (1 : ℝ) (11 / 10))
    (hbelow : ∀ u ∈ Icc u₁ 2,
      S.legHeight (layerTetrahedron hδ hK x c, oldLeg x) u < 1 / 2)
    (habove : 1 / 2 < S.legHeight (layerTetrahedron hδ hK x c, oldLeg x) 1)
    (hstem : ∀ u ∈ Icc 1 u₁,
      let a := (layerTetrahedron hδ hK x c, oldLeg x)
      S.legHeight a u < 1 ∧
      (S.legView (R 1) hc a u).2.2 =
        1 / 2 + sign c * √(edge - cl (S.legHeight a u)) / (2 * √edge) ∧
      outward c * (deriv (S.legView (R 1) hc a) u).2.2 < 0 ∧
      HasExcess (R 1) g N (S.legView (R 1) hc a u) (· = cl (S.legHeight a u)) ∧
      |(S.legView (R 1) hc a u).2.1 - (S.legView (R 1) hc a 1).2.1| < ρ ∧
      layerSide (layerOf x) * (1 / 2 - (S.legView (R 1) hc a u).1) ∈ Icc (1 / 32 : ℝ) (1 / 10) ∧
      IsToViewer (deriv (S.legView (R 1) hc a) u) (S.sewFraming (R 1) hc a b u))
    {lev : ℝ} (hlev : heightTime cl (1 / 2) < lev) :
    let γ := S.legView (R 1) hc (layerTetrahedron hδ hK x c, oldLeg x)
    lev < sheetTime c (γ 1).2.2 → sheetTime c (γ 1).2.2 ≤ fin →
    ∃ stem : ℝ → ℝ × ℝ × ℝ,
      ShowsThread F (regionFactor T sl (.inl x)) stem
        {z | sheetTime c z ∈ Icc lev (sheetTime c (γ 1).2.2)} ∧
      stem (γ 1).2.2 = γ 1 ∧
      (∀ z, sheetTime c z ∈ Icc lev (sheetTime c (γ 1).2.2) →
        |(stem z).2.1 - (γ 1).2.1| < ρ ∧
        layerSide (layerOf x) * (1 / 2 - (stem z).1) ∈ Icc (1 / 32 : ℝ) (1 / 10)) ∧
      ∀ u ∈ Icc (1 : ℝ) 2, 1 / 2 ≤ S.legHeight (layerTetrahedron hδ hK x c, oldLeg x) u →
        sheetTime c (γ u).2.2 ≤ sheetTime c (γ 1).2.2 ∧
        (lev ≤ |(γ u).2.2 - 1 / 2| →
          sheetTime c (γ u).2.2 ∈ Icc lev (sheetTime c (γ 1).2.2) ∧ γ u = stem (γ u).2.2) := by
  intro γ hlev₁ hfin
  set a : Fin (doubleCollar hδ hK).card × Fin 4 := (layerTetrahedron hδ hK x c, oldLeg x) with ha
  have h02 : ∀ u ∈ Icc (1 : ℝ) u₁, u ∈ Icc (0 : ℝ) 2 := fun u hu =>
    ⟨zero_le_one.trans hu.1, by linarith [hu.2, hu₁.2]⟩
  have hsmooth : ∀ u ∈ Icc (1 : ℝ) u₁, ContDiffAt ℝ ∞ γ u := fun u hu =>
    S.contDiffAt_legView hR hc (Or.inr ⟨h02 u hu, b, hb⟩) (hstem u hu).1
  have hder : ∀ u ∈ Icc (1 : ℝ) u₁, HasDerivAt (fun u => (γ u).2.2) (deriv γ u).2.2 u :=
    fun u hu => GaussLinking.hasDerivAt_c3 ((hsmooth u hu).differentiableAt (by simp)).hasDerivAt
  have htime : ∀ u ∈ Icc (1 : ℝ) u₁, sheetTime c (γ u).2.2 = heightTime cl (S.legHeight a u) ∧
      |(γ u).2.2 - 1 / 2| = sheetTime c (γ u).2.2 := fun u hu => by
    rw [(hstem u hu).2.1]
    exact ⟨(sheetTime_flat c _).1, (sheetTime_flat c _).2.trans (sheetTime_flat c _).1.symm⟩
  have hanti : StrictAntiOn (fun u => sheetTime c (γ u).2.2) (Icc 1 u₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun u hu => ?_) fun u hu => ?_
    · exact (continuousAt_const.mul ((hder u hu).continuousAt.sub
        continuousAt_const)).continuousWithinAt
    · have hd : HasDerivAt (fun u => sheetTime c (γ u).2.2) (outward c * (deriv γ u).2.2) u :=
        ((hder u (interior_subset hu)).sub_const _).const_mul _
      rw [hd.deriv]
      exact (hstem u (interior_subset hu)).2.2.1
  obtain ⟨ψ, hψ⟩ := exists_timeInverse hu₁.1.le (f := fun u => (γ u).2.2) fun u hu =>
    ⟨(hsmooth u hu).snd.snd, by
      have h3 : outward c * (deriv γ u).2.2 < 0 := (hstem u hu).2.2.1
      rw [(hder u hu).deriv]
      exact fun e => by simp [e] at h3⟩
  -- a time between the level and the face is that of a point above one half
  have hmem : ∀ z, sheetTime c z ∈ Icc lev (sheetTime c (γ 1).2.2) →
      ∃ u ∈ Icc (1 : ℝ) u₁, (γ u).2.2 = z ∧ 1 / 2 ≤ S.legHeight a u := fun z hz => by
    have hlo : sheetTime c (γ u₁).2.2 ≤ lev := by
      rw [(htime u₁ (right_mem_Icc.2 hu₁.1.le)).1]
      exact ((strictMonoOn_heightTime hc (Subtype.coe_prop _) ⟨by norm_num, by norm_num⟩
        (hbelow u₁ ⟨le_rfl, by linarith [hu₁.2]⟩)).trans hlev).le
    obtain ⟨u, hu, e⟩ := intermediate_value_Icc' hu₁.1.le
      (fun u hu => (continuousAt_const.mul ((hder u hu).continuousAt.sub
        continuousAt_const)).continuousWithinAt)
      (show sheetTime c z ∈ Icc _ _ from ⟨hlo.trans hz.1, hz.2⟩)
    simp only [Pi.mul_apply, Pi.sub_apply] at e
    refine ⟨u, hu, ?_, le_of_not_gt fun hlt => ?_⟩
    · have := mul_left_cancel₀ (by cases c <;> simp [outward]) e
      linarith
    · have e' := (htime u hu).1
      rw [show sheetTime c (γ u).2.2 = sheetTime c z from e] at e'
      have hb : heightTime cl (S.legHeight a u) < heightTime cl (1 / 2) :=
        strictMonoOn_heightTime hc (Subtype.coe_prop _) ⟨by norm_num, by norm_num⟩ hlt
      linarith [hz.1]
  refine ⟨γ ∘ ψ, ⟨fun z hz => ?_, fun z hz => ?_⟩, ?_, fun z hz => ?_, fun u hu hhalf => ?_⟩
  · obtain ⟨u, hu, rfl, hlo⟩ := hmem z hz
    obtain ⟨hψu, hψs, hψd⟩ := hψ u hu
    obtain ⟨hhi, -, hneg, -, -, -, hview⟩ := hstem u hu
    have hfu : |(γ u).2.2 - 1 / 2| ≤ fin := (htime u hu).2.trans_le (hz.2.trans hfin)
    rw [(hder u hu).deriv] at hψd
    obtain ⟨-, hdir, -⟩ := regionFactor_legs T sl x c
    rw [hdir]
    have ho : (doubleCollar hδ hK).outgoing a =
        (layerPositive x c == DualModel.isUpper (oldLeg x)) := by
      rw [TetraSystem.outgoing, ha, positive_layerTetrahedron]
    rw [← ho]
    set o := (doubleCollar hδ hK).outgoing a with hoa
    replace hneg : outward c * (deriv γ u).2.2 < 0 := hneg
    have hne : (deriv γ u).2.2 ≠ 0 := fun e => by simp [e] at hneg
    have hsign : 0 < outward (o == !c) * deriv ψ (γ u).2.2 * outward o := by
      have e : outward (o == !c) * outward o = -outward c := by
        cases c <;> cases o <;> norm_num [outward]
      rw [mul_right_comm, e, hψd, ← div_eq_mul_inv]
      rcases hne.lt_or_gt with hlt | hgt
      · exact div_pos_of_neg_of_neg (neg_neg_of_pos (pos_of_mul_neg_left hneg hlt.le)) hlt
      · exact div_pos (neg_pos.2 (neg_of_mul_neg_left hneg hgt.le)) hgt
    refine showsPath_comp (ν := S.sewFraming (R 1) hc a b u) (hψu.symm ▸ hsmooth u hu) hψs
      (by rw [hψd]; exact inv_ne_zero hne) ?_ ?_ ?_ <;> rw [hψu]
    · exact fun e => hne (congrArg Prod.snd e)
    · exact hview
    have hba := (doubleCollar hδ hK).mate_symm a b hb
    obtain ⟨-, hframe, hframe₁⟩ := exists_sewFraming_eq S hR hc hb
    have hob : (doubleCollar hδ hK).outgoing b = !o := by
      rw [hoa, (doubleCollar hδ hK).outgoing_mate hba]
    obtain ⟨hH, hG, hD⟩ := S.legView_mate (R := R 1) hc hb (2 - u)
    rw [sub_sub_cancel] at hH hG hD
    rcases hu.1.eq_or_lt with rfl | hlt
    · cases hcase : o
      · rw [show (2 : ℝ) - 1 = 1 by norm_num] at hH hG hD
        have := h.crossing_mem hba (by rw [hob, hcase]; rfl) (hH ▸ hlo) (hH ▸ hhi) (hG ▸ hfu)
          (e := o == !c) (s := -deriv ψ (γ 1).2.2)
          (by rw [hcase] at hsign ⊢; simpa [outward] using hsign) one_pos 0
        rw [one_smul, zero_smul, add_zero, hframe₁ hhi, hG, hD, neg_smul_neg, hcase] at this
        exact this
      · have := h.crossing_mem hb (hoa.symm.trans hcase) hlo hhi hfu
          (e := o == !c) (s := deriv ψ (γ 1).2.2)
          (by rw [hcase] at hsign ⊢; simpa [outward] using hsign) one_pos 0
        rw [one_smul, zero_smul, add_zero, hcase] at this
        exact this
    · obtain ⟨k, hk, m, hm⟩ := hframe u ⟨hlt, hu.2.trans hu₁.2⟩ hhi
      have ht : 2 - u ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hu.2, hu₁.2], by linarith⟩
      have := h.ribbon_mem ht (hH ▸ hlo) (hH ▸ hhi) (hG ▸ hfu)
        (e := o == !c) (s := -deriv ψ (γ u).2.2)
        (by
          change 0 < _ * _ * outward ((doubleCollar hδ hK).outgoing b)
          rw [hob, show outward (!o) = -outward o by cases o <;> simp [outward]]
          linarith) hk (-m)
      rw [hG, hD, neg_smul_neg, neg_smul_neg, ← hm] at this
      exact this
  · obtain ⟨u, hu, rfl, -⟩ := hmem z hz
    rw [Function.comp_apply, (hψ u hu).1]
  · rw [Function.comp_apply, (hψ 1 (left_mem_Icc.2 hu₁.1.le)).1]
  · obtain ⟨u, hu, rfl, -⟩ := hmem z hz
    rw [Function.comp_apply, (hψ u hu).1]
    exact ⟨(hstem u hu).2.2.2.2.1, (hstem u hu).2.2.2.2.2.1⟩
  · have hu' : u ∈ Icc (1 : ℝ) u₁ :=
      ⟨hu.1, le_of_not_gt fun hlt => (hbelow u ⟨hlt.le, hu.2⟩).not_ge hhalf⟩
    have hle : sheetTime c (γ u).2.2 ≤ sheetTime c (γ 1).2.2 :=
      hanti.antitoneOn (left_mem_Icc.2 hu₁.1.le) hu' hu'.1
    refine ⟨hle, fun hl => ⟨⟨(htime u hu').2 ▸ hl, hle⟩, ?_⟩⟩
    rw [Function.comp_apply, (hψ u hu').1]

end LayerSeparation

end FurtherProofs.Orbifold

end
