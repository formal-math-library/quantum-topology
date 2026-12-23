/-
The picture covers a figure that reads the layers.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.LegPictures.Facts
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.LayerMates

/-!
# What the picture covers

Off the middle times a figure that reads the layers consists of the legs of the picture, of the
stems below the old legs and of the lines over the rest places; its coupons in the band of the
runs are those of the layers, and in the core every point but a fall at a rim has an excess of the
profile.

## Main results

* `FurtherProofs.Orbifold.LayerSeparation.LegFacts.covered`: the three facts.
-/

open Set Filter Function Topology DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open CategoryTheory
open DefectTQFT.SurgeryHQFT.OpenBook hiding leg
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (restPath)
open Canon.HandlebodyProfile (edge edge_pos)
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {hδ : IsRegionPattern g δ} {hK : IsRegionChart (reference_le g) δ (referenceChart g N)}
  {μ : ℝ} {cl : ℝ → ℝ} {A : RegionCollar hδ hK} {Ks ε η r₀ d w₁ w₂ σ : ℝ}
  {P : LayerPosition A N Ks ε η r₀} {S : LayerSeparation P d w₁ w₂ σ}
  {R : ℝ → ℝ × ℝ → ℝ × ℝ} {hc : IsBandLevel g μ cl} {φ : ℝ → ℝ} {w lev p q η' fin : ℝ}

namespace LayerSeparation

/-- A leg of the core reaches one half only as the continuation of an old leg of a layer. -/
theorem exists_old_of_core (S : LayerSeparation P d w₁ w₂ σ)
    {a : Fin (doubleCollar hδ hK).card × Fin 4} (ha : IsCollarCore hδ hK a.1) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hlo : 1 / 2 ≤ S.legHeight a u) :
    ∃ x c, ∃ u' ∈ Icc (1 : ℝ) 2,
      (doubleCollar hδ hK).mate (layerTetrahedron hδ hK x c, oldLeg x) = some a ∧
        P.legPlace a u = P.legPlace (layerTetrahedron hδ hK x c, oldLeg x) u' := by
  obtain ⟨b, hab, hb⟩ : ∃ b, (doubleCollar hδ hK).mate a = some b ∧
      ¬ IsCollarCore hδ hK b.1 := by
    by_contra! hno
    have := S.core_leg_below a ha u hu fun b hb hn => absurd (hno b hb) hn
    rw [LayerSeparation.legHeight, P.legPlace_of_le a hu.2] at hlo
    linarith
  obtain ⟨x, c, rfl⟩ := eq_oldLeg_of_core hab ha hb
  refine ⟨x, c, 2 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩,
    (doubleCollar hδ hK).mate_symm _ _ hab, ?_⟩
  rw [P.legPlace_mate hab, sub_sub_cancel]

/-- **The times of the legs of the layers above one half**: in the band of the runs but for the
fresh legs towards the ends and the falls at the rims. -/
theorem LegFacts.time_cases (hf : S.LegFacts R hc w lev p q η' fin φ) (x : RegionIndex g) (c : Bool)
    (j : Fin 4) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hlo : 1 / 2 ≤ S.legHeight (layerTetrahedron hδ hK x c, j) u)
    (hhi : S.legHeight (layerTetrahedron hδ hK x c, j) u < 1) :
    let T := (S.legView (R 1) hc (layerTetrahedron hδ hK x c, j) u).2.2
    sheetTime c T ∈ Ioo p q ∨
      (j = freshLeg x ∧ u ∈ Ico (19 / 20 : ℝ) 1 ∧ p < sheetTime c T) ∨
      ∃ right, j = sideLeg x right ∧ regionAcross x
          (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) = none ∧
        u ∈ Icc (19 / 20 : ℝ) 1 ∧ sheetTime c T ∈ Ico 0 q := by
  intro T
  by_cases h : j = oldLeg x ∨ u ≤ 19 / 20
  · exact .inl (hf.screen x c j u hu h).2.1
  push Not at h
  rcases leg_old_fresh_or_side x j with rfl | rfl | ⟨right, rfl⟩
  · exact absurd rfl h.1
  · have h1 : u < 1 := hu.2.lt_of_ne fun e => by
      subst e
      exact hhi.ne (S.legHeight_one_of_free (mate_oldLeg_freshLeg x c).2 hlo)
    exact .inr (.inl ⟨rfl, ⟨h.2.le, h1⟩, (hf.fresh x c u ⟨h.2.le, h1⟩).2.2.1⟩)
  · obtain ⟨-, -, -, -, -, hshared, hrim⟩ := hf.side x c right u ⟨h.2.le, hu.2⟩
    rcases eq_or_ne (regionAcross x
      (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x))) none with e | e
    · exact .inr (.inr ⟨right, rfl, e, ⟨h.2.le, hu.2⟩, (hrim e).2.2.1⟩)
    · exact .inl (hshared (Option.isSome_iff_ne_none.2 e)).2

variable {C : Type u} [Category.{v} C] {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {F : Figure C} {T : C}

/-- **The picture covers the figure**: its points off the middle times, its coupons, and the
excess of its points in the core. -/
theorem LegFacts.covered (hf : S.LegFacts R hc w lev p q η' fin φ)
    (h : S.ReadsLayers (R 1) hc Φ F T fin) (coupon : RegionIndex g → Bool → Arrow C)
    (hfig : ∀ z ∈ F.1, z.1.2.2 ∈ Ioo (0 : ℝ) 1 →
      (∃ k : Fin g,
        let s := pagePlace (g + 2) (restPath (g + 2) (regionEmb (reference_le g) (.inr k)));
        z.1 = Φ (s.1, s.2, z.1.2.2)) ∨
      (|z.1.2.2 - 1 / 2| < heightTime cl (1 / 2) ∧ HasExcess (R 1) g N z.1 (cl (1 / 2) ≤ ·)) ∨
      ∃ a u, u ∈ Icc (0 : ℝ) 1 ∧ 1 / 2 ≤ S.legHeight a u ∧ S.legHeight a u < 1 ∧
        z.1 = Φ (frameRead N id hc (S.move (P.legPlace a u))) ∧
        z.1.2.2 = (S.legView (R 1) hc a u).2.2)
    (hbox : ∀ v ∈ F.2, (∀ a, |(v.1 a).2.2 - 1 / 2| < heightTime cl (1 / 2) ∧
        HasExcess (R 1) g N (v.1 a) (cl (1 / 2) ≤ ·)) ∨
      ∃ x c, v.2 = coupon x c ∧ range v.1 = (fun a => Φ (frameRead N id hc (S.move (P.map
        ((doubleCollar hδ hK).plaque (layerTetrahedron hδ hK x c) a))))) '' unitSquare)
    (hplaque : ∀ x c, ∀ a ∈ unitSquare,
      let z := frameRead N (R 1) hc (S.move (P.map
        ((doubleCollar hδ hK).plaque (layerTetrahedron hδ hK x c) a)))
      |z.2.2 - 1 / 2| ≤ fin → Φ (frameRead N id hc (S.move (P.map
        ((doubleCollar hδ hK).plaque (layerTetrahedron hδ hK x c) a)))) = z)
    (hslot : ∀ (k : Fin g), ∀ z ∈ Ioo (0 : ℝ) 1, |z - 1 / 2| ≤ fin →
      let s := pagePlace (g + 2) (restPath (g + 2) (regionEmb (reference_le g) (.inr k)))
      Φ (s.1, s.2, z) = (1 / 2, rayPlace (.inr k), z))
    (hexcess : ∀ (k : Fin g) (z : ℝ), |z - 1 / 2| ≤ p →
      HasExcess (R 1) g N (1 / 2, rayPlace (.inr k), z) (edge * (1 - 4 * p ^ 2) ≤ ·))
    (stem : RegionIndex g → Bool → ℝ → ℝ × ℝ × ℝ)
    (hstem : ∀ x c, let γ := S.legView (R 1) hc (layerTetrahedron hδ hK x c, oldLeg x)
      ∀ u ∈ Icc (1 : ℝ) 2, 1 / 2 ≤ S.legHeight (layerTetrahedron hδ hK x c, oldLeg x) u →
        sheetTime c (γ u).2.2 ≤ sheetTime c (γ 1).2.2 ∧
        (lev ≤ |(γ u).2.2 - 1 / 2| →
          sheetTime c (γ u).2.2 ∈ Icc lev (sheetTime c (γ 1).2.2) ∧ γ u = stem x c (γ u).2.2))
    (hend : ∀ x c, ∀ t ∈ Ico (0 : ℝ) 1,
      let a := (layerTetrahedron hδ hK x c, freshLeg x)
      let s := pagePlace (g + 2) (restPath (g + 2) (regionEmb (reference_le g) (.inl x)))
      fin ≤ sheetTime c (S.legView (R 1) hc a t).2.2 →
        Φ (frameRead N id hc (S.move (P.legPlace a t))) =
          Φ (s.1, s.2, (S.legView (R 1) hc a t).2.2)) :
    let leg := S.picLeg (R 1) hc φ
    let line := fun (s : RegionStrand g) (_ : Bool) (z : ℝ) =>
      let o := pagePlace (g + 2) (restPath (g + 2) (regionEmb (reference_le g) s))
      Φ (o.1, o.2, z)
    let slot := fun (k : Fin g) (z : ℝ) => ((1 / 2 : ℝ), rayPlace (.inr k), z)
    (∀ z ∈ F.1, lev ≤ |z.1.2.2 - 1 / 2| → z.1.2.2 ∈ Ioo (0 : ℝ) 1 →
      (∃ s h, fin ≤ sheetTime h z.1.2.2 ∧ z.1 = line s h z.1.2.2) ∨
      (∃ x c j, z.1 ∈ leg x c j '' (Icc 0 1 ∩
        {t | (leg x c j t).2.2 ∈ Icc (1 / 2 - fin) (1 / 2 + fin)})) ∨
      (∃ x c, sheetTime c z.1.2.2 ∈ Icc lev (sheetTime c (leg x c (oldLeg x) 1).2.2) ∧
        z.1 = stem x c z.1.2.2) ∨
      ∃ k, z.1.2.2 ∈ Icc (1 / 2 - fin) (1 / 2 + fin) ∧ z.1 = slot k z.1.2.2) ∧
    (∀ v ∈ F.2, (∀ a, |(v.1 a).2.2 - 1 / 2| < lev) ∨ ∃ x c, v.2 = coupon x c ∧
      range v.1 = couponPlace x (layerTime (S.height (5 / 6 - d)) cl c) (P.twist x)) ∧
    ∀ y, ((∃ z ∈ F.1, z.1 = y) ∨ ∃ v ∈ F.2, ∃ a, v.1 a = y) → |y.2.2 - 1 / 2| ≤ p →
      (∃ x c right, regionAcross x
          (bif right then leftIdx (regionAbove x) else rightIdx (regionAbove x)) = none ∧
          y ∈ leg x c (sideLeg x right) '' Icc (19 / 20) 1) ∨
        HasExcess (R 1) g N y (η' ≤ ·) := by
  intro leg line slot
  obtain ⟨-, hη₁, hη₂⟩ := hf.excess
  have hlev : 0 < lev := (heightTime_nonneg cl _).trans_lt hf.lev_gt
  have hpfin : p < fin := hf.p_lt.trans hf.q_lt
  have hband : ∀ {c : Bool} {z : ℝ}, sheetTime c z ∈ Ico 0 q ∨ sheetTime c z ∈ Ioo p q →
      |z - 1 / 2| = sheetTime c z ∧ |z - 1 / 2| ≤ fin := fun {c z} hz => by
    rw [← abs_sheetTime c z]
    rcases hz with hz | hz <;>
      rw [abs_of_nonneg (by linarith [hz.1, hf.lev_lt])] <;>
      exact ⟨rfl, by linarith [hz.2, hf.q_lt]⟩
  have mem_Icc_fin : ∀ {z : ℝ}, |z - 1 / 2| ≤ fin → z ∈ Icc (1 / 2 - fin) (1 / 2 + fin) :=
    fun hz => ⟨by linarith [(abs_le.1 hz).1], by linarith [(abs_le.1 hz).2]⟩
  have hread : ∀ {a u}, u ∈ Icc (0 : ℝ) 1 → 1 / 2 ≤ S.legHeight a u → S.legHeight a u < 1 →
      |(S.legView (R 1) hc a u).2.2 - 1 / 2| ≤ fin →
      Φ (frameRead N id hc (S.move (P.legPlace a u))) = S.legView (R 1) hc a u :=
    fun {a u} hu hlo hhi hz => (h.germ a u hu hlo hhi hz).self_of_nhds
  -- the point of a plaque is that of the turned coupon
  have hplace : ∀ x c, ∀ a ∈ unitSquare,
      let a' := (a.1, if layerPositive x c then a.2 else 1 - a.2)
      let z := screenPoint x (layerTime (S.height (5 / 6 - d)) cl c)
        (layerScreen (regionAbove x) (P.twist x (DualModel.square a')))
      Φ (frameRead N id hc (S.move (P.map
          ((doubleCollar hδ hK).plaque (layerTetrahedron hδ hK x c) a)))) = z ∧
        sheetTime c z.2.2 ∈ Ioo p q := by
    intro x c a ha a' z
    have ha' := (doubleCollar hδ hK).plaque_coord_mem (layerTetrahedron hδ hK x c) ha
    rw [positive_layerTetrahedron] at ha'
    obtain ⟨hev, htime⟩ := hf.coupon x c a' ha'
    have e : frameRead N (R 1) hc (S.move (P.map
        ((doubleCollar hδ hK).plaque (layerTetrahedron hδ hK x c) a))) = z := by
      rw [TetraSystem.plaque, positive_layerTetrahedron]
      exact hev.self_of_nhds
    refine ⟨(hplaque x c a ha ?_).trans e, htime⟩
    rw [e]
    exact (hband (.inr htime)).2
  refine ⟨fun z hz hlev' h01 => ?_, fun v hv => ?_, fun y hy hyp => ?_⟩
  · rcases hfig z hz h01 with ⟨k, e⟩ | ⟨hlow, -⟩ | ⟨a, u, hu, hlo, hhi, e, et⟩
    · rcases le_or_gt |z.1.2.2 - 1 / 2| fin with hin | hout
      · exact .inr (.inr (.inr ⟨k, mem_Icc_fin hin, e.trans (hslot k _ h01 hin)⟩))
      · refine .inl ⟨.inr k, decide (1 / 2 ≤ z.1.2.2), ?_, e⟩
        rcases le_or_gt (1 / 2) z.1.2.2 with hz' | hz'
        · rw [decide_eq_true hz', sheetTime]
          rw [abs_of_nonneg (sub_nonneg.2 hz')] at hout
          simp [outward]
          linarith
        · rw [decide_eq_false hz'.not_ge, sheetTime]
          rw [abs_of_neg (sub_neg.2 hz')] at hout
          simp [outward]
          linarith
    · linarith [hf.lev_gt]
    rw [et] at hlev'
    by_cases hcore : IsCollarCore hδ hK a.1
    · obtain ⟨x, c, u', hu', -, ep⟩ := S.exists_old_of_core hcore hu hlo
      have ev : S.legView (R 1) hc a u =
          S.legView (R 1) hc (layerTetrahedron hδ hK x c, oldLeg x) u' := by
        rw [LayerSeparation.legView, LayerSeparation.legView, ep]
      have hlo' : 1 / 2 ≤ S.legHeight (layerTetrahedron hδ hK x c, oldLeg x) u' := by
        rwa [LayerSeparation.legHeight, ← ep]
      obtain ⟨hmem, es⟩ := (hstem x c u' hu' hlo').2 (ev ▸ hlev')
      have htop := (hf.screen x c (oldLeg x) 1 (right_mem_Icc.2 zero_le_one) (.inl rfl)).2.1.2
      rw [← ev] at hmem es
      have hin := (hband (c := c) (z := (S.legView (R 1) hc a u).2.2)
        (.inl ⟨hlev.le.trans hmem.1, hmem.2.trans_lt htop⟩)).2
      refine .inr (.inr (.inl ⟨x, c, ?_, ?_⟩))
      · rw [et]
        simp only [leg, S.picLeg_of_ne hc φ c (sideLeg_ne x true).2.2]
        exact hmem
      · rw [et, e, hread hu hlo hhi hin]
        exact es
    obtain ⟨t, j⟩ := a
    obtain ⟨x, c, rfl⟩ := exists_layerTetrahedron_eq hδ hK t hcore
    rcases le_or_gt |(S.legView (R 1) hc (layerTetrahedron hδ hK x c, j) u).2.2 - 1 / 2| fin
      with hin | hout
    · obtain ⟨t, ht, et'⟩ : ∃ t ∈ Icc (0 : ℝ) 1,
          leg x c j t = S.legView (R 1) hc (layerTetrahedron hδ hK x c, j) u := by
        rcases eq_or_ne j (freshLeg x) with rfl | hj
        · obtain ⟨hφ, hid, -, -, -⟩ := hf.slow
          simp only [leg, S.picLeg_fresh hc φ x c]
          rcases le_or_gt u (24 / 25) with hu₁ | hu₁
          · exact ⟨u, hu, by rw [Function.comp_apply, hid u hu₁]⟩
          obtain ⟨-, t₁, t₂, ht₁, ht₁₂, ht₂, htime, -⟩ := hf.fresh_end x c
          have hu₂ : u ≤ φ 1 := by
            by_contra! hlt
            have hu' : u < 1 := hu.2.lt_of_ne fun e => by
              subst e
              exact hhi.ne (S.legHeight_one_of_free (mate_oldLeg_freshLeg x c).2 hlo)
            set f := fun s => sheetTime c
              (S.legView (R 1) hc (layerTetrahedron hδ hK x c, freshLeg x) s).2.2
            have hd : ∀ s ∈ Icc t₂ u, DifferentiableAt ℝ f s ∧ 0 < deriv f s := fun s hs => by
              have hs' : s ∈ Ico (19 / 20 : ℝ) 1 :=
                ⟨by linarith [hs.1], by linarith [hs.2]⟩
              obtain ⟨-, hh, -, -, hpos, -⟩ := hf.fresh x c s hs'
              have hv := (((S.contDiffAt_legView hf.planePath hc
                (.inl ⟨by linarith [hs'.1], hs'.2⟩) hh).differentiableAt
                  (by simp)).hasDerivAt.hasFDerivAt.snd.snd.hasDerivAt.sub_const
                    (1 / 2)).const_mul (outward c)
              refine ⟨hv.differentiableAt, ?_⟩
              rw [show deriv f s = _ from hv.deriv]
              simpa using hpos
            have hlt' : f t₂ < f u := strictMonoOn_of_deriv_pos (convex_Icc _ _)
              (fun s hs => (hd s hs).1.continuousAt.continuousWithinAt)
              (fun s hs => (hd s (interior_subset hs)).2)
              (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
            have := (le_abs_self _).trans ((abs_sheetTime c _).trans_le hin)
            simp only [f, htime] at hlt'
            linarith
          obtain ⟨t, ht, et'⟩ := intermediate_value_Icc zero_le_one hφ.continuous.continuousOn
            (show u ∈ Icc (φ 0) (φ 1) from ⟨by rw [hid 0 (by norm_num)]; exact hu.1, hu₂⟩)
          exact ⟨t, ht, by rw [Function.comp_apply, et']⟩
        · exact ⟨u, hu, by simp only [leg, S.picLeg_of_ne hc φ c hj]⟩
      refine .inr (.inl ⟨x, c, j, t, ⟨ht, ?_⟩, ?_⟩)
      · rw [mem_ofPred_eq, et']
        exact mem_Icc_fin hin
      · rw [et', e, hread hu hlo hhi hin]
    rcases hf.time_cases x c j hu hlo hhi with ht | ⟨rfl, hu', ht⟩ | ⟨-, -, -, -, ht⟩
    · linarith [(hband (.inr ht)).2]
    · have habs := abs_sheetTime c
        (S.legView (R 1) hc (layerTetrahedron hδ hK x c, freshLeg x) u).2.2
      rw [abs_of_pos (by linarith [hf.lev_lt])] at habs
      refine .inl ⟨.inl x, c, ?_, ?_⟩
      · rw [et, habs]
        exact hout.le
      · rw [et, e]
        exact hend x c u ⟨hu.1, hu'.2⟩ (by rw [habs]; exact hout.le)
    · linarith [(hband (.inl ht)).2]
  · rcases hbox v hv with hlow | ⟨x, c, ev, er⟩
    · exact .inl fun a => (hlow a).1.trans hf.lev_gt
    refine .inr ⟨x, c, ev, er.trans (Set.ext fun y => ⟨?_, ?_⟩)⟩
    · rintro ⟨a, ha, rfl⟩
      have ha' := (doubleCollar hδ hK).plaque_coord_mem (layerTetrahedron hδ hK x c) ha
      rw [positive_layerTetrahedron] at ha'
      exact ⟨_, ha', ((hplace x c a ha).1).symm⟩
    · rintro ⟨a, ha, rfl⟩
      have ha' := (doubleCollar hδ hK).plaque_coord_mem (layerTetrahedron hδ hK x c) ha
      rw [positive_layerTetrahedron] at ha'
      refine ⟨_, ha', (hplace x c _ ha').1.trans ?_⟩
      cases layerPositive x c <;> simp
  · have weaker : ∀ {y : ℝ × ℝ × ℝ} {P₀ : ℝ → Prop}, HasExcess (R 1) g N y P₀ →
        (∀ s, P₀ s → η' ≤ s) → HasExcess (R 1) g N y (η' ≤ ·) :=
      fun ⟨o, h₁, h₂, h₃⟩ hle => ⟨o, h₁, h₂, hle _ h₃⟩
    rcases hy with ⟨z, hz, rfl⟩ | ⟨v, hv, a, rfl⟩
    · have h01 : z.1.2.2 ∈ Ioo (0 : ℝ) 1 := by
        constructor <;> linarith [(abs_le.1 hyp).1, (abs_le.1 hyp).2, hf.fin_lt]
      rcases hfig z hz h01 with ⟨k, e⟩ | ⟨-, hex⟩ | ⟨a, u, hu, hlo, hhi, e, et⟩
      · rw [e, hslot k _ h01 (by linarith)]
        exact .inr (weaker (hexcess k _ hyp) fun s hs => hη₂.trans hs)
      · exact .inr (weaker hex fun s hs => hη₁.trans hs)
      rw [et] at hyp
      have hin : |(S.legView (R 1) hc a u).2.2 - 1 / 2| ≤ fin := by linarith
      rw [e, hread hu hlo hhi hin]
      by_cases hcore : IsCollarCore hδ hK a.1
      · obtain ⟨x, c, u', hu', hm, ep⟩ := S.exists_old_of_core hcore hu hlo
        obtain ⟨u₁, hu₁, hfar, hnear⟩ := hf.stem x c a hm
        have hu₁' : u' ≤ u₁ := by
          by_contra! hlt
          have := hfar u' ⟨hlt.le, hu'.2⟩
          rw [LayerSeparation.legHeight, ← ep] at this
          linarith [show 1 / 2 ≤ ((BordismB.cylinderDiffeomorph (atomSurface g).surface
            (S.move (P.legPlace a u))).1 : ℝ) from hlo]
        obtain ⟨-, ht, -, hex, -⟩ := hnear u' ⟨hu'.1, hu₁'⟩
        have ev : S.legView (R 1) hc a u =
            S.legView (R 1) hc (layerTetrahedron hδ hK x c, oldLeg x) u' := by
          rw [LayerSeparation.legView, LayerSeparation.legView, ep]
        rw [ev] at hyp ⊢
        rw [(sheetTime_heightTime c ht).2, heightTime,
          div_le_iff₀ (mul_pos two_pos (Real.sqrt_pos.2 edge_pos))] at hyp
        refine .inr (weaker hex fun s hs => hη₂.trans (hs ▸ ?_))
        have hsq := (Real.sqrt_le_iff.1 hyp).2
        nlinarith [Real.sq_sqrt edge_pos.le]
      obtain ⟨t, j⟩ := a
      obtain ⟨x, c, rfl⟩ := exists_layerTetrahedron_eq hδ hK t hcore
      rw [← abs_sheetTime c] at hyp
      rcases hf.time_cases x c j hu hlo hhi with ht | ⟨-, -, ht⟩ | ⟨right, rfl, hr, hu', -⟩
      · linarith [(le_abs_self _).trans hyp, ht.1]
      · linarith [(le_abs_self _).trans hyp]
      · refine .inl ⟨x, c, right, hr, u, hu', ?_⟩
        simp only [leg, S.picLeg_of_ne hc φ c (sideLeg_ne x right).2.1]
    · rcases hbox v hv with hlow | ⟨x, c, -, er⟩
      · exact .inr (weaker (hlow a).2 fun s hs => hη₁.trans hs)
      obtain ⟨a', ha', ea⟩ := er ▸ mem_range_self a
      rw [← ea] at hyp
      simp only [(hplace x c a' ha').1, ← abs_sheetTime c] at hyp
      linarith [(le_abs_self _).trans hyp, (hplace x c a' ha').2.1]

end LayerSeparation

end FurtherProofs.Orbifold

end
