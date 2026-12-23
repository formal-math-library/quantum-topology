import Canon.Lemmas.BordismPresentation.StringNet.Invariance.LocalityDisc
import Canon.Lemmas.BordismPresentation.StringNet.Normal.BandSquare
import Canon.Lemmas.BordismPresentation.StringNet.Normal.KiteFrame
import Canon.Lemmas.BordismPresentation.StringNet.Normal.CommonParts
import Canon.Lemmas.BordismPresentation.StringNet.Normal.LocalStep
import Canon.Lemmas.BordismPresentation.StringNet.Normal.WindowFormula
import Mathlib.Order.Filter.Cofinite

/-!
# The band after the windows of its sides

Graphs that agree outside a parallelogram in the kite of an edge and have one value there have one
value on a rectangle of the kite round it.  So the value of the band, followed by the mates of the
morphisms of the two windows over the rectangle, is one value for all of them.

## Main result

* `BordismPresentation.StringNets.exists_band_step`.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Δ : CellDecomposition σ M base} {η : ℝ}
  {ι : Type w} [Finite ι]

omit [T2Space S] in
/-- The kite of the reversed dart in a rectangle above its band. -/
theorem kiteFrame_flip_rectMap (Δ : CellDecomposition σ M base) (d : D) {A B : ℝ} (hη : 0 < η)
    {w' : ℝ} (hw' : η ≤ w') :
    EqOn (kiteFrame Δ η (M.flip d) ∘ rectMap (1 - B) (1 - A) η w')
      (kiteFrame Δ η d ∘ rectMap B A (-η) (-w')) unitSquare := fun z hz => by
  have h : 0 < η + (w' - η) * z.im := by nlinarith [hz.2.1]
  simp only [Function.comp_apply, rectMap_apply, kiteFrame_flip Δ d h]
  congr 1
  apply Complex.ext <;> simp <;> ring

/-- Two squares one above the other in the coordinates of a rectangle. -/
theorem IsSquareValue.vcomp_rectMap {U U' : Set S} (G : ColouredGraph C σ U') {k : ℂ → S}
    {x₀ x₁ y₀ p y₁ : ℝ} (hd : IsEmbeddedDisc σ U (k ∘ rectMap x₀ x₁ y₀ y₁))
    (hp : (p - y₀) / (y₁ - y₀) ∈ Ioo (0 : ℝ) 1) {b r₁ X l₁ X' r₂ t l₂ : List (C × Bool)}
    {c₁ : 𝟙_ C ⟶ lineObj (b ++ (r₁ ++ (X ++ l₁)))}
    {c₂ : 𝟙_ C ⟶ lineObj (X' ++ (r₂ ++ (t ++ l₂)))}
    (H₁ : IsSquareValue G.toGraphData (k ∘ rectMap x₀ x₁ y₀ p) b r₁ X l₁ c₁)
    (H₂ : IsSquareValue G.toGraphData (k ∘ rectMap x₀ x₁ p y₁) X' r₂ t l₂ c₂) :
    ∃ eX : X' = oppositeLine X, IsSquareValue G.toGraphData (k ∘ rectMap x₀ x₁ y₀ y₁) b
      (r₁ ++ r₂) t (l₂ ++ l₁) (vGlue eX c₁ c₂) := by
  have hne : y₁ - y₀ ≠ 0 := fun e => by simp [e] at hp
  have e : y₀ + (y₁ - y₀) * ((p - y₀) / (y₁ - y₀)) = p := by
    rw [mul_div_cancel₀ _ hne]
    ring
  obtain ⟨e₁, e₂⟩ := rectMap_comp_stretchIm x₀ x₁ y₀ y₁ ((p - y₀) / (y₁ - y₀))
  rw [e] at e₁ e₂
  rw [← e₁, ← Function.comp_assoc] at H₁
  rw [← e₂, ← Function.comp_assoc] at H₂
  exact IsSquareValue.vcomp G (isEmbeddedDisc_quarterTurn hd) hp.1 hp.2 H₁ H₂

/-- **The band after the windows of its sides is one value.** -/
theorem exists_band_step (hC : IsUnitCentral C) (G : ι → ColouredGraph C σ (range Δ.point)ᶜ)
    (i₀ : ι) (Hc : ∀ i, IsClearAt Δ (G i).toGraphData η)
    {W : ι → D → List (ℝ × (C × Bool))} (hW : ∀ i x, IsSideList Δ (G i) η x (W i x))
    (d : D) {A₀ : ℂ →ᵃ[ℝ] ℂ} (hA₀ : 0 < LinearMap.det A₀.linear)
    (hmem : A₀ '' unitSquare ⊆ edgeRhombus)
    (ha : ∀ i, (G i₀).toGraphData.AgreeOutside (G i).toGraphData
      ((edgeKite Δ d ∘ A₀) '' unitSquare))
    {L : List (Leg C)} {y : 𝟙_ C ⟶ legsObj L}
    (hy : ∀ i, HasValue (G i).toGraphData (edgeKite Δ d ∘ A₀) unitSquare L y)
    {w w' : ℝ} (hw : η < w) (hw' : η < w') :
    ∀ᶠ A in cofinite, ∀ᶠ B in cofinite, 0 < A → A < B → B < 1 →
      Icc (kiteAbscissa η A) (kiteAbscissa η B) ×ℂ Icc (-w') w ⊆ edgeRhombus →
      A₀ '' unitSquare ⊆ Ioo (kiteAbscissa η A) (kiteAbscissa η B) ×ℂ Ioo (-w') w →
      ∀ (bl br X₂ τ X₁' bl' br' Y₂ β Y₁' : List (C × Bool)) (T T' : ι → List (C × Bool))
        (cp : ∀ i, 𝟙_ C ⟶ lineObj (oppositeLine (T i) ++ (X₂ ++ (τ ++ X₁'))))
        (cq : ∀ i, 𝟙_ C ⟶ lineObj (oppositeLine (T' i) ++ (Y₂ ++ (β ++ Y₁')))),
        (∀ i, IsSquareValue (G i).toGraphData (kiteFrame Δ η d ∘ rectMap A B η w)
          (oppositeLine (T i)) X₂ τ X₁' (cp i)) →
        (∀ i, IsSquareValue (G i).toGraphData
          (kiteFrame Δ η (M.flip d) ∘ rectMap (1 - B) (1 - A) η w')
          (oppositeLine (T' i)) Y₂ β Y₁' (cq i)) →
        ∀ (eb : ∀ i, (W i d).map Prod.snd = bl ++ (oppositeLine (T i) ++ br))
          (eb' : ∀ i, (W i (M.flip d)).map Prod.snd = bl' ++ (oppositeLine (T' i) ++ br')),
        (∀ i, bl.length =
          {u ∈ Ioo (0 : ℝ) 1 | kiteFrame Δ η d ⟨A * u, η⟩ ∈ (G i).support}.ncard) →
        (∀ i, bl'.length = {u ∈ Ioo (0 : ℝ) 1 |
          kiteFrame Δ η (M.flip d) ⟨(1 - B) * u, η⟩ ∈ (G i).support}.ncard) →
        ∃ c' : 𝟙_ C ⟶ lineObj
            (oppositeLine (bl' ++ (oppositeLine (Y₂ ++ (β ++ Y₁')) ++ br')) ++
              oppositeLine (bl ++ (oppositeLine (X₂ ++ (τ ++ X₁')) ++ br))),
          ∀ i, ∃ c, IsBandValue (G i).toGraphData (bandDisc Δ η d) ((W i (M.flip d)).map Prod.snd)
              ((W i d).map Prod.snd) c ∧
            c' = (c ≫ inWord (o := lineLetter) [] (oppositeLine ((W i d).map Prod.snd)) rfl
                rfl (linePairing.mate (inWord (o := lineLetter)
                  (L' := (W i (M.flip d)).map Prod.snd) bl' br' rfl (eb' i) (windowMate (cq i))))) ≫
              inWord (o := lineLetter)
                (oppositeLine (bl' ++ (oppositeLine (Y₂ ++ (β ++ Y₁')) ++ br'))) []
                (by simp [revFlip, oppositeLine]) (by simp [revFlip, oppositeLine])
                (linePairing.mate (inWord (o := lineLetter)
                  (L' := (W i d).map Prod.snd) bl br rfl (eb i) (windowMate (cp i)))) := by
  classical
  have hη := (Hc i₀).mem
  obtain ⟨h0, h4⟩ := hη
  have hdK := (isPlaneChart_edgeKite Δ d).disc A₀ hA₀ hmem
  have hK : IsClosed ((edgeKite Δ d ∘ A₀) '' unitSquare) :=
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hdK)).isClosed
  choose c₀ H₀ using fun i => (Hc i).exists_bandSquare (hW i) d
  have hband : IsEmbeddedDisc σ (range Δ.point)ᶜ (kiteFrame Δ η d ∘ rectMap 0 1 (-η) η) :=
    bandDisc_eq Δ η d ▸ isEmbeddedDisc_bandDisc Δ (Hc i₀).mem d
  obtain ⟨B₀, hB₀, hcol⟩ := exists_common_columns hC G i₀ hband hK ha
    fun i => bandDisc_eq Δ η d ▸ H₀ i
  filter_upwards [hB₀.eventually_cofinite_notMem] with A hA
  by_cases hI : 0 < A ∧ A < 1
  swap
  · exact .of_forall fun B g0 g1 g2 => absurd ⟨g0, g1.trans g2⟩ hI
  obtain ⟨B₁, hB₁, hcol'⟩ := hcol A hA hI.1 hI.2
  filter_upwards [hB₁.eventually_cofinite_notMem] with B hB gA gAB gB hbox hin
    bl br X₂ τ X₁' bl' br' Y₂ β Y₁' T T' cp cq Hp Hq eb eb' hbl hbl'
  have hkm : StrictMono (kiteAbscissa η) := fun u v huv => by
    simp only [kiteAbscissa]
    nlinarith
  -- the outer columns are off the parallelogram
  have dis : ∀ x₀ x₁ : ℝ, 0 ≤ x₀ → x₀ ≤ x₁ → x₁ ≤ 1 → (∀ u ∈ Icc x₀ x₁, u ∉ Ioo A B) →
      Disjoint ((kiteFrame Δ η d ∘ rectMap x₀ x₁ (-η) η) '' unitSquare)
        ((edgeKite Δ d ∘ A₀) '' unitSquare) := fun x₀ x₁ g0 g1 g2 hout => disjoint_left.2 <| by
    rintro _ ⟨z, hz, rfl⟩ ⟨q, hq, he⟩
    obtain ⟨⟨m1, m1'⟩, m2, m2'⟩ := rectMap_mem g1 (show -η ≤ η by linarith) hz
    have hr : (⟨kiteAbscissa η (rectMap x₀ x₁ (-η) η z).re, (rectMap x₀ x₁ (-η) η z).im⟩ : ℂ) ∈
        edgeRhombus := by
      have := abs_le.2 ⟨m2, m2'⟩
      have := hkm.monotone (g0.trans m1)
      have := hkm.monotone (m1'.trans g2)
      simp only [kiteAbscissa] at *
      exact ⟨by simp only; linarith, by simp only; linarith⟩
    obtain ⟨⟨a, b⟩, -⟩ := hin (mem_image_of_mem A₀ hq)
    rw [(isPlaneChart_edgeKite Δ d).injOn (hmem (mem_image_of_mem A₀ hq)) hr he] at a b
    exact hout _ ⟨m1, m1'⟩ ⟨hkm.lt_iff_lt.1 a, hkm.lt_iff_lt.1 b⟩
  obtain ⟨bl₀, R₀, tl, ll, Rm, Lm, br₀, rr, tr, R₀', cl, cr, e₁, e₂, hout, hmid⟩ :=
    hcol' B hB gAB gB
    (dis 0 A le_rfl gA.le hI.2.le fun u hu hu' => by linarith [hu.2, hu'.1])
    (dis B 1 (by linarith) gB.le le_rfl fun u hu hu' => by linarith [hu.1, hu'.2])
  obtain ⟨bm₀, tm₀, -, -, ebi, eri, eti, eli, -⟩ := hmid i₀
  subst eri eli
  -- the legs of the outer columns
  obtain ⟨dl, dr⟩ : IsEmbeddedDisc σ (range Δ.point)ᶜ (kiteFrame Δ η d ∘ rectMap 0 A (-η) η) ∧
      IsEmbeddedDisc σ (range Δ.point)ᶜ (kiteFrame Δ η d ∘ rectMap B 1 (-η) η) :=
    ⟨(isEmbeddedDisc_columns hband gA hI.2).1, (isEmbeddedDisc_columns hband (gA.trans gAB) gB).2⟩
  have hlenl : tl.length = bl.length := by
    rw [(hout i₀).1.length_top (G i₀) dl, hbl i₀]
    congr 1
    ext u
    simp only [mem_ofPred_eq, and_congr_right_iff, Function.comp_apply, rectMap_apply]
    intro _
    ring_nf
  have hlenr : br₀.length = bl'.length := by
    rw [(hout i₀).2.length_bottom (G i₀) dr, hbl' i₀,
      ← ncard_image_of_injective _ (sub_right_injective (b := (1 : ℝ)))]
    congr 1
    ext u
    simp only [mem_image, mem_ofPred_eq, Function.comp_apply, rectMap_apply, mem_Ioo,
      kiteFrame_flip Δ d h0]
    constructor
    · rintro ⟨x, ⟨⟨a, b⟩, hx⟩, rfl⟩
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      convert hx using 3
      all_goals ring
    · rintro ⟨⟨a, b⟩, hx⟩
      refine ⟨1 - u, ⟨⟨by linarith, by linarith⟩, ?_⟩, by ring⟩
      convert hx using 3
      all_goals ring
  have htl : tl = oppositeLine bl := by
    refine (List.append_inj_right' (eti.symm.trans
      (?_ : _ = (oppositeLine br ++ T i₀) ++ oppositeLine bl)) ?_)
    · rw [eb i₀]
      simp [oppositeLine, Function.comp_def, opposite_opposite]
    · simpa [oppositeLine] using hlenl
  have hbr₀ : br₀ = oppositeLine bl' := by
    have e := ebi.symm.trans (show _ = (oppositeLine br' ++ T' i₀) ++ oppositeLine bl' by
      rw [eb' i₀]; simp [oppositeLine, Function.comp_def, opposite_opposite])
    rw [← List.append_assoc] at e
    exact List.append_inj_right' e (by simpa [oppositeLine] using hlenr)
  subst htl hbr₀
  -- discs round the middle
  have dmid : ∀ x₀ x₁ y₀ y₁ : ℝ, 0 < (x₁ - x₀) * (y₁ - y₀) → x₀ ∈ Icc A B → x₁ ∈ Icc A B →
      y₀ ∈ Icc (-w') w → y₁ ∈ Icc (-w') w →
      IsEmbeddedDisc σ (range Δ.point)ᶜ (kiteFrame Δ η d ∘ rectMap x₀ x₁ y₀ y₁) :=
    fun x₀ x₁ y₀ y₁ hpos hx₀ hx₁ hy₀ hy₁ => isEmbeddedDisc_kiteFrame Δ d
      (by rw [mul_assoc]; exact mul_pos (by linarith) hpos) fun z hz => hbox (by
        obtain ⟨⟨a, a'⟩, c, c'⟩ := hz
        rw [rectMap_apply]
        refine ⟨⟨hkm.monotone ?_, hkm.monotone ?_⟩, ?_, ?_⟩ <;> simp only <;>
          nlinarith [hx₀.1, hx₀.2, hx₁.1, hx₁.2, hy₀.1, hy₀.2, hy₁.1, hy₁.2])
  have dtop := dmid A B (-η) w (mul_pos (by linarith) (by linarith)) ⟨le_rfl, gAB.le⟩
    ⟨gAB.le, le_rfl⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩
  have dbig := dmid B A w (-w') (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    ⟨gAB.le, le_rfl⟩ ⟨le_rfl, gAB.le⟩ ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
  have key : ∀ i, ∃ cm : 𝟙_ C ⟶ lineObj (T' i ++ (Rm ++ (T i ++ Lm))),
      bl₀ = oppositeLine br' ∧ tr = oppositeLine br ∧
      HEq (c₀ i) (hGlue e₁ cl (hGlue e₂ cm cr)) ∧
      IsSquareValue (G i).toGraphData (kiteFrame Δ η d ∘ rectMap B A w (-w'))
        τ ((X₁' ++ Lm) ++ Y₂) β (Y₁' ++ (Rm ++ X₂))
        (vGlue (X := T' i) rfl (linePairing.turn (T' i ++ (Rm ++ X₂)) (τ ++ (X₁' ++ Lm))
          (show T' i ++ ((Rm ++ X₂) ++ (τ ++ (X₁' ++ Lm))) =
            (T' i ++ (Rm ++ X₂)) ++ (τ ++ (X₁' ++ Lm)) by simp)
          (show τ ++ ((X₁' ++ Lm) ++ (T' i ++ (Rm ++ X₂))) =
            (τ ++ (X₁' ++ Lm)) ++ (T' i ++ (Rm ++ X₂)) by simp)
          (vGlue (X := T i) rfl cm (cp i))) (cq i)) := by
    intro i
    obtain ⟨bm, tm, cm, Hm, ebi, -, eti, -, ec⟩ := hmid i
    obtain ⟨eX, Z⟩ := IsSquareValue.vcomp_rectMap (G i) dtop
      ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩ Hm (Hp i)
    obtain rfl := oppositeLine_injective eX
    have Z' := Z.halfTurn.congr (h' := kiteFrame Δ η d ∘ rectMap B A w (-η)) fun z _ => by
      simp only [Function.comp_apply, rectMap_apply]
      congr 1
      apply Complex.ext <;> simp <;> ring
    obtain ⟨eX', Z''⟩ := IsSquareValue.vcomp_rectMap (G i) dbig
      ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
        (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩ Z'
      ((Hq i).congr (kiteFrame_flip_rectMap Δ d h0 hw'.le))
    obtain rfl := oppositeLine_injective eX'
    refine ⟨cm, ?_, ?_, ec, Z''⟩
    · have e := ebi.symm.trans (show _ = (oppositeLine br' ++ T' i) ++ oppositeLine bl' by
        rw [eb' i]; simp [oppositeLine, Function.comp_def, opposite_opposite])
      rw [← List.append_assoc] at e
      exact List.append_cancel_right (List.append_cancel_right e)
    · have e := eti.symm.trans (show _ = (oppositeLine br ++ T i) ++ oppositeLine bl by
        rw [eb i]; simp [oppositeLine, Function.comp_def, opposite_opposite])
      exact List.append_cancel_right (List.append_cancel_right e)
  choose cm ek₁ ek₂ hc₀ Hz using key
  have hbl₀ := ek₁ i₀
  have htr := ek₂ i₀
  subst hbl₀ htr
  -- the value round the parallelogram does not depend on the graph
  have hsub : (edgeKite Δ d ∘ A₀) '' unitSquare ⊆
      (kiteFrame Δ η d ∘ rectMap B A w (-w')) '' openUnitSquare := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨⟨a, a'⟩, c, c'⟩ := hin (mem_image_of_mem A₀ hz)
    set q := A₀ z
    have hu : kiteAbscissa η ((q.re - 2 * η) / (1 - 4 * η)) = q.re := by
      rw [kiteAbscissa, mul_div_cancel₀ _ (by linarith)]
      ring
    rw [← hu] at a a'
    have u1 := hkm.lt_iff_lt.1 a
    have u2 := hkm.lt_iff_lt.1 a'
    refine ⟨⟨(B - (q.re - 2 * η) / (1 - 4 * η)) / (B - A), (w - q.im) / (w + w')⟩,
      ⟨⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩,
        div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
    simp only [Function.comp_apply, rectMap_apply, kiteFrame]
    congr 1
    have n1 : B - A ≠ 0 := by linarith
    have n2 : w + w' ≠ 0 := by linarith
    apply Complex.ext <;> simp only
    · rw [show B + (A - B) * ((B - (q.re - 2 * η) / (1 - 4 * η)) / (B - A)) =
        (q.re - 2 * η) / (1 - 4 * η) by field_simp; ring, hu]
    · field_simp
      ring
  have hloc : ∀ i, vGlue (X := T' i₀) rfl _ (cq i₀) = vGlue (X := T' i) rfl _ (cq i) := fun i => by
    refine eq_of_heq (IsSquareValue.eq hC (G i) dbig ?_ (Hz i)).2.2.2.2
    obtain ⟨Lb, Lr, Lt, Ll, hs, e₁, e₂, e₃, e₄, hv⟩ := Hz i₀
    exact ⟨Lb, Lr, Lt, Ll, hs, e₁, e₂, e₃, e₄, hasValue_of_agreeOutside_disc hC (G i₀) (G i)
      (dbig.mono (subset_univ _)) (hdK.mono (subset_univ _))
      (hsub.trans (image_mono openUnitSquare_subset))
      ((image_mono openUnitSquare_subset).trans hsub) (ha i) (hy i₀) (hy i) hv⟩
  let m := fun i => (cm i ≫ inWord (o := lineLetter) (T' i ++ Rm) Lm
      (List.append_assoc (T' i) Rm _).symm
      (show T' i ++ (Rm ++ ((X₂ ++ (τ ++ X₁')) ++ Lm)) = (T' i ++ Rm) ++ ((X₂ ++ (τ ++ X₁')) ++ Lm)
        from (List.append_assoc (T' i) Rm _).symm) (linePairing.bend (T i) rfl (cp i))) ≫
    inWord (o := lineLetter) (L' := (Y₂ ++ (β ++ Y₁')) ++ (Rm ++ ((X₂ ++ (τ ++ X₁')) ++ Lm))) []
      (Rm ++ ((X₂ ++ (τ ++ X₁')) ++ Lm)) rfl rfl (linePairing.bend (T' i) rfl (cq i))
  have hm : ∀ i, m i₀ = m i := fun i => by
    have e := congrArg (fun x => linePairing.turn (τ ++ (X₁' ++ Lm)) ((Y₂ ++ (β ++ Y₁')) ++
      (Rm ++ X₂)) (show τ ++ (((X₁' ++ Lm) ++ Y₂) ++ (β ++ (Y₁' ++ (Rm ++ X₂)))) =
        (τ ++ (X₁' ++ Lm)) ++ ((Y₂ ++ (β ++ Y₁')) ++ (Rm ++ X₂)) by simp) rfl x) (hloc i)
    simp only [vGlue_three] at e
    have hm : ∀ j, HEq (m j) ((cm j ≫ inWord (o := lineLetter) (T' j ++ Rm) Lm
        (List.append_assoc (T' j) Rm _).symm
        (show T' j ++ (Rm ++ ((X₂ ++ (τ ++ X₁')) ++ Lm)) = (T' j ++ Rm) ++
          ((X₂ ++ (τ ++ X₁')) ++ Lm) from (List.append_assoc (T' j) Rm _).symm)
        (linePairing.bend (T j) rfl (cp j))) ≫
      inWord (o := lineLetter) [] (Rm ++ ((X₂ ++ (τ ++ X₁')) ++ Lm)) (by simp)
        (show ((Y₂ ++ (β ++ Y₁')) ++ (Rm ++ X₂)) ++ (τ ++ (X₁' ++ Lm)) =
          [] ++ ((Y₂ ++ (β ++ Y₁')) ++ (Rm ++ ((X₂ ++ (τ ++ X₁')) ++ Lm))) by simp)
        (linePairing.bend (T' j) rfl (cq j))) := fun j =>
      comp_heq rfl (by simp) HEq.rfl (inWord_heq _ _ rfl (by simp) rfl rfl _ _ _ _ _)
    exact eq_of_heq ((hm i₀).trans ((heq_of_eq e).trans (hm i).symm))
  let res := hGlue (b₂ := (Y₂ ++ (β ++ Y₁')) ++ oppositeLine bl')
    (t₂ := oppositeLine br ++ (X₂ ++ (τ ++ X₁'))) e₁ cl
    (hGlue (b₁ := Y₂ ++ (β ++ Y₁')) (t₁ := X₂ ++ (τ ++ X₁')) e₂ (m i₀) cr)
  refine ⟨res ≫ castLine (by simp [oppositeLine, Function.comp_def, opposite_opposite]),
    fun i => ?_⟩
  have Hb := (H₀ i).bandValue rfl rfl
  refine ⟨_, Hb, eq_of_heq ?_⟩
  refine (comp_castLine_heq _ _).trans (HEq.symm ((band_step e₁ e₂ _ _ _
    (linePairing.bend (T i) rfl (cp i)) (linePairing.bend (T' i) rfl (cq i)) cl (cm i) cr
    ?_ ?_ ?_ ?_ ?_ ?_ ((comp_castLine_heq _ _).trans (hc₀ i))).trans ?_))
  · rw [eb' i]; simp [oppositeLine, Function.comp_def, opposite_opposite]
  · simp [oppositeLine, Function.comp_def, opposite_opposite]
  · rw [eb i]; simp [oppositeLine, Function.comp_def, opposite_opposite]
  · simp [oppositeLine, Function.comp_def, opposite_opposite]
  · exact mate_side _ rfl (eb' i) rfl rfl
  · exact mate_side _ rfl (eb i) rfl rfl
  · exact heq_of_eq (congrArg (fun x => hGlue (b₂ := (Y₂ ++ (β ++ Y₁')) ++ oppositeLine bl')
      (t₂ := oppositeLine br ++ (X₂ ++ (τ ++ X₁'))) e₁ cl
      (hGlue (b₁ := Y₂ ++ (β ++ Y₁')) (t₁ := X₂ ++ (τ ++ X₁')) e₂ x cr)) (hm i).symm)

end BordismPresentation.StringNets
