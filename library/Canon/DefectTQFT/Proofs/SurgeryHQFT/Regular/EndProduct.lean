/-
Two regular systems related by a homeomorphism, near their dual graphs.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Graph
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Map
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Segment

/-!
# A homeomorphism between regular systems

A homeomorphism that carries a regular system to a regular one is a local diffeomorphism along
the dual graph, away from the ends, and carries the framed legs to the framed legs.  If on an end
it is a map fixing the marked point of a free face, then near that point it is the product of
this map with the collars.

## Main definitions

* `DefectTQFT.TetraSystem.DualData.map`: the data carried by a homeomorphism.

## Main results

* `DefectTQFT.TetraSystem.tangentMap_legFrame`: framed legs are carried to framed legs.
* `DefectTQFT.TetraSystem.exists_end_product`: products near the marked points.
* `DefectTQFT.TetraSystem.DualData.MarksMatch.map`: the carried data match the marked points.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open BordismB RibbonGraphB DGGPR Manifold

noncomputable section

universe v u

namespace DefectTQFT

theorem collarFlow_depth_injective {F : ClosedOrientedManifold 2} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {c : EuclideanHalfSpace 1 × F.carrier → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hinj : Injective c)
    {x y : F.carrier} {v : TangentSpace (𝓡 2) x} {w : TangentSpace (𝓡 2) y} {s : ℝ}
    (h : CGP.collarFlow c x v s = CGP.collarFlow c y w s) :
    (⟨x, v⟩ : TangentBundle (𝓡 2) F.carrier) = ⟨y, w⟩ := by
  obtain rfl : x = y := congrArg Prod.snd (hinj (congrArg Bundle.TotalSpace.proj h))
  have h2 := congrArg (fun p : TangentBundle (𝓡∂ (2 + 1)) X =>
    (p.2 : EuclideanSpace ℝ (Fin (2 + 1)))) h
  have h3 : ((0 : EuclideanSpace ℝ (Fin 1)), v) = ((0 : EuclideanSpace ℝ (Fin 1)), w) :=
    ((hc (halfLineMk s, x)).mfderivToContinuousLinearEquiv (by simp)).injective h2
  exact congrArg (Bundle.TotalSpace.mk x) (congrArg Prod.snd h3)

namespace TetraSystem

/-- The data carried by a homeomorphism. -/
def DualData.map {W W' : Type} [TopologicalSpace W] [TopologicalSpace W'] {B : Set W}
    {B' : Set W'} {T : TetraSystem W B} {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (d : T.DualData C) (h : W ≃ₜ W') (hB : h '' B = B') : (T.map h hB).DualData C where
  obj := d.obj
  obj_mate := d.obj_mate
  coupon := d.coupon

variable {P Q : ClosedOrientedManifold 2} {V V' : BordismB P Q}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {e : V.carrier ≃ₜ V'.carrier}
  {hB : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V'.carrier}

theorem chart_map_eq_comp (t : Fin T.card) : (T.map e hB).chart t = e ∘ T.chart t :=
  funext (T.chart_map e hB t)

/-- Along the pieces the homeomorphism is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_chart (hT : T.IsRegular) (hT' : (T.map e hB).IsRegular)
    (t : Fin T.card) {p : ℝ × ℝ × ℝ} (hp : p ∈ DualModel.square '' unitSquare ∪
      ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ e (T.chart t p) :=
  (hT.chart_regular t p hp).1.of_comp_right
    (chart_map_eq_comp (hB := hB) t ▸ (hT'.chart_regular t p hp).1)

/-- Along the pieces the homeomorphism keeps the orientation. -/
theorem preservesAt_chart (hT : T.IsRegular) (hT' : (T.map e hB).IsRegular)
    (t : Fin T.card) {p : ℝ × ℝ × ℝ} (hp : p ∈ DualModel.square '' unitSquare ∪
      ⋃ j, DualModel.leg j '' Ico (0 : ℝ) 1) :
    V.orientation.PreservesAt V'.orientation e (T.chart t p) :=
  (hT.chart_regular t p hp).2.of_comp_right
    (chart_map_eq_comp (hB := hB) t ▸ (hT'.chart_regular t p hp).2)
    ((isLocalDiffeomorphAt_chart hT hT' t hp).mdifferentiableAt (by simp))
    ((hT.chart_regular t p hp).1.mdifferentiableAt (by simp))

/-- Along the legs, away from the ends, the homeomorphism is a local diffeomorphism and carries
the framed legs to the framed legs. -/
theorem tangentMap_legFrame (hT : T.IsRegular) (hT' : (T.map e hB).IsRegular)
    (a : Fin T.card × Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : t < 1 ∨ T.mate a ≠ none) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ e (T.legPoint a t) ∧
      tangentMap (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) e (T.legFrame a t) = (T.map e hB).legFrame a t := by
  rcases ht.2.lt_or_eq with hlt | rfl
  · have hp := leg_mem_regularSet a.2 ⟨ht.1, hlt⟩
    have he := isLocalDiffeomorphAt_chart hT hT' a.1 hp
    refine ⟨he, ?_⟩
    rw [legFrame_of_ne a hlt.ne, legFrame_of_ne (T := T.map e hB) a hlt.ne, chart_map_eq_comp,
      tangentMap_comp_at _ (he.mdifferentiableAt (by simp))
        ((hT.chart_regular a.1 _ hp).1.mdifferentiableAt (by simp))]
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (h.resolve_left (lt_irrefl 1))
    obtain ⟨ε, hε, -, h₁⟩ := legFrame_eq_sew hT hb
    obtain ⟨ε', hε', -, h₂⟩ := legFrame_eq_sew hT' (a := a) (b := b) hb
    have hsew : (T.map e hB).sew a b = e ∘ T.sew a b := funext (T.sew_map e hB a b)
    have he : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ e (T.sew a b 0) :=
      (hT.sew_regular a b hb).of_comp_right (hsew ▸ hT'.sew_regular a b hb)
    have e₁ : T.legPoint a 1 = T.sew a b 0 := by
      refine (congrArg Bundle.TotalSpace.proj (h₁ 1 ⟨by linarith, le_rfl⟩).1).trans ?_
      show T.sew a b _ = _
      congr 1
      simp
    refine ⟨e₁ ▸ he, ?_⟩
    rw [(h₁ 1 ⟨by linarith, le_rfl⟩).1, (h₂ 1 ⟨by linarith, le_rfl⟩).1, hsew]
    have e₀ : ((0 : ℝ), (0 : ℝ), (-(17 / 20 * (1 - 1)) : ℝ)) = (0 : ℝ × ℝ × ℝ) := by simp
    rw [e₀, tangentMap_comp_at
      (⟨0, ((1 / 2 : ℝ), (0 : ℝ), (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))
      (he.mdifferentiableAt (by simp)) ((hT.sew_regular a b hb).mdifferentiableAt (by simp))]

/-- A free face that starts on the incoming end is a product with its collar. -/
theorem collar_of_inEnd {W : BordismB P Q}
    {R : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)} (hR : R.IsRegular)
    {a : Fin R.card × Fin 4} (hm : R.mate a = none) {y : P.carrier}
    (hy : R.legPoint a 1 = W.inEnd y) :
    (∃ δ > 0, ∃ g : ℝ × ℝ → P.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
      ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
        R.chart a.1 (inward a.2 u v s) = W.inCollar (halfLineMk s, g (u, v))) ∧
    ∃ ε > (0 : ℝ), ∃ (x : P.carrier) (w : TangentSpace (𝓡 2) x), ∀ t ∈ Icc (1 - ε) 1,
      R.legFrame a t = CGP.collarFlow W.inCollar x w (17 / 20 * (1 - t)) := by
  have hne : ∀ p : EuclideanHalfSpace 1 × Q.carrier, R.legPoint a 1 ≠ W.outCollar p :=
    fun p hp => disjoint_left.1 W.disjoint_range ⟨_, rfl⟩ ⟨p, hp.symm.trans hy⟩
  obtain ⟨δ, hδ, hg | ⟨g, -, hg⟩⟩ := hR.collar_regular a hm
  swap
  · exact absurd ((R.legPoint_one a).trans (hg 0 0 0 (by simpa) (by simpa) le_rfl hδ)) (hne _)
  obtain ⟨ε, hε, -, ⟨x, w, -, hl⟩ | ⟨x, w, -, hl⟩⟩ := legFrame_eq_collar hR hm
  · exact ⟨⟨δ, hδ, hg⟩, ε, hε, x, w, hl⟩
  · exact absurd (congrArg Bundle.TotalSpace.proj (hl 1 ⟨by linarith, le_rfl⟩)) (hne _)

/-- A free face that starts on the outgoing end is a product with its collar. -/
theorem collar_of_outEnd {W : BordismB P Q}
    {R : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)} (hR : R.IsRegular)
    {a : Fin R.card × Fin 4} (hm : R.mate a = none) {y : Q.carrier}
    (hy : R.legPoint a 1 = W.outEnd y) :
    (∃ δ > 0, ∃ g : ℝ × ℝ → Q.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
      ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
        R.chart a.1 (inward a.2 u v s) = W.outCollar (halfLineMk s, g (u, v))) ∧
    ∃ ε > (0 : ℝ), ∃ (x : Q.carrier) (w : TangentSpace (𝓡 2) x), ∀ t ∈ Icc (1 - ε) 1,
      R.legFrame a t = CGP.collarFlow W.outCollar x w (17 / 20 * (1 - t)) := by
  have hne : ∀ p : EuclideanHalfSpace 1 × P.carrier, R.legPoint a 1 ≠ W.inCollar p :=
    fun p hp => disjoint_left.1 W.disjoint_range ⟨p, rfl⟩ ⟨_, hy.symm.trans hp⟩
  obtain ⟨δ, hδ, ⟨g, -, hg⟩ | hg⟩ := hR.collar_regular a hm
  · exact absurd ((R.legPoint_one a).trans (hg 0 0 0 (by simpa) (by simpa) le_rfl hδ)) (hne _)
  obtain ⟨ε, hε, -, ⟨x, w, -, hl⟩ | ⟨x, w, -, hl⟩⟩ := legFrame_eq_collar hR hm
  · exact absurd (congrArg Bundle.TotalSpace.proj (hl 1 ⟨by linarith, le_rfl⟩)) (hne _)
  · exact ⟨⟨δ, hδ, hg⟩, ε, hε, x, w, hl⟩

/-- **Products near a marked point.**  If on an end the homeomorphism is a map which fixes the
framed point where a free face starts, then near that point it is the product of this map with
the collars, and both framed legs run straight along the collars there. -/
theorem exists_end_product {L : ClosedOrientedManifold 2}
    {c : EuclideanHalfSpace 1 × L.carrier → V.carrier}
    {c' : EuclideanHalfSpace 1 × L.carrier → V'.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hcinj : Injective c)
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c') (hc'inj : Injective c')
    (hT : T.IsRegular) (hT' : (T.map e hB).IsRegular) {a : Fin T.card × Fin 4}
    {q : L.carrier → L.carrier} (hend : ∀ y, e (c (halfLineMk 0, y)) = c' (halfLineMk 0, q y))
    {x : L.carrier} {w : TangentSpace (𝓡 2) x}
    (hp : T.legFrame a 1 = CGP.collarFlow c x w 0)
    (hq : MDifferentiableAt (𝓡 2) (𝓡 2) q x) (hqx : q x = x)
    (hqw : (mfderiv (𝓡 2) (𝓡 2) q x w : EuclideanSpace ℝ (Fin 2)) = w)
    (hcol : (∃ δ > 0, ∃ g : ℝ × ℝ → L.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          T.chart a.1 (inward a.2 u v s) = c (halfLineMk s, g (u, v))) ∧
      ∃ ε > (0 : ℝ), ∃ (x₁ : L.carrier) (w₁ : TangentSpace (𝓡 2) x₁), ∀ t ∈ Icc (1 - ε) 1,
        T.legFrame a t = CGP.collarFlow c x₁ w₁ (17 / 20 * (1 - t)))
    (hcol' : (∃ δ > 0, ∃ g : ℝ × ℝ → L.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          (T.map e hB).chart a.1 (inward a.2 u v s) = c' (halfLineMk s, g (u, v))) ∧
      ∃ ε > (0 : ℝ), ∃ (x₁ : L.carrier) (w₁ : TangentSpace (𝓡 2) x₁), ∀ t ∈ Icc (1 - ε) 1,
        (T.map e hB).legFrame a t = CGP.collarFlow c' x₁ w₁ (17 / 20 * (1 - t))) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (∀ᶠ y in 𝓝 x, ∀ s, 0 ≤ s → s < r → e (c (halfLineMk s, y)) = c' (halfLineMk s, q y)) ∧
      ∀ t ∈ Icc (1 - r) 1, T.legFrame a t = CGP.collarFlow c x w (17 / 20 * (1 - t)) ∧
        (T.map e hB).legFrame a t = CGP.collarFlow c' x w (17 / 20 * (1 - t)) := by
  obtain ⟨⟨δ, hδ, g, hg, he⟩, ε, hε, x₁, w₁, hl⟩ := hcol
  obtain ⟨⟨δ', hδ', g', -, he'⟩, ε', hε', x₂, w₂, hl'⟩ := hcol'
  have hl1 : T.legFrame a 1 = CGP.collarFlow c x₁ w₁ 0 := by
    simpa using hl 1 ⟨by linarith, le_rfl⟩
  obtain ⟨rfl, hww⟩ : x₁ = x ∧ HEq w₁ w :=
    Bundle.TotalSpace.ext_iff.1 (collarFlow_depth_injective hc hcinj (hl1.symm.trans hp))
  obtain rfl := eq_of_heq hww
  have hg0 : g 0 = x₁ := congrArg Prod.snd (hcinj
    ((he 0 0 0 (by simpa) (by simpa) le_rfl hδ).symm.trans ((T.legPoint_one a).symm.trans
      (congrArg Bundle.TotalSpace.proj hl1))))
  set η := min δ δ' with hη
  have hprod : ∀ z : ℝ × ℝ, |z.1| < η → |z.2| < η → ∀ s, 0 ≤ s → s < η →
      e (c (halfLineMk s, g z)) = c' (halfLineMk s, q (g z)) := fun z h₁ h₂ s h₃ h₄ => by
    have key : ∀ s, 0 ≤ s → s < η → e (c (halfLineMk s, g z)) = c' (halfLineMk s, g' z) :=
      fun s h₃ h₄ => by
        rw [← he _ _ s (h₁.trans_le (min_le_left _ _)) (h₂.trans_le (min_le_left _ _)) h₃
          (h₄.trans_le (min_le_left _ _)), ← T.chart_map e hB]
        exact he' _ _ s (h₁.trans_le (min_le_right _ _)) (h₂.trans_le (min_le_right _ _)) h₃
          (h₄.trans_le (min_le_right _ _))
    have h0 := (hend (g z)).symm.trans (key 0 le_rfl ((lt_min hδ hδ').trans_le le_rfl))
    have hgz : q (g z) = g' z := congrArg Prod.snd (hc'inj h0)
    rw [key s h₃ h₄, hgz]
  have hev : ∀ᶠ y in 𝓝 x₁, ∀ s, 0 ≤ s → s < η →
      e (c (halfLineMk s, y)) = c' (halfLineMk s, q y) := by
    obtain ⟨Φ, hmem, heq⟩ := hg
    have hΦ : Φ.toOpenPartialHomeomorph 0 = x₁ := (heq hmem).symm.trans hg0
    rw [← hΦ, ← Φ.toOpenPartialHomeomorph.map_nhds_eq hmem, eventually_map]
    filter_upwards [eventually_abs_lt (lt_min hδ hδ'), Φ.open_source.mem_nhds hmem] with z hz hzΦ
    intro s hs0 hs
    rw [show Φ.toOpenPartialHomeomorph z = g z from (heq hzΦ).symm]
    exact hprod z hz.1 hz.2 s hs0 hs
  have hr₀ : (0 : ℝ) < min η (min ε (min ε' 1)) :=
    lt_min (lt_min hδ hδ') (lt_min hε (lt_min hε' one_pos))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr₀)] with r hr0 hr
  simp only [mem_Iio, lt_min_iff] at hr
  obtain ⟨hrη, hrε, hrε', hr1⟩ := hr
  replace hr0 : (0 : ℝ) < r := hr0
  refine ⟨hev.mono fun y hy s h₀ h₁ => hy s h₀ (h₁.trans hrη), fun t ht =>
    ⟨hl t ⟨by linarith [ht.1], ht.2⟩, ?_⟩⟩
  set t₀ := 1 - r / 2 with ht₀
  set s₀ := 17 / 20 * (1 - t₀) with hs₀
  have ht₀m : t₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hf := tangentMap_legFrame hT hT' (hB := hB) a ht₀m (Or.inl (by linarith))
  have hpt : T.legPoint a t₀ = c (halfLineMk s₀, x₁) :=
    congrArg Bundle.TotalSpace.proj (hl t₀ ⟨by linarith, by linarith⟩)
  have hs := tangentMap_collarFlow_of_slice hc hc' (w := w₁) (s := s₀)
    (hpt ▸ hf.1.mdifferentiableAt (by simp)) hq hqx hqw
    (hev.mono fun y hy => hy s₀ (by linarith) (by linarith))
  rw [← hl t₀ ⟨by linarith, by linarith⟩, hf.2, hl' t₀ ⟨by linarith, by linarith⟩] at hs
  rw [hl' t ⟨by linarith [ht.1], ht.2⟩]
  exact congrArg (fun z : TangentBundle (𝓡 2) L.carrier => CGP.collarFlow c' z.1 z.2 _)
    (collarFlow_depth_injective hc' hc'inj hs)

section Marks

variable {C : Type u} {S S' : DecoratedSurface C} {W W' : BordismB S.surface S'.surface}
  {R : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)} {f : W.carrier ≃ₜ W'.carrier}
  {hf : f '' (𝓡∂ (2 + 1)).boundary W.carrier = (𝓡∂ (2 + 1)).boundary W'.carrier}
  {q : ℝ → S.surface.carrier → S.surface.carrier}
  {q' : ℝ → S'.surface.carrier → S'.surface.carrier}

/-- Products near an incoming marked point. -/
theorem exists_end_product_in (hR : R.IsRegular) (hR' : (R.map f hf).IsRegular)
    (hq : IsEndTrack S q) (hin : ∀ y, f (W.inEnd y) = W'.inEnd (q 1 y))
    {a : Fin R.card × Fin 4} (hm : R.mate a = none) {p : MarkedPoint C S.surface}
    (hp : p ∈ S.marks) (ha : R.legFrame a 1 = CGP.collarFlow W.inCollar p.pt p.vec 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (∀ᶠ y in 𝓝 p.pt, ∀ s, 0 ≤ s → s < r →
        f (W.inCollar (halfLineMk s, y)) = W'.inCollar (halfLineMk s, q 1 y)) ∧
      ∀ t ∈ Icc (1 - r) 1,
        R.legFrame a t = CGP.collarFlow W.inCollar p.pt p.vec (17 / 20 * (1 - t)) ∧
          (R.map f hf).legFrame a t =
            CGP.collarFlow W'.inCollar p.pt p.vec (17 / 20 * (1 - t)) := by
  have h1 : R.legPoint a 1 = W.inEnd p.pt := congrArg Bundle.TotalSpace.proj ha
  exact exists_end_product W.isLocalDiffeomorph_inCollar W.injective_inCollar
    W'.isLocalDiffeomorph_inCollar W'.injective_inCollar hR hR' hin ha (hq.mdifferentiableAt hp 1)
    (hq.apply_pt p hp 1) (hq.mfderiv_vec p hp 1) (collar_of_inEnd hR hm h1)
    (collar_of_inEnd (y := p.pt) hR' hm
      ((R.legPoint_map f hf a 1).trans (by rw [h1, hin, hq.apply_pt p hp 1])))

/-- Products near an outgoing marked point. -/
theorem exists_end_product_out (hR : R.IsRegular) (hR' : (R.map f hf).IsRegular)
    (hq : IsEndTrack S' q') (hout : ∀ y, f (W.outEnd y) = W'.outEnd (q' 1 y))
    {a : Fin R.card × Fin 4} (hm : R.mate a = none) {p : MarkedPoint C S'.surface}
    (hp : p ∈ S'.marks) (ha : R.legFrame a 1 = CGP.collarFlow W.outCollar p.pt p.vec 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (∀ᶠ y in 𝓝 p.pt, ∀ s, 0 ≤ s → s < r →
        f (W.outCollar (halfLineMk s, y)) = W'.outCollar (halfLineMk s, q' 1 y)) ∧
      ∀ t ∈ Icc (1 - r) 1,
        R.legFrame a t = CGP.collarFlow W.outCollar p.pt p.vec (17 / 20 * (1 - t)) ∧
          (R.map f hf).legFrame a t =
            CGP.collarFlow W'.outCollar p.pt p.vec (17 / 20 * (1 - t)) := by
  have h1 : R.legPoint a 1 = W.outEnd p.pt := congrArg Bundle.TotalSpace.proj ha
  exact exists_end_product W.isLocalDiffeomorph_outCollar W.injective_outCollar
    W'.isLocalDiffeomorph_outCollar W'.injective_outCollar hR hR' hout ha
    (hq.mdifferentiableAt hp 1) (hq.apply_pt p hp 1) (hq.mfderiv_vec p hp 1)
    (collar_of_outEnd hR hm h1) (collar_of_outEnd (y := p.pt) hR' hm
      ((R.legPoint_map f hf a 1).trans (by rw [h1, hout, hq.apply_pt p hp 1])))

variable [Category.{v} C] [MonoidalCategory C]

/-- If on the ends a homeomorphism is the last map of a track, the data it carries to a regular
system match the marked points when the given ones do. -/
theorem DualData.MarksMatch.map {d : R.DualData C} (hd : d.MarksMatch) (hR : R.IsRegular)
    (hR' : (R.map f hf).IsRegular) (hq : IsEndTrack S q) (hq' : IsEndTrack S' q')
    (hin : ∀ y, f (W.inEnd y) = W'.inEnd (q 1 y))
    (hout : ∀ y, f (W.outEnd y) = W'.outEnd (q' 1 y)) :
    (d.map f hf).MarksMatch where
  free a hm := by
    rcases hd.free a hm with ⟨p, hp, hc, hs, ha⟩ | ⟨p, hp, hc, hs, ha⟩
    · obtain ⟨r, ⟨-, hr⟩, hr0⟩ := ((exists_end_product_in hR hR' hq hin hm hp ha).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      exact Or.inl ⟨p, hp, hc, hs, by simpa using (hr 1 ⟨by linarith, le_rfl⟩).2⟩
    · obtain ⟨r, ⟨-, hr⟩, hr0⟩ := ((exists_end_product_out hR hR' hq' hout hm hp ha).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      exact Or.inr ⟨p, hp, hc, hs, by simpa using (hr 1 ⟨by linarith, le_rfl⟩).2⟩
  bottom p hp := by
    obtain ⟨a, hm, ha⟩ := hd.bottom p hp
    exact ⟨a, hm, (R.legPoint_map f hf a 1).trans (by rw [ha, hin, hq.apply_pt p hp 1])⟩
  top p hp := by
    obtain ⟨a, hm, ha⟩ := hd.top p hp
    exact ⟨a, hm, (R.legPoint_map f hf a 1).trans (by rw [ha, hout, hq'.apply_pt p hp 1])⟩

end Marks

end TetraSystem

end DefectTQFT

end
