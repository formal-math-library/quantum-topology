import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Agree
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.LegsCongr
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Rectangle
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Affine
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Replace

/-!
# The value inside a radial collar

A graph that is radial near the sides of a disc has in a generic rectangle cut out in the collar
the value it has in the square, on the points where the rays meet the rectangle.

## Main definitions

* `BordismPresentation.StringNets.insetSquare`: the square with two margins taken off.
* `BordismPresentation.StringNets.insetPoint`: the point of a ray on its frontier.

## Main results

* `BordismPresentation.StringNets.exists_hasValue_inset`: the value in the rectangle.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

/-- The square with the margins `η₁` and `η₂` taken off. -/
abbrev insetSquare (η₁ η₂ : ℝ) : Set ℂ :=
  Icc η₁ (1 - η₁) ×ℂ Icc η₂ (1 - η₂)

/-- The homogeneous function that is one on the frontier of the rectangle with half sides `a`
and `b`. -/
noncomputable def rectGauge (a b : ℝ) (w : ℂ) : ℝ :=
  max (|w.re| / a) (|w.im| / b)

/-- The point of the frontier of the inset square on the ray from the centre through `p`. -/
noncomputable def insetPoint (η₁ η₂ : ℝ) (p : ℂ) : ℂ :=
  squareCentre + (rectGauge (1 / 2 - η₁) (1 / 2 - η₂) (p - squareCentre))⁻¹ • (p - squareCentre)

theorem rectGauge_smul {a b : ℝ} {t : ℝ} (ht : 0 ≤ t) (w : ℂ) :
    rectGauge a b (t • w) = t * rectGauge a b w := by
  simp only [rectGauge, Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_nonneg ht,
    mul_div_assoc, mul_max_of_nonneg _ _ ht]

theorem mem_insetSquare_iff {η₁ η₂ : ℝ} (h₁ : η₁ < 1 / 2) (h₂ : η₂ < 1 / 2) {z : ℂ} :
    z ∈ insetSquare η₁ η₂ ↔
      rectGauge (1 / 2 - η₁) (1 / 2 - η₂) (z - squareCentre) ≤ 1 := by
  simp only [rectGauge, insetSquare, squareCentre, Complex.mem_reProdIm, mem_Icc, max_le_iff,
    div_le_one (show 0 < 1 / 2 - η₁ by linarith), div_le_one (show 0 < 1 / 2 - η₂ by linarith),
    Complex.sub_re, Complex.sub_im, abs_le]
  constructor <;> rintro ⟨⟨_, _⟩, _, _⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem interior_insetSquare (η₁ η₂ : ℝ) :
    interior (insetSquare η₁ η₂) = Ioo η₁ (1 - η₁) ×ℂ Ioo η₂ (1 - η₂) := by
  rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]

theorem mem_frontier_insetSquare_iff {η₁ η₂ : ℝ} (h₁ : η₁ < 1 / 2) (h₂ : η₂ < 1 / 2) {z : ℂ} :
    z ∈ frontier (insetSquare η₁ η₂) ↔
      rectGauge (1 / 2 - η₁) (1 / 2 - η₂) (z - squareCentre) = 1 := by
  have hint : z ∈ interior (insetSquare η₁ η₂) ↔
      rectGauge (1 / 2 - η₁) (1 / 2 - η₂) (z - squareCentre) < 1 := by
    simp only [interior_insetSquare, rectGauge, squareCentre, Complex.mem_reProdIm, mem_Ioo,
      max_lt_iff, div_lt_one (show 0 < 1 / 2 - η₁ by linarith),
      div_lt_one (show 0 < 1 / 2 - η₂ by linarith), Complex.sub_re, Complex.sub_im, abs_lt]
    constructor <;> rintro ⟨⟨_, _⟩, _, _⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  rw [(isClosed_Icc.reProdIm isClosed_Icc).frontier_eq, mem_sdiff, mem_insetSquare_iff h₁ h₂,
    hint, not_lt, le_antisymm_iff]

theorem rimDist_squareCentre : rimDist squareCentre = 1 / 2 := by
  norm_num [rimDist, squareCentre]

/-- A point of the sides is outside every inset square. -/
theorem one_lt_rectGauge {η₁ η₂ : ℝ} (h₁ : η₁ ∈ Ioo (0 : ℝ) (1 / 2))
    (h₂ : η₂ ∈ Ioo (0 : ℝ) (1 / 2)) {p : ℂ} (hp : p ∈ frontier unitSquare) :
    1 < rectGauge (1 / 2 - η₁) (1 / 2 - η₂) (p - squareCentre) := by
  refine not_le.1 fun hle => (mem_of_mem_frontier_unitSquare hp).2 ?_
  obtain ⟨⟨a, b⟩, c, d⟩ := (mem_insetSquare_iff h₁.2 h₂.2).2 hle
  exact ⟨⟨h₁.1.trans_le a, by linarith [h₁.1]⟩, h₂.1.trans_le c, by linarith [h₂.1]⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s}

/-- A star in the square about the centre is one in every inset square. -/
theorem IsStar.inset {G : GraphData C S} {h : ℂ → S} (hinj : InjOn h unitSquare) {η₁ η₂ : ℝ}
    (h₁ : η₁ ∈ Ioo (0 : ℝ) (1 / 2)) (h₂ : η₂ ∈ Ioo (0 : ℝ) (1 / 2)) {v : Fin G.numVertices}
    {q : List ℂ} (hs : G.IsStar h unitSquare v squareCentre q) :
    G.IsStar h (insetSquare η₁ η₂) v squareCentre (q.map (insetPoint η₁ η₂)) := by
  obtain ⟨-, hfr, hl, hv, hlegs, huniq, hedge⟩ := hs
  have hsub : insetSquare η₁ η₂ ⊆ unitSquare := fun z ⟨⟨a, b⟩, c, d⟩ =>
    ⟨⟨by linarith [h₁.1], by linarith [h₁.1]⟩, by linarith [h₂.1], by linarith [h₂.1]⟩
  let γ : ℂ → ℝ := fun z => rectGauge (1 / 2 - η₁) (1 / 2 - η₂) (z - squareCentre)
  have hγ : ∀ z ∈ q, 1 < γ z := fun z hz => one_lt_rectGauge h₁ h₂ (hfr z hz)
  have hmid : squareCentre ∈ interior (insetSquare η₁ η₂) := by
    rw [interior_insetSquare]
    exact ⟨⟨h₁.2, by show (1 / 2 : ℝ) < 1 - η₁; linarith [h₁.2]⟩, h₂.2,
      by show (1 / 2 : ℝ) < 1 - η₂; linarith [h₂.2]⟩
  have hpt : ∀ z, insetPoint η₁ η₂ z = squareCentre + (γ z)⁻¹ • (z - squareCentre) := fun _ => rfl
  have hcombo : ∀ (t : ℝ) (z : ℂ), ((1 - t : ℝ) : ℂ) * squareCentre + (t : ℂ) * z =
      squareCentre + t • (z - squareCentre) := fun t z => by
    rw [Complex.real_smul]; push_cast; ring
  refine ⟨hmid, fun w hw => ?_, (List.length_map _).trans hl, hv, fun i a w hi hw => ?_,
    fun w hw => huniq w (image_mono hsub hw), fun e t ht he => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hw
    rw [mem_frontier_insetSquare_iff h₁.2 h₂.2, hpt, add_sub_cancel_left,
      rectGauge_smul (inv_nonneg.2 (zero_le_one.trans (hγ z hz).le)),
      inv_mul_cancel₀ (zero_lt_one.trans (hγ z hz)).ne']
  · rw [List.getElem?_map, Option.map_eq_some_iff] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    obtain ⟨ψ, h0, hmono, hc, hmaps, hgerm⟩ := hlegs i a z hi hz
    have hz' := hγ z (List.mem_of_getElem? hz)
    have hr : 0 < (γ z)⁻¹ := inv_pos.2 (zero_lt_one.trans hz')
    have hin : MapsTo (fun t => (γ z)⁻¹ * t) (Icc (0 : ℝ) 1) (Icc 0 1) := fun t ht =>
      ⟨mul_nonneg hr.le ht.1, mul_le_one₀ (inv_le_one_of_one_le₀ hz'.le) ht.1 ht.2⟩
    refine ⟨fun t => ψ ((γ z)⁻¹ * t), by simp [h0],
      fun x hx y hy hxy => hmono (hin hx) (hin hy) (mul_lt_mul_of_pos_left hxy hr),
      hc.comp (by fun_prop) hin, hmaps.comp hin, fun t ht => ?_⟩
    rw [hgerm _ (hin ht), hcombo, hcombo, hpt, add_sub_cancel_left, smul_smul, mul_comm t]
  · obtain ⟨y, hy, hye⟩ := he
    obtain ⟨z, hz, w, hw, hwe⟩ := hedge e t ht ⟨y, hsub hy, hye⟩
    refine ⟨_, List.mem_map.2 ⟨z, hz, rfl⟩, y, ?_, hye⟩
    have hseg : segment ℝ squareCentre z ⊆ unitSquare :=
      isPiece_unitSquare.convex.segment_subset
        (openUnitSquare_subset (interior_unitSquare ▸ squareCentre_mem_interior))
        (isPiece_unitSquare.frontier_subset (hfr z hz))
    obtain rfl := hinj (hseg hw) (hsub hy) (hwe.trans hye.symm)
    rw [segment_eq_image'] at hw ⊢
    obtain ⟨u, hu, rfl⟩ := hw
    have hle := (mem_insetSquare_iff h₁.2 h₂.2).1 hy
    rw [add_sub_cancel_left, rectGauge_smul hu.1] at hle
    refine ⟨u * γ z, ⟨mul_nonneg hu.1 (zero_le_one.trans (hγ z hz).le), hle⟩, ?_⟩
    dsimp only
    rw [hpt, add_sub_cancel_left, smul_smul, mul_assoc,
      mul_inv_cancel₀ (zero_lt_one.trans (hγ z hz)).ne', mul_one]

/-- A graph that is radial near the sides misses the corners of an inset square that no ray
passes. -/
theorem IsRadial.corner_notMem {G : GraphData C S} {h : ℂ → S} {L : List (Leg C)} {η η₁ η₂ : ℝ}
    (hG : IsRadial G h L η) (h₁ : η₁ ∈ Ioo (0 : ℝ) (1 / 2)) (h₂ : η₂ ∈ Ioo (0 : ℝ) (1 / 2))
    (hη₁ : η₁ < η)
    (hcor : ∀ x ∈ L,
      |x.point.re - 1 / 2| * (1 / 2 - η₂) ≠ |x.point.im - 1 / 2| * (1 / 2 - η₁)) :
    ∀ x ∈ ({η₁, 1 - η₁} : Set ℝ), ∀ y ∈ ({η₂, 1 - η₂} : Set ℝ), h ⟨x, y⟩ ∉ G.support := by
  intro x hx y hy hmem
  have hsq : (⟨x, y⟩ : ℂ) ∈ unitSquare := by
    simp only [mem_insert_iff, mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have hlt : rimDist ⟨x, y⟩ < η := lt_of_le_of_lt (max_le h₁.1.le ?_) hη₁
  · obtain ⟨l, hl, hseg⟩ := hG.segment _ hsq hlt hmem
    rw [segment_symm, segment_eq_image'] at hseg
    obtain ⟨u, hu, e⟩ := hseg
    have ex := congrArg Complex.re e
    have ey := congrArg Complex.im e
    simp only [squareCentre, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      Complex.sub_re, Complex.sub_im, smul_eq_mul] at ex ey
    have hxa : u * |l.point.re - 1 / 2| = 1 / 2 - η₁ := by
      rw [← abs_of_nonneg hu.1, ← abs_mul, show u * (l.point.re - 1 / 2) = x - 1 / 2 by linarith]
      rcases hx with rfl | rfl
      · rw [abs_of_nonpos (by linarith [h₁.2])]; ring
      · rw [abs_of_nonneg (by linarith [h₁.2])]; ring
    have hya : u * |l.point.im - 1 / 2| = 1 / 2 - η₂ := by
      rw [← abs_of_nonneg hu.1, ← abs_mul, show u * (l.point.im - 1 / 2) = y - 1 / 2 by linarith]
      rcases hy with rfl | rfl
      · rw [abs_of_nonpos (by linarith [h₂.2])]; ring
      · rw [abs_of_nonneg (by linarith [h₂.2])]; ring
    refine hcor l hl ?_
    rw [← hxa, ← hya]
    ring
  · simp only [min_le_iff]
    rcases hx with rfl | rfl
    exacts [.inl (.inl le_rfl), .inl (.inr (by linarith))]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Small margins off finitely many numbers for which no ray passes a corner. -/
theorem exists_inset_margins (L : List (Leg C)) {B : Set ℝ} (hB : B.Finite) {ζ : ℝ}
    (hζ : 0 < ζ) (hζhalf : ζ ≤ 1 / 2) :
    ∃ η₁ ∈ Ioo (0 : ℝ) ζ, ∃ η₂ ∈ Ioo (0 : ℝ) ζ, η₁ ∉ B ∧ η₂ ∉ B ∧ ∀ x ∈ L,
      x.point ∈ frontier unitSquare →
        |x.point.re - 1 / 2| * (1 / 2 - η₂) ≠ |x.point.im - 1 / 2| * (1 / 2 - η₁) := by
  classical
  obtain ⟨η₁, hη₁, hη₁B⟩ := ((Ioo_infinite hζ).sdiff hB).nonempty
  obtain ⟨η₂, hη₂, hη₂B⟩ := ((Ioo_infinite hζ).sdiff (hB.union
    (L.toFinset.image fun x => 1 / 2 - |x.point.im - 1 / 2| * (1 / 2 - η₁) /
      |x.point.re - 1 / 2|).finite_toSet)).nonempty
  simp only [mem_union, not_or, Finset.mem_coe, Finset.mem_image, List.mem_toFinset, not_exists,
    not_and] at hη₂B
  refine ⟨η₁, hη₁, η₂, hη₂, hη₁B, hη₂B.1, fun x hx hxf e => ?_⟩
  have hpos : (0 : ℝ) < 1 / 2 - η₁ := by linarith [hη₁.2]
  rcases eq_or_ne |x.point.re - 1 / 2| 0 with h0 | h0
  · rw [h0, zero_mul, eq_comm, mul_eq_zero, or_iff_left hpos.ne', abs_eq_zero] at e
    rw [abs_eq_zero] at h0
    refine (mem_of_mem_frontier_unitSquare hxf).2 ?_
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · exact hη₂B.2 x hx (by rw [← e, mul_div_cancel_left₀ _ h0]; ring)

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}

omit [T2Space S] in
/-- A star about the centre is radial. -/
theorem IsRadial.of_isStar {G : GraphData C S} (hd : IsEmbeddedDisc σ univ h) {L : List (Leg C)}
    (hL : ∀ x ∈ L, x.point ∈ frontier unitSquare) {v : Fin G.numVertices}
    (hs : G.IsStar h unitSquare v squareCentre (L.map Leg.point)) {η : ℝ} (hη : η ≤ 1 / 2) :
    IsRadial G h L η := by
  obtain ⟨hm, -, hl, hv, hlegs, huniq, hedge⟩ := hs
  refine ⟨fun w y hy hw => ?_, fun y hy hyη hG => ?_, fun x hx y hy hyη => ?_⟩
  · obtain rfl := huniq w ⟨y, hy, hw.symm⟩
    obtain rfl := hd.injOn (interior_subset hm) hy (hv.symm.trans hw)
    exact hη.trans rimDist_squareCentre.ge
  · rcases hG with ⟨w, hw⟩ | hG
    · obtain rfl := huniq w ⟨y, hy, hw.symm⟩
      obtain rfl := hd.injOn (interior_subset hm) hy (hv.symm.trans hw)
      exact absurd rimDist_squareCentre.ge (hyη.trans_le hη).not_ge
    · obtain ⟨e, t, ht, hte⟩ := mem_iUnion.1 hG
      obtain ⟨z, hz, w, hw, hwe⟩ := hedge e t ht ⟨y, hy, hte.symm⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
      obtain rfl := hd.injOn (isPiece_unitSquare.convex.segment_subset (interior_subset hm)
        (isPiece_unitSquare.frontier_subset (hL x hx)) hw) hy (hwe.trans hte)
      exact ⟨x, hx, segment_symm ℝ squareCentre x.point ▸ hw⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨a, ha⟩ : ∃ a, (G.halfEdges v)[i]? = some a :=
      ⟨_, List.getElem?_eq_getElem (by rw [← hl, List.length_map]; exact hi)⟩
    obtain ⟨ψ, -, -, -, hmaps, hgerm⟩ := hlegs i a L[i].point ha (by simp [hi])
    rw [segment_symm, segment_eq_image'] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    obtain ⟨e, b⟩ := a
    refine Or.inr (mem_iUnion.2 ⟨e, cond b (ψ u) (1 - ψ u), ?_, ?_⟩)
    · cases b <;> simp only [cond_true, cond_false, mem_Icc, sub_nonneg, sub_le_self_iff]
      exacts [⟨(hmaps hu).2, (hmaps hu).1⟩, hmaps hu]
    · refine (hgerm u hu).trans (congrArg h ?_)
      dsimp only
      rw [Complex.real_smul]; push_cast; ring

variable [PivotalCategoryB C]

/-- **The value inside a radial collar.** -/
theorem exists_hasValue_inset (hC : IsUnitCentral C) (G : ColouredGraph C σ U)
    (hd : IsEmbeddedDisc σ univ h) (hU : MapsTo h unitSquare U) {L : List (Leg C)}
    {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData h unitSquare L c) {η : ℝ}
    (hG : IsRadial G.toGraphData h L η) :
    ∃ B : Set ℝ, B.Finite ∧ ∀ η₁ η₂ : ℝ, η₁ ∈ Ioo (0 : ℝ) (1 / 2) → η₂ ∈ Ioo (0 : ℝ) (1 / 2) →
      η₁ < η → η₂ < η → η₁ ∉ B → η₂ ∉ B →
      (∀ x ∈ L, |x.point.re - 1 / 2| * (1 / 2 - η₂) ≠ |x.point.im - 1 / 2| * (1 / 2 - η₁)) →
      HasValue G.toGraphData h (insetSquare η₁ η₂) (L.map (moveLeg (insetPoint η₁ η₂)))
        (c ≫ castLine (map_colour_moveLeg (insetPoint η₁ η₂) L).symm) := by
  have hdU : IsEmbeddedDisc σ U h := ⟨hd.isPLMap, hd.injOn, hU, hd.positive⟩
  have H := hasLegs_of_hasValue G hd hv isPiece_unitSquare
  obtain ⟨B, hB, hgen⟩ := exists_generic_rectangle (U₂ := U) hC G hd H
  refine ⟨B ∪ (fun b => 1 - b) '' B, hB.union (hB.image _), ?_⟩
  intro η₁ η₂ h₁ h₂ hη₁ hη₂ hb₁ hb₂ hcor
  simp only [mem_union, mem_image, not_or, not_exists, not_and] at hb₁ hb₂
  have hη : 0 < η := h₁.1.trans hη₁
  obtain ⟨η', hη'₁, hη'₂, hη'η, hη'⟩ : ∃ η', η₁ < η' ∧ η₂ < η' ∧ η' ≤ η ∧ η' ≤ 1 / 2 :=
    ⟨min η (1 / 2), lt_min hη₁ h₁.2, lt_min hη₂ h₂.2, min_le_left _ _, min_le_right _ _⟩
  have hη'0 : 0 < η' := h₁.1.trans hη'₁
  set R := insetSquare η₁ η₂ with hR
  have hQ : IsPiece R := ⟨isClosed_Icc.reProdIm isClosed_Icc,
    ((convex_Icc _ _).linear_preimage Complex.reLm).inter
      ((convex_Icc _ _).linear_preimage Complex.imLm), fun z ⟨⟨a, b⟩, c, d⟩ =>
        ⟨⟨by linarith [h₁.1], by linarith [h₁.1]⟩, by linarith [h₂.1], by linarith [h₂.1]⟩⟩
  have hinner : innerSquare η' ⊆ Ioo η₁ (1 - η₁) ×ℂ Ioo η₂ (1 - η₂) := fun z ⟨⟨a, b⟩, c, d⟩ =>
    ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨htr, htransfer⟩ := hgen η₁ (1 - η₁) η₂ (1 - η₂) hb₁.1
    (fun hm => hb₁.2 _ hm (by ring)) hb₂.1 (fun hm => hb₂.2 _ hm (by ring)) h₁.1
    (by linarith [h₁.2]) (by linarith [h₁.1]) h₂.1 (by linarith [h₂.2]) (by linarith [h₂.1])
    (hG.corner_notMem h₁ h₂ hη₁ hcor)
  -- a star with a given colour
  have hstar : ∀ d : 𝟙_ C ⟶ legsObj L, ∃ Γ : ColouredGraph C σ U,
      HasValue Γ.toGraphData h unitSquare L d ∧
      HasValue Γ.toGraphData h R (L.map (moveLeg (insetPoint η₁ η₂)))
        (d ≫ castLine (map_colour_moveLeg (insetPoint η₁ η₂) L).symm) ∧
      G.toGraphData.AgreeOutside Γ.toGraphData (h '' innerSquare η') := by
    intro d
    obtain ⟨Γ, v, E, hrep, ha, hs⟩ := exists_replacement G hdU isPiece_unitSquare
      (hasLegs_of_hasValue G hdU hv isPiece_unitSquare) squareCentre_mem_interior d
    obtain ⟨he, hcol⟩ := hrep.colour_new
    have hvΓ : HasValue Γ.toGraphData h unitSquare L d := hcol ▸ .vertex v squareCentre he hs
    have hin := IsStar.inset hd.injOn h₁ h₂ hs
    rw [List.map_map, show insetPoint η₁ η₂ ∘ Leg.point =
      Leg.point ∘ moveLeg (C := C) (insetPoint η₁ η₂) from rfl, ← List.map_map] at hin
    refine ⟨Γ, hvΓ, ?_, agreeOutside_innerSquare G Γ hd H
      (hasLegs_of_hasValue Γ hd hvΓ isPiece_unitSquare) hη'0 (hG.mono hη'η)
      (IsRadial.of_isStar hd H.mem_frontier hs hη') ha⟩
    rw [← hcol, castLine, castLine, Category.assoc, eqToHom_trans]
    exact HasValue.vertex v squareCentre
      (he.trans (map_colour_moveLeg (insetPoint η₁ η₂) L).symm) hin
  have hcompact := isCompact_innerSquare η'
  have hclosed := (hcompact.image_of_continuousOn
    ((continuousOn_disc hd).mono (innerSquare_subset hη'0.le))).isClosed
  -- the value of the graph in the rectangle, on the points of the rays
  obtain ⟨L₁, y₁, hy₁⟩ := exists_hasValue G hd hQ htr
  obtain ⟨Γ₀, -, hΓ₀, ha₀⟩ := hstar c
  have H' : HasLegs G.toGraphData h R (L.map (moveLeg (insetPoint η₁ η₂))) :=
    HasLegs.of_agreeOutside G hclosed ⟨ha₀.2, ha₀.1⟩ (by
      rw [disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
      obtain rfl := hd.injOn (innerSquare_subset hη'0.le hw) (hQ.subset (hQ.frontier_subset hz)) hwz
      exact hz.2 (interior_insetSquare η₁ η₂ ▸ hinner hw))
      (hasLegs_of_hasValue Γ₀ hd hΓ₀ hQ)
  obtain ⟨y, ht⟩ := exists_turned ((hasLegs_of_hasValue G hd hy₁ hQ).isRotated G
    ⟨squareCentre, by
      rw [interior_insetSquare]
      exact hinner ⟨⟨hη', show (1 / 2 : ℝ) ≤ _ by linarith⟩,
        hη', show (1 / 2 : ℝ) ≤ _ by linarith⟩⟩ H') y₁
  have hy : HasValue G.toGraphData h R _ y := ht.hasValue hy₁
  -- the star with this colour has the value of the graph
  let d : 𝟙_ C ⟶ legsObj L := y ≫ castLine (map_colour_moveLeg (insetPoint η₁ η₂) L)
  obtain ⟨Γ, hΓ, hΓR, haΓ⟩ := hstar d
  have cancel : ∀ {X Y : C} (a : 𝟙_ C ⟶ X) (e₁ : X = Y) (e₂ : Y = X),
      (a ≫ eqToHom e₁) ≫ eqToHom e₂ = a := fun a e₁ e₂ => by
    subst e₁
    simp
  have hyd : d ≫ castLine (map_colour_moveLeg (insetPoint η₁ η₂) L).symm = y := cancel y _ _
  rw [hyd] at hΓR
  have hc := htransfer Γ (innerSquare η') hcompact hinner haΓ
    (fun L' c' hc' => hasValue_transfer hC G hd hQ hy hΓR hc') L c hv
  rw [HasValue.eq hC Γ hd isPiece_unitSquare hc hΓ, hyd]
  exact hy

end BordismPresentation.StringNets
