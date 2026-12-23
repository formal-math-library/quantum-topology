/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.NeutralFilling
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Refinement
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.BoxGraphs
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Neutral
import Canon.Lemmas.ShortProofs.SurgeryHQFT.BoxCurves
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.LoopExample

/-!
# Refinements from graphs off the boxes of a filling

A graph whose boxes miss those of a filling gives a refinement of the filling: on the further
part the map is that of the filling, tracks exist as the target is path connected, the meridians
shrink in the boxes, and colours and morphisms are units.  Any colours of the enlarged graph in
the neutral component are those of a second colouring of the refinement.

## Main results

* `ShortProofs.SurgeryHQFT.exists_refinement_unionGraph`: the refinement by the union.
* `ShortProofs.SurgeryHQFT.exists_neutralDecoration`: second colourings from colours.
* `ShortProofs.SurgeryHQFT.exists_decorated_refinement`: both together.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open FurtherProofs.HQFTComparison (arcImage)
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

section Paths

variable {W : HQFT.Cobordism.{0} 2} {Γ₁ : RibbonGraph W} {Ω : Set W.W}

/-- A path along a curve off a larger set is one for the restricted map. -/
theorem liesAlong_restrict {Ω' : Set W.W} (g : C(↥Ωᶜ, X)) (g' : C(↥Ω'ᶜ, X))
    (hg : ∀ y h h', g' ⟨y, h⟩ = g ⟨y, h'⟩) {γ : ℝ → W.W} {a b : X} {p : Path a b}
    (hp : LiesAlong g γ p) (hγ : ∀ s : I, γ s ∈ Ω'ᶜ) : LiesAlong g' γ p := fun s => by
  obtain ⟨h, e⟩ := hp s
  exact ⟨hγ s, e.trans (hg _ _ _).symm⟩

variable (g : C(↥Ωᶜ, X)) (hoff : Disjoint (boxSet Γ₁) Ω)
include hoff

/-- The meridian in the box of an arc off a set is trivial in the map off that set. -/
theorem exists_meridian_null (a : Γ₁.Arc) (T : Path x (g ⟨Γ₁.arc a (1 / 2, 1, 1),
    disjoint_left.1 hoff (arc_mem_boxSet a
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩)⟩)) :
    ∃ (y : X) (p : Path _ y) (l : Path y y),
      LiesAlong g (fun s => Γ₁.arc a (1 / 2, 1 - s / 2, 1)) p ∧
      LiesAlong g (fun s => Γ₁.arc a (meridianLoop s)) l ∧
      FundamentalGroup.Concat.mk ((T.trans ((p.trans l).trans p.symm)).trans T.symm) = 1 := by
  have hmem : ∀ q ∈ box, Γ₁.arc a q ∈ Ωᶜ := fun q hq =>
    disjoint_left.1 hoff (arc_mem_boxSet a hq)
  have hhalf : ∀ s ∈ Icc (0 : ℝ) 1, ((1 / 2 : ℝ), 1 - s / 2, (1 : ℝ)) ∈ box := fun s hs =>
    ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by norm_num⟩
  have h0 := hmem _ (meridianLoop_mem_box 0)
  obtain ⟨p, hp⟩ := exists_liesAlong g (continuousOn_arc a)
    (γ := fun s => (1 / 2, 1 - s / 2, 1)) (by fun_prop)
    (a := g ⟨Γ₁.arc a (1 / 2, 1, 1), hmem _ ⟨⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩⟩)
    (b := g ⟨Γ₁.arc a (meridianLoop 0), h0⟩)
    (fun v hv => ⟨hhalf v hv, hmem _ (hhalf v hv)⟩)
    (fun _ => congrArg g (Subtype.ext (by simp)))
    fun _ => congrArg g (Subtype.ext (by norm_num [meridianLoop]))
  obtain ⟨l, hl⟩ := exists_liesAlong g (continuousOn_arc a) (γ := meridianLoop)
    (by unfold meridianLoop; fun_prop)
    (a := g ⟨Γ₁.arc a (meridianLoop 0), h0⟩) (b := g ⟨Γ₁.arc a (meridianLoop 0), h0⟩)
    (fun v _ => ⟨meridianLoop_mem_box v, hmem _ (meridianLoop_mem_box v)⟩) (fun _ => rfl)
    fun _ => congrArg g (Subtype.ext (by simp [meridianLoop]))
  refine ⟨_, p, l, hp, hl, concatMk_null ?_⟩
  refine homotopic_of_sweep g (continuousOn_arc a)
    (γ := fun q : ℝ × ℝ => (1 / 2 - (1 - q.1) * (Real.sin (2 * Real.pi * q.2) / 2), 1 / 2,
      (1 - q.1) * Real.cos (2 * Real.pi * q.2) + q.1))
    (by fun_prop) (fun u hu v _ => ?_) (fun t => ?_) (fun t => ?_) (fun t => ?_) fun t => ?_
  · have h1 := Real.sin_le_one (2 * Real.pi * v)
    have h2 := Real.neg_one_le_sin (2 * Real.pi * v)
    have h3 := Real.cos_le_one (2 * Real.pi * v)
    have h4 := Real.neg_one_le_cos (2 * Real.pi * v)
    have hb : ((1 / 2 - (1 - u) * (Real.sin (2 * Real.pi * v) / 2), 1 / 2,
        (1 - u) * Real.cos (2 * Real.pi * v) + u) : ℝ × ℝ × ℝ) ∈ box :=
      ⟨⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩, ⟨by norm_num, by norm_num⟩,
        by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
    exact ⟨hb, hmem _ hb⟩
  · obtain ⟨ht, e⟩ := hl t
    exact ⟨by simpa [meridianLoop] using ht,
      e.trans (congrArg g (Subtype.ext (by simp [meridianLoop])))⟩
  all_goals
    exact ⟨by simpa [meridianLoop] using h0,
      congrArg g (Subtype.ext (by simp [meridianLoop]))⟩

/-- The detour at an input in the boxes off a set. -/
theorem exists_input_path (c : Fin Γ₁.coupons) (i : Fin (Γ₁.size c)) :
    ∃ (h : Γ₁.coupon c (1 / 2, 1 / 2, 1) ∈ Ωᶜ) (h' : Γ₁.arc ⟨c, i⟩ (1 / 2, 1, 1) ∈ Ωᶜ)
      (p : Path (g ⟨_, h⟩) (g ⟨_, h'⟩)), LiesAlong g (fun s => Γ₁.coupon c
        ((1 - s) / 2 + s * portPlace (Γ₁.size c) i (1 / 2), (1 - s) / 2, 1)) p := by
  have hport := Γ₁.portPlace_mem ⟨c, i⟩
  have hbox : ∀ v ∈ Icc (0 : ℝ) 1,
      ((1 - v) / 2 + v * portPlace (Γ₁.size c) i (1 / 2), (1 - v) / 2, (1 : ℝ)) ∈ box :=
    fun v hv => ⟨⟨by nlinarith [hv.1, hv.2, hport.1], by nlinarith [hv.1, hv.2, hport.2]⟩,
      ⟨by linarith [hv.2], by linarith [hv.1]⟩, by norm_num⟩
  obtain ⟨δ, hδ, H⟩ := Γ₁.arc_start ⟨c, i⟩
  have e₁ := H (1 / 2) ⟨by norm_num, by norm_num⟩ 1 ⟨by norm_num, le_rfl⟩ 0 (by simpa using hδ)
  refine ⟨disjoint_left.1 hoff (coupon_mem_boxSet c
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩),
    disjoint_left.1 hoff (arc_mem_boxSet ⟨c, i⟩
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩), ?_⟩
  exact exists_liesAlong g (continuousOn_coupon c)
    (γ := fun s => ((1 - s) / 2 + s * portPlace (Γ₁.size c) i (1 / 2), (1 - s) / 2, 1))
    (by fun_prop) (fun v hv => ⟨hbox v hv, disjoint_left.1 hoff (coupon_mem_boxSet c (hbox v hv))⟩)
    (fun _ => congrArg g (Subtype.ext (by simp)))
    fun _ => congrArg g (Subtype.ext (by simpa using e₁))

/-- The detour at an output in the boxes off a set. -/
theorem exists_output_path (c : Fin Γ₁.coupons) (j : Fin (Γ₁.size c)) :
    ∃ (h : Γ₁.coupon c (1 / 2, 1 / 2, 1) ∈ Ωᶜ)
      (h' : Γ₁.arc (Γ₁.perm.symm ⟨c, j⟩) (1 / 2, 1, 1) ∈ Ωᶜ) (y : X)
      (p : Path (g ⟨_, h⟩) y) (q : Path y (g ⟨_, h'⟩)),
      LiesAlong g (fun s => Γ₁.coupon c
        ((1 - s) / 2 + s * portPlace (Γ₁.size c) j (1 / 2), (1 + s) / 2, 1)) p ∧
      LiesAlong g (fun s => Γ₁.arc (Γ₁.perm.symm ⟨c, j⟩) (1 / 2, s, 1)) q := by
  have hport := Γ₁.portPlace_mem ⟨c, j⟩
  have hbox : ∀ v ∈ Icc (0 : ℝ) 1,
      ((1 - v) / 2 + v * portPlace (Γ₁.size c) j (1 / 2), (1 + v) / 2, (1 : ℝ)) ∈ box :=
    fun v hv => ⟨⟨by nlinarith [hv.1, hv.2, hport.1], by nlinarith [hv.1, hv.2, hport.2]⟩,
      ⟨by linarith [hv.1], by linarith [hv.2]⟩, by norm_num⟩
  have hline : ∀ v ∈ Icc (0 : ℝ) 1, ((1 / 2 : ℝ), v, (1 : ℝ)) ∈ box := fun v hv =>
    ⟨⟨by norm_num, by norm_num⟩, hv, by norm_num⟩
  obtain ⟨δ, hδ, H⟩ := Γ₁.arc_end (Γ₁.perm.symm ⟨c, j⟩)
  have e₁ := H (1 / 2) ⟨by norm_num, by norm_num⟩ 1 ⟨by norm_num, le_rfl⟩ 0 (by simpa using hδ)
  rw [Equiv.apply_symm_apply, mul_zero, add_zero] at e₁
  have hy : Γ₁.arc (Γ₁.perm.symm ⟨c, j⟩) (1 / 2, 0, 1) ∈ Ωᶜ :=
    disjoint_left.1 hoff (arc_mem_boxSet _ (hline 0 ⟨le_rfl, zero_le_one⟩))
  refine ⟨disjoint_left.1 hoff (coupon_mem_boxSet c
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩),
    disjoint_left.1 hoff (arc_mem_boxSet _ (hline 1 ⟨zero_le_one, le_rfl⟩)), g ⟨_, hy⟩, ?_⟩
  obtain ⟨p, hp⟩ := exists_liesAlong g (continuousOn_coupon c)
    (γ := fun s => ((1 - s) / 2 + s * portPlace (Γ₁.size c) j (1 / 2), (1 + s) / 2, 1))
    (by fun_prop) (fun v hv => ⟨hbox v hv, disjoint_left.1 hoff (coupon_mem_boxSet c (hbox v hv))⟩)
    (a := g ⟨Γ₁.coupon c (1 / 2, 1 / 2, 1), disjoint_left.1 hoff (coupon_mem_boxSet c
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩)⟩)
    (b := g ⟨_, hy⟩) (fun _ => congrArg g (Subtype.ext (by simp)))
    fun _ => congrArg g (Subtype.ext (e₁.trans (congrArg (Γ₁.coupon c) (by norm_num))))
  obtain ⟨q, hq⟩ := exists_liesAlong g (continuousOn_arc (Γ₁.perm.symm ⟨c, j⟩))
    (γ := fun s => (1 / 2, s, 1)) (by fun_prop)
    (fun v hv => ⟨hline v hv, disjoint_left.1 hoff (arc_mem_boxSet _ (hline v hv))⟩)
    (a := g ⟨_, hy⟩) (b := g ⟨Γ₁.arc (Γ₁.perm.symm ⟨c, j⟩) (1 / 2, 1, 1),
      disjoint_left.1 hoff (arc_mem_boxSet _ (hline 1 ⟨zero_le_one, le_rfl⟩))⟩)
    (fun _ => rfl) fun _ => rfl
  exact ⟨p, q, hp, hq⟩

end Paths

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G}

/-- **A graph off the boxes of a filling gives a refinement by the union.** -/
theorem exists_refinement_unionGraph [PathConnectedSpace X] (P : Filling S φ)
    {Γ₁ : RibbonGraph P.bare.toCobordism} (h : Disjoint (boxSet P.graph) (boxSet Γ₁)) :
    ∃ ρ : Refinement P, ρ.graph = unionGraph P.graph Γ₁ h := by
  classical
  let Γ := unionGraph P.graph Γ₁ h
  let e : Γ.Arc ≃ P.graph.Arc ⊕ Γ₁.Arc := unionArcs P.graph Γ₁
  let f : Fin Γ.coupons ≃ Fin P.graph.coupons ⊕ Fin Γ₁.coupons := finSumFinEquiv.symm
  let cp : Fin P.graph.coupons ⊕ Fin Γ₁.coupons → ℝ × ℝ × ℝ → P.bare.W :=
    Sum.elim P.graph.coupon Γ₁.coupon
  let ar : P.graph.Arc ⊕ Γ₁.Arc → ℝ × ℝ × ℝ → P.bare.W := Sum.elim P.graph.arc Γ₁.arc
  have hsupp : Γ.support = P.graph.support ∪ Γ₁.support := by
    ext y
    simp only [RibbonGraph.support, mem_union, mem_iUnion]
    show ((∃ c, y ∈ cp (f c) '' _) ∨ ∃ a, y ∈ ar (e a) '' _) ↔ _
    rw [f.surjective.exists (p := fun s => y ∈ cp s '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0})) |>.symm,
      e.surjective.exists (p := fun a => y ∈ ar a '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0})) |>.symm]
    simp only [cp, ar, Sum.exists, Sum.elim_inl, Sum.elim_inr]
    tauto
  have hout : ∀ {y : P.bare.W}, y ∈ Γ.supportᶜ → y ∈ P.graph.supportᶜ := fun hy hy' =>
    hy (hsupp ▸ Or.inl hy')
  let g : C(↥Γ.supportᶜ, X) :=
    P.map.comp ⟨fun p => ⟨p.1, hout p.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hmap : ∀ p ∈ P.bare.base₁.basepoints, ∀ hp : P.bare.incl₁ p ∈ Γ.supportᶜ,
      g ⟨P.bare.incl₁ p, hp⟩ = x := fun p hp hp' => P.map_basepoint p hp (hout hp')
  have hoff : Disjoint (boxSet Γ₁) P.graph.support := h.symm.mono_right support_subset_boxSet
  have hold : ∀ {y}, y ∈ boxSet P.graph → y ∈ P.graph.supportᶜ → y ∈ Γ.supportᶜ := fun hy hy' hs => by
    rw [hsupp] at hs
    exact hs.elim hy' fun h₁ => disjoint_left.1 h hy (support_subset_boxSet h₁)
  have hI : ∀ s : I, (0 : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 1 := fun s => s.2
  have hhalf : ∀ s : I, ((1 / 2 : ℝ), 1 - (s : ℝ) / 2, (1 : ℝ)) ∈ box := fun s =>
    ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [hI s], by linarith [hI s]⟩, by norm_num⟩
  have hline : ∀ s : I, ((1 / 2 : ℝ), (s : ℝ), (1 : ℝ)) ∈ box := fun s =>
    ⟨⟨by norm_num, by norm_num⟩, s.2, by norm_num⟩
  have hleg : ∀ {n : ℕ} (i : Fin n) (s : I) (y : ℝ), y ∈ Icc (0 : ℝ) 1 →
      ((1 - (s : ℝ)) / 2 + s * portPlace n i (1 / 2), y, (1 : ℝ)) ∈ box := by
    intro n i s y hy
    obtain ⟨h₀, h₁⟩ := portPlace_mem_unit i (s := 1 / 2) ⟨by norm_num, by norm_num⟩
    obtain ⟨s₀, s₁⟩ := hI s
    refine ⟨⟨?_, ?_⟩, hy, by norm_num⟩ <;> nlinarith
  -- tracks
  have hbc : ∀ s, cp s (1 / 2, 1 / 2, 1) ∈ P.graph.supportᶜ := by
    rintro (c | c)
    exacts [(P.graph.couponBase c).2, disjoint_left.1 hoff (coupon_mem_boxSet c
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩)]
  have hba : ∀ b, ar b (1 / 2, 1, 1) ∈ P.graph.supportᶜ := by
    rintro (b | b)
    exacts [(P.graph.arcBase b).2, disjoint_left.1 hoff (arc_mem_boxSet b
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩)]
  let T : ∀ b, Path x (P.map ⟨ar b (1 / 2, 1, 1), hba b⟩) := fun
    | .inl b => P.colouring.arcTrack b
    | .inr _ => PathConnectedSpace.somePath _ _
  let U : ∀ s, Path x (P.map ⟨cp s (1 / 2, 1 / 2, 1), hbc s⟩) := fun
    | .inl c => P.colouring.couponTrack c
    | .inr _ => PathConnectedSpace.somePath _ _
  -- the elements
  choose hpc hpa p₁ hp₁ using fun a : Γ₁.Arc => exists_input_path P.map hoff a.1 a.2
  choose hqc hqa y₂ p₂ q₂ hp₂ hq₂ using fun a : Γ₁.Arc => exists_output_path P.map hoff a.1 a.2
  let E₁ : Γ₁.Arc → G := fun a =>
    φ (FundamentalGroup.Concat.mk (((U (.inr a.1)).trans (p₁ a)).trans (T (.inr a)).symm))
  let E₂ : Γ₁.Arc → G := fun a =>
    φ (FundamentalGroup.Concat.mk (((U (.inr a.1)).trans ((p₂ a).trans (q₂ a))).trans
      (T (.inr (Γ₁.perm.symm a))).symm))
  let dg : P.graph.Arc ⊕ Γ₁.Arc → G := Sum.elim P.colouring.degree fun _ => 1
  let col : P.graph.Arc ⊕ Γ₁.Arc → C := Sum.elim P.colouring.colour fun _ => 𝟙_ C
  let inE : P.graph.Arc ⊕ Γ₁.Arc → G :=
    Sum.elim (fun b => P.colouring.inElem b.1 b.2) E₁
  let outE : P.graph.Arc ⊕ Γ₁.Arc → G :=
    Sum.elim (fun b => P.colouring.outElem b.1 b.2) E₂
  have hD : ∀ b, ∃ (y : X) (p : Path (P.map ⟨ar b (1 / 2, 1, 1), hba b⟩) y) (l : Path y y),
      LiesAlong g (fun s => ar b (1 / 2, 1 - s / 2, 1)) p ∧
      LiesAlong g (fun s => ar b (meridianLoop s)) l ∧
      φ (FundamentalGroup.Concat.mk (((T b).trans ((p.trans l).trans p.symm)).trans (T b).symm)) =
        dg b := by
    rintro (b | b)
    · obtain ⟨y, p, l, hp, hl, hd⟩ := P.colouring.degree_eq b
      exact ⟨y, p, l, liesAlong_restrict P.map g (fun _ _ _ => rfl) hp fun s =>
          hold (arc_mem_boxSet b (hhalf s)) (hp s).1,
        liesAlong_restrict P.map g (fun _ _ _ => rfl) hl fun s =>
          hold (arc_mem_boxSet b (meridianLoop_mem_box s)) (hl s).1, hd⟩
    · obtain ⟨y, p, l, hp, hl, hd⟩ := exists_meridian_null P.map hoff b (T (.inr b))
      refine ⟨y, p, l, liesAlong_restrict P.map g (fun _ _ _ => rfl) hp fun s hs => ?_,
        liesAlong_restrict P.map g (fun _ _ _ => rfl) hl fun s hs => ?_,
        (congrArg φ hd).trans (map_one φ)⟩ <;> rw [hsupp] at hs
      · exact hs.elim (hp s).1 (Γ₁.arc_notMem b (hhalf s) one_ne_zero)
      · exact hs.elim (hl s).1 (arc_meridianLoop_notMem Γ₁ b s)
  let D : ((s : _) × Fin (unionSize P.graph Γ₁ s)) ≃ P.graph.Arc ⊕ Γ₁.Arc :=
    Equiv.sumSigmaDistrib fun s => Fin (unionSize P.graph Γ₁ s)
  have hIn : ∀ s (i : Fin (unionSize P.graph Γ₁ s)),
      ∃ p : Path (P.map ⟨cp s (1 / 2, 1 / 2, 1), hbc s⟩)
          (P.map ⟨ar (D ⟨s, i⟩) (1 / 2, 1, 1), hba _⟩),
        LiesAlong g (fun t => cp s ((1 - t) / 2 + t * portPlace (unionSize P.graph Γ₁ s) i (1 / 2),
          (1 - t) / 2, 1)) p ∧
        φ (FundamentalGroup.Concat.mk (((U s).trans p).trans (T (D ⟨s, i⟩)).symm)) =
          inE (D ⟨s, i⟩) := by
    rintro (c | c) i
    · obtain ⟨p, hp, he⟩ := P.colouring.inElem_eq c i
      exact ⟨p, liesAlong_restrict P.map g (fun _ _ _ => rfl) hp fun t => hold (coupon_mem_boxSet c
        (hleg i t _ ⟨by linarith [hI t], by linarith [hI t]⟩)) (hp t).1, he⟩
    · refine ⟨p₁ ⟨c, i⟩, liesAlong_restrict P.map g (fun _ _ _ => rfl) (hp₁ ⟨c, i⟩)
        fun t ht => ?_, rfl⟩
      rw [hsupp] at ht
      exact ht.elim (hp₁ ⟨c, i⟩ t).1 (Γ₁.coupon_notMem c
        (hleg i t _ ⟨by linarith [hI t], by linarith [hI t]⟩) one_ne_zero)
  have hOut : ∀ s (j : Fin (unionSize P.graph Γ₁ s)) b,
      b = (P.graph.perm.sumCongr Γ₁.perm).symm (D ⟨s, j⟩) →
      ∃ (y : X) (p : Path (P.map ⟨cp s (1 / 2, 1 / 2, 1), hbc s⟩) y)
        (q : Path y (P.map ⟨ar b (1 / 2, 1, 1), hba b⟩)),
        LiesAlong g (fun t => cp s ((1 - t) / 2 + t * portPlace (unionSize P.graph Γ₁ s) j (1 / 2),
          (1 + t) / 2, 1)) p ∧
        LiesAlong g (fun t => ar b (1 / 2, t, 1)) q ∧
        φ (FundamentalGroup.Concat.mk (((U s).trans (p.trans q)).trans (T b).symm)) =
          outE (D ⟨s, j⟩) := by
    rintro (c | c) j b rfl
    · obtain ⟨y, p, q, hp, hq, he⟩ := P.colouring.outElem_eq c j
      exact ⟨y, p, q, liesAlong_restrict P.map g (fun _ _ _ => rfl) hp fun t =>
          hold (coupon_mem_boxSet c (hleg j t _ ⟨by linarith [hI t], by linarith [hI t]⟩)) (hp t).1,
        liesAlong_restrict P.map g (fun _ _ _ => rfl) hq fun t =>
          hold (arc_mem_boxSet _ (hline t)) (hq t).1, he⟩
    · refine ⟨_, p₂ ⟨c, j⟩, q₂ ⟨c, j⟩, liesAlong_restrict P.map g (fun _ _ _ => rfl) (hp₂ ⟨c, j⟩)
        fun t ht => ?_, liesAlong_restrict P.map g (fun _ _ _ => rfl) (hq₂ ⟨c, j⟩)
          fun t ht => ?_, rfl⟩ <;> rw [hsupp] at ht
      · exact ht.elim (hp₂ ⟨c, j⟩ t).1 (Γ₁.coupon_notMem c
          (hleg j t _ ⟨by linarith [hI t], by linarith [hI t]⟩) one_ne_zero)
      · exact ht.elim (hq₂ ⟨c, j⟩ t).1 (Γ₁.arc_notMem _ (hline t) one_ne_zero)
  have hperm : ∀ a, e (Γ.perm.symm a) = (P.graph.perm.sumCongr Γ₁.perm).symm (e a) := fun a => by
    rw [← Equiv.apply_eq_iff_eq (P.graph.perm.sumCongr Γ₁.perm), Equiv.apply_symm_apply]
    have key : ∀ b, e (Γ.perm b) = (P.graph.perm.sumCongr Γ₁.perm) (e b) := fun b => by
      show D ((Equiv.sigmaCongrLeft _) ((Equiv.sigmaCongrLeft _).symm (D.symm _))) = _
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    rw [← key, Equiv.apply_symm_apply]
  let V : Γ.Arc → C := fun a => col (e a)
  -- the image of the graph of the filling
  let κ : Fin P.graph.coupons → Fin Γ.coupons := fun d => f.symm (.inl d)
  have hκ : ∀ d, f (κ d) = .inl d := fun d => f.apply_symm_apply _
  have hsize : ∀ d, P.graph.size d = Γ.size (κ d) := fun d =>
    (congrArg (unionSize P.graph Γ₁) (hκ d)).symm
  have hD' : ∀ d s, s = Sum.inl d → ∀ (i : Fin (unionSize P.graph Γ₁ s))
      (i' : Fin (P.graph.size d)), (i : ℕ) = i' → D ⟨s, i⟩ = .inl ⟨d, i'⟩ := by
    rintro d _ rfl i i' hi
    obtain rfl : i = i' := Fin.ext hi
    rfl
  have he : ∀ a : P.graph.Arc,
      e ⟨κ a.1, Fin.cast (hsize a.1) a.2⟩ = .inl a := fun a =>
    hD' a.1 _ (hκ a.1) _ a.2 rfl
  have hperm' : ∀ a : P.graph.Arc, Γ.perm ⟨κ a.1, Fin.cast (hsize a.1) a.2⟩ =
      ⟨κ (P.graph.perm a).1, Fin.cast (hsize _) (P.graph.perm a).2⟩ := fun a => by
    rw [← Equiv.eq_symm_apply]
    refine e.injective ?_
    rw [hperm, he, he]
    simp
  let inp : Fin Γ.coupons → List (G × Γ.Arc) := fun c =>
    List.ofFn fun i : Fin (Γ.size c) => (inE (e ⟨c, i⟩), (⟨c, i⟩ : Γ.Arc))
  let outp : Fin Γ.coupons → List (G × Γ.Arc) := fun c =>
    List.ofFn fun j : Fin (Γ.size c) => (outE (e ⟨c, j⟩), Γ.perm.symm ⟨c, j⟩)
  let ι : P.graph.Arc → Γ.Arc := fun a => ⟨κ a.1, Fin.cast (hsize a.1) a.2⟩
  have hV : (fun a => V (ι a)) = P.colouring.colour := funext fun a => congrArg col (he a)
  have hrowIn : ∀ d, rowObj S V (inp (κ d)) =
      rowObj S P.colouring.colour (P.colouring.inputs d) := fun d => by
    rw [← hV, ← rowObj_map S V ι]
    refine congrArg (rowObj S V) ?_
    simp only [inp, Colouring.inputs, List.map_ofFn]
    rw [List.ofFn_congr (hsize d).symm]
    refine congrArg List.ofFn (funext fun i => Prod.ext ?_ rfl)
    exact congrArg inE (he ⟨d, i⟩)
  have hrowOut : ∀ d, rowObj S V (outp (κ d)) =
      rowObj S P.colouring.colour (P.colouring.outputs d) := fun d => by
    rw [← hV, ← rowObj_map S V ι]
    refine congrArg (rowObj S V) ?_
    simp only [outp, Colouring.outputs, List.map_ofFn]
    rw [List.ofFn_congr (hsize d).symm]
    refine congrArg List.ofFn (funext fun i => Prod.ext ?_ ?_)
    · exact congrArg outE (he ⟨d, i⟩)
    · refine e.injective ((hperm _).trans ?_)
      show _ = e (ι _)
      rw [he, show e ⟨κ d, Fin.cast (hsize d) i⟩ = _ from he ⟨d, i⟩]
      rfl
  have hnew : ∀ c ∉ range κ, ∀ i : Fin (Γ.size c), ∃ b, e ⟨c, i⟩ = .inr b := by
    intro c hc i
    rcases hb : e ⟨c, i⟩ with b | b
    · refine absurd ⟨b.1, ?_⟩ hc
      exact congrArg Sigma.fst (e.injective ((he b).trans hb.symm))
    · exact ⟨b, rfl⟩
  have hunitIn : ∀ c ∉ range κ, ∀ a ∈ inp c, V a.2 = 𝟙_ C := by
    intro c hc a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    obtain ⟨b, hb⟩ := hnew c hc i
    exact congrArg col hb
  have hunitOut : ∀ c ∉ range κ, ∀ a ∈ outp c, V a.2 = 𝟙_ C := by
    intro c hc a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    obtain ⟨b, hb⟩ := hnew c hc i
    show col (e (Γ.perm.symm _)) = _
    rw [hperm, hb]
    rfl
  let hom : ∀ c, rowObj S V (inp c) ⟶ rowObj S V (outp c) := fun c =>
    if hc : c ∈ range κ then
      eqToHom ((congrArg (fun c => rowObj S V (inp c)) hc.choose_spec.symm).trans
          (hrowIn hc.choose)) ≫ P.colouring.hom hc.choose ≫
        eqToHom ((hrowOut hc.choose).symm.trans
          (congrArg (fun c => rowObj S V (outp c)) hc.choose_spec))
    else (rowUnitIso S V _ (hunitIn c hc)).hom ≫ (rowUnitIso S V _ (hunitOut c hc)).inv
  let u : Colouring S φ Γ g :=
    { arcTrack := fun a => T (e a)
      couponTrack := fun c => U (f c)
      degree := fun a => dg (e a)
      degree_eq := fun a => hD (e a)
      colour := V
      colour_mem := fun a => by
        show S.grading.component (dg (e a)) (col (e a))
        rcases e a with b | b
        exacts [P.colouring.colour_mem b, S.grading.unit_mem]
      inElem := fun c i => inE (e ⟨c, i⟩)
      inElem_eq := fun c i => hIn (f c) i
      outElem := fun c j => outE (e ⟨c, j⟩)
      outElem_eq := fun c j => hOut (f c) j _ (hperm ⟨c, j⟩)
      hom := hom }
  have hinj : Function.Injective κ := fun d d' hd =>
    Sum.inl_injective (f.symm.injective hd)
  have hhom : ∀ d, ∃ h h', hom (κ d) = eqToHom h ≫ P.colouring.hom d ≫ eqToHom h' := by
    intro d
    refine ⟨hrowIn d, (hrowOut d).symm, ?_⟩
    have hd : κ d ∈ range κ := mem_range_self d
    have key : ∀ (d₀ : Fin P.graph.coupons), d₀ = d → ∀ hi ho,
        eqToHom hi ≫ P.colouring.hom d₀ ≫ eqToHom ho =
          eqToHom (hrowIn d) ≫ P.colouring.hom d ≫ eqToHom (hrowOut d).symm := by
      rintro _ rfl _ _
      rfl
    exact (dif_pos hd).trans (key _ (hinj hd.choose_spec) _ _)
  refine ⟨⟨Γ, g, hmap, u,
    { index := κ
      index_injective := hinj
      size_eq := hsize
      perm_eq := hperm'
      coupon_eq := fun d p _ => congrFun (congrArg cp (hκ d)) p
      arc_eq := fun a p _ => congrArg (fun b => ar b p) (he a)
      map_eq := fun _ _ _ => rfl
      arcTrack_eq := fun a s => congrArg (fun b => T b s) (he a)
      couponTrack_eq := fun d s => congrArg (fun b => U b s) (hκ d)
      colour_eq := fun a => congrArg col (he a)
      hom_eq := hhom }, fun a ha => ?_, fun c hc => ?_⟩, rfl⟩
  · obtain ⟨b, hb⟩ := hnew a.1 ha a.2
    exact congrArg dg hb
  · exact ⟨hunitIn c hc, hunitOut c hc, dif_neg hc⟩

section Decoration

variable [MonoidalPreadditive C]

omit [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] in
/-- A morphism between equal rows, conjugated and conjugated back. -/
theorem exists_homMk_conj (P' : ObjectProperty C) {a b : P'.FullSubcategory} {a' b' : C}
    (ha : a.obj = a') (hb : b.obj = b') (m : a ⟶ b) :
    ∃ n : a' ⟶ b', (ObjectProperty.homMk (eqToHom ha ≫ n ≫ eqToHom hb.symm) : a ⟶ b) = m :=
  ⟨eqToHom ha.symm ≫ m.hom ≫ eqToHom hb, ObjectProperty.hom_ext _ (by simp)⟩

omit [Field k] [TopologicalSpace X] [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] in
/-- Conjugating back by isomorphisms and equalities. -/
theorem conj_iso_cancel {A : Type*} [Category A] {a a' b c c' b' : A} (h : a = a') (d : a' ≅ b)
    (h' : c' = c) (e : c' ≅ b') (m : a ⟶ c) :
    eqToHom h ≫ d.hom ≫ (d.inv ≫ eqToHom h.symm ≫ m ≫ eqToHom h'.symm ≫ e.hom) ≫ e.inv ≫
      eqToHom h' = m := by
  subst h h'
  simp

/-- **Colours in the neutral component are those of a second colouring.** -/
theorem exists_neutralDecoration (Q : Filling S φ) (γ : GraphColours Q.graph (RevNeutral S)) :
    letI := DefectTQFT.GModular.neutralBraided S
    ∃ A : NeutralDecoration Q, fillingColours (neutralFilling Q A) = γ := by
  let A₀ : NeutralDecoration Q :=
    ⟨fun a => (γ.colour a).obj, fun a => (γ.colour a).property, fun _ => 0⟩
  let _ : BraidedCategory (S.grading.component 1).FullSubcategory :=
    DefectTQFT.GModular.neutralBraided S
  let din : ∀ c, _ ≅ _ := fun c => rowIso k (revColour Q A₀)
    (List.ofFn fun i => (PUnit.unit.{1}, (⟨c, i⟩ : Q.graph.Arc)))
  let dout : ∀ c, _ ≅ _ := fun c => rowIso k (revColour Q A₀)
    (List.ofFn fun j => (PUnit.unit.{1}, Q.graph.perm.symm ⟨c, j⟩))
  have hin : ∀ c : Fin Q.graph.coupons, RibbonGraphB.tensorList (List.ofFn fun i => γ.colour ⟨c, i⟩) =
      RibbonGraphB.tensorList ((List.ofFn fun i => (PUnit.unit.{1}, (⟨c, i⟩ : Q.graph.Arc))).map
        fun p => revColour Q A₀ p.2) := fun c =>
    congrArg RibbonGraphB.tensorList (by rw [List.map_ofFn]; rfl)
  have hout : ∀ c : Fin Q.graph.coupons, RibbonGraphB.tensorList ((List.ofFn fun j =>
      (PUnit.unit.{1}, Q.graph.perm.symm ⟨c, j⟩)).map fun p => revColour Q A₀ p.2) =
        RibbonGraphB.tensorList (List.ofFn fun j => γ.colour (Q.graph.perm.symm ⟨c, j⟩)) := fun c =>
    congrArg RibbonGraphB.tensorList (by rw [List.map_ofFn]; rfl)
  choose n hn using fun c => exists_homMk_conj (S.grading.component 1)
    (rowObj_inputs_obj Q A₀ c) (rowObj_outputs_obj Q A₀ c)
    ((din c).inv ≫ eqToHom (hin c).symm ≫ γ.hom c ≫ eqToHom (hout c).symm ≫ (dout c).hom)
  refine ⟨⟨A₀.colour, A₀.colour_mem, n⟩, ?_⟩
  obtain ⟨colour, hom⟩ := γ
  refine congrArg (GraphColours.mk colour) (funext fun c => ?_)
  show eqToHom (hin c) ≫ (din c).hom ≫ _ ≫ (dout c).inv ≫ eqToHom (hout c) = _
  refine (congrArg (fun m => eqToHom (hin c) ≫ (din c).hom ≫ m ≫ (dout c).inv ≫ eqToHom (hout c))
    (hn c)).trans ?_
  exact conj_iso_cancel (hin c) (din c) (hout c) (dout c) (hom c)

/-- **A coloured graph off the boxes of a filling is the new part of a decorated refinement.** -/
theorem exists_decorated_refinement [PathConnectedSpace X] (P : Filling S φ)
    {Γ₁ : RibbonGraph P.bare.toCobordism} (h : Disjoint (boxSet P.graph) (boxSet Γ₁))
    (γ₀ : GraphColours P.graph (RevNeutral S)) (γ₁ : GraphColours Γ₁ (RevNeutral S)) :
    letI := DefectTQFT.GModular.neutralBraided S
    ∃ (ρ : Refinement P) (A : NeutralDecoration ρ.toFilling),
      (fillingColours (neutralFilling ρ.toFilling A)).figure = γ₀.figure ⊔ γ₁.figure := by
  obtain ⟨ρ, hρ⟩ := exists_refinement_unionGraph P h
  obtain ⟨γ, hγ⟩ : ∃ γ : GraphColours ρ.graph (RevNeutral S),
      γ.figure = γ₀.figure ⊔ γ₁.figure := by
    rw [hρ]
    exact exists_colours_unionGraph h γ₀ γ₁
  obtain ⟨A, hA⟩ := exists_neutralDecoration ρ.toFilling γ
  exact ⟨ρ, A, (congrArg GraphColours.figure hA).trans hγ⟩

end Decoration

end ShortProofs.SurgeryHQFT

end
