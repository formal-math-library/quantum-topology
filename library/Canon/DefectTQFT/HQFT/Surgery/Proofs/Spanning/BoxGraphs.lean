/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Ribbons
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Coloured graphs of thickened pieces: images, thinner boxes, unions

The figure of a coloured ribbon graph of thickened pieces is carried by an orientation preserving
embedding of a neighbourhood of the boxes, does not change when the boxes are made thinner, and
two graphs with disjoint boxes together have the union of the two figures.

## Main definitions

* `ShortProofs.SurgeryHQFT.boxSet`: the points of the boxes of a graph.
* `ShortProofs.SurgeryHQFT.unionGraph`: two graphs with disjoint boxes as one.

## Main results

* `ShortProofs.SurgeryHQFT.exists_map_boxes`: the image graph.
* `ShortProofs.SurgeryHQFT.exists_narrow`: boxes inside a given neighbourhood of the graph.
* `ShortProofs.SurgeryHQFT.exists_union_boxes`: the union, of `unionGraph`.
-/

open Set Filter CategoryTheory MonoidalCategory FieldTheoryResults.SurgeryHQFT RibbonGraphB DGGPR
open DefectTQFT HQFT
open scoped Manifold ContDiff Topology

noncomputable section

universe v'' v' v u

namespace ShortProofs.SurgeryHQFT

/-- The points of the boxes of a ribbon graph. -/
def boxSet {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) : Set W.W :=
  (⋃ c, Γ.coupon c '' box) ∪ ⋃ a, Γ.arc a '' box

section Boxes

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

/-- The box of a coupon is among the boxes. -/
theorem coupon_mem_boxSet (c : Fin Γ.coupons) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    Γ.coupon c p ∈ boxSet Γ :=
  Or.inl (mem_iUnion.2 ⟨c, p, hp, rfl⟩)

/-- The box of an arc is among the boxes. -/
theorem arc_mem_boxSet (a : Γ.Arc) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) : Γ.arc a p ∈ boxSet Γ :=
  Or.inr (mem_iUnion.2 ⟨a, p, hp, rfl⟩)

/-- The points of a graph are in its boxes. -/
theorem support_subset_boxSet : Γ.support ⊆ boxSet Γ := by
  rintro y (hy | hy) <;> simp only [mem_iUnion, mem_image] at hy <;>
    obtain ⟨i, ⟨s, t, z⟩, ⟨hs, ht, rfl : z = 0⟩, rfl⟩ := hy
  · exact coupon_mem_boxSet i ⟨hs, ht, by norm_num⟩
  · obtain rfl : s = 1 / 2 := hs
    exact arc_mem_boxSet i ⟨⟨by norm_num, by norm_num⟩, ht, by norm_num⟩

end Boxes

/-- The place of a port is on the base. -/
theorem portPlace_mem_unit {n : ℕ} (i : Fin n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    portPlace n i s ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h₀, h₁⟩ := hs
  have h : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have h' : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

section Map

variable {X : Type v'} [TopologicalSpace X] {x : X} {V : XCobordism.{0} X x 2}
  {Y : Type v''} [TopologicalSpace Y] {y : Y} {V' : XCobordism.{0} Y y 2}
  {A : Type u} [Category.{v} A] [MonoidalCategory A]

/-- An orientation preserving map smooth and injective near the box carries a box embedding to
one. -/
theorem IsBoxEmbedding.comp {e : ℝ × ℝ × ℝ → V.W} (he : IsBoxEmbedding V.toCobordism e)
    {j : V.W → V'.W} {U : Set V.W} (hU : IsOpen U) (heU : e '' box ⊆ U)
    (hj : ContMDiffOn (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j U) (hinj : InjOn j U)
    (hpres : ∀ z ∈ U, (𝓡∂ (2 + 1)).IsInteriorPoint z →
      V.orientation.toOrientation.PreservesAt V'.orientation.toOrientation j z) :
    IsBoxEmbedding V'.toCobordism (j ∘ e) := by
  obtain ⟨O, hO, hbox, hsm, hi, hm, ho⟩ := he
  refine ⟨O ∩ e ⁻¹' U, hsm.continuousOn.isOpen_inter_preimage hO hU,
    fun p hp => ⟨hbox hp, heU ⟨p, hp, rfl⟩⟩, hj.comp (hsm.mono inter_subset_left)
      fun p hp => hp.2, hinj.comp (hi.mono inter_subset_left) fun p hp => hp.2, fun p hp => ?_,
    fun p hp => ?_⟩
  · obtain ⟨L, hL, -⟩ := hpres _ hp.2 (hm hp.1)
    refine MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv (f := j) (x := e p)
      ((hj.contMDiffAt (hU.mem_nhds hp.2)).mdifferentiableAt (by simp)) (fun w => ?_) (hm hp.1)
    obtain ⟨v, rfl⟩ := L.surjective w
    exact ⟨v, (hL v).symm⟩
  · exact (hpres _ hp.2 (hm hp.1)).comp (ho p hp.1)
      ((hj.contMDiffAt (hU.mem_nhds hp.2)).mdifferentiableAt (by simp))
      ((hsm.contMDiffAt (hO.mem_nhds hp.1)).mdifferentiableAt (by simp))

/-- **The image of a coloured graph**: its figure is the image figure. -/
theorem exists_map_boxes {Γ : RibbonGraph V.toCobordism} (γ : GraphColours Γ A) {j : V.W → V'.W}
    {U : Set V.W} (hU : IsOpen U) (hΓU : boxSet Γ ⊆ U)
    (hj : ContMDiffOn (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j U) (hinj : InjOn j U)
    (hpres : ∀ z ∈ U, (𝓡∂ (2 + 1)).IsInteriorPoint z →
      V.orientation.toOrientation.PreservesAt V'.orientation.toOrientation j z) :
    ∃ (Γ' : RibbonGraph V'.toCobordism) (γ' : GraphColours Γ' A),
      γ'.figure = γ.figure.map j ∧ boxSet Γ' = j '' boxSet Γ ∧
        Γ'.support = j '' Γ.support := by
  have hc : ∀ c, Γ.coupon c '' box ⊆ U := fun c =>
    image_subset_iff.2 fun p hp => hΓU (coupon_mem_boxSet c hp)
  have ha : ∀ a, Γ.arc a '' box ⊆ U := fun a =>
    image_subset_iff.2 fun p hp => hΓU (arc_mem_boxSet a hp)
  let Γ' : RibbonGraph V'.toCobordism :=
    { coupons := Γ.coupons
      size := Γ.size
      size_pos := Γ.size_pos
      perm := Γ.perm
      coupon := fun c => j ∘ Γ.coupon c
      arc := fun a => j ∘ Γ.arc a
      isBoxEmbedding_coupon := fun c =>
        IsBoxEmbedding.comp (Γ.isBoxEmbedding_coupon c) hU (hc c) hj hinj hpres
      isBoxEmbedding_arc := fun a =>
        IsBoxEmbedding.comp (Γ.isBoxEmbedding_arc a) hU (ha a) hj hinj hpres
      arc_start := fun a => by
        obtain ⟨δ, hδ, H⟩ := Γ.arc_start a
        exact ⟨δ, hδ, fun s hs z hz t ht => congrArg j (H s hs z hz t ht)⟩
      arc_end := fun a => by
        obtain ⟨δ, hδ, H⟩ := Γ.arc_end a
        exact ⟨δ, hδ, fun s hs z hz t ht => congrArg j (H s hs z hz t ht)⟩
      coupon_disjoint := fun c c' h => by
        rw [image_comp j, image_comp j]
        exact disjoint_image_image fun p hp q hq e =>
          (Γ.coupon_disjoint c c' h).ne_of_mem hp hq (hinj (hc c hp) (hc c' hq) e)
      arc_disjoint := fun a a' h => by
        rw [image_comp j, image_comp j]
        exact disjoint_image_image fun p hp q hq e =>
          (Γ.arc_disjoint a a' h).ne_of_mem hp hq (hinj (ha a hp) (ha a' hq) e)
      arc_coupon := fun a c p hp q hq e =>
        Γ.arc_coupon a c p hp q hq (hinj (ha a ⟨p, hp, rfl⟩) (hc c ⟨q, hq, rfl⟩) e) }
  let γ' : GraphColours Γ' A := ⟨γ.colour, γ.hom⟩
  have hd : ∀ (a : Γ.Arc) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ v : ℝ × ℝ × ℝ,
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (j ∘ Γ.arc a) (1 / 2, s, 0) v :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (midline Γ a s)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0) v) := fun a s hs v =>
    congrArg (fun L : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L v)
      (mfderiv_comp _ ((hj.contMDiffAt (hU.mem_nhds
        (ha a ⟨_, midline_mem_box hs, rfl⟩))).mdifferentiableAt (by simp))
        (IsBoxEmbedding.mdifferentiableAt (Γ.isBoxEmbedding_arc a) (midline_mem_box hs)))
  have hz : ∀ (a : Γ.Arc) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ α β ε : ℝ,
      (⟨j (midline Γ a s),
        (α • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (j ∘ Γ.arc a) (1 / 2, s, 0)
          ((0 : ℝ), (1 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))),
        (β • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (j ∘ Γ.arc a) (1 / 2, s, 0)
            ((0 : ℝ), (0 : ℝ), (1 : ℝ)) +
          ε • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (j ∘ Γ.arc a) (1 / 2, s, 0)
            ((0 : ℝ), (1 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))), γ.colour a⟩ :
        Σ p : V'.W, TangentSpace (𝓡∂ (2 + 1)) p × TangentSpace (𝓡∂ (2 + 1)) p × A) =
      (fun w : Σ p : V.W, TangentSpace (𝓡∂ (2 + 1)) p × TangentSpace (𝓡∂ (2 + 1)) p × A =>
        (⟨j w.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j w.1 w.2.1,
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j w.1 w.2.2.1, w.2.2.2⟩ :
            Σ p : V'.W, TangentSpace (𝓡∂ (2 + 1)) p × TangentSpace (𝓡∂ (2 + 1)) p × A))
        ⟨midline Γ a s,
          α • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0)
            ((0 : ℝ), (1 : ℝ), (0 : ℝ)),
          β • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0)
              ((0 : ℝ), (0 : ℝ), (1 : ℝ)) +
            ε • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0)
              ((0 : ℝ), (1 : ℝ), (0 : ℝ)), γ.colour a⟩ := fun a s hs α β ε => by
    simp only [hd a hs]
    refine congrArg (Sigma.mk (j (midline Γ a s))) (Prod.ext ?_ (Prod.ext ?_ rfl))
    · exact (map_smul _ _ _).symm
    · refine Eq.trans ?_ (map_add _ _ _).symm
      exact congrArg₂ (· + ·) (map_smul _ _ _).symm (map_smul _ _ _).symm
  refine ⟨Γ', γ', Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩), ?_, ?_⟩
  · rintro ⟨a, s, hs, α, hα, β, hβ, ε, rfl⟩
    exact ⟨_, ⟨a, s, hs, α, hα, β, hβ, ε, rfl⟩, (hz a hs α β ε).symm⟩
  · rintro ⟨_, ⟨a, s, hs, α, hα, β, hβ, ε, rfl⟩, rfl⟩
    exact ⟨a, s, hs, α, hα, β, hβ, ε, (hz a hs α β ε).symm⟩
  · rintro ⟨c, hw, ρ, hρ, hρ'⟩
    exact ⟨(unitSquare.domRestrict (square Γ c) ∘ ρ, w.2), ⟨c, hw, ρ, fun q => rfl, hρ'⟩,
      Prod.ext (funext fun q => (hρ q).symm) rfl⟩
  · rintro ⟨w₀, ⟨c, hw, ρ, hρ, hρ'⟩, rfl⟩
    exact ⟨c, hw, ρ, fun q => congrArg j (hρ q), hρ'⟩
  · simp only [boxSet, image_union, image_iUnion, ← image_comp]
    rfl
  · simp only [RibbonGraph.support, image_union, image_iUnion, ← image_comp]
    rfl

end Map

section Narrow

/-- A width equal to `1` near both ends, positive, and small further inside. -/
def endWidth (δ t : ℝ) : ℝ :=
  δ + (1 - δ) * (1 - (1 - Real.smoothTransition (2 - 2 * t / δ)) *
    (1 - Real.smoothTransition (2 - 2 * (1 - t) / δ)))

/-- The width is smooth. -/
theorem contDiff_endWidth (δ : ℝ) : ContDiff ℝ ∞ (endWidth δ) := by
  unfold endWidth
  have h1 : ContDiff ℝ ∞ fun t : ℝ => 2 - 2 * t / δ := by fun_prop
  have h2 : ContDiff ℝ ∞ fun t : ℝ => 2 - 2 * (1 - t) / δ := by fun_prop
  exact contDiff_const.add (contDiff_const.mul (contDiff_const.sub
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp h1)).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp h2)))))

/-- The width lies between `δ` and `1`. -/
theorem endWidth_mem {δ : ℝ} (hδ' : δ ≤ 1) (t : ℝ) :
    δ ≤ endWidth δ t ∧ endWidth δ t ≤ 1 := by
  unfold endWidth
  have a₀ := Real.smoothTransition.nonneg (2 - 2 * t / δ)
  have a₁ := Real.smoothTransition.le_one (2 - 2 * t / δ)
  have b₀ := Real.smoothTransition.nonneg (2 - 2 * (1 - t) / δ)
  have b₁ := Real.smoothTransition.le_one (2 - 2 * (1 - t) / δ)
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 a₁) (sub_nonneg.2 b₁),
    mul_le_one₀ (sub_le_self 1 a₀) (sub_nonneg.2 b₁) (sub_le_self 1 b₀)]

/-- The width is `1` near both ends. -/
theorem endWidth_eq_one {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : t ≤ δ / 2 ∨ 1 - δ / 2 ≤ t) :
    endWidth δ t = 1 := by
  unfold endWidth
  rcases ht with ht | ht
  · rw [Real.smoothTransition.one_of_one_le (x := 2 - 2 * t / δ)]
    · ring
    · have : 2 * t / δ ≤ 1 := (div_le_one hδ).2 (by linarith)
      linarith
  · rw [Real.smoothTransition.one_of_one_le (x := 2 - 2 * (1 - t) / δ)]
    · ring
    · have : 2 * (1 - t) / δ ≤ 1 := (div_le_one hδ).2 (by linarith)
      linarith

/-- The width is `δ` away from the ends. -/
theorem endWidth_eq_self {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : t ∈ Icc δ (1 - δ)) :
    endWidth δ t = δ := by
  unfold endWidth
  rw [Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.zero_of_nonpos]
  · ring
  · have : 2 ≤ 2 * (1 - t) / δ := (le_div_iff₀ hδ).2 (by linarith [ht.2])
    linarith
  · have : 2 ≤ 2 * t / δ := (le_div_iff₀ hδ).2 (by linarith [ht.1])
    linarith

/-- The inclusion of the thinner box of an arc. -/
def narrowPoint (δ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + (p.1 - 1 / 2) * endWidth δ p.2.1, p.2.1, δ * p.2.2)

/-- The inclusion is smooth. -/
theorem contDiff_narrowPoint (δ : ℝ) : ContDiff ℝ ∞ (narrowPoint δ) := by
  have := contDiff_endWidth δ
  unfold narrowPoint
  exact (contDiff_const.add ((contDiff_fst.sub contDiff_const).mul
    (this.comp (contDiff_snd.fst)))).prodMk (contDiff_snd.fst.prodMk
      (contDiff_const.mul contDiff_snd.snd))

/-- The derivative of the inclusion. -/
theorem fderiv_narrowPoint (δ : ℝ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (narrowPoint δ) p v =
      (v.1 * endWidth δ p.2.1 + (p.1 - 1 / 2) * (deriv (endWidth δ) p.2.1 * v.2.1), v.2.1,
        δ * v.2.2) := by
  have hw := ((contDiff_endWidth δ).differentiable (by simp) p.2.1).hasFDerivAt.comp p
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).fst)
  have h : HasFDerivAt (fun q : ℝ × ℝ × ℝ =>
      (1 / 2 + (q.1 - 1 / 2) * endWidth δ q.2.1, q.2.1, δ * q.2.2)) _ p :=
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sub_const (1 / 2)).mul hw).const_add (1 / 2) |>.prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).fst.prodMk
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).snd.const_mul δ))
  rw [show narrowPoint δ = fun q : ℝ × ℝ × ℝ =>
    (1 / 2 + (q.1 - 1 / 2) * endWidth δ q.2.1, q.2.1, δ * q.2.2) from rfl, h.fderiv]
  simp [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
  ring

/-- The inclusion keeps the box. -/
theorem narrowPoint_mem_box {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    narrowPoint δ p ∈ box := by
  obtain ⟨⟨h1, h1'⟩, h2, h3, h3'⟩ := hp
  obtain ⟨hw, hw'⟩ := endWidth_mem hδ' p.2.1
  exact ⟨⟨by simp only [narrowPoint]; nlinarith, by simp only [narrowPoint]; nlinarith⟩, h2,
    by simp only [narrowPoint]; nlinarith, by simp only [narrowPoint]; nlinarith⟩

/-- The inclusion is injective. -/
theorem injective_narrowPoint {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    Function.Injective (narrowPoint δ) := by
  rintro ⟨s, t, z⟩ ⟨s', t', z'⟩ h
  simp only [narrowPoint, Prod.mk.injEq] at h
  obtain ⟨h1, rfl, h3⟩ := h
  refine Prod.ext ?_ (Prod.ext rfl (mul_left_cancel₀ hδ.ne' h3))
  have := mul_right_cancel₀ (ne_of_gt (hδ.trans_le (endWidth_mem hδ' t).1))
    (add_left_cancel h1)
  linarith

variable {W : HQFT.Cobordism.{0} 2}

/-- A box embedding after an inclusion of space that preserves the box and the orientation. -/
theorem IsBoxEmbedding.comp_space {e : ℝ × ℝ × ℝ → W.W} (he : IsBoxEmbedding W e)
    {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hg : ContDiff ℝ ∞ g) (hb : MapsTo g box box)
    (hi : Function.Injective g)
    (hd : ∀ p, 0 < det3 (fderiv ℝ g p (1, 0, 0)) (fderiv ℝ g p (0, 1, 0))
      (fderiv ℝ g p (0, 0, 1))) :
    IsBoxEmbedding W (e ∘ g) := by
  obtain ⟨O, hO, hbox, hsm, hinj, hm, ho⟩ := he
  exact ⟨g ⁻¹' O, hO.preimage hg.continuous, fun q hq => hbox (hb hq),
    hsm.comp hg.contMDiff.contMDiffOn fun q hq => hq, fun p hp q hq h => hi (hinj hp hq h),
    fun q hq => hm hq, fun q hq => (ho _ hq).comp (preservesAt_space_of_det3_pos (hd q))
      ((hsm.contMDiffAt (hO.mem_nhds hq)).mdifferentiableAt (by simp))
      (hg.differentiable (by simp) q).mdifferentiableAt⟩

end Narrow

section Thin

variable {X : Type v'} [TopologicalSpace X] {x : X} {V : XCobordism.{0} X x 2}
  {A : Type u} [Category.{v} A] [MonoidalCategory A]

/-- Around the middle line, thickened at the ends to the ports, there is room in an open set. -/
theorem exists_room {Γ : RibbonGraph V.toCobordism} {O : Set V.W} (hO : IsOpen O)
    (h : Γ.support ⊆ O) :
    ∃ δ > (0 : ℝ), δ ≤ 1 / 4 ∧
      (∀ c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, |z| ≤ δ →
        Γ.coupon c (s, t, z) ∈ O) ∧
      ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, |z| ≤ δ →
        (|s - 1 / 2| ≤ δ ∨ t ≤ δ ∨ 1 - δ ≤ t) → Γ.arc a (s, t, z) ∈ O := by
  have hK : ∀ (e : ℝ × ℝ × ℝ → V.W), IsBoxEmbedding V.toCobordism e → ∀ K : Set (ℝ × ℝ × ℝ),
      IsCompact K → K ⊆ box → e '' K ⊆ O → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p ∈ box,
        (∃ q ∈ K, dist p q ≤ δ) → e p ∈ O := by
    rintro e ⟨U, hU, hb, hsm, -⟩ K hKc hKb hKO
    obtain ⟨η, hη, hsub⟩ := hKc.exists_cthickening_subset_open
      (hsm.continuousOn.isOpen_inter_preimage hU hO)
      fun p hp => ⟨hb (hKb hp), hKO ⟨p, hp, rfl⟩⟩
    filter_upwards [Ioo_mem_nhdsGT hη] with δ hδ p _ ⟨q, hq, hd⟩
    exact (hsub (Metric.mem_cthickening_of_dist_le p q η K hq (hd.trans hδ.2.le))).2
  have h1 := eventually_all.2 fun c => hK _ (Γ.isBoxEmbedding_coupon c)
    (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) (isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton))
    (fun p hp => ⟨hp.1, hp.2.1, by rw [hp.2.2]; norm_num⟩)
    (Subset.trans (fun y hy => Or.inl (mem_iUnion.2 ⟨c, hy⟩)) h)
  have h2 := eventually_all.2 fun a => hK _ (Γ.isBoxEmbedding_arc a)
    ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0} ∪ Icc 0 1 ×ˢ {0, 1} ×ˢ {0})
    ((isCompact_singleton.prod (isCompact_Icc.prod isCompact_singleton)).union
      (isCompact_Icc.prod ((Set.toFinite _).isCompact.prod isCompact_singleton)))
    (union_subset (fun p hp => ⟨by rw [hp.1]; norm_num, hp.2.1, by rw [hp.2.2]; norm_num⟩)
      fun p hp => ⟨hp.1, by rcases hp.2.1 with e | e <;> rw [e] <;> norm_num,
        by rw [hp.2.2]; norm_num⟩) (by
      rintro _ ⟨⟨s, t, z⟩, hp | ⟨hs, ht, rfl : z = 0⟩, rfl⟩
      · exact h (Or.inr (mem_iUnion.2 ⟨a, _, hp, rfl⟩))
      · rcases (ht : t = 0 ∨ t = 1) with rfl | rfl
        · obtain ⟨δ, hδ, H⟩ := Γ.arc_end a
          refine h (Or.inl (mem_iUnion.2 ⟨(Γ.perm a).1,
            (portPlace (Γ.size (Γ.perm a).1) (Γ.perm a).2 s, 1, 0),
              ⟨?_, by norm_num, rfl⟩, ?_⟩))
          · exact portPlace_mem_unit (Γ.perm a).2 hs
          · simpa using (H s hs 0 (by norm_num) 0 (by simpa using hδ)).symm
        · obtain ⟨δ, hδ, H⟩ := Γ.arc_start a
          refine h (Or.inl (mem_iUnion.2 ⟨a.1, (portPlace (Γ.size a.1) a.2 s, 0, 0),
              ⟨?_, by norm_num, rfl⟩, ?_⟩))
          · exact portPlace_mem_unit a.2 hs
          · simpa using (H s hs 0 (by norm_num) 0 (by simpa using hδ)).symm)
  have h0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo (0 : ℝ) (1 / 4) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨δ, ⟨hδ, hδ'⟩, hc, ha⟩ := (h0.and (h1.and h2)).exists
  have hz0 : ∀ {z : ℝ}, |z| ≤ δ → z ∈ Icc (-1 : ℝ) 1 := fun h' =>
    ⟨by linarith [(abs_le.1 h').1], by linarith [(abs_le.1 h').2]⟩
  have hdist : ∀ {a b c a' b' c' : ℝ}, |a - a'| ≤ δ → |b - b'| ≤ δ → |c - c'| ≤ δ →
      dist (a, b, c) (a', b', c') ≤ δ := fun h₁ h₂ h₃ => max_le h₁ (max_le h₂ h₃)
  have h00 : ∀ u : ℝ, |u - u| ≤ δ := fun u => by rw [sub_self, abs_zero]; exact hδ.le
  refine ⟨δ, hδ, hδ'.le, fun c s hs t ht z hz => hc c _ ⟨hs, ht, hz0 hz⟩ ⟨(s, t, 0),
    ⟨hs, ht, rfl⟩, hdist (h00 s) (h00 t) (by rwa [sub_zero])⟩,
    fun a s hs t ht z hz hor => ha a _ ⟨hs, ht, hz0 hz⟩ ?_⟩
  rcases hor with hs' | ht' | ht'
  · exact ⟨(1 / 2, t, 0), Or.inl ⟨rfl, ht, rfl⟩, hdist hs' (h00 t) (by rwa [sub_zero])⟩
  · exact ⟨(s, 0, 0), Or.inr ⟨hs, Or.inl rfl, rfl⟩,
      hdist (h00 s) (abs_le.2 ⟨by linarith [ht.1], by linarith⟩) (by rwa [sub_zero])⟩
  · exact ⟨(s, 1, 0), Or.inr ⟨hs, Or.inr rfl, rfl⟩,
      hdist (h00 s) (abs_le.2 ⟨by linarith, by linarith [ht.2]⟩) (by rwa [sub_zero])⟩

/-- **Thinner boxes.**  A graph with the same figure has its boxes inside any open set around
the graph. -/
theorem exists_narrow {Γ : RibbonGraph V.toCobordism} (γ : GraphColours Γ A) {O : Set V.W}
    (hO : IsOpen O) (h : Γ.support ⊆ O) :
    ∃ (Γ' : RibbonGraph V.toCobordism) (γ' : GraphColours Γ' A),
      γ'.figure = γ.figure ∧ Γ'.support = Γ.support ∧ boxSet Γ' ⊆ O := by
  obtain ⟨δ, hδ, hδ', hcO, haO⟩ := exists_room hO h
  have hδ1 : δ ≤ 1 := by linarith
  let flat : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.1, p.2.1, δ * p.2.2)
  have hflat : ∀ p, HasFDerivAt flat ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (δ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
    fun p => hasFDerivAt_fst.prodMk (hasFDerivAt_snd.fst.prodMk
      (hasFDerivAt_snd.snd.const_mul δ))
  have hflatBox : MapsTo flat box box := fun p ⟨h1, h2, h3, h3'⟩ =>
    ⟨h1, h2, by show -1 ≤ δ * p.2.2; nlinarith, by show δ * p.2.2 ≤ 1; nlinarith⟩
  have hnb : MapsTo (narrowPoint δ) box box := fun p hp => narrowPoint_mem_box hδ hδ1 hp
  let Γ' : RibbonGraph V.toCobordism :=
    { coupons := Γ.coupons
      size := Γ.size
      size_pos := Γ.size_pos
      perm := Γ.perm
      coupon := fun c => Γ.coupon c ∘ flat
      arc := fun a => Γ.arc a ∘ narrowPoint δ
      isBoxEmbedding_coupon := fun c =>
        IsBoxEmbedding.comp_space (Γ.isBoxEmbedding_coupon c) (by simp only [flat]; fun_prop)
          hflatBox (fun p q e => by
            simp only [flat, Prod.mk.injEq] at e
            exact Prod.ext e.1 (Prod.ext e.2.1 (mul_left_cancel₀ hδ.ne' e.2.2)))
          fun p => by rw [(hflat p).fderiv]; simp [det3, hδ]
      isBoxEmbedding_arc := fun a =>
        IsBoxEmbedding.comp_space (Γ.isBoxEmbedding_arc a) (contDiff_narrowPoint δ) hnb
          (injective_narrowPoint hδ hδ1) fun p => by
            simp only [fderiv_narrowPoint]
            simp [det3, mul_pos (hδ.trans_le (endWidth_mem hδ1 p.2.1).1) hδ]
      arc_start := fun a => by
        obtain ⟨η, hη, H⟩ := Γ.arc_start a
        refine ⟨min η (δ / 2), lt_min hη (half_pos hδ), fun s hs z hz t ht => ?_⟩
        have hw := endWidth_eq_one hδ (t := 1 + t) (Or.inr (by
          linarith [(abs_lt.1 (ht.trans_le (min_le_right _ _))).1]))
        simpa [Function.comp_def, narrowPoint, hw, flat] using
          H s hs (δ * z) (hflatBox (x := (s, 0, z)) ⟨hs, by norm_num, hz⟩).2.2 t
            (ht.trans_le (min_le_left _ _))
      arc_end := fun a => by
        obtain ⟨η, hη, H⟩ := Γ.arc_end a
        refine ⟨min η (δ / 2), lt_min hη (half_pos hδ), fun s hs z hz t ht => ?_⟩
        have hw := endWidth_eq_one hδ (t := t) (Or.inl
          (abs_lt.1 (ht.trans_le (min_le_right _ _))).2.le)
        simpa [Function.comp_def, narrowPoint, hw, flat] using
          H s hs (δ * z) (hflatBox (x := (s, 0, z)) ⟨hs, by norm_num, hz⟩).2.2 t
            (ht.trans_le (min_le_left _ _))
      coupon_disjoint := fun c c' hne => (Γ.coupon_disjoint c c' hne).mono
        (image_comp (Γ.coupon c) flat box ▸ image_mono hflatBox.image_subset)
        (image_comp (Γ.coupon c') flat box ▸ image_mono hflatBox.image_subset)
      arc_disjoint := fun a a' hne => (Γ.arc_disjoint a a' hne).mono
        (image_comp (Γ.arc a) (narrowPoint δ) box ▸ image_mono hnb.image_subset)
        (image_comp (Γ.arc a') (narrowPoint δ) box ▸ image_mono hnb.image_subset)
      arc_coupon := fun a c p hp q hq e =>
        Γ.arc_coupon a c (narrowPoint δ p) (hnb hp) (flat q) (hflatBox hq) e }
  let γ' : GraphColours Γ' A := ⟨γ.colour, γ.hom⟩
  have hmid : ∀ a s, midline Γ' a s = midline Γ a s := fun a s => by
    show Γ.arc a (narrowPoint δ (1 / 2, s, 0)) = _
    simp [narrowPoint, midline]
  have hsq : ∀ c, square Γ' c = square Γ c := fun c => funext fun q => by
    show Γ.coupon c (flat (q.1, q.2, 0)) = _
    simp [flat, square]
  have hd : ∀ a {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ b c : ℝ,
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ'.arc a) (1 / 2, s, 0) (0, b, c) :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0) (0, b, δ * c) :=
    fun a s hs b c => by
      refine (mfderiv_comp_fderiv
        ((contDiff_narrowPoint δ).differentiable (by simp) ((1 / 2 : ℝ), s, (0 : ℝ))).hasFDerivAt
        (by simp [narrowPoint])
        (IsBoxEmbedding.mdifferentiableAt (Γ.isBoxEmbedding_arc a) (midline_mem_box hs))
        (0, b, c)).trans ?_
      refine congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0)) ?_
      exact (fderiv_narrowPoint δ _ _).trans (by simp)
  have hd2 : ∀ a {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ'.arc a) (1 / 2, s, 0)
          ((0 : ℝ), (1 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0)
          ((0 : ℝ), (1 : ℝ), (0 : ℝ)) ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ'.arc a) (1 / 2, s, 0)
          ((0 : ℝ), (0 : ℝ), (1 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))) =
        δ • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0)
          ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := fun a s hs => by
    refine ⟨(hd a hs 1 0).trans (by rw [mul_zero]), (hd a hs 0 1).trans ?_⟩
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0))
      (by simp : ((0 : ℝ), (0 : ℝ), δ * 1) = δ • ((0 : ℝ), (0 : ℝ), (1 : ℝ)))).trans
        (map_smul _ _ _)
  have hz : ∀ (a : Γ.Arc) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ α β ε : ℝ,
      (⟨midline Γ' a s,
        (α • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ'.arc a) (1 / 2, s, 0)
          ((0 : ℝ), (1 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))),
        (β • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ'.arc a) (1 / 2, s, 0)
            ((0 : ℝ), (0 : ℝ), (1 : ℝ)) +
          ε • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ'.arc a) (1 / 2, s, 0)
            ((0 : ℝ), (1 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))), γ.colour a⟩ :
        Σ p : V.W, TangentSpace (𝓡∂ (2 + 1)) p × TangentSpace (𝓡∂ (2 + 1)) p × A) =
      ⟨midline Γ a s,
        (α • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0)
          ((0 : ℝ), (1 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))),
        ((β * δ) • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0)
            ((0 : ℝ), (0 : ℝ), (1 : ℝ)) +
          ε • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ.arc a) (1 / 2, s, 0)
            ((0 : ℝ), (1 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))), γ.colour a⟩ :=
    fun a s hs α β ε => by
      rw [(hd2 a hs).1, (hd2 a hs).2]
      refine Sigma.ext (hmid a s) (heq_of_eq ?_)
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      exact congrArg (· + _) (smul_smul _ _ _)
  refine ⟨Γ', γ', Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_, ?_, ?_⟩
  · rintro ⟨a, s, hs, α, hα, β, hβ, ε, rfl⟩
    exact ⟨a, s, hs, α, hα, β * δ, mul_pos hβ hδ, ε, hz a hs α β ε⟩
  · rintro ⟨a, s, hs, α, hα, β, hβ, ε, rfl⟩
    refine ⟨a, s, hs, α, hα, β / δ, div_pos hβ hδ, ε, ?_⟩
    refine Eq.trans ?_ (hz a hs α (β / δ) ε).symm
    rw [div_mul_cancel₀ _ hδ.ne']
  · simp only [GraphColours.figure, hsq]
    rfl
  · have e1 : ∀ c, Γ'.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) =
        Γ.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) := fun c => image_congr fun p hp => by
      show Γ.coupon c (flat p) = _
      exact congrArg (Γ.coupon c) (Prod.ext rfl (Prod.ext rfl
        (show δ * p.2.2 = p.2.2 by rw [show p.2.2 = 0 from hp.2.2, mul_zero])))
    have e2 : ∀ a, Γ'.arc a '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0}) =
        Γ.arc a '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0}) := fun a => image_congr fun p hp => by
      show Γ.arc a (narrowPoint δ p) = _
      exact congrArg (Γ.arc a) (Prod.ext (by simp [narrowPoint, show p.1 = 1 / 2 from hp.1])
        (Prod.ext rfl (by simp [narrowPoint, show p.2.2 = 0 from hp.2.2])))
    exact congrArg₂ (· ∪ ·) (iUnion_congr e1) (iUnion_congr e2)
  · rintro _ (h | h) <;> simp only [mem_iUnion, mem_image] at h <;>
      obtain ⟨i, p, hp, rfl⟩ := h
    · refine hcO i _ hp.1 _ hp.2.1 _ ?_
      rw [abs_mul, abs_of_pos hδ]
      exact mul_le_of_le_one_right hδ.le (abs_le.2 hp.2.2)
    · obtain ⟨hw, hw'⟩ := endWidth_mem hδ1 p.2.1
      refine haO i _ (hnb hp).1 _ hp.2.1 _ ?_ ?_
      · show |δ * p.2.2| ≤ δ
        rw [abs_mul, abs_of_pos hδ]
        exact mul_le_of_le_one_right hδ.le (abs_le.2 hp.2.2)
      · by_cases ht : p.2.1 ∈ Icc δ (1 - δ)
        · left
          show |1 / 2 + (p.1 - 1 / 2) * endWidth δ p.2.1 - 1 / 2| ≤ δ
          rw [add_sub_cancel_left, endWidth_eq_self hδ ht, abs_mul, abs_of_pos hδ]
          exact mul_le_of_le_one_left hδ.le (abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
        · rw [mem_Icc, not_and_or, not_le, not_le] at ht
          exact Or.inr (ht.imp le_of_lt le_of_lt)

end Thin

section Union

variable {X : Type v'} [TopologicalSpace X] {x : X} {V : XCobordism.{0} X x 2}
  {A : Type u} [Category.{v} A] [MonoidalCategory A]

/-- The sizes of the coupons of two graphs. -/
abbrev unionSize (Γ₁ Γ₂ : RibbonGraph V.toCobordism) : Fin Γ₁.coupons ⊕ Fin Γ₂.coupons → ℕ :=
  Sum.elim Γ₁.size Γ₂.size

/-- The arcs of two graphs, by the ports at which they start. -/
abbrev unionArcs (Γ₁ Γ₂ : RibbonGraph V.toCobordism) :
    ((c : Fin (Γ₁.coupons + Γ₂.coupons)) × Fin (unionSize Γ₁ Γ₂ (finSumFinEquiv.symm c))) ≃
      Γ₁.Arc ⊕ Γ₂.Arc :=
  (Equiv.sigmaCongrLeft (β := fun s => Fin (unionSize Γ₁ Γ₂ s)) finSumFinEquiv.symm).trans
    (Equiv.sumSigmaDistrib fun s => Fin (unionSize Γ₁ Γ₂ s))

/-- Two graphs with disjoint boxes as one graph. -/
def unionGraph (Γ₁ Γ₂ : RibbonGraph V.toCobordism) (h : Disjoint (boxSet Γ₁) (boxSet Γ₂)) :
    RibbonGraph V.toCobordism :=
  let sz : Fin Γ₁.coupons ⊕ Fin Γ₂.coupons → ℕ := unionSize Γ₁ Γ₂
  let f : Fin (Γ₁.coupons + Γ₂.coupons) ≃ Fin Γ₁.coupons ⊕ Fin Γ₂.coupons := finSumFinEquiv.symm
  let L : ((c : Fin (Γ₁.coupons + Γ₂.coupons)) × Fin (sz (f c))) ≃ ((s : _) × Fin (sz s)) :=
    Equiv.sigmaCongrLeft (β := fun s => Fin (sz s)) f
  let D : ((s : _) × Fin (sz s)) ≃ Γ₁.Arc ⊕ Γ₂.Arc :=
    Equiv.sumSigmaDistrib fun s => Fin (sz s)
  let P : Equiv.Perm ((s : _) × Fin (sz s)) :=
    D.trans ((Γ₁.perm.sumCongr Γ₂.perm).trans D.symm)
  let cp : Fin Γ₁.coupons ⊕ Fin Γ₂.coupons → ℝ × ℝ × ℝ → V.W := Sum.elim Γ₁.coupon Γ₂.coupon
  let ar : ((s : _) × Fin (sz s)) → ℝ × ℝ × ℝ → V.W := fun a => Sum.elim Γ₁.arc Γ₂.arc (D a)
  have hstart : ∀ a, ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < δ →
      ar a (s, 1 + t, z) = cp a.1 (portPlace (sz a.1) a.2 s, 3 * t, z) := by
    rintro ⟨c | c, i⟩
    exacts [Γ₁.arc_start ⟨c, i⟩, Γ₂.arc_start ⟨c, i⟩]
  have hend : ∀ a, ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < δ →
      ar a (s, t, z) = cp (P a).1 (portPlace (sz (P a).1) (P a).2 s, 1 + 3 * t, z) := by
    rintro ⟨c | c, i⟩
    exacts [Γ₁.arc_end ⟨c, i⟩, Γ₂.arc_end ⟨c, i⟩]
  have hm₁ : ∀ {c : Fin Γ₁.coupons} {p}, p ∈ box → Γ₁.coupon c p ∈ boxSet Γ₁ := fun hp =>
    coupon_mem_boxSet _ hp
  have hne : ∀ {p q}, p ∈ boxSet Γ₁ → q ∈ boxSet Γ₂ → p ≠ q := fun hp hq => h.ne_of_mem hp hq
  have hmeet : ∀ a c, ∀ p ∈ box, ∀ q ∈ box, ar a p = cp c q →
      (p.2.1 = 1 ∧ c = a.1) ∨ (p.2.1 = 0 ∧ c = (P a).1) := by
    rintro ⟨b | b, i⟩ (c | c) p hp q hq e
    · exact (Γ₁.arc_coupon ⟨b, i⟩ c p hp q hq e).imp (And.imp_right (congrArg Sum.inl))
        (And.imp_right (congrArg Sum.inl))
    · exact (hne (arc_mem_boxSet ⟨b, i⟩ hp) (coupon_mem_boxSet c hq) e).elim
    · exact (hne (coupon_mem_boxSet c hq) (arc_mem_boxSet ⟨b, i⟩ hp) e.symm).elim
    · exact (Γ₂.arc_coupon ⟨b, i⟩ c p hp q hq e).imp (And.imp_right (congrArg Sum.inr))
        (And.imp_right (congrArg Sum.inr))
  have hcd : ∀ c c', c ≠ c' → Disjoint (cp c '' box) (cp c' '' box) := by
    rintro (c | c) (c' | c') hc
    · exact Γ₁.coupon_disjoint c c' fun e => hc (congrArg _ e)
    · exact h.mono (image_subset_iff.2 fun p hp => coupon_mem_boxSet c hp)
        (image_subset_iff.2 fun p hp => coupon_mem_boxSet c' hp)
    · exact h.symm.mono (image_subset_iff.2 fun p hp => coupon_mem_boxSet c hp)
        (image_subset_iff.2 fun p hp => coupon_mem_boxSet c' hp)
    · exact Γ₂.coupon_disjoint c c' fun e => hc (congrArg _ e)
  have had : ∀ a a', a ≠ a' → Disjoint (ar a '' box) (ar a' '' box) := by
    intro a a' hne'
    have hD : D a ≠ D a' := fun e => hne' (D.injective e)
    show Disjoint (Sum.elim Γ₁.arc Γ₂.arc (D a) '' box) (Sum.elim Γ₁.arc Γ₂.arc (D a') '' box)
    revert hD
    rcases D a with b | b <;> rcases D a' with b' | b' <;> intro hD
    · exact Γ₁.arc_disjoint b b' fun e => hD (congrArg _ e)
    · exact h.mono (image_subset_iff.2 fun p hp => arc_mem_boxSet b hp)
        (image_subset_iff.2 fun p hp => arc_mem_boxSet b' hp)
    · exact h.symm.mono (image_subset_iff.2 fun p hp => arc_mem_boxSet b hp)
        (image_subset_iff.2 fun p hp => arc_mem_boxSet b' hp)
    · exact Γ₂.arc_disjoint b b' fun e => hD (congrArg _ e)
  let Pc : Equiv.Perm ((c : Fin (Γ₁.coupons + Γ₂.coupons)) × Fin (sz (f c))) :=
    L.trans (P.trans L.symm)
  have hP : ∀ a, L (Pc a) = P (L a) := fun a => L.apply_symm_apply _
  { coupons := Γ₁.coupons + Γ₂.coupons
    size := fun c => sz (f c)
    size_pos := fun c => by
      show 0 < sz (f c)
      rcases f c with d | d
      exacts [Γ₁.size_pos d, Γ₂.size_pos d]
    perm := Pc
    coupon := fun c => cp (f c)
    arc := fun a => ar (L a)
    isBoxEmbedding_coupon := fun c => by
      rcases f c with d | d
      exacts [Γ₁.isBoxEmbedding_coupon d, Γ₂.isBoxEmbedding_coupon d]
    isBoxEmbedding_arc := fun a => by
      show IsBoxEmbedding _ (Sum.elim Γ₁.arc Γ₂.arc (D (L a)))
      rcases D (L a) with b | b
      exacts [Γ₁.isBoxEmbedding_arc b, Γ₂.isBoxEmbedding_arc b]
    arc_start := fun a => hstart (L a)
    arc_end := fun a => by
      have e := hend (L a)
      rw [← hP] at e
      exact e
    coupon_disjoint := fun c c' hc => hcd _ _ fun e => hc (f.injective e)
    arc_disjoint := fun a a' ha => had _ _ fun e => ha (L.injective e)
    arc_coupon := fun a c p hp q hq e => by
      rcases hmeet (L a) (f c) p hp q hq e with ⟨h1, hc⟩ | ⟨h0, hc⟩
      · exact Or.inl ⟨h1, f.injective hc⟩
      · rw [← hP] at hc
        exact Or.inr ⟨h0, f.injective hc⟩ }

variable {Γ₁ Γ₂ : RibbonGraph V.toCobordism} (h : Disjoint (boxSet Γ₁) (boxSet Γ₂))

/-- The boxes of the union. -/
theorem boxSet_unionGraph : boxSet (unionGraph Γ₁ Γ₂ h) = boxSet Γ₁ ∪ boxSet Γ₂ := by
  ext p
  simp only [boxSet, mem_union, mem_iUnion]
  show ((∃ c, p ∈ Sum.elim Γ₁.coupon Γ₂.coupon (finSumFinEquiv.symm c) '' box) ∨
    ∃ a, p ∈ Sum.elim Γ₁.arc Γ₂.arc (unionArcs Γ₁ Γ₂ a) '' box) ↔ _
  rw [finSumFinEquiv.symm.surjective.exists
      (p := fun s => p ∈ Sum.elim Γ₁.coupon Γ₂.coupon s '' box) |>.symm,
    (unionArcs Γ₁ Γ₂).surjective.exists
      (p := fun a => p ∈ Sum.elim Γ₁.arc Γ₂.arc a '' box) |>.symm]
  simp only [Sum.exists, Sum.elim_inl, Sum.elim_inr]
  tauto

/-- The figure of colours of the union is the union of the figures of the colours of the two
graphs with the same colours and morphisms. -/
theorem figure_unionGraph (γ : GraphColours (unionGraph Γ₁ Γ₂ h) A) (γ₁ : GraphColours Γ₁ A)
    (γ₂ : GraphColours Γ₂ A)
    (hc₁ : ∀ b, γ.colour ((unionArcs Γ₁ Γ₂).symm (.inl b)) = γ₁.colour b)
    (hc₂ : ∀ b, γ.colour ((unionArcs Γ₁ Γ₂).symm (.inr b)) = γ₂.colour b)
    (hh₁ : ∀ c, Arrow.mk (γ.hom (finSumFinEquiv (.inl c))) = Arrow.mk (γ₁.hom c))
    (hh₂ : ∀ c, Arrow.mk (γ.hom (finSumFinEquiv (.inr c))) = Arrow.mk (γ₂.hom c)) :
    γ.figure = γ₁.figure ⊔ γ₂.figure := by
  let pt : (ℝ × ℝ × ℝ → V.W) × A → ℝ → ℝ → ℝ → ℝ →
      Σ p : V.W, TangentSpace (𝓡∂ (2 + 1)) p × TangentSpace (𝓡∂ (2 + 1)) p × A := fun e s α β ε =>
    ⟨e.1 (1 / 2, s, 0),
      α • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) e.1 (1 / 2, s, 0) ((0 : ℝ), (1 : ℝ), (0 : ℝ)),
      β • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) e.1 (1 / 2, s, 0) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) +
        ε • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) e.1 (1 / 2, s, 0) ((0 : ℝ), (1 : ℝ), (0 : ℝ)),
      e.2⟩
  let e := unionArcs Γ₁ Γ₂
  let cp : Fin Γ₁.coupons ⊕ Fin Γ₂.coupons → ℝ × ℝ × ℝ → V.W := Sum.elim Γ₁.coupon Γ₂.coupon
  have hinl : ∀ b, ((unionGraph Γ₁ Γ₂ h).arc (e.symm (.inl b)), γ.colour (e.symm (.inl b))) =
      (Γ₁.arc b, γ₁.colour b) := fun b =>
    Prod.ext (congrArg (Sum.elim Γ₁.arc Γ₂.arc) (e.apply_symm_apply _)) (hc₁ b)
  have hinr : ∀ b, ((unionGraph Γ₁ Γ₂ h).arc (e.symm (.inr b)), γ.colour (e.symm (.inr b))) =
      (Γ₂.arc b, γ₂.colour b) := fun b =>
    Prod.ext (congrArg (Sum.elim Γ₁.arc Γ₂.arc) (e.apply_symm_apply _)) (hc₂ b)
  have hcp : ∀ r, (unionGraph Γ₁ Γ₂ h).coupon (finSumFinEquiv r) = cp r := fun r =>
    congrArg cp (finSumFinEquiv.symm_apply_apply r)
  have hsq : ∀ r, square (unionGraph Γ₁ Γ₂ h) (finSumFinEquiv r) =
      fun q => cp r (q.1, q.2, 0) := fun r => funext fun q => congrFun (hcp r) _
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨a, s, hs, α, hα, β, hβ, ε, rfl⟩
    obtain ⟨b, rfl⟩ := e.symm.surjective a
    rcases b with b | b
    exacts [Or.inl ⟨b, s, hs, α, hα, β, hβ, ε, congrArg (pt · s α β ε) (hinl b)⟩,
      Or.inr ⟨b, s, hs, α, hα, β, hβ, ε, congrArg (pt · s α β ε) (hinr b)⟩]
  · rintro (⟨b, s, hs, α, hα, β, hβ, ε, rfl⟩ | ⟨b, s, hs, α, hα, β, hβ, ε, rfl⟩)
    exacts [⟨e.symm (.inl b), s, hs, α, hα, β, hβ, ε, (congrArg (pt · s α β ε) (hinl b)).symm⟩,
      ⟨e.symm (.inr b), s, hs, α, hα, β, hβ, ε, (congrArg (pt · s α β ε) (hinr b)).symm⟩]
  · rintro ⟨c, hw, hs⟩
    obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective c
    have hs' : IsSameCoupon (unitSquare.domRestrict fun q => cp r (q.1, q.2, 0)) w.1 := by
      simpa only [hsq] using hs
    rcases r with d | d
    exacts [Or.inl ⟨d, hw.trans (hh₁ d), hs'⟩, Or.inr ⟨d, hw.trans (hh₂ d), hs'⟩]
  · have key : ∀ r, w.2 = Arrow.mk (γ.hom (finSumFinEquiv r)) →
        IsSameCoupon (unitSquare.domRestrict fun q => cp r (q.1, q.2, 0)) w.1 →
          w ∈ γ.figure.2 := fun r hw hs => by
      refine ⟨finSumFinEquiv r, hw, ?_⟩
      simpa only [hsq] using hs
    rintro (⟨d, hw, hs⟩ | ⟨d, hw, hs⟩)
    exacts [key (.inl d) (hw.trans (hh₁ d).symm) hs, key (.inr d) (hw.trans (hh₂ d).symm) hs]

/-- The colours of two graphs on their union: the figure is the union of their figures. -/
theorem exists_colours_unionGraph (γ₁ : GraphColours Γ₁ A) (γ₂ : GraphColours Γ₂ A) :
    ∃ γ : GraphColours (unionGraph Γ₁ Γ₂ h) A, γ.figure = γ₁.figure ⊔ γ₂.figure := by
  let sz : Fin Γ₁.coupons ⊕ Fin Γ₂.coupons → ℕ := unionSize Γ₁ Γ₂
  let f : Fin (Γ₁.coupons + Γ₂.coupons) ≃ Fin Γ₁.coupons ⊕ Fin Γ₂.coupons := finSumFinEquiv.symm
  let L : ((c : Fin (Γ₁.coupons + Γ₂.coupons)) × Fin (sz (f c))) ≃ ((s : _) × Fin (sz s)) :=
    Equiv.sigmaCongrLeft (β := fun s => Fin (sz s)) f
  let D : ((s : _) × Fin (sz s)) ≃ Γ₁.Arc ⊕ Γ₂.Arc :=
    Equiv.sumSigmaDistrib fun s => Fin (sz s)
  let P : Equiv.Perm ((s : _) × Fin (sz s)) :=
    D.trans ((Γ₁.perm.sumCongr Γ₂.perm).trans D.symm)
  let Γ : RibbonGraph V.toCobordism := unionGraph Γ₁ Γ₂ h
  let col : ((s : _) × Fin (sz s)) → A := fun a => Sum.elim γ₁.colour γ₂.colour (D a)
  let hom : ∀ s, tensorList (List.ofFn fun i => col ⟨s, i⟩) ⟶
      tensorList (List.ofFn fun j => col (P.symm ⟨s, j⟩)) := fun
    | .inl c => γ₁.hom c
    | .inr c => γ₂.hom c
  let γ : GraphColours Γ A :=
    { colour := fun a => col (L a)
      hom := fun c => hom (f c) ≫ eqToHom (congrArg tensorList (congrArg List.ofFn (funext fun j =>
        congrArg col (L.apply_symm_apply (P.symm ⟨f c, j⟩)).symm))) }
  have hhom : ∀ c, Arrow.mk (γ.hom c) = Arrow.mk (hom (f c)) := fun c => by
    refine Eq.trans ?_ (arrow_mk_eqToHom_comp rfl (hom (f c)) (congrArg tensorList
      (congrArg List.ofFn (funext fun j =>
        congrArg col (L.apply_symm_apply (P.symm ⟨f c, j⟩)).symm))))
    rw [eqToHom_refl, Category.id_comp]
    rfl
  have key : ∀ r, Arrow.mk (hom (f (finSumFinEquiv r))) = Arrow.mk (hom r) := fun r =>
    congrArg (fun r => Arrow.mk (hom r)) (f.apply_symm_apply r)
  exact ⟨γ, figure_unionGraph h γ γ₁ γ₂
    (fun b => congrArg (Sum.elim γ₁.colour γ₂.colour) ((unionArcs Γ₁ Γ₂).apply_symm_apply _))
    (fun b => congrArg (Sum.elim γ₁.colour γ₂.colour) ((unionArcs Γ₁ Γ₂).apply_symm_apply _))
    (fun c => (hhom _).trans (key (.inl c))) fun c => (hhom _).trans (key (.inr c))⟩

/-- Colours of the union are made of colours of the two graphs. -/
theorem exists_split_colours_unionGraph (γ : GraphColours (unionGraph Γ₁ Γ₂ h) A) :
    ∃ (γ₁ : GraphColours Γ₁ A) (γ₂ : GraphColours Γ₂ A), γ.figure = γ₁.figure ⊔ γ₂.figure := by
  let sz : Fin Γ₁.coupons ⊕ Fin Γ₂.coupons → ℕ := unionSize Γ₁ Γ₂
  let f : Fin (Γ₁.coupons + Γ₂.coupons) ≃ Fin Γ₁.coupons ⊕ Fin Γ₂.coupons := finSumFinEquiv.symm
  let L : ((c : Fin (Γ₁.coupons + Γ₂.coupons)) × Fin (sz (f c))) ≃ ((s : _) × Fin (sz s)) :=
    Equiv.sigmaCongrLeft (β := fun s => Fin (sz s)) f
  let D : ((s : _) × Fin (sz s)) ≃ Γ₁.Arc ⊕ Γ₂.Arc :=
    Equiv.sumSigmaDistrib fun s => Fin (sz s)
  let P : Equiv.Perm ((s : _) × Fin (sz s)) :=
    D.trans ((Γ₁.perm.sumCongr Γ₂.perm).trans D.symm)
  let col : ((s : _) × Fin (sz s)) → A := fun a => γ.colour (L.symm a)
  have key : ∀ s, ∃ m : tensorList (List.ofFn fun i => col ⟨s, i⟩) ⟶
      tensorList (List.ofFn fun j => col (P.symm ⟨s, j⟩)),
        Arrow.mk (γ.hom (f.symm s)) = Arrow.mk m := by
    intro s
    obtain ⟨c, rfl⟩ := f.surjective s
    have hi : (fun i => col ⟨f c, i⟩) = fun i => γ.colour ⟨c, i⟩ :=
      funext fun i => congrArg γ.colour (L.symm_apply_apply ⟨c, i⟩)
    have ho : (fun j => col (P.symm ⟨f c, j⟩)) =
        fun j => γ.colour ((unionGraph Γ₁ Γ₂ h).perm.symm ⟨c, j⟩) := rfl
    refine ⟨eqToHom (congrArg (fun l => tensorList (List.ofFn l)) hi) ≫ γ.hom c ≫
      eqToHom (congrArg (fun l => tensorList (List.ofFn l)) ho.symm), ?_⟩
    rw [f.symm_apply_apply]
    exact (arrow_mk_eqToHom_comp _ _ _).symm
  choose m hm using key
  exact ⟨⟨fun b => col (D.symm (.inl b)), fun c => m (.inl c)⟩,
    ⟨fun b => col (D.symm (.inr b)), fun c => m (.inr c)⟩,
    figure_unionGraph h γ _ _ (fun _ => rfl) (fun _ => rfl)
      (fun c => hm (.inl c)) fun c => hm (.inr c)⟩

/-- **The union.**  Two coloured graphs with disjoint boxes together are a coloured graph with
the union of their figures. -/
theorem exists_union_boxes (γ₁ : GraphColours Γ₁ A) (γ₂ : GraphColours Γ₂ A)
    (h : Disjoint (boxSet Γ₁) (boxSet Γ₂)) :
    ∃ (Γ : RibbonGraph V.toCobordism) (γ : GraphColours Γ A),
      γ.figure = γ₁.figure ⊔ γ₂.figure ∧ boxSet Γ = boxSet Γ₁ ∪ boxSet Γ₂ := by
  obtain ⟨γ, hγ⟩ := exists_colours_unionGraph h γ₁ γ₂
  exact ⟨_, γ, hγ, boxSet_unionGraph h⟩

end Union

end ShortProofs.SurgeryHQFT

end
