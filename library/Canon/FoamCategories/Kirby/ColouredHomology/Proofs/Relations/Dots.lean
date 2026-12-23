/-
Dots on stacks of plane pictures and dots with births and deaths.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Padded
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Sheets

/-!
# Dots through births and deaths

A dot on one of the two pieces of a stack is a dot on the sheet of the stack to which the piece
belongs, and the map depends on the sheet only.  So a dot passes through a birth and a death along
an old parallel, and dots on the two parallels of a pair agree after the birth and before the
death.

## Main definitions and results

* `FoamCat.KirbyColour.IsStacked.exists_dot_lower`, `IsStacked.exists_dot_upper`: dots of stacks.
* `FoamCat.KirbyColour.parallelDot_comp_birthMap`, `FoamCat.KirbyColour.deathMap_comp_parallelDot`:
  dots pass through.
* `FoamCat.KirbyColour.parallelDot_pair_comp_birthMap`,
  `FoamCat.KirbyColour.deathMap_comp_parallelDot_pair`: dots of a new pair.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

attribute [local instance] Lasagna.optionOrder

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {m mid m' : Fin n → ℕ} {κ κ₁ κ₂ : Type} [Finite κ] [Finite κ₁] [Finite κ₂]
  {comp : κ → Fin n} {comp₁ : κ₁ → Fin n} {comp₂ : κ₂ → Fin n}
  {d₁ d₂ d : ℝ} {c : κ → ℝ → ℝ × ℝ} {P : κ₁ → ℝ → ℝ × ℝ} {Q : κ₂ → ℝ → ℝ × ℝ}
  {f₁ : κ₁ → κ} {φ₁ : κ₁ → ℝ → ℝ} {f₂ : κ₂ → κ} {φ₂ : κ₂ → ℝ → ℝ}
  {R : Type} [CommRing R] {N : ℕ} (A : Lasagna.Theory.{0} R N) {p : ℤ × ℤ}

/-- The dotted diagrams of a picture with the dot on the sheet of the curve `α`. -/
def IsSheetDotting (T : Knot.Tube L) (d : ℝ) (comp : κ → Fin n) (c : κ → ℝ → ℝ × ℝ) (α : κ)
    (F : Lasagna.Diagram (fun b : Option Unit => b.elim Lasagna.roundUnknot fun _ =>
      framedCable T m) (framedCable T m')) : Prop :=
  ∃ D : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m'),
    (∀ q, (D.ball ()).toFun q = levelRadius d 0 • q) ∧
    D.surface.HasShape T.toSphere (planarShape d comp c) ∧
    D.IsDottedOn F ∧ (F.ball none).toFun 0 ∈ curveSheet T d (comp α) (c α)

omit [Finite κ] in
/-- **The map of a dot depends on its sheet only.** -/
theorem IsPlanar.dotMap_eq_of_sheet (h : IsPlanar d m m' comp c) {α : κ}
    {F F' : Lasagna.Diagram (fun b : Option Unit => b.elim Lasagna.roundUnknot fun _ =>
      framedCable T m) (framedCable T m')}
    (hF : IsSheetDotting T d comp c α F) (hF' : IsSheetDotting T d comp c α F')
    (x : A.space Lasagna.roundUnknot p) : A.dotMap F x = A.dotMap F' x := by
  obtain ⟨D, hb, hD, hDF, hc⟩ := hF
  obtain ⟨D', hb', hD', hDF', hc'⟩ := hF'
  exact A.dotMap_eq_of_slide (hDF'.congr (fun _ q _ => (hb' q).trans (hb q).symm)
    (hD.carrier_eq.trans hD'.carrier_eq.symm) (hD.frames_eq.trans hD'.frames_eq.symm)
    (hD.normal_eq.trans hD'.normal_eq.symm)) hDF (h.isPreconnected_sheet α)
    (h.sheet_subset hb hD α) hc' hc x

/-- The straight picture has the map of the dot on each sheet. -/
theorem exists_sheetDotting (T : Knot.Tube L) (a : Parallel m) :
    ∃ F, IsSheetDotting (m := m) (m' := m) T 1 Sigma.fst (straightCurve 1) a F ∧
      ∀ {p : ℤ × ℤ} (x : A.space Lasagna.roundUnknot p), parallelDot T A a x = A.dotMap F x :=
  ⟨(exists_parallelDotting T a).choose, (exists_parallelDotting T a).choose_spec,
    fun _ => rfl⟩

namespace IsStacked

variable (h : IsStacked d₁ d₂ comp comp₁ comp₂ c P Q f₁ φ₁ f₂ φ₂)

include h

omit [Finite κ] [Finite κ₁] [Finite κ₂] in
/-- Inner parameters of a piece are inner parameters of the stack. -/
theorem mem_Ioo₁ (β : κ₁) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) : φ₁ β v ∈ Ioo (0 : ℝ) 1 :=
  have hm : StrictMono (φ₁ β) := strictMono_of_deriv_pos (h.deriv₁_pos β)
  ⟨(h.mem₁ β 0 (by simp)).1.trans_lt (hm hv.1), (hm hv.2).trans_le (h.mem₁ β 1 (by simp)).2⟩

omit [Finite κ] [Finite κ₁] [Finite κ₂] in
/-- Inner parameters of a piece are inner parameters of the stack. -/
theorem mem_Ioo₂ (γ : κ₂) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) : φ₂ γ v ∈ Ioo (0 : ℝ) 1 :=
  have hm : StrictMono (φ₂ γ) := strictMono_of_deriv_pos (h.deriv₂_pos γ)
  ⟨(h.mem₂ γ 0 (by simp)).1.trans_lt (hm hv.1), (hm hv.2).trans_le (h.mem₂ γ 1 (by simp)).2⟩

omit [Finite κ] [Finite κ₁] [Finite κ₂] in
/-- The sheet of a lower piece, scaled into the stack. -/
theorem smul_mem_sheet₁ {β : κ₁} {x : E4} (hx : x ∈ curveSheet T d₁ (comp₁ β) (P β)) :
    levelRadius d₂ 0 • x ∈ curveSheet T (d₁ + d₂) (comp (f₁ β)) (c (f₁ β)) := by
  obtain ⟨⟨v, t⟩, ⟨hv, -⟩, rfl⟩ := hx
  refine ⟨(φ₁ β v, t), ⟨h.mem_Ioo₁ β hv, mem_univ _⟩, ?_⟩
  simp only [sweptPoint, h.comp₁_eq, h.eq₁ β v (Ioo_subset_Icc_self hv),
    (levelRadius_add d₁ d₂ _).1, Lasagna.shellMap, smul_smul]

omit [Finite κ] [Finite κ₁] [Finite κ₂] in
/-- The sheet of an upper piece in the stack. -/
theorem mem_sheet₂ {γ : κ₂} {x : E4} (hx : x ∈ curveSheet T d₂ (comp₂ γ) (Q γ)) :
    x ∈ curveSheet T (d₁ + d₂) (comp (f₂ γ)) (c (f₂ γ)) := by
  obtain ⟨⟨v, t⟩, ⟨hv, -⟩, rfl⟩ := hx
  refine ⟨(φ₂ γ v, t), ⟨h.mem_Ioo₂ γ hv, mem_univ _⟩, ?_⟩
  simp only [sweptPoint, h.comp₂_eq, h.eq₂ γ v (Ioo_subset_Icc_self hv),
    (levelRadius_add d₁ d₂ _).2]

variable (hP : IsPlanar d₁ m mid comp₁ P) (hQ : IsPlanar d₂ mid m' comp₂ Q)

include hP hQ

omit [Finite κ₁] in
/-- **A dot on the lower piece** is a dot on its sheet of the stack. -/
theorem exists_dot_lower (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) {β : κ₁}
    {F₁ : Lasagna.Diagram (fun b : Option Unit => b.elim Lasagna.roundUnknot fun _ =>
      framedCable T m) (framedCable T mid)}
    (hF₁ : IsSheetDotting T d₁ comp₁ P β F₁) :
    ∃ F, IsSheetDotting (m' := m') T (d₁ + d₂) comp c (f₁ β) F ∧
      ∀ {p : ℤ × ℤ} (x : A.space Lasagna.roundUnknot p),
        hQ.map A T hd₂ ∘ₗ A.dotMap F₁ x = A.dotMap F x := by
  obtain ⟨D₁, hb₁, hD₁, hDF₁, hc⟩ := hF₁
  obtain ⟨hb, hD⟩ :=
    ((h.isPlanar hP hQ hd₁ hd₂).exists_diagram T (add_pos hd₁ hd₂)).choose_spec
  obtain ⟨hb₂, hD₂⟩ := (hQ.exists_diagram T hd₂).choose_spec
  have hins := Lasagna.Shape.isInsertion hb₁ hb₂ hb
    (by rw [(levelRadius_add d₁ d₂ 0).1, mul_comm]) hD₁ hD₂ hD (h.planarShape_eq hP hQ)
  obtain ⟨F, hDF, hFb, hmap⟩ := A.exists_dotMap_inner hins hDF₁
  refine ⟨F, ⟨_, hb, hD, hDF, ?_⟩, fun x => hmap x⟩
  rw [hFb (mem_closedBall_self zero_le_one), comp_apply, hb₂]
  exact h.smul_mem_sheet₁ hc

omit [Finite κ₂] in
/-- **A dot on the upper piece** is a dot on its sheet of the stack. -/
theorem exists_dot_upper (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) {γ : κ₂}
    {F₂ : Lasagna.Diagram (fun b : Option Unit => b.elim Lasagna.roundUnknot fun _ =>
      framedCable T mid) (framedCable T m')}
    (hF₂ : IsSheetDotting T d₂ comp₂ Q γ F₂) :
    ∃ F, IsSheetDotting (m := m) T (d₁ + d₂) comp c (f₂ γ) F ∧
      ∀ {p : ℤ × ℤ}, Even p.1 → ∀ x : A.space Lasagna.roundUnknot p,
        A.dotMap F₂ x ∘ₗ hP.map A T hd₁ = A.dotMap F x := by
  obtain ⟨D₂, hb₂, hD₂, hDF₂, hc⟩ := hF₂
  obtain ⟨hb, hD⟩ :=
    ((h.isPlanar hP hQ hd₁ hd₂).exists_diagram T (add_pos hd₁ hd₂)).choose_spec
  obtain ⟨hb₁, hD₁⟩ := (hP.exists_diagram T hd₁).choose_spec
  have hins := Lasagna.Shape.isInsertion hb₁ hb₂ hb
    (by rw [(levelRadius_add d₁ d₂ 0).1, mul_comm]) hD₁ hD₂ hD (h.planarShape_eq hP hQ)
  obtain ⟨F, hDF, hFb, hmap⟩ := A.exists_dotMap_outer hins hDF₂
  refine ⟨F, ⟨_, hb, hD, hDF, ?_⟩, fun hp x => hmap hp x⟩
  rw [hFb]
  exact h.mem_sheet₂ hc

end IsStacked

variable {i : Fin n} {j : ℕ} (T)

/-- **A dot passes through a birth.** -/
theorem parallelDot_comp_birthMap (hj : j ≤ m i) (a : Parallel m) (hp : Even p.1)
    (x : A.space Lasagna.roundUnknot p) :
    parallelDot T A (newParallel i j a) x ∘ₗ birthMap A T hj rfl =
      birthMap A T hj rfl ∘ₗ parallelDot T A a x := by
  obtain ⟨q, l, y, h⟩ := exists_isLayer hj
  obtain ⟨⟨hB, hd, eB, -⟩, ⟨hU, hd', eU, -⟩⟩ :=
    h.exists_isPlanar_padded A T (b := 1) (a := 1) one_pos one_pos
  obtain ⟨F₀, hF₀, e₀⟩ := exists_sheetDotting A T a
  obtain ⟨F₁, hF₁, e₁⟩ := exists_sheetDotting A T (newParallel i j a)
  have s₁ := h.isStacked_padded_below (D := 1 + 1) (b := 0) le_rfl (by norm_num) one_pos
  have s₂ := h.isStacked_padded_above (D := 1 + 1) (b := 1 + 0) (by norm_num) (by norm_num) one_pos
  obtain ⟨G₁, hG₁, g₁⟩ := s₁.exists_dot_lower A (isPlanar_straight one_pos) hU one_pos hd' hF₀
  obtain ⟨G₂, hG₂, g₂⟩ := s₂.exists_dot_upper A hB (isPlanar_straight one_pos) hd one_pos hF₁
  have e3 : (1 : ℝ) + (1 + 1) = 1 + 1 + 1 := by ring
  have hC := s₂.isPlanar hB (isPlanar_straight one_pos) hd one_pos
  rw [e3] at hG₁
  simp only [splitParallel_new, Sum.elim_inl] at hG₂
  rw [e₀, e₁, ← eU, g₁, eU, ← eB, g₂ hp]
  exact hC.dotMap_eq_of_sheet A hG₂ hG₁ x

/-- **A dot passes through a death.** -/
theorem deathMap_comp_parallelDot (hj : j ≤ m i) (a : Parallel m) (hp : Even p.1)
    (x : A.space Lasagna.roundUnknot p) :
    parallelDot T A a x ∘ₗ deathMap A T hj rfl =
      deathMap A T hj rfl ∘ₗ parallelDot T A (newParallel i j a) x := by
  obtain ⟨q, l, y, h⟩ := exists_isLayer hj
  obtain ⟨⟨hB, hd, -, eB⟩, ⟨hU, hd', -, eU⟩⟩ :=
    h.exists_isPlanar_padded A T (b := 1) (a := 1) one_pos one_pos
  obtain ⟨F₀, hF₀, e₀⟩ := exists_sheetDotting A T a
  obtain ⟨F₁, hF₁, e₁⟩ := exists_sheetDotting A T (newParallel i j a)
  have s₁ := (h.isStacked_padded_below (D := 1 + 1) (b := 0) le_rfl (by norm_num) one_pos).flip
  have s₂ := (h.isStacked_padded_above (D := 1 + 1) (b := 1 + 0) (by norm_num) (by norm_num)
    one_pos).flip
  simp only [flipCurve_straightCurve] at s₁ s₂
  obtain ⟨G₁, hG₁, g₁⟩ := s₁.exists_dot_upper A hU.flip (isPlanar_straight one_pos) hd' one_pos hF₀
  obtain ⟨G₂, hG₂, g₂⟩ := s₂.exists_dot_lower A (isPlanar_straight one_pos) hB.flip one_pos hd hF₁
  have e3 : (1 : ℝ) + (1 + 1) = 1 + 1 + 1 := by ring
  have hC := s₂.isPlanar (isPlanar_straight one_pos) hB.flip one_pos hd
  simp only [e3] at hG₁ hG₂ hC
  simp only [splitParallel_new, Sum.elim_inl] at hG₂
  rw [e₀, e₁, ← eU, g₁ hp, eU, ← eB, g₂]
  exact hC.dotMap_eq_of_sheet A hG₁ hG₂ x

/-- **The dots of a new pair agree.** -/
theorem parallelDot_pair_comp_birthMap (hj : j ≤ m i) (hp : Even p.1)
    (x : A.space Lasagna.roundUnknot p) :
    parallelDot T A (pairParallel hj false) x ∘ₗ birthMap A T hj rfl =
      parallelDot T A (pairParallel hj true) x ∘ₗ birthMap A T hj rfl := by
  obtain ⟨q, l, y, h⟩ := exists_isLayer hj
  obtain ⟨F₀, hF₀, e₀⟩ := exists_sheetDotting A T (pairParallel hj false)
  obtain ⟨F₁, hF₁, e₁⟩ := exists_sheetDotting A T (pairParallel hj true)
  have s := h.isStacked_padded_above (D := 1) (b := 0) le_rfl (by norm_num) one_pos
  rw [paddedCurve_layer] at s
  obtain ⟨G₀, hG₀, g₀⟩ := s.exists_dot_upper A h.isPlanar (isPlanar_straight one_pos) one_pos
    one_pos hF₀
  obtain ⟨G₁, hG₁, g₁⟩ := s.exists_dot_upper A h.isPlanar (isPlanar_straight one_pos) one_pos
    one_pos hF₁
  simp only [splitParallel_pair, Sum.elim_inr] at hG₀ hG₁
  rw [e₀, e₁, ← h.map_eq_birthMap A T rfl, g₀ hp, g₁ hp]
  exact (s.isPlanar h.isPlanar (isPlanar_straight one_pos) one_pos one_pos).dotMap_eq_of_sheet A
    hG₀ hG₁ x

/-- **The dots of a pair agree before its death.** -/
theorem deathMap_comp_parallelDot_pair (hj : j ≤ m i) (x : A.space Lasagna.roundUnknot p) :
    deathMap A T hj rfl ∘ₗ parallelDot T A (pairParallel hj false) x =
      deathMap A T hj rfl ∘ₗ parallelDot T A (pairParallel hj true) x := by
  obtain ⟨q, l, y, h⟩ := exists_isLayer hj
  obtain ⟨F₀, hF₀, e₀⟩ := exists_sheetDotting A T (pairParallel hj false)
  obtain ⟨F₁, hF₁, e₁⟩ := exists_sheetDotting A T (pairParallel hj true)
  have s := (h.isStacked_padded_above (D := 1) (b := 0) le_rfl (by norm_num) one_pos).flip
  rw [paddedCurve_layer] at s
  simp only [flipCurve_straightCurve] at s
  obtain ⟨G₀, hG₀, g₀⟩ := s.exists_dot_lower A (isPlanar_straight one_pos) h.isPlanar_flip one_pos
    one_pos hF₀
  obtain ⟨G₁, hG₁, g₁⟩ := s.exists_dot_lower A (isPlanar_straight one_pos) h.isPlanar_flip one_pos
    one_pos hF₁
  simp only [splitParallel_pair, Sum.elim_inr] at hG₀ hG₁
  rw [e₀, e₁, ← h.map_flip_eq_deathMap A T rfl, g₀, g₁]
  exact (s.isPlanar (isPlanar_straight one_pos) h.isPlanar_flip one_pos one_pos).dotMap_eq_of_sheet
    A hG₀ hG₁ x

end FoamCat.KirbyColour

end
