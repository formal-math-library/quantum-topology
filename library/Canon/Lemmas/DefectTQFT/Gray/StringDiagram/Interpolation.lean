/-
String diagrams with the same labels at every height are interpolated.
-/
import Canon.Lemmas.DefectTQFT.Gray.StringDiagram.Sweep

/-!
# Interpolation of string diagrams

If the vertical segments of two string diagrams have the same labels in the same order, then the
positions can be moved along straight lines from the first diagram to the second one.

* `StringDiagram.pairing l m`: the list of the labels with both positions.
* `StringDiagram.IsSweep.mix`: the diagrams between two diagrams with the same labels.
-/

open CategoryTheory Set Filter Topology
open scoped unitInterval ContDiff

universe u

namespace DefectTQFT.StringDiagram

variable {D : DefectData₃.{u}} {a b : D.D3}
  {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}

namespace Near

variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] {ε : ℝ}
  {w : StratumLabel G → List (D.D2 × ℤˣ)} {l m : List (E × StratumLabel G)}

theorem map (h : Near ε w l m) {f : E → F} {δ : ℝ}
    (hf : ∀ x y, dist x y < ε → dist (f x) (f y) < δ) :
    Near δ w (l.map (Prod.map f id)) (m.map (Prod.map f id)) := by
  induction h with
  | nil => exact .nil
  | @cons p l B m hB hε _ ih =>
    rw [List.map_append]
    refine .cons ?_ (List.forall_mem_map.2 fun q hq => hf _ _ (hε q hq)) ih
    rw [List.map_map]
    exact hB

theorem eq_nil (h : Near ε w ([] : List (E × StratumLabel G)) m) : m = [] := by
  cases h; rfl

theorem exists_of_cons {p : E × StratumLabel G} (h : Near ε w (p :: l) m) :
    ∃ B m', m = B ++ m' ∧ B.map Prod.snd = (w p.2).map .line ∧ (∀ q ∈ B, dist q.1 p.1 < ε) ∧
      Near ε w l m' := by
  cases h with
  | cons hB hε h => exact ⟨_, _, rfl, hB, hε, h⟩

/-- Positions in a product are near if both their components are. -/
theorem prod : ∀ {l m : List ((E × F) × StratumLabel G)},
    Near ε w (l.map (Prod.map Prod.fst id)) (m.map (Prod.map Prod.fst id)) →
    Near ε w (l.map (Prod.map Prod.snd id)) (m.map (Prod.map Prod.snd id)) → Near ε w l m
  | [], m, h, _ => by
    rw [List.map_eq_nil_iff.1 h.eq_nil]
    exact .nil
  | p :: l, m, h, h' => by
    obtain ⟨B, m₁, e, hB, hε, h⟩ := h.exists_of_cons
    obtain ⟨B', m₁', e', hB', hε', h'⟩ := h'.exists_of_cons
    obtain ⟨A, n, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 e
    obtain ⟨A', n', e, rfl, rfl⟩ := List.map_eq_append_iff.1 e'
    obtain ⟨rfl, rfl⟩ := List.append_inj e (by
      simpa using congrArg List.length (hB.trans hB'.symm))
    refine .cons (by rwa [List.map_map] at hB) (fun q hq => ?_) (prod h h')
    exact max_lt (List.forall_mem_map.1 hε q hq) (List.forall_mem_map.1 hε' q hq)

/-- A line goes on as one line. -/
theorem exists_of_line {c : D.D2 × ℤˣ} (hw : w (.line c) = [c]) {x : E} (h : Near ε w l m)
    (hx : (x, .line c) ∈ l) : ∃ y, (y, .line c) ∈ m ∧ dist y x < ε := by
  induction h with
  | nil => exact absurd hx List.not_mem_nil
  | @cons p l B m hB hε _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [hw] at hB
      obtain ⟨⟨y, k⟩, rfl, rfl⟩ := List.map_eq_singleton_iff.1 hB
      exact ⟨y, List.mem_cons_self, hε _ List.mem_cons_self⟩
    · obtain ⟨y, hy, h⟩ := ih hx
      exact ⟨y, List.mem_append_right _ hy, h⟩

end Near

/-- The strata of two lists with the same labels, with both positions. -/
def pairing (l m : List (ℝ × StratumLabel G)) : List ((ℝ × ℝ) × StratumLabel G) :=
  List.zipWith (fun p q => ((p.1, q.1), p.2)) l m

theorem map_pairing : ∀ {l m : List (ℝ × StratumLabel G)}, l.map Prod.snd = m.map Prod.snd →
    (pairing l m).map (Prod.map Prod.fst id) = l ∧ (pairing l m).map (Prod.map Prod.snd id) = m
  | [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := map_pairing h.2
    exact ⟨congrArg _ h1, congrArg₂ List.cons (Prod.ext rfl h.1) h2⟩

theorem map_snd_pairing {l m : List (ℝ × StratumLabel G)} (h : l.map Prod.snd = m.map Prod.snd)
    {E : Type*} (f : ℝ × ℝ → E) :
    ((pairing l m).map (Prod.map f id)).map Prod.snd = l.map Prod.snd := by
  conv_rhs => rw [← (map_pairing h).1]
  rw [List.map_map, List.map_map]
  rfl

theorem mem_of_mem_pairing {l m : List (ℝ × StratumLabel G)} (h : l.map Prod.snd = m.map Prod.snd)
    {p : (ℝ × ℝ) × StratumLabel G} (hp : p ∈ pairing l m) :
    (p.1.1, p.2) ∈ l ∧ (p.1.2, p.2) ∈ m := by
  have h1 := List.mem_map_of_mem (f := Prod.map Prod.fst id) hp
  have h2 := List.mem_map_of_mem (f := Prod.map Prod.snd id) hp
  rw [(map_pairing h).1] at h1
  rw [(map_pairing h).2] at h2
  exact ⟨h1, h2⟩

/-- The number that divides the way from `x.1` to `x.2` in the ratio `t`. -/
def mix (t : ℝ) (x : ℝ × ℝ) : ℝ :=
  (1 - t) * x.1 + t * x.2

theorem mix_lt_mix {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x y : ℝ × ℝ} (h1 : x.1 < y.1)
    (h2 : x.2 < y.2) : mix t x < mix t y := by
  rcases ht.2.eq_or_lt with rfl | h
  · simpa [mix] using h2
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 (sub_pos.2 h))
      (mul_le_mul_of_nonneg_left h2.le ht.1)

theorem dist_mix_lt {t ε : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x y : ℝ × ℝ} (h : dist x y < ε) :
    dist (mix t x) (mix t y) < ε := by
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at h
  have h1 := mix_lt_mix ht (x := x) (y := (y.1 + ε, y.2 + ε)) (by linarith) (by linarith)
  have h2 := mix_lt_mix ht (x := y) (y := (x.1 + ε, x.2 + ε)) (by linarith) (by linarith)
  simp only [mix] at h1 h2
  rw [Real.dist_eq, abs_lt, mix, mix]
  constructor <;> linarith

theorem mix_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : ℝ × ℝ} (h1 : x.1 ∈ Ioo (0 : ℝ) 1)
    (h2 : x.2 ∈ Ioo (0 : ℝ) 1) : mix t x ∈ Ioo (0 : ℝ) 1 := by
  have h3 := mix_lt_mix ht (x := (0, 0)) (y := x) h1.1 h2.1
  have h4 := mix_lt_mix ht (x := x) (y := (1, 1)) h1.2 h2.2
  simp only [mix] at h3 h4
  constructor <;> rw [mix] <;> linarith

namespace IsSweep

variable {f g : SurfaceWord D a b} {P Q : ℝ → List (ℝ × StratumLabel G)}

/-- Near a point of a line there is only one line. -/
theorem eventually_eq_of_mem (H : IsSweep f g P) {x y : ℝ} {c : D.D2 × ℤˣ}
    (h : (x, .line c) ∈ P y) : ∃ γ : ℝ → ℝ, ContDiff ℝ ∞ γ ∧ γ y = x ∧ ∃ ε > 0, ∀ᶠ z in 𝓝 y,
      ∀ t, dist t x < ε → (t, .line c) ∈ P z → t = γ z := by
  obtain ⟨γ, hγ, hγx, h⟩ := H.eventually_line ((H.slice y).mem_iff.1 h).1
  rw [nhds_prod_eq, eventually_prod_iff] at h
  obtain ⟨p, hp, q, hq, h⟩ := h
  obtain ⟨ε, hε, hq⟩ := Metric.eventually_nhds_iff.1 hq
  refine ⟨γ, hγ, hγx, ε, hε, hp.mono fun z hz t ht htz => ?_⟩
  have h1 : (paint a (P z) t).dim = 1 := congrArg StratumLabel.dim ((H.slice z).mem_iff.1 htz).1
  rw [h hz (hq ht)] at h1
  exact dim_paint_line.2.1 h1

variable (H : IsSweep f g P) (K : IsSweep f g Q) (e : ∀ y, (P y).map Prod.snd = (Q y).map Prod.snd)
include H K e

theorem pairwise_pairing (y : ℝ) :
    (pairing (P y) (Q y)).Pairwise fun p q => p.1.1 < q.1.1 ∧ p.1.2 < q.1.2 := by
  have h1 := (H.slice y).sorted
  have h2 := (K.slice y).sorted
  rw [← (map_pairing (e y)).1, List.pairwise_map] at h1
  rw [← (map_pairing (e y)).2, List.pairwise_map] at h2
  exact h1.and h2

theorem near_pairing (y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∀ᶠ z in 𝓝[>] y, Near ε StratumLabel.source (pairing (P y) (Q y)) (pairing (P z) (Q z))) ∧
      ∀ᶠ z in 𝓝[<] y, Near ε StratumLabel.target (pairing (P y) (Q y)) (pairing (P z) (Q z)) := by
  have key : ∀ {w : StratumLabel G → List (D.D2 × ℤˣ)} {z : ℝ}, Near ε w (P y) (P z) →
      Near ε w (Q y) (Q z) → Near ε w (pairing (P y) (Q y)) (pairing (P z) (Q z)) := fun h h' =>
    .prod (by rwa [(map_pairing (e _)).1, (map_pairing (e _)).1])
      (by rwa [(map_pairing (e _)).2, (map_pairing (e _)).2])
  exact ⟨((H.near_right y hε).and (K.near_right y hε)).mono fun z hz => key hz.1 hz.2,
    ((H.near_left y hε).and (K.near_left y hε)).mono fun z hz => key hz.1 hz.2⟩

theorem eq_of_mem_pairing {y : ℝ} {p q : (ℝ × ℝ) × StratumLabel G}
    (hp : p ∈ pairing (P y) (Q y)) (hq : q ∈ pairing (P y) (Q y)) {F : ℝ × ℝ → ℝ}
    (hF : ∀ x y, x.1 < y.1 → x.2 < y.2 → F x < F y) (h : F p.1 = F q.1) : p = q := by
  have : Std.Symm fun p q : (ℝ × ℝ) × StratumLabel G => F p.1 ≠ F q.1 := ⟨fun _ _ => Ne.symm⟩
  have hne : (pairing (P y) (Q y)).Pairwise fun p q => F p.1 ≠ F q.1 :=
    (pairwise_pairing H K e y).imp fun h => (hF _ _ h.1 h.2).ne
  by_contra hpq
  exact hne.forall hp hq hpq h

/-- Lines with the same label go on together. -/
theorem eventually_exists_of_line {y : ℝ} {x : ℝ × ℝ} {c : D.D2 × ℤˣ}
    (h : (x, .line c) ∈ pairing (P y) (Q y)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 y, ∃ q, (q, .line c) ∈ pairing (P z) (Q z) ∧ dist q x < ε := by
  rw [← nhdsLT_sup_nhdsGE, ← Ioi_insert, nhdsWithin_insert, eventually_sup, eventually_sup]
  exact ⟨(near_pairing H K e y hε).2.mono fun z hz => hz.exists_of_line rfl h,
    eventually_pure.2 ⟨x, h, by rwa [dist_self]⟩,
    (near_pairing H K e y hε).1.mono fun z hz => hz.exists_of_line rfl h⟩

/-- **The diagrams between two diagrams with the same labels.** -/
theorem mix {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsSweep f g fun y => (pairing (P y) (Q y)).map (Prod.map (mix t) id) where
  slice y := by
    refine ⟨List.pairwise_map.2 ((pairwise_pairing H K e y).imp fun h => mix_lt_mix ht h.1 h.2), ?_,
      List.forall_mem_map.2 fun p hp => ?_⟩
    · rw [map_snd_pairing (e y)]
      exact (H.slice y).joins
    · obtain ⟨h1, h2⟩ := mem_of_mem_pairing (e y) hp
      exact ⟨mix_mem ht ((H.slice y).mem _ h1).1 ((K.slice y).mem _ h2).1, ((H.slice y).mem _ h1).2⟩
  near_right y ε hε := (near_pairing H K e y hε).1.mono fun z hz => hz.map fun _ _ => dist_mix_lt ht
  near_left y ε hε := (near_pairing H K e y hε).2.mono fun z hz => hz.map fun _ _ => dist_mix_lt ht
  smooth {y x c} h := by
    obtain ⟨⟨q, k⟩, hp, e1⟩ := List.mem_map.1 h
    rw [Prod.map_apply, Prod.mk.injEq, id_eq] at e1
    obtain ⟨rfl, rfl⟩ := e1
    obtain ⟨h1, h2⟩ := mem_of_mem_pairing (e y) hp
    obtain ⟨γ₁, hγ₁, hγ₁q, ε₁, hε₁, h1⟩ := H.eventually_eq_of_mem h1
    obtain ⟨γ₂, hγ₂, hγ₂q, ε₂, hε₂, h2⟩ := K.eventually_eq_of_mem h2
    refine ⟨fun z => StringDiagram.mix t (γ₁ z, γ₂ z), (contDiff_const.mul hγ₁).add
      (contDiff_const.mul hγ₂), congrArg _ (Prod.ext hγ₁q hγ₂q), ?_⟩
    filter_upwards [h1, h2, eventually_exists_of_line H K e hp (lt_min hε₁ hε₂)]
      with z h1 h2 ⟨r, hr, hrq⟩
    rw [Prod.dist_eq, max_lt_iff] at hrq
    obtain ⟨hr1, hr2⟩ := mem_of_mem_pairing (e z) hr
    rw [← h1 r.1 (hrq.1.trans_le (min_le_left _ _)) hr1,
      ← h2 r.2 (hrq.2.trans_le (min_le_right _ _)) hr2]
    exact List.mem_map_of_mem (f := Prod.map (StringDiagram.mix t) id) hr
  vertex_unique y := by
    refine List.forall_mem_map.2 fun p hp => List.forall_mem_map.2 fun q hq hpd hqd => ?_
    have := H.vertex_unique y _ (mem_of_mem_pairing (e y) hp).1 _ (mem_of_mem_pairing (e y) hq).1
      hpd hqd
    rw [eq_of_mem_pairing H K e hp hq (fun _ _ h _ => h) (Prod.mk.inj this).1]
  ends := by
    obtain ⟨δ, hδ, h1, h0⟩ := H.ends
    obtain ⟨δ', hδ', h1', h0'⟩ := K.ends
    refine ⟨min δ δ', lt_min hδ hδ', fun y hy => ?_, fun y hy => ?_⟩
    · rw [h1 y (by linarith [min_le_left δ δ']), h1' y (by linarith [min_le_right δ δ'])]
    · rw [h0 y (by linarith [min_le_left δ δ']), h0' y (by linarith [min_le_right δ δ'])]
  right := (map_snd_pairing (e 1) _).trans H.right
  left := (map_snd_pairing (e 0) _).trans H.left

/-- The position in the second diagram is a continuous function on the lines and vertices of the
first one. -/
theorem continuousOn_of_pairing {μ : (Fin 2 → I) → I}
    (hμ : ∀ q, (sweepDiagram a P q).dim < 2 →
      (((q 0 : ℝ), (μ q : ℝ)), sweepDiagram a P q) ∈ pairing (P (q 1)) (Q (q 1))) :
    ContinuousOn μ {q | (sweepDiagram a P q).dim < 2} := by
  intro q₀ hq₀
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨η, hη, hη0⟩ : ∃ η, (∀ p ∈ P (q₀ 1), dist p.1 (q₀ 0) < η → p.1 = q₀ 0) ∧ 0 < η := by
    have : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ p ∈ {p | p ∈ P (q₀ 1)}, dist p.1 (q₀ 0) < η → p.1 = q₀ 0 :=
      (eventually_all_finite (List.finite_toSet _)).2 fun p hp => by
        by_cases h : p.1 = q₀ 0
        · exact .of_forall fun _ _ => h
        · exact ((gt_mem_nhds (dist_pos.2 h)).filter_mono nhdsWithin_le_nhds).mono
            fun η hη h' => absurd h' hη.not_gt
    exact (this.and self_mem_nhdsWithin).exists
  have hδ : 0 < min ε (η / 2) := lt_min hε (half_pos hη0)
  have h1 : ∀ᶠ z : ℝ in 𝓝 (q₀ 1 : ℝ), ∀ p ∈ pairing (P z) (Q z),
      ∃ r ∈ pairing (P (q₀ 1)) (Q (q₀ 1)), dist p.1 r.1 < min ε (η / 2) := by
    rw [← nhdsLT_sup_nhdsGE, ← Ioi_insert, nhdsWithin_insert, eventually_sup, eventually_sup]
    exact ⟨(near_pairing H K e _ hδ).2.mono fun z hz => hz.exists_near,
      eventually_pure.2 fun p hp => ⟨p, hp, by rwa [dist_self]⟩,
      (near_pairing H K e _ hδ).1.mono fun z hz => hz.exists_near⟩
  have h2 : Tendsto (fun q : Fin 2 → I => (q 1 : ℝ)) (𝓝 q₀) (𝓝 (q₀ 1)) :=
    Continuous.tendsto (by fun_prop) q₀
  have h3 : ∀ᶠ q : Fin 2 → I in 𝓝 q₀, dist (q 0 : ℝ) (q₀ 0) < η / 2 :=
    Metric.tendsto_nhds.1 (Continuous.tendsto (by fun_prop) q₀) _ (half_pos hη0)
  filter_upwards [nhdsWithin_le_nhds (h2.eventually h1), nhdsWithin_le_nhds h3, self_mem_nhdsWithin]
    with q h1 h3 hq
  obtain ⟨r, hr, hd⟩ := h1 _ (hμ q hq)
  rw [Prod.dist_eq, max_lt_iff] at hd
  have hr0 : r.1.1 = q₀ 0 := by
    refine hη _ (mem_of_mem_pairing (e _) hr).1 ((dist_triangle_left _ _ (q 0 : ℝ)).trans_lt ?_)
    linarith [hd.1, min_le_right ε (η / 2)]
  rw [eq_of_mem_pairing H K e hr (hμ q₀ hq₀) (fun _ _ h _ => h) hr0] at hd
  exact hd.2.trans_le (min_le_left _ _)

end IsSweep

end DefectTQFT.StringDiagram
