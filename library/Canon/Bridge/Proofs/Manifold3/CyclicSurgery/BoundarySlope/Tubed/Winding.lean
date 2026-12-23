/-
The parts of the outer side on both sides of the bands are injective in it.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Turning
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Tubed.Cuts
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible
import Mathlib.Tactic.LinearCombination

/-!
# Slope circles in the outer side

An angle on the solid part that goes round a nonzero number of times on the slope shows that the
bands are injective below height one; a slope circle that is injective in the manifold shows it
above.  So both sides of the bands, and the circles, are injective in the outer side.

## Main results

* `CyclicSurgery.TubedPosition.isPi1Injective_compl_bands`: off the bands it is injective.
* `CyclicSurgery.TubedPosition.injective_circles`: the circles are injective.
-/

open Set Topology Real
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery.TubedPosition

/-- Injectivity of an overlap does not see the order of the two parts. -/
theorem injective_swap {X : Type*} [TopologicalSpace X] {U V Z : Set X} {hZ : U ∩ V ⊆ Z}
    {hZ' : V ∩ U ⊆ Z} (h : ∀ e : ↥(U ∩ V), Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion hZ, continuous_inclusion _⟩ : C(↥(U ∩ V), Z)) e)) (e : ↥(V ∩ U)) :
    Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion hZ', continuous_inclusion _⟩ : C(↥(V ∩ U), Z)) e) := by
  intro p q hpq
  have hcomm : V ∩ U = U ∩ V := inter_comm _ _
  exact (Canon.fundamentalGroup_map_bijective_of_homeomorph (Homeomorph.setCongr hcomm) e).1
    (h (Homeomorph.setCongr hcomm e) (by
      induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
      induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
      exact hpq))

variable {W : Type*} [TopologicalSpace W] (P : TubedPosition W)

/-- The two pieces together. -/
def manifold : Set W := P.pieceOne ∪ P.pieceTwo

theorem angleChart_mem_manifold {p : ℝ × ℝ × ℝ} (hp : 0 ≤ p.2.2) :
    P.angleChart p ∈ P.manifold := by
  rw [angleChart, manifold, mem_union, P.chart_mem_pieceOne, P.chart_mem_pieceTwo, im_exp_pow]
  exact (le_total (sin (P.num * p.2.1)) 0).imp (And.intro hp) (And.intro hp)

/-- A map is injective on loops when each loop that it makes null is null. -/
theorem injective_map_of_loops {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X)
    (h : ∀ l : Path x x, (l.map f.continuous).Homotopic (Path.refl (f x)) →
      l.Homotopic (Path.refl x)) :
    Function.Injective (FundamentalGroup.map f x) := by
  refine (Canon.fundamentalGroup_map_injective_iff _ _).2 fun q hq => ?_
  induction q using Path.Homotopic.Quotient.ind with | mk l => ?_
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.eq] at hq
  rw [← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.eq]
  exact h l hq

/-- An injective map makes no loop null but null ones. -/
theorem homotopic_refl_of_injective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} {x : X} (h : Function.Injective (FundamentalGroup.map f x)) (l : Path x x)
    (hl : (l.map f.continuous).Homotopic (Path.refl (f x))) : l.Homotopic (Path.refl x) := by
  have := (Canon.fundamentalGroup_map_injective_iff _ _).1 h (qmk l) (by
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_refl]
    exact Path.Homotopic.Quotient.eq.2 hl)
  rwa [← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.eq] at this

/-- A null loop in a set that is injective is null in the set. -/
theorem exists_null_loop {X : Type*} [TopologicalSpace X] {V : Set X}
    (hinj : ∀ z, Function.Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X)) z))
    {x : X} (hx : x ∈ V) (l : Path x x) (hlV : ∀ t, l t ∈ V) (hl : l.Homotopic (Path.refl x)) :
    ∃ m : Path (⟨x, hx⟩ : V) ⟨x, hx⟩, (∀ t, (m t : X) = l t) ∧ m.Homotopic (Path.refl _) :=
  ⟨⟨⟨fun t => ⟨l t, hlV t⟩, l.continuous.subtype_mk _⟩, Subtype.ext l.source,
    Subtype.ext l.target⟩, fun _ => rfl, homotopic_refl_of_injective (hinj _) _ hl⟩

/-- The ends of a loop whose height test keeps its sign differ by turns along the slope. -/
theorem exists_turns (L : C(I, ℝ × ℝ × ℝ)) (hL : P.angleChart (L 0) = P.angleChart (L 1))
    (h : (∀ t, 0 ≤ sin (P.num * (L t).2.1)) ∨ ∀ t, sin (P.num * (L t).2.1) ≤ 0) :
    ∃ n : ℤ, L 1 = ((L 0).1 + n * (2 * π), (L 0).2) := by
  obtain ⟨⟨n, hn⟩, ⟨k, hk⟩, hh⟩ := P.angleChart_eq_iff.1 hL.symm
  have hlt := abs_sub_lt_of_sin_sign P.num_pos ⟨fun t => (L t).2.1, by fun_prop⟩ h
  simp only [ContinuousMap.coe_mk, hk, add_sub_cancel_left] at hlt
  rw [abs_mul, abs_mul, abs_of_pos two_pi_pos, Nat.abs_cast, ← mul_assoc] at hlt
  have h1 : (P.num : ℝ) * |(k : ℝ)| < 1 := lt_of_mul_lt_mul_right (by linarith) two_pi_pos.le
  have h2 : (1 : ℝ) ≤ P.num := by exact_mod_cast P.num_pos
  have h3 : |(k : ℝ)| < 1 := by nlinarith [abs_nonneg (k : ℝ)]
  obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  exact ⟨n, Prod.ext hn (Prod.ext (by simpa using hk) hh)⟩

variable
  (hslope : ∀ (a : P.manifold) (l : Path a a) (p : ℝ × ℝ × ℝ) (n : ℤ), 0 ≤ p.2.2 →
    (∀ t : I, P.angleChart (p.1 + n * (2 * π) * t, p.2) = l t) →
    l.Homotopic (Path.refl a) → n = 0)
  (θ : C(↥(P.solid ∪ range P.chart), Circle)) {α β : ℤ}
  (hθ : ∀ p : ℝ × ℝ × ℝ, 0 ≤ p.2.2 → θ ⟨P.angleChart p, .inr ⟨_, rfl⟩⟩ =
    Circle.exp (α * p.1 + β * p.2.1))

include hθ in
/-- Homotopic paths of the solid part and the chart have one change of angle. -/
theorem angle_change {Y : Type*} [TopologicalSpace Y]
    (g : C(Y, ↥(P.solid ∪ range P.chart))) {a b : Y} {η ζ : Path a b} (h : η.Homotopic ζ)
    (L L' : C(I, ℝ × ℝ × ℝ)) (hL : ∀ t, P.angleChart (L t) = g (η t))
    (hL' : ∀ t, P.angleChart (L' t) = g (ζ t)) (h0 : ∀ t, 0 ≤ (L t).2.2)
    (h0' : ∀ t, 0 ≤ (L' t).2.2) :
    α * ((L 1).1 - (L 0).1) + β * ((L 1).2.1 - (L 0).2.1) =
      α * ((L' 1).1 - (L' 0).1) + β * ((L' 1).2.1 - (L' 0).2.1) := by
  let A (M : C(I, ℝ × ℝ × ℝ)) : C(I, ℝ) := ⟨fun t => α * (M t).1 + β * (M t).2.1, by fun_prop⟩
  have key : ∀ (γ : Path a b) (M : C(I, ℝ × ℝ × ℝ)), (∀ t, P.angleChart (M t) = g (γ t)) →
      (∀ t, 0 ≤ (M t).2.2) → ∀ t, Circle.exp (A M t) = (θ.comp g) (γ t) := fun γ M hM h0 t => by
    show Circle.exp (α * (M t).1 + β * (M t).2.1) = θ (g (γ t))
    rw [← hθ (M t) (h0 t)]
    exact (congrArg θ (Subtype.ext (hM t)))
  have := angle_change_eq_of_homotopic (θ.comp g) h (A L) (A L') (key η L hL h0) (key ζ L' hL' h0')
  simp only [A, ContinuousMap.coe_mk] at this
  linarith

include hslope in
/-- A loop of the chart above height zero that is null in the manifold makes no turns. -/
theorem turns_eq_zero {a : P.manifold} (l : Path a a) (hnull : l.Homotopic (Path.refl a))
    (L : C(I, ℝ × ℝ × ℝ)) (hL : ∀ t, P.angleChart (L t) = l t) (hh : ∀ t, 0 ≤ (L t).2.2) {n : ℤ}
    (hn : L 1 = ((L 0).1 + n * (2 * π), (L 0).2)) : n = 0 := by
  let L' : C(I, ℝ × ℝ × ℝ) := ⟨fun t => ((L 0).1 + n * (2 * π) * t, (L 0).2), by fun_prop⟩
  have h0 : L' 0 = L 0 := by simp [L']
  have h1 : L' 1 = L 1 := by simp [L', hn]
  let l' : Path a a :=
    ⟨⟨fun t => ⟨P.angleChart (L' t), P.angleChart_mem_manifold (hh 0)⟩,
      (P.continuous_angleChart.comp L'.continuous).subtype_mk _⟩,
      Subtype.ext (by show P.angleChart (L' 0) = _; rw [h0, hL, l.source]),
      Subtype.ext (by show P.angleChart (L' 1) = _; rw [h1, hL, l.target])⟩
  have hS : Convex ℝ ((univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ Ici (0 : ℝ))) :=
    convex_univ.prod (convex_univ.prod (convex_Ici 0))
  have := hS.contractibleSpace ⟨L 0, trivial, trivial, hh 0⟩
  refine hslope a l' (L 0) n (hh 0) (fun t => rfl) ((Path.Homotopic.symm ?_).trans hnull)
  exact P.homotopic_of_lifts (S := (univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ Ici (0 : ℝ)))
    (fun p hp => P.angleChart_mem_manifold hp.2.2) l l' L L' hL
    (fun t => rfl) (fun t => ⟨trivial, trivial, hh t⟩) (fun t => ⟨trivial, trivial, hh 0⟩)
    h0.symm h1.symm

/-- The coordinates of a loop in the overlap of the parts below and above. -/
theorem exists_overlap_lift {a b : ℝ} {e : ↥(P.below a ∩ P.above b)} (l : Path e e) :
    ∃ L : C(I, ℝ × ℝ × ℝ), (∀ t, P.angleChart (L t) = ((l t : P.outer) : W)) ∧
      ∀ t, b < (L t).2.2 ∧ (L t).2.2 < a ∧ 0 < (L t).2.2 ∧ 0 ≤ sin (P.num * (L t).2.1) := by
  choose q hq hb ha h0 hs using fun t => P.below_inter_above (l t).2
  obtain ⟨p, hp⟩ := P.exists_angleChart_eq (q 0)
  obtain ⟨L, -, hL⟩ := P.exists_lift
    ⟨fun t => ((l t : P.outer) : W), by fun_prop⟩ (fun t => ⟨q t, hq t⟩) (hp.trans (hq 0))
  refine ⟨L, hL, fun t => ?_⟩
  have h : q t = ((Circle.exp (L t).1, Circle.exp (L t).2.1), (L t).2.2) :=
    P.isOpenEmbedding_chart.injective ((hq t).trans (hL t).symm)
  have := hb t; have := ha t; have := h0 t; have := hs t
  simp only [h, im_exp_pow] at *
  tauto

/-- A loop in the overlap that makes no turns is null there. -/
theorem homotopic_refl_overlap {a b : ℝ} {e : ↥(P.below a ∩ P.above b)} (l : Path e e)
    (L : C(I, ℝ × ℝ × ℝ)) (hL : ∀ t, P.angleChart (L t) = ((l t : P.outer) : W))
    (hin : ∀ t, b < (L t).2.2 ∧ (L t).2.2 < a ∧ 0 < (L t).2.2 ∧ 0 ≤ sin (P.num * (L t).2.1))
    (hn : L 1 = L 0) : l.Homotopic (Path.refl e) := by
  let S : Set (ℝ × ℝ × ℝ) :=
    univ ×ˢ (range (fun t => (L t).2.1) ×ˢ range fun t => (L t).2.2)
  have hS : Convex ℝ S := convex_univ.prod
    ((isPreconnected_range (by fun_prop)).convex.prod (isPreconnected_range (by fun_prop)).convex)
  have := hS.contractibleSpace ⟨L 0, trivial, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
  have hmem : ∀ p ∈ S, P.angleChart p ∈ Subtype.val '' (P.below a ∩ P.above b) := by
    rintro ⟨x, y, h⟩ ⟨-, ⟨t, rfl : _ = y⟩, ⟨u, rfl : _ = h⟩⟩
    obtain ⟨-, -, -, hs⟩ := hin t
    obtain ⟨hb, ha, h0, -⟩ := hin u
    have ho : P.angleChart (x, (L t).2.1, (L u).2.2) ∈ P.outer :=
      (P.angleChart_mem_outer _).2 (.inr hs)
    refine ⟨⟨_, ho⟩, ⟨.inr ⟨_, ha, rfl⟩, ?_, ?_⟩, rfl⟩
    · exact fun hK => h0.not_ge ((P.chart_mem_solid _).1 hK)
    · intro q hq
      rw [P.isOpenEmbedding_chart.injective hq]
      exact hb
  let T : Set W := Subtype.val '' (P.below a ∩ P.above b)
  let φ : ↥(P.below a ∩ P.above b) ≃ₜ T :=
    IsEmbedding.subtypeVal.homeomorphImage (P.below a ∩ P.above b)
  have h := P.homotopic_of_lifts hmem (l.map φ.continuous) (Path.refl _) L
    (ContinuousMap.const I (L 0)) (fun t => hL t)
    (fun t => (hL 0).trans (by rw [l.source]; rfl)) (fun t => ⟨trivial, ⟨t, rfl⟩, ⟨t, rfl⟩⟩)
    (fun _ => ⟨trivial, ⟨0, rfl⟩, ⟨0, rfl⟩⟩) rfl hn
  exact homotopic_refl_of_injective
    (Canon.fundamentalGroup_map_bijective_of_homeomorph φ e).1 l h

include hslope hθ in
/-- The parts below and above are injective in the outer side. -/
theorem injective_below_above [T2Space W] (hα : α ≠ 0)
    (hnice : ∀ y : P.outer, ∀ O ∈ 𝓝 y,
      ∃ N : Set P.outer, IsOpen N ∧ y ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    {a b : ℝ} (ha : 0 < a) (hab : b < a) :
    (∀ y, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(P.below a, P.outer)) y)) ∧
    ∀ y, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(P.above b, P.outer)) y) := by
  have hA : ∀ e : ↥(P.below a ∩ P.above b), Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩ :
        C(↥(P.below a ∩ P.above b), P.below a)) e) := fun e => injective_map_of_loops _ _
    fun l hl => by
      obtain ⟨L, hL, hin⟩ := P.exists_overlap_lift l
      obtain ⟨n, hn⟩ := P.exists_turns L (by rw [hL, hL, l.source, l.target])
        (.inl fun t => (hin t).2.2.2)
      let g : C(P.below a, ↥(P.solid ∪ range P.chart)) :=
        ⟨fun x => ⟨_, P.below_subset_solid_union_range x.2⟩, by fun_prop⟩
      have h := P.angle_change θ hθ g hl L (ContinuousMap.const I (L 0)) hL
        (fun t => (hL 0).trans (by rw [l.source]; rfl))
        (fun t => (hin t).2.2.1.le) fun _ => (hin 0).2.2.1.le
      simp [hn, hα] at h
      exact P.homotopic_refl_overlap l L hL hin (by simp [hn, h])
  have hB : ∀ e : ↥(P.below a ∩ P.above b), Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩ :
        C(↥(P.below a ∩ P.above b), P.above b)) e) := fun e => injective_map_of_loops _ _
    fun l hl => by
      obtain ⟨L, hL, hin⟩ := P.exists_overlap_lift l
      obtain ⟨n, hn⟩ := P.exists_turns L (by rw [hL, hL, l.source, l.target])
        (.inl fun t => (hin t).2.2.2)
      let g : C(P.above b, P.manifold) :=
        ⟨fun x => ⟨_, P.above_subset_manifold x.2⟩, by fun_prop⟩
      have h := hl.map g
      obtain rfl := P.turns_eq_zero hslope _ h L (fun t => hL t) (fun t => (hin t).2.2.1.le) hn
      exact P.homotopic_refl_overlap l L hL hin (by simp [hn])
  refine ⟨Canon.fundamentalGroup_map_injective_of_union (P.isOpen_below ha) (P.isOpen_above b)
    (P.below_union_above hab) hnice hA hB, Canon.fundamentalGroup_map_injective_of_union
    (P.isOpen_above b) (P.isOpen_below ha) (by rw [union_comm]; exact P.below_union_above hab)
    hnice (fun e => injective_swap hB e) fun e => injective_swap hA e⟩

include hslope hθ in
/-- What is off the bands is injective in the outer side. -/
theorem isPi1Injective_compl_bands [T2Space W] (hα : α ≠ 0)
    (hnice : ∀ y : P.outer, ∀ O ∈ 𝓝 y,
      ∃ N : Set P.outer, IsOpen N ∧ y ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N) :
    Canon.IsPi1Injective P.bands.surfaceᶜ := by
  intro y
  refine injective_map_of_loops _ y fun l hl => ?_
  have part : ∀ V : Set P.outer, V ⊆ P.bands.surfaceᶜ → (∀ t, (l t : P.outer) ∈ V) →
      (∀ z, Function.Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(V, P.outer)) z)) →
      l.Homotopic (Path.refl y) := by
    intro V hV hlV hinj
    have hy : (y : P.outer) ∈ V := l.source ▸ hlV 0
    obtain ⟨m, hm, hnull⟩ := exists_null_loop hinj hy (l.map continuous_subtype_val) hlV hl
    have h := hnull.map ⟨Set.inclusion hV, continuous_inclusion hV⟩
    have e : m.map (continuous_inclusion hV) = l :=
      Path.ext (funext fun t => Subtype.ext (hm t))
    rw [← e]
    exact h
  have hsub : ∀ x ∈ P.below 1 ∪ P.above 1, x ∈ P.bands.surfaceᶜ := by
    rintro x hx hs
    obtain ⟨q, -, e⟩ := P.mem_level.1 hs
    rcases hx with (hK | ⟨q', hq', e'⟩) | ⟨-, hA⟩
    · exact absurd ((P.chart_mem_solid _).1 (e ▸ hK)) (not_le.2 one_pos)
    · exact absurd hq' (by simp [P.isOpenEmbedding_chart.injective (e'.trans e.symm)])
    · exact lt_irrefl 1 (hA _ e)
  let γ : C(I, P.outer) := ⟨fun t => l t, by fun_prop⟩
  have hu : Set.range γ ⊆ P.below 1 ∪ P.above 1 := by
    rintro _ ⟨t, rfl⟩
    exact P.compl_bands (l t).2
  rcases isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_range γ.continuous) _ _
      (P.isOpen_below one_pos) (P.isOpen_above 1) hu
      (by rw [(P.disjoint_below_above 1).inter_eq, inter_empty]) with h | h
  · exact part _ (fun x hx => hsub x (.inl hx)) (fun t => h ⟨t, rfl⟩)
      (P.injective_below_above hslope θ hθ hα hnice one_pos (b := 1 / 2) (by norm_num)).1
  · exact part _ (fun x hx => hsub x (.inr hx)) (fun t => h ⟨t, rfl⟩)
      (P.injective_below_above hslope θ hθ hα hnice (a := 2) two_pos (by norm_num)).2

include hslope hθ in
/-- The circles are injective in the outer side. -/
theorem injective_circles [T2Space W] (hα : α ≠ 0)
    (hnice : ∀ y : P.outer, ∀ O ∈ 𝓝 y,
      ∃ N : Set P.outer, IsOpen N ∧ y ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (s : P.circles.surface) :
    Function.Injective (FundamentalGroup.map
      ((⟨Set.inclusion P.tubed_subset_outer, continuous_inclusion _⟩ : C(P.tubed, P.outer)).comp
        (⟨Subtype.val, continuous_subtype_val⟩ : C(P.circles.surface, P.tubed))) s) := by
  refine injective_map_of_loops _ s fun l hl => ?_
  choose q hq hq' using fun t => P.mem_level.1 (l t).2
  obtain ⟨p, hp⟩ := P.exists_angleChart_eq (q 0, 1)
  obtain ⟨L, -, hL⟩ := P.exists_lift ⟨fun t => ((l t : P.tubed) : W), by fun_prop⟩
    (fun t => ⟨(q t, 1), hq' t⟩) (hp.trans (hq' 0))
  have hc : ∀ t, sin (P.num * (L t).2.1) = 0 ∧ (L t).2.2 = 1 := fun t => by
    have h : (q t, (1 : ℝ)) = ((Circle.exp (L t).1, Circle.exp (L t).2.1), (L t).2.2) :=
      P.isOpenEmbedding_chart.injective ((hq' t).trans (hL t).symm)
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 h
    refine ⟨?_, e₂.symm⟩
    rw [← im_exp_pow]
    exact (congrArg (fun q : Circle × Circle => ((q.2 : ℂ) ^ P.num).im) e₁).symm.trans (hq t)
  obtain ⟨n, hn⟩ := P.exists_turns L
    (by rw [hL, hL, ContinuousMap.coe_mk, l.source, l.target]) (.inl fun t => (hc t).1.ge)
  have habove : ∀ t, (⟨_, P.tubed_subset_outer (l t : P.tubed).2⟩ : P.outer) ∈ P.above (1 / 2) := by
    intro t
    refine ⟨fun hK => ?_, fun u hu => ?_⟩
    · exact absurd ((P.chart_mem_solid _).1 ((hq' t).symm ▸ hK)) (not_le.2 one_pos)
    · rw [P.isOpenEmbedding_chart.injective (hu.trans (hq' t).symm)]
      norm_num
  obtain ⟨m, hm0, hm⟩ := exists_null_loop
    (P.injective_below_above hslope θ hθ hα hnice one_pos (by norm_num)).2
    (x := (⟨_, P.tubed_subset_outer (s : P.tubed).2⟩ : P.outer)) (by simpa using habove 0)
    (l.map ((continuous_inclusion P.tubed_subset_outer).comp continuous_subtype_val)) habove hl
  let g : C(P.above (1 / 2), P.manifold) :=
    ⟨fun x => ⟨_, P.above_subset_manifold x.2⟩, by fun_prop⟩
  obtain rfl := P.turns_eq_zero hslope _ (hm.map g) L
    (fun t => (hL t).trans (congrArg Subtype.val (hm0 t)).symm)
    (fun t => by rw [(hc t).2]; exact zero_le_one) hn
  let S : Set (ℝ × ℝ × ℝ) := univ ×ˢ (range (fun t => (L t).2.1) ×ˢ {1})
  have hS : Convex ℝ S := convex_univ.prod
    ((isPreconnected_range (by fun_prop)).convex.prod (convex_singleton 1))
  have := hS.contractibleSpace ⟨L 0, trivial, ⟨0, rfl⟩, (hc 0).2⟩
  let T : Set W := Subtype.val '' P.circles.surface
  have hmem : ∀ x ∈ S, P.angleChart x ∈ T := by
    rintro ⟨x, y, h⟩ ⟨-, ⟨t, rfl : _ = y⟩, rfl : h = 1⟩
    exact ⟨⟨_, (P.angleChart_mem_tubed (x, (L t).2.1, 1)).2 (.inl ⟨zero_le_one, (hc t).1⟩)⟩,
      P.mem_level.2 ⟨(Circle.exp x, Circle.exp (L t).2.1),
        (im_exp_pow P.num _).trans (hc t).1, rfl⟩, rfl⟩
  let φ : P.circles.surface ≃ₜ T := IsEmbedding.subtypeVal.homeomorphImage P.circles.surface
  have h := P.homotopic_of_lifts hmem (l.map φ.continuous) (Path.refl _) L
    (ContinuousMap.const I (L 0)) (fun t => hL t)
    (fun t => (hL 0).trans (by rw [ContinuousMap.coe_mk, l.source]; rfl))
    (fun t => ⟨trivial, ⟨t, rfl⟩, (hc t).2⟩)
    (fun _ => ⟨trivial, ⟨0, rfl⟩, (hc 0).2⟩) rfl (by simp [hn])
  exact homotopic_refl_of_injective
    (Canon.fundamentalGroup_map_bijective_of_homeomorph φ s).1 l h

end CyclicSurgery.TubedPosition
