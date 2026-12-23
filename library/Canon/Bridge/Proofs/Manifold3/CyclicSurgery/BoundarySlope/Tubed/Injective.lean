/-
The tubed surface is injective in its outer side when the solid part winds at least twice.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.CutInjective
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Tubed.Winding
import Canon.Manifold3.BoundaryIncompressible

/-!
# The tubed surface in its outer side

Cut the outer side along the bands at height one and the tubed surface along the circles.  A path
of the tubed surface below the circles that becomes a path of the bands changes the angle of the
solid part by a multiple of `α` only if it does not cross, as `|α| ≥ 2` is coprime to the change
`β` across; one above lies in the surface, which is boundary-incompressible.  So nothing turns
back and the tubed surface is injective on fundamental groups in its outer side.

## Main results

* `CyclicSurgery.TubedPosition.injective_map_tubed`: the tubed surface is injective in its outer
  side.
-/

open Set Topology Real
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery.TubedPosition

variable {W : Type*} [TopologicalSpace W] (P : TubedPosition W)

/-- The arcs at height zero of one sign with the risers at their zeros can be shrunk to a
point. -/
theorem contractibleSpace_shrink {J : Set ℝ} (hJ : Convex ℝ J) {b₀ : ℝ} (hb₀ : b₀ ∈ J) (m : ℕ) :
    ContractibleSpace {p : ℝ × ℝ × ℝ | p.2.1 ∈ J ∧ 0 ≤ p.2.2 ∧
      (sin (m * p.2.1) = 0 ∨ p.2.2 = 0)} := by
  set S := {p : ℝ × ℝ × ℝ | p.2.1 ∈ J ∧ 0 ≤ p.2.2 ∧ (sin (m * p.2.1) = 0 ∨ p.2.2 = 0)}
  refine (contractible_iff_id_nullhomotopic S).2
    ⟨⟨(0, b₀, 0), hb₀, le_refl (0 : ℝ), .inr rfl⟩, ?_⟩
  let low : C(S, S) :=
    ⟨fun p => ⟨(p.1.1, p.1.2.1, 0), p.2.1, le_refl (0 : ℝ), .inr rfl⟩, by fun_prop⟩
  refine ContinuousMap.Homotopic.trans (g := low) ⟨?_⟩ ⟨?_⟩
  · exact
      { toFun := fun q => ⟨(q.2.1.1, q.2.1.2.1, (1 - (q.1 : ℝ)) * q.2.1.2.2), q.2.2.1,
          mul_nonneg (sub_nonneg.2 q.1.2.2) q.2.2.2.1,
          q.2.2.2.2.imp id fun h => mul_eq_zero_of_right _ h⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun p => by simp
        map_one_left := fun p => by simp [low] }
  · exact
      { toFun := fun q => ⟨((1 - (q.1 : ℝ)) * q.2.1.1,
          (1 - (q.1 : ℝ)) * q.2.1.2.1 + (q.1 : ℝ) * b₀, 0),
          hJ q.2.2.1 hb₀ (sub_nonneg.2 q.1.2.2) q.1.2.1 (sub_add_cancel _ _), le_refl (0 : ℝ),
          .inr rfl⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun p => by simp [low]
        map_one_left := fun p => by simp }

/-- A riser, a path at a height and a riser back are homotopic to the path at height zero, where
the heights between are allowed. -/
theorem homotopic_square {Z : Set W} (L : C(I, ℝ × ℝ)) {e : ℝ} (he : 0 ≤ e)
    (hZ : ∀ x t, ∀ h ∈ Icc 0 e, P.angleChart (x, (L t).2, h) ∈ Z) {A₀ A₁ B₁ B₀ : Z}
    (r₀ : Path A₀ A₁) (Q : Path A₁ B₁) (r₁ : Path B₁ B₀) (β : Path A₀ B₀)
    (hr₀ : ∀ t : I, P.angleChart ((L 0).1, (L 0).2, e * t) = r₀ t)
    (hQ : ∀ t : I, P.angleChart ((L t).1, (L t).2, e) = Q t)
    (hr₁ : ∀ t : I, P.angleChart ((L 1).1, (L 1).2, e * (1 - t)) = r₁ t)
    (hβ : ∀ t : I, P.angleChart ((L t).1, (L t).2, 0) = β t) :
    (r₀.trans (Q.trans r₁)).Homotopic β := by
  let S : Set (ℝ × ℝ × ℝ) := univ ×ˢ (range (fun t => (L t).2) ×ˢ Icc 0 e)
  have hS : Convex ℝ S := convex_univ.prod
    ((isPreconnected_range (by fun_prop)).convex.prod (convex_Icc 0 e))
  have := hS.contractibleSpace ⟨((L 0).1, (L 0).2, 0), trivial, ⟨0, rfl⟩, le_rfl, he⟩
  let p₀ : Path ((L 0).1, (L 0).2, (0 : ℝ)) ((L 0).1, (L 0).2, e) :=
    ⟨⟨fun t => ((L 0).1, (L 0).2, e * t), by fun_prop⟩, by simp, by simp⟩
  let q : Path ((L 0).1, (L 0).2, e) ((L 1).1, (L 1).2, e) :=
    ⟨⟨fun t => ((L t).1, (L t).2, e), by fun_prop⟩, rfl, rfl⟩
  let p₁ : Path ((L 1).1, (L 1).2, e) ((L 1).1, (L 1).2, (0 : ℝ)) :=
    ⟨⟨fun t => ((L 1).1, (L 1).2, e * (1 - t)), by fun_prop⟩, by simp, by simp⟩
  refine P.homotopic_of_lifts (S := S) ?_ _ β (p₀.trans (q.trans p₁)).toContinuousMap
    ⟨fun t => ((L t).1, (L t).2, 0), by fun_prop⟩ (fun t => ?_) hβ (fun t => ?_)
    (fun t => ⟨trivial, ⟨t, rfl⟩, le_rfl, he⟩) (p₀.trans (q.trans p₁)).source
    (p₀.trans (q.trans p₁)).target
  · rintro ⟨x, y, h⟩ ⟨-, ⟨t, rfl : _ = y⟩, hh⟩
    exact hZ x t h hh
  · show P.angleChart ((p₀.trans (q.trans p₁)) t) = _
    simp only [Path.trans_apply]
    split_ifs
    exacts [hr₀ _, hQ _, hr₁ _]
  · show (p₀.trans (q.trans p₁)) t ∈ S
    simp only [Path.trans_apply]
    have h₁ : ∀ u : I, e * (u : ℝ) ∈ Icc 0 e := fun u =>
      ⟨mul_nonneg he u.2.1, mul_le_of_le_one_right he u.2.2⟩
    have h₂ : ∀ u : I, e * (1 - (u : ℝ)) ∈ Icc 0 e := fun u =>
      ⟨mul_nonneg he (sub_nonneg.2 u.2.2), mul_le_of_le_one_right he (sub_le_self _ u.2.1)⟩
    split_ifs
    exacts [⟨trivial, ⟨0, rfl⟩, h₁ _⟩, ⟨trivial, ⟨_, rfl⟩, he, le_rfl⟩, ⟨trivial, ⟨1, rfl⟩, h₂ _⟩]

/-- A homotopy off the bands stays on its side of them. -/
theorem homotopy_mem_side [T2Space W] {a b : P.outer} {p q : Path a b} (h : Path.Homotopy p q)
    (hh : ∀ z, h z ∉ P.bands.surface) :
    (a ∈ P.below 1 → ∀ z, h z ∈ P.below 1) ∧ (a ∈ P.above 1 → ∀ z, h z ∈ P.above 1) := by
  have h0 : a = h (0, 0) := (p.source.symm.trans (h.apply_zero 0).symm)
  rcases isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_range h.continuous) _ _
      (P.isOpen_below one_pos) (P.isOpen_above 1)
      (by rintro _ ⟨z, rfl⟩; exact P.compl_bands (hh z))
      (by rw [(P.disjoint_below_above 1).inter_eq, inter_empty]) with hs | hs
  · exact ⟨fun _ z => hs ⟨z, rfl⟩, fun ha =>
      absurd ha (Set.disjoint_left.1 (P.disjoint_below_above 1) (h0 ▸ hs ⟨(0, 0), rfl⟩))⟩
  · exact ⟨fun ha => absurd (h0 ▸ hs ⟨(0, 0), rfl⟩)
      (Set.disjoint_left.1 (P.disjoint_below_above 1) ha), fun _ z => hs ⟨z, rfl⟩⟩

/-- The angles of a path at height one, from given ones. -/
theorem exists_level_lift {Z : Set W} {K : Set (Circle × Circle)} {a b : P.level Z K}
    (ζ : Path a b) {x y : ℝ} (h0 : P.angleChart (x, y, 1) = ((a : Z) : W)) :
    ∃ L : C(I, ℝ × ℝ), L 0 = (x, y) ∧ ∀ t, P.angleChart ((L t).1, (L t).2, 1) = ((ζ t : Z) : W) ∧
      (Circle.exp (L t).1, Circle.exp (L t).2) ∈ K := by
  choose q hq hq' using fun t => P.mem_level.1 (ζ t).2
  obtain ⟨L, hL0, hL⟩ := P.exists_lift ⟨fun t => ((ζ t : Z) : W), by fun_prop⟩
    (fun t => ⟨(q t, 1), hq' t⟩) (p := (x, y, 1)) (by rw [h0, ContinuousMap.coe_mk, ζ.source])
  refine ⟨⟨fun t => ((L t).1, (L t).2.1), by fun_prop⟩, by simp [hL0], fun t => ?_⟩
  have h : (q t, (1 : ℝ)) = ((Circle.exp (L t).1, Circle.exp (L t).2.1), (L t).2.2) :=
    P.isOpenEmbedding_chart.injective ((hq' t).trans (hL t).symm)
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 h
  refine ⟨?_, (congrArg (· ∈ K) e₁).mp (hq t)⟩
  show P.angleChart ((L t).1, (L t).2.1, 1) = _
  rw [show ((L t).1, (L t).2.1, (1 : ℝ)) = L t from Prod.ext rfl (Prod.ext rfl e₂)]
  exact hL t

variable
  (θ : C(↥(P.solid ∪ range P.chart), Circle)) {α β : ℤ}
  (hθ : ∀ p : ℝ × ℝ × ℝ, 0 ≤ p.2.2 → θ ⟨P.angleChart p, .inr ⟨_, rfl⟩⟩ =
    Circle.exp (α * p.1 + β * p.2.1))

include hθ in
/-- A path below the circles that is a path of the bands in the outer side stays on its circle. -/
theorem noTurn_below [T2Space W] (hα : 2 ≤ |α|) (hαβ : IsCoprime α β) {x₀ b₀ e : ℝ}
    (he : 0 < e) (he1 : e < 1) (hb₀ : sin (P.num * b₀) = 0)
    {A B : P.tubed} (hA : P.angleChart (x₀, b₀, e) = A)
    (η : Path A B) (Lζ : C(I, ℝ × ℝ)) (hζ0 : Lζ 0 = (x₀, b₀))
    (hζs : ∀ t, 0 ≤ sin (P.num * (Lζ t).2)) {a b : P.outer} {p q : Path a b}
    (h : Path.Homotopy p q) (hh : ∀ z, h z ∈ P.below 1) (hp : ∀ t, (p t : W) = (η t : W))
    (hq : ∀ t, (q t : W) = P.angleChart ((Lζ t).1, (Lζ t).2, e)) :
    ∃ L : C(I, ℝ), L 0 = x₀ ∧ P.angleChart (L 1, b₀, e) = B ∧
      ∀ ξ : Path A B, (∀ t, P.angleChart (L t, b₀, e) = ξ t) → η.Homotopic ξ := by
  have hp' : ∀ t, p t ∈ P.below 1 := fun t => h.apply_zero t ▸ hh (0, t)
  have hq' : ∀ t, q t ∈ P.below 1 := fun t => h.apply_one t ▸ hh (1, t)
  have hran : ∀ t, (η t : W) ∈ range P.chart := fun t => by
    rcases hp' t with hK | ⟨v, -, hv⟩
    · refine P.solid_inter ⟨hp t ▸ hK, ?_⟩
      exact (η t).2.elim (fun h => .inl h.1) fun h => .inl h.1
    · exact ⟨v, hv.trans (hp t)⟩
  obtain ⟨L, hL0, hL⟩ := P.exists_lift ⟨fun t => (η t : W), by fun_prop⟩ hran
    (p := (x₀, b₀, e)) (by rw [hA, ContinuousMap.coe_mk, η.source])
  have hmod : ∀ t, (0 ≤ (L t).2.2 ∧ sin (P.num * (L t).2.1) = 0) ∨
      ((L t).2.2 = 0 ∧ sin (P.num * (L t).2.1) ≤ 0) := fun t =>
    (P.angleChart_mem_tubed _).1 (by rw [hL]; exact (η t).2)
  have hneg : ∀ t, sin (P.num * (L t).2.1) ≤ 0 := fun t =>
    (hmod t).elim (fun h => h.2.le) fun h => h.2
  let g : C(P.below 1, ↥(P.solid ∪ range P.chart)) :=
    ⟨fun x => ⟨_, P.below_subset_solid_union_range x.2⟩, by fun_prop⟩
  let a' : P.below 1 := ⟨a, p.source ▸ hp' 0⟩
  let b' : P.below 1 := ⟨b, p.target ▸ hp' 1⟩
  let p₁ : Path a' b' :=
    ⟨⟨fun t => ⟨p t, hp' t⟩, by fun_prop⟩, Subtype.ext p.source, Subtype.ext p.target⟩
  let q₁ : Path a' b' :=
    ⟨⟨fun t => ⟨q t, hq' t⟩, by fun_prop⟩, Subtype.ext q.source, Subtype.ext q.target⟩
  have hpq : p₁.Homotopic q₁ := ⟨
    { toFun := fun z => ⟨h z, hh z⟩
      continuous_toFun := h.continuous.subtype_mk _
      map_zero_left := fun t => Subtype.ext (h.apply_zero t)
      map_one_left := fun t => Subtype.ext (h.apply_one t)
      prop' := fun u t ht => Subtype.ext (h.prop' u t ht) }⟩
  let Lq : C(I, ℝ × ℝ × ℝ) := ⟨fun t => ((Lζ t).1, (Lζ t).2, e), by fun_prop⟩
  have hang := P.angle_change θ hθ g hpq L Lq (fun t => (hL t).trans (hp t).symm)
    (fun t => (hq t).symm) (fun t => (hmod t).elim (fun h => h.1) fun h => h.1.ge) fun _ => he.le
  have hend : P.angleChart (L 1) = P.angleChart (Lq 1) := by
    rw [hL, ContinuousMap.coe_mk, ← hp, p.target, ← q.target, hq]
    rfl
  obtain ⟨⟨n, hn⟩, ⟨k, hk⟩, hh1⟩ := P.angleChart_eq_iff.1 hend
  simp only [Lq, ContinuousMap.coe_mk, hζ0, hL0] at hang hn hk hh1
  have hnk : α * n + β * k = 0 := by
    have : ((α * n + β * k : ℤ) : ℝ) * (2 * π) = 0 := by
      push_cast
      linear_combination hang - (α : ℝ) * hn - (β : ℝ) * hk
    exact_mod_cast (mul_eq_zero.1 this).resolve_right two_pi_pos.ne'
  have hl₁ := abs_lt.1 (abs_sub_lt_of_sin_sign P.num_pos
    ⟨fun t => (L t).2.1, by fun_prop⟩ (.inr hneg))
  have hl₂ := abs_lt.1 (abs_sub_lt_of_sin_sign P.num_pos
    ⟨fun t => (Lζ t).2, by fun_prop⟩ (.inl hζs))
  simp only [ContinuousMap.coe_mk, hk, hζ0, hL0] at hl₁ hl₂
  have hnum : (1 : ℝ) ≤ P.num := by exact_mod_cast P.num_pos
  have hk2 : |(k : ℝ)| < 2 := by
    have hnk2 : |(P.num : ℝ) * k| < 2 := by
      rw [abs_lt]
      constructor <;> nlinarith [pi_pos]
    rw [abs_mul, Nat.abs_cast] at hnk2
    exact lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) hnum) hnk2
  have hk0 : k = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd
      ((abs_dvd _ _).2 (hαβ.dvd_of_dvd_mul_left (z := k) ⟨-n, by linarith⟩)) ?_
    have : |k| < (2 : ℤ) := by exact_mod_cast hk2
    exact this.trans_le hα
  subst hk0
  obtain rfl : n = 0 := by
    have : α * n = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by intro h; simp [h] at hα)
  simp only [Int.cast_zero, zero_mul, add_zero] at hn hk
  have hb1 : (L 1).2.1 = b₀ := by
    have := eq_of_sin_sign P.num_pos ⟨fun t => (L t).2.1, by fun_prop⟩
      ⟨fun t => (Lζ t).2, by fun_prop⟩ hneg hζs (by simp [hL0, hζ0]) hk
    simpa [hL0] using this
  let M : C(I, ℝ) := ⟨fun t => x₀ + ((L 1).1 - x₀) * t, by fun_prop⟩
  have hL1 : L 1 = ((L 1).1, b₀, e) := Prod.ext rfl (Prod.ext hb1 hh1)
  refine ⟨M, by simp [M], ?_, fun ξ hξ => ?_⟩
  · rw [show (M 1, b₀, e) = L 1 by rw [hL1]; simp [M], hL, ContinuousMap.coe_mk, η.target]
  · have hJ : Convex ℝ (range fun t => (L t).2.1) := (isPreconnected_range (by fun_prop)).convex
    have := contractibleSpace_shrink hJ (b₀ := b₀) ⟨0, by simp [hL0]⟩ P.num
    refine P.homotopic_of_lifts (S := {p : ℝ × ℝ × ℝ | p.2.1 ∈ range (fun t => (L t).2.1) ∧
      0 ≤ p.2.2 ∧ (sin (P.num * p.2.1) = 0 ∨ p.2.2 = 0)}) ?_ η ξ L ⟨fun t => (M t, b₀, e), by fun_prop⟩ hL hξ
      (fun t => ⟨⟨t, rfl⟩, ?_⟩) (fun t => ⟨⟨0, by simp [hL0]⟩, he.le, .inl hb₀⟩)
      (by simp [M, hL0]) (by show L 1 = (M 1, b₀, e); conv_lhs => rw [hL1]
                             simp [M])
    · rintro ⟨x, y, h⟩ ⟨⟨t, rfl : _ = y⟩, h0, hor⟩
      exact (P.angleChart_mem_tubed _).2
        (hor.elim (fun hs => .inl ⟨h0, hs⟩) fun hh0 => .inr ⟨hh0, hneg t⟩)
    · exact (hmod t).elim (fun h => ⟨h.1, .inl h.2⟩) fun h => ⟨h.1.ge, .inr h.1⟩

/-- A path of the surface above the circles that is a path of the bands in the outer side stays on
its circle. -/
theorem noTurn_above [T2Space W]
    (hF : Manifold3.IsBoundaryIncompressibleRel (Subtype.val ⁻¹' P.solid : Set P.manifold)
      (Subtype.val ⁻¹' P.surface))
    {x₀ b₀ x₁ b₁ e : ℝ} (he : 1 < e) (hb₀ : sin (P.num * b₀) = 0) (hb₁ : sin (P.num * b₁) = 0)
    {A B : P.tubed} (hA : P.angleChart (x₀, b₀, e) = A) (hB : P.angleChart (x₁, b₁, e) = B)
    (η : Path A B) (Lζ : C(I, ℝ × ℝ)) (hζ0 : Lζ 0 = (x₀, b₀)) (hζ1 : Lζ 1 = (x₁, b₁))
    {a b : P.outer} {p q : Path a b} (h : Path.Homotopy p q) (hh : ∀ z, h z ∈ P.above 1)
    (hp : ∀ t, (p t : W) = (η t : W))
    (hq : ∀ t, (q t : W) = P.angleChart ((Lζ t).1, (Lζ t).2, e)) :
    ∃ L : C(I, ℝ), L 0 = x₀ ∧ P.angleChart (L 1, b₀, e) = B ∧
      ∀ ξ : Path A B, (∀ t, P.angleChart (L t, b₀, e) = ξ t) → η.Homotopic ξ := by
  have he0 : 0 ≤ e := zero_le_one.trans he.le
  have hsurf : ∀ t, (η t : W) ∈ P.surface := fun t => (η t).2.elim id fun hx =>
    absurd (hp t ▸ hx.2 : (p t : W) ∈ P.solid) (h.apply_zero t ▸ hh (0, t)).1
  have hM : ∀ t, (η t : W) ∈ P.manifold := fun t => .inl (hsurf t).1
  let F : Set P.manifold := Subtype.val ⁻¹' P.surface
  have hmemF : ∀ x y h : ℝ, 0 ≤ h → sin (P.num * y) = 0 → P.angleChart (x, y, h) ∈ P.surface :=
    fun x y h h0 hs => by
      rw [angleChart, P.chart_mem_surface, im_exp_pow]
      exact ⟨h0, hs⟩
  let pt (x y h : ℝ) (h0 : 0 ≤ h) (hs : sin (P.num * y) = 0) : F :=
    ⟨⟨P.angleChart (x, y, h), P.angleChart_mem_manifold h0⟩, hmemF x y h h0 hs⟩
  let a₀ := pt x₀ b₀ 0 le_rfl hb₀
  let a₁ := pt x₀ b₀ e he0 hb₀
  let c₁ := pt x₁ b₁ e he0 hb₁
  let c₀ := pt x₁ b₁ 0 le_rfl hb₁
  have hm₁ : ∀ t : I, 0 ≤ e * (t : ℝ) := fun t => mul_nonneg he0 t.2.1
  have hm₂ : ∀ t : I, 0 ≤ e * (1 - (t : ℝ)) := fun t => mul_nonneg he0 (sub_nonneg.2 t.2.2)
  let r₀ : Path a₀ a₁ := ⟨⟨fun t => pt x₀ b₀ (e * t) (hm₁ t) hb₀,
    (((P.continuous_angleChart.comp (by fun_prop)).subtype_mk _).subtype_mk _)⟩,
    Subtype.ext (Subtype.ext (by simp [pt, a₀])), Subtype.ext (Subtype.ext (by simp [pt, a₁]))⟩
  let r₁ : Path c₁ c₀ := ⟨⟨fun t => pt x₁ b₁ (e * (1 - t)) (hm₂ t) hb₁,
    (((P.continuous_angleChart.comp (by fun_prop)).subtype_mk _).subtype_mk _)⟩,
    Subtype.ext (Subtype.ext (by simp [pt, c₁])), Subtype.ext (Subtype.ext (by simp [pt, c₀]))⟩
  let ηF : Path a₁ c₁ := ⟨⟨fun t => ⟨⟨η t, hM t⟩, hsurf t⟩, by fun_prop⟩,
    Subtype.ext (Subtype.ext (by simp [pt, a₁, hA, η.source])),
    Subtype.ext (Subtype.ext (by simp [pt, c₁, hB, η.target]))⟩
  let i : C(F, P.manifold) := ⟨Subtype.val, continuous_subtype_val⟩
  let Qm : Path (a₁ : P.manifold) c₁ := ⟨⟨fun t =>
      ⟨P.angleChart ((Lζ t).1, (Lζ t).2, e), P.angleChart_mem_manifold he0⟩,
      (P.continuous_angleChart.comp (by fun_prop)).subtype_mk _⟩,
    Subtype.ext (by simp [pt, a₁, hζ0]), Subtype.ext (by simp [pt, c₁, hζ1])⟩
  let βm : Path (a₀ : P.manifold) c₀ := ⟨⟨fun t =>
      ⟨P.angleChart ((Lζ t).1, (Lζ t).2, 0), P.angleChart_mem_manifold le_rfl⟩,
      (P.continuous_angleChart.comp (by fun_prop)).subtype_mk _⟩,
    Subtype.ext (by simp [pt, a₀, hζ0]), Subtype.ext (by simp [pt, c₀, hζ1])⟩
  have hηQ : (ηF.map i.continuous).Homotopic Qm := by
    refine ⟨{ toFun := fun z => ⟨h z, P.above_subset_manifold (hh z)⟩
              continuous_toFun := (continuous_subtype_val.comp h.continuous).subtype_mk _
              map_zero_left := fun t => Subtype.ext ?_
              map_one_left := fun t => Subtype.ext ?_
              prop' := fun u t ht => Subtype.ext ?_ }⟩
    · exact (congrArg Subtype.val (h.apply_zero t)).trans (hp t)
    · exact (congrArg Subtype.val (h.apply_one t)).trans (hq t)
    · exact (congrArg Subtype.val (h.prop' u t ht)).trans (hp t)
  have hsq := P.homotopic_square Lζ he0 (Z := P.manifold)
    (fun x t h hh => P.angleChart_mem_manifold hh.1) (r₀.map i.continuous) Qm
    (r₁.map i.continuous) βm (fun t => by simp [hζ0, r₀, pt, i]) (fun t => rfl)
    (fun t => by simp [hζ1, r₁, pt, i]) (fun t => rfl)
  obtain ⟨β', hβ', hhom⟩ := hF a₀ c₀ (r₀.trans (ηF.trans r₁))
    ((P.chart_mem_solid _).2 le_rfl) ((P.chart_mem_solid _).2 le_rfl)
    ⟨βm, by rintro _ ⟨t, rfl⟩; exact (P.chart_mem_solid _).2 le_rfl, by
      rw [Path.map_trans, Path.map_trans]
      exact ((Path.Homotopic.refl _).hcomp (hηQ.hcomp (Path.Homotopic.refl _))).trans hsq⟩
  have hran : ∀ t, ((β' t : P.manifold) : W) ∈ range P.chart := fun t =>
    P.solid_inter ⟨hβ' t, (β' t : P.manifold).2⟩
  obtain ⟨L, hL0, hL⟩ := P.exists_lift ⟨fun t => ((β' t : P.manifold) : W), by fun_prop⟩ hran
    (p := (x₀, b₀, 0)) (by simp [pt, a₀])
  have hzero : ∀ t, sin (P.num * (L t).2.1) = 0 ∧ (L t).2.2 = 0 := fun t => by
    have h1 : P.angleChart (L t) ∈ P.surface := hL t ▸ (β' t).2
    have h2 : P.angleChart (L t) ∈ P.solid := hL t ▸ hβ' t
    rw [angleChart, P.chart_mem_surface, im_exp_pow] at h1
    rw [angleChart, P.chart_mem_solid] at h2
    exact ⟨h1.2, le_antisymm h2 h1.1⟩
  have hb : (L 1).2.1 = b₀ := by
    have := eq_of_sin_sign P.num_pos ⟨fun t => (L t).2.1, by fun_prop⟩
      ⟨fun t => (L t).2.1, by fun_prop⟩ (fun t => (hzero t).1.le) (fun t => (hzero t).1.ge) rfl rfl
    simpa [hL0] using this
  obtain ⟨⟨n, hn⟩, ⟨k, hk⟩, -⟩ := P.angleChart_eq_iff.1
    (show P.angleChart (L 1) = P.angleChart (x₁, b₁, 0) by simp [hL, pt, c₀])
  have hswap : ∀ h, P.angleChart ((L 1).1, b₀, h) = P.angleChart (x₁, b₁, h) := fun h =>
    P.angleChart_eq_iff.2 ⟨⟨n, hn⟩, ⟨k, hb ▸ hk⟩, rfl⟩
  let M : C(I, ℝ) := ⟨fun t => (L t).1, by fun_prop⟩
  refine ⟨M, by simp [M, hL0], by simp [M, hswap, hB], fun ξ hξ => ?_⟩
  let j : C(F, P.tubed) :=
    ⟨fun z => ⟨((z : P.manifold) : W), .inl z.2⟩, by fun_prop⟩
  have eA : j a₁ = A := Subtype.ext hA
  have eB : j c₁ = B := Subtype.ext hB
  let ξ' : Path (j a₁) (j c₁) := ξ.cast eA eB
  have hsqX := P.homotopic_square ⟨fun t => (M t, b₀), by fun_prop⟩ he0 (Z := P.tubed)
    (fun x t h hh => (P.angleChart_mem_tubed _).2 (.inl ⟨hh.1, hb₀⟩))
    (r₀.map j.continuous) ξ' (r₁.map j.continuous) (β'.map j.continuous)
    (fun t => by simp [M, hL0, r₀, pt, j]) (fun t => hξ t)
    (fun t => by simp [M, hswap, r₁, pt, j])
    (fun t => by
      show P.angleChart ((L t).1, b₀, 0) = ((β' t : P.manifold) : W)
      have hbt : (L t).2.1 = b₀ := by
        let s : C(I, I) := ⟨fun u => u * t, by fun_prop⟩
        have := eq_of_sin_sign P.num_pos ⟨fun u => (L (s u)).2.1, by fun_prop⟩
          ⟨fun u => (L (s u)).2.1, by fun_prop⟩ (fun u => (hzero _).1.le)
          (fun u => (hzero _).1.ge) rfl rfl
        simpa [s, hL0] using this
      rw [show ((L t).1, b₀, (0 : ℝ)) = L t from
        Prod.ext rfl (Prod.ext hbt.symm (hzero t).2.symm)]
      exact hL t)
  have hη : ηF.map j.continuous = η.cast eA eB := Path.ext (funext fun t => rfl)
  have hall := (hhom.map j)
  rw [Path.map_trans, Path.map_trans, hη] at hall
  have heq := Path.Homotopic.Quotient.eq.2 (hall.trans hsqX.symm)
  simp only [Path.Homotopic.Quotient.mk_trans] at heq
  have h2 := congrArg (fun r => ((qmk (r₀.map j.continuous)).symm.trans r).trans
    (qmk (r₁.map j.continuous)).symm) heq
  simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] at h2
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] at h2
  have h3 : (η.cast eA eB).Homotopic (ξ.cast eA eB) := Path.Homotopic.Quotient.eq.1 h2
  exact (h3.pathCast eA.symm eB.symm)

include hθ in
/-- The tubed surface is injective on fundamental groups in its outer side when the surface is
boundary-incompressible in the two pieces, its slope is no loop null there, and the angle of the
solid part goes round at least twice on the slope, coprime to its turns across. -/
theorem injective_map_tubed [T2Space W] (hX : IsPathConnected P.tubed)
    (hY : IsPathConnected P.outer)
    (hniceX : ∀ y : P.tubed, ∀ O ∈ 𝓝 y,
      ∃ N : Set P.tubed, IsOpen N ∧ y ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (hniceY : ∀ y : P.outer, ∀ O ∈ 𝓝 y,
      ∃ N : Set P.outer, IsOpen N ∧ y ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (hα : 2 ≤ |α|) (hαβ : IsCoprime α β)
    (hslope : ∀ (a : P.manifold) (l : Path a a) (p : ℝ × ℝ × ℝ) (n : ℤ), 0 ≤ p.2.2 →
      (∀ t : I, P.angleChart (p.1 + n * (2 * π) * t, p.2) = l t) →
      l.Homotopic (Path.refl a) → n = 0)
    (hF : Manifold3.IsBoundaryIncompressibleRel (Subtype.val ⁻¹' P.solid : Set P.manifold)
      (Subtype.val ⁻¹' P.surface))
    (x : P.tubed) : Function.Injective (FundamentalGroup.map
      (⟨Set.inclusion P.tubed_subset_outer, continuous_inclusion _⟩ : C(P.tubed, P.outer)) x) := by
  have := isPathConnected_iff_pathConnectedSpace.1 hX
  have := isPathConnected_iff_pathConnectedSpace.1 hY
  have := locallyPathConnectedSpace_of_nice hniceX
  have := locallyPathConnectedSpace_of_nice hniceY
  have hα0 : α ≠ 0 := by intro h; simp [h] at hα
  let f : C(P.tubed, P.outer) :=
    ⟨Set.inclusion P.tubed_subset_outer, continuous_inclusion _⟩
  have hS : MapsTo f P.circles.surface P.bands.surface := fun y hy => by
    obtain ⟨q, hq, e⟩ := P.mem_level.1 hy
    exact P.mem_level.2 ⟨q, (show ((q.2 : ℂ) ^ P.num).im = 0 from hq).ge, e⟩
  have hc : MapsTo f P.circles.surfaceᶜ P.bands.surfaceᶜ := fun y hy hy' => by
    obtain ⟨q, -, e⟩ := P.mem_level.1 hy'
    refine hy (P.mem_level.2 ⟨q, ?_, e⟩)
    refine (P.chart_mem_tubed_iff_of_pos q 1 one_pos).1 ?_
    rw [e]
    exact y.2
  have hcol : ∀ (s : P.circles.surface) t,
      f (P.circles.collar (s, t)) = P.bands.collar (⟨f s, hS s.2⟩, t) := fun s t => by
    obtain ⟨q, hq, e⟩ := P.mem_level.1 s.2
    exact Subtype.ext ((P.levelCut_collar _ _ s e t).trans
      (P.levelCut_collar _ _ ⟨f s, hS s.2⟩ e t).symm)
  have hne : P.circles.surface.Nonempty := by
    have h : P.chart ((1, 1), 1) ∈ P.tubed := (P.chart_mem_tubed _).2 (.inl ⟨zero_le_one, by simp⟩)
    exact ⟨⟨_, h⟩, P.mem_level.2 ⟨(1, 1), by simp, rfl⟩⟩
  refine injective_map_of_noTurn_compl (smallLoops_of_nice hniceX) (smallLoops_of_nice hniceY)
    P.circles P.bands f hne hS hc hcol (P.isPi1Injective_compl_bands hslope θ hθ hα0 hniceY)
    (P.injective_circles hslope θ hθ hα0 hniceY) ?_ x
  rintro a ha s s' η - ζ ⟨H, hH⟩
  obtain ⟨q, hqK, hq⟩ := P.mem_level.1 s.2
  obtain ⟨⟨x₀, b₀, h₀⟩, hp₀⟩ := P.exists_angleChart_eq (q, 1)
  obtain ⟨e₀, rfl⟩ : (Circle.exp x₀, Circle.exp b₀) = q ∧ h₀ = 1 :=
    Prod.ext_iff.1 (P.isOpenEmbedding_chart.injective hp₀)
  subst e₀
  obtain ⟨Lζ, hζ0, hζ⟩ := P.exists_level_lift ζ (x := x₀) (y := b₀) hq
  obtain ⟨q', hqK', hq'⟩ := P.mem_level.1 s'.2
  have hq1 : q' = (Circle.exp (Lζ 1).1, Circle.exp (Lζ 1).2) := by
    refine congrArg Prod.fst (P.isOpenEmbedding_chart.injective (hq'.trans ?_) :
      (q', (1 : ℝ)) = ((Circle.exp (Lζ 1).1, Circle.exp (Lζ 1).2), 1))
    show _ = P.angleChart ((Lζ 1).1, (Lζ 1).2, 1)
    rw [(hζ 1).1]
    exact congrArg (fun z : P.bands.surface => ((z : P.outer) : W)) ζ.target.symm
  subst hq1
  have hb₀ : sin (P.num * b₀) = 0 := (im_exp_pow P.num b₀).symm.trans hqK
  have hb₁ : sin (P.num * (Lζ 1).2) = 0 := (im_exp_pow P.num _).symm.trans hqK'
  have hA : P.angleChart (x₀, b₀, exp a) = (P.circles.collar (s, a) : W) :=
    (P.levelCut_collar _ _ s hq a).symm
  have hB : P.angleChart ((Lζ 1).1, (Lζ 1).2, exp a) = (P.circles.collar (s', a) : W) :=
    (P.levelCut_collar _ _ s' hq' a).symm
  have hQ : ∀ t, (((ζ.prod (Path.refl a)).map P.bands.isOpenEmbedding.continuous) t : W) =
      P.angleChart ((Lζ t).1, (Lζ t).2, exp a) := fun t =>
    P.levelCut_collar _ _ (ζ t) (hζ t).1 a
  have hζs : ∀ t, 0 ≤ sin (P.num * (Lζ t).2) := fun t => by
    rw [← im_exp_pow]; exact (hζ t).2
  obtain ⟨L, hL0, hL1, hL⟩ : ∃ L : C(I, ℝ), L 0 = x₀ ∧
      P.angleChart (L 1, b₀, exp a) = (P.circles.collar (s', a) : W) ∧
      ∀ ξ : Path (P.circles.collar (s, a)) (P.circles.collar (s', a)),
        (∀ t, P.angleChart (L t, b₀, exp a) = ξ t) → η.Homotopic ξ := by
    rcases ha with rfl | rfl
    · refine P.noTurn_above hF (Real.one_lt_exp_iff.2 one_pos) hb₀ hb₁ hA hB η Lζ hζ0 rfl H
        ((P.homotopy_mem_side H hH).2 ⟨fun hK => ?_, fun u hu => ?_⟩) (fun _ => rfl) hQ
      · rw [← hcol s 1, show (f (P.circles.collar (s, 1)) : W) = _ from hA.symm, angleChart,
          P.chart_mem_solid] at hK
        exact hK.not_gt (exp_pos 1)
      · rw [← hcol s 1, show (f (P.circles.collar (s, 1)) : W) = _ from hA.symm, angleChart] at hu
        rw [P.isOpenEmbedding_chart.injective hu]
        exact Real.one_lt_exp_iff.2 one_pos
    · refine P.noTurn_below θ hθ hα hαβ (exp_pos _) (Real.exp_lt_one_iff.2 (by norm_num)) hb₀ hA
        η Lζ hζ0 hζs H ((P.homotopy_mem_side H hH).1 (.inr ⟨((Circle.exp x₀, Circle.exp b₀),
          exp (-1)), Real.exp_lt_one_iff.2 (by norm_num), ?_⟩)) (fun _ => rfl) hQ
      rw [← hcol s (-1)]
      exact hA
  have hmem : ∀ t, P.angleChart (L t, b₀, 1) ∈ P.tubed := fun t =>
    (P.angleChart_mem_tubed _).2 (.inl ⟨zero_le_one, hb₀⟩)
  have hend : P.angleChart (L 1, b₀, 1) = ((s' : P.tubed) : W) := by
    obtain ⟨h1, h2, -⟩ := P.angleChart_eq_iff.1 (hL1.trans hB.symm)
    rw [(P.angleChart_eq_iff (p := (L 1, b₀, 1)) (q := ((Lζ 1).1, (Lζ 1).2, 1))).2 ⟨h1, h2, rfl⟩]
    exact hq'
  let ξ₀ : Path s s' := ⟨⟨fun t => ⟨⟨_, hmem t⟩, P.mem_level.2 ⟨(Circle.exp (L t),
      Circle.exp b₀), hqK, rfl⟩⟩,
      ((P.continuous_angleChart.comp (by fun_prop)).subtype_mk _).subtype_mk _⟩,
    Subtype.ext (Subtype.ext (by simp only [hL0]; exact hq)),
    Subtype.ext (Subtype.ext hend)⟩
  refine ⟨ξ₀.map continuous_subtype_val, fun t => (ξ₀ t).2, ?_⟩
  rw [← out_trans_push P.circles ξ₀ a]
  congr 2
  refine (Path.Homotopic.Quotient.eq.2 (hL _ fun t => ?_)).symm
  exact (P.levelCut_collar _ _ (ξ₀ t) (q := (Circle.exp (L t), Circle.exp b₀)) rfl a).symm

end CyclicSurgery.TubedPosition
