/-
The darts and the arcs of a marked code, read from the parameters.
-/
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsPlanar
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Darts and arcs of a marked code

A marking places the darts of a code on a plane diagram.  A parameter point of a crossing and a
direction determine the dart; an interval of parameters without crossings between two parameters
of crossings determines an arc of the code; and a point that is no crossing, on a component with
crossings, lies in one such interval.

## Main results

* `Diagram.PD.IsMarking.existsUnique_dart`: the dart at a parameter point with a given direction.
* `Diagram.PD.IsMarking.edge_eq_of_free`: a free interval between two darts is an arc.
* `Diagram.PD.IsMarking.exists_free_Ioo`: the free interval around a parameter.
* `Diagram.PD.IsMarking.eq_rot_of_planeDet_pos`: the next dart counterclockwise is the only one
  at the crossing whose direction makes a positive pair with that of a given dart.
-/

open Set

namespace Diagram

/-- Shifting both parameters by one amount keeps the parameter point. -/
theorem SameParam.add_right {n : ℕ} {i j : Fin n} {s t : ℝ} (h : SameParam i j s t) (u : ℝ) :
    SameParam i j (s + u) (t + u) := by
  obtain ⟨rfl, m, hm⟩ := h
  exact ⟨rfl, m, by linarith⟩

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

namespace IsMarking

/-- Two darts are at one crossing exactly when they sit over one point. -/
theorem fst_eq_iff (h : P.IsMarking o D comp par) {d e : P.Dart} :
    d.1 = e.1 ↔ D (comp d) (par d) = D (comp e) (par e) := by
  rw [h.apply_dart_eq d, h.apply_dart_eq e]
  exact ⟨fun he => by rw [he], fun he => h.bijOn.injOn (mem_univ _) (mem_univ _) he⟩

/-- A dart is determined by its parameter point and its direction. -/
theorem dart_ext (h : P.IsMarking o D comp par) {d e : P.Dart}
    (hs : SameParam (comp d) (comp e) (par d) (par e)) (ho : o.out d = o.out e) : d = e :=
  marking_injective h.1 h.2.1 h.bijOn hs ho

/-- Every parameter point of a crossing carries a dart of either direction, and only one. -/
theorem existsUnique_dart (h : P.IsMarking o D comp par) {i : Fin k} {s : ℝ}
    (hs : D i s ∈ D.crossings) (b : Bool) :
    ∃! d, SameParam (comp d) i (par d) s ∧ o.out d = b := by
  obtain ⟨c, -, hc⟩ := h.bijOn.surjOn hs
  have key : ∃ d, SameParam (comp d) i (par d) s := by
    rcases D.sameParam_or_sameParam (h.apply_eq c) hc.symm (h.not_sameParam c) with he | he
    · exact ⟨_, he.symm⟩
    · exact ⟨_, he.symm⟩
  obtain ⟨d, hd⟩ := key
  obtain ⟨e, he, hb⟩ : ∃ e, SameParam (comp e) i (par e) s ∧ o.out e = b := by
    by_cases hb : o.out d = b
    · exact ⟨d, hd, hb⟩
    · refine ⟨P.opp d, by rw [h.comp_opp, h.par_opp]; exact hd, ?_⟩
      rw [o.out_opp]
      revert hb
      cases o.out d <;> cases b <;> simp
  exact ⟨e, ⟨he, hb⟩, fun e' ⟨he', hb'⟩ => h.dart_ext (he'.trans he.symm) (hb'.trans hb.symm)⟩

/-- The direction in which a dart leaves its crossing and that of the next dart counterclockwise
form a positive pair. -/
theorem planeDet_rot_pos (h : P.IsMarking o D comp par) (d : P.Dart) :
    0 < planeDet (o.sgn d • deriv (D (comp d)) (par d))
      (o.sgn (P.rot d) • deriv (D (comp (P.rot d))) (par (P.rot d))) := by
  obtain ⟨c, a⟩ := d
  have hiff := marking_out_eq_iff h.1 h.2.1 h.out_eq_iff c a
  have hne : planeDet (deriv (D (comp (c, a))) (par (c, a)))
      (deriv (D (comp (c, a + 1))) (par (c, a + 1))) ≠ 0 :=
    D.planeDet_deriv_ne_zero (by rw [h.apply_dart_eq, h.apply_dart_eq (c, a + 1)])
      (marking_not_sameParam h.1 h.2.1 c a)
  have hlin : ∀ (x y : ℝ) (u v : EuclideanSpace ℝ (Fin 2)),
      planeDet (x • u) (y • v) = x * y * planeDet u v := fun x y u v => by
    simp [planeDet]
    ring
  show 0 < planeDet (o.sgn (c, a) • _)
    (o.sgn (c, a + 1) • deriv (D (comp (c, a + 1))) (par (c, a + 1)))
  rw [hlin]
  unfold Orientation.sgn
  cases h1 : o.out (c, a) <;> cases h2 : o.out (c, a + 1) <;> simp [h1, h2] at hiff ⊢
  all_goals first
    | exact hiff
    | exact lt_of_le_of_ne hiff hne

/-- Of the darts at a crossing only the next one counterclockwise has a direction that forms a
positive pair with that of a given dart. -/
theorem eq_rot_of_planeDet_pos (h : P.IsMarking o D comp par) {d e : P.Dart} (he : e.1 = d.1)
    (hpos : 0 < planeDet (o.sgn d • deriv (D (comp d)) (par d))
      (o.sgn e • deriv (D (comp e)) (par e))) : e = P.rot d := by
  have hlin : ∀ (x y : ℝ) (u v : EuclideanSpace ℝ (Fin 2)),
      planeDet (x • u) (y • v) = x * y * planeDet u v := fun x y u v => by
    simp [planeDet]
    ring
  have hself : ∀ u : EuclideanSpace ℝ (Fin 2), planeDet u u = 0 := fun u => by
    simp [planeDet]
    ring
  obtain ⟨c, a⟩ := d
  obtain ⟨c', b⟩ := e
  obtain rfl : c' = c := he
  have hb : b = a ∨ b = a + 1 ∨ b = a + 2 ∨ a = b + 1 :=
    (by decide : ∀ x y : ZMod 4, y = x ∨ y = x + 1 ∨ y = x + 2 ∨ x = y + 1) a b
  rcases hb with rfl | rfl | rfl | rfl
  · rw [hlin, hself] at hpos
    simp at hpos
  · rfl
  · have e2 : (c', a + 2) = P.opp (c', a) := rfl
    rw [e2, h.comp_opp, h.par_opp, hlin, hself] at hpos
    simp at hpos
  · have h' : 0 < planeDet _ _ := h.planeDet_rot_pos (c', b)
    rw [planeDet_swap] at hpos
    exact absurd hpos (by simpa [PD.rot] using h'.le)

/-- **A free interval is an arc.**  If the darts `d` and `e` sit at the ends `a` and `b` of an
interval of parameters without crossings, leaving their crossings into it, then the arc of `d`
ends at `e`. -/
theorem edge_eq_of_free (h : P.IsMarking o D comp par) {d e : P.Dart} {i : Fin k} {a b : ℝ}
    (hab : a < b) (hd : SameParam (comp d) i (par d) a) (he : SameParam (comp e) i (par e) b)
    (hdo : o.out d = true) (heo : o.out e = false)
    (hfree : ∀ t ∈ Ioo a b, D i t ∉ D.crossings) : P.edge d = e := by
  obtain ⟨δ, hδ, hsδ, hfr⟩ := h.2.2.2.2.2.1 d hdo
  have hshift : ∀ θ, SameParam (comp d) i (par d + θ) (a + θ) := fun θ => hd.add_right θ
  have hend : D (comp d) (par d + δ) ∈ D.crossings := by
    rw [← D.apply_eq_of_sameParam hsδ]
    exact h.mem_crossings _
  have heq : δ = b - a := by
    rcases lt_trichotomy δ (b - a) with hlt | heq | hgt
    · refine absurd ?_ (hfree (a + δ) ⟨by linarith, lt_sub_iff_add_lt'.1 hlt⟩)
      rw [← D.apply_eq_of_sameParam (hshift δ)]
      exact hend
    · exact heq
    · refine absurd ?_ (hfr (b - a) ⟨sub_pos.2 hab, hgt⟩)
      rw [D.apply_eq_of_sameParam (hshift (b - a)), add_sub_cancel,
        ← D.apply_eq_of_sameParam he]
      exact h.mem_crossings e
  refine h.dart_ext ?_ (by rw [o.out_edge, hdo, heo]; rfl)
  refine (hsδ.trans (hshift δ)).trans ?_
  rw [heq, add_sub_cancel]
  exact he.symm

/-- The two ends of the arc of a dart and the free interval between them. -/
theorem exists_free_of_out (h : P.IsMarking o D comp par) {d : P.Dart} (hd : o.out d = true) :
    ∃ b, par d < b ∧ SameParam (comp (P.edge d)) (comp d) (par (P.edge d)) b ∧
      ∀ t ∈ Ioo (par d) b, D (comp d) t ∉ D.crossings := by
  obtain ⟨δ, hδ, hsδ, hfr⟩ := h.2.2.2.2.2.1 d hd
  refine ⟨par d + δ, by linarith, hsδ, fun t ht => ?_⟩
  have := hfr (t - par d) ⟨by linarith [ht.1], sub_lt_iff_lt_add'.2 ht.2⟩
  rwa [add_sub_cancel] at this

/-- **The free interval around a parameter.**  A parameter that gives no crossing, on a component
with a crossing, lies in an interval without crossings between the two ends of an arc. -/
theorem exists_free_Ioo (h : P.IsMarking o D comp par) {i : Fin k} {s : ℝ}
    (hs : D i s ∉ D.crossings) (hi : ∃ t, D i t ∈ D.crossings) :
    ∃ d a b, a < s ∧ s < b ∧ o.out d = true ∧ SameParam (comp d) i (par d) a ∧
      SameParam (comp (P.edge d)) i (par (P.edge d)) b ∧
        ∀ t ∈ Ioo a b, D i t ∉ D.crossings := by
  classical
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨t₀, ht₀⟩ := hi
  obtain ⟨d₀, ⟨hd₀, hd₀o⟩, -⟩ := h.existsUnique_dart ht₀ true
  set F := Finset.univ.filter fun d : P.Dart => comp d = i ∧ o.out d = true with hF
  obtain ⟨d, hdF, hmin⟩ := F.exists_min_image
    (fun d => toIocMod hpi 0 (s - par d)) ⟨d₀, by simp [hF, hd₀.1, hd₀o]⟩
  obtain ⟨hdi, hdo⟩ : comp d = i ∧ o.out d = true := by simpa [hF] using hdF
  set r := toIocMod hpi 0 (s - par d) with hr
  have hrmem : r ∈ Ioc 0 (0 + 2 * Real.pi) := toIocMod_mem_Ioc hpi 0 _
  have hpd : SameParam (comp d) i (par d) (s - r) := by
    refine ⟨hdi, -toIocDiv hpi 0 (s - par d), ?_⟩
    have := toIocMod_add_toIocDiv_zsmul hpi 0 (s - par d)
    rw [zsmul_eq_mul, ← hr] at this
    push_cast
    linarith
  obtain ⟨δ, hδ, hsδ, hfr⟩ := h.2.2.2.2.2.1 d hdo
  have hfr' : ∀ t ∈ Ioo (s - r) (s - r + δ), D i t ∉ D.crossings := fun t ht => by
    have := hfr (t - (s - r)) ⟨sub_pos.2 ht.1, sub_lt_iff_lt_add'.2 ht.2⟩
    rwa [D.apply_eq_of_sameParam (hpd.add_right (t - (s - r))), add_sub_cancel] at this
  have hlt : r < δ := by
    by_contra hle
    rw [not_lt] at hle
    have hb : SameParam (comp (P.edge d)) i (par (P.edge d)) (s - r + δ) :=
      hsδ.trans (hpd.add_right δ)
    rcases hle.lt_or_eq with hle | heq
    · set e := P.opp (P.edge d) with he
      have hei : comp e = i := by rw [he, h.comp_opp]; exact hb.1
      have heo : o.out e = true := by simp [he, o.out_opp, o.out_edge, hdo]
      have hmod : toIocMod hpi 0 (s - par e) = r - δ := by
        obtain ⟨-, m, hm⟩ := hb
        rw [he, h.par_opp, toIocMod_eq_iff]
        refine ⟨⟨sub_pos.2 hle, sub_le_iff_le_add.2 (le_add_of_le_of_nonneg hrmem.2 hδ.le)⟩, -m, ?_⟩
        rw [zsmul_eq_mul]
        push_cast
        linarith
      have := hmin e (by simp [hF, hei, heo])
      rw [hmod] at this
      exact this.not_gt (sub_lt_self _ hδ)
    · apply hs
      have hcr : D i (s - r + δ) ∈ D.crossings := by
        rw [← D.apply_eq_of_sameParam hb]
        exact h.mem_crossings _
      rwa [heq, sub_add_cancel] at hcr
  exact ⟨d, s - r, s - r + δ, sub_lt_self _ hrmem.1, sub_lt_iff_lt_add.1 (sub_lt_sub_left hlt _),
      hdo, hpd,
    hsδ.trans (hpd.add_right δ), hfr'⟩

end IsMarking

end PD

end Diagram
