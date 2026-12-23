/-
The word of a drawn tangle traced along its link.
-/
import Canon.Bridge.Proofs.Knot.MorseWord.TracedSlices
import Canon.Lemmas.Kontsevich.Combinatorial.WordMarks
import Canon.Lemmas.Tangle.MorseWordStatics

/-!
# A drawn word is traced along the link

Between regular levels the word of a drawn tangle is traced along the turned link of the tangle,
with all double points among its crossings; between two critical points at different heights
lies a line of the trace.

## Main results

* `TangleB.exists_tracedSlice`, `TangleB.exists_traced`
-/

noncomputable section

open Set Filter Topology Autonomous.WordCat
open Canon.SlicedTangle (downs slabOfSlice genOfGenerator TracedSlice Traced TracedGenerator
  tracedStrands_of_forall NoCoupon Slice)

namespace TangleB

open Kontsevich.CutWalk
open Diagram (simpleThrough)

variable {k : ℕ} {T : TangleB 0 k} {lo hi ζ : ℝ}

/-- The points of a level seen from the front. -/
def levelPoints (js : List ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) : List (EuclideanSpace ℝ (Fin 3)) :=
  js.map fun j => turned j.1

theorem levelPoints_eq {js₀ js₁ : List ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))} (side : Bool) {n m p : ℕ}
    (h : (bif side then js₁ else js₀).length = n + (m + p)) :
    levelPoints (bif side then js₁ else js₀) =
      (List.range n).map (sidePoint js₀ js₁ side) ++
        ((List.range m).map (fun i => sidePoint js₀ js₁ side (n + i)) ++
          (List.range p).map fun i => sidePoint js₀ js₁ side (n + m + i)) := by
  have e : levelPoints (bif side then js₁ else js₀) =
      (List.range (n + (m + p))).map (sidePoint js₀ js₁ side) := by
    refine List.ext_getElem (by simp [levelPoints, h]) fun i h₁ h₂ => ?_
    simp only [levelPoints, List.getElem_map, List.getElem_range, sidePoint]
    rw [List.getD_eq_getElem _ _ (by simpa [levelPoints] using h₁), List.getElem_map]
  rw [e, List.range_add, List.map_append, List.range_add, List.map_append]
  simp [List.map_map, Function.comp_def, add_assoc]

/-- Two places of one side hold different points. -/
theorem sidePoint_ne {js₀ js₁ : List ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))} {side : Bool} {y : ℝ}
    {l : List Bool} (h : T.IsLevelList y l (bif side then js₁ else js₀)) {a b : ℕ}
    (ha : a < (bif side then js₁ else js₀).length) (hb : b < (bif side then js₁ else js₀).length)
    (hne : a ≠ b) : sidePoint js₀ js₁ side a ≠ sidePoint js₀ js₁ side b := by
  intro e
  have e' := turned_injective e
  rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getD_eq_getElem _ _ (by simpa using hb),
    List.getElem_map, List.getElem_map] at e'
  exact h.ne_of_ne ha hb hne e'

/-- **One slice.** Between two regular levels around the node of its slab a slice is traced
along the turned link. -/
theorem exists_tracedSlice (x : Slice Unit (NoCoupon Unit)) (hlo : lo < ζ) (hhi : ζ < hi)
    (hlay : T.IsLayerAt 0 T.width ζ (slabOfSlice x))
    (hreg : ∀ z ∈ Icc lo hi, z ≠ ζ → ∃ l, T.IsLevelWord 0 T.width z l)
    {js₀ js₁ : List ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))} (h₀ : T.IsLevelList lo (downs x.src) js₀)
    (h₁ : T.IsLevelList hi (downs x.tgt) js₁) :
    ∃ X, TracedSlice (drawnLink T) x (levelPoints js₀) (levelPoints js₁) X ∧
      (X.map fun p => Canon.groundPoint p.1).Nodup ∧
      (∀ p ∈ X, (Canon.groundPoint p.1).2 ∈ Ioo lo hi) ∧
      ∀ i u, circleHeight T i u ∈ Icc lo hi → (drawnLink T).IsDoublePoint (i, u) →
        ∃ p ∈ X, turned (T.circle i u) = p.1 ∨ turned (T.circle i u) = p.2 := by
  obtain ⟨l, g, r⟩ := x
  set s := slabOfSlice ⟨l, g, r⟩ with hs
  have hsl : s.left.length = l.length := by simp [hs, slabOfSlice, downs]
  have hsr : s.right.length = r.length := by simp [hs, slabOfSlice, downs]
  have hdom : (piece s.gen).ends false = g.src.length := by
    rw [ends_piece_false, hs]
    simp [slabOfSlice, Canon.SlicedTangle.dom_genOfGenerator, downs]
  have hcod : (piece s.gen).ends true = g.tgt.length := by
    rw [ends_piece_true, hs]
    simp [slabOfSlice, Canon.SlicedTangle.cod_genOfGenerator, downs]
  have len₀ : js₀.length = l.length + (g.src.length + r.length) := by
    simp [h₀.length_eq, downs, Slice.src]
  have len₁ : js₁.length = l.length + (g.tgt.length + r.length) := by
    simp [h₁.length_eq, downs, Slice.tgt]
  have eP := levelPoints_eq (js₀ := js₀) (js₁ := js₁) false (n := l.length) (m := g.src.length)
    (p := r.length) len₀
  have eQ := levelPoints_eq (js₀ := js₀) (js₁ := js₁) true (n := l.length) (m := g.tgt.length)
    (p := r.length) len₁
  simp only [cond_false, cond_true] at eP eQ
  -- directions on the two sides
  have dl : ∀ (z : List (Canon.TangleEnd Unit)) (i : ℕ) (hi : i < l.length),
      (downs (l ++ z)).getD i false = !(l[i]).2 := fun z i hi => by
    rw [List.getD_eq_getElem _ _ (by simp [downs]; omega)]
    simp [downs, hi]
  have dm : ∀ (z z' : List (Canon.TangleEnd Unit)) (i : ℕ) (hi : i < z.length),
      (downs (l ++ (z ++ z'))).getD (l.length + i) false = !(z[i]).2 := fun z z' i hi => by
    rw [List.getD_eq_getElem _ _ (by simp [downs]; omega)]
    simp [downs, hi]
  have dr : ∀ (z : List (Canon.TangleEnd Unit)) (i : ℕ) (hi : i < r.length),
      (downs (l ++ (z ++ r))).getD (l.length + z.length + i) false = !(r[i]).2 := fun z i hi => by
    rw [List.getD_eq_getElem _ _ (by simp [downs]; omega)]
    simp [downs, List.getElem_append_right, add_assoc]
  -- the strands that take no part
  have hleft : Canon.SlicedTangle.TracedStrands (drawnLink T) l
      ((List.range l.length).map (sidePoint js₀ js₁ false))
      ((List.range l.length).map (sidePoint js₀ js₁ true)) := by
    refine tracedStrands_of_forall (by simp) (by simp) fun i hi _ _ => ?_
    simp only [List.getElem_map, List.getElem_range]
    exact Or.inr <| dirLeads_of_through hlo hhi hlay hreg h₀ h₁ (by omega) (by omega)
      (dl _ i hi) (dl _ i hi) (simpleThrough_slabRow_left _ false (by omega))
      (simpleThrough_slabRow_left _ true (by omega)) fun _ _ => by omega
  have hright : Canon.SlicedTangle.TracedStrands (drawnLink T) r
      ((List.range r.length).map fun i => sidePoint js₀ js₁ false (l.length + g.src.length + i))
      ((List.range r.length).map fun i =>
        sidePoint js₀ js₁ true (l.length + g.tgt.length + i)) := by
    refine tracedStrands_of_forall (by simp) (by simp) fun i hi _ _ => ?_
    simp only [List.getElem_map, List.getElem_range]
    have e₁ := simpleThrough_slabRow_right s false (r := i) (by omega)
    have e₂ := simpleThrough_slabRow_right s true (r := i) (by omega)
    simp only [Bool.not_false, Bool.not_true, hsl, hdom, hcod] at e₁ e₂
    refine Or.inr <| dirLeads_of_through hlo hhi hlay hreg h₀ h₁ (by omega) (by omega)
      (dr _ i hi) (dr _ i hi) e₁ e₂ fun b hb => ?_
    have h2 : g.src.length = 2 ∧ g.tgt.length = 2 := by
      rw [← hdom, ← hcod, hb]
      obtain ⟨p, q, w⟩ := b
      cases p <;> exact ⟨rfl, rfl⟩
    omega
  have hsimple : ∀ p ∈ levelPoints js₀ ++ levelPoints js₁, (drawnLink T).IsSimplePoint p := by
    intro p hp
    simp only [List.mem_append, levelPoints, List.mem_map] at hp
    rcases hp with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact isSimplePoint_of_mem_side hlo hhi hlay hreg (Or.inl rfl) h₀ hj
    · exact isSimplePoint_of_mem_side hlo hhi hlay hreg (Or.inr rfl) h₁ hj
  have finish : ∀ X, TracedGenerator (drawnLink T) g
      ((List.range g.src.length).map fun i => sidePoint js₀ js₁ false (l.length + i))
      ((List.range g.tgt.length).map fun i => sidePoint js₀ js₁ true (l.length + i)) X →
      TracedSlice (drawnLink T) ⟨l, g, r⟩ (levelPoints js₀) (levelPoints js₁) X :=
    fun X hX => ⟨hsimple, _, _, _, _, _, _, eP, eQ, hleft, hright, hX⟩
  -- a node that is no crossing
  have nobox : (∀ b, s.gen ≠ .box b) → ∀ i u, circleHeight T i u ∈ Icc lo hi →
      (drawnLink T).IsDoublePoint (i, u) → False := fun hb i u hu hd => by
    obtain ⟨i', u', h1, h2⟩ := exists_of_isDoublePoint hd
    obtain ⟨b, -, e, -⟩ := exists_box_of_proj_eq hlay hreg hu h1 h2
    exact hb b e
  cases g with
  | coupon box => exact box.elim
  | cup a =>
    refine ⟨[], finish _ ⟨_, _, rfl, rfl, rfl, ?_, ?_⟩, by simp, by simp,
      fun i u hu hd => (nobox (fun b => by simp [hs, slabOfSlice, genOfGenerator]) i u hu hd).elim⟩
    · refine sidePoint_ne (side := true) (a := l.length + 0) (b := l.length + 1) h₁ (by
        rw [show (Canon.SlicedTangle.Generator.cup (Coupon := NoCoupon Unit) a).tgt.length = 2
          from rfl] at len₁
        simp
        omega) (by
        rw [show (Canon.SlicedTangle.Generator.cup (Coupon := NoCoupon Unit) a).tgt.length = 2
          from rfl] at len₁
        simp
        omega)
        (by omega)
    · simp only [Canon.SlicedTangle.Generator.tgt, List.length_cons, List.length_nil] at len₁
      have hthru : ∀ i < 2, simpleThrough (slabRow s) (true, l.length + i) =
          (true, l.length + (1 - i)) := fun i hi => by
        have := simpleThrough_slabRow_mid s true (loc := i)
          (by rw [hcod]; exact hi)
        rwa [hsl] at this
      obtain ⟨ad, hin, hdl⟩ : ∃ i, i < 2 ∧
          (downs (l ++ ([a, a.flip] ++ r))).getD (l.length + i) false = true ∧
          i = if a.2 then 1 else 0 := by
        refine ⟨_, by split <;> omega, ?_, rfl⟩
        rw [dm _ _ _ (by split <;> simp)]
        rcases ha : a.2 <;> simp [ha, Canon.TangleEnd.flip]
      obtain ⟨hdl, he⟩ := hdl
      obtain ⟨side', a', e, -, hlead⟩ := exists_leads_through hlo hhi hlay hreg h₀ h₁ true
        (a := l.length + ad) (by simp only [cond_true]; omega) hdl
        (fun b hb => absurd hb (by simp [hs, slabOfSlice, genOfGenerator]))
      rw [hthru ad hin] at e
      cases e
      rcases ha : a.2 <;> simp [ha] at he <;> subst he
      · exact hlead
      · exact hlead
  | cap a =>
    refine ⟨[], finish _ ⟨_, _, rfl, rfl, rfl, ?_, ?_⟩, by simp, by simp,
      fun i u hu hd => (nobox (fun b => by simp [hs, slabOfSlice, genOfGenerator]) i u hu hd).elim⟩
    · refine sidePoint_ne (side := false) (a := l.length + 0) (b := l.length + 1) h₀ (by
        rw [show (Canon.SlicedTangle.Generator.cap (Coupon := NoCoupon Unit) a).src.length = 2
          from rfl] at len₀
        simp
        omega) (by
        rw [show (Canon.SlicedTangle.Generator.cap (Coupon := NoCoupon Unit) a).src.length = 2
          from rfl] at len₀
        simp
        omega)
        (by omega)
    · simp only [Canon.SlicedTangle.Generator.src, List.length_cons, List.length_nil] at len₀
      have hthru : ∀ i < 2, simpleThrough (slabRow s) (false, l.length + i) =
          (false, l.length + (1 - i)) := fun i hi => by
        have := simpleThrough_slabRow_mid s false (loc := i)
          (by rw [hdom]; exact hi)
        rwa [hsl] at this
      obtain ⟨ad, hin, hdl, he⟩ : ∃ i, i < 2 ∧
          (downs (l ++ ([a, a.flip] ++ r))).getD (l.length + i) false = false ∧
          i = if a.2 then 0 else 1 := by
        refine ⟨_, by split <;> omega, ?_, rfl⟩
        rw [dm _ _ _ (by split <;> simp)]
        rcases ha : a.2 <;> simp [ha, Canon.TangleEnd.flip]
      obtain ⟨side', a', e, -, hlead⟩ := exists_leads_through hlo hhi hlay hreg h₀ h₁ false
        (a := l.length + ad) (by simp only [cond_false]; omega) hdl
        (fun b hb => absurd hb (by simp [hs, slabOfSlice, genOfGenerator]))
      rw [hthru ad hin] at e
      cases e
      rcases ha : a.2 <;> simp [ha] at he <;> subst he
      · exact hlead
      · exact hlead
  | crossing a b o =>
    obtain ⟨x, -, -, -, -, -, -, hn, hL, hR, -⟩ := hlay.exists_windows
    have hn' : T.IsCross (x, ζ) o (!a.2) (!b.2) := hn
    obtain ⟨J, hJ, J', hJ', hJq, hJq', hy, hall, hv, hv', hslope, hp, hsd, htd⟩ := hn'
    obtain ⟨κ, σ, rfl⟩ := exists_circle_of_mem_jets hJ
    obtain ⟨κ', σ', rfl⟩ := exists_circle_of_mem_jets hJ'
    have hg : s.gen = .box (o, !a.2, !b.2) := rfl
    have hz : circleHeight T κ σ = ζ :=
      (congrArg Prod.snd hJq : (proj (T.circle κ σ)).2 = (x, ζ).2)
    have hz' : circleHeight T κ' σ' = ζ :=
      (congrArg Prod.snd hJq' : (proj (T.circle κ' σ')).2 = (x, ζ).2)
    have hne : T.circle κ' σ' ≠ T.circle κ σ := fun e => hy (by rw [e])
    have hpq : proj (T.circle κ' σ') = proj (T.circle κ σ) := hJq'.trans hJq.symm
    have hsl' : circleSlope T κ' σ' < circleSlope T κ σ := hslope
    have hA := dirLeads_branch hlo hhi hlay hreg h₀ h₁ (up := a.2) hg hz hv hpq hne (d := 0)
      (by rw [if_pos hsl']) (by rw [hsl]; exact dm [a, b] r 0 (by simp))
      (by rw [hsl]; exact dm [b, a] r 1 (by simp))
    have hB := dirLeads_branch hlo hhi hlay hreg h₀ h₁ (up := b.2) hg hz' hv' hpq.symm hne.symm
      (d := 1) (by rw [if_neg (lt_asymm hsl')]) (by rw [hsl]; exact dm [a, b] r 1 (by simp))
      (by rw [hsl]; exact dm [b, a] r 0 (by simp))
    rw [hsl] at hA hB
    set xa := turned (T.circle κ σ) with hxa
    set xb := turned (T.circle κ' σ') with hxb
    have hg' : Canon.groundPoint xa = (x, ζ) := (groundPoint_turned _).trans hJq
    have hg'' : Canon.groundPoint xb = (x, ζ) := (groundPoint_turned _).trans hJq'
    refine ⟨[if o then (xa, xb) else (xb, xa)], finish _
      ⟨_, _, _, _, xa, xb, rfl, rfl, rfl, hA, hB, hg'.trans hg''.symm, ?_, ?_⟩, by simp, ?_, ?_⟩
    · have h2 : ∀ p : ℝ × ℝ × ℝ, turned p 2 = -p.2.1 := fun p => by simp [turned]
      rw [hxa, hxb, h2, h2]
      split
      · next h => linarith [hp.1 h]
      · next h =>
        have : ¬ (T.circle κ σ).2.1 < (T.circle κ' σ').2.1 := fun hlt => h (hp.2 hlt)
        linarith [lt_of_le_of_ne (not_lt.1 this) (fun e => hy e.symm)]
    · intro (i : Fin k) u (j : Fin k) w hi hj
      have ei := turned_injective ((drawnLink_curve T i u).symm.trans hi)
      have ej := turned_injective ((drawnLink_curve T j w).symm.trans hj)
      rw [deriv_drawnLink_shadow, deriv_drawnLink_shadow]
      have di : deriv (T.circle i) u = deriv (T.circle κ) σ :=
        congrArg Prod.snd (T.jets_ext (Or.inr ⟨i, u, rfl⟩) hJ ei)
      have dj : deriv (T.circle j) w = deriv (T.circle κ') σ' :=
        congrArg Prod.snd (T.jets_ext (Or.inr ⟨j, w, rfl⟩) hJ' ej)
      rw [di, dj]
      set v := deriv (T.circle κ) σ
      set v' := deriv (T.circle κ') σ'
      change v.2.2 ≠ 0 at hv
      change v'.2.2 ≠ 0 at hv'
      change v'.1 / v'.2.2 < v.1 / v.2.2 at hslope
      have key : (v.1 * v'.2.2 - v.2.2 * v'.1) =
          (v.1 / v.2.2 - v'.1 / v'.2.2) * (v.2.2 * v'.2.2) := by field_simp
      have hpos := sub_pos.2 hslope
      show if a.2 = b.2 then 0 < Canon.Link.planeCross (proj v) (proj v')
        else Canon.Link.planeCross (proj v) (proj v') < 0
      simp only [Canon.Link.planeCross, proj]
      rw [key]
      change (!a.2) = true ↔ v.2.2 < 0 at hsd
      change (!b.2) = true ↔ v'.2.2 < 0 at htd
      have hA' : (a.2 = true) ↔ 0 < v.2.2 := by
        rcases ha : a.2 <;> simp [ha] at hsd ⊢
        · exact hsd.le
        · exact lt_of_le_of_ne hsd hv.symm
      have hB' : (b.2 = true) ↔ 0 < v'.2.2 := by
        rcases hb : b.2 <;> simp [hb] at htd ⊢
        · exact htd.le
        · exact lt_of_le_of_ne htd hv'.symm
      split_ifs with hab
      · refine mul_pos hpos ?_
        rw [hab] at hA'
        rcases lt_or_gt_of_ne hv' with h' | h'
        · exact mul_pos_of_neg_of_neg
            (lt_of_le_of_ne (not_lt.1 fun h => lt_asymm h' (hB'.1 (hA'.2 h))) hv) h'
        · exact mul_pos (hA'.1 (hB'.2 h')) h'
      · refine mul_neg_of_pos_of_neg hpos ?_
        rcases lt_or_gt_of_ne hv' with h' | h'
        · refine mul_neg_of_pos_of_neg (hA'.1 ?_) h'
          by_contra ha
          exact hab ((Bool.not_eq_true _ ▸ ha : a.2 = false).trans
            (Bool.eq_false_iff.2 fun hb => lt_asymm h' (hB'.1 hb)).symm)
        · refine mul_neg_of_neg_of_pos (lt_of_le_of_ne (not_lt.1 fun h => hab ?_) hv) h'
          rw [hA'.2 h, hB'.2 h']
    · intro p hp'
      rw [List.mem_singleton] at hp'
      subst hp'
      cases o <;> simp [hg', hg'', hlo, hhi]
    · intro i u hu hd
      obtain ⟨i', u', h1, h2⟩ := exists_of_isDoublePoint hd
      obtain ⟨-, x', -, -, hn'', hq⟩ := exists_box_of_proj_eq hlay hreg hu h1 h2
      obtain rfl : x' = x := by
        rcases lt_trichotomy x' x with hlt | heq | hgt
        · refine absurd hn'' (hL.not_isNode ?_ hlt _)
          rw [show x' = (T.circle i u).1 from (congrArg Prod.fst hq :
            (proj (T.circle i u)).1 = (x', ζ).1).symm]
          exact (T.circle_mem_openBox i u).1
        · exact heq
        · refine absurd hn'' (hR.not_isNode hgt ?_ _)
          rw [show x' = (T.circle i u).1 from (congrArg Prod.fst hq :
            (proj (T.circle i u)).1 = (x', ζ).1).symm]
          exact (T.circle_mem_openBox i u).2.1
      refine ⟨_, List.mem_singleton.2 rfl, ?_⟩
      rcases hall _ (Or.inr ⟨i, u, rfl⟩ : _ ∈ T.jets) hq with e | e <;> cases o <;>
        simp [hxa, hxb, show T.circle i u = _ from e]

/-- **A word.** Between regular levels the word of a drawn tangle is traced along the turned
link; its crossings are all the double points there, and between two critical points at
different heights there is a line of the trace. -/
theorem exists_traced : ∀ (v : List (Slice Unit (NoCoupon Unit))), v ≠ [] →
    ∀ {s t : List (Canon.TangleEnd Unit)}, Canon.SlicedTangle.IsPath s v t → ∀ {lo hi : ℝ},
    lo ≤ hi → 0 ≤ lo → hi ≤ T.height →
    T.IsWordIn 0 T.width lo hi [] (v.map slabOfSlice) →
    ∀ {js₀ js₁ : List ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}, T.IsLevelList lo (downs s) js₀ →
    T.IsLevelList hi (downs t) js₁ →
    ∃ X, Traced (drawnLink T) v (levelPoints js₀) (levelPoints js₁) X ∧
      (X.map fun p => Canon.groundPoint p.1).Nodup ∧
      (∀ p ∈ X, (Canon.groundPoint p.1).2 ∈ Ioo lo hi) ∧
      (∀ i u, circleHeight T i u ∈ Icc lo hi → (drawnLink T).IsDoublePoint (i, u) →
        ∃ p ∈ X, turned (T.circle i u) = p.1 ∨ turned (T.circle i u) = p.2) ∧
      ∀ i u u', deriv (circleHeight T i) u = 0 → deriv (circleHeight T i) u' = 0 →
        lo ≤ circleHeight T i u → circleHeight T i u < circleHeight T i u' →
        circleHeight T i u' ≤ hi → ∃ v₁ v₂ R X₁ X₂, v = v₁ ++ v₂ ∧
          Traced (drawnLink T) v₁ (levelPoints js₀) R X₁ ∧
          Traced (drawnLink T) v₂ R (levelPoints js₁) X₂ ∧ ∃ w, turned (T.circle i w) ∈ R := by
  intro v
  induction v using List.reverseRecOn with
  | nil => exact fun h => absurd rfl h
  | append_singleton v x ih =>
    intro _ s t hpath lo hi hlh h0 hh hW js₀ js₁ h₀ h₁
    -- the window of one slice
    have single : ∀ {a b : ℝ} {js js' : List ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))},
        T.IsWordIn 0 T.width a b [] [slabOfSlice x] → T.IsLevelList a (downs x.src) js →
        T.IsLevelList b (downs x.tgt) js' →
        ∃ X, Traced (drawnLink T) [x] (levelPoints js) (levelPoints js') X ∧
          (X.map fun p => Canon.groundPoint p.1).Nodup ∧
          (∀ p ∈ X, (Canon.groundPoint p.1).2 ∈ Ioo a b) ∧
          (∀ i u, circleHeight T i u ∈ Icc a b → (drawnLink T).IsDoublePoint (i, u) →
            ∃ p ∈ X, turned (T.circle i u) = p.1 ∨ turned (T.circle i u) = p.2) ∧
          ∀ i u u', deriv (circleHeight T i) u = 0 → deriv (circleHeight T i) u' = 0 →
            a ≤ circleHeight T i u → circleHeight T i u < circleHeight T i u' →
            circleHeight T i u' ≤ b → False := by
      intro a b js js' hw hj hj'
      obtain ⟨ζ, ha, hb, hlay, hreg⟩ := hw.exists_layer_of_singleton
      obtain ⟨X, hX, hnd, hrg, hcov⟩ := exists_tracedSlice x ha hb hlay hreg hj hj'
      refine ⟨X, by simpa using Traced.cons hX (.nil _), hnd, hrg, hcov,
        fun i u u' hu hu' h1 h2 h3 => ?_⟩
      have crit : ∀ w, deriv (circleHeight T i) w = 0 → circleHeight T i w ∈ Icc a b →
          circleHeight T i w = ζ := fun w hw hI => by
        by_contra hne
        obtain ⟨l, hl⟩ := hreg _ hI hne
        exact vert_ne_zero_of_isLevelWord hl ((hasDerivAt_circleHeight T i w).deriv ▸ hw)
      have e := crit u hu ⟨h1, h2.le.trans h3⟩
      have e' := crit u' hu' ⟨h1.trans h2.le, h3⟩
      rw [e, e'] at h2
      exact lt_irrefl _ h2
    obtain ⟨t', hv, hx⟩ := Canon.SlicedTangle.isPath_append_iff.1 hpath
    obtain ⟨hsrc, htgt⟩ := hx
    change x.tgt = t at htgt
    subst htgt
    subst hsrc
    rcases eq_or_ne v [] with rfl | hne
    · obtain rfl : s = x.src := hv
      obtain ⟨X, h1, h2, h3, h4, h5⟩ := single (by simpa using hW) h₀ h₁
      exact ⟨X, h1, h2, h3, h4, fun i u u' a b c d e => (h5 i u u' a b c d e).elim⟩
    rw [List.map_append, List.map_singleton] at hW
    obtain ⟨c, hc, hc', hlow, hupp⟩ := hW.exists_cut_snoc
    obtain ⟨l, hl⟩ := hupp.exists_isLevelWord_left hc'.le
    obtain rfl : l = downs x.src := by
      have := hupp.isPath hc'.le (h0.trans hc.le) hh hl h₁.isLevelWord
      exact this.1.trans (Canon.SlicedTangle.src_slabOfSlice x)
    obtain ⟨js, hjs⟩ := hl.exists_isLevelList
    obtain ⟨X₁, hT₁, hnd₁, hrg₁, hcov₁, hsep₁⟩ :=
      ih hne hv hc.le h0 (hc'.le.trans hh) hlow h₀ hjs
    obtain ⟨X₂, hT₂, hnd₂, hrg₂, hcov₂, hsep₂⟩ := single hupp hjs h₁
    refine ⟨X₁ ++ X₂, hT₁.append hT₂, ?_, ?_, ?_, ?_⟩
    · rw [List.map_append]
      refine hnd₁.append hnd₂ ?_
      intro q hq hq'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      obtain ⟨p', hp', e⟩ := List.mem_map.1 hq'
      have h1 := (hrg₁ p hp).2
      have h2 := (hrg₂ p' hp').1
      rw [e] at h2
      exact lt_asymm h1 h2
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact ⟨(hrg₁ p hp).1, (hrg₁ p hp).2.trans hc'⟩
      · exact ⟨hc.trans (hrg₂ p hp).1, (hrg₂ p hp).2⟩
    · intro i u hu hd
      rcases le_total (circleHeight T i u) c with h | h
      · obtain ⟨p, hp, hpu⟩ := hcov₁ i u ⟨hu.1, h⟩ hd
        exact ⟨p, List.mem_append_left _ hp, hpu⟩
      · obtain ⟨p, hp, hpu⟩ := hcov₂ i u ⟨h, hu.2⟩ hd
        exact ⟨p, List.mem_append_right _ hp, hpu⟩
    · intro i u u' hu hu' h1 h2 h3
      rcases le_or_gt (circleHeight T i u') c with h | h
      · obtain ⟨v₁, v₂, R, Y₁, Y₂, rfl, hY₁, hY₂, hR⟩ := hsep₁ i u u' hu hu' h1 h2 h
        exact ⟨v₁, v₂ ++ [x], R, Y₁, Y₂ ++ X₂, by simp, hY₁, hY₂.append hT₂, hR⟩
      · rcases le_or_gt c (circleHeight T i u) with hge | hlt
        · exact (hsep₂ i u u' hu hu' hge h2 h3).elim
        · obtain ⟨w, -, hw⟩ := intermediate_value_uIcc
            (T.contDiff_circleHeight i).continuous.continuousOn
            (mem_uIcc_of_le (a := circleHeight T i u) hlt.le h.le)
          refine ⟨v, [x], levelPoints js, X₁, X₂, rfl, hT₁, hT₂, w, ?_⟩
          obtain ⟨hi', e⟩ := hjs.getElem_circlePlace hw
          exact List.mem_map.2 ⟨_, List.getElem_mem hi', by rw [e]⟩

end TangleB

end
