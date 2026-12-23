/-
Polygons with equally many vertices along a drawing of a code.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SubdividedCycles
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.Realization.FromDrawing
import Canon.Lemmas.LowDimensionalTopology.Tower.CycleListing
import Canon.Lemmas.Reidemeister.PolyCurve

/-!
# Polygons along a drawing

The paths of a drawing of a code of a plane diagram, joined across the crossings, are closed
polygons, one for each component.  Further vertices on one first segment of each give them equally
many.

## Main definitions and results

* `LowDimensionalTopology.Tower.IsDrawnAlong`: what is kept of the drawing.
* `LowDimensionalTopology.Tower.exists_polygon_of_drawing`: the polygons.
-/

open Set Diagram Diagram.PD Reidemeister

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k M : ℕ}

/-- The polygons `v` follow the drawing `path` of the code `P` directed by `o`, the strand of a
dart `d` crossing in the middle of the edge `e d`. -/
structure IsDrawnAlong (P : PD) (o : P.Orientation) (path : P.Dart → List (ℝ × ℝ))
    (v : Fin k × ZMod (M + 1) → EuclideanSpace ℝ (Fin 3))
    (e : P.Dart → Fin k × ZMod (M + 1)) : Prop where
  /-- The polygons are simple and disjoint. -/
  embedded : IsEmbedded (cyclicNext (Fin k) (M + 1)) v
  /-- Their projection is regular. -/
  regular : Regular (cyclicNext (Fin k) (M + 1)) v
  /-- The passages of the code give its diagram, the strands in the direction of `o`. -/
  diagram :
    let m : Fin k → ℕ := fun _ => M
    let w : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3) := fun j i => v (j, i)
    let a : P.Crossing → (Σ j : Fin k, Fin (m j + 1)) × ℝ := fun c =>
      (⟨(e (c, 0)).1, (e (c, 0)).2⟩, 1 / 2)
    let b : P.Crossing → (Σ j : Fin k, Fin (m j + 1)) × ℝ := fun c =>
      (⟨(e (c, 1)).1, (e (c, 1)).2⟩, 1 / 2)
    let ε : P.Crossing → ℤˣ := fun c => if o.out (c, 0) = true then 1 else -1
    Function.Injective (Sum.elim a b) ∧
      (∀ c, (a c).2 ∈ Ioo (0 : ℝ) 1 ∧ (b c).2 ∈ Ioo (0 : ℝ) 1 ∧
        polygonShadow (polygonPoint w (a c)) = polygonShadow (polygonPoint w (b c)) ∧
        polygonTurn w (a c).1 (b c).1 ≠ 0 ∧
        (P.oddOver c = true ↔ polygonPoint w (a c) 2 < polygonPoint w (b c) 2)) ∧
      (∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, ∀ q ∈ univ ×ˢ Ico (0 : ℝ) 1, p ≠ q →
        polygonShadow (polygonPoint w p) = polygonShadow (polygonPoint w q) →
          ∃ c, (p = a c ∧ q = b c) ∨ (p = b c ∧ q = a c)) ∧
      (∀ d, (dartPassage a b (P.edge d)).1.1 = (dartPassage a b d).1.1 ∧
        dartDirection w a b ε (P.edge d) = -dartDirection w a b ε d ∧
        IsNextOnCircle
          (polygonPlace '' {p | (∃ c, p = a c ∨ p = b c) ∧ p.1.1 = (dartPassage a b d).1.1})
          (m (dartPassage a b d).1.1 + 1) (dartDirection w a b ε d)
          (polygonPlace (dartPassage a b d)) (polygonPlace (dartPassage a b (P.edge d)))) ∧
      (∀ d, o.out d = true ↔ dartDirection w a b ε d = 1) ∧
      ∀ d, dartPassage a b d = (⟨(e d).1, (e d).2⟩, 1 / 2)
  /-- Every component has a passage. -/
  meets : ∀ j, ∃ c, (e (c, 0)).1 = j ∨ (e (c, 1)).1 = j
  /-- A vertex lies at a point of a path or inside one of its segments. -/
  vertex : ∀ x, (∃ d, polygonShadow (v x) ∈ path d) ∨
    ∃ (d : P.Dart) (r : ℕ) (hr : r + 1 < (path d).length), ∃ t ∈ Ioo (0 : ℝ) 1,
      polygonShadow (v x) = segPoint (path d)[r] (path d)[r + 1] t
  /-- Behind a crossing the polygon passes the end of the leaving dart and follows its path. -/
  leaving : ∀ d, o.out d = true → polygonShadow (v (cyclicNext (Fin k) _ (e d))) =
      (path d).headI ∧ ∃ t ∈ Ioc (0 : ℝ) 1,
        polygonShadow (v (cyclicNext (Fin k) _ (cyclicNext (Fin k) _ (e d)))) =
          segPoint (path d).headI (path d).tail.headI t
  /-- Before a crossing the polygon follows the path of the arriving dart to its end. -/
  arriving : ∀ d, o.out d = false → polygonShadow (v (e d)) = (path d).headI ∧
    ∃ t ∈ Ioc (0 : ℝ) 1, polygonShadow (v ((e d).1, (e d).2 - 1)) =
      segPoint (path d).headI (path d).tail.headI t
  /-- Opposite darts share their edge. -/
  passage_opp : ∀ d, e (P.opp d) = e d

/-- The first two points of a list of two or more. -/
private theorem headI_tail_headI {α : Type*} [Inhabited α] {l : List α} (h : 2 ≤ l.length) :
    l.headI = l[0]'(by omega) ∧ l.tail.headI = l[1]'(by omega) := by
  obtain ⟨a, b, r, rfl⟩ : ∃ a b r, l = a :: b :: r := by
    match l, h with
    | a :: b :: r, _ => exact ⟨a, b, r, rfl⟩
  exact ⟨rfl, rfl⟩

/-- **Polygons along a drawing.**  A drawing of the code of a diagram, every component of which
passes a crossing, is followed by one polygon for each component, all with `M + 1` vertices, if
the drawing has no more points than that. -/
theorem exists_polygon_of_drawing {P : PD} {o : P.Orientation} {A : PlaneDiagram k}
    {comp : P.Dart → Fin k} {par : P.Dart → ℝ} (hm : P.IsMarking o A comp par)
    (hall : ∀ i, ∃ t, A i t ∈ A.crossings) {path : P.Dart → List (ℝ × ℝ)}
    (h : P.IsDrawing path) (hM : ∑ d, (path d).length ≤ M + 1) :
    ∃ (v : Fin k × ZMod (M + 1) → EuclideanSpace ℝ (Fin 3))
      (e : P.Dart → Fin k × ZMod (M + 1)), IsDrawnAlong P o path v e := by
  classical
  set σ := vertexPerm h o.out_edge o.out_opp
  set pv := passageVertex h o.out_edge o.out_opp
  have hcyc := h.isDiagramOfCycles o.out_edge o.out_opp
  have hpass := cyclePassage_passageVertex h o.out_edge o.out_opp
  let key : DrawingVertex path o.out → Fin k := fun w => comp (vertexCode w).1
  have hkey : ∀ w, key (σ w) = key w := fun w => by
    show comp (vertexCode (vertexNext h o.out_edge o.out_opp w)).1 = _
    by_cases hw : (vertexCode w).2 + 1 < (path (vertexCode w).1).length
    · rw [vertexCode_vertexNext_of_lt h _ _ w hw]
    · rw [vertexCode_vertexNext_of_not_lt h _ _ w hw, (hm.1 _).1, hm.comp_edge]
  -- vertices of one component lie on one cycle
  have hrel : ∀ {d d'}, comp d = comp d' → σ.SameCycle (pv d) (pv d') := by
    intro d d' hd
    refine (StateCircles.circleSetoid_le (r := ⟨fun x y => σ.SameCycle (pv x) (pv y),
      ⟨fun _ => Equiv.Perm.SameCycle.refl _ _, fun g => g.symm, fun g g' => g.trans g'⟩⟩)
      (fun x => ?_) (fun x => ?_)) ((hm.rel_iff_comp_eq d d').2 hd)
    · show σ.SameCycle (pv x) (pv (P.edge x))
      cases hx : o.out x
      · obtain ⟨r, -, hr, -⟩ := hcyc.next (P.edge x) (by rw [o.out_edge, hx]; rfl)
        rw [hpass, hpass, P.edge_edge] at hr
        exact Equiv.Perm.SameCycle.symm ⟨(r : ℤ), by rw [zpow_natCast]; exact hr⟩
      · obtain ⟨r, -, hr, -⟩ := hcyc.next x hx
        rw [hpass, hpass] at hr
        exact ⟨(r : ℤ), by rw [zpow_natCast]; exact hr⟩
    · show σ.SameCycle (pv x) (pv (P.opp x))
      rw [show pv (P.opp x) = pv x from passageVertex_opp h _ _ x]
  have hsame : ∀ w w', key w = key w' → σ.SameCycle w w' := by
    have hw : ∀ w, σ.SameCycle (pv (vertexCode w).1) w := fun w =>
      ⟨(((vertexCode w).2 + 1 : ℕ) : ℤ), by
        rw [zpow_natCast]
        exact vertexCode_injective (vertexCode_pow_passageVertex h o.out_edge o.out_opp
          (out_vertexCode w) _ (vertexCode_lt w))⟩
    exact fun w w' hww => (hw w).symm.trans ((hrel hww).trans (hw w'))
  -- the segment of each component that is subdivided
  choose d₀ hd₀out hd₀comp using fun j => show ∃ d, o.out d = true ∧ comp d = j by
    obtain ⟨t, ht⟩ := hall j
    obtain ⟨d, hd⟩ := hm.exists_comp_eq ht
    cases hout : o.out d
    · exact ⟨P.opp d, by rw [o.out_opp, hout]; rfl, (hm.1 d).1.trans hd⟩
    · exact ⟨d, hout, hd⟩
  let pad : Fin k → DrawingVertex path o.out := fun j =>
    vertexOf path o.out (d₀ j) (hd₀out j) 0 (h.length_pos _)
  have hpad : ∀ j, key (pad j) = j := hd₀comp
  have hW : Fintype.card (DrawingVertex path o.out) ≤ M + 1 := by
    refine le_trans ?_ hM
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← Finset.sum_subtype (Finset.univ.filter fun d => o.out d = true) (by simp)
      fun d => (path d).length]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  let num : Fin k → ℕ := fun j => Fintype.card {w : DrawingVertex path o.out // key w = j}
  let n : DrawingVertex path o.out → ℕ := fun w =>
    if w = pad (key w) then M + 1 - num (key w) else 0
  have hn0 : ∀ d, n (pv d) = 0 := fun d => if_neg fun g => by
    have hlt := not_lt_passageVertex h o.out_edge o.out_opp d
    have g' : (vertexCode (pv d)).2 + 1 < (path (vertexCode (pv d)).1).length := by
      rw [g]
      exact h.two_le_length _
    exact hlt g'
  have hcard : ∀ j, Fintype.card {x : Σ w, Fin (n w + 1) // key x.1 = j} = M + 1 := fun j => by
    rw [Fintype.card_congr (Equiv.subtypeSigmaEquiv (fun w => Fin (n w + 1))
      fun w => key w = j), Fintype.card_sigma]
    simp only [Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one]
    rw [Fintype.sum_eq_single (⟨pad j, hpad j⟩ : {w // key w = j}) fun w hw =>
      if_neg fun g => hw (Subtype.ext (g.trans (congrArg pad w.2)))]
    simp only [hpad, if_true, num]
    exact Nat.sub_add_cancel ((Fintype.card_subtype_le _).trans hW)
  -- the listing
  obtain ⟨φ, hφkey, hφ⟩ := exists_cycle_listing (subdividedPerm σ n) (fun x => key x.1)
    (fun x => by
      by_cases hx : x.2.val < n x.1
      · rw [subdividedPerm_of_lt hx]
      · rw [subdividedPerm_of_not_lt hx]; exact hkey x.1)
    (fun x y hxy => sameCycle_subdivided (hsame _ _ hxy)) hcard
  let m : Fin k → ℕ := fun _ => M
  let ψ : (Σ j : Fin k, Fin (m j + 1)) ≃ Σ w, Fin (n w + 1) :=
    (Equiv.sigmaEquivProd (Fin k) (Fin (M + 1))).trans φ
  have hψ : ∀ j (i : Fin (m j + 1)), ψ ⟨j, i + 1⟩ = subdividedPerm σ n (ψ ⟨j, i⟩) := hφ
  have hsub := isDiagramOfCycles_subdivided (n := n) hcyc fun c => ⟨hn0 (c, 0), hn0 (c, 1)⟩
  let v : Fin k × ZMod (M + 1) → EuclideanSpace ℝ (Fin 3) := fun x =>
    subdividedPoint σ n vertexPosition (φ x)
  let e : P.Dart → Fin k × ZMod (M + 1) := fun d => φ.symm ⟨pv d, 0⟩
  have hedge : ∀ x s, edgePoint (cyclicNext (Fin k) (M + 1)) v x s =
      cyclePoint (subdividedPerm σ n) (subdividedPoint σ n vertexPosition) (φ x, s) := fun x s => by
    obtain ⟨j, i⟩ := x
    simp only [edgePoint, v, cyclicNext, hφ, cyclePoint,
      AffineMap.lineMap_apply_module]
  have hshadow : ∀ (z : Σ w, Fin (n w + 1)) (s : ℝ),
      polygonShadow (cyclePoint (subdividedPerm σ n) (subdividedPoint σ n vertexPosition) (z, s)) =
        segPoint (vertexPoint z.1) (vertexPoint (vertexNext h o.out_edge o.out_opp z.1))
          (((z.2.val : ℝ) + s) / (n z.1 + 1)) := fun z s => by
    rw [cyclePoint_subdivided, polygonShadow_cyclePoint]
  have hv0 : ∀ x, v x = cyclePoint (subdividedPerm σ n) (subdividedPoint σ n vertexPosition)
      (φ x, 0) := fun x => by simp [v, cyclePoint]
  have hv1 : ∀ x, v (cyclicNext (Fin k) _ x) = cyclePoint (subdividedPerm σ n)
      (subdividedPoint σ n vertexPosition) (φ x, 1) := fun ⟨j, i⟩ => by
    simp [v, cyclePoint, cyclicNext, hφ]
  have hnext : ∀ d, φ (cyclicNext (Fin k) _ (e d)) =
      ⟨vertexNext h o.out_edge o.out_opp (pv d), 0⟩ := fun d => by
    show φ ((e d).1, (e d).2 + 1) = _
    rw [hφ, Prod.mk.eta, Equiv.apply_symm_apply, subdividedPerm_of_not_lt (by simp [hn0])]
    rfl
  refine ⟨v, e, fun x y s hs t ht g => ?_, ⟨fun x y s hs t ht g => ?_, fun x y z s hs t ht u hu
    g g' => ?_⟩, ?_, fun j => ?_, fun x => ?_, fun d hd => ⟨?_, ?_⟩, fun d hd => ⟨?_, ?_⟩,
    fun d => ?_⟩
  · rw [hedge, hedge] at g
    obtain ⟨g₁, g₂⟩ := Prod.mk.injEq .. ▸ hsub.injOn ⟨mem_univ _, hs⟩ ⟨mem_univ _, ht⟩ g
    exact ⟨φ.injective g₁, g₂⟩
  · by_cases heq : (φ x, s) = (φ y, t)
    · exact Or.inl ⟨φ.injective (Prod.mk.injEq .. ▸ heq).1, (Prod.mk.injEq .. ▸ heq).2⟩
    refine Or.inr ?_
    rw [hedge, hedge] at g
    have hne : ∀ p q : Σ w, Fin (n w + 1), ∀ s t : ℝ,
        ∀ c, (p, s) = ((⟨pv (c, 0), 0⟩ : Σ w, Fin (n w + 1)), (1 / 2 : ℝ)) →
          (q, t) = (⟨pv (c, 1), 0⟩, 1 / 2) → cycleTurn (subdividedPerm σ n)
            (subdividedPoint σ n vertexPosition) p q ≠ 0 ∧ 0 < s ∧ 0 < t := by
      intro p q s t c hp hq
      simp only [Prod.mk.injEq] at hp hq
      have := hsub.turn_pos c
      refine ⟨fun g0 => ?_, by rw [hp.2]; norm_num, by rw [hq.2]; norm_num⟩
      rw [hp.1, hq.1] at g0
      rw [g0, mul_zero] at this
      exact lt_irrefl _ this
    have hdet : ∀ x y, hdet (edgeVec (cyclicNext (Fin k) (M + 1)) v x)
        (edgeVec (cyclicNext (Fin k) (M + 1)) v y) = cycleTurn (subdividedPerm σ n)
          (subdividedPoint σ n vertexPosition) (φ x) (φ y) := fun ⟨j, i⟩ ⟨j', i'⟩ => by
      simp only [Reidemeister.hdet, edgeVec, v, cyclicNext, hφ, cycleTurn, PiLp.sub_apply]
    obtain ⟨c, ⟨hp, hq⟩ | ⟨hp, hq⟩⟩ := hsub.eq_passage (φ x, s) ⟨mem_univ _, hs⟩ (φ y, t)
      ⟨mem_univ _, ht⟩ heq (Prod.ext g.1 g.2)
    · obtain ⟨g0, g1, g2⟩ := hne _ _ _ _ c hp hq
      exact ⟨g1, g2, by rw [hdet]; exact g0⟩
    · obtain ⟨g0, g1, g2⟩ := hne _ _ _ _ c hq hp
      exact ⟨g2, g1, by rw [hdet, ← neg_ne_zero]; convert g0 using 1; simp only [cycleTurn]; ring⟩
  · rw [hedge, hedge] at g g'
    by_contra! hne
    obtain ⟨hxy, hxz, hyz⟩ := hne
    have hab : ∀ {p q : (Σ w, Fin (n w + 1)) × ℝ}, p.1 ≠ q.1 → p ≠ q :=
      fun hpq e => hpq (congrArg Prod.fst e)
    obtain ⟨c, hc⟩ := hsub.eq_passage (φ x, s) ⟨mem_univ _, hs⟩ (φ y, t) ⟨mem_univ _, ht⟩
      (hab fun e => hxy (φ.injective e)) (Prod.ext g.1 g.2)
    obtain ⟨c', hc'⟩ := hsub.eq_passage (φ x, s) ⟨mem_univ _, hs⟩ (φ z, u) ⟨mem_univ _, hu⟩
      (hab fun e => hxz (φ.injective e)) (Prod.ext g'.1 g'.2)
    have hi := hsub.edge_injective
    rcases hc with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases hc' with ⟨p', q'⟩ | ⟨p', q'⟩ <;>
      simp only [Prod.mk.injEq] at p q p' q'
    · have hcc := hi (a₁ := Sum.inl c) (a₂ := Sum.inl c') (p.1.symm.trans p'.1)
      rw [← Sum.inl.inj hcc] at q'
      exact hyz (φ.injective (q.1.trans q'.1.symm))
    · exact Sum.inl_ne_inr (hi (a₁ := Sum.inl c) (a₂ := Sum.inr c') (p.1.symm.trans p'.1))
    · exact Sum.inr_ne_inl (hi (a₁ := Sum.inr c) (a₂ := Sum.inl c') (p.1.symm.trans p'.1))
    · have hcc := hi (a₁ := Sum.inr c) (a₂ := Sum.inr c') (p.1.symm.trans p'.1)
      rw [← Sum.inr.inj hcc] at q'
      exact hyz (φ.injective (q.1.trans q'.1.symm))
  · intro m' w a b ε
    have hd : ∀ d, dartPassage a b d = (⟨(e d).1, (e d).2⟩, 1 / 2) := fun d => by
      obtain ⟨c, i⟩ := d
      have heq : ∀ d d' : P.Dart, pv d = pv d' → e d = e d' := fun d d' g =>
        congrArg (fun w => φ.symm ⟨w, 0⟩) g
      rcases passageVertex_eq h o.out_edge o.out_opp (c, i) with ⟨hi, g⟩ | ⟨hi, g⟩
      · rw [dartPassage, if_pos hi, heq _ _ g]
      · rw [dartPassage, if_neg, heq _ _ g]
        clear g
        dsimp only at hi ⊢
        revert hi; revert i; decide
    have ha : a = listedPassage ψ fun c => (⟨pv (c, 0), 0⟩, 1 / 2) := rfl
    have hb : b = listedPassage ψ fun c => (⟨pv (c, 1), 0⟩, 1 / 2) := rfl
    have hw : w = cycleVertices (subdividedPoint σ n vertexPosition) ψ := rfl
    have hdir : ∀ d, dartDirection w a b ε d = if o.out d = true then 1 else -1 := fun d => by
      rw [ha, hb, hw]; exact hsub.dartDirection_eq ψ hψ d
    have hpt : ∀ p, polygonPoint w p = cyclePoint (subdividedPerm σ n)
        (subdividedPoint σ n vertexPosition) (ψ p.1, p.2) := fun p => by
      rw [hw]; exact polygonPoint_cycleVertices ψ hψ p
    have hback : ∀ (x : P.Crossing → (Σ w, Fin (n w + 1)) × ℝ) c,
        (ψ (listedPassage ψ x c).1, (listedPassage ψ x c).2) = x c := fun x c => by
      simp [listedPassage]
    refine ⟨?_, fun c => ⟨by norm_num [a], by norm_num [b], ?_, ?_, ?_⟩, ?_, fun d => ?_,
      fun d => ?_, hd⟩
    · intro x y hxy
      have key' : ∀ x, Sum.elim (fun c => (⟨pv (c, 0), 0⟩ : Σ w, Fin (n w + 1)))
          (fun c => ⟨pv (c, 1), 0⟩) x = ψ (Sum.elim a b x).1 := by
        rintro (c | c) <;> simp [ha, hb, listedPassage]
      exact hsub.edge_injective ((key' x).trans
        ((congrArg (fun z => ψ z.1) hxy).trans (key' y).symm))
    · rw [hpt, hpt, ha, hb, hback, hback]
      exact hsub.shadow_eq c
    · rw [hw, polygonTurn_cycleVertices ψ hψ, ha, hb]
      intro g0
      have := hsub.turn_pos c
      simp only [listedPassage, Equiv.apply_symm_apply] at g0
      rw [g0, mul_zero] at this
      exact lt_irrefl _ this
    · rw [hpt, hpt, ha, hb, hback, hback]
      exact hsub.over_iff c
    · intro p hp q hq hne hsh
      rw [hpt, hpt] at hsh
      obtain ⟨c, hc⟩ := hsub.eq_passage (ψ p.1, p.2) ⟨mem_univ _, hp.2⟩ (ψ q.1, q.2)
        ⟨mem_univ _, hq.2⟩ (fun g => hne (by
          obtain ⟨g₁, g₂⟩ := Prod.mk.injEq .. ▸ g
          exact Prod.ext (ψ.injective g₁) g₂)) hsh
      have hinj : ∀ (p : (Σ j : Fin k, Fin (m j + 1)) × ℝ)
          (x : P.Crossing → (Σ w, Fin (n w + 1)) × ℝ),
          (ψ p.1, p.2) = x c → p = listedPassage ψ x c := fun p x hpx => by
        simp [listedPassage, ← hpx]
      rw [ha, hb]
      exact ⟨c, hc.imp (fun g => ⟨hinj _ _ g.1, hinj _ _ g.2⟩)
        fun g => ⟨hinj _ _ g.1, hinj _ _ g.2⟩⟩
    · rw [hdir, hdir, o.out_edge, ha, hb]
      cases hd' : o.out d
      · obtain ⟨h1, h2⟩ := hsub.isNextOnCircle_listed ψ hψ (d := P.edge d)
          (by rw [o.out_edge, hd']; rfl)
        rw [P.edge_edge] at h1 h2
        refine ⟨h1.symm, by simp, ?_⟩
        simp only [Bool.false_eq_true, if_false]
        rw [isNextOnCircle_neg_one_iff, h1]
        exact h2
      · obtain ⟨h1, h2⟩ := hsub.isNextOnCircle_listed ψ hψ hd'
        exact ⟨h1, by simp, by simpa using h2⟩
    · rw [hdir]; cases o.out d <;> simp
  · -- every component has a passage
    refine ⟨(d₀ j).1, ?_⟩
    have he : ∀ d, (e d).1 = comp d := fun d => by
      rw [← hφkey (e d), Equiv.apply_symm_apply]
      show comp (vertexCode (pv d)).1 = _
      rw [vertexCode_passageVertex, hm.comp_edge]
      unfold inDart
      split_ifs
      exacts [(hm.1 d).1, rfl]
    rcases passageVertex_eq h o.out_edge o.out_opp (d₀ j) with ⟨-, g⟩ | ⟨-, g⟩
    · left
      rw [show e ((d₀ j).1, 0) = e (d₀ j) from congrArg (fun w => φ.symm ⟨w, 0⟩) g.symm]
      exact (he _).trans (hd₀comp j)
    · right
      rw [show e ((d₀ j).1, 1) = e (d₀ j) from congrArg (fun w => φ.symm ⟨w, 0⟩) g.symm]
      exact (he _).trans (hd₀comp j)
  · -- the vertices
    rw [hv0, hshadow]
    obtain ⟨w, i⟩ := φ x
    rcases Nat.eq_zero_or_pos i.val with hi | hi
    · refine Or.inl ⟨(vertexCode w).1, ?_⟩
      simp only [hi, Nat.cast_zero, add_zero, zero_div, segPoint_zero]
      exact List.getElem_mem _
    · have hlt := i.isLt
      have hw : w = pad (key w) := by
        by_contra g
        have : n w = 0 := if_neg g
        omega
      have hr : (vertexCode w).2 + 1 < (path (vertexCode w).1).length := by
        rw [hw]; exact h.two_le_length _
      refine Or.inr ⟨_, _, hr, ((i.val : ℝ) + 0) / (n w + 1),
        ⟨div_pos (by simpa using hi) (by positivity), (div_lt_one (by positivity)).2 ?_⟩, ?_⟩
      · rw [add_zero]; exact_mod_cast hlt
      · rw [vertexPoint_vertexNext_of_lt h _ _ w hr]
        rfl
  · rw [hv0, hshadow, hnext]
    simp only [Fin.val_zero, Nat.cast_zero, add_zero, zero_div, segPoint_zero, pv]
    rw [vertexPoint_vertexNext_passageVertex, show P.opp (inDart o.out d) = d by
      unfold inDart; rw [if_pos hd, P.opp_opp]]
  · rw [hv1, hshadow, hnext]
    have hc0 := vertexCode_vertexNext_passageVertex h o.out_edge o.out_opp d
    rw [show P.opp (inDart o.out d) = d by unfold inDart; rw [if_pos hd, P.opp_opp]] at hc0
    set w₁ := vertexNext h o.out_edge o.out_opp (pv d)
    have hl := h.two_le_length d
    obtain ⟨g0, g1⟩ := headI_tail_headI hl
    have hr : (vertexCode w₁).2 + 1 < (path (vertexCode w₁).1).length := by rw [hc0]; exact hl
    refine ⟨((0 : ℝ) + 1) / (n w₁ + 1), ⟨by positivity, (div_le_one (by positivity)).2 (by
      simp)⟩, ?_⟩
    rw [vertexPoint_eq w₁ hc0 (by omega), g0, g1,
      vertexPoint_eq _ ((vertexCode_vertexNext_of_lt h _ _ w₁ hr).trans (by rw [hc0])) hl]
    simp
  · rw [hv0, hshadow, Equiv.apply_symm_apply]
    simp only [Fin.val_zero, Nat.cast_zero, add_zero, zero_div, segPoint_zero, pv]
    rw [vertexPoint_passageVertex, inDart_of_out_eq_false hd]
  · -- the vertex before
    have hl := h.two_le_length (P.edge d)
    have hout : o.out (P.edge d) = true := by rw [o.out_edge, hd]; rfl
    set w₂ := vertexOf path o.out (P.edge d) hout ((path (P.edge d)).length - 2) (by omega)
    have hr : (vertexCode w₂).2 + 1 < (path (vertexCode w₂).1).length := by
      show (path (P.edge d)).length - 2 + 1 < (path (P.edge d)).length
      omega
    have hw₂ : vertexNext h o.out_edge o.out_opp w₂ = pv d := by
      apply vertexCode_injective
      rw [vertexCode_vertexNext_of_lt h _ _ w₂ hr, vertexCode_passageVertex,
        inDart_of_out_eq_false hd]
      exact Prod.ext rfl (show (path (P.edge d)).length - 2 + 1 = _ by omega)
    have hz : φ ((e d).1, (e d).2 - 1) = ⟨w₂, ⟨n w₂, Nat.lt_succ_self _⟩⟩ := by
      apply (subdividedPerm σ n).injective
      rw [← hφ, sub_add_cancel, Prod.mk.eta, Equiv.apply_symm_apply,
        subdividedPerm_of_not_lt (lt_irrefl _)]
      show (⟨pv d, 0⟩ : Σ w, Fin (n w + 1)) = ⟨vertexNext h o.out_edge o.out_opp w₂, 0⟩
      rw [hw₂]
    refine ⟨1 / (n w₂ + 1), ⟨by positivity, (div_le_one (by positivity)).2 (by simp)⟩, ?_⟩
    rw [hv0, hshadow, hz]
    dsimp only
    rw [hw₂]
    have hlen : (path (P.edge d)).length = (path d).length := h.length_edge d
    obtain ⟨g0, g1⟩ := headI_tail_headI (h.two_le_length d)
    have e₂ : vertexPoint w₂ = (path d)[1]'(by omega) := by
      have hcode : vertexCode w₂ = (P.edge d, (path (P.edge d)).length - 2) := rfl
      rw [vertexPoint_eq w₂ hcode (by omega)]
      refine (h.getElem_edge d _ (by omega)).trans ?_
      congr 1
      omega
    rw [e₂, vertexPoint_passageVertex, inDart_of_out_eq_false hd, g1, segPoint, segPoint]
    have hN : (n w₂ : ℝ) + 1 ≠ 0 := by positivity
    refine Prod.ext ?_ ?_ <;> (dsimp only; field_simp; ring)
  · show φ.symm ⟨pv (P.opp d), 0⟩ = φ.symm ⟨pv d, 0⟩
    rw [show pv (P.opp d) = pv d from passageVertex_opp h _ _ d]

end LowDimensionalTopology.Tower
