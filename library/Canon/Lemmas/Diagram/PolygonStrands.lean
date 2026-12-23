/-
Following the strands of the diagram of a polygonal link.
-/
import Canon.Diagram.Polygonal
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.Polygon
import Canon.Lemmas.Diagram.PolygonComponents
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.LinearCombination

/-!
# Strands of the diagram of a polygonal link

Let `a`, `b`, `ε` be the passages and directions that exhibit a code `D` as the diagram of the
polygons `v` (`Diagram.PD.IsDiagramOfPolygons`).  The walk that follows an arc of `D` and passes
straight across the crossing at its end follows a polygon, from each passage to the next.

* `Diagram.dartPassage_add_two`, `Diagram.dartDirection_add_two`: opposite darts lie on the same
  passage and leave it in opposite directions.
* `Diagram.exists_iterate_dartPassage_eq`: the walk from a dart reaches every passage on the
  polygon of the dart.
* `Diagram.PD.IsDiagramOfPolygons.numComponents_eq`: the diagram of a link of `k` polygons has
  `k` components.
* `Diagram.PD.IsDiagramOfPolygons.numCrossings_eq_ncard`: the diagram has one crossing for each
  point of the plane that is the shadow of two points of the link.
* `Diagram.PD.IsDiagramOfPolygons.numCrossings_le`: the diagram has at most one crossing for each
  pair of edges of the link.
-/

open Set

namespace Diagram

variable {k : ℕ} {m : Fin k → ℕ}

section Darts

variable {n : ℕ} (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3))
  (a b : Fin n → (Σ j : Fin k, Fin (m j + 1)) × ℝ) (ε : Fin n → ℤˣ)

/-- The two darts opposite to each other at a crossing lie on the same passage. -/
theorem dartPassage_add_two (c : Fin n) (i : ZMod 4) :
    dartPassage a b (c, i + 2) = dartPassage a b (c, i) := by
  have hi : ∀ i : ZMod 4, (i + 2 = 0 ∨ i + 2 = 2) ↔ (i = 0 ∨ i = 2) := by decide
  simp only [dartPassage, hi i]

/-- The two darts opposite to each other at a crossing leave it in opposite directions. -/
theorem dartDirection_add_two (c : Fin n) (i : ZMod 4) :
    dartDirection v a b ε (c, i + 2) = -dartDirection v a b ε (c, i) := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    revert i
    decide
  have h2 : (2 : ZMod 4) + 2 = 0 := by decide
  have h3 : (3 : ZMod 4) + 2 = 1 := by decide
  rcases hi with rfl | rfl | rfl | rfl
  · rw [zero_add, dartDirection_two, dartDirection_zero]
  · rw [show (1 : ZMod 4) + 2 = 3 from rfl, dartDirection_three, dartDirection_one]
  · rw [h2, dartDirection_two, dartDirection_zero, neg_neg]
  · rw [h3, dartDirection_three, dartDirection_one, neg_neg]

/-- A dart lies on one of the two passages of its crossing. -/
theorem dartPassage_eq_or (d : Fin n × ZMod 4) :
    dartPassage a b d = a d.1 ∨ dartPassage a b d = b d.1 := by
  unfold dartPassage
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

variable {a b} in
/-- Two darts on the same passage are equal or opposite to each other at a crossing. -/
theorem eq_or_eq_add_two_of_dartPassage_eq (hinj : Function.Injective (Sum.elim a b))
    {d d' : Fin n × ZMod 4} (h : dartPassage a b d = dartPassage a b d') :
    d = d' ∨ d = (d'.1, d'.2 + 2) := by
  obtain ⟨c, i⟩ := d
  obtain ⟨c', i'⟩ := d'
  unfold dartPassage at h
  dsimp only at h ⊢
  by_cases hi : i = 0 ∨ i = 2 <;> by_cases hi' : i' = 0 ∨ i' = 2
  · rw [if_pos hi, if_pos hi'] at h
    obtain rfl : c = c' := Sum.inl_injective (hinj (a₁ := Sum.inl c) (a₂ := Sum.inl c') h)
    have key : ∀ i i' : ZMod 4, (i = 0 ∨ i = 2) → (i' = 0 ∨ i' = 2) → i = i' ∨ i = i' + 2 := by
      decide
    rcases key i i' hi hi' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [if_pos hi, if_neg hi'] at h
    exact absurd (hinj (a₁ := Sum.inl c) (a₂ := Sum.inr c') h) Sum.inl_ne_inr
  · rw [if_neg hi, if_pos hi'] at h
    exact absurd (hinj (a₁ := Sum.inr c) (a₂ := Sum.inl c') h) Sum.inr_ne_inl
  · rw [if_neg hi, if_neg hi'] at h
    obtain rfl : c = c' := Sum.inr_injective (hinj (a₁ := Sum.inr c) (a₂ := Sum.inr c') h)
    have key : ∀ i i' : ZMod 4, ¬(i = 0 ∨ i = 2) → ¬(i' = 0 ∨ i' = 2) → i = i' ∨ i = i' + 2 := by
      decide
    rcases key i i' hi hi' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

variable {v a b ε}

/-- Where the shadows of the two passages of every crossing are not parallel, every dart leaves
its crossing in one of the two directions of its polygon. -/
theorem dartDirection_eq_one_or (hturn : ∀ c, polygonTurn v (a c).1 (b c).1 ≠ 0)
    (d : Fin n × ZMod 4) :
    dartDirection v a b ε d = 1 ∨ dartDirection v a b ε d = -1 := by
  obtain ⟨c, i⟩ := d
  have hε : ((ε c : ℤˣ) : ℤ) = 1 ∨ ((ε c : ℤˣ) : ℤ) = -1 := by
    rcases Int.units_eq_one_or (ε c) with h | h <;> simp [h]
  rcases lt_or_gt_of_ne (hturn c) with h | h
  · rw [dartDirection_of_neg v a b ε c i h]
    split_ifs
    · exact hε
    · rcases hε with h' | h' <;> simp [h']
  · rw [dartDirection_of_pos v a b ε c i h]
    split_ifs
    · exact hε
    · rcases hε with h' | h' <;> simp [h']

end Darts

section Gap

/-- On a circle of length `T`, the distance from `x` to `y` in the direction `τ`, as a fraction of
the length of the circle, vanishes only if `x` and `y` are the same point of the circle. -/
theorem exists_eq_add_of_fract_eq_zero {T x y : ℝ} {τ : ℤ} (hT : 0 < T) (hτ : (τ : ℝ) * τ = 1)
    (h0 : Int.fract ((τ : ℝ) * (y - x) / T) = 0) : ∃ n : ℤ, x = y + n * T := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (τ : ℝ) * (y - x) / T := ⟨_, rfl⟩
  rw [← hr] at h0
  have hrT : r * T = (τ : ℝ) * (y - x) := by
    rw [hr]
    field_simp
  have hfl : r = (⌊r⌋ : ℝ) := by
    have := Int.self_sub_floor r
    rw [h0] at this
    linarith
  refine ⟨-(τ * ⌊r⌋), ?_⟩
  push_cast
  rw [hfl] at hrT
  linear_combination (τ : ℝ) * hrT + (y - x) * hτ

/-- On a circle of length `T`, let `x'` be the point met first when the circle is run through from
`x` in the direction `τ`, among points that include `y`.  If `y` is not `x`, the distance from
`x'` to `y` in the direction `τ` is less than that from `x` to `y`. -/
theorem fract_lt_fract_of_next {T x x' y : ℝ} {τ z : ℤ} (hT : 0 < T) (hτ : (τ : ℝ) * τ = 1)
    (hz : 0 < (τ : ℝ) * (x' + z * T - x))
    (hy : ∀ w : ℤ, ¬ (0 < (τ : ℝ) * (y + w * T - x) ∧ 0 < (τ : ℝ) * (x' + z * T - (y + w * T))))
    (h0 : Int.fract ((τ : ℝ) * (y - x) / T) ≠ 0) :
    Int.fract ((τ : ℝ) * (y - x') / T) < Int.fract ((τ : ℝ) * (y - x) / T) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (τ : ℝ) * (y - x) / T := ⟨_, rfl⟩
  rw [← hr] at h0 ⊢
  have hrT : r * T = (τ : ℝ) * (y - x) := by
    rw [hr]
    field_simp
  have hpos : 0 < Int.fract r := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm h0)
  have hlt1 : Int.fract r < 1 := Int.fract_lt_one _
  have hfr : Int.fract r = r - (⌊r⌋ : ℝ) := (Int.self_sub_floor r).symm
  have h1 : 0 < (τ : ℝ) * (y + ((-(τ * ⌊r⌋) : ℤ) : ℝ) * T - x) := by
    have : (τ : ℝ) * (y + ((-(τ * ⌊r⌋) : ℤ) : ℝ) * T - x) = Int.fract r * T := by
      push_cast
      rw [hfr]
      linear_combination (-(⌊r⌋ : ℝ) * T) * hτ - hrT
    rw [this]
    positivity
  have h2 : (τ : ℝ) * (x' + z * T - (y + ((-(τ * ⌊r⌋) : ℤ) : ℝ) * T)) ≤ 0 := by
    by_contra hcon
    exact hy _ ⟨h1, not_le.1 hcon⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (τ : ℝ) * (x' + z * T - x) / T := ⟨_, rfl⟩
  have hqT : q * T = (τ : ℝ) * (x' + z * T - x) := by
    rw [hq]
    field_simp
  have hqpos : 0 < q := by
    rw [hq]
    exact div_pos hz hT
  have hqle : q ≤ Int.fract r := by
    have : (τ : ℝ) * (x' + z * T - (y + ((-(τ * ⌊r⌋) : ℤ) : ℝ) * T)) =
        (q - Int.fract r) * T := by
      push_cast
      rw [hfr]
      linear_combination (⌊r⌋ : ℝ) * T * hτ + hrT - hqT
    rw [this] at h2
    by_contra hcon
    have : 0 < (q - Int.fract r) * T := mul_pos (by linarith) hT
    linarith
  have hg : Int.fract ((τ : ℝ) * (y - x') / T) = Int.fract r - q := by
    rw [Int.fract_eq_iff]
    refine ⟨by linarith, by linarith, ⌊r⌋ + τ * z, ?_⟩
    have hTne : T ≠ 0 := hT.ne'
    push_cast
    rw [hfr]
    field_simp
    linear_combination hqT - hrT
  linarith

end Gap

section Walk

variable {D : PD} {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
  {a b : Fin D.numCrossings → (Σ j : Fin k, Fin (m j + 1)) × ℝ} {ε : Fin D.numCrossings → ℤˣ}

/-- The walk along the diagram of a polygonal link, from a dart along its arc and straight across
the crossing at the other end, reaches every passage on the polygon of the dart. -/
theorem exists_iterate_dartPassage_eq
    (hc : ∀ c, (a c).2 ∈ Ioo (0 : ℝ) 1 ∧ (b c).2 ∈ Ioo (0 : ℝ) 1 ∧
      polygonShadow (polygonPoint v (a c)) = polygonShadow (polygonPoint v (b c)) ∧
      polygonTurn v (a c).1 (b c).1 ≠ 0 ∧
      (D.oddOver c = true ↔ polygonPoint v (a c) 2 < polygonPoint v (b c) 2))
    (hd : ∀ d, (dartPassage a b (D.edge d)).1.1 = (dartPassage a b d).1.1 ∧
      dartDirection v a b ε (D.edge d) = -dartDirection v a b ε d ∧
      IsNextOnCircle
        (polygonPlace '' {p | (∃ c, p = a c ∨ p = b c) ∧ p.1.1 = (dartPassage a b d).1.1})
        (m (dartPassage a b d).1.1 + 1) (dartDirection v a b ε d)
        (polygonPlace (dartPassage a b d)) (polygonPlace (dartPassage a b (D.edge d))))
    {d d' : D.Dart} (hj : (dartPassage a b d').1.1 = (dartPassage a b d).1.1) :
    ∃ N : ℕ, dartPassage a b ((fun e => D.opp (D.edge e))^[N] d) = dartPassage a b d' := by
  have hmem : ∀ e : D.Dart, (dartPassage a b e).2 ∈ Ico (0 : ℝ) 1 := by
    intro e
    rcases dartPassage_eq_or a b e with h | h <;> rw [h]
    · exact ⟨(hc e.1).1.1.le, (hc e.1).1.2⟩
    · exact ⟨(hc e.1).2.1.1.le, (hc e.1).2.1.2⟩
  have hpass : ∀ e : D.Dart, dartPassage a b (D.opp (D.edge e)) = dartPassage a b (D.edge e) :=
    fun e => dartPassage_add_two a b _ _
  have hdir : ∀ e : D.Dart,
      dartDirection v a b ε (D.opp (D.edge e)) = dartDirection v a b ε e := fun e => by
    show dartDirection v a b ε ((D.edge e).1, (D.edge e).2 + 2) = _
    rw [dartDirection_add_two, (hd e).2.1, neg_neg]
  have hpoly_iter : ∀ N, (dartPassage a b ((fun e => D.opp (D.edge e))^[N] d)).1.1 =
      (dartPassage a b d).1.1 := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih => rw [Function.iterate_succ_apply', hpass, (hd _).1, ih]
  have hdir_iter : ∀ N, dartDirection v a b ε ((fun e => D.opp (D.edge e))^[N] d) =
      dartDirection v a b ε d := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih => rw [Function.iterate_succ_apply', hdir, ih]
  have hτ : ((dartDirection v a b ε d : ℤ) : ℝ) * (dartDirection v a b ε d : ℤ) = 1 := by
    rcases dartDirection_eq_one_or (ε := ε) (fun c => (hc c).2.2.2.1) d with h | h <;>
      rw [h] <;> norm_num
  have hT : (0 : ℝ) < (m (dartPassage a b d).1.1 : ℝ) + 1 := by positivity
  obtain ⟨e₀, ⟨N₀, rfl⟩, hmin⟩ := Set.exists_min_image
    (Set.range fun N => (fun e => D.opp (D.edge e))^[N] d)
    (fun e => Int.fract (((dartDirection v a b ε d : ℤ) : ℝ) *
      (polygonPlace (dartPassage a b d') - polygonPlace (dartPassage a b e)) /
        ((m (dartPassage a b d).1.1 : ℝ) + 1)))
    (Set.toFinite _) ⟨d, 0, rfl⟩
  refine ⟨N₀, ?_⟩
  by_contra hne
  have h0 : Int.fract (((dartDirection v a b ε d : ℤ) : ℝ) *
      (polygonPlace (dartPassage a b d') -
        polygonPlace (dartPassage a b ((fun e => D.opp (D.edge e))^[N₀] d))) /
        ((m (dartPassage a b d).1.1 : ℝ) + 1)) ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := exists_eq_add_of_fract_eq_zero hT hτ h0
    apply hne
    apply eq_of_polygonPlace_eq_add (hmem _) (hmem _) ((hpoly_iter N₀).trans hj.symm) (n := n)
    rw [hpoly_iter N₀]
    exact hn
  have hle := hmin _ ⟨N₀ + 1, rfl⟩
  obtain ⟨z, hz, hS⟩ := (hd ((fun e => D.opp (D.edge e))^[N₀] d)).2.2
  rw [hpoly_iter N₀, hdir_iter N₀] at hz hS
  have hyS : polygonPlace (dartPassage a b d') ∈ polygonPlace '' {p | (∃ c, p = a c ∨ p = b c) ∧
      p.1.1 = (dartPassage a b d).1.1} :=
    ⟨dartPassage a b d', ⟨⟨d'.1, dartPassage_eq_or a b d'⟩, hj⟩, rfl⟩
  have hlt := fract_lt_fract_of_next hT hτ hz (hS _ hyS) h0
  rw [← hpass] at hlt
  simp only [Function.iterate_succ_apply'] at hle
  exact absurd hlt (not_lt.2 hle)

end Walk

namespace PD

variable {D : PD} {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}

/-- **The diagram of a polygonal link has one component for each polygon**: connecting the arcs
of the diagram across the crossings separates it into as many components as the link has
polygons. -/
theorem IsDiagramOfPolygons.numComponents_eq (h : D.IsDiagramOfPolygons v) :
    D.numComponentsB = k := by
  classical
  obtain ⟨-, a, b, ε, hinj, hc, -, hd, hl⟩ := h
  rw [D.numComponents_eq, hl]
  have hwd : ∀ d d' : D.Dart, (StateCircles.circleSetoid D.edge D.opp).r d d' →
      (dartPassage a b d).1.1 = (dartPassage a b d').1.1 := by
    intro d d' hr
    induction hr with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · exact (hd x).1.symm
      · exact (congrArg (fun p => p.1.1) (dartPassage_add_two a b x.1 x.2)).symm
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  have hon : ∀ d : D.Dart, ∃ c, (a c).1.1 = (dartPassage a b d).1.1 ∨
      (b c).1.1 = (dartPassage a b d).1.1 := by
    intro d
    rcases dartPassage_eq_or a b d with h | h
    · exact ⟨d.1, Or.inl (by rw [h])⟩
    · exact ⟨d.1, Or.inr (by rw [h])⟩
  let f : Quotient (StateCircles.circleSetoid D.edge D.opp) →
      {j : Fin k // ∃ c, (a c).1.1 = j ∨ (b c).1.1 = j} :=
    Quotient.lift (fun d => ⟨(dartPassage a b d).1.1, hon d⟩)
      (fun d d' hr => Subtype.ext (hwd d d' hr))
  have hbij : Function.Bijective f := by
    constructor
    · intro q q' hq
      induction q using Quotient.inductionOn with
      | h d =>
        induction q' using Quotient.inductionOn with
        | h d' =>
          have hj : (dartPassage a b d').1.1 = (dartPassage a b d).1.1 :=
            (congrArg Subtype.val hq).symm
          obtain ⟨N, hN⟩ := exists_iterate_dartPassage_eq hc hd hj
          have hrel : ∀ N, (StateCircles.circleSetoid D.edge D.opp).r d
              ((fun e => D.opp (D.edge e))^[N] d) := by
            intro N
            induction N with
            | zero => exact Relation.EqvGen.refl _
            | succ N ih =>
              rw [Function.iterate_succ_apply']
              exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.trans _ _ _
                (Relation.EqvGen.rel _ _ (Or.inl rfl)) (Relation.EqvGen.rel _ _ (Or.inr rfl)))
          apply Quotient.sound
          rcases eq_or_eq_add_two_of_dartPassage_eq hinj hN with h | h
          · rw [← h]
            exact hrel N
          · refine Relation.EqvGen.trans _ _ _ (hrel N) ?_
            rw [h]
            exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
    · rintro ⟨j, c, hj | hj⟩
      · exact ⟨Quotient.mk _ (c, 0), Subtype.ext (by
          show (dartPassage a b (c, 0)).1.1 = j
          rw [dartPassage_zero, hj])⟩
      · exact ⟨Quotient.mk _ (c, 1), Subtype.ext (by
          show (dartPassage a b (c, 1)).1.1 = j
          rw [dartPassage_one, hj])⟩
  have hcard : StateCircles.numCircles D.edge D.opp =
      Nat.card {j : Fin k // ∃ c, (a c).1.1 = j ∨ (b c).1.1 = j} :=
    Nat.card_eq_of_bijective f hbij
  have hfilter : (Finset.univ.filter fun j : Fin k => ∀ c, (a c).1.1 ≠ j ∧ (b c).1.1 ≠ j) =
      Finset.univ.filter fun j : Fin k => ¬ ∃ c, (a c).1.1 = j ∨ (b c).1.1 = j := by
    apply Finset.filter_congr
    intro j _
    simp only [not_exists, not_or]
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_subtype, hfilter,
    Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

end PD

/-! ### Crossings and double points of the shadow -/

/-- Two edges whose shadows are not parallel have at most one pair of points with the same
shadow. -/
theorem eq_of_polygonShadow_eq {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
    {e f : Σ j : Fin k, Fin (m j + 1)} (hef : polygonTurn v e f ≠ 0) {s s' t t' : ℝ}
    (h : polygonShadow (polygonPoint v (e, s)) = polygonShadow (polygonPoint v (f, t)))
    (h' : polygonShadow (polygonPoint v (e, s')) = polygonShadow (polygonPoint v (f, t'))) :
    s = s' ∧ t = t' := by
  obtain ⟨j, i⟩ := e
  obtain ⟨j', i'⟩ := f
  have h0 := congrArg Prod.fst h
  have h1 := congrArg Prod.snd h
  have h0' := congrArg Prod.fst h'
  have h1' := congrArg Prod.snd h'
  simp only [polygonShadow, polygonPoint_apply] at h0 h1 h0' h1'
  unfold polygonTurn at hef
  dsimp only at hef
  have hs : (s - s') * ((v j (i + 1) 0 - v j i 0) * (v j' (i' + 1) 1 - v j' i' 1) -
      (v j (i + 1) 1 - v j i 1) * (v j' (i' + 1) 0 - v j' i' 0)) = 0 := by
    linear_combination (v j' (i' + 1) 1 - v j' i' 1) * h0 - (v j' (i' + 1) 1 - v j' i' 1) * h0' -
      (v j' (i' + 1) 0 - v j' i' 0) * h1 + (v j' (i' + 1) 0 - v j' i' 0) * h1'
  have ht : (t - t') * ((v j (i + 1) 0 - v j i 0) * (v j' (i' + 1) 1 - v j' i' 1) -
      (v j (i + 1) 1 - v j i 1) * (v j' (i' + 1) 0 - v j' i' 0)) = 0 := by
    linear_combination (v j (i + 1) 1 - v j i 1) * h0 - (v j (i + 1) 1 - v j i 1) * h0' -
      (v j (i + 1) 0 - v j i 0) * h1 + (v j (i + 1) 0 - v j i 0) * h1'
  exact ⟨sub_eq_zero.1 ((mul_eq_zero.1 hs).resolve_right hef),
    sub_eq_zero.1 ((mul_eq_zero.1 ht).resolve_right hef)⟩

namespace PD

variable {D : PD} {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}

/-- The diagram of a polygonal link has one crossing for each point of the plane that is the
shadow of two points of the link. -/
theorem IsDiagramOfPolygons.numCrossings_eq_ncard (h : D.IsDiagramOfPolygons v) :
    D.numCrossings = Set.ncard {x : ℝ × ℝ | ∃ p ∈ univ ×ˢ Ico (0 : ℝ) 1,
      ∃ q ∈ univ ×ˢ Ico (0 : ℝ) 1, p ≠ q ∧ polygonShadow (polygonPoint v p) = x ∧
        polygonShadow (polygonPoint v q) = x} := by
  obtain ⟨-, a, b, ε, hinj, hc, hsh, -, -⟩ := h
  have hset : {x : ℝ × ℝ | ∃ p ∈ univ ×ˢ Ico (0 : ℝ) 1,
      ∃ q ∈ univ ×ˢ Ico (0 : ℝ) 1, p ≠ q ∧ polygonShadow (polygonPoint v p) = x ∧
        polygonShadow (polygonPoint v q) = x} =
      Set.range fun c => polygonShadow (polygonPoint v (a c)) := by
    ext x
    constructor
    · rintro ⟨p, hp, q, hq, hne, rfl, hq'⟩
      obtain ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hsh p hp q hq hne hq'.symm
      · exact ⟨c, rfl⟩
      · exact ⟨c, (hc c).2.2.1⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨ha, hb, hs, -, -⟩ := hc c
      exact ⟨a c, ⟨trivial, ha.1.le, ha.2⟩, b c, ⟨trivial, hb.1.le, hb.2⟩,
        fun h => Sum.inl_ne_inr (hinj (a₁ := Sum.inl c) (a₂ := Sum.inr c) h), rfl, hs.symm⟩
  have hf : Function.Injective fun c => polygonShadow (polygonPoint v (a c)) := by
    intro c c' hcc
    by_contra hne
    have hac : a c ≠ a c' := fun h =>
      hne (Sum.inl_injective (hinj (a₁ := Sum.inl c) (a₂ := Sum.inl c') h))
    obtain ⟨c'', ⟨-, h2⟩ | ⟨h1, -⟩⟩ := hsh (a c) ⟨trivial, (hc c).1.1.le, (hc c).1.2⟩ (a c')
      ⟨trivial, (hc c').1.1.le, (hc c').1.2⟩ hac hcc
    · exact Sum.inl_ne_inr (hinj (a₁ := Sum.inl c') (a₂ := Sum.inr c'') h2)
    · exact Sum.inl_ne_inr (hinj (a₁ := Sum.inl c) (a₂ := Sum.inr c'') h1)
  rw [hset, Set.ncard_range_of_injective hf, Nat.card_fin]

/-- The diagram of a polygonal link has at most one crossing for each pair of edges of the link:
a link with `N` edges has a diagram with at most `N (N - 1) / 2` crossings. -/
theorem IsDiagramOfPolygons.numCrossings_le (h : D.IsDiagramOfPolygons v) :
    D.numCrossings ≤ (Fintype.card (Σ j : Fin k, Fin (m j + 1))).choose 2 := by
  obtain ⟨-, a, b, ε, hinj, hc, -, -, -⟩ := h
  have hne : ∀ c, ¬ (s((a c).1, (b c).1) : Sym2 (Σ j : Fin k, Fin (m j + 1))).IsDiag := by
    intro c hd
    have h1 : (a c).1 = (b c).1 := hd
    apply (hc c).2.2.2.1
    rw [h1]
    unfold polygonTurn
    ring
  have hf : Function.Injective fun c : Fin D.numCrossings =>
      (⟨s((a c).1, (b c).1), hne c⟩ : {z : Sym2 (Σ j : Fin k, Fin (m j + 1)) // ¬ z.IsDiag}) := by
    intro c c' hcc
    have hcc' : (s((a c).1, (b c).1) : Sym2 (Σ j : Fin k, Fin (m j + 1))) =
        s((a c').1, (b c').1) := congrArg Subtype.val hcc
    have hs := (hc c).2.2.1
    have hs' := (hc c').2.2.1
    rw [Sym2.eq_iff] at hcc'
    rcases hcc' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have key := eq_of_polygonShadow_eq (v := v) (hc c).2.2.2.1 (s := (a c).2) (s' := (a c').2)
        (t := (b c).2) (t' := (b c').2) hs (by rw [h1, h2]; exact hs')
      exact Sum.inl_injective (hinj (a₁ := Sum.inl c) (a₂ := Sum.inl c') (Prod.ext h1 key.1))
    · have key := eq_of_polygonShadow_eq (v := v) (hc c).2.2.2.1 (s := (a c).2) (s' := (b c').2)
        (t := (b c).2) (t' := (a c').2) hs (by rw [h1, h2]; exact hs'.symm)
      exact absurd (hinj (a₁ := Sum.inl c) (a₂ := Sum.inr c') (Prod.ext h1 key.1)) Sum.inl_ne_inr
  have hcard := Fintype.card_le_of_injective _ hf
  rwa [Fintype.card_fin, Sym2.card_subtype_not_diag] at hcard

end PD

end Diagram
