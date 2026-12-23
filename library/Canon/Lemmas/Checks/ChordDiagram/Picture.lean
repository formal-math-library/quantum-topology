/-
Chord diagrams as finite sets of chords on round circles, up to diffeomorphism.
-/
import Canon.Lemmas.Checks.ChordDiagram.CircleThrough
import Canon.Lemmas.ChordDiagram.EndpointsOrder
import Canon.Lemmas.Topology.CircleDegree

/-!
# Chord diagrams as pictures

The sources define a chord diagram as a finite set of disjoint pairs of points of an oriented
one-dimensional manifold, considered up to orientation-preserving diffeomorphisms, or
homeomorphisms, of its components.  The library records a diagram on circles by its Gauss code.
This file draws the chords on round circles and shows that the two descriptions agree.

## Main definitions

* `Checks.Chords X`: a finite set of chords on `X`.
* `Checks.Chords.diagram`: the chord diagram read from chords on round circles.

## Main results

* `Checks.Chords.diagram_eq_ofEndpoints`: how it is read, with any base points.
* `Checks.Chords.exists_diagram_eq`: every chord diagram can be drawn.
* `Checks.Chords.diagram_eq_iff_diffeomorph`, `Checks.Chords.diagram_eq_iff_homeomorph`: two
  drawings show one diagram exactly when an orientation-preserving diffeomorphism, or
  homeomorphism, of each circle carries one to the other.
* `Checks.Chords.order_diagram`: the order is the number of chords.
-/

open ChordDiagram
open scoped ContDiff Manifold

namespace Checks

/-- A finite set of chords on `X`: finitely many unordered pairs of distinct points of `X`, no
point lying in two of the pairs. -/
structure Chords (X : Type*) where
  /-- The pairs of points. -/
  pairs : Set (Sym2 X)
  finite : pairs.Finite
  not_isDiag : ∀ x ∈ pairs, ¬ x.IsDiag
  eq_of_mem : ∀ x ∈ pairs, ∀ y ∈ pairs, ∀ p, p ∈ x → p ∈ y → x = y

namespace Chords

/-- Sets of chords with the same pairs of points are equal. -/
theorem ext {X : Type*} {S T : Chords X} (h : S.pairs = T.pairs) : S = T := by
  cases S
  cases T
  cases h
  rfl

/-- Some of the chords of `S`. -/
def restrict {X : Type*} (S : Chords X) {s : Set (Sym2 X)} (hs : s ⊆ S.pairs) : Chords X where
  pairs := s
  finite := S.finite.subset hs
  not_isDiag x hx := S.not_isDiag x (hs hx)
  eq_of_mem x hx y hy := S.eq_of_mem x (hs hx) y (hs hy)

/-- The ends of the chords of `S`. -/
def feet {X : Type*} (S : Chords X) : Set X :=
  {p | ∃ x ∈ S.pairs, p ∈ x}

/-- The chords between the images of the ends of the chords of `S` under an injective map. -/
def map {X Y : Type*} (S : Chords X) {f : X → Y} (hf : f.Injective) : Chords Y where
  pairs := Sym2.map f '' S.pairs
  finite := S.finite.image _
  not_isDiag := by
    rintro _ ⟨x, hx, rfl⟩ h
    exact S.not_isDiag x hx ((Sym2.isDiag_map hf).1 h)
  eq_of_mem := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ p hp hp'
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 hp
    obtain ⟨b, hb, h⟩ := Sym2.mem_map.1 hp'
    rw [S.eq_of_mem x hx y hy a ha (hf h ▸ hb)]

variable {k m : ℕ}

/-- The point of the `c`-th circle at the angle `t`. -/
noncomputable def place (p : Fin k × ℝ) : Fin k × Circle :=
  (p.1, Circle.exp p.2)

/-- The chords of `S` are listed by the circles and the angles of their ends. -/
structure IsListedBy (S : Chords (Fin k × Circle)) (e : Fin m → Bool → Fin k × ℝ) : Prop where
  injective : ∀ j b j' b', place (e j b) = place (e j' b') → j = j' ∧ b = b'
  pairs_eq : S.pairs = Set.range fun j => s(place (e j false), place (e j true))

/-- The angles of a listing lie in one turn of each circle, from the angle `s c` on. -/
def InTurn (s : Fin k → ℝ) (e : Fin m → Bool → Fin k × ℝ) : Prop :=
  ∀ j b, (e j b).2 ∈ Set.Ico (s (e j b).1) (s (e j b).1 + 2 * Real.pi)

/-- Every point of the circle has an angle in any given turn. -/
theorem exists_exp_eq (a : ℝ) (z : Circle) :
    ∃ t ∈ Set.Ico a (a + 2 * Real.pi), Circle.exp t = z := by
  refine ⟨toIcoMod Real.two_pi_pos a (Complex.arg z), toIcoMod_mem_Ico Real.two_pi_pos _ _, ?_⟩
  conv_rhs => rw [← Circle.exp_arg z]
  rw [Circle.exp_eq_exp]
  refine ⟨-toIcoDiv Real.two_pi_pos a (Complex.arg z), ?_⟩
  have h := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos a (Complex.arg z)
  rw [zsmul_eq_mul] at h
  push_cast
  linarith

/-- Every finite set of chords on circles is listed by angles in any given turn of each circle. -/
theorem exists_isListedBy (S : Chords (Fin k × Circle)) (s : Fin k → ℝ) :
    ∃ (m : ℕ) (e : Fin m → Bool → Fin k × ℝ), S.IsListedBy e ∧ InTurn s e := by
  obtain ⟨m, x, hx, hr⟩ := S.finite.fin_param
  have hp : ∀ j, ∃ f : Bool → Fin k × Circle, x j = s(f false, f true) := fun j => by
    induction h : x j with
    | h p q => exact ⟨fun b => cond b q p, rfl⟩
  choose f hf using hp
  have hxS : ∀ j, x j ∈ S.pairs := fun j => hr ▸ ⟨j, rfl⟩
  choose θ hθ hexp using fun p : Fin k × Circle => exists_exp_eq (s p.1) p.2
  have he : ∀ p : Fin k × Circle, place (p.1, θ p) = p := fun p => Prod.ext rfl (hexp p)
  have hmem : ∀ j b, f j b ∈ x j := fun j b => by
    rw [hf j]
    cases b
    · exact Sym2.mem_mk_left _ _
    · exact Sym2.mem_mk_right _ _
  refine ⟨m, fun j b => ((f j b).1, θ (f j b)), ⟨fun j b j' b' h => ?_, ?_⟩, fun j b => hθ _⟩
  · rw [he, he] at h
    obtain rfl := hx (S.eq_of_mem _ (hxS j) _ (hxS j') _ (hmem j b) (h ▸ hmem j' b'))
    refine ⟨rfl, ?_⟩
    by_contra hb
    refine S.not_isDiag _ (hxS j) ?_
    rw [hf j, Sym2.mk_isDiag_iff]
    cases b <;> cases b'
    · exact absurd rfl hb
    · exact h
    · exact h.symm
    · exact absurd rfl hb
  · simp only [he, ← hf]
    exact hr.symm

/-- Two listings of the same chords differ by the numbering and by exchanging the ends. -/
theorem IsListedBy.exists_renumber {S : Chords (Fin k × Circle)} {m' : ℕ}
    {e : Fin m → Bool → Fin k × ℝ} {e' : Fin m' → Bool → Fin k × ℝ} (h : S.IsListedBy e)
    (h' : S.IsListedBy e') :
    ∃ (σ : Fin m' → Fin m) (f : Fin m' → Bool), σ.Injective ∧
      ∀ j b, place (e' j b) = place (e (σ j) (xor (f j) b)) := by
  have h1 : ∀ j, ∃ (i : Fin m) (f : Bool), ∀ b, place (e' j b) = place (e i (xor f b)) := by
    intro j
    have h2 : s(place (e' j false), place (e' j true)) ∈ S.pairs := h'.pairs_eq ▸ ⟨j, rfl⟩
    rw [h.pairs_eq] at h2
    obtain ⟨i, hi⟩ := h2
    rcases Sym2.eq_iff.1 hi with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨i, false, fun b => by cases b <;> simp [h3, h4]⟩
    · exact ⟨i, true, fun b => by cases b <;> simp [h3, h4]⟩
  choose σ f hσ using h1
  refine ⟨σ, f, fun j j' hj => ?_, hσ⟩
  refine (h'.injective j false j' (xor (f j') (f j)) ?_).1
  rw [hσ, hσ, hj]
  congr 2
  cases f j <;> cases f j' <;> rfl

/-- **The base points, the numbering of the chords and the order of their ends do not matter**:
two listings of the same chords, each within one turn of every circle, have the same chord
diagram. -/
theorem IsListedBy.ofEndpoints_eq {S : Chords (Fin k × Circle)} {m' : ℕ}
    {e : Fin m → Bool → Fin k × ℝ} {e' : Fin m' → Bool → Fin k × ℝ} (h : S.IsListedBy e)
    (h' : S.IsListedBy e') {s s' : Fin k → ℝ} (hs : InTurn s e) (hs' : InTurn s' e') :
    ofEndpoints e' = ofEndpoints e := by
  obtain ⟨σ, f, hσ, hf⟩ := h.exists_renumber h'
  obtain ⟨τ, -, hτ, -⟩ := h'.exists_renumber h
  obtain rfl : m = m' := le_antisymm (by simpa using Fintype.card_le_of_injective τ hτ)
    (by simpa using Fintype.card_le_of_injective σ hσ)
  set g : Fin m → Bool → Fin k × ℝ := fun j b => e (σ j) (xor (f j) b) with hg
  have hg' : ∀ j b, e' j b = ((g j b).1, toIcoMod Real.two_pi_pos (s' (g j b).1) (g j b).2) := by
    intro j b
    have h1 : (e' j b).1 = (g j b).1 := (Prod.ext_iff.1 (hf j b)).1
    have h2 : Circle.exp (e' j b).2 = Circle.exp (g j b).2 := (Prod.ext_iff.1 (hf j b)).2
    obtain ⟨z, hz⟩ := Circle.exp_eq_exp.1 h2
    refine Prod.ext h1 ?_
    rw [← h1]
    refine ((toIcoMod_eq_iff Real.two_pi_pos).2 ⟨hs' j b, -z, ?_⟩).symm
    rw [hz, zsmul_eq_mul]
    push_cast
    ring
  have hgs : g = fun j b => ((g j b).1, toIcoMod Real.two_pi_pos (s (g j b).1) (g j b).2) := by
    funext j b
    exact Prod.ext rfl ((toIcoMod_eq_self Real.two_pi_pos).2 (hs _ _)).symm
  have h1 := ofEndpoints_relabel e (fun j b j' b' h3 => h.injective j b j' b' (congrArg place h3))
    (Equiv.ofBijective σ ⟨hσ, Finite.injective_iff_surjective.1 hσ⟩) f
  have h2 : ofEndpoints g = ofEndpoints e := h1
  rw [funext fun j => funext (hg' j), ofEndpoints_toIcoMod, ← h2]
  conv_rhs => rw [hgs]
  rw [ofEndpoints_toIcoMod]

/-- The chord diagram read from a finite set of chords on `k` round circles: the ends of the
chords on each circle are met in counterclockwise order from the point `1`. -/
noncomputable def diagram (S : Chords (Fin k × Circle)) : OnCircles k :=
  ofEndpoints (S.exists_isListedBy 0).choose_spec.choose

/-- The diagram may be read with any numbering of the chords and from any base points. -/
theorem diagram_eq_ofEndpoints {S : Chords (Fin k × Circle)} {e : Fin m → Bool → Fin k × ℝ}
    (h : S.IsListedBy e) {s : Fin k → ℝ} (hs : InTurn s e) : S.diagram = ofEndpoints e :=
  h.ofEndpoints_eq (S.exists_isListedBy 0).choose_spec.choose_spec.1 hs
    (S.exists_isListedBy 0).choose_spec.choose_spec.2

/-- The chords joining the listed pairs of places. -/
noncomputable def ofListing (e : Fin m → Bool → Fin k × ℝ)
    (he : ∀ j b j' b', place (e j b) = place (e j' b') → j = j' ∧ b = b') :
    Chords (Fin k × Circle) where
  pairs := Set.range fun j => s(place (e j false), place (e j true))
  finite := Set.finite_range _
  not_isDiag := by
    rintro _ ⟨j, rfl⟩ h
    exact Bool.false_ne_true (he _ _ _ _ (Sym2.mk_isDiag_iff.1 h)).2
  eq_of_mem := by
    have key : ∀ j p, p ∈ s(place (e j false), place (e j true)) → ∃ b, p = place (e j b) :=
      fun j p hp => (Sym2.mem_iff.1 hp).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
    rintro _ ⟨j, rfl⟩ _ ⟨j', rfl⟩ p hp hp'
    obtain ⟨b, rfl⟩ := key j p hp
    obtain ⟨b', h⟩ := key j' _ hp'
    rw [(he _ _ _ _ h).1]

/-- The chords joining listed pairs of places are listed by them. -/
theorem isListedBy_ofListing (e : Fin m → Bool → Fin k × ℝ)
    (he : ∀ j b j' b', place (e j b) = place (e j' b') → j = j' ∧ b = b') :
    (ofListing e he).IsListedBy e :=
  ⟨he, rfl⟩

/-- Within one turn a point of the circle has one angle. -/
theorem eq_of_exp_eq_of_mem_Ico {a s t : ℝ} (hs : s ∈ Set.Ico a (a + 2 * Real.pi))
    (ht : t ∈ Set.Ico a (a + 2 * Real.pi)) (h : Circle.exp s = Circle.exp t) : s = t := by
  obtain ⟨z, hz⟩ := Circle.exp_eq_exp.1 h
  have h1 : |(z : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
    rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos, abs_lt]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have h2 : |(z : ℝ)| < 1 := lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le
  have h3 : z = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  rw [hz, h3]
  simp

/-- **Every chord diagram can be drawn** as a finite set of chords on round circles. -/
theorem exists_diagram_eq (D : OnCircles k) :
    ∃ S : Chords (Fin k × Circle), S.diagram = D := by
  obtain ⟨m, e, hI, he, rfl⟩ := exists_ofEndpoints_eq D
  have he' : ∀ j b j' b', place (e j b) = place (e j' b') → j = j' ∧ b = b' := fun j b j' b' h =>
    he j b j' b' (Prod.ext (Prod.ext_iff.1 h).1 (eq_of_exp_eq_of_mem_Ico (a := 0)
      (by simpa using hI j b) (by simpa using hI j' b') (Prod.ext_iff.1 h).2))
  exact ⟨ofListing e he', diagram_eq_ofEndpoints (isListedBy_ofListing e he') (s := 0)
    fun j b => by simpa using hI j b⟩

/-- The order of a chord diagram is the number of chords of a drawing. -/
theorem order_diagram (S : Chords (Fin k × Circle)) : S.diagram.order = S.pairs.ncard := by
  obtain ⟨m, e, he, hI⟩ := S.exists_isListedBy 0
  rw [diagram_eq_ofEndpoints he hI, order_ofEndpoints, he.pairs_eq, ← Set.image_univ,
    Set.ncard_image_of_injective, Set.ncard_univ, Nat.card_fin]
  intro j j' h
  rcases Sym2.eq_iff.1 h with h | h
  · exact (he.injective _ _ _ _ h.1).1
  · exact (he.injective _ _ _ _ h.1).1

/-! ### Moving the points of the circles -/

/-- A map of the circle is increasing: it is covered by a continuous strictly increasing function
of the angle. For a homeomorphism this says that it preserves the orientation. -/
def IsIncreasing (φ : Circle → Circle) : Prop :=
  ∃ F : ℝ → ℝ, Continuous F ∧ StrictMono F ∧ ∀ t, φ (Circle.exp t) = Circle.exp (F t)

/-- Injective maps of the circles together are injective. -/
theorem injective_move {φ : Fin k → Circle → Circle} (hφ : ∀ c, (φ c).Injective) :
    Function.Injective fun p : Fin k × Circle => (p.1, φ p.1 p.2) := by
  rintro ⟨c, z⟩ ⟨c', z'⟩ h
  obtain rfl : c = c' := congrArg Prod.fst h
  exact Prod.ext rfl (hφ c (congrArg Prod.snd h))

/-- The map `φ c` of each circle carries the chords of `S` to those of `T`. -/
def IsCarriedTo (φ : Fin k → Circle → Circle) (S T : Chords (Fin k × Circle)) : Prop :=
  T.pairs = Sym2.map (fun p => (p.1, φ p.1 p.2)) '' S.pairs

/-- **A chord diagram does not change** when the points of each circle are moved by an
orientation-preserving homeomorphism. -/
theorem diagram_eq_of_isIncreasing {S T : Chords (Fin k × Circle)} (φ : Fin k → Circle ≃ₜ Circle)
    (hφ : ∀ c, IsIncreasing (φ c)) (h : IsCarriedTo (fun c => φ c) S T) :
    T.diagram = S.diagram := by
  choose F hF hmono hlift using hφ
  have hper : ∀ c t, F c (t + 2 * Real.pi) = F c t + 2 * Real.pi := fun c t => by
    have h1 := Circle.lift_add_two_pi (f := ((φ c : Circle ≃ₜ Circle) : C(Circle, Circle))) (hF c)
      (fun t => (hlift c t).symm) t
    rcases Circle.degree_homeomorph (φ c) with h2 | h2
    · rw [h2] at h1
      simpa using h1
    · rw [h2] at h1
      have h3 := hmono c (show t < t + 2 * Real.pi by linarith [Real.pi_pos])
      push_cast at h1
      linarith [Real.pi_pos]
  obtain ⟨m, e, he, hI⟩ := S.exists_isListedBy 0
  set e' : Fin m → Bool → Fin k × ℝ := fun j b => ((e j b).1, F (e j b).1 (e j b).2) with he'
  have hplace : ∀ j b, place (e' j b) = ((e j b).1, φ (e j b).1 (place (e j b)).2) := fun j b =>
    Prod.ext rfl (hlift _ _).symm
  have hT : T.IsListedBy e' := by
    refine ⟨fun j b j' b' h1 => he.injective _ _ _ _ ?_, ?_⟩
    · rw [hplace, hplace] at h1
      have h2 : (e j b).1 = (e j' b').1 := (Prod.ext_iff.1 h1).1
      have h3 : φ (e j b).1 (place (e j b)).2 = φ (e j' b').1 (place (e j' b')).2 :=
        (Prod.ext_iff.1 h1).2
      rw [h2] at h3
      exact Prod.ext h2 ((φ _).injective h3)
    · rw [show T.pairs = _ from h, he.pairs_eq, ← Set.range_comp]
      congr 1
      funext j
      simp only [Function.comp_apply, Sym2.map_mk, hplace]
      rfl
  have hI' : InTurn (fun c => F c 0) e' := fun j b => by
    have h1 := hI j b
    simp only [Pi.zero_apply, zero_add] at h1
    have h2 := hper (e j b).1 0
    rw [zero_add] at h2
    exact ⟨(hmono _).monotone h1.1, h2 ▸ hmono _ h1.2⟩
  rw [diagram_eq_ofEndpoints hT hI', diagram_eq_ofEndpoints he hI]
  exact ofEndpoints_strictMono e F hmono

/-! ### Drawings of one diagram -/

/-- The ends on one circle in the order of their angles. -/
theorem exists_sorted (e : Fin m → Bool → Fin k × ℝ)
    (he : ∀ j b j' b', e j b = e j' b' → j = j' ∧ b = b') (c : Fin k) :
    ∃ l : List (Fin m × Bool), (∀ x, x ∈ l ↔ (e x.1 x.2).1 = c) ∧
      (l.map fun x => (e x.1 x.2).2).Pairwise (· < ·) ∧
      endpointWords e c = l.map fun x => (x.1 : ℕ) := by
  set r : Fin m × Bool → Fin m × Bool → Prop := fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2
  have : Std.Total r := ⟨fun a b => le_total _ _⟩
  have : IsTrans (Fin m × Bool) r := ⟨fun a b c hab hbc => le_trans hab hbc⟩
  set l := (Finset.univ.toList.filter fun x : Fin m × Bool => (e x.1 x.2).1 = c).insertionSort r
    with hl
  have hmem : ∀ x, x ∈ l ↔ (e x.1 x.2).1 = c := fun x => by
    simp [hl, List.mem_insertionSort, List.mem_filter]
  have hnd : l.Nodup := (List.perm_insertionSort r _).nodup_iff.2
    ((Finset.nodup_toList _).filter _)
  have hlt : l.Pairwise fun x y => (e x.1 x.2).2 < (e y.1 y.2).2 := by
    refine ((List.pairwise_insertionSort r _).and hnd).imp_of_mem fun {x y} hx hy h => ?_
    refine lt_of_le_of_ne h.1 fun h1 => h.2 ?_
    have h2 := he _ _ _ _ (Prod.ext (((hmem x).1 hx).trans ((hmem y).1 hy).symm) h1)
    exact Prod.ext h2.1 h2.2
  exact ⟨l, hmem, List.pairwise_map.2 hlt, endpointWords_eq_map_of_pairwise_lt e c hmem hlt⟩

/-- Increasing angles within one turn. -/
def IsTurn (l : List ℝ) : Prop :=
  l.Pairwise (· < ·) ∧ ∀ x ∈ l, ∀ y ∈ l, x < y + 2 * Real.pi

/-- Some of these angles are again within one turn. -/
theorem IsTurn.sublist {l l' : List ℝ} (h : IsTurn l) (hs : l'.Sublist l) : IsTurn l' :=
  ⟨h.1.sublist hs, fun x hx y hy => h.2 x (hs.subset hx) y (hs.subset hy)⟩

/-- The angles on one circle of a listing, in increasing order, lie within one turn. -/
theorem isTurn_of_inTurn {s : Fin k → ℝ} {e : Fin m → Bool → Fin k × ℝ} (hI : InTurn s e)
    {c : Fin k} {l : List (Fin m × Bool)} (hc : ∀ x ∈ l, (e x.1 x.2).1 = c)
    (hl : (l.map fun x => (e x.1 x.2).2).Pairwise (· < ·)) :
    IsTurn (l.map fun x => (e x.1 x.2).2) := by
  refine ⟨hl, fun x hx y hy => ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
  have h1 := hI a.1 a.2
  have h2 := hI b.1 b.2
  rw [hc a ha] at h1
  rw [hc b hb] at h2
  linarith [h1.2, h2.1]

/-- Points of the circle at increasing angles within one turn, each with a label, read from another
one of them, are again at increasing angles within one turn. -/
theorem IsTurn.exists_rotate {α : Type*} {l : List (ℝ × α)} (hl : IsTurn (l.map Prod.fst))
    (r : ℕ) : ∃ l' : List (ℝ × α), IsTurn (l'.map Prod.fst) ∧
      l'.map (Prod.map Circle.exp id) = (l.map (Prod.map Circle.exp id)).rotate r := by
  induction r with
  | zero => exact ⟨l, hl, by simp⟩
  | succ r ih =>
    obtain ⟨l', hl', h⟩ := ih
    rw [← List.rotate_rotate, ← h]
    obtain _ | ⟨x, t⟩ := l'
    · exact ⟨[], hl', by simp⟩
    · rw [List.map_cons] at hl'
      have hx := List.pairwise_cons.1 hl'.1
      have hpi := Real.pi_pos
      refine ⟨t ++ [(x.1 + 2 * Real.pi, x.2)], ?_, by simp [Circle.exp_add, Prod.map]⟩
      rw [List.map_append, List.map_singleton]
      refine ⟨List.pairwise_append.2 ⟨hx.2, List.pairwise_singleton _ _,
        fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩
      · rw [List.mem_singleton.1 hb]
        exact hl'.2 a (List.mem_cons_of_mem _ ha) x.1 List.mem_cons_self
      · rcases List.mem_append.1 ha with ha | ha <;> rcases List.mem_append.1 hb with hb | hb
        · exact hl'.2 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
        · rw [List.mem_singleton.1 hb]
          linarith [hl'.2 a (List.mem_cons_of_mem _ ha) x.1 List.mem_cons_self]
        · rw [List.mem_singleton.1 ha]
          linarith [hx.1 b hb]
        · rw [List.mem_singleton.1 ha, List.mem_singleton.1 hb]
          linarith

/-- Points at increasing angles within one turn are carried to as many other such points by an
orientation-preserving diffeomorphism. -/
theorem IsTurn.exists_diffeomorph {A B : List ℝ} (hA : IsTurn A) (hB : IsTurn B)
    (h : A.length = B.length) :
    ∃ φ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
      Surface.circleOrientation.Preserves Surface.circleOrientation φ ∧
      (A.map Circle.exp).map φ = B.map Circle.exp := by
  obtain ⟨φ, hφ, he⟩ := ChordPicture.exists_diffeomorph_through (n := A.length)
    (a := fun i => A[i]) (b := fun i => B[(i : ℕ)])
    (fun i j hij => List.pairwise_iff_getElem.1 hA.1 i j i.2 j.2 hij)
    (fun i j hij => List.pairwise_iff_getElem.1 hB.1 i j (h ▸ i.2) (h ▸ j.2) hij)
    (fun i j => hA.2 _ (List.getElem_mem _) _ (List.getElem_mem _))
    (fun i j => hB.2 _ (List.getElem_mem _) _ (List.getElem_mem _))
  refine ⟨φ, hφ, List.ext_getElem (by simpa using h) fun i h1 h2 => ?_⟩
  have h3 : i < A.length := by simpa using h1
  simpa using he ⟨i, h3⟩

/-- Drawings of one chord diagram are carried to each other by orientation-preserving
diffeomorphisms of the circles. -/
theorem exists_diffeomorph_of_diagram_eq {S T : Chords (Fin k × Circle)}
    (h : S.diagram = T.diagram) :
    ∃ φ : Fin k → Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
      (∀ c, Surface.circleOrientation.Preserves Surface.circleOrientation (φ c)) ∧
      IsCarriedTo (fun c => φ c) S T := by
  obtain ⟨m, e, he, hI⟩ := S.exists_isListedBy 0
  obtain ⟨m', e', he', hI'⟩ := T.exists_isListedBy 0
  rw [diagram_eq_ofEndpoints he hI, diagram_eq_ofEndpoints he' hI'] at h
  obtain ⟨r, f, -, hw⟩ := (OnCircles.mk_eq_mk_iff (isCode_endpointWords e)
    (isCode_endpointWords e')).1 h.symm
  have hd : ∀ j b j' b', e j b = e j' b' → j = j' ∧ b = b' := fun j b j' b' h1 =>
    he.injective _ _ _ _ (congrArg place h1)
  have hd' : ∀ j b j' b', e' j b = e' j' b' → j = j' ∧ b = b' := fun j b j' b' h1 =>
    he'.injective _ _ _ _ (congrArg place h1)
  choose L hL hLs hLw using exists_sorted e hd
  choose L' hL' hLs' hLw' using exists_sorted e' hd'
  -- the ends on one circle correspond in the order of the trip round it
  have hφ : ∀ c, ∃ φ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
      Surface.circleOrientation.Preserves Surface.circleOrientation φ ∧
      (((L c).rotate (r c)).map fun x => φ (place (e x.1 x.2)).2) =
        (L' c).map fun y => (place (e' y.1 y.2)).2 := by
    intro c
    have hT : IsTurn (((L c).map fun x => ((e x.1 x.2).2, x)).map Prod.fst) := by
      rw [List.map_map]
      exact isTurn_of_inTurn hI (fun x => (hL c x).1) (hLs c)
    have hT' : IsTurn ((L' c).map fun x => (e' x.1 x.2).2) := isTurn_of_inTurn hI'
      (fun x => (hL' c x).1) (hLs' c)
    obtain ⟨A, hA, hAe⟩ := hT.exists_rotate (r c)
    have hlen : (A.map Prod.fst).length = ((L' c).map fun x => (e' x.1 x.2).2).length := by
      have h1 := congrArg List.length hAe
      have h2 := congrArg List.length (hw c)
      rw [hLw, hLw'] at h2
      simp only [List.length_map, List.length_rotate] at h1 h2 ⊢
      rw [h1, h2]
    obtain ⟨φ, hφ, hφe⟩ := hA.exists_diffeomorph hT' hlen
    refine ⟨φ, hφ, ?_⟩
    have h1 := congrArg (List.map fun x : Circle × Fin m × Bool => φ x.1) hAe
    rw [List.map_rotate, List.map_map, List.map_map, List.map_map, ← List.map_rotate] at h1
    rw [List.map_map, List.map_map, List.map_map] at hφe
    exact h1.symm.trans hφe
  choose φ hφ hφe using hφ
  refine ⟨φ, hφ, ?_⟩
  have hpair : ∀ c, (((L c).rotate (r c)).map fun x => (f x.1, φ c (place (e x.1 x.2)).2)) =
      (L' c).map fun y => ((y.1 : ℕ), (place (e' y.1 y.2)).2) := fun c => by
    rw [← List.zip_map', ← List.zip_map', hφe, ← hLw', hw, hLw, ← List.map_rotate, List.map_map]
    rfl
  set mv : Fin k × Circle → Fin k × Circle := fun p => (p.1, φ p.1 p.2) with hmv
  have hmvi : mv.Injective := injective_move fun c => (φ c).injective
  have hA : ∀ x : Fin m × Bool, ∃ y : Fin m' × Bool,
      (y.1 : ℕ) = f x.1 ∧ place (e' y.1 y.2) = mv (place (e x.1 x.2)) := fun x => by
    obtain ⟨y, hy, h1⟩ := List.mem_map.1 (hpair _ ▸ List.mem_map_of_mem
      (List.mem_rotate.2 ((hL _ x).2 rfl)))
    have h2 := Prod.ext_iff.1 h1
    exact ⟨y, h2.1, Prod.ext ((hL' _ y).1 hy) h2.2⟩
  have hB : ∀ y : Fin m' × Bool, ∃ x : Fin m × Bool,
      place (e' y.1 y.2) = mv (place (e x.1 x.2)) := fun y => by
    obtain ⟨x, hx, h1⟩ := List.mem_map.1 ((hpair _).symm ▸ List.mem_map_of_mem ((hL' _ y).2 rfl))
    have h2 := (hL _ x).1 (List.mem_rotate.1 hx)
    refine ⟨x, Prod.ext h2.symm ?_⟩
    have h3 := (Prod.ext_iff.1 h1).2
    simp only at h3
    rw [← h3, hmv]
    simp only [place]
    rw [h2]
  -- so the chords correspond
  have hsub : ∀ j, Sym2.map mv s(place (e j false), place (e j true)) ∈ T.pairs := fun j => by
    obtain ⟨y, hy, hy'⟩ := hA (j, false)
    obtain ⟨z, hz, hz'⟩ := hA (j, true)
    obtain ⟨i, b⟩ := y
    obtain ⟨i', b'⟩ := z
    obtain rfl : i = i' := Fin.ext (hy.trans hz.symm)
    rw [Sym2.map_mk, ← hy', ← hz', he'.pairs_eq]
    refine ⟨i, ?_⟩
    have hne : b ≠ b' := by
      rintro rfl
      exact Bool.false_ne_true (he.injective _ _ _ _ (hmvi (hy'.symm.trans hz'))).2
    cases b <;> cases b'
    · exact absurd rfl hne
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hne
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨i, rfl⟩ := he'.pairs_eq ▸ hx
    obtain ⟨⟨j, b⟩, h1⟩ := hB (i, false)
    refine ⟨_, he.pairs_eq ▸ ⟨j, rfl⟩, T.eq_of_mem _ (hsub j) _ hx (mv (place (e j b))) ?_ ?_⟩
    · exact Sym2.mem_map.2 ⟨_, by cases b <;> simp, rfl⟩
    · rw [← h1]
      exact Sym2.mem_mk_left _ _
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨j, rfl⟩ := he.pairs_eq ▸ hx
    exact hsub j

/-- An orientation-preserving diffeomorphism of the circle is increasing. -/
theorem isIncreasing_of_preserves {φ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle}
    (hφ : Surface.circleOrientation.Preserves Surface.circleOrientation φ) : IsIncreasing φ := by
  obtain ⟨D, hD, hDe, -, hpos⟩ := Circle.exists_lift_of_preserves φ hφ
  exact ⟨D, hD.continuous, strictMono_of_deriv_pos hpos, fun t => (hDe t).symm⟩

/-- **Chord diagrams are sets of chords up to orientation-preserving diffeomorphism.** Two finite
sets of chords on round circles show the same chord diagram exactly when orientation-preserving
diffeomorphisms of the circles carry one to the other. -/
theorem diagram_eq_iff_diffeomorph {S T : Chords (Fin k × Circle)} :
    S.diagram = T.diagram ↔ ∃ φ : Fin k → Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
      (∀ c, Surface.circleOrientation.Preserves Surface.circleOrientation (φ c)) ∧
      IsCarriedTo (fun c => φ c) S T :=
  ⟨exists_diffeomorph_of_diagram_eq, fun ⟨φ, hφ, h⟩ => (diagram_eq_of_isIncreasing
    (fun c => (φ c).toHomeomorph) (fun c => isIncreasing_of_preserves (hφ c)) h).symm⟩

/-- **Chord diagrams are sets of chords up to orientation-preserving homeomorphism**, the form
in which the definition is also given. -/
theorem diagram_eq_iff_homeomorph {S T : Chords (Fin k × Circle)} :
    S.diagram = T.diagram ↔ ∃ φ : Fin k → Circle ≃ₜ Circle,
      (∀ c, IsIncreasing (φ c)) ∧ IsCarriedTo (fun c => φ c) S T :=
  ⟨fun h => by
    obtain ⟨φ, hφ, h1⟩ := exists_diffeomorph_of_diagram_eq h
    exact ⟨fun c => (φ c).toHomeomorph, fun c => isIncreasing_of_preserves (hφ c), h1⟩,
    fun ⟨φ, hφ, h⟩ => (diagram_eq_of_isIncreasing φ hφ h).symm⟩

end Chords

end Checks
