/-
Tests of the capping paths of chord ends and of the classes of boundary arcs.
-/
import Canon.KnotContact.DiscWeight.Sanity
import Canon.KnotContact.LinkWord
import Canon.Lemmas.KnotContact.AxisChord
import Canon.Lemmas.KnotContact.DiscWeight.EndpointPaths
import Canon.Lemmas.KnotContact.LinkArcs
import Canon.Lemmas.KnotContact.MirrorStrip
import Canon.Lemmas.KnotContact.MixedStripWord
import Canon.Lemmas.KnotContact.StandardStructure
import Canon.Lemmas.KnotContact.UnknotTorus
import Canon.Lemmas.FurtherNotions.KnotContact.HalfTurns
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.SameDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Link
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.SeifertFrame

/-!
# Tests of the words of discs

On the round circle with the vertical normal field: coordinates of the ends of the diameter and
the strip over it.  Every arc on the cone over the torus has exactly one class, whatever the Seifert
normal field; a field that links the knot gives none, and longer capping paths change the class by
their turns.  A disc of the torus alone has the classes of `ConeDisc.HasArcClasses`, so the
four discs over a diameter have the classes `(0, 0)`, `(1, 0)`, `(0, 1)` and `(1, 1)`.  On the
ellipse two discs over the same chords turn by half a turn to the two sides, and their classes
`(-k, 0)` and `(-k, -1)` differ by a meridian.  Over any chord the straight strip has that chord
between two trivial classes.
-/

noncomputable section

namespace KnotContact.LinkWordSanity

open Real Filter
open scoped Topology

variable {p : Space} {coord : LinkChord Knot.unknot p → Bool → ℝ × ℝ}

/-- A chord ends where the flow takes it. -/
theorem diameter_endAt (p : Space) :
    ((diameter p).endAt false).1 = !₂[1, 0, 0] ∧ ((diameter p).endAt true).1 = !₂[-1, 0, 0] := by
  refine ⟨rfl, ?_⟩
  change (diameter p).finish.1 = _
  rw [diameter_finish, torusPoint_unknot]
  simp

/-! ### Capping paths -/

/-- Capping paths of all ends exist. -/
theorem exists_endCoordinates (p : Space) :
    ∃ coord : LinkChord Knot.unknot p → Bool → ℝ × ℝ,
      IsEndCoordinates Knot.unknot verticalNormal p coord :=
  ⟨fun c b => unknotCoordinates (c.endAt b), DiscWeightSanity.isSeifertNormal_vertical,
    fun _ _ h => torusPoint_unknotCoordinates h⟩

/-- The diameter begins at the parameter zero with the covector pointing inwards, at the angle
`-π / 2`, and ends at the parameter `π` with it pointing outwards, up to periods. -/
theorem diameter_coordinates (h : IsEndCoordinates Knot.unknot verticalNormal p coord) :
    (∃ m n : ℤ, coord (diameter p) false = (m * (2 * π), -(π / 2) + n * (2 * π))) ∧
      ∃ m n : ℤ, coord (diameter p) true = (π + m * (2 * π), π / 2 + n * (2 * π)) := by
  constructor
  · obtain ⟨m, n, hm, hn⟩ := torusPoint_unknot_inj
      ((diameter_start p).symm.trans (h.torusPoint_eq (diameter p) false (diameter_isPure p).1).symm)
    exact ⟨m, n, Prod.ext (by simpa using hm) hn⟩
  · obtain ⟨m, n, hm, hn⟩ := torusPoint_unknot_inj
      ((diameter_finish p).symm.trans (h.torusPoint_eq (diameter p) true (diameter_isPure p).2).symm)
    exact ⟨m, n, Prod.ext hm hn⟩

/-- One point of the plane does not serve for all ends. -/
theorem not_const_endCoordinates (p : Space) (a : ℝ × ℝ) :
    ¬ IsEndCoordinates Knot.unknot verticalNormal p fun _ _ => a := by
  intro h
  have e := (h.torusPoint_eq (diameter p) false (diameter_isPure p).1).symm.trans
    (h.torusPoint_eq (diameter p) true (diameter_isPure p).2)
  have := congrArg (fun x : Phase => x.1 0) e
  simp [(diameter_endAt p).1, (diameter_endAt p).2] at this
  norm_num at this

/-- Another path to the same end differs from a given one by periods. -/
theorem endCoordinates_add_period (h : IsEndCoordinates Knot.unknot verticalNormal p coord)
    (m n : LinkChord Knot.unknot p → Bool → ℤ) :
    IsEndCoordinates Knot.unknot verticalNormal p fun c b =>
      ((coord c b).1 + m c b * (2 * π), (coord c b).2 + n c b * (2 * π)) :=
  ⟨h.isSeifertNormal, fun c b hb => (torusPoint_unknot_add _ _ _ _).trans (h.torusPoint_eq c b hb)⟩

section CappingPaths

variable {K : SpaceKnot} {p : Space} {N : ℝ → Space} {coord coord' : LinkChord K p → Bool → ℝ × ℝ}

/-- For every Seifert normal field of every knot there are capping paths. -/
theorem exists_endCoordinates_of_isSeifertNormal (hN : IsSeifertNormal K N) (p : Space) :
    ∃ coord : LinkChord K p → Bool → ℝ × ℝ, IsEndCoordinates K N p coord := by
  choose f hf using fun x : unitConormal K => exists_torusPoint hN x.2
  classical
  refine ⟨fun c b => if h : c.endAt b ∈ unitConormal K then f ⟨_, h⟩ else 0, hN, fun c b h => ?_⟩
  simp only [dif_pos h]
  exact hf ⟨_, h⟩

/-- The straight path to the coordinates of an end on the torus is a path on the torus from the base
point to that end. -/
theorem exists_cappingPath (h : IsEndCoordinates K N p coord) {c : LinkChord K p} {b : Bool}
    (hb : c.endAt b ∈ unitConormal K) :
    ∃ γ : Path (torusPoint K N 0 0) (c.endAt b), ∀ t : unitInterval, γ t ∈ unitConormal K ∧
      γ t = torusPoint K N (t * (coord c b).1) (t * (coord c b).2) := by
  have hc : Continuous fun t : unitInterval =>
      torusPoint K N ((t : ℝ) * (coord c b).1) ((t : ℝ) * (coord c b).2) :=
    h.isSeifertNormal.continuous_torusPoint.comp (f := fun t : unitInterval =>
      ((t : ℝ) * (coord c b).1, (t : ℝ) * (coord c b).2)) (by fun_prop)
  exact ⟨⟨⟨_, hc⟩, by simp, by simpa using h.torusPoint_eq c b hb⟩,
    fun t => ⟨DiscWeightSanity.torusPoint_mem h.isSeifertNormal _ _, rfl⟩⟩

/-- Two capping paths to one end differ by turns along the knot and about it. -/
theorem exists_turns_of_endCoordinates (h : IsEndCoordinates K N p coord)
    (h' : IsEndCoordinates K N p coord') {c : LinkChord K p} {b : Bool}
    (hb : c.endAt b ∈ unitConormal K) :
    ∃ m n : ℤ, coord c b - coord' c b = (m * (2 * π), n * (2 * π)) := by
  obtain ⟨m, n, hm, hn⟩ := exists_int_of_torusPoint_eq h.isSeifertNormal
    ((h.torusPoint_eq c b hb).trans (h'.torusPoint_eq c b hb).symm)
  exact ⟨m, n, Prod.ext hm hn⟩

/-- A normal field that turns `k ≠ 0` times about the knot gives no capping paths: its push-offs link
the knot. -/
theorem not_endCoordinates_turned (hN : IsSeifertNormal K N) {k : ℤ} (hk : k ≠ 0)
    (coord : LinkChord K p → Bool → ℝ × ℝ) :
    ¬ IsEndCoordinates K (fun s => (torusPoint K N s (k * s)).2) p coord :=
  fun h => hN.not_turned hk h.isSeifertNormal

end CappingPaths

/-- Nor does a normal field that jumps at one parameter. -/
theorem not_endCoordinates_jump (coord : LinkChord Knot.unknot p → Bool → ℝ × ℝ) :
    ¬ IsEndCoordinates Knot.unknot (fun s => if s = -1 then -verticalNormal s else verticalNormal s)
      p coord := fun h => by
  have e := h.isSeifertNormal.periodic (-1)
  have h1 : (-1 : ℝ) + 2 * π ≠ -1 := by linarith [pi_pos]
  have := congrArg (fun v : Space => v 2) e
  simp only [verticalNormal, h1, if_false, if_true, PiLp.neg_apply] at this
  change (1 : ℝ) = -1 at this
  norm_num at this

/-! ### Classes of arcs -/

/-- One puncture cuts the boundary into the two rays from it. -/
theorem arc_mixedStrip :
    mixedStrip.arc ⟨0, Nat.succ_pos _⟩ = Set.Iio 0 ∧
      mixedStrip.arc ⟨1, Nat.lt_succ_self _⟩ = Set.Ioi 0 := by
  constructor <;> ext s <;> simp [LinkDisc.arc, mixedStrip]

/-- The arc of the strip with two positive ends rises by half a turn about the vertex; capping
paths with `k` turns along the knot where it ends make it the class `-k` of the longitude. -/
theorem mixedStrip_class (k : ℤ) :
    mixedStrip.HasArcClass vertexNormal (fun c b => vertexPoint k (c.endAt b)) ⟨0, Nat.succ_pos _⟩
      (Multiplicative.ofAdd (-k, 0)) :=
  hasArcClass_mixedStrip k _ rfl

/-- The class of an arc is unique, whatever the lift. -/
theorem hasArcClass_unique {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
    {D : LinkDisc K p J} {N : ℝ → Space} {coord : LinkChord K p → Bool → ℝ × ℝ}
    {j : Fin (D.arity + 1)} {γ γ' : Multiplicative (ℤ × ℤ)} (h : D.HasArcClass N coord j γ)
    (h' : D.HasArcClass N coord j γ') : γ = γ' := by
  obtain ⟨hN, -, f, hf, hl, ha, hb⟩ := h
  obtain ⟨-, -, g, hg, hl', ha', hb'⟩ := h'
  have := D.arcBegin_neBot j
  have := D.arcEnd_neBot j
  obtain ⟨t, ht⟩ := Filter.nonempty_of_mem (D.arc_mem_arcBegin j)
  have hd : ∀ s ∈ D.arc j, f s - g s = f t - g t := fun s hs =>
    lift_sub_const hN (D.isPreconnected_arc j) hf hg (fun u hu => (hl u hu).trans (hl' u hu).symm)
      hs ht
  have e0 : f t - g t = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (sub_self (coord (D.arcSource j).1
      (D.arcSource j).2) ▸ ha.sub ha') ?_
    exact eventually_of_mem (D.arc_mem_arcBegin j) fun s hs => (hd s hs).symm
  have e := tendsto_nhds_unique_of_eventuallyEq hb hb'
    (eventually_of_mem (D.arc_mem_arcEnd j) fun s hs => sub_eq_zero.1 ((hd s hs).trans e0))
  have e' := add_left_cancel e
  simp [Prod.ext_iff, pi_ne_zero] at e'
  exact Multiplicative.toAdd.injective (Prod.ext e'.1 e'.2)

section General

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {N N' : ℝ → Space}
  {coord : LinkChord K p → Bool → ℝ × ℝ}

/-- Every arc on the cone over `Λ_K` has exactly one class, and an arc on the cone over the fibre
sphere has none. -/
theorem existsUnique_class (hp : ∀ s, K 0 s ≠ p) (D : LinkDisc K p J) (hN : IsSeifertNormal K N)
    (hc : IsEndCoordinates K N p coord) (j : Fin (D.arity + 1)) :
    ((∀ t ∈ D.arc j, (D.toFun t).1 ∈ Set.range (K 0)) → ∃! γ, D.HasArcClass N coord j γ) ∧
      ((∀ t ∈ D.arc j, (D.toFun t).1 = p) → ∀ γ, ¬ D.HasArcClass N coord j γ) := by
  constructor
  · intro h
    obtain ⟨Q, hQ⟩ := hN.exists_isTorusFrame
    let S : LinkCoordinates K p := ⟨N, hN, Q, hQ, hp⟩
    obtain ⟨F, hF⟩ := S.exists_isChordFraming hc
    obtain ⟨A, hA⟩ := (D.isFramedDisc hF).exists_hasClasses D.puncture_strictMono
    refine ⟨_, D.hasArcClass_of_hasClasses hc hF hA j fun t ht e => ?_,
      fun γ hγ => hasArcClass_unique hγ (D.hasArcClass_of_hasClasses hc hF hA j fun t ht e => ?_)⟩
    all_goals
      obtain ⟨s, hs⟩ := h t ht
      exact hp s (hs.trans e)
  · rintro h γ ⟨-, -, f, -, hl, -⟩
    have := D.arcBegin_neBot j
    obtain ⟨t, ht⟩ := Filter.nonempty_of_mem (D.arc_mem_arcBegin j)
    exact hp _ ((congrArg Prod.fst (hl t ht)).trans (h t ht))

/-- A normal field that turns `k ≠ 0` times about the knot gives no arc a class: its push-offs link
the knot. -/
theorem not_hasArcClass_turned (hN : IsSeifertNormal K N) {k : ℤ} (hk : k ≠ 0)
    (D : LinkDisc K p J) (coord : LinkChord K p → Bool → ℝ × ℝ) (j : Fin (D.arity + 1))
    (γ : Multiplicative (ℤ × ℤ)) :
    ¬ D.HasArcClass (fun s => (torusPoint K N s (k * s)).2) coord j γ :=
  fun h => hN.not_turned hk h.1

/-- The coordinates of a point of the torus have the periods `2π`. -/
theorem torusPoint_add_turns (hN : IsSeifertNormal K N) (s θ : ℝ) (a b : ℤ) :
    torusPoint K N (s + 2 * π * a) (θ + 2 * π * b) = torusPoint K N s θ := by
  have hd : Function.Periodic (deriv (K 0)) (2 * π) := fun t => by
    rw [← deriv_comp_add_const, funext (K.periodic 0)]
  simp only [torusPoint, unitTangent, mul_comm (2 * π), (K.periodic 0).int_mul a s,
    hN.periodic.int_mul a s, hd.int_mul a s, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- Capping paths that run `m` more times along the knot and about it change the class by what they
gain at the beginning of the arc, less what they gain at its end. -/
theorem hasArcClass_add_turns {D : LinkDisc K p J} {j : Fin (D.arity + 1)}
    {γ : Multiplicative (ℤ × ℤ)} (h : D.HasArcClass N coord j γ)
    (m : LinkChord K p → Bool → ℤ × ℤ) :
    D.HasArcClass N
      (fun c b => coord c b + (2 * π) • (((m c b).1 : ℝ), ((m c b).2 : ℝ))) j
      (γ * .ofAdd (m (D.arcSource j).1 (D.arcSource j).2 -
        m (D.arcTarget j).1 (D.arcTarget j).2)) := by
  obtain ⟨hN, hc, f, hf, hl, h₁, h₂⟩ := h
  refine ⟨hN, ⟨hN, fun c b hb => ?_⟩, fun s => f s + (2 * π) •
    (((m (D.arcSource j).1 (D.arcSource j).2).1 : ℝ),
      ((m (D.arcSource j).1 (D.arcSource j).2).2 : ℝ)), hf.add continuousOn_const,
    fun s hs => ?_, h₁.add_const _, ?_⟩
  · simpa [torusPoint_add_turns hN] using hc.torusPoint_eq c b hb
  · simpa [torusPoint_add_turns hN] using hl s hs
  · convert h₂.add_const _ using 2
    ext <;> simp <;> ring

/-- A disc with boundary on the cone over `Λ_K` alone has, as a disc on the link, its turns in the
same coordinates as classes. -/
theorem hasArcTurns_iff (hp : ∀ s, K 0 s ≠ p) (D : ConeDisc K J) (hN : IsSeifertNormal K N)
    (hc : IsEndCoordinates K N p coord) (A : Fin (D.arity + 1) → Fin 2 → ℤ) :
    D.HasArcTurns hN (fun c => ⟨coord (c.toLinkChord p) false, coord (c.toLinkChord p) true,
        hc.torusPoint_eq (c.toLinkChord p) false c.start_mem,
        hc.torusPoint_eq (c.toLinkChord p) true c.finish_mem⟩) A ↔
      ∀ j, (D.toLinkDisc p).HasArcClass N coord j (.ofAdd (A j 0, A j 1)) := by
  let E := D.toLinkDisc p
  have key (A : Fin (D.arity + 1) → Fin 2 → ℤ) (h : D.HasArcTurns hN (fun c =>
      ⟨coord (c.toLinkChord p) false, coord (c.toLinkChord p) true,
        hc.torusPoint_eq (c.toLinkChord p) false c.start_mem,
        hc.torusPoint_eq (c.toLinkChord p) true c.finish_mem⟩) A)
      (j : Fin (D.arity + 1)) : E.HasArcClass N coord j (.ofAdd (A j 0, A j 1)) := by
    obtain ⟨lift, top, bot, left, right, hl, htop, hbot, hlr, ht⟩ := h
    have hj (s) (hs : s ∈ E.arc j) (i) : s ≠ D.puncture i := E.ne_puncture_of_mem_arc hs i
    obtain ⟨γ, h, -⟩ := (existsUnique_class hp E hN hc j).1 fun t ht => by
      obtain ⟨-, s, hs, -⟩ := D.boundary t (hj t ht)
      exact ⟨s, hs⟩
    suffices γ = .ofAdd (A j 0, A j 1) from this ▸ h
    obtain ⟨-, -, f, hf, hf', ha, hb⟩ := h
    have := E.arcBegin_neBot j
    have := E.arcEnd_neBot j
    have h1 : Tendsto lift (E.arcBegin j) (𝓝 (Fin.cons (α := fun _ => Fin 2 → ℝ) bot right j)) := by
      refine Fin.cases ?_ (fun i => ?_) j
      · exact hbot
      · exact (hlr i).2
    have h2 : Tendsto lift (E.arcEnd j) (𝓝 (Fin.snoc (α := fun _ => Fin 2 → ℝ) left top j)) := by
      have h {F F' : Filter ℝ} {b : Fin 2 → ℝ} (h : Tendsto lift F (𝓝 b)) (e : F' = F) :
          Tendsto lift F' (𝓝 b) := e ▸ h
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [Fin.snoc_last]
        exact h htop (dif_neg (lt_irrefl _))
      · rw [Fin.snoc_castSucc]
        exact h (hlr i).1 (dif_pos i.isLt)
    have h3 : (Fin.cons (α := fun _ => Fin 2 → ℝ) (![(coord (D.positive.toLinkChord p) true).1,
        (coord (D.positive.toLinkChord p) true).2]) (fun i =>
          ![(coord ((D.negative i).toLinkChord p) false).1,
            (coord ((D.negative i).toLinkChord p) false).2]) j) =
        ![(coord (E.arcSource j).1 (E.arcSource j).2).1,
          (coord (E.arcSource j).1 (E.arcSource j).2).2] := by
      refine Fin.cases ?_ (fun i => ?_) j <;> rfl
    have h4 : (Fin.snoc (α := fun _ => Fin 2 → ℝ) (fun i =>
          ![(coord ((D.negative i).toLinkChord p) true).1,
            (coord ((D.negative i).toLinkChord p) true).2])
        ![(coord (D.positive.toLinkChord p) false).1,
          (coord (D.positive.toLinkChord p) false).2] j) =
        ![(coord (E.arcTarget j).1 (E.arcTarget j).2).1,
          (coord (E.arcTarget j).1 (E.arcTarget j).2).2] := by
      have h (q : LinkChord K p × Bool) {q'} (e : q' = q) :
          ![(coord q.1 q.2).1, (coord q.1 q.2).2] = ![(coord q'.1 q'.2).1, (coord q'.1 q'.2).2] :=
        e ▸ rfl
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [Fin.snoc_last]
        exact h (D.positive.toLinkChord p, false) (dif_neg (lt_irrefl _))
      · rw [Fin.snoc_castSucc]
        exact h ((D.negative i).toLinkChord p, true) (dif_pos i.isLt)
    have hg : ContinuousOn (fun s => (lift s 0, lift s 1)) (E.arc j) := fun s hs =>
      have := (hl s (hj s hs)).1.continuousWithinAt (s := E.arc j)
      ((continuous_apply 0).continuousAt.comp_continuousWithinAt this).prodMk
        ((continuous_apply 1).continuousAt.comp_continuousWithinAt this)
    obtain ⟨t, ht'⟩ := Filter.nonempty_of_mem (E.arc_mem_arcBegin j)
    have h6 (s) (hs : s ∈ E.arc j) := lift_sub_const hN (E.isPreconnected_arc j) hf hg
      (fun u hu => (hf' u hu).trans (hl u (hj u hu)).2.symm) hs ht'
    have h7 {F : Filter ℝ} [F.NeBot] (hF : E.arc j ∈ F) {a : ℝ × ℝ} {b : Fin 2 → ℝ}
        (h : Tendsto f F (𝓝 a)) (h' : Tendsto lift F (𝓝 b)) :
        a - (b 0, b 1) = f t - (lift t 0, lift t 1) := by
      refine tendsto_nhds_unique_of_eventuallyEq (h.sub ((((continuous_apply 0).tendsto b).comp
        h').prodMk_nhds (((continuous_apply 1).tendsto b).comp h'))) tendsto_const_nhds ?_
      exact eventually_of_mem hF h6
    have h8 := h7 (E.arc_mem_arcBegin j) ha h1
    have h9 := h7 (E.arc_mem_arcEnd j) hb h2
    have h5 (l) : ![(coord (E.arcSource j).1 (E.arcSource j).2).1,
          (coord (E.arcSource j).1 (E.arcSource j).2).2] l +
        (Fin.snoc (α := fun _ => Fin 2 → ℝ) left top j l -
          Fin.cons (α := fun _ => Fin 2 → ℝ) bot right j l) -
        ![(coord (E.arcTarget j).1 (E.arcTarget j).2).1,
          (coord (E.arcTarget j).1 (E.arcTarget j).2).2] l = 2 * π * A j l := by
      rw [← h3, ← h4]
      exact ht j l
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (h8.trans h9.symm)
    have e3 := h5 0
    have e4 := h5 1
    simp at e1 e2 e3 e4
    refine Multiplicative.toAdd.injective (Prod.ext ?_ ?_) <;>
      refine Int.cast_injective (α := ℝ) (mul_left_cancel₀ two_pi_pos.ne' ?_)
    · change 2 * π * ((Multiplicative.toAdd γ).1 : ℝ) = 2 * π * (A j 0 : ℝ)
      linarith
    · change 2 * π * ((Multiplicative.toAdd γ).2 : ℝ) = 2 * π * (A j 1 : ℝ)
      linarith
  refine ⟨key A, fun h => ?_⟩
  obtain ⟨A', hA'⟩ := D.exists_hasArcClasses hN fun c =>
      ⟨coord (c.toLinkChord p) false, coord (c.toLinkChord p) true,
        hc.torusPoint_eq (c.toLinkChord p) false c.start_mem,
        hc.torusPoint_eq (c.toLinkChord p) true c.finish_mem⟩
  suffices A' = A from this ▸ hA'
  funext j l
  have h1 := hasArcClass_unique (key A' hA' j) (h j)
  have h2 := Prod.ext_iff.1 (Multiplicative.ofAdd.injective h1)
  fin_cases l
  exacts [h2.1, h2.2]

/-- A disc with boundary on the cone over `Λ_K` alone has, as a disc on the link, the classes of
`ConeDisc.HasArcClasses`, in the opposite order and sense, if the endpoint paths lead from the
coordinates of the ends of the chords to one point. -/
theorem hasArcClasses_iff (hp : ∀ s, K 0 s ≠ p) (D : ConeDisc K J) (hN : IsSeifertNormal K N)
    (hc : IsEndCoordinates K N p coord) {b : unitConormal K} {path : ∀ c, CappingPath b c}
    {β : Fin 2 → ℝ}
    (hs : ∀ c : ReebChord K, ChangesBy N (path c).start
      (β - ![(coord (c.toLinkChord p) false).1, (coord (c.toLinkChord p) false).2]))
    (hf : ∀ c : ReebChord K, ChangesBy N (path c).finish
      (β - ![(coord (c.toLinkChord p) true).1, (coord (c.toLinkChord p) true).2]))
    (A : Fin (D.arity + 1) → Fin 2 → ℤ) :
    D.HasArcClasses hN path A ↔
      ∀ j, (D.toLinkDisc p).HasArcClass N coord (Fin.rev j) (.ofAdd (-A j 0, -A j 1)) := by
  refine (D.hasArcClasses_iff (P := fun c => ⟨coord (c.toLinkChord p) false,
    coord (c.toLinkChord p) true, hc.torusPoint_eq (c.toLinkChord p) false c.start_mem,
    hc.torusPoint_eq (c.toLinkChord p) true c.finish_mem⟩) fun c => ⟨hs c, hf c⟩).trans
    ((hasArcTurns_iff hp D hN hc _).trans ?_)
  exact (Fin.revPerm.forall_congr_right (q := fun j => (D.toLinkDisc p).HasArcClass N coord j
    (.ofAdd (-A j.rev 0, -A j.rev 1)))).symm.trans (by simp)

/-- The Seifert normal field does not matter: for another one the capping paths to the same points
give every arc of every disc the same class. -/
theorem exists_hasArcClass_iff (hN : IsSeifertNormal K N) (hN' : IsSeifertNormal K N')
    (hc : IsEndCoordinates K N p coord) :
    ∃ coord' : LinkChord K p → Bool → ℝ × ℝ, IsEndCoordinates K N' p coord' ∧
      ∀ (D : LinkDisc K p J) (j : Fin (D.arity + 1)) (γ : Multiplicative (ℤ × ℤ)),
        D.HasArcClass N' coord' j γ ↔ D.HasArcClass N coord j γ := by
  have key {N N' : ℝ → Space} {coord : LinkChord K p → Bool → ℝ × ℝ} (hN : IsSeifertNormal K N)
      (hN' : IsSeifertNormal K N') {φ : ℝ → ℝ} (hφ : Continuous φ)
      (hper : Function.Periodic φ (2 * π))
      (h : ∀ s θ, torusPoint K N' s θ = torusPoint K N s (θ + φ s)) {D : LinkDisc K p J}
      {j : Fin (D.arity + 1)} {γ : Multiplicative (ℤ × ℤ)} (hD : D.HasArcClass N coord j γ) :
      D.HasArcClass N' (fun c b => ((coord c b).1, (coord c b).2 - φ (coord c b).1)) j γ := by
    obtain ⟨-, hc, f, hf, hl, h₁, h₂⟩ := hD
    have hg : Continuous fun x : ℝ × ℝ => (x.1, x.2 - φ x.1) := by fun_prop
    refine ⟨hN', ⟨hN', fun c b hb => by rw [h, sub_add_cancel, hc.torusPoint_eq c b hb]⟩, fun s =>
      ((f s).1, (f s).2 - φ (f s).1), hg.comp_continuousOn hf, fun s hs => by
        rw [h, sub_add_cancel, hl s hs], (hg.tendsto _).comp h₁, ?_⟩
    have e := hper.int_mul (Multiplicative.toAdd γ).1 (coord (D.arcTarget j).1 (D.arcTarget j).2).1
    refine (congrArg (fun x => Tendsto _ _ (𝓝 x)) (Prod.ext ?_ ?_)).mpr ((hg.tendsto _).comp h₂)
    · simp
    · simp [mul_comm (2 * π), e]
      ring
  obtain ⟨φ, hφ, hper, h⟩ := DiscWeightSanity.exists_periodic_angle hN hN'
  refine ⟨fun c b => ((coord c b).1, (coord c b).2 - φ (coord c b).1),
    ⟨hN', fun c b hb => by rw [h, sub_add_cancel, hc.torusPoint_eq c b hb]⟩,
    fun D j γ => ⟨fun hD => ?_, key hN hN' hφ hper h⟩⟩
  simpa using key (φ := -φ) hN' hN hφ.neg (fun x => by simp [hper x])
    (fun s θ => by rw [h]; simp) hD

end General

/-- For those capping paths the arc has no other class. -/
theorem mixedStrip_class_unique (k : ℤ) (γ : Multiplicative (ℤ × ℤ))
    (h : mixedStrip.HasArcClass vertexNormal (fun c b => vertexPoint k (c.endAt b)) ⟨0, Nat.succ_pos _⟩ γ) :
    γ = Multiplicative.ofAdd (-k, 0) :=
  hasArcClass_unique h (mixedStrip_class k)

/-- The disc over a diameter of the round circle for the signs `1 - 2 a` and `1 - 2 b` runs `a`
times along the circle and `b` times about it, against capping paths of the two ends that differ by
half a turn in both directions. -/
theorem unknotDisc_class {p : Space} (hp : ∀ s, Knot.unknot 0 s ≠ p) {δ σ : ℝ} (hδ : δ ^ 2 = 1)
    (hσ : σ ^ 2 = 1) {a b : ℤ} (ha : δ = 1 - 2 * a) (hb : σ = 1 - 2 * b)
    {coord : LinkChord Knot.unknot p → Bool → ℝ × ℝ}
    (hc : IsEndCoordinates Knot.unknot verticalNormal p coord)
    (h : coord (unknotDiameter.toLinkChord p) true =
      coord (unknotDiameter.toLinkChord p) false + (π, π)) :
    ((unknotDisc hδ hσ).toLinkDisc p).HasArcClass verticalNormal coord 0 (.ofAdd (a, b)) := by
  obtain ⟨_, path, hP⟩ := exists_fits_of_coord DiscWeightSanity.isSeifertNormal_vertical fun c =>
    ⟨coord (c.toLinkChord p) false, coord (c.toLinkChord p) true,
      hc.torusPoint_eq (c.toLinkChord p) false c.start_mem,
      hc.torusPoint_eq (c.toLinkChord p) true c.finish_mem⟩
  have key := (hasArcClasses_iff hp (unknotDisc hδ hσ) DiscWeightSanity.isSeifertNormal_vertical hc
    (fun c => (hP c).1) (fun c => (hP c).2) fun _ => -![a, b]).1
    ((DiscWeightSanity.hasArcClasses_unknotDisc_iff hδ hσ _ path (hP _).1 (by
      convert (hP unknotDiameter).2 using 1
      ext l
      fin_cases l <;> simp [CappingCoord.startAngles, CappingCoord.finishAngles, h] <;> ring)
      ha hb).2 rfl) 0
  simp only [Pi.neg_apply, neg_neg] at key
  exact key

/-- The mirror image of that strip falls by half a turn instead: for the same capping paths its arc
has one meridian less. -/
theorem mirrorStrip_class (k : ℤ) :
    mirrorStrip.HasArcClass vertexNormal (fun c b => vertexPoint k (c.endAt b)) ⟨0, Nat.succ_pos _⟩
      (Multiplicative.ofAdd (-k, -1)) := by
  obtain ⟨hN, hc, -⟩ := mixedStrip_class k
  have harc : mirrorStrip.arc ⟨0, Nat.succ_pos _⟩ = Set.Iio 0 := arc_mixedStrip.1
  have hp (θ : ℝ) : torusPoint ellipse vertexNormal (π / 2) θ =
      (vertex, cos θ • upward + sin θ • vertex) := by
    rw [torusPoint, vertex_eq, vertexNormal, cross_unitTangent_vertex]
  have hm (θ : ℝ) : torusPoint ellipse vertexNormal (π / 2) (-π - θ) =
      mirror (torusPoint ellipse vertexNormal (π / 2) θ) := by
    rw [hp, hp, mirror_apply, cos_sub, sin_sub]
    refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp [vertex, upward]
  have hd (x : Phase) : ((mirror x).1, direction (mirror x)) = mirror (x.1, direction x) := by
    have hn : ‖(mirror x).2‖ = ‖x.2‖ := by
      simp [mirror_apply, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    rw [direction, hn]
    refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp [mirror_apply, direction]
  have hr : Continuous fun x : ℝ × ℝ => (x.1, -π - x.2) := by fun_prop
  refine ⟨hN, hc, fun s => ((mixedLift s).1, -π - (mixedLift s).2), ?_, ?_, ?_, ?_⟩
  · rw [harc]
    exact hr.comp_continuousOn continuousOn_mixedLift
  · rw [harc]
    exact fun s hs => ((hm _).trans (congrArg mirror (mixedLift_spec hs))).trans (hd _).symm
  · refine (congrArg (fun x => Tendsto _ _ (𝓝 x)) ((vertexPoint_apply k).1.trans ?_)).mpr
      ((hr.tendsto _).comp tendsto_mixedLift_atBot)
    ext <;> simp
    ring
  · refine (congrArg (fun x => Tendsto _ _ (𝓝 x)) ((congrArg (· + _)
      (vertexPoint_apply k).2).trans ?_)).mpr ((hr.tendsto _).comp tendsto_mixedLift_zero)
    ext <;> simp <;> ring

/-- The covectors over the vertex turn about the ellipse in the positive sense: with one turn they
trace a curve that has linking number `1` with it. -/
theorem lk_vertex : Knot.lk (ellipse 0)
    (fun θ => (torusPoint ellipse vertexNormal (π / 2) θ).1 +
      (torusPoint ellipse vertexNormal (π / 2) θ).2) = 1 := by
  have hp (θ : ℝ) : (torusPoint ellipse vertexNormal (π / 2) θ).1 +
      (torusPoint ellipse vertexNormal (π / 2) θ).2 = !₂[0, 1 + sin θ, cos θ] := by
    rw [torusPoint, vertex_eq, vertexNormal, cross_unitTangent_vertex]
    ext i
    fin_cases i <;> simp [vertex, upward]
  simp only [hp]
  -- the discs `H u` fill the disc of the curve, which the ellipse meets at the vertex only
  let H : ℝ → ℝ → Space := fun u θ =>
    !₂[0, 1 + (1 / 4 - u) * sin θ, (3 / 4 + u) / 3 + (1 / 4 - u) * cos θ]
  have hA : ContDiff ℝ 2 fun θ : ℝ => (!₂[0, 1 + sin θ, cos θ] : Space) :=
    contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop
  have hB : ContDiff ℝ 2 (ellipse 0) := (ellipse.contDiff 0).of_le (by norm_cast)
  have hmeet {u θ t : ℝ} (hu : u ∈ Set.Icc (-3 / 4) (1 / 4)) (h : H u θ = ellipse 0 t) :
      u = 0 ∧ sin θ = 0 ∧ cos θ = -1 ∧ cos t = 0 ∧ sin t = 1 := by
    rw [ellipse_apply] at h
    have h0 : cos t = 0 := by simpa [H] using (congrArg (fun v : Space => v 0) h).symm
    have h1 : 1 + (1 / 4 - u) * sin θ = sin t := by
      simpa [H] using congrArg (fun v : Space => v 1) h
    have h2 : (3 / 4 + u) / 3 + (1 / 4 - u) * cos θ = 0 := by
      simpa [H] using congrArg (fun v : Space => v 2) h
    have h3 := sin_sq_add_cos_sq t
    have h4 := sin_sq_add_cos_sq θ
    have hu1 : 0 ≤ 1 / 4 - u := by linarith [hu.2]
    have hu2 : 1 / 4 - u ≤ 1 := by linarith [hu.1]
    have h5 : sin t = 1 := by
      have h : (sin t - 1) * (sin t + 1) = 0 := by rw [h0] at h3; linarith
      refine sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right fun h => ?_)
      nlinarith [neg_one_le_sin θ]
    have h6 : sin θ = 0 := by
      refine (mul_eq_zero.1 (show (1 / 4 - u) * sin θ = 0 by linarith)).resolve_left fun h => ?_
      rw [h] at h2
      linarith
    have h7 : cos θ = -1 := by
      have h : (cos θ - 1) * (cos θ + 1) = 0 := by rw [h6] at h4; linarith
      refine eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 h).resolve_left fun h => ?_)
      rw [sub_eq_zero.1 h] at h2
      linarith
    rw [h7] at h2
    exact ⟨by linarith, h6, h7, h0, h5⟩
  have hdet : Matrix.det (Matrix.of ![⇑(-deriv (fun v => H v π) 0), ⇑(deriv (H 0) π),
      ⇑(deriv (ellipse 0) (π / 2))]) = 2 / 3 := by
    have h1 : deriv (fun v => H v π) 0 = !₂[0, -sin π, 1 / 3 - cos π] :=
      (hasDerivAt_vec (hasDerivAt_const _ _)
        ((((hasDerivAt_id' (0 : ℝ)).const_sub (1 / 4)).mul_const (sin π)).const_add 1)
        ((((hasDerivAt_id' (0 : ℝ)).const_add (3 / 4)).div_const 3).add
          (((hasDerivAt_id' (0 : ℝ)).const_sub (1 / 4)).mul_const (cos π)))).deriv.trans (by
            ext i; fin_cases i <;> simp)
    have h2 : deriv (H 0) π = !₂[0, (1 / 4 - 0) * cos π, (1 / 4 - 0) * -sin π] :=
      (hasDerivAt_vec (hasDerivAt_const _ _)
        (((hasDerivAt_sin π).const_mul (1 / 4 - 0)).const_add 1)
        (((hasDerivAt_cos π).const_mul (1 / 4 - 0)).const_add ((3 / 4 + 0) / 3))).deriv
    rw [h1, h2, deriv_ellipse]
    simp [Matrix.det_fin_three]
    norm_num
  have key := Knot.LkSanity.lk_eq_sum_sign_of_disc (B := ellipse 0)
    (A := fun θ => !₂[0, 1 + sin θ, cos θ]) (H := H) (a := -3 / 4) (b := 1 / 4) (x₀ := 0) (y₀ := 0)
    hB (ellipse.periodic 0) (by norm_num) (by norm_num)
    (contDiff_euclidean.2 fun i => by fin_cases i <;> simp [H] <;> fun_prop)
    (fun u s => by simp [H]) (funext fun θ => by ext i; fin_cases i <;> simp [H] <;> norm_num)
    (fun s => by simp [H]) {(π, π / 2)}
    (fun p hp => by
      rw [Finset.mem_singleton] at hp
      subst hp
      constructor <;> constructor <;> simp <;> linarith [pi_pos])
    (fun p hp => by
      rw [Finset.mem_singleton] at hp
      subst hp
      rw [ellipse_apply]
      ext i
      fin_cases i <;> simp [H]
      norm_num)
    (fun u hu s t h => ?_) (fun p hp => ?_)
  · rw [Finset.sum_singleton, hdet, Real.sign_of_pos (by norm_num)] at key
    rw [Knot.LkSanity.lk_symm (hB.of_le (by norm_num)) (hA.of_le (by norm_num)) fun s t h => ?_]
    · exact_mod_cast key
    · have := (hmeet (u := -3 / 4) (θ := t) (t := s) (by norm_num) ?_).1
      · norm_num at this
      · rw [h]
        ext i
        fin_cases i <;> simp [H] <;> norm_num
  · obtain ⟨h1, -, h2, -, h3⟩ := hmeet hu h
    obtain ⟨m, hm⟩ := cos_eq_neg_one_iff.1 h2
    obtain ⟨k, hk⟩ := (sin_eq_one_iff).1 h3
    exact ⟨h1, _, Finset.mem_singleton_self _, ⟨m, hm.symm⟩, k, hk.symm⟩
  · rw [Finset.mem_singleton] at hp
    subst hp
    rw [hdet]
    norm_num

/-- The last arc of the strip over the diameter has no class but the trivial one. -/
theorem diameterStrip_class_unique (γ : Multiplicative (ℤ × ℤ))
    (h : (diameterStrip p).HasArcClass verticalNormal coord ⟨1, Nat.lt_succ_self _⟩ γ) :
    γ = 1 := by
  refine hasArcClass_unique h ⟨h.1, h.2.1, fun _ => coord (diameter p) false, continuousOn_const,
    fun s hs => ?_, tendsto_const_nhds, ?_⟩
  · obtain ⟨e1, e2⟩ := diameterStrip_ray ((hs ⟨0, Nat.one_pos⟩).1 Nat.one_pos) p
    rw [e1, e2]
    exact h.2.1.torusPoint_eq (diameter p) false (diameter_isPure p).1
  · change Tendsto _ atTop (𝓝 (coord (diameter p) false + _))
    simp

/-- Without capping paths there are no classes: one point of the plane does not serve. -/
theorem not_hasArcClass_const (p : Space) (γ : Multiplicative (ℤ × ℤ)) :
    ¬ (diameterStrip p).HasArcClass verticalNormal (fun _ _ => (0, -(π / 2)))
      ⟨1, Nat.lt_succ_self _⟩ γ :=
  fun h => not_const_endCoordinates p _ h.2.1

/-- Nor are there classes for a normal field that jumps at one parameter. -/
theorem not_hasArcClass_jump (coord : LinkChord Knot.unknot p → Bool → ℝ × ℝ)
    (γ : Multiplicative (ℤ × ℤ)) :
    ¬ (diameterStrip p).HasArcClass
      (fun s => if s = -1 then -verticalNormal s else verticalNormal s) coord
      ⟨1, Nat.lt_succ_self _⟩ γ :=
  fun h => not_endCoordinates_jump coord h.2.1

/-- The arc on the torus alone is a word with its class; past the last arc there is none. -/
theorem mixedStrip_word (k : ℤ) :
    mixedStrip.HasKnotWord vertexNormal (fun c b => vertexPoint k (c.endAt b)) 0
        (fun _ : Fin 1 => Multiplicative.ofAdd (-k, 0)) Fin.elim0 ∧
      ∀ β : Fin 1 → Multiplicative (ℤ × ℤ),
        ¬ mixedStrip.HasKnotWord vertexNormal (fun c b => vertexPoint k (c.endAt b)) 2 β Fin.elim0 := by
  refine ⟨⟨Nat.zero_le _, fun i => i.elim0, fun i => ?_⟩, fun β ⟨h2, _⟩ => ?_⟩
  · obtain rfl := Fin.fin_one_eq_zero i
    exact mixedStrip_class k
  · simp [mixedStrip] at h2

/-- The straight strip over a chord reads that chord between two trivial classes. -/
theorem straightDisc_word {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
    (hJ : IsCylindrical J) {c : LinkChord K p} (h : c.IsPure) {N : ℝ → Space}
    {coord : LinkChord K p → Bool → ℝ × ℝ} (hN : IsSeifertNormal K N)
    (hc : IsEndCoordinates K N p coord) :
    (straightDisc hJ c h).HasKnotWord N coord 0 (fun _ : Fin 2 => 1)
      (fun _ : Fin 1 => ⟨c, h⟩) := by
  have hz : ((2 : ℝ) * π) • ((((Multiplicative.toAdd (1 : Multiplicative (ℤ × ℤ))).1 : ℤ) : ℝ),
      (((Multiplicative.toAdd (1 : Multiplicative (ℤ × ℤ))).2 : ℤ) : ℝ)) = 0 := by
    simp [Prod.ext_iff]
  have hs : torusPoint K N (coord c false).1 (coord c false).2 = c.start := hc.torusPoint_eq c false h.1
  have hf : torusPoint K N (coord c true).1 (coord c true).2 = c.finish := hc.torusPoint_eq c true h.2
  refine ⟨le_refl 1, fun i => ?_, fun i => ?_⟩
  · exact ⟨rfl, rfl⟩
  · match i with
    | ⟨0, _⟩ =>
      refine ⟨hN, hc, fun _ => coord c true, continuousOn_const, fun s hs' => ?_, tendsto_const_nhds, ?_⟩
      · have h1 : s < 0 := (hs' ⟨0, Nat.one_pos⟩).2 (le_refl 0)
        obtain ⟨e1, e2⟩ := straightDisc_ray hJ c h h1.ne
        rw [hf, e1, e2]
        simp [h1, LinkChord.finish, reebFlow]
      · change Tendsto _ (𝓝[<] (0 : ℝ)) (𝓝 (coord c true + _))
        rw [hz, add_zero]
        exact tendsto_const_nhds
    | ⟨1, _⟩ =>
      refine ⟨hN, hc, fun _ => coord c false, continuousOn_const, fun s hs' => ?_, tendsto_const_nhds, ?_⟩
      · have h1 : 0 < s := (hs' ⟨0, Nat.one_pos⟩).1 (Nat.succ_pos 0)
        obtain ⟨e1, e2⟩ := straightDisc_ray hJ c h h1.ne'
        rw [hs, e1, e2]
        simp [not_lt.2 h1.le]
      · change Tendsto _ atTop (𝓝 (coord c false + _))
        rw [hz, add_zero]
        exact tendsto_const_nhds

/-- Such a chord exists: the waist of an oval. -/
theorem exists_degree_zero : ∃ c : LinkChord waistKnot 0, c.IsPure ∧ c.degree = 0 :=
  ⟨⟨waistChord.start, waistChord.length, waistChord.length_pos, Or.inl waistChord.start_mem,
      Or.inl waistChord.finish_mem⟩, ⟨waistChord.start_mem, waistChord.finish_mem⟩, by
    rw [LinkChord.degree, dif_pos ⟨waistChord.start_mem, waistChord.finish_mem⟩]
    exact degree_waistChord⟩

end KnotContact.LinkWordSanity

end
