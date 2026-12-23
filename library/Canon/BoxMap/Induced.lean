/-
The disjoint box maps induced by collections of little boxes.
-/
import Canon.BoxMap.Basic
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Order.ProjIcc

/-!
# Disjoint box maps

A collection of little boxes `e : BoxMap.Config k s` for a finite set `A` of labels, with a
source map `s : A → X` and a target map `t : A → Y`, induces a continuous map
`Φ(e, A)` from the space `⋁_{x ∈ X} S^k` to the space `⋁_{y ∈ Y} S^k`: every box `B_a`,
stretched to the unit box, goes onto the sphere of `t a`, and whatever lies outside the open
boxes goes to the base point.

## Main definitions

* `BoxMap.induced s t e`: the disjoint box map `Φ(e, A)`, a continuous map of wedges.

## Main results

* `BoxMap.continuous_inducedAux_inl`: on one unit box the disjoint box map is continuous in
  the collection of little boxes and the point together.
-/

universe u v

namespace BoxMap

open Set Topology

variable {k : ℕ} {A : Type*} {X : Type u} {Y : Type v}

/-- A point of a box with a coordinate equal to `0` or to `1` is the base point of the
wedge. -/
theorem Wedge.mk_eq_base (x : X) {p : Fin k → unitInterval} (h : ∃ j, p j = 0 ∨ p j = 1) :
    Wedge.mk x p = (Wedge.base : Wedge X k) :=
  Quot.sound ⟨h, trivial⟩

/-- The map of a unit box to the wedge is continuous. -/
theorem Wedge.continuous_mk (x : X) : Continuous (Wedge.mk x : (Fin k → unitInterval) → _) :=
  continuous_quot_mk.comp (continuous_inl.comp continuous_sigmaMk)

/-- The standard identification of the box with corners `b.1` and `b.2` with the unit box,
`(x_j) ↦ ((x_j - a_j) / (b_j - a_j))`, at a point `p` of the box. The result is cut off to
`[0, 1]` in every coordinate, which changes nothing for the points of the box. -/
noncomputable def rescale (b : (Fin k → ℝ) × (Fin k → ℝ)) (p : Fin k → unitInterval) :
    Fin k → unitInterval :=
  fun j => Set.projIcc 0 1 zero_le_one ((p j - b.1 j) / (b.2 j - b.1 j))

/-- The standard identification of a box with the unit box is continuous in the corners of
the box and the point together, as long as the sides of the box have positive length. -/
theorem continuous_rescale {Z : Type*} [TopologicalSpace Z] {l u : Z → Fin k → ℝ}
    {p : Z → Fin k → unitInterval} (hl : Continuous l) (hu : Continuous u) (hp : Continuous p)
    (hlu : ∀ z j, l z j < u z j) : Continuous fun z => rescale (l z, u z) (p z) := by
  refine continuous_pi fun j => continuous_projIcc.comp ?_
  have hlj : Continuous fun z => l z j := (continuous_apply j).comp hl
  have huj : Continuous fun z => u z j := (continuous_apply j).comp hu
  have hpj : Continuous fun z => (p z j : ℝ) :=
    continuous_subtype_val.comp ((continuous_apply j).comp hp)
  exact (hpj.sub hlj).div (huj.sub hlj) fun z => (sub_pos.2 (hlu z j)).ne'

/-- A point at the lower side of a box is rescaled to a point with a coordinate `0`. -/
theorem rescale_eq_zero (b : (Fin k → ℝ) × (Fin k → ℝ)) (p : Fin k → unitInterval) (j : Fin k)
    (h : (p j : ℝ) ≤ b.1 j) (hlt : b.1 j < b.2 j) : rescale b p j = 0 := by
  have hpos : 0 < b.2 j - b.1 j := sub_pos.2 hlt
  have h0 : ((p j : ℝ) - b.1 j) / (b.2 j - b.1 j) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hpos.le
  rw [rescale, Set.projIcc_of_le_left zero_le_one h0]
  rfl

/-- A point at the upper side of a box is rescaled to a point with a coordinate `1`. -/
theorem rescale_eq_one (b : (Fin k → ℝ) × (Fin k → ℝ)) (p : Fin k → unitInterval) (j : Fin k)
    (h : b.2 j ≤ (p j : ℝ)) (hlt : b.1 j < b.2 j) : rescale b p j = 1 := by
  have hpos : 0 < b.2 j - b.1 j := sub_pos.2 hlt
  have h1 : 1 ≤ ((p j : ℝ) - b.1 j) / (b.2 j - b.1 j) := by
    rw [one_le_div hpos]
    linarith
  rw [rescale, Set.projIcc_of_right_le zero_le_one h1]
  rfl

/-- The lower corners depend continuously on the collection of little boxes. -/
theorem Config.continuous_lower {s : A → X} : Continuous fun e : Config k s => e.lower :=
  continuous_fst.comp (continuous_induced_dom (f := fun e : Config k s => (e.lower, e.upper)))

/-- The upper corners depend continuously on the collection of little boxes. -/
theorem Config.continuous_upper {s : A → X} : Continuous fun e : Config k s => e.upper :=
  continuous_snd.comp (continuous_induced_dom (f := fun e : Config k s => (e.lower, e.upper)))

/-- The boxes of two different labels in the same unit box have no common point. -/
theorem Config.eq_of_mem_Icc (s : A → X) (e : Config k s) {a b : A} (hab : s a = s b)
    {p : Fin k → ℝ}
    (ha : p ∈ Set.Icc (e.lower a) (e.upper a)) (hb : p ∈ Set.Icc (e.lower b) (e.upper b)) :
    a = b := by
  by_contra hne
  exact Set.disjoint_left.1 (e.disjoint a b hne hab) ha hb

/-- The disjoint box map before the boundaries are collapsed. A point `q.2` of the unit box
of `q.1` that is collapsed in the wedge goes to the base point; a point in the interior of a box
`B_a` with `s a = q.1` goes to the corresponding point of the sphere of `t a`; every other
point, and the added point, go to the base point. The box `B_a` is unique, because the boxes
in one unit box are disjoint. -/
noncomputable def inducedAux (s : A → X) (t : A → Y) (e : Config k s) :
    (Σ _ : X, Fin k → unitInterval) ⊕ PUnit.{u+1} → Wedge Y k
  | Sum.inl q =>
    open Classical in
    if Wedge.Collapsed (Sum.inl q : (Σ _ : X, Fin k → unitInterval) ⊕ PUnit.{u+1}) then
      Wedge.base
    else if h : ∃ a, s a = q.1 ∧ ∀ j, e.lower a j < q.2 j ∧ (q.2 j : ℝ) < e.upper a j then
      Wedge.mk (t h.choose) (rescale (e.lower h.choose, e.upper h.choose) q.2)
    else Wedge.base
  | Sum.inr _ => Wedge.base

/-- A collapsed point goes to the base point. -/
theorem inducedAux_of_collapsed (s : A → X) (t : A → Y) (e : Config k s)
    (z : (Σ _ : X, Fin k → unitInterval) ⊕ PUnit.{u+1}) (hz : Wedge.Collapsed z) :
    inducedAux s t e z = Wedge.base := by
  rcases z with q | _
  · rw [inducedAux, if_pos hz]
  · rfl

section

variable (s : A → X) (t : A → Y) (e : Config k s)

/-- The value of the disjoint box map at a point of the open box `B_a`. -/
theorem inducedAux_inl_of_mem (a : A) (p : Fin k → unitInterval)
    (hp : ∀ j, e.lower a j < p j ∧ (p j : ℝ) < e.upper a j) :
    inducedAux s t e (Sum.inl ⟨s a, p⟩) =
      Wedge.mk (t a) (rescale (e.lower a, e.upper a) p) := by
  have hex : ∃ a', s a' = s a ∧ ∀ j, e.lower a' j < p j ∧ (p j : ℝ) < e.upper a' j :=
    ⟨a, rfl, hp⟩
  have hch : hex.choose = a :=
    Config.eq_of_mem_Icc s e hex.choose_spec.1 (p := fun j => (p j : ℝ))
      ⟨fun j => (hex.choose_spec.2 j).1.le, fun j => (hex.choose_spec.2 j).2.le⟩
      ⟨fun j => (hp j).1.le, fun j => (hp j).2.le⟩
  have hsub := (Set.Icc_subset_Icc_iff (fun i => (e.lower_lt_upper a i).le)).1 (e.subset_unit a)
  have hnb : ¬ Wedge.Collapsed
      (Sum.inl ⟨s a, p⟩ : (Σ _ : X, Fin k → unitInterval) ⊕ PUnit.{u+1}) := by
    rintro ⟨j, hj | hj⟩
    · have hj' : p j = 0 := hj
      have h1 := (hp j).1
      rw [hj'] at h1
      exact absurd h1 (not_lt.2 (hsub.1 j))
    · have hj' : p j = 1 := hj
      have h1 := (hp j).2
      rw [hj'] at h1
      exact absurd h1 (not_lt.2 (hsub.2 j))
  rw [inducedAux, if_neg hnb, dif_pos hex, hch]

/-- The disjoint box map sends a point outside all the open boxes to the base point. -/
theorem inducedAux_inl_of_forall_not (x : X) (p : Fin k → unitInterval)
    (h : ∀ a, s a = x → ¬ ∀ j, e.lower a j < p j ∧ (p j : ℝ) < e.upper a j) :
    inducedAux s t e (Sum.inl ⟨x, p⟩) = Wedge.base := by
  rw [inducedAux]
  split_ifs with h1 h2
  · rfl
  · obtain ⟨a, ha, hpa⟩ := h2
    exact absurd hpa (h a ha)
  · rfl

/-- The value of the disjoint box map at a point of the closed box `B_a`: the formula for the
open box also holds on the sides of the box, where both members are the base point. -/
theorem inducedAux_inl_of_mem_Icc (a : A) (p : Fin k → unitInterval)
    (hp : ∀ j, e.lower a j ≤ p j ∧ (p j : ℝ) ≤ e.upper a j) :
    inducedAux s t e (Sum.inl ⟨s a, p⟩) =
      Wedge.mk (t a) (rescale (e.lower a, e.upper a) p) := by
  by_cases hopen : ∀ j, e.lower a j < p j ∧ (p j : ℝ) < e.upper a j
  · exact inducedAux_inl_of_mem s t e a p hopen
  · have hside : ∃ j, (p j : ℝ) ≤ e.lower a j ∨ e.upper a j ≤ (p j : ℝ) := by
      by_contra hcon
      refine hopen fun j => ⟨?_, ?_⟩
      · by_contra hlt
        exact hcon ⟨j, Or.inl (not_lt.1 hlt)⟩
      · by_contra hlt
        exact hcon ⟨j, Or.inr (not_lt.1 hlt)⟩
    have hright : Wedge.mk (t a) (rescale (e.lower a, e.upper a) p) = Wedge.base := by
      obtain ⟨j, hj | hj⟩ := hside
      · exact Wedge.mk_eq_base _ ⟨j, Or.inl (rescale_eq_zero _ p j hj (e.lower_lt_upper a j))⟩
      · exact Wedge.mk_eq_base _ ⟨j, Or.inr (rescale_eq_one _ p j hj (e.lower_lt_upper a j))⟩
    rw [hright]
    refine inducedAux_inl_of_forall_not s t e (s a) p fun b hb hpb => hopen ?_
    have hba : b = a :=
      Config.eq_of_mem_Icc s e hb (p := fun j => (p j : ℝ))
        ⟨fun j => (hpb j).1.le, fun j => (hpb j).2.le⟩ ⟨fun j => (hp j).1, fun j => (hp j).2⟩
    rw [← hba]
    exact hpb

end

/-- Joint continuity of the disjoint box map on one unit box. -/
theorem continuous_inducedAux_inl {K : Type*} [TopologicalSpace K] [Finite A] (s : A → X)
    (t : A → Y) (e : K → Config k s) (he : Continuous e) (x : X) :
    Continuous fun q : K × (Fin k → unitInterval) =>
      inducedAux s t (e q.1) (Sum.inl ⟨x, q.2⟩) := by
  have hlow : ∀ a j, Continuous fun q : K × (Fin k → unitInterval) => (e q.1).lower a j :=
    fun a j => (continuous_apply j).comp ((continuous_apply a).comp
      (Config.continuous_lower.comp (he.comp continuous_fst)))
  have hupp : ∀ a j, Continuous fun q : K × (Fin k → unitInterval) => (e q.1).upper a j :=
    fun a j => (continuous_apply j).comp ((continuous_apply a).comp
      (Config.continuous_upper.comp (he.comp continuous_fst)))
  have hpt : ∀ j, Continuous fun q : K × (Fin k → unitInterval) => (q.2 j : ℝ) :=
    fun j => continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd)
  -- a finite closed cover: the closed boxes, and the complement of the open boxes
  let f : Option A → Set (K × (Fin k → unitInterval)) := fun o =>
    match o with
    | none => {q | ∀ a, s a = x →
        ¬ ∀ j, (e q.1).lower a j < q.2 j ∧ (q.2 j : ℝ) < (e q.1).upper a j}
    | some a => {q | s a = x ∧
        ∀ j, (e q.1).lower a j ≤ q.2 j ∧ (q.2 j : ℝ) ≤ (e q.1).upper a j}
  refine (locallyFinite_of_finite f).continuous ?_ ?_ ?_
  · refine eq_univ_of_forall fun q => mem_iUnion.2 ?_
    by_cases h : ∃ a, s a = x ∧
        ∀ j, (e q.1).lower a j < q.2 j ∧ (q.2 j : ℝ) < (e q.1).upper a j
    · obtain ⟨a, ha, hq⟩ := h
      exact ⟨some a, ha, fun j => ⟨(hq j).1.le, (hq j).2.le⟩⟩
    · exact ⟨none, fun a ha hq => h ⟨a, ha, hq⟩⟩
  · rintro (_ | a)
    · have hset : f none = ⋂ a, {q | s a = x →
          ¬ ∀ j, (e q.1).lower a j < q.2 j ∧ (q.2 j : ℝ) < (e q.1).upper a j} := by
        ext q
        simp only [mem_iInter]
        rfl
      rw [hset]
      refine isClosed_iInter fun a => ?_
      by_cases ha : s a = x
      · have hopen : IsOpen {q : K × (Fin k → unitInterval) |
            ∀ j, (e q.1).lower a j < q.2 j ∧ (q.2 j : ℝ) < (e q.1).upper a j} := by
          have hset' : {q : K × (Fin k → unitInterval) |
              ∀ j, (e q.1).lower a j < q.2 j ∧ (q.2 j : ℝ) < (e q.1).upper a j} =
              ⋂ j, ({q | (e q.1).lower a j < q.2 j} ∩ {q | (q.2 j : ℝ) < (e q.1).upper a j}) := by
            ext q
            simp only [mem_iInter, mem_inter_iff]
            rfl
          rw [hset']
          exact isOpen_iInter_of_finite fun j =>
            (isOpen_lt (hlow a j) (hpt j)).inter (isOpen_lt (hpt j) (hupp a j))
        have hset' : {q : K × (Fin k → unitInterval) | s a = x →
            ¬ ∀ j, (e q.1).lower a j < q.2 j ∧ (q.2 j : ℝ) < (e q.1).upper a j} =
            {q | ∀ j, (e q.1).lower a j < q.2 j ∧ (q.2 j : ℝ) < (e q.1).upper a j}ᶜ :=
          Set.ext fun q => ⟨fun h => h ha, fun h _ => h⟩
        rw [hset']
        exact hopen.isClosed_compl
      · have hset' : {q : K × (Fin k → unitInterval) | s a = x →
            ¬ ∀ j, (e q.1).lower a j < q.2 j ∧ (q.2 j : ℝ) < (e q.1).upper a j} = univ :=
          eq_univ_of_forall fun q h => absurd h ha
        rw [hset']
        exact isClosed_univ
    · have hset : f (some a) = {q | s a = x} ∩
          ⋂ j, ({q | (e q.1).lower a j ≤ q.2 j} ∩ {q | (q.2 j : ℝ) ≤ (e q.1).upper a j}) := by
        ext q
        simp only [mem_inter_iff, mem_iInter]
        rfl
      rw [hset]
      exact isClosed_const.inter (isClosed_iInter fun j =>
        (isClosed_le (hlow a j) (hpt j)).inter (isClosed_le (hpt j) (hupp a j)))
  · rintro (_ | a)
    · refine (continuousOn_const (c := (Wedge.base : Wedge Y k))).congr fun q hq => ?_
      exact inducedAux_inl_of_forall_not s t (e q.1) x q.2 hq
    · by_cases ha : s a = x
      · subst ha
        have hcont : Continuous fun q : K × (Fin k → unitInterval) =>
            Wedge.mk (t a) (rescale ((e q.1).lower a, (e q.1).upper a) q.2) :=
          (Wedge.continuous_mk (t a)).comp
            (continuous_rescale (continuous_pi fun j => hlow a j)
              (continuous_pi fun j => hupp a j) continuous_snd
              fun q j => (e q.1).lower_lt_upper a j)
        refine hcont.continuousOn.congr fun q hq => ?_
        exact inducedAux_inl_of_mem_Icc s t (e q.1) a q.2 hq.2
      · have hempty : f (some a) = ∅ := by
          ext q
          simp only [mem_empty_iff_false, iff_false]
          exact fun h => ha h.1
        rw [hempty]
        exact continuousOn_empty _

/-- The **disjoint box map** `Φ(e, A) : ⋁_{x ∈ X} S^k → ⋁_{y ∈ Y} S^k` of a collection of
little boxes `e ∈ E({B_x}, s)`, for a finite correspondence with source map `s : A → X` and
target map `t : A → Y`: a continuous map between the spaces `⋁ S^k` that preserves the base
point. On the sphere of `x` it sends the interior of every box `B_a` with `s a = x` to the
sphere of `t a`, by the standard identification of `B_a` with the unit box, and the complement
of these interiors to the base point.

See more: lawson-lipshitz-sarkar-burnside p.43 -/
noncomputable def induced [Finite A] (s : A → X) (t : A → Y) (e : Config k s) :
    C(Wedge X k, Wedge Y k) where
  toFun := Quot.lift (inducedAux s t e) fun z z' h =>
    (inducedAux_of_collapsed s t e z h.1).trans (inducedAux_of_collapsed s t e z' h.2).symm
  continuous_toFun := continuous_quot_lift _ (continuous_sum_dom.2 ⟨continuous_sigma fun x =>
    (continuous_inducedAux_inl s t (fun _ : PUnit.{1} => e) continuous_const x).comp
      (Continuous.prodMk (continuous_const (y := PUnit.unit.{1})) continuous_id),
    continuous_const⟩)

end BoxMap
