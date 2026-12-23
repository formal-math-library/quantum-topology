import Canon.BoxMap.Induced
import Canon.BoxMap.Basic.Sanity
import Canon.Lemmas.BoxMap.Continuity
import Mathlib.Topology.CompactOpen

/-!
# Tests for disjoint box maps

Values of disjoint box maps on the boxes and outside them, with two intervals and the fold of
two summands; full boxes, composition, and continuity in the point and in the collection.
-/

namespace BoxMap

namespace InducedSanity

open BasicSanity (thirds)

universe u v w

variable {k : ℕ} {A B : Type*} {X : Type u} {Y : Type v} {Z : Type w}

/-- Property. A disjoint box map preserves the base point. -/
theorem induced_base_eq [Finite A] (s : A → X) (t : A → Y) (e : Config k s) :
    induced s t e Wedge.base = Wedge.base :=
  induced_base s t e

/-- Property. On the interior of the box `B_a` the disjoint box map is the standard
identification `x ↦ (x - a) / (b - a)` of the box with the unit box, followed by the inclusion
of the sphere of `t a`; this holds for every label `a` whose box contains the point. -/
theorem induced_mk_of_mem_box [Finite A] (s : A → X) (t : A → Y) (e : Config k s) (a : A)
    (p q : Fin k → unitInterval) (hp : ∀ j, e.lower a j < p j ∧ (p j : ℝ) < e.upper a j)
    (hq : ∀ j, (q j : ℝ) = (p j - e.lower a j) / (e.upper a j - e.lower a j)) :
    induced s t e (Wedge.mk (s a) p) = Wedge.mk (t a) q := by
  rw [induced_mk_of_mem s t e a p hp]
  refine congrArg (Wedge.mk (t a)) (funext fun j => Subtype.ext ?_)
  rw [coe_rescale_of_mem _ p j (e.lower_lt_upper a j) (hp j).1.le (hp j).2.le, hq j]

/-- Property. The disjoint box map sends the points of a unit box that lie in the interior of
none of its little boxes to the base point. -/
theorem induced_mk_of_not_mem_box [Finite A] (s : A → X) (t : A → Y) (e : Config k s) (x : X)
    (p : Fin k → unitInterval)
    (h : ∀ a, s a = x → ¬ ∀ j, e.lower a j < p j ∧ (p j : ℝ) < e.upper a j) :
    induced s t e (Wedge.mk x p) = Wedge.base :=
  induced_mk_of_forall_not s t e x p h

/-- Value. The map of the intervals `[0, 1/3]` and `[2/3, 1]` stretches the first interval to
the sphere of its label: the point `1/6` goes to the point `1/2` of that sphere. -/
theorem induced_thirds_sixth :
    induced (fun _ : Bool => PUnit.unit.{1}) id thirds
        (Wedge.mk PUnit.unit fun _ => ⟨1 / 6, by norm_num⟩) =
      Wedge.mk false fun _ => ⟨1 / 2, by norm_num⟩ := by
  have h := induced_mk_of_mem (fun _ : Bool => PUnit.unit.{1}) id thirds false
    (fun _ => ⟨1 / 6, by norm_num⟩) (fun j => by norm_num [thirds])
  refine h.trans (congrArg (Wedge.mk false) (funext fun j => Subtype.ext ?_))
  rw [coe_rescale_of_mem _ _ j (thirds.lower_lt_upper false j) (by norm_num [thirds])
    (by norm_num [thirds])]
  norm_num [thirds]

/-- Value. The map of the intervals `[0, 1/3]` and `[2/3, 1]` sends the point `1/2`, which
lies in neither of them, to the base point. -/
theorem induced_thirds_half :
    induced (fun _ : Bool => PUnit.unit.{1}) id thirds
        (Wedge.mk PUnit.unit fun _ => ⟨1 / 2, by norm_num⟩) = Wedge.base := by
  refine induced_mk_of_forall_not _ _ _ _ _ fun b _ h => ?_
  cases b
  · exact absurd (h 0).2 (by norm_num [thirds])
  · exact absurd (h 0).1 (by norm_num [thirds])

/-- Example. The full unit boxes, for the identity correspondence, give the identity map. -/
theorem induced_unit_id [Finite X] (z : Wedge X k) :
    induced id id (Config.unit k (id : X → X) Function.injective_id) z = z := by
  induction z using Wedge.ind with
  | hbase => rfl
  | hmk x p => exact induced_unit id Function.injective_id id x p

/-- Property (Lemma 5.17). The composite of two disjoint box maps is the disjoint box map of
the composite collection of boxes, which is labelled by the composite correspondence. -/
theorem induced_comp_eq [Finite A] [Finite B] (s₁ : A → X) (t₁ : A → Y) (s₂ : B → Y) (t₂ : B → Z)
    (e₂ : Config k s₂)
    (e₁ : Config k s₁) (z : Wedge X k) :
    induced s₂ t₂ e₂ (induced s₁ t₁ e₁ z) =
      induced (fun p : { p : B × A // t₁ p.2 = s₂ p.1 } => s₁ p.1.2) (fun p => t₂ p.1.1)
        (Config.comp t₁ e₂ e₁) z :=
  (induced_comp s₁ t₁ s₂ t₂ e₂ e₁ z).symm

/-- Property. For finitely many labels the disjoint box map is continuous in the collection
of boxes and the point together, on every compact family of collections. -/
theorem continuous_induced_family [Finite A] (s : A → X) (t : A → Y) {d : ℕ}
    (e : C(Fin d → unitInterval, Config k s)) :
    Continuous fun q : (Fin d → unitInterval) × Wedge X k => induced s t (e q.1) q.2 :=
  continuous_induced s t e e.continuous

/-- Property. The disjoint box map of a collection of little boxes is a continuous map between
the wedges, with their quotient topologies. -/
theorem continuous_induced_of_finite [Finite A] (s : A → X) (t : A → Y) (e : Config k s) :
    Continuous (induced s t e : Wedge X k → Wedge Y k) :=
  (induced s t e).continuous

/-- Property (Example 5.11, degree two). For two little intervals in one interval and one
target sphere, the middle of each of them goes to the middle of that sphere. -/
theorem induced_thirds_fold :
    induced (fun _ : Bool => PUnit.unit.{1}) (fun _ => PUnit.unit.{1}) thirds
        (Wedge.mk PUnit.unit fun _ => ⟨1 / 6, by norm_num⟩) =
      Wedge.mk PUnit.unit (fun _ => ⟨1 / 2, by norm_num⟩) ∧
    induced (fun _ : Bool => PUnit.unit.{1}) (fun _ => PUnit.unit.{1}) thirds
        (Wedge.mk PUnit.unit fun _ => ⟨5 / 6, by norm_num⟩) =
      Wedge.mk PUnit.unit fun _ => ⟨1 / 2, by norm_num⟩ := by
  constructor
  · refine induced_mk_of_mem_box _ _ thirds false _ _ (fun j => ?_) fun j => ?_ <;>
      norm_num [thirds]
  · refine induced_mk_of_mem_box _ _ thirds true _ _ (fun j => ?_) fun j => ?_ <;>
      norm_num [thirds]

/-- Value. The interior of a little interval is stretched with constant speed: the point
`1/12` of `[0, 1/3]` goes to the point `1/4` of its sphere. -/
theorem induced_thirds_twelfth :
    induced (fun _ : Bool => PUnit.unit.{1}) id thirds
        (Wedge.mk PUnit.unit fun _ => ⟨1 / 12, by norm_num⟩) =
      Wedge.mk false fun _ => ⟨1 / 4, by norm_num⟩ :=
  induced_mk_of_mem_box _ _ thirds false _ _ (fun j => by norm_num [thirds])
    fun j => by norm_num [thirds]

/-- Non-example. A box map need not be injective away from the base point: with the two
intervals of `thirds` over one target sphere two distinct points have the same image. -/
theorem not_injective_induced_thirds_fold :
    ¬ Function.Injective
        (induced (fun _ : Bool => PUnit.unit.{1}) (fun _ => PUnit.unit.{1}) thirds) := by
  intro h
  have h' := h (induced_thirds_fold.1.trans induced_thirds_fold.2.symm)
  rcases (Wedge.mk_eq_mk_iff _ _ _ _).1 h' with ⟨-, h''⟩ | ⟨⟨j, hj | hj⟩, -⟩
  · exact absurd (congrArg Subtype.val (congrFun h'' 0)) (by norm_num)
  · exact absurd (congrArg Subtype.val hj) (by norm_num)
  · exact absurd (congrArg Subtype.val hj) (by norm_num)

/-- Property. In the space of continuous maps between the wedges the disjoint box map depends
continuously on the collection, along every locally compact space of parameters. -/
theorem continuous_induced_mapping_space [Finite A] (s : A → X) (t : A → Y) {K : Type*}
    [TopologicalSpace K] [LocallyCompactSpace K] (e : C(K, Config k s)) :
    Continuous fun q => (induced s t (e q) : C(Wedge X k, Wedge Y k)) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_induced s t e e.continuous)

/-- Property. For finitely many spheres and labels the disjoint box maps form a continuous map
from the space of collections of little boxes to the space of maps between the wedges. -/
theorem continuous_induced_config [Finite A] [Finite X] (s : A → X) (t : A → Y) :
    Continuous fun e : Config k s => (induced s t e : C(Wedge X k, Wedge Y k)) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  let q : (Σ _ : X, Fin k → unitInterval) ⊕ PUnit.{u + 1} → Wedge X k := Quot.mk _
  have hqc : Continuous q := continuous_quot_mk
  have hq : IsProperMap (Prod.map (id : Config k s → Config k s) q) :=
    isProperMap_id.prodMap (Continuous.isProperMap (Y := Wedge X k) hqc)
  have hQ : Topology.IsQuotientMap (Prod.map (id : Config k s → Config k s) q) :=
    hq.isClosedMap.isQuotientMap hq.continuous
      (Function.surjective_id.prodMap Quot.mk_surjective)
  rw [hQ.continuous_iff, continuous_iff_continuousAt]
  rintro ⟨e₀, ⟨x, p₀⟩ | u⟩
  · have hemb : Topology.IsOpenEmbedding (Prod.map (id : Config k s → Config k s)
        ((Sum.inl : _ → (Σ _ : X, Fin k → unitInterval) ⊕ PUnit.{u+1}) ∘ Sigma.mk x)) :=
      Topology.IsOpenEmbedding.id.prodMap
        (Topology.IsOpenEmbedding.inl.comp Topology.IsOpenEmbedding.sigmaMk)
    exact (hemb.continuousAt_iff (x := (e₀, p₀))).1
      (continuous_induced_mk s t _root_.id continuous_id x).continuousAt
  · have hemb : Topology.IsOpenEmbedding (Prod.map (id : Config k s → Config k s)
        (Sum.inr : PUnit.{u+1} → (Σ _ : X, Fin k → unitInterval) ⊕ PUnit.{u+1})) :=
      Topology.IsOpenEmbedding.id.prodMap Topology.IsOpenEmbedding.inr
    exact (hemb.continuousAt_iff (x := (e₀, u))).1
      (continuous_const (y := (Wedge.base : Wedge Y k))).continuousAt

/-- Property (Example 5.11, any degree). Over the middle of the sphere of `y` lie exactly as
many points as there are labels `a` with `t a = y`, namely the middles of their boxes. -/
theorem ncard_preimage_middle [Finite A] (s : A → X) (t : A → Y) (e : Config k s) (y : Y) :
    {z : Wedge X k |
        induced s t e z = Wedge.mk y fun _ => ⟨1 / 2, by norm_num⟩}.ncard =
      Nat.card { a // t a = y } := by
  let half : Fin k → unitInterval := fun _ => ⟨1 / 2, by norm_num⟩
  have hhalf : ¬ ∃ j, half j = 0 ∨ half j = 1 := by
    rintro ⟨j, hj | hj⟩ <;> exact absurd (congrArg Subtype.val hj) (by norm_num [half])
  have hI : ∀ a j, (e.lower a j + e.upper a j) / 2 ∈ unitInterval := fun a j => by
    have h0 := e.lower_nonneg a j
    have h1 := e.upper_le_one a j
    have h2 := e.lower_lt_upper a j
    exact ⟨by linarith, by linarith⟩
  let mid : A → Fin k → unitInterval := fun a j => ⟨_, hI a j⟩
  have hmid : ∀ a j, e.lower a j < mid a j ∧ (mid a j : ℝ) < e.upper a j := fun a j => by
    have h2 := e.lower_lt_upper a j
    constructor <;> simp only [mid] <;> linarith
  refine (Set.ncard_congr' (Equiv.ofBijective
    (fun a : { a // t a = y } => (⟨Wedge.mk (s a) (mid a), ?_⟩ :
      {z : Wedge X k | induced s t e z = Wedge.mk y half})) ⟨?_, ?_⟩).symm).trans ?_
  rotate_left 3
  · exact (Nat.card_coe_set_eq _).symm
  · refine (induced_mk_of_mem_box s t e a.1 _ half (hmid a) fun j => ?_).trans (by rw [a.2])
    have h2 := sub_pos.2 (e.lower_lt_upper a.1 j)
    simp only [half, mid]
    field_simp
    ring
  · intro a b hab
    rcases (Wedge.mk_eq_mk_iff _ _ _ _).1 (congrArg Subtype.val hab) with ⟨hs, hp⟩ | ⟨⟨j, hj⟩, -⟩
    · refine Subtype.ext (Config.eq_of_mem_Icc s e hs (p := fun j => (mid a j : ℝ))
        ⟨fun j => (hmid a j).1.le, fun j => (hmid a j).2.le⟩ ?_)
      rw [hp]
      exact ⟨fun j => (hmid b j).1.le, fun j => (hmid b j).2.le⟩
    · rcases hj with hj | hj
      · have h1 := (hmid a j).1
        rw [hj] at h1
        exact absurd h1 (not_lt.2 (e.lower_nonneg a j))
      · have h1 := (hmid a j).2
        rw [hj] at h1
        exact absurd h1 (not_lt.2 (e.upper_le_one a j))
  · rintro ⟨z, hz⟩
    induction z using Wedge.ind with
    | hbase => exact absurd ((Wedge.mk_eq_base_iff _ _).1 (hz.symm.trans (induced_base s t e))) hhalf
    | hmk x p =>
      by_cases h : ∃ a, s a = x ∧ ∀ j, e.lower a j < p j ∧ (p j : ℝ) < e.upper a j
      · obtain ⟨a, rfl, hp⟩ := h
        rcases (Wedge.mk_eq_mk_iff _ _ _ _).1 ((induced_mk_of_mem s t e a p hp).symm.trans hz) with
          ⟨hy, hr⟩ | ⟨-, h'⟩
        · refine ⟨⟨a, hy⟩, Subtype.ext (congrArg (Wedge.mk (s a)) (funext fun j => Subtype.ext ?_))⟩
          have hv := congrArg Subtype.val (congrFun hr j)
          have h2 := sub_pos.2 (e.lower_lt_upper a j)
          rw [coe_rescale_of_mem _ p j (e.lower_lt_upper a j) (hp j).1.le (hp j).2.le] at hv
          simp only [half] at hv
          field_simp at hv
          simp only [mid]
          linarith
        · exact absurd h' hhalf
      · push Not at h
        refine absurd ((Wedge.mk_eq_base_iff _ _).1 (hz.symm.trans
          (induced_mk_of_forall_not s t e x p fun a ha hp => ?_))) hhalf
        obtain ⟨j, hj⟩ := h a ha
        exact absurd (hp j).2 (not_lt.2 (hj (hp j).1))

/-- Value. In dimension two each coordinate is stretched by its own side: the map of the
rectangle `[0, 1/2] × [0, 1]` sends `(1/4, 1/4)` to `(1/2, 1/4)`. -/
theorem induced_rectangle (e : Config 2 (id : PUnit.{1} → PUnit.{1}))
    (hl : ∀ j, e.lower PUnit.unit j = 0) (hu : e.upper PUnit.unit = ![1 / 2, 1]) :
    induced id id e (Wedge.mk PUnit.unit fun _ => ⟨1 / 4, by norm_num⟩) =
      Wedge.mk PUnit.unit
        ![(⟨1 / 2, by norm_num⟩ : unitInterval), ⟨1 / 4, by norm_num⟩] := by
  refine induced_mk_of_mem_box id id e PUnit.unit _ _ (fun j => ?_) fun j => ?_ <;>
    fin_cases j <;> simp [hl, hu] <;> norm_num

end InducedSanity

end BoxMap
