import Canon.BoxMap.Basic
import Canon.Lemmas.BoxMap.Continuity
import Canon.Lemmas.BoxMap.Extension
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Tests for box maps

Which points of the boxes are identified in a wedge and what its topology is, with the circle
as the sphere of dimension one, paths to the base point and the wedge of countably many circles;
bounds, separation, examples, the topology and the extension property of collections of little
boxes, with paths of collections in dimension at least two, the two orders of two little
intervals and the triangle of one little interval.
-/

namespace BoxMap

namespace BasicSanity

universe u v w

variable {k : ℕ} {A B : Type*} {X : Type u} {Y : Type v} {Z : Type w}

/-! ### Wedges of spheres -/

/-- Property. A point of a box with a coordinate equal to `0` or `1` is the base point. -/
theorem mk_eq_base_of_boundary (x : X) (p : Fin k → unitInterval) (h : ∃ j, p j = 0 ∨ p j = 1) :
    Wedge.mk x p = (Wedge.base : Wedge X k) :=
  Wedge.mk_eq_base x h

/-- Property. A point in the interior of a box is not the base point. -/
theorem mk_ne_base_of_interior (x : X) (p : Fin k → unitInterval)
    (h : ∀ j, p j ≠ 0 ∧ p j ≠ 1) : Wedge.mk x p ≠ (Wedge.base : Wedge X k) := by
  rw [Ne, Wedge.mk_eq_base_iff]
  rintro ⟨j, hj | hj⟩
  · exact (h j).1 hj
  · exact (h j).2 hj

/-- Property. No two points of the interiors of the boxes are identified. -/
theorem mk_injective_of_interior (x y : X) (p q : Fin k → unitInterval)
    (h : ∀ j, p j ≠ 0 ∧ p j ≠ 1) (hpq : (Wedge.mk x p : Wedge X k) = Wedge.mk y q) :
    x = y ∧ p = q := by
  rcases (Wedge.mk_eq_mk_iff x y p q).1 hpq with h' | ⟨⟨j, hj | hj⟩, -⟩
  · exact h'
  · exact absurd hj (h j).1
  · exact absurd hj (h j).2

/-- Example. The sphere of dimension zero has two points. -/
theorem card_wedge_punit_zero : Nat.card (Wedge PUnit.{1} 0) = 2 := by
  rw [Nat.card_congr Wedge.equivOption]
  simp

/-- Example. The wedge of no sphere is a point. -/
theorem card_wedge_pempty : Nat.card (Wedge PEmpty.{1} k) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun z z' => ?_⟩, ⟨Wedge.base⟩⟩
  induction z using Wedge.ind with
  | hbase =>
    induction z' using Wedge.ind with
    | hbase => rfl
    | hmk x p => exact x.elim
  | hmk x p => exact x.elim

/-- Property. The wedge has the quotient topology: a map on it is continuous iff it is
continuous on every box. -/
theorem continuous_iff_comp_mk {T : Type*} [TopologicalSpace T] (f : Wedge X k → T) :
    Continuous f ↔ ∀ x, Continuous fun p => f (Wedge.mk x p) := by
  refine ⟨fun h x => h.comp (Wedge.continuous_mk x), fun h => ?_⟩
  refine (isQuotientMap_quot_mk (r := fun a b : (Σ _ : X, Fin k → unitInterval) ⊕ PUnit.{u+1} =>
    Wedge.Collapsed a ∧ Wedge.Collapsed b)).continuous_iff.2 ?_
  exact continuous_sum_dom.2 ⟨continuous_sigma h, continuous_of_discreteTopology⟩

/-- Property. A wedge of spheres is a Hausdorff space, and it is compact when there are
finitely many spheres. -/
theorem t2Space_and_compactSpace [Finite X] : T2Space (Wedge X k) ∧ CompactSpace (Wedge X k) :=
  ⟨inferInstance, inferInstance⟩

/-- Property. Every box maps continuously to the wedge. -/
theorem continuous_mk (x : X) :
    Continuous (Wedge.mk x : (Fin k → unitInterval) → Wedge X k) :=
  Wedge.continuous_mk x

/-- Value. The wedge of no sphere is a one-point space. -/
theorem nonempty_homeomorph_wedge_pempty : Nonempty (Wedge PEmpty.{1} k ≃ₜ PUnit.{1}) := by
  have h : ∀ z : Wedge PEmpty.{1} k, z = Wedge.base := fun z => by
    induction z using Wedge.ind with
    | hbase => rfl
    | hmk x p => exact x.elim
  exact ⟨{ toFun := fun _ => PUnit.unit
           invFun := fun _ => Wedge.base
           left_inv := fun z => (h z).symm
           right_inv := fun _ => rfl
           continuous_toFun := continuous_const
           continuous_invFun := continuous_const }⟩

/-- The map of the sphere of dimension one to the circle `ℝ / ℤ`. -/
noncomputable def toAddCircle : Wedge PUnit.{1} 1 → AddCircle (1 : ℝ) :=
  Quot.lift (Sum.elim (fun q => ((q.2 0 : ℝ) : AddCircle (1 : ℝ))) fun _ => 0) (by
    have key : ∀ z : (Σ _ : PUnit.{1}, Fin 1 → unitInterval) ⊕ PUnit.{1}, Wedge.Collapsed z →
        Sum.elim (fun q => ((q.2 0 : ℝ) : AddCircle (1 : ℝ))) (fun _ => 0) z = 0 := by
      rintro (⟨x, p⟩ | _) h
      · obtain ⟨j, hj | hj⟩ := h
        · obtain rfl : j = 0 := Subsingleton.elim _ _
          have hj' : p 0 = 0 := hj
          simp [hj']
        · obtain rfl : j = 0 := Subsingleton.elim _ _
          have hj' : p 0 = 1 := hj
          simp [hj']
      · rfl
    intro a b h
    rw [key a h.1, key b h.2])

theorem toAddCircle_mk (x : PUnit.{1}) (p : Fin 1 → unitInterval) :
    toAddCircle (Wedge.mk x p) = ((p 0 : ℝ) : AddCircle (1 : ℝ)) :=
  rfl

theorem toAddCircle_base : toAddCircle Wedge.base = 0 :=
  rfl

theorem toAddCircle_mk_eq_zero_iff (x : PUnit.{1}) (p : Fin 1 → unitInterval) :
    toAddCircle (Wedge.mk x p) = 0 ↔ p 0 = 0 ∨ p 0 = 1 := by
  rw [toAddCircle_mk]
  constructor
  · intro h
    by_cases h1 : p 0 = 1
    · exact Or.inr h1
    · left
      have hlt : (p 0 : ℝ) < 1 := lt_of_le_of_ne (p 0).2.2 fun h' => h1 (Subtype.ext h')
      have hmem : (p 0 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨(p 0).2.1, by simpa using hlt⟩
      have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨le_rfl, by norm_num⟩
      have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) hmem h0).1 (by simpa using h)
      exact Subtype.ext this
  · rintro (h | h)
    · simp [h]
    · simp [h]

theorem toAddCircle_injective : Function.Injective toAddCircle := by
  have hbase : ∀ (x : PUnit.{1}) (p : Fin 1 → unitInterval), toAddCircle (Wedge.mk x p) = 0 →
      Wedge.mk x p = Wedge.base := fun x p h =>
    Wedge.mk_eq_base x (((toAddCircle_mk_eq_zero_iff x p).1 h).elim (fun h => ⟨0, Or.inl h⟩)
      fun h => ⟨0, Or.inr h⟩)
  intro z z' h
  induction z using Wedge.ind with
  | hbase =>
    induction z' using Wedge.ind with
    | hbase => rfl
    | hmk x p => exact (hbase x p h.symm).symm
  | hmk x p =>
    induction z' using Wedge.ind with
    | hbase => exact hbase x p h
    | hmk y q =>
      by_cases hp : toAddCircle (Wedge.mk x p) = 0
      · rw [hbase x p hp, hbase y q (h ▸ hp)]
      · have hq : toAddCircle (Wedge.mk y q) ≠ 0 := h ▸ hp
        rw [toAddCircle_mk_eq_zero_iff] at hp
        rw [Ne, toAddCircle_mk_eq_zero_iff] at hq
        have hmem : ∀ r : Fin 1 → unitInterval, ¬ (r 0 = 0 ∨ r 0 = 1) →
            (r 0 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := fun r hr =>
          ⟨(r 0).2.1, by
            have := lt_of_le_of_ne (r 0).2.2 fun h' => hr (Or.inr (Subtype.ext h'))
            simpa using this⟩
        have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (hmem p hp)
          (hmem q hq)).1 h
        have hpq : p = q := funext fun j => by
          obtain rfl : j = 0 := Subsingleton.elim _ _
          exact Subtype.ext heq
        rw [hpq]

theorem toAddCircle_surjective : Function.Surjective toAddCircle := by
  intro y
  obtain ⟨b, hb, rfl⟩ := AddCircle.eq_coe_Ico y
  exact ⟨Wedge.mk PUnit.unit fun _ => ⟨b, hb.1, by have := hb.2; linarith⟩, rfl⟩

theorem continuous_toAddCircle : Continuous toAddCircle := by
  refine continuous_quot_lift _ (continuous_sum_dom.2 ⟨continuous_sigma fun x => ?_,
    continuous_of_discreteTopology⟩)
  exact (AddCircle.continuous_mk' (1 : ℝ)).comp
    (continuous_subtype_val.comp (continuous_apply 0))

/-- Example. The sphere of dimension one is a circle. -/
theorem nonempty_homeomorph_addCircle : Nonempty (Wedge PUnit.{1} 1 ≃ₜ AddCircle (1 : ℝ)) :=
  ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective toAddCircle ⟨toAddCircle_injective, toAddCircle_surjective⟩)
    continuous_toAddCircle⟩

/-- Property. In positive dimension every point of a wedge of spheres is joined to the base
point by a path, which runs inside the box of the point: the wedge is path connected. -/
theorem joined_base_of_pos (hk : 0 < k) (z : Wedge X k) :
    Joined (Wedge.base : Wedge X k) z := by
  induction z using Wedge.ind with
  | hbase => exact Joined.refl _
  | hmk x p =>
    have hc : Continuous fun t : unitInterval => (fun j => t * p j : Fin k → unitInterval) :=
      continuous_pi fun j => continuous_id.mul continuous_const
    refine ⟨⟨⟨fun t => Wedge.mk x fun j => t * p j, (Wedge.continuous_mk x).comp hc⟩, ?_, ?_⟩⟩
    · exact Wedge.mk_eq_base x ⟨⟨0, hk⟩, Or.inl (zero_mul _)⟩
    · exact congrArg (Wedge.mk x) (funext fun j => one_mul _)

/-- Value. In dimension zero a wedge of spheres is a discrete space: the sphere of dimension
zero consists of two isolated points. -/
theorem discreteTopology_wedge_zero : DiscreteTopology (Wedge X 0) := by
  refine discreteTopology_iff_forall_isOpen.2 fun S => ?_
  exact isOpen_coinduced.2 (isOpen_discrete _)

/-- Value. The sphere of dimension zero is the discrete space of two points. -/
theorem nonempty_homeomorph_wedge_zero_bool : Nonempty (Wedge PUnit.{1} 0 ≃ₜ Bool) := by
  have : DiscreteTopology (Wedge PUnit.{1} 0) := discreteTopology_wedge_zero
  exact ⟨(Wedge.equivOption.trans (Fintype.equivOfCardEq (by simp))).toHomeomorphOfDiscrete⟩

/-- Property. The box of dimension one closes up to a loop in the wedge: the box is mapped
continuously, and its two end points go to one point. -/
theorem continuous_mk_and_mk_zero_eq_mk_one (x : X) :
    Continuous (fun t : unitInterval => (Wedge.mk x fun _ : Fin 1 => t : Wedge X 1)) ∧
      (Wedge.mk x (fun _ => 0) : Wedge X 1) = Wedge.mk x fun _ => 1 :=
  ⟨(Wedge.continuous_mk x).comp (continuous_pi fun _ => continuous_id),
    (Wedge.mk_eq_base x ⟨0, Or.inl rfl⟩).trans (Wedge.mk_eq_base x ⟨0, Or.inr rfl⟩).symm⟩

/-- Non-example. In positive dimension the topology of a wedge of spheres is not discrete:
the middle of a box is not an isolated point. -/
theorem not_discreteTopology_wedge_of_pos (hk : 0 < k) [Nonempty X] :
    ¬ DiscreteTopology (Wedge X k) := by
  intro hd
  obtain ⟨x⟩ := ‹Nonempty X›
  have hc : Continuous fun t : unitInterval => (Wedge.mk x fun _ => t : Wedge X k) :=
    (Wedge.continuous_mk x).comp (continuous_pi fun _ => continuous_id)
  have h := PreconnectedSpace.constant inferInstance hc (x := ⟨1 / 2, by norm_num⟩) (y := 0)
  have h0 : (Wedge.mk x fun _ => (0 : unitInterval) : Wedge X k) = Wedge.base :=
    Wedge.mk_eq_base x ⟨⟨0, hk⟩, Or.inl rfl⟩
  refine mk_ne_base_of_interior x (fun _ => ⟨1 / 2, by norm_num⟩) (fun j => ⟨?_, ?_⟩)
    (h.trans h0)
  · exact fun h' => absurd (congrArg Subtype.val h') (by norm_num)
  · exact fun h' => absurd (congrArg Subtype.val h') (by norm_num)

/-- The middle of the circle number `n` of the wedge of countably many circles. -/
noncomputable def middle (n : ℕ) : Wedge ℕ 1 :=
  Wedge.mk n fun _ => ⟨1 / 2, by norm_num⟩

/-- The middle of a circle is a point of the interior of the box of that circle only. -/
theorem middle_eq_mk_iff (m n : ℕ) (p : Fin 1 → unitInterval) :
    middle m = Wedge.mk n p ↔ m = n ∧ p = fun _ => ⟨1 / 2, by norm_num⟩ := by
  unfold middle
  rw [Wedge.mk_eq_mk_iff]
  constructor
  · rintro (⟨h₁, h₂⟩ | ⟨⟨j, hj | hj⟩, -⟩)
    · exact ⟨h₁, h₂.symm⟩
    · exact absurd (congrArg Subtype.val hj) (by norm_num)
    · exact absurd (congrArg Subtype.val hj) (by norm_num)
  · rintro ⟨h₁, h₂⟩
    exact Or.inl ⟨h₁, h₂.symm⟩

/-- Property. Every set of middles of circles is closed in the wedge of countably many
circles, since it meets every box in a closed set. -/
theorem isClosed_image_middle (S : Set ℕ) : IsClosed (middle '' S) := by
  have hq : Topology.IsQuotientMap fun a : (Σ _ : ℕ, Fin 1 → unitInterval) ⊕ PUnit.{1} =>
      (Quot.mk _ a : Wedge ℕ 1) := isQuotientMap_quot_mk
  refine (hq.isClosed_preimage (s := middle '' S)).1 ?_
  rw [isClosed_sum_iff]
  refine ⟨isClosed_sigma_iff.2 fun n => ?_, isClosed_discrete _⟩
  have hset : Sigma.mk n ⁻¹' (Sum.inl ⁻¹' ((fun a : (Σ _ : ℕ, Fin 1 → unitInterval) ⊕ PUnit.{1} =>
      (Quot.mk _ a : Wedge ℕ 1)) ⁻¹' (middle '' S))) =
      {p : Fin 1 → unitInterval | n ∈ S ∧ p = fun _ => ⟨1 / 2, by norm_num⟩} := by
    ext p
    constructor
    · rintro ⟨m, hm, h⟩
      obtain ⟨rfl, hp⟩ := (middle_eq_mk_iff m n p).1 h
      exact ⟨hm, hp⟩
    · rintro ⟨hn, hp⟩
      exact ⟨n, hn, (middle_eq_mk_iff n n p).2 ⟨rfl, hp⟩⟩
  rw [hset]
  by_cases hn : n ∈ S
  · simp [hn]
  · simp [hn]

/-- Non-example. The wedge of countably many circles is not compact: it has the quotient
topology, in which the middles of the circles form a closed set without accumulation point,
and not the topology of a shrinking sequence of circles in the plane. -/
theorem not_compactSpace_wedge_nat : ¬ CompactSpace (Wedge ℕ 1) := by
  intro hc
  have hinj : Function.Injective middle := fun m n h =>
    ((middle_eq_mk_iff m n _).1 h).1
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun n : ℕ => (middle '' {m | m ≠ n})ᶜ) (fun n => (isClosed_image_middle _).isOpen_compl)
    (fun z _ => by
      by_cases hz : ∃ n, middle n = z
      · obtain ⟨n, rfl⟩ := hz
        exact Set.mem_iUnion.2 ⟨n, fun ⟨m, hm, h⟩ => hm (hinj h)⟩
      · exact Set.mem_iUnion.2 ⟨0, fun ⟨m, _, h⟩ => hz ⟨m, h⟩⟩)
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset t
  obtain ⟨n, hn, hmn⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ (middle m)))
  exact hmn ⟨m, fun h => hm (h ▸ hn), rfl⟩

/-! ### Collections of little boxes -/

/-- Property. The corners of a little box lie in the unit box. -/
theorem config_bounds {s : A → X} (e : Config k s) (a : A) (j : Fin k) :
    0 ≤ e.lower a j ∧ e.upper a j ≤ 1 :=
  ⟨e.lower_nonneg a j, e.upper_le_one a j⟩

/-- Property. Two boxes with different labels in the same unit box are separated in some
coordinate. -/
theorem config_separated {s : A → X} (e : Config k s) (a b : A) (hab : a ≠ b)
    (hs : s a = s b) : ∃ j, e.upper a j < e.lower b j ∨ e.upper b j < e.lower a j :=
  e.exists_lt_of_ne hab hs

/-- Example 5.4. Over a set with one element, a collection of little boxes is a family of
pairwise disjoint boxes in one unit box. -/
theorem config_punit_disjoint (e : Config k fun _ : A => PUnit.unit.{1}) (a b : A)
    (hab : a ≠ b) :
    Disjoint (Set.Icc (e.lower a) (e.upper a)) (Set.Icc (e.lower b) (e.upper b)) :=
  e.disjoint a b hab rfl

/-- Property. A point of a unit box lies in at most one of its little boxes. -/
theorem box_unique {s : A → X} (e : Config k s) {a b : A} (hab : s a = s b) {p : Fin k → ℝ}
    (ha : p ∈ Set.Icc (e.lower a) (e.upper a)) (hb : p ∈ Set.Icc (e.lower b) (e.upper b)) :
    a = b :=
  Config.eq_of_mem_Icc s e hab ha hb

/-- Property. In dimension zero all boxes are the one point of `ℝ^0`, so a collection of
little boxes exists only for an injective map. -/
theorem config_zero_injective {s : A → X} (e : Config 0 s) : Function.Injective s := by
  intro a b hab
  by_contra hne
  have h := e.disjoint a b hne hab
  have hmem : ∀ c, (fun _ : Fin 0 => (0 : ℝ)) ∈ Set.Icc (e.lower c) (e.upper c) := fun c =>
    ⟨fun j => j.elim0, fun j => j.elim0⟩
  exact Set.disjoint_left.1 h (hmem a) (hmem b)

/-- Example. For an injective map, the full unit boxes form a collection of little boxes. -/
theorem exists_config_of_injective (s : A → X) (hs : Function.Injective s) :
    ∃ e : Config k s, ∀ a j, e.lower a j = 0 ∧ e.upper a j = 1 :=
  ⟨Config.unit k s hs, fun _ _ => ⟨rfl, rfl⟩⟩

/-- Example. The two intervals `[0, 1/3]` and `[2/3, 1]`, as a collection of two little boxes
of dimension one in the same unit box. -/
noncomputable def thirds : Config 1 fun _ : Bool => PUnit.unit.{1} where
  lower b _ := if b then 2 / 3 else 0
  upper b _ := if b then 1 else 1 / 3
  lower_lt_upper b _ := by cases b <;> norm_num
  subset_unit b := by
    refine Set.Icc_subset_Icc (fun j => ?_) fun j => ?_ <;> cases b <;> norm_num
  disjoint a b hab _ := by
    refine Set.disjoint_left.2 fun p hp hq => ?_
    have h1 := hp.1 0
    have h2 := hp.2 0
    have h3 := hq.1 0
    have h4 := hq.2 0
    cases a <;> cases b <;> simp at hab <;> norm_num at h1 h2 h3 h4 <;> linarith

/-- Non-example. Two copies of the full unit interval, with different labels in the same unit
box, are not a collection of little boxes. -/
theorem not_exists_config_full :
    ¬ ∃ e : Config 1 fun _ : Bool => PUnit.unit.{1}, ∀ b, e.lower b 0 = 0 ∧ e.upper b 0 = 1 := by
  rintro ⟨e, he⟩
  obtain ⟨j, hj | hj⟩ := e.exists_lt_of_ne (a := false) (b := true) (by decide) rfl
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [(he false).2, (he true).1] at hj
    exact absurd hj (by norm_num)
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [(he true).2, (he false).1] at hj
    exact absurd hj (by norm_num)

/-- Property. The space of collections of little boxes has the topology of the corners: a
family of collections is continuous iff its corners are. -/
theorem continuous_config_iff {s : A → X} {T : Type*} [TopologicalSpace T]
    (f : T → Config k s) :
    Continuous f ↔ Continuous (fun z => (f z).lower) ∧ Continuous fun z => (f z).upper :=
  Config.continuous_iff

/-- Property (Lemma 5.18, as it is used). For finitely many labels and `d < k`, a continuous
family of collections of `k`-dimensional little boxes on a closed subset of the cube `[0, 1]^d`
extends to the whole cube. -/
theorem exists_config_extension {d : ℕ} (hd : d < k) [Finite A] (s : A → X)
    (T : Set (Fin d → unitInterval)) (hT : IsClosed T) (g : T → Config k s)
    (hg : Continuous g) : ∃ G : C(Fin d → unitInterval, Config k s), ∀ t : T, G t = g t :=
  Config.exists_extension hd s T hT g hg

/-- Example. In positive dimension, a collection of little boxes exists for every map on a
finite set of labels. -/
theorem nonempty_config_of_pos (hk : 0 < k) [Finite A] (s : A → X) : Nonempty (Config k s) := by
  obtain ⟨G, -⟩ := Config.exists_extension hk s ∅ isClosed_empty (fun t => t.2.elim)
    (continuous_of_discreteTopology)
  exact ⟨G fun j => j.elim0⟩

/-- Property. The corners of a collection of little boxes depend continuously on it. -/
theorem continuous_config_corners {s : A → X} :
    (Continuous fun e : Config k s => e.lower) ∧ Continuous fun e : Config k s => e.upper :=
  ⟨Config.continuous_lower, Config.continuous_upper⟩

/-- Property. Sending a collection of little boxes to its corners is a topological embedding:
the space of collections is a subspace of the space of all families of pairs of corners. -/
theorem isEmbedding_config_corners {s : A → X} :
    Topology.IsEmbedding fun e : Config k s => (e.lower, e.upper) :=
  ⟨⟨rfl⟩, fun _ _ h => Config.ext' (congrArg Prod.fst h) (congrArg Prod.snd h)⟩

/-- Property. The space of collections of little boxes is a Hausdorff space. -/
theorem t2Space_config {s : A → X} : T2Space (Config k s) :=
  isEmbedding_config_corners.t2Space

/-- Value. For an empty set of labels the space of collections of little boxes is a point. -/
theorem nonempty_homeomorph_config_pempty (s : PEmpty.{1} → X) :
    Nonempty (Config k s ≃ₜ PUnit.{1}) :=
  ⟨{ toFun := fun _ => PUnit.unit
     invFun := fun _ =>
      ⟨fun a => a.elim, fun a => a.elim, fun a => a.elim, fun a => a.elim, fun a => a.elim⟩
     left_inv := fun _ => Config.ext' (funext fun a => a.elim) (funext fun a => a.elim)
     right_inv := fun _ => rfl
     continuous_toFun := continuous_const
     continuous_invFun := continuous_const }⟩

/-- Property. The composite of two collections of little boxes, which is labelled by the
composite correspondence, depends continuously on the pair. -/
theorem continuous_config_comp {s₁ : A → X} (t₁ : A → Y) {s₂ : B → Y} :
    Continuous fun q : Config k s₂ × Config k s₁ => Config.comp t₁ q.1 q.2 :=
  Config.continuous_comp t₁

/-- Property (Lemma 5.18 for paths). For finitely many labels and boxes of dimension at least
two, any two collections of little boxes are joined by a path of collections. -/
theorem joined_config_of_two_le (hk : 2 ≤ k) [Finite A] (s : A → X) (e₀ e₁ : Config k s) :
    Joined e₀ e₁ := by
  classical
  let T : Set (Fin 1 → unitInterval) := {fun _ => 0, fun _ => 1}
  have hT : IsClosed T := (Set.toFinite T).isClosed
  let g : T → Config k s := fun y => if y.1 0 = 0 then e₀ else e₁
  obtain ⟨G, hG⟩ := Config.exists_extension (d := 1) hk s T hT g continuous_of_discreteTopology
  have hc : Continuous fun t : unitInterval => (fun _ => t : Fin 1 → unitInterval) :=
    continuous_pi fun _ => continuous_id
  refine ⟨⟨⟨fun t => G fun _ => t, G.continuous.comp hc⟩, ?_, ?_⟩⟩
  · have h := hG ⟨fun _ => 0, Or.inl rfl⟩
    simpa [g] using h
  · have h := hG ⟨fun _ => 1, Or.inr rfl⟩
    simpa [g] using h

/-- Example. The intervals `[2/3, 1]` and `[0, 1/3]`: the two little intervals of `thirds` with
their labels exchanged. -/
noncomputable def thirdsSwap : Config 1 fun _ : Bool => PUnit.unit.{1} :=
  Config.reindex (fun b => !b) (fun a b h => by cases a <;> cases b <;> simp_all)
    (fun _ => PUnit.unit) (fun _ _ _ => rfl) thirds

/-- Non-example. The space of two little intervals in one unit interval is not connected: the
interval of the first label lies either to the left or to the right of the other one, and both
happen. So the bound `d < k` of the extension property cannot be weakened for `k = 1`. -/
theorem not_connectedSpace_config_two_intervals :
    ¬ ConnectedSpace (Config 1 fun _ : Bool => PUnit.unit.{1}) := by
  intro hc
  let f : Config 1 (fun _ : Bool => PUnit.unit.{1}) → ℝ := fun e =>
    e.lower true 0 - e.lower false 0
  have hf : Continuous f :=
    ((continuous_apply 0).comp ((continuous_apply true).comp Config.continuous_lower)).sub
      ((continuous_apply 0).comp ((continuous_apply false).comp Config.continuous_lower))
  have h0 : (0 : ℝ) ∈ Set.Icc (f thirdsSwap) (f thirds) := by
    constructor <;> norm_num [f, thirdsSwap, thirds, Config.reindex]
  obtain ⟨e, -, he⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ thirdsSwap)
    (Set.mem_univ thirds) hf.continuousOn h0
  have he' : e.lower true 0 = e.lower false 0 := sub_eq_zero.1 he
  obtain ⟨j, hj | hj⟩ := e.exists_lt_of_ne (a := false) (b := true) (by decide) rfl
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    have := e.lower_lt_upper false 0
    linarith
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    have := e.lower_lt_upper true 0
    linarith

/-- Value. The space of one little interval in the unit interval is the triangle of the pairs
of its end points `0 ≤ a < b ≤ 1`, with the topology of the plane. -/
theorem nonempty_homeomorph_config_one_interval :
    Nonempty (Config 1 (fun _ : PUnit.{1} => PUnit.unit.{1}) ≃ₜ
      {p : ℝ × ℝ // 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1}) := by
  refine ⟨
    { toFun := fun e => ⟨(e.lower PUnit.unit 0, e.upper PUnit.unit 0),
        e.lower_nonneg _ _, e.lower_lt_upper _ _, e.upper_le_one _ _⟩
      invFun := fun p => Config.ofCoord _ (fun _ _ => p.1.1) (fun _ _ => p.1.2)
        (fun _ _ => p.2.1) (fun _ _ => p.2.2.1) (fun _ _ => p.2.2.2)
        fun a b hab _ => absurd (Subsingleton.elim a b) hab
      left_inv := fun e => Config.ext'
        (funext fun a => funext fun j => by
          obtain rfl : j = 0 := Subsingleton.elim _ _
          rfl)
        (funext fun a => funext fun j => by
          obtain rfl : j = 0 := Subsingleton.elim _ _
          rfl)
      right_inv := fun p => rfl
      continuous_toFun := ?_
      continuous_invFun := ?_ }⟩
  · exact Continuous.subtype_mk
      (((continuous_apply 0).comp ((continuous_apply PUnit.unit).comp
        Config.continuous_lower)).prodMk ((continuous_apply 0).comp
          ((continuous_apply PUnit.unit).comp Config.continuous_upper))) _
  · exact Config.continuous_iff.2
      ⟨continuous_pi fun _ => continuous_pi fun _ => continuous_fst.comp continuous_subtype_val,
        continuous_pi fun _ => continuous_pi fun _ => continuous_snd.comp continuous_subtype_val⟩

/-- Value. The space of one little interval in the unit interval is not compact: the sides of
a box have positive length, and there is no shortest little interval. -/
theorem not_compactSpace_config_one_interval :
    ¬ CompactSpace (Config 1 fun _ : PUnit.{1} => PUnit.unit.{1}) := by
  intro hc
  let f : Config 1 (fun _ : PUnit.{1} => PUnit.unit.{1}) → ℝ := fun e =>
    e.upper PUnit.unit 0 - e.lower PUnit.unit 0
  have hf : Continuous f :=
    ((continuous_apply 0).comp ((continuous_apply PUnit.unit).comp Config.continuous_upper)).sub
      ((continuous_apply 0).comp ((continuous_apply PUnit.unit).comp Config.continuous_lower))
  obtain ⟨e₀, -, he₀⟩ := isCompact_univ.exists_isMinOn
    ⟨Config.unit 1 _ fun _ _ _ => Subsingleton.elim _ _, Set.mem_univ _⟩ hf.continuousOn
  have hpos : 0 < f e₀ := sub_pos.2 (e₀.lower_lt_upper _ _)
  have hle : f e₀ ≤ 1 := by
    have h₁ := e₀.upper_le_one PUnit.unit 0
    have h₂ := e₀.lower_nonneg PUnit.unit 0
    simp only [f]
    linarith
  let e₁ : Config 1 (fun _ : PUnit.{1} => PUnit.unit.{1}) :=
    Config.ofCoord _ (fun _ _ => 0) (fun _ _ => f e₀ / 2) (fun _ _ => le_rfl)
      (fun _ _ => half_pos hpos) (fun _ _ => by linarith)
      fun a b hab _ => absurd (Subsingleton.elim a b) hab
  have h : f e₀ ≤ f e₁ := isMinOn_iff.1 he₀ e₁ (Set.mem_univ _)
  have h₁ : f e₁ = f e₀ / 2 := sub_zero _
  linarith

end BasicSanity

end BoxMap
