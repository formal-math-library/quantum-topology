/-
Relabelling and composition of collections of little boxes.
-/
import Canon.Lemmas.BoxMap.Induced

/-!
# Operations on collections of little boxes

Collections of little boxes can be relabelled along an injection of the sets of labels, and
two collections, labelled by the source maps of two composable correspondences, compose to a
collection labelled by the fibre product: the box of a pair `(b, a)` is the box of `b`,
shrunk into the box of `a`. The disjoint box map of a relabelled collection is the old one,
and the disjoint box map of a composite is the composite of the disjoint box maps.

## Main definitions

* `BoxMap.Config.ofCoord`: a collection of little boxes from inequalities between the
  coordinates of the corners.
* `BoxMap.Config.reindex`: relabelling along an injection.
* `BoxMap.Config.comp`: the composite of two collections.
* `BoxMap.Config.unit`: the collection of full unit boxes, for an injective source map.

## Main results

* `BoxMap.induced_reindex`, `BoxMap.induced_comp`, `BoxMap.induced_unit`: the disjoint box
  maps of these collections.
-/

universe u v w

namespace BoxMap

namespace Config

variable {k : ℕ} {A A' B : Type*} {X : Type u} {X' : Type*} {Y : Type v} {s : A → X}

/-- Two collections of little boxes with the same corners are equal. -/
theorem ext' {e e' : Config k s} (hl : e.lower = e'.lower) (hu : e.upper = e'.upper) :
    e = e' := by
  cases e
  cases e'
  cases hl
  cases hu
  rfl

theorem lower_nonneg (e : Config k s) (a : A) (j : Fin k) : 0 ≤ e.lower a j :=
  ((Set.Icc_subset_Icc_iff fun i => (e.lower_lt_upper a i).le).1 (e.subset_unit a)).1 j

theorem upper_le_one (e : Config k s) (a : A) (j : Fin k) : e.upper a j ≤ 1 :=
  ((Set.Icc_subset_Icc_iff fun i => (e.lower_lt_upper a i).le).1 (e.subset_unit a)).2 j

/-- Two boxes with different labels in the same unit box are separated in a coordinate. -/
theorem exists_lt_of_ne (e : Config k s) {a b : A} (hab : a ≠ b) (hs : s a = s b) :
    ∃ j, e.upper a j < e.lower b j ∨ e.upper b j < e.lower a j := by
  by_contra hcon
  have hcon' : ∀ j, e.lower b j ≤ e.upper a j ∧ e.lower a j ≤ e.upper b j := fun j =>
    ⟨not_lt.1 fun h => hcon ⟨j, Or.inl h⟩, not_lt.1 fun h => hcon ⟨j, Or.inr h⟩⟩
  refine hab
    (eq_of_mem_Icc s e hs (p := fun j => max (e.lower a j) (e.lower b j)) ⟨?_, ?_⟩ ⟨?_, ?_⟩)
  · exact fun j => le_max_left _ _
  · exact fun j => max_le (e.lower_lt_upper a j).le (hcon' j).1
  · exact fun j => le_max_right _ _
  · exact fun j => max_le (hcon' j).2 (e.lower_lt_upper b j).le

/-- A collection of little boxes from inequalities between the coordinates of the corners. -/
def ofCoord (s : A → X) (lower upper : A → Fin k → ℝ) (h0 : ∀ a j, 0 ≤ lower a j)
    (hlt : ∀ a j, lower a j < upper a j) (h1 : ∀ a j, upper a j ≤ 1)
    (hd : ∀ a b, a ≠ b → s a = s b → ∃ j, upper a j < lower b j ∨ upper b j < lower a j) :
    Config k s where
  lower := lower
  upper := upper
  lower_lt_upper := hlt
  subset_unit a := Set.Icc_subset_Icc (h0 a) (h1 a)
  disjoint a b hab hs := by
    refine Set.disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨j, hj | hj⟩ := hd a b hab hs
    · exact absurd ((hp'.1 j).trans (hp.2 j)) (not_le.2 hj)
    · exact absurd ((hp.1 j).trans (hp'.2 j)) (not_le.2 hj)

/-- The collection of little boxes relabelled along an injection `φ` of the sets of labels
that sends labels in the same unit box to labels in the same unit box. -/
def reindex (φ : A' → A) (hφ : Function.Injective φ) (s' : A' → X')
    (hs : ∀ a b, s' a = s' b → s (φ a) = s (φ b)) (e : Config k s) : Config k s' where
  lower a := e.lower (φ a)
  upper a := e.upper (φ a)
  lower_lt_upper a := e.lower_lt_upper (φ a)
  subset_unit a := e.subset_unit (φ a)
  disjoint a b hab hab' := e.disjoint (φ a) (φ b) (fun h => hab (hφ h)) (hs a b hab')

/-- The composite of two collections of little boxes, for the source maps `s₁ : A → X` and
`s₂ : B → Y` of two correspondences, the first one with target map `t₁ : A → Y`: the box of
a pair `(b, a)` with `t₁ a = s₂ b` is the box of `b`, shrunk into the box of `a` by the
affine map that identifies the unit box with the box of `a`. -/
def comp {s₁ : A → X} (t₁ : A → Y) {s₂ : B → Y} (e₂ : Config k s₂) (e₁ : Config k s₁) :
    Config k fun p : { p : B × A // t₁ p.2 = s₂ p.1 } => s₁ p.1.2 :=
  ofCoord _
    (fun p j => e₁.lower p.1.2 j + (e₁.upper p.1.2 j - e₁.lower p.1.2 j) * e₂.lower p.1.1 j)
    (fun p j => e₁.lower p.1.2 j + (e₁.upper p.1.2 j - e₁.lower p.1.2 j) * e₂.upper p.1.1 j)
    (fun p j => add_nonneg (e₁.lower_nonneg _ j)
      (mul_nonneg (sub_nonneg.2 (e₁.lower_lt_upper _ j).le) (e₂.lower_nonneg _ j)))
    (fun p j => by
      have hw := sub_pos.2 (e₁.lower_lt_upper p.1.2 j)
      have := mul_lt_mul_of_pos_left (e₂.lower_lt_upper p.1.1 j) hw
      linarith)
    (fun p j => by
      have hw := sub_pos.2 (e₁.lower_lt_upper p.1.2 j)
      have := mul_le_mul_of_nonneg_left (e₂.upper_le_one p.1.1 j) hw.le
      have := e₁.upper_le_one p.1.2 j
      linarith)
    (fun p q hpq hs => by
      by_cases ha : p.1.2 = q.1.2
      · have hb : p.1.1 ≠ q.1.1 := fun hb => hpq (Subtype.ext (Prod.ext hb ha))
        have hsb : s₂ p.1.1 = s₂ q.1.1 := by rw [← p.2, ← q.2, ha]
        obtain ⟨j, hj⟩ := e₂.exists_lt_of_ne hb hsb
        refine ⟨j, ?_⟩
        have hw := sub_pos.2 (e₁.lower_lt_upper q.1.2 j)
        rw [ha]
        rcases hj with hj | hj
        · exact Or.inl (by have := mul_lt_mul_of_pos_left hj hw; linarith)
        · exact Or.inr (by have := mul_lt_mul_of_pos_left hj hw; linarith)
      · obtain ⟨j, hj⟩ := e₁.exists_lt_of_ne ha hs
        refine ⟨j, ?_⟩
        have hwp := sub_pos.2 (e₁.lower_lt_upper p.1.2 j)
        have hwq := sub_pos.2 (e₁.lower_lt_upper q.1.2 j)
        have h1 := mul_le_mul_of_nonneg_left (e₂.upper_le_one p.1.1 j) hwp.le
        have h2 := mul_nonneg hwq.le (e₂.lower_nonneg q.1.1 j)
        have h3 := mul_le_mul_of_nonneg_left (e₂.upper_le_one q.1.1 j) hwq.le
        have h4 := mul_nonneg hwp.le (e₂.lower_nonneg p.1.1 j)
        rcases hj with hj | hj
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith))

/-- The collection of full unit boxes, for an injective source map. -/
def unit (k : ℕ) (s : A → X) (hs : Function.Injective s) : Config k s :=
  ofCoord s (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => le_rfl) (fun _ _ => zero_lt_one)
    (fun _ _ => le_rfl) fun _ _ hab hab' => absurd (hs hab') hab

/-- A map to a space of collections of little boxes is continuous when the corners are. -/
theorem continuous_iff {T : Type*} [TopologicalSpace T] {f : T → Config k s} :
    Continuous f ↔ Continuous (fun z => (f z).lower) ∧ Continuous fun z => (f z).upper := by
  constructor
  · intro h
    exact ⟨continuous_lower.comp h, continuous_upper.comp h⟩
  · intro h
    exact continuous_induced_rng.2 (h.1.prodMk h.2)

/-- Relabelling is continuous. -/
theorem continuous_reindex (φ : A' → A) (hφ : Function.Injective φ) (s' : A' → X')
    (hs : ∀ a b, s' a = s' b → s (φ a) = s (φ b)) :
    Continuous (reindex (k := k) φ hφ s' hs) :=
  continuous_iff.2
    ⟨continuous_pi fun a => (continuous_apply (φ a)).comp continuous_lower,
      continuous_pi fun a => (continuous_apply (φ a)).comp continuous_upper⟩

/-- The composite of two collections of little boxes depends continuously on the pair. -/
theorem continuous_comp {s₁ : A → X} (t₁ : A → Y) {s₂ : B → Y} :
    Continuous fun q : Config k s₂ × Config k s₁ => comp t₁ q.1 q.2 := by
  have hl₁ : ∀ (a : A) (j : Fin k),
      Continuous fun q : Config k s₂ × Config k s₁ => q.2.lower a j := fun a j =>
    (continuous_apply j).comp ((continuous_apply a).comp (continuous_lower.comp continuous_snd))
  have hu₁ : ∀ (a : A) (j : Fin k),
      Continuous fun q : Config k s₂ × Config k s₁ => q.2.upper a j := fun a j =>
    (continuous_apply j).comp ((continuous_apply a).comp (continuous_upper.comp continuous_snd))
  have hl₂ : ∀ (b : B) (j : Fin k),
      Continuous fun q : Config k s₂ × Config k s₁ => q.1.lower b j := fun b j =>
    (continuous_apply j).comp ((continuous_apply b).comp (continuous_lower.comp continuous_fst))
  have hu₂ : ∀ (b : B) (j : Fin k),
      Continuous fun q : Config k s₂ × Config k s₁ => q.1.upper b j := fun b j =>
    (continuous_apply j).comp ((continuous_apply b).comp (continuous_upper.comp continuous_fst))
  refine continuous_iff.2 ⟨continuous_pi fun p => continuous_pi fun j => ?_,
    continuous_pi fun p => continuous_pi fun j => ?_⟩
  · exact (hl₁ p.1.2 j).add (((hu₁ p.1.2 j).sub (hl₁ p.1.2 j)).mul (hl₂ p.1.1 j))
  · exact (hl₁ p.1.2 j).add (((hu₁ p.1.2 j).sub (hl₁ p.1.2 j)).mul (hu₂ p.1.1 j))

end Config

variable {k : ℕ} {A A' B : Type*} {X : Type u} {Y : Type v} {Z : Type w}

/-- The disjoint box map does not change when the boxes are relabelled along a bijection of
the sets of labels over the source and target maps. -/
theorem induced_reindex [Finite A] [Finite A'] (s : A → X) (t : A → Y) (e : Config k s)
    (φ : A' ≃ A) (s' : A' → X)
    (t' : A' → Y) (hs : ∀ a, s' a = s (φ a)) (ht : ∀ a, t' a = t (φ a)) (z : Wedge X k) :
    induced s' t' (e.reindex φ φ.injective s' fun a b h => by rw [← hs, ← hs, h]) z =
      induced s t e z := by
  induction z using Wedge.ind with
  | hbase => rfl
  | hmk x p =>
    by_cases h : ∃ a, s a = x ∧ ∀ j, e.lower a j < p j ∧ (p j : ℝ) < e.upper a j
    · obtain ⟨a, rfl, hp⟩ := h
      rw [induced_mk_of_mem s t e a p hp]
      obtain ⟨a', rfl⟩ := φ.surjective a
      rw [← hs a', ← ht a']
      exact induced_mk_of_mem s' t' _ a' p hp
    · rw [induced_mk_of_forall_not s t e x p fun a ha hp => h ⟨a, ha, hp⟩]
      exact induced_mk_of_forall_not s' t' _ x p fun a ha hp => h ⟨φ a, (hs a).symm.trans ha, hp⟩

/-- A point lies in the open box of a pair `(b, a)` of a composite collection exactly when it
lies in the open box of `a` and is rescaled to a point of the open box of `b`. -/
theorem Config.mem_comp_iff {s₁ : A → X} (t₁ : A → Y) {s₂ : B → Y} (e₂ : Config k s₂)
    (e₁ : Config k s₁) (q : { p : B × A // t₁ p.2 = s₂ p.1 }) (p : Fin k → unitInterval) :
    (∀ j, (Config.comp t₁ e₂ e₁).lower q j < p j ∧ (p j : ℝ) < (Config.comp t₁ e₂ e₁).upper q j) ↔
      (∀ j, e₁.lower q.1.2 j < p j ∧ (p j : ℝ) < e₁.upper q.1.2 j) ∧
        ∀ j, e₂.lower q.1.1 j < rescale (e₁.lower q.1.2, e₁.upper q.1.2) p j ∧
          (rescale (e₁.lower q.1.2, e₁.upper q.1.2) p j : ℝ) < e₂.upper q.1.1 j := by
  have key : ∀ j, ((Config.comp t₁ e₂ e₁).lower q j < p j ∧
      (p j : ℝ) < (Config.comp t₁ e₂ e₁).upper q j) ↔
      (e₁.lower q.1.2 j < p j ∧ (p j : ℝ) < e₁.upper q.1.2 j) ∧
        (e₂.lower q.1.1 j < rescale (e₁.lower q.1.2, e₁.upper q.1.2) p j ∧
          (rescale (e₁.lower q.1.2, e₁.upper q.1.2) p j : ℝ) < e₂.upper q.1.1 j) := by
    intro j
    have hw := sub_pos.2 (e₁.lower_lt_upper q.1.2 j)
    have hl := e₂.lower_nonneg q.1.1 j
    have hu := e₂.upper_le_one q.1.1 j
    change (e₁.lower q.1.2 j + (e₁.upper q.1.2 j - e₁.lower q.1.2 j) * e₂.lower q.1.1 j < p j ∧
      (p j : ℝ) < e₁.lower q.1.2 j + (e₁.upper q.1.2 j - e₁.lower q.1.2 j) * e₂.upper q.1.1 j) ↔ _
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : e₁.lower q.1.2 j < p j := by
        have := mul_nonneg hw.le hl
        linarith
      have h4 : (p j : ℝ) < e₁.upper q.1.2 j := by
        have := mul_le_mul_of_nonneg_left hu hw.le
        linarith
      refine ⟨⟨h3, h4⟩, ?_⟩
      rw [coe_rescale_of_mem _ p j (e₁.lower_lt_upper q.1.2 j) h3.le h4.le, lt_div_iff₀ hw,
        div_lt_iff₀ hw]
      constructor <;> linarith
    · rintro ⟨⟨h3, h4⟩, h5⟩
      rw [coe_rescale_of_mem _ p j (e₁.lower_lt_upper q.1.2 j) h3.le h4.le, lt_div_iff₀ hw,
        div_lt_iff₀ hw] at h5
      constructor <;> linarith
  constructor
  · intro h
    exact ⟨fun j => ((key j).1 (h j)).1, fun j => ((key j).1 (h j)).2⟩
  · intro h j
    exact (key j).2 ⟨h.1 j, h.2 j⟩

/-- The affine identification of a box shrunk into another box with the unit box, in one
coordinate. -/
theorem Config.rescale_comp_aux (x l u l' u' : ℝ) (hw : l < u) (hw' : l' < u') :
    (x - (l + (u - l) * l')) / (l + (u - l) * u' - (l + (u - l) * l')) =
      ((x - l) / (u - l) - l') / (u' - l') := by
  have h1 : u - l ≠ 0 := (sub_pos.2 hw).ne'
  have h2 : u' - l' ≠ 0 := (sub_pos.2 hw').ne'
  have h3 : l + (u - l) * u' - (l + (u - l) * l') = (u - l) * (u' - l') := by ring
  rw [h3, div_eq_div_iff (mul_ne_zero h1 h2) h2]
  field_simp
  ring

/-- Rescaling to the box of a pair `(b, a)` of a composite collection is rescaling to the box
of `a` and then to the box of `b`, for the points of the open box of the pair. -/
theorem Config.rescale_comp {s₁ : A → X} (t₁ : A → Y) {s₂ : B → Y} (e₂ : Config k s₂)
    (e₁ : Config k s₁) (q : { p : B × A // t₁ p.2 = s₂ p.1 }) (p : Fin k → unitInterval)
    (hp : ∀ j, (Config.comp t₁ e₂ e₁).lower q j < p j ∧
      (p j : ℝ) < (Config.comp t₁ e₂ e₁).upper q j) :
    rescale ((Config.comp t₁ e₂ e₁).lower q, (Config.comp t₁ e₂ e₁).upper q) p =
      rescale (e₂.lower q.1.1, e₂.upper q.1.1) (rescale (e₁.lower q.1.2, e₁.upper q.1.2) p) := by
  have hp' := (Config.mem_comp_iff t₁ e₂ e₁ q p).1 hp
  funext j
  apply Subtype.ext
  have hw := sub_pos.2 (e₁.lower_lt_upper q.1.2 j)
  have hw' := sub_pos.2 (e₂.lower_lt_upper q.1.1 j)
  rw [coe_rescale_of_mem _ p j ((Config.comp t₁ e₂ e₁).lower_lt_upper q j) (hp j).1.le (hp j).2.le,
    coe_rescale_of_mem _ _ j (e₂.lower_lt_upper q.1.1 j) (hp'.2 j).1.le (hp'.2 j).2.le,
    coe_rescale_of_mem _ p j (e₁.lower_lt_upper q.1.2 j) (hp'.1 j).1.le (hp'.1 j).2.le]
  exact rescale_comp_aux _ _ _ _ _ (e₁.lower_lt_upper q.1.2 j) (e₂.lower_lt_upper q.1.1 j)

/-- The disjoint box map of a composite collection of little boxes is the composite of the
disjoint box maps. -/
theorem induced_comp [Finite A] [Finite B] (s₁ : A → X) (t₁ : A → Y) (s₂ : B → Y) (t₂ : B → Z)
    (e₂ : Config k s₂)
    (e₁ : Config k s₁) (z : Wedge X k) :
    induced (fun p : { p : B × A // t₁ p.2 = s₂ p.1 } => s₁ p.1.2) (fun p => t₂ p.1.1)
        (Config.comp t₁ e₂ e₁) z =
      induced s₂ t₂ e₂ (induced s₁ t₁ e₁ z) := by
  induction z using Wedge.ind with
  | hbase => rfl
  | hmk x p =>
    by_cases h : ∃ a, s₁ a = x ∧ ∀ j, e₁.lower a j < p j ∧ (p j : ℝ) < e₁.upper a j
    · obtain ⟨a, rfl, hp⟩ := h
      rw [induced_mk_of_mem s₁ t₁ e₁ a p hp]
      by_cases h' : ∃ b, s₂ b = t₁ a ∧ ∀ j, e₂.lower b j < rescale (e₁.lower a, e₁.upper a) p j ∧
          (rescale (e₁.lower a, e₁.upper a) p j : ℝ) < e₂.upper b j
      · obtain ⟨b, hb, hp'⟩ := h'
        have hq := (Config.mem_comp_iff t₁ e₂ e₁ ⟨(b, a), hb.symm⟩ p).2 ⟨hp, hp'⟩
        rw [← hb, induced_mk_of_mem s₂ t₂ e₂ b _ hp', ← Config.rescale_comp t₁ e₂ e₁ _ p hq]
        exact induced_mk_of_mem _ _ (Config.comp t₁ e₂ e₁) ⟨(b, a), hb.symm⟩ p hq
      · rw [induced_mk_of_forall_not s₂ t₂ e₂ _ _ fun b hb hp' => h' ⟨b, hb, hp'⟩]
        refine induced_mk_of_forall_not _ _ _ _ p fun q hq hpq => ?_
        have hq' := (Config.mem_comp_iff t₁ e₂ e₁ q p).1 hpq
        have hqa : q.1.2 = a :=
          Config.eq_of_mem_Icc s₁ e₁ hq (p := fun j => (p j : ℝ))
            ⟨fun j => (hq'.1 j).1.le, fun j => (hq'.1 j).2.le⟩
            ⟨fun j => (hp j).1.le, fun j => (hp j).2.le⟩
        refine h' ⟨q.1.1, ?_, ?_⟩
        · rw [← q.2, hqa]
        · rw [← hqa]
          exact hq'.2
    · rw [induced_mk_of_forall_not s₁ t₁ e₁ x p fun a ha hp => h ⟨a, ha, hp⟩, induced_base]
      refine induced_mk_of_forall_not _ _ _ _ p fun q hq hpq => ?_
      exact h ⟨q.1.2, hq, ((Config.mem_comp_iff t₁ e₂ e₁ q p).1 hpq).1⟩

/-- Rescaling to the full unit box changes nothing. -/
theorem rescale_zero_one (p : Fin k → unitInterval) :
    rescale ((fun _ => 0 : Fin k → ℝ), (fun _ => 1 : Fin k → ℝ)) p = p := by
  funext j
  apply Subtype.ext
  rw [coe_rescale_of_mem _ p j zero_lt_one (p j).2.1 (p j).2.2]
  simp

/-- The disjoint box map of the collection of full unit boxes sends the sphere of `x` to the
sphere of `t a`, where `a` is the label over `x`, without changing the coordinates. -/
theorem induced_unit [Finite A] (s : A → X) (hs : Function.Injective s) (t : A → Y) (a : A)
    (p : Fin k → unitInterval) :
    induced s t (Config.unit k s hs) (Wedge.mk (s a) p) = Wedge.mk (t a) p := by
  have h := induced_mk_of_mem_Icc s t (Config.unit k s hs) a p fun j => ⟨(p j).2.1, (p j).2.2⟩
  rw [h]
  exact congrArg _ (rescale_zero_one p)

end BoxMap
