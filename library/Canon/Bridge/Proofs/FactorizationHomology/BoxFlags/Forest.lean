import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.Affine
import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.Cover
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Forests of boxes

A chain of maps of pointed sets is a forest on the disjoint union of its sets: an index that is
not sent to the base point has a parent.  A forest gives the shape of flags in which children lie
in their parents and siblings are disjoint.  An assignment of a positive diagonal affine map to
every index, each child mapped into the frame of its parent, composes to a map of every index into
the frame of its root, continuously and multiplicatively along edges.

## Main definitions

* `FactorizationHomology.BoxForest`: a finite forest with a depth function.
* `FactorizationHomology.BoxForest.shape`: the shape of flags of a forest, with given bounds.
* `FactorizationHomology.BoxForest.toRoot`: the composite into the frame of the root.
* `FactorizationHomology.BoxForest.hull`: the smallest nested tuple of boxes containing a tuple.
-/

open CategoryTheory Set Topology

noncomputable section

namespace FactorizationHomology

/-- A forest on `ι`: a parent for some indices, and a depth that is smaller at the parent. -/
structure BoxForest (ι : Type) where
  /-- The parent of an index. -/
  parent : ι → Option ι
  /-- The depth of an index. -/
  depth : ι → ℕ
  /-- A parent is less deep. -/
  depth_lt : ∀ {a b}, parent a = some b → depth b < depth a

namespace BoxForest

variable {n : ℕ} {ι : Type} (T : BoxForest ι)

/-- Two indices with the same parent. -/
def Sibling (a a' : ι) : Prop :=
  ∃ b, T.parent a = some b ∧ T.parent a' = some b

/-- The shape of flags in which children lie in their parents, siblings are disjoint and each box
lies in a bound. -/
def shape (U : ι → Set (Fin n → ℝ)) : FlagShape n ι :=
  ⟨fun a b => T.parent a = some b, T.Sibling, U⟩

/-- The shape of flags of a forest without bounds. -/
abbrev freeShape (n : ℕ) : FlagShape n ι :=
  T.shape fun _ => univ

/-- The composite of the maps along the path from an index to its root. -/
def toRoot (A : ι → BoxMap n) (a : ι) : BoxMap n :=
  match h : T.parent a with
  | none => 1
  | some b =>
    have := T.depth_lt h
    toRoot A b * A a
termination_by T.depth a

theorem toRoot_eq_one (A : ι → BoxMap n) {a : ι} (h : T.parent a = none) : T.toRoot A a = 1 := by
  rw [toRoot]
  split <;> simp_all

theorem toRoot_eq_mul (A : ι → BoxMap n) {a b : ι} (h : T.parent a = some b) :
    T.toRoot A a = T.toRoot A b * A a := by
  rw [toRoot]
  split
  · simp_all
  · rename_i b' h'
    rw [Option.some_injective _ (h.symm.trans h')]

theorem continuous_toRoot (a : ι) : Continuous fun A : ι → BoxMap n => T.toRoot A a := by
  induction hd : T.depth a using Nat.strong_induction_on generalizing a with
  | _ d ih =>
    cases h : T.parent a with
    | none =>
      simp only [T.toRoot_eq_one _ h]
      exact continuous_const
    | some b =>
      simp only [T.toRoot_eq_mul _ h]
      exact BoxMap.continuous_mul.comp
        ((ih _ (hd ▸ T.depth_lt h) b rfl).prodMk (continuous_apply a))

/-- The composite of identities is the identity. -/
theorem toRoot_one (a : ι) : T.toRoot (1 : ι → BoxMap n) a = 1 := by
  induction hd : T.depth a using Nat.strong_induction_on generalizing a with
  | _ d ih =>
    cases h : T.parent a with
    | none => exact T.toRoot_eq_one _ h
    | some b => rw [T.toRoot_eq_mul _ h, ih _ (hd ▸ T.depth_lt h) b rfl]; simp

/-- An index lies above another on its path to the root, or is equal to it. -/
def Above (b a : ι) : Prop :=
  Relation.ReflTransGen (fun x y => T.parent x = some y) a b

variable [Fintype ι]

/-- The indices below an index. -/
def below (b : ι) : Finset ι :=
  haveI : DecidablePred fun a => T.Above b a := Classical.decPred _
  {a | T.Above b a}

theorem mem_below {a b : ι} : a ∈ T.below b ↔ T.Above b a := by
  simp [below]

theorem nonempty_below (b : ι) : (T.below b).Nonempty :=
  ⟨b, T.mem_below.2 .refl⟩

theorem below_subset {a b : ι} (h : T.parent a = some b) : T.below a ⊆ T.below b :=
  fun _ hc => T.mem_below.2 ((T.mem_below.1 hc).tail h)

/-- The ends of the smallest boxes, nested along the forest, that contain given ones. -/
def hull (q : ι → (Fin n → ℝ) × (Fin n → ℝ)) (b : ι) : (Fin n → ℝ) × (Fin n → ℝ) :=
  ((T.below b).inf' (T.nonempty_below b) fun a => (q a).1,
    (T.below b).sup' (T.nonempty_below b) fun a => (q a).2)

theorem fst_hull_apply (q : ι → (Fin n → ℝ) × (Fin n → ℝ)) (b : ι) (i : Fin n) :
    (T.hull q b).1 i = (T.below b).inf' (T.nonempty_below b) fun a => (q a).1 i :=
  Finset.inf'_apply _ _ _

theorem snd_hull_apply (q : ι → (Fin n → ℝ) × (Fin n → ℝ)) (b : ι) (i : Fin n) :
    (T.hull q b).2 i = (T.below b).sup' (T.nonempty_below b) fun a => (q a).2 i :=
  Finset.sup'_apply _ _ _

theorem fst_hull_le (q : ι → (Fin n → ℝ) × (Fin n → ℝ)) {a b : ι} (h : T.Above b a) :
    (T.hull q b).1 ≤ (q a).1 :=
  Finset.inf'_le _ (T.mem_below.2 h)

theorem le_snd_hull (q : ι → (Fin n → ℝ) × (Fin n → ℝ)) {a b : ι} (h : T.Above b a) :
    (q a).2 ≤ (T.hull q b).2 :=
  Finset.le_sup' (fun a => (q a).2) (T.mem_below.2 h)

theorem hull_nested (q : ι → (Fin n → ℝ) × (Fin n → ℝ)) {a b : ι} (h : T.parent a = some b) :
    (T.hull q b).1 ≤ (T.hull q a).1 ∧ (T.hull q a).2 ≤ (T.hull q b).2 :=
  ⟨Finset.le_inf' (T.nonempty_below a) _ fun _ hc => Finset.inf'_le _ (T.below_subset h hc),
    Finset.sup'_le (T.nonempty_below a) _ fun _ hc =>
      Finset.le_sup' (fun a => (q a).2) (T.below_subset h hc)⟩

theorem continuous_hull :
    Continuous fun q : ι → (Fin n → ℝ) × (Fin n → ℝ) => T.hull q :=
  continuous_pi fun b => by
    refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
    · simp only [Finset.inf'_apply]
      exact Continuous.finset_inf'_apply _ fun a _ =>
        (continuous_apply i).comp (continuous_fst.comp (continuous_apply a))
    · simp only [Finset.sup'_apply]
      exact Continuous.finset_sup'_apply _ fun a _ =>
        (continuous_apply i).comp (continuous_snd.comp (continuous_apply a))

/-- A flag that contains a tuple strictly contains its hull. -/
theorem hull_strict {U : ι → Set (Fin n → ℝ)} (y : (T.shape U).Flag)
    {q : ι → (Fin n → ℝ) × (Fin n → ℝ)}
    (hq : ∀ a i, (y.1 a).lo i < (q a).1 i ∧ (q a).2 i < (y.1 a).hi i) (b : ι) (i : Fin n) :
    (y.1 b).lo i < (T.hull q b).1 i ∧ (T.hull q b).2 i < (y.1 b).hi i := by
  have hle : ∀ {a}, T.Above b a → y.1 a ≤ y.1 b := fun h => by
    induction h with
    | refl => exact le_rfl
    | tail _ hc ih => exact ih.trans (y.2.le _ _ hc)
  rw [fst_hull_apply, snd_hull_apply, Finset.lt_inf'_iff, Finset.sup'_lt_iff]
  exact ⟨fun a ha => (hle (T.mem_below.1 ha) i).1.trans_lt (hq a i).1,
    fun a ha => (hq a i).2.trans_le (hle (T.mem_below.1 ha) i).2⟩

/-- A nested tuple is its own hull. -/
theorem hull_of_nested {q : ι → (Fin n → ℝ) × (Fin n → ℝ)}
    (h : ∀ a b, T.parent a = some b → (q b).1 ≤ (q a).1 ∧ (q a).2 ≤ (q b).2) :
    T.hull q = q := by
  have hle : ∀ {a b}, T.Above b a → (q b).1 ≤ (q a).1 ∧ (q a).2 ≤ (q b).2 := fun h' => by
    induction h' with
    | refl => exact ⟨le_rfl, le_rfl⟩
    | tail _ hc ih => exact ⟨(h _ _ hc).1.trans ih.1, ih.2.trans (h _ _ hc).2⟩
  exact funext fun b => Prod.ext
    ((T.fst_hull_le q .refl).antisymm
      (Finset.le_inf' (T.nonempty_below b) _ fun a ha => (hle (T.mem_below.1 ha)).1))
    ((Finset.sup'_le (T.nonempty_below b) _ fun a ha => (hle (T.mem_below.1 ha)).2).antisymm
      (T.le_snd_hull q .refl))

end BoxForest

end FactorizationHomology
