import Canon.AlgebraicTopology.LoopSpace.Basic

/-!
# An infinite loop space with the indiscrete topology

A set of points inside the infinite cube `[0, 1]^ℕ` is the same as a loop of such sets: its slices at
the values of the first coordinate, of which the first and the last one are empty. With the indiscrete
topology every map into the space of these sets is continuous, so this space is homeomorphic to its own
loop space. It is a sequence of loop spaces on which laws of maps into such sequences can be tested
without any topology.

## Main definitions

* `ComplementaryLemmas.IndiscreteLoops.Space`: the space of sets of points inside `[0, 1]^ℕ`.
* `ComplementaryLemmas.IndiscreteLoops.sequence`: the sequence of loop spaces all of whose terms are this
  space.
-/

open CategoryTheory unitInterval

namespace ComplementaryLemmas.IndiscreteLoops

/-- The point of `[0, 1]^ℕ` with first coordinate `s` and further coordinates `t`. -/
def cons (s : I) (t : ℕ → I) : ℕ → I
  | 0 => s
  | n + 1 => t n

theorem cons_tail (t : ℕ → I) : cons (t 0) (fun n => t (n + 1)) = t :=
  funext fun n => by cases n <;> rfl

/-- The points inside the infinite cube: no coordinate is `0` or `1`. -/
def interior : Set (ℕ → I) :=
  {t | ∀ i, t i ≠ 0 ∧ t i ≠ 1}

theorem cons_mem_interior {s : I} {t : ℕ → I} :
    cons s t ∈ interior ↔ (s ≠ 0 ∧ s ≠ 1) ∧ t ∈ interior :=
  ⟨fun h => ⟨h 0, fun i => h (i + 1)⟩, fun h i => by cases i; exacts [h.1, h.2 _]⟩

/-- The sets of points inside the infinite cube, with the indiscrete topology. -/
def Space : Type :=
  {A : Set (ℕ → I) // A ⊆ interior}

instance : TopologicalSpace Space :=
  ⊤

/-- The empty set, the base point of `Space`. -/
def base : Space :=
  ⟨∅, Set.empty_subset _⟩

/-- The inside of the cube, a point of `Space` other than the base point. -/
def inside : Space :=
  ⟨interior, subset_rfl⟩

theorem inside_ne_base : inside ≠ base := fun h => by
  have h₁ : (fun _ => ⟨1 / 2, by norm_num, by norm_num⟩ : ℕ → I) ∈ inside.1 := fun _ =>
    ⟨fun h => by simpa using congrArg Subtype.val h, fun h => by simpa using congrArg Subtype.val h⟩
  exact Set.notMem_empty _ (h ▸ h₁ : _ ∈ base.1)

/-- Any two maps into `Space` are homotopic. -/
theorem homotopic {X : Type*} [TopologicalSpace X] (f g : C(X, Space)) : f.Homotopic g := by
  classical
  exact ⟨{ toFun := fun p => if p.1 = 0 then f p.2 else g p.2
           continuous_toFun := continuous_top
           map_zero_left := fun x => if_pos rfl
           map_one_left := fun x => if_neg one_ne_zero }⟩

/-- The slices of a set of points of the cube form a loop of such sets. -/
def slices (A : Space) : Path base base where
  toFun s := ⟨{t | cons s t ∈ A.1}, fun _ h => (cons_mem_interior.1 (A.2 h)).2⟩
  continuous_toFun := continuous_top
  source' := Subtype.ext (Set.eq_empty_of_forall_notMem fun _ h =>
    (cons_mem_interior.1 (A.2 h)).1.1 rfl)
  target' := Subtype.ext (Set.eq_empty_of_forall_notMem fun _ h =>
    (cons_mem_interior.1 (A.2 h)).1.2 rfl)

/-- A set of points inside the cube is the same as a loop of such sets, by its slices. -/
def slicesHomeomorph : Space ≃ₜ Path base base where
  toFun := slices
  invFun γ := ⟨{t | (fun n => t (n + 1)) ∈ (γ (t 0)).1}, fun t h i => by
    cases i with
    | succ i => exact (γ (t 0)).2 h i
    | zero =>
      constructor <;> intro h₀ <;> simp only [Set.mem_ofPred_eq, h₀, Path.source, Path.target] at h <;>
        exact h⟩
  left_inv A := Subtype.ext (Set.ext fun t => iff_of_eq (congrArg (· ∈ A.1) (cons_tail t)))
  right_inv γ := Path.ext (funext fun s => rfl)
  continuous_toFun := Path.continuous_uncurry_iff.1 continuous_top
  continuous_invFun := continuous_top

/-- The sequence of loop spaces all of whose terms are the indiscrete space of sets of points inside
the infinite cube. -/
def sequence (n : ℕ∞) : PointedTopCat.LoopSequence.{0} n where
  obj _ := PointedTopCat.of Space base
  iso _ _ := Under.isoMk (TopCat.isoOfHomeo slicesHomeomorph) (by
    ext ⟨⟩
    exact Path.ext (funext fun _ => rfl))

end ComplementaryLemmas.IndiscreteLoops
