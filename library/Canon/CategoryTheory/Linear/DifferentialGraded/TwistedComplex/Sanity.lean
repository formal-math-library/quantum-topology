import Canon.CategoryTheory.Linear.DifferentialGraded.TwistedComplex

/-!
# Tests for twisted complexes

The objects of `A` are twisted complexes, with the same operations. A twisted complex of two objects
is a closed map of degree one, and the maps to it have the differential of a mapping cone.
-/

section

universe w u

open Quiver

namespace CategoryTheory.TwistedComplex

open GradedLinearQuiver

variable {k : Type w} [CommRing k] {Q : GradedLinearQuiver.{w, u} k} {A : AInfinityCategory Q}

section

variable {n : ℕ} {X : Fin n → Q.Obj} (δ : ∀ i j, i < j → Q.homDeg (X i) (X j) 1) {M : Type*}
  [AddCommMonoid M]

theorem chainSum_of_lt {i j : Fin n} (h : j < i) (φ : Path (X i) (X j) → M) :
    chainSum δ i j φ = 0 := by
  induction j using WellFoundedLT.induction with
  | _ j ih =>
    rw [chainSum, dif_neg h.ne', zero_add]
    refine Finset.sum_eq_zero fun l _ => ?_
    split_ifs with hl
    · exact ih l hl (hl.trans h) _
    · rfl

theorem chainSum_self (i : Fin n) (φ : Path (X i) (X i) → M) : chainSum δ i i φ = φ .nil := by
  rw [chainSum, dif_pos rfl, Finset.sum_eq_zero fun l _ => ?_, add_zero]
  split_ifs with h
  · exact chainSum_of_lt δ h _
  · rfl

end

section Single

variable (A) in
/-- An object of `A` as a twisted complex. -/
def single (X : Q.Obj) : (quiver A).Obj where
  size := 1
  obj _ := X
  δ i j h := absurd h (Subsingleton.elim i j ▸ lt_irrefl i)
  maurerCartan i j := by
    obtain rfl := Subsingleton.elim i j
    exact (chainSum_self _ i _).trans (A.μ_nil X)

variable (A) in
/-- A path of maps of `A` as a path of maps of twisted complexes. -/
def singlePath {X : Q.Obj} : ∀ {Y : Q.Obj}, Path X Y → Path (single A X) (single A Y)
  | _, .nil => .nil
  | _, .cons p e => (singlePath p).cons ⟨e.1, fun _ => e.2.1, fun _ _ => e.2.2⟩

theorem pathSum_single {M : Type*} [AddCommMonoid M] {X Y : Q.Obj} (p : Path X Y)
    (i j : Fin 1) (φ : Path X Y → M) : pathSum (singlePath A p) i j φ = φ p := by
  obtain rfl := Subsingleton.elim i j
  induction p with
  | nil => exact chainSum_self (single A X).δ i φ
  | cons p e ih =>
    refine (Fintype.sum_subsingleton (ι := Fin 1 × Fin 1) _ (i, i)).trans ?_
    exact (ih _).trans (chainSum_self (single A _).δ i _)

/-- On the objects of `A` the operations are those of `A`. -/
theorem category_μ_singlePath {X Y : Q.Obj} (p : Path X Y) :
    (category A).μ (singlePath A p) = fun _ => A.μ p :=
  funext fun i => pathSum_single p i.1 i.2 A.μ

end Single

section Pair

variable {X : Fin 2 → Q.Obj}

theorem chainSum_zero_one (δ : ∀ i j, i < j → Q.homDeg (X i) (X j) 1) {M : Type*}
    [AddCommMonoid M] (φ : Path (X 0) (X 1) → M) :
    chainSum δ 0 1 φ = φ (Path.nil.cons ⟨1, δ 0 1 zero_lt_one⟩) := by
  rw [chainSum, Fin.sum_univ_two, dif_neg zero_ne_one, dif_pos zero_lt_one, dif_neg (lt_irrefl _),
    chainSum_self, zero_add, add_zero]

/-- A twisting element on two objects is a closed map of degree one. -/
theorem maurerCartan_iff (δ : ∀ i j, i < j → Q.homDeg (X i) (X j) 1) :
    (∀ i j, chainSum δ i j A.μ = 0) ↔ A.mu1 _ _ 1 (δ 0 1 zero_lt_one) = 0 := by
  refine ⟨fun h => (chainSum_zero_one δ A.μ).symm.trans (h 0 1), fun h i j => ?_⟩
  obtain hij | rfl | hij := lt_trichotomy i j
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact (chainSum_zero_one δ A.μ).trans h
  · exact (chainSum_self δ i A.μ).trans (A.μ_nil _)
  · exact chainSum_of_lt δ hij A.μ

/-- The twisted complex of a closed map of degree one. -/
def pair (δ : ∀ i j, i < j → Q.homDeg (X i) (X j) 1) (h : A.mu1 _ _ 1 (δ 0 1 zero_lt_one) = 0) :
    (quiver A).Obj :=
  ⟨2, X, δ, (maurerCartan_iff δ).2 h⟩

/-- The differential of the maps from an object `Z` to the twisted complex `δ : X₀ → X₁` is
`(a, b) ↦ (μ(a), μ(b) + μ(a, δ))`. -/
theorem category_μ_pair (δ : ∀ i j, i < j → Q.homDeg (X i) (X j) 1)
    (h : A.mu1 _ _ 1 (δ 0 1 zero_lt_one) = 0) {Z : Q.Obj} {n : ℤ} (a : ∀ i, Q.homDeg Z (X i) n) :
    let a' : single A Z ⟶ pair δ h := ⟨n, fun i => (a i.2).1, fun i _ => (a i.2).2⟩
    (category A).μ (Path.nil.cons a') ((0 : Fin 1), (0 : Fin 2)) = A.mu1 _ _ n (a 0) ∧
      (category A).μ (Path.nil.cons a') ((0 : Fin 1), (1 : Fin 2)) =
        A.mu1 _ _ n (a 1) + A.mu2 ⟨n, a 0⟩ ⟨1, δ 0 1 zero_lt_one⟩ := by
  intro a'
  have H (j : Fin 2) : (category A).μ (Path.nil.cons a') ((0 : Fin 1), j) =
      ∑ l : Fin 2, chainSum δ l j fun c =>
        A.μ ((Path.nil.cons (⟨n, a l⟩ : Z ⟶ X l)).comp c) := by
    let F (l : Fin 1 × Fin 2) : Q.Hom Z (X j) := chainSum (single A Z).δ (0 : Fin 1) l.1 fun q =>
      chainSum δ l.2 j fun c => A.μ ((q.cons (entry a' l)).comp c)
    change ∑ l, F l = _
    rw [Fintype.sum_prod_type, Fintype.sum_subsingleton _ 0]
    exact Finset.sum_congr rfl fun l _ => chainSum_self (single A Z).δ (0 : Fin 1) _
  constructor
  · rw [H, Fin.sum_univ_two, chainSum_self, chainSum_of_lt δ zero_lt_one, add_zero]
    rfl
  · rw [H, Fin.sum_univ_two, chainSum_self, chainSum_zero_one, add_comm]
    rfl

end Pair

end CategoryTheory.TwistedComplex

end
