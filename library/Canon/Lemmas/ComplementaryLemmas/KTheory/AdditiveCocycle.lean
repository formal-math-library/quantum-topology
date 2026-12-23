/-
Additive functions on permutative categories give cocycles on the second level of K-theory.
-/
import Canon.AlgebraicTopology.Spectrum.Symmetric.Permutative
import Canon.Lemmas.SSet.Cochain

/-!
# Additive functions give cocycles

A function on the objects of a permutative category that is constant on isomorphism classes and
additive for the sum gives a 2-cocycle on the second level of its K-theory spectrum.

## Main results

All names are in `ComplementaryLemmas.AdditiveCocycle`.

* `IsAdditive t`: the functions considered.
* `cochain t`: the cochain; `coboundary_cochain`: it is a cocycle; `cochain_map_eq_zero`: it
  vanishes on degenerate triangles.
-/

open CategoryTheory MonoidalCategory PermutativeCategory Simplicial Opposite SSet.SymmetricSpectrum

noncomputable section

namespace ComplementaryLemmas.AdditiveCocycle

variable {C : Type} [SmallCategory C] [MonoidalCategory C] [SymmetricCategory C]
  {A : Type} [AddCommGroup A]

/-- An additive function on the objects, constant on connected objects. -/
structure IsAdditive (t : C → A) : Prop where
  /-- Objects joined by a morphism have the same value. -/
  of_hom {X Y : C} (f : X ⟶ Y) : t X = t Y
  /-- The value of a sum is the sum of the values. -/
  tensor (X Y : C) : t (X ⊗ Y) = t X + t Y

namespace IsAdditive

variable {t : C → A} (ht : IsAdditive t)

include ht

omit [SymmetricCategory C] in
/-- The unit has the value zero. -/
theorem unit : t (𝟙_ C) = 0 := by
  have h := ht.of_hom (λ_ (𝟙_ C)).hom
  rw [ht.tensor] at h
  exact left_eq_add.1 h.symm

/-- The value of a sum diagram at a disjoint union. -/
theorem union {B : FinBasedSet} (X : SumDiagram C B) {S T : Index B} (h : Disjoint S.1 T.1) :
    t (X.X (S.union T)) = t (X.X S) + t (X.X T) :=
  (ht.of_hom (X.ρ S T h).hom).symm.trans (ht.tensor _ _)

/-- The value of a sum diagram at the empty set. -/
theorem empty {B : FinBasedSet} (X : SumDiagram C B) {S : Index B} (h : S.1 = ∅) :
    t (X.X S) = 0 := by
  obtain rfl : S = .empty := Subtype.ext h
  rw [X.X_empty, ht.unit]

end IsAdditive

section Steps

variable {k : ℕ}

/-- The simplices of the sphere of dimension two whose first coordinate takes different values at
`i` and `j` and whose second coordinate takes different values at `l` and `m`. -/
def steps (i j l m : Fin (k + 1)) : Index ((sphereFinBased 2).obj (op ⦋k⦌)) :=
  ⟨{z | ∃ v : SSet.OpenCube.{0} 2 (op ⦋k⦌), z = some v ∧
    v.1 0 i ≠ v.1 0 j ∧ v.1 1 l ≠ v.1 1 m}, by
    rintro ⟨v, h, -⟩
    cases h⟩

/-- A simplex of the interval that takes two values is not on the boundary. -/
theorem cubeInterior_of_ne {t : (Δ[1] : SSet.{0}) _⦋k⦌} {i j : Fin (k + 1)} (h : t i ≠ t j) :
    SSet.CubeInterior (op ⦋k⦌) t := by
  refine not_not.2 fun a => ?_
  change ∃ l, t l = a
  by_cases hi : t i = a
  · exact ⟨i, hi⟩
  · exact ⟨j, by omega⟩

/-- Simplicial maps move the steps of the coordinates. -/
theorem steps_pre {k' : ℕ} (θ : ⦋k'⦌ ⟶ ⦋k⦌) (i j l m : Fin (k' + 1)) :
    (steps i j l m).pre ((sphereFinBased 2).map θ.op) = steps (θ i) (θ j) (θ l) (θ m) := by
  refine Subtype.ext (Set.ext fun z => ?_)
  change (∃ v : SSet.OpenCube.{0} 2 (op ⦋k'⦌), (SSet.sphereLevel.{0} 2).map θ.op z = some v ∧
    v.1 0 i ≠ v.1 0 j ∧ v.1 1 l ≠ v.1 1 m) ↔ ∃ v : SSet.OpenCube.{0} 2 (op ⦋k⦌), z = some v ∧
      v.1 0 (θ i) ≠ v.1 0 (θ j) ∧ v.1 1 (θ l) ≠ v.1 1 (θ m)
  constructor
  · rintro ⟨v, hv, h⟩
    obtain none | w := z
    · cases hv
    · refine ⟨w, rfl, ?_⟩
      change SSet.OpenCube.normalize (fun i => (Δ[1] : SSet.{0}).map θ.op (w.1 i)) = some v at hv
      by_cases hw : ∀ i, SSet.CubeInterior (op ⦋k'⦌) ((Δ[1] : SSet.{0}).map θ.op (w.1 i))
      · obtain rfl := Option.some.inj ((dif_pos hw).symm.trans hv)
        exact h
      · cases (dif_neg hw).symm.trans hv
  · rintro ⟨w, rfl, h0, h1⟩
    have hw : ∀ i, SSet.CubeInterior (op ⦋k'⦌) ((Δ[1] : SSet.{0}).map θ.op (w.1 i)) := fun i => by
      fin_cases i
      · exact cubeInterior_of_ne (i := i) (j := j) h0
      · exact cubeInterior_of_ne (i := l) (j := m) h1
    exact ⟨⟨_, hw⟩, dif_pos hw, h0, h1⟩

/-- Steps of the first coordinate are steps of one of two parts. -/
theorem steps_union_left {i j l : Fin (k + 1)} (hij : i ≤ j) (hjl : j ≤ l) (m m' : Fin (k + 1)) :
    steps i l m m' = (steps i j m m').union (steps j l m m') ∧
      Disjoint (steps i j m m').1 (steps j l m m').1 := by
  have key : ∀ t : (Δ[1] : SSet.{0}) _⦋k⦌, (t i : ℕ) ≤ t j ∧ (t j : ℕ) ≤ t l ∧ (t l : ℕ) ≤ 1 :=
    fun t => ⟨SSet.stdSimplex.monotone_apply t hij, SSet.stdSimplex.monotone_apply t hjl,
      Nat.le_of_lt_succ (t l).2⟩
  refine ⟨Subtype.ext (Set.ext fun z => ⟨?_, ?_⟩), Set.disjoint_left.2 ?_⟩
  · rintro ⟨v, rfl, h0, h1⟩
    by_cases h : v.1 0 i = v.1 0 j
    · exact .inr ⟨v, rfl, fun h' => h0 (h.trans h'), h1⟩
    · exact .inl ⟨v, rfl, h, h1⟩
  · rintro (⟨v, rfl, h0, h1⟩ | ⟨v, rfl, h0, h1⟩)
    · exact ⟨v, rfl, fun h => h0 (by have := key (v.1 0); omega), h1⟩
    · exact ⟨v, rfl, fun h => h0 (by have := key (v.1 0); omega), h1⟩
  · rintro z ⟨v, rfl, h0, h1⟩ ⟨w, hw, h0', h1'⟩
    obtain rfl := Option.some.inj hw
    have := key (v.1 0)
    omega

/-- Steps of the second coordinate are steps of one of two parts. -/
theorem steps_union_right {i j l : Fin (k + 1)} (hij : i ≤ j) (hjl : j ≤ l) (m m' : Fin (k + 1)) :
    steps m m' i l = (steps m m' i j).union (steps m m' j l) ∧
      Disjoint (steps m m' i j).1 (steps m m' j l).1 := by
  have key : ∀ t : (Δ[1] : SSet.{0}) _⦋k⦌, (t i : ℕ) ≤ t j ∧ (t j : ℕ) ≤ t l ∧ (t l : ℕ) ≤ 1 :=
    fun t => ⟨SSet.stdSimplex.monotone_apply t hij, SSet.stdSimplex.monotone_apply t hjl,
      Nat.le_of_lt_succ (t l).2⟩
  refine ⟨Subtype.ext (Set.ext fun z => ⟨?_, ?_⟩), Set.disjoint_left.2 ?_⟩
  · rintro ⟨v, rfl, h1, h0⟩
    by_cases h : v.1 1 i = v.1 1 j
    · exact .inr ⟨v, rfl, h1, fun h' => h0 (h.trans h')⟩
    · exact .inl ⟨v, rfl, h1, h⟩
  · rintro (⟨v, rfl, h1, h0⟩ | ⟨v, rfl, h1, h0⟩)
    · exact ⟨v, rfl, h1, fun h => h0 (by have := key (v.1 1); omega)⟩
    · exact ⟨v, rfl, h1, fun h => h0 (by have := key (v.1 1); omega)⟩
  · rintro z ⟨v, rfl, h1, h0⟩ ⟨w, hw, h1', h0'⟩
    obtain rfl := Option.some.inj hw
    have := key (v.1 1)
    omega

end Steps

section Cochain

variable [PermutativeCategory C] {t : C → A}

variable (t) in
/-- The value of a function on objects at a simplex of a level of the K-theory spectrum and a set of
simplices of the sphere. -/
def value {n k : ℕ} (x : (kTheoryLevel C n) _⦋k⦌) (S : Index ((sphereFinBased n).obj (op ⦋k⦌))) :
    A :=
  t ((show ComposableArrows (SumDiagram C ((sphereFinBased n).obj (op ⦋k⦌))) k from x).obj 0 |>.X S)

variable (ht : IsAdditive t)

include ht

/-- The value at the image under a simplicial map. -/
theorem value_map {n k k' : ℕ} (θ : ⦋k'⦌ ⟶ ⦋k⦌) (x : (kTheoryLevel C n) _⦋k⦌)
    (S : Index ((sphereFinBased n).obj (op ⦋k'⦌))) :
    value t ((kTheoryLevel C n).map θ.op x) S =
      value t x (S.pre ((sphereFinBased n).map θ.op)) := by
  let y : ComposableArrows (SumDiagram C ((sphereFinBased n).obj (op ⦋k⦌))) k := x
  exact (ht.of_hom (SumDiagram.Hom.f (y.map (homOfLE (Fin.zero_le (θ 0))))
    (S.pre ((sphereFinBased n).map θ.op)))).symm

variable (t) in
omit ht in
/-- **The cochain of an additive function**: its value at the triangles of the sphere whose first
coordinate jumps first. -/
def cochain (x : (kTheoryLevel C 2) _⦋2⦌) : A :=
  value t x (steps 0 1 1 2)

/-- The cochain at the image under a simplicial map. -/
theorem cochain_map {k : ℕ} (θ : ⦋2⦌ ⟶ ⦋k⦌) (x : (kTheoryLevel C 2) _⦋k⦌) :
    cochain t ((kTheoryLevel C 2).map θ.op x) = value t x (steps (θ 0) (θ 1) (θ 1) (θ 2)) := by
  rw [cochain, value_map ht, steps_pre]

/-- The cochain of an additive function vanishes on degenerate triangles. -/
theorem cochain_map_eq_zero (θ : ⦋2⦌ ⟶ ⦋1⦌) (x : (kTheoryLevel C 2) _⦋1⦌) :
    cochain t ((kTheoryLevel C 2).map θ.op x) = 0 := by
  rw [cochain_map ht]
  refine ht.empty _ (Set.eq_empty_of_forall_notMem ?_)
  rintro z ⟨v, -, h0, h1⟩
  have key : ∀ a b c : Fin 2, a ≤ b → b ≤ c → a ≠ b → b ≠ c → False := by decide
  exact key (θ 0) (θ 1) (θ 2) (θ.toOrderHom.monotone (by decide))
    (θ.toOrderHom.monotone (by decide)) (fun h => h0 (congrArg _ h)) fun h => h1 (congrArg _ h)

/-- The value at a union. -/
theorem value_union {n k : ℕ} (x : (kTheoryLevel C n) _⦋k⦌)
    {S T : Index ((sphereFinBased n).obj (op ⦋k⦌))} (h : Disjoint S.1 T.1) :
    value t x (S.union T) = value t x S + value t x T :=
  ht.union _ h

/-- **The cochain of an additive function is a cocycle**. -/
theorem coboundary_cochain : SSet.coboundary (cochain t) = 0 := by
  funext x
  have h (j : Fin 4) : cochain t ((kTheoryLevel C 2).δ j x) =
      value t x (steps (j.succAbove 0) (j.succAbove 1) (j.succAbove 1) (j.succAbove 2)) :=
    cochain_map ht (SimplexCategory.δ j) x
  have h1 := steps_union_left (i := (0 : Fin 4)) (j := 1) (l := 2) (by decide) (by decide) 2 3
  have h2 := steps_union_right (i := (1 : Fin 4)) (j := 2) (l := 3) (by decide) (by decide) 0 1
  change ∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) • cochain t ((kTheoryLevel C 2).δ j x) = 0
  rw [Fin.sum_univ_four, h, h, h, h]
  change (-1 : ℤ) ^ 0 • value t x (steps 1 2 2 3) + (-1 : ℤ) ^ 1 • value t x (steps 0 2 2 3) +
    (-1 : ℤ) ^ 2 • value t x (steps 0 1 1 3) + (-1 : ℤ) ^ 3 • value t x (steps 0 1 1 2) = 0
  rw [h1.1, h2.1, value_union ht x h1.2, value_union ht x h2.2]
  simp only [pow_zero, one_smul, pow_one, neg_smul, even_two, Even.neg_pow, one_pow]
  rw [show (-1 : ℤ) ^ 3 = -1 by norm_num, neg_smul, one_smul]
  abel

end Cochain

end ComplementaryLemmas.AdditiveCocycle
