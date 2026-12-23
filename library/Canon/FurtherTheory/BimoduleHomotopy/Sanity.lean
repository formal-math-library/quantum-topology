/-
Tests of homotopy equivalence of type DA bimodules.
-/
import Canon.FurtherTheory.BimoduleHomotopy
import Canon.Lemmas.BorderedKnot.Invariance.Identity
import Canon.Lemmas.FurtherTheory.BorderedKnot.ExteriorMorphisms
import Canon.Lemmas.FurtherTheory.BorderedKnot.MinimumEquivalence
import Canon.Lemmas.FurtherTheory.BorderedKnot.MorphismComplex
import Canon.Lemmas.FurtherTheory.BorderedKnot.OneInputMorphisms
import Canon.Lemmas.FurtherTheory.BorderedKnot.SilentMorphisms
import Mathlib.Tactic.FinCases

/-!
# Tests of homotopy equivalence of type DA bimodules

* Over the exterior algebra of one upward point: two generators joined by an arrow are equivalent to
  none; an action of the exterior generator by an arrow into a boundary can be removed, by a
  morphism that reads an input; one generator is equivalent to another exactly if the two gradings
  agree, and never to none; without differentials no operation can be removed.
* Homotopy equivalence is an equivalence relation, cancelling pairs of generators joined by an arrow
  gives an equivalent bimodule, box tensor products respect equivalence, and the two models of a
  minimum are equivalent.
* Morphisms form a complex, composition is a chain map with the identity as neutral element, and
  degrees add up.
* Multiplication by the number of exterior generators is an endomorphism of the identity bimodule
  whose differential is the differential of the algebra.
* Type D structures are the bimodules whose incoming line has no points, and the equivalence of these
  is the homotopy equivalence of type D structures.
-/

namespace FurtherTheory

namespace BimoduleHomotopySanity

open BorderedKnot SliceAlgebra DAOperations ExteriorModules

/-! ### Modules over an exterior algebra -/

/-- Generators with the gradings `M` and `A` over a line with one upward point and no occupied
interval, whose algebra is the exterior algebra in one generator `C`.  The matrices `d`, `c` and `t`
hold the coefficients of the operations without input, with the input `C`, and with `C` twice. -/
noncomputable def exterior {n : ℕ} (M : Fin n → ℤ) (A : Fin n → ℚ)
    (d c t : Matrix (Fin n) (Fin n) (ZMod 2)) : DAOperations 0 0 ∅ 1 0 {1} where
  Gen := Fin n
  fintype := inferInstance
  left _ := ⟨∅, by decide⟩
  right _ := ⟨∅, by decide⟩
  maslov := M
  alexander := A
  op x as y := (match as.map fun a : PureElement 1 0 {1} => decide (1 ∈ a.gens) with
    | [] => d
    | [false] => 1
    | [true] => c
    | [true, true] => t
    | _ => 0) x y • 1

theorem exterior_eq {n : ℕ} (M : Fin n → ℤ) (A : Fin n → ℚ)
    (d c t : Matrix (Fin n) (Fin n) (ZMod 2)) : exterior M A d c t = module M A (ops d c t) := rfl

/-- Two generators joined by an arrow are equivalent to no generator at all. -/
theorem pair_equivalent_none :
    DAHomotopyEquivalent (exterior ![0, -1] ![0, 0] !![0, 1; 0, 0] 0 0)
      (exterior ![] ![] 0 0 0) := by
  refine homotopyEquivalent_of_powers
    (isDABimodule_ops ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) (by decide))
    (isDABimodule_ops ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) (by decide))
    0 0 0 0 !![0, 0; 1, 0] 0 ?_ ?_ ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide)
  all_goals intro x y; fin_cases x <;> fin_cases y <;> simp

/-- The action of `C` by an arrow into a boundary can be removed, although no map without input
does so: the three generators are equivalent to the first. -/
theorem action_on_boundary :
    DAHomotopyEquivalent
      (exterior ![0, 0, -1] ![0, -1, -1] !![0, 0, 0; 0, 0, 1; 0, 0, 0]
        !![0, 0, 1; 0, 0, 0; 0, 0, 0] 0)
      (exterior ![0] ![0] 0 0 0) := by
  refine homotopyEquivalent_of_powers
    (isDABimodule_ops ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) (by decide))
    (isDABimodule_ops ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) (by decide))
    !![1; 0; 0] 0 !![1, 0, 0] !![0, 1, 0] !![0, 0, 0; 0, 0, 0; 0, 1, 0] 0 ?_ ?_ ?_ ?_ ?_ ?_
    (by decide) (by decide) (by decide) (by decide)
  all_goals intro x y; fin_cases x <;> fin_cases y <;> simp

/-- One generator is equivalent to another exactly if the gradings agree. -/
theorem one_generator_iff (M M' : ℤ) (A A' : ℚ) :
    DAHomotopyEquivalent (exterior ![M] ![A] 0 0 0) (exterior ![M'] ![A'] 0 0 0) ↔
      M = M' ∧ A = A' := by
  constructor
  · intro h
    obtain ⟨P, Q, hPQ, -, hg, -⟩ := exists_inverse (F := ops 0 0 0) (F' := ops 0 0 0) rfl rfl h
    have h1 : P [] 0 0 ≠ 0 := fun h0 => by
      have := congrFun (congrFun hPQ 0) 0
      simp [Matrix.mul_apply, h0] at this
    exact ⟨(hg 0 0 h1).1.symm, (hg 0 0 h1).2.symm⟩
  · rintro ⟨rfl, rfl⟩
    refine .refl (isDABimodule_ops ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals simp

/-- A generator is not equivalent to none, nor none to one, although the maps from none to one and
back are inverse on one side. -/
theorem one_generator_not_none (M : ℤ) (A : ℚ) :
    ¬ DAHomotopyEquivalent (exterior ![M] ![A] 0 0 0) (exterior ![] ![] 0 0 0) ∧
      ¬ DAHomotopyEquivalent (exterior ![] ![] 0 0 0) (exterior ![M] ![A] 0 0 0) := by
  have h : ¬ DAHomotopyEquivalent (exterior ![M] ![A] 0 0 0) (exterior ![] ![] 0 0 0) := fun h => by
    obtain ⟨P, Q, hPQ, -⟩ := exists_inverse (F := ops 0 0 0) (F' := ops 0 0 0) rfl rfl h
    have := congrFun (congrFun hPQ 0) 0
    simp [Matrix.mul_apply] at this
  exact ⟨h, fun h' => h h'.symm⟩

/-- Without differentials, operations with inputs cannot be removed. -/
theorem eq_zero_of_equivalent {n : ℕ} {M : Fin n → ℤ} {A : Fin n → ℚ}
    {c t : Matrix (Fin n) (Fin n) (ZMod 2)}
    (h : DAHomotopyEquivalent (exterior M A 0 c t) (exterior M A 0 0 0)) : c = 0 ∧ t = 0 := by
  obtain ⟨P, Q, hPQ, -, -, hP⟩ := exists_inverse (F := ops 0 c t) (F' := ops 0 0 0) rfl rfl h
  have hc : c * P [] = 0 := by
    have := congrFun hP [true]
    simpa [contract, conv, ops, Finset.sum_range_succ] using this
  have hc0 : c = 0 := by rw [← mul_one c, ← hPQ, ← mul_assoc, hc, zero_mul]
  have ht : t * P [] = 0 := by
    have := congrFun hP [true, true]
    simpa [contract, conv, ops, Finset.sum_range_succ, hc0] using this
  exact ⟨hc0, by rw [← mul_one t, ← hPQ, ← mul_assoc, ht, zero_mul]⟩

/-- So an arrow that reads one input makes a difference. -/
theorem one_input_not_equivalent :
    (exterior ![0, -1] ![0, -1] 0 !![0, 1; 0, 0] 0).IsDABimodule ∧
      (exterior ![0, -1] ![0, -1] 0 0 0).IsDABimodule ∧
      ¬ DAHomotopyEquivalent (exterior ![0, -1] ![0, -1] 0 !![0, 1; 0, 0] 0)
        (exterior ![0, -1] ![0, -1] 0 0 0) := by
  refine ⟨isDABimodule_ops ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) (by decide),
    isDABimodule_ops ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) (by decide),
    fun h => absurd (eq_zero_of_equivalent h).1 (by decide)⟩
  all_goals intro x y; fin_cases x <;> fin_cases y <;> simp

/-- So does an arrow that reads two inputs. -/
theorem two_inputs_not_equivalent :
    (exterior ![0, -1] ![0, -2] 0 0 !![0, 1; 0, 0]).IsDABimodule ∧
      (exterior ![0, -1] ![0, -2] 0 0 0).IsDABimodule ∧
      ¬ DAHomotopyEquivalent (exterior ![0, -1] ![0, -2] 0 0 !![0, 1; 0, 0])
        (exterior ![0, -1] ![0, -2] 0 0 0) := by
  refine ⟨isDABimodule_ops ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) (by decide),
    isDABimodule_ops ?_ ?_ ?_ (by decide) (by decide) (by decide) (by decide) (by decide),
    fun h => absurd (eq_zero_of_equivalent h).2 (by decide)⟩
  all_goals intro x y; fin_cases x <;> fin_cases y <;> simp

/-! ### The identity bimodule -/

section Identity

variable {m k : ℕ} {S : Finset ℕ}

open Classical in
/-- The maps that read one input `a` between its two states and return `g a`. -/
noncomputable def returning (g : PureElement m k S → SliceAlgebra m k S) (x : IdemState m k)
    (as : List (PureElement m k S)) (y : IdemState m k) : SliceAlgebra m k S :=
  match as with
  | [a] => if a.left = x ∧ a.right = y then g a else 0
  | _ => 0

/-- The identity bimodule: one generator for each state, and the one input is returned. -/
noncomputable def identity (m k : ℕ) (S : Finset ℕ) : DAOperations m k S m k S where
  Gen := IdemState m k
  fintype := inferInstance
  left x := x
  right x := x
  maslov _ := 0
  alexander _ := 0
  op := returning basisElem

/-- It is a type DA bimodule. -/
theorem identity_isDABimodule : (identity m k S).IsDABimodule := straight_isDABimodule

/-- The identity bimodule is equivalent to itself.  **Multiplication by the number of exterior
generators** is one of its endomorphisms, and the differential of this is the differential of the
algebra. -/
theorem differential_counting (m k : ℕ) (S : Finset ℕ) :
    DAHomotopyEquivalent (identity m k S) (identity m k S) ∧
      DAMaps.differential (X := identity m k S) (Y := identity m k S)
        (returning fun a => a.gens.card • basisElem a) =
          returning fun a => SliceAlgebra.differential (basisElem a) :=
  ⟨.refl identity_isDABimodule, FurtherTheory.differential_counting⟩

end Identity

/-! ### Morphisms over all slice algebras -/

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} {X Y Z : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

/-- Every bimodule is equivalent to itself, by the identity, which is neutral for the composition of
graded morphisms. -/
theorem equivalent_refl :
    (∀ X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁, X.IsDABimodule → DAHomotopyEquivalent X X) ∧
      ∀ (X Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (d : ℤ) (f : DAMaps X Y), f.IsMorphism d →
        (DAMaps.id X).comp f = f ∧ f.comp (DAMaps.id Y) = f :=
  ⟨fun _ => .refl, fun _ _ _ _ hf => ⟨DAMaps.id_comp fun x as y b hb => (hf x as y b hb).1.1,
    DAMaps.comp_id fun x as y b hb => (hf x as y b hb).1.2⟩⟩

/-- Equivalence is symmetric. -/
theorem equivalent_symm (h : DAHomotopyEquivalent X Y) : DAHomotopyEquivalent Y X := h.symm

/-- Equivalence is transitive: the differential is a derivation for composition, and degrees add
up. -/
theorem equivalent_trans (h : DAHomotopyEquivalent X Y) (h' : DAHomotopyEquivalent Y Z) :
    DAHomotopyEquivalent X Z ∧ ∀ (f : DAMaps X Y) (g : DAMaps Y Z),
      (f.comp g).differential = f.differential.comp g + f.comp g.differential ∧
        ∀ d e : ℤ, f.IsMorphism d → g.IsMorphism e → (f.comp g).IsMorphism (d + e) :=
  ⟨h.trans h', fun f g => ⟨DAMaps.differential_comp f g, fun _ _ hf hg => hf.comp hg⟩⟩

/-- **Cancelling pairs of generators that are joined by an arrow with coefficient one** gives an
equivalent bimodule. -/
theorem cancel_equivalent {Pair : X.Gen → X.Gen → Prop} (hP : X.IsCancellable Pair)
    (hX : X.IsDABimodule) : DAHomotopyEquivalent (X.cancel Pair) X :=
  .cancel hP hX

/-- The box tensor product with a bimodule whose arcs run through respects equivalence. -/
theorem box_equivalent {m₃ k₃ : ℕ} {S₃ : Finset ℕ} {X Y : DAOperations m₃ k₃ S₃ m₂ k₂ S₂}
    {P : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} (h : DAHomotopyEquivalent X Y) (hP : P.IsDABimodule)
    {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} (hA : P.IsAdapted W) (hW : RunsThrough m₂ m₁ W) :
    DAHomotopyEquivalent (X.box P) (Y.box P) :=
  h.box hP hA.1 hW

/-- **The two models of a minimum** are equivalent: the one on its partial Kauffman states, and the
iterated box tensor product with crossings. -/
theorem minimum_equivalent {m k c : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 m) (hc : 1 ≤ c)
    (hm : c + 1 ≤ m) (hone : c ∈ S ↔ c + 1 ∉ S) :
    DAHomotopyEquivalent (reducedMinimumOver m k (minimumPoints c S) c S) (minimum m k c S) :=
  minimum_homotopyEquivalent c hc hm S hS hone

/-- Both sides of an equivalence satisfy the laws of a type DA bimodule.  Their operations are graded
like morphisms of degree minus one, and the differential of morphisms squares to zero. -/
theorem isDABimodule_of_equivalent (h : DAHomotopyEquivalent X Y) :
    (X.IsDABimodule ∧ Y.IsDABimodule) ∧ DAMaps.IsMorphism (X := X) (Y := X) (-1) X.op ∧
      ∀ f : DAMaps X Y, f.differential.differential = 0 :=
  ⟨⟨h.1, h.2.1⟩, isMorphism_op h.1, DAMaps.differential_differential h.1 h.2.1⟩

/-! ### Type D structures -/

section TypeD

variable {m k : ℕ} {S : Finset ℕ} {X Y : DAOperations m k S 0 0 ∅}

/-- The differential of a morphism of type D structures, which is a matrix over the algebra. -/
noncomputable def typeDDifferential (f : Matrix X.Gen Y.Gen (SliceAlgebra m k S)) :
    Matrix X.Gen Y.Gen (SliceAlgebra m k S) :=
  f.map SliceAlgebra.differential +
    (Matrix.of (fun x z => X.op x [] z) * f + f * Matrix.of fun z y => Y.op z [] y)

/-- The matrix respects the idempotents and the Alexander grading, and has Maslov degree `d`. -/
def IsTypeDMorphism (d : ℤ) (f : Matrix X.Gen Y.Gen (SliceAlgebra m k S)) : Prop :=
  ∀ x y b, coeff (f x y) b ≠ 0 → (b.left = X.left x ∧ b.right = Y.left y) ∧
    b.maslov + Y.maslov y = X.maslov x + d ∧ b.alexander + Y.alexander y = X.alexander x

open Classical in
/-- **Type D structures** are the bimodules whose incoming line has no points, and their equivalence
is homotopy equivalence of type D structures. -/
theorem typeD_iff (hX : X.IsDABimodule) (hY : Y.IsDABimodule) :
    DAHomotopyEquivalent X Y ↔ ∃ (f : Matrix X.Gen Y.Gen (SliceAlgebra m k S))
      (g : Matrix Y.Gen X.Gen (SliceAlgebra m k S)) (h : Matrix X.Gen X.Gen (SliceAlgebra m k S))
      (h' : Matrix Y.Gen Y.Gen (SliceAlgebra m k S)),
      (IsTypeDMorphism 0 f ∧ typeDDifferential f = 0) ∧
      (IsTypeDMorphism 0 g ∧ typeDDifferential g = 0) ∧
      (IsTypeDMorphism 1 h ∧ typeDDifferential h =
        f * g - Matrix.diagonal fun x => basisElem (PureElement.idem (X.left x))) ∧
      IsTypeDMorphism 1 h' ∧ typeDDifferential h' =
        g * f - Matrix.diagonal fun y => basisElem (PureElement.idem (Y.left y)) := by
  have hm : ∀ {X Y : DAOperations m k S 0 0 ∅} {d : ℤ} {f : DAMaps X Y}, f.IsMorphism d →
      IsTypeDMorphism d (Matrix.of fun x y => f x [] y) := fun hf x y b hb => by
    obtain ⟨h1, -, h2, h3⟩ := hf x [] y b hb
    exact ⟨h1, by simpa using h2, by simpa using h3⟩
  have hd : ∀ {X Y : DAOperations m k S 0 0 ∅} (f : DAMaps X Y),
      typeDDifferential (Matrix.of fun x y => f x [] y) = Matrix.of fun x y => f.differential x [] y :=
    fun f => Matrix.ext fun x y => (f.differential_nil x y).symm
  have hc : ∀ {X Y : DAOperations m k S 0 0 ∅} {f : DAMaps X Y} {g : DAMaps Y X} {h : DAMaps X X},
      f.comp g - DAMaps.id X = h.differential → typeDDifferential (Matrix.of fun x y => h x [] y) =
        (Matrix.of fun x y => f x [] y) * (Matrix.of fun x y => g x [] y) -
          Matrix.diagonal fun x => basisElem (PureElement.idem (X.left x)) := fun {X Y f g h} e => by
    rw [hd, ← e]
    exact Matrix.ext fun x y => congrArg₂ (· - ·) (DAMaps.comp_nil f g x y)
      (congrFun (congrFun (congrFun (DAMaps.silent_diagonal (X := X)) x) []) y).symm
  have hs : ∀ {X Y : DAOperations m k S 0 0 ∅} {d : ℤ}
      {f : Matrix X.Gen Y.Gen (SliceAlgebra m k S)}, IsTypeDMorphism d f →
        (DAMaps.silent f).IsMorphism d := fun {X Y d f} hf x as y b hb => by
    match as, hb with
    | [], hb =>
      obtain ⟨h1, h2, h3⟩ := hf x y b hb
      exact ⟨h1, EmptyLine.state_eq _ _, by simpa using h2, by simpa using h3⟩
    | _ :: _, hb => exact absurd rfl hb
  constructor
  · rintro ⟨-, -, f, g, h, h', ⟨hf, df⟩, ⟨hg, dg⟩, ⟨hh, e⟩, hh', e'⟩
    exact ⟨_, _, _, _, ⟨hm hf, (hd f).trans (by rw [df]; rfl)⟩,
      ⟨hm hg, (hd g).trans (by rw [dg]; rfl)⟩, ⟨hm hh, hc e⟩, hm hh', hc e'⟩
  · rintro ⟨f, g, h, h', ⟨hf, df⟩, ⟨hg, dg⟩, ⟨hh, e⟩, hh', e'⟩
    refine ⟨hX, hY, DAMaps.silent f, DAMaps.silent g, DAMaps.silent h, DAMaps.silent h',
      ⟨hs hf, ?_⟩, ⟨hs hg, ?_⟩, ⟨hs hh, ?_⟩, hs hh', ?_⟩
    · exact (DAMaps.differential_silent hX hY (hs hf)).trans ((congrArg _ df).trans
        DAMaps.silent_zero)
    · exact (DAMaps.differential_silent hY hX (hs hg)).trans ((congrArg _ dg).trans
        DAMaps.silent_zero)
    · rw [DAMaps.silent_comp, ← DAMaps.silent_diagonal, ← DAMaps.silent_sub, ← e]
      exact (DAMaps.differential_silent hX hX (hs hh)).symm
    · rw [DAMaps.silent_comp, ← DAMaps.silent_diagonal, ← DAMaps.silent_sub, ← e']
      exact (DAMaps.differential_silent hY hY (hs hh')).symm

end TypeD

end BimoduleHomotopySanity

end FurtherTheory
