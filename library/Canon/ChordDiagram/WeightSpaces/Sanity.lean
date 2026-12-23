import Canon.ChordDiagram.WeightSpaces
import Canon.ChordDiagram.WeightSystemRelations.Sanity
import Canon.ChordDiagram.WeightSystem.Sanity
import Canon.ChordDiagram.WeightFunctional.Sanity
import Canon.ChordDiagram.Space.Sanity
import Canon.Lemmas.ChordDiagram.ChainWeight
import Canon.Lemmas.ChordDiagram.CrossWeight
import Canon.Lemmas.ChordDiagram.FramedFunctional
import Canon.Lemmas.ChordDiagram.OrderCount
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Tests for the weight systems of degree `n`, their spaces, and the weight system `I_n`

The weight systems of degree `n` in the sense of Bar-Natan are the unframed weight systems of
order `n`; they are the functions that vanish on the diagrams with an isolated chord and satisfy
`W S - W E = -W W' + W N` for every four diagrams that differ by the place of one foot of a chord
next to the two feet of another chord. In degree zero every function is one, in degree one only
zero, in degree two those that vanish on the diagram with two parallel chords, and in degree
three they are given by one value; the dimensions over the rationals are `1, 0, 1, 1`, and
`1, 1, 2, 3` for the framed weight systems. The function that is one on the diagram of two
crossing chords is an example, and the constant one in degree one and the function that is one
on three pairwise crossing chords are not weight systems, each for the lack of one of the two
properties.

The space `W_n` is cut out of `W_n^fr` by the one-term relations and is sent onto the module of
unframed weight systems by the inclusion of `W_n^fr` into the module of all functions.

The function `I_n` has the values one and zero according to the number of chords, satisfies the
four-term relations, restricts to a weight system of order `n`, which is unframed only for
`n = 0`, and the functions `I_n` add up to the constant one.
-/

namespace ChordDiagram
namespace WeightSpacesSanity

open WeightSystemSanity

/-! ### The diagrams and the functions of the examples -/

/-- The diagram with one chord, `0 0`. -/
def oneChord : {D : OnCircles 1 // D.order = 1} :=
  ⟨OnCircles.mk ![[0, 0]] (by decide), by decide⟩

/-- The diagram of order two with two crossing chords, `0 1 0 1`. -/
def cross : {D : OnCircles 1 // D.order = 2} :=
  ⟨OnCircles.mk ![[0, 1, 0, 1]] (by decide), by decide⟩

/-- The diagram of order three with three chords crossing pairwise, `0 1 2 0 1 2`. -/
def tri : {D : OnCircles 1 // D.order = 3} :=
  ⟨OnCircles.mk ![[0, 1, 2, 0, 1, 2]] (by decide), by decide⟩

/-- The constant function one on the diagrams with `n` chords, as a weight system of order `n`:
the four diagrams of a four-term relation have the same number of chords. -/
def oneWeight (n : ℕ) : framedWeightSpace ℤ n :=
  ⟨fun _ => 1, one_mem_weightSystem ℤ n⟩

/-- The function that is one on the diagram with two crossing chords and zero on the diagram
with two parallel chords, as a weight system of order two. -/
def crossWeight : framedWeightSpace ℤ 2 :=
  ⟨fun D => if D.1 = OnCircles.mk ![[0, 1, 0, 1]] (by decide) then 1 else 0,
    (crossIndicator_mem_unframedWeightSystem ℤ).1⟩

variable (R : Type*) [CommRing R] (n : ℕ)

/-! ### The four-term relations, diagram by diagram -/

/-- The space `W_n^fr` is the module of the weight systems of order `n`. -/
theorem framedWeightSpace_eq_weightSystem : framedWeightSpace R n = weightSystem R n :=
  rfl

/-- The members of `W_n^fr` are the functions that satisfy the four-term relations, stated on
the four diagrams: whenever `S`, `E`, `W`, `N` are the diagrams with `n` chords in which the free
foot of a chord `b` stands just before the first foot of a chord `a`, just after it, just before
the second foot of `a` and just after it, all the rest being the same, the values satisfy
`f S - f E + f W - f N = 0`. -/
theorem mem_framedWeightSpace_iff (f : {D : OnCircles 1 // D.order = n} → R) :
    f ∈ framedWeightSpace R n ↔
      ∀ (w : Fin 1 → List ℕ) (a b i₁ i₂ : ℕ)
        (h₁ : IsCode (insertAt w 0 i₁ b)) (h₂ : IsCode (insertAt w 0 (i₁ + 1) b))
        (h₃ : IsCode (insertAt w 0 i₂ b)) (h₄ : IsCode (insertAt w 0 (i₂ + 1) b))
        (S E W N : {D : OnCircles 1 // D.order = n}),
        (w 0)[i₁]? = some a → (w 0)[i₂]? = some a → i₁ ≠ i₂ →
        S.1 = OnCircles.mk _ h₁ → E.1 = OnCircles.mk _ h₂ →
        W.1 = OnCircles.mk _ h₃ → N.1 = OnCircles.mk _ h₄ →
          f S - f E + f W - f N = 0 := by
  have e : ∀ (T : {D : OnCircles 1 // D.order = n}) (D : OnCircles 1), T.1 = D →
      extendByZero R n f D = f T := by
    rintro ⟨T, hT⟩ D rfl
    exact extendByZero_of_order_eq R n f T hT
  constructor
  · intro hf w a b i₁ i₂ h₁ h₂ h₃ h₄ S E W N ha₁ ha₂ hne hS hE hW hN
    have h := fourTerm_identity R n hf w a b 0 0 i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂
      (fun h => hne (congrArg Prod.snd h))
    rw [e S _ hS, e E _ hE, e W _ hW, e N _ hN] at h
    exact h
  · intro hf
    refine mem_weightSystem_of_fourTerm_identity R n ?_
    intro w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne
    obtain rfl : c₁ = 0 := Subsingleton.elim _ _
    obtain rfl : c₂ = 0 := Subsingleton.elim _ _
    have hi₁ : i₁ < (w 0).length := (List.getElem?_eq_some_iff.mp ha₁).1
    have hi₂ : i₂ < (w 0).length := (List.getElem?_eq_some_iff.mp ha₂).1
    have o₁ := order_mk_insertAt_one hi₁.le h₁
    have o₂ := order_mk_insertAt_one (Nat.succ_le_of_lt hi₁) h₂
    have o₃ := order_mk_insertAt_one hi₂.le h₃
    have o₄ := order_mk_insertAt_one (Nat.succ_le_of_lt hi₂) h₄
    by_cases hn : ((flat w).length + 1) / 2 = n
    · have h := hf w a b i₁ i₂ h₁ h₂ h₃ h₄ ⟨_, o₁.trans hn⟩ ⟨_, o₂.trans hn⟩ ⟨_, o₃.trans hn⟩
        ⟨_, o₄.trans hn⟩ ha₁ ha₂ (fun h => hne (by rw [h])) rfl rfl rfl rfl
      rw [e ⟨_, o₁.trans hn⟩ _ rfl, e ⟨_, o₂.trans hn⟩ _ rfl, e ⟨_, o₃.trans hn⟩ _ rfl,
        e ⟨_, o₄.trans hn⟩ _ rfl]
      exact h
    · rw [extendByZero_of_order_ne R n f _ (by rw [o₁]; exact hn),
        extendByZero_of_order_ne R n f _ (by rw [o₂]; exact hn),
        extendByZero_of_order_ne R n f _ (by rw [o₃]; exact hn),
        extendByZero_of_order_ne R n f _ (by rw [o₄]; exact hn)]
      simp

/-- A weight system of order `n`, as a property of a function, is a member of `W_n^fr`. -/
theorem mem_framedWeightSpace_iff_isFramedWeightSystem
    (f : {D : OnCircles 1 // D.order = n} → R) :
    f ∈ framedWeightSpace R n ↔ IsFramedWeightSystem R n f :=
  (WeightSystemRelationsSanity.isFramedWeightSystem_iff_mem R n f).symm

/-! ### Weight systems of degree `n` -/

/-- Link: the weight systems of degree `n` are the unframed weight systems of order `n`. -/
theorem weightSystemOfDegree_eq_unframedWeightSystem :
    weightSystemOfDegree R n = unframedWeightSystem R n :=
  Submodule.ext fun _ => and_comm

/-- Link: a function is a weight system of degree `n` exactly when it is a weight system of
order `n` in the sense of Chmutov, Duzhin and Mostovoy that satisfies the one-term relations. -/
theorem mem_weightSystemOfDegree_iff_isFramedWeightSystem_and
    (W : {D : OnCircles 1 // D.order = n} → R) :
    W ∈ weightSystemOfDegree R n ↔ IsFramedWeightSystem R n W ∧ IsFramingIndependent R n W :=
  and_comm.trans <| and_congr (WeightSystemRelationsSanity.isFramedWeightSystem_iff_mem R n W).symm
    (WeightSystemRelationsSanity.isFramingIndependent_iff_hasIsolatedChord R n W).symm

/-- The two properties in the form of the source: a function `W` on the diagrams with `n` chords
is a weight system of degree `n` exactly when it vanishes on the diagrams with an isolated chord
and `W S - W E = -W W' + W N` whenever `S`, `E`, `W'`, `N` are the diagrams in which the free
foot of a chord `b` stands just before the first foot of a chord `a`, just after it, just before
the second foot of `a` and just after it, all the rest being the same. -/
theorem mem_weightSystemOfDegree_iff (W : {D : OnCircles 1 // D.order = n} → R) :
    W ∈ weightSystemOfDegree R n ↔
      (∀ D : {D : OnCircles 1 // D.order = n}, D.1.HasIsolatedChord → W D = 0) ∧
      ∀ (w : Fin 1 → List ℕ) (a b i₁ i₂ : ℕ)
        (h₁ : IsCode (insertAt w 0 i₁ b)) (h₂ : IsCode (insertAt w 0 (i₁ + 1) b))
        (h₃ : IsCode (insertAt w 0 i₂ b)) (h₄ : IsCode (insertAt w 0 (i₂ + 1) b))
        (S E W' N : {D : OnCircles 1 // D.order = n}),
        (w 0)[i₁]? = some a → (w 0)[i₂]? = some a → i₁ ≠ i₂ →
        S.1 = OnCircles.mk _ h₁ → E.1 = OnCircles.mk _ h₂ →
        W'.1 = OnCircles.mk _ h₃ → N.1 = OnCircles.mk _ h₄ →
          W S - W E = -W W' + W N := by
  constructor
  · rintro ⟨h1, h4⟩
    refine ⟨h1, ?_⟩
    intro w a b i₁ i₂ h₁ h₂ h₃ h₄ S E W' N ha₁ ha₂ hne hS hE hW hN
    have h := (mem_framedWeightSpace_iff R n W).1 h4 w a b i₁ i₂ h₁ h₂ h₃ h₄ S E W' N ha₁ ha₂ hne
      hS hE hW hN
    linear_combination h
  · rintro ⟨h1, h4⟩
    refine ⟨h1, (mem_framedWeightSpace_iff R n W).2 ?_⟩
    intro w a b i₁ i₂ h₁ h₂ h₃ h₄ S E W' N ha₁ ha₂ hne hS hE hW hN
    have h := h4 w a b i₁ i₂ h₁ h₂ h₃ h₄ S E W' N ha₁ ha₂ hne hS hE hW hN
    linear_combination h

/-- The notion of the source, where the values lie in a field `F`: the weight systems of degree
`m` are the maps `W` from the chord diagrams of degree `m` to `F` that vanish on the diagrams with
an isolated chord and satisfy `W S - W E = -W W' + W N` for the four diagrams of every four-term
relation. -/
theorem mem_weightSystemOfDegree_field_iff (F : Type*) [Field F] (m : ℕ)
    (W : {D : OnCircles 1 // D.order = m} → F) :
    W ∈ weightSystemOfDegree F m ↔
      (∀ D : {D : OnCircles 1 // D.order = m}, D.1.HasIsolatedChord → W D = 0) ∧
      ∀ (w : Fin 1 → List ℕ) (a b i₁ i₂ : ℕ)
        (h₁ : IsCode (insertAt w 0 i₁ b)) (h₂ : IsCode (insertAt w 0 (i₁ + 1) b))
        (h₃ : IsCode (insertAt w 0 i₂ b)) (h₄ : IsCode (insertAt w 0 (i₂ + 1) b))
        (S E W' N : {D : OnCircles 1 // D.order = m}),
        (w 0)[i₁]? = some a → (w 0)[i₂]? = some a → i₁ ≠ i₂ →
        S.1 = OnCircles.mk _ h₁ → E.1 = OnCircles.mk _ h₂ →
        W'.1 = OnCircles.mk _ h₃ → N.1 = OnCircles.mk _ h₄ →
          W S - W E = -W W' + W N :=
  mem_weightSystemOfDegree_iff F m W

/-- Degree zero: every function on the diagram without chords is a weight system. -/
theorem weightSystemOfDegree_zero : weightSystemOfDegree R 0 = ⊤ := by
  rw [weightSystemOfDegree_eq_unframedWeightSystem, unframedWeightSystem_zero]

/-- Degree one: the only weight system is zero, as the chord of the diagram with one chord is
isolated. -/
theorem weightSystemOfDegree_one : weightSystemOfDegree R 1 = ⊥ := by
  rw [weightSystemOfDegree_eq_unframedWeightSystem, unframedWeightSystem_one]

/-- Degree two: the weight systems are the functions that vanish on the diagram with two
parallel chords; the four-term relations of this degree are empty. -/
theorem mem_weightSystemOfDegree_two_iff (W : {D : OnCircles 1 // D.order = 2} → R) :
    W ∈ weightSystemOfDegree R 2 ↔ W parallel = 0 := by
  rw [weightSystemOfDegree_eq_unframedWeightSystem, mem_unframedWeightSystem_two_iff]

/-- Degree three: the weight systems are the functions that vanish on the three diagrams with an
isolated chord and whose value at the diagram with three chords crossing pairwise is twice the
value at the diagram in which one chord crosses the two others. -/
theorem mem_weightSystemOfDegree_three_iff (W : {D : OnCircles 1 // D.order = 3} → R) :
    W ∈ weightSystemOfDegree R 3 ↔
      W threeApart = 0 ∧ W threeParallel = 0 ∧ W crossingApart = 0 ∧
        W triangle = 2 * W chain := by
  rw [weightSystemOfDegree_eq_unframedWeightSystem, mem_unframedWeightSystem_three_iff]

/-- Example: the function that is one on the diagram with two crossing chords and zero on the
diagram with two parallel chords is a weight system of degree two. -/
theorem single_cross_mem_weightSystemOfDegree :
    Pi.single cross (1 : ℤ) ∈ weightSystemOfDegree ℤ 2 := by
  rw [mem_weightSystemOfDegree_two_iff]
  exact Pi.single_eq_of_ne (by decide) _

/-- Example in degree three: the function with the value one at the diagram in which one chord
crosses the two others, two at the diagram with three chords crossing pairwise, and zero at the
three other diagrams is a weight system of degree three. -/
theorem single_chain_add_mem_weightSystemOfDegree :
    (Pi.single chain 1 + Pi.single triangle 2 : {D : OnCircles 1 // D.order = 3} → ℤ)
      ∈ weightSystemOfDegree ℤ 3 := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀⟩ := order_three_ne
  rw [mem_weightSystemOfDegree_three_iff]
  simp only [Pi.add_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Pi.single_eq_of_ne n₃, Pi.single_eq_of_ne n₄, add_zero]
  · rw [Pi.single_eq_of_ne n₆, Pi.single_eq_of_ne n₇, add_zero]
  · rw [Pi.single_eq_of_ne n₈, Pi.single_eq_of_ne n₉, add_zero]
  · rw [Pi.single_eq_of_ne (Ne.symm n₁₀), Pi.single_eq_same, Pi.single_eq_same,
      Pi.single_eq_of_ne n₁₀]
    ring

/-- Non-example: the constant function one on the diagram with one chord satisfies the
four-term relations and is not framing independent, so it is not a weight system of degree
one. -/
theorem one_not_mem_weightSystemOfDegree_one :
    (fun _ => 1 : {D : OnCircles 1 // D.order = 1} → ℤ) ∉ weightSystemOfDegree ℤ 1 := by
  intro h
  exact one_ne_zero (h.1 oneChord (by decide))

/-- Non-example: the function that is one on the diagram with three chords crossing pairwise and
zero on the four other diagrams of order three is framing independent and fails a four-term
relation, so it is not a weight system of degree three. -/
theorem single_tri_not_mem_weightSystemOfDegree :
    Pi.single tri (1 : ℤ) ∉ weightSystemOfDegree ℤ 3 := by
  intro h
  exact (single_triangle_not_mem_weightSystem ℤ).1 h.2

/-- A weight system of degree three takes at the diagram with three chords crossing pairwise
twice its value at the diagram in which one chord crosses the two others: the four-term relation
of the source's figure in its first nontrivial case. -/
theorem apply_triangle_eq_two_mul_apply_chain {W : {D : OnCircles 1 // D.order = 3} → R}
    (hW : W ∈ weightSystemOfDegree R 3) : W triangle = 2 * W chain :=
  ((mem_weightSystemOfDegree_three_iff R W).1 hW).2.2.2

/-- A weight system of degree `n` is a linear functional on the space of unframed chord diagrams
of order `n`: there is a linear equivalence with the dual of that space that sends `W` to the
functional whose value at the class of a diagram `D` with `n` chords is `W D`. -/
theorem exists_linearEquiv_weightSystemOfDegree_dual :
    ∃ e : weightSystemOfDegree R n ≃ₗ[R] Module.Dual R (ReducedSpace.degree R 1 n),
      ∀ (W : weightSystemOfDegree R n) (D : OnCircles 1) (h : D.order = n),
        e W ⟨Submodule.Quotient.mk (Finsupp.single D 1), Submodule.subset_span ⟨D, h, rfl⟩⟩
          = W.1 ⟨D, h⟩ :=
  ⟨(LinearEquiv.ofEq _ _ (weightSystemOfDegree_eq_unframedWeightSystem R n)).trans
      (weightFunctional R n),
    fun W D h => WeightFunctionalSanity.weightFunctional_of R n
      (LinearEquiv.ofEq _ _ (weightSystemOfDegree_eq_unframedWeightSystem R n) W) D h⟩

/-- The dimensions of the spaces of rational weight systems of the degrees `0`, `1`, `2`, `3`
are `1`, `0`, `1`, `1`. -/
theorem finrank_weightSystemOfDegree :
    Module.finrank ℚ (weightSystemOfDegree ℚ 0) = 1 ∧
      Module.finrank ℚ (weightSystemOfDegree ℚ 1) = 0 ∧
      Module.finrank ℚ (weightSystemOfDegree ℚ 2) = 1 ∧
      Module.finrank ℚ (weightSystemOfDegree ℚ 3) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [weightSystemOfDegree_eq_unframedWeightSystem, (weightFunctional ℚ 0).finrank_eq,
      Subspace.dual_finrank_eq]
    exact SpaceSanity.finrank_reduced_degree_zero
  · rw [weightSystemOfDegree_one]
    exact finrank_bot ℚ _
  · rw [weightSystemOfDegree_eq_unframedWeightSystem]
    exact WeightFunctionalSanity.finrank_unframedWeightSystem_two.1
  · rw [weightSystemOfDegree_eq_unframedWeightSystem]
    exact WeightFunctionalSanity.finrank_unframedWeightSystem_three.1

/-! ### The spaces `W_n^fr` and `W_n` -/

/-- In the orders `0`, `1` and `2` every function is a weight system: `W_n^fr` is the module of
all functions. -/
theorem framedWeightSpace_eq_top_of_le_two (hn : n ≤ 2) : framedWeightSpace R n = ⊤ := by
  rcases Nat.lt_or_ge n 2 with h | h
  · exact weightSystem_eq_top_of_lt_two R n h
  · obtain rfl : n = 2 := le_antisymm hn h
    exact weightSystem_two R

/-- Order three: `W_3^fr` consists of the functions with equal values at the diagram with three
chords side by side and at the diagram with three parallel chords, and whose value at the
diagram with two crossing chords and a chord aside, minus twice the value at the diagram in
which one chord crosses the two others, plus the value at the diagram with three pairwise
crossing chords, is zero. -/
theorem mem_framedWeightSpace_three_iff (f : {D : OnCircles 1 // D.order = 3} → R) :
    f ∈ framedWeightSpace R 3 ↔
      f threeApart = f threeParallel ∧ f crossingApart - 2 * f chain + f triangle = 0 :=
  mem_weightSystem_three_iff R f

/-- Link: a weight system of order `n` lies in `W_n` exactly when its function is an unframed
weight system of order `n`. -/
theorem mem_unframedWeightSpace_iff_coe_mem (f : framedWeightSpace R n) :
    f ∈ unframedWeightSpace R n ↔ f.1 ∈ unframedWeightSystem R n :=
  ⟨fun h => ⟨f.2, h⟩, fun h => h.2⟩

/-- Link: the inclusion of `W_n^fr` into the module of all functions sends `W_n` onto the module
of the unframed weight systems of order `n`. -/
theorem map_subtype_unframedWeightSpace :
    (unframedWeightSpace R n).map (framedWeightSpace R n).subtype = unframedWeightSystem R n := by
  ext f
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact (mem_unframedWeightSpace_iff_coe_mem R n g).1 hg
  · intro hf
    exact ⟨⟨f, hf.1⟩, hf.2, rfl⟩

/-- Link: the inclusion of `W_n^fr` into the module of all functions sends `W_n` onto the module
of the weight systems of degree `n` in the sense of Bar-Natan. -/
theorem map_subtype_unframedWeightSpace_eq_weightSystemOfDegree :
    (unframedWeightSpace R n).map (framedWeightSpace R n).subtype = weightSystemOfDegree R n := by
  rw [map_subtype_unframedWeightSpace, weightSystemOfDegree_eq_unframedWeightSystem]

/-- The space `W_n` is the module of the unframed weight systems of order `n`, by a linear
equivalence that keeps the function. -/
theorem exists_linearEquiv_unframedWeightSpace :
    ∃ e : unframedWeightSpace R n ≃ₗ[R] unframedWeightSystem R n,
      ∀ f : unframedWeightSpace R n, (e f).1 = f.1.1 :=
  ⟨{ toFun := fun f => ⟨f.1.1, f.1.2, f.2⟩
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl
     invFun := fun g => ⟨⟨g.1, g.2.1⟩, g.2.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ => rfl⟩

/-- The two spaces in the terms of the source: a function `f` on the diagrams with `n` chords is
the function of an element of `W_n` exactly when it vanishes on the diagrams with an isolated
chord and `f S - f E + f W - f N = 0` whenever `S`, `E`, `W`, `N` are the diagrams in which the
free foot of a chord `b` stands just before the first foot of a chord `a`, just after it, just
before the second foot of `a` and just after it, all the rest being the same. -/
theorem exists_mem_unframedWeightSpace_iff (f : {D : OnCircles 1 // D.order = n} → R) :
    (∃ g ∈ unframedWeightSpace R n, g.1 = f) ↔
      (∀ D : {D : OnCircles 1 // D.order = n}, D.1.HasIsolatedChord → f D = 0) ∧
      ∀ (w : Fin 1 → List ℕ) (a b i₁ i₂ : ℕ)
        (h₁ : IsCode (insertAt w 0 i₁ b)) (h₂ : IsCode (insertAt w 0 (i₁ + 1) b))
        (h₃ : IsCode (insertAt w 0 i₂ b)) (h₄ : IsCode (insertAt w 0 (i₂ + 1) b))
        (S E W N : {D : OnCircles 1 // D.order = n}),
        (w 0)[i₁]? = some a → (w 0)[i₂]? = some a → i₁ ≠ i₂ →
        S.1 = OnCircles.mk _ h₁ → E.1 = OnCircles.mk _ h₂ →
        W.1 = OnCircles.mk _ h₃ → N.1 = OnCircles.mk _ h₄ →
          f S - f E + f W - f N = 0 := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨hg, (mem_framedWeightSpace_iff R n g.1).1 g.2⟩
  · rintro ⟨h1, h4⟩
    exact ⟨⟨f, (mem_framedWeightSpace_iff R n f).2 h4⟩, h1, rfl⟩

/-- Order two: the four-term relations are empty, so that every function that vanishes on the
diagram with two parallel chords is the function of an element of `W_2`. -/
theorem exists_mem_unframedWeightSpace_two_iff (f : {D : OnCircles 1 // D.order = 2} → R) :
    (∃ g ∈ unframedWeightSpace R 2, g.1 = f) ↔ f parallel = 0 := by
  rw [← mem_unframedWeightSystem_two_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact (mem_unframedWeightSpace_iff_coe_mem R 2 g).1 hg
  · intro hf
    exact ⟨⟨f, hf.1⟩, hf.2, rfl⟩

/-- Order three: a function is the function of an element of `W_3` exactly when it vanishes on
the three diagrams with an isolated chord and its value at the diagram with three chords
crossing pairwise is twice its value at the diagram in which one chord crosses the two others;
the last condition is the four-term relation that `W_3^fr` imposes. -/
theorem exists_mem_unframedWeightSpace_three_iff (f : {D : OnCircles 1 // D.order = 3} → R) :
    (∃ g ∈ unframedWeightSpace R 3, g.1 = f) ↔
      f threeApart = 0 ∧ f threeParallel = 0 ∧ f crossingApart = 0 ∧
        f triangle = 2 * f chain := by
  rw [← mem_unframedWeightSystem_three_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact (mem_unframedWeightSpace_iff_coe_mem R 3 g).1 hg
  · intro hf
    exact ⟨⟨f, hf.1⟩, hf.2, rfl⟩

/-- `W_1` is smaller than `W_1^fr`: the constant function one on the diagram with one chord is
a weight system of order one that is not unframed. -/
theorem exists_one_not_mem_unframedWeightSpace :
    ∃ g : framedWeightSpace ℤ 1, g.1 = (fun _ => 1) ∧ g ∉ unframedWeightSpace ℤ 1 :=
  ⟨oneWeight 1, rfl, fun h => one_ne_zero (h oneChord (by decide))⟩

/-- Non-example: the function that is one on the diagram with three chords crossing pairwise and
zero on the four other diagrams of order three vanishes on the diagrams with an isolated chord,
but it is not the function of an element of `W_3`, because it is not in `W_3^fr`: it fails a
four-term relation. -/
theorem not_exists_mem_unframedWeightSpace_single_tri :
    ¬ ∃ g ∈ unframedWeightSpace ℤ 3, g.1 = Pi.single tri (1 : ℤ) := by
  rintro ⟨g, -, hg⟩
  exact (single_triangle_not_mem_weightSystem ℤ).1 (hg ▸ g.2)

/-- Order zero: `W_0` is all of `W_0^fr`, as the diagram without chords has no isolated chord. -/
theorem unframedWeightSpace_zero : unframedWeightSpace R 0 = ⊤ := by
  refine eq_top_iff.mpr fun f _ => ?_
  rw [mem_unframedWeightSpace_iff_coe_mem, unframedWeightSystem_zero]
  trivial

/-- Order one: `W_1` is zero, as the chord of the diagram with one chord is isolated. -/
theorem unframedWeightSpace_one : unframedWeightSpace R 1 = ⊥ := by
  refine eq_bot_iff.mpr fun f hf => ?_
  rw [mem_unframedWeightSpace_iff_coe_mem, unframedWeightSystem_one, Submodule.mem_bot] at hf
  rw [Submodule.mem_bot]
  exact Subtype.ext hf

/-- Order two: a weight system lies in `W_2` exactly when it vanishes on the diagram with two
parallel chords. -/
theorem mem_unframedWeightSpace_two_iff (f : framedWeightSpace R 2) :
    f ∈ unframedWeightSpace R 2 ↔ f.1 parallel = 0 := by
  rw [mem_unframedWeightSpace_iff_coe_mem, mem_unframedWeightSystem_two_iff]

/-- Order three: a weight system lies in `W_3` exactly when it vanishes on the three diagrams
with an isolated chord. -/
theorem mem_unframedWeightSpace_three_iff (f : framedWeightSpace R 3) :
    f ∈ unframedWeightSpace R 3 ↔
      f.1 threeApart = 0 ∧ f.1 threeParallel = 0 ∧ f.1 crossingApart = 0 := by
  obtain ⟨i₁, i₂, i₃, i₄, i₅⟩ := hasIsolatedChord_three
  constructor
  · intro hf
    exact ⟨hf _ i₁, hf _ i₂, hf _ i₃⟩
  · rintro ⟨h₁, h₂, h₃⟩ D hiso
    rcases order_three_cases D with rfl | rfl | rfl | rfl | rfl
    · exact h₁
    · exact h₂
    · exact h₃
    · exact absurd hiso i₄
    · exact absurd hiso i₅

/-- Example: the weight system of order two that is one on the diagram with two crossing chords
is unframed. -/
theorem crossWeight_mem_unframedWeightSpace : crossWeight ∈ unframedWeightSpace ℤ 2 := by
  rw [mem_unframedWeightSpace_two_iff]
  change (if parallel.1 = OnCircles.mk ![[0, 1, 0, 1]] (by decide) then (1 : ℤ) else 0) = 0
  exact if_neg (by decide)

/-- Non-example: the constant weight system one of order one is not unframed: `W_1` is smaller
than `W_1^fr`. -/
theorem oneWeight_not_mem_unframedWeightSpace : oneWeight 1 ∉ unframedWeightSpace ℤ 1 := by
  intro h
  exact one_ne_zero (h oneChord (by decide))

/-- Non-example: the constant weight system one of order two is not unframed either. -/
theorem oneWeight_two_not_mem_unframedWeightSpace : oneWeight 2 ∉ unframedWeightSpace ℤ 2 := by
  rw [mem_unframedWeightSpace_two_iff]
  exact one_ne_zero

/-- The constant weight system one of order zero is unframed. -/
theorem oneWeight_zero_mem_unframedWeightSpace : oneWeight 0 ∈ unframedWeightSpace ℤ 0 := by
  rw [unframedWeightSpace_zero]
  trivial

/-- The dimensions of the spaces of rational weight systems of the orders `0`, `1`, `2`, `3`:
`1`, `1`, `2`, `3` for `W_n^fr` and `1`, `0`, `1`, `1` for `W_n`. -/
theorem finrank_framedWeightSpace_unframedWeightSpace :
    (Module.finrank ℚ (framedWeightSpace ℚ 0) = 1 ∧
        Module.finrank ℚ (unframedWeightSpace ℚ 0) = 1) ∧
      (Module.finrank ℚ (framedWeightSpace ℚ 1) = 1 ∧
        Module.finrank ℚ (unframedWeightSpace ℚ 1) = 0) ∧
      (Module.finrank ℚ (framedWeightSpace ℚ 2) = 2 ∧
        Module.finrank ℚ (unframedWeightSpace ℚ 2) = 1) ∧
      (Module.finrank ℚ (framedWeightSpace ℚ 3) = 3 ∧
        Module.finrank ℚ (unframedWeightSpace ℚ 3) = 1) := by
  have fr : ∀ m : ℕ, Module.finrank ℚ (framedWeightSpace ℚ m)
      = Module.finrank ℚ (Space.degree ℚ 1 m) := by
    intro m
    obtain ⟨e, -⟩ := WeightFunctionalSanity.exists_linearEquiv_weightSystem_dual ℚ m
    exact e.finrank_eq.trans Subspace.dual_finrank_eq
  have un : ∀ m : ℕ, Module.finrank ℚ (unframedWeightSpace ℚ m)
      = Module.finrank ℚ (weightSystemOfDegree ℚ m) := by
    intro m
    obtain ⟨e, -⟩ := exists_linearEquiv_unframedWeightSpace ℚ m
    rw [weightSystemOfDegree_eq_unframedWeightSystem]
    exact e.finrank_eq
  obtain ⟨d₀, d₁, d₂, d₃⟩ := finrank_weightSystemOfDegree
  exact ⟨⟨(fr 0).trans SpaceSanity.finrank_degree_zero, (un 0).trans d₀⟩,
    ⟨(fr 1).trans SpaceSanity.finrank_degree_one, (un 1).trans d₁⟩,
    ⟨(fr 2).trans SpaceSanity.finrank_degree_two, (un 2).trans d₂⟩,
    ⟨(fr 3).trans SpaceSanity.finrank_degree_three, (un 3).trans d₃⟩⟩

/-! ### The weight system `I_n` -/

/-- `I_n` is one on a diagram with `n` chords. -/
theorem orderIndicator_of_order_eq (D : OnCircles 1) (h : D.order = n) :
    (orderIndicator R n).1 D = 1 :=
  if_pos h

/-- `I_n` is zero on a diagram whose number of chords is not `n`: it is homogeneous of
degree `n`. -/
theorem orderIndicator_of_order_ne (D : OnCircles 1) (h : D.order ≠ n) :
    (orderIndicator R n).1 D = 0 :=
  if_neg h

/-- Values of `I_n` at the diagram without chords, at the diagram with one chord, at the two
diagrams with two chords and at the diagram with three chords crossing pairwise. -/
theorem orderIndicator_values :
    (orderIndicator ℤ 0).1 (OnCircles.mk ![[]] (by decide)) = 1 ∧
      (orderIndicator ℤ 1).1 (OnCircles.mk ![[]] (by decide)) = 0 ∧
      (orderIndicator ℤ 0).1 (OnCircles.mk ![[0, 0]] (by decide)) = 0 ∧
      (orderIndicator ℤ 1).1 (OnCircles.mk ![[0, 0]] (by decide)) = 1 ∧
      (orderIndicator ℤ 2).1 (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) = 1 ∧
      (orderIndicator ℤ 2).1 (OnCircles.mk ![[0, 1, 1, 0]] (by decide)) = 1 ∧
      (orderIndicator ℤ 1).1 (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) = 0 ∧
      (orderIndicator ℤ 3).1 (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) = 0 ∧
      (orderIndicator ℤ 3).1 (OnCircles.mk ![[0, 1, 2, 0, 1, 2]] (by decide)) = 1 := by
  decide

/-- `I_n` satisfies the four-term relations, diagram by diagram: its values at the four
diagrams in which the free foot of a chord `b` stands just before the first foot of a chord `a`,
just after it, just before the second foot of `a` and just after it have alternating sum
zero. -/
theorem orderIndicator_fourTerm (w : Fin 1 → List ℕ) (a b i₁ i₂ : ℕ)
    (h₁ : IsCode (insertAt w 0 i₁ b)) (h₂ : IsCode (insertAt w 0 (i₁ + 1) b))
    (h₃ : IsCode (insertAt w 0 i₂ b)) (h₄ : IsCode (insertAt w 0 (i₂ + 1) b))
    (ha₁ : (w 0)[i₁]? = some a) (ha₂ : (w 0)[i₂]? = some a) (hne : i₁ ≠ i₂) :
    (orderIndicator R n).1 (OnCircles.mk _ h₁) - (orderIndicator R n).1 (OnCircles.mk _ h₂)
      + (orderIndicator R n).1 (OnCircles.mk _ h₃) - (orderIndicator R n).1 (OnCircles.mk _ h₄)
      = 0 := by
  have h := (orderIndicator R n).2 _ (Submodule.subset_span
    ⟨w, a, b, 0, 0, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, fun h => hne (congrArg Prod.snd h), rfl⟩)
  simpa [map_sub, map_add, Finsupp.linearCombination_single] using h

/-- `I_n` is a linear functional on the space of chord diagrams modulo the four-term relations:
the functional whose value at the class of a diagram is one when the diagram has `n` chords and
zero otherwise. -/
theorem exists_linearMap_orderIndicator :
    ∃ φ : Space R 1 →ₗ[R] R, ∀ D : OnCircles 1, φ (Space.of R D) = (orderIndicator R n).1 D :=
  ⟨Space.orderCount R 1 n, fun D => Space.orderCount_of R n D⟩

/-- `I_n` is the extension by zero of the constant function one on the diagrams with `n`
chords. -/
theorem extendByZero_one_eq_orderIndicator :
    extendByZero R n (fun _ => 1) = (orderIndicator R n).1 := by
  funext D
  by_cases h : D.order = n <;> simp [extendByZero, orderIndicator, h]

/-- `I_n` is a weight system of order `n`: its restriction to the diagrams with `n` chords is
the constant function one, which lies in `W_n^fr`, and as a weight system of order `n` it is
unframed only when no diagram with `n` chords has an isolated chord. -/
theorem orderIndicator_mem_framedWeightSpace :
    (fun D : {D : OnCircles 1 // D.order = n} => (orderIndicator R n).1 D.1)
      ∈ framedWeightSpace R n := by
  have h : (fun D : {D : OnCircles 1 // D.order = n} => (orderIndicator R n).1 D.1)
      = fun _ => 1 := funext fun D => if_pos D.2
  rw [h]
  exact one_mem_weightSystem R n

/-- `I_0` is a weight system of degree zero in the sense of Bar-Natan, with the value one at the
diagram without chords. -/
theorem orderIndicator_zero_mem_weightSystemOfDegree :
    (fun D : {D : OnCircles 1 // D.order = 0} => (orderIndicator R 0).1 D.1)
      ∈ weightSystemOfDegree R 0 := by
  rw [weightSystemOfDegree_zero]
  trivial

/-- `I_1` is not framing independent: its restriction to the diagrams with one chord is not a
weight system of degree one in the sense of Bar-Natan. -/
theorem orderIndicator_one_not_mem_weightSystemOfDegree :
    (fun D : {D : OnCircles 1 // D.order = 1} => (orderIndicator ℤ 1).1 D.1)
      ∉ weightSystemOfDegree ℤ 1 := by
  intro h
  have h1 : (orderIndicator ℤ 1).1 oneChord.1 = 0 := h.1 oneChord (by decide)
  exact (by decide : (orderIndicator ℤ 1).1 oneChord.1 ≠ 0) h1

/-- The functions `I_m` add up to the constant one: a diagram has exactly one order. -/
theorem sum_orderIndicator (D : OnCircles 1) :
    ∑ m ∈ Finset.range (D.order + 1), (orderIndicator R m).1 D = 1 := by
  unfold orderIndicator
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (Nat.lt_succ_self _))]

/-- The product of `I_n` and `I_m` vanishes for `n ≠ m`. -/
theorem orderIndicator_mul_orderIndicator_of_ne {m : ℕ} (h : n ≠ m) (D : OnCircles 1) :
    (orderIndicator R n).1 D * (orderIndicator R m).1 D = 0 := by
  by_cases hn : D.order = n
  · rw [orderIndicator_of_order_ne R m D (fun hm => h (hn.symm.trans hm)), mul_zero]
  · rw [orderIndicator_of_order_ne R n D hn, zero_mul]

end WeightSpacesSanity
end ChordDiagram
