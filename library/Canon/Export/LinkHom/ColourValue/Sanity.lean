/-
Tests for colour values of cobordisms.
-/
import Canon.BarNatan.CobordismDegree
import Canon.BarNatan.ElementaryCobordism
import Canon.Export.LinkHom.ColourValue
import Canon.Khovanov.Lee
import Canon.Lemmas.BarNatan.DegreeEuler
import Canon.Lemmas.Export.LinkHom.ColourGluing
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Tests for colour values

Values of discs, cylinders and pants in both colours, vanishing on mixed colours, linearity, the
relations of the sphere and of the torus, the surface of genus three, functoriality modulo all
the local relations, and by rescaling Lee's tables, the genus-three surface of `8` and the maps `m′`
and `Δ′` of Lee's complex.
-/

noncomputable section

namespace Export.ColourValueSanity

open BarNatan CategoryTheory

variable {O O' : Smoothing 0}

/-- One cobordism with a coefficient. -/
theorem colourValue_single (x : O.Loop → Bool) (y : O'.Loop → Bool) (C : Cobordism O O') (r : ℤ) :
    colourValue x y (Finsupp.single C r : Cob3.freeOf O ⟶ Cob3.freeOf O') =
      r • cobordismValue x y C :=
  Finsupp.sum_single_index (zero_smul _ _)

/-- The value is additive. -/
theorem colourValue_add (x : O.Loop → Bool) (y : O'.Loop → Bool)
    (z z' : Cob3.freeOf O ⟶ Cob3.freeOf O') :
    colourValue x y (z + z') = colourValue x y z + colourValue x y z' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

/-- A disc of the colour `true` has the value `i`. -/
theorem disc_true :
    cobordismValue (fun l : (Smoothing.circles 0).Loop => l.elim0)
      (fun _ : (Smoothing.circles 1).Loop => true) (Cobordism.elementary 1 0) = ⟨0, 1⟩ := by
  decide +kernel

/-- A disc of the colour `false` has the value one. -/
theorem disc_false :
    cobordismValue (fun l : (Smoothing.circles 0).Loop => l.elim0)
      (fun _ : (Smoothing.circles 1).Loop => false) (Cobordism.elementary 1 0) = 1 := by
  decide +kernel

/-- A cylinder has the value one between equal colours and zero between different ones. -/
theorem cylinder (a b : Bool) :
    cobordismValue (fun _ : (Smoothing.circles 1).Loop => a)
      (fun _ : (Smoothing.circles 1).Loop => b) (Cobordism.elementary 1 1) =
        if a = b then 1 else 0 := by
  revert a b
  decide +kernel

/-- Pants of the colour `true` have the value `-i`, of the colour `false` one, and pants with two
colours zero. -/
theorem pants :
    cobordismValue (fun _ : (Smoothing.circles 2).Loop => true)
        (fun _ : (Smoothing.circles 1).Loop => true) (Cobordism.elementary 1 2) = ⟨0, -1⟩ ∧
      cobordismValue (fun _ : (Smoothing.circles 2).Loop => false)
          (fun _ : (Smoothing.circles 1).Loop => false) (Cobordism.elementary 1 2) = 1 ∧
        cobordismValue (![true, false] : (Smoothing.circles 2).Loop → Bool)
          (fun _ : (Smoothing.circles 1).Loop => true) (Cobordism.elementary 1 2) = 0 := by
  decide +kernel

/-- A sphere kills the value, as the relation `S` asks. -/
theorem value_sphere (x : O.Loop → Bool) (y : O'.Loop → Bool) (C : Cobordism O O') :
    cobordismValue x y { C with closed := 0 ::ₘ C.closed } = 0 := by
  have h : 1 + colourPower true (2 - 2 * ((0 : ℕ) : ℤ)) = 0 := by decide +kernel
  unfold cobordismValue
  simp only [Multiset.map_cons, Multiset.prod_cons, h, zero_mul, mul_zero]

/-- A torus doubles the value, as the relation `T` asks. -/
theorem value_torus (x : O.Loop → Bool) (y : O'.Loop → Bool) (C : Cobordism O O') :
    cobordismValue x y { C with closed := 1 ::ₘ C.closed } = 2 * cobordismValue x y C := by
  have h : 1 + colourPower true (2 - 2 * ((1 : ℕ) : ℤ)) = 2 := by decide +kernel
  unfold cobordismValue
  simp only [Multiset.map_cons, Multiset.prod_cons, h]
  exact mul_left_comm _ _ _

/-- A closed surface of genus three doubles the value: this deformation sets that surface to the
nonzero number `2`, so it is a form of Lee's theory and not the graded one. -/
theorem value_genusThree (x : O.Loop → Bool) (y : O'.Loop → Bool) (C : Cobordism O O') :
    cobordismValue x y { C with closed := 3 ::ₘ C.closed } = 2 * cobordismValue x y C := by
  have h : 1 + colourPower true (2 - 2 * ((3 : ℕ) : ℤ)) = 2 := by decide +kernel
  unfold cobordismValue
  simp only [Multiset.map_cons, Multiset.prod_cons, h]
  exact mul_left_comm _ _ _

/-- Comparison with Lee's theory, in which a component of genus `g` with `p` source and `q` target
loops of colour `b` counts `(-2) ^ (g + p - 1)` and of colour `a` counts `2 ^ (g + p - 1)`: up to
these powers of two the sign of Lee is the weight here times `i ^ (q - p)`. -/
theorem colourPower_lee (g p q : ℕ) :
    colourPower true (2 - 2 * (g : ℤ) - (p + q)) *
          ((ClarkMorrisonWalker.gaussianI ^ ((q : ℤ) - p) : GaussianIntˣ) : GaussianInt) =
        (((-1 : GaussianIntˣ) ^ ((g : ℤ) + p - 1) : GaussianIntˣ) : GaussianInt) ∧
      colourPower false (2 - 2 * (g : ℤ) - (p + q)) = 1 := by
  refine ⟨?_, rfl⟩
  have h2 : ClarkMorrisonWalker.gaussianI ^ (2 : ℤ) = -1 := by decide +kernel
  have h4 : ClarkMorrisonWalker.gaussianI ^ (4 : ℤ) = 1 := by decide +kernel
  rw [colourPower, if_pos rfl, ← Units.val_mul, ← zpow_add, ← h2, ← zpow_mul]
  refine congrArg Units.val ?_
  rw [show 2 - 2 * (g : ℤ) - (p + q) + ((q : ℤ) - p) =
      2 * ((g : ℤ) + p - 1) + 4 * (1 - g - p) by ring, zpow_add, zpow_mul _ 4, h4, one_zpow, mul_one]

/-- The rescaling to Lee's normalisation: a power of `√2` given by the Euler characteristic and
the numbers of loops at the two ends, and a power of `i` given by the loops of colour `true`. -/
def leeValue (x : O.Loop → Bool) (y : O'.Loop → Bool) (C : Cobordism O O') : ℂ :=
  ((√2 : ℝ) : ℂ) ^ ((Fintype.card O.Loop : ℤ) - Fintype.card O'.Loop - C.eulerChar) *
      Complex.I ^ ((Finset.univ.filter fun l => y l = true).card -
        ((Finset.univ.filter fun l => x l = true).card : ℤ)) *
    GaussianInt.toComplex (cobordismValue x y C)

/-- The rescaled values multiply like matrices: with the same loops and gluing they are a TQFT. -/
theorem leeValue_comp : ∀ {O O' O'' : Smoothing 0} (x : O.Loop → Bool) (z : O''.Loop → Bool)
    (C : Cobordism O O') (C' : Cobordism O' O''),
    leeValue x z (C.comp C') = ∑ y : O'.Loop → Bool, leeValue x y C * leeValue y z C' := by
  intro O O' O'' x z C C'
  have hχ : (C.comp C').eulerChar = C.eulerChar + C'.eulerChar := by
    have h := Cobordism.degree_comp C C'
    rw [C.degree_eq_sub, C'.degree_eq_sub, (C.comp C').degree_eq_sub] at h
    unfold Cobordism.eulerChar
    simpa using h
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  rw [leeValue, cobordismValue_comp, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [leeValue, leeValue, map_mul, hχ]
  rw [show (Fintype.card O.Loop : ℤ) - Fintype.card O''.Loop - (C.eulerChar + C'.eulerChar) =
      ((Fintype.card O.Loop : ℤ) - Fintype.card O'.Loop - C.eulerChar) +
        ((Fintype.card O'.Loop : ℤ) - Fintype.card O''.Loop - C'.eulerChar) by ring,
    zpow_add₀ h2, show ((Finset.univ.filter fun l => z l = true).card -
        ((Finset.univ.filter fun l => x l = true).card : ℤ)) =
      ((Finset.univ.filter fun l => y l = true).card -
        ((Finset.univ.filter fun l => x l = true).card : ℤ)) +
      ((Finset.univ.filter fun l => z l = true).card -
        ((Finset.univ.filter fun l => y l = true).card : ℤ)) by ring,
    zpow_add₀ Complex.I_ne_zero]
  ring

/-- The rescaled entry of the connected cobordism of genus zero from `j` circles to `i`. -/
abbrev leeEntry (i j : ℕ) (x : Fin j → Bool) (y : Fin i → Bool) : ℂ :=
  leeValue (O := Smoothing.circles j) (O' := Smoothing.circles i) x y (Cobordism.elementary i j)

/-- Lee's tables come back after the rescaling, in the colours `a` (`false`) and `b` (`true`): the
product sends `aa` to `2a`, `bb` to `-2b` and `ab` to zero; the coproduct has the factor one; the
counit is one on both colours and the unit is `(a - b) / 2`; the surface of genus three is `8`. -/
theorem lee_tables :
    leeEntry 1 2 ![false, false] ![false] = 2 ∧ leeEntry 1 2 ![true, true] ![true] = -2 ∧
    (∀ b, leeEntry 1 2 ![false, true] ![b] = 0) ∧
    leeEntry 2 1 ![false] ![false, false] = 1 ∧ leeEntry 2 1 ![true] ![true, true] = 1 ∧
    (∀ b, leeEntry 2 1 ![b] ![false, true] = 0) ∧
    (∀ b, leeEntry 0 1 ![b] ![] = 1) ∧ leeEntry 1 0 ![] ![false] = 1 / 2 ∧
    leeEntry 1 0 ![] ![true] = -(1 / 2) ∧
    leeValue (fun l : (Smoothing.circles 0).Loop => l.elim0)
      (fun l : (Smoothing.circles 0).Loop => l.elim0)
      { Cobordism.id (Smoothing.circles 0) with closed := {3} } = 8 := by
  have s2 : ((√2 : ℝ) : ℂ) ^ (2 : ℤ) = 2 := by
    rw [zpow_two, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    simp
  have s4 : ((√2 : ℝ) : ℂ) ^ (4 : ℤ) = 4 := by
    rw [show (4 : ℤ) = 2 + 2 by rfl, zpow_add₀ (by simp), s2]
    norm_num
  have value : ∀ {O O' : Smoothing 0} (x : O.Loop → Bool) (y : O'.Loop → Bool)
      (C : Cobordism O O') (d e : ℤ) (w : GaussianInt),
      (Fintype.card O.Loop : ℤ) - Fintype.card O'.Loop - C.eulerChar = d →
      (Finset.univ.filter fun l => y l = true).card -
        ((Finset.univ.filter fun l => x l = true).card : ℤ) = e →
      cobordismValue x y C = w →
      leeValue x y C = ((√2 : ℝ) : ℂ) ^ d * Complex.I ^ e * GaussianInt.toComplex w :=
    fun x y C d e w hd he hw => by rw [leeValue, hd, he, hw]
  unfold leeEntry
  refine ⟨?_, ?_, fun b => ?_, ?_, ?_, fun b => ?_, fun b => ?_, ?_, ?_, ?_⟩
  · refine (value _ _ _ 2 0 1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).trans ?_
    rw [s2]
    simp
  · refine (value _ _ _ 2 (-1) ⟨0, -1⟩ (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).trans ?_
    rw [s2]
    simp [GaussianInt.toComplex_def, Complex.inv_I, mul_assoc]
  · refine mul_eq_zero_of_right _ ?_
    refine (congrArg _ ?_).trans (map_zero GaussianInt.toComplex)
    revert b
    decide +kernel
  · refine (value _ _ _ 0 0 1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).trans ?_
    simp
  · refine (value _ _ _ 0 1 ⟨0, -1⟩ (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).trans ?_
    simp [GaussianInt.toComplex_def]
  · refine mul_eq_zero_of_right _ ?_
    refine (congrArg _ ?_).trans (map_zero GaussianInt.toComplex)
    revert b
    decide +kernel
  · cases b
    · refine (value _ _ _ 0 0 1 (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans ?_
      simp
    · refine (value _ _ _ 0 (-1) ⟨0, 1⟩ (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans ?_
      simp [GaussianInt.toComplex_def, Complex.inv_I]
  · refine (value _ _ _ (-2) 0 1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).trans ?_
    rw [zpow_neg, s2]
    simp
  · refine (value _ _ _ (-2) 1 ⟨0, 1⟩ (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).trans ?_
    rw [zpow_neg, s2]
    simp [GaussianInt.toComplex_def, mul_assoc]
  · refine (value _ _ _ 4 0 2 (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).trans ?_
    rw [s4, map_ofNat]
    norm_num

/-- The rescaled value from its three factors. -/
theorem leeValue_eq (x : O.Loop → Bool) (y : O'.Loop → Bool) (C : Cobordism O O') (d e : ℤ)
    (w : GaussianInt)
    (hd : (Fintype.card O.Loop : ℤ) - Fintype.card O'.Loop - C.eulerChar = d)
    (he : (Finset.univ.filter fun l => y l = true).card -
        ((Finset.univ.filter fun l => x l = true).card : ℤ) = e)
    (hw : cobordismValue x y C = w) :
    leeValue x y C = ((√2 : ℝ) : ℂ) ^ d * Complex.I ^ e * GaussianInt.toComplex w := by
  rw [leeValue, hd, he, hw]

/-- The colours in Lee's space with the basis `v₊`, `v₋` (`false`, `true`): `a = v₋ + v₊` and
`b = v₋ - v₊`. -/
def colourVector (x c : Bool) : ℂ :=
  if x && !c then -1 else 1

/-- The product of two colours. -/
theorem leeEntry_mul (x y z : Bool) : leeEntry 1 2 ![x, y] ![z] =
    if x = z ∧ y = z then (if z then -2 else 2) else 0 := by
  have s2 : ((√2 : ℝ) : ℂ) ^ (2 : ℤ) = 2 := by
    rw [zpow_two, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    simp
  by_cases h : x = z ∧ y = z
  · obtain ⟨rfl, rfl⟩ := h
    cases y
    · refine (leeValue_eq _ _ _ 2 0 1 (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans ?_
      rw [s2]
      simp
    · refine (leeValue_eq _ _ _ 2 (-1) ⟨0, -1⟩ (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans ?_
      rw [s2]
      simp [GaussianInt.toComplex_def, Complex.inv_I, mul_assoc]
  · rw [if_neg h]
    refine mul_eq_zero_of_right _ ((congrArg _ ?_).trans (map_zero GaussianInt.toComplex))
    revert x y z
    decide +kernel

/-- The coproduct of a colour. -/
theorem leeEntry_comul (x y z : Bool) : leeEntry 2 1 ![x] ![y, z] =
    if y = x ∧ z = x then 1 else 0 := by
  by_cases h : y = x ∧ z = x
  · obtain ⟨rfl, rfl⟩ := h
    cases z
    · refine (leeValue_eq _ _ _ 0 0 1 (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans ?_
      simp
    · refine (leeValue_eq _ _ _ 0 1 ⟨0, -1⟩ (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans ?_
      simp [GaussianInt.toComplex_def]
  · rw [if_neg h]
    refine mul_eq_zero_of_right _ ((congrArg _ ?_).trans (map_zero GaussianInt.toComplex))
    revert x y z
    decide +kernel

/-- **Lee's algebra.** On the space with the basis `v₊`, `v₋` the rescaled values are the maps `m′`
and `Δ′` of the library's Lee complex, read in the basis `a`, `b` of the colours. -/
theorem lee_algebra :
    (∀ x y c, ∑ p, ∑ q, colourVector x p * colourVector y q * (KhovanovB.leeMulCoeff p q c : ℂ) =
      ∑ z, leeEntry 1 2 ![x, y] ![z] * colourVector z c) ∧
    ∀ x q r, ∑ p, colourVector x p * (KhovanovB.leeComulCoeff p q r : ℂ) =
      ∑ y, ∑ z, leeEntry 2 1 ![x] ![y, z] * (colourVector y q * colourVector z r) := by
  simp only [leeEntry_mul, leeEntry_comul, Fintype.sum_bool]
  constructor <;> intro a b c <;> cases a <;> cases b <;> cases c <;>
    norm_num [colourVector, KhovanovB.leeMulCoeff, KhovanovB.leeComulCoeff]

/-- A sphere has the value zero. -/
theorem sphere :
    cobordismValue (fun l : (Smoothing.circles 0).Loop => l.elim0)
      (fun l : (Smoothing.circles 0).Loop => l.elim0) (Cobordism.elementary 0 0) = 0 := by
  decide +kernel

/-- The empty cobordism has the value one. -/
theorem value_empty :
    colourValue (fun l : (Smoothing.circles 0).Loop => l.elim0)
      (fun l : (Smoothing.circles 0).Loop => l.elim0)
      (Finsupp.single (Cobordism.id (Smoothing.circles 0)) 1 :
        Cob3.freeOf (Smoothing.circles 0) ⟶ Cob3.freeOf (Smoothing.circles 0)) = 1 := by
  rw [colourValue_single, one_smul]
  decide +kernel

/-- Values multiply like matrices when cobordisms are glued. -/
theorem value_comp : ∀ {O O' O'' : Smoothing 0} (x : O.Loop → Bool) (z : O''.Loop → Bool)
    (C : Cobordism O O') (C' : Cobordism O' O''),
    cobordismValue x z (C.comp C') =
      ∑ y : O'.Loop → Bool, cobordismValue x y C * cobordismValue y z C' :=
  fun x z C C' => cobordismValue_comp C C' x z

/-- The value depends only on the class modulo `S`, `T` and `4Tu`. -/
theorem value_descends : ∀ {O O' : Smoothing 0} (x : O.Loop → Bool) (y : O'.Loop → Bool)
    {f g : Cob3.freeOf O ⟶ Cob3.freeOf O'},
    (Cob3l.quotient 0).map f = (Cob3l.quotient 0).map g →
      colourValue x y f = colourValue x y g := by
  intro O O' x y f g h
  exact colourValue_congr x y h

/-- The identity has the value one between equal colourings. -/
theorem value_id : ∀ (O : Smoothing 0) (x : O.Loop → Bool),
    colourValue x x (𝟙 (Cob3.freeOf O)) = 1 :=
  colourValue_id

end Export.ColourValueSanity

end
