import Canon.Lemmas.Bicategory.GradedWords.Pentagon
import Canon.Lemmas.Bicategory.GradedWords.TwistedSpherical
import Canon.Lemmas.DouglasReutter.LineState

/-!
# Identity associators of a constant line state

When every triangle carries the line of one element `g`, the two words at a tetrahedron
coincide, so each associator state space, of either sign, contains an identity matrix.  The
pentagonator endomorphisms of five identity matrices then consist of the interchanger alone:
their traces are the value `c g g` of the bicharacter and its inverse, times the dimensions
of the three lines of the source word for the pivotal structure twisted by a character.

## Main definitions and results

* `DouglasReutter.constVec c g s κ`: the identity matrix in the associator state space of
  sign `s`.
* `DouglasReutter.backTrace_pentagonPos_constVec`,
  `DouglasReutter.backTrace_pentagonNeg_constVec`: the traces.
* `DouglasReutter.backTraceT_pentagonPos_constVec`,
  `DouglasReutter.backTraceT_pentagonNeg_constVec`: the traces of the twisted structures.
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex GradedWords

universe v u u₁

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]
  (c : Bichar G k) {V : Type u₁} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- The identity matrix in the associator state space of sign `s` of the state that labels
every triangle with the line of `g`. -/
def constVec (g : G) : (s : Bool) → (κ : K.OrdTetrahedron) →
    (lineState c K fun _ => g).AssocSpace s κ
  | true, κ => eqToHom (leftAssoc_lineState_const c g κ)
  | false, κ => eqToHom (leftAssoc_lineState_const c g κ).symm

/-- The identity matrix of either sign has the entry `1` at the multi-index of the two
words. -/
theorem toFun_constVec_true (g : G) (κ : K.OrdTetrahedron) :
    Hom.toFun (constVec c g true κ : (lineState c K fun _ => g).AssocSpace true κ)
      ([(g, 0)] ++ [(g, 0)]) ([(g, 0)] ++ [(g, 0)]) = 1 :=
  toFun_eqToHom_self (leftAssoc_lineState_const c g κ) (mem_Ix_leftAssoc_lineState_const c g κ)

/-- The identity matrix in the negative associator state space has the entry `1` at the
multi-index of the two words. -/
theorem toFun_constVec_false (g : G) (κ : K.OrdTetrahedron) :
    Hom.toFun (constVec c g false κ : (lineState c K fun _ => g).AssocSpace false κ)
      ([(g, 0)] ++ [(g, 0)]) ([(g, 0)] ++ [(g, 0)]) = 1 :=
  toFun_eqToHom_self (leftAssoc_lineState_const c g κ).symm
    (mem_Ix_rightAssoc_lineState_const c g κ)

variable (g : G) (ξ : K.OrdFourSimplex)

variable [IsAlgClosed k] (h : (semistrict c).IsPrefusion k)

/-- The trace of the pentagonator endomorphism of a positive 4-simplex on identity matrices is
the value of the bicharacter. -/
theorem backTrace_pentagonPos_constVec :
    h.endUnitEquiv ((pivotal c).backTrace (pentagonPos (semistrict c)
      ((lineState c K fun _ => g).hom ξ.face4.face3)
      ((lineState c K fun _ => g).hom ξ.face4.face0)
      ((lineState c K fun _ => g).hom ξ.face0.face0)
      ((lineState c K fun _ => g).hom ξ.face4.face2)
      ((lineState c K fun _ => g).hom ξ.face4.face1)
      ((lineState c K fun _ => g).hom ξ.face0.face2)
      ((lineState c K fun _ => g).hom ξ.face0.face1)
      ((lineState c K fun _ => g).hom ξ.face2.face2)
      ((lineState c K fun _ => g).hom ξ.face3.face1)
      ((lineState c K fun _ => g).hom ξ.face1.face1)
      ((semistrict c).interchange ((lineState c K fun _ => g).hom ξ.face4.face3)
        ((lineState c K fun _ => g).hom ξ.face0.face0)).hom
      (constVec c g true ξ.face4) (constVec c g true ξ.face2) (constVec c g true ξ.face0)
      (constVec c g false ξ.face3) (constVec c g false ξ.face1))) = c g g := by
  have hx := Ix_lineState_hom (K := K) c fun _ => g
  refine (endUnitEquiv_backTrace_pentagonPos c _ _ _ _ _ _ _ _ _ _ (hx _) (hx _) (hx _) (hx _)
    (hx _) (hx _) (hx _) (hx _) (hx _) (hx _) h _ _ _ _ _).trans ?_
  rw [toFun_constVec_true, toFun_constVec_true, toFun_constVec_true, toFun_constVec_false,
    toFun_constVec_false, deg_singleton, one_mul, one_mul, one_mul, one_mul, mul_one]

/-- The trace of the pentagonator endomorphism of a negative 4-simplex on identity matrices is
the inverse of the value of the bicharacter. -/
theorem backTrace_pentagonNeg_constVec :
    h.endUnitEquiv ((pivotal c).backTrace (pentagonNeg (semistrict c)
      ((lineState c K fun _ => g).hom ξ.face4.face3)
      ((lineState c K fun _ => g).hom ξ.face4.face0)
      ((lineState c K fun _ => g).hom ξ.face0.face0)
      ((lineState c K fun _ => g).hom ξ.face4.face2)
      ((lineState c K fun _ => g).hom ξ.face4.face1)
      ((lineState c K fun _ => g).hom ξ.face0.face2)
      ((lineState c K fun _ => g).hom ξ.face0.face1)
      ((lineState c K fun _ => g).hom ξ.face2.face2)
      ((lineState c K fun _ => g).hom ξ.face3.face1)
      ((lineState c K fun _ => g).hom ξ.face1.face1)
      ((semistrict c).interchange ((lineState c K fun _ => g).hom ξ.face4.face3)
        ((lineState c K fun _ => g).hom ξ.face0.face0)).inv
      (constVec c g true ξ.face1) (constVec c g true ξ.face3) (constVec c g false ξ.face0)
      (constVec c g false ξ.face2) (constVec c g false ξ.face4))) = (c g g)⁻¹ := by
  have hx := Ix_lineState_hom (K := K) c fun _ => g
  refine (endUnitEquiv_backTrace_pentagonNeg c _ _ _ _ _ _ _ _ _ _ (hx _) (hx _) (hx _) (hx _)
    (hx _) (hx _) (hx _) (hx _) (hx _) (hx _) h _ _ _ _ _).trans ?_
  rw [toFun_constVec_true, toFun_constVec_true, toFun_constVec_false, toFun_constVec_false,
    toFun_constVec_false, deg_singleton, one_mul, mul_one, mul_one, mul_one, mul_one]

variable (χ : AddChar G k) (hχ : ∀ g, χ g ^ 4 = 1)

/-- The twisted trace of a 2-endomorphism of the source word of the pentagonator is its entry
times the product of the dimensions of the three lines. -/
theorem backTraceT_pentagonSource
    (α : pentagonSource (semistrict c) ((lineState c K fun _ => g).hom ξ.face4.face3)
      ((lineState c K fun _ => g).hom ξ.face4.face1)
      ((lineState c K fun _ => g).hom ξ.face1.face1) ⟶
      pentagonSource (semistrict c) ((lineState c K fun _ => g).hom ξ.face4.face3)
      ((lineState c K fun _ => g).hom ξ.face4.face1)
      ((lineState c K fun _ => g).hom ξ.face1.face1)) :
    h.endUnitEquiv ((pivotalT c χ hχ).backTrace α) =
      (χ g ^ 2) ^ 3 * Hom.toFun α ([(g, 0)] ++ ([(g, 0)] ++ [(g, 0)]))
        ([(g, 0)] ++ ([(g, 0)] ++ [(g, 0)])) := by
  have hx := Ix_lineState_hom (K := K) c fun _ => g
  rw [endUnitEquiv_backTraceT, letters_pentagonSource,
    Ix_append_eq_singleton (hx _) (Ix_append_eq_singleton (hx _) (hx _)), Finset.sum_singleton,
    char_neg_mul_char_neg_of_pow_four hχ, deg_append, deg_append, deg_singleton,
    AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  ring

/-- The twisted trace of the pentagonator endomorphism of a positive 4-simplex on identity
matrices. -/
theorem backTraceT_pentagonPos_constVec :
    h.endUnitEquiv ((pivotalT c χ hχ).backTrace (pentagonPos (semistrict c)
      ((lineState c K fun _ => g).hom ξ.face4.face3)
      ((lineState c K fun _ => g).hom ξ.face4.face0)
      ((lineState c K fun _ => g).hom ξ.face0.face0)
      ((lineState c K fun _ => g).hom ξ.face4.face2)
      ((lineState c K fun _ => g).hom ξ.face4.face1)
      ((lineState c K fun _ => g).hom ξ.face0.face2)
      ((lineState c K fun _ => g).hom ξ.face0.face1)
      ((lineState c K fun _ => g).hom ξ.face2.face2)
      ((lineState c K fun _ => g).hom ξ.face3.face1)
      ((lineState c K fun _ => g).hom ξ.face1.face1)
      ((semistrict c).interchange ((lineState c K fun _ => g).hom ξ.face4.face3)
        ((lineState c K fun _ => g).hom ξ.face0.face0)).hom
      (constVec c g true ξ.face4) (constVec c g true ξ.face2) (constVec c g true ξ.face0)
      (constVec c g false ξ.face3) (constVec c g false ξ.face1))) =
        (χ g ^ 2) ^ 3 * c g g := by
  have hx := Ix_lineState_hom (K := K) c fun _ => g
  refine (backTraceT_pentagonSource c g ξ h χ hχ _).trans (congrArg ((χ g ^ 2) ^ 3 * ·) ?_)
  refine (toFun_pentagonPos_of_Ix_eq_singleton c _ _ _ _ _ _ _ _ _ _ (hx _) (hx _) (hx _)
    (hx _) (hx _) (hx _) (hx _) (hx _) (hx _) (hx _) _ _ _ _ _).trans ?_
  rw [toFun_constVec_true, toFun_constVec_true, toFun_constVec_true, toFun_constVec_false,
    toFun_constVec_false, deg_singleton, one_mul, one_mul, one_mul, one_mul, mul_one]

/-- The twisted trace of the pentagonator endomorphism of a negative 4-simplex on identity
matrices. -/
theorem backTraceT_pentagonNeg_constVec :
    h.endUnitEquiv ((pivotalT c χ hχ).backTrace (pentagonNeg (semistrict c)
      ((lineState c K fun _ => g).hom ξ.face4.face3)
      ((lineState c K fun _ => g).hom ξ.face4.face0)
      ((lineState c K fun _ => g).hom ξ.face0.face0)
      ((lineState c K fun _ => g).hom ξ.face4.face2)
      ((lineState c K fun _ => g).hom ξ.face4.face1)
      ((lineState c K fun _ => g).hom ξ.face0.face2)
      ((lineState c K fun _ => g).hom ξ.face0.face1)
      ((lineState c K fun _ => g).hom ξ.face2.face2)
      ((lineState c K fun _ => g).hom ξ.face3.face1)
      ((lineState c K fun _ => g).hom ξ.face1.face1)
      ((semistrict c).interchange ((lineState c K fun _ => g).hom ξ.face4.face3)
        ((lineState c K fun _ => g).hom ξ.face0.face0)).inv
      (constVec c g true ξ.face1) (constVec c g true ξ.face3) (constVec c g false ξ.face0)
      (constVec c g false ξ.face2) (constVec c g false ξ.face4))) =
        (χ g ^ 2) ^ 3 * (c g g)⁻¹ := by
  have hx := Ix_lineState_hom (K := K) c fun _ => g
  refine (backTraceT_pentagonSource c g ξ h χ hχ _).trans (congrArg ((χ g ^ 2) ^ 3 * ·) ?_)
  refine (toFun_pentagonNeg_of_Ix_eq_singleton c _ _ _ _ _ _ _ _ _ _ (hx _) (hx _) (hx _)
    (hx _) (hx _) (hx _) (hx _) (hx _) (hx _) (hx _) _ _ _ _ _).trans ?_
  rw [toFun_constVec_true, toFun_constVec_true, toFun_constVec_false, toFun_constVec_false,
    toFun_constVec_false, deg_singleton, one_mul, mul_one, mul_one, mul_one, mul_one]

/-- The dimension of the source word of the pentagonator for the twisted pivotal structure is
the product of the dimensions of its three lines. -/
theorem dimT_pentagonSource :
    h.dim (pivotalT c χ hχ) (pentagonSource (semistrict c)
      ((lineState c K fun _ => g).hom ξ.face4.face3)
      ((lineState c K fun _ => g).hom ξ.face4.face1)
      ((lineState c K fun _ => g).hom ξ.face1.face1)
      ) = (χ g ^ 2) ^ 3 := by
  have hx := Ix_lineState_hom (K := K) c fun _ => g
  refine (backTraceT_pentagonSource c g ξ h χ hχ _).trans ?_
  refine (congrArg ((χ g ^ 2) ^ 3 * ·) ?_).trans (mul_one _)
  refine toFun_eqToHom_self (rfl : pentagonSource (semistrict c) _ _ _ = _) ?_
  rw [letters_pentagonSource,
    Ix_append_eq_singleton (hx _) (Ix_append_eq_singleton (hx _) (hx _))]
  exact Finset.mem_singleton_self _

end DouglasReutter
