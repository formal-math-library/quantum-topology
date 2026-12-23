import Canon.Lemmas.ComplementaryLemmas.Localization.Coextension
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.DerivativeFormula
import Canon.RepresentationTheory.Lie.Localization.Intertwining

/-!
# The intertwining functor of the unit

The orbit of a pair of equal points of `G/B` is the diagonal, so the intertwining functor of the
unit of `G` is isomorphic to the identity.

## Main results

* `BeilinsonBernstein.IntertwiningData.identityIso`
-/

universe u

noncomputable section

open CategoryTheory HopfAlgebra
open scoped ModuleCat

namespace ComplementaryLemmas.RegularFunctions

variable {k G : Type u} [Field k] [Group G] {S : RegularFunctions k G} {B : Subgroup G}

variable {χ : Module.Dual k (PointDerivation k (S.restrict B).Ring)}
  {M : ModuleCat.{u} (S.EquivariantOperators B)}

/-- `B` acts algebraically on a module over twisted differential operators. -/
theorem isAlgebraicOn_top (h : S.isTwisted B χ M) : IsAlgebraicOn (M := M) ⊤ := fun x _ ↦ by
  obtain ⟨n, f, y, hy, -⟩ := isAlgebraic_iff_forall_exists_sum.1 h x
  exact ⟨n, f, y, fun _ ↦ trivial, hy⟩

theorem algebraicPart_eq_top (h : S.isTwisted B χ M) : algebraicPart M = ⊤ :=
  top_le_iff.1 (le_sSup (isAlgebraicOn_top h))

theorem twistedRelations_eq_bot (h : S.isTwisted B χ M) : twistedRelations χ M = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨x, n, f, y, η, hx, rfl⟩
  exact sub_eq_zero.2 (IsAlgebraic.derivative_apply h hx η).symm

/-- The largest twisted quotient of a module over twisted differential operators is the module. -/
def twistedQuotientIso (h : S.isTwisted B χ M) : (twistedQuotient χ).obj M ≅ M :=
  (Submodule.quotEquivOfEqBot _ (twistedRelations_eq_bot h)).toModuleIso

/-- The largest algebraic part of a module over twisted differential operators is the module. -/
def algebraicPartIso (h : S.isTwisted B χ M) : (algebraicPartFunctor S B).obj M ≅ M :=
  ((LinearEquiv.ofEq _ _ (algebraicPart_eq_top h)).trans Submodule.topEquiv).toModuleIso

variable (S B)

theorem firstProjection_single (w : G) (b : pairStabilizer B w) (P : S.Operators) :
    S.firstProjection B w (SkewMonoidAlgebra.single b P) =
      SkewMonoidAlgebra.single (Subgroup.inclusion inf_le_left b) P :=
  SkewMonoidAlgebra.mapDomain_single

theorem secondProjection_single (w : G) (b : pairStabilizer B w) (P : S.Operators) :
    S.secondProjection B w (SkewMonoidAlgebra.single b P) =
      SkewMonoidAlgebra.single (conjugation B w b) (w⁻¹ • P) := by
  refine (SkewMonoidAlgebra.liftNC_single _ _ b P).trans ?_
  refine (SkewMonoidAlgebra.single_mul_single).trans ?_
  rw [one_mul, smul_one, mul_one]
  rfl

theorem firstProjection_one_surjective : Function.Surjective (S.firstProjection B 1) := by
  intro x
  induction x using SkewMonoidAlgebra.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | single b P => exact ⟨SkewMonoidAlgebra.single ⟨b, b.2, by simp⟩ P, firstProjection_single ..⟩
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add _ _ _⟩

theorem secondProjection_one : S.secondProjection B 1 = S.firstProjection B 1 := by
  refine RingHom.coe_addMonoidHom_injective (SkewMonoidAlgebra.addHom_ext fun b P ↦ ?_)
  refine (secondProjection_single ..).trans (Eq.trans ?_ (firstProjection_single ..).symm)
  have hb : (conjugation B 1 b : G) = b := by simp [conjugation]
  exact congrArg₂ SkewMonoidAlgebra.single (Subtype.ext hb) (by rw [inv_one, one_smul])

/-- For the unit of `G` the functor `p₁_* p₂^*` is the identity. -/
def correspondenceOneIso {M : ModuleCat.{u} (S.EquivariantOperators B)} (h : S.isTwisted B χ M) :
    (S.correspondence B 1).obj M ≅ M :=
  (algebraicPartFunctor S B).mapIso (((ModuleCat.coextendScalars (S.firstProjection B 1)).mapIso
    (eqToIso (by rw [secondProjection_one]))).trans
      (coextendRestrictIso _ (firstProjection_one_surjective S B) M).symm) ≪≫ algebraicPartIso h

end ComplementaryLemmas.RegularFunctions

namespace BeilinsonBernstein.IntertwiningData

open ComplementaryLemmas ComplementaryLemmas.RegularFunctions

variable {k G : Type u} [Field k] [Group G] {S : RegularFunctions k G} {B : Subgroup G}
  (T : IntertwiningData S B)

/-- If `w` is the unit, then `wλ` is `λ`. -/
theorem target_eq_source (hw : T.w = 1) : T.target = T.source :=
  LinearMap.ext fun η ↦ T.target_adjoint η η (by rw [hw, map_one]; rfl)

/-- The intertwining functor of the unit is the identity. -/
def identityIso (hw : T.w = 1) (V : TwistedModules S B T.source) : (T.I.obj V).obj ≅ V.obj := by
  refine (twistedQuotient _).mapIso
    (eqToIso (by rw [hw]; rfl) ≪≫ correspondenceOneIso S B V.property) ≪≫ twistedQuotientIso ?_
  rw [T.target_eq_source hw]
  exact V.property

end BeilinsonBernstein.IntertwiningData
