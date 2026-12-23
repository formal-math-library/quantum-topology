import Canon.Lemmas.ComplementaryLemmas.Localization.IdentityIntertwining
import Canon.Lemmas.ComplementaryLemmas.Localization.Skyscraper

/-!
# The intertwining functor on a group

For the trivial subgroup of an affine group `G` the orbit of the pair of the unit and `w` is the
graph of the right translation by `w`. The intertwining functor is the pull-back along this
translation.

## Main results

* `BeilinsonBernstein.IntertwiningData.exists_equiv_I_bot`
-/

universe u

noncomputable section

open CategoryTheory HopfAlgebra
open scoped ModuleCat

namespace ComplementaryLemmas.RegularFunctions

variable {k G : Type u} [Field k] [Group G] {S : RegularFunctions k G}

/-- The trivial group acts algebraically. -/
theorem algebraicPart_bot_eq_top (M : ModuleCat.{u} (S.EquivariantOperators (⊥ : Subgroup G))) :
    algebraicPart M = ⊤ := by
  refine top_le_iff.1 (le_sSup fun x _ ↦ ⟨1, fun _ ↦ 1, fun _ ↦ x, fun _ ↦ trivial, fun b ↦ ?_⟩)
  rw [Subsingleton.elim b 1, map_one, Fin.sum_univ_one, map_one, one_smul]
  rfl

theorem bijective_firstProjection_bot (w : G) :
    Function.Bijective (S.firstProjection ⊥ w) := by
  refine ⟨fun x y h ↦ SkewMonoidAlgebra.coeff_injective (Finsupp.mapDomain_injective
    (Subgroup.inclusion_injective inf_le_left) ?_), fun x ↦ ?_⟩
  · exact (SkewMonoidAlgebra.coeff_mapDomain ..).symm.trans
      ((congrArg SkewMonoidAlgebra.coeff h).trans (SkewMonoidAlgebra.coeff_mapDomain ..))
  · induction x using SkewMonoidAlgebra.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | single b P =>
      refine ⟨SkewMonoidAlgebra.single 1 P, SkewMonoidAlgebra.mapDomain_single.trans ?_⟩
      rw [Subsingleton.elim b 1]
      rfl
    | add x y hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x + y, map_add _ _ _⟩

variable (S) in
/-- The right translation by `w` on the differential operators on `G`. -/
def conjugateOperators (w : G) :
    S.EquivariantOperators (⊥ : Subgroup G) →+* S.EquivariantOperators (⊥ : Subgroup G) :=
  (S.secondProjection ⊥ w).comp
    (RingEquiv.ofBijective _ (bijective_firstProjection_bot w)).symm.toRingHom

theorem conjugateOperators_ofOperator (w : G) (P : S.Operators) :
    S.conjugateOperators w (S.ofOperator ⊥ P) = S.ofOperator ⊥ (w⁻¹ • P) := by
  have h : S.firstProjection ⊥ w (SkewMonoidAlgebra.single 1 P) = S.ofOperator ⊥ P :=
    SkewMonoidAlgebra.mapDomain_single
  refine (congrArg (S.secondProjection ⊥ w) ((RingEquiv.symm_apply_eq _).2 h.symm)).trans ?_
  refine (SkewMonoidAlgebra.liftNC_single _ _ 1 P).trans ?_
  exact (congrArg (_ * ·) (map_one ((S.ofGroup ⊥).comp (conjugation ⊥ w)))).trans (mul_one _)

theorem secondProjection_eq_comp (w : G) :
    S.secondProjection ⊥ w = (S.conjugateOperators w).comp (S.firstProjection ⊥ w) :=
  RingHom.ext fun x ↦ congrArg (S.secondProjection ⊥ w)
    ((RingEquiv.ofBijective _ (bijective_firstProjection_bot w)).symm_apply_apply x).symm

/-- For the trivial subgroup the functor `p₁_* p₂^*` is the pull-back along the right translation by
`w`. -/
def correspondenceBotIso (w : G) (M : ModuleCat.{u} (S.EquivariantOperators (⊥ : Subgroup G))) :
    (S.correspondence ⊥ w).obj M ≅ (ModuleCat.restrictScalars (S.conjugateOperators w)).obj M :=
  (algebraicPartFunctor S ⊥).mapIso ((ModuleCat.coextendScalars _).mapIso
      ((ModuleCat.restrictScalarsComp' _ _ _ (secondProjection_eq_comp w)).app M) ≪≫
    (coextendRestrictIso _ (bijective_firstProjection_bot w).2 _).symm) ≪≫
    ((LinearEquiv.ofEq _ _ (algebraicPart_bot_eq_top _)).trans Submodule.topEquiv).toModuleIso

/-- On the pull-back along the right translation by `w` the differential operators act through
conjugation. -/
theorem exists_equiv_of_iso {w : G} {M N : ModuleCat.{u} (S.EquivariantOperators (⊥ : Subgroup G))}
    (e : N ≅ (ModuleCat.restrictScalars (S.conjugateOperators w)).obj M) :
    ∃ e : N ≃+ M, ∀ P x, e (operator N P x) = operator M (w⁻¹ • P) (e x) := by
  let e' : N ≃+ M := e.toLinearEquiv.toAddEquiv
  have h (r : S.EquivariantOperators (⊥ : Subgroup G)) (x : N) : e' (r • x) =
    S.conjugateOperators w r • e' x := e.hom.hom.map_smul r x
  refine ⟨e', fun P x ↦ ?_⟩
  refine (h (S.ofOperator ⊥ P) x).trans ?_
  rw [conjugateOperators_ofOperator]
  rfl

end ComplementaryLemmas.RegularFunctions

namespace BeilinsonBernstein.IntertwiningData

open ComplementaryLemmas ComplementaryLemmas.RegularFunctions

variable {k G : Type u} [Field k] [Group G] {S : RegularFunctions k G}
  (T : IntertwiningData S (⊥ : Subgroup G))

/-- For the trivial subgroup the intertwining functor of `w` is the pull-back along the right
translation by `w`. -/
theorem exists_equiv_I_bot (V : TwistedModules S ⊥ T.source) :
    ∃ e : (T.I.obj V).obj ≃+ V.obj,
      ∀ P x, e (operator _ P x) = operator V.obj (T.w⁻¹ • P) (e x) :=
  exists_equiv_of_iso (twistedQuotientIso (isTwisted_bot _ _) ≪≫ correspondenceBotIso T.w V.obj)

end BeilinsonBernstein.IntertwiningData
