/-
Values of functors at identities and non-zero vectors over the trivial net, for small examples.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.OperationsExist
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectVacuum.IsDefect
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.CanonicalUnitary
import Canon.Lemmas.VonNeumann.ScalarBimodule

/-!
# Values at identities over the trivial net

A morphism that is the image of an identity, read through equal objects, is an identity, and so
the canonical unitary in a value at an identity is trivial. Over the trivial net the standard
forms are lines, and a fusion over them has a non-zero vector for each pair of non-zero vectors.
These decide small examples of the structure functors.

## Main results

* `FieldTheoryResults.ConformalNets.nonempty_operations`: operations exist.
* `FieldTheoryResults.ConformalNets.exists_tmul_ne_zero`: fusions over scalars are not zero.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra
open scoped InnerProductSpace

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- Operations on nets, defects and sectors exist. -/
theorem nonempty_operations : Nonempty Operations :=
  nonempty_operations_of_isDefect fun {A B C} D E {F} φ => by
    have := D.separable BiInterval.standard
    have := E.separable BiInterval.standard
    exact isDefect_fusion A.isConformal B.isConformal C.isConformal B.isFinite φ.some D.isDefect
      E.isDefect

/-- The image of an identity, seen between equal objects, is the identity. -/
theorem eq_id_of_map_id {J C : Type*} [Category J] [Category C] {F : J ⥤ C} {x : J} {Y : C}
    {h : Y ⟶ Y} {hX hY : F.obj x = Y} (e : F.map (𝟙 x) ≫ eqToHom hY = eqToHom hX ≫ h) :
    h = 𝟙 Y := by
  subst hX
  simpa using e.symm

/-- The canonical unitary over an identity is the identity. -/
theorem IsCanonicalUnitary.apply_of_id {M : VonNeumannAlgCat.{0}} {S : StandardForm M.alg}
    {W : S.space ≃ₗᵢ[ℂ] S.space} (h : IsCanonicalUnitary S S (NormalStarAlgHom.id M.alg) W)
    (v : S.space) : W v = v := by
  obtain rfl := h.unique Function.bijective_id (isCanonicalUnitary_id S)
  rfl

/-- The algebras of the trivial net and of its identity defect are scalar. -/
theorem isScalar_trivial (I : Interval) : IsScalar (FiniteNet.trivial.net.alg I).alg :=
  ScalarBimodule.isScalar

/-- A standard form of a half of the identity defect of the trivial net has a unit vector. -/
theorem exists_unit_trivial
    (S : StandardForm ((Defect.identity FiniteNet.trivial).net.alg BiInterval.standard).alg) :
    ∃ v : S.space, ‖v‖ = 1 :=
  have : Nontrivial ((Defect.identity FiniteNet.trivial).net.alg BiInterval.standard).space :=
    inferInstanceAs (Nontrivial ℂ)
  IsScalar.exists_norm_eq_one S

/-- A vector of a complex space that equals its negative is zero. -/
theorem eq_zero_of_eq_neg {V : Type*} [AddCommGroup V] [Module ℂ V] {v : V} (h : v = -v) :
    v = 0 := by
  have h2 : (2 : ℂ) • v = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 h
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- A fusion over scalars of two bimodules with non-zero vectors is not zero. -/
theorem exists_tmul_ne_zero {M N P : VonNeumannAlgCat.{0}} (hN : IsScalar N.alg)
    {T : StandardForm N.alg} {X : Bimodule M.alg N.alg} {Y : Bimodule N.alg P.alg}
    (R : RelativeTensorProduct T X Y) {v : T.space} (hv : ‖v‖ = 1) {x : X.space} (hx : x ≠ 0)
    {y : Y.space} (hy : y ≠ 0) : R.tmul (hN.vector T X v x) y ≠ 0 := fun h0 => by
  have h := hN.inner_tmul R hv (hN.vector T X v x) (hN.vector T X v x) y y
  rw [h0, inner_zero_left, eq_comm, mul_eq_zero] at h
  have e : (hN.vector T X v x : T.space →L[ℂ] X.space) v = x := by
    rw [hN.vector_apply, inner_self_eq_norm_sq_to_K, hv]
    simp
  rw [e, inner_self_eq_zero, inner_self_eq_zero] at h
  exact h.elim hx hy

/-- In a fusion over scalars a vector and its negative on either side give different vectors. -/
theorem tmul_ne_tmul_neg {M N P : VonNeumannAlgCat.{0}} (hN : IsScalar N.alg)
    {T : StandardForm N.alg} {X : Bimodule M.alg N.alg} {Y : Bimodule N.alg P.alg}
    (R : RelativeTensorProduct T X Y) {v : T.space} (hv : ‖v‖ = 1) {x : X.space} (hx : x ≠ 0)
    {y : Y.space} (hy : y ≠ 0) :
    R.tmul (hN.vector T X v x) y ≠ R.tmul (hN.vector T X v x) (-y) ∧
      R.tmul (hN.vector T X v x) y ≠ R.tmul (-hN.vector T X v x) y := by
  have e : (hN.vector T X v x : T.space →L[ℂ] X.space) v = x := by
    rw [hN.vector_apply, inner_self_eq_norm_sq_to_K, hv]
    simp
  have hp : ⟪x, x⟫_ℂ * ⟪y, y⟫_ℂ ≠ 0 :=
    mul_ne_zero (inner_self_ne_zero.2 hx) (inner_self_ne_zero.2 hy)
  refine ⟨fun h => hp (eq_zero_of_eq_neg ?_), fun h => hp (eq_zero_of_eq_neg ?_)⟩ <;>
    have h' := congrArg (fun z => ⟪R.tmul (hN.vector T X v x) y, z⟫_ℂ) h <;>
    simp only [hN.inner_tmul R hv, Submodule.coe_neg, ContinuousLinearMap.neg_apply, e,
      inner_neg_right, mul_neg, neg_mul] at h' <;>
    exact h'

end FieldTheoryResults.ConformalNets

end
