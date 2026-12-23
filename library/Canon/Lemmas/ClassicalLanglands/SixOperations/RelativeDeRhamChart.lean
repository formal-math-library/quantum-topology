import Canon.DerivedGeometry.DModules
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Localization
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamFrame
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamSheafExt
import Canon.Lemmas.LanglandsStatement.Semipurity.OpenAcyclic

/-!
# Ext out of the operators on a chart modulo some coordinate derivations

On an affine open `U` with coordinates of a scheme over a field of characteristic zero, some of the
coordinate derivations are locally a regular sequence on the right of the sheaf of differential
operators, so for every quasi-coherent module `M` on whose sections over `U` they are regular on
the left, `Ext^q(D_U / ∑ D_U ∂_l, M)` is `M(U) / ∑ ∂_l M(U)` in degree `d` and zero elsewhere. On
a product, with the derivations of the fibre, the first argument is the transfer module of the
projection.

## Main results

* `RelativeDeRham.isLocallyRightRegular_op`.
* `RelativeDeRham.ext_chart_eq_zero`, `RelativeDeRham.chartTopEquiv`.
-/

noncomputable section

universe w u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry TopologicalSpace
  Opposite

namespace ClassicalLanglands.SixOperations.RelativeDeRham

open RightQuotient SheafRightQuotient

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  {U : X.left.Opens} (hU : IsAffineOpen U) {n d : ℕ}

attribute [local instance] sectionsAlgebra

variable (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (e : Fin d → Fin n)

/-- The chosen coordinate derivations, as sections of the sheaf of operators. -/
abbrev chartOps : Fin d → (differentialOperatorSheaf X).obj.obj (op U) :=
  ops (differentialFrameOn X hU c) e

/-- Commuting does not depend on the name of the ring. -/
private theorem commute_of_ringCat_eq {D : Type u} [Ring D] {C : RingCat.{u}}
    (hC : RingCat.of D = C) {a b : D} {a' b' : C} (ha : HEq a a') (hb : HEq b b')
    (h : Commute a b) : Commute a' b' := by
  subst hC
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  exact h

theorem commute_chartOps (l l' : Fin d) : Commute (chartOps X hU c e l) (chartOps X hU c e l') :=
  commute_of_ringCat_eq (by rfl) (by exact HEq.rfl) (by exact HEq.rfl)
    (commute_ops (differentialFrameOn X hU c) e l l')

/-- Regularity on the right does not depend on the name of the ring. -/
private theorem isRightRegular_of_ringCat_eq {D : Type u} [Ring D] {C : RingCat.{u}}
    (hC : RingCat.of D = C) {a : Fin d → D} {b : Fin d → C} (h : HEq a b)
    (ha : RightQuotient.IsRightRegular a) : RightQuotient.IsRightRegular b := by
  subst hC
  obtain rfl := eq_of_heq h
  exact ha

/-- The chosen derivations are regular on the right near every point of the chart. -/
theorem isLocallyRightRegular_op (he : Function.Injective e) :
    IsLocallyRightRegular (differentialOperatorSheaf X) (chartOps X hU c e) :=
  fun i V hV r hr x hx => by
  obtain ⟨g, hgV, hxg⟩ := hU.exists_basicOpen_le ⟨x, hx⟩ (hV hx)
  refine ⟨X.left.basicOpen g, hgV, hxg, ?_⟩
  have h : resElts (differentialOperatorSheaf X) (chartOps X hU c e) (X.left.basicOpen_le g) =
      ops (differentialFrameBasicOpen X hU g c) e :=
    funext fun l => restrictOperators_op X hU g c (e l)
  have hr' : resRing (differentialOperatorSheaf X) hgV r *
      resElts (differentialOperatorSheaf X) (chartOps X hU c e) (X.left.basicOpen_le g) i ∈
        leftIdeal (resElts (differentialOperatorSheaf X) (chartOps X hU c e)
          (X.left.basicOpen_le g)) i := by
    have := leftIdeal_le_comap (differentialOperatorSheaf X) (chartOps X hU c e) i hV hgV hr
    refine Eq.mp (congrArg (· ∈ _) ?_) (Submodule.mem_comap.1 this)
    exact (map_mul (resRing (differentialOperatorSheaf X) hgV) r _).trans (congrArg
      (resRing (differentialOperatorSheaf X) hgV r * ·) (resRing_resRing _ hV hgV _))
  rw [h] at hr'
  rw [h]
  exact isRightRegular_of_ringCat_eq (by rfl) (by exact HEq.rfl)
    (isRightRegular_op (differentialFrameBasicOpen X hU g c) e he) i _ hr'

variable [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (M : SheafOfModules.{u} (differentialOperatorSheaf X))

omit [CharZero k] in
include hU in
/-- A quasi-coherent module has no higher extensions by the free module on an affine open. -/
theorem subsingleton_ext_free (hM : isQuasicoherentDModule X M) (q : ℕ) :
    Subsingleton (Ext.{w} (SheafOfModules.freeOn (differentialOperatorSheaf X) U) M (q + 1)) :=
  Semipurity.subsingleton_ext_freeOn_of_isAffineOpen (structureToDifferentialOperatorSheaf X)
    hU M hM q

/-- Vanishing away from degree `d`. -/
theorem ext_chart_eq_zero (he : Function.Injective e) (hM : isQuasicoherentDModule X M)
    (hreg : IsLeftRegular (chartOps X hU c e) (M.val.obj (op U))) {q : ℕ} (hq : q ≠ d)
    (x : Ext.{w} (quot (differentialOperatorSheaf X) (chartOps X hU c e) d) M q) : x = 0 :=
  ext_quot_eq_zero _ (commute_chartOps X hU c e) (isLocallyRightRegular_op X hU c e he) M
    (subsingleton_ext_free X hU M hM) hreg hq x

/-- Degree `d`: the relative de Rham cohomology on top. -/
def chartTopEquiv (he : Function.Injective e) (hM : isQuasicoherentDModule X M)
    (hreg : IsLeftRegular (chartOps X hU c e) (M.val.obj (op U))) :
    M.val.obj (op U) ⧸ imageSpan (chartOps X hU c e) (M.val.obj (op U)) d ≃+
      Ext.{w} (quot (differentialOperatorSheaf X) (chartOps X hU c e) d) M d :=
  quotTopEquiv _ (commute_chartOps X hU c e) (isLocallyRightRegular_op X hU c e he) M
    (subsingleton_ext_free X hU M hM) hreg

end ClassicalLanglands.SixOperations.RelativeDeRham

end
