/-
Induction on hyperplanes for cubulated hyperbolic groups.
-/
import Canon.Lemmas.CubeComplex.HalfspaceSystem.HyperplaneSystem
import Canon.Lemmas.CubeComplex.HalfspaceSystem.Stabiliser
import Canon.Lemmas.GroupTheory.Quasiconvex.Subgroups
import Mathlib.Logic.Equiv.Defs

/-!
# Induction on hyperplanes

A statement about word-hyperbolic groups acting properly and cofinitely on halfspace systems holds
as soon as it passes from the stabilisers of all hyperplanes to the group: each stabiliser acts
in the same way on a system whose cubes have one dimension less.

## Main results

* `CubeComplex.HalfspaceSystem.induction_on_hyperplanes`

## Main definitions

* `CubeComplex.HalfspaceSystem.comapEquiv`: a system transported along bijections.
-/

universe u

open MulAction

namespace CubeComplex.HalfspaceSystem

/-- A halfspace system carried along bijections of the vertices and of the hyperplanes. -/
def comapEquiv {V P V' P' : Type*} (X : HalfspaceSystem V P) (e : V' ≃ V) (f : P' ≃ P) :
    HalfspaceSystem V' P' where
  side p v := X.side (f p) (e v)
  ext_side v w h := e.injective <| X.ext_side _ _ <| f.forall_congr_right.1 h
  finite_separating v w := (X.finite_separating (e v) (e w)).preimage f.injective.injOn
  exists_step v w h := by
    obtain ⟨u, p, hp, hu⟩ := X.exists_step _ _ (e.injective.ne h)
    exact ⟨e.symm u, f.symm p, by simpa using hp,
      fun q => by simpa [f.eq_symm_apply] using hu (f q)⟩
  exists_square u v w p q hp hq hc := by
    obtain ⟨x, hx⟩ := X.exists_square (e u) (e v) (e w) (f p) (f q)
      (f.forall_congr_right.1 fun r => (hp r).trans f.injective.eq_iff.symm)
      (f.forall_congr_right.1 fun r => (hq r).trans f.injective.eq_iff.symm)
      (fun a b => (hc a b).imp' e fun _ h => h)
    exact ⟨e.symm x, fun r => by simpa using hx (f r)⟩

/-- The steps of the transported system. -/
theorem step_comapEquiv {V P V' P' : Type*} (X : HalfspaceSystem V P) {e : V' ≃ V} {f : P' ≃ P}
    {v w : V'} {p : P'} : (X.comapEquiv e f).Step v p w ↔ X.Step (e v) (f p) (e w) :=
  ⟨fun h => f.forall_congr_right.1 fun r => (h r).trans f.injective.eq_iff.symm,
    fun h r => (h (f r)).trans f.injective.eq_iff⟩

/-- **Induction on hyperplanes.** Let a property of groups pass from the stabilisers of the
hyperplanes to the group, for proper cofinite actions of word-hyperbolic groups. Then every
such group has it. -/
theorem induction_on_hyperplanes {motive : ∀ (G : Type u) [Group G], Prop}
    (h : ∀ (G V P : Type u) [Group G] [MulAction G V] [MulAction G P] (X : HalfspaceSystem V P),
      Group.IsWordHyperbolic G →
      (∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w)) →
      Nonempty V → Finite (orbitRel.Quotient G V) →
      (∀ v, {p | ∃ w, X.Step v p w}.Finite) →
      (∀ v : V, (stabilizer G v : Set G).Finite) → (∀ p, ∃ v w, X.Step v p w) →
      (∀ p : P, motive (stabilizer G p)) → motive G)
    {G V P : Type u} [Group G] [MulAction G V] [MulAction G P] (X : HalfspaceSystem V P)
    (hG : Group.IsWordHyperbolic G)
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w)) [Nonempty V]
    [Finite (orbitRel.Quotient G V)] (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) (hused : ∀ p, ∃ v w, X.Step v p w) :
    motive G := by
  obtain ⟨d, hd⟩ := exists_cube_bound hstep hnext
  induction d generalizing G V P with
  | zero =>
    refine h G V P X hG hstep ‹_› ‹_› hnext hstab hused fun p => ?_
    obtain ⟨v, w, hw⟩ := hused p
    have := hd v {p} (by simpa using ⟨w, hw⟩) (by simp)
    simp at this
  | succ d ih =>
    refine h G V P X hG hstep ‹_› ‹_› hnext hstab hused fun p => ?_
    obtain ⟨V', P', _, _, X', hstep', _, _, hnext', hstab', hused', hd'⟩ :=
      exists_hyperplaneSystem hstep hnext hstab hd (hused p)
    have hG' := hG
    obtain ⟨S, hS, hSg, -⟩ := hG'
    exact ih X' ((isQuasiconvex_stabilizer hG hstep hnext hstab (hused p) hS hSg).isWordHyperbolic
      hG hSg hS) hstep' hnext' hstab' hused' hd'

end CubeComplex.HalfspaceSystem
