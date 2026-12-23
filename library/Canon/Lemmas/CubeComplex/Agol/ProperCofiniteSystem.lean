/-
Cubulated groups and their quasiconvex subgroups.
-/
import Canon.Lemmas.CubeComplex.Combination.ConvexHull
import Canon.Lemmas.CubeComplex.Filling.Restrict
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# Proper cofinite halfspace systems

The first of the two properties that Agol's induction carries through deep fillings: a proper
action with finitely many orbits of vertices on a halfspace system. It is invariant under
isomorphism, and a quasiconvex subgroup of a word-hyperbolic group inherits it on the convex hull
of an orbit.

## Main definitions

* `CubeComplex.Agol.HasProperCofiniteSystem G`

## Main results

* `CubeComplex.Agol.HasProperCofiniteSystem.subgroup`
-/

universe u

open MulAction

namespace CubeComplex.Agol

/-- The group acts properly and with finitely many orbits of vertices on a nonempty locally
finite halfspace system in which every hyperplane is dual to an edge. -/
def HasProperCofiniteSystem (G : Type u) [Group G] : Prop :=
  ∃ (V P : Type u) (_ : MulAction G V) (_ : MulAction G P) (X : HalfspaceSystem V P),
    (∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w)) ∧ Nonempty V ∧
      Finite (orbitRel.Quotient G V) ∧ (∀ v, {p | ∃ w, X.Step v p w}.Finite) ∧
      (∀ v : V, (stabilizer G v : Set G).Finite) ∧ ∀ p, ∃ v w, X.Step v p w

/-- Proper cofinite actions pass along isomorphisms of groups. -/
theorem HasProperCofiniteSystem.of_mulEquiv {G H : Type u} [Group G] [Group H]
    (h : HasProperCofiniteSystem G) (e : H ≃* G) : HasProperCofiniteSystem H := by
  obtain ⟨V, P, _, _, X, hstep, hne, hfin, hnext, hstab, hused⟩ := h
  let : MulAction H V := MulAction.compHom V (e : H →* G)
  let : MulAction H P := MulAction.compHom P (e : H →* G)
  refine ⟨V, P, inferInstance, inferInstance, X, fun g _ _ _ hs => hstep (e g) hs, hne, ?_,
    hnext, fun v => ((hstab v).preimage e.injective.injOn).subset fun g hg => hg, hused⟩
  refine Finite.of_surjective
    (fun q : orbitRel.Quotient G V => (Quotient.mk'' q.out : orbitRel.Quotient H V)) fun q => ?_
  obtain ⟨v, rfl⟩ := Quotient.mk''_surjective q
  obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G V) v)
  exact ⟨⟦v⟧, Quotient.sound' ⟨e.symm g, show e (e.symm g) • v = _ by
    rw [e.apply_symm_apply]; exact hg⟩⟩

/-- A quasiconvex subgroup of a word-hyperbolic group with a proper cofinite action has one on a
convex set. -/
theorem HasProperCofiniteSystem.subgroup {G : Type u} [Group G] (h : HasProperCofiniteSystem G)
    (hG : Group.IsWordHyperbolic G) {S : Set G} (hS : S.Finite) (hSg : Subgroup.closure S = ⊤)
    {H : Subgroup G} (hH : H.IsQuasiconvex S) : HasProperCofiniteSystem H := by
  obtain ⟨V, P, _, _, X, hstep, hne, hfin, hnext, hstab, -⟩ := h
  obtain ⟨C, ⟨o, hoC⟩, hinv, hC, F, hF, hcov⟩ :=
    isConvexCocompact_of_isQuasiconvex hG hstep hnext hstab hS hSg hH
  rw [← HalfspaceSystem.isConvex_iff] at hC
  let Z : SubMulAction H V :=
    { carrier := C
      smul_mem' := fun h v hv => hinv h h.2 v hv }
  let Q : SubMulAction H P :=
    { carrier := {p | ∃ v ∈ C, ∃ w ∈ C, X.side p v ≠ X.side p w}
      smul_mem' := fun h p ⟨v, hv, w, hw, hne⟩ =>
        ⟨(h : G) • v, hinv h h.2 v hv, (h : G) • w, hinv h h.2 w hw,
          (HalfspaceSystem.side_smul_ne_iff hstep (h : G) p v w).2 hne⟩ }
  let Y : HalfspaceSystem Z Q := X.restrict hC fun p v hv w hw hne => ⟨v, hv, w, hw, hne⟩
  refine ⟨Z, Q, inferInstance, inferInstance, Y, fun h v p w hs => ?_, ⟨⟨o, hoC⟩⟩, ?_,
    fun v => ?_, fun v => ?_, fun p => ?_⟩
  · exact HalfspaceSystem.step_restrict_iff.2
      (hstep (h : G) (HalfspaceSystem.step_restrict_iff.1 hs))
  · have := (hF.preimage (f := ((↑) : Z → V)) Subtype.val_injective.injOn).to_subtype
    refine Finite.of_surjective
      (fun x : ((↑) ⁻¹' F : Set Z) => (Quotient.mk'' x.1 : orbitRel.Quotient H Z)) fun q => ?_
    obtain ⟨v, rfl⟩ := Quotient.mk''_surjective q
    obtain ⟨g, hg, hgF⟩ := hcov v.1 v.2
    exact ⟨⟨(⟨g, hg⟩ : H) • v, hgF⟩, Quotient.sound' ⟨⟨g, hg⟩, rfl⟩⟩
  · refine ((hnext v.1).preimage (f := ((↑) : Q → P)) Subtype.val_injective.injOn).subset ?_
    exact fun p ⟨w, hw⟩ => ⟨w.1, HalfspaceSystem.step_restrict_iff.1 hw⟩
  · exact ((hstab v.1).preimage Subtype.val_injective.injOn).subset fun g hg =>
      congrArg Subtype.val hg
  · obtain ⟨v, hv, w, hw, hne⟩ := p.2
    obtain ⟨l, hl, hnd⟩ := HalfspaceSystem.exists_geodesic (X := X) v w
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (hl.mem_of_side_ne hne)
    obtain ⟨u, h₁, h₂⟩ := hl.split
    cases h₂ with
    | @cons _ u' _ _ _ hs h₂ =>
      exact ⟨⟨u, hC v hv w hw u (HalfspaceSystem.between_of_isPath h₁
          (HalfspaceSystem.IsPath.cons hs h₂) hnd)⟩,
        ⟨u', hC v hv w hw u' (HalfspaceSystem.between_of_isPath
          (h₁.append (HalfspaceSystem.IsPath.cons hs (HalfspaceSystem.IsPath.nil u'))) h₂
          (by simpa using hnd))⟩,
        HalfspaceSystem.step_restrict_iff.2 hs⟩

end CubeComplex.Agol
