/-
Principal bundles with a discrete group: local trivialisations against quotient coverings.
-/
import Canon.AlgebraicTopology.TQFT.FiniteGauge
import Canon.FiniteGauge.PrincipalBundle
import Canon.Lemmas.Topology.PrincipalBundle

/-!
# Locally trivial bundles and quotient coverings for a discrete group: objects and morphisms

The library has two descriptions of the principal bundles of finite gauge theory: the
structure `PrincipalBundle`, whose projection has equivariant local trivialisations, and
`FiniteGauge.PrincipalBundleB`, whose projection is the quotient map of a free and properly
discontinuous action.  For a discrete group they have the same objects and the same morphisms.

## Main results

* `PrincipalBundle.toCovering`, `PrincipalBundle.ofCovering`: the two passages, inverse to each
  other on the nose;
* `PrincipalBundle.homEquivCovering`: the morphisms are the same;
* `PrincipalBundle.isoClassEquivCovering`: the bijection between the sets of isomorphism classes.

The comparison of the two partition functions is in
`Canon.Lemmas.FiniteGauge.TrivializationBridge`.
-/

universe u

open CategoryTheory MulOpposite

namespace PrincipalBundle

variable {F : Type u} [Group F] [TopologicalSpace F] [DiscreteTopology F]
  {X : Type u} [TopologicalSpace X]

/-- The projection of a bundle with equivariant local trivialisations is a principal bundle for
the opposite group, which acts on the left. -/
theorem isPrincipalBundle_proj (P : PrincipalBundle.{u} F X) :
    IsPrincipalBundle Fᵐᵒᵖ P.proj := by
  intro x
  obtain ⟨e, hx, he⟩ := P.exists_trivialization x
  refine ⟨e.transFiberHomeomorph ((Homeomorph.inv F).trans opHomeomorph), hx, fun p hp g => ?_⟩
  have hp' : p ∈ e.source := hp
  have hgp : g • p ∈ e.source := by
    rw [e.mem_source, P.proj_smul]
    exact e.mem_source.mp hp'
  refine ⟨hgp, ?_⟩
  have h2 := he p hp' g.unop
  rw [op_unop] at h2
  rw [Bundle.Trivialization.transFiberHomeomorph_apply,
    Bundle.Trivialization.transFiberHomeomorph_apply]
  refine Prod.ext ?_ ?_
  · change (e (g • p)).1 = (e p).1
    rw [e.coe_fst hgp, e.coe_fst hp', P.proj_smul]
  · change op (e (g • p)).2⁻¹ = op (e p).2⁻¹ * g⁻¹
    rw [h2, mul_inv_rev]
    rfl

/-- A bundle with equivariant local trivialisations, seen as the quotient covering of its base by
the action of the group. -/
def toCovering (P : PrincipalBundle.{u} F X) : FiniteGauge.PrincipalBundleB F X where
  TotalSpace := P.E
  proj := P.proj
  isQuotientCoveringMap := P.isPrincipalBundle_proj.isQuotientCoveringMap

/-- A quotient covering of the base by an action of the discrete group, seen as a bundle with
equivariant local trivialisations. -/
def ofCovering (Q : FiniteGauge.PrincipalBundleB F X) : PrincipalBundle.{u} F X where
  E := Q.TotalSpace
  continuousSMul :=
    haveI : ContinuousConstSMul Fᵐᵒᵖ Q.TotalSpace := Q.isQuotientCoveringMap.toContinuousConstSMul
    ⟨continuous_prod_of_discrete_left.mpr fun g => continuous_const_smul g⟩
  proj := Q.proj
  proj_smul := fun g p => Q.isQuotientCoveringMap.apply_eq_iff_mem_orbit.mpr ⟨g, rfl⟩
  exists_trivialization := fun b => by
    obtain ⟨e, hb, he⟩ := Q.isQuotientCoveringMap.isPrincipalBundle b
    refine ⟨e.transFiberHomeomorph (opHomeomorph.symm.trans (Homeomorph.inv F)), hb,
      fun p hp g => ?_⟩
    have hp' : p ∈ e.source := hp
    rw [Bundle.Trivialization.transFiberHomeomorph_apply,
      Bundle.Trivialization.transFiberHomeomorph_apply, (he p hp' (op g)).2]
    change (unop ((e p).2 * (op g)⁻¹))⁻¹ = (unop (e p).2)⁻¹ * g
    rw [MulOpposite.unop_mul, MulOpposite.unop_inv, MulOpposite.unop_op, mul_inv_rev, inv_inv]

/-- Passing from a quotient covering to the bundle with local trivialisations and back gives the
covering again. -/
@[simp]
theorem toCovering_ofCovering (Q : FiniteGauge.PrincipalBundleB F X) :
    toCovering (ofCovering Q) = Q :=
  rfl

/-- Passing from a bundle with local trivialisations to its quotient covering and back gives the
bundle again. -/
@[simp]
theorem ofCovering_toCovering (P : PrincipalBundle.{u} F X) : ofCovering (toCovering P) = P :=
  rfl

/-- The morphisms between two bundles with local trivialisations are the morphisms between their
quotient coverings: the same maps of total spaces. -/
def homEquivCovering (P Q : PrincipalBundle.{u} F X) : (P ⟶ Q) ≃ (toCovering P ⟶ toCovering Q) where
  toFun f := ⟨f.toFun, f.toFun.continuous, f.map_smul, f.proj_comp⟩
  invFun f := ⟨⟨f.toFun, f.continuous_toFun⟩, f.proj_toFun, f.map_smul'⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (F X) in
/-- Passing to the quotient covering, as a functor. -/
def toCoveringFunctor : PrincipalBundle.{u} F X ⥤ FiniteGauge.PrincipalBundleB F X where
  obj := toCovering
  map f := homEquivCovering _ _ f
  map_id _ := rfl
  map_comp _ _ := rfl

variable (F X) in
/-- Passing to the quotient covering is fully faithful. -/
def fullyFaithfulToCoveringFunctor : (toCoveringFunctor F X).FullyFaithful where
  preimage f := (homEquivCovering _ _).symm f
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- The isomorphisms between two bundles with local trivialisations are the isomorphisms between
their quotient coverings. -/
def isoEquivCovering (P Q : PrincipalBundle.{u} F X) : (P ≅ Q) ≃ (toCovering P ≅ toCovering Q) :=
  (fullyFaithfulToCoveringFunctor F X).isoEquiv

variable (F X) in
/-- The isomorphism classes of bundles with local trivialisations are the isomorphism classes of
quotient coverings. -/
def isoClassEquivCovering :
    Quotient (isIsomorphicSetoid (Bun F X)) ≃
      Quotient (isIsomorphicSetoid (FiniteGauge.PrincipalBundleB F X)) where
  toFun := Quotient.map (fun P => toCovering P.of) fun P Q h =>
    h.elim fun e => ⟨isoEquivCovering P.of Q.of ((Core.inclusion _).mapIso e)⟩
  invFun := Quotient.map (fun Q => ⟨ofCovering Q⟩) fun P Q h =>
    h.elim fun e => ⟨Core.isoMk ((isoEquivCovering (ofCovering P) (ofCovering Q)).symm e)⟩
  left_inv c := Quotient.inductionOn c fun _ => rfl
  right_inv c := Quotient.inductionOn c fun _ => rfl

/-- The bijection between the sets of isomorphism classes takes the class of a bundle to the class
of its quotient covering. -/
theorem isoClassEquivCovering_mk (P : Bun F X) :
    isoClassEquivCovering F X (Quotient.mk _ P) = Quotient.mk _ (toCovering P.of) :=
  rfl

/-- The automorphisms of a bundle with local trivialisations in the groupoid of bundles are the
automorphisms of its quotient covering. -/
def autEquivCovering (P : Bun F X) : (P ⟶ P) ≃ Aut (toCovering P.of) where
  toFun f := isoEquivCovering P.of P.of f.iso
  invFun e := ⟨(isoEquivCovering P.of P.of).symm e⟩
  left_inv f := by
    apply CoreHom.ext
    exact (isoEquivCovering P.of P.of).symm_apply_apply f.iso
  right_inv e := (isoEquivCovering P.of P.of).apply_symm_apply e

end PrincipalBundle
