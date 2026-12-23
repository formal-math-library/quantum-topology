/-
The transgression line bundle of a triangulated surface depends only on its fundamental class.
-/
import Canon.FiniteGauge.Transgression
import Canon.Lemmas.FiniteGauge.Evaluation
import Canon.Lemmas.FiniteGauge.TransgressionPhase

/-!
# The transgression line bundle depends only on the fundamental class

The transgression line bundle of a group `3`-cocycle over the principal bundles on a surface is
defined from a triangulation of the surface with an orientation.  Two oriented triangulations
of one space with the same fundamental class give isomorphic line bundles: the two fundamental
chains differ by the boundary of a singular `3`-chain `b`, the cochains of a bundle relative to
two choices of points differ by the coboundary of the prism cochain, and so the transgression
phases of the two triangulations differ by the coboundary of the function that sends a choice
of points to the value of its cochain on `b`.

* `TriangulationB.Orientation.exists_d_eq_chain_sub_chain`: the fundamental chains of two
  oriented triangulations with the same fundamental class differ by a boundary.
* `TriangulationB.Orientation.exists_sum_sub_sum_eq_singularChainEval`: the signed sums of a
  cochain over the simplices of the two triangulations differ by the value of its coboundary on
  one chain.
* `FiniteGauge.PrincipalBundleB.exists_chain_transgressionPhase_mul`: the transgression phases
  of the two triangulations differ by a coboundary.
* `FiniteGauge.nonempty_transgressionLineBundle_iso_of_fundamentalClass_eq`: the two
  transgression line bundles are isomorphic, by a natural unitary isomorphism.
-/

universe u v w

open CategoryTheory Simplicial Opposite AlgebraicTopology

namespace TriangulationB

variable {X : Type u} [TopologicalSpace X] {T T' : TriangulationB X} {d : ℕ}

/-- The fundamental chains of two oriented triangulations of a space with the same fundamental
class differ by the boundary of a singular chain. -/
theorem Orientation.exists_d_eq_chain_sub_chain (o : T.Orientation d) (o' : T'.Orientation d)
    (h : T.fundamentalClass o = T'.fundamentalClass o') :
    ∃ b : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X (d + 1),
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d (d + 1) d).hom b =
        o'.chain.hom (ULift.up 1) - o.chain.hom (ULift.up 1) := by
  set K := ((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)
  have h1 : (K.homologyπ d).hom ((K.liftCycles o.chain _ rfl (o.chain_comp_d _)).hom (ULift.up 1)) =
      (K.homologyπ d).hom ((K.liftCycles o'.chain _ rfl (o'.chain_comp_d _)).hom (ULift.up 1)) := h
  have h2 : (K.homologyπ d).hom
      ((K.liftCycles o'.chain _ rfl (o'.chain_comp_d _)).hom (ULift.up 1) -
        (K.liftCycles o.chain _ rfl (o.chain_comp_d _)).hom (ULift.up 1)) = 0 := by
    rw [map_sub, h1, sub_self]
  obtain ⟨b, hb⟩ := HomologicalComplex.exists_toCycles_eq_of_homologyπ_eq_zero K (d + 1) d
    (by simp) _ h2
  refine ⟨b, ?_⟩
  have hb' := congrArg (K.iCycles d).hom hb
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.toCycles_i, map_sub] at hb'
  rw [hb']
  congr 1
  · exact congrArg (fun f => f.hom (ULift.up 1))
      (K.liftCycles_i o'.chain _ rfl (o'.chain_comp_d _))
  · exact congrArg (fun f => f.hom (ULift.up 1))
      (K.liftCycles_i o.chain _ rfl (o.chain_comp_d _))

/-- The value of a singular cochain on the fundamental chain of an oriented triangulation is
the sum of its values on the simplices, with their signs. -/
theorem Orientation.singularChainEval_chain {A : Type w} [AddCommGroup A] (o : T.Orientation d)
    (e : singularCochain X A d) :
    singularChainEval ℤ d e (o.chain.hom (ULift.up 1)) =
      ∑ s : T.Simplex d, ((o.sign s : ℤˣ) : ℤ) • e s.toSSet := by
  rw [o.chain_hom_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_zsmul, singularChainEval_singularSimplexChain]

/-- For two oriented triangulations of a space with the same fundamental class, the signed sums
of a singular cochain over the simplices differ by the value of its coboundary on a singular
chain, the same chain for all cochains and coefficients. -/
theorem Orientation.exists_sum_sub_sum_eq_singularChainEval (o : T.Orientation d)
    (o' : T'.Orientation d) (h : T.fundamentalClass o = T'.fundamentalClass o') :
    ∃ b : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X (d + 1),
      ∀ (A : Type w) [AddCommGroup A] (e : singularCochain X A d),
        ∑ s : T'.Simplex d, ((o'.sign s : ℤˣ) : ℤ) • e s.toSSet -
            ∑ s : T.Simplex d, ((o.sign s : ℤˣ) : ℤ) • e s.toSSet =
          singularChainEval ℤ (d + 1) (singularCoboundary ℤ X A d e) b := by
  obtain ⟨b, hb⟩ := o.exists_d_eq_chain_sub_chain o' h
  refine ⟨b, fun A _ e => ?_⟩
  rw [← singularChainEval_d, hb, ← o.singularChainEval_chain, ← o'.singularChainEval_chain]
  exact (map_sub (singularChainEval ℤ d e) _ _).symm

end TriangulationB

namespace FiniteGauge

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- A morphism of principal bundles carries a choice of points in the fibres to a choice of
points with the same path transport. -/
theorem toPathTransport_mapPoints {P Q : PrincipalBundleB Γ X} (f : P ⟶ Q)
    (S : ∀ x, P.proj ⁻¹' {x}) : Q.toPathTransport (f.mapPoints S) = P.toPathTransport S := by
  have h := P.isQuotientCoveringMap.pathTransport_comp_eq Q.isQuotientCoveringMap
    f.continuous_toFun f.proj_toFun f.map_smul' S
  exact congrArg (fun τ => PathTransport.map τ (MulEquiv.inv' Γ).symm.toMonoidHom) h

/-- **The transgression phases of two oriented triangulations with the same fundamental class
differ by a coboundary**: there is a singular `3`-chain `b` of the space such that, for every
principal bundle `P` and every `3`-cocycle `ω`, the phases `θ`, `θ'` of the two triangulations
satisfy `θ'(S, S') * β(S) = β(S') * θ(S, S')`, where `β(S)` is the value on `b` of the cochain
of `P` and `ω` relative to the choice `S` of points. -/
theorem exists_chain_transgressionPhase_mul {T T' : TriangulationB X} (o : T.Orientation 2)
    (o' : T'.Orientation 2) (h : T.fundamentalClass o = T'.fundamentalClass o') :
    ∃ b : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X 3,
      ∀ (P : PrincipalBundleB Γ X) {ω : Γ → Γ → Γ → Circle}, groupCohomology.IsMulCocycle₃B ω →
        ∀ S S' : ∀ x, P.proj ⁻¹' {x},
          P.transgressionPhase ω o' S S' *
              Additive.toMul (singularChainEval ℤ 3 ((P.toPathTransport S).cochain₃ ω) b) =
            Additive.toMul (singularChainEval ℤ 3 ((P.toPathTransport S').cochain₃ ω) b) *
              P.transgressionPhase ω o S S' := by
  obtain ⟨b, hb⟩ := o.exists_sum_sub_sum_eq_singularChainEval o' h
  refine ⟨b, fun P ω hω S S' => ?_⟩
  have h1 := hb (Additive Circle) ((P.toPathTransport S).prism₃ ω (P.gaugeDiff S S'))
  rw [P.toPathTransport_eq_gauge S S', (P.toPathTransport S).cochain₃_gauge hω, map_add,
    LinearMap.add_apply, ← h1, P.transgressionPhase_eq ω o', P.transgressionPhase_eq ω o,
    ← toMul_add, ← toMul_add]
  congr 1
  abel

/-- Multiplication by a function `β` of the choices of points with values in the circle, from
the line of one oriented triangulation to the line of another, when the two transgression
phases differ by the coboundary of `β`. -/
noncomputable def transgressionLineMulEquiv (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    {T T' : TriangulationB X} (o : T.Orientation 2) (o' : T'.Orientation 2)
    (β : (∀ x, P.proj ⁻¹' {x}) → Circle)
    (hβ : ∀ S S', P.transgressionPhase ω o' S S' * β S = β S' * P.transgressionPhase ω o S S') :
    P.transgressionLine ω o ≃ₗ[ℂ] P.transgressionLine ω o' where
  toFun l := ⟨fun S => (β S : ℂ) * l.1 S, fun S S' => by
    change (β S' : ℂ) * l.1 S' = (P.transgressionPhase ω o' S S' : ℂ) * ((β S : ℂ) * l.1 S)
    rw [l.2 S S', ← mul_assoc, ← mul_assoc, ← Circle.coe_mul, ← Circle.coe_mul, hβ S S']⟩
  map_add' l l' := Subtype.ext (funext fun S => mul_add _ _ _)
  map_smul' c l := Subtype.ext (funext fun S => mul_left_comm _ _ _)
  invFun l := ⟨fun S => ((β S)⁻¹ : Circle) * l.1 S, fun S S' => by
    change (((β S')⁻¹ : Circle) : ℂ) * l.1 S' =
      (P.transgressionPhase ω o S S' : ℂ) * ((((β S)⁻¹ : Circle) : ℂ) * l.1 S)
    have key : (β S')⁻¹ * P.transgressionPhase ω o' S S' =
        P.transgressionPhase ω o S S' * (β S)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hβ S S', mul_assoc, mul_inv_cancel, mul_one]
    rw [l.2 S S', ← mul_assoc, ← mul_assoc, ← Circle.coe_mul, ← Circle.coe_mul, key]⟩
  left_inv l := Subtype.ext (funext fun S => by
    change (((β S)⁻¹ : Circle) : ℂ) * ((β S : ℂ) * l.1 S) = l.1 S
    rw [← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul])
  right_inv l := Subtype.ext (funext fun S => by
    change (β S : ℂ) * ((((β S)⁻¹ : Circle) : ℂ) * l.1 S) = l.1 S
    rw [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul])

end PrincipalBundleB

open PrincipalBundleB in
/-- **The transgression line bundle depends only on the fundamental class.**  Let `ω` be a
`3`-cocycle and let `o`, `o'` be orientations of two triangulations of the same space with the
same fundamental class.  Then the two transgression line bundles are isomorphic: there is a
natural unitary isomorphism between the two functors from the principal bundles to the
hermitian vector spaces. -/
theorem nonempty_transgressionLineBundle_iso_of_fundamentalClass_eq {Γ : Type v} [Group Γ]
    {X : Type u} [TopologicalSpace X] {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) {T T' : TriangulationB X} (o : T.Orientation 2)
    (o' : T'.Orientation 2) (h : T.fundamentalClass o = T'.fundamentalClass o') :
    Nonempty (transgressionLineBundle ω hω o ≅ transgressionLineBundle ω hω o') := by
  obtain ⟨b, hb⟩ := exists_chain_transgressionPhase_mul (Γ := Γ) o o' h
  -- the unitary isomorphism of the two lines of a bundle
  let e : ∀ P : PrincipalBundleB Γ X,
      P.transgressionSpace ω o ≃ₗᵢ[ℂ] P.transgressionSpace ω o' := fun P =>
    ⟨P.transgressionLineMulEquiv ω o o'
      (fun S => Additive.toMul (singularChainEval ℤ 3 ((P.toPathTransport S).cochain₃ ω) b))
      (fun S S' => hb P hω S S'), fun l => by
      obtain ⟨S⟩ := P.nonempty_points
      refine (P.norm_transgressionSpace ω o' _ S).trans
        (Eq.trans ?_ (P.norm_transgressionSpace ω o l S).symm)
      change ‖((Additive.toMul (singularChainEval ℤ 3 ((P.toPathTransport S).cochain₃ ω) b) :
        Circle) : ℂ) * l.1 S‖ = ‖l.1 S‖
      rw [norm_mul, Circle.norm_coe, one_mul]⟩
  refine ⟨NatIso.ofComponents (fun P => ⟨e P, (e P).symm, ?_, ?_⟩) ?_⟩
  · exact LinearIsometryEquiv.ext fun l => (e P).symm_apply_apply l
  · exact LinearIsometryEquiv.ext fun l => (e P).apply_symm_apply l
  · intro P Q f
    apply LinearIsometryEquiv.ext
    intro l
    apply Subtype.ext
    funext S
    change ((Additive.toMul (singularChainEval ℤ 3 ((Q.toPathTransport S).cochain₃ ω) b) :
        Circle) : ℂ) * l.1 ((inv f).mapPoints S) =
      ((Additive.toMul (singularChainEval ℤ 3
        ((P.toPathTransport ((inv f).mapPoints S)).cochain₃ ω) b) : Circle) : ℂ) *
        l.1 ((inv f).mapPoints S)
    rw [toPathTransport_mapPoints (inv f) S]

end FiniteGauge
