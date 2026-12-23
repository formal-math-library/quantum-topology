/-
The `U(2)`-equivariant cohomology classes of a point and of the projective line.
-/
import Canon.AlgebraicTopology.EquivariantEulerClass
import Canon.Lemmas.SingularCohomology.RingMap
import Canon.Topology.VectorBundle.TautologicalQuotient

/-!
# The `U(2)`-equivariant cohomology of the projective line

`U(2)` acts on `ℂ^2` and on the projective line `ℂP^1`.  The classes that identify Khovanov's
universal rank two Frobenius system with the Borel cohomology of a point and of `ℂP^1` are the
Chern classes of the defining representation, the first Chern class of the quotient `ℂ^2/L` by
the tautological line, and integration along the fibre `ℂP^1`.

## Main definitions

* `KhovanovB.IsUnitaryChernClasses`: the Chern classes of the defining representation.
* `KhovanovB.IsQuotientChernClass`: the first Chern class of the quotient bundle.
* `KhovanovB.equivariantPullback`: the pull-back from `BG`, for any topological group `G`.
* `KhovanovB.IsFibreIntegration`: integration along the fibre `ℂP^1`.
-/

open AlgebraicTopology MulAction Topology DirectSum
open scoped LinearAlgebra.Projectivization

namespace KhovanovB

/-- The trivial action of `U(2)` on a point. -/
@[instance_reducible]
def pointAction : MulAction (Matrix.unitaryGroup (Fin 2) ℂ) PUnit where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] pointAction

/-- The action on a point is continuous. -/
instance continuousSMul_pointAction : ContinuousSMul (Matrix.unitaryGroup (Fin 2) ℂ) PUnit :=
  ⟨continuous_of_const fun _ _ => rfl⟩

/-- The projection `EG ×_G X → BG` of the Borel construction, as a continuous map. -/
noncomputable def borelProjection (X : Type) [TopologicalSpace X] {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X] [ContinuousSMul G X] :
    C(borelSpace G X, MilnorJoin.Base G) :=
  ⟨BorelConstruction.proj, BorelChart.continuous_proj⟩

/-- The pull-back `π^* : H^*(BG; ℤ) → H^*_G(X; ℤ)` along the map of `X` to a point, for a space
`X` with an action of a topological group `G`: the homomorphism of cohomology rings induced by the
projection `EG ×_G X → BG`.

See more: khovanov-link-homology-frobenius p.6
See more: khovanov-link-homology-frobenius p.7
Convention: Borel cohomology, with `EG` Milnor's join and `H^*_G(pt)` read on its orbit space `BG`; the source takes `X` the sphere or a point, and for its system `F₅` the group `U(2)`. -/
noncomputable def equivariantPullback (X : Type) [TopologicalSpace X] {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X] [ContinuousSMul G X] :
    (⨁ n, singularCohomologyB ℤ (MilnorJoin.Base G) ℤ n) →+*
      ⨁ n, singularCohomologyB ℤ (borelSpace G X) ℤ n :=
  (singularCohomologyRingMap ℤ (borelProjection X)).toRingHom

/-- The classes `c₁` and `c₂` of `H^2(BU(2); ℤ)` and `H^4(BU(2); ℤ)` are the Chern classes of the
defining representation of `U(2)` on `ℂ^2`: seen on `EU(2) ×_{U(2)} pt`, the first is the
equivariant first Chern class of the determinant line and the second the equivariant Euler class
of `ℂ^2`.

See more: khovanov-link-homology-frobenius p.7
Convention: `c₁ V = c₁ (det V)` and the top Chern class is the Euler class for the complex orientation; in the source's letters `h = c₁` and `t = -c₂`; `BU(2)` is the orbit space of Milnor's join; a relation, as existence and uniqueness are theorems. -/
def IsUnitaryChernClasses
    (c₁ : singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ 2)
    (c₂ : singularCohomologyB ℤ (MilnorJoin.Base (Matrix.unitaryGroup (Fin 2) ℂ)) ℤ 4) : Prop :=
  (GVectorBundle.ofRepresentation PUnit (GVectorBundle.unitaryDetRep 2)
      (GVectorBundle.continuous_unitaryDetRep 2)).IsEulerClass 1
      (singularCohomologyB.map ℤ ℤ 2 (borelProjection PUnit) c₁) ∧
    (GVectorBundle.ofRepresentation PUnit (GVectorBundle.unitaryRep 2)
      (GVectorBundle.continuous_unitaryRep 2)).IsEulerClass 2
      (singularCohomologyB.map ℤ ℤ 4 (borelProjection PUnit) c₂)

/-- A class `q` of `H^2_{U(2)}(ℂP^1; ℤ)` is the equivariant first Chern class of the quotient
bundle `Q = ℂ^2/L`, for the tautological line bundle `L`.

See more: khovanov-link-homology-frobenius p.7
Convention: `ℂP^1` is the space of lines of `ℂ^2` with the quotient topology; `q` is the source's `X`, taken from `Q` rather than `L`, whose class is `c₁ - q`, so that it is `+1` on the fibre. -/
def IsQuotientChernClass
    (q : singularCohomologyB ℤ
        (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) ℤ 2) : Prop :=
  (GVectorBundle.tautologicalQuotient 1).IsEulerClass 1 q

/-- The point `[1 : 0]` of the projective line. -/
noncomputable def basePoint : ℙ ℂ (Fin 2 → ℂ) :=
  Projectivization.mk ℂ ![1, 0] fun h => one_ne_zero (congrFun h 0)

/-- The chart `z ↦ [1 : z]` of the projective line around `[1 : 0]`. -/
noncomputable def baseChart : C(Fin 1 → ℂ, ℙ ℂ (Fin 2 → ℂ)) :=
  ⟨fun z => Projectivization.mk ℂ ![1, z 0] fun h => one_ne_zero (congrFun h 0),
    GVectorBundle.isOpenQuotientMap_projectivization_mk.continuous.comp
      (((by fun_prop : Continuous fun z : Fin 1 → ℂ => ![(1 : ℂ), z 0])).subtype_mk
        fun z h => one_ne_zero (congrFun h 0))⟩

/-- The chart maps the complement of `0` to the complement of `[1 : 0]`. -/
theorem mapsTo_baseChart :
    Set.MapsTo baseChart ({0}ᶜ : Set (Fin 1 → ℂ)) ({basePoint}ᶜ : Set (ℙ ℂ (Fin 2 → ℂ))) := by
  intro z hz h
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ ![1, z 0] ![1, 0]
    (fun h => one_ne_zero (congrFun h 0)) fun h => one_ne_zero (congrFun h 0)).1 h
  refine hz (funext fun i => ?_)
  rw [Subsingleton.elim i 0]
  simpa [Units.smul_def] using (congrFun hc 1).symm

/-- A class of `H^2(ℂP^1; ℤ)` is the class of a point for the complex orientation: the absolute
class of a class relative to the complement of `[1 : 0]` that the chart `z ↦ [1 : z]` pulls back
to the class of the complex orientation. -/
def IsPointClass (w : singularCohomologyB ℤ (ℙ ℂ (Fin 2 → ℂ)) ℤ 2) : Prop :=
  ∃ v : relativeCohomology ℤ (ℙ ℂ (Fin 2 → ℂ)) ℤ ({basePoint}ᶜ : Set (ℙ ℂ (Fin 2 → ℂ))) 2,
    relativeCohomology.map ℤ ℤ 2 baseChart mapsTo_baseChart v =
        relativeCohomology.complexGenerator 1 ∧
      relativeCohomology.forget ℤ (ℙ ℂ (Fin 2 → ℂ)) ℤ _ 2 v = w

section Integration

variable {G : Type} [Group G] [TopologicalSpace G] [MulAction G (ℙ ℂ (Fin 2 → ℂ))]

/-- The inclusion of the fibre `ℂP^1` over the class of a point of `EG`. -/
noncomputable def fibreInclusion (e : MilnorJoin.Point G) :
    C(ℙ ℂ (Fin 2 → ℂ), borelSpace G (ℙ ℂ (Fin 2 → ℂ))) :=
  ⟨fun x => BorelConstruction.mk e x,
    BorelChart.continuous_mk.comp (continuous_const.prodMk continuous_id)⟩

/-- A cochain `ψ` of degree two of `EG ×_G ℂP^1` is a global angular cochain of the sphere bundle
over `BG`: its coboundary is the pull-back of a cocycle of `BG`, and on every fibre it is a
cocycle of the class of a point.  It need not be a cocycle, so the class of a point need not
extend to the total space. -/
def IsGlobalAngularCochain [IsTopologicalGroup G] [ContinuousSMul G (ℙ ℂ (Fin 2 → ℂ))]
    (ψ : singularCochain (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ 2) : Prop :=
  (∃ ε : singularCochain (MilnorJoin.Base G) ℤ 3,
      singularCoboundary ℤ (MilnorJoin.Base G) ℤ 3 ε = 0 ∧
      singularCoboundary ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ 2 ψ =
        singularCochainMap ℤ ℤ 3 (borelProjection (ℙ ℂ (Fin 2 → ℂ))) ε) ∧
    ∀ e : MilnorJoin.Point G,
      ∃ h : singularCochainMap ℤ ℤ 2 (fibreInclusion e) ψ ∈
          singularCocyclesB ℤ (ℙ ℂ (Fin 2 → ℂ)) ℤ 2,
        IsPointClass (Submodule.Quotient.mk ⟨_, h⟩)

end Integration

/-- An additive map from `H^*_G(ℂP^1; ℤ)` to `H^*(BG; ℤ)`, for a topological group `G` acting
continuously on the sphere `ℂP^1`, is integration along the fibres of `π : EG ×_G ℂP^1 → BG`, or
equivariant push-forward to a point, for the complex orientation.  It is zero in degrees below
two.  In degree `n + 2` it is defined from a global angular cochain `ψ`, as in the Gysin sequence
of a sphere bundle: each class is the class of a cocycle `π^* b + π^* c ⌣ ψ`, with `b` a cochain
and `c` a cocycle of degree `n` of `BG`, and goes to the class of such a `c`.

See more: khovanov-link-homology-frobenius p.6
See more: khovanov-link-homology-frobenius p.7
Convention: `ℂP^1` has its complex orientation, through the class of a point; only bundles oriented by it, that is actions with a global angular cochain, have such a map; `BG` is Milnor's; a relation, existence and uniqueness being theorems. -/
def IsFibreIntegration {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulAction G (ℙ ℂ (Fin 2 → ℂ))] [ContinuousSMul G (ℙ ℂ (Fin 2 → ℂ))]
    (f : (⨁ n, singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ n) →+
      ⨁ n, singularCohomologyB ℤ (MilnorJoin.Base G) ℤ n) : Prop :=
  (∀ n, n < 2 → ∀ x, f (DirectSum.of
      (fun k => singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ k) n x) = 0) ∧
    ∃ ψ, IsGlobalAngularCochain ψ ∧
      ∀ n x, ∃ (b : singularCochain (MilnorJoin.Base G) ℤ (n + 2))
        (c : singularCocyclesB ℤ (MilnorJoin.Base G) ℤ n)
        (h : singularCochainMap ℤ ℤ (n + 2) (borelProjection (ℙ ℂ (Fin 2 → ℂ))) b +
            cochainCup (LinearMap.mul ℤ ℤ) n 2
              (singularCochainMap ℤ ℤ n (borelProjection (ℙ ℂ (Fin 2 → ℂ))) c.1) ψ ∈
          singularCocyclesB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ (n + 2)),
        Submodule.Quotient.mk ⟨_, h⟩ = x ∧
          f (DirectSum.of
              (fun k => singularCohomologyB ℤ (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ k) (n + 2) x) =
            DirectSum.of (fun k => singularCohomologyB ℤ (MilnorJoin.Base G) ℤ k) n
              (Submodule.Quotient.mk c)

end KhovanovB
