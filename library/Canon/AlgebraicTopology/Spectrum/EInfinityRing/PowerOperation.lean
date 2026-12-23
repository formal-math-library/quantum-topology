import Canon.AlgebraicTopology.Spectrum.EInfinityRing.RingSpace
import Canon.AlgebraicTopology.Quasicategory.MappingSpace
import Canon.AlgebraicGeometry.Spectral.ZariskiSpectrum
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup

universe u

open CategoryTheory Limits

noncomputable section

namespace EInfinitySpace

variable {X : Type u} [TopologicalSpace X] (E : EInfinitySpace X)

/-- A chosen binary operation `c ∈ C(2)` of the `E∞` operad: the basepoint `b` of
`BΣ₂ ≃ C(2)/Σ₂` (`C(2)` is contractible, so the choice is immaterial up to homotopy).
See more: Lurie, Elliptic Cohomology II: Orientations, Construction 1.6.22.
Catalogue: ht-con-the-power-operation-x-on-a-point-of-an-e-space. -/
def binaryOp : E.op.ops 2 :=
  Classical.choice ((E.isEInfinity.2 2).elim fun g _ => ⟨g PUnit.unit⟩)

/-- The point `x₂ = θ(c; x, x)`, image of the basepoint of `BΣ₂` under `u|_{BΣ₂}`.
See more: Lurie, Elliptic Cohomology II: Orientations, Construction 1.6.22.
Catalogue: ht-con-the-power-operation-x-on-a-point-of-an-e-space. -/
def square (x : X) : X := E.alg.act E.binaryOp ![x, x]

/-- A path in `C(2)` from `c` to `c·τ`, `τ ∈ Σ₂` the transposition; it descends to a generating
loop of `π₁(C(2)/Σ₂, b) = Σ₂` (`C(2)` is contractible, hence path-connected).
See more: Lurie, Elliptic Cohomology II: Orientations, Construction 1.6.22.
Catalogue: ht-con-the-power-operation-x-on-a-point-of-an-e-space. -/
def swapPath : Path E.binaryOp (E.op.relabel (Equiv.swap 0 1) E.binaryOp) :=
  have joined (a b : E.op.ops 2) : Joined a b := by
    obtain ⟨g, ⟨H⟩, -⟩ := E.isEInfinity.2 2
    exact (Joined.symm ⟨H.evalAt a⟩).trans ⟨H.evalAt b⟩
  (joined _ _).somePath

/-- The loop `t ↦ θ(γ(t); x, x)` at `x₂`, `γ = swapPath`: the image under `u|_{BΣ₂}` of the
generating loop of `BΣ₂` (it closes up since `θ(c·τ; x, x) = θ(c; x, x)`).
See more: Lurie, Elliptic Cohomology II: Orientations, Construction 1.6.22.
Catalogue: ht-con-the-power-operation-x-on-a-point-of-an-e-space. -/
def powerLoop (x : X) : Path (E.square x) (E.square x) where
  toFun t := E.alg.act (E.swapPath t) ![x, x]
  continuous_toFun := (E.alg.continuous_act 2).comp (E.swapPath.continuous.prodMk continuous_const)
  source' := by simp only [Path.source]; rfl
  target' := by
    have hc : ∀ i, ![x, x] i = x := fun i => by fin_cases i <;> rfl
    simp only [Path.target, E.alg.act_relabel]
    exact congrArg (E.alg.act E.binaryOp) (funext fun i => by simp only [Function.comp_apply, hc])

/-- The power operation `µ(x) ∈ π₁(X, x₂)`: the image of the nontrivial element of
`Σ₂ = π₁(BΣ₂, b)` under `u|_{BΣ₂} : BΣ₂ → X`, `u : Sym(∗) → X` the extension of `x`.
See more: Lurie, Elliptic Cohomology II: Orientations, Construction 1.6.22.
Catalogue: ht-con-the-power-operation-x-on-a-point-of-an-e-space. -/
def powerOperation (x : X) : FundamentalGroup X (E.square x) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (E.powerLoop x))

end EInfinitySpace

namespace EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace P)

/-- The multiplicative `E∞` structure on `Ω^∞A`: the `G`-action `ξ` (monoid `π₀A` under
multiplication, not grouplike), as opposed to the additive structure `θ`.
See more: Lurie, Elliptic Cohomology II: Orientations, Example 1.6.24.
Catalogue: ht-def-multiplicative-power-operation-m-on-an-e-ring. -/
def mulEInfinitySpace : EInfinitySpace A.carrier := ⟨P.mul, P.isEInfinity_mul, A.mulAct⟩

/-- `µ(x)` for the multiplicative structure, moved to `π₁(A) = π₁(A, 0)`: the loop
`t ↦ θ(c; µ(x)(t), y)` with `[y] = -[x₂]` in the ring `π₀A`, conjugated by a path to `0`
(`π₁` of an `H`-space is abelian, so the identification does not depend on the path).
See more: Lurie, Elliptic Cohomology II: Orientations, Example 1.6.24.
Catalogue: ht-def-multiplicative-power-operation-m-on-an-e-ring. -/
def mulPowerOperation (R : A.Pi0Ring) (x : A.carrier) : A.homotopyGroup 1 :=
  have h : ∃ y, Joined (A.addAct.act (Classical.choice ((P.isEInfinity_add.2 2).elim
      fun g _ => ⟨g PUnit.unit⟩)) ![A.mulEInfinitySpace.square x, y]) A.zero := by
    obtain ⟨y, hy⟩ := ZerothHomotopy.mk_surjective (R.equiv (R.equiv.symm (.mk A.zero) -
      R.equiv.symm (.mk (A.mulEInfinitySpace.square x))))
    have key := R.map_add (R.equiv.symm (.mk (A.mulEInfinitySpace.square x)))
      (R.equiv.symm (.mk A.zero) - R.equiv.symm (.mk (A.mulEInfinitySpace.square x)))
    rw [add_sub_cancel, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← hy] at key
    exact ⟨y, Quotient.exact key.symm⟩
  HomotopyGroup.pi1MulEquivFundamentalGroup.symm
    (FundamentalGroup.fundamentalGroupMulEquivOfPath h.choose_spec.somePath
      (FundamentalGroup.map ⟨fun z => A.addAct.act (Classical.choice ((P.isEInfinity_add.2 2).elim
        fun g _ => ⟨g PUnit.unit⟩)) ![z, h.choose], (A.addAct.continuous_act 2).comp
          (continuous_const.prodMk (continuous_id.matrixVecCons continuous_const))⟩ _
        (A.mulEInfinitySpace.powerOperation x)))

/-- The multiplicative power operation `η_m : π₀A → π₁A`, `η_m([x]) = µ(x)` for the
multiplicative `E∞` structure on `Ω^∞A`, evaluated at a chosen point `x` of the component.
See more: Lurie, Elliptic Cohomology II: Orientations, Example 1.6.24.
Catalogue: ht-def-multiplicative-power-operation-m-on-an-e-ring. -/
def etaMul (R : A.Pi0Ring) (a : R.ring) : A.homotopyGroup 1 :=
  A.mulPowerOperation R (ZerothHomotopy.mk_surjective (R.equiv a)).choose

/-- An `E∞` ring `A` is *rational* if `π₀A` is a `ℚ`-vector space: every nonzero integer is a
unit of the commutative ring `π₀A` (the zero ring included).
See more: Lurie, A survey of elliptic cohomology, Remark 3.10.
Catalogue: ht-def-rational-spectrum-rational-e-ring. -/
def IsRational : Prop :=
  ∃ R : A.Pi0Ring, ∀ n : ℕ, n ≠ 0 → IsUnit (n : R.ring)

end EInfinityRingSpace

namespace CategoryTheory

variable {D : Type u} [Category.{u} D]

/-- The groupoid `D^≃_{/E}` of objects `d` of `D` with an isomorphism `d ≅ E` (a full subcategory
of `D_{/E}`; contractible, with an isofibration to `D`).
See more: Lurie, Elliptic Cohomology II: Orientations, p. 221, prose.
Catalogue: ht-def-moduli-space-of-e-structures-on-a-homotopy-commutative-ring. -/
abbrev IsoOver (E : D) : Type u := ObjectProperty.FullSubcategory fun f : Over E => IsIso f.hom

end CategoryTheory

namespace SSet

variable {D : Type u} [Category.{u} D]

/-- The moduli space `M(E) = CAlg(Sp) ×_{CAlg(hSp)} {E}` of `E∞` structures on a homotopy
commutative ring `E ∈ D = CAlg(hSp)`, for the forgetful map `Φ : X → N(D)` from the ∞-category
`X = CAlg(Sp)`: the pullback `X ×_{N D} N(D^≃_{/E})`, a model of the homotopy fibre over `E`.
See more: Lurie, Elliptic Cohomology II: Orientations, p. 221, prose.
Catalogue: ht-def-moduli-space-of-e-structures-on-a-homotopy-commutative-ring. -/
def moduliOfEInfinityStructures {X : SSet.{u}} (Φ : X ⟶ nerve D) (E : D) : SSet.{u} :=
  pullback Φ (nerveMap (ObjectProperty.ι (fun f : Over E => IsIso f.hom) ⋙ Over.forget E))

open SimplexCategory Simplicial in
/-- The moduli space `M(f) = Map_X(x, a) ×_{Hom_D(Φx, Φa)} {f}` of `E∞` structures on a map
`f : Φx ⟶ Φa` of homotopy commutative rings, for `Φ : X → N(D)`: the subcomplex of the right
mapping space `Hom^R_X(x, a)` of simplices whose edges to the last vertex (the edges `x → a`;
`Hom^R_{N D}(Φx, Φa)` is the discrete set `D(Φx, Φa)`) are sent by `Φ` to `f`.
See more: Lurie, Elliptic Cohomology II: Orientations, p. 221, prose.
Catalogue: ht-def-moduli-space-of-e-structures-on-a-homotopy-commutative-ring. -/
def moduliOfEInfinityStructuresHom {X : SSet.{u}} (Φ : X ⟶ nerve D) (x a : X _⦋0⦌)
    (f : nerveEquiv (Φ.app _ x) ⟶ nerveEquiv (Φ.app _ a)) : Subcomplex (addTop.op ⋙ X) where
  obj n := {σ | σ ∈ (homR X x a).obj n ∧ ∀ i : Fin (n.unop.len + 1),
    Φ.app _ (X.map (mkOfLe i.castSucc (Fin.last _) (Fin.le_last _)).op σ) =
      ComposableArrows.mk₁ f}
  map {n m} g σ hσ := by
    refine ⟨(homR X x a).map g hσ.1, fun i => ?_⟩
    have e : mkOfLe i.castSucc (Fin.last _) (Fin.le_last _) ≫ addTop.map g.unop =
        mkOfLe (g.unop.toOrderHom i).castSucc (Fin.last _) (Fin.le_last _) := by
      ext j; fin_cases j
      · exact congrArg Fin.val (addTop_map_apply_castSucc g.unop i)
      · exact congrArg Fin.val (addTop_map_apply_last g.unop)
    have h := hσ.2 (g.unop.toOrderHom i)
    rw [← e] at h
    exact (congrArg (Φ.app _) (Functor.map_comp_apply X _ _ σ)).symm.trans h

end SSet
