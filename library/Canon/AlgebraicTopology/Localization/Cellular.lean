import Canon.AlgebraicTopology.CellularHomology.Basic
import Canon.AlgebraicTopology.Localization.Space
import Canon.Topology.Homotopy.Suspension
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.Topology.Category.TopCat.EpiMono

universe u

open CategoryTheory Limits AlgebraicTopology unitInterval

local notation "ℤ_" T => ULift (Localization (Int.primeToSubmonoid T))

noncomputable section

namespace PointedTopCat

/-- A *`J`-cell complex*: a based space `X` with based maps `jₙ : Jₙ → Xₙ`, `n ≥ 0`, such that
`X₀ = ∗`, `Jₙ` is a wedge of spaces in `J`, `Xₙ₊₁ = Cjₙ` (the pushout of `jₙ` along the cone
inclusion) and `X = colim Xₙ`. This is Mathlib's relative cell complex of the based map `∗ → X`,
indexed by `ℕ`, attaching at every stage cells `Z → CZ` with `Z ∈ J`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 3.3.3.
See more: Rognes, Spectral Sequences; Malkiewich, Spectra and stable homotopy theory.
Catalogue: ht-def-j-cell-complex-cell-attaching-map. -/
abbrev JCellComplex (J : ObjectProperty PointedTopCat.{u}) (X : PointedTopCat.{u}) :=
  HomotopicalAlgebra.RelativeCellComplex.{u}
    (fun (_ : ℕ) (Z : Subtype J) ↦ reducedConeIncl.app Z.1) (Under.mkIdInitial.to X)

namespace JCellComplex

variable {J : ObjectProperty PointedTopCat.{u}} {X : PointedTopCat.{u}} (K : JCellComplex J X)

/-- The *attaching map* `Z → X_j` of a cell `γ` attached at stage `j` along `Z ∈ J`: the
restriction of `j_j` to the summand.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 3.3.3.
See more: Rognes, Spectral Sequences; Malkiewich, Spectra and stable homotopy theory.
Catalogue: ht-def-j-cell-complex-cell-attaching-map. -/
def attachingMap (γ : K.Cells) : γ.i.1 ⟶ K.F.obj γ.j :=
  (K.attachCells γ.j γ.hj).cofan₁.inj γ.k ≫ (K.attachCells γ.j γ.hj).g₁

/-- The *cell* `γ`: the restriction of `CJ_j → X_{j+1} → X` to the summand `CZ`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 3.3.3.
See more: Rognes, Spectral Sequences; Malkiewich, Spectra and stable homotopy theory.
Catalogue: ht-def-j-cell-complex-cell-attaching-map. -/
def cell (γ : K.Cells) : reducedCone.obj γ.i.1 ⟶ X :=
  (K.attachCells γ.j γ.hj).cell γ.k ≫ K.incl.app (Order.succ γ.j)

end JCellComplex

/-- The circle `S¹`, the unit circle of `ℂ` based at `1`.
Original citation: May, Ponto, More Concise Algebraic Topology, §6.5.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-con-cellular-construction-of-localized-spheres-s-i-t. -/
def circle : PointedTopCat.{u} := of (ULift.{u} Circle) (ULift.up 1)

/-- The sphere `S^{n+1} = Σⁿ S¹` (index shifted by one).
Original citation: May, Ponto, More Concise Algebraic Topology, §6.5.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-con-cellular-construction-of-localized-spheres-s-i-t. -/
def circleSphere (n : ℕ) : PointedTopCat.{u} := (iteratedSuspension n).obj circle

/-- A *localization `φ : S¹ → S¹_T`*: a based path connected space `S¹_T` with `πₙ = 0` for
`n ≥ 2` and `π₁` abelian, with `φ_*` on `π₁` the localization `ℤ → ℤ_T` at the integers prime
to `T`, and of the homotopy type of a CW complex; so `S¹_T = K(ℤ_T, 1)` and `φ` induces
`ℤ → ℤ_T`. The usual telescope of power maps is one such model.
Original citation: May, Ponto, More Concise Algebraic Topology, §6.5.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-con-cellular-construction-of-localized-spheres-s-i-t. -/
structure CircleLocalization (T : Set ℕ) where
  /-- The space `S¹_T`. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  /-- The basepoint of `S¹_T`. -/
  pt : carrier
  /-- `φ : S¹ → S¹_T`. -/
  toFun : C(ULift.{u} Circle, carrier)
  map_one : toFun (ULift.up 1) = pt
  pathConnectedSpace : PathConnectedSpace carrier
  subsingleton_homotopyGroup : ∀ n, 2 ≤ n → Subsingleton (HomotopyGroup.Pi n carrier pt)
  mul_comm : ∀ a b : HomotopyGroup.Pi 1 carrier pt, a * b = b * a
  isLocalizedModule : IsLocalizedModule (Int.primeToSubmonoid T)
    (MonoidHom.toAdditive
      (Abelianization.map (HomotopyGroup.mapHom toFun map_one 0))).toIntLinearMap
  /-- `S¹_T` has the homotopy type of a (countable) CW complex. -/
  isCWType : ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : Topology.CWSpace Y) (y₀ : Y),
    Nonempty (ContinuousMap.BasedHomotopyEquiv pt y₀)

attribute [instance] CircleLocalization.topologicalSpace

namespace CircleLocalization

variable {T : Set ℕ} (L : CircleLocalization.{u} T)

/-- `S¹_T` as a based space.
Original citation: May, Ponto, More Concise Algebraic Topology, §6.5.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-con-cellular-construction-of-localized-spheres-s-i-t. -/
def obj : PointedTopCat.{u} := of L.carrier L.pt

/-- `φ : S¹ → S¹_T` as a based map.
Original citation: May, Ponto, More Concise Algebraic Topology, §6.5.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-con-cellular-construction-of-localized-spheres-s-i-t. -/
def map : circle ⟶ L.obj := Under.homMk (TopCat.ofHom L.toFun) (by ext ⟨⟩; exact L.map_one)

/-- The localized sphere `S^{n+1}_T = Σⁿ S¹_T` (index shifted by one).
Original citation: May, Ponto, More Concise Algebraic Topology, §6.5.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-con-cellular-construction-of-localized-spheres-s-i-t. -/
def localizedSphere (n : ℕ) : PointedTopCat.{u} := (iteratedSuspension n).obj L.obj

/-- The localization `φ = Σⁿ φ : S^{n+1} → S^{n+1}_T`.
Original citation: May, Ponto, More Concise Algebraic Topology, §6.5.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-con-cellular-construction-of-localized-spheres-s-i-t. -/
def toLocalizedSphere (n : ℕ) : circleSphere n ⟶ L.localizedSphere n :=
  (iteratedSuspension n).map L.map

/-- The collection `J_{S²_T}` of based spaces homeomorphic to some `Sⁿ_T`, `n ≥ 2`.
Original citation: May, Ponto, More Concise Algebraic Topology, §6.5.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-t-local-cw-complex. -/
def sphereCollection : ObjectProperty PointedTopCat.{u} :=
  fun Z ↦ ∃ n, 1 ≤ n ∧ Nonempty (Z ≅ L.localizedSphere n)

end CircleLocalization

/-- A *T-CW complex*: a cell complex whose cells attached at stage `n` are cones on copies of
`Sⁿ_T`, `n ≥ 1`, so that `Xₙ₊₁` is the `(n + 1)`-skeleton: `X₀ = X₁ = ∗`, the 2-cells are
attached along `S¹_T → ∗`, `X₂` is a wedge of `S²_T`, and the higher cells lie in `J_{S²_T}`.
Original citation: May, Ponto, More Concise Algebraic Topology, §6.5.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-t-local-cw-complex. -/
structure TCWComplex {T : Set ℕ} (L : CircleLocalization.{u} T) (X : PointedTopCat.{u}) extends
    JCellComplex (fun Z ↦ L.sphereCollection Z ∨ Nonempty (Z ≅ L.obj)) X where
  summand_iso : ∀ n (k : (attachCells n (not_isMax n)).ι), 1 ≤ n ∧
    Nonempty (((attachCells n (not_isMax n)).π k).1 ≅ L.localizedSphere (n - 1))

namespace TCWComplex

variable {T : Set ℕ} {L : CircleLocalization.{u} T} {X : PointedTopCat.{u}} (K : TCWComplex L X)

/-- `skeletonLT q = Y^{q-1}`, the union of the images of the stages `X_m`, `m < q`; `Y^{-1} = ∅`.
Original citation: May, Ponto, More Concise Algebraic Topology, 6.5.2.
See more: Miller, Lectures on Algebraic Topology; Friedl, Algebraic topology I-VI.
Catalogue: ht-def-cellular-chain-complex-4. -/
def skeletonLT (q : ℕ) : Set X.right := ⋃ m < q, Set.range (K.incl.app m).right

/-- The inclusion `Y^{q-1} → Y^q` of skeleta.
Original citation: May, Ponto, More Concise Algebraic Topology, 6.5.2.
See more: Miller, Lectures on Algebraic Topology; Friedl, Algebraic topology I-VI.
Catalogue: ht-def-cellular-chain-complex-4. -/
def skeletonIncl (q : ℕ) : TopCat.of (K.skeletonLT q) ⟶ TopCat.of (K.skeletonLT (q + 1)) :=
  TopCat.ofHom ⟨Set.inclusion fun _ hx ↦ by
    simp only [skeletonLT, Set.mem_iUnion] at hx ⊢
    obtain ⟨m, hm, h⟩ := hx
    exact ⟨m, Nat.lt_succ_of_lt hm, h⟩, continuous_inclusion _⟩

/-- The chain map `S_*(Y^{q-1}; ℤ_T) → S_*(Y^q; ℤ_T)` of singular chains.
Original citation: May, Ponto, More Concise Algebraic Topology, 6.5.2.
See more: Miller, Lectures on Algebraic Topology; Friedl, Algebraic topology I-VI.
Catalogue: ht-def-cellular-chain-complex-4. -/
def chainsIncl (q : ℕ) :=
  ((singularChainComplexFunctor (ModuleCat.{u} (ℤ_ T))).obj (ModuleCat.of _ (ℤ_ T))).map
    (K.skeletonIncl q)

/-- The connecting map `∂ : H_{q+1}(Y^{q+1}, Y^q; ℤ_T) → H_q(Y^q; ℤ_T)` of the pair.
Original citation: May, Ponto, More Concise Algebraic Topology, 6.5.2.
See more: Miller, Lectures on Algebraic Topology; Friedl, Algebraic topology I-VI.
Catalogue: ht-def-cellular-chain-complex-4. -/
def connecting (q : ℕ) :
    (cokernel (K.chainsIncl (q + 1))).homology (q + 1) ⟶
      (((singularChainComplexFunctor (ModuleCat.{u} (ℤ_ T))).obj (ModuleCat.of _ (ℤ_ T))).obj
        (TopCat.of (K.skeletonLT (q + 1)))).homology q :=
  (ShortComplex.ShortExact.mk'
    (S := ShortComplex.mk _ _ (cokernel.condition (K.chainsIncl (q + 1))))
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
    (haveI : Mono (K.skeletonIncl (q + 1)) :=
      (TopCat.mono_iff_injective _).2 fun _ _ h ↦
        Subtype.ext (by have e := congrArg Subtype.val h; exact e)
    (Functor.map_mono ((singularChainComplexFunctor (ModuleCat.{u} (ℤ_ T))).obj
      (ModuleCat.of _ (ℤ_ T))) (K.skeletonIncl (q + 1)) : Mono (K.chainsIncl (q + 1))))
    inferInstance).δ (q + 1) q rfl

/-- The *cellular chains* of a T-CW complex: `C_q(Y) = H_q(Y^q, Y^{q-1}; ℤ_T)`, with differential
`H_{q+1}(Y^{q+1}, Y^q) → H_q(Y^q) → H_q(Y^q, Y^{q-1})`, the connecting map of the triple.
Original citation: May, Ponto, More Concise Algebraic Topology, 6.5.2.
See more: Miller, Lectures on Algebraic Topology; Friedl, Algebraic topology I-VI.
Catalogue: ht-def-cellular-chain-complex-4. -/
def cellularChains : ChainComplex (ModuleCat.{u} (ℤ_ T)) ℕ :=
  ChainComplex.of (fun q ↦ (cokernel (K.chainsIncl q)).homology q)
    (fun q ↦ K.connecting q ≫ HomologicalComplex.homologyMap (cokernel.π (K.chainsIncl q)) q)
    fun q ↦ by
      have h : HomologicalComplex.homologyMap (cokernel.π (K.chainsIncl (q + 1))) (q + 1) ≫
          K.connecting q = 0 := by
        unfold connecting
        exact ShortComplex.ShortExact.comp_δ
          (S := ShortComplex.mk _ _ (cokernel.condition (K.chainsIncl (q + 1)))) _ _ _ _
      simp only [Category.assoc, reassoc_of% h, zero_comp, comp_zero]

end TCWComplex

/-- A based T-local space `Z` is *finite* if it is based homotopy equivalent to a T-CW complex
with finitely many cells.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 127.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-finite-t-local-space. -/
def IsFiniteTLocal {T : Set ℕ} (L : CircleLocalization.{u} T) {Z : Type u} [TopologicalSpace Z]
    (z₀ : Z) : Prop :=
  IsTLocalSpace T z₀ ∧ ∃ (Y : PointedTopCat.{u}) (K : TCWComplex L Y),
    Finite K.Cells ∧ Nonempty (ContinuousMap.BasedHomotopyEquiv z₀ Y.pt)

/-- A *finite T-local loop space*: a finite T-local space `Z` based homotopy equivalent to `ΩB`
for some T-local based space `B`.
Original citation: May, Ponto, More Concise Algebraic Topology, p. 127.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-finite-t-local-loop-space. -/
def IsFiniteTLocalLoopSpace {T : Set ℕ} (L : CircleLocalization.{u} T) {Z : Type u}
    [TopologicalSpace Z] (z₀ : Z) : Prop :=
  IsFiniteTLocal L z₀ ∧ ∃ B : PointedTopCat.{u}, IsTLocalSpace T B.pt ∧
    Nonempty (ContinuousMap.BasedHomotopyEquiv z₀ (loop.obj B).pt)

end PointedTopCat

end
