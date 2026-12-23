import Canon.AlgebraicTopology.TQFT.FiniteGauge.Twisted
import Mathlib.Algebra.Category.FGModuleCat.Abelian

noncomputable section

open CategoryTheory Simplicial
open scoped Topology

universe u v

namespace HomotopyGaugeTheory.Sanity

/-- A point has one path component. -/
instance subsingleton_zerothHomotopy_punit : Subsingleton (ZerothHomotopy PUnit.{1}) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun p q => by rw [Subsingleton.elim p q]⟩

/-- The path component of the point. -/
local instance : Unique (ZerothHomotopy PUnit.{1}) :=
  uniqueOfSubsingleton (ZerothHomotopy.mk .unit)

/-- Every homotopy group of a subsingleton space is trivial. -/
instance subsingleton_homotopyGroup_of_subsingleton {Y : Type} [TopologicalSpace Y]
    [Subsingleton Y] (N : Type) (y : Y) : Subsingleton (HomotopyGroup N Y y) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun p q => by
    rw [DFunLike.ext p q fun _ => Subsingleton.elim _ _]⟩

/-- A space without points has no path components. -/
theorem isEmpty_zerothHomotopy (Y : Type*) [TopologicalSpace Y] [IsEmpty Y] :
    IsEmpty (ZerothHomotopy Y) :=
  ⟨fun c => isEmptyElim (GroupoidRing.basepoint c)⟩

/-- The correspondence `pt → I × I` at the corner `(0, 0)`. -/
def cornerMap : C(Unit, unitInterval × unitInterval) := ContinuousMap.const Unit (0, 0)

/-- The correspondence `pt → Bool × pt` at `true`. -/
def trueMap : C(Unit, Bool × Unit) := ContinuousMap.const Unit (true, ())

/-- The correspondence `Bool → pt × pt`. -/
def boolCorr : C(Bool, Unit × Unit) := ContinuousMap.const Bool ((), ())

/-- The leg `pt → Bool` at `true`. -/
def trueLeg : C(Unit, Bool) := ContinuousMap.const Unit true

/-- The point of the homotopy fibre of `boolCorr` over the sheet `b`. -/
def fibreAt (b : Bool) : hofib boolCorr ((), ()) :=
  ⟨(ContinuousMap.const unitInterval ((), ()), b, ()), rfl, rfl⟩

/-- The TQFT with empty target assigns the zero algebra to a point (`Map(pt, ∅) = ∅`).
Catalogue: qt-con-the-quantization-functor-sum-n. -/
theorem targetTheory_punit_empty (m : ℕ) : Subsingleton (targetTheory ℂ m PUnit.{1} Empty) := by
  have : IsEmpty C(PUnit.{1}, Empty) := ⟨fun f => (f PUnit.unit).elim⟩
  have := isEmpty_zerothHomotopy C(PUnit.{1}, Empty)
  infer_instance

/-- The TQFT with any target assigns a non-zero algebra to the empty manifold
(`Map(∅, X)` is a point).
Catalogue: qt-con-the-quantization-functor-sum-n. -/
theorem targetTheory_pempty_nontrivial (m : ℕ) (X : Type) [TopologicalSpace X] :
    Nontrivial (targetTheory ℂ m PEmpty X) := by
  let f₀ : C(PEmpty, X) := ⟨fun p => p.elim, continuous_of_discreteTopology⟩
  have : Inhabited (ZerothHomotopy C(PEmpty, X)) := ⟨ZerothHomotopy.mk f₀⟩
  infer_instance

open scoped Classical in
/-- `Sum_2(X) = R_1(X)`: on each component `c` the value on objects at `n = 2` is the group algebra
`K[π₁(X, x_c)]` (the tower factor ranges over the empty product `π₁ × ⋯ × π₀`), and every element
of it occurs.
Catalogue: qt-con-the-quantization-functor-sum-n. -/
theorem sumObj_zero_component (X : Type) [TopologicalSpace X] (c : ZerothHomotopy X)
    (a : MonoidAlgebra ℂ (HomotopyGroup (Fin 1) X (GroupoidRing.basepoint c))) :
    ∃ s : sumObj ℂ 0 X, s c isEmptyElim = a :=
  ⟨Pi.single c fun _ => a, by rw [Pi.single_eq_same]⟩

/-- The homotopy fibre over a point outside the image is not empty: the fibre of
`(0, 0) : pt → I × I` over `(1, 1)` contains the diagonal path.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofib_cornerMap_nonempty : Nonempty (hofib cornerMap (1, 1)) :=
  ⟨⟨(⟨fun t => (t, t), by fun_prop⟩, (), ()), rfl, rfl⟩⟩

/-- The homotopy fibre over a point of another path component is empty:
`true : pt → Bool × pt` over `(false, *)`.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofib_trueMap_isEmpty : IsEmpty (hofib trueMap (false, ())) := ⟨fun x => by
  have h := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
    (f := fun t => (x.1.1 t).1) (continuous_fst.comp x.1.1.continuous) (x := 0) (y := 1)
  have h0 : (x.1.1 0).1 = true := congrArg Prod.fst x.2.1
  have h1 : (x.1.1 1).1 = false := congrArg Prod.fst x.2.2
  exact Bool.noConfusion (h0.symm.trans (h.trans h1))⟩

/-- `Sum_n(C)` is the zero algebra when the base point lies in a component `C` does not reach,
although `C` itself is a point.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sumBimodule_trueMap_subsingleton (m : ℕ) :
    Subsingleton (sumBimodule ℂ m trueMap (false, ())) := by
  have := hofib_trueMap_isEmpty
  have := isEmpty_zerothHomotopy (hofib trueMap (false, ()))
  infer_instance

/-- `G` is empty when the base points of `F` and `F'` lie over different sheets of `Bool`: the
comparison map sends `D = pt` to the sheet `true` of both.
Catalogue: qt-con-sum-n-on-a-2-morphism-the-multi-module-from-g. -/
theorem multiModuleFibre_isEmpty :
    IsEmpty (multiModuleFibre trueLeg trueLeg rfl ((), ()) (fibreAt true) (fibreAt false)) :=
  ⟨fun x => by
    have h := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
      (f := fun t => (x.1.1 t).2.1.2.1)
      (continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp
        (continuous_snd.comp x.1.1.continuous)))) (x := 0) (y := 1)
    have h0 : (x.1.1 0).2.1.2.1 = true :=
      congrArg (fun y : hofib boolCorr ((), ()) × hofib boolCorr ((), ()) => y.2.1.2.1) x.2.1
    have h1 : (x.1.1 1).2.1.2.1 = false :=
      congrArg (fun y : hofib boolCorr ((), ()) × hofib boolCorr ((), ()) => y.2.1.2.1) x.2.2
    exact Bool.noConfusion (h0.symm.trans (h.trans h1))⟩

/-- `G` is not empty when both base points lie over the sheet the comparison map hits.
Catalogue: qt-con-sum-n-on-a-2-morphism-the-multi-module-from-g. -/
theorem multiModuleFibre_nonempty :
    Nonempty (multiModuleFibre trueLeg trueLeg rfl ((), ()) (fibreAt true) (fibreAt true)) :=
  ⟨⟨(ContinuousMap.const unitInterval (fibreAt true, fibreAt true),
    ⟨(ContinuousMap.const unitInterval ((), ()), (), ()), rfl, rfl⟩, ()), rfl, rfl⟩⟩

/-- `Sum_n(D)` is the zero algebra when `G` is empty, although `D`, `H` are points.
Catalogue: qt-con-sum-n-on-a-2-morphism-the-multi-module-from-g. -/
theorem sumMultiModule_subsingleton (m : ℕ) :
    Subsingleton
      (sumMultiModule ℂ m trueLeg trueLeg rfl ((), ()) (fibreAt true) (fibreAt false)) := by
  have := multiModuleFibre_isEmpty
  have := isEmpty_zerothHomotopy
    (multiModuleFibre trueLeg trueLeg rfl ((), ()) (fibreAt true) (fibreAt false))
  infer_instance

/-- The point with the zero cocycle is an object of `F H^τ_n`.
Catalogue: qt-con-the-twisted-category-f-h-n-and-twisted-functor-f. -/
theorem twistedSpace_nonempty (n : ℕ) : Nonempty (TwistedSpace.{0} n) :=
  ⟨⟨TopCat.of PUnit.{1}, ⟨0, inferInstance, fun _ _ => ⟨inferInstance, fun _ => inferInstance⟩⟩,
    0⟩⟩

/-- On a space with at most one point, the `T`-valued 1-cocycle of an object vanishes (the
degenerate 2-simplex has three equal faces, so `δτ = τ`).
Catalogue: qt-con-the-twisted-category-f-h-n-and-twisted-functor-f. -/
theorem twistedSpace_cocycle_eq_zero (S : TwistedSpace.{u} 1) [Subsingleton S.X]
    (σ : (TopCat.toSSet.obj S.X) _⦋1⦌) :
    (S.τ : S.X.SimplexCochain (AddCircle (1 : ℝ)) 1) σ = 0 := by
  have : Subsingleton ((TopCat.toSSet.obj S.X) _⦋1⦌) :=
    ⟨fun a b => (TopCat.toSSetObjEquiv S.X _).injective
      (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩
  have h := congrFun (AddMonoidHom.mem_ker.mp S.τ.2) ((TopCat.toSSet.obj S.X).σ 0 σ)
  have hδ : ∀ i, (TopCat.toSSet.obj S.X).δ i ((TopCat.toSSet.obj S.X).σ 0 σ) = σ :=
    fun _ => Subsingleton.elim _ _
  simp only [TopCat.singularCoboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hδ,
    Fin.sum_univ_succ, Fin.sum_univ_zero] at h
  simpa [pow_succ] using h

/-- Every object has the identity correspondence, with the zero homotopy, as a 1-morphism.
Catalogue: qt-con-the-twisted-category-f-h-n-and-twisted-functor-f. -/
theorem twistedCorrespondence_id_nonempty {k : ℕ} (S : TwistedSpace.{u} (k + 1)) :
    Nonempty (TwistedCorrespondence S S) :=
  ⟨{ C := S.X, finite := S.finite, fst := 𝟙 _, snd := 𝟙 _, η := 0,
     coboundary_eq := by rw [map_zero, sub_self] }⟩

/-- A homotopy group with at most one element has exactly one. -/
theorem card_homotopyGroup_eq_one {Y : Type} [TopologicalSpace Y] {i : ℕ} {y : Y}
    (h : Subsingleton (π_ i Y y)) : Nat.card (π_ i Y y) = 1 :=
  Nat.card_eq_one_iff_unique.mpr ⟨h, ⟨Quotient.mk _ GenLoop.const⟩⟩

/-- The weight `Π_{1 ≤ i ≤ D} |π_i(X, x)|^{(-1)^i}` at a point whose homotopy groups in
degrees `1, …, D` are trivial except in degree `k`, where there are `n` elements. -/
theorem prod_card_homotopyGroup_eq_single {X : Type} [TopologicalSpace X] (x : X) {k D : ℕ}
    (hk : k ∈ Finset.Icc 1 D) {n : ℕ} (hn : Nat.card (π_ k X x) = n)
    (hi : ∀ i ∈ Finset.Icc 1 D, i ≠ k → Subsingleton (π_ i X x)) :
    ∏ i ∈ Finset.Icc 1 D, (Nat.card (π_ i X x) : ℂ) ^ ((-1 : ℤ) ^ i) =
      (n : ℂ) ^ ((-1 : ℤ) ^ k) := by
  rw [Finset.prod_eq_single_of_mem k hk fun i hi' hne => by
    rw [card_homotopyGroup_eq_one (hi i hi' hne), Nat.cast_one, one_zpow], hn]

/-- `m = -1`: on a connected space the twisted count is the phase of its one component (a point
has no higher homotopy, so its weight is `1`).
Catalogue: qt-def-twisted-m-algebra-twisted-tqft-by-a-class-h-n-x-t. -/
theorem twistedCount_punit (D : ℕ) (τ : ZerothHomotopy PUnit.{1} → Circle) :
    twistedCount D PUnit.{1} τ = (τ default : ℂ) := by
  rw [twistedCount, finsum_unique, Finset.prod_eq_one fun i _ => by
    rw [card_homotopyGroup_eq_one (subsingleton_homotopyGroup_of_subsingleton (Fin i) _),
      Nat.cast_one, one_zpow], mul_one]

/-- `m = -1`, `τ ≡ 1`: the untwisted `R_{-1}` of (8.2) on a `K(G, 1)` (connected, `|π₁| = n` at
every point, no higher homotopy) is its homotopy cardinality `1/|G|`, not its number of
components.
Catalogue: qt-def-twisted-m-algebra-twisted-tqft-by-a-class-h-n-x-t. -/
theorem twistedCount_one_classifyingSpace {X : Type} [TopologicalSpace X]
    [Subsingleton (ZerothHomotopy X)] (x₀ : X) (n : ℕ) (h1 : ∀ x : X, Nat.card (π_ 1 X x) = n)
    (hi : ∀ i, 2 ≤ i → ∀ x : X, Subsingleton (π_ i X x)) {D : ℕ} (hD : 1 ≤ D) :
    twistedCount D X (fun _ => 1) = (n : ℂ)⁻¹ := by
  have : Unique (ZerothHomotopy X) := uniqueOfSubsingleton (ZerothHomotopy.mk x₀)
  rw [twistedCount, finsum_unique, prod_card_homotopyGroup_eq_single _
    (Finset.mem_Icc.mpr ⟨le_rfl, hD⟩) (h1 _) fun i hi' hne =>
      hi i (by rw [Finset.mem_Icc] at hi'; omega) _, Circle.coe_one, one_mul, pow_one,
    zpow_neg_one]

/-- `m = -1`: on a simply connected space with `|π₂| = n` at every point and no higher homotopy
(a `K(A, 2)`), the phase is multiplied by the weight `|π₂|^{(-1)²} = n`.
Catalogue: qt-def-twisted-m-algebra-twisted-tqft-by-a-class-h-n-x-t. -/
theorem twistedCount_eilenbergMacLane_two {X : Type} [TopologicalSpace X]
    [Subsingleton (ZerothHomotopy X)] (x₀ : X) (n : ℕ) (h1 : ∀ x : X, Subsingleton (π_ 1 X x))
    (h2 : ∀ x : X, Nat.card (π_ 2 X x) = n) (hi : ∀ i, 3 ≤ i → ∀ x : X, Subsingleton (π_ i X x))
    {D : ℕ} (hD : 2 ≤ D) (τ : ZerothHomotopy X → Circle) :
    twistedCount D X τ = (τ (ZerothHomotopy.mk x₀) : ℂ) * n := by
  have : Unique (ZerothHomotopy X) := uniqueOfSubsingleton (ZerothHomotopy.mk x₀)
  rw [twistedCount, finsum_unique, prod_card_homotopyGroup_eq_single _
    (Finset.mem_Icc.mpr ⟨by omega, hD⟩) (h2 _) fun i hi' hne => by
      rw [Finset.mem_Icc] at hi'
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · obtain rfl : i = 1 := by omega
        exact h1 _
      · exact hi i h _,
    Subsingleton.elim (default : ZerothHomotopy X) (ZerothHomotopy.mk x₀)]
  norm_num

/-- `m = 0`: a component with non-trivial holonomy character contributes nothing.
Catalogue: qt-def-twisted-m-algebra-twisted-tqft-by-a-class-h-n-x-t. -/
theorem twistedComponentFunctions_apply_eq_zero {X : Type} [TopologicalSpace X]
    {χ : ∀ c : ZerothHomotopy X, FundamentalGroup X (GroupoidRing.basepoint c) →* Circle}
    {f : GroupoidRing.ComponentFunctions ℂ X} (hf : f ∈ twistedComponentFunctions X χ)
    {c : ZerothHomotopy X} {g : FundamentalGroup X (GroupoidRing.basepoint c)} (hg : χ c g ≠ 1) :
    f c = 0 := by
  have hf' : ∀ c g, (χ c g : ℂ) * f c = f c := hf
  have h : ((χ c g : ℂ) - 1) * f c = 0 := by rw [sub_mul, one_mul, hf' c g, sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr fun h' => hg (Circle.coe_eq_one.mp h'))

/-- `m = 0`: with trivial characters the twisted algebra is all of `R_0(X)`.
Catalogue: qt-def-twisted-m-algebra-twisted-tqft-by-a-class-h-n-x-t. -/
theorem twistedComponentFunctions_one (X : Type) [TopologicalSpace X] :
    twistedComponentFunctions X (fun _ => 1) = ⊤ := by
  refine eq_top_iff.mpr fun f _ => ?_
  change ∀ c g, _
  intro c g
  simp

/-- `m = -1`: the product of (8.2) over all `i ≥ 1` is the product cut at `D` when `π_i = 0`
above `D` (so on `F H` the bound of `IsFiniteHomotopyType X D` gives the printed value).
Catalogue: qt-def-twisted-m-algebra-twisted-tqft-by-a-class-h-n-x-t. -/
theorem twistedCardinality_eq_twistedCount {X : Type} [TopologicalSpace X] {D : ℕ}
    (h : ∀ i, D < i → ∀ x : X, Subsingleton (π_ i X x)) (τ : ZerothHomotopy X → Circle) :
    twistedCardinality X τ = twistedCount D X τ := by
  refine finsum_congr fun c => congrArg _ ?_
  refine finprod_cond_eq_prod_of_cond_iff _ fun {i} hi => ?_
  rw [Finset.mem_Icc]
  refine ⟨fun h1 => ⟨h1, ?_⟩, fun h1 => h1.1⟩
  by_contra hD
  exact hi (by rw [card_homotopyGroup_eq_one (h i (by omega) _), Nat.cast_one, one_zpow])

/-- `m = -1`: the cut product does not depend on the cut once it lies above the last non-trivial
homotopy group.
Catalogue: qt-def-twisted-m-algebra-twisted-tqft-by-a-class-h-n-x-t. -/
theorem twistedCount_eq_of_le {X : Type} [TopologicalSpace X] {D D' : ℕ}
    (h : ∀ i, D < i → ∀ x : X, Subsingleton (π_ i X x)) (hD : D ≤ D')
    (τ : ZerothHomotopy X → Circle) : twistedCount D X τ = twistedCount D' X τ :=
  (twistedCardinality_eq_twistedCount h τ).symm.trans
    (twistedCardinality_eq_twistedCount (D := D') (fun i hi => h i (by omega)) τ)

/-- `m = -1`: on a point the twisted cardinality is the phase of its one component.
Catalogue: qt-def-twisted-m-algebra-twisted-tqft-by-a-class-h-n-x-t. -/
theorem twistedCardinality_punit (τ : ZerothHomotopy PUnit.{1} → Circle) :
    twistedCardinality PUnit.{1} τ = (τ default : ℂ) := by
  rw [twistedCardinality_eq_twistedCount (D := 0)
    (fun i _ _ => subsingleton_homotopyGroup_of_subsingleton (Fin i) _), twistedCount_punit]

/-- `m = -1`, `τ ≡ 1`: on a `K(G, 1)` with `|G| = n` the twisted cardinality is `1/n`, with no
bound to choose.
Catalogue: qt-def-twisted-m-algebra-twisted-tqft-by-a-class-h-n-x-t. -/
theorem twistedCardinality_one_classifyingSpace {X : Type} [TopologicalSpace X]
    [Subsingleton (ZerothHomotopy X)] (x₀ : X) (n : ℕ) (h1 : ∀ x : X, Nat.card (π_ 1 X x) = n)
    (hi : ∀ i, 2 ≤ i → ∀ x : X, Subsingleton (π_ i X x)) :
    twistedCardinality X (fun _ => 1) = (n : ℂ)⁻¹ := by
  rw [twistedCardinality_eq_twistedCount (D := 1) fun i hi' => hi i hi',
    twistedCount_one_classifyingSpace x₀ n h1 hi le_rfl]

/-- `m = -1`: on a `K(A, 2)` with `|A| = n` the phase is multiplied by `|π₂|^{(-1)²} = n`: the
product reaches past `π₁`.
Catalogue: qt-def-twisted-m-algebra-twisted-tqft-by-a-class-h-n-x-t. -/
theorem twistedCardinality_eilenbergMacLane_two {X : Type} [TopologicalSpace X]
    [Subsingleton (ZerothHomotopy X)] (x₀ : X) (n : ℕ) (h1 : ∀ x : X, Subsingleton (π_ 1 X x))
    (h2 : ∀ x : X, Nat.card (π_ 2 X x) = n) (hi : ∀ i, 3 ≤ i → ∀ x : X, Subsingleton (π_ i X x))
    (τ : ZerothHomotopy X → Circle) :
    twistedCardinality X τ = (τ (ZerothHomotopy.mk x₀) : ℂ) * n := by
  rw [twistedCardinality_eq_twistedCount (D := 2) fun i hi' => hi i hi',
    twistedCount_eilenbergMacLane_two x₀ n h1 h2 hi le_rfl]

/-- `m = 0`: a component with non-trivial holonomy character contributes nothing to the sum of
the invariant lines.
Catalogue: qt-def-twisted-m-algebra-twisted-tqft-by-a-class-h-n-x-t. -/
theorem twistedInvariantLines_apply_eq_zero {X : Type} [TopologicalSpace X]
    {χ : ∀ c : ZerothHomotopy X, FundamentalGroup X (GroupoidRing.basepoint c) →* Circle}
    {f : GroupoidRing.ComponentFunctions ℂ X} (hf : f ∈ twistedInvariantLines X χ)
    {c : ZerothHomotopy X} {g : FundamentalGroup X (GroupoidRing.basepoint c)} (hg : χ c g ≠ 1) :
    f c = 0 := by
  have h : ((χ c g : ℂ) - 1) * f c = 0 := by rw [sub_mul, one_mul, hf.2 c g, sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr fun h' => hg (Circle.coe_eq_one.mp h'))

/-- `m = 0`: on a point with trivial character the invariant line is summed: the constant `1`
lies in the twisted `0`-algebra.
Catalogue: qt-def-twisted-m-algebra-twisted-tqft-by-a-class-h-n-x-t. -/
theorem twistedInvariantLines_punit_const_one_mem :
    (fun _ => 1 : GroupoidRing.ComponentFunctions ℂ PUnit.{1}) ∈
      twistedInvariantLines PUnit.{1} (fun _ => 1) :=
  ⟨Set.toFinite _, fun c g => by rw [MonoidHom.one_apply, Circle.coe_one, one_mul]⟩

/-- Two points of a discrete space joined by a path are equal. -/
theorem eq_of_joined_discrete {Y : Type} [TopologicalSpace Y] [DiscreteTopology Y] {a b : Y}
    (h : Joined a b) : a = b := by
  simpa using PreconnectedSpace.constant inferInstance h.somePath.continuous (x := 0) (y := 1)

/-- The path components of a discrete space are its points. -/
def zerothHomotopyDiscreteOut (Y : Type) [TopologicalSpace Y] [DiscreteTopology Y] :
    ZerothHomotopy Y → Y :=
  Quotient.lift id fun _ _ h => eq_of_joined_discrete h

/-- The discrete space `ℕ` has infinitely many path components. -/
theorem infinite_zerothHomotopy_nat : Infinite (ZerothHomotopy ℕ) :=
  Infinite.of_surjective (zerothHomotopyDiscreteOut ℕ) fun n => ⟨ZerothHomotopy.mk n, rfl⟩

/-- `m = 0`, the invariant lines are summed, not multiplied: on the discrete space `ℕ`
(infinitely many components, trivial characters) the constant function `1` has every value
invariant but infinite support, so it is not in the twisted `0`-algebra.
Catalogue: qt-def-twisted-m-algebra-twisted-tqft-by-a-class-h-n-x-t. -/
theorem twistedInvariantLines_const_one_not_mem :
    (fun _ => 1 : GroupoidRing.ComponentFunctions ℂ ℕ) ∉
      twistedInvariantLines ℕ (fun _ => 1) := by
  intro h
  have hfin : (Function.support (fun _ => 1 : ZerothHomotopy ℕ → ℂ)).Finite := h.1
  rw [Function.support_const one_ne_zero] at hfin
  have := infinite_zerothHomotopy_nat
  exact Set.infinite_univ hfin

/-- `m = 0`, the auxiliary product of the invariant lines: on the discrete space `ℕ` with
trivial characters the constant function `1` is a member.
Catalogue: qt-def-twisted-m-algebra-twisted-tqft-by-a-class-h-n-x-t. -/
theorem twistedComponentFunctions_const_one_mem :
    (fun _ => 1 : GroupoidRing.ComponentFunctions ℂ ℕ) ∈
      twistedComponentFunctions ℕ (fun _ => 1) :=
  fun c g => by rw [MonoidHom.one_apply, Circle.coe_one, one_mul]

/-- `m = 0`: with finitely many components the sum of the invariant lines is their product.
Catalogue: qt-def-twisted-m-algebra-twisted-tqft-by-a-class-h-n-x-t. -/
theorem twistedInvariantLines_eq_twistedComponentFunctions {X : Type} [TopologicalSpace X]
    [Finite (ZerothHomotopy X)]
    (χ : ∀ c : ZerothHomotopy X, FundamentalGroup X (GroupoidRing.basepoint c) →* Circle) :
    twistedInvariantLines X χ = twistedComponentFunctions X χ :=
  Submodule.ext fun f => ⟨fun (h : f ∈ twistedInvariantLines X χ) => h.2,
    fun (h : f ∈ twistedComponentFunctions X χ) => ⟨Set.toFinite _, h⟩⟩

section TwistedGroupoidAlgebra

variable {X : Type} [TopologicalSpace X]
  (θ : ∀ c : ZerothHomotopy X, {θ : FundamentalGroup X (GroupoidRing.basepoint c) ×
    FundamentalGroup X (GroupoidRing.basepoint c) → Circle //
      groupCohomology.IsNormalizedMulCocycle₂ θ})

/-- The generator `l_g` of the factor `ℂ^{θ_c}[π₁(X, x_c)]` of `R_1^τ(X)`. -/
def twistedGen (c : ZerothHomotopy X) (g : FundamentalGroup X (GroupoidRing.basepoint c)) :
    GroupGrading.carrier
      (CrossedGroupAlgebra.twistedPiece ℂ fun q => Circle.toUnits ((θ c).1 q)) :=
  ⟨CrossedGroupAlgebra.twistedOp ℂ (fun q => Circle.toUnits ((θ c).1 q)) g,
    Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨g, Submodule.subset_span (Set.mem_singleton _)⟩)⟩

/-- The operator on `ℂ[π₁(X, x_c)]` of an element of the factor at `c`. -/
def factorOp {c : ZerothHomotopy X}
    (a : GroupGrading.carrier
      (CrossedGroupAlgebra.twistedPiece ℂ fun q => Circle.toUnits ((θ c).1 q))) :
    Module.End ℂ (FundamentalGroup X (GroupoidRing.basepoint c) →₀ ℂ) :=
  a.1

/-- `l_g e_γ = θ_c(g, γ) e_{gγ}`. -/
theorem factorOp_twistedGen_single (c : ZerothHomotopy X)
    (g γ : FundamentalGroup X (GroupoidRing.basepoint c)) (k : ℂ) :
    factorOp θ (twistedGen θ c g) (Finsupp.single γ k) =
      Finsupp.single (g * γ) (((θ c).1 (g, γ) : ℂ) * k) := by
  simp only [factorOp, twistedGen, CrossedGroupAlgebra.twistedOp, Finsupp.lsum_single,
    LinearMap.smul_apply, Finsupp.lsingle_apply, Finsupp.smul_single, smul_eq_mul,
    Circle.toUnits_apply, Units.val_mk0]

/-- `m = 1`: in each factor `l_g l_h = θ_c(g, h) l_{gh}`, by the cocycle condition of `θ_c`.
Catalogue: qt-def-twisted-m-algebra-twisted-tqft-by-a-class-h-n-x-t. -/
theorem twistedGen_mul (c : ZerothHomotopy X)
    (g h : FundamentalGroup X (GroupoidRing.basepoint c)) :
    twistedGen θ c g * twistedGen θ c h = ((θ c).1 (g, h) : ℂ) • twistedGen θ c (g * h) := by
  refine Subtype.ext (Finsupp.lhom_ext fun γ k => ?_)
  have hc : (θ c).1 (g * h, γ) * (θ c).1 (g, h) = (θ c).1 (h, γ) * (θ c).1 (g, h * γ) :=
    (θ c).2.1 g h γ
  have := congrArg (fun u : Circle => (u : ℂ)) hc
  simp only [Circle.coe_mul] at this
  change factorOp θ (twistedGen θ c g) (factorOp θ (twistedGen θ c h) (Finsupp.single γ k)) =
    ((θ c).1 (g, h) : ℂ) • factorOp θ (twistedGen θ c (g * h)) (Finsupp.single γ k)
  rw [factorOp_twistedGen_single, factorOp_twistedGen_single, factorOp_twistedGen_single,
    Finsupp.smul_single, smul_eq_mul, mul_assoc]
  congr 1
  linear_combination (-k) * this

open scoped Classical in
/-- `m = 1`, non-instance: a cocycle that is not symmetric on a commuting pair `g, h` makes
`R_1^τ(X)` non-commutative (`l_g l_h = θ_c(g, h) θ_c(h, g)⁻¹ l_h l_g`), although the untwisted
algebra of an abelian `π₁` is commutative.
Catalogue: qt-def-twisted-m-algebra-twisted-tqft-by-a-class-h-n-x-t. -/
theorem twistedGroupoidAlgebra_not_commutative (c : ZerothHomotopy X)
    {g h : FundamentalGroup X (GroupoidRing.basepoint c)} (hgh : g * h = h * g)
    (hθ : (θ c).1 (g, h) ≠ (θ c).1 (h, g)) :
    ¬ ∀ a b : twistedGroupoidAlgebra X θ, a * b = b * a := by
  intro hcomm
  have hc := congrFun (hcomm (Pi.single c (twistedGen θ c g)) (Pi.single c (twistedGen θ c h))) c
  simp only [Pi.mul_apply, Pi.single_eq_same, twistedGen_mul, hgh] at hc
  have he : (((θ c).1 (h, g) : ℂ) • factorOp θ (twistedGen θ c (h * g))) (Finsupp.single 1 1)
      (h * g) = (((θ c).1 (g, h) : ℂ) • factorOp θ (twistedGen θ c (h * g))) (Finsupp.single 1 1)
      (h * g) := by
    change factorOp θ (((θ c).1 (h, g) : ℂ) • twistedGen θ c (h * g)) (Finsupp.single 1 1)
        (h * g) =
      factorOp θ (((θ c).1 (g, h) : ℂ) • twistedGen θ c (h * g)) (Finsupp.single 1 1) (h * g)
    rw [hc]
  simp only [LinearMap.smul_apply, factorOp_twistedGen_single, mul_one, Finsupp.smul_single,
    smul_eq_mul, Finsupp.single_eq_same] at he
  exact hθ (Circle.ext (mul_right_cancel₀ (Circle.coe_ne_zero _) he).symm)

/-- `m = 1`: the empty space has the zero twisted algebra.
Catalogue: qt-def-twisted-m-algebra-twisted-tqft-by-a-class-h-n-x-t. -/
theorem twistedGroupoidAlgebra_empty
    (θ : ∀ c : ZerothHomotopy Empty, {θ : FundamentalGroup Empty (GroupoidRing.basepoint c) ×
      FundamentalGroup Empty (GroupoidRing.basepoint c) → Circle //
        groupCohomology.IsNormalizedMulCocycle₂ θ}) :
    Subsingleton (twistedGroupoidAlgebra Empty θ) := by
  have := isEmpty_zerothHomotopy Empty
  infer_instance

end TwistedGroupoidAlgebra

section TwistedGerbeAlgebra

open MonoidalCategory

/-- In a `ℂ`-linear category where `End(Z)` is a line, an object isomorphic to `Z` has
nonzero identity. -/
theorem id_ne_zero_of_iso {C : Type*} [Category C] [Preadditive C] [Linear ℂ C] {Y Z : C}
    (hZ : Module.finrank ℂ (Z ⟶ Z) = 1) (e : Y ≅ Z) : 𝟙 Y ≠ 0 := by
  intro h
  have hz : 𝟙 Z = 0 := by
    have : 𝟙 Z = e.inv ≫ 𝟙 Y ≫ e.hom := by simp
    rw [this, h]; simp
  have hall : ∀ f : Z ⟶ Z, f = 0 := fun f => by
    rw [← Category.comp_id f, hz, Limits.comp_zero]
  have : Subsingleton (Z ⟶ Z) := ⟨fun f g => (hall f).trans (hall g).symm⟩
  rw [Module.finrank_zero_of_subsingleton] at hZ
  exact zero_ne_one hZ

/-- Pure gerbe, degenerate: the skyscraper at `0` is the unit, whose self-braiding is trivial, so
the quadratic map of any twisted `3`-algebra of `K(π, 2)` has `q(0) = 1`.
Catalogue: qt-def-twisted-m-algebra-twisted-tqft-by-a-class-h-n-x-t. -/
theorem twistedGerbeAlgebra_map_zero {π : Type} [AddCommGroup π] {q : π → Circle}
    (S : twistedGerbeAlgebra.{u, v} π q) : q 0 = 1 := by
  obtain ⟨e⟩ := S.unit
  have hnat := BraidedCategory.braiding_naturality e.hom e.hom
  have hunit : (β_ (𝟙_ S.carrier) (𝟙_ S.carrier)).hom = 𝟙 _ := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  rw [hunit, Category.id_comp, S.selfBraiding, Linear.comp_smul, Category.comp_id] at hnat
  have hE : (tensorIso e e).hom ≫ (tensorIso e e).inv = 𝟙 _ := (tensorIso e e).hom_inv_id
  have h2 : ((q 0 : ℂ) - 1) • 𝟙 (𝟙_ S.carrier ⊗ 𝟙_ S.carrier) = 0 := by
    rw [sub_smul, one_smul, ← hE, ← Linear.smul_comp]
    erw [hnat]
    exact sub_self _
  refine Circle.coe_eq_one.mp (by_contra fun hq => ?_)
  have hq' : (q 0 : ℂ) - 1 ≠ 0 := sub_ne_zero.2 hq
  apply id_ne_zero_of_iso (S.finrank_endo (0 + 0))
    ((tensorIso e e) ≪≫ Classical.choice (S.tensor 0 0))
  calc 𝟙 _ = ((q 0 : ℂ) - 1)⁻¹ • (((q 0 : ℂ) - 1) • 𝟙 (𝟙_ S.carrier ⊗ 𝟙_ S.carrier)) := by
        rw [smul_smul, inv_mul_cancel₀ hq', one_smul]
    _ = 0 := by rw [h2, smul_zero]

/-- Pure gerbe, non-instance: the constant phase `-1` is not a quadratic map (`q(0) ≠ 1`), and no
braided skyscraper category has it as self-braiding.
Catalogue: qt-def-twisted-m-algebra-twisted-tqft-by-a-class-h-n-x-t. -/
theorem twistedGerbeAlgebra_isEmpty_neg_one (π : Type) [AddCommGroup π] :
    IsEmpty (twistedGerbeAlgebra.{u, v} π fun _ => Circle.exp Real.pi) :=
  ⟨fun S => by
    have h := congrArg (fun z : Circle => (z : ℂ)) (twistedGerbeAlgebra_map_zero S)
    simp only [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at h
    norm_num at h⟩

end TwistedGerbeAlgebra

namespace PrepWitness

/-- The discrete two-point space as an object of `TopCat`. -/
abbrev boolTop : TopCat.{0} := TopCat.of Bool

/-- Every homotopy group of a discrete space is trivial (a generalized loop is a map from
the connected cube, hence constant, and it is the base point on the boundary). -/
theorem subsingleton_homotopyGroup_bool (n : ℕ) (x : Bool) :
    Subsingleton (π_ (n + 1) Bool x) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun p q => by
    have h0 : (0 : Fin (n + 1) → unitInterval) ∈ Cube.boundary (Fin (n + 1)) := ⟨0, Or.inl rfl⟩
    have hp : ∀ y, p y = x := fun y =>
      (PreconnectedSpace.constant inferInstance p.1.continuous).trans (GenLoop.boundary p 0 h0)
    have hq : ∀ y, q y = x := fun y =>
      (PreconnectedSpace.constant inferInstance q.1.continuous).trans (GenLoop.boundary q 0 h0)
    rw [DFunLike.ext p q fun y => (hp y).trans (hq y).symm]⟩

/-- `Bool` is a finite homotopy type (two components, no higher homotopy). -/
theorem isFiniteHomotopyType_bool : IsFiniteHomotopyType Bool 0 :=
  ⟨Quotient.finite _, fun n x =>
    have := subsingleton_homotopyGroup_bool n x
    ⟨inferInstance, fun _ => this⟩⟩

/-- The point of `Bool` at which a singular simplex of `Bool` sits. -/
def simplexPoint {n : ℕ} (σ : (TopCat.toSSet.obj boolTop) _⦋n⦌) : Bool :=
  (TopCat.toSSetIsoConst boolTop).hom.app _ σ

/-- A face of a singular simplex of `Bool` sits at the same point. -/
theorem simplexPoint_δ {n : ℕ} (i : Fin (n + 2)) (σ : (TopCat.toSSet.obj boolTop) _⦋n + 1⦌) :
    simplexPoint ((TopCat.toSSet.obj boolTop).δ i σ) = simplexPoint σ := by
  unfold simplexPoint SimplicialObject.δ
  rw [NatTrans.naturality_apply]
  rfl

/-- The `0`-cochain of `Bool` with phase `t` on the sheet `true` and `0` on `false`. -/
def phaseCochain (t : AddCircle (1 : ℝ)) : boolTop.SimplexCochain (AddCircle (1 : ℝ)) 0 :=
  fun σ => if simplexPoint σ then t else 0

/-- A function of the points of `Bool` is a `0`-cocycle. -/
theorem singularCoboundary_phaseCochain (t : AddCircle (1 : ℝ)) :
    boolTop.singularCoboundary (AddCircle (1 : ℝ)) 0 (phaseCochain t) = 0 := by
  funext σ
  simp [TopCat.singularCoboundary, phaseCochain, simplexPoint_δ, Fin.sum_univ_succ]

/-- The phase `1/2 ∈ T = ℝ/ℤ` is not zero. -/
theorem half_addCircle_ne_zero : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
  rw [Ne, AddCircle.coe_eq_zero_iff]
  rintro ⟨m, hm⟩
  simp only [zsmul_eq_mul, mul_one] at hm
  have h1 : (m : ℝ) * 2 = 1 := by rw [hm]; norm_num
  have h2 : m * 2 = 1 := by exact_mod_cast h1
  omega

/-- The swap of the two sheets of `Bool`. -/
def swapBool : boolTop ⟶ boolTop := TopCat.ofHom ⟨not, continuous_of_discreteTopology⟩

end PrepWitness

open PrepWitness in
/-- An object of `F H^τ_0` (FHLT Remark 8.6): the two-point space `Bool`, a finite homotopy type,
with the `T`-valued `0`-cocycle that is the phase `1/2` on the sheet `true` and `0` on `false`, a
non-trivial class of `H⁰(Bool; T) = T²` (the `m = -1` twist of §8.3).
Catalogue: qt-con-the-twisted-category-f-h-n-and-twisted-functor-f. -/
def boolPhaseSpace_prepWitness : TwistedSpace.{0} 0 where
  X := boolTop
  finite := ⟨0, isFiniteHomotopyType_bool⟩
  τ := (⟨phaseCochain ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), singularCoboundary_phaseCochain _⟩ :
    boolTop.singularCocycles (AddCircle (1 : ℝ)) 0)

open PrepWitness in
/-- The cocycle of `boolPhaseSpace_prepWitness` is not zero.
Catalogue: qt-con-the-twisted-category-f-h-n-and-twisted-functor-f. -/
theorem boolPhaseSpace_prepWitness_τ_ne_zero : boolPhaseSpace_prepWitness.τ ≠ 0 := fun h => by
  have := congrFun (congrArg Subtype.val h)
    ((TopCat.toSSetIsoConst boolTop).inv.app _ true)
  have hp : simplexPoint ((TopCat.toSSetIsoConst boolTop).inv.app (Opposite.op ⦋0⦌) true) =
      true := by
    simp [simplexPoint]
  simp only [boolPhaseSpace_prepWitness, phaseCochain, hp, if_true] at this
  exact half_addCircle_ne_zero this

open PrepWitness in
/-- The object `(Bool, 0)` of `F H^τ_1`. -/
def boolZero_prep : TwistedSpace.{0} 1 where
  X := boolTop
  finite := ⟨0, isFiniteHomotopyType_bool⟩
  τ := 0

open PrepWitness in
/-- A 1-morphism of `F H^τ_1` (FHLT Remark 8.6) from `(Bool, 0)` to itself: the correspondence
`Bool ← Bool → Bool` with legs the identity and the swap of the sheets, and the homotopy the
`0`-cochain `η` with phase `1/2` on the sheet `true`, a cocycle, so `δη = 0 = swap^*0 - id^*0`.
Catalogue: qt-con-the-twisted-category-f-h-n-and-twisted-functor-f. -/
def swapCorr_prepWitness : TwistedCorrespondence boolZero_prep boolZero_prep where
  C := boolTop
  finite := ⟨0, isFiniteHomotopyType_bool⟩
  fst := 𝟙 _
  snd := swapBool
  η := phaseCochain ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  coboundary_eq := by
    rw [singularCoboundary_phaseCochain]
    funext σ
    simp [TopCat.pullCochain, boolZero_prep]

open PrepWitness in
/-- The second leg of `swapCorr_prepWitness` is not the identity.
Catalogue: qt-con-the-twisted-category-f-h-n-and-twisted-functor-f. -/
theorem swapCorr_prepWitness_snd_ne_id :
    swapCorr_prepWitness.snd ≠ 𝟙 _ := fun h => by
  have := congrArg (fun f : boolTop ⟶ boolTop => f true) h
  simp [swapCorr_prepWitness, swapBool] at this

/-- The homotopy of `swapCorr_prepWitness` is not zero.
Catalogue: qt-con-the-twisted-category-f-h-n-and-twisted-functor-f. -/
theorem swapCorr_prepWitness_η_ne_zero :
    swapCorr_prepWitness.η ≠ 0 := by
  have := boolPhaseSpace_prepWitness_τ_ne_zero
  contrapose! this
  exact Subtype.ext this

end HomotopyGaugeTheory.Sanity

namespace HomotopyGaugeTheory.Sanity

/-- `Sum_n` of the correspondence `(0, 0) : pt → I × I` over `(1, 1)` is a nontrivial algebra:
the homotopy fibre has a path component, so the value is neither the empty type nor the zero
algebra (contrast `sumBimodule_trueMap_subsingleton`).
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sumBimodule_cornerMap_nontrivial (m : ℕ) :
    Nontrivial (sumBimodule ℂ m cornerMap (1, 1)) := by
  obtain ⟨x⟩ := hofib_cornerMap_nonempty
  have : Inhabited (ZerothHomotopy (hofib cornerMap (1, 1))) := ⟨ZerothHomotopy.mk x⟩
  infer_instance

/-- `Sum_n` of the 2-morphism `pt → pt ×_{pt × pt} pt` (legs at the sheet `true` of `Bool`) over
the base points on that sheet is a nontrivial algebra: `G` has a path component, so the value is
neither the empty type nor the zero algebra (contrast `sumMultiModule_subsingleton`).
Catalogue: qt-con-sum-n-on-a-2-morphism-the-multi-module-from-g. -/
theorem sumMultiModule_trueLeg_nontrivial (m : ℕ) :
    Nontrivial
      (sumMultiModule ℂ m trueLeg trueLeg rfl ((), ()) (fibreAt true) (fibreAt true)) := by
  obtain ⟨x⟩ := multiModuleFibre_nonempty
  have : Inhabited (ZerothHomotopy
      (multiModuleFibre trueLeg trueLeg rfl ((), ()) (fibreAt true) (fibreAt true))) :=
    ⟨ZerothHomotopy.mk x⟩
  infer_instance

section TrivialGerbe

open MonoidalCategory Limits

namespace GerbeVect

/-- Finite-dimensional complex vector spaces. -/
abbrev Vect : Type 1 := FGModuleCat.{0} ℂ

/-- Finite-dimensional vector spaces have finite biproducts. -/
instance hasFiniteBiproducts_vect : HasFiniteBiproducts Vect :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- The underlying linear map of a sum of morphisms. -/
theorem hom_sum {X Z : Vect} {ι : Type} (s : Finset ι) (f : ι → (X ⟶ Z)) :
    (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom :=
  map_sum InducedCategory.homAddEquiv f s

/-- The endomorphisms of the unit object are the linear maps `ℂ → ℂ`. -/
def unitHomEquiv : (𝟙_ Vect ⟶ 𝟙_ Vect) ≃ₗ[ℂ] (ℂ →ₗ[ℂ] ℂ) :=
  (InducedCategory.homLinearEquiv (R := ℂ)).trans ModuleCat.homLinearEquiv

/-- The endomorphisms of the unit object form a line. -/
theorem finrank_end_unit : Module.finrank ℂ (𝟙_ Vect ⟶ 𝟙_ Vect) = 1 := by
  rw [unitHomEquiv.finrank_eq, Module.finrank_linearMap, Module.finrank_self, one_mul]

/-- The `i`-th coordinate of the standard basis of `Y`. -/
def coordHom (Y : Vect) (i : Fin (Module.finrank ℂ Y)) : Y ⟶ 𝟙_ Vect :=
  ObjectProperty.homMk (ModuleCat.ofHom ((Module.finBasis ℂ Y).coord i))

/-- The `i`-th vector of the standard basis of `Y`. -/
def basisHom (Y : Vect) (i : Fin (Module.finrank ℂ Y)) : 𝟙_ Vect ⟶ Y :=
  ObjectProperty.homMk
    (ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ Y (Module.finBasis ℂ Y i)))

/-- A finite-dimensional space `Y` is isomorphic to the biproduct of `finrank ℂ Y`
copies of the unit `𝟙_ Vect`, via the coordinate maps and the basis vectors. -/
def biprodIso (Y : Vect) : Y ≅ ⨁ fun _ : Fin (Module.finrank ℂ Y) => 𝟙_ Vect where
  hom := biproduct.lift (coordHom Y)
  inv := biproduct.desc (basisHom Y)
  hom_inv_id := by
    rw [biproduct.lift_desc]
    ext y
    simp only [hom_sum, coordHom, basisHom, ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.homMk_hom, ObjectProperty.FullSubcategory.id_hom, ModuleCat.hom_sum,
      ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_id, LinearMap.id_apply]
    rw [LinearMap.sum_apply]
    exact (Module.finBasis ℂ Y).sum_repr y
  inv_hom_id := by
    refine biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun k => ?_
    simp only [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.id_comp]
    by_cases h : j = k
    · subst h
      rw [biproduct.ι_π_self]
      ext
      simp [coordHom, basisHom]
    · rw [biproduct.ι_π_ne _ h]
      ext
      simp [coordHom, basisHom, h]

end GerbeVect

open GerbeVect in
/-- The twisted `3`-algebra of the trivial gerbe `K(0, 2)` with `q ≡ 1`: finite-dimensional
complex vector spaces, the skyscraper at `0` the unit `ℂ`, whose self-braiding is trivial.
Catalogue: qt-def-twisted-m-algebra-twisted-tqft-by-a-class-h-n-x-t. -/
def trivialGerbe_prep : twistedGerbeAlgebra.{1, 0} PUnit.{1} fun _ => 1 where
  carrier := Vect
  sky := fun _ => 𝟙_ Vect
  finrank_endo := fun _ => finrank_end_unit
  hom_eq_zero := fun x y h => absurd (Subsingleton.elim x y) h
  generates := fun Y => ⟨Module.finrank ℂ Y, fun _ => PUnit.unit, ⟨biprodIso Y⟩⟩
  tensor := fun _ _ => ⟨λ_ _⟩
  unit := ⟨Iso.refl _⟩
  selfBraiding := fun _ => by
    show (β_ (𝟙_ Vect) (𝟙_ Vect)).hom = ((1 : Circle) : ℂ) • 𝟙 _
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, Circle.coe_one, one_smul]

/-- Pure gerbe over `π = 0`: the value of `twistedGerbeAlgebra` at the quadratic map `q ≡ 1` is
inhabited (by `Vect`), while at the constant phase `-1` it is empty; so the value is neither the
empty type nor a one-point type for every input.
Catalogue: qt-def-twisted-m-algebra-twisted-tqft-by-a-class-h-n-x-t. -/
theorem twistedGerbeAlgebra_test :
    Nonempty (twistedGerbeAlgebra.{1, 0} PUnit.{1} fun _ => 1) ∧
      IsEmpty (twistedGerbeAlgebra.{1, 0} PUnit.{1} fun _ => Circle.exp Real.pi) :=
  ⟨⟨trivialGerbe_prep⟩, twistedGerbeAlgebra_isEmpty_neg_one PUnit.{1}⟩

end TrivialGerbe

end HomotopyGaugeTheory.Sanity

noncomputable section

open CategoryTheory Simplicial
open scoped Topology

namespace QT.Witnesses.AlgebraicTopology.TQFT.FiniteGauge.Twisted

open HomotopyGaugeTheory

/-- The discrete two-point space as an object of `TopCat`. -/
abbrev boolTop : TopCat.{0} := TopCat.of Bool

/-- Every homotopy group of a discrete space is trivial (a generalized loop is a map from
the connected cube, hence constant, and it is the base point on the boundary). -/
theorem subsingleton_homotopyGroup_bool (n : ℕ) (x : Bool) :
    Subsingleton (π_ (n + 1) Bool x) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun p q => by
    have h0 : (0 : Fin (n + 1) → unitInterval) ∈ Cube.boundary (Fin (n + 1)) := ⟨0, Or.inl rfl⟩
    have hp : ∀ y, p y = x := fun y =>
      (PreconnectedSpace.constant inferInstance p.1.continuous).trans (GenLoop.boundary p 0 h0)
    have hq : ∀ y, q y = x := fun y =>
      (PreconnectedSpace.constant inferInstance q.1.continuous).trans (GenLoop.boundary q 0 h0)
    rw [DFunLike.ext p q fun y => (hp y).trans (hq y).symm]⟩

/-- `Bool` is a finite homotopy type (two components, no higher homotopy). -/
theorem isFiniteHomotopyType_bool : IsFiniteHomotopyType Bool 0 :=
  ⟨Quotient.finite _, fun n x =>
    have := subsingleton_homotopyGroup_bool n x
    ⟨inferInstance, fun _ => this⟩⟩

/-- The point of `Bool` at which a singular simplex of `Bool` sits. -/
def simplexPoint {n : ℕ} (σ : (TopCat.toSSet.obj boolTop) _⦋n⦌) : Bool :=
  (TopCat.toSSetIsoConst boolTop).hom.app _ σ

/-- A face of a singular simplex of `Bool` sits at the same point. -/
theorem simplexPoint_δ {n : ℕ} (i : Fin (n + 2)) (σ : (TopCat.toSSet.obj boolTop) _⦋n + 1⦌) :
    simplexPoint ((TopCat.toSSet.obj boolTop).δ i σ) = simplexPoint σ := by
  unfold simplexPoint SimplicialObject.δ
  rw [NatTrans.naturality_apply]
  rfl

/-- The `0`-cochain of `Bool` with phase `t` on the sheet `true` and `0` on `false`. -/
def phaseCochain (t : AddCircle (1 : ℝ)) : boolTop.SimplexCochain (AddCircle (1 : ℝ)) 0 :=
  fun σ => if simplexPoint σ then t else 0

/-- A function of the points of `Bool` is a `0`-cocycle. -/
theorem singularCoboundary_phaseCochain (t : AddCircle (1 : ℝ)) :
    boolTop.singularCoboundary (AddCircle (1 : ℝ)) 0 (phaseCochain t) = 0 := by
  funext σ
  simp [TopCat.singularCoboundary, phaseCochain, simplexPoint_δ, Fin.sum_univ_succ]

/-- The phase `1/2 ∈ T = ℝ/ℤ` is not zero. -/
theorem half_ne_zero : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
  rw [Ne, AddCircle.coe_eq_zero_iff]
  rintro ⟨m, hm⟩
  simp only [zsmul_eq_mul, mul_one] at hm
  have h1 : (m : ℝ) * 2 = 1 := by rw [hm]; norm_num
  have h2 : m * 2 = 1 := by exact_mod_cast h1
  omega

/-- An object of `F H^τ_0` (FHLT Remark 8.6): the two-point space `Bool`, a finite homotopy type,
with the `T`-valued `0`-cocycle that is the phase `1/2` on the sheet `true` and `0` on `false`, a
non-trivial class of `H⁰(Bool; T) = T²` (the `m = -1` twist of §8.3). -/
def boolPhaseSpace : TwistedSpace.{0} 0 where
  X := boolTop
  finite := ⟨0, isFiniteHomotopyType_bool⟩
  τ := ⟨phaseCochain ((1 / 2 : ℝ) : AddCircle (1 : ℝ)),
    singularCoboundary_phaseCochain _⟩

/-- The cocycle of `boolPhaseSpace` is not zero. -/
theorem boolPhaseSpace_τ_ne_zero : boolPhaseSpace.τ ≠ 0 := fun h => by
  have := congrFun (congrArg Subtype.val h)
    ((TopCat.toSSetIsoConst boolTop).inv.app _ true)
  have hp : simplexPoint ((TopCat.toSSetIsoConst boolTop).inv.app (Opposite.op ⦋0⦌) true) =
      true := by
    simp [simplexPoint]
  simp only [boolPhaseSpace, phaseCochain, hp, if_true] at this
  exact half_ne_zero this

/-- The object `(Bool, 0)` of `F H^τ_1`. -/
def boolZero : TwistedSpace.{0} 1 where
  X := boolTop
  finite := ⟨0, isFiniteHomotopyType_bool⟩
  τ := 0

/-- The swap of the two sheets of `Bool`. -/
def swapBool : boolTop ⟶ boolTop := TopCat.ofHom ⟨not, continuous_of_discreteTopology⟩

/-- A 1-morphism of `F H^τ_1` (FHLT Remark 8.6) from `(Bool, 0)` to itself: the correspondence
`Bool ← Bool → Bool` with legs the identity and the swap of the sheets, and the homotopy the
`0`-cochain `η` with phase `1/2` on the sheet `true`, a cocycle, so `δη = 0 = swap^*0 - id^*0`. -/
def swapPhaseCorrespondence : TwistedCorrespondence boolZero boolZero where
  C := boolTop
  finite := ⟨0, isFiniteHomotopyType_bool⟩
  fst := 𝟙 _
  snd := swapBool
  η := phaseCochain ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  coboundary_eq := by
    rw [singularCoboundary_phaseCochain]
    funext σ
    simp [TopCat.pullCochain, boolZero]

/-- The second leg of `swapPhaseCorrespondence` is not the identity. -/
theorem swapPhaseCorrespondence_snd_ne_id : swapPhaseCorrespondence.snd ≠ 𝟙 _ := fun h => by
  have := congrArg (fun f : boolTop ⟶ boolTop => f true) h
  simp [swapPhaseCorrespondence, swapBool] at this

/-- The homotopy of `swapPhaseCorrespondence` is not zero. -/
theorem swapPhaseCorrespondence_η_ne_zero : swapPhaseCorrespondence.η ≠ 0 := by
  have := boolPhaseSpace_τ_ne_zero
  contrapose! this
  exact Subtype.ext this

end QT.Witnesses.AlgebraicTopology.TQFT.FiniteGauge.Twisted

