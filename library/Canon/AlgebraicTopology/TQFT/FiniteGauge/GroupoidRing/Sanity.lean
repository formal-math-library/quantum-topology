import Canon.AlgebraicTopology.TQFT.FiniteGauge.GroupoidRing
import Canon.Lemmas.HomotopyGroup.BasepointChange
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct Multiplicative
open scoped Topology

namespace GroupoidRing.Sanity

/-- `ℤ/2`, written multiplicatively. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- `(ℤ/2)²`, written multiplicatively. -/
abbrev Z2sq : Type := Multiplicative (ZMod 2 × ZMod 2)

/-- A path-connected space has exactly one path component. -/
@[instance_reducible]
def uniqueZerothHomotopy (X : Type*) [TopologicalSpace X] [PathConnectedSpace X] :
    Unique (ZerothHomotopy X) where
  default := ZerothHomotopy.mk (Classical.arbitrary X)
  uniq c := by
    induction c with
    | mk y => exact ZerothHomotopy.sound (PathConnectedSpace.somePath _ _)

/-- Currying, as an isomorphism of algebras of functions. -/
def curryAlgEquiv (K : Type*) [CommRing K] (I J R : Type*) [Semiring R] [Algebra K R] :
    (I × J → R) ≃ₐ[K] (I → J → R) :=
  { Equiv.curry I J R with
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl
    commutes' := fun _ => rfl }

/-- The chosen base point of a path component lies in that component.
Catalogue: qt-con-groupoid-ring-r-m-x-of-a-space-linearization-quantization-fu. -/
theorem mk_basepoint {X : Type*} [TopologicalSpace X] (c : ZerothHomotopy X) :
    ZerothHomotopy.mk (basepoint c) = c :=
  Quotient.out_eq c

/-- On the empty space any two local systems are isomorphic (the module category of the zero
algebra). Catalogue: qt-con-groupoid-ring-r-m-x-of-a-space-linearization-quantization-fu. -/
theorem localSystem_empty_iso {D : Type*} [Category D] (F G : LocalSystem D Empty) :
    Nonempty (F ≅ G) :=
  ⟨NatIso.ofComponents (fun x => isEmptyElim x) (fun {x} => isEmptyElim x)⟩

/-- A path from `x` to `y` identifies the fibres of every local system at `x` and `y`.
Catalogue: qt-con-groupoid-ring-r-m-x-of-a-space-linearization-quantization-fu. -/
theorem localSystem_fibre_iso {D : Type*} [Category D] {X : Type*} [TopologicalSpace X]
    (F : LocalSystem D X) {x y : X} (γ : Path x y) : Nonempty (F.obj ⟨x⟩ ≅ F.obj ⟨y⟩) :=
  ⟨F.mapIso ((Groupoid.isoEquivHom (⟨x⟩ : FundamentalGroupoid X) ⟨y⟩).symm ⟦γ⟧)⟩

/-- `R_0(∅)` is the zero space. Catalogue: qt-def-r-0-x-functions-on-the-set-of-components. -/
theorem componentFunctions_empty (K : Type*) [CommRing K] :
    Subsingleton (ComponentFunctions K Empty) := by
  have : IsEmpty (ZerothHomotopy Empty) := ⟨fun c => by
    induction c with
    | mk x => exact isEmptyElim x⟩
  infer_instance

/-- `R_0(ℝ)` is one-dimensional: `ℝ` has one path component (though uncountably many points).
Catalogue: qt-def-r-0-x-functions-on-the-set-of-components. -/
theorem finrank_componentFunctions_real (K : Type*) [Field K] :
    Module.finrank K (ComponentFunctions K ℝ) = 1 := by
  let := uniqueZerothHomotopy ℝ
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_unique]

/-- For `X` path connected, `R_1(X)` is the group algebra `K[π₁(X, x)]`, any `x`.
Catalogue: qt-def-groupoid-algebra. -/
theorem groupoidAlgebra_pathConnected (K : Type*) [CommRing K] (X : Type*) [TopologicalSpace X]
    [PathConnectedSpace X] (x : X) :
    Nonempty (GroupoidAlgebra K X ≃ₐ[K] MonoidAlgebra K (FundamentalGroup X x)) := by
  let := uniqueZerothHomotopy X
  exact ⟨(AlgEquiv.piCongrRight fun c => MonoidAlgebra.domCongr K K
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath _ x))).trans
    (AlgEquiv.funUnique K (ZerothHomotopy X) (MonoidAlgebra K (FundamentalGroup X x)))⟩

/-- `R_1(∅)` is the zero algebra (an empty direct sum). Catalogue: qt-def-groupoid-algebra. -/
theorem groupoidAlgebra_empty (K : Type*) [CommRing K] :
    Subsingleton (GroupoidAlgebra K Empty) := by
  have : IsEmpty (ZerothHomotopy Empty) := ⟨fun c => by
    induction c with
    | mk x => exact isEmptyElim x⟩
  infer_instance

/-- `R_m` at `m = 1` is the groupoid algebra `R_1`. Catalogue: qt-con-the-m-algebra-r-m-x. -/
theorem towerAlgebra_zero (K : Type*) [CommRing K] (X : Type*) [TopologicalSpace X] :
    Nonempty (TowerAlgebra K 0 X ≃ₐ[K] GroupoidAlgebra K X) :=
  ⟨AlgEquiv.piCongrRight fun _ =>
    (AlgEquiv.funUnique K _ _).trans
      (MonoidAlgebra.domCongr K K HomotopyGroup.pi1MulEquivFundamentalGroup)⟩

/-- Remark 8.4 on 1-algebras: `R_{m+2}(X) ≅ ⊕_c π₁(X, x_c) ⋉ R_{m+2}(B²Ω²_{x_c} X)`.
Catalogue: qt-con-the-m-algebra-r-m-x, qt-con-rm-xx-via-the-1-action-on-b-x-x. -/
theorem towerAlgebra_succ (K : Type*) [CommRing K] (m : ℕ) (X : Type*) [TopologicalSpace X] :
    Nonempty (TowerAlgebra K (m + 1) X ≃ₐ[K]
      Π c : ZerothHomotopy X, ComponentCrossedProduct K m X (basepoint c)) :=
  ⟨AlgEquiv.piCongrRight fun c =>
    (AlgEquiv.piCongrLeft' K (fun _ => MonoidAlgebra K (π_ (m + 2) X (basepoint c)))
      ((Fin.consEquiv fun i : Fin (m + 1) => π_ ((i : ℕ) + 1) X (basepoint c)).symm.trans
        (Equiv.prodCongr HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv (Equiv.refl _)))).trans
      (curryAlgEquiv K _ _ _)⟩

/-- A path moves the algebra of functions on a tuple of homotopy groups, with values in a group
algebra of a higher one, from one end to the other. -/
def transportFunctionsAlgEquiv (K : Type*) [CommRing K] {X : Type*} [TopologicalSpace X] {x y : X}
    (γ : Path x y) {m : ℕ} (k : Fin m → ℕ) (l : ℕ) :
    (((i : Fin m) → π_ (k i + 1) X x) → MonoidAlgebra K (π_ (l + 1) X x)) ≃ₐ[K]
      (((i : Fin m) → π_ (k i + 1) X y) → MonoidAlgebra K (π_ (l + 1) X y)) :=
  (AlgEquiv.piCongrRight fun _ => MonoidAlgebra.domCongr K K
      (DeltaGeneratedQuillen.transportMulEquiv γ.symm l)).trans
    (AlgEquiv.piCongrLeft' K (fun _ => MonoidAlgebra K (π_ (l + 1) X y))
      (Equiv.piCongrRight fun i =>
        (DeltaGeneratedQuillen.transportMulEquiv γ.symm (k i)).toEquiv))

/-- The crossed product of a component does not depend on the point of it at which it is taken. -/
theorem componentCrossedProduct_of_joined (K : Type*) [CommRing K] (m : ℕ) {X : Type*}
    [TopologicalSpace X] {x y : X} (h : Joined x y) :
    Nonempty (ComponentCrossedProduct K m X x ≃ₐ[K] ComponentCrossedProduct K m X y) :=
  ⟨(AlgEquiv.piCongrRight fun _ =>
      transportFunctionsAlgEquiv K h.somePath (fun i : Fin m => (i : ℕ) + 1) (m + 1)).trans
    (AlgEquiv.piCongrLeft' K (fun _ => SimplyConnectedAlgebra K m X y)
      (FundamentalGroup.fundamentalGroupMulEquivOfPath h.somePath).toEquiv)⟩

/-- Independence of the chosen base points: for any other choice `s c` of a point in each path
component `c`, the algebras taken at the points `s c` are the ones taken at the base points, in
every degree, and so is the sum of the crossed products of the components. -/
theorem basepoint_independent (K : Type*) [CommRing K] (m : ℕ) (X : Type*) [TopologicalSpace X]
    (s : ZerothHomotopy X → X) (hs : ∀ c, ZerothHomotopy.mk (s c) = c) :
    Nonempty (TowerAlgebra K m X ≃ₐ[K] Π c : ZerothHomotopy X,
      ((i : Fin m) → π_ ((i : ℕ) + 1) X (s c)) → MonoidAlgebra K (π_ (m + 1) X (s c))) ∧
    Nonempty ((Π c : ZerothHomotopy X, ComponentCrossedProduct K m X (basepoint c)) ≃ₐ[K]
      Π c : ZerothHomotopy X, ComponentCrossedProduct K m X (s c)) := by
  have h : ∀ c, Joined (basepoint c) (s c) := fun c =>
    Quotient.exact ((mk_basepoint c).trans (hs c).symm)
  exact ⟨⟨AlgEquiv.piCongrRight fun c =>
      transportFunctionsAlgEquiv K (h c).somePath (fun i : Fin m => (i : ℕ)) m⟩,
    ⟨AlgEquiv.piCongrRight fun c => (componentCrossedProduct_of_joined K m (h c)).some⟩⟩

/-- Independence of the chosen base points for the groupoid algebra. -/
theorem groupoidAlgebra_basepoint_independent (K : Type*) [CommRing K] (X : Type*)
    [TopologicalSpace X] (s : ZerothHomotopy X → X) (hs : ∀ c, ZerothHomotopy.mk (s c) = c) :
    Nonempty (GroupoidAlgebra K X ≃ₐ[K]
      Π c : ZerothHomotopy X, MonoidAlgebra K (FundamentalGroup X (s c))) :=
  ⟨AlgEquiv.piCongrRight fun c => MonoidAlgebra.domCongr K K
    (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (Quotient.exact ((mk_basepoint c).trans (hs c).symm) : Joined (basepoint c) (s c)).somePath)⟩

/-- `R_2(K(π₂, 2))` is `K[π₂]` as a 1-algebra. Catalogue: qt-con-rm-xx-via-the-1-action-on-b-x-x. -/
theorem simplyConnectedAlgebra_zero (K : Type*) [CommRing K] (X : Type*) [TopologicalSpace X]
    (x : X) : Nonempty (SimplyConnectedAlgebra K 0 X x ≃ₐ[K] MonoidAlgebra K (π_ 2 X x)) :=
  ⟨AlgEquiv.funUnique K _ _⟩

/-- The cube `x ∪ x ∪ x` is a 3-cocycle of `ℤ/2` (trivial action): Postnikov data exist with it.
Catalogue: qt-con-the-m-2-case-crossed-product-2-algebra-pi-1-x-c-pi-2-2-and-i. -/
theorem postnikovData_cube : ∃ d : PostnikovData Z2 Z2, d.act = 1 ∧
    ∀ g h l, d.k g h l = ofAdd (toAdd g * toAdd h * toAdd l) :=
  ⟨⟨1, fun g h l => ofAdd (toAdd g * toAdd h * toAdd l),
    by simp only [MonoidHom.one_apply, MulAut.one_apply]; decide⟩, rfl, fun _ _ _ => rfl⟩

/-- The non-cocycle `k(g, h, l) = h` is not a k-invariant.
Catalogue: qt-con-the-m-2-case-crossed-product-2-algebra-pi-1-x-c-pi-2-2-and-i. -/
theorem not_postnikovData_snd :
    ¬ ∃ d : PostnikovData Z2 Z2, d.act = 1 ∧ ∀ g h l, d.k g h l = h := by
  rintro ⟨d, hact, hk⟩
  have := d.cocycle 1 (ofAdd 1) 1 1
  simp only [hact, hk, MonoidHom.one_apply, MulAut.one_apply] at this
  revert this
  decide

/-- With `π₁` trivial the crossed product is `K[π₂]` (`X = K(π₂, 2)` gives `K[π₂][2]`).
Catalogue: qt-con-the-m-2-case-crossed-product-2-algebra-pi-1-x-c-pi-2-2-and-i. -/
theorem crossedProduct_unit (K : Type*) [CommRing K] (A : Type*) [CommGroup A] :
    Nonempty (CrossedProduct K Unit A ≃ₐ[K] MonoidAlgebra K A) :=
  ⟨AlgEquiv.funUnique K Unit _⟩

/-- For `X = B(ℤ/2)` over `𝔽₂` the crossed product has a nontrivial idempotent: it is the functions
on `π₁`, not the (local) group algebra `𝔽₂[ℤ/2]`.
Catalogue: qt-con-the-m-2-case-crossed-product-2-algebra-pi-1-x-c-pi-2-2-and-i. -/
theorem crossedProduct_exists_idempotent :
    ∃ e : CrossedProduct (ZMod 2) Z2 Unit, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 := by
  refine ⟨fun g => if g = 1 then 1 else 0, ?_, fun h => ?_, fun h => ?_⟩
  · funext g
    by_cases hg : g = 1 <;> simp only [hg, Pi.mul_apply, ↓reduceIte, mul_one, mul_zero]
  · simpa only [↓reduceIte, Pi.zero_apply, one_ne_zero] using congrFun h 1
  · have := congrFun h (ofAdd 1)
    simp only [Pi.one_apply] at this
    rw [if_neg (by decide)] at this
    exact zero_ne_one this

/-- The left action of the 2-multiplication is pull-back along `(g, h) ↦ g * h` (not `h * g`).
Catalogue: qt-con-the-m-2-case-crossed-product-2-algebra-pi-1-x-c-pi-2-2-and-i. -/
theorem mulLeft_apply {K : Type*} [CommRing K] {A : Type*} [CommGroup A]
    (f : Equiv.Perm (Fin 3) → MonoidAlgebra K A) (g h : Equiv.Perm (Fin 3)) :
    CrossedProduct.mulLeft f (g, h) = f (g * h) :=
  rfl

/-- The right action twists the second factor by the action of the first group element:
`(f ⊗ f')(g, h) = f g · (g • f' h)`.
Catalogue: qt-con-the-m-2-case-crossed-product-2-algebra-pi-1-x-c-pi-2-2-and-i. -/
theorem mulRight_tmul {K : Type*} [CommRing K] {G A : Type*} [Group G] [CommGroup A]
    (d : PostnikovData G A) (f f' : G → MonoidAlgebra K A) (g h : G) :
    CrossedProduct.mulRight (K := K) d (f ⊗ₜ f') (g, h) =
      f g * MonoidAlgebra.mapDomainAlgHom K K (d.act g).toMonoidHom (f' h) := by
  simp only [CrossedProduct.mulRight, MulEquiv.toMonoidHom_eq_coe,
    Algebra.TensorProduct.lift_tmul, Pi.mul_apply, AlgHom.pi_apply, Pi.evalAlgHom_apply,
    AlgHom.coe_comp, Function.comp_apply, MonoidAlgebra.mapDomainAlgHom_apply, MonoidHom.coe_coe]

/-- The associator at `(g, h, l)` is the group element `k(g, h, l)` (in this argument order).
Catalogue: qt-con-the-m-2-case-crossed-product-2-algebra-pi-1-x-c-pi-2-2-and-i. -/
theorem associator_apply {K : Type*} [CommRing K] {G A : Type*} [Group G] [CommGroup A]
    (d : PostnikovData G A) (g h l : G) :
    (CrossedProduct.associator (K := K) d).val (g, h, l) = MonoidAlgebra.of K A (d.k g h l) :=
  rfl

/-- With a trivial k-invariant the associator is the identity.
Catalogue: qt-con-the-m-2-case-crossed-product-2-algebra-pi-1-x-c-pi-2-2-and-i. -/
theorem associator_trivial {K : Type*} [CommRing K] {G A : Type*} [Group G] [CommGroup A]
    (d : PostnikovData G A) (hk : ∀ g h l, d.k g h l = 1) :
    CrossedProduct.associator (K := K) d = 1 := by
  refine Units.ext (funext fun p => ?_)
  show MonoidAlgebra.of K A (d.k p.1 p.2.1 p.2.2) = 1
  rw [hk, (MonoidAlgebra.of K A).map_one]

/-- A nontrivial k-invariant gives a nontrivial associator.
Catalogue: qt-con-the-m-2-case-crossed-product-2-algebra-pi-1-x-c-pi-2-2-and-i. -/
theorem associator_cube_ne_one (d : PostnikovData Z2 Z2)
    (hk : ∀ g h l, d.k g h l = ofAdd (toAdd g * toAdd h * toAdd l)) :
    CrossedProduct.associator (K := ℚ) d ≠ 1 := by
  intro h
  have h' : MonoidAlgebra.of ℚ Z2 (d.k (ofAdd 1) (ofAdd 1) (ofAdd 1)) =
      MonoidAlgebra.of ℚ Z2 1 := by
    rw [(MonoidAlgebra.of ℚ Z2).map_one]
    exact congrFun (congrArg Units.val h) (ofAdd 1, ofAdd 1, ofAdd 1)
  rw [hk] at h'
  exact absurd (MonoidAlgebra.of_injective h') (by decide)

/-- The cocycle law of `PostnikovData` is Mathlib's: for `G` acting on `A` through `act`, it holds
for `k` exactly when `k` is a cocycle of the inhomogeneous cochain complex of the representation
`Rep.ofMulDistribMulAction G A` in degree 3 (its differential `inhomogeneousCochains.d` vanishes).
Catalogue: qt-con-the-m-2-case-crossed-product-2-algebra-pi-1-x-c-pi-2-2-and-i. -/
theorem postnikovData_cocycle_iff_d_eq_zero {G A : Type} [Group G] [CommGroup A]
    (act : G →* MulAut A) (k : G → G → G → A) :
    (∀ g h l n : G,
      act g (k h l n) * k g (h * l) n * k g h l = k (g * h) l n * k g h (l * n)) ↔
      letI := MulDistribMulAction.compHom A act
      (inhomogeneousCochains.d (Rep.ofMulDistribMulAction G A) 3).hom
        (fun v => Rep.toAdditive.symm (Additive.ofMul (k (v 0) (v 1) (v 2)))) = 0 := by
  let := MulDistribMulAction.compHom A act
  have key : ∀ v : Fin 4 → G,
      (inhomogeneousCochains.d (Rep.ofMulDistribMulAction G A) 3).hom
        (fun v => Rep.toAdditive.symm (Additive.ofMul (k (v 0) (v 1) (v 2)))) v =
      Rep.toAdditive.symm (Additive.ofMul
        (act (v 0) (k (v 1) (v 2) (v 3)) * k (v 0) (v 1 * v 2) (v 3) * k (v 0) (v 1) (v 2) /
          (k (v 0 * v 1) (v 2) (v 3) * k (v 0) (v 1) (v 2 * v 3)))) := by
    intro v
    rw [inhomogeneousCochains.d_hom_apply]
    simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc,
      Nat.reduceAdd, Int.reduceNeg, Fin.contractNth, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
      Fin.val_pos_iff, Fin.castSucc_zero, Nat.one_mod, Fin.castSucc_one, Nat.mod_succ,
      Fin.reduceCastSucc, Fin.sum_univ_four, zero_add, pow_one, lt_self_iff_false, ↓reduceIte,
      not_lt_zero, one_ne_zero, OfNat.ofNat_ne_zero, neg_smul, even_two, Even.neg_pow, one_pow,
      zero_lt_one, Nat.not_ofNat_lt_one, OfNat.ofNat_ne_one, Nat.reduceMod, Int.reducePow,
      Fin.reduceLT, Order.lt_two_iff, Std.le_refl, Nat.one_lt_ofNat, Nat.lt_add_one, ofMul_div,
      ofMul_mul, map_sub, map_add]
    have hρ : (Rep.ofMulDistribMulAction G A).ρ (v 0)
        (Rep.toAdditive.symm (Additive.ofMul (k (v 1) (v 2) (v 3)))) =
        Rep.toAdditive.symm (Additive.ofMul (act (v 0) (k (v 1) (v 2) (v 3)))) := rfl
    rw [hρ]
    abel
  have h0 : ∀ x : A, Rep.toAdditive.symm (Additive.ofMul x) =
      (0 : Rep.ofMulDistribMulAction G A) ↔ x = 1 := fun x => by
    rw [AddEquiv.map_eq_zero_iff, ofMul_eq_zero]
  constructor
  · intro hc
    funext v
    rw [key]
    exact (h0 _).2 (div_eq_one.2 (hc _ _ _ _))
  · intro hd g h l n
    have hv := congrFun hd ![g, h, l, n]
    rw [key] at hv
    exact div_eq_one.1 ((h0 _).1 hv)

/-- The unit of the crossed product is evaluation at `1 ∈ π₁`: the `π₁`-component of the unit.
Catalogue: qt-con-the-m-2-case-crossed-product-2-algebra-pi-1-x-c-pi-2-2-and-i. -/
theorem unit_apply {K : Type*} [CommRing K] {G A : Type*} [Group G] [CommGroup A]
    (f : G → MonoidAlgebra K A) : CrossedProduct.unit f = f 1 :=
  rfl

/-- The unit sees only the `π₁ = 1` component: for `X = B(ℤ/2)` it kills the idempotent supported
on the nontrivial element of `π₁`.
Catalogue: qt-con-the-m-2-case-crossed-product-2-algebra-pi-1-x-c-pi-2-2-and-i. -/
theorem unit_indicator_eq_zero :
    CrossedProduct.unit (K := ℚ) (A := Unit) (fun g : Z2 => if g = 1 then 0 else 1) = 0 := by
  rw [unit_apply, if_pos rfl]

/-- The asymmetric bicharacter `c(x, y) = x₁ y₂` on `(ℤ/2)²`, with `Ωk = 1`, is braided data.
Catalogue: qt-con-braided-tensor-category-from-the-second-loop-space-m-3-case. -/
theorem braidedPostnikovData_bicharacter : ∃ d : BraidedPostnikovData Z2sq Z2,
    (∀ x y z, d.k x y z = 1) ∧ ∀ x y, d.braid x y = ofAdd ((toAdd x).1 * (toAdd y).2) :=
  ⟨{ act := 1
     k := fun _ _ _ => 1
     cocycle := by simp only [MonoidHom.one_apply, MulAut.one_apply, mul_one, implies_true]
     act_eq_one := rfl
     braid := fun x y => ofAdd ((toAdd x).1 * (toAdd y).2)
     hexagon_left := by simp only [mul_one, one_mul]; decide
     hexagon_right := by simp only [inv_one, mul_one, one_mul]; decide },
    fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- The braided data `Ωk = 1`, `c(x, y) = x₁ y₂` on `(ℤ/2)²` with values in `ℤ/2`. -/
def bicharacterData : BraidedPostnikovData Z2sq Z2 where
  act := 1
  k := fun _ _ _ => 1
  cocycle := by simp only [MonoidHom.one_apply, MulAut.one_apply, mul_one, implies_true]
  act_eq_one := rfl
  braid := fun x y => ofAdd ((toAdd x).1 * (toAdd y).2)
  hexagon_left := by simp only [mul_one, one_mul]; decide
  hexagon_right := by simp only [inv_one, mul_one, one_mul]; decide

/-- Inhabitant of `Hom`: the braiding `e₁ e₂ → e₂ e₁` of `π₂ ⋉_{Ωk} π₃` for the bicharacter
`c(x, y) = x₁ y₂`, the nontrivial element `c(e₁, e₂) ∈ π₃ = ℤ/2`.
Catalogue: qt-con-braided-tensor-category-from-the-second-loop-space-m-3-case. -/
example : BraidedPostnikovData.Hom (d := bicharacterData)
    ⟨ofAdd (1, 0) * ofAdd (0, 1)⟩ ⟨ofAdd (0, 1) * ofAdd (1, 0)⟩ :=
  ⟨mul_comm _ _, bicharacterData.braid (ofAdd (1, 0)) (ofAdd (0, 1))⟩

/-- That morphism is the braiding `β_ e₁ e₂` and is not the identity automorphism.
Catalogue: qt-con-braided-tensor-category-from-the-second-loop-space-m-3-case. -/
theorem bicharacterData_braiding_hom :
    ∃ f : BraidedPostnikovData.Hom (d := bicharacterData)
      ⟨ofAdd (1, 0) * ofAdd (0, 1)⟩ ⟨ofAdd (0, 1) * ofAdd (1, 0)⟩,
      f = (β_ (⟨ofAdd (1, 0)⟩ : bicharacterData.Obj) ⟨ofAdd (0, 1)⟩).hom ∧ f.val ≠ 1 :=
  ⟨⟨mul_comm _ _, bicharacterData.braid (ofAdd (1, 0)) (ofAdd (0, 1))⟩, rfl, by decide⟩

/-- With `Ωk = 1`, `c(x, y) = x` violates the first hexagon.
Catalogue: qt-con-braided-tensor-category-from-the-second-loop-space-m-3-case. -/
theorem not_braidedPostnikovData_fst : ¬ ∃ d : BraidedPostnikovData Z2 Z2,
    (∀ x y z, d.k x y z = 1) ∧ ∀ x y, d.braid x y = x := by
  rintro ⟨d, hk, hb⟩
  have := d.hexagon_left (ofAdd 1) (ofAdd 1) (ofAdd 1)
  simp only [hk, hb, mul_one, one_mul] at this
  revert this
  decide

/-- With `Ωk = 1`, `c(x, y) = y` violates the second hexagon.
Catalogue: qt-con-braided-tensor-category-from-the-second-loop-space-m-3-case. -/
theorem not_braidedPostnikovData_snd : ¬ ∃ d : BraidedPostnikovData Z2 Z2,
    (∀ x y z, d.k x y z = 1) ∧ ∀ x y, d.braid x y = y := by
  rintro ⟨d, hk, hb⟩
  have := d.hexagon_right (ofAdd 1) (ofAdd 1) (ofAdd 1)
  simp only [hk, hb, inv_one, mul_one, one_mul] at this
  revert this
  decide

/-- The k-invariant side (`H⁴(K(π₂, 2); π₃) = Quad(π₂, π₃)`): `x ↦ c(x, x)` is a quadratic function
with polarisation `c(x, y) c(y, x)`, i.e. `c(xy, xy) = c(x, x) c(y, y) · c(x, y) c(y, x)`.
Catalogue: qt-con-braided-tensor-category-from-the-second-loop-space-m-3-case. -/
theorem braid_mul_self {B C : Type*} [CommGroup B] [CommGroup C] (d : BraidedPostnikovData B C)
    (x y : B) :
    d.braid (x * y) (x * y) = d.braid x x * d.braid y y * (d.braid x y * d.braid y x) := by
  have hq := congrArg Additive.ofMul (d.hexagon_right x y (x * y))
  have ha := congrArg Additive.ofMul (d.hexagon_left y x y)
  have hb := congrArg Additive.ofMul (d.hexagon_left x x y)
  have hc := d.cocycle x y x y
  rw [d.act_eq_one, MonoidHom.one_apply, MulAut.one_apply, mul_comm y x] at hc
  replace hc := congrArg Additive.ofMul hc
  simp only [ofMul_mul, ofMul_inv] at hq ha hb hc
  apply Additive.ofMul.injective
  simp only [ofMul_mul]
  linear_combination (norm := abel) hq + ha + hb - hc

/-- The polarisation `b(x, y) = c(x, y) c(y, x)` of `x ↦ c(x, x)` is bimultiplicative (it is
symmetric, so multiplicativity in the second variable suffices).
Catalogue: qt-con-braided-tensor-category-from-the-second-loop-space-m-3-case. -/
theorem braid_mul_braid_mul_right {B C : Type*} [CommGroup B] [CommGroup C]
    (d : BraidedPostnikovData B C) (x y z : B) :
    d.braid x (y * z) * d.braid (y * z) x =
      d.braid x y * d.braid y x * (d.braid x z * d.braid z x) := by
  have h₁ := congrArg Additive.ofMul (d.hexagon_left x y z)
  have h₂ := congrArg Additive.ofMul (d.hexagon_right y z x)
  simp only [ofMul_mul, ofMul_inv] at h₁ h₂
  apply Additive.ofMul.injective
  simp only [ofMul_mul]
  linear_combination (norm := abel) h₁ + h₂

/-- The braided category `π₂ ⋉_{Ωk} π₃` has braiding `c` and associator `Ωk`, with these
argument orders.
Catalogue: qt-con-braided-tensor-category-from-the-second-loop-space-m-3-case. -/
theorem braidedTensorCat_braiding_associator {B C : Type*} [CommGroup B] [CommGroup C]
    (d : BraidedPostnikovData B C) (x y z : d.braidedTensorCat.carrier) :
    (β_ x y).hom.val = d.braid x.as y.as ∧ (α_ x y z).hom.val = d.k x.as y.as z.as :=
  ⟨rfl, rfl⟩

/-- For the asymmetric bicharacter `c(x, y) = x₁ y₂` on `(ℤ/2)²` the braided category
`π₂ ⋉_{Ωk} π₃` is not symmetric: the double braiding of `e₁` and `e₂` is `c(e₁, e₂) c(e₂, e₁) ≠ 1`.
Catalogue: qt-con-braided-tensor-category-from-the-second-loop-space-m-3-case. -/
theorem braidedTensorCat_not_symmetric (d : BraidedPostnikovData Z2sq Z2)
    (hb : ∀ x y, d.braid x y = ofAdd ((toAdd x).1 * (toAdd y).2)) :
    ∃ x y : d.braidedTensorCat.carrier, (β_ x y).hom ≫ (β_ y x).hom ≠ 𝟙 _ := by
  refine ⟨⟨ofAdd (1, 0)⟩, ⟨ofAdd (0, 1)⟩, fun h => ?_⟩
  have hv := congrArg BraidedPostnikovData.Hom.val h
  change d.braid (ofAdd (1, 0)) (ofAdd (0, 1)) * d.braid (ofAdd (0, 1)) (ofAdd (1, 0)) = 1 at hv
  rw [hb, hb] at hv
  revert hv
  decide

/-- The braiding is `(x, y) ↦ [c(x, y)]`, not its transpose: for `c(x, y) = x₁ y₂`, it is
nontrivial at `(e₁, e₂)` and trivial at `(e₂, e₁)`.
Catalogue: qt-con-braided-tensor-category-from-the-second-loop-space-m-3-case. -/
theorem braiding_bicharacter (d : BraidedPostnikovData Z2sq Z2)
    (hb : ∀ x y, d.braid x y = ofAdd ((toAdd x).1 * (toAdd y).2)) :
    (CrossedProduct.braiding (K := ℚ) d).val (ofAdd (1, 0), ofAdd (0, 1)) ≠ 1 ∧
      (CrossedProduct.braiding (K := ℚ) d).val (ofAdd (0, 1), ofAdd (1, 0)) = 1 := by
  have h₁₂ : (CrossedProduct.braiding (K := ℚ) d).val (ofAdd (1, 0), ofAdd (0, 1)) =
      MonoidAlgebra.of ℚ Z2 (d.braid (ofAdd (1, 0)) (ofAdd (0, 1))) := rfl
  have h₂₁ : (CrossedProduct.braiding (K := ℚ) d).val (ofAdd (0, 1), ofAdd (1, 0)) =
      MonoidAlgebra.of ℚ Z2 (d.braid (ofAdd (0, 1)) (ofAdd (1, 0))) := rfl
  rw [h₁₂, h₂₁, hb, hb]
  refine ⟨fun h => absurd
    (MonoidAlgebra.of_injective (h.trans (MonoidAlgebra.of ℚ Z2).map_one.symm)) (by decide), ?_⟩
  rw [show (ofAdd ((toAdd (ofAdd ((0 : ZMod 2), (1 : ZMod 2)) : Z2sq)).1 *
      (toAdd (ofAdd ((1 : ZMod 2), (0 : ZMod 2)) : Z2sq)).2) : Z2) = 1 by decide,
    (MonoidAlgebra.of ℚ Z2).map_one]

/-- The swap `(a, b) ↦ (b, a)` of `(ℤ/2)²` as a multiplicative automorphism. -/
def swapAut : MulAut Z2sq where
  toFun x := ofAdd (toAdd x).swap
  invFun x := ofAdd (toAdd x).swap
  left_inv x := Prod.swap_swap (toAdd x)
  right_inv x := Prod.swap_swap (toAdd x)
  map_mul' _ _ := rfl

/-- The swap is an involution (the multiplicativity of `swapAct`, decided). -/
theorem swapAut_aux : ∀ a b : Z2, ∀ x : Z2sq,
    (if toAdd (a * b) = 0 then (1 : MulAut Z2sq) else swapAut) x =
      (if toAdd a = 0 then (1 : MulAut Z2sq) else swapAut)
        ((if toAdd b = 0 then (1 : MulAut Z2sq) else swapAut) x) := by
  decide

/-- `π₁ = ℤ/2` acting on `π₂ = (ℤ/2)²` by the swap of the two coordinates. -/
def swapAct : Z2 →* MulAut Z2sq where
  toFun g := if toAdd g = 0 then 1 else swapAut
  map_one' := by simp
  map_mul' a b := MulEquiv.ext fun x => swapAut_aux a b x

/-- Postnikov data of the connected 2-type with `π₁ = ℤ/2` acting on `π₂ = (ℤ/2)²` by the swap
and trivial k-invariant (the only class: `H³(ℤ/2; ℤ/2[ℤ/2]) = 0`, the module being induced). The
crossed product `π₁ ⋉ ℚ[π₂][2]` has a non-trivial twist in `mulRight`.
Catalogue: qt-con-the-m-2-case-crossed-product-2-algebra-pi-1-x-c-pi-2-2-and-i. -/
def swapData : PostnikovData Z2 Z2sq where
  act := swapAct
  k _ _ _ := 1
  cocycle g h l n := by simp

/-- The action of `swapData` is non-trivial: the generator swaps `e₁` and `e₂`.
Catalogue: qt-con-the-m-2-case-crossed-product-2-algebra-pi-1-x-c-pi-2-2-and-i. -/
theorem swapData_act_ne_one : swapData.act ≠ 1 := fun h => by
  have := DFunLike.congr_fun (DFunLike.congr_fun h (ofAdd 1)) (ofAdd (1, 0))
  revert this
  decide

/-- Postnikov data of the connected 2-type with `π₁ = ℤ/2` acting trivially on `π₂ = (ℤ/2)²` and
the k-invariant `(x ∪ x ∪ x, 0)`, non-trivial in `H³(ℤ/2; (ℤ/2)²) = (ℤ/2)²`.
Catalogue: qt-con-the-m-2-case-crossed-product-2-algebra-pi-1-x-c-pi-2-2-and-i. -/
def cubeData : PostnikovData Z2 Z2sq where
  act := 1
  k g h l := ofAdd (toAdd g * toAdd h * toAdd l, 0)
  cocycle := by simp only [MonoidHom.one_apply, MulAut.one_apply]; decide

/-- The k-invariant of `cubeData` is not the trivial cochain.
Catalogue: qt-con-the-m-2-case-crossed-product-2-algebra-pi-1-x-c-pi-2-2-and-i. -/
theorem cubeData_k_ne_one : cubeData.k (ofAdd 1) (ofAdd 1) (ofAdd 1) ≠ 1 := by decide

/-- The object `e₁ = (1, 0)` of the braided categorical group `π₂ ⋉_{Ωk} π₃` of `bicharacterData`
(objects: the elements of `π₂ = (ℤ/2)²`).
Catalogue: qt-con-braided-tensor-category-from-the-second-loop-space-m-3-case. -/
def objE₁ : bicharacterData.Obj := ⟨ofAdd (1, 0)⟩

/-- The object `e₂ = (0, 1)` of the braided categorical group of `bicharacterData`.
Catalogue: qt-con-braided-tensor-category-from-the-second-loop-space-m-3-case. -/
def objE₂ : bicharacterData.Obj := ⟨ofAdd (0, 1)⟩

/-- `e₁` and `e₂` are distinct objects (the category is not a one-object category).
Catalogue: qt-con-braided-tensor-category-from-the-second-loop-space-m-3-case. -/
theorem objE₁_ne_objE₂ : objE₁ ≠ objE₂ := fun h => by
  have := congrArg BraidedPostnikovData.Obj.as h
  revert this
  decide

/-- The braiding `c(e₁, e₂) : e₁ ⊗ e₂ ⟶ e₂ ⊗ e₁` of `π₂ ⋉_{Ωk} π₃` for `bicharacterData`, as a
morphism of the module's `Hom`: the non-trivial element of `π₃ = ℤ/2` over `e₁ e₂ = e₂ e₁`.
Catalogue: qt-con-braided-tensor-category-from-the-second-loop-space-m-3-case. -/
def braidHom : BraidedPostnikovData.Hom (d := bicharacterData) (objE₁ ⊗ objE₂) (objE₂ ⊗ objE₁) :=
  (β_ objE₁ objE₂).hom

/-- `braidHom` is not an identity automorphism: its `π₃`-component is the generator.
Catalogue: qt-con-braided-tensor-category-from-the-second-loop-space-m-3-case. -/
theorem braidHom_val_ne_one : braidHom.val ≠ 1 := by decide

/-- On the discrete two-point space `Bool` the base point of the path component of `b` is `b`, for
both components: rules out a constant (`default`-valued) choice of base points.
Catalogue: qt-con-groupoid-ring-r-m-x-of-a-space-linearization-quantization-fu. -/
theorem basepoint_bool :
    basepoint (ZerothHomotopy.mk true) = true ∧ basepoint (ZerothHomotopy.mk false) = false := by
  have key : ∀ b : Bool, basepoint (ZerothHomotopy.mk b) = b := fun b => by
    obtain ⟨γ⟩ : Joined (basepoint (ZerothHomotopy.mk b)) b :=
      Quotient.exact (mk_basepoint (ZerothHomotopy.mk b))
    exact (isPreconnected_range γ.continuous).subsingleton ⟨0, γ.source⟩ ⟨1, γ.target⟩
  exact ⟨key true, key false⟩

/-- The constant local systems on `Bool` at `true` and at `false` (values in `Discrete Bool`) are
distinct: the type of local systems is neither empty nor a point.
Catalogue: qt-con-groupoid-ring-r-m-x-of-a-space-linearization-quantization-fu. -/
theorem localSystem_const_ne :
    ((Functor.const _).obj (Discrete.mk true) : LocalSystem (Discrete Bool) Bool) ≠
      (Functor.const _).obj (Discrete.mk false) := by
  intro h
  have := Functor.congr_obj h ⟨true⟩
  simp at this

/-- `R_1(ℝ)` over `ℚ` is the group algebra `ℚ[π₁(ℝ, 0)]` and is not the zero algebra.
Catalogue: qt-def-groupoid-algebra. -/
theorem groupoidAlgebra_real :
    Nonempty (GroupoidAlgebra ℚ ℝ ≃ₐ[ℚ] MonoidAlgebra ℚ (FundamentalGroup ℝ 0)) ∧
      Nontrivial (GroupoidAlgebra ℚ ℝ) :=
  ⟨groupoidAlgebra_pathConnected ℚ ℝ 0, inferInstance⟩

/-- `R_2(Bool)` as a 1-algebra over `ℚ` is not the zero algebra (nor empty).
Catalogue: qt-con-the-m-algebra-r-m-x. -/
theorem towerAlgebra_bool_nontrivial : Nontrivial (TowerAlgebra ℚ 1 Bool) := by
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have := congrFun (congrFun h (ZerothHomotopy.mk true)) fun _ => default
  simp at this

/-- `R_3(B²Ω²_x X)` for `X = Bool` over `ℚ` is not the zero algebra (nor empty).
Catalogue: qt-con-rm-xx-via-the-1-action-on-b-x-x. -/
theorem simplyConnectedAlgebra_bool_nontrivial :
    Nontrivial (SimplyConnectedAlgebra ℚ 1 Bool true) :=
  inferInstance

/-- `π₁ ⋉ R_3(B²Ω²_x X)` for `X = Bool` over `ℚ` is not the zero algebra (nor empty).
Catalogue: qt-con-rm-xx-via-the-1-action-on-b-x-x. -/
theorem componentCrossedProduct_bool_nontrivial :
    Nontrivial (ComponentCrossedProduct ℚ 1 Bool true) :=
  inferInstance

/-- In `S₃`, for every `f` and all `g, h`, the pull-back of `f` along the multiplication at
`(g, g⁻¹ h)` is `f h`: rules out the zero map (`f = 1`) and the reversed order (which gives
`f (g⁻¹ h g)`, and `(0 1) (1 2) (0 1) = (0 2) ≠ (1 2)`).
Catalogue: qt-con-the-m-2-case-crossed-product-2-algebra-pi-1-x-c-pi-2-2-and-i. -/
theorem mulLeft_perm :
    ∀ (f : Equiv.Perm (Fin 3) → MonoidAlgebra ℚ Unit) (g h : Equiv.Perm (Fin 3)),
      CrossedProduct.mulLeft f (g, g⁻¹ * h) = f h := by
  intro f g h
  rw [mulLeft_apply, mul_inv_cancel_left]

/-- For the swap action of `ℤ/2` on `(ℤ/2)²`, `1 ⊗ [e₁]` evaluated at `(g, 1)`, `g` the generator,
is the twisted `[e₂]`: rules out the zero map and the untwisted product (which gives `[e₁]`).
Catalogue: qt-con-the-m-2-case-crossed-product-2-algebra-pi-1-x-c-pi-2-2-and-i. -/
theorem mulRight_swapData :
    CrossedProduct.mulRight (K := ℚ) swapData
        (1 ⊗ₜ fun _ => MonoidAlgebra.of ℚ Z2sq (ofAdd (1, 0))) (ofAdd 1, 1) =
      MonoidAlgebra.of ℚ Z2sq (ofAdd (0, 1)) := by
  have hact : swapData.act (ofAdd 1) (ofAdd ((1 : ZMod 2), (0 : ZMod 2))) = ofAdd (0, 1) := by
    decide
  rw [mulRight_tmul, Pi.one_apply, one_mul]
  simp [MonoidAlgebra.of_apply, hact]

/-- The unit sends the indicator of `1 ∈ ℤ/2` to `1` and the indicator of the generator to `0`:
rules out the zero map and evaluation at the wrong element.
Catalogue: qt-con-the-m-2-case-crossed-product-2-algebra-pi-1-x-c-pi-2-2-and-i. -/
theorem unit_indicator :
    CrossedProduct.unit (K := ℚ) (A := Unit) (fun g : Z2 => if g = 1 then 1 else 0) = 1 ∧
      CrossedProduct.unit (K := ℚ) (A := Unit) (fun g : Z2 => if g = 1 then 0 else 1) = 0 := by
  refine ⟨?_, ?_⟩ <;> simp [unit_apply]

/-- Test object: Postnikov data with `π₁ = π₂ = ℤ/2`, trivial action and the cube `x ∪ x ∪ x` as
k-invariant (the cocycle law is a ring identity in `ZMod 2`).
Catalogue: qt-con-the-m-2-case-crossed-product-2-algebra-pi-1-x-c-pi-2-2-and-i. -/
def cubeCocycleData : PostnikovData Z2 Z2 where
  act := 1
  k g h l := ofAdd (toAdd g * toAdd h * toAdd l)
  cocycle g h l n := by
    simp only [MonoidHom.one_apply, MulAut.one_apply]
    apply toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd]
    ring

/-- For the cube k-invariant the associator at `(g, g, g)`, `g` the generator, is `[g]`, and the
associator is not the identity unit.
Catalogue: qt-con-the-m-2-case-crossed-product-2-algebra-pi-1-x-c-pi-2-2-and-i. -/
theorem associator_cubeCocycleData :
    (CrossedProduct.associator (K := ℚ) cubeCocycleData).val (ofAdd 1, ofAdd 1, ofAdd 1) =
        MonoidAlgebra.of ℚ Z2 (ofAdd 1) ∧
      CrossedProduct.associator (K := ℚ) cubeCocycleData ≠ 1 := by
  refine ⟨?_, associator_cube_ne_one _ fun _ _ _ => rfl⟩
  rw [associator_apply]
  exact congrArg (MonoidAlgebra.of ℚ Z2)
    (show cubeCocycleData.k (ofAdd 1) (ofAdd 1) (ofAdd 1) = ofAdd 1 by decide)

/-- Test object: the braided data `Ωk = 1`, `c(x, y) = x₁ y₂` on `(ℤ/2)²` with values in `ℤ/2`
(the hexagons are ring identities in `ZMod 2`).
Catalogue: qt-con-braided-tensor-category-from-the-second-loop-space-m-3-case. -/
def asymBicharData : BraidedPostnikovData Z2sq Z2 where
  act := 1
  k := fun _ _ _ => 1
  cocycle := by simp only [MonoidHom.one_apply, MulAut.one_apply, mul_one, implies_true]
  act_eq_one := rfl
  braid := fun x y => ofAdd ((toAdd x).1 * (toAdd y).2)
  hexagon_left x y z := by
    simp only [mul_one, one_mul]
    apply toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd, Prod.snd_add]
    ring
  hexagon_right x y z := by
    simp only [inv_one, mul_one, one_mul]
    apply toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd, Prod.fst_add]
    ring

/-- For `c(x, y) = x₁ y₂` the braiding is non-trivial at `(e₁, e₂)` and trivial at `(e₂, e₁)`.
Catalogue: qt-con-braided-tensor-category-from-the-second-loop-space-m-3-case. -/
theorem braiding_asymBicharData :
    (CrossedProduct.braiding (K := ℚ) asymBicharData).val (ofAdd (1, 0), ofAdd (0, 1)) ≠ 1 ∧
      (CrossedProduct.braiding (K := ℚ) asymBicharData).val (ofAdd (0, 1), ofAdd (1, 0)) = 1 :=
  braiding_bicharacter _ fun _ _ => rfl

/-- The isomorphism `isoMk rfl g` of `e₁` for the generator `g ∈ π₃ = ℤ/2` has `π₃`-component `g`
and is not the identity.
Catalogue: qt-con-braided-tensor-category-from-the-second-loop-space-m-3-case. -/
theorem isoMk_asymBicharData :
    BraidedPostnikovData.Hom.val (BraidedPostnikovData.isoMk (d := asymBicharData)
        (x := ⟨ofAdd (1, 0)⟩) (y := ⟨ofAdd (1, 0)⟩) rfl (ofAdd 1)).hom = ofAdd 1 ∧
      (BraidedPostnikovData.isoMk (d := asymBicharData)
        (x := ⟨ofAdd (1, 0)⟩) (y := ⟨ofAdd (1, 0)⟩) rfl (ofAdd 1)).hom ≠ 𝟙 _ := by
  refine ⟨rfl, fun h => ?_⟩
  have hv : (ofAdd 1 : Z2) = 1 := congrArg BraidedPostnikovData.Hom.val h
  exact absurd hv (by decide)

/-- The braided category of `c(x, y) = x₁ y₂` is not symmetric: the double braiding of `e₁` and
`e₂` is not the identity.
Catalogue: qt-con-braided-tensor-category-from-the-second-loop-space-m-3-case. -/
theorem braidedTensorCat_asymBicharData :
    (β_ (⟨ofAdd (1, 0)⟩ : (BraidedPostnikovData.braidedTensorCat asymBicharData).carrier)
        ⟨ofAdd (0, 1)⟩).hom ≫
      (β_ (⟨ofAdd (0, 1)⟩ : (BraidedPostnikovData.braidedTensorCat asymBicharData).carrier)
        ⟨ofAdd (1, 0)⟩).hom ≠ 𝟙 _ := by
  intro h
  have hv := congrArg BraidedPostnikovData.Hom.val h
  change asymBicharData.braid (ofAdd (1, 0)) (ofAdd (0, 1)) *
    asymBicharData.braid (ofAdd (0, 1)) (ofAdd (1, 0)) = 1 at hv
  revert hv
  decide

/-- The unit of the crossed product is Mathlib's evaluation algebra map `Pi.evalAlgHom` at
`1 ∈ π₁`. Catalogue: qt-con-the-m-2-case-crossed-product-2-algebra-pi-1-x-c-pi-2-2-and-i. -/
theorem unit_eq_evalAlgHom {K : Type*} [CommRing K] {G A : Type*} [Group G] [CommGroup A] :
    (CrossedProduct.unit : (G → MonoidAlgebra K A) →ₐ[K] MonoidAlgebra K A) =
      Pi.evalAlgHom K (fun _ : G => MonoidAlgebra K A) 1 :=
  AlgHom.ext fun f => by rw [unit_apply, Pi.evalAlgHom_apply]

/-- The right action is Mathlib's `Algebra.TensorProduct.lift` of the two explicit algebra maps
`f ↦ ((g, h) ↦ f g)` and `f' ↦ ((g, h) ↦ g • f' h)` of the source, each built with `AlgHom.pi`.
Catalogue: qt-con-the-m-2-case-crossed-product-2-algebra-pi-1-x-c-pi-2-2-and-i. -/
theorem mulRight_eq_lift {K : Type*} [CommRing K] {G A : Type*} [Group G] [CommGroup A]
    (d : PostnikovData G A) :
    CrossedProduct.mulRight d =
      Algebra.TensorProduct.lift
        (AlgHom.pi fun p : G × G => Pi.evalAlgHom K (fun _ : G => MonoidAlgebra K A) p.1)
        (AlgHom.pi fun p : G × G =>
          (MonoidAlgebra.mapDomainAlgHom K K (d.act p.1).toMonoidHom).comp
            (Pi.evalAlgHom K (fun _ : G => MonoidAlgebra K A) p.2))
        fun _ _ => Commute.all _ _ := by
  refine Algebra.TensorProduct.ext' fun f f' => funext fun p => ?_
  rw [mulRight_tmul, Algebra.TensorProduct.lift_tmul, Pi.mul_apply, AlgHom.pi_apply,
    AlgHom.pi_apply, AlgHom.comp_apply, Pi.evalAlgHom_apply, Pi.evalAlgHom_apply]

end GroupoidRing.Sanity

namespace GroupoidRing.Sanity

/-- For `π₁ = ℤ/2`, `π₂ = 1` over `𝔽₂`, the crossed product has a nontrivial idempotent (the
indicator of `1 ∈ π₁`): it is the functions on `π₁`, not the local group algebra `𝔽₂[ℤ/2]`.
Catalogue: qt-con-the-m-2-case-crossed-product-2-algebra-pi-1-x-c-pi-2-2-and-i. -/
theorem crossedProduct_zmod2_exists_idempotent :
    ∃ e : CrossedProduct (ZMod 2) (Multiplicative (ZMod 2)) Unit,
      IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 := by
  refine ⟨fun g => if g = 1 then 1 else 0, ?_, fun h => ?_, fun h => ?_⟩
  · funext g
    by_cases hg : g = 1 <;> simp only [hg, Pi.mul_apply, ↓reduceIte, mul_one, mul_zero]
  · simpa only [↓reduceIte, Pi.zero_apply, one_ne_zero] using congrFun h 1
  · have := congrFun h (ofAdd 1)
    simp only [Pi.one_apply] at this
    rw [if_neg (by decide)] at this
    exact zero_ne_one this

/-- For `π₁ = ℤ` acting on `π₂ = ℤ²` with generator acting by the shear `(a, b) ↦ (a + b, b)`, the
right action sends `1 ⊗ [(0, 1)]` at `(g, 1)`, `g` the generator, to `[g • (0, 1)] = [(1, 1)]`:
the twist is by `g`, not by `g⁻¹` (which would give `[(-1, 1)]`).
Catalogue: qt-con-the-m-2-case-crossed-product-2-algebra-pi-1-x-c-pi-2-2-and-i. -/
theorem mulRight_shear :
    ∀ d : PostnikovData (Multiplicative ℤ) (Multiplicative (ℤ × ℤ)),
      (∀ x, d.act (ofAdd 1) x = ofAdd ((toAdd x).1 + (toAdd x).2, (toAdd x).2)) →
      CrossedProduct.mulRight (K := ℚ) d
          (1 ⊗ₜ fun _ => MonoidAlgebra.of ℚ (Multiplicative (ℤ × ℤ)) (ofAdd (0, 1)))
          (ofAdd 1, 1) =
        MonoidAlgebra.of ℚ (Multiplicative (ℤ × ℤ)) (ofAdd (1, 1)) := by
  intro d hd
  rw [mulRight_tmul, Pi.one_apply, one_mul]
  simp [MonoidAlgebra.of_apply, hd]

/-- For the asymmetric trilinear 3-cocycle `k(g, h, l) = g₁ h₁ l₂` on `(ℤ/2)²` (trivial action),
the associator at `(e₁, e₁, e₂)` is `[k(e₁, e₁, e₂)]`, the generator of `π₂ = ℤ/2` (while
`k(e₂, e₁, e₁) = 1`): the argument order of `k` is `(g, h, l)`.
Catalogue: qt-con-the-m-2-case-crossed-product-2-algebra-pi-1-x-c-pi-2-2-and-i. -/
theorem associator_trilinear :
    ∀ d : PostnikovData (Multiplicative (ZMod 2 × ZMod 2)) (Multiplicative (ZMod 2)),
      (∀ g h l, d.k g h l = ofAdd ((toAdd g).1 * (toAdd h).1 * (toAdd l).2)) →
      (CrossedProduct.associator (K := ℚ) d).val (ofAdd (1, 0), ofAdd (1, 0), ofAdd (0, 1)) =
        MonoidAlgebra.of ℚ (Multiplicative (ZMod 2)) (ofAdd 1) := by
  intro d hk
  rw [associator_apply, hk]
  exact congrArg _ (by decide)

/-- For `Ωk = 1` and the bicharacter `c(x, y) = x₁ y₂` on `(ℤ/2)²`, the braiding at `(e₁, e₂)` is
`[c(e₁, e₂)]`, the generator of `π₃ = ℤ/2` (while `c(e₂, e₁) = 1`): not the transposed braiding.
Catalogue: qt-con-braided-tensor-category-from-the-second-loop-space-m-3-case. -/
theorem braiding_asym :
    ∀ d : BraidedPostnikovData (Multiplicative (ZMod 2 × ZMod 2)) (Multiplicative (ZMod 2)),
      (∀ x y, d.braid x y = ofAdd ((toAdd x).1 * (toAdd y).2)) →
      (CrossedProduct.braiding (K := ℚ) d).val (ofAdd (1, 0), ofAdd (0, 1)) =
        MonoidAlgebra.of ℚ (Multiplicative (ZMod 2)) (ofAdd 1) := by
  intro d hb
  change MonoidAlgebra.of ℚ _ (d.braid _ _) = _
  rw [hb]
  exact congrArg _ (by decide)

end GroupoidRing.Sanity
