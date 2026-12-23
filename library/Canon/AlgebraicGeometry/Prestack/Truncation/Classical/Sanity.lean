import Canon.AlgebraicGeometry.Prestack.Truncation.Classical
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.Lattice

universe w v u

open CategoryTheory Opposite Topology

namespace AlgebraicGeometry

namespace Prestack

/-- The constant prestack at the discrete two-point space is `0`-truncated: a map from a cube to a
discrete space is constant, so `πₘ = 0` for `m ≥ 1`, although `π₀` has two elements.
Catalogue: ht-def-k-truncated-object-of-n-prestk. -/
theorem isTruncated_zero_const_bool (D : Type) [Category D] :
    IsTruncated D 0 ((Functor.const Dᵒᵖ).obj (TopCat.of Bool)) := by
  have key : ∀ m : ℕ, 0 < m → ∀ b : Bool, Subsingleton (π_ m Bool b) := by
    intro m hm b
    refine ⟨fun p q => Quotient.inductionOn₂ p q fun γ δ => Quotient.sound ?_⟩
    have hc : ∀ (ε : GenLoop (Fin m) Bool b) (t : Fin m → unitInterval), ε t = b := fun ε t =>
      (PreconnectedSpace.constant inferInstance ε.1.continuous).trans
        (ε.2 (fun _ => 0) ⟨⟨0, hm⟩, Or.inl rfl⟩)
    obtain rfl : γ = δ := GenLoop.ext _ _ fun t => (hc γ t).trans (hc δ t).symm
    exact GenLoop.Homotopic.refl γ
  intro S m hm y
  exact key m hm y

/-- The prestack with empty values is `k`-truncated for every `k`.
Catalogue: ht-def-k-truncated-object-of-n-prestk. -/
theorem isTruncated_const_empty (D : Type) [Category D] (k : ℕ) :
    IsTruncated D k ((Functor.const Dᵒᵖ).obj (TopCat.of Empty)) :=
  fun _ _ _ y => (y : Empty).elim

/-- A `k`-truncated prestack is `(k+1)`-truncated.
Catalogue: ht-def-k-truncated-object-of-n-prestk. -/
theorem isTruncated_succ_of_isTruncated {D : Type u} [Category.{v} D] {k : ℕ}
    {Y : Dᵒᵖ ⥤ TopCat.{w}} (h : IsTruncated D k Y) : IsTruncated D (k + 1) Y :=
  fun S m hm y => h S m (Nat.lt_of_succ_lt hm) y

/-- The loop `t ↦ [t]` once around `ℝ / ℤ`. -/
noncomputable def addCircleLoop : Path (0 : AddCircle (1 : ℝ)) 0 where
  toFun t := ((t : ℝ) : AddCircle (1 : ℝ))
  continuous_toFun := (AddCircle.continuous_mk' 1).comp continuous_subtype_val
  source' := by simp
  target' := by simp

/-- `π₁(ℝ / ℤ, 0)` is not trivial: by covering-space lifting along `ℝ → ℝ / ℤ`, the lift of
`addCircleLoop` from `0` ends at `1`, while the lift of the constant loop ends at `0`.
Catalogue: ht-def-k-truncated-object-of-n-prestk. -/
theorem not_subsingleton_pi_one_addCircle : ¬ Subsingleton (π_ 1 (AddCircle (1 : ℝ)) 0) := by
  intro h
  have h1 : Subsingleton (FundamentalGroup (AddCircle (1 : ℝ)) 0) :=
    (HomotopyGroup.pi1EquivFundamentalGroup).symm.injective.subsingleton
  have hq : Path.Homotopic.Quotient.mk addCircleLoop =
      Path.Homotopic.Quotient.mk (Path.refl _) :=
    @Subsingleton.elim _ h1 _ _
  have hh := (Path.Homotopic.Quotient.exact hq).some
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have key := cov.liftPath_apply_one_eq_of_homotopicRel (γ₀ := addCircleLoop.toContinuousMap)
    (γ₁ := (Path.refl (0 : AddCircle (1 : ℝ))).toContinuousMap) ⟨hh⟩ 0 (by simp) (by simp)
  have e₀ : cov.liftPath addCircleLoop.toContinuousMap 0 (by simp) =
      ⟨fun t => (t : ℝ), continuous_subtype_val⟩ :=
    ((cov.eq_liftPath_iff' (γ := addCircleLoop.toContinuousMap) (e := 0)
      (Γ := ⟨fun t => (t : ℝ), continuous_subtype_val⟩) _).2 ⟨rfl, rfl⟩).symm
  have e₁ : cov.liftPath (Path.refl (0 : AddCircle (1 : ℝ))).toContinuousMap 0 (by simp) =
      ContinuousMap.const _ 0 :=
    ((cov.eq_liftPath_iff' (γ := (Path.refl (0 : AddCircle (1 : ℝ))).toContinuousMap) (e := 0)
      (Γ := ContinuousMap.const _ 0) _).2 ⟨funext fun _ => by simp, rfl⟩).symm
  rw [e₀, e₁] at key
  simp at key

/-- Non-instance: over a nonempty test category, the constant prestack at the circle `ℝ / ℤ` is
not `0`-truncated, since `π₁(ℝ / ℤ, 0)` is not trivial.
Catalogue: ht-def-k-truncated-object-of-n-prestk. -/
theorem not_isTruncated_zero_const_addCircle (D : Type) [Category D] [Nonempty D] :
    ¬ IsTruncated D 0 ((Functor.const Dᵒᵖ).obj (TopCat.of (AddCircle (1 : ℝ)))) := fun h =>
  not_subsingleton_pi_one_addCircle (h (op (Classical.arbitrary D)) 1 Nat.zero_lt_one
    (show AddCircle (1 : ℝ) from 0))

/-- `P≤k` takes values in `k`-truncated prestacks.
Catalogue: ht-def-subcategory-of-k-truncated-n-truncated-prestacks-and-its-loc. -/
theorem isTruncated_postnikovTruncation_obj {D : Type u} [Category.{v} D] {k : ℕ}
    (P : PostnikovTruncation D k) (Y : Dᵒᵖ ⥤ TopCat.{w}) :
    IsTruncated D k (P.functor.obj Y).obj :=
  (P.functor.obj Y).property

/-- `(P≤k Y)(S)` is empty when `Y(S)` is empty.
Catalogue: ht-def-subcategory-of-k-truncated-n-truncated-prestacks-and-its-loc. -/
theorem isEmpty_postnikovTruncation_obj {D : Type u} [Category.{v} D] {k : ℕ}
    (P : PostnikovTruncation D k) (Y : Dᵒᵖ ⥤ TopCat.{w}) (S : Dᵒᵖ) (h : IsEmpty (Y.obj S)) :
    IsEmpty ((P.functor.obj Y).obj.obj S) :=
  ⟨fun z => h.false (P.nonempty_of_obj Y S z).some⟩

/-- The unit `Y(S) → (P≤k Y)(S)` is injective on path components.
Catalogue: ht-def-subcategory-of-k-truncated-n-truncated-prestacks-and-its-loc. -/
theorem joined_of_joined_unit {D : Type u} [Category.{v} D] {k : ℕ}
    (P : PostnikovTruncation D k) (Y : Dᵒᵖ ⥤ TopCat.{w}) (S : Dᵒᵖ) (y₁ y₂ : Y.obj S)
    (h : Joined ((P.unit.app Y).app S y₁) ((P.unit.app Y).app S y₂)) : Joined y₁ y₂ := by
  let e := genLoopHomeoOfIsEmpty (X := Y.obj S) (Fin 0) y₁
  have key := (P.bijective_map Y S 0 (Nat.zero_le k) y₁).1
    (a₁ := Quotient.mk _ (e.symm y₁)) (a₂ := Quotient.mk _ (e.symm y₂))
    ((homotopyGroupEquivZerothHomotopyOfIsEmpty (Fin 0) _).injective (Quotient.sound h))
  exact Quotient.exact (congrArg (homotopyGroupEquivZerothHomotopyOfIsEmpty (Fin 0) y₁) key)

/-- Idempotence: for `Y` already `k`-truncated, the unit `Y → P≤k Y` is a bijection on every `πₘ`
at every basepoint of `Y` (for `m ≤ k` by the Postnikov law, for `m > k` since both sides are
trivial), i.e. an objectwise weak equivalence.
Catalogue: ht-def-subcategory-of-k-truncated-n-truncated-prestacks-and-its-loc. -/
theorem unit_bijective_of_isTruncated {D : Type u} [Category.{v} D] {k : ℕ}
    (P : PostnikovTruncation D k) (Y : Dᵒᵖ ⥤ TopCat.{w}) (hY : IsTruncated D k Y) (S : Dᵒᵖ)
    (m : ℕ) (y : Y.obj S) :
    Function.Bijective (HomotopyGroup.induced (N := Fin m) ((P.unit.app Y).app S).hom y) := by
  rcases le_or_gt m k with hm | hm
  · exact P.bijective_map Y S m hm y
  · have hT := (P.functor.obj Y).property S m hm (((P.unit.app Y).app S).hom y)
    have hY' := hY S m hm y
    exact ⟨fun a b _ => @Subsingleton.elim _ hY' a b,
      fun b => ⟨default, @Subsingleton.elim _ hT _ _⟩⟩

/-- The unit `Y(S) → (P≤k Y)(S)` is surjective on path components: every point of `(P≤k Y)(S)`
is joined to a point of the image of the unit.
Catalogue: ht-def-subcategory-of-k-truncated-n-truncated-prestacks-and-its-loc. -/
theorem exists_joined_unit {D : Type u} [Category.{v} D] {k : ℕ}
    (P : PostnikovTruncation D k) (Y : Dᵒᵖ ⥤ TopCat.{w}) (S : Dᵒᵖ)
    (z : (P.functor.obj Y).obj.obj S) : ∃ y : Y.obj S, Joined ((P.unit.app Y).app S y) z := by
  obtain ⟨y₀⟩ := P.nonempty_of_obj Y S z
  let eT := homotopyGroupEquivZerothHomotopyOfIsEmpty (Fin 0) ((P.unit.app Y).app S y₀)
  obtain ⟨a, ha⟩ := (P.bijective_map Y S 0 (Nat.zero_le k) y₀).2 (eT.symm (ZerothHomotopy.mk z))
  induction a using Quotient.inductionOn with
  | h γ =>
    have h : ZerothHomotopy.mk ((P.unit.app Y).app S (genLoopHomeoOfIsEmpty (Fin 0) y₀ γ)) =
        ZerothHomotopy.mk z := by
      have := congrArg eT ha
      rwa [Equiv.apply_symm_apply] at this
    exact ⟨_, Quotient.exact h⟩

end Prestack

/-- A presheaf of sets on classical affine schemes, with values viewed as discrete groupoids, is
an ordinary classical prestack.
Catalogue: ht-def-ordinary-classical-prestack. -/
theorem exists_classicalPrestack_of_presheaf (F : AffineScheme.{u}ᵒᵖ ⥤ Type u) :
    ∃ P : ClassicalPrestack, P.toPseudofunctor = (F ⋙ typeToCat).toPseudofunctor' :=
  ⟨⟨(F ⋙ typeToCat).toPseudofunctor',
    fun S => inferInstanceAs (IsGroupoid (Discrete (F.obj S.as)))⟩, rfl⟩

/-- The constant functor at the walking arrow `0 ⟶ 1` is not an ordinary classical prestack: its
value is a category which is not a groupoid.
Catalogue: ht-def-ordinary-classical-prestack. -/
theorem not_exists_classicalPrestack_const_fin_two :
    ¬ ∃ P : ClassicalPrestack, P.toPseudofunctor =
      ((Functor.const AffineScheme.{0}ᵒᵖ).obj (Cat.of (Fin 2))).toPseudofunctor' := by
  rintro ⟨P, hP⟩
  have h := P.isGroupoid ⟨op (AffineScheme.of (Spec (CommRingCat.of ℤ)))⟩
  rw [hP] at h
  change IsGroupoid (Fin 2) at h
  have hi : IsIso (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) := h.all_isIso _
  exact absurd (leOfHom (inv (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))) (by decide)

/-- The `n`-coconnective affines of the toy site `0 ⟶ 1`: the object `i` is `n`-coconnective
when `i ≤ n`, so `0` is classical and `1` is `1`-coconnective but not classical. -/
def toyCoconn : ℕ → ObjectProperty (Fin 2) := fun n X => (X : ℕ) ≤ n

/-- The representable stack of an `n`-coconnective affine scheme is an `n`-coconnective stack.
Catalogue: ht-def-n-coconnective-stack. -/
theorem isCoconnectiveStack_yoneda {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [J.Subcanonical] (coconn : ℕ → ObjectProperty C) (n : ℕ) (S : C) (hS : coconn n S) :
    IsCoconnectiveStack J coconn n (J.yoneda.obj S) := by
  intro Z
  constructor
  · intro f g h
    apply Sheaf.hom_ext
    apply yonedaEquiv.injective
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⟨S, hS⟩)) (𝟙 S)
  · intro α
    refine ⟨ObjectProperty.homMk (yonedaEquiv.symm (α.app (op ⟨S, hS⟩) (𝟙 S))), ?_⟩
    ext T x
    have := NatTrans.naturality_apply α (ObjectProperty.homMk x : T.unop ⟶ ⟨S, hS⟩).op (𝟙 S)
    simpa using this.symm

/-- On the toy site, the representable stack of the non-classical object `1` is not
`0`-coconnective: a map `y(1) → y(0)` would give `1 ≤ 0`.
Catalogue: ht-def-n-coconnective-stack. -/
theorem not_isCoconnectiveStack_zero_yoneda_one :
    ¬ IsCoconnectiveStack (Sheaf.canonicalTopology (Fin 2)) toyCoconn 0
      ((Sheaf.canonicalTopology (Fin 2)).yoneda.obj 1) := by
  intro h
  obtain ⟨f, -⟩ := (h ((Sheaf.canonicalTopology (Fin 2)).yoneda.obj 0)).2
    { app := fun T => ↾fun _ => homOfLE (show T.unop.obj ≤ 0 from T.unop.property)
      naturality := fun _ Y _ => TypeCat.homEquiv.injective
        (funext fun _ => Subsingleton.elim (α := Y.unop.obj ⟶ (0 : Fin 2)) _ _) }
  exact absurd (leOfHom (x := (1 : Fin 2)) (y := 0) (f.hom.app (op 1) (𝟙 (1 : Fin 2))))
    (by decide)

/-- Degenerate case: if every affine is `n`-coconnective (`coconn n = ⊤`), every stack is
`n`-coconnective (restriction along an equivalence).
Catalogue: ht-def-n-coconnective-stack. -/
theorem isCoconnectiveStack_of_top {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (coconn : ℕ → ObjectProperty C) {n : ℕ} (hc : coconn n = ⊤) {A : Type*} [Category A]
    (Y : Sheaf J A) : IsCoconnectiveStack J coconn n Y := by
  have hmem : ∀ X : C, coconn n X := fun X => by rw [hc]; trivial
  intro Z
  constructor
  · intro f g hfg
    apply Sheaf.hom_ext
    ext X
    exact NatTrans.congr_app hfg (op ⟨X.unop, hmem _⟩)
  · intro β
    refine ⟨ObjectProperty.homMk
      { app := fun X => β.app (op ⟨X.unop, hmem _⟩)
        naturality := fun X X' u => β.naturality (ObjectProperty.homMk (P := coconn n)
          (X := ⟨X'.unop, hmem _⟩) (Y := ⟨X.unop, hmem _⟩) u.unop).op }, ?_⟩
    ext X
    rfl

/-- Degenerate case: if no affine is `n`-coconnective (`coconn n = ⊥`), a stack is
`n`-coconnective exactly when it is initial (the left Kan extension from the empty category).
Catalogue: ht-def-n-coconnective-stack. -/
theorem isCoconnectiveStack_iff_isInitial_of_eq_bot {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (coconn : ℕ → ObjectProperty C) {n : ℕ} (hc : coconn n = ⊥)
    {A : Type*} [Category A] (Y : Sheaf J A) :
    IsCoconnectiveStack J coconn n Y ↔ Nonempty (Limits.IsInitial Y) := by
  have hempty : ∀ X : (coconn n).FullSubcategory, False := fun X => by
    have h : coconn n X.obj = (⊥ : ObjectProperty C) X.obj := congrFun hc X.obj
    exact cast h X.property
  have hsub : ∀ F G : (coconn n).FullSubcategoryᵒᵖ ⥤ A, Subsingleton (F ⟶ G) := fun F G =>
    ⟨fun α β => by ext X; exact (hempty X.unop).elim⟩
  let β₀ : ∀ Z : Sheaf J A, (coconn n).ι.op ⋙ Y.obj ⟶ (coconn n).ι.op ⋙ Z.obj := fun Z =>
    { app := fun X => (hempty X.unop).elim
      naturality := fun X => (hempty X.unop).elim }
  constructor
  · intro h
    exact ⟨Limits.IsInitial.ofUniqueHom (fun Z => ((h Z).2 (β₀ Z)).choose)
      fun Z m => (h Z).1 (Subsingleton.elim _ _)⟩
  · rintro ⟨hY⟩ Z
    exact ⟨fun f g _ => hY.hom_ext f g, fun β => ⟨hY.to Z, Subsingleton.elim _ _⟩⟩

/-- On the toy site, the representable of the classical object `0` is a classical stack.
Catalogue: ht-def-classical-stack. -/
theorem isClassicalStack_yoneda_zero :
    IsClassicalStack (Sheaf.canonicalTopology (Fin 2)) toyCoconn
      ((Sheaf.canonicalTopology (Fin 2)).yoneda.obj 0) :=
  isCoconnectiveStack_yoneda _ toyCoconn 0 0 (show ((0 : Fin 2) : ℕ) ≤ 0 by decide)

/-- On the toy site, the representable of the non-classical object `1` is not a classical stack.
Catalogue: ht-def-classical-stack. -/
theorem not_isClassicalStack_yoneda_one :
    ¬ IsClassicalStack (Sheaf.canonicalTopology (Fin 2)) toyCoconn
      ((Sheaf.canonicalTopology (Fin 2)).yoneda.obj 1) :=
  not_isCoconnectiveStack_zero_yoneda_one

/-- Degenerate case: if every affine is classical (`coconn 0 = ⊤`), every stack is classical.
Catalogue: ht-def-classical-stack. -/
theorem isClassicalStack_of_top {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (coconn : ℕ → ObjectProperty C) (hc : coconn 0 = ⊤) {A : Type*} [Category A]
    (Y : Sheaf J A) : IsClassicalStack J coconn Y :=
  isCoconnectiveStack_of_top J coconn hc Y

/-- On the toy site, the representable of `1` is eventually coconnective (it is
`1`-coconnective) but not classical.
Catalogue: ht-def-eventually-coconnective-stack. -/
theorem isEventuallyCoconnectiveStack_yoneda_one :
    IsEventuallyCoconnectiveStack (Sheaf.canonicalTopology (Fin 2)) toyCoconn
        ((Sheaf.canonicalTopology (Fin 2)).yoneda.obj 1) ∧
      ¬ IsClassicalStack (Sheaf.canonicalTopology (Fin 2)) toyCoconn
        ((Sheaf.canonicalTopology (Fin 2)).yoneda.obj 1) :=
  ⟨⟨1, isCoconnectiveStack_yoneda _ toyCoconn 1 1 (show ((1 : Fin 2) : ℕ) ≤ 1 by decide)⟩,
    not_isClassicalStack_yoneda_one⟩

/-- A classical stack is eventually coconnective.
Catalogue: ht-def-eventually-coconnective-stack. -/
theorem isEventuallyCoconnectiveStack_of_isClassicalStack {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (coconn : ℕ → ObjectProperty C) {A : Type w} [Category.{v} A]
    {Y : Sheaf J A} (h : IsClassicalStack J coconn Y) :
    IsEventuallyCoconnectiveStack J coconn Y :=
  ⟨0, h⟩

/-- The constant sheaf `Bool` on the point, for the trivial topology. -/
def boolSheafPoint : Sheaf (⊥ : GrothendieckTopology (Discrete PUnit.{1})) (Type) :=
  ⟨(Functor.const _).obj Bool, Presheaf.isSheaf_bot _⟩

/-- Degenerate case: if no affine is `n`-coconnective for any `n` (`coconn = fun _ => ⊥`), the
constant sheaf `Bool` on the point is not eventually coconnective: its swap automorphism and the
identity have the same (empty) restriction.
Catalogue: ht-def-eventually-coconnective-stack. -/
theorem not_isEventuallyCoconnectiveStack_bot :
    ¬ IsEventuallyCoconnectiveStack (⊥ : GrothendieckTopology (Discrete PUnit.{1}))
      (fun _ => ⊥) boolSheafPoint := by
  rintro ⟨n, h⟩
  let swap : boolSheafPoint ⟶ boolSheafPoint := ObjectProperty.homMk
    { app := fun _ => ↾(fun b : Bool => !b)
      naturality := by intros; rfl }
  have heq : 𝟙 boolSheafPoint = swap := (h boolSheafPoint).1 (by
    apply NatTrans.ext
    funext X
    exact (show False from X.unop.property).elim)
  have := congrArg
    (fun φ : boolSheafPoint ⟶ boolSheafPoint => φ.hom.app (op ⟨PUnit.unit⟩) true) heq
  change true = false at this
  exact absurd this (by decide)

/-- The terminal sheaf (constant `PUnit`) on `ℕ` as a preorder, for the trivial topology. -/
def punitSheafNat : Sheaf (⊥ : GrothendieckTopology ℕ) (Type) :=
  ⟨(Functor.const _).obj PUnit, Presheaf.isSheaf_bot _⟩

/-- On the site `ℕ` (a preorder, trivial topology) with `coconn n = {i | i ≤ n}`, the terminal
sheaf is not eventually coconnective: the map `pt|≤ⁿ → y(n+1)|≤ⁿ` does not extend to
`pt → y(n+1)`, which would give a point of `y(n+1)(n+2)`, i.e. `n + 2 ≤ n + 1`.
Catalogue: ht-def-eventually-coconnective-stack. -/
theorem not_isEventuallyCoconnectiveStack_punit_nat :
    ¬ IsEventuallyCoconnectiveStack (⊥ : GrothendieckTopology ℕ) (fun n i => i ≤ n)
      punitSheafNat := by
  rintro ⟨n, h⟩
  let Z : Sheaf (⊥ : GrothendieckTopology ℕ) (Type) :=
    ⟨yoneda.obj (n + 1), Presheaf.isSheaf_bot _⟩
  obtain ⟨f, -⟩ := (h Z).2
    { app := fun T => ↾fun _ => homOfLE (Nat.le_succ_of_le T.unop.property)
      naturality := fun _ Y _ => TypeCat.homEquiv.injective
        (funext fun _ => Subsingleton.elim (α := Y.unop.obj ⟶ n + 1) _ _) }
  exact absurd (show n + 2 ≤ n + 1 from leOfHom (f.hom.app (op (n + 2)) PUnit.unit)) (by omega)

end AlgebraicGeometry

namespace AlgebraicGeometry.Prestack.PrepWitness

open unitInterval

section Cone

variable (X : Type w) [TopologicalSpace X]

/-- The underlying set `X × [0,1) ⊔ π₀(X)` of the `0`-th Postnikov section of `X`. -/
inductive ConeZero : Type w
  /-- The point `(x, t)` of height `t < 1` over `x`. -/
  | base : X × Set.Ico (0 : ℝ) 1 → ConeZero
  /-- The cone point over a path component. -/
  | apex : ZerothHomotopy X → ConeZero

variable {X}

namespace ConeZero

/-- The path component of a point of the cone. -/
def cls : ConeZero X → ZerothHomotopy X
  | .base p => Quotient.mk'' p.1
  | .apex c => c

/-- The height of a point of the cone (`1` at the cone points). -/
def ht : ConeZero X → ℝ
  | .base p => p.2
  | .apex _ => 1

/-- The generating open sets: open subsets of `X × [0,1)`, and the upper parts of the cone over a
single path component. -/
def gens : Set (Set (ConeZero X)) :=
  {U | ∃ W : Set (X × Set.Ico (0 : ℝ) 1), IsOpen W ∧ U = ConeZero.base '' W} ∪
    {U | ∃ (c : ZerothHomotopy X) (a : ℝ), 0 ≤ a ∧ U = {z | cls z = c ∧ a < ht z}}

instance : TopologicalSpace (ConeZero X) := .generateFrom gens

theorem isOpen_inl_image {W : Set (X × Set.Ico (0 : ℝ) 1)} (hW : IsOpen W) :
    IsOpen (ConeZero.base '' W : Set (ConeZero X)) :=
  .basic _ (Or.inl ⟨W, hW, rfl⟩)

theorem isOpen_top (c : ZerothHomotopy X) {a : ℝ} (ha : 0 ≤ a) :
    IsOpen {z : ConeZero X | cls z = c ∧ a < ht z} :=
  .basic _ (Or.inr ⟨c, a, ha, rfl⟩)

theorem isOpen_range_inl : IsOpen (Set.range ConeZero.base : Set (ConeZero X)) := by
  rw [← Set.image_univ]; exact isOpen_inl_image isOpen_univ

theorem ht_nonneg (z : ConeZero X) : 0 ≤ ht z := by
  cases z with
  | base p => exact p.2.2.1
  | apex _ => exact zero_le_one

theorem continuous_ht : Continuous (ht : ConeZero X → ℝ) := by
  refine continuous_iff_continuousAt.2 fun z => tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rcases lt_or_ge a 0 with h | h
    · exact Filter.Eventually.of_forall fun w => h.trans_le (ht_nonneg w)
    · exact Filter.mem_of_superset ((isOpen_top (cls z) h).mem_nhds ⟨rfl, ha⟩)
        fun w hw => hw.2
  · rcases lt_or_ge 1 b with h | h
    · refine Filter.Eventually.of_forall fun w => lt_of_le_of_lt ?_ h
      cases w with
      | base p => exact p.2.2.2.le
      | apex _ => exact le_rfl
    · cases z with
      | apex _ => exact absurd hb (not_lt.2 h)
      | base p =>
        refine Filter.mem_of_superset ((isOpen_inl_image
          ((isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const :
            IsOpen {q : X × Set.Ico (0 : ℝ) 1 | (q.2 : ℝ) < b}))).mem_nhds ⟨p, hb, rfl⟩) ?_
        rintro _ ⟨q, hq, rfl⟩
        exact hq

/-- The coordinates of a point of `X × [0,1)`, extended arbitrarily to the cone points. -/
noncomputable def proj : ConeZero X → X × Set.Ico (0 : ℝ) 1
  | .base p => p
  | .apex c => (c.out, ⟨0, le_rfl, zero_lt_one⟩)

theorem continuousOn_proj : ContinuousOn (proj : ConeZero X → _) (Set.range ConeZero.base) := by
  refine (continuousOn_open_iff isOpen_range_inl).2 fun t ht => ?_
  convert isOpen_inl_image ht using 1
  ext z
  cases z with
  | base p => simp [proj]
  | apex c => simp

theorem cls_eq_of_mem {z : ConeZero X} (hz : z ∈ Set.range ConeZero.base) :
    cls z = Quotient.mk'' (proj z).1 := by
  obtain ⟨p, rfl⟩ := hz; rfl

/-- The straight segment between two points of `I`. -/
def seg (a b : I) : Path a b where
  toFun τ := ⟨a + τ * (b - a), by
    constructor <;> nlinarith [a.2.1, a.2.2, b.2.1, b.2.2, τ.2.1, τ.2.2]⟩
  continuous_toFun := by fun_prop
  source' := by ext; simp
  target' := by ext; simp

theorem dist_seg_le (a b : I) (τ : I) : dist (seg a b τ) a ≤ dist b a := by
  simp only [Subtype.dist_eq, seg, Path.coe_mk_mk, Real.dist_eq, add_sub_cancel_left, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith [τ.2.1], τ.2.2⟩)

/-- The path component `cls` is constant along paths of the cone. -/
theorem cls_eq_of_path (γ : C(I, ConeZero X)) (s : I) : cls (γ s) = cls (γ 0) := by
  have hloc : IsLocallyConstant (cls ∘ γ) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun s₀ => ?_
    rcases h : γ s₀ with p | c
    · have hO : IsOpen (γ ⁻¹' Set.range ConeZero.base) := isOpen_range_inl.preimage γ.continuous
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO s₀ ⟨p, h.symm⟩
      filter_upwards [Metric.ball_mem_nhds s₀ hε] with s hs
      have hmem : ∀ τ, γ (seg s₀ s τ) ∈ Set.range ConeZero.base := fun τ =>
        hball (lt_of_le_of_lt (dist_seg_le s₀ s τ) hs)
      have hcont : Continuous fun τ => (proj (γ (seg s₀ s τ))).1 :=
        continuous_fst.comp (continuousOn_proj.comp_continuous
          (γ.continuous.comp (seg s₀ s).continuous) hmem)
      have hj : Joined (proj (γ s₀)).1 (proj (γ s)).1 :=
        ⟨{ toFun := fun τ => (proj (γ (seg s₀ s τ))).1
           continuous_toFun := hcont
           source' := by simp
           target' := by simp }⟩
      have hs1 : γ s ∈ Set.range ConeZero.base := by simpa using hmem 1
      have hs0 : γ s₀ ∈ Set.range ConeZero.base := ⟨p, h.symm⟩
      change cls (γ s) = cls (γ s₀)
      rw [cls_eq_of_mem hs1, cls_eq_of_mem hs0]
      exact (Quotient.sound hj).symm
    · have hm : s₀ ∈ γ ⁻¹' {z | cls z = c ∧ 0 < ht z} := by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, h]; exact ⟨rfl, zero_lt_one⟩
      filter_upwards [((isOpen_top c le_rfl).preimage γ.continuous).mem_nhds hm] with s hs
      change cls (γ s) = cls (γ s₀)
      rw [hs.1, h]; rfl
  exact hloc.apply_eq_of_preconnectedSpace s 0

theorem cls_eq_of_joined {z z' : ConeZero X} (h : Joined z z') : cls z = cls z' := by
  obtain ⟨γ⟩ := h
  simpa using (cls_eq_of_path γ.toContinuousMap 1).symm

/-- The point of height `t` (clamped to `[0,1]`) over `x`. -/
noncomputable def mk (x : X) (t : ℝ) : ConeZero X :=
  if h : t < 1 then .base (x, ⟨max t 0, le_max_right _ _, max_lt h zero_lt_one⟩)
  else .apex (Quotient.mk'' x)

/-- Push a point up the cone to height at least `l`. -/
noncomputable def push : ConeZero X → ℝ → ConeZero X
  | .base p, l => mk p.1 (max p.2 l)
  | .apex c, _ => .apex c

theorem cls_push (z : ConeZero X) (l : ℝ) : cls (push z l) = cls z := by
  cases z with
  | base p => simp only [push, mk]; split <;> rfl
  | apex c => rfl

theorem ht_push (z : ConeZero X) (l : ℝ) : ht (push z l) = min (max (ht z) l) 1 := by
  cases z with
  | base p =>
    have h0 : (0 : ℝ) ≤ p.2 := p.2.2.1
    show ht (mk p.1 (max (p.2 : ℝ) l)) = min (max (p.2 : ℝ) l) 1
    unfold mk
    split_ifs with h
    · show max (max (p.2 : ℝ) l) 0 = min (max (p.2 : ℝ) l) 1
      rw [max_eq_left (le_max_of_le_left h0), min_eq_left h.le]
    · show (1 : ℝ) = min (max (p.2 : ℝ) l) 1
      rw [min_eq_right (not_lt.1 h)]
  | apex c => simp [push, ht]

theorem push_zero (z : ConeZero X) : push z 0 = z := by
  cases z with
  | base p =>
    have h0 : (0 : ℝ) ≤ p.2 := p.2.2.1
    simp only [push, mk, max_eq_left h0, dif_pos p.2.2.2]
  | apex c => rfl

theorem push_one (z : ConeZero X) : push z 1 = .apex (cls z) := by
  cases z with
  | base p => simp only [push, mk, dif_neg (not_lt.2 (le_max_right _ _))]; rfl
  | apex c => rfl

theorem push_inl_zero (x : X) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    push (.base (x, ⟨0, le_rfl, zero_lt_one⟩)) t = .base (x, ⟨t, h0, h1⟩) := by
  simp only [push, mk, max_eq_right h0, dif_pos h1, max_eq_left h0]

theorem push_mem_iff (z : ConeZero X) (l : ℝ) (W' : Set (X × ℝ)) :
    push z l ∈ ConeZero.base '' (Prod.map id Subtype.val ⁻¹' W') ↔
      z ∈ Set.range ConeZero.base ∧
        (((proj z).1, max ((proj z).2 : ℝ) l) ∈ W' ∧ max ((proj z).2 : ℝ) l < 1) := by
  cases z with
  | apex c =>
    simp only [push, Set.mem_image, Set.mem_range, reduceCtorEq, and_false, exists_false,
      false_and]
  | base p =>
    have h0 : (0 : ℝ) ≤ p.2 := p.2.2.1
    have hr : ConeZero.base p ∈ Set.range ConeZero.base := ⟨p, rfl⟩
    change mk p.1 (max (p.2 : ℝ) l) ∈ _ ↔ _ ∧ ((p.1, max (p.2 : ℝ) l) ∈ W' ∧ _)
    by_cases h : max (p.2 : ℝ) l < 1
    · rw [mk, dif_pos h]
      refine ⟨fun ⟨q, hq, hqe⟩ => ?_, fun hW => ⟨_, ?_, rfl⟩⟩
      · obtain rfl := ConeZero.base.inj hqe
        refine ⟨hr, ?_, h⟩
        simpa [max_eq_left (le_max_of_le_left h0)] using hq
      · simpa [max_eq_left (le_max_of_le_left h0)] using hW.2.1
    · rw [mk, dif_neg h]
      simp only [Set.mem_image, reduceCtorEq, and_false, exists_false, false_iff, not_and]
      exact fun _ _ h' => h h'

/-- Pushing a family of points of one component up the cone is continuous. -/
theorem continuous_push {Y : Type*} [TopologicalSpace Y] {g : Y → ConeZero X} (hg : Continuous g)
    {c₀ : ZerothHomotopy X} (hc : ∀ y, cls (g y) = c₀) {l : Y → ℝ} (hl : Continuous l) :
    Continuous fun y => push (g y) (l y) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro s (⟨W, hW, rfl⟩ | ⟨c, a, ha, rfl⟩)
  · obtain ⟨W', hW', rfl⟩ :=
      (IsInducing.id.prodMap IsInducing.subtypeVal).isOpen_iff.1 hW
    have hφ : ContinuousOn (fun y => ((proj (g y)).1, max ((proj (g y)).2 : ℝ) (l y)))
        (g ⁻¹' Set.range ConeZero.base) := by
      have hp := continuousOn_proj.comp hg.continuousOn
        (fun _ hy => hy : Set.MapsTo g (g ⁻¹' Set.range ConeZero.base) _)
      exact (continuous_fst.comp_continuousOn hp).prodMk (ContinuousOn.sup
        (continuous_subtype_val.comp_continuousOn (continuous_snd.comp_continuousOn hp))
          hl.continuousOn)
    convert hφ.isOpen_inter_preimage (isOpen_range_inl.preimage hg)
      (hW'.inter (isOpen_lt continuous_snd
        (continuous_const : Continuous fun _ : X × ℝ => (1 : ℝ)))) using 1
    ext y
    exact push_mem_iff _ _ _
  · by_cases hc' : c₀ = c
    · subst hc'
      convert isOpen_lt (continuous_const : Continuous fun _ : Y => a)
        (((continuous_ht.comp hg).max hl).min continuous_const) using 1
      ext y
      change cls (push (g y) (l y)) = c₀ ∧ a < ht (push (g y) (l y)) ↔ _
      rw [cls_push, ht_push, hc]
      exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
    · convert isOpen_empty using 1
      ext y
      change cls (push (g y) (l y)) = c ∧ a < ht (push (g y) (l y)) ↔ False
      rw [cls_push, hc]
      exact ⟨fun h => hc' h.1, False.elim⟩

end ConeZero

open ConeZero

/-- The map `π₀` induced by a continuous map. -/
def zerothMap {Y : Type w} [TopologicalSpace Y] (f : C(X, Y)) :
    ZerothHomotopy X → ZerothHomotopy Y :=
  Quotient.map' f fun _ _ h => h.map f.continuous

/-- The action of `P≤0` on a continuous map. -/
def ConeZero.map {Y : Type w} [TopologicalSpace Y] (f : C(X, Y)) : ConeZero X → ConeZero Y
  | .base p => .base (f p.1, p.2)
  | .apex c => .apex (zerothMap f c)

theorem ConeZero.continuous_map {Y : Type w} [TopologicalSpace Y] (f : C(X, Y)) :
    Continuous (ConeZero.map f) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro s (⟨W, hW, rfl⟩ | ⟨c, a, ha, rfl⟩)
  · convert isOpen_inl_image (hW.preimage (f.continuous.prodMap continuous_id)) using 1
    ext z
    cases z with
    | base p => simp [ConeZero.map, Prod.map]
    | apex c => simp [ConeZero.map]
  · convert isOpen_iUnion fun c' : {c' // zerothMap f c' = c} => isOpen_top c'.1 ha using 1
    ext z
    cases z with
    | base p =>
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun h => ⟨⟨Quotient.mk'' p.1, h.1⟩, rfl, h.2⟩,
        fun ⟨⟨_, h1⟩, h2, h3⟩ => ⟨by subst h2; exact h1, h3⟩⟩
    | apex c' =>
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun h => ⟨⟨c', h.1⟩, rfl, h.2⟩, fun ⟨⟨_, h1⟩, h2, h3⟩ => ⟨by subst h2; exact h1, h3⟩⟩

theorem ConeZero.continuous_base : Continuous fun x : X =>
    (ConeZero.base (x, ⟨0, le_rfl, zero_lt_one⟩) : ConeZero X) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro s (⟨W, hW, rfl⟩ | ⟨c, a, ha, rfl⟩)
  · convert hW.preimage (Continuous.prodMk_left (⟨0, le_rfl, zero_lt_one⟩ : Set.Ico (0 : ℝ) 1))
      using 1
    ext x; simp
  · convert isOpen_empty using 1
    ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, ht, Set.mem_empty_iff_false,
      iff_false, not_and]
    exact fun _ h => absurd ha (not_le.2 h)

end Cone

/-- The `0`-th Postnikov section `P≤0 : TopCat ⥤ TopCat`. -/
noncomputable def postnikovZeroFunctor : TopCat.{w} ⥤ TopCat.{w} where
  obj X := TopCat.of (ConeZero X)
  map f := TopCat.ofHom ⟨ConeZero.map f.hom, ConeZero.continuous_map f.hom⟩
  map_id X := by
    ext z
    cases z with
    | base p => rfl
    | apex c => induction c using Quotient.inductionOn; rfl
  map_comp f g := by
    ext z
    cases z with
    | base p => rfl
    | apex c => induction c using Quotient.inductionOn; rfl

/-- The unit `X → P≤0 X`, the inclusion of the base of the cone. -/
noncomputable def postnikovZeroUnit : 𝟭 TopCat.{w} ⟶ postnikovZeroFunctor where
  app X := TopCat.ofHom ⟨fun x => (ConeZero.base (x, ⟨0, le_rfl, zero_lt_one⟩) : ConeZero X),
    ConeZero.continuous_base⟩

section Cube

variable {N : Type*} [Fintype N] [Nonempty N]

/-- The distance of a point of the cube `I^N` to its boundary. -/
noncomputable def cubeDist (y : N → I) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => min (y i : ℝ) (1 - y i)

theorem cubeDist_le (y : N → I) (i : N) : cubeDist y ≤ min (y i : ℝ) (1 - y i) :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem cubeDist_nonneg (y : N → I) : 0 ≤ cubeDist y :=
  Finset.le_inf' _ _ fun i _ => le_min (y i).2.1 (by linarith [(y i).2.2])

theorem continuous_cubeDist : Continuous (cubeDist : (N → I) → ℝ) :=
  Continuous.finset_inf'_apply _ fun i _ =>
    (continuous_subtype_val.comp (continuous_apply i)).min
      (continuous_const.sub (continuous_subtype_val.comp (continuous_apply i)))

theorem cubeDist_boundary {y : N → I} (hy : y ∈ Cube.boundary N) : cubeDist y = 0 := by
  obtain ⟨i, hi | hi⟩ := hy
  · exact le_antisymm ((cubeDist_le y i).trans (by simp [hi])) (cubeDist_nonneg y)
  · exact le_antisymm ((cubeDist_le y i).trans (by simp [hi])) (cubeDist_nonneg y)

/-- The rescaling factor `max (1/2) (1 - 2 d)` of the squeeze map. -/
noncomputable def cubeScale (y : N → I) : ℝ := max (1 / 2) (1 - 2 * cubeDist y)

theorem cubeScale_pos (y : N → I) : 0 < cubeScale y := lt_max_of_lt_left (by norm_num)

/-- The coordinates of the homotopy from the identity of the cube to the map squeezing the collar
`d < 1/4` onto the boundary. -/
noncomputable def squeezeCoord (s : I) (y : N → I) (i : N) : ℝ :=
  (1 - s) * y i + s * (1 / 2 + (y i - 1 / 2) / cubeScale y)

theorem squeezeCoord_mem (s : I) (y : N → I) (i : N) : squeezeCoord s y i ∈ I := by
  have hd := cubeDist_le y i
  have hd1 := hd.trans (min_le_left _ _)
  have hd2 := hd.trans (min_le_right _ _)
  have hM : 1 - 2 * cubeDist y ≤ cubeScale y := le_max_right _ _
  have hMp := cubeScale_pos y
  have hw1 : ((y i : ℝ) - 1 / 2) / cubeScale y ≤ 1 / 2 := by
    rw [div_le_iff₀ hMp]; linarith
  have hw2 : -(1 / 2) ≤ ((y i : ℝ) - 1 / 2) / cubeScale y := by
    rw [le_div_iff₀ hMp]; linarith
  have h1 := mul_nonneg (sub_nonneg.2 s.2.2) (y i).2.1
  have h2 := mul_nonneg s.2.1 (by linarith : (0 : ℝ) ≤ 1 / 2 + ((y i : ℝ) - 1 / 2) / cubeScale y)
  have h3 := mul_nonneg (sub_nonneg.2 s.2.2) (sub_nonneg.2 (y i).2.2)
  have h4 := mul_nonneg s.2.1 (by linarith : (0 : ℝ) ≤ 1 / 2 - ((y i : ℝ) - 1 / 2) / cubeScale y)
  unfold squeezeCoord
  exact ⟨by linarith, by nlinarith⟩

/-- The squeeze homotopy of the cube. -/
noncomputable def squeeze (s : I) (y : N → I) : N → I := fun i =>
  ⟨squeezeCoord s y i, squeezeCoord_mem s y i⟩

theorem continuous_squeeze : Continuous fun q : I × (N → I) => squeeze q.1 q.2 := by
  refine continuous_pi fun i => Continuous.subtype_mk ?_ _
  have cs : Continuous fun q : I × (N → I) => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have cy : Continuous fun q : I × (N → I) => (q.2 i : ℝ) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  have cM : Continuous fun q : I × (N → I) => cubeScale q.2 :=
    continuous_const.max (continuous_const.sub
      (continuous_const.mul (continuous_cubeDist.comp continuous_snd)))
  exact ((continuous_const.sub cs).mul cy).add (cs.mul (continuous_const.add
    ((cy.sub continuous_const).div cM fun q => (cubeScale_pos q.2).ne')))

theorem squeeze_zero (y : N → I) : squeeze 0 y = y := by
  funext i; apply Subtype.ext; simp [squeeze, squeezeCoord]

theorem squeeze_boundary {y : N → I} (hy : y ∈ Cube.boundary N) (s : I) : squeeze s y = y := by
  have h : cubeScale y = 1 := by simp only [cubeScale, cubeDist_boundary hy]; norm_num
  funext i; apply Subtype.ext
  simp only [squeeze, squeezeCoord, h, div_one]
  ring

/-- The radial coordinate `min 1 (4 d)`: `0` on the boundary, `1` off the collar. -/
noncomputable def cubeRad (y : N → I) : ℝ := min 1 (4 * cubeDist y)

theorem continuous_cubeRad : Continuous (cubeRad : (N → I) → ℝ) :=
  continuous_const.min (continuous_const.mul continuous_cubeDist)

theorem cubeRad_boundary {y : N → I} (hy : y ∈ Cube.boundary N) : cubeRad y = 0 := by
  simp [cubeRad, cubeDist_boundary hy]

theorem squeeze_one_mem_boundary {y : N → I} (h : cubeRad y < 1) :
    squeeze 1 y ∈ Cube.boundary N := by
  have hd : cubeDist y < 1 / 4 := by
    rcases min_lt_iff.1 h with h | h
    · exact absurd h (lt_irrefl _)
    · linarith
  have hM : cubeScale y = 1 - 2 * cubeDist y := max_eq_right (by linarith)
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, cubeDist y = min (y i : ℝ) (1 - y i) :=
    Finset.exists_mem_eq_inf' _ _
  refine ⟨i, ?_⟩
  rcases min_choice (y i : ℝ) (1 - y i) with hm | hm <;> rw [hm] at hi
  · left
    apply Subtype.ext
    have hne : (1 : ℝ) - 2 * y i ≠ 0 := by rw [← hi]; linarith
    have hq : ((y i : ℝ) - 1 / 2) / (1 - 2 * y i) = -(1 / 2) := by rw [div_eq_iff hne]; ring
    change (1 - ((1 : I) : ℝ)) * y i + ((1 : I) : ℝ) * (1 / 2 + (y i - 1 / 2) / cubeScale y) = 0
    rw [hM, hi, hq]; norm_num
  · right
    apply Subtype.ext
    have hne : (1 : ℝ) - 2 * (1 - y i) ≠ 0 := by rw [← hi]; linarith
    have hq : ((y i : ℝ) - 1 / 2) / (1 - 2 * (1 - y i)) = 1 / 2 := by
      rw [div_eq_iff hne]; ring
    change (1 - ((1 : I) : ℝ)) * y i + ((1 : I) : ℝ) * (1 / 2 + (y i - 1 / 2) / cubeScale y) = 1
    rw [hM, hi, hq]; norm_num

end Cube

section Homotopy

variable {X : Type w} [TopologicalSpace X]

open ConeZero

theorem ConeZero.cls_const {Y : Type*} [TopologicalSpace Y] [PathConnectedSpace Y]
    (g : C(Y, ConeZero X)) (a b : Y) : cls (g a) = cls (g b) := by
  simpa using cls_eq_of_path (g.comp (PathConnectedSpace.somePath b a).toContinuousMap) 1

/-- Every higher homotopy group of the cone `P≤0 X` vanishes, at every basepoint: a generalized
loop is homotopic, relative to the boundary, to the loop which runs radially up to the cone
point. -/
theorem ConeZero.subsingleton_homotopyGroup {N : Type*} [Fintype N] [Nonempty N]
    (z₀ : ConeZero X) : Subsingleton (HomotopyGroup N (ConeZero X) z₀) := by
  let G : GenLoop N (ConeZero X) z₀ :=
    ⟨⟨fun y => push z₀ (cubeRad y), continuous_push continuous_const (fun _ => rfl)
      continuous_cubeRad⟩, fun y hy => by simp [cubeRad_boundary hy, push_zero]⟩
  have key : ∀ p : GenLoop N (ConeZero X) z₀, GenLoop.Homotopic p G := by
    intro p
    have hb : (0 : N → I) ∈ Cube.boundary N := ⟨Classical.arbitrary N, Or.inl rfl⟩
    have : PathConnectedSpace I := ⟨⟨0⟩, fun a b => ⟨seg a b⟩⟩
    have hcls : ∀ y, cls (p.1 y) = cls z₀ := fun y => by
      rw [cls_const p.1 y 0, p.2 0 hb]
    refine ⟨{ toFun := fun q => push (p.1 (squeeze q.1 q.2)) (q.1 * cubeRad q.2)
              continuous_toFun := continuous_push (p.1.continuous.comp continuous_squeeze)
                (fun q => hcls _) ((continuous_subtype_val.comp continuous_fst).mul
                  (continuous_cubeRad.comp continuous_snd))
              map_zero_left := fun y => by simp [squeeze_zero, push_zero]
              map_one_left := fun y => ?_
              prop' := fun t y hy => ?_ }⟩
    · change push (p.1 (squeeze 1 y)) ((1 : I) * cubeRad y) = push z₀ (cubeRad y)
      rw [Set.Icc.coe_one, one_mul]
      by_cases h : cubeRad y < 1
      · rw [p.2 _ (squeeze_one_mem_boundary h)]
      · have h1 : cubeRad y = 1 := le_antisymm (min_le_left _ _) (not_lt.1 h)
        rw [h1, push_one, push_one, hcls]
    · change push (p.1 (squeeze t y)) (t * cubeRad y) = p.1 y
      rw [squeeze_boundary hy, cubeRad_boundary hy, mul_zero, push_zero]
  exact ⟨fun a b => Quotient.inductionOn₂ a b fun p q =>
    Quotient.sound (ContinuousMap.HomotopicRel.trans (key p) (key q).symm)⟩

theorem ConeZero.joined_push (z : ConeZero X) (l : ℝ) : Joined z (push z l) :=
  ⟨{ toFun := fun τ => push z (τ * l)
     continuous_toFun := continuous_push continuous_const (fun _ => rfl)
       (continuous_subtype_val.mul continuous_const)
     source' := by simp [push_zero]
     target' := by simp }⟩

end Homotopy

/-- On `π₀`, the unit `X → P≤0 X` is a bijection. -/
theorem bijective_zerothMap_unit (X : TopCat.{w}) :
    Function.Bijective (zerothMap (postnikovZeroUnit.app X).hom) := by
  constructor
  · intro a b
    induction a, b using Quotient.inductionOn₂ with
    | h a b =>
      intro h
      exact ConeZero.cls_eq_of_joined (Quotient.exact h)
  · intro c
    induction c using Quotient.inductionOn with
    | h z =>
      cases z with
      | base p =>
        refine ⟨Quotient.mk'' p.1, Quotient.sound ?_⟩
        have := ConeZero.joined_push (.base (p.1, ⟨0, le_rfl, zero_lt_one⟩)) p.2
        rwa [ConeZero.push_inl_zero p.1 p.2.2.1 p.2.2.2] at this
      | apex c =>
        induction c using Quotient.inductionOn with
        | h x =>
          refine ⟨Quotient.mk'' x, Quotient.sound ?_⟩
          have := ConeZero.joined_push (.base (x, ⟨0, le_rfl, zero_lt_one⟩)) 1
          rwa [ConeZero.push_one] at this

/-- On `π₀`, the unit `X → P≤0 X` induces a bijection at every basepoint. -/
theorem bijective_induced_unit (X : TopCat.{w}) (x : X) :
    Function.Bijective (HomotopyGroup.induced (N := Fin 0) (postnikovZeroUnit.app X).hom x) := by
  let eX := homotopyGroupEquivZerothHomotopyOfIsEmpty (X := X) (Fin 0) x
  let eT := homotopyGroupEquivZerothHomotopyOfIsEmpty (Fin 0) ((postnikovZeroUnit.app X).hom x)
  have hfun : HomotopyGroup.induced (N := Fin 0) (postnikovZeroUnit.app X).hom x =
      eT.symm ∘ zerothMap (postnikovZeroUnit.app X).hom ∘ eX := by
    funext a
    apply eT.injective
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    exact Quotient.inductionOn a fun γ => rfl
  rw [hfun]
  exact eT.symm.bijective.comp ((bijective_zerothMap_unit X).comp eX.bijective)

/-- The `0`-th Postnikov localization `P≤0 : ≤ⁿPreStk → ≤ⁿPreStk≤0` on prestacks over any test
category `D`, applying the cone construction `P≤0` objectwise. -/
noncomputable def postnikovTruncationZero (D : Type u) [Category.{v} D] :
    _root_.AlgebraicGeometry.Prestack.PostnikovTruncation.{w} D 0 where
  functor := ObjectProperty.lift _
    ((Functor.whiskeringRight Dᵒᵖ TopCat.{w} TopCat.{w}).obj postnikovZeroFunctor)
    fun Y S m hm z => by
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      exact ConeZero.subsingleton_homotopyGroup (X := Y.obj S) z
  unit :=
    { app := fun Y => Functor.whiskerLeft Y postnikovZeroUnit
      naturality := by intro Y Y' α; ext S z; rfl }
  nonempty_of_obj Y S z := by
    change ConeZero (Y.obj S) at z
    cases z with
    | base p => exact ⟨p.1⟩
    | apex c => exact ⟨c.out⟩
  bijective_map Y S m hm y := by
    obtain rfl : m = 0 := Nat.le_zero.1 hm
    exact bijective_induced_unit (Y.obj S) y

/-- The units functor `M ↦ Mˣ` on monoids. -/
def unitsFunctor : MonCat.{u} ⥤ MonCat.{u} where
  obj M := MonCat.of Mˣ
  map f := MonCat.ofHom (Units.map f.hom)

/-- Every value of `MonCat.toCat ∘ unitsFunctor` is a groupoid (a group as a one-object
category). -/
theorem isGroupoid_toCat_units (M : MonCat.{u}) :
    IsGroupoid (MonCat.toCat.obj (unitsFunctor.obj M)) :=
  inferInstanceAs (IsGroupoid (SingleObj Mˣ))

/-- The functor `S ↦ B(Γ(S, 𝒪)ˣ)`: the one-object groupoid of trivial `𝔾ₘ`-torsors on `S`. -/
noncomputable def trivialGmTorsors : _root_.AlgebraicGeometry.AffineScheme.{0}ᵒᵖ ⥤ Cat.{0, 0} :=
  _root_.AlgebraicGeometry.AffineScheme.Γ ⋙ forget₂ CommRingCat CommMonCat ⋙
    forget₂ CommMonCat MonCat ⋙ unitsFunctor ⋙ MonCat.toCat

end AlgebraicGeometry.Prestack.PrepWitness

namespace AlgebraicGeometry

/-- The `0`-th Postnikov localization `P≤0` of prestacks of topological spaces on classical affine
schemes `⁰Sch^aff = clSch^aff`: objectwise, the cone `X × [0,1) ⊔ π₀(X)` over each path component
of `X`. It is not the identity: the unit `X → P≤0 X` kills every higher homotopy group (the circle
goes to a contractible cone) while keeping `π₀`.
Catalogue: ht-def-subcategory-of-k-truncated-n-truncated-prestacks-and-its-loc. -/
noncomputable def postnikovZeroAffine_prepWitness :
    Prestack.PostnikovTruncation.{0} AffineScheme.{0} 0 :=
  Prestack.PrepWitness.postnikovTruncationZero AffineScheme.{0}

/-- The ordinary classical prestack `pt / 𝔾ₘ` of trivial line bundles,
`S ↦ B(Γ(S, 𝒪)ˣ)`, whose values are one-object groupoids, not discrete in general
(`Spec ℚ` has the group `ℚˣ` of automorphisms).
Catalogue: ht-def-ordinary-classical-prestack. -/
noncomputable def classifyingPrestackGm_prepWitness : ClassicalPrestack.{0} where
  toPseudofunctor := Prestack.PrepWitness.trivialGmTorsors.toPseudofunctor'
  isGroupoid _ := Prestack.PrepWitness.isGroupoid_toCat_units _

namespace CoconnectiveExtension

/-- The right Kan extension, built by hand, of the restriction of a presheaf of types `Z` to the
full subcategory of `P`: at `d`, the families `x e w ∈ Z(e)`, for `e` in `P` and `w : e ⟶ d`,
compatible with the maps between objects of `P`. -/
def ranPresheaf {C : Type u} [SmallCategory C] (P : ObjectProperty C) (Z : Cᵒᵖ ⥤ Type u) :
    Cᵒᵖ ⥤ Type u where
  obj d := { x : ∀ e : P.FullSubcategory, (e.obj ⟶ d.unop) → Z.obj (op e.obj) //
    ∀ (e e' : P.FullSubcategory) (v : e'.obj ⟶ e.obj) (w : e.obj ⟶ d.unop),
      x e' (v ≫ w) = Z.map v.op (x e w) }
  map g := ↾fun x => ⟨fun e w => x.1 e (w ≫ g.unop), fun e e' v w => by
    simpa using x.2 e e' v (w ≫ g.unop)⟩
  map_id d := by
    ext x
    simp
  map_comp f g := by
    ext x
    simp

/-- `ranPresheaf` as a sheaf for the trivial topology. -/
def ranSheaf {C : Type u} [SmallCategory C] (P : ObjectProperty C)
    (Z : Sheaf (⊥ : GrothendieckTopology C) (Type u)) :
    Sheaf (⊥ : GrothendieckTopology C) (Type u) :=
  ⟨ranPresheaf P Z.obj, Presheaf.isSheaf_bot _⟩

/-- A map between the restrictions of `Y` and `Z` to the full subcategory of `P` extends to a map
from `Y` to `ranSheaf P Z`. -/
def toRan {C : Type u} [SmallCategory C] (P : ObjectProperty C)
    {Y Z : Sheaf (⊥ : GrothendieckTopology C) (Type u)}
    (g : P.ι.op ⋙ Y.obj ⟶ P.ι.op ⋙ Z.obj) : Y ⟶ ranSheaf P Z :=
  ObjectProperty.homMk
    { app := fun d => ↾fun y => ⟨fun e w => g.app (op e) (Y.obj.map w.op y), fun e e' v w => by
        have := NatTrans.naturality_apply g (ObjectProperty.homMk v : e' ⟶ e).op
          (Y.obj.map w.op y)
        simpa using this⟩
      naturality := fun d d' h => by
        ext y
        simp [ranSheaf, ranPresheaf] }

/-- For the trivial topology, two maps of restrictions to level `n + 1` that agree on level `n`
are equal, when the source is `n`-coconnective and level `n` lies inside level `n + 1`.
Catalogue: ht-def-n-coconnective-stack. -/
theorem restrict_ext_of_isCoconnectiveStack {C : Type u} [SmallCategory C]
    (coconn : ℕ → ObjectProperty C) {n : ℕ} (hmono : coconn n ≤ coconn (n + 1))
    {Y Z : Sheaf (⊥ : GrothendieckTopology C) (Type u)}
    (hY : IsCoconnectiveStack ⊥ coconn n Y)
    (g h : (coconn (n + 1)).ι.op ⋙ Y.obj ⟶ (coconn (n + 1)).ι.op ⋙ Z.obj)
    (hgh : ∀ (d : C) (hd : coconn n d),
      g.app (op ⟨d, hmono d hd⟩) = h.app (op ⟨d, hmono d hd⟩)) : g = h := by
  have key : toRan _ g = toRan _ h := (hY (ranSheaf _ Z)).1 (by
    ext X y
    refine Subtype.ext (funext fun e => funext fun w => ?_)
    change g.app (op e) (Y.obj.map w.op y) = h.app (op e) (Y.obj.map w.op y)
    have hg := NatTrans.naturality_apply g
      (ObjectProperty.homMk w : e ⟶ ⟨X.unop.obj, hmono _ X.unop.property⟩).op y
    have hh := NatTrans.naturality_apply h
      (ObjectProperty.homMk w : e ⟶ ⟨X.unop.obj, hmono _ X.unop.property⟩).op y
    simp only [Functor.comp_obj, Functor.op_obj, ObjectProperty.ι_obj, Functor.comp_map,
      Functor.op_map, ObjectProperty.ι_map, Quiver.Hom.unop_op,
      ObjectProperty.homMk_hom] at hg hh
    simp only [hg, hh, hgh _ X.unop.property])
  ext X y
  have := congrArg (fun φ => (φ.hom.app (op X.unop.obj) y).1 X.unop (𝟙 _)) key
  change g.app (op X.unop) (Y.obj.map (𝟙 X.unop.obj).op y) =
    h.app (op X.unop) (Y.obj.map (𝟙 X.unop.obj).op y) at this
  simpa using this

end CoconnectiveExtension

/-- A free family of levels on the point which is not a filtration: the point is `0`-coconnective
but not `1`-coconnective. -/
def badCoconn : ℕ → ObjectProperty (Discrete PUnit.{1}) := fun n _ => n = 0

/-- Since `coconn` is a free family, an `n`-coconnective stack need not be
`(n + 1)`-coconnective. With `coconn 0 = ⊤` and `coconn 1 = ⊥` on the point, the constant sheaf
`Bool` is `0`-coconnective (restriction along an equivalence) but not `1`-coconnective (its
identity and its swap have the same, empty, restriction).
Catalogue: ht-def-n-coconnective-stack. -/
theorem isCoconnectiveStack_badCoconn_regime :
    IsCoconnectiveStack (⊥ : GrothendieckTopology (Discrete PUnit.{1})) badCoconn 0
        boolSheafPoint ∧
      ¬ IsCoconnectiveStack (⊥ : GrothendieckTopology (Discrete PUnit.{1})) badCoconn 1
        boolSheafPoint := by
  refine ⟨isCoconnectiveStack_of_top _ _
    (funext fun _ => propext ⟨fun _ => trivial, fun _ => rfl⟩) _, fun h => ?_⟩
  obtain ⟨hI⟩ := (isCoconnectiveStack_iff_isInitial_of_eq_bot _ badCoconn (n := 1)
    (funext fun _ => propext ⟨fun h => Nat.one_ne_zero h, False.elim⟩) _).1 h
  let swap : boolSheafPoint ⟶ boolSheafPoint := ObjectProperty.homMk
    { app := fun _ => ↾(fun b : Bool => !b)
      naturality := by intros; rfl }
  have heq := hI.hom_ext (𝟙 boolSheafPoint) swap
  have := congrArg
    (fun φ : boolSheafPoint ⟶ boolSheafPoint => φ.hom.app (op ⟨PUnit.unit⟩) true) heq
  change true = false at this
  exact absurd this (by decide)

/-- The family `badCoconn` is not monotone: level `0` does not lie inside level `1`.
Catalogue: ht-def-n-coconnective-stack. -/
theorem not_badCoconn_zero_le_one : ¬ badCoconn 0 ≤ badCoconn 1 := fun h =>
  Nat.one_ne_zero (h ⟨PUnit.unit⟩ rfl)

/-- With monotonicity as a hypothesis (level `n` inside level `n + 1`), an `n`-coconnective stack
for the trivial topology on a small category is `(n + 1)`-coconnective. Without it the inclusion
fails (`isCoconnectiveStack_badCoconn_regime`).
Catalogue: ht-def-n-coconnective-stack. -/
theorem isCoconnectiveStack_succ_of_le {C : Type u} [SmallCategory C]
    (coconn : ℕ → ObjectProperty C) {n : ℕ} (hmono : coconn n ≤ coconn (n + 1))
    {Y : Sheaf (⊥ : GrothendieckTopology C) (Type u)}
    (hY : IsCoconnectiveStack ⊥ coconn n Y) : IsCoconnectiveStack ⊥ coconn (n + 1) Y := by
  intro Z
  constructor
  · intro f f' hff'
    apply (hY Z).1
    ext X y
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app hff' (op ⟨X.unop.obj, hmono _ X.unop.property⟩)) y
  · intro β
    let βn : (coconn n).ι.op ⋙ Y.obj ⟶ (coconn n).ι.op ⋙ Z.obj :=
      { app := fun X => β.app (op ⟨X.unop.obj, hmono _ X.unop.property⟩)
        naturality := fun X X' u =>
          β.naturality (ObjectProperty.homMk (P := coconn (n + 1))
            (X := ⟨X'.unop.obj, hmono _ X'.unop.property⟩)
            (Y := ⟨X.unop.obj, hmono _ X.unop.property⟩) u.unop.hom).op }
    obtain ⟨f, hf⟩ := (hY Z).2 βn
    exact ⟨f, CoconnectiveExtension.restrict_ext_of_isCoconnectiveStack coconn hmono hY _ β
      fun d hd => NatTrans.congr_app hf (op ⟨d, hd⟩)⟩

/-- A sound, non-degenerate case: on the site `ℕ` (a preorder, trivial topology) with the monotone
levels `coconn n = {i | i ≤ n}`, neither everything nor nothing, the representable of `0` is
`1`-coconnective, through the monotone inclusion from `0`-coconnective.
Catalogue: ht-def-n-coconnective-stack. -/
theorem isCoconnectiveStack_one_yoneda_zero_nat :
    IsCoconnectiveStack (⊥ : GrothendieckTopology ℕ) (fun n i => i ≤ n) 1
      (⟨yoneda.obj 0, Presheaf.isSheaf_bot _⟩ : Sheaf (⊥ : GrothendieckTopology ℕ) (Type)) := by
  have : (⊥ : GrothendieckTopology ℕ).Subcanonical :=
    .of_isSheaf_yoneda_obj _ fun _ => Presieve.isSheaf_bot
  exact isCoconnectiveStack_succ_of_le (fun n i => i ≤ n) (fun _ h => Nat.le_succ_of_le h)
    (isCoconnectiveStack_yoneda _ (fun n i => i ≤ n) 0 0 le_rfl)

end AlgebraicGeometry
