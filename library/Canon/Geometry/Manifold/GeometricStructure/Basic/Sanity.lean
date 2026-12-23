import Canon.Geometry.Manifold.GeometricStructure.Basic
import Canon.Geometry.GX.Structure
import Canon.Lemmas.FundamentalGroup.OuterAut
import Canon.Lemmas.Topology.CircleClass
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Tests for the outer automorphism group, the class of a homeomorphism and `(G, X)`-atlases

The first part tests `OuterMulAut`: the class of an automorphism is trivial exactly when the
automorphism is a conjugation, two automorphisms have the same class exactly when they differ
by a conjugation, every class is the class of an automorphism, the number of classes times the
index of the centre is the number of automorphisms, and for a commutative group the classes are
the automorphisms.  The infinite cyclic group has exactly two classes, those of the identity
and of the inversion; conjugation by a transposition of three letters is a nontrivial
automorphism with trivial class.

The second part tests `Homeomorph.toOuterMulAut`: it is the class of the automorphism
`[α] ↦ [γ · (f ∘ α) · γ⁻¹]` for any path `γ` from the base point `x` to `f x`, whatever the
choice of `γ`; it is multiplicative in the homeomorphism; it depends only on the homotopy class
of the homeomorphism.  On the circle, the inversion has a nontrivial class and every rotation
has the trivial class; on the torus, the class of the shear `(a, b) ↦ (a, ab)` is the class of
the automorphism `(k, l) ↦ (k, k + l)` of `ℤ × ℤ`, and its square is nontrivial.

The third part tests the action of `OuterMulAut π` on the set `Hom(π, G)/G` of conjugacy classes
of homomorphisms: composition with the inverse of an automorphism passes to exactly one map of
the outer classes, the outer classes are the automorphisms up to conjugations, this map is a
left action, and on the infinite cyclic group the class of the inversion moves the class of the
identity homomorphism.

The fourth part tests `GXStructure`.  A surjective local homeomorphism from the model `X` whose
fibres are permuted by `G` gives a structure whose charts are its local inverses; so the model
has one for every group, the circle has a translation structure of the line whose charts are
the local inverses of `t ↦ e^{it}` and whose changes of charts are translations by multiples of
`2π`, and the torus has a translation structure of the plane in the same way.  A local
homeomorphism into the model gives a structure, for every group, whose charts are its
restrictions, as for the line over the circle.  When `G` is trivial the charts of a structure
are the restrictions of one continuous map that is injective on every chart domain, so the circle
has no structure modelled on the line with trivial group; a space with an isolated point has no
structure modelled on the line at all; the identity and the doubling are not charts of one
translation structure of the line, but they are charts of one structure for the group of
dilations.  A structure remains one, with the same charts, when the group is enlarged.  Two
structures have a common structure containing both atlases exactly when each chart of the one is
compatible with each chart of the other.  The maximal atlases of `GX.Structure` give structures
with the same charts, and a structure whose charts have open images is an atlas in the sense of
`GX.IsAtlas` and lies in a `GX.Structure`.  Manifolds with boundary are allowed: the closed
half-line has a structure modelled on the line whose chart is the inclusion, with an image that
is not open.
-/

namespace OuterAutSanity

section Group

variable {H : Type*} [Group H]

/-- Conjugations have the trivial class. -/
theorem mk_conj (g : H) :
    (QuotientGroup.mk (MulAut.conj g) : OuterMulAut H) = (1 : OuterMulAut H) :=
  (QuotientGroup.eq_one_iff _).2 ⟨g, rfl⟩

/-- The class of an automorphism `σ` is trivial exactly when `σ` is the conjugation by some
element. -/
theorem mk_eq_one_iff (σ : MulAut H) :
    (QuotientGroup.mk σ : OuterMulAut H) = (1 : OuterMulAut H) ↔
      ∃ g : H, ∀ y : H, σ y = g * y * g⁻¹ := by
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, fun y => rfl⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, MulEquiv.ext fun y => (hg y).symm⟩

/-- Two automorphisms have the same class exactly when one is the other preceded by a
conjugation. -/
theorem mk_eq_mk_iff (σ τ : MulAut H) :
    @Eq (OuterMulAut H) (QuotientGroup.mk σ) (QuotientGroup.mk τ) ↔
      ∃ g : H, ∀ y : H, τ y = σ (g * y * g⁻¹) := by
  rw [QuotientGroup.eq]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, fun y => ?_⟩
    have := congrArg (fun ρ : MulAut H => σ (ρ y)) hg
    simpa using this.symm
  · rintro ⟨g, hg⟩
    refine ⟨g, MulEquiv.ext fun y => ?_⟩
    simp [hg y]

/-- Every outer class is the class of an automorphism, and the product of the classes of two
automorphisms is the class of their composite. -/
theorem exists_mk_eq_and_mk_mul :
    (∀ c : OuterMulAut H, ∃ σ : MulAut H, QuotientGroup.mk σ = c) ∧
      ∀ (σ τ : MulAut H) (y : H), (σ * τ) y = σ (τ y) ∧
        (QuotientGroup.mk σ * QuotientGroup.mk τ : OuterMulAut H) = QuotientGroup.mk (σ * τ) :=
  ⟨QuotientGroup.mk_surjective, fun _ _ _ => ⟨rfl, rfl⟩⟩

/-- The number of outer classes times the index of the centre is the number of automorphisms:
the inner automorphisms form a copy of the group modulo its centre. -/
theorem card_mul_card_quotient_center (H : Type*) [Group H] :
    Nat.card (OuterMulAut H) * Nat.card (H ⧸ Subgroup.center H) = Nat.card (MulAut H) := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAut.conj : H →* MulAut H).range
  have h2 : Nat.card (MulAut.conj : H →* MulAut H).range = Nat.card (H ⧸ Subgroup.center H) := by
    rw [← MulAut.ker_conj_eq_center]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange _).symm.toEquiv
  rw [h1, h2]

end Group

/-- For a commutative group, distinct automorphisms have distinct classes: the outer
automorphism group is the automorphism group. -/
theorem mk_bijective_of_comm {H : Type*} [CommGroup H] :
    @Function.Bijective (MulAut H) (OuterMulAut H) QuotientGroup.mk := by
  refine ⟨fun σ τ h => ?_, QuotientGroup.mk_surjective⟩
  obtain ⟨g, hg⟩ := (mk_eq_mk_iff σ τ).1 h
  exact MulEquiv.ext fun y => by rw [hg y, mul_comm g y, mul_inv_cancel_right]

/-- The inversion of the infinite cyclic group has a nontrivial class. -/
theorem mk_inv_int_ne_one :
    (QuotientGroup.mk (MulEquiv.inv (Multiplicative ℤ)) : OuterMulAut (Multiplicative ℤ)) ≠
      (1 : OuterMulAut (Multiplicative ℤ)) := by
  intro h
  obtain ⟨g, hg⟩ := (mk_eq_one_iff _).1 h
  have := hg (Multiplicative.ofAdd 1)
  rw [mul_comm g, mul_inv_cancel_right] at this
  exact absurd (congrArg Multiplicative.toAdd this) (by decide)

/-- Every outer class of the infinite cyclic group is the trivial one or the class of the
inversion. -/
theorem eq_one_or_eq_mk_inv_int (c : OuterMulAut (Multiplicative ℤ)) :
    c = 1 ∨ c = QuotientGroup.mk (MulEquiv.inv (Multiplicative ℤ)) := by
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective c
  have hσ : ∀ (τ : MulAut (Multiplicative ℤ)) (k : ℤ), τ (Multiplicative.ofAdd k) =
      Multiplicative.ofAdd (k * Multiplicative.toAdd (τ (Multiplicative.ofAdd 1))) := by
    intro τ k
    have h : Multiplicative.ofAdd k = (Multiplicative.ofAdd (1 : ℤ)) ^ k := by
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
    rw [h, map_zpow]
    apply Multiplicative.toAdd.injective
    rw [toAdd_zpow, smul_eq_mul]
    rfl
  set n : ℤ := Multiplicative.toAdd (σ (Multiplicative.ofAdd 1)) with hn
  set m : ℤ := Multiplicative.toAdd (σ⁻¹ (Multiplicative.ofAdd 1)) with hm
  have hmn : m * n = 1 := by
    have h := hσ σ m
    rw [← hn, hm, ofAdd_toAdd, MulAut.inv_apply, MulEquiv.apply_symm_apply] at h
    exact (Multiplicative.ofAdd.injective h).symm
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hmn with hm1 | hm1
  · left
    have hn1 : n = 1 := by rw [hm1, one_mul] at hmn; exact hmn
    have : σ = 1 := MulEquiv.ext fun y => by
      have h := hσ σ (Multiplicative.toAdd y)
      rw [← hn, hn1, mul_one] at h
      exact h
    rw [this]
    rfl
  · right
    have hn1 : n = -1 := by rw [hm1] at hmn; linarith
    congr 1
    refine MulEquiv.ext fun y => ?_
    have h := hσ σ (Multiplicative.toAdd y)
    rw [← hn, hn1, mul_neg_one] at h
    exact h

/-- The infinite cyclic group has exactly two outer classes. -/
theorem card_int : Nat.card (OuterMulAut (Multiplicative ℤ)) = 2 := by
  refine Nat.card_eq_two_iff.2 ⟨1, QuotientGroup.mk (MulEquiv.inv (Multiplicative ℤ)),
    fun h => mk_inv_int_ne_one h.symm, Set.eq_univ_of_forall fun c => ?_⟩
  rcases eq_one_or_eq_mk_inv_int c with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- Conjugation by a transposition of three letters is a nontrivial automorphism whose class
is trivial: passing to classes does identify automorphisms. -/
theorem conj_swap_ne_one_and_mk_eq_one :
    MulAut.conj (Equiv.swap (0 : Fin 3) 1) ≠ 1 ∧
      (QuotientGroup.mk (MulAut.conj (Equiv.swap (0 : Fin 3) 1)) :
        OuterMulAut (Equiv.Perm (Fin 3))) = (1 : OuterMulAut (Equiv.Perm (Fin 3))) :=
  ⟨Equiv.Perm.conj_swap_zero_one_ne_one, mk_conj _⟩

section Top

variable {M : Type*} [TopologicalSpace M]

/-- Every element of the fundamental group is the class of a loop. -/
theorem exists_mk_eq {x : M} (y : FundamentalGroup.Concat M x) :
    ∃ α : Path x x, FundamentalGroup.Concat.mk α = y := by
  obtain ⟨α, hα⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath y.unop)
  exact ⟨α, by rw [FundamentalGroup.Concat.mk, hα]; rfl⟩

/-- Loops with the same homotopy class define the same element of the fundamental group. -/
theorem mk_eq_mk {x : M} {α β : Path x x}
    (h : Path.Homotopic.Quotient.mk α = Path.Homotopic.Quotient.mk β) :
    FundamentalGroup.Concat.mk α = FundamentalGroup.Concat.mk β := by
  rw [FundamentalGroup.Concat.mk, h]
  rfl

/-- The automorphism attached to a homeomorphism `f` and a path `γ` from `f x` to `x` sends the
class of a loop `α` to the class of `γ⁻¹ · (f ∘ α) · γ`. -/
theorem mulAutFundamentalGroup_mk (f : M ≃ₜ M) {x : M} (γ : Path (f x) x) (α : Path x x) :
    f.mulAutFundamentalGroup γ (FundamentalGroup.Concat.mk α) =
      FundamentalGroup.Concat.mk (γ.symm.trans ((α.map f.continuous).trans γ)) := by
  change MulOpposite.op (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
    ((FundamentalGroupoid.map (f : C(M, M))).map
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α)))) = _
  unfold FundamentalGroup.fundamentalGroupMulEquivOfPath
  rfl

/-- The same automorphism in terms of Mathlib's induced map and change of base point. -/
theorem mulAutFundamentalGroup_apply (f : M ≃ₜ M) {x : M} (γ : Path (f x) x)
    (y : FundamentalGroup.Concat M x) :
    f.mulAutFundamentalGroup γ y = MulOpposite.op
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
        (FundamentalGroup.map (f : C(M, M)) x y.unop)) :=
  rfl

/-- Changing the path changes the automorphism by the conjugation by a loop. -/
theorem mulAutFundamentalGroup_eq_conj_mul (f : M ≃ₜ M) {x : M} (γ γ' : Path (f x) x) :
    f.mulAutFundamentalGroup γ' =
      MulAut.conj (FundamentalGroup.Concat.mk (γ'.symm.trans γ)) * f.mulAutFundamentalGroup γ := by
  refine MulEquiv.ext fun y => ?_
  obtain ⟨α, rfl⟩ := exists_mk_eq y
  rw [MulAut.mul_apply, MulAut.conj_apply, mulAutFundamentalGroup_mk, mulAutFundamentalGroup_mk,
    FundamentalGroup.Concat.inv_mk, FundamentalGroup.Concat.mk_mul_mk,
    FundamentalGroup.Concat.mk_mul_mk]
  refine mk_eq_mk ?_
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans_eq,
    Path.Homotopic.Quotient.symm_symm_eq, Path.Homotopic.Quotient.trans_symm_trans]

/-- The automorphism of a composite, for the composite path. -/
theorem mulAutFundamentalGroup_mul (f g : M ≃ₜ M) {x : M} (γ : Path (f x) x) (δ : Path (g x) x) :
    (f * g).mulAutFundamentalGroup ((δ.map f.continuous).trans γ) =
      f.mulAutFundamentalGroup γ * g.mulAutFundamentalGroup δ := by
  refine MulEquiv.ext fun y => ?_
  obtain ⟨α, rfl⟩ := exists_mk_eq y
  rw [MulAut.mul_apply, mulAutFundamentalGroup_mk g, mulAutFundamentalGroup_mk f]
  refine (mulAutFundamentalGroup_mk (f * g) ((δ.map f.continuous).trans γ) α).trans (mk_eq_mk ?_)
  change Path.Homotopic.Quotient.mk (((δ.map f.continuous).trans γ).symm.trans
    (((α.map g.continuous).map f.continuous).trans ((δ.map f.continuous).trans γ))) = _
  simp only [Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans_eq]

variable [PathConnectedSpace M]

/-- The class of a homeomorphism does not depend on the choice of the path: it is the class of
the automorphism attached to any path from `f x` to `x`. -/
theorem toOuterMulAut_eq_mk (x : M) (f : M ≃ₜ M) (γ : Path (f x) x) :
    f.toOuterMulAut x = QuotientGroup.mk (f.mulAutFundamentalGroup γ) := by
  rw [Homeomorph.toOuterMulAut, mulAutFundamentalGroup_eq_conj_mul f γ, QuotientGroup.mk_mul,
    mk_conj, one_mul]

/-- The class of a homeomorphism `f` is the class of any automorphism of the fundamental group
at `x` given on loops by `[α] ↦ [γ · (f ∘ α) · γ⁻¹]`, for any path `γ` from `x` to `f x`. -/
theorem toOuterMulAut_eq_mk_of_forall (x : M) (f : M ≃ₜ M) (γ : Path x (f x))
    (σ : MulAut (FundamentalGroup.Concat M x))
    (hσ : ∀ α : Path x x, σ (FundamentalGroup.Concat.mk α) =
      FundamentalGroup.Concat.mk (γ.trans ((α.map f.continuous).trans γ.symm))) :
    f.toOuterMulAut x = QuotientGroup.mk σ := by
  rw [toOuterMulAut_eq_mk x f γ.symm]
  congr 1
  refine MulEquiv.ext fun y => ?_
  obtain ⟨α, rfl⟩ := exists_mk_eq y
  rw [hσ, mulAutFundamentalGroup_mk, Path.symm_symm]

/-- The class of a composite of homeomorphisms is the product of the classes. -/
theorem toOuterMulAut_mul (x : M) (f g : M ≃ₜ M) :
    (f * g).toOuterMulAut x = f.toOuterMulAut x * g.toOuterMulAut x := by
  rw [toOuterMulAut_eq_mk x (f * g)
      (((PathConnectedSpace.somePath (g x) x).map f.continuous).trans
        (PathConnectedSpace.somePath (f x) x)),
    mulAutFundamentalGroup_mul]
  rfl

/-- The identity homeomorphism has the trivial class. -/
theorem toOuterMulAut_one (x : M) : (1 : M ≃ₜ M).toOuterMulAut x = 1 := by
  have h := toOuterMulAut_mul x 1 1
  rw [mul_one] at h
  exact mul_eq_left.1 h.symm

/-- Taking classes is a group homomorphism from the group of homeomorphisms to the outer
automorphism group. -/
theorem exists_monoidHom_eq_toOuterMulAut (x : M) :
    ∃ φ : (M ≃ₜ M) →* OuterMulAut (FundamentalGroup.Concat M x),
      ∀ f : M ≃ₜ M, φ f = f.toOuterMulAut x :=
  ⟨MonoidHom.mk' (Homeomorph.toOuterMulAut x) (toOuterMulAut_mul x), fun _ => rfl⟩

/-- Homotopic homeomorphisms have the same class. -/
theorem toOuterMulAut_eq_of_homotopic (x : M) (f g : M ≃ₜ M)
    (h : ContinuousMap.Homotopic (f : C(M, M)) (g : C(M, M))) :
    f.toOuterMulAut x = g.toOuterMulAut x := by
  obtain ⟨F⟩ := h
  have δ : Path (g x) x := PathConnectedSpace.somePath (g x) x
  rw [toOuterMulAut_eq_mk x g δ, toOuterMulAut_eq_mk x f ((F.evalAt x).trans δ)]
  congr 1
  refine MulEquiv.ext fun y => ?_
  rw [mulAutFundamentalGroup_apply, mulAutFundamentalGroup_apply,
    FundamentalGroup.map_eq_mulEquivOfPath_of_homotopy F x,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]

end Top

section Circle

/-- Under the isomorphism of the fundamental group of the circle with `ℤ`, the automorphism
attached to the inversion `z ↦ z⁻¹` is the negation, whatever the path. -/
theorem fundamentalGroupEquiv_mulAutFundamentalGroup_inv
    (γ : Path ((Homeomorph.inv Circle) 1) 1) (y : FundamentalGroup.Concat Circle 1) :
    Circle.fundamentalGroupEquiv 1 ((Homeomorph.inv Circle).mulAutFundamentalGroup γ y).unop =
      (Circle.fundamentalGroupEquiv 1 y.unop)⁻¹ :=
  Circle.fundamentalGroupEquiv_mulEquivOfPath_map_inv 1 γ y.unop

/-- The inversion of the circle has a nontrivial class. -/
theorem toOuterMulAut_inv_circle_ne_one : (Homeomorph.inv Circle).toOuterMulAut 1 ≠ 1 := by
  intro h
  obtain ⟨g, hg⟩ := (mk_eq_one_iff _).1 h
  have h1 := congrArg (fun y => Circle.fundamentalGroupEquiv 1 y.unop)
    (hg (MulOpposite.op ((Circle.fundamentalGroupEquiv 1).symm (Multiplicative.ofAdd 1))))
  rw [fundamentalGroupEquiv_mulAutFundamentalGroup_inv,
    MulOpposite.map_unop_conj_eq (Circle.fundamentalGroupEquiv 1), MulOpposite.unop_op,
    MulEquiv.apply_symm_apply] at h1
  exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

/-- Every rotation of the circle has the trivial class. -/
theorem toOuterMulAut_mulLeft_circle (w : Circle) : (Homeomorph.mulLeft w).toOuterMulAut 1 = 1 := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective w
  rw [← toOuterMulAut_one (1 : Circle)]
  refine (toOuterMulAut_eq_of_homotopic 1 1 (Homeomorph.mulLeft (Circle.exp a)) ⟨?_⟩).symm
  exact
    { toFun := fun p => Circle.exp ((p.1 : ℝ) * a) * p.2
      continuous_toFun := by fun_prop
      map_zero_left := fun z => by simp
      map_one_left := fun z => by simp }

end Circle

section Torus

/-- Under the isomorphism of the fundamental group of the torus with `ℤ × ℤ`, the automorphism
attached to the shear `(a, b) ↦ (a, ab)` is `(k, l) ↦ (k, k + l)`, whatever the path. -/
theorem torusEquiv_mulAutFundamentalGroup_shear
    (γ : Path ((Homeomorph.shearMulRight Circle) (1, 1)) (1, 1))
    (y : FundamentalGroup.Concat (Circle × Circle) (1, 1)) :
    FundamentalGroup.torusEquiv 1 1
        ((Homeomorph.shearMulRight Circle).mulAutFundamentalGroup γ y).unop =
      ((FundamentalGroup.torusEquiv 1 1 y.unop).1,
        (FundamentalGroup.torusEquiv 1 1 y.unop).1 * (FundamentalGroup.torusEquiv 1 1 y.unop).2) := by
  have h := FundamentalGroup.torusEquiv_mulEquivOfPath_map
    ((Homeomorph.shearMulRight Circle : Circle × Circle ≃ₜ Circle × Circle) :
      C(Circle × Circle, Circle × Circle)) 1 (fun a b => by simp) 1 1 γ y.unop
  rw [zpow_one] at h
  exact h

/-- The class of the shear of the torus is the class of any automorphism acting on `ℤ × ℤ` as
`(k, l) ↦ (k, k + l)`. -/
theorem toOuterMulAut_shear_eq_mk (σ : MulAut (FundamentalGroup.Concat (Circle × Circle) (1, 1)))
    (hσ : ∀ y : FundamentalGroup.Concat (Circle × Circle) (1, 1),
      FundamentalGroup.torusEquiv 1 1 (σ y).unop = ((FundamentalGroup.torusEquiv 1 1 y.unop).1,
        (FundamentalGroup.torusEquiv 1 1 y.unop).1 * (FundamentalGroup.torusEquiv 1 1 y.unop).2)) :
    (Homeomorph.shearMulRight Circle).toOuterMulAut (1, 1) = QuotientGroup.mk σ := by
  rw [Homeomorph.toOuterMulAut]
  congr 1
  refine MulEquiv.ext fun y => MulOpposite.unop_injective
    ((FundamentalGroup.torusEquiv 1 1).injective ?_)
  rw [hσ, torusEquiv_mulAutFundamentalGroup_shear]

/-- The class of the shear of the torus is not of order two: its square is nontrivial. -/
theorem toOuterMulAut_shear_mul_self_ne_one :
    (Homeomorph.shearMulRight Circle).toOuterMulAut (1, 1) *
      (Homeomorph.shearMulRight Circle).toOuterMulAut (1, 1) ≠ 1 := by
  intro h
  obtain ⟨g, hg⟩ := (mk_eq_one_iff _).1 h
  have h1 := congrArg (fun y => FundamentalGroup.torusEquiv 1 1 y.unop)
    (hg (MulOpposite.op ((FundamentalGroup.torusEquiv 1 1).symm (Multiplicative.ofAdd 1, 1))))
  rw [MulAut.mul_apply, torusEquiv_mulAutFundamentalGroup_shear,
    torusEquiv_mulAutFundamentalGroup_shear,
    MulOpposite.map_unop_conj_eq (FundamentalGroup.torusEquiv 1 1), MulOpposite.unop_op,
    MulEquiv.apply_symm_apply] at h1
  exact absurd (congrArg (fun p => Multiplicative.toAdd p.2) h1) (by decide)

end Torus

section Action

/-- Conjugacy of homomorphisms `π →* G`. Two homomorphisms `φ` and `ψ` are conjugate when
`ψ x = γ * φ x * γ⁻¹` for some `γ` in `G` and all `x`; the quotient is the set `Hom(π, G)/G`. -/
def homConj (π G : Type*) [Group π] [Group G] : Setoid (π →* G) where
  r φ ψ := ∃ γ : G, ∀ x, ψ x = γ * φ x * γ⁻¹
  iseqv :=
    ⟨fun φ => ⟨1, fun x => by rw [one_mul, inv_one, mul_one]⟩,
      fun ⟨γ, h⟩ => ⟨γ⁻¹, fun x => by rw [h x]; group⟩,
      fun ⟨γ, h⟩ ⟨δ, k⟩ => ⟨δ * γ, fun x => by rw [k x, h x]; group⟩⟩

/-- The action of the outer automorphism group on conjugacy classes of homomorphisms: the
automorphisms of `π` act on `Hom(π, G)/G` by `φ ↦ φ ∘ σ⁻¹`, the inner automorphisms fix every
class (`φ ∘ σ_y⁻¹` is the conjugate of `φ` by `φ(y)⁻¹`), and so exactly one map of `OuterMulAut π`
takes the class of `σ` and the class of `φ` to the class of `φ ∘ σ⁻¹`. -/
theorem existsUnique_outerMulAut_action (π G : Type*) [Group π] [Group G] :
    ∃! act : OuterMulAut π → Quotient (homConj π G) → Quotient (homConj π G),
      ∀ (σ : MulAut π) (φ : π →* G), act (QuotientGroup.mk σ) (Quotient.mk _ φ) =
        Quotient.mk _ (φ.comp (σ⁻¹ : MulAut π).toMonoidHom) := by
  let pre : MulAut π → Quotient (homConj π G) → Quotient (homConj π G) := fun σ =>
    Quotient.map (fun φ => φ.comp (σ⁻¹ : MulAut π).toMonoidHom) fun _ _ ⟨γ, h⟩ => ⟨γ, fun x => h _⟩
  have hpre : ∀ σ τ : MulAut π, (QuotientGroup.mk σ : OuterMulAut π) = QuotientGroup.mk τ →
      pre σ = pre τ := by
    intro σ τ h
    obtain ⟨y, hy⟩ := QuotientGroup.eq.1 h
    funext c
    induction c using Quotient.inductionOn with | _ φ => ?_
    refine Quotient.sound ⟨(φ y)⁻¹, fun x => ?_⟩
    have hτ : τ = σ * MulAut.conj y := by rw [hy]; group
    show φ (τ⁻¹ x) = (φ y)⁻¹ * φ (σ⁻¹ x) * ((φ y)⁻¹)⁻¹
    rw [hτ, mul_inv_rev, MulAut.mul_apply, MulAut.conj_inv_apply, map_mul, map_mul, map_inv,
      inv_inv]
  refine ⟨fun c => Quotient.liftOn' c pre fun σ τ h => hpre σ τ (Quotient.sound' h),
    fun σ φ => rfl, fun act' h' => ?_⟩
  funext c x
  induction c using QuotientGroup.induction_on with | _ σ => ?_
  induction x using Quotient.inductionOn with | _ φ => ?_
  exact h' σ φ

/-- The outer classes and their action, without reference to a chosen quotient map: there are a
surjection from the automorphisms of `π` onto `OuterMulAut π`, identifying two automorphisms
exactly when they differ by a conjugation, and a map of `OuterMulAut π` on `Hom(π, G)/G` that
takes the class of `σ` and the class of `φ` to the class of `φ ∘ σ⁻¹`. -/
theorem exists_outerMulAut_action (π G : Type*) [Group π] [Group G] :
    ∃ (proj : MulAut π → OuterMulAut π)
      (act : OuterMulAut π → Quotient (homConj π G) → Quotient (homConj π G)),
      Function.Surjective proj ∧
        (∀ σ τ : MulAut π, proj σ = proj τ ↔ ∃ y : π, τ = σ * MulAut.conj y) ∧
        ∀ (σ : MulAut π) (φ : π →* G), act (proj σ) (Quotient.mk _ φ) =
          Quotient.mk _ (φ.comp (σ⁻¹ : MulAut π).toMonoidHom) := by
  obtain ⟨act, hact, -⟩ := existsUnique_outerMulAut_action π G
  refine ⟨QuotientGroup.mk, act, QuotientGroup.mk_surjective, fun σ τ => ?_, hact⟩
  rw [QuotientGroup.eq]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, by rw [hy, mul_inv_cancel_left]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, by rw [inv_mul_cancel_left]⟩

/-- The map of `OuterMulAut π` on conjugacy classes of homomorphisms is a left action: the trivial
class fixes every class of homomorphisms, and a product acts as the composite. -/
theorem outerMulAut_action_one_mul {π G : Type*} [Group π] [Group G]
    (act : OuterMulAut π → Quotient (homConj π G) → Quotient (homConj π G))
    (h : ∀ (σ : MulAut π) (φ : π →* G), act (QuotientGroup.mk σ) (Quotient.mk _ φ) =
      Quotient.mk _ (φ.comp (σ⁻¹ : MulAut π).toMonoidHom)) :
    (∀ x, act 1 x = x) ∧ ∀ a b x, act (a * b) x = act a (act b x) := by
  refine ⟨fun x => ?_, fun a b x => ?_⟩
  · induction x using Quotient.inductionOn with | _ φ => ?_
    exact h 1 φ
  · induction a using QuotientGroup.induction_on with | _ σ => ?_
    induction b using QuotientGroup.induction_on with | _ τ => ?_
    induction x using Quotient.inductionOn with | _ φ => ?_
    rw [← QuotientGroup.mk_mul, h, h, h]
    rfl

/-- The action is not trivial: on the infinite cyclic group, the class of the inversion takes the
class of the identity homomorphism to the class of the inversion, which is another class. -/
theorem outerMulAut_action_inv_int
    (act : OuterMulAut (Multiplicative ℤ) →
      Quotient (homConj (Multiplicative ℤ) (Multiplicative ℤ)) →
        Quotient (homConj (Multiplicative ℤ) (Multiplicative ℤ)))
    (h : ∀ (σ : MulAut (Multiplicative ℤ)) (φ : Multiplicative ℤ →* Multiplicative ℤ),
      act (QuotientGroup.mk σ) (Quotient.mk _ φ) =
        Quotient.mk _ (φ.comp (σ⁻¹ : MulAut (Multiplicative ℤ)).toMonoidHom)) :
    act (QuotientGroup.mk (MulEquiv.inv (Multiplicative ℤ)))
        (Quotient.mk _ (MonoidHom.id (Multiplicative ℤ))) ≠
      Quotient.mk _ (MonoidHom.id (Multiplicative ℤ)) := by
  rw [h]
  intro hq
  obtain ⟨γ, hγ⟩ := Quotient.exact hq
  have h1 := hγ (Multiplicative.ofAdd 1)
  rw [mul_comm γ, mul_inv_cancel_right] at h1
  exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

end Action

end OuterAutSanity

namespace GXStructureSanity

open Topology Filter Set

/-- Manifolds developed from the model.  Let `p` be a surjective local homeomorphism from `X`
onto `M` whose fibres are permuted by `G`: two points with the same image are exchanged by an
element of `G` that acts continuously and commutes with `p`.  Then `M` has a `(G, X)`-structure
all of whose charts are local inverses of `p`, and every point of `X` is the value of such a
chart.  This covers the quotient of `X` by a group of homeomorphisms acting freely and properly
discontinuously. -/
theorem exists_atlas_of_isLocalHomeomorph {G X M : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [TopologicalSpace M] (p : X → M) (hp : IsLocalHomeomorph p)
    (hs : Function.Surjective p)
    (hG : ∀ x y, p x = p y →
      ∃ g : G, g • x = y ∧ Continuous (fun z : X => g • z) ∧ ∀ z, p (g • z) = p z) :
    ∃ S : GXStructure G X M, (∀ φ ∈ S.atlas, ∀ m ∈ φ.source, p (φ m) = m) ∧
      ∀ x : X, ∃ φ ∈ S.atlas, p x ∈ φ.source ∧ φ (p x) = x := by
  refine ⟨⟨{φ | ∃ e : OpenPartialHomeomorph X M, p = e ∧ φ = e.symm.toPartialHomeomorph}, ?_, ?_,
    ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨e, -, rfl⟩
    exact e.open_target
  · rintro _ ⟨e, -, rfl⟩
    exact (e.open_source.interior_eq.symm ▸ subset_closure : e.source ⊆ closure (interior e.source))
  · intro m
    obtain ⟨x, rfl⟩ := hs m
    obtain ⟨e, hx, he⟩ := hp x
    exact ⟨_, ⟨e, he, rfl⟩, by rw [he]; exact e.map_source hx⟩
  · rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ m ⟨hm₁, hm₂⟩
    have hm₁' : m ∈ e₁.target := hm₁
    have hm₂' : m ∈ e₂.target := hm₂
    have h₁ : p (e₁.symm m) = m := by rw [he₁]; exact e₁.right_inv hm₁'
    have h₂ : p (e₂.symm m) = m := by rw [he₂]; exact e₂.right_inv hm₂'
    obtain ⟨g, hg, hgc, hgp⟩ := hG _ _ (h₁.trans h₂.symm)
    refine ⟨g, ?_⟩
    have hc : ContinuousAt (fun m' => g • e₁.symm m') m :=
      hgc.continuousAt.comp (e₁.symm.continuousAt hm₁')
    have hev : ∀ᶠ m' in 𝓝 m, g • e₁.symm m' ∈ e₂.source :=
      hc.preimage_mem_nhds (e₂.open_source.mem_nhds (by rw [hg]; exact e₂.map_target hm₂'))
    filter_upwards [hev, e₁.open_target.mem_nhds hm₁'] with m' hm' hm''
    have h₃ : e₂ (g • e₁.symm m') = m' := by
      rw [← he₂, hgp, he₁]; exact e₁.right_inv hm''
    have h₄ := e₂.left_inv hm'
    rw [h₃] at h₄
    exact h₄
  · rintro _ ⟨e, he, rfl⟩ m hm
    rw [he]; exact e.right_inv hm
  · intro x
    obtain ⟨e, hx, he⟩ := hp x
    exact ⟨_, ⟨e, he, rfl⟩, by rw [he]; exact e.map_source hx, by rw [he]; exact e.left_inv hx⟩

/-- The model `X` is a `(G, X)`-manifold for every group `G` acting on it: it has a structure all
of whose charts are restrictions of the identity. -/
theorem exists_atlas_model (G X : Type*) [Group G] [MulAction G X] [TopologicalSpace X] :
    ∃ S : GXStructure G X X, ∀ φ ∈ S.atlas, ∀ x ∈ φ.source, φ x = x := by
  obtain ⟨S, hS, -⟩ := exists_atlas_of_isLocalHomeomorph (G := G) (id : X → X)
    (Homeomorph.refl X).isLocalHomeomorph Function.surjective_id
    (fun x y h => ⟨1, by simpa using h, by simpa using continuous_id', fun z => by simp⟩)
  exact ⟨S, hS⟩

/-- Spaces spread over the model.  A local homeomorphism `f` from `M` to `X` gives `M` a
`(G, X)`-structure, for every group `G` and so for the trivial group, all of whose charts are
restrictions of `f`.  This covers the covering spaces of `X`. -/
theorem exists_atlas_eq_of_isLocalHomeomorph {G X M : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [TopologicalSpace M] (f : M → X) (hf : IsLocalHomeomorph f) :
    ∃ S : GXStructure G X M, ∀ φ ∈ S.atlas, ∀ x ∈ φ.source, φ x = f x := by
  refine ⟨⟨{φ | ∃ e : OpenPartialHomeomorph M X, f = e ∧ φ = e.toPartialHomeomorph}, ?_, ?_,
    ?_, ?_⟩, ?_⟩
  · rintro _ ⟨e, -, rfl⟩
    exact e.open_source
  · rintro _ ⟨e, -, rfl⟩
    exact (e.open_target.interior_eq.symm ▸ subset_closure : e.target ⊆ closure (interior e.target))
  · intro x
    obtain ⟨e, hx, he⟩ := hf x
    exact ⟨_, ⟨e, he, rfl⟩, hx⟩
  · rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ x -
    refine ⟨1, Eventually.of_forall fun y => ?_⟩
    rw [one_smul]
    exact (congrFun he₂ y).symm.trans (congrFun he₁ y)
  · rintro _ ⟨e, he, rfl⟩ x -
    exact (congrFun he x).symm

/-- The line spread over the circle: for every group acting on the circle, the line has a
structure modelled on the circle whose charts are restrictions of `t ↦ e^{it}`. -/
theorem exists_atlas_real_circle (G : Type*) [Group G] [MulAction G Circle] :
    ∃ S : GXStructure G Circle ℝ, ∀ φ ∈ S.atlas, ∀ t ∈ φ.source, φ t = Circle.exp t :=
  exists_atlas_eq_of_isLocalHomeomorph Circle.exp isLocalHomeomorph_circleExp

/-- The Euclidean circle.  For the group of the translations of the line, the circle has a
structure modelled on the line whose charts are local inverses of `t ↦ e^{it}`, and every real
number `t` is the value at `e^{it}` of such a chart. -/
theorem exists_atlas_circle :
    ∃ S : GXStructure (Multiplicative ℝ) ℝ Circle,
      (∀ φ ∈ S.atlas, ∀ z ∈ φ.source, Circle.exp (φ z) = z) ∧
        ∀ t : ℝ, ∃ φ ∈ S.atlas, Circle.exp t ∈ φ.source ∧ φ (Circle.exp t) = t := by
  refine exists_atlas_of_isLocalHomeomorph (G := Multiplicative ℝ) Circle.exp
    isLocalHomeomorph_circleExp Circle.exp_surjective fun x y h => ?_
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  refine ⟨Multiplicative.ofAdd (y - x), ?_, ?_, fun z => ?_⟩
  · change y - x + x = y
    ring
  · change Continuous fun z : ℝ => y - x + z
    fun_prop
  · change Circle.exp (y - x + z) = Circle.exp z
    exact Circle.exp_eq_exp.2 ⟨-m, by rw [hm]; push_cast; ring⟩

/-- In a translation structure of the circle whose charts are local inverses of `t ↦ e^{it}`,
every change of charts is a translation by an integer multiple of `2π`. -/
theorem toAdd_transition_circle (S : GXStructure (Multiplicative ℝ) ℝ Circle)
    (hS : ∀ φ ∈ S.atlas, ∀ z ∈ φ.source, Circle.exp (φ z) = z)
    {φ ψ : PartialHomeomorph Circle ℝ} (hφ : φ ∈ S.atlas) (hψ : ψ ∈ S.atlas) {z : Circle}
    (hz : z ∈ φ.source ∩ ψ.source) {g : Multiplicative ℝ} (hg : ∀ᶠ y in 𝓝 z, ψ y = g • φ y) :
    ∃ n : ℤ, Multiplicative.toAdd g = n * (2 * Real.pi) := by
  have h : ψ z = Multiplicative.toAdd g + φ z := hg.self_of_nhds
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 ((hS ψ hψ z hz.2).trans (hS φ hφ z hz.1).symm)
  exact ⟨n, by linarith⟩

/-- A product of two local homeomorphisms is a local homeomorphism. -/
theorem isLocalHomeomorph_prodMap {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] {f : X → Y} {g : Z → W} (hf : IsLocalHomeomorph f)
    (hg : IsLocalHomeomorph g) : IsLocalHomeomorph (Prod.map f g) := by
  rintro ⟨x, z⟩
  obtain ⟨e₁, hx, rfl⟩ := hf x
  obtain ⟨e₂, hz, rfl⟩ := hg z
  exact ⟨e₁.prod e₂, ⟨hx, hz⟩, rfl⟩

/-- The flat torus.  For the group of the translations of the plane, the torus has a structure
modelled on the plane whose charts are local inverses of `(s, t) ↦ (e^{is}, e^{it})`, and every
point of the plane is the value of such a chart. -/
theorem exists_atlas_torus :
    ∃ S : GXStructure (Multiplicative (ℝ × ℝ)) (ℝ × ℝ) (Circle × Circle),
      (∀ φ ∈ S.atlas, ∀ z ∈ φ.source, Prod.map Circle.exp Circle.exp (φ z) = z) ∧
        ∀ t : ℝ × ℝ, ∃ φ ∈ S.atlas, Prod.map Circle.exp Circle.exp t ∈ φ.source ∧
          φ (Prod.map Circle.exp Circle.exp t) = t := by
  refine exists_atlas_of_isLocalHomeomorph (G := Multiplicative (ℝ × ℝ))
    (Prod.map Circle.exp Circle.exp)
    (isLocalHomeomorph_prodMap isLocalHomeomorph_circleExp isLocalHomeomorph_circleExp)
    (Circle.exp_surjective.prodMap Circle.exp_surjective) fun x y h => ?_
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
  refine ⟨Multiplicative.ofAdd (y - x), ?_, ?_, fun z => ?_⟩
  · change y - x + x = y
    exact sub_add_cancel y x
  · change Continuous fun z : ℝ × ℝ => y - x + z
    fun_prop
  · change Prod.map Circle.exp Circle.exp (y - x + z) = Prod.map Circle.exp Circle.exp z
    refine Prod.ext (Circle.exp_eq_exp.2 ⟨-m, ?_⟩) (Circle.exp_eq_exp.2 ⟨-n, ?_⟩)
    · change y.1 - x.1 + z.1 = z.1 + ((-m : ℤ) : ℝ) * (2 * Real.pi)
      rw [hm]; push_cast; ring
    · change y.2 - x.2 + z.2 = z.2 + ((-n : ℤ) : ℝ) * (2 * Real.pi)
      rw [hn]; push_cast; ring

/-- When the group is trivial, the charts of a structure are the restrictions of one map: there
is a continuous map from `M` to `X` that agrees with every chart on its domain, and it is
injective on the domain of every chart. -/
theorem exists_continuous_eq_chart {G X M : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    [TopologicalSpace M] [Subsingleton G] (S : GXStructure G X M) :
    ∃ D : M → X, Continuous D ∧ ∀ φ ∈ S.atlas, InjOn D φ.source ∧ ∀ x ∈ φ.source, D x = φ x := by
  choose c hc hxc using S.exists_mem_source
  have key : ∀ φ ∈ S.atlas, ∀ x ∈ φ.source, c x x = φ x := by
    intro φ hφ x hx
    obtain ⟨g, hg⟩ := S.transition φ hφ (c x) (hc x) x ⟨hx, hxc x⟩
    have h := hg.self_of_nhds
    rwa [Subsingleton.elim g 1, one_smul] at h
  refine ⟨fun x => c x x, continuous_iff_continuousAt.2 fun x => ?_, fun φ hφ => ⟨?_, key φ hφ⟩⟩
  · have h₁ : ContinuousAt (c x) x :=
      (c x).continuousOn.continuousAt ((S.isOpen_source _ (hc x)).mem_nhds (hxc x))
    refine h₁.congr ?_
    filter_upwards [(S.isOpen_source _ (hc x)).mem_nhds (hxc x)] with y hy
    exact (key _ (hc x) y hy).symm
  · intro x hx y hy hxy
    simp only [key φ hφ x hx, key φ hφ y hy] at hxy
    exact φ.injOn hx hy hxy

/-- The circle has no structure modelled on the line with trivial group: such a structure would
give a continuous real function on the circle that is injective near each point, and this
function would be strictly monotone near a point where it is greatest. -/
theorem isEmpty_circle_of_subsingleton (G : Type*) [Group G] [MulAction G ℝ] [Subsingleton G] :
    IsEmpty (GXStructure G ℝ Circle) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨D, hD, hS⟩ := exists_continuous_eq_chart S
  obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := Circle)) hD.continuousOn
  obtain ⟨φ, hφ, hzφ⟩ := S.exists_mem_source z₀
  obtain ⟨t₀, rfl⟩ := Circle.exp_surjective z₀
  have hU : Circle.exp ⁻¹' φ.source ∈ 𝓝 t₀ :=
    Circle.exp.continuous.continuousAt.preimage_mem_nhds ((S.isOpen_source φ hφ).mem_nhds hzφ)
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  set δ : ℝ := min (ε / 2) 1 with hδ
  have hδ0 : 0 < δ := lt_min (half_pos hε) one_pos
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hmem : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), Circle.exp t ∈ φ.source := by
    intro t ht
    refine hεU ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hinj : InjOn (fun t => D (Circle.exp t)) (Icc (t₀ - δ) (t₀ + δ)) := by
    intro s hs t ht hst
    have h := (hS φ hφ).1 (hmem s hs) (hmem t ht) hst
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have hπ : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hm0 : m = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h2 : |(m : ℝ) * (2 * Real.pi)| ≤ 2 := by
        rw [show (m : ℝ) * (2 * Real.pi) = s - t by linarith, abs_le]
        constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h2
      nlinarith
    rw [hm, hm0, Int.cast_zero, zero_mul, add_zero]
  have hcont : ContinuousOn (fun t => D (Circle.exp t)) (Icc (t₀ - δ) (t₀ + δ)) :=
    (hD.comp Circle.exp.continuous).continuousOn
  have ha : t₀ - δ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨le_rfl, by linarith⟩
  have hb : t₀ + δ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, le_rfl⟩
  have h0 : t₀ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  rcases hcont.strictMonoOn_of_injOn_Icc' (by linarith) hinj with h | h
  · exact absurd (h h0 hb (by linarith)) (not_lt.2 (hz₀ (mem_univ _)))
  · exact absurd (h ha h0 (by linarith)) (not_lt.2 (hz₀ (mem_univ _)))

/-- A space with a structure modelled on the line has no isolated point: the image of a chart
lies in the closure of its interior, and an open subset of the line is not a single point. -/
theorem not_isOpen_singleton {M : Type*} [TopologicalSpace M] {G : Type*} [Group G]
    [MulAction G ℝ] (S : GXStructure G ℝ M) (x : M) : ¬ IsOpen ({x} : Set M) := by
  intro hx
  obtain ⟨φ, hφ, hxφ⟩ := S.exists_mem_source x
  have hT := S.target_subset_closure_interior φ hφ (φ.map_source hxφ)
  have hpre : φ.target ∩ φ.symm ⁻¹' {x} = {φ x} := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨ht, h⟩
      rw [← h, φ.right_inv ht]
    · rintro rfl
      exact ⟨φ.map_source hxφ, φ.left_inv hxφ⟩
  obtain ⟨W, hW, hWT⟩ := (continuousOn_iff'.1 φ.symm.continuousOn) {x} hx
  have hWT' : W ∩ φ.target = {φ x} := by
    have : φ.symm ⁻¹' {x} ∩ φ.symm.source = W ∩ φ.symm.source := hWT
    rw [← hpre, inter_comm φ.target]
    exact this.symm
  have hxW : φ x ∈ W := by
    have : φ x ∈ W ∩ φ.target := by rw [hWT']; rfl
    exact this.1
  obtain ⟨t, htW, ht⟩ := mem_closure_iff.1 hT W hW hxW
  have hsub : W ∩ interior φ.target ⊆ {φ x} := by
    rw [← hWT']
    exact inter_subset_inter_right _ interior_subset
  have hopen : IsOpen (W ∩ interior φ.target) := hW.inter isOpen_interior
  have hne : (interior ({φ x} : Set ℝ)).Nonempty :=
    ⟨t, interior_maximal hsub hopen ⟨htW, ht⟩⟩
  rw [interior_singleton] at hne
  exact hne.ne_empty rfl

/-- A one-point space has no structure modelled on the line, whatever the group. -/
theorem isEmpty_unit_real (G : Type*) [Group G] [MulAction G ℝ] :
    IsEmpty (GXStructure G ℝ Unit) :=
  ⟨fun S => not_isOpen_singleton S () (by
    rw [show ({()} : Set Unit) = univ from eq_univ_of_forall fun x => rfl]
    exact isOpen_univ)⟩

/-- The identity and the doubling `x ↦ 2x` are not charts of one translation structure of the
line: the change of charts would be a translation near `0`. -/
theorem not_exists_atlas_refl_mulLeft :
    ¬ ∃ S : GXStructure (Multiplicative ℝ) ℝ ℝ,
      (Homeomorph.refl ℝ).toPartialHomeomorph ∈ S.atlas ∧
        (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).toPartialHomeomorph ∈ S.atlas := by
  rintro ⟨S, h₁, h₂⟩
  obtain ⟨g, hg⟩ := S.transition _ h₁ _ h₂ 0 ⟨mem_univ _, mem_univ _⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hg
  have h0 : (2 : ℝ) * 0 = Multiplicative.toAdd g + 0 := hball (by simpa using hε)
  have h1 : (2 : ℝ) * (ε / 2) = Multiplicative.toAdd g + ε / 2 :=
    hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; exact half_lt_self hε)
  linarith

/-- For the group of the dilations of the line, on the contrary, the identity and the doubling
are charts of one structure: the group decides which charts are compatible. -/
theorem exists_atlas_refl_mulLeft_units :
    ∃ S : GXStructure ℝˣ ℝ ℝ, (Homeomorph.refl ℝ).toPartialHomeomorph ∈ S.atlas ∧
      (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).toPartialHomeomorph ∈ S.atlas := by
  refine ⟨⟨{(Homeomorph.refl ℝ).toPartialHomeomorph,
    (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).toPartialHomeomorph}, ?_, ?_, ?_, ?_⟩,
    Or.inl rfl, Or.inr rfl⟩
  · rintro φ (rfl | rfl) <;> exact isOpen_univ
  · rintro φ (rfl | rfl) <;> simp
  · exact fun x => ⟨_, Or.inl rfl, mem_univ x⟩
  · rintro φ (rfl | rfl) ψ (rfl | rfl) x -
    · exact ⟨1, Eventually.of_forall fun y => (one_smul _ _).symm⟩
    · exact ⟨Units.mk0 2 two_ne_zero, Eventually.of_forall fun y => rfl⟩
    · refine ⟨(Units.mk0 (2 : ℝ) two_ne_zero)⁻¹, Eventually.of_forall fun y => ?_⟩
      change y = (2 : ℝ)⁻¹ * (2 * y)
      rw [inv_mul_cancel_left₀ two_ne_zero]
    · exact ⟨1, Eventually.of_forall fun y => (one_smul _ _).symm⟩

/-- Enlarging the group.  When every element of `G` acts on `X` as some element of `G'` does, the
atlas of a `(G, X)`-structure is the atlas of a `(G', X)`-structure. -/
theorem exists_atlas_eq_of_forall_exists_smul_eq {G G' X M : Type*} [Group G] [MulAction G X]
    [Group G'] [MulAction G' X] [TopologicalSpace X] [TopologicalSpace M]
    (h : ∀ g : G, ∃ g' : G', ∀ x : X, g' • x = g • x) (S : GXStructure G X M) :
    ∃ S' : GXStructure G' X M, S'.atlas = S.atlas := by
  refine ⟨⟨S.atlas, S.isOpen_source, S.target_subset_closure_interior, S.exists_mem_source,
    fun φ hφ ψ hψ x hx => ?_⟩, rfl⟩
  obtain ⟨g, hg⟩ := S.transition φ hφ ψ hψ x hx
  obtain ⟨g', hg'⟩ := h g
  exact ⟨g', hg.mono fun y hy => by rw [hy, hg']⟩

/-- In the setting of the source, an action by homeomorphisms and charts with open images, the
change of coordinates between two charts agrees near each point with the homeomorphism of `X`
given by one element of `G`, on an open set of `X`: it belongs to the pseudogroup that the group
generates. -/
theorem exists_isOpen_transition_eqOn_smul {G X M : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [TopologicalSpace M] [ContinuousConstSMul G X] (S : GXStructure G X M)
    {φ ψ : PartialHomeomorph M X} (hφ : φ ∈ S.atlas) (hψ : ψ ∈ S.atlas)
    (hopen : IsOpen φ.target) {x : M} (hx : x ∈ φ.source ∩ ψ.source) :
    ∃ (g : G) (U : Set X), IsOpen U ∧ φ x ∈ U ∧ U ⊆ φ.target ∧
      EqOn (fun y => ψ (φ.symm y)) (Homeomorph.smul g) U := by
  obtain ⟨g, hg⟩ := S.transition φ hφ ψ hψ x hx
  have hmem : φ x ∈ φ.target := φ.map_source hx.1
  have hc : ContinuousAt φ.symm (φ x) :=
    φ.symm.continuousOn.continuousAt (hopen.mem_nhds hmem)
  have hg' : ∀ᶠ z in 𝓝 (φ.symm (φ x)), ψ z = g • φ z := by rwa [φ.left_inv hx.1]
  have hev : ∀ᶠ y in 𝓝 (φ x), ψ (φ.symm y) = g • φ (φ.symm y) := hc.eventually hg'
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (hev.and (hopen.eventually_mem hmem))
  refine ⟨g, U, hUo, hxU, fun y hy => (hU y hy).2, fun y hy => ?_⟩
  have h := (hU y hy).1
  rw [φ.right_inv (hU y hy).2] at h
  exact h

/-- Two structures on `M` lie in a common structure, one whose atlas is the union of their
atlases, exactly when every chart of the first is compatible with every chart of the second. -/
theorem exists_atlas_eq_union_iff {G X M : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    [TopologicalSpace M] (S₁ S₂ : GXStructure G X M) :
    (∃ S : GXStructure G X M, S.atlas = S₁.atlas ∪ S₂.atlas) ↔
      ∀ φ ∈ S₁.atlas, ∀ ψ ∈ S₂.atlas, ∀ x ∈ φ.source ∩ ψ.source,
        ∃ g : G, ∀ᶠ y in 𝓝 x, ψ y = g • φ y := by
  constructor
  · rintro ⟨S, hS⟩ φ hφ ψ hψ x hx
    exact S.transition φ (hS ▸ Or.inl hφ) ψ (hS ▸ Or.inr hψ) x hx
  · intro h
    refine ⟨⟨S₁.atlas ∪ S₂.atlas, ?_, ?_, ?_, ?_⟩, rfl⟩
    · rintro φ (hφ | hφ)
      exacts [S₁.isOpen_source φ hφ, S₂.isOpen_source φ hφ]
    · rintro φ (hφ | hφ)
      exacts [S₁.target_subset_closure_interior φ hφ, S₂.target_subset_closure_interior φ hφ]
    · intro x
      obtain ⟨φ, hφ, hx⟩ := S₁.exists_mem_source x
      exact ⟨φ, Or.inl hφ, hx⟩
    · rintro φ (hφ | hφ) ψ (hψ | hψ) x hx
      · exact S₁.transition φ hφ ψ hψ x hx
      · exact h φ hφ ψ hψ x hx
      · obtain ⟨g, hg⟩ := h ψ hψ φ hφ x ⟨hx.2, hx.1⟩
        refine ⟨g⁻¹, ?_⟩
        filter_upwards [hg] with y hy
        rw [hy, inv_smul_smul]
      · exact S₂.transition φ hφ ψ hψ x hx

/-- The maximal atlas of a `GX.Structure` is the atlas of a `GXStructure` with the same charts. -/
theorem exists_atlas_eq_image {G X M : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    [TopologicalSpace M] (T : GX.Structure G X M) :
    ∃ S : GXStructure G X M, S.atlas = OpenPartialHomeomorph.toPartialHomeomorph '' T.atlas := by
  refine ⟨⟨OpenPartialHomeomorph.toPartialHomeomorph '' T.atlas, ?_, ?_, ?_, ?_⟩, rfl⟩
  · rintro _ ⟨e, -, rfl⟩
    exact e.open_source
  · rintro _ ⟨e, -, rfl⟩
    exact (e.open_target.interior_eq.symm ▸ subset_closure : e.target ⊆ closure (interior e.target))
  · intro x
    obtain ⟨e, he, hx⟩ := T.exists_mem_atlas x
    exact ⟨_, ⟨e, he, rfl⟩, hx⟩
  · rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ x hx
    exact T.compatible e₁ he₁ e₂ he₂ x hx

/-- When the images of its charts are open, a `GXStructure` is an atlas in the sense of the
source: its charts form a `(G, X)`-atlas as in `GX.IsAtlas`, and they all belong to one
`GX.Structure`. -/
theorem exists_structure_of_isOpen_target {G X M : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [TopologicalSpace M] (S : GXStructure G X M)
    (h : ∀ φ ∈ S.atlas, IsOpen φ.target) :
    GX.IsAtlas G {e : OpenPartialHomeomorph M X | e.toPartialHomeomorph ∈ S.atlas} ∧
      ∃ T : GX.Structure G X M, ∀ φ ∈ S.atlas, ∃ e ∈ T.atlas, e.toPartialHomeomorph = φ := by
  have hA : GX.IsAtlas G {e : OpenPartialHomeomorph M X | e.toPartialHomeomorph ∈ S.atlas} := by
    refine ⟨fun x => ?_, fun e₁ he₁ e₂ he₂ x hx => S.transition _ he₁ _ he₂ x hx⟩
    obtain ⟨φ, hφ, hx⟩ := S.exists_mem_source x
    exact ⟨⟨φ, S.isOpen_source φ hφ, h φ hφ⟩, hφ, hx⟩
  refine ⟨hA, GX.Structure.ofAtlas hA, fun φ hφ => ?_⟩
  refine ⟨⟨φ, S.isOpen_source φ hφ, h φ hφ⟩, fun ψ hψ x hx => ?_, rfl⟩
  exact S.transition _ hψ φ hφ x ⟨hx.2, hx.1⟩

/-- Manifolds with boundary are allowed.  The closed half-line has a structure modelled on the
line, for every group, whose only chart is the inclusion; the image of this chart is the closed
half-line, which is not open in the line. -/
theorem exists_atlas_not_isOpen_target (G : Type*) [Group G] [MulAction G ℝ] :
    ∃ S : GXStructure G ℝ (Ici (0 : ℝ)), ∃ φ ∈ S.atlas, ¬ IsOpen φ.target := by
  let φ : PartialHomeomorph (Ici (0 : ℝ)) ℝ :=
    { toFun := Subtype.val
      invFun := fun y => ⟨max y 0, le_max_right y 0⟩
      source := univ
      target := Ici 0
      map_source' := fun x _ => x.2
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun x _ => Subtype.ext (max_eq_left x.2)
      right_inv' := fun y hy => max_eq_left hy
      continuousOn_toFun := continuous_subtype_val.continuousOn
      continuousOn_invFun := (Continuous.subtype_mk (by fun_prop) _).continuousOn }
  refine ⟨⟨{φ}, ?_, ?_, ?_, ?_⟩, φ, rfl, ?_⟩
  · rintro _ rfl
    exact isOpen_univ
  · rintro _ rfl
    change Ici (0 : ℝ) ⊆ closure (interior (Ici 0))
    rw [interior_Ici, closure_Ioi]
  · exact fun x => ⟨φ, rfl, mem_univ _⟩
  · rintro _ rfl _ rfl x -
    exact ⟨1, Eventually.of_forall fun y => (one_smul G _).symm⟩
  · intro h
    have h' : IsOpen (Ici (0 : ℝ)) := h
    have := h'.interior_eq
    rw [interior_Ici] at this
    exact lt_irrefl (0 : ℝ) (this.symm ▸ (mem_Ici.2 le_rfl) : (0 : ℝ) ∈ Ioi 0)

end GXStructureSanity
