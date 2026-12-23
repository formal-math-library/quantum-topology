import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Group.AddChar
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite
import Canon.Lemmas.MetricGroup.MaximalIsotropic
import Canon.Lemmas.MetricGroup.Subquotient


universe u v

namespace QuadraticMap

variable {G : Type u} {M : Type v} [AddCommGroup G] [CommGroup M]

/-- A quadratic form on `G` with values in a commutative group `M`, written multiplicatively: a map
`q : G → M` with `q (-g) = q g` whose form `b (g, h) = q (g + h) / (q g * q h)` is multiplicative
in `g`. It is turned into a `ℤ`-quadratic map to `Additive M`, with the same values, whose polar
form is `b`.
See more: dgno-braided-fusion-i p.17 -/
def ofMul (q : G → M) (hneg : ∀ g, q (-g) = q g)
    (hb : ∀ g₁ g₂ h, q (g₁ + g₂ + h) / (q (g₁ + g₂) * q h) =
      q (g₁ + h) / (q g₁ * q h) * (q (g₂ + h) / (q g₂ * q h))) :
    QuadraticMap ℤ G (Additive M) :=
  have hr : ∀ g h₁ h₂, q (g + (h₁ + h₂)) / (q g * q (h₁ + h₂)) =
      q (g + h₁) / (q g * q h₁) * (q (g + h₂) / (q g * q h₂)) := fun g h₁ h₂ => by
    rw [add_comm g, add_comm g, add_comm g, mul_comm (q g), mul_comm (q g), mul_comm (q g)]
    exact hb h₁ h₂ g
  have h0 : q 0 = 1 := by
    have h := hb 0 0 0
    simp only [add_zero] at h
    have h1 := mul_left_cancel (h.symm.trans (mul_one _).symm)
    rw [div_eq_one] at h1
    exact (mul_left_cancel ((mul_one (q 0)).trans h1)).symm
  have hdiag : ∀ g, q (g + g) / (q g * q g) = q g * q g := fun g => by
    have h := hr g g (-g)
    simp only [add_neg_cancel, add_zero, h0, hneg, mul_one, div_self', one_div] at h
    exact mul_inv_eq_one.mp h.symm
  have hstep : ∀ g (n : ℕ), q (n • g + g) / (q (n • g) * q g) = (q g * q g) ^ n :=
      fun g n => by
    induction n with
    | zero => simp only [zero_nsmul, zero_add, h0, one_mul, div_self', pow_zero]
    | succ n ih => rw [succ_nsmul, hb, ih, hdiag, pow_succ]
  have hnat : ∀ g (n : ℕ), q (n • g) = q g ^ (n * n) := fun g n => by
    induction n with
    | zero => simp only [zero_nsmul, h0, mul_zero, pow_zero]
    | succ n ih =>
      rw [succ_nsmul, ← div_mul_cancel (q (n • g + g)) (q (n • g) * q g), hstep, ih,
        ← pow_two (q g), ← pow_mul (q g) 2 n, ← pow_succ (q g) (n * n), ← pow_add (q g)]
      congr 1
      ring
  have hz : ∀ (a : ℤ) g, q (a • g) = q g ^ (a * a) := fun a g => by
    obtain ⟨n, rfl | rfl⟩ : ∃ n : ℕ, a = n ∨ a = -n := ⟨a.natAbs, Int.natAbs_eq a⟩
    · rw [natCast_zsmul, hnat, ← Nat.cast_mul, zpow_natCast]
    · rw [neg_zsmul, hneg, natCast_zsmul, hnat, neg_mul_neg, ← Nat.cast_mul, zpow_natCast]
  { toFun := fun g => Additive.ofMul (q g)
    toFun_smul := fun a g => by
      show Additive.ofMul (q (a • g)) = (a * a) • Additive.ofMul (q g)
      rw [hz, ofMul_zpow]
    exists_companion' := ⟨(AddMonoidHom.mk' (fun g => (AddMonoidHom.mk'
        (fun h => Additive.ofMul (q (g + h) / (q g * q h))) fun h₁ h₂ =>
          congrArg Additive.ofMul (hr g h₁ h₂)).toIntLinearMap) fun g₁ g₂ => by
        ext h; exact congrArg Additive.ofMul (hb g₁ g₂ h)).toIntLinearMap,
      fun g h => congrArg Additive.ofMul (mul_div_cancel (q g * q h) (q (g + h))).symm⟩ }

/-- A quadratic form is non-degenerate when its polar form `b` has trivial kernel: the
homomorphism sending `g` to `b (g, ·)` is injective.
See more: dgno-braided-fusion-i p.17
Convention: non-degenerate means trivial kernel (only the identity pairs trivially with every element); on a finite group with values in the units of a field this is the same as an isomorphism onto the dual. -/
def PolarNondegenerate (Q : QuadraticMap ℤ G (Additive M)) : Prop :=
  Function.Injective Q.polarBilin

/-- The kernel of the polar form has two elements, and the form takes the value `-1 ≠ 1` at its
non-zero element. -/
def IsSlightlyDegenerate [HasDistribNeg M] (Q : QuadraticMap ℤ G (Additive M)) : Prop :=
  Nat.card (LinearMap.ker Q.polarBilin) = 2 ∧
    (∀ z ∈ LinearMap.ker Q.polarBilin, z ≠ 0 → Q z = Additive.ofMul (-1)) ∧ (-1 : M) ≠ 1

/-- The orthogonal complement `H^⊥` of a subgroup `H`: the elements `g` with `b (h, g) = 1` for all
`h ∈ H`, where `b` is the polar form of `Q`.
See more: dgno-braided-fusion-i p.64 -/
def orthogonal (Q : QuadraticMap ℤ G (Additive M)) (H : Submodule ℤ G) : Submodule ℤ G :=
  H.orthogonalBilin Q.polarBilin

/-- A subgroup is isotropic when the quadratic form (not only its polar form) is trivial on each of
its elements.
See more: dgno-braided-fusion-i p.64 -/
def IsIsotropicSubgroup (Q : QuadraticMap ℤ G (Additive M)) (H : Submodule ℤ G) : Prop :=
  ∀ x ∈ H, Q x = 0

/-- The quadratic form induced on `H^⊥ / H` by a form that is trivial on `H`: its value at the
class of `g ∈ H^⊥` is `Q g`.
See more: dgno-braided-fusion-i p.64 -/
noncomputable def subquotientForm (Q : QuadraticMap ℤ G (Additive M)) (H : Submodule ℤ G)
    (hH : ∀ x ∈ H, Q x = 0) : QuadraticMap ℤ
      (H.orthogonalBilin Q.polarBilin ⧸ H.comap (H.orthogonalBilin Q.polarBilin).subtype)
      (Additive M) :=
  (Q.comp (H.orthogonalBilin Q.polarBilin).subtype).lift _ fun _ hx => show _ ∧ _ from
    ⟨hH _ hx, LinearMap.ext fun y => Submodule.mem_orthogonalBilin_iff.mp y.2 _ hx⟩

/-- A Lagrangian subgroup: an isotropic subgroup equal to its orthogonal complement.
See more: dgno-braided-fusion-i p.64 -/
def IsLagrangian (Q : QuadraticMap ℤ G (Additive M)) (H : Submodule ℤ G) : Prop :=
  Q.IsIsotropicSubgroup H ∧ Q.orthogonal H = H

/-- A quadratic form is hyperbolic when it has a Lagrangian subgroup.
See more: dgno-braided-fusion-i p.65 -/
def IsHyperbolic (Q : QuadraticMap ℤ G (Additive M)) : Prop :=
  ∃ H, Q.IsLagrangian H

/-- The only isotropic subgroup stable under every isometry of the form is the trivial one. -/
def IsWeaklyAnisotropic (Q : QuadraticMap ℤ G (Additive M)) : Prop :=
  ∀ H : Submodule ℤ G, Q.IsIsotropicSubgroup H →
    (∀ φ : Q.IsometryEquiv Q, ∀ x ∈ H, φ x ∈ H) → H = ⊥

end QuadraticMap

/-- A pre-metric group with values in a commutative group `M`: a finite abelian group with a
quadratic form to `M`, the form being kept as a `ℤ`-quadratic map to `Additive M`. The source's
case is `M = kˣ` for an algebraically closed field `k` of characteristic zero.
See more: dgno-braided-fusion-i p.17
See more: dgno-braided-fusion-i p.18 -/
structure PreMetricGroup (M : Type v) [CommGroup M] where
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [finite : Finite carrier]
  form : QuadraticMap ℤ carrier (Additive M)

attribute [instance] PreMetricGroup.addCommGroup PreMetricGroup.finite

/-- A metric group: a pre-metric group whose polar form `b` induces a bijection from the group
onto its homomorphisms to `M`, by `g ↦ b (g, ·)`.
See more: dgno-braided-fusion-i p.17
See more: dgno-braided-fusion-i p.18 -/
structure MetricGroup (M : Type v) [CommGroup M] extends PreMetricGroup.{u} M where
  polarNondegenerate : Function.Bijective form.polarBilin

variable {M : Type v} [CommGroup M]

/-- The group `H^⊥ / H` is finite, as a quotient of a subgroup of a finite group. -/
theorem PreMetricGroup.finite_subquotient (G : PreMetricGroup.{u} M)
    (H : Submodule ℤ G.carrier) :
    Finite (H.orthogonalBilin G.form.polarBilin ⧸
      H.comap (H.orthogonalBilin G.form.polarBilin).subtype) :=
  Finite.of_surjective _ (Submodule.mkQ_surjective _)

/-- The pre-metric group `H^⊥ / H` with the induced form, for a subgroup `H` on which the form is
trivial. -/
noncomputable def PreMetricGroup.subquotient (G : PreMetricGroup.{u} M)
    (H : Submodule ℤ G.carrier) (hH : ∀ x ∈ H, G.form x = 0) : PreMetricGroup.{u} M where
  carrier := H.orthogonalBilin G.form.polarBilin ⧸
    H.comap (H.orthogonalBilin G.form.polarBilin).subtype
  finite := G.finite_subquotient H
  form := G.form.subquotientForm H hH

/-- `A` is an m-subquotient of `G`: it is isometric to `H^⊥ / H` with the induced form, for some
isotropic subgroup `H` of `G`.
See more: dgno-braided-fusion-i p.79 -/
def MetricGroup.IsMSubquotientOf (A G : MetricGroup.{u} M) : Prop :=
  ∃ H : Submodule ℤ G.carrier, ∃ hH : ∀ x ∈ H, G.form x = 0,
    Nonempty (A.form.IsometryEquiv (G.subquotient H hH).form)

/-- The anisotropic metric group of a metric group `G`: the quotient `H^⊥ / H` by a maximal
isotropic subgroup `H`, with the induced form, which is again non-degenerate.
See more: dgno-braided-fusion-i p.79
Convention: `H` is taken by choice; over the units of a field another maximal isotropic subgroup gives an isometric value. -/
noncomputable def MetricGroup.anisotropicSubquotient (G : MetricGroup.{u} M) :
    MetricGroup.{u} M :=
  let H : {H : Submodule ℤ G.carrier // Maximal (fun K : Submodule ℤ G.carrier =>
      ∀ x ∈ K, G.form x = 0) H} :=
    Classical.choice G.form.nonempty_maximal_isotropic
  { toPreMetricGroup := G.subquotient H.1 H.2.prop
    polarNondegenerate := MetricGroupLemmas.polarBilin_bijective_of_quotient G.form
      G.polarNondegenerate H.1 _ fun _ => rfl }

/-- `A` is an anisotropic metric group of `G`: it is isometric to `H^⊥ / H` with the induced form,
for some subgroup `H` that is maximal among the isotropic subgroups of `G`.
See more: dgno-braided-fusion-i p.79 -/
def MetricGroup.IsAnisotropicSubquotientOf (A G : MetricGroup.{u} M) : Prop :=
  ∃ H : Submodule ℤ G.carrier, ∃ hH : Maximal (fun K : Submodule ℤ G.carrier =>
      ∀ x ∈ K, G.form x = 0) H,
    Nonempty (A.form.IsometryEquiv (G.subquotient H hH.prop).form)

/-- The pairs `(h, a)` with `a ^ 2 = β (h, h)`, for a symmetric bicharacter `β` of `H`.
See more: standard textbooks -/
@[ext]
structure SquareRootExtension {H : Type u} [AddCommGroup H] {k : Type v} [Field k]
    (β : AddChar H (AddChar H kˣ)) (hβ : ∀ x y, β x y = β y x) where
  base : H
  root : kˣ
  root_sq : root ^ 2 = β base base

namespace SquareRootExtension

variable {H : Type u} [AddCommGroup H] {k : Type v} [Field k] {β : AddChar H (AddChar H kˣ)}
  {hβ : ∀ x y, β x y = β y x}

instance : Add (SquareRootExtension β hβ) where
  add x y := ⟨x.base + y.base, x.root * y.root * β x.base y.base, by
    rw [mul_pow, mul_pow, x.root_sq, y.root_sq, AddChar.map_add_eq_mul β, AddChar.mul_apply,
      AddChar.map_add_eq_mul (β x.base), AddChar.map_add_eq_mul (β y.base), hβ y.base x.base]
    apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel⟩

instance : Zero (SquareRootExtension β hβ) :=
  ⟨⟨0, 1, by rw [one_pow, AddChar.map_zero_eq_one]⟩⟩

instance : Neg (SquareRootExtension β hβ) where
  neg x := ⟨-x.base, x.root, by
    rw [x.root_sq, AddChar.map_neg_eq_inv (β (-x.base)), hβ (-x.base) x.base,
      AddChar.map_neg_eq_inv (β x.base), inv_inv]⟩

instance : AddCommGroup (SquareRootExtension β hβ) where
  add_assoc x y z := SquareRootExtension.ext (add_assoc x.base y.base z.base) (by
    show x.root * y.root * β x.base y.base * z.root * β (x.base + y.base) z.base =
      x.root * (y.root * z.root * β y.base z.base) * β x.base (y.base + z.base)
    rw [AddChar.map_add_eq_mul β, AddChar.mul_apply, AddChar.map_add_eq_mul (β x.base)]
    apply Additive.ofMul.injective; simp only [ofMul_mul]; abel)
  zero_add x := SquareRootExtension.ext (zero_add x.base) (by
    show 1 * x.root * β 0 x.base = x.root
    rw [AddChar.map_zero_eq_one, AddChar.one_apply, one_mul, mul_one])
  add_zero x := SquareRootExtension.ext (add_zero x.base) (by
    show x.root * 1 * β x.base 0 = x.root
    rw [AddChar.map_zero_eq_one, mul_one, mul_one])
  neg_add_cancel x := SquareRootExtension.ext (neg_add_cancel x.base) (by
    show x.root * x.root * β (-x.base) x.base = 1
    rw [hβ (-x.base) x.base, AddChar.map_neg_eq_inv (β x.base), ← sq, x.root_sq,
      mul_inv_cancel])
  add_comm x y := SquareRootExtension.ext (add_comm x.base y.base) (by
    show x.root * y.root * β x.base y.base = y.root * x.root * β y.base x.base
    rw [hβ x.base y.base, mul_comm x.root])
  nsmul := nsmulRec
  zsmul := zsmulRec

instance [Finite H] : Finite (SquareRootExtension β hβ) := by
  classical
  have := Fintype.ofFinite H
  refine Finite.of_injective (β := H × (Finset.univ.biUnion fun h : H =>
      Polynomial.nthRootsFinset 2 ((β h h : kˣ) : k))) (fun x => (x.base, ⟨x.root,
      Finset.mem_biUnion.2 ⟨x.base, Finset.mem_univ _, (Polynomial.mem_nthRootsFinset two_pos _).2
        (by rw [← Units.val_pow_eq_pow_val, x.root_sq])⟩⟩)) fun x y hxy => ?_
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at hxy
  exact SquareRootExtension.ext hxy.1 (Units.ext hxy.2)

end SquareRootExtension

/-- The pre-metric group on the pairs `(h, a)` with `a ^ 2 = β (h, h)`: the sum of `(h₁, a₁)` and
`(h₂, a₂)` is `(h₁ + h₂, a₁ a₂ β (h₁, h₂))`, and the form is `(h, a) ↦ a`. -/
def PreMetricGroup.squareRootExtension (H : Type u) [AddCommGroup H] [Finite H] {k : Type v}
    [Field k] (β : AddChar H (AddChar H kˣ)) (hβ : ∀ x y, β x y = β y x) :
    PreMetricGroup.{max u v} kˣ where
  carrier := SquareRootExtension β hβ
  form := QuadraticMap.ofMul SquareRootExtension.root (fun _ => rfl) fun x y z => by
    show x.root * y.root * β x.base y.base * z.root * β (x.base + y.base) z.base /
        (x.root * y.root * β x.base y.base * z.root) =
      x.root * z.root * β x.base z.base / (x.root * z.root) *
        (y.root * z.root * β y.base z.base / (y.root * z.root))
    rw [AddChar.map_add_eq_mul β, AddChar.mul_apply]
    apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_div]; abel
