import Canon.AlgebraicGeometry.DModule.TwistedLineBundle
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Algebra.RingQuot
import Mathlib.Data.Finset.Order
import Mathlib.LinearAlgebra.TensorAlgebra.Basic
import Mathlib.Tactic.Module

noncomputable section

universe u

namespace Algebra

section OrderFiltration

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]

/-- The order filtration `D_X^0 ⊆ D_X^1 ⊆ ⋯` of `D_X = Γ(X, D_X)` on `X = Spec A`: `D_X^i` is the
additive subgroup of the differential operators of order `≤ i` (Grothendieck's `diffOpOrderLT`
at `i + 1`); `D_X^0` is `O_X` acting by multiplication.
This is the filtration D_{≤i} of the differential operators of a single commutative k-algebra A,
the affine case X = Spec A; the filtration of the sheaf D_X on a variety by D_X^i is
not declared; the library has no sheaf D_X on a scheme.
See more: Bernstein, *Algebraic theory of D-modules*, §8, unnumbered.
Catalogue: rt-con-order-filtration-ring-differential-operators. -/
def diffOpOrderFiltration (i : ℕ) : AddSubgroup (diffOp k A) :=
  (diffOpOrderLT (AlgHom.id k A) (i + 1)).toAddSubgroup.comap
    (diffOp k A).val.toRingHom.toAddMonoidHom

/-- The order filtration is a ring filtration of `D_X`, with `F_lt i` the operators of order
`< i` (`F_lt 0 = 0`), so that `gr D_X` can be formed.
See more: Bernstein, *Algebraic theory of D-modules*, §8, unnumbered.
Catalogue: rt-con-order-filtration-ring-differential-operators. -/
instance isRingFiltration_diffOpOrderFiltration : IsRingFiltration (diffOpOrderFiltration k A)
    (fun i => (diffOpOrderLT (AlgHom.id k A) i).toAddSubgroup.comap
      (diffOp k A).val.toRingHom.toAddMonoidHom) := by
  have hmono : Monotone (diffOpOrderLT (AlgHom.id k A)) :=
    monotone_nat_of_le_succ fun n => by
      induction n with
      | zero =>
        intro P hP
        rw [diffOpOrderLT_zero, Submodule.mem_bot] at hP
        rw [hP]; exact zero_mem _
      | succ n ih => exact fun P hP b => ih (hP b)
  have hc (P Q : Module.End k A) (c : A) : diffOpCommutator (AlgHom.id k A) (P * Q) c =
      P * diffOpCommutator (AlgHom.id k A) Q c + diffOpCommutator (AlgHom.id k A) P c * Q :=
    LinearMap.ext fun x => by
      simp only [diffOpCommutator, AlgHom.coe_id, id_eq, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.mulLeft_apply, LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply,
        map_sub]
      abel
  have hmul (m : ℕ) : ∀ (n : ℕ) (P Q : Module.End k A),
      P ∈ diffOpOrderLT (AlgHom.id k A) (m + 1) → Q ∈ diffOpOrderLT (AlgHom.id k A) (n + 1) →
        P * Q ∈ diffOpOrderLT (AlgHom.id k A) (m + n + 1) := by
    induction m with
    | zero =>
      intro n
      induction n with
      | zero =>
        intro P Q hP hQ
        simp only [mem_diffOpOrderLT_succ, diffOpOrderLT_zero, Submodule.mem_bot] at hP hQ ⊢
        intro c
        rw [hc, hQ, hP, mul_zero, zero_mul, add_zero]
      | succ n ihn =>
        intro P Q hP hQ c
        rw [mem_diffOpOrderLT_succ, diffOpOrderLT_zero] at hP
        rw [hc, (Submodule.mem_bot _).1 (hP c), zero_mul, add_zero]
        exact ihn P _ hP ((mem_diffOpOrderLT_succ _ _ _).1 hQ c)
    | succ m ihm =>
      intro n
      induction n with
      | zero =>
        intro P Q hP hQ c
        rw [mem_diffOpOrderLT_succ, diffOpOrderLT_zero] at hQ
        rw [hc, (Submodule.mem_bot _).1 (hQ c), mul_zero, zero_add]
        exact ihm 0 _ Q ((mem_diffOpOrderLT_succ _ _ _).1 hP c) hQ
      | succ n ihn =>
        intro P Q hP hQ c
        have h2 := ihm (n + 1) _ Q ((mem_diffOpOrderLT_succ _ _ _).1 hP c) hQ
        rw [show m + (n + 1) + 1 = m + 1 + (n + 1) by omega] at h2
        rw [hc]
        exact add_mem (ihn P _ hP ((mem_diffOpOrderLT_succ _ _ _).1 hQ c)) h2
  exact
    { mono := fun i j h _ hP => hmono (by omega : i + 1 ≤ j + 1) hP
      is_le := fun {i j} h _ hP => hmono (by omega : i + 1 ≤ j) hP
      is_sup := fun B j hB => by
        rcases j with _ | j
        · intro P hP
          have h0 : P = 0 := Subtype.ext ((Submodule.mem_bot A).1 hP)
          rw [h0]
          exact zero_mem B
        · exact hB j j.lt_succ_self
      one_mem := show (1 : Module.End k A) ∈ diffOpOrderLT (AlgHom.id k A) (0 + 1) from
        (mem_diffOpOrderLT_succ _ _ _).2 fun b => by
          rw [diffOpOrderLT_zero, Submodule.mem_bot]
          refine LinearMap.ext fun x => ?_
          simp only [diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp,
            Function.comp_apply, LinearMap.mulLeft_apply, Module.End.one_apply, AlgHom.coe_id,
            id_eq, sub_self, LinearMap.zero_apply]
      mul_mem := fun {i j} _ _ ha hb => hmul i j _ _ ha hb }

end OrderFiltration

section DiffOpRing

variable {R A : Type*} {Λ : Type u} [CommRing R] [CommRing A] [Algebra R A] [Ring Λ] [Algebra R Λ]

namespace DiffOpRing

variable (L : DiffOpRing R A Λ)

/-- `Λ` is almost polynomial (for `X` flat over `S`): `Λ_0 = O_X`, `Gr_1(Λ)` is locally free and
`Gr(Λ)` is the symmetric algebra on `Gr_1(Λ)`; that is, `Λ`'s own `ι` and filtration carry the
symbols `σ_n : Λ_n → Sym^n(M)` of an `AlmostPolynomial` structure, `M ≅ Gr_1(Λ)` f.g.
projective.
See more: Simpson, *Moduli of representations of the fundamental group I*, p. 36, where the
definition is stated in the text.
Catalogue: rt-def-almost-polynomial-sheaf-rings-differential-operators. -/
def IsAlmostPolynomial [Module.Flat R A] : Prop :=
  ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module A M) (_ : Module.Projective A M)
    (_ : Module.Finite A M) (P : AlmostPolynomial R A Λ M),
      P.ι = L.ι ∧ ∀ i, P.F i = (L.F i).toAddSubgroup

/-- `E` is a `Λ`-module: a left `Λ`-module which is coherent (finitely generated) as an
`O_X`-module through `ι`, i.e. finitely many `y` generate `E` under `e ↦ ι(a) e` and addition.
See more: Simpson, *Moduli of representations of the fundamental group I*, §2, unnumbered
(⸢Lambda-modules⸣).
Catalogue: rt-def-lambda-module. -/
def IsLambdaModule (E : Type*) [AddCommGroup E] [Module Λ E] : Prop :=
  ∃ s : Finset E, AddSubgroup.closure {z | ∃ (a : A) (y : E), y ∈ s ∧ z = L.ι a • y} = ⊤

end DiffOpRing

end DiffOpRing

end Algebra

namespace Module

variable (k A L : Type*) [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup L] [Module A L]
  [Module k L] [IsScalarTower k A L]

/-- The Atiyah algebra `D_{≤1}(L)` of `L` on `X = Spec A`: the `k`-linear `P : L → L` whose
commutator with each `a ∈ O_X` is multiplication by some `c ∈ O_X` (first order, scalar symbol);
an `O_X`-module containing `O_X`. For `L` faithful the scalar `c` is unique and `P ↦ (a ↦ c)` is
the anchor `atiyahAlgebraAnchor`, onto `Θ_X` for `L` invertible on `X` smooth (a characterisation,
not part of the definition). For `L` invertible these are all the operators of order `≤ 1`.
Affine model over X = Spec A; it is D_{≤1}(L) only for L invertible; the sheaf D_{≤1}(L^{⊗k}) on
Bun_G° and its extension of the tangent sheaf by the structure sheaf are not declared, because
the library has no sheaf carrier for them.
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, §6.3, p. 69-70,
prose, unnumbered.
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
def atiyahAlgebra : Submodule A (Module.End k L) where
  carrier := {P | ∀ a : A, ∃ c : A, ∀ x, P (a • x) - a • P x = c • x}
  add_mem' {P Q} hP hQ a := by
    obtain ⟨c, hc⟩ := hP a
    obtain ⟨d, hd⟩ := hQ a
    exact ⟨c + d, fun x => by
      simp only [LinearMap.add_apply, smul_add, add_smul, ← hc, ← hd]; abel⟩
  zero_mem' a := ⟨0, fun x => by
    simp only [LinearMap.zero_apply, smul_zero, sub_self, zero_smul]⟩
  smul_mem' b P hP a := by
    obtain ⟨c, hc⟩ := hP a
    exact ⟨b * c, fun x => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_comm a b, ← smul_sub, hc, mul_smul]⟩

/-- The `c`-twisted Atiyah algebra `D_{≤1}(L^{⊗c})` for `c ∈ k`, not necessarily integral: the
pushout of the extension `O_X → D_{≤1}(L)` (`b ↦ b` acting on `L`) along `O_X → O_X`, `b ↦ c b`,
that is `(O_X × D_{≤1}(L)) / {(c b, -b) | b ∈ O_X}`, an `O_X`-module. For `c = 1` it is
`D_{≤1}(L)`; for `c = 0` it is `O_X × D_{≤1}(L) / O_X` (for `L` invertible on `X` smooth the split
`O_X ⊕ Θ_X`, the Atiyah algebra of the trivial bundle). Its Lie algebroid bracket is
`atiyahAlgebraTwistBracket`.
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, §6.3, p. 69-70,
prose, unnumbered.
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
abbrev AtiyahAlgebraTwist (c : k) :=
  (A × atiyahAlgebra k A L) ⧸ LinearMap.range (LinearMap.prod (c • LinearMap.id)
    (-LinearMap.toSpanSingleton A (atiyahAlgebra k A L)
      ⟨1, fun _ => ⟨0, fun x => by simp only [Module.End.one_apply, sub_self, zero_smul]⟩⟩))

variable [FaithfulSMul A L]

/-- The anchor `D_{≤1}(L) → Θ_X` of the Atiyah algebra, for `L` faithful over `O_X`: `P` goes to
the derivation `σ_P` of `O_X` with `[P, a] = σ_P(a)` acting on `L`, the scalar `c` of
`atiyahAlgebra` (unique because `L` is faithful). It is `O_X`-linear and kills `O_X`.
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, §6.3, p. 69-70,
prose, unnumbered.
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
def atiyahAlgebraAnchor : atiyahAlgebra k A L →ₗ[A] Derivation k A A :=
  have spec (P : atiyahAlgebra k A L) (a : A) (x : L) : (P : Module.End k L) (a • x) -
      a • (P : Module.End k L) x = Classical.choose (P.2 a) • x := Classical.choose_spec (P.2 a) x
  have uniq (P : atiyahAlgebra k A L) (a c : A)
      (h : ∀ x, (P : Module.End k L) (a • x) - a • (P : Module.End k L) x = c • x) :
      Classical.choose (P.2 a) = c :=
    eq_of_smul_eq_smul fun x => (spec P a x).symm.trans (h x)
  { toFun := fun P => Derivation.mk'
      { toFun := fun a => Classical.choose (P.2 a)
        map_add' := fun a b => uniq P _ _ fun x => by
          rw [add_smul, map_add, add_smul, add_smul, ← spec, ← spec]; abel
        map_smul' := fun t a => uniq P _ _ fun x => by
          rw [RingHom.id_apply, smul_assoc, LinearMap.map_smul, smul_assoc, smul_assoc, ← smul_sub,
            spec] }
      fun a b => uniq P _ _ fun x => by
        have h1 := spec P a (b • x)
        have h2 := spec P b x
        rw [sub_eq_iff_eq_add'] at h1 h2
        simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_smul, h1, h2, smul_add, smul_eq_mul,
          add_smul]
        module
    map_add' := fun P Q => Derivation.ext fun a => (uniq (P + Q) _ _ fun x => by
      simp only [Submodule.coe_add, LinearMap.add_apply, Derivation.add_apply, Derivation.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk, add_smul, ← spec, smul_add]; abel)
    map_smul' := fun b P => Derivation.ext fun a => (uniq (b • P) _ _ fun x => by
      simp only [SetLike.val_smul, LinearMap.smul_apply, RingHom.id_apply, Derivation.smul_apply,
        Derivation.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, mul_smul, ← spec,
        smul_sub, smul_comm a b]) }

/-- The Lie algebroid bracket of the `c`-twisted Atiyah algebra `D_{≤1}(L^{⊗c})`, for `L` faithful:
`[(a, P), (b, Q)] = (σ_P b - σ_Q a, [P, Q])` on `O_X × D_{≤1}(L)`, with `σ` the anchor
`atiyahAlgebraAnchor` and `[P, Q] = P Q - Q P`. It respects the relation `(c b, -b)`, since
`[(c b, -b), (a, P)] = (-c σ_P b, σ_P b)` is again of that form, so it descends to the pushout
`AtiyahAlgebraTwist k A L c`; the anchor of the twist is `(a, P) ↦ σ_P`.
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, §6.3, p. 69-70,
prose, unnumbered.
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
def atiyahAlgebraTwistBracket (c : k) :
    AtiyahAlgebraTwist k A L c →ₗ[k] AtiyahAlgebraTwist k A L c →ₗ[k] AtiyahAlgebraTwist k A L c :=
  have lie_mem {P Q : Module.End k L} (hP : P ∈ atiyahAlgebra k A L)
      (hQ : Q ∈ atiyahAlgebra k A L) : P * Q - Q * P ∈ atiyahAlgebra k A L := fun a => by
    obtain ⟨p, hp⟩ := hP a
    obtain ⟨q, hq⟩ := hQ a
    obtain ⟨p', hp'⟩ := hP q
    obtain ⟨q', hq'⟩ := hQ p
    refine ⟨p' - q', fun x => ?_⟩
    have eP := fun y => sub_eq_iff_eq_add'.1 (hp y)
    have eQ := fun y => sub_eq_iff_eq_add'.1 (hq y)
    have eP' := fun y => sub_eq_iff_eq_add'.1 (hp' y)
    have eQ' := fun y => sub_eq_iff_eq_add'.1 (hq' y)
    simp only [LinearMap.sub_apply, Module.End.mul_apply]
    rw [eQ x, eP x, map_add, map_add, eP (Q x), eP' x, eQ (P x), eQ' x]
    module
  have spec (P : atiyahAlgebra k A L) (a : A) (x : L) : (P : Module.End k L) (a • x) -
      a • (P : Module.End k L) x = atiyahAlgebraAnchor k A L P a • x :=
    Classical.choose_spec (P.2 a) x
  let one : atiyahAlgebra k A L :=
    ⟨1, fun _ => ⟨0, fun x => by simp only [Module.End.one_apply, sub_self, zero_smul]⟩⟩
  have hone : atiyahAlgebraAnchor k A L one = 0 := Derivation.ext fun a =>
    eq_of_smul_eq_smul fun x => by
      rw [← spec, Derivation.zero_apply, zero_smul]
      exact sub_self _
  let p := LinearMap.range (LinearMap.prod (c • LinearMap.id)
    (-LinearMap.toSpanSingleton A (atiyahAlgebra k A L) one))
  let B : (A × atiyahAlgebra k A L) →ₗ[k] (A × atiyahAlgebra k A L) →ₗ[k]
      A × atiyahAlgebra k A L :=
    LinearMap.mk₂ k (fun x y => (atiyahAlgebraAnchor k A L x.2 y.1 -
      atiyahAlgebraAnchor k A L y.2 x.1, ⟨x.2 * y.2 - y.2 * x.2, lie_mem x.2.2 y.2.2⟩))
      (fun x₁ x₂ y => Prod.ext
        (by simp only [Prod.fst_add, Prod.snd_add, map_add, Derivation.add_apply]; abel)
        (Subtype.ext (by simp only [Prod.snd_add, Submodule.coe_add, add_mul, mul_add]; abel)))
      (fun t x y => Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd,
          LinearMap.map_smul_of_tower, Derivation.smul_apply, Derivation.map_smul, smul_sub])
        (Subtype.ext (by simp only [Prod.smul_snd, Submodule.coe_smul_of_tower, smul_mul_assoc,
          mul_smul_comm, smul_sub])))
      (fun x y₁ y₂ => Prod.ext
        (by simp only [Prod.fst_add, Prod.snd_add, map_add, Derivation.add_apply]; abel)
        (Subtype.ext (by simp only [Prod.snd_add, Submodule.coe_add, add_mul, mul_add]; abel)))
      (fun t x y => Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd,
          LinearMap.map_smul_of_tower, Derivation.smul_apply, Derivation.map_smul, smul_sub])
        (Subtype.ext (by simp only [Prod.smul_snd, Submodule.coe_smul_of_tower, smul_mul_assoc,
          mul_smul_comm, smul_sub])))
  have hB (x y) : B x y = -B y x :=
    Prod.ext (by simp only [LinearMap.mk₂_apply, Prod.neg_mk, neg_sub, B])
      (Subtype.ext (by
        simp only [LinearMap.mk₂_apply, Prod.neg_mk, neg_sub, NegMemClass.coe_neg, B]))
  have hF (x) (hx : x ∈ p) (y) : p.mkQ (B x y) = 0 := by
    obtain ⟨b, rfl⟩ := hx
    refine (Submodule.Quotient.mk_eq_zero p).2 ⟨-atiyahAlgebraAnchor k A L y.2 b, Prod.ext ?_ ?_⟩
    · simp only [LinearMap.prod_apply, LinearMap.coe_smul, LinearMap.id_coe, LinearMap.coe_neg,
        Function.prod_apply, Pi.smul_apply, id_eq, Pi.neg_apply,
        LinearMap.toSpanSingleton_apply, neg_neg, LinearMap.mk₂_apply, map_neg, map_smul,
        hone, smul_zero, neg_zero, Derivation.coe_zero, Pi.zero_apply, Derivation.map_smul,
        zero_sub, NegMemClass.coe_neg, SetLike.val_smul, neg_mul, mul_neg, sub_neg_eq_add, B,
        Prod.neg_mk]
    · refine Subtype.ext (LinearMap.ext fun x => ?_)
      have := spec y.2 b x
      simp only [LinearMap.prod_apply, LinearMap.coe_smul, LinearMap.id_coe, LinearMap.coe_neg,
        Function.prod_apply, Pi.smul_apply, id_eq, Pi.neg_apply,
        LinearMap.toSpanSingleton_apply, neg_neg, SetLike.val_smul, LinearMap.smul_apply,
        End.one_apply, LinearMap.mk₂_apply, map_neg, map_smul, Derivation.coe_neg,
        Derivation.coe_smul, smul_eq_mul, Derivation.map_smul, NegMemClass.coe_neg, neg_mul,
        smul_one_mul, mul_neg, sub_neg_eq_add, LinearMap.add_apply, LinearMap.neg_apply,
        End.mul_apply, one, B, Prod.neg_mk] at this ⊢
      rw [← this]; abel
  let F1 := (p.restrictScalars k).liftQ (B.compr₂ (p.mkQ.restrictScalars k))
    (fun x hx => LinearMap.ext (hF x hx))
  let F2 := (p.restrictScalars k).liftQ F1.flip (fun y hy => LinearMap.ext fun q =>
    Submodule.Quotient.induction_on _ q fun x => by
      change p.mkQ (B x y) = 0
      rw [hB, map_neg, hF y hy, neg_zero])
  let e := (Submodule.Quotient.restrictScalarsEquiv k p).symm.toLinearMap
  F2.flip.compl₁₂ e e

/-- The sheaf of twisted differential operators `D(L^{⊗c})` for any `c ∈ k`, not necessarily
integral, for `L` faithful. It is presented as a quotient of the tensor algebra on the twisted
Atiyah algebra `D_{≤1}(L^{⊗c}) = AtiyahAlgebraTwist k A L c`: the tensor algebra modulo
`ξ η - η ξ - [ξ, η]` (Mathlib's presentation of `UniversalEnvelopingAlgebra`, with the bracket
`atiyahAlgebraTwistBracket`), modulo the identification of its unit `1_U` with `1 ∈ O_X` (the
class of `(1, 0)`), and modulo the Lie algebroid relations `f · ξ = f ξ` (`f ∈ O_X`, the class
of `(f, 0)`).
This is the affine model of `D(L^{⊗c})` over `X = Spec A`, for every `c` in the base ring; the
sheaf of algebras `D(L^{⊗k})` on `Bun_G°` is not declared, because the library has no sheaf
carrier for it. The relation `f · ξ = f ξ` is the Lie-algebroid relation; it is not written out
in the source.
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, §6.3, p. 69-70,
prose, unnumbered.
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
abbrev DiffOpTwist (c : k) :=
  RingQuot fun x y : TensorAlgebra k (AtiyahAlgebraTwist k A L c) =>
    (∃ u v, x = TensorAlgebra.ι k u * TensorAlgebra.ι k v -
        TensorAlgebra.ι k v * TensorAlgebra.ι k u ∧
      y = TensorAlgebra.ι k (atiyahAlgebraTwistBracket k A L c u v)) ∨
    (x = TensorAlgebra.ι k (Submodule.Quotient.mk ((1 : A), 0)) ∧ y = 1) ∨
    (∃ (f : A) (u : AtiyahAlgebraTwist k A L c),
      x = TensorAlgebra.ι k (Submodule.Quotient.mk (f, 0)) * TensorAlgebra.ι k u ∧
        y = TensorAlgebra.ι k (f • u))

/-- The anchor `D_{≤1}(L^{⊗c}) → Θ_X` of the `c`-twisted Atiyah algebra, for `c ∈ k` and `L`
faithful: the class of `(a, P)` in `AtiyahAlgebraTwist k A L c` goes to the derivation `σ_P`
(`atiyahAlgebraAnchor`), the arrow of the extension `0 → O_X → D_{≤1}(L^{⊗c}) → Θ_X → 0`.
Exactness is a characterisation, not part of the definition: it holds for `L` invertible on `X`
smooth; for a general faithful `L` (e.g. `L = A²`) the kernel can exceed `O_X`. It is
well defined since `σ` is `O_X`-linear and `σ_1 = 0`, so it kills the relation `(c b, -b)`. The
untwisted anchor `atiyahAlgebraAnchor` is its special case on the classes of `(0, P)`. Affine
local model only: `X = Spec A` and an `A`-module `L`; the sheaf on `Bun_G°` is not rendered.
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, §6.3, p. 69-70,
prose, unnumbered.
Catalogue: rt-con-atiyah-algebra-line-bundle. -/
def atiyahAlgebraTwistAnchor (c : k) : AtiyahAlgebraTwist k A L c →ₗ[A] Derivation k A A :=
  have spec (P : atiyahAlgebra k A L) (a : A) (x : L) : (P : Module.End k L) (a • x) -
      a • (P : Module.End k L) x = atiyahAlgebraAnchor k A L P a • x :=
    Classical.choose_spec (P.2 a) x
  let one : atiyahAlgebra k A L :=
    ⟨1, fun _ => ⟨0, fun x => by simp only [Module.End.one_apply, sub_self, zero_smul]⟩⟩
  have hone : atiyahAlgebraAnchor k A L one = 0 := Derivation.ext fun a =>
    eq_of_smul_eq_smul fun x => by
      rw [← spec, Derivation.zero_apply, zero_smul]
      exact sub_self _
  Submodule.liftQ _ (atiyahAlgebraAnchor k A L ∘ₗ LinearMap.snd A A (atiyahAlgebra k A L)) (by
    rintro _ ⟨b, rfl⟩
    show atiyahAlgebraAnchor k A L (-(b • one)) = 0
    rw [map_neg, map_smul, hone, smul_zero, neg_zero])

end Module

namespace AlgebraicGeometry.IndAffine

variable (k : Type*) {R : Type*} [CommRing k] [CommRing R] [Algebra k R] {ι : Type*}
  (J : ι → Ideal R)

/-- The differential operators of order `≤ n` in `(D_X)_{Y_i} = colim_j Diff(O_{Y_j}, O_{Y_i})`
for the ind-affine `X = lim→ Spec(R/J_j)`: the `k`-linear `P : R → R/J_i` of order `≤ n` along the
projection `R → R/J_i` (Grothendieck) that kill some `J_j` (sums of such, for a directed `J`).
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.11.11, example.
Catalogue: rt-con-ring-differential-operators. -/
def diffOpOrderLE (i : ι) (n : ℕ) : Submodule (R ⧸ J i) (R →ₗ[k] R ⧸ J i) :=
  Algebra.diffOpOrderLT (Ideal.Quotient.mkₐ k (J i)) (n + 1) ⊓ ⨆ j,
    { carrier := {P | ∀ a ∈ J j, P a = 0}
      add_mem' := fun hP hQ a ha => by rw [LinearMap.add_apply, hP a ha, hQ a ha, add_zero]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c P hP a ha => by rw [LinearMap.smul_apply, hP a ha, smul_zero] }

/-- The `O_{Y_i}`-module `(D_X)_{Y_i} = D(O_{Y_i}) = colim_j Diff(O_{Y_j}, O_{Y_i})` of the sheaf
`D_X` of differential operators on the ind-affine `X = lim→ Spec(R/J_j)`: the union of the order
filtration `diffOpOrderLE`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.11.11, example.
Catalogue: rt-con-ring-differential-operators. -/
def diffOp (i : ι) : Submodule (R ⧸ J i) (R →ₗ[k] R ⧸ J i) := ⨆ n, diffOpOrderLE k J i n

/-- The `k`-module of global differential operators `Γ(X, D_X) = lim_i (D_X)_{Y_i}` on the
ind-affine `X = lim→ Spec(R/J_j)`: the compatible families of sections `P_i ∈ (D_X)_{Y_i}`
(`P_i : R → R/J_i`), `P_i` being the image of `P_{i'}` under the transition `R/J_{i'} → R/J_i`
(Mathlib's `Ideal.Quotient.factorₐ`) whenever `Y_i ⊆ Y_{i'}` (`J_{i'} ≤ J_i`). Its elements may
have unbounded order and need not lift to `R`.
Only the `k`-module is declared; the composition and the topology of the limit are not declared
in this module.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.11.11, example.
Catalogue: rt-con-ring-differential-operators. -/
def diffOpGlobalSections : Submodule k (∀ i, R →ₗ[k] R ⧸ J i) where
  carrier := {P | (∀ i, P i ∈ (diffOp k J i).restrictScalars k) ∧
    ∀ i i' (h : J i' ≤ J i), (Ideal.Quotient.factorₐ k h).toLinearMap ∘ₗ P i' = P i}
  add_mem' {P Q} hP hQ := ⟨fun i => add_mem (hP.1 i) (hQ.1 i), fun i i' h => by
    rw [Pi.add_apply, Pi.add_apply, LinearMap.comp_add, hP.2 i i' h, hQ.2 i i' h]⟩
  zero_mem' := ⟨fun i => zero_mem _, fun i i' h => LinearMap.comp_zero _⟩
  smul_mem' c P hP := ⟨fun i => Submodule.smul_mem _ c (hP.1 i), fun i i' h => by
    rw [Pi.smul_apply, Pi.smul_apply, LinearMap.comp_smul, hP.2 i i' h]⟩

/-- The `k`-algebra, under composition (the Diff-algebra multiplication of `D_X`), of the
differential operators on `R` continuous for the presentation `X = lim→ Spec(R/J_j)`: the
`k`-linear `P : R → R` of finite order such that, for each `i`, some finite intersection of the
`J_j` is mapped into `J_i` (for a directed `J`, some `J_j`), so that `P` induces
`O_{Y_j} → O_{Y_i}` and a section `(mk_i ∘ P)_i` of every `(D_X)_{Y_i}`. The operators inducing
the zero section (`globalDiffOpKer`) are not yet divided out: the quotient
`globalDiffOp k J ⧸ globalDiffOpKer k J` is the subring of operators of bounded order lifting to
`R`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.11.11, example.
Catalogue: rt-con-ring-differential-operators. -/
def globalDiffOp : Subalgebra k (Module.End k R) where
  carrier := {P | P ∈ Algebra.diffOp k R ∧ ∀ i, ∃ s : Finset ι, ∀ a ∈ ⨅ j ∈ s, J j, P a ∈ J i}
  mul_mem' {P Q} hP hQ := ⟨Subalgebra.mul_mem _ hP.1 hQ.1, fun i => by
    classical
    obtain ⟨s, hs⟩ := hP.2 i
    choose t ht using hQ.2
    refine ⟨s.biUnion t, fun a ha => hs _ ?_⟩
    simp only [Submodule.mem_iInf] at ha ⊢
    exact fun j hj => ht j a (by
      simp only [Submodule.mem_iInf]
      exact fun j' hj' => ha j' (Finset.mem_biUnion.2 ⟨j, hj, hj'⟩))⟩
  add_mem' {P Q} hP hQ := ⟨add_mem hP.1 hQ.1, fun i => by
    classical
    obtain ⟨s, hs⟩ := hP.2 i
    obtain ⟨t, ht⟩ := hQ.2 i
    refine ⟨s ∪ t, fun a ha => ?_⟩
    simp only [Submodule.mem_iInf] at ha hs ht
    exact add_mem (hs a fun j hj => ha j (Finset.mem_union_left t hj))
      (ht a fun j hj => ha j (Finset.mem_union_right s hj))⟩
  algebraMap_mem' c := ⟨Subalgebra.algebraMap_mem _ c, fun i => ⟨{i}, fun a ha => by
    simp only [Submodule.mem_iInf, Finset.mem_singleton, forall_eq] at ha
    rw [Module.algebraMap_end_apply]
    exact Submodule.smul_of_tower_mem _ c ha⟩⟩

/-- The two-sided ideal of `globalDiffOp k J` of the operators vanishing on `X`, those with
`P(R) ⊆ ⨅ j, J_j` (by continuity they already form a two-sided ideal, so the span adds nothing):
the kernel of `P ↦ (mk_i ∘ P)_i` into `lim_i (D_X)_{Y_i}`. The ring of differential operators on
`X` under composition is `globalDiffOp k J ⧸ globalDiffOpKer k J`, in Lean
`(globalDiffOpKer k J).ringCon.Quotient`: the subring of `Γ(X, D_X) = lim_i (D_X)_{Y_i}` of
operators of bounded order lifting to `R`. For a scheme (`J = ⊥`) it is
`Γ(X, D_X) = Algebra.diffOp k R`; for the empty ind-scheme (`J = ⊤`, or no `J_j` at all) it is
`0`. The limit itself is the `k`-module `diffOpGlobalSections k J`, whose elements may have
unbounded order; its composition and topology are not declared.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.11.11, example.
Catalogue: rt-con-ring-differential-operators. -/
def globalDiffOpKer : TwoSidedIdeal (globalDiffOp k J) :=
  .span {P | ∀ a, (P : Module.End k R) a ∈ ⨅ j, J j}

/-- The map `P ↦ (mk_i ∘ P)_i` from the continuous operators `globalDiffOp k J` on `R` to
`Γ(X, D_X) = diffOpGlobalSections k J`, for a directed presentation (`J_j ⊇ J_{j''} ⊆ J_{j'}` for
some `j''`, so that a finite intersection of the `J_j` contains some `J_j`): `mk_i ∘ P` has the
order of `P` and kills some `J_j`. Its kernel is `globalDiffOpKer k J`, so it identifies
`globalDiffOp k J ⧸ globalDiffOpKer k J` with the operators of bounded order lifting to `R`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.11.11, example.
Catalogue: rt-con-ring-differential-operators. -/
def globalDiffOpToGlobalSections (hJ : Directed (· ≥ ·) J) :
    globalDiffOp k J →ₗ[k] diffOpGlobalSections k J where
  toFun P := ⟨fun i => (Ideal.Quotient.mkₐ k (J i)).toLinearMap ∘ₗ (P : Module.End k R),
    fun i => by
      have mono : Monotone (Algebra.diffOpOrderLT (AlgHom.id k R)) :=
        monotone_nat_of_le_succ fun n => by
          induction n with
          | zero =>
            intro Q hQ
            rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot] at hQ
            rw [hQ]; exact zero_mem _
          | succ n ih => exact fun Q hQ b => ih (hQ b)
      have hmk (n : ℕ) : ∀ Q : Module.End k R, Q ∈ Algebra.diffOpOrderLT (AlgHom.id k R) n →
          (Ideal.Quotient.mkₐ k (J i)).toLinearMap ∘ₗ Q ∈
            Algebra.diffOpOrderLT (Ideal.Quotient.mkₐ k (J i)) n := by
        induction n with
        | zero =>
          intro Q hQ
          rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot] at hQ ⊢
          rw [hQ, LinearMap.comp_zero]
        | succ n ih =>
          intro Q hQ
          refine (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun b => ?_
          have h : Algebra.diffOpCommutator (Ideal.Quotient.mkₐ k (J i))
              ((Ideal.Quotient.mkₐ k (J i)).toLinearMap ∘ₗ Q) b =
                (Ideal.Quotient.mkₐ k (J i)).toLinearMap ∘ₗ
                  Algebra.diffOpCommutator (AlgHom.id k R) Q b :=
            LinearMap.ext fun x => by
              simp only [Algebra.diffOpCommutator, Ideal.Quotient.mkₐ_eq_mk, LinearMap.sub_apply,
                LinearMap.coe_comp, AlgHom.coe_toLinearMap, Function.comp_apply,
                LinearMap.mulLeft_apply, AlgHom.coe_id, id_eq, map_sub, map_mul]
          rw [h]
          exact ih _ ((Algebra.mem_diffOpOrderLT_succ _ _ _).1 hQ b)
      have hP : (P : Module.End k R) ∈ ⨆ n, Algebra.diffOpOrderLT (AlgHom.id k R) n := P.2.1
      obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ mono.directed_le).1 hP
      obtain ⟨s, hs⟩ := P.2.2 i
      have : Nonempty ι := ⟨i⟩
      obtain ⟨j, hj⟩ := hJ.finset_le s
      refine Submodule.mem_iSup_of_mem n (Submodule.mem_inf.2 ⟨hmk _ _ (mono n.le_succ hn),
        Submodule.mem_iSup_of_mem j fun a ha => ?_⟩)
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hs a (by simp only [Submodule.mem_iInf]; exact fun j' hj' => hj j' hj' ha),
    fun i i' h => LinearMap.ext fun x => by
      simp only [LinearMap.coe_comp, AlgHom.coe_toLinearMap, Ideal.Quotient.mkₐ_eq_mk,
        Function.comp_apply, Ideal.Quotient.factorₐ_apply, Ideal.Quotient.factor_mk]⟩
  map_add' P Q := Subtype.ext (funext fun i => LinearMap.comp_add _ _ _)
  map_smul' c P := Subtype.ext (funext fun i => LinearMap.comp_smul _ _ _)

/-- The order filtration of the ring `(globalDiffOpKer k J).ringCon.Quotient` (that is,
`globalDiffOp k J ⧸ globalDiffOpKer k J`) of differential operators on the ind-affine
`X = lim→ Spec(R/J_j)`: its `n`-th piece is the classes of the operators of order `≤ n`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, §7.11.11, example.
Catalogue: rt-con-ring-differential-operators. -/
def globalDiffOpOrderFiltration (n : ℕ) : AddSubgroup (globalDiffOpKer k J).ringCon.Quotient :=
  ((Algebra.diffOpOrderLT (AlgHom.id k R) (n + 1)).toAddSubgroup.comap
    (globalDiffOp k J).val.toRingHom.toAddMonoidHom).map
      (AddMonoidHom.mk' (globalDiffOpKer k J).ringCon.mk' fun _ _ => rfl)

/-- The order filtration of the ring of differential operators on `X` is a ring filtration, with
`F_lt n` the classes of the operators of order `< n` (`F_lt 0 = 0`), so that `gr D_X` can be
formed.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.11.11.
Catalogue: rt-con-ring-differential-operators. -/
instance isRingFiltration_globalDiffOpOrderFiltration :
    IsRingFiltration (globalDiffOpOrderFiltration k J)
      (fun n => ((Algebra.diffOpOrderLT (AlgHom.id k R) n).toAddSubgroup.comap
        (globalDiffOp k J).val.toRingHom.toAddMonoidHom).map
          (AddMonoidHom.mk' (globalDiffOpKer k J).ringCon.mk' fun _ _ => rfl)) := by
  have hF (n : ℕ) (P : globalDiffOp k J) :
      P ∈ (Algebra.diffOpOrderLT (AlgHom.id k R) n).toAddSubgroup.comap
        (globalDiffOp k J).val.toRingHom.toAddMonoidHom ↔
      (⟨P.1, P.2.1⟩ : Algebra.diffOp k R) ∈
        (Algebra.diffOpOrderLT (AlgHom.id k R) n).toAddSubgroup.comap
          (Algebra.diffOp k R).val.toRingHom.toAddMonoidHom := Iff.rfl
  have hG (n : ℕ) (P : Algebra.diffOp k R) : P ∈ Algebra.diffOpOrderFiltration k R n ↔
      P ∈ (Algebra.diffOpOrderLT (AlgHom.id k R) (n + 1)).toAddSubgroup.comap
        (Algebra.diffOp k R).val.toRingHom.toAddMonoidHom := Iff.rfl
  exact
    { mono := fun i j h => AddSubgroup.map_mono fun P hP => (hF (j + 1) P).2 ((hG j _).1
        (IsFiltration.mono (F := Algebra.diffOpOrderFiltration k R) h
          ((hG i _).2 ((hF (i + 1) P).1 hP))))
      is_le := fun {i j} h => AddSubgroup.map_mono fun P hP => (hF j P).2
        (IsFiltration.is_le (F := Algebra.diffOpOrderFiltration k R) h
          ((hG i _).2 ((hF (i + 1) P).1 hP)))
      is_sup := fun B j hB => by
        rcases j with _ | j
        · rintro _ ⟨P, hP, rfl⟩
          rw [SetLike.mem_coe, AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup,
            Algebra.diffOpOrderLT_zero, Submodule.mem_bot] at hP
          rw [show P = 0 from Subtype.ext hP, map_zero]
          exact zero_mem B
        · exact hB j j.lt_succ_self
      one_mem := ⟨1, (hF 1 1).2 ((hG 0 1).1
          (SetLike.one_mem_graded (Algebra.diffOpOrderFiltration k R))),
        (globalDiffOpKer k J).ringCon.mk'.map_one⟩
      mul_mem := by
        rintro i j _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
        exact ⟨P * Q, (hF (i + j + 1) (P * Q)).2 ((hG (i + j) (⟨P.1, P.2.1⟩ * ⟨Q.1, Q.2.1⟩)).1
          (SetLike.mul_mem_graded ((hG i _).2 ((hF (i + 1) P).1 hP))
            ((hG j _).2 ((hF (j + 1) Q).1 hQ)))),
          (globalDiffOpKer k J).ringCon.mk'.map_mul P Q⟩ }

end AlgebraicGeometry.IndAffine
