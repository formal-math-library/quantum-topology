import Canon.AlgebraicGeometry.Stack.Artin
import Canon.RepresentationTheory.GeometricLanglands.Oper.Action
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.CategoryTheory.Limits.Indization.FilteredColimits
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Order.KrullDimension
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.Specialization

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k]

/-- A projective system `α ↦ R_α` of commutative `k`-algebras presenting a pro-algebra: the index
set is directed and nonempty and every transition map `R_β → R_α` (`α ≤ β`) is surjective.
See more: beilinson-drinfeld-hitchin, Example 7.11.2(i).
Catalogue: rt-def-pro-algebra. -/
def IsProAlgebraSystem {ι : Type u} [Preorder ι] (F : ιᵒᵖ ⥤ CommAlgCat.{u} k) : Prop :=
  IsDirected ι (· ≤ ·) ∧ Nonempty ι ∧
    ∀ ⦃α β : ι⦄ (h : α ≤ β), Function.Surjective (F.map (homOfLE h).op).hom

variable (k) in
/-- A pro-algebra `R = lim R_α`, given by a presenting system with surjective transition maps.
See more: beilinson-drinfeld-hitchin, Example 7.11.2(i).
Catalogue: rt-def-pro-algebra. -/
structure ProAlgebra where
  /-- The index set and its order. -/
  ι : Type u
  [preorder : Preorder ι]
  /-- The system `α ↦ R_α`. -/
  sys : ιᵒᵖ ⥤ CommAlgCat.{u} k
  /-- It is directed, nonempty, with surjective transition maps. -/
  isProAlgebraSystem : IsProAlgebraSystem sys

attribute [instance] ProAlgebra.preorder

/-- The pro-algebra presented by `A`: the pro-object `⸣lim⸣ R_α` of commutative `k`-algebras, as
the object `colim_α R_α` of `Ind (CommAlgCat k)ᵒᵖ` (pro-objects of `C` are `(Ind Cᵒᵖ)ᵒᵖ`). `A` is
one presentation of it; two presentations give the same pro-algebra when their `toPro` are
isomorphic.
See more: beilinson-drinfeld-hitchin, Example 7.11.2(i).
Catalogue: rt-def-pro-algebra. -/
noncomputable def ProAlgebra.toPro (A : ProAlgebra k) : (Ind (CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ :=
  haveI := A.isProAlgebraSystem.1
  haveI := A.isProAlgebraSystem.2.1
  haveI : IsFiltered A.ι := isFiltered_of_directed_le_nonempty A.ι
  Opposite.op (colimit (A.sys.rightOp ⋙ Ind.yoneda))

/-- A placid system over `S`: a cofiltered diagram `i ↦ U_i` of schemes of finite type over `S`
(`p`) whose transition maps are smooth and affine.
See more: ben-zvi-sakellaridis-venkatesh-relative, §B.7.3, unnumbered.
Catalogue: rt-def-placidity. -/
def IsPlacidSystem {S : Scheme.{u}} {ι : Type u} [SmallCategory ι] (D : ι ⥤ Scheme.{u})
    (p : D ⟶ (Functor.const ι).obj S) : Prop :=
  IsCofiltered ι ∧ (∀ i, LocallyOfFiniteType (p.app i) ∧ QuasiCompact (p.app i)) ∧
    ∀ ⦃i j : ι⦄ (f : i ⟶ j), Smooth (D.map f) ∧ IsAffineHom (D.map f)

/-- A placid presentation `X ≃ lim_i U_i` of an `S`-scheme `f : X ⟶ S`: the identification is
one of `S`-schemes, so `X → U_i → S` is `f`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §B.7.3, unnumbered.
Catalogue: rt-def-placidity. -/
structure PlacidPresentation {S X : Scheme.{u}} (f : X ⟶ S) where
  /-- The index category. -/
  ι : Type u
  [cat : SmallCategory ι]
  /-- The system `i ↦ U_i`. -/
  D : ι ⥤ Scheme.{u}
  /-- The structure maps `U_i → S`. -/
  toBase : D ⟶ (Functor.const ι).obj S
  /-- Finite type over `S`, smooth affine transitions, cofiltered. -/
  isPlacidSystem : IsPlacidSystem D toBase
  /-- The limit cone. -/
  cone : Cone D
  isLimit : IsLimit cone
  /-- Its vertex is `X`. -/
  iso : cone.pt ≅ X
  /-- The identification is over `S`: `X ≅ lim_i U_i → U_i → S` is `f`. -/
  comm : ∀ i, iso.inv ≫ cone.π.app i ≫ toBase.app i = f

/-- An `S`-scheme `f : X ⟶ S` is placid if it has a placid presentation.
See more: ben-zvi-sakellaridis-venkatesh-relative, §B.7.3, unnumbered.
Catalogue: rt-def-placidity. -/
def IsPlacid {S X : Scheme.{u}} (f : X ⟶ S) : Prop := Nonempty (PlacidPresentation f)

/-- An open `U ⊆ X` is very dense over `f : X → S` if `U → X → S` is faithfully flat.
See more: zhu-intro-affine-grassmannians, p. 53, prose.
Catalogue: rt-def-very-dense-open-subscheme. -/
def IsVeryDenseOpen {X S : Scheme.{u}} (f : X ⟶ S) (U : X.Opens) : Prop :=
  Flat (U.ι ≫ f) ∧ Surjective (U.ι ≫ f)

/-- `codim Z` for a set `Z` of points of a space, here the atlas `|U|` of an Artin stack: the
least coheight, in the specialization order (generic points on top), of a point of `Z`, i.e. the
least codimension of the closure of a point of `Z`; `codim ∅ = ⊤`.
See more: beilinson-drinfeld-hitchin, §1.1.1, eq. (4).
Catalogue: rt-def-very-good-stack. -/
noncomputable def pointCodim {X : Type*} [TopologicalSpace X] (Z : Set X) : ℕ∞ :=
  ⨅ x ∈ Z, Order.coheight (Specialization.toEquiv x)

/-- The very-good inequality for a stabilizer-dimension function `d` on a space of points:
`codim {x : d x = n} > n` for all `n > 0`. `ArtinStack.IsVeryGood` is this for `x ↦ dim G_x`.
See more: beilinson-drinfeld-hitchin, §1.1.1, eq. (4).
Catalogue: rt-def-very-good-stack. -/
def IsVeryGoodLevels {X : Type*} [TopologicalSpace X] (d : X → WithBot ℕ∞) : Prop :=
  ∀ n : ℕ, 0 < n → (n : ℕ∞) < pointCodim {x | d x = n}

namespace ArtinStack

variable {S : Scheme.{u}}

/-- `dim G_x` for a point `x` of the atlas `U` of `[U/R]`: the dimension of the stabilizer, the
fibre of `(tgt, src) : R → U ×_S U` over the diagonal point `(x, x)` (the arrows from `x` to `x`,
a group scheme over `κ(x)`, locally of finite type since `src` is smooth).
See more: beilinson-drinfeld-hitchin, §1.1.1, eq. (4).
Catalogue: rt-def-very-good-stack. -/
noncomputable def stabDim (𝒳 : ArtinStack S) (x : 𝒳.obj) : WithBot ℕ∞ :=
  topologicalKrullDim ((pullback.lift 𝒳.tgt 𝒳.src 𝒳.src_toBase.symm).fiber
    (pullback.diagonal 𝒳.toBase x))

/-- An Artin stack `[U/R]` is very good: `codim {x : dim G_x = n} > n` for all `n > 0`, with the
codimension taken on the smooth atlas `U` (`pointCodim`). For `U` locally Noetherian (the
source's stacks are of finite type over a field) this is the codimension in `|[U/R]|`, since
`U → [U/R]` is smooth and the level sets are `R`-invariant; the definition itself needs no
finiteness hypothesis.
See more: beilinson-drinfeld-hitchin, §1.1.1, eq. (4).
Catalogue: rt-def-very-good-stack. -/
def IsVeryGood (𝒳 : ArtinStack S) : Prop :=
  IsVeryGoodLevels 𝒳.stabDim

end ArtinStack

end AlgebraicGeometry

namespace PowerSeries

noncomputable section

variable (R : Type u) [CommRing R]

/-- `φ` is `t`-adically continuous: `φ(t)` has nilpotent constant term and `φ f = f(φ(t))`.
See more: beilinson-drinfeld-hitchin, §3.5.2, unnumbered.
Catalogue: rt-def-group-ind-scheme-aut2-o-subgroup-aut02-o. -/
def IsSubstAut (φ : R⟦X⟧ ≃ₐ[R] R⟦X⟧) : Prop := HasSubst (φ X) ∧ ∀ f, φ f = subst (φ X) f

/-- `Aut O(R)`: the continuous `R`-algebra automorphisms of `R[[t]]`.
See more: beilinson-drinfeld-hitchin, §3.5.2, unnumbered.
Catalogue: rt-def-group-ind-scheme-aut2-o-subgroup-aut02-o. -/
def contAut : Subgroup (R⟦X⟧ ≃ₐ[R] R⟦X⟧) :=
  have hmul : ∀ φ ψ, IsSubstAut R φ → IsSubstAut R ψ → IsSubstAut R (φ * ψ) := by
    rintro φ ψ ⟨hφ, eφ⟩ ⟨hψ, eψ⟩
    have e : (φ * ψ) X = subst (φ X) (ψ X) := (AlgEquiv.mul_apply φ ψ X).trans (eφ _)
    refine ⟨?_, fun f => ?_⟩
    · have := hψ.comp hφ
      rwa [coe_substAlgHom, ← e] at this
    · rw [e, AlgEquiv.mul_apply, eψ f, eφ (subst (ψ X) f), subst_comp_subst_apply hψ hφ]
  have h1 : IsSubstAut R 1 :=
    ⟨HasSubst.of_constantCoeff_zero' (by simp only [AlgEquiv.one_apply, constantCoeff_X]),
      fun f => by rw [AlgEquiv.one_apply, AlgEquiv.one_apply, X_subst]⟩
  { carrier := {φ | IsSubstAut R φ ∧ IsSubstAut R φ⁻¹}
    one_mem' := ⟨h1, by rw [inv_one]; exact h1⟩
    mul_mem' := fun ⟨a, a'⟩ ⟨b, b'⟩ => ⟨hmul _ _ a b, by rw [mul_inv_rev]; exact hmul _ _ b' a'⟩
    inv_mem' := fun ⟨a, a'⟩ => ⟨a', by rwa [inv_inv]⟩ }

open scoped Pointwise in
/-- `Aut⁰ O(R) ⊆ Aut O(R)`: the automorphisms preserving `t R[[t]]` (`φ(t)(0) = 0`).
See more: beilinson-drinfeld-hitchin, §3.5.2, unnumbered.
Catalogue: rt-def-group-ind-scheme-aut2-o-subgroup-aut02-o. -/
def contAutZero : Subgroup (contAut R) :=
  (MulAction.stabilizer (R⟦X⟧ ≃ₐ[R] R⟦X⟧) {f : R⟦X⟧ | constantCoeff f = 0}).subgroupOf _

/-- The action of `Aut O(R)` on `R[[t]]ˣ`.
See more: beilinson-drinfeld-hitchin, §3.5.2, unnumbered.
Catalogue: rt-def-group-ind-scheme-aut2-o-subgroup-aut02-o. -/
def unitsAut : contAut R →* MulAut (R⟦X⟧ˣ) where
  toFun φ := Units.mapEquiv (φ : R⟦X⟧ ≃ₐ[R] R⟦X⟧).toRingEquiv.toMulEquiv
  map_one' := MulEquiv.ext fun _ => Units.ext rfl
  map_mul' _ _ := MulEquiv.ext fun _ => Units.ext rfl

/-- `Aut₂ O(R) = Aut(O, ω^{1/2})(R)`: pairs `(s, φ)`, `φ ∈ Aut O(R)` and `s ∈ R[[t]]ˣ` with
`s² = dφ(t)/dt` (`φ^*(dt)^{1/2} = s (dt)^{1/2}`); `(s, φ)(u, ψ) = (s φ(u), φ ψ)`.
See more: beilinson-drinfeld-hitchin, §3.5.2, unnumbered.
Catalogue: rt-def-group-ind-scheme-aut2-o-subgroup-aut02-o. -/
def halfFormAut : Subgroup (R⟦X⟧ˣ ⋊[unitsAut R] contAut R) where
  carrier := {g | (g.left : R⟦X⟧) ^ 2 = derivative R ((g.right : R⟦X⟧ ≃ₐ[R] R⟦X⟧) X)}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, SemidirectProduct.one_left, SemidirectProduct.one_right,
      Units.val_one, one_pow, OneMemClass.coe_one, AlgEquiv.one_apply, derivative_X]
  mul_mem' := by
    rintro a b (ha : (a.left : R⟦X⟧) ^ 2 = _) (hb : (b.left : R⟦X⟧) ^ 2 = _)
    obtain ⟨⟨hφ, eφ⟩, -⟩ : IsSubstAut R a.right.1 ∧ _ := a.right.2
    change ((a.left : R⟦X⟧) * a.right.1 (b.left : R⟦X⟧)) ^ 2 =
      derivative R (a.right.1 (b.right.1 X))
    rw [eφ (b.right.1 X), derivative_subst hφ, ← eφ, ← hb, ← ha, map_pow]
    ring
  inv_mem' := by
    rintro a (ha : (a.left : R⟦X⟧) ^ 2 = _)
    obtain ⟨⟨hφ, eφ⟩, -⟩ : IsSubstAut R a.right.1 ∧ _ := a.right.2
    change (a.right.1⁻¹ ((a.left⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) ^ 2 = derivative R (a.right.1⁻¹ X)
    have h1 : a.right.1 (derivative R (a.right.1⁻¹ X)) * (a.left : R⟦X⟧) ^ 2 = 1 := by
      rw [ha, eφ (derivative R _), ← derivative_subst hφ, ← eφ, ← AlgEquiv.mul_apply,
        mul_inv_cancel, AlgEquiv.one_apply, derivative_X]
    have h2 : a.right.1 (derivative R (a.right.1⁻¹ X)) = ((a.left⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) ^ 2 :=
      calc _ = a.right.1 (derivative R (a.right.1⁻¹ X)) * ((a.left : R⟦X⟧) * a.left⁻¹) ^ 2 := by
            rw [a.left.mul_inv, one_pow, mul_one]
        _ = a.right.1 (derivative R (a.right.1⁻¹ X)) * (a.left : R⟦X⟧) ^ 2 *
            ((a.left⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) ^ 2 := by ring
        _ = _ := by rw [h1, one_mul]
    rw [← map_pow, ← h2, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

/-- `Aut₂⁰ O(R)`: the preimage of `Aut⁰ O(R)` under `Aut₂ O(R) → Aut O(R)`.
See more: beilinson-drinfeld-hitchin, §3.5.2, unnumbered.
Catalogue: rt-def-group-ind-scheme-aut2-o-subgroup-aut02-o. -/
def halfFormAutZero : Subgroup (R⟦X⟧ˣ ⋊[unitsAut R] contAut R) :=
  halfFormAut R ⊓ (contAutZero R).comap SemidirectProduct.rightHom

open scoped LaurentSeries in
/-- The comparison `Aut O(R) → LaurentSeries.coordAut R`: `φ` extends uniquely to `R((t))`, the
localization of `R[[t]]` at the powers of `t`, since `φ(t)` divides a power of `t` (the constant
term of `φ⁻¹(t)` is nilpotent), and the extension is `t`-adically continuous. Composed with
`halfFormAut R → Aut O(R)`, this is the map through which `Aut₂ O` acts on the formal coordinates.
See more: beilinson-drinfeld-hitchin, §3.5.2, unnumbered.
Catalogue: rt-def-group-ind-scheme-aut2-o-subgroup-aut02-o. -/
noncomputable def toCoordAut : contAut R →* LaurentSeries.coordAut R :=
  have hunit : ∀ (φ : contAut R) (y : Submonoid.powers (X : R⟦X⟧)),
      IsUnit ((algebraMap R⟦X⟧ R⸨X⸩).comp (φ : R⟦X⟧ ≃ₐ[R] R⟦X⟧).toRingHom y) := by
    rintro φ ⟨_, n, rfl⟩
    obtain ⟨N, hN⟩ := φ.2.2.1
    obtain ⟨g, hg⟩ : X ∣ ((φ : R⟦X⟧ ≃ₐ[R] R⟦X⟧)⁻¹ X) ^ N :=
      X_dvd_iff.mpr (by rw [map_pow]; exact hN)
    have e : X ^ N = (φ : R⟦X⟧ ≃ₐ[R] R⟦X⟧) X * (φ : R⟦X⟧ ≃ₐ[R] R⟦X⟧) g := by
      rw [← map_mul, ← hg, map_pow, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    have hu : IsUnit (algebraMap R⟦X⟧ R⸨X⸩ (X ^ N)) :=
      IsLocalization.map_units R⸨X⸩ (⟨X ^ N, N, rfl⟩ : Submonoid.powers (X : R⟦X⟧))
    rw [e, map_mul] at hu
    rw [RingHom.comp_apply, map_pow, map_pow]
    exact (isUnit_of_mul_isUnit_left hu).pow n
  let E : contAut R → R⸨X⸩ →+* R⸨X⸩ := fun φ => IsLocalization.lift (hunit φ)
  have hE : ∀ φ f, E φ (algebraMap R⟦X⟧ R⸨X⸩ f) =
      algebraMap R⟦X⟧ R⸨X⸩ ((φ : R⟦X⟧ ≃ₐ[R] R⟦X⟧) f) := fun φ f => IsLocalization.lift_eq _ f
  have hmul : ∀ φ ψ, E (φ * ψ) = (E φ).comp (E ψ) := fun φ ψ =>
    IsLocalization.ringHom_ext (Submonoid.powers (X : R⟦X⟧)) <| RingHom.ext fun f => by
      simp only [RingHom.comp_apply, hE, Subgroup.coe_mul, AlgEquiv.mul_apply]
  have hone : E 1 = RingHom.id _ :=
    IsLocalization.ringHom_ext (Submonoid.powers (X : R⟦X⟧)) <| RingHom.ext fun f => by
      simp only [RingHom.comp_apply, hE, OneMemClass.coe_one, AlgEquiv.one_apply,
        RingHom.id_apply]
  have hshift : ∀ (m : ℕ) (f : R⸨X⸩), (∀ i < (m : ℤ), f.coeff i = 0) →
      ∃ g : R⟦X⟧, f = algebraMap R⟦X⟧ R⸨X⸩ (X ^ m * g) := fun m f hf => by
    refine ⟨mk fun k => f.coeff ((k + m : ℕ) : ℤ), HahnSeries.ext <| funext fun i => ?_⟩
    rw [LaurentSeries.coe_algebraMap, PowerSeries.coeff_coe]
    split_ifs with hi
    · exact hf i (by omega)
    · rw [coeff_X_pow_mul']
      split_ifs with hm
      · rw [coeff_mk]
        congr 1
        omega
      · exact hf i (by omega)
  have hvan : ∀ (n : ℕ) (h : R⟦X⟧), ∀ i < (n : ℤ),
      (algebraMap R⟦X⟧ R⸨X⸩ (X ^ n * h)).coeff i = 0 := fun n h i hi => by
    rw [LaurentSeries.coe_algebraMap, PowerSeries.coeff_coe]
    split_ifs with h0
    · rfl
    · rw [coeff_X_pow_mul', if_neg (by omega)]
  have hcoord : ∀ φ : contAut R,
      (∀ f : R⸨X⸩, (∀ i < 0, f.coeff i = 0) → ∀ i < 0, (E φ f).coeff i = 0) ∧
      ∀ n : ℤ, ∃ m : ℤ, ∀ f : R⸨X⸩, (∀ i < m, f.coeff i = 0) → ∀ i < n, (E φ f).coeff i = 0 :=
    fun φ => by
      obtain ⟨N, hN⟩ := φ.2.1.1
      obtain ⟨g, hg⟩ : X ∣ ((φ : R⟦X⟧ ≃ₐ[R] R⟦X⟧) X) ^ N :=
        X_dvd_iff.mpr (by rw [map_pow]; exact hN)
      refine ⟨fun f hf => ?_, fun n => ⟨(N * n.toNat : ℕ), fun f hf i hi => ?_⟩⟩
      · obtain ⟨g', rfl⟩ := hshift 0 f (by exact_mod_cast hf)
        rw [hE, map_mul, map_pow]
        exact hvan 0 _
      · obtain ⟨g', rfl⟩ := hshift _ f hf
        rw [hE, map_mul, map_pow, pow_mul, hg, mul_pow, mul_assoc]
        exact hvan _ _ i (by omega)
  { toFun φ := ⟨AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom (E φ) (E φ⁻¹)
        (by rw [← hmul, mul_inv_cancel, hone]) (by rw [← hmul, inv_mul_cancel, hone]))
        fun r => by
          change E φ (algebraMap R⟦X⟧ R⸨X⸩ (algebraMap R R⟦X⟧ r)) = _
          rw [hE, AlgEquiv.commutes]
          rfl,
      hcoord φ, hcoord φ⁻¹⟩
    map_one' := Subtype.ext <| AlgEquiv.ext fun f => by
      change E 1 f = f
      rw [hone, RingHom.id_apply]
    map_mul' φ ψ := Subtype.ext <| AlgEquiv.ext fun f => by
      change E (φ * ψ) f = E φ (E ψ f)
      rw [hmul, RingHom.comp_apply] }

end

end PowerSeries
