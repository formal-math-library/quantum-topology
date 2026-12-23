import Canon.RingTheory.WeylAlgebra.OrderFiltration
import Canon.AlgebraicGeometry.DModule.Basic
import Canon.AlgebraicGeometry.DModule.GlobalSections
import Canon.AlgebraicGeometry.DModule.OrderFiltration
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.CategoryTheory.Sites.CoversTop.Basic
import Mathlib.CategoryTheory.Sites.Over

noncomputable section

open CategoryTheory TensorProduct

universe u v w w' w''

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {A : Type w} [Category.{w'} A]

/-- Local isomorphism of pairs: `P = (𝒜, i : 𝒪 → 𝒜)` (an object of `Under 𝒪`) is locally
isomorphic, as a pair, to the model `D`: some family `U` covering the final object has
`(𝒜|_U, i|_U) ≅ (D|_U, i_D|_U)` in `Under (𝒪|_U)`. With `D = (D_X, i_X)` this is the source's
twisted sheaf of differential operators (`AlgebraicGeometry.Scheme.IsTwistedDiffOp`).
See more: Miličić, *Localization and representation theory of reductive Lie groups*, §1.1,
unnumbered.
Catalogue: rt-def-twisted-sheaf-differential-operators. -/
def IsLocallyIsoTo {O : Sheaf J A} (D P : Under O) : Prop :=
  ∃ (ι : Type u) (U : ι → C), J.CoversTop U ∧ ∀ i,
    Nonempty ((Under.post (J.overPullback A (U i))).obj P ≅
      (Under.post (J.overPullback A (U i))).obj D)

end CategoryTheory.Sheaf

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [CommRing k] (X : Scheme.{u}) (ι : k →+* Γ(X, ⊤))

/-- A twisted sheaf of differential operators on the `k`-scheme `X`: a pair `P = (𝒜, i)`, `𝒜` a
sheaf of rings and `i : 𝒪_X → 𝒜` a morphism of them (an object of `Under 𝒪_X`), locally
isomorphic as a pair to `(D_X, i_X)` (`diffOpSheaf X ι`, `toDiffOpSheaf X ι`) on the Zariski
site. `k` acts on `𝒜` through `i`; it is central in `𝒜` because it is so locally in `D_X`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, §1.1,
unnumbered.
Catalogue: rt-def-twisted-sheaf-differential-operators. -/
def IsTwistedDiffOp
    (P : Under (T := Sheaf (Opens.grothendieckTopology X) RingCat.{u}) X.ringCatSheaf) : Prop :=
  Sheaf.IsLocallyIsoTo (Under.mk (X.toDiffOpSheaf ι)) P

end AlgebraicGeometry.Scheme

namespace WeylAlgebra

section Localization

variable {R : Type u} [CommRing R] {ι : Type v} (M : Type w) [AddCommGroup M]
  [Module (WeylAlgebra R ι) M] [Module (MvPolynomial ι R) M]

/-- The `D(n)`-module structure on the localization `M_P` (`P` inverted) of a `D(n)`-module `M`,
`M`'s `k[X]`-structure the restriction of its `D(n)`-structure along `k[X] ⊆ D(n)` (`X_smul`,
`algebraMap_smul`): `D(n)` acts on `M_P`, constants and `X_i` through `M_P`, and
`∂_i(m/P^p) = -p ∂_i(P) m/P^{p+1} + (∂_i m)/P^p`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §8, unnumbered, p. 35, prose
(leading to 8.6).
Catalogue: rt-con-localization-d-module. -/
structure LocalizationAction (P : MvPolynomial ι R) where
  /-- `X_i` acts on `M` in its `D(n)`-structure as in its `k[X]`-structure. -/
  X_smul (i : ι) (m : M) :
    (X i : WeylAlgebra R ι) • m = (MvPolynomial.X i : MvPolynomial ι R) • m
  /-- Constants act on `M` in its `D(n)`-structure as in its `k[X]`-structure. -/
  algebraMap_smul (r : R) (m : M) :
    algebraMap R (WeylAlgebra R ι) r • m = (MvPolynomial.C r : MvPolynomial ι R) • m
  /-- The action of `D(n)` on `M_P` by additive endomorphisms. -/
  act : WeylAlgebra R ι →+* AddMonoid.End (LocalizedModule (Submonoid.powers P) M)
  /-- Constants act through `M_P`. -/
  act_algebraMap (r : R) (m : M) (s : Submonoid.powers P) :
    act (algebraMap R _ r) (LocalizedModule.mk m s) = LocalizedModule.mk
      ((MvPolynomial.C r : MvPolynomial ι R) • m) s
  /-- `X_i` acts through `M_P`. -/
  act_X (i : ι) (m : M) (s : Submonoid.powers P) :
    act (X i) (LocalizedModule.mk m s) = LocalizedModule.mk
      ((MvPolynomial.X i : MvPolynomial ι R) • m) s
  /-- The quotient rule. -/
  act_D (i : ι) (m : M) (p : ℕ) :
    act (D i) (LocalizedModule.mk m ⟨P ^ p, p, rfl⟩) =
      LocalizedModule.mk ((-(p : MvPolynomial ι R) * MvPolynomial.pderiv i P) • m)
        (⟨P ^ (p + 1), p + 1, rfl⟩ : Submonoid.powers P) +
        LocalizedModule.mk ((D i : WeylAlgebra R ι) • m) (⟨P ^ p, p, rfl⟩ : Submonoid.powers P)

end Localization

section Transfer

variable (R : Type u) [CommRing R] (ι κ : Type v)

/-- The embedding `D_Y → D_X` for `Y = 𝔸^ι = {t = 0} ⊆ X = 𝔸^{ι ⊕ κ}`: `X_i ↦ X_{inl i}`,
`∂_i ↦ ∂_{inl i}`; with `φ : D_X → E` it gives the polynomial chart of the right-hand ring
(`F = D_Y`, `θ = φ ∘ inlHom`, `t_j = φ(X_{inr j})`) of `InfiniteTransferBimodule`.
See more: Mebkhout, *Une équivalence de catégories*, §4.2, prose ('Posons D^∞_{X̃←Ỹ}...').
Catalogue: rt-con-transfer-bimodule-d-module-pullback-pushforward. -/
def inlHom : WeylAlgebra R ι →ₐ[R] WeylAlgebra R (ι ⊕ κ) :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (Sum.elim (fun i => X (.inl i)) fun i => D (.inl i)),
    by
    have key {a b : FreeAlgebra R ((ι ⊕ κ) ⊕ (ι ⊕ κ))} (h : Rel R (ι ⊕ κ) a b) :
        RingQuot.mkAlgHom R (Rel R (ι ⊕ κ)) a = RingQuot.mkAlgHom R (Rel R (ι ⊕ κ)) b :=
      RingQuot.mkAlgHom_rel R h
    rintro _ _ (⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j, h⟩ | ⟨i⟩) <;>
      simp only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
    · simpa only [map_mul, X, D] using key (.XX (.inl i) (.inl j))
    · simpa only [map_mul, X, D] using key (.DD (.inl i) (.inl j))
    · simpa only [map_mul, X, D] using key (.DX (.inl i) (.inl j) (Sum.inl_injective.ne h))
    · simpa only [map_mul, map_add, map_one, X, D] using key (.DXSelf (.inl i))⟩

variable {R κ} {E : Type w} [Ring E] [Algebra R E] {F : Type w''} [Ring F] [Algebra R F]
  (θ : F →ₐ[R] E) (t : κ → E)

/-- The left ideal `Σ_j D^∞_X t_j` of `E` (the sections of `D^∞_X` over the chart), `t_j` the
normal coordinates of `Y = {t = 0}`.
See more: Mebkhout, *Une équivalence de catégories*, §4.2, prose ('Posons D^∞_{X̃←Ỹ}...').
Catalogue: rt-con-transfer-bimodule-d-module-pullback-pushforward. -/
def transferIdeal : Submodule E E :=
  Submodule.span E (Set.range t)

/-- The transfer bimodule `D^∞_{X←Y} = D^∞_X / Σ_j D^∞_X t_j` of the immersion `Y = {t = 0} ⊆ X`
over a chart: `E` the sections of `D^∞_X`, `F` the sections of `D_Y` (analytic or algebraic)
acting through `θ : F → E`, the normal coordinates `t_j ∈ E` commuting with `θ(F)` (`h`). A left
`E`-module, with `F` acting on the right by `[e] ↦ [e θ(a)]` (the instance `Module Fᵐᵒᵖ`,
commuting with `E`).
See more: Mebkhout, *Une équivalence de catégories*, §4.2, prose ('Posons D^∞_{X̃←Ỹ}...').
Catalogue: rt-con-transfer-bimodule-d-module-pullback-pushforward. -/
def InfiniteTransferBimodule (_h : ∀ (a : F) (j : κ), θ a * t j = t j * θ a) : Type w :=
  E ⧸ transferIdeal t

variable (h : ∀ (a : F) (j : κ), θ a * t j = t j * θ a)

/-- `D^∞_{X←Y}` is an additive group (that of the quotient `E ⧸ Σ_j E t_j`).
See more: Mebkhout, *Une équivalence de catégories*, §4.2, prose ('Posons D^∞_{X̃←Ỹ}...').
Catalogue: rt-con-transfer-bimodule-d-module-pullback-pushforward. -/
instance : AddCommGroup (InfiniteTransferBimodule θ t h) :=
  Submodule.Quotient.addCommGroup _

/-- `D^∞_{X←Y}` is a left `E`-module (that of the quotient `E ⧸ Σ_j E t_j`).
See more: Mebkhout, *Une équivalence de catégories*, §4.2, prose ('Posons D^∞_{X̃←Ỹ}...').
Catalogue: rt-con-transfer-bimodule-d-module-pullback-pushforward. -/
instance : Module E (InfiniteTransferBimodule θ t h) :=
  Submodule.Quotient.module _

/-- Right multiplication by `a ∈ F` on `D^∞_{X←Y}`, `[e] ↦ [e θ(a)]`, left `E`-linear: the left
ideal `Σ_j E t_j` is stable under right multiplication by `θ(a)` since `θ(a)` commutes with the
`t_j`.
See more: Mebkhout, *Une équivalence de catégories*, §4.2, prose ('Posons D^∞_{X̃←Ỹ}...').
Catalogue: rt-con-transfer-bimodule-d-module-pullback-pushforward. -/
def transferRightMul (a : F) :
    InfiniteTransferBimodule θ t h →ₗ[E] InfiniteTransferBimodule θ t h :=
  (transferIdeal t).mapQ (transferIdeal t) (LinearMap.toSpanSingleton E E (θ a))
    fun x hx => Submodule.mem_comap.2 (by
      have hmul : ∀ y ∈ transferIdeal t, y * θ a ∈ transferIdeal t := fun y hy => by
        induction hy using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨j, rfl⟩ := hz
          rw [← h]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        | zero => rw [zero_mul]; exact zero_mem _
        | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
        | smul e y _ hy => rw [smul_eq_mul, mul_assoc]; exact Submodule.smul_mem _ e hy
      rw [LinearMap.toSpanSingleton_apply, smul_eq_mul]
      exact hmul x hx)

/-- The right `F`-action on `D^∞_{X←Y}` as a ring map `Fᵐᵒᵖ → End_E(D^∞_{X←Y})`.
See more: Mebkhout, *Une équivalence de catégories*, §4.2, prose ('Posons D^∞_{X̃←Ỹ}...').
Catalogue: rt-con-transfer-bimodule-d-module-pullback-pushforward. -/
def transferRightAction : Fᵐᵒᵖ →+* Module.End E (InfiniteTransferBimodule θ t h) where
  toFun a := transferRightMul θ t h a.unop
  map_one' := LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun e =>
    show (Submodule.Quotient.mk (e * θ (MulOpposite.unop 1)) : E ⧸ transferIdeal t) =
        Submodule.Quotient.mk e by
      rw [MulOpposite.unop_one, map_one, mul_one]
  map_mul' a b := LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun e =>
    show (Submodule.Quotient.mk (e * θ (MulOpposite.unop (a * b))) : E ⧸ transferIdeal t) =
        Submodule.Quotient.mk (e * θ (MulOpposite.unop b) * θ (MulOpposite.unop a)) by
      rw [MulOpposite.unop_mul, map_mul, mul_assoc]
  map_zero' := LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun e =>
    show (Submodule.Quotient.mk (e * θ (MulOpposite.unop 0)) : E ⧸ transferIdeal t) = 0 by
      rw [MulOpposite.unop_zero, map_zero, mul_zero, Submodule.Quotient.mk_zero]
  map_add' a b := LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun e =>
    show (Submodule.Quotient.mk (e * θ (MulOpposite.unop (a + b))) : E ⧸ transferIdeal t) =
        Submodule.Quotient.mk (e * θ (MulOpposite.unop a)) +
          Submodule.Quotient.mk (e * θ (MulOpposite.unop b)) by
      rw [MulOpposite.unop_add, map_add, mul_add, Submodule.Quotient.mk_add]

/-- `D^∞_{X←Y}` is a right `F`-module: `op a • [e] = [e θ(a)]`.
See more: Mebkhout, *Une équivalence de catégories*, §4.2, prose ('Posons D^∞_{X̃←Ỹ}...').
Catalogue: rt-con-transfer-bimodule-d-module-pullback-pushforward. -/
instance : Module Fᵐᵒᵖ (InfiniteTransferBimodule θ t h) :=
  Module.compHom _ (transferRightAction θ t h)

/-- The left `E`- and right `F`-actions on `D^∞_{X←Y}` commute: it is a bimodule.
See more: Mebkhout, *Une équivalence de catégories*, §4.2, prose ('Posons D^∞_{X̃←Ỹ}...').
Catalogue: rt-con-transfer-bimodule-d-module-pullback-pushforward. -/
instance : SMulCommClass E Fᵐᵒᵖ (InfiniteTransferBimodule θ t h) :=
  ⟨fun e a q => ((transferRightAction θ t h a).map_smul e q).symm⟩

/-- The induced `D^∞_X`-module `M^∞ = D^∞_{X←Y} ⊗_{D_Y} M` of any left `D_Y`-module `M`, analytic
or algebraic (a module over `F`, the sections of `D_Y` over the chart, its `R`-structure the
restricted one): `E ⊗_R M` modulo the left `E`-submodule spanned by `e t_j ⊗ m` and
`e θ(a) ⊗ m - e ⊗ a m`.
See more: Mebkhout, *Une équivalence de catégories*, §4.2, prose ('Posons D^∞_{X̃←Ỹ}...').
Catalogue: rt-con-transfer-bimodule-d-module-pullback-pushforward. -/
abbrev InfiniteInducedModule (M : Type w') [AddCommGroup M] [Module R M] [Module F M]
    [IsScalarTower R F M] : Type (max w w') :=
  (E ⊗[R] M) ⧸ Submodule.span E
    ({x | ∃ (e : E) (j : κ) (m : M), x = (e * t j) ⊗ₜ m} ∪
      {x | ∃ (e : E) (a : F) (m : M), x = (e * θ a) ⊗ₜ m - e ⊗ₜ (a • m)})

end Transfer

end WeylAlgebra

namespace Complex

/-- Auxiliary: the symbols of sections of `D^∞_X` over an open `U ⊆ ℂⁿ`, the families
`α ↦ a_α` of `P = Σ_α a_α(z) ∂^α` (`α : Fin n → ℕ`) with `a_α` holomorphic on `U` and, for every
compact `K ⊆ U` and `ε > 0`, some `C` with `|a_α(z)| · |α|! ≤ C ε^{|α|}` on `K` for all `α`; a
`ℂ`-module containing the finite sums.
See more: Kashiwara, *The Riemann–Hilbert problem for holonomic systems*, §5.5, unnumbered.
See more: Mebkhout, *Une équivalence de catégories*, §1, Notations.
See more: Mebkhout, *Une autre équivalence de catégories*, §1.1, unnumbered.
See more: Kashiwara, *The Riemann–Hilbert problem for holonomic systems*, §0.1, unnumbered. Catalogue: rt-con-sheaf-differential-operators-infinite-order -/
def infiniteOrderDiffOp (n : ℕ) (U : TopologicalSpace.Opens (Fin n → ℂ)) :
    Submodule ℂ ((Fin n → ℕ) → U → ℂ) where
  carrier := {a | (∀ α, ∃ g : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ g U ∧ ∀ z : U, a α z = g z) ∧
    ∀ K : Set (Fin n → ℂ), IsCompact K → K ⊆ U → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ α (z : U),
      (z : Fin n → ℂ) ∈ K → ‖a α z‖ * (∑ i, α i).factorial ≤ C * ε ^ ∑ i, α i}
  zero_mem' := ⟨fun _ => ⟨0, differentiableOn_const 0, fun _ => rfl⟩,
    fun _ _ _ _ _ => ⟨0, fun _ _ _ => by simp only [Pi.zero_apply, norm_zero, zero_mul, le_refl]⟩⟩
  add_mem' {a b} ha hb := ⟨fun α => by
      obtain ⟨g, hg, e⟩ := ha.1 α
      obtain ⟨g', hg', e'⟩ := hb.1 α
      exact ⟨g + g', hg.add hg', fun z => by simp only [Pi.add_apply, e, e']⟩,
    fun K hK hKU ε hε => by
      obtain ⟨C, hC⟩ := ha.2 K hK hKU ε hε
      obtain ⟨C', hC'⟩ := hb.2 K hK hKU ε hε
      refine ⟨C + C', fun α z hz => ?_⟩
      have h := add_le_add (hC α z hz) (hC' α z hz)
      rw [← add_mul, ← add_mul] at h
      exact (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans h⟩
  smul_mem' c a ha := ⟨fun α => by
      obtain ⟨g, hg, e⟩ := ha.1 α
      exact ⟨c • g, hg.const_smul c, fun z => by simp only [Pi.smul_apply, e]⟩,
    fun K hK hKU ε hε => by
      obtain ⟨C, hC⟩ := ha.2 K hK hKU ε hε
      refine ⟨‖c‖ * C, fun α z hz => ?_⟩
      rw [Pi.smul_apply, Pi.smul_apply, norm_smul, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC α z hz) (norm_nonneg c)⟩

end Complex
