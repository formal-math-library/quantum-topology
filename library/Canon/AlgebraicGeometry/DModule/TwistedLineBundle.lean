import Canon.AlgebraicGeometry.DModule.Twisted
import Canon.AlgebraicGeometry.Stack.Artin
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.TwoSidedIdeal.Operations

noncomputable section

open CategoryTheory

open scoped Manifold ContDiff

universe u w

namespace AlgebraicGeometry

/-- A line bundle (invertible `O`-module) on `X = colim Spec A_n` (transition maps
`f_n : A_{n+1} → A_n`, arbitrary ring maps): an invertible `A_n`-module `L_n` on each `Spec A_n`,
with `A_n ⊗_{A_{n+1}} L_{n+1} ≅ L_n`. Surjectivity of `f_n` (closed embeddings) is not imposed,
so `X` need not be an ind-scheme; the structure is a compatible system along any such tower.
This is the ind-affine ℵ₀ case only: a tower of commutative rings indexed by ℕ; the affine
Grassmannian is ind-projective, not ind-affine, and is not covered; the general case needs
invertible modules P_{Xα} on a directed system of schemes Xα with identifications
i*_{αβ} P_{Xβ} = P_{Xα} satisfying transitivity, a carrier that is missing here.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.11.3.
Catalogue: rt-def-line-bundle. -/
structure IndLineBundle (A : ℕ → CommRingCat.{u}) (f : ∀ n, A (n + 1) ⟶ A n) where
  /-- The restriction `L_n` of the line bundle to `Spec A_n`. -/
  L (n : ℕ) : ModuleCat.{u} (A n)
  /-- Each `L_n` is an invertible `A_n`-module. -/
  invertible (n : ℕ) : Module.Invertible (A n) (L n)
  /-- The base change isomorphism `A_n ⊗_{A_{n+1}} L_{n+1} ≅ L_n`. -/
  transition (n : ℕ) : (ModuleCat.extendScalars (f n).hom).obj (L (n + 1)) ≅ L n

end AlgebraicGeometry

namespace Module

variable (k A L : Type*) [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup L] [Module A L]
  [Module k L] [IsScalarTower k A L]

/-- Differential operators on the `A`-module `L` of order `< n`: nothing for `n = 0`; for
`n + 1`, the `k`-linear `P : L → L` all of whose commutators `[P, a] = P ∘ a - a ∘ P`
(`a ∈ A`) have order `< n`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.11.11.a.
Catalogue: rt-con-differential-operators-acting-line-bundle. -/
def diffOpOrderLT : ℕ → Submodule k (Module.End k L)
  | 0 => ⊥
  | n + 1 =>
    { carrier := {P | ∀ a : A, P * DistribSMul.toLinearMap k L a -
        DistribSMul.toLinearMap k L a * P ∈ diffOpOrderLT n}
      add_mem' := fun hP hQ a => by
        simpa only [add_mul, mul_add, add_sub_add_comm] using add_mem (hP a) (hQ a)
      zero_mem' := fun a => by simpa only [zero_mul, mul_zero, sub_self] using zero_mem _
      smul_mem' := fun c P hP a => by
        simpa only [smul_mul_assoc, mul_smul_comm, smul_sub] using Submodule.smul_mem _ c (hP a) }

/-- The Diff-algebra `D_L = Diff(L, L)` of differential operators acting on `L` (for a line
bundle, `D_L = L ⊗ D_X ⊗ L^{⊗ -1}`): the operators of some finite order, a `k`-subalgebra of
`End_k(L)`.
This is only the affine-scheme level Diff(L, L); the algebra D_L on an IndLineBundle,
lim Diff(L_Y, M(Y) ⊗ L_Y), is not defined here and needs a module version of
Algebra.diffOpAlong.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.11.11.a.
Catalogue: rt-con-differential-operators-acting-line-bundle. -/
def diffOp : Subalgebra k (Module.End k L) :=
  have mono : Monotone (diffOpOrderLT k A L) := monotone_nat_of_le_succ fun n => by
    induction n with
    | zero => exact bot_le
    | succ n ih => exact fun P hP a => ih (hP a)
  have key (s : ℕ) : ∀ m n, m + n = s → ∀ P Q : Module.End k L,
      P ∈ diffOpOrderLT k A L (m + 1) → Q ∈ diffOpOrderLT k A L (n + 1) →
      P * Q ∈ diffOpOrderLT k A L (s + 1) := by
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro m n hs P Q hP hQ a
      rw [show P * Q * DistribSMul.toLinearMap k L a - DistribSMul.toLinearMap k L a * (P * Q) =
        P * (Q * DistribSMul.toLinearMap k L a - DistribSMul.toLinearMap k L a * Q) +
        (P * DistribSMul.toLinearMap k L a - DistribSMul.toLinearMap k L a * P) * Q by
          noncomm_ring]
      refine add_mem ?_ ?_
      · rcases n with _ | n
        · rw [(Submodule.mem_bot k).1 (hQ a), mul_zero]; exact zero_mem _
        · subst hs; exact ih (m + n) (by omega) m n rfl P _ hP (hQ a)
      · rcases m with _ | m
        · rw [(Submodule.mem_bot k).1 (hP a), zero_mul]; exact zero_mem _
        · convert ih (m + n) (by omega) m n rfl _ Q (hP a) hQ using 2; omega
  { carrier := {P | ∃ n, P ∈ diffOpOrderLT k A L n}
    mul_mem' := fun ⟨m, hP⟩ ⟨n, hQ⟩ =>
      ⟨_, key _ m n rfl _ _ (mono m.le_succ hP) (mono n.le_succ hQ)⟩
    add_mem' := fun ⟨m, hP⟩ ⟨n, hQ⟩ =>
      ⟨max m n, add_mem (mono (le_max_left m n) hP) (mono (le_max_right m n) hQ)⟩
    algebraMap_mem' := fun c => ⟨1, fun a => by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
        sub_self]
      exact zero_mem _⟩ }

end Module

namespace Algebra

section DiffOpRing

variable (R A Λ : Type*) [CommRing R] [CommRing A] [Algebra R A] [Ring Λ] [Algebra R Λ]

/-- A sheaf of rings of differential operators on `X` over `S` in Simpson's sense (on sections
over `X`): `Λ` with `ι : O_X → Λ` (`O_S` central), an exhaustive multiplicative filtration with
`Λ_0 = ι(O_X)`, left and right `O_X`-structures equal on `Gr_i Λ`, `Gr_i Λ` finitely generated
over `O_X`, and `Gr Λ` generated by `Gr_1 Λ`. Finite generation of `Gr_{i+1} Λ` gives coherence
only under noetherian hypotheses, which are not imposed here (`A` is any commutative ring).
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety I, §5, unnumbered (p. 65, prose).
Catalogue: rt-def-sheaf-rings-differential-operators. -/
structure DiffOpRing where
  /-- The structure map `O_X → Λ`. -/
  ι : A →ₐ[R] Λ
  /-- The filtration `Λ_i`. -/
  F : ℕ → Submodule R Λ
  /-- `Λ_i ⊆ Λ_{i+1}`. -/
  mono : Monotone F
  /-- `Λ_i Λ_j ⊆ Λ_{i+j}`. -/
  mul_le (i j : ℕ) : F i * F j ≤ F (i + j)
  /-- `Λ = ⋃ Λ_i`. -/
  exhaustive (x : Λ) : ∃ i, x ∈ F i
  /-- `Λ_0 = ι(O_X)`. -/
  zero_eq : F 0 = LinearMap.range ι.toLinearMap
  /-- The left and right `O_X`-structures on `Gr_{i+1} Λ` agree. -/
  commutator_mem (i : ℕ) (a : A) (x : Λ) : x ∈ F (i + 1) → ι a * x - x * ι a ∈ F i
  /-- `Gr_{i+1} Λ` is a finitely generated `O_X`-module. -/
  fg_gr (i : ℕ) : ∃ s : Finset Λ, (s : Set Λ) ⊆ F (i + 1) ∧
    F (i + 1) ≤ Submodule.span R {y | ∃ a, ∃ x ∈ s, y = ι a * x} ⊔ F i
  /-- `Gr Λ` is generated by `Gr_1 Λ`. -/
  gen (i : ℕ) : F (i + 1) ≤ F 1 * F i ⊔ F i

/-- Simpson's notion in the analytic setting, on sections over a complex manifold `N` (an open
of `X`; `IsManifold I ω N`): `DiffOpRing` over `ℂ` with `O_X = C^ω(N, ℂ)`, the holomorphic
functions.
`N` is meant to be a Stein open (e.g. `ℂ`, any open of `ℂ`, `ℂⁿ`), where the sections determine
the sheaf (Cartan's theorems A and B). Mathlib has no Stein manifolds, so this is not enforced.
For non-Stein `N` the structure does not represent the sheaf: for compact connected `N`,
`C^ω(N) = ℂ` and it collapses to a filtered `ℂ`-algebra with `Λ_0 = ℂ`.
See more: Simpson, Moduli of representations of the fundamental group of a smooth projective
variety I, §5, unnumbered (p. 65, prose).
Catalogue: rt-def-sheaf-rings-differential-operators. -/
abbrev AnalyticDiffOpRing {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace H] (I : ModelWithCorners ℂ E H) (N : Type*) [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ω N] (Λ : Type*) [Ring Λ] [Algebra ℂ Λ] :=
  DiffOpRing ℂ C^ω⟮I, N; 𝓘(ℂ, ℂ), ℂ⟯ Λ

end DiffOpRing

section TwistedDiffOp

variable (k A Λ : Type*) [CommRing k] [CommRing A] [Algebra k A] [Ring Λ] [Algebra k Λ]
  [Module.Projective A (Derivation k A A)] [Module.Finite A (Derivation k A A)]

/-- A ring of twisted differential operators (tdo) on affine `X = Spec A` (smoothness is not
imposed; only `Θ_X` is finite projective over `A`, and no characteristic is imposed): an almost
polynomial `Λ` with `Gr Λ ≅ Sym_A Θ_X` whose principal symbol is the anchor: if `σ_1(x) = ξ`
then `[x, ι a] = ι(ξ a)`. The Grothendieck ring `diffOp k A` (the `D_X` of this file) is an
untwisted case only when its `Gr` is `Sym_A Θ_X`; in characteristic `p` this fails in general,
and no instance with `Λ = diffOp k A` is given here.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.11.11.
See more: Ben-Zvi–Nadler, Betti spectral gluing, §2.2.4, unnumbered.
See more: Bezrukavnikov–Mirković–Rumynin, Localization of modules for a semisimple Lie algebra in
prime characteristic, §2.3, unnumbered.
Catalogue: rt-def-twisted-differential-operators. -/
structure TwistedDiffOp extends AlmostPolynomial k A Λ (Derivation k A A) where
  /-- The anchor: the commutator with `O_X` of an operator of order `≤ 1` is its symbol's
  action. -/
  commutator_ι (x : F 1) (ξ : Derivation k A A) (a : A)
    (hx : symbol 1 x = SymmetricAlgebra.ι A _ ξ) : (x : Λ) * ι a - ι a * x = ι (ξ a)

end TwistedDiffOp

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]

/-- `O_X → D_X`, `a ↦` multiplication by `a`, an operator of order `0`.
See more: Bernstein, Algebraic theory of D-modules, §2.1(a), unnumbered.
Catalogue: rt-def-d-module-coherent-o-x. -/
def diffOpOfFun : A →ₐ[k] diffOp k A :=
  (Algebra.lmul k A).codRestrict (diffOp k A) fun a => Submodule.mem_iSup_of_mem 1 <|
    (mem_diffOpOrderLT_succ _ _ _).2 fun b => by
      rw [diffOpOrderLT_zero, Submodule.mem_bot]
      ext x
      simp only [diffOpCommutator, AlgHom.coe_id, id_eq, LinearMap.sub_apply, LinearMap.coe_comp,
        Function.comp_apply, LinearMap.mulLeft_apply, Algebra.coe_lmul_eq_mul,
        LinearMap.mul_apply', mul_left_comm, sub_self, LinearMap.zero_apply]

/-- Coherent `D_X`-modules on affine `X = Spec A`: (locally) finitely generated over `D_X`; on
affine `X`, finitely generated over `Γ(X, D_X)`. `Coh(D_X)` is `CoherentDModuleCat`.
See more: Bernstein, Algebraic theory of D-modules, §2.6, unnumbered.
See more: Miličić, Lectures on algebraic theory of D-modules, §2, unnumbered, pp. 79 and 80.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.4.2, unnumbered.
Catalogue: rt-def-coherent-d-module. -/
def coherentDModule : ObjectProperty (ModuleCat.{w} (diffOp k A)) :=
  fun M => Module.Finite (diffOp k A) M

/-- The category `Coh(D_X)` of coherent `D_X`-modules, a full subcategory of `D_X`-modules.
Affine X = Spec A only: finitely generated modules over the global differential operators; the
printed notion, locally finitely generated sheaves of D_X-modules on a variety X, needs sheaves
of D_X-modules, a carrier that is missing here.
The BZSV line is a mention only: D^coh(X) contains D_X[1] and has nonzero Ext groups as homs,
which this category lacks.
See more: Bernstein, Algebraic theory of D-modules, §2.6, unnumbered.
See more: Miličić, Lectures on algebraic theory of D-modules, §2, unnumbered, pp. 79 and 80.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.4.2, unnumbered.
Catalogue: rt-def-coherent-d-module. -/
abbrev CoherentDModuleCat := (coherentDModule.{w} k A).FullSubcategory

/-- `O`-coherent `D_X`-modules on affine `X = Spec A`: finitely generated over `O_X` (acting
through `diffOpOfFun`).
Affine X = Spec A only; for a sheaf F of D_X-modules on a variety X the printed condition is that
Γ(U_i, F) is finitely generated over Γ(U_i, O_X) on an affine open cover U_i, which reuses this
property on each chart and is not stated here.
See more: Bernstein, Algebraic theory of D-modules, §2.1(a), unnumbered.
Catalogue: rt-def-d-module-coherent-o-x. -/
def oCoherentDModule : ObjectProperty (ModuleCat.{w} (diffOp k A)) :=
  fun M => Module.Finite A ((ModuleCat.restrictScalars (diffOpOfFun k A).toRingHom).obj M)

variable (B : Type*) [CommRing B] [Algebra k B]

/-- The structure maps used here of a smooth affine groupoid `R = Spec B ⇉ U = Spec A`
presenting a stack `Y = [U/R]`: pullbacks along source, target and unit, with
`unit ≫ src = unit ≫ tgt = id`, and `src` smooth. Only this reflexive graph is recorded:
composition and inverse of the groupoid are not.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.3.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
structure AffineReflexiveGraph where
  /-- `src^* : O(U) → O(R)`. -/
  s : A →ₐ[k] B
  /-- `tgt^* : O(U) → O(R)`. -/
  t : A →ₐ[k] B
  /-- `unit^* : O(R) → O(U)`. -/
  e : B →ₐ[k] A
  /-- `unit ≫ src = id`. -/
  e_s (a : A) : e (s a) = a
  /-- `unit ≫ tgt = id`. -/
  e_t (a : A) : e (t a) = a
  /-- `src : R → U` is smooth (`U → Y` is a smooth atlas). -/
  s_smooth : s.toRingHom.Smooth

variable {k A B}

/-- A tangent field to `R` along the unit section, vertical for `src`: `δ : O(R) → O(U)` with
`δ(bb') = e(b)δ(b') + e(b')δ(b)` and `δ ∘ s = 0`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.3.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
structure AffineReflexiveGraph.VerticalDerivation (G : AffineReflexiveGraph k A B) where
  /-- The underlying `k`-linear map. -/
  toLinearMap : B →ₗ[k] A
  /-- The Leibniz rule along the unit. -/
  leibniz (b b' : B) : toLinearMap (b * b') = G.e b * toLinearMap b' + G.e b' * toLinearMap b
  /-- Verticality for `src`. -/
  map_s (a : A) : toLinearMap (G.s a) = 0

/-- The image of `Θ_{U/Y} → Θ_U` in `End_k(A)`: the vector fields `ξ_δ = δ ∘ t` on `U` tangent
to the fibres of `U → Y`, i.e. the range of `anchor`. It is not the module `Θ_{U/Y}` (that is
`VerticalDerivation` with its `A`-module structure): the arrow need not be injective (for
`Y = B𝔾_a`, `U = Spec k`, it is `0` on a free module of rank one).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.3.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
def AffineReflexiveGraph.relTangent (G : AffineReflexiveGraph k A B) : Set (Module.End k A) :=
  {ξ | ∃ δ : G.VerticalDerivation, ξ = δ.toLinearMap ∘ₗ G.t.toLinearMap}

/-- The left ideal `D_U Θ_{U/Y}` of `D_U` (typed through `Ring` so that the quotient
elaborates).
This is the global-sections value for S = Spec A with S ×_Y S = Spec B affine, not the sheaf I
on S_ét for S ∈ Y_sm.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.3.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
def AffineReflexiveGraph.diffOpIdeal (G : AffineReflexiveGraph k A B) :
    @Submodule (diffOp k A) (diffOp k A) Ring.toSemiring
      (diffOp k A).toRing.toAddCommGroup.toAddCommMonoid Semiring.toModule :=
  Submodule.span _ {P | (P : Module.End k A) ∈ G.relTangent}

/-- `(D_Y)_U = D_U / D_U Θ_{U/Y}`, the value of `D_Y` on the atlas, a left `D_U`-module.
This is the value D_S / I on one affine S = Spec A with S ×_Y S = Spec B affine; the
isomorphisms φ*((D_Y)_{S'}) ≅ (D_Y)_S for morphisms in Y_sm and the resulting O_Y-module are not
given, since maps of affine reflexive graphs are not defined here.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.3.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
abbrev AffineReflexiveGraph.StackDModule (G : AffineReflexiveGraph k A B) :=
  diffOp k A ⧸ G.diffOpIdeal

/-- The normaliser `{P ∈ D_U | I · P ⊆ I}` of a left ideal `I` of `D_U`, a subring of `D_U` in
which `I` is a two-sided ideal (`D̃_U` for `I = D_U Θ_{U/Y}`, and its twisted analogue).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.3.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
def diffOpNormalizerOf (I : @Submodule (diffOp k A) (diffOp k A) Ring.toSemiring
      (diffOp k A).toRing.toAddCommGroup.toAddCommMonoid Semiring.toModule) :
    Subring (diffOp k A) where
  carrier := {P | ∀ Q ∈ I, Q * P ∈ I}
  mul_mem' {P P'} hP hP' Q hQ := by
    rw [← mul_assoc]
    exact hP' _ (hP Q hQ)
  one_mem' Q hQ := by rwa [mul_one]
  add_mem' {P P'} hP hP' Q hQ := by
    rw [mul_add]
    exact add_mem (hP Q hQ) (hP' Q hQ)
  zero_mem' Q _ := by
    rw [mul_zero]
    exact zero_mem _
  neg_mem' {P} hP Q hQ := by
    convert neg_mem (hP Q hQ) using 1
    exact Subtype.ext (mul_neg (Q : Module.End k A) (P : Module.End k A))

/-- A left ideal `I` of `D_U` as a two-sided ideal of its normaliser `diffOpNormalizerOf I`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.3.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
def normalizerIdealOf (I : @Submodule (diffOp k A) (diffOp k A) Ring.toSemiring
      (diffOp k A).toRing.toAddCommGroup.toAddCommMonoid Semiring.toModule) :
    TwoSidedIdeal (diffOpNormalizerOf I) :=
  TwoSidedIdeal.mk' {P | (P : diffOp k A) ∈ I} (zero_mem I)
    (fun hx hy => show _ ∈ I from add_mem hx hy)
    (fun hx => show _ ∈ I from neg_mem hx)
    (fun {x _} hy => I.smul_mem (x : diffOp k A) hy)
    (fun {x y} hx => y.2 (x : diffOp k A) hx)

/-- The normaliser `D̃_U = {P ∈ D_U | D_U Θ_{U/Y} · P ⊆ D_U Θ_{U/Y}}` of the left ideal
`D_U Θ_{U/Y}`, a subring of `D_U` in which `D_U Θ_{U/Y}` is a two-sided ideal.
This is the normaliser of Γ(U, I) for affine U ∈ Y_sm with affine U ×_Y U; its equality with
Γ(U, D̃_U) is not proved here; it is not the sheaf on S_ét; the form for an arbitrary left
ideal is `diffOpNormalizerOf`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.3.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
def AffineReflexiveGraph.diffOpNormalizer (G : AffineReflexiveGraph k A B) :
    Subring (diffOp k A) :=
  diffOpNormalizerOf G.diffOpIdeal

/-- `D_U Θ_{U/Y}` as a two-sided ideal of the normaliser `D̃_U`.
A helper for the quotient D̃_S / I, not a notion defined in the source; the form for an
arbitrary left ideal is `normalizerIdealOf`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.3.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
def AffineReflexiveGraph.normalizerIdeal (G : AffineReflexiveGraph k A B) :
    TwoSidedIdeal G.diffOpNormalizer :=
  normalizerIdealOf G.diffOpIdeal

/-- The value `D̃_U / D_U Θ_{U/Y}` on the atlas of the sheaf of associative algebras `D_Y`
(the equality `= (D_U / D_U Θ_{U/Y})^{Θ_{U/Y}}` is not proved here), a ring.
This is the normaliser of Γ(S, I) modulo Γ(S, I) (BD §1.1.3, p. 7) over one affine
S = Spec A in Y_sm with S ×_Y S = Spec B affine. Its equality with Γ(S, (𝒟_Y)_S) = D̃_S/I is
not proved here. It is not the sheaf 𝒟_Y. The sheaf on S_ét and its identification with the
sheaf-theoretic inverse image of (𝒟_Y)_{S'} are not recorded. Since D̃_S/I is not
quasi-coherent, these sections do not determine it (not proved here). The right action of this
ring on D_U / I and the identification with the opposite of End_{D_U}(D_U / I) are
`exists_stackDiffOpAlgebra_ringEquiv_endOp`; the sheaf of algebras on Y_sm is not given.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.3.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
abbrev AffineReflexiveGraph.StackDiffOpAlgebra (G : AffineReflexiveGraph k A B) :=
  G.normalizerIdeal.ringCon.Quotient

/-- `D_U (ξ_δ - c δ(g))` for `L^c`, `L` on `Y` trivial on `U` with descent datum `s^*L ≅ t^*L`
given by a unit `g ∈ O(R)ˣ` normalised by `e(g) = 1` (invariant sections `f` satisfy
`t^* f = g s^* f`), so `D_{U,L} = D_U`. The cocycle condition on `g` is not recorded.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.6.
Catalogue: rt-con-distinguished-twisted-d-module-d-y-l. -/
def AffineReflexiveGraph.twistedDiffOpIdeal (G : AffineReflexiveGraph k A B) (g : Bˣ)
    (_hg : G.e g = 1) (c : k) :
    @Submodule (diffOp k A) (diffOp k A) Ring.toSemiring
      (diffOp k A).toRing.toAddCommGroup.toAddCommMonoid Semiring.toModule :=
  Submodule.span _ {P | ∃ δ : G.VerticalDerivation, (P : Module.End k A) =
    δ.toLinearMap ∘ₗ G.t.toLinearMap - LinearMap.mulLeft k (c • δ.toLinearMap g)}

/-- `D_{Y,L^c}` on the atlas: `D_U / D_U (ξ_δ - c δ(g))`, a left `D_U`-module.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.6.
Catalogue: rt-con-distinguished-twisted-d-module-d-y-l. -/
abbrev AffineReflexiveGraph.TwistedStackDModule (G : AffineReflexiveGraph k A B) (g : Bˣ)
    (hg : G.e g = 1) (c : k) :=
  diffOp k A ⧸ G.twistedDiffOpIdeal g hg c

/-- The value on the atlas of the sheaf of associative algebras `D_{Y,L^c}`: the normaliser of
`D_U (ξ_δ - c δ(g))` modulo that left ideal (as `StackDiffOpAlgebra` for `D_Y`), a ring.
This is the normaliser quotient on one affine chart; its equality with the sections of the sheaf
is not proved here. Its right action on the quotient of D_U by the twisted left ideal and the
identification with the opposite endomorphism ring are the case I = `twistedDiffOpIdeal` of
`Algebra.exists_normalizerQuotient_ringEquiv_endOp`; the sheaf on Y_sm is not given.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.6.
Catalogue: rt-con-distinguished-twisted-d-module-d-y-l. -/
abbrev AffineReflexiveGraph.TwistedStackDiffOpAlgebra (G : AffineReflexiveGraph k A B) (g : Bˣ)
    (hg : G.e g = 1) (c : k) :=
  (normalizerIdealOf (G.twistedDiffOpIdeal g hg c)).ringCon.Quotient

/-- The ideal of `Sym_A Θ_U = O(T^*U)` generated by `Θ_{U/Y}`: the functions vanishing on
`T^*Y ×_Y U`.
These are the sections over an affine S ∈ Y_sm with S ×_Y S affine, not the sheaf of ideals
I^cl = (Sym Θ_S) Θ_{S/Y} in Sym Θ_S.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.2.
Catalogue: rt-con-algebra-symbols-stack. -/
def AffineReflexiveGraph.symbolIdeal (G : AffineReflexiveGraph k A B) :
    Ideal (SymmetricAlgebra A (Derivation k A A)) :=
  Ideal.span {x | ∃ ξ : Derivation k A A, (ξ : Module.End k A) ∈ G.relTangent ∧
    x = SymmetricAlgebra.ι A _ ξ}

/-- `Sym_A Θ_U / (Θ_{U/Y}) = O(T^*Y ×_Y U)`, the pre-reduction value on the atlas of the
algebra of symbols (the Poisson bracket and the `Θ_{U/Y}`-invariants giving
`(P_Y)_U` are not defined).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.2.
Catalogue: rt-con-algebra-symbols-stack. -/
abbrev AffineReflexiveGraph.Symbol (G : AffineReflexiveGraph k A B) :=
  SymmetricAlgebra A (Derivation k A A) ⧸ G.symbolIdeal

namespace AffineReflexiveGraph.VerticalDerivation

variable {G : AffineReflexiveGraph k A B}

/-- The zero vertical derivation.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.2 (auxiliary; the notion in the source is the `A`-module `Θ_{U/Y}`, `instModule`).
Catalogue: rt-con-sheaf-differential-operators-stack. -/
instance instZero : Zero G.VerticalDerivation :=
  ⟨⟨0, fun _ _ => by simp only [LinearMap.zero_apply, mul_zero, add_zero], fun _ => rfl⟩⟩

/-- The sum of two vertical derivations.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.2 (auxiliary; the printed notion is the `A`-module `Θ_{U/Y}`, `instModule`).
Catalogue: rt-con-sheaf-differential-operators-stack. -/
instance instAdd : Add G.VerticalDerivation :=
  ⟨fun δ δ' => ⟨δ.toLinearMap + δ'.toLinearMap, fun b b' => by
    simp only [LinearMap.add_apply, δ.leibniz, δ'.leibniz, mul_add]; abel,
    fun a => by simp only [LinearMap.add_apply, δ.map_s, δ'.map_s, add_zero]⟩⟩

/-- The negative of a vertical derivation.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.2 (auxiliary; the printed notion is the `A`-module `Θ_{U/Y}`, `instModule`).
Catalogue: rt-con-sheaf-differential-operators-stack. -/
instance instNeg : Neg G.VerticalDerivation :=
  ⟨fun δ => ⟨-δ.toLinearMap, fun b b' => by
    simp only [LinearMap.neg_apply, δ.leibniz, neg_add, mul_neg],
    fun a => by simp only [LinearMap.neg_apply, δ.map_s, neg_zero]⟩⟩

/-- The difference of two vertical derivations.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.2 (auxiliary; the printed notion is the `A`-module `Θ_{U/Y}`, `instModule`).
Catalogue: rt-con-sheaf-differential-operators-stack. -/
instance instSub : Sub G.VerticalDerivation :=
  ⟨fun δ δ' => ⟨δ.toLinearMap - δ'.toLinearMap, fun b b' => by
    simp only [LinearMap.sub_apply, δ.leibniz, δ'.leibniz, mul_sub]; abel,
    fun a => by simp only [LinearMap.sub_apply, δ.map_s, δ'.map_s, sub_zero]⟩⟩

/-- Scalar multiples of a vertical derivation, `(c • δ)(b) = c • δ(b)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.2 (auxiliary; the printed notion is the `A`-module `Θ_{U/Y}`, `instModule`).
Catalogue: rt-con-sheaf-differential-operators-stack. -/
instance instSMul {S : Type*} [Monoid S] [DistribMulAction S A] [SMulCommClass k S A]
    [SMulCommClass S A A] : SMul S G.VerticalDerivation :=
  ⟨fun c δ => ⟨c • δ.toLinearMap, fun b b' => by
    simp only [LinearMap.smul_apply, δ.leibniz, smul_add, mul_smul_comm],
    fun a => by simp only [LinearMap.smul_apply, δ.map_s, smul_zero]⟩⟩

theorem toLinearMap_injective :
    Function.Injective (toLinearMap : G.VerticalDerivation → B →ₗ[k] A) :=
  fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by congr

/-- The additive group of vertical derivations.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.2 (auxiliary; the printed notion is the `A`-module `Θ_{U/Y}`, `instModule`).
Catalogue: rt-con-sheaf-differential-operators-stack. -/
instance instAddCommGroup : AddCommGroup G.VerticalDerivation :=
  toLinearMap_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

end AffineReflexiveGraph.VerticalDerivation

/-- `Θ_{U/Y}`, the relative tangent sheaf, on sections over the atlas: the vertical derivations
`G.VerticalDerivation` as an `A`-module, `(a • δ)(b) = a • δ(b)`. Not claimed: that it is finite
projective over `A` (the source states that this sheaf is locally free).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.2.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
instance AffineReflexiveGraph.VerticalDerivation.instModule (G : AffineReflexiveGraph k A B) :
    Module A G.VerticalDerivation :=
  VerticalDerivation.toLinearMap_injective.module A
    ⟨⟨VerticalDerivation.toLinearMap, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl

/-- The printed arrow `Θ_{U/Y} → Θ_U`, `δ ↦ ξ_δ = δ ∘ t`, on sections: `A`-linear; its range is
`relTangent`. It need not be injective (the sequence prints no `0` on the left).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.2.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
def AffineReflexiveGraph.anchor (G : AffineReflexiveGraph k A B) :
    G.VerticalDerivation →ₗ[A] Derivation k A A where
  toFun δ := Derivation.mk' (δ.toLinearMap ∘ₗ G.t.toLinearMap) fun a a' => by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      δ.leibniz, G.e_t, smul_eq_mul]
  map_add' _ _ := Derivation.ext fun _ => rfl
  map_smul' _ _ := Derivation.ext fun _ => rfl

end Algebra

namespace AlgebraicGeometry.ArtinStack

variable {k : Type u} [CommRing k] (𝒳 : ArtinStack (Spec (CommRingCat.of k)))

/-- `O(U) = Γ(U, O_U)` of the atlas of a stack over `Spec k`, a `k`-algebra through `U → Spec k`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.1.3.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
instance algebraObj : Algebra k Γ(𝒳.obj, ⊤) :=
  (𝒳.toBase.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).toAlgebra

/-- `O(R) = Γ(R, O_R)` of the arrows of a stack over `Spec k`, a `k`-algebra through
`src ≫ (U → Spec k)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, §1.1.3.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
instance algebraArr : Algebra k Γ(𝒳.arr, ⊤) :=
  ((𝒳.src ≫ 𝒳.toBase).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).toAlgebra

/-- The presentation `R ⇉ U` of an Artin stack over `Spec k` with affine `U` and `R`, on global
sections: `s`, `t`, `e` are `Γ` of `src`, `tgt`, `unit`, and `src` smooth gives `s` smooth
(Mathlib's `HasRingHomProperty @Smooth RingHom.Smooth`). Composition and inverse are forgotten.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, §1.1.3.
Catalogue: rt-con-sheaf-differential-operators-stack. -/
def toAffineReflexiveGraph [IsAffine 𝒳.obj] [IsAffine 𝒳.arr] :
    Algebra.AffineReflexiveGraph k Γ(𝒳.obj, ⊤) Γ(𝒳.arr, ⊤) where
  s := { toRingHom := 𝒳.src.appTop.hom, commutes' := fun _ => rfl }
  t :=
    { toRingHom := 𝒳.tgt.appTop.hom
      commutes' := fun c => by
        change (𝒳.tgt ≫ 𝒳.toBase).appTop.hom _ = (𝒳.src ≫ 𝒳.toBase).appTop.hom _
        rw [𝒳.src_toBase] }
  e :=
    { toRingHom := 𝒳.unit.appTop.hom
      commutes' := fun c => by
        change (𝒳.unit ≫ 𝒳.src ≫ 𝒳.toBase).appTop.hom _ = 𝒳.toBase.appTop.hom _
        rw [← Category.assoc, 𝒳.unit_src, Category.id_comp] }
  e_s a := by
    change (𝒳.unit ≫ 𝒳.src).appTop.hom a = a
    rw [𝒳.unit_src]
    rfl
  e_t a := by
    change (𝒳.unit ≫ 𝒳.tgt).appTop.hom a = a
    rw [𝒳.unit_tgt]
    rfl
  s_smooth := HasRingHomProperty.appTop @Smooth 𝒳.src 𝒳.smooth_src

end AlgebraicGeometry.ArtinStack
