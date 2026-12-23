import Canon.Algebra.Lie.SLTwoTriple.Principal
import Canon.AlgebraicGeometry.Group.Reductive.AdjointQuotient.Gradation
import Canon.RingTheory.Coalgebra.Comodule
import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.RingTheory.Bialgebra.GroupLike

noncomputable section

open TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieSubalgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] (β : LinearMap.BilinForm K L)
  (hβ : β.lieInvariant L) (hnd : β.Nondegenerate) (Q : Set (LieSubalgebra K L))

/-- The Grothendieck–Springer resolution `g̃*_𝒬 = {(Z, 𝔮) | 𝔮 ∈ 𝒬, Z ∈ 𝔲_𝔮^⊥ ⊂ 𝔤*}` for a
class `𝒬` of parabolic subalgebras, `𝔲_𝔮 = 𝔮 ∩ 𝔮^⊥` the nilradical for the form `β` (its points).
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.6, unnumbered (in proof of Proposition 3.6.3).
Catalogue: rt-con-grothendieck-springer-resolution. -/
def coadjointGrothendieckSpringer (_ : β.lieInvariant L) (_ : β.Nondegenerate)
    (Q : Set (LieSubalgebra K L)) : Set (Module.Dual K L × LieSubalgebra K L) :=
  {p | p.2 ∈ Q ∧ p.1 ∈ (p.2.toSubmodule ⊓ β.orthogonal p.2.toSubmodule).dualAnnihilator}

/-- The forgetful map `g̃*_𝒬 → 𝔤*`, `(Z, 𝔮) ↦ Z`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.6, unnumbered (in proof of Proposition 3.6.3).
Catalogue: rt-con-grothendieck-springer-resolution. -/
def coadjointGrothendieckSpringerMap : coadjointGrothendieckSpringer β hβ hnd Q → Module.Dual K L :=
  fun p => p.1.1

/-- `Z ∈ 𝔤*` is `𝒬`-regular: `Z ∈ 𝔲_𝔮^⊥` (under `𝔤* ≅ 𝔤`, `Z ∈ 𝔮`) for finitely many `𝔮 ∈ 𝒬`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.6, unnumbered (in proof of Proposition 3.6.3).
Catalogue: rt-con-grothendieck-springer-resolution. -/
def IsCoadjointRegular (Z : Module.Dual K L) : Prop :=
  {q | (Z, q) ∈ coadjointGrothendieckSpringer β hβ hnd Q}.Finite

end LieSubalgebra

/-- The differential `dP(x) ∈ V*` of a polynomial function `P ∈ Sym V*` at `x ∈ V`: the `ε`-part
of `P(x + εξ)` (`ε² = 0`), computed in `K ⊕ V*` through `ℓ ↦ (ℓ(x), ℓ)`.
See more: ginzburg-perverse-loop-group, diagram (1.7.4), §1.7.
Catalogue: rt-con-maps-c-c-g-g-prim-d-c-g. -/
def Module.PolynomialFunctions.differentialAt {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (x : V) : Module.PolynomialFunctions K V →ₗ[K] Module.Dual K V :=
  TrivSqZeroExt.sndHom K (Module.Dual K V) ∘ₗ (SymmetricAlgebra.lift
    (Algebra.linearMap K (TrivSqZeroExt K (Module.Dual K V)) ∘ₗ Module.Dual.eval K V x +
      TrivSqZeroExt.inrHom K (Module.Dual K V))).toLinearMap

/-- The coadjoint invariants `K[𝔤*]^𝔤 ⊂ Sym((𝔤*)*)`: the `P` with `y·P = 0` for all `y ∈ 𝔤`, where
`y·` is the derivation extending the coadjoint action `φ ↦ ⁅y, φ⁆` on `(𝔤*)*`
(`Module.Dual.instLieModule`), i.e. `P ↦ P + ε·(y·P)` in `K[𝔤*][ε]` fixes `P`.
See more: ginzburg-perverse-loop-group, diagram (1.7.4), §1.7.
Catalogue: rt-con-maps-c-c-g-g-prim-d-c-g. -/
def LieAlgebra.coadjointInvariants (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    Subalgebra K (Module.PolynomialFunctions K (Module.Dual K L)) :=
  ⨅ y : L, AlgHom.equalizer
    (SymmetricAlgebra.lift
      ((TrivSqZeroExt.inlAlgHom K _ _).toLinearMap ∘ₗ SymmetricAlgebra.ι K _ +
        (TrivSqZeroExt.inrHom _ _).restrictScalars K ∘ₗ SymmetricAlgebra.ι K _ ∘ₗ
          LieModule.toEnd K L (Module.Dual K (Module.Dual K L)) y :
        Module.Dual K (Module.Dual K L) →ₗ[K]
          DualNumber (Module.PolynomialFunctions K (Module.Dual K L))))
    (TrivSqZeroExt.inlAlgHom K _ _)

/-- Ginzburg's `d : K[(𝔤^∨)*]^{G^∨} → 𝔞 ⊂ 𝔤^∨`, `P ↦ dP(x)`, for `𝔤 = 𝔤^∨` with pinning `b`, `x`
the regular nilpotent `b.pinningNilpotent ∈ 𝔤*`, `P` coadjoint-invariant, `(𝔤*)* = 𝔤`.
See more: ginzburg-perverse-loop-group, diagram (1.7.4), §1.7.
Catalogue: rt-con-maps-c-c-g-g-prim-d-c-g. -/
def LieAlgebra.Basis.principalDifferential {ι K L : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    [LieRing L] [LieAlgebra K L] [Module.IsReflexive K L] {H : LieSubalgebra K L}
    (b : LieAlgebra.Basis ι H) : LieAlgebra.coadjointInvariants K L →ₗ[K] L :=
  (Module.evalEquiv K L).symm.toLinearMap ∘ₗ
    Module.PolynomialFunctions.differentialAt b.pinningNilpotent ∘ₗ
      (LieAlgebra.coadjointInvariants K L).val.toLinearMap

/-- The primitive elements `{h | Δh = 1 ⊗ h + h ⊗ 1}` of a bialgebra (`prim ⊂ H*(Ω)`): the
`(1, 1)`-skew-primitive elements.
See more: ginzburg-perverse-loop-group, diagram (1.7.4), §1.7.
Catalogue: rt-con-maps-c-c-g-g-prim-d-c-g. -/
abbrev Bialgebra.primitive (K H : Type*) [CommRing K] [Ring H] [Bialgebra K H] : Submodule K H :=
  Coalgebra.skewPrimitive K (1 : GroupLike K H) 1

namespace LieAlgebra

variable {R D n : Type*} [CommRing R] [Ring D] [Algebra R D] [AddCommGroup n] [Module R n]

/-- The left ideal `D·{l(u) − ψ(u) | u ∈ 𝔫}` of a map `l : 𝔫 → D` twisted by `ψ : 𝔫 → R`.
See more: bezrukavnikov-finkelberg-equivariant-satake, p. 6, prose.
Catalogue: rt-def-left-ideal-i. -/
def whittakerIdeal (l : n →ₗ[R] D) (ψ : Module.Dual R n) : Submodule D D :=
  Submodule.span D (Set.range fun u => l u - algebraMap R D (ψ u))

/-- `I_ψ ⊂ D_ℏ(Ǧ)`, generated by `l(u) − ψ(u)` and `r(u) + ψ(u)`, `u ∈ ň⁻`, for the left and right
actions `l, r` of `ň⁻` (over `R = k[ℏ]`) and the character `ψ`.
See more: bezrukavnikov-finkelberg-equivariant-satake, p. 6, prose.
Catalogue: rt-def-left-ideal-i. -/
def leftRightWhittakerIdeal (l r : n →ₗ[R] D) (ψ : Module.Dual R n) : Submodule D D :=
  whittakerIdeal l ψ ⊔ whittakerIdeal r (-ψ)

variable (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]

/-- `Ψ_fin(U𝔤) = U𝔤 ⊗_{U𝔫} K_ψ = U𝔤 ⧸ U𝔤·{x − ψ(x) | x ∈ 𝔫}`, a left `U𝔤`-module.
See more: raskin-w-algebras-whittaker, §1.4, unnumbered.
Catalogue: rt-def-finite-w-algebra. -/
abbrev WhittakerModule (𝔫 : LieSubalgebra K L) (ψ : Module.Dual K 𝔫) : Type _ :=
  UniversalEnvelopingAlgebra K L ⧸
    whittakerIdeal ((UniversalEnvelopingAlgebra.ι K (L := L)).toLinearMap ∘ₗ 𝔫.incl.toLinearMap) ψ

/-- The finite W-algebra `W_fin = End_{𝔤-mod}(Ψ_fin(U𝔤))`.
See more: raskin-w-algebras-whittaker, §1.4, unnumbered.
Catalogue: rt-def-finite-w-algebra. -/
abbrev FiniteWAlgebra (𝔫 : LieSubalgebra K L) (ψ : Module.Dual K 𝔫) : Type _ :=
  Module.End (UniversalEnvelopingAlgebra K L) (WhittakerModule K L 𝔫 ψ)

end LieAlgebra

namespace PoissonAlgebra

variable {R A n : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup n] [Module R n]
  (P : PoissonAlgebra R A) (μ : n →ₗ[R] A) (l : Module.Dual R n)

/-- The ideal `I_l = (μ(x) − l(x))` of the level set `μ⁻¹(l)` of the comoment map `μ`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§3.7.14, unnumbered.
Catalogue: rt-def-gelfand-dickey-bracket. -/
def constraintIdeal : Ideal A := Ideal.span (Set.range fun x => μ x - algebraMap R A (l x))

/-- The subalgebra `N = {a | {μ(x), a} ∈ I_l}`: the functions whose restriction to `μ⁻¹(l)` is
invariant.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§3.7.14, unnumbered.
Catalogue: rt-def-gelfand-dickey-bracket. -/
def firstClass : Subalgebra R A where
  carrier := {a | ∀ x, P.bracket (μ x) a ∈ constraintIdeal μ l}
  mul_mem' ha hb x := by
    rw [P.leibniz]
    exact add_mem (Ideal.mul_mem_right _ _ (ha x)) (Ideal.mul_mem_left _ _ (hb x))
  add_mem' ha hb x := by rw [map_add]; exact add_mem (ha x) (hb x)
  algebraMap_mem' r x := by
    have h := P.leibniz (μ x) 1 1
    simp only [mul_one, one_mul] at h
    rw [Algebra.algebraMap_eq_smul_one, map_smul, left_eq_add.mp h, smul_zero]
    exact zero_mem _

/-- The reduction `N ⧸ (N ∩ I_l)`, a commutative `R`-algebra: functions on `N(K)\μ⁻¹(l)`
(`Op_𝔤(K)` for `Conn`).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§3.7.14, unnumbered.
Catalogue: rt-def-gelfand-dickey-bracket. -/
abbrev Reduction : Type _ :=
  P.firstClass μ l ⧸ (constraintIdeal μ l).comap (P.firstClass μ l).val

/-- The reduced Poisson algebra `N ⧸ (N ∩ I_l)`, `{[a], [b]} = [{a, b}]`: for the Poisson algebra of
`Conn = (ĝ ⊗ K)*_1`, `μ` the moment map of `N(K)` and `l ∈ Char^♮`, the Gelfand–Dickey bracket.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§3.7.14, unnumbered.
Catalogue: rt-def-gelfand-dickey-bracket. -/
def reducedBracket : PoissonAlgebra R (P.Reduction μ l) :=
  let I := constraintIdeal μ l
  let N := P.firstClass μ l
  let J : Ideal N := I.comap N.val
  let J' := J.restrictScalars R
  have anti (a b : A) : P.bracket a b = -P.bracket b a := by
    have h := P.bracket_self (a + b); simp only [map_add, LinearMap.add_apply, P.bracket_self,
      zero_add, add_zero] at h; exact eq_neg_of_add_eq_zero_right h
  have one (a : A) : P.bracket a 1 = 0 := by
    have h := P.leibniz a 1 1; simp only [mul_one, one_mul] at h; exact left_eq_add.mp h
  have key (b : A) (hb : b ∈ N) (i : A)
      (hi : i ∈ Submodule.span A (Set.range fun x => μ x - algebraMap R A (l x))) :
      P.bracket b i ∈ I := by
    induction hi using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨x, rfl⟩ := hg
      rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, one, smul_zero, sub_zero, anti]
      exact I.neg_mem (hb x)
    | zero => rw [map_zero]; exact I.zero_mem
    | add i j _ _ hi hj => rw [map_add]; exact I.add_mem hi hj
    | smul c i hi' hi =>
      rw [smul_eq_mul, P.leibniz]; exact I.add_mem (I.mul_mem_left _ hi') (I.mul_mem_left _ hi)
  have closed (a b : A) (ha : a ∈ N) (hb : b ∈ N) : P.bracket a b ∈ N := by
    intro x; rw [P.jacobi, anti (P.bracket (μ x) a) b]
    exact I.add_mem (I.neg_mem (key b hb _ (ha x))) (key a ha _ (hb x))
  let f : N →ₗ[R] N →ₗ[R] N := LinearMap.mk₂ R (fun a b => ⟨P.bracket a b, closed a b a.2 b.2⟩)
    (by intros; ext; simp only [AddMemClass.coe_add, map_add, LinearMap.add_apply,
      AddMemClass.mk_add_mk])
    (by intros; ext; simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply,
      SetLike.mk_smul_mk])
    (by intros; ext; simp only [AddMemClass.coe_add, map_add, AddMemClass.mk_add_mk])
    (by intros; ext; simp only [SetLike.val_smul, map_smul, SetLike.mk_smul_mk])
  have hJ (a b : N) (h : (a : A) ∈ I ∨ (b : A) ∈ I) : f a b ∈ J' := by
    rcases h with h | h
    · show P.bracket a b ∈ I; rw [anti]; exact I.neg_mem (key b b.2 a h)
    · exact key a a.2 b h
  let F₁ := J'.liftQ (f.compr₂ J'.mkQ) fun a ha => LinearMap.mem_ker.2 <| LinearMap.ext fun b =>
    (Submodule.Quotient.mk_eq_zero J').2 (hJ a b (Or.inl ha))
  let F := (J'.liftQ F₁.flip fun b hb => LinearMap.mem_ker.2 <| J'.linearMap_qext <|
    LinearMap.ext fun a => (Submodule.Quotient.mk_eq_zero J').2 (hJ a b (Or.inr hb))).flip
  let e := Submodule.Quotient.restrictScalarsEquiv R J
  let br : P.Reduction μ l →ₗ[R] P.Reduction μ l →ₗ[R] P.Reduction μ l :=
    (F.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap).compr₂ e.toLinearMap
  have hmk (a b : N) : br (Ideal.Quotient.mk J a) (Ideal.Quotient.mk J b) =
      Ideal.Quotient.mk J (f a b) := rfl
  { bracket := br
    bracket_self p := by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective p
      rw [hmk, show f a a = 0 from Subtype.ext (P.bracket_self a), map_zero]
    jacobi p q r := by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective p
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [hmk b c, hmk a (f b c), hmk a b, hmk (f a b) c, hmk a c, hmk b (f a c), ← map_add]
      exact congrArg _ (Subtype.ext (P.jacobi a b c))
    leibniz p q r := by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective p
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective r
      rw [← map_mul, hmk a (b * c), hmk a b, hmk a c, ← map_mul, ← map_mul, ← map_add]
      exact congrArg _ (Subtype.ext (P.leibniz a b c)) }

end PoissonAlgebra
