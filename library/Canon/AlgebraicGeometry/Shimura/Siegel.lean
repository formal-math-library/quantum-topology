import Canon.AlgebraicGeometry.AbelianVariety.Isogeny
import Canon.AlgebraicGeometry.Shimura.Datum
import Canon.NumberTheory.Automorphic.LocallySymmetric
import Canon.NumberTheory.GlobalField.Place
import Canon.RingTheory.Perfectoid.ZariskiClosed
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Grassmannian
import Mathlib.CategoryTheory.Subfunctor.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Proper

noncomputable section
open CategoryTheory
local notation "𝔸f" => CommAlgCat.of ℚ (IsDedekindDomain.FiniteAdeleRing ℤ ℚ)
namespace Matrix
section Form
variable (g : ℕ) (R : Type*) [CommRing R]
/-- The split symplectic form `ψ(x, y) = Σ_i (a_i b'_i - a'_i b_i)` on `R^{2g} = R^g ⊕ R^g`.
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, §III.1, unnumbered.
Catalogue: nt-def-split-symplectic-vector-space. -/
def splitSymplecticForm : LinearMap.BilinForm R (Fin g ⊕ Fin g → R) :=
  Matrix.toBilin' (-J (Fin g) R)

/-- The self-dual lattice `Λ = ℤ^{2g}` inside `V = ℚ^{2g}`.
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, §III.1, unnumbered.
Catalogue: nt-def-split-symplectic-vector-space. -/
def splitSymplecticLattice : Submodule ℤ (Fin g ⊕ Fin g → ℚ) :=
  Submodule.pi Set.univ fun _ => 1
end Form
section Similitude
variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
/-- The similitudes `(A, c)`, `Aᵀ M A = c M`, of the form `ψ_M(x, y) = xᵀ M y` with Gram matrix
`M`, acting by `x ↦ A x`: `ψ_M(A x, A y) = c ψ_M(x, y)`. Auxiliary.
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, §III.1, unnumbered.
Catalogue: nt-def-group-of-symplectic-similitudes-3. -/
def similitudeGroup (M : Matrix n n R) : Subgroup (GL n R × Rˣ) where
  carrier := {p | (p.1 : Matrix n n R)ᵀ * M * (p.1 : Matrix n n R) = (p.2 : R) • M}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Prod.fst_one, Prod.snd_one, Units.val_one, transpose_one,
      Matrix.one_mul, Matrix.mul_one, one_smul]
  mul_mem' {p q} hp hq := by
    simp only [Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul, Units.val_mul,
      Matrix.transpose_mul] at *
    calc _ = (q.1 : Matrix n n R)ᵀ * ((p.1 : Matrix n n R)ᵀ * M * (p.1 : Matrix n n R)) *
          (q.1 : Matrix n n R) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hp, Matrix.mul_smul, Matrix.smul_mul, hq, smul_smul]
  inv_mem' {p} hp := by
    obtain ⟨A, c⟩ := p
    simp only [Set.mem_ofPred_eq, Prod.fst_inv, Prod.snd_inv] at hp ⊢
    calc ((A⁻¹ : GL n R) : Matrix n n R)ᵀ * M * ((A⁻¹ : GL n R) : Matrix n n R)
        = ((c⁻¹ : Rˣ) : R) • (((A⁻¹ : GL n R) : Matrix n n R)ᵀ * ((c : R) • M) *
            ((A⁻¹ : GL n R) : Matrix n n R)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Units.inv_mul, one_smul]
      _ = ((c⁻¹ : Rˣ) : R) • (((A : Matrix n n R) * ((A⁻¹ : GL n R) : Matrix n n R))ᵀ * M *
            ((A : Matrix n n R) * ((A⁻¹ : GL n R) : Matrix n n R))) := by
          rw [← hp, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [Units.mul_inv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
end Similitude
section Level
variable (l : Type) [Fintype l] [DecidableEq l] (R : Type*) [CommRing R]
/-- `GSp_2g(R)`: pairs `(A, c)`, `c ∈ Rˣ`, with `Aᵀ J A = c J` (for `l = Fin g`).
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, §III.1, unnumbered.
Catalogue: nt-def-group-of-symplectic-similitudes-3. -/
abbrev symplecticSimilitudeGroup : Subgroup (GL (l ⊕ l) R × Rˣ) := similitudeGroup (J l R)
variable {R} {S : Type*} [CommRing S]
/-- `GSp_2g(R) → GSp_2g(S)` induced by a ring map.
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, §III.1, unnumbered.
Catalogue: nt-def-group-of-symplectic-similitudes-3. -/
def symplecticSimilitudeGroup.map (f : R →+* S) :
    symplecticSimilitudeGroup l R →* symplecticSimilitudeGroup l S :=
  (((GeneralLinearGroup.map f).prodMap (Units.map (f : R →* S))).comp
    (symplecticSimilitudeGroup l R).subtype).codRestrict _ fun ⟨⟨A, c⟩, h⟩ => by
      have hJ : (J l R).map f = J l S := by
        simp only [J, fromBlocks_map, Matrix.map_zero _ (map_zero f),
          Matrix.map_neg _ (map_neg f), Matrix.map_one _ (map_zero f) (map_one f)]
      have := congrArg (RingHom.mapMatrix f) h
      simp only [map_mul, RingHom.mapMatrix_apply, Matrix.transpose_map, hJ] at this
      change ((A : Matrix (l ⊕ l) (l ⊕ l) R).map f)ᵀ * J l S *
        (A : Matrix (l ⊕ l) (l ⊕ l) R).map f = f c • J l S
      rw [this, ← hJ]
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

/-- `GSp_2g(R) ≃ GSp_2g(S)` induced by a ring isomorphism. Auxiliary.
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, §III.1, unnumbered.
Catalogue: nt-def-siegel-modular-variety-3. -/
def symplecticSimilitudeGroup.mapEquiv (e : R ≃+* S) :
    symplecticSimilitudeGroup l R ≃* symplecticSimilitudeGroup l S where
  toFun := map l e.toRingHom
  invFun := map l e.symm.toRingHom
  left_inv _ := Subtype.ext (Prod.ext (Units.ext (Matrix.ext fun _ _ => e.symm_apply_apply _))
    (Units.ext (e.symm_apply_apply _)))
  right_inv _ := Subtype.ext (Prod.ext (Units.ext (Matrix.ext fun _ _ => e.apply_symm_apply _))
    (Units.ext (e.apply_symm_apply _)))
  map_mul' := map_mul _

variable (R S) in
/-- `GSp_2g(R) × GSp_2g(S) ≃ GSp_2g(R × S)`, entrywise: `((A, c), (B, d)) ↦ ((A, B), (c, d))`.
Auxiliary.
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, §III.1, unnumbered.
Catalogue: nt-def-siegel-modular-variety-3. -/
def symplecticSimilitudeGroup.prodEquiv :
    symplecticSimilitudeGroup l R × symplecticSimilitudeGroup l S ≃*
      symplecticSimilitudeGroup l (R × S) :=
  have hinj : ∀ X Y : Matrix (l ⊕ l) (l ⊕ l) (R × S), X.map (RingHom.fst R S) =
      Y.map (RingHom.fst R S) → X.map (RingHom.snd R S) = Y.map (RingHom.snd R S) → X = Y :=
    fun X Y h1 h2 => Matrix.ext fun i j =>
      Prod.ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)
  have hJR : (J l (R × S)).map (RingHom.fst R S) = J l R := by
    simp only [J, fromBlocks_map, Matrix.map_zero _ (map_zero (RingHom.fst R S)),
      Matrix.map_neg _ (map_neg (RingHom.fst R S)),
      Matrix.map_one _ (map_zero (RingHom.fst R S)) (map_one (RingHom.fst R S))]
  have hJS : (J l (R × S)).map (RingHom.snd R S) = J l S := by
    simp only [J, fromBlocks_map, Matrix.map_zero _ (map_zero (RingHom.snd R S)),
      Matrix.map_neg _ (map_neg (RingHom.snd R S)),
      Matrix.map_one _ (map_zero (RingHom.snd R S)) (map_one (RingHom.snd R S))]
  let pair : Matrix (l ⊕ l) (l ⊕ l) R → Matrix (l ⊕ l) (l ⊕ l) S →
      Matrix (l ⊕ l) (l ⊕ l) (R × S) := fun M N => of fun i j => (M i j, N i j)
  have hmul : ∀ M N M' N', pair M N * pair M' N' = pair (M * M') (N * N') := fun M N M' N' =>
    hinj _ _ (Matrix.map_mul (f := RingHom.fst R S)) (Matrix.map_mul (f := RingHom.snd R S))
  have hone : pair 1 1 = 1 :=
    hinj _ _ (Matrix.map_one (RingHom.fst R S) rfl rfl).symm
      (Matrix.map_one (RingHom.snd R S) rfl rfl).symm
  { toFun x := ⟨(⟨pair x.1.1.1 x.2.1.1, pair ↑x.1.1.1⁻¹ ↑x.2.1.1⁻¹,
        by rw [hmul, Units.mul_inv, Units.mul_inv, hone],
        by rw [hmul, Units.inv_mul, Units.inv_mul, hone]⟩,
      MulEquiv.prodUnits.symm (x.1.1.2, x.2.1.2)), by
      obtain ⟨⟨⟨U, c⟩, hU⟩, ⟨⟨V, d⟩, hV⟩⟩ := x
      change (U : Matrix (l ⊕ l) (l ⊕ l) R)ᵀ * J l R * (U : Matrix (l ⊕ l) (l ⊕ l) R) =
        (c : R) • J l R at hU
      change (V : Matrix (l ⊕ l) (l ⊕ l) S)ᵀ * J l S * (V : Matrix (l ⊕ l) (l ⊕ l) S) =
        (d : S) • J l S at hV
      change (pair U V)ᵀ * J l (R × S) * pair U V = ((c : R), (d : S)) • J l (R × S)
      refine hinj _ _ ?_ ?_
      · rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hJR]
        refine hU.trans ?_
        rw [← hJR]
        ext i j; rfl
      · rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hJS]
        refine hV.trans ?_
        rw [← hJS]
        ext i j; rfl⟩
    invFun y := (map l (RingHom.fst R S) y, map l (RingHom.snd R S) y)
    left_inv _ := rfl
    right_inv y := Subtype.ext (Prod.ext (Units.ext (hinj _ _ rfl rfl)) (Units.ext rfl))
    map_mul' x y := Subtype.ext (Prod.ext (Units.ext (hmul _ _ _ _).symm) rfl) }

/-- The group scheme `GSp_2g` over `ℚ` as a group functor on `ℚ`-algebras.
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, §III.1, unnumbered.
Catalogue: nt-def-group-of-symplectic-similitudes-3. -/
def symplecticSimilitudeFunctor : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj A := GrpCat.of (symplecticSimilitudeGroup l A)
  map f := GrpCat.ofHom (symplecticSimilitudeGroup.map l (f.hom : _ →+* _))
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

/-- Reduction `GSp(R) → GL(S)` along `ρ`. Auxiliary.
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, Definition III.1.1.
Catalogue: nt-def-congruence-subgroups-0-n-1-n-n. -/
def symplecticSimilitudeGroup.reduce (ρ : R →+* S) :
    symplecticSimilitudeGroup l R →* GL (l ⊕ l) S :=
  (GeneralLinearGroup.map ρ).comp ((MonoidHom.fst _ _).comp (symplecticSimilitudeGroup l R).subtype)

/-- `γ ≡ (∗ ∗; 0 ∗)`: the block upper-triangular subgroup of `GL_{2g}(S)`. Auxiliary.
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, Definition III.1.1.
Catalogue: nt-def-congruence-subgroups-0-n-1-n-n. -/
def blockUpperTriangular : Subgroup (GL (l ⊕ l) S) where
  carrier := {γ | BlockTriangular (γ : Matrix (l ⊕ l) (l ⊕ l) S) Sum.isRight}
  one_mem' := blockTriangular_one
  mul_mem' ha hb := ha.mul hb
  inv_mem' {γ} h := by
    let _ := γ.invertible
    rw [Set.mem_ofPred_eq, Matrix.coe_units_inv]
    exact blockTriangular_inv_of_blockTriangular h

/-- `Γ0`: `γ ≡ (∗ ∗; 0 ∗)` and `det γ ≡ 1` modulo `ρ`; `Γ0(p^m)` for `ρ = PadicInt.toZModPow m`.
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, Definition III.1.1.
Catalogue: nt-def-congruence-subgroups-0-n-1-n-n. -/
def symplecticSimilitudeGroup.gammaZero (ρ : R →+* S) : Subgroup (symplecticSimilitudeGroup l R) :=
  (blockUpperTriangular l ⊓ (GeneralLinearGroup.det).ker).comap (reduce l ρ)

/-- `Γ1`: `γ ≡ (1 ∗; 0 1)` modulo `ρ`, i.e. `γ̄ P = P` and `γ̄ N = N γ̄` for
`P = (1 0; 0 0)`, `N = (0 1; 0 0)`, and multiplier `c ≡ 1` (forced by the block shape when `l` is
nonempty; at `l = ∅`, `GSp_0 = 𝔾_m`, it is the whole condition); `Γ1(p^m)` for
`ρ = PadicInt.toZModPow m`.
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, Definition III.1.1.
Catalogue: nt-def-congruence-subgroups-0-n-1-n-n. -/
def symplecticSimilitudeGroup.gammaOne (ρ : R →+* S) : Subgroup (symplecticSimilitudeGroup l R) :=
  (MulAction.stabilizer (GL (l ⊕ l) S) (fromBlocks 1 0 0 0 : Matrix (l ⊕ l) (l ⊕ l) S) ⊓
    (MulAction.stabilizer (ConjAct (GL (l ⊕ l) S))
      (fromBlocks 0 1 0 0 : Matrix (l ⊕ l) (l ⊕ l) S)).comap
      ConjAct.toConjAct.toMonoidHom).comap (reduce l ρ) ⊓
  ((Units.map (ρ : R →* S)).comp ((MonoidHom.snd _ _).comp
    (symplecticSimilitudeGroup l R).subtype)).ker

/-- `Γ`: `γ ≡ 1` modulo `ρ`, matrix and multiplier (the kernel of `GSp(R) → GSp(S)`; the principal
congruence subgroup); `Γ(p^m)` for `ρ = toZModPow m`.
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, Definition III.1.1.
Catalogue: nt-def-congruence-subgroups-0-n-1-n-n. -/
def symplecticSimilitudeGroup.gamma (ρ : R →+* S) : Subgroup (symplecticSimilitudeGroup l R) :=
  (map l ρ).ker
end Level
end Matrix

namespace Rat
open IsDedekindDomain
variable (p : ℕ)
/-- `𝔸_f^p = ∏'_{ℓ ∤ p} [ℚ_ℓ, ℤ_ℓ]`: the finite adèles of `ℚ` away from the primes dividing `p`,
`RestrictedProduct.awayFrom` over the finite places `HeightOneSpectrum ℤ`. Auxiliary.
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, §III.1, unnumbered.
Catalogue: nt-def-group-of-symplectic-similitudes-3. -/
abbrev finiteAdeleRingAwayFrom : Type :=
  RestrictedProduct.awayFrom (fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ)
    (fun v => v.adicCompletionIntegers ℚ) {v | (p : ℤ) ∈ v.asIdeal}

/-- `Ẑ^p = ∏_{ℓ ∤ p} ℤ_ℓ`, the integral points of `𝔸_f^p`.
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, §III.1, unnumbered.
Catalogue: nt-def-group-of-symplectic-similitudes-3. -/
abbrev finiteIntegralAdelesAwayFrom : Type :=
  ∀ v : ↥({v : HeightOneSpectrum ℤ | (p : ℤ) ∈ v.asIdeal}ᶜ), v.1.adicCompletionIntegers ℚ

/-- The inclusion `Ẑ^p → 𝔸_f^p`. Auxiliary.
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, §III.1, unnumbered.
Catalogue: nt-def-group-of-symplectic-similitudes-3. -/
def finiteIntegralAdelesAwayFrom.toFiniteAdeleRing :
    finiteIntegralAdelesAwayFrom p →+* finiteAdeleRingAwayFrom p where
  toFun x := ⟨fun v => x v, .of_forall fun v => (x v).2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `𝔸_{f,p} = ∏_{ℓ ∣ p} ℚ_ℓ`, the product of the completions at the primes dividing `p`; for `p`
prime, one factor: `ℚ_p`, the adic completion at the place `(p)`. Auxiliary.
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, §III.1, unnumbered.
Catalogue: nt-def-siegel-modular-variety-3. -/
abbrev finiteAdeleRingAt : Type :=
  ∀ v : ↥{v : HeightOneSpectrum ℤ | (p : ℤ) ∈ v.asIdeal}, v.1.adicCompletion ℚ

open scoped Classical in
/-- `𝔸_f ≅ 𝔸_f^p × 𝔸_{f,p}` (`= 𝔸_f^p × ℚ_p` for `p` prime), `x ↦ ((x_ℓ)_{ℓ ∤ p}, (x_ℓ)_{ℓ ∣ p})`,
for `p ≠ 0` (so that only finitely many primes divide `p`). Auxiliary.
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, §III.1, unnumbered.
Catalogue: nt-def-siegel-modular-variety-3. -/
def finiteAdeleRingEquivProd (hp : p ≠ 0) :
    FiniteAdeleRing ℤ ℚ ≃+* finiteAdeleRingAwayFrom p × finiteAdeleRingAt p where
  toFun x := (⟨fun v => x v.1, Subtype.val_injective.tendsto_cofinite.eventually x.2⟩,
    fun v => x v.1)
  invFun y := ⟨fun v => if h : (p : ℤ) ∈ v.asIdeal then y.2 ⟨v, h⟩ else y.1 ⟨v, h⟩, by
    have hT : {v : HeightOneSpectrum ℤ | (p : ℤ) ∈ v.asIdeal}.Finite := by
      refine (Ideal.finite_factors (I := Ideal.span {(p : ℤ)}) ?_).subset fun v hv => ?_
      · simpa [Ideal.span_singleton_eq_bot] using hp
      · exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hv)
    have hy := Filter.eventually_cofinite.1 y.1.2
    refine Filter.eventually_cofinite.2 ((hT.union (hy.image Subtype.val)).subset fun v hv => ?_)
    by_cases h : (p : ℤ) ∈ v.asIdeal
    · exact Or.inl h
    · refine Or.inr ⟨⟨v, h⟩, ?_, rfl⟩
      simp only [Set.mem_ofPred_eq, dif_neg h] at hv
      exact hv⟩
  left_inv x := by
    refine Subtype.ext (funext fun v => ?_)
    dsimp only
    split_ifs <;> rfl
  right_inv y := by
    refine Prod.ext (Subtype.ext (funext fun v => ?_)) (funext fun v => ?_)
    · obtain ⟨v, hv⟩ := v
      exact dif_neg hv
    · obtain ⟨v, hv⟩ := v
      exact dif_pos hv
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
end Rat

namespace Matrix.symplecticSimilitudeGroup
open Rat
/-- `K^p` is an admissible prime-to-`p` level: `Γ(M) ≤ K^p ≤ Γ(N)` inside `GSp_2g(𝔸_f^p)` for some
`M ≥ 1` and `N ≥ 3` prime to `p`, where `Γ(N) = {(γ, c) ∈ GSp_2g(Ẑ^p) | γ ≡ 1, c ≡ 1 mod N}`.
Since the `Γ(M)` form a basis of compact open neighbourhoods of `1`, this says `K^p` is compact open
and lies in `Γ(N)`. For `p` not prime it is the level away from every prime dividing `p`.
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, §III.1, unnumbered.
Catalogue: nt-def-group-of-symplectic-similitudes-3. -/
def IsAdmissiblePrimeToPLevel (g p : ℕ)
    (K : Subgroup (symplecticSimilitudeGroup (Fin g) (finiteAdeleRingAwayFrom p))) : Prop :=
  ∃ M N : ℕ, 0 < M ∧ M.Coprime p ∧ 3 ≤ N ∧ N.Coprime p ∧
    (gamma (Fin g) (Ideal.Quotient.mk (Ideal.span {(M : finiteIntegralAdelesAwayFrom p)}))).map
      (map (Fin g) (finiteIntegralAdelesAwayFrom.toFiniteAdeleRing p)) ≤ K ∧
    K ≤ (gamma (Fin g) (Ideal.Quotient.mk (Ideal.span {(N : finiteIntegralAdelesAwayFrom p)}))).map
      (map (Fin g) (finiteIntegralAdelesAwayFrom.toFiniteAdeleRing p))

/-- `GSp_2g(𝔸_f^p) × GSp_2g(𝔸_{f,p}) ≅ GSp_2g(𝔸_f)` (`𝔸_{f,p} = ℚ_p` for `p` prime), induced by
`𝔸_f^p × 𝔸_{f,p} ≅ 𝔸_f`. Auxiliary.
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, §III.1, unnumbered.
Catalogue: nt-def-siegel-modular-variety-3. -/
def finiteAdeleProdEquiv (g p : ℕ) (hp : p ≠ 0) :
    symplecticSimilitudeGroup (Fin g) (finiteAdeleRingAwayFrom p) ×
        symplecticSimilitudeGroup (Fin g) (finiteAdeleRingAt p) ≃*
      symplecticSimilitudeGroup (Fin g) (IsDedekindDomain.FiniteAdeleRing ℤ ℚ) :=
  (prodEquiv (Fin g) _ _).trans (mapEquiv (Fin g) (finiteAdeleRingEquivProd p hp).symm)

/-- The level `K = K^p K_p ⊆ GSp_2g(𝔸_f)`: the image of `K^p × K_p` under
`GSp_2g(𝔸_f^p) × GSp_2g(ℚ_p) ≅ GSp_2g(𝔸_f)` (for `p` not prime, `K_p ⊆ GSp_2g(∏_{ℓ ∣ p} ℚ_ℓ)`).
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, §III.1, unnumbered.
Catalogue: nt-def-siegel-modular-variety-3. -/
def prodLevel (g p : ℕ) (hp : p ≠ 0)
    (Kp : Subgroup (symplecticSimilitudeGroup (Fin g) (finiteAdeleRingAwayFrom p)))
    (Kp' : Subgroup (symplecticSimilitudeGroup (Fin g) (finiteAdeleRingAt p))) :
    Subgroup (symplecticSimilitudeGroup (Fin g) (IsDedekindDomain.FiniteAdeleRing ℤ ℚ)) :=
  (Kp.prod Kp').map (finiteAdeleProdEquiv g p hp).toMonoidHom
end Matrix.symplecticSimilitudeGroup

namespace Module.Grassmannian
open TensorProduct

/-- `Fl`: the Lagrangian Grassmannian of `(ℚ^{2g}, ψ)`, the subfunctor of the Grassmannian functor
`A ↦ G(g, A ⊗ ℚ^{2g}; A)` on commutative `ℚ`-algebras whose `A`-points are the `W ⊆ A^{2g}` with
locally free quotient of rank `g` on which `ψ_A` vanishes. Over a field `K`: the `g`-dimensional
`ψ`-isotropic subspaces of `K^{2g}`.
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, §III.1, unnumbered.
Catalogue: nt-def-lagrangian-grassmannian. -/
def lagrangian (g : ℕ) : Subfunctor (functor.{0} (R := ℚ) (M := Fin g ⊕ Fin g → ℚ) g) where
  obj A := {W | ∀ x ∈ W.toSubmodule, ∀ y ∈ W.toSubmodule,
    (Matrix.splitSymplecticForm g ℚ).baseChange A x y = 0}
  map {A B} f W hW := by
    have hker : ∀ {R M A B : Type} [CommRing R] [AddCommGroup M] [Module R M] [CommRing A]
        [Algebra R A] [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
        (N : Submodule A (A ⊗[R] M)), (baseChangeMkQ B N).ker ≤
          Submodule.span B ((IsScalarTower.toAlgHom R A B).toLinearMap.rTensor M '' N) := by
      intro R M A B _ _ _ _ _ _ _ _ _ N x hx
      have hker : LinearMap.ker (LinearMap.lTensor B N.mkQ) =
          LinearMap.range (LinearMap.lTensor B N.subtype) :=
        lTensor_mkQ B N
      have hx2 : (AlgebraTensorModule.cancelBaseChange R A B B M).symm x ∈
          LinearMap.ker (LinearMap.lTensor B N.mkQ) := hx
      rw [hker] at hx2
      obtain ⟨z, hz⟩ := hx2
      have hx' : x = AlgebraTensorModule.cancelBaseChange R A B B M
          (LinearMap.lTensor B N.subtype z) := by
        rw [hz, LinearEquiv.apply_symm_apply]
      rw [hx']
      clear hx' hz hx
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero, Submodule.zero_mem]
      | add a b ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
      | tmul b n =>
        rw [LinearMap.lTensor_tmul]
        obtain ⟨n, hn⟩ := n
        have key : ∀ n' : A ⊗[R] M, AlgebraTensorModule.cancelBaseChange R A B B M (b ⊗ₜ n') =
            b • (IsScalarTower.toAlgHom R A B).toLinearMap.rTensor M n' := by
          intro n'
          induction n' using TensorProduct.induction_on with
          | zero => simp only [tmul_zero, map_zero, smul_zero]
          | add a c ha hc => rw [tmul_add, map_add, ha, hc, map_add, smul_add]
          | tmul a m =>
            rw [AlgebraTensorModule.cancelBaseChange_tmul, LinearMap.rTensor_tmul, smul_tmul',
              smul_eq_mul, Algebra.smul_def, mul_comm]
            rfl
        rw [Submodule.subtype_apply, key]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, hn, rfl⟩)
    have hiso : ∀ {R M A B : Type} [CommRing R] [AddCommGroup M] [Module R M] [CommRing A]
        [Algebra R A] [CommRing B] [Algebra R B] (ψ : LinearMap.BilinForm R M) (f : A →ₐ[R] B)
        (N : G(g, A ⊗[R] M; A)),
        (∀ x ∈ N.toSubmodule, ∀ y ∈ N.toSubmodule, ψ.baseChange A x y = 0) →
        ∀ x ∈ (map f N).toSubmodule, ∀ y ∈ (map f N).toSubmodule, ψ.baseChange B x y = 0 := by
      intro R M A B _ _ _ _ _ _ _ ψ f N hN
      let : Algebra A B := f.toAlgebra
      have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
      have hf : ∀ x y : A ⊗[R] M, ψ.baseChange B (f.toLinearMap.rTensor M x)
          (f.toLinearMap.rTensor M y) = f (ψ.baseChange A x y) := by
        intro x y
        induction x using TensorProduct.induction_on with
        | zero => simp only [map_zero, LinearMap.zero_apply]
        | add a c ha hc => simp only [map_add, LinearMap.add_apply, ha, hc]
        | tmul a m =>
          induction y using TensorProduct.induction_on with
          | zero => simp only [map_zero]
          | add a' c' ha' hc' => simp only [map_add, ha', hc']
          | tmul a' m' =>
            simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
              LinearMap.BilinForm.baseChange_tmul, map_smul, map_mul]
      have hS : ∀ x ∈ Submodule.span B (f.toLinearMap.rTensor M '' N.toSubmodule),
          ∀ y ∈ Submodule.span B (f.toLinearMap.rTensor M '' N.toSubmodule),
          ψ.baseChange B x y = 0 := by
        intro x hx y hy
        have h1 : ∀ s ∈ f.toLinearMap.rTensor M '' N.toSubmodule,
            ∀ y ∈ Submodule.span B (f.toLinearMap.rTensor M '' N.toSubmodule),
            ψ.baseChange B s y = 0 := by
          rintro _ ⟨a, ha, rfl⟩ y hy
          refine (Submodule.span_le (p := LinearMap.ker (ψ.baseChange B
            (f.toLinearMap.rTensor M a)))).2 ?_ hy
          rintro _ ⟨b, hb, rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker, hf, hN a ha b hb, map_zero]
        exact (Submodule.span_le (p := LinearMap.ker ((ψ.baseChange B).flip y))).2
          (fun s hs => h1 s hs y hy) hx
      intro x hx y hy
      rw [map_toSubmodule] at hx hy
      exact hS x (hker N.toSubmodule hx) y (hker N.toSubmodule hy)
    exact hiso _ f.hom W hW

/-- The fibre `(∧^g W)^*` of the tautological bundle `ω_Fl` at an `A`-point `W` of `Fl`.
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, §III.1, unnumbered.
Catalogue: nt-def-lagrangian-grassmannian. -/
abbrev lagrangian.tautologicalFiber {g : ℕ} {A : CommAlgCat.{0} ℚ} (W : (lagrangian g).obj A) :
    Type :=
  Module.Dual A (⋀[A]^g W.1.toSubmodule)
end Module.Grassmannian

namespace SiegelModularVariety
open Matrix
/-- `H_g^± = GSp_2g(ℝ)/Z(h₀)`, `h₀ = (J, 1)`: the `GSp_2g(ℝ)`-conjugacy class of `h₀`.
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, §III.1, unnumbered.
Catalogue: nt-def-siegel-modular-variety-3. -/
abbrev doubleHalfSpace (g : ℕ) : Type :=
  symplecticSimilitudeGroup (Fin g) ℝ ⧸ Subgroup.centralizer
    {p : symplecticSimilitudeGroup (Fin g) ℝ | (p.1.1 : Matrix _ _ ℝ) = J (Fin g) ℝ ∧ p.1.2 = 1}

/-- The complex points `X_K(ℂ) = GSp_2g(ℚ)\(H_g^± × GSp_2g(𝔸_f))/K` of the Siegel modular variety,
for any level `K`; `X_{g,K^p K_p}(ℂ)` is the case `K = prodLevel g p hp K^p K_p` (its
`ℤ_(p)`-model as a moduli scheme is not constructed).
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, §III.1, unnumbered.
Catalogue: nt-def-siegel-modular-variety-3. -/
def complexPoints (g : ℕ) (K : Subgroup ((symplecticSimilitudeFunctor (Fin g)).obj 𝔸f)) :
    Type :=
  @ShimuraDatum.ComplexPoints _ _ (MulAction.compHom (doubleHalfSpace g)
    (symplecticSimilitudeGroup.map (Fin g) (algebraMap ℚ ℝ))) K
end SiegelModularVariety

namespace AlgebraicGeometry
universe u
/-- A compactification `X ↪ X*` over `B` with an extended line bundle: a dense open immersion into
a proper `B`-scheme with a line bundle `ω*` on `X*` (Zariski-locally `≅ 𝒪_{X*}`) whose pullback to
`X` is `ω`. This is only the shape of the minimal (Baily–Borel–Satake)
compactification `X*_{g,K^p}`, not a realisation of it: any proper dense
compactification of any scheme with any extension of any line bundle is one (toroidal
compactifications, `𝔸¹ ↪ ℙ¹`, the identity of a proper `X`).
See more: Scholze, *On torsion in the cohomology of locally symmetric varieties*, §III.1, unnumbered.
Catalogue: nt-def-baily-borel-satake-compactification-2. -/
structure CompactificationWithExtension {B : Scheme.{u}} (X : Over B) (ω : X.left.Modules) where
  /-- The compactification `X*`. -/
  compactification : Over B
  /-- The open immersion `X ⟶ X*`. -/
  j : X ⟶ compactification
  /-- `j` is an open immersion. -/
  isOpenImmersion : IsOpenImmersion j.left
  /-- `X` is dense in `X*`. -/
  denseRange : DenseRange j.left.base
  /-- `X*` is proper over `B`. -/
  isProper : IsProper compactification.hom
  /-- The line bundle `ω*` on `X*`. -/
  ωstar : compactification.left.Modules
  /-- `ω*` is locally isomorphic to `𝒪_{X*}`. -/
  locallyTrivial : ∀ x : compactification.left, ∃ U : compactification.left.Opens, x ∈ U ∧
    Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj ωstar ≅ SheafOfModules.unit _)
  /-- `ω*` on `X*` restricts to `ω` on `X`. -/
  restrict : (Scheme.Modules.pullback j.left).obj ωstar ≅ ω
end AlgebraicGeometry
