import Canon.AlgebraicGeometry.IndCoh.Singularities
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.RingQuot
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.TensorAlgebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Kaehler.Basic

universe u v

open CategoryTheory MvPolynomial

namespace AlgebraicGeometry

variable (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]

/-- The relations of `Sym_R(M[-n])`, coordinates `m ∈ M` in cohomological degree `n`: Koszul
graded commutativity `m m' = (-1)ⁿ m' m`, and `m² = 0` when `n` is odd.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §2.5.10, unnumbered.
Catalogue: rt-con-shifted-vector-spaces-shifted-tangent-bundles. -/
inductive ShiftedSymmetricAlgebra.Rel (n : ℤ) : TensorAlgebra R M → TensorAlgebra R M → Prop
  | comm (m m' : M) : Rel n (TensorAlgebra.ι R m * TensorAlgebra.ι R m')
      (((n.negOnePow : ℤˣ) : ℤ) • (TensorAlgebra.ι R m' * TensorAlgebra.ι R m))
  | sq (m : M) (hn : Odd n) : Rel n (TensorAlgebra.ι R m * TensorAlgebra.ι R m) 0

/-- The graded ring of functions `Sym_R(M[-n])` of the shifted vector bundle with linear
coordinates `M` in cohomological degree `n`: the symmetric algebra for `n` even, the exterior
algebra for `n` odd.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §2.5.10, unnumbered.
Catalogue: rt-con-shifted-vector-spaces-shifted-tangent-bundles. -/
abbrev ShiftedSymmetricAlgebra (n : ℤ) := RingQuot (ShiftedSymmetricAlgebra.Rel R M n)

namespace ShiftedSymmetricAlgebra

/-- The linear coordinates `M → Sym_R(M[-n])`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §2.5.10, unnumbered.
Catalogue: rt-con-shifted-vector-spaces-shifted-tangent-bundles. -/
noncomputable def ι (n : ℤ) : M →ₗ[R] ShiftedSymmetricAlgebra R M n :=
  (RingQuot.mkAlgHom R (Rel R M n)).toLinearMap ∘ₗ TensorAlgebra.ι R

/-- The cohomological grading: the degree-`d` part of `Sym_R(M[-n])` is spanned by the products
of `i` coordinates with `n i = d` (so `Sym^i` sits in degree `n i`).
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §2.5.10, unnumbered.
Catalogue: rt-con-shifted-vector-spaces-shifted-tangent-bundles. -/
noncomputable def grading (n d : ℤ) : Submodule R (ShiftedSymmetricAlgebra R M n) :=
  ⨆ (i : ℕ) (_ : n * i = d), LinearMap.range (ι R M n) ^ i

end ShiftedSymmetricAlgebra

/-- The ring of functions `Sym(V^*[-n])` of the shifted vector space `V[n]`; `V[-1]` has the
exterior algebra on `V^*` in degree `-1`, `𝔸¹[-1]` has `k[x^{-1}]`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §2.5.10, unnumbered.
Catalogue: rt-con-shifted-vector-spaces-shifted-tangent-bundles. -/
abbrev ShiftedVectorSpaceRing (k V : Type u) [Field k] [AddCommGroup V] [Module k V] (n : ℤ) :=
  ShiftedSymmetricAlgebra k (Module.Dual k V) n

/-- The ring of functions `Sym_A(Ω_A[-n])` of the shifted tangent bundle `T[n]Y` of `Y = Spec A`;
`T[-1]Y = Spec_Y Sym(T^*Y[1])`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §2.5.10, unnumbered.
Catalogue: rt-con-shifted-vector-spaces-shifted-tangent-bundles. -/
abbrev ShiftedTangentRing (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] (n : ℤ) :=
  ShiftedSymmetricAlgebra A Ω[A⁄k] n

/-- The ring of functions `Sym_A(T_A[-n])` of the shifted cotangent bundle `T^*[n]Y` of
`Y = Spec A`, `T_A = Hom_A(Ω_A, A)`; `T^*[2]Y` is the placeholder with functions `Sym(T[-2])`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §2.5.10, unnumbered.
Catalogue: rt-con-shifted-vector-spaces-shifted-tangent-bundles. -/
abbrev ShiftedCotangentRing (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] (n : ℤ) :=
  ShiftedSymmetricAlgebra A (Module.Dual A Ω[A⁄k]) n

namespace QuasiSmooth

variable {k : Type u} [CommRing k] {σ₁ τ₁ σ₂ τ₂ : Type v} [Fintype τ₁] [Fintype σ₂] [Fintype τ₂]

/-- A morphism `Z₁ → Z₂` of derived zero loci `Z = 𝔸^σ ×^L_{𝔸^τ} {0}`: the map of Koszul algebras
`x₂ ↦ φ(x₁)`, `e₂ⱼ ↦ ∑ₗ cⱼₗ e₁ₗ`, a chain map exactly when `f₂ⱼ(φ) = ∑ₗ cⱼₗ f₁ₗ`.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and the geometric Langlands
conjecture*, §2.4.1, unnumbered.
Catalogue: rt-con-singular-codifferential. -/
structure ZeroLocusHom (f₁ : τ₁ → MvPolynomial σ₁ k) (f₂ : τ₂ → MvPolynomial σ₂ k) where
  /-- The coordinates `x₂ = φ(x₁)`. -/
  map : σ₂ → MvPolynomial σ₁ k
  /-- The matrix `c` of the map on the Koszul generators, `e₂ⱼ ↦ ∑ₗ cⱼₗ e₁ₗ`. -/
  coeff : τ₂ → τ₁ → MvPolynomial σ₁ k
  /-- The chain-map condition `d(e₂ⱼ) ↦ d(∑ₗ cⱼₗ e₁ₗ)`. -/
  bind₁_map_eq (j : τ₂) : bind₁ map (f₂ j) = ∑ l, coeff j l * f₁ l

variable {f₁ : τ₁ → MvPolynomial σ₁ k} {f₂ : τ₂ → MvPolynomial σ₂ k} (g : ZeroLocusHom f₁ f₂)

/-- The ideal of `Sing(Z₂)_{Z₁} = cl(Sing(Z₂) ×_{Z₂} Z₁)` in `k[x₁, y₂]`: `f₁(x₁)` and the
pulled-back Jacobian relations `∑ⱼ (∂f₂ⱼ/∂x₂ᵢ)(φ(x₁)) y₂ⱼ`.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and the geometric Langlands
conjecture*, §2.4.1, unnumbered.
Catalogue: rt-con-singular-codifferential. -/
noncomputable def singPullbackIdeal : Ideal (MvPolynomial (σ₁ ⊕ τ₂) k) :=
  Ideal.span (Set.range (fun l => rename Sum.inl (f₁ l)) ∪
    Set.range fun i : σ₂ => ∑ j, rename Sum.inl (bind₁ g.map (pderiv i (f₂ j))) * X (Sum.inr j))

/-- The coordinate ring of `Sing(Z₂)_{Z₁} = cl(Spec_{Z₁} Sym f^*(T(Z₂)[1]))`.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and the geometric Langlands
conjecture*, §2.4.1, unnumbered.
Catalogue: rt-con-singular-codifferential. -/
abbrev SingPullbackRing := MvPolynomial (σ₁ ⊕ τ₂) k ⧸ singPullbackIdeal g

/-- The singular codifferential on ambient coordinates, `k[x₁, y₁] → k[x₁, y₂]`: `x₁ ↦ x₁`,
`y₁ₗ ↦ ∑ⱼ cⱼₗ(x₁) y₂ⱼ`, the transpose of `c : H¹(T(Z₁)) → f^*H¹(T(Z₂))`.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and the geometric Langlands
conjecture*, §2.4.1, unnumbered.
Catalogue: rt-con-singular-codifferential. -/
noncomputable def singCodiffAmbient : MvPolynomial (σ₁ ⊕ τ₁) k →ₐ[k] MvPolynomial (σ₁ ⊕ τ₂) k :=
  aeval (Sum.elim (X ∘ Sum.inl) fun l => ∑ j, rename Sum.inl (g.coeff j l) * X (Sum.inr j))

/-- The singular codifferential `Sing(f) : Sing(Z₂)_{Z₁} → Sing(Z₁)` on coordinate rings,
`singCodiffAmbient` descended: it respects the Jacobian relations by the chain rule.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and the geometric Langlands
conjecture*, §2.4.1, unnumbered.
Catalogue: rt-con-singular-codifferential. -/
noncomputable def singCodiff : SingRing f₁ →ₐ[k] SingPullbackRing g :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ k _).comp (singCodiffAmbient g)) fun a ha => by
  classical
  have hA (p : MvPolynomial σ₁ k) : singCodiffAmbient g (rename Sum.inl p) = rename Sum.inl p := by
    rw [singCodiffAmbient, aeval_rename, Sum.elim_comp_inl, ← rename_eq_aeval]
  have hB (l : τ₁) : singCodiffAmbient g (X (Sum.inr l)) =
      ∑ j, rename Sum.inl (g.coeff j l) * X (Sum.inr j) := by
    rw [singCodiffAmbient, aeval_X, Sum.elim_inr]
  have chain (p : MvPolynomial σ₂ k) (i : σ₁) :
      pderiv i (bind₁ g.map p) = ∑ m, bind₁ g.map (pderiv m p) * pderiv i (g.map m) := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp only [algHom_C, algebraMap_eq, derivation_C, map_zero, zero_mul, Finset.sum_const_zero]
    | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
    | mul_X p n hp =>
      simp only [map_mul, bind₁_X_right, Derivation.leibniz, smul_eq_mul, map_add, hp, pderiv_X,
        Pi.single_apply, apply_ite (bind₁ g.map), map_zero, mul_ite, mul_one, mul_zero,
        add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]
  have key (i : σ₁) (j : τ₂) : ∑ l, g.coeff j l * pderiv i (f₁ l) = ∑ m, bind₁ g.map
      (pderiv m (f₂ j)) * pderiv i (g.map m) - ∑ l, f₁ l * pderiv i (g.coeff j l) := by
    rw [← chain, g.bind₁_map_eq, map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
    ring
  have h1 (l : τ₁) : Ideal.Quotient.mk (singPullbackIdeal g) (rename Sum.inl (f₁ l)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl ⟨l, rfl⟩))
  have h2 (m : σ₂) : ∑ j, Ideal.Quotient.mk (singPullbackIdeal g)
      (rename Sum.inl (bind₁ g.map (pderiv m (f₂ j)))) *
        Ideal.Quotient.mk (singPullbackIdeal g) (X (Sum.inr j)) = 0 := by
    have hm : (∑ j, rename Sum.inl (bind₁ g.map (pderiv m (f₂ j))) * X (Sum.inr j) :
        MvPolynomial (σ₁ ⊕ τ₂) k) ∈ singPullbackIdeal g := Ideal.subset_span (Or.inr ⟨m, rfl⟩)
    rw [← Ideal.Quotient.eq_zero_iff_mem] at hm
    simpa only [map_sum, map_mul] using hm
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  induction ha using Submodule.span_induction with
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  | smul b x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx
  | mem x hx =>
  rcases hx with ⟨l, rfl⟩ | ⟨i, rfl⟩
  · rw [hA]; exact Ideal.subset_span (Or.inl ⟨l, rfl⟩)
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simp only [map_sum, map_mul, hA, hB, Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ j, ∑ m, Ideal.Quotient.mk (singPullbackIdeal g) (rename Sum.inl (pderiv i (g.map m))) *
      (Ideal.Quotient.mk (singPullbackIdeal g) (rename Sum.inl (bind₁ g.map (pderiv m (f₂ j)))) *
        Ideal.Quotient.mk (singPullbackIdeal g) (X (Sum.inr j)))
  swap
  · rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun m _ => by rw [← Finset.mul_sum, h2 m, mul_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := congrArg (fun p => Ideal.Quotient.mk (singPullbackIdeal g) (rename Sum.inl p) *
    Ideal.Quotient.mk (singPullbackIdeal g) (X (Sum.inr j))) (key i j)
  simp only [map_sub, map_sum, map_mul, h1, zero_mul, Finset.sum_const_zero, sub_zero,
    Finset.sum_mul] at this
  exact (Finset.sum_congr rfl fun l _ => by ring).trans
    (this.trans (Finset.sum_congr rfl fun m _ => by ring))

end QuasiSmooth

end AlgebraicGeometry

namespace CochainComplex

variable {k : Type u} [CommRing k]

/-- An orientation over `k` of a surface `Σ`, on its cochain complex `C = C*(Σ; k)`: a trace
`C² → k` vanishing on coboundaries that induces `H²(C) = Z²/B² ≅ k`, i.e. it is onto `k` on the
2-cocycles `Z² = ker d²` and its kernel on `Z²` is `B² = im d¹`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §11.6.3, eq. (11.26).
Catalogue: rt-con-map-loc-ga-1-1-orientation. -/
structure SurfaceOrientation (C : CochainComplex (ModuleCat.{u} k) ℤ) where
  /-- Evaluation on the fundamental class. -/
  trace : C.X 2 ⟶ ModuleCat.of k k
  d_comp_trace : C.d 1 2 ≫ trace = 0
  /-- `H²(C) → k` is onto: the trace is onto on the 2-cocycles. -/
  surjective_trace : Function.Surjective (trace.hom ∘ₗ (LinearMap.ker (C.d 2 3).hom).subtype)
  /-- `H²(C) → k` is injective: a 2-cocycle with trace zero is a coboundary. -/
  ker_trace_inf_ker_le :
    LinearMap.ker trace.hom ⊓ LinearMap.ker (C.d 2 3).hom ≤ LinearMap.range (C.d 1 2).hom

/-- The map `Loc_{𝔾_a} → H²(Σ)[-1] ≅ 𝔸¹[-1]` from an orientation, as the map of complexes
`C*(Σ)[1] → τ^{≥1}(C*(Σ)[1]) ≅ k[-1]` whose vectorial stacks it is.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §11.6.3, eq. (11.26).
Catalogue: rt-con-map-loc-ga-1-1-orientation. -/
noncomputable def SurfaceOrientation.locGaToShiftedLine {C : CochainComplex (ModuleCat.{u} k) ℤ}
    (o : C.SurfaceOrientation) : C⟦(1 : ℤ)⟧ ⟶
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 2).obj (ModuleCat.of k k))⟦(1 : ℤ)⟧ :=
  (HomologicalComplex.mkHomToSingle o.trace fun i hi => by
    obtain rfl : i = 1 := by simp only [ComplexShape.up_Rel] at hi; omega
    exact o.d_comp_trace)⟦(1 : ℤ)⟧'

end CochainComplex

namespace LieModuleCat

open ModuleCat TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable (k : Type u) [Field k] (L : Type u) [LieRing L] [LieAlgebra k L]

/-- The fiber functor `oblv_𝔥 : 𝔥-mod → Vect`, `𝔥-mod = U(𝔥)`-mod, forgetting the action.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §10.1.1,
unnumbered.
Catalogue: rt-def-symmetric-monoidal-category-h-mod-modules-connective-lie-alg. -/
noncomputable def oblv : ModuleCat.{u} (UniversalEnvelopingAlgebra k L) ⥤ ModuleCat.{u} k :=
  ModuleCat.restrictScalars (algebraMap k (UniversalEnvelopingAlgebra k L))

/-- The tensor product of `𝔥`-modules: `M ⊗_k N` with `x(m ⊗ n) = xm ⊗ n + m ⊗ xn`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §10.1.1,
unnumbered.
Catalogue: rt-def-symmetric-monoidal-category-h-mod-modules-connective-lie-alg. -/
noncomputable def tensorObj (M N : ModuleCat.{u} (UniversalEnvelopingAlgebra k L)) :
    ModuleCat.{u} (UniversalEnvelopingAlgebra k L) :=
  let ρ (P : ModuleCat.{u} (UniversalEnvelopingAlgebra k L)) : L →ₗ⁅k⁆ Module.End k P :=
    (Algebra.lsmul k k P (A := UniversalEnvelopingAlgebra k L)).toLieHom.comp
      (UniversalEnvelopingAlgebra.ι k (L := L))
  letI := LieRingModule.compLieHom M (ρ M)
  letI := LieModule.compLieHom M (ρ M)
  letI := LieRingModule.compLieHom N (ρ N)
  letI := LieModule.compLieHom N (ρ N)
  letI : Module (UniversalEnvelopingAlgebra k L) (M ⊗[k] N) := Module.compHom _
    (UniversalEnvelopingAlgebra.lift k (LieModule.toEnd k L (M ⊗[k] N))).toRingHom
  ModuleCat.of _ (M ⊗[k] N)

/-- The unit of `𝔥-mod`: the trivial module `k`, `U(𝔥)` acting through the augmentation.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §10.1.1,
unnumbered.
Catalogue: rt-def-symmetric-monoidal-category-h-mod-modules-connective-lie-alg. -/
noncomputable def unitObj : ModuleCat.{u} (UniversalEnvelopingAlgebra k L) :=
  letI : Module (UniversalEnvelopingAlgebra k L) k :=
    Module.compHom k (UniversalEnvelopingAlgebra.lift k (0 : L →ₗ⁅k⁆ k)).toRingHom
  ModuleCat.of _ k

open MonoidalCategory

local notation "ιU" => UniversalEnvelopingAlgebra.ι k

/-- `k ⊂ U(𝔥)` acts on `M ⊗_k N` as on the `k`-tensor product.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §10.1.1,
unnumbered.
Catalogue: rt-def-symmetric-monoidal-category-h-mod-modules-connective-lie-alg. -/
private theorem tensorObj_algebraMap_smul {M N : ModuleCat.{u} (UniversalEnvelopingAlgebra k L)}
    (c : k) (t : M ⊗[k] N) :
    algebraMap k (UniversalEnvelopingAlgebra k L) c • @id (tensorObj k L M N) t =
      (c • t : M ⊗[k] N) := by
  change (UniversalEnvelopingAlgebra.lift k (L := L) (A := Module.End k (M ⊗[k] N)) _)
    (algebraMap k _ c) t = _
  rw [AlgHom.commutes, Module.algebraMap_end_apply]

/-- The Leibniz action of `x ∈ 𝔥` on `M ⊗_k N`: `x(m ⊗ n) = xm ⊗ n + m ⊗ xn`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §10.1.1,
unnumbered.
Catalogue: rt-def-symmetric-monoidal-category-h-mod-modules-connective-lie-alg. -/
private theorem tensorObj_ι_smul_tmul {M N : ModuleCat.{u} (UniversalEnvelopingAlgebra k L)} (x : L)
    (m : M) (n : N) :
    ιU x • @id (tensorObj k L M N) (m ⊗ₜ[k] n) =
      ((ιU x • m) ⊗ₜ[k] n +
        m ⊗ₜ[k] (ιU x • n) : M ⊗[k] N) := by
  change (UniversalEnvelopingAlgebra.lift k (L := L) (A := Module.End k (M ⊗[k] N)) _)
    (ιU x) (m ⊗ₜ[k] n) = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- `𝔥` acts by zero on the unit `k`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §10.1.1,
unnumbered.
Catalogue: rt-def-symmetric-monoidal-category-h-mod-modules-connective-lie-alg. -/
private theorem unitObj_ι_smul (x : L) (c : unitObj k L) : ιU x • c = 0 := by
  change UniversalEnvelopingAlgebra.lift k (0 : L →ₗ⁅k⁆ k) (ιU x) * (show k from c) = 0
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  exact zero_mul _

variable {k L}

/-- A `k`-linear map of underlying spaces commuting with the action of `𝔥` is a map of
`𝔥`-modules.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §10.1.1,
unnumbered.
Catalogue: rt-def-symmetric-monoidal-category-h-mod-modules-connective-lie-alg. -/
noncomputable def homMk {M N : ModuleCat.{u} (UniversalEnvelopingAlgebra k L)}
    (f : (oblv k L).obj M ⟶ (oblv k L).obj N)
    (hf : ∀ (x : L) (m : M), f.hom (ιU x • m) =
      ιU x • @id N (f.hom m)) : M ⟶ N :=
  ModuleCat.ofHom
    { toFun := f.hom
      map_add' := f.hom.map_add
      map_smul' := fun a m => by
        obtain ⟨t, rfl⟩ : ∃ t, UniversalEnvelopingAlgebra.mkAlgHom k L t = a :=
          RingCon.mkₐ_surjective (α := k) _ a
        induction t using TensorAlgebra.induction generalizing m with
        | algebraMap c =>
          rw [AlgHom.commutes]
          exact f.hom.map_smul c m
        | ι y => exact hf y m
        | mul a b ha hb =>
          rw [map_mul, mul_smul, ha, hb]
          exact (mul_smul _ _ (@id N (f.hom m))).symm
        | add a b ha hb =>
          rw [map_add, add_smul]
          refine (f.hom.map_add _ _).trans ?_
          rw [ha, hb]
          exact (add_smul _ _ (@id N (f.hom m))).symm }

/-- A `k`-linear isomorphism of underlying spaces commuting with the action of `𝔥` is an
isomorphism of `𝔥`-modules.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §10.1.1,
unnumbered.
Catalogue: rt-def-symmetric-monoidal-category-h-mod-modules-connective-lie-alg. -/
noncomputable def isoMk {M N : ModuleCat.{u} (UniversalEnvelopingAlgebra k L)}
    (e : (oblv k L).obj M ≅ (oblv k L).obj N)
    (he : ∀ (x : L) (m : M), e.hom.hom (ιU x • m) =
      ιU x • @id N (e.hom.hom m)) : M ≅ N where
  hom := homMk e.hom he
  inv := homMk e.inv fun x n => by
    have h2 (y : N) : e.hom.hom (e.inv.hom y) = y := e.inv_hom_id_apply y
    apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
    exact (h2 _).trans ((congrArg (fun y => ιU x • @id N y)
      (h2 n)).symm.trans (he x (e.inv.hom n)).symm)
  hom_inv_id := by ext m; exact e.hom_inv_id_apply m
  inv_hom_id := by ext m; exact e.inv_hom_id_apply m

variable (k L) in
/-- The monoidal structure of `oblv_𝔥` on tensor products: `oblv M ⊗_k oblv N = oblv (M ⊗ N)`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §10.1.1,
unnumbered.
Catalogue: rt-def-symmetric-monoidal-category-h-mod-modules-connective-lie-alg. -/
noncomputable def tensorObjIso (M N : ModuleCat.{u} (UniversalEnvelopingAlgebra k L)) :
    (oblv k L).obj M ⊗ (oblv k L).obj N ≅ (oblv k L).obj (tensorObj k L M N) :=
  LinearEquiv.toModuleIso
    { toFun := id
      invFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun c t => (tensorObj_algebraMap_smul k L c t).symm
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable (k L) in
/-- The monoidal structure of `oblv_𝔥` on units: `k = oblv k`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §10.1.1,
unnumbered.
Catalogue: rt-def-symmetric-monoidal-category-h-mod-modules-connective-lie-alg. -/
noncomputable def unitObjIso : 𝟙_ (ModuleCat.{u} k) ≅ (oblv k L).obj (unitObj k L) :=
  LinearEquiv.toModuleIso
    { toFun := id
      invFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun c (t : k) => by
        change c * t = UniversalEnvelopingAlgebra.lift k (0 : L →ₗ⁅k⁆ k) (algebraMap k _ c) * t
        rw [AlgHom.commutes]
        rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- A `k`-linear map out of `M ⊗_k N` commutes with `x ∈ 𝔥` once it does on pure tensors.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §10.1.1,
unnumbered.
Catalogue: rt-def-symmetric-monoidal-category-h-mod-modules-connective-lie-alg. -/
private theorem hom_ι_smul_of_tmul {M N P : ModuleCat.{u} (UniversalEnvelopingAlgebra k L)}
    (g : (oblv k L).obj (tensorObj k L M N) ⟶ (oblv k L).obj P) (x : L)
    (h : ∀ (m : M) (n : N), g.hom (ιU x • @id (tensorObj k L M N)
      (m ⊗ₜ[k] n)) = ιU x • @id P (g.hom (m ⊗ₜ[k] n)))
    (t : tensorObj k L M N) :
    g.hom (ιU x • t) =
      ιU x • @id P (g.hom t) := by
  induction t using TensorProduct.induction_on with
  | zero =>
    have e1 : ιU x • (0 : tensorObj k L M N) = 0 := smul_zero _
    refine (congrArg g.hom e1).trans ((g.hom.map_zero).trans ?_)
    refine Eq.trans ?_ (congrArg (fun y => ιU x • @id P y)
      (g.hom.map_zero)).symm
    exact (smul_zero (A := P) _).symm
  | tmul m n => exact h m n
  | add a b ha hb =>
    have e1 : ιU x • @id (tensorObj k L M N) (a + b) =
        ιU x • @id (tensorObj k L M N) a +
          ιU x • @id (tensorObj k L M N) b :=
      smul_add _ _ _
    refine (congrArg g.hom e1).trans ((g.hom.map_add _ _).trans ?_)
    erw [ha, hb]
    refine Eq.trans ?_ (congrArg (fun y => ιU x • @id P y)
      (g.hom.map_add a b)).symm
    exact (smul_add (ιU x) (@id P (g.hom a)) (@id P (g.hom b))).symm

/-- The tensor product of `𝔥-mod` on maps, its associator and unitors: those of `k`-modules.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §10.1.1,
unnumbered.
Catalogue: rt-def-symmetric-monoidal-category-h-mod-modules-connective-lie-alg. -/
noncomputable abbrev monoidalCategoryStruct :
    MonoidalCategoryStruct (ModuleCat.{u} (UniversalEnvelopingAlgebra k L)) where
  tensorObj := tensorObj k L
  whiskerLeft X Y₁ Y₂ f :=
    homMk ((tensorObjIso k L X Y₁).inv ≫ ((oblv k L).obj X ◁ (oblv k L).map f) ≫
      (tensorObjIso k L X Y₂).hom) fun x => hom_ι_smul_of_tmul _ x fun m n => by
        refine (congrArg _ (tensorObj_ι_smul_tmul k L x m n)).trans ?_
        refine ((LinearMap.map_add _ _ _).trans ?_).trans
          (tensorObj_ι_smul_tmul k L x m (f.hom n)).symm
        change (ιU x • m) ⊗ₜ[k] f.hom n + m ⊗ₜ[k] f.hom (ιU x • n) = _
        rw [f.hom.map_smul]
  whiskerRight {X₁ X₂} f Y :=
    homMk ((tensorObjIso k L X₁ Y).inv ≫ ((oblv k L).map f ▷ (oblv k L).obj Y) ≫
      (tensorObjIso k L X₂ Y).hom) fun x => hom_ι_smul_of_tmul _ x fun m n => by
        refine (congrArg _ (tensorObj_ι_smul_tmul k L x m n)).trans ?_
        refine ((LinearMap.map_add _ _ _).trans ?_).trans
          (tensorObj_ι_smul_tmul k L x (f.hom m) n).symm
        change f.hom (ιU x • m) ⊗ₜ[k] n + f.hom m ⊗ₜ[k] (ιU x • n) = _
        rw [f.hom.map_smul]
  tensorHom {X₁ Y₁ X₂ Y₂} f g :=
    homMk ((tensorObjIso k L X₁ X₂).inv ≫ ((oblv k L).map f ⊗ₘ (oblv k L).map g) ≫
      (tensorObjIso k L Y₁ Y₂).hom) fun x => hom_ι_smul_of_tmul _ x fun m n => by
        refine (congrArg _ (tensorObj_ι_smul_tmul k L x m n)).trans ?_
        refine ((LinearMap.map_add _ _ _).trans ?_).trans
          (tensorObj_ι_smul_tmul k L x (f.hom m) (g.hom n)).symm
        change f.hom (ιU x • m) ⊗ₜ[k] g.hom n + f.hom m ⊗ₜ[k] g.hom (ιU x • n) = _
        rw [f.hom.map_smul, g.hom.map_smul]
  tensorUnit := unitObj k L
  associator X Y Z := isoMk
    (((tensorObjIso k L _ _).symm ≪≫ ((tensorObjIso k L _ _).symm ⊗ᵢ .refl _)) ≪≫
      α_ ((oblv k L).obj X) ((oblv k L).obj Y) ((oblv k L).obj Z) ≪≫
        ((.refl _ ⊗ᵢ tensorObjIso k L _ _) ≪≫ tensorObjIso k L _ _)) fun x =>
    hom_ι_smul_of_tmul _ x fun t z => by
      induction t using TensorProduct.induction_on with
      | zero =>
        erw [TensorProduct.zero_tmul, smul_zero (A := tensorObj k L (tensorObj k L X Y) Z),
          LinearMap.map_zero, smul_zero (A := tensorObj k L X (tensorObj k L Y Z))]
        rfl
      | add a b ha hb =>
        erw [TensorProduct.add_tmul, smul_add, LinearMap.map_add, ha, hb, LinearMap.map_add,
          smul_add]
        rfl
      | tmul m n =>
        refine (congrArg _ (tensorObj_ι_smul_tmul k L x (M := tensorObj k L X Y)
          (m ⊗ₜ[k] n) z)).trans ?_
        refine ((LinearMap.map_add _ _ _).trans ?_).trans
          (tensorObj_ι_smul_tmul k L x (N := tensorObj k L Y Z) m (n ⊗ₜ[k] z)).symm
        erw [tensorObj_ι_smul_tmul k L x m n, tensorObj_ι_smul_tmul k L x n z]
        erw [TensorProduct.add_tmul, LinearMap.map_add, TensorProduct.tmul_add]
        exact add_assoc _ _ _
  leftUnitor X := isoMk
    (((tensorObjIso k L _ _).symm ≪≫ ((unitObjIso k L).symm ⊗ᵢ .refl _)) ≪≫
      λ_ ((oblv k L).obj X)) fun x => hom_ι_smul_of_tmul _ x fun c m => by
        refine (congrArg _ (tensorObj_ι_smul_tmul k L x c m)).trans ?_
        erw [unitObj_ι_smul, TensorProduct.zero_tmul, zero_add]
        change algebraMap k (UniversalEnvelopingAlgebra k L) c • (ιU x • m) =
          ιU x • (algebraMap k (UniversalEnvelopingAlgebra k L) c • m)
        rw [← mul_smul, ← mul_smul]
        exact congrArg (· • m) (Algebra.commutes (show k from c) (ιU x))
  rightUnitor X := isoMk
    (((tensorObjIso k L _ _).symm ≪≫ (.refl _ ⊗ᵢ (unitObjIso k L).symm)) ≪≫
      ρ_ ((oblv k L).obj X)) fun x => hom_ι_smul_of_tmul _ x fun m c => by
        refine (congrArg _ (tensorObj_ι_smul_tmul k L x m c)).trans ?_
        erw [unitObj_ι_smul, TensorProduct.tmul_zero, add_zero]
        change algebraMap k (UniversalEnvelopingAlgebra k L) c • (ιU x • m) =
          ιU x • (algebraMap k (UniversalEnvelopingAlgebra k L) c • m)
        rw [← mul_smul, ← mul_smul]
        exact congrArg (· • m) (Algebra.commutes (show k from c) (ιU x))

attribute [local instance] monoidalCategoryStruct

variable (k L) in
/-- `oblv_𝔥` is faithful.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §10.1.1,
unnumbered.
Catalogue: rt-def-symmetric-monoidal-category-h-mod-modules-connective-lie-alg. -/
instance faithful_oblv : (oblv k L).Faithful :=
  inferInstanceAs (ModuleCat.restrictScalars _).Faithful

variable (k L) in
/-- `oblv_𝔥` preserves the tensor product, unit, associator and unitors of `𝔥-mod`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §10.1.1,
unnumbered.
Catalogue: rt-def-symmetric-monoidal-category-h-mod-modules-connective-lie-alg. -/
noncomputable def inducingFunctorData : Monoidal.InducingFunctorData (oblv k L) where
  μIso := tensorObjIso k L
  whiskerLeft_eq _ _ _ _ := rfl
  whiskerRight_eq _ _ := rfl
  tensorHom_eq _ _ := rfl
  εIso := unitObjIso k L
  associator_eq _ _ _ := rfl
  leftUnitor_eq _ := rfl
  rightUnitor_eq _ := rfl

/-- The monoidal category `𝔥-mod`, transported along the faithful `oblv_𝔥`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §10.1.1,
unnumbered.
Catalogue: rt-def-symmetric-monoidal-category-h-mod-modules-connective-lie-alg. -/
noncomputable abbrev monoidalCategory :
    MonoidalCategory (ModuleCat.{u} (UniversalEnvelopingAlgebra k L)) :=
  Monoidal.induced (oblv k L) (inducingFunctorData k L)

attribute [local instance] monoidalCategory

/-- The fiber functor `oblv_𝔥` is monoidal.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §10.1.1,
unnumbered.
Catalogue: rt-def-symmetric-monoidal-category-h-mod-modules-connective-lie-alg. -/
noncomputable instance monoidal_oblv : (oblv k L).Monoidal :=
  Monoidal.fromInducedMonoidal (oblv k L) (inducingFunctorData k L)

/-- The symmetry of `𝔥-mod`, `m ⊗ n ↦ n ⊗ m`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §10.1.1,
unnumbered.
Catalogue: rt-def-symmetric-monoidal-category-h-mod-modules-connective-lie-alg. -/
noncomputable abbrev braidedCategory :
    BraidedCategory (ModuleCat.{u} (UniversalEnvelopingAlgebra k L)) :=
  .ofFaithful (oblv k L) (fun X Y => isoMk
    ((tensorObjIso k L X Y).symm ≪≫ β_ ((oblv k L).obj X) ((oblv k L).obj Y) ≪≫
      tensorObjIso k L Y X) fun x => hom_ι_smul_of_tmul _ x fun m n => by
        refine (congrArg _ (tensorObj_ι_smul_tmul k L x m n)).trans ?_
        refine ((LinearMap.map_add _ _ _).trans ?_).trans
          (tensorObj_ι_smul_tmul k L x n m).symm
        exact add_comm _ _)
    fun X Y => by
      change (tensorObjIso k L X Y).hom ≫ (tensorObjIso k L X Y).inv ≫
        (β_ ((oblv k L).obj X) ((oblv k L).obj Y)).hom ≫ (tensorObjIso k L Y X).hom = _
      exact Iso.hom_inv_id_assoc _ _

attribute [local instance] braidedCategory

/-- The fiber functor `oblv_𝔥` is symmetric monoidal.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §10.1.1,
unnumbered.
Catalogue: rt-def-symmetric-monoidal-category-h-mod-modules-connective-lie-alg. -/
noncomputable instance braided_oblv : (oblv k L).Braided where
  braided X Y := by
    change (tensorObjIso k L X Y).hom ≫ (tensorObjIso k L X Y).inv ≫
        (β_ ((oblv k L).obj X) ((oblv k L).obj Y)).hom ≫ (tensorObjIso k L Y X).hom = _
    exact Iso.hom_inv_id_assoc _ _

/-- The symmetric monoidal category `𝔥-mod`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §10.1.1,
unnumbered.
Catalogue: rt-def-symmetric-monoidal-category-h-mod-modules-connective-lie-alg. -/
noncomputable abbrev symmetricCategory :
    SymmetricCategory (ModuleCat.{u} (UniversalEnvelopingAlgebra k L)) :=
  .ofFaithful (oblv k L)

end LieModuleCat
