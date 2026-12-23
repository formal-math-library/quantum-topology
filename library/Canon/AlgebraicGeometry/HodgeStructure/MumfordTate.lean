import Canon.AlgebraicGeometry.HodgeStructure.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.TensorProduct.Free

noncomputable section

universe u v w

open CategoryTheory TensorProduct Topology Manifold

/-- `r : 𝔾_{m,ℂ} → 𝕊_ℂ` on `ℂ`-points, `𝕊(ℂ) = ℂˣ × ℂˣ` via `(z, z̄)`: `z ∘ r = id`, `z̄ ∘ r = 1`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.3, p. 127.
Catalogue: nt-def-the-homomorphisms-r-and-w-on-the-deligne-torus. -/
def AlgebraicTorus.deligneTorusR : ℂˣ →* ℂˣ × ℂˣ := MonoidHom.inl ℂˣ ℂˣ

/-- `w : 𝔾_m → 𝕊` (`AlgebraicTorus.deligneTorusWeight`) on `ℂ`-points: `z ∘ w = z̄ ∘ w = x⁻¹`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.3, p. 127.
Catalogue: nt-def-the-homomorphisms-r-and-w-on-the-deligne-torus. -/
def AlgebraicTorus.deligneTorusWeightC : ℂˣ →* ℂˣ × ℂˣ := invMonoidHom.prod invMonoidHom

namespace HodgeStructure

variable {R : Type*} [CommRing R] [Algebra R ℝ] [Algebra R ℂ] [IsScalarTower R ℝ ℂ]
  {V : Type*} [AddCommGroup V] [Module R V]

/-- A family `(h_s)_{s ∈ S}` of Hodge structures over a complex manifold `S` satisfies Griffiths
transversality: for every local section `e` of `F^p` near `s₀` that is `ℂ`-differentiable at `s₀`
(every `ψ ∘ e` is) and every `ℂ`-linear `φ` vanishing on `F^{p-1}_{s₀}`, `d(φ ∘ e)_{s₀} = 0`, i.e.
`∂F^p ⊆ F^{p-1}`.
See more: Milne, *Introduction to Shimura Varieties*, §Variations of Hodge structures, unnumbered,
p. 29.
Catalogue: nt-def-griffiths-transversality. -/
def IsGriffithsTransversal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℂ E H) {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] (h : S → HodgeStructure R V) : Prop :=
  ∀ (p : ℤ) (s₀ : S) (e : S → ℂ ⊗[R] V), (∀ᶠ s in 𝓝 s₀, e s ∈ (h s).filtration p) →
    (∀ ψ : ℂ ⊗[R] V →ₗ[ℂ] ℂ, MDifferentiableAt I 𝓘(ℂ) (fun s => ψ (e s)) s₀) →
    ∀ φ : ℂ ⊗[R] V →ₗ[ℂ] ℂ, (∀ x ∈ (h s₀).filtration (p - 1), φ x = 0) →
      mfderiv I 𝓘(ℂ) (fun s => φ (e s)) s₀ = 0

end HodgeStructure

namespace LinearMap.GeneralLinearGroup

open Module.Free

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

/-- The matrix entry `g_{ij}` of `g ∈ GL(A ⊗ V)` in the basis `1 ⊗ bⱼ`, `b` the chosen basis of `V`.
See more: Milne, *Introduction to Shimura Varieties*, p. 31, Aside, unnumbered.
Catalogue: nt-def-mumford-tate-group. -/
def coord (A : Type u) [CommRing A] [Algebra k A] (g : GeneralLinearGroup A (A ⊗[k] V))
    (ij : ChooseBasisIndex k V × ChooseBasisIndex k V) : A :=
  (Algebra.TensorProduct.basis A (chooseBasis k V)).repr
    ((g : Module.End A (A ⊗[k] V)) (Algebra.TensorProduct.basis A (chooseBasis k V) ij.2)) ij.1

variable (V) in
/-- The `A`-points `{g ∈ GL(A ⊗ V) | f(g_{ij}) = 0 for f ∈ S}` of the zero locus of `S`.
See more: Milne, *Introduction to Shimura Varieties*, p. 31, Aside, unnumbered.
Catalogue: nt-def-mumford-tate-group. -/
def zeroLocus (S : Set (MvPolynomial (ChooseBasisIndex k V × ChooseBasisIndex k V) k))
    (A : Type u) [CommRing A] [Algebra k A] : Set (GeneralLinearGroup A (A ⊗[k] V)) :=
  {g | ∀ f ∈ S, MvPolynomial.aeval (coord A g) f = 0}

variable (k V) in
/-- An algebraic subgroup `H ⊆ GL(V)` over `k`: polynomial equations in the matrix entries whose
zero locus `H(A)` is a subgroup of `GL(A ⊗ V)` for every `k`-algebra `A`.
See more: Milne, *Introduction to Shimura Varieties*, p. 31, Aside, unnumbered.
Catalogue: nt-def-mumford-tate-group. -/
structure AlgebraicSubgroup [FiniteDimensional k V] where
  /-- The defining equations. -/
  equations : Set (MvPolynomial (ChooseBasisIndex k V × ChooseBasisIndex k V) k)
  /-- `1 ∈ H(A)`. -/
  one_mem (A : Type u) [CommRing A] [Algebra k A] : 1 ∈ zeroLocus V equations A
  /-- `H(A)` is closed under products. -/
  mul_mem (A : Type u) [CommRing A] [Algebra k A] {g g' : GeneralLinearGroup A (A ⊗[k] V)} :
    g ∈ zeroLocus V equations A → g' ∈ zeroLocus V equations A → g * g' ∈ zeroLocus V equations A
  /-- `H(A)` is closed under inverses. -/
  inv_mem (A : Type u) [CommRing A] [Algebra k A] {g : GeneralLinearGroup A (A ⊗[k] V)} :
    g ∈ zeroLocus V equations A → g⁻¹ ∈ zeroLocus V equations A

namespace AlgebraicSubgroup

variable [FiniteDimensional k V] (H : AlgebraicSubgroup k V)

/-- The group `H(A) ⊆ GL(A ⊗ V)` of `A`-points.
See more: Milne, *Introduction to Shimura Varieties*, p. 31, Aside, unnumbered.
Catalogue: nt-def-mumford-tate-group. -/
def points (A : Type u) [CommRing A] [Algebra k A] :
    Subgroup (GeneralLinearGroup A (A ⊗[k] V)) where
  carrier := zeroLocus V H.equations A
  one_mem' := H.one_mem A
  mul_mem' := H.mul_mem A
  inv_mem' := H.inv_mem A

section Transport

variable {W : Type w} [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- The `(i, j)` entry of `T⁻¹ X T`, `T` the matrix of `t : V ≃ W` in the chosen bases: the entry
`(t_A⁻¹ g t_A)_{ij}` as a polynomial in the entries of `g ∈ GL(A ⊗ W)`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.9, p. 130.
Catalogue: nt-def-h-structure-on-a-vector-space. -/
def conjEntry (t : V ≃ₗ[k] W) (ij : ChooseBasisIndex k V × ChooseBasisIndex k V) :
    MvPolynomial (ChooseBasisIndex k W × ChooseBasisIndex k W) k :=
  ∑ l, (∑ m, MvPolynomial.C
      (LinearMap.toMatrix (chooseBasis k W) (chooseBasis k V) t.symm.toLinearMap ij.1 m) *
        MvPolynomial.X (m, l)) *
    MvPolynomial.C (LinearMap.toMatrix (chooseBasis k V) (chooseBasis k W) t.toLinearMap l ij.2)

/-- The algebraic subgroup `t H t⁻¹ ⊆ GL(W)` for `t : V ≃ W`: `H`'s equations under the linear
substitution `X ↦ T⁻¹ X T`, with `A`-points `t_A H(A) t_A⁻¹`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.9, p. 130.
Catalogue: nt-def-h-structure-on-a-vector-space. -/
def transport (t : V ≃ₗ[k] W) : AlgebraicSubgroup k W :=
  have key : ∀ (A : Type u) [CommRing A] [Algebra k A] (g : GeneralLinearGroup A (A ⊗[k] W)),
      g ∈ zeroLocus W (MvPolynomial.bind₁ (conjEntry t) '' H.equations) A ↔
        (congrLinearEquiv (t.baseChange k A V W)).symm g ∈ H.points A := by
    intro A _ _ g
    have hc : (fun ij => MvPolynomial.aeval (coord A g) (conjEntry t ij)) =
        coord A ((congrLinearEquiv (t.baseChange k A V W)).symm g) := by
      funext ij
      have hg : ((congrLinearEquiv (t.baseChange k A V W)).symm g : Module.End A (A ⊗[k] V)) =
          (t.symm.toLinearMap.baseChange A ∘ₗ (g : Module.End A (A ⊗[k] W))) ∘ₗ
            t.toLinearMap.baseChange A := by
        ext v
        simp only [congrLinearEquiv_symm, congrLinearEquiv_apply, LinearEquiv.symm_symm,
          ← LinearEquiv.baseChange_symm]
        rfl
      rw [coord, ← LinearMap.toMatrix_apply, hg,
        LinearMap.toMatrix_comp (v₂ := Algebra.TensorProduct.basis A (chooseBasis k W)),
        LinearMap.toMatrix_comp (v₂ := Algebra.TensorProduct.basis A (chooseBasis k W)),
        LinearMap.toMatrix_baseChange, LinearMap.toMatrix_baseChange]
      simp only [Matrix.mul_apply, Matrix.map_apply, conjEntry, map_sum, map_mul,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, coord, LinearMap.toMatrix_apply]
    simp only [zeroLocus, Set.mem_ofPred_eq, Set.forall_mem_image, MvPolynomial.aeval_bind₁, hc]
    rfl
  { equations := MvPolynomial.bind₁ (conjEntry t) '' H.equations
    one_mem := fun A _ _ => (key A 1).2 (by rw [map_one]; exact (H.points A).one_mem)
    mul_mem := fun A _ _ _ _ hg hg' => (key A _).2 (by
      rw [map_mul]; exact (H.points A).mul_mem ((key A _).1 hg) ((key A _).1 hg'))
    inv_mem := fun A _ _ _ hg => (key A _).2 (by
      rw [map_inv]; exact (H.points A).inv_mem ((key A _).1 hg)) }

end Transport

/-- The `H(k)`-orbit `{t ∘ g | g ∈ H(k)}` of an isomorphism `t : V ≃ W`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.9, p. 130.
Catalogue: nt-def-h-structure-on-a-vector-space. -/
def orbit {W : Type w} [AddCommGroup W] [Module k W] (t : V ≃ₗ[k] W) : Set (V ≃ₗ[k] W) :=
  {t' | ofLinearEquiv ((t'.trans t.symm).baseChange k k V V) ∈ H.points k}

/-- An `H`-structure on `W`, for `H ⊆ GL(V)` (`V` a faithful representation): an `H(k)`-orbit of
isomorphisms `V ≃ W`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.9, p. 130.
Catalogue: nt-def-h-structure-on-a-vector-space. -/
structure HStructure (W : Type w) [AddCommGroup W] [Module k W] where
  /-- The isomorphisms in the class. -/
  isos : Set (V ≃ₗ[k] W)
  /-- The class is one `H(k)`-orbit. -/
  exists_eq_orbit : ∃ t, isos = H.orbit t

variable {H} {W : Type w} [AddCommGroup W] [Module k W]

/-- The `H`-structure on `W` given by the class of `t : V ≃ W`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.9, p. 130.
Catalogue: nt-def-h-structure-on-a-vector-space. -/
def HStructure.ofIso (H : AlgebraicSubgroup k V) (t : V ≃ₗ[k] W) : H.HStructure W :=
  ⟨H.orbit t, t, rfl⟩

/-- The permitted isomorphisms `Isom^perm(W ⊗ A, V ⊗ A)`: the `κ` with `κ ∘ t_A ∈ H(A)` for the
`t` in the class.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.9, p. 130.
Catalogue: nt-def-h-structure-on-a-vector-space. -/
def HStructure.permittedIsom (τ : H.HStructure W) (A : Type u) [CommRing A] [Algebra k A] :
    Set (A ⊗[k] W ≃ₗ[A] A ⊗[k] V) :=
  {κ | ∀ t ∈ τ.isos, ofLinearEquiv ((t.baseChange k A V W).trans κ) ∈ H.points A}

/-- The algebraic group `H_W ⊆ GL(W)`: `H`'s equations transported along a representative `t` of
the class, so `H_W(A) = t_A H(A) t_A⁻¹` (the same for every `t` in the class).
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.9, p. 130.
Catalogue: nt-def-h-structure-on-a-vector-space. -/
def HStructure.group [FiniteDimensional k W] (τ : H.HStructure W) : AlgebraicSubgroup k W :=
  H.transport τ.exists_eq_orbit.choose

end AlgebraicSubgroup

end LinearMap.GeneralLinearGroup

namespace HodgeStructure

open LinearMap.GeneralLinearGroup

variable {V : Type v} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- The Mumford–Tate group of a rational Hodge structure `(V, h)`: the smallest algebraic
subgroup `G ⊆ GL(V)` over `ℚ` with `h(𝕊) ⊆ G_ℝ`, i.e. `h_ℂ(𝕊(ℂ)) ⊆ G(ℂ)`; it is cut out by
the equations of all such `G`.
See more: Milne, *Introduction to Shimura Varieties*, p. 31, Aside, unnumbered.
Catalogue: nt-def-mumford-tate-group. -/
def mumfordTateGroup (h : HodgeStructure ℚ V) : AlgebraicSubgroup ℚ V where
  equations := {f | ∃ G : AlgebraicSubgroup ℚ V,
    (∀ z, h.hodgeActionC z ∈ G.points ℂ) ∧ f ∈ G.equations}
  one_mem A _ _ _ := fun ⟨G, _, hf⟩ => G.one_mem A _ hf
  mul_mem A _ _ _ _ hg hg' _ := fun ⟨G, hG, hf⟩ =>
    G.mul_mem A (fun f hf => hg f ⟨G, hG, hf⟩) (fun f hf => hg' f ⟨G, hG, hf⟩) _ hf
  inv_mem A _ _ _ hg _ := fun ⟨G, hG, hf⟩ => G.inv_mem A (fun f hf => hg f ⟨G, hG, hf⟩) _ hf

end HodgeStructure
