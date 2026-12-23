import Canon.AlgebraicTopology.Spectrum.Orthogonal.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.Finiteness.Bilinear
import Mathlib.Topology.Algebra.Module.FiniteDimension
/-!
# Labelled configurations of orthogonal subspaces

Families of pairwise orthogonal subspaces of a complex inner product space, labelled by a based set
or a based space, with their topology, their products, and the unitary operators that they give for
labels on the circle.
-/

open scoped TensorProduct InnerProductSpace

noncomputable section

variable (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℂ U]

/-- A configuration `C(U, A)` of pairwise orthogonal subspaces of `U` labelled by a based set
`(A, a₀)`: the subspace at `a₀` is zero and the span of all of them is finite-dimensional.
A any type, U any dimension; finite span is the library's extension. For infinite `A` the
finite-span field forces all but finitely many subspaces to be zero.

Convention: the source's construction has several parts; this declaration is the points of `C(U,A)`: families over all of `A`, zero at `a₀`, of finite-dimensional span (for finite `A`: each `E_a` is). The others: `OrthogonalConfiguration.instTopologicalSpace` (topology), `empty` (basepoint), `map` (`C(U,α)`).

See more: Schwede, Global homotopy theory, Construction 6.3.1.
See more: Schwede, Symmetric spectra, p. 20, unnumbered (preparations for Example 1.20).
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
@[ext]
structure OrthogonalConfiguration (A : Type*) (a₀ : A) where
  /-- The subspace carrying the label `a`. -/
  space : A → Submodule ℂ U
  space_basepoint : space a₀ = ⊥
  pairwise_isOrtho : Pairwise fun a b => space a ⟂ space b
  finiteDimensional_iSup : FiniteDimensional ℂ ↥(⨆ a, space a)

namespace OrthogonalConfiguration

variable {U} {A B : Type*} {a₀ : A} {b₀ : B}

/-- The family of zero subspaces is pairwise orthogonal. -/
theorem pairwise_isOrtho_bot : Pairwise fun _ _ : A => (⊥ : Submodule ℂ U) ⟂ ⊥ :=
  fun _ _ _ => Submodule.isOrtho_bot_left

/-- The basepoint of `C(U, A)`: every subspace is zero.
See more: Schwede, Global homotopy theory, Construction 6.3.1.
See more: Schwede, Symmetric spectra, p. 20, unnumbered (preparations for Example 1.20).
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
def empty : OrthogonalConfiguration U A a₀ where
  space _ := ⊥
  space_basepoint := rfl
  pairwise_isOrtho := pairwise_isOrtho_bot
  finiteDimensional_iSup := Submodule.finiteDimensional_of_le (S₂ := ⊥) (iSup_le fun _ => le_rfl)

open scoped Classical in
/-- The sums of a pairwise orthogonal family of subspaces over the fibres of a map of labels,
with the zero subspace at the basepoint, are pairwise orthogonal. -/
theorem pairwise_isOrtho_fibreSum (α : A → B) (E : OrthogonalConfiguration U A a₀) :
    Pairwise fun b c : B => (if b = b₀ then ⊥ else ⨆ a : {a // α a = b}, E.space a) ⟂
      if c = b₀ then ⊥ else ⨆ a : {a // α a = c}, E.space a := by
  intro b c hbc
  split_ifs <;> first
    | exact Submodule.isOrtho_bot_left
    | exact Submodule.isOrtho_bot_right
    | exact Submodule.isOrtho_iSup_left.2 fun a => Submodule.isOrtho_iSup_right.2 fun a' =>
        E.pairwise_isOrtho fun h => hbc (a.2.symm.trans ((congrArg α h).trans a'.2))

open scoped Classical in
/-- The Γ-space structure `C(U, α)`: `(Eₐ) ↦ (F_b)` with `F_b = ⊕_{α a = b} Eₐ` for `b ≠ b₀` and
`F_{b₀} = 0`, so that spaces sent to the basepoint are discarded.

Convention: `α` is any map of labels, where the source has a based map of finite based sets: the subspaces whose labels go to `b₀` are dropped, and for a based `α` this is the source's `C(U,α)`.

See more: Schwede, Global homotopy theory, Construction 6.3.1.
See more: Schwede, Symmetric spectra, p. 20, unnumbered (preparations for Example 1.20).
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
def map (α : A → B) (E : OrthogonalConfiguration U A a₀) : OrthogonalConfiguration U B b₀ where
  space b := if b = b₀ then ⊥ else ⨆ a : {a // α a = b}, E.space a
  space_basepoint := if_pos rfl
  pairwise_isOrtho := pairwise_isOrtho_fibreSum α E
  finiteDimensional_iSup := by
    have := E.finiteDimensional_iSup
    refine Submodule.finiteDimensional_of_le (S₂ := ⨆ a, E.space a) (iSup_le fun b => ?_)
    split_ifs
    · exact bot_le
    · exact iSup_le fun a => le_iSup E.space a.1

/-- The orthogonal projection of `U` onto the subspace labelled by `a`, the `p_{E_i}` of Schwede's
Remark 6.3.2, p. 629, here as an operator on all of `U`.

Convention: the source's construction has several parts; this declaration is the Grassmannian coordinate in its topology of `C(U,A)` (subspaces of products of Grassmannians of `U`): the member `E_a`, a point of a Grassmannian, as its orthogonal projection, an operator on `U`.

See more: Schwede, Global homotopy theory, Construction 6.3.1.
See more: Schwede, Symmetric spectra, p. 20, unnumbered (preparations for Example 1.20).
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
def projection (E : OrthogonalConfiguration U A a₀) (a : A) : U →L[ℂ] U :=
  haveI := E.finiteDimensional_iSup
  haveI : FiniteDimensional ℂ (E.space a) := Submodule.finiteDimensional_of_le (le_iSup E.space a)
  haveI := FiniteDimensional.complete ℂ (E.space a)
  (E.space a).starProjection

/-- The topology of `C(U, A)` as a subspace of a product of Grassmannians: on configurations inside
a finite-dimensional `W ≤ U` it is induced by the orthogonal projections (operator norm), and a set
is open when it meets every such piece in an open set (the colimit topology for infinite `dim U`).
See Remark 6.3.2, p. 629.
See more: Schwede, Global homotopy theory, Construction 6.3.1.
See more: Schwede, Symmetric spectra, p. 20, unnumbered (preparations for Example 1.20).
Catalogue: ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
instance instTopologicalSpace : TopologicalSpace (OrthogonalConfiguration U A a₀) :=
  ⨆ W : {W : Submodule ℂ U // FiniteDimensional ℂ W},
    TopologicalSpace.coinduced (Subtype.val : {E : OrthogonalConfiguration U A a₀ //
      ∀ a, E.space a ≤ W.1} → _) (TopologicalSpace.induced (fun E a => E.1.projection a)
        (inferInstance : TopologicalSpace (A → U →L[ℂ] U)))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The tensor products of the members of two pairwise orthogonal families of subspaces are
pairwise orthogonal. -/
theorem pairwise_isOrtho_map₂ (E : OrthogonalConfiguration U A a₀)
    (F : OrthogonalConfiguration V B b₀) :
    Pairwise fun p q : A × B =>
      Submodule.map₂ (TensorProduct.mk ℂ U V) (E.space p.1) (F.space p.2) ⟂
        Submodule.map₂ (TensorProduct.mk ℂ U V) (E.space q.1) (F.space q.2) := by
  intro p q hpq
  simp only [Submodule.map₂_eq_span_image2, Submodule.isOrtho_span]
  rintro _ ⟨x, hx, y, hy, rfl⟩ _ ⟨x', hx', y', hy', rfl⟩
  simp only [TensorProduct.mk_apply, TensorProduct.inner_tmul]
  by_cases h : p.1 = q.1
  · rw [(F.pairwise_isOrtho fun h' => hpq (Prod.ext h h')).inner_eq hy hy', mul_zero]
  · rw [(E.pairwise_isOrtho h).inner_eq hx hx', zero_mul]

/-- The external tensor product `(Eₐ) ⊗ (F_b) = (Eₐ ⊗ F_b)` in `U ⊗ V`, indexed by `A × B`; it
vanishes on the wedge `A × {b₀} ∪ {a₀} × B`.
`U ⊗[ℂ] V` is the algebraic tensor product with its inner product, not a completion;
`A` and `B` are arbitrary types.
See more: Schwede, Global homotopy theory, p. 630, unnumbered (eq. 6.3.5-6.3.6).
See more: Schwede, Symmetric spectra, p. 20-21, unnumbered, prose and diagrams.
Catalogue: ht-con-multiplication-and-associativity-commutativity-for-labelled. -/
def tensor (E : OrthogonalConfiguration U A a₀) (F : OrthogonalConfiguration V B b₀) :
    OrthogonalConfiguration (U ⊗[ℂ] V) (A × B) (a₀, b₀) where
  space p := Submodule.map₂ (TensorProduct.mk ℂ U V) (E.space p.1) (F.space p.2)
  space_basepoint := by simp only [E.space_basepoint, Submodule.map₂_bot_left]
  pairwise_isOrtho := pairwise_isOrtho_map₂ E F
  finiteDimensional_iSup := by
    have := E.finiteDimensional_iSup
    have := F.finiteDimensional_iSup
    have := (Submodule.fg_iff_finiteDimensional _).1 (Submodule.FG.map₂ (TensorProduct.mk ℂ U V)
      ((Submodule.fg_iff_finiteDimensional (⨆ a, E.space a)).2 inferInstance)
      ((Submodule.fg_iff_finiteDimensional (⨆ b, F.space b)).2 inferInstance))
    exact Submodule.finiteDimensional_of_le
      (iSup_le fun p => Submodule.map₂_le_map₂ (le_iSup E.space p.1) (le_iSup F.space p.2))

end OrthogonalConfiguration

/-- The labelled configuration space `Λ(K, U) = C(U, K) = ∫^{n₊ ∈ Γ} Kⁿ × C(U, n₊)` of a based
space `(K, k₀)`, in normal form: a class of the coend is written as its `K`-indexed configuration
(finitely many nonzero labels, none at `k₀`). The class map is `mk'`: it is onto, and two tuples
have the same image exactly when `CoendRel`, the relation generated by
`(k ∘ α, E) ∼ (k, α_* E)`, relates them. `U` is any complex inner product space; the source asks
finite or countably infinite dimension.

Convention: the source's construction has several parts; this declaration is the points of `Λ(K,U)`, each class of the quotient in normal form as a family indexed by `K`. The quotient topology, for a topological space `K`, is `LabelledConfiguration.instTopologicalSpace`, coinduced along the class map `mk'`.

See more: Schwede, Symmetric spectra, p. 20, unnumbered, prose (preparations for Example 1.20).
Catalogue: ht-def-labelled-configuration-space-k-u-of-a-based-space. -/
def LabelledConfiguration (K : Type*) (k₀ : K) := OrthogonalConfiguration U K k₀

namespace LabelledConfiguration

variable {U} {K : Type*} (k₀ : K)

/-- The point `[E₁,…,Eₙ; k₁,…,kₙ]` of the coend: labels summed on collision, dropped at `k₀`.
The canonical map Kⁿ × Λ(n₊, U) → Λ(K, U), with n₊ modelled as `Option (Fin n)` based at `none`.
See more: Schwede, Symmetric spectra, p. 20, unnumbered, prose (preparations for Example 1.20).
Catalogue: ht-def-labelled-configuration-space-k-u-of-a-based-space. -/
def mk' {n : ℕ} (k : Fin n → K) (E : OrthogonalConfiguration U (Option (Fin n)) none) :
    LabelledConfiguration U K k₀ :=
  E.map fun o => o.elim k₀ k

/-- The relation of the coend `∫^{n₊ ∈ Γ} Kⁿ × C(U, n₊)` on representatives `(n, k, E)`: the
equivalence relation generated by `(k ∘ α, E) ∼ (k, α_* E)` for based `α : m₊ → n₊`, where `k ∘ α`
gives the label `k₀` to what `α` sends to the basepoint, and `α_* E` is `E.map α`.
See more: Schwede, Symmetric spectra, p. 20, unnumbered, prose (preparations for Example 1.20).
Catalogue: ht-def-labelled-configuration-space-k-u-of-a-based-space. -/
def CoendRel (p q : Σ n : ℕ, (Fin n → K) × OrthogonalConfiguration U (Option (Fin n)) none) :
    Prop :=
  Relation.EqvGen (fun p q : Σ n : ℕ, (Fin n → K) ×
      OrthogonalConfiguration U (Option (Fin n)) none =>
    ∃ α : Option (Fin p.1) → Option (Fin q.1), α none = none ∧
      p.2.1 = (fun i => (α (some i)).elim k₀ q.2.1) ∧ q.2.2 = p.2.2.map α) p q

/-- The coend (quotient) topology from `⊔ₙ Kⁿ × C(U, n₊)`.
Products are ordinary (Top), not compactly generated; relies on
`OrthogonalConfiguration.instTopologicalSpace` (colimit topology).
The topology is coinduced along `mk'`, which is onto with fibres the `CoendRel` classes.
See more: Schwede, Symmetric spectra, p. 20, unnumbered, prose (preparations for Example 1.20).
Catalogue: ht-def-labelled-configuration-space-k-u-of-a-based-space. -/
instance instTopologicalSpace [TopologicalSpace K] :
    TopologicalSpace (LabelledConfiguration U K k₀) :=
  TopologicalSpace.coinduced (fun p : Σ n : ℕ, (Fin n → K) ×
    OrthogonalConfiguration U (Option (Fin n)) none => mk' k₀ p.2.1 p.2.2) inferInstance

variable {k₀} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {L M : Type*} {l₀ : L}

/-- The tensor product multiplication `C(U, K) ∧ C(V, L) → C(U ⊗ V, K ∧ L)` followed by the map of
configurations that a based map `f : K ∧ L → M` induces, written with the pairing
`μ k l = f (k ∧ l)` and the basepoint `m₀ = f ∗`: `[Eᵢ; kᵢ] ∧ [Fⱼ; lⱼ] ↦ [Eᵢ ⊗ Fⱼ; f (kᵢ ∧ lⱼ)]`,
one subspace for each pair `(i, j)`, pieces with equal label summed and pieces at `m₀` dropped.
Since `E ⊗ F` is zero on the wedge, only the values of `μ` off the wedge enter, and any `μ` and
`m₀` come from exactly one such `f`. For `f` the identity of `K ∧ L` it is the multiplication itself.

Convention: with a based change of labels `f : K ∧ L → M` built in, given by `μ(k,l) = f(k ∧ l)` and `m₀ = f(∗)`; every `μ`, `m₀` is of this form, `μ` mattering only off the wedge. The source's map is `f = id`: `M = K ∧ L`, `μ(k,l) = k ∧ l`, `m₀` the basepoint, equal to `LabelledConfiguration.smashMul`.

See more: schwede-global-homotopy-theory p.647
See more: schwede-global-homotopy-theory p.647
Catalogue: ht-con-multiplication-and-associativity-commutativity-for-labelled. -/
def mul (m₀ : M) (μ : K → L → M) (E : LabelledConfiguration U K k₀)
    (F : LabelledConfiguration V L l₀) : LabelledConfiguration (U ⊗[ℂ] V) M m₀ :=
  (OrthogonalConfiguration.tensor E F).map fun p => μ p.1 p.2

/-- The relation on `K × L` that collapses the wedge `K × {l₀} ∪ {k₀} × L`: two pairs are related
when both lie on the wedge. The quotient `Quot (SmashRel k₀ l₀)` is the smash product `K ∧ L`,
based at the class of `(k₀, l₀)`; off the wedge a class is a single pair. For topological spaces
`K` and `L` it carries the quotient topology of the product `K × L`. -/
def SmashRel (k₀ : K) (l₀ : L) (p q : K × L) : Prop :=
  (p.1 = k₀ ∨ p.2 = l₀) ∧ (q.1 = k₀ ∨ q.2 = l₀)

/-- The tensor product multiplication `C(U, K) ∧ C(V, L) → C(U ⊗ V, K ∧ L)`,
`[Eᵢ; kᵢ] ∧ [Fⱼ; lⱼ] ↦ [Eᵢ ⊗ Fⱼ; kᵢ ∧ lⱼ]`, with one subspace for each pair `(i, j)`: in normal
form, the product of `E` and `F` carries `E_k ⊗ F_l` at the label `k ∧ l` off the wedge and zero
at the basepoint of `K ∧ L`. The inner product of `U ⊗ V` is Mathlib's, with
`⟪u ⊗ v, u' ⊗ v'⟫ = ⟪u, u'⟫ ⟪v, v'⟫`. It is `mul` along the quotient map `K × L → K ∧ L`.

Convention: the map of points, on a pair `(E, F)` representing a point of `C(U,K) ∧ C(V,L)`, the wedge going to the basepoint; it is continuous on each `Kⁿ × C(W,n₊) × Lᵐ × C(W',m₊)`. `K ∧ L` is `Quot (SmashRel k₀ l₀)`, based at the class of `(k₀, l₀)`; `U`, `V` are any complex inner product spaces.

See more: schwede-global-homotopy-theory p.647
See more: schwede-global-homotopy-theory p.647 -/
def smashMul (E : LabelledConfiguration U K k₀) (F : LabelledConfiguration V L l₀) :
    LabelledConfiguration (U ⊗[ℂ] V) (Quot (SmashRel k₀ l₀)) (Quot.mk _ (k₀, l₀)) :=
  (OrthogonalConfiguration.tensor E F).map fun p => Quot.mk _ p

/-- `ψ : C(U, S(ℂ)) → U(U)`: multiplication by `λ` on the subspace labelled `λ` and the identity
on the orthogonal complement of their sum, `ψ(E) = 1 + ∑_λ (λ - 1) P_{E_λ}`.
See more: Schwede, Symmetric spectra, p. 22, unnumbered.
Catalogue: ht-con-map-s-c-c-u-identifying-configurations-with-unitary-transfor. -/
def toOperator (E : LabelledConfiguration U Circle 1) : U →L[ℂ] U :=
  1 + ∑ᶠ z : Circle, ((z : ℂ) - 1) • OrthogonalConfiguration.projection E z

end LabelledConfiguration

/-- The Hermitian inner product on `Sym(V) = ⊕ₙ V^{⊗n}/Σₙ` (Mathlib's `SymmetricAlgebra ℂ V`):
symmetric powers of different degrees are orthogonal and on monomials it is the unnormalised
permanent `⟨v₁⋯vₙ, w₁⋯wₙ⟩ = ∑_{σ ∈ Σₙ} ∏ᵢ ⟨vᵢ, w_{σ i}⟩` (Schwede's Proposition 6.3.8), so
`⟨vⁿ, wⁿ⟩ = n! ⟨v, w⟩ⁿ` and `Sym(V) ⊗ Sym(W) ≅ Sym(V ⊕ W)` is an isometry. The law determines
`form`.
See more: Schwede, Global homotopy theory, p. 630, prose.
Catalogue: ht-def-symmetric-algebra. -/
structure SymmetricAlgebra.HermitianForm (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] where
  /-- The sesquilinear form, conjugate-linear in the first variable. -/
  form : SymmetricAlgebra ℂ V →ₗ⋆[ℂ] SymmetricAlgebra ℂ V →ₗ[ℂ] ℂ
  form_prod_ι : ∀ (n m : ℕ) (v : Fin n → V) (w : Fin m → V),
    form (∏ i, SymmetricAlgebra.ι ℂ V (v i)) (∏ j, SymmetricAlgebra.ι ℂ V (w j)) =
      if h : n = m then ∑ σ : Equiv.Perm (Fin n), ∏ i, ⟪v i, w (Fin.cast h (σ i))⟫_ℂ else 0

end
