import Canon.Hopf.Representation
import Canon.Hopf.DualHopfAlgebra
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.Hopf.ComoduleRep
import Canon.Lemmas.Hopf.DualRepComodule
import Canon.Lemmas.Hopf.DualRepFunction
import Canon.Lemmas.Hopf.FunctionGroup
import Canon.Lemmas.Hopf.RepCoevaluation
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.Hopf.SweedlerRep
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Tests for the operations on representations of a Hopf algebra

A representation is an algebra homomorphism `ρ : A →ₐ[R] Module.End R V`. The trivial
representation, on which `a` acts on `R` as multiplication by the counit `ε a`, is written out as
`(Algebra.lmul R R).comp (Bialgebra.counitAlgHom R A)`, and the direct sum of `ρ` and `σ` as
`(LinearMap.prodMapAlgHom R V W).comp (ρ.prod σ)`.

* For a monoid or group algebra the notions are Mathlib's operations on representations of the
  monoid or group: intertwining maps, tensor products and duals. For a polynomial algebra a
  homomorphism is a linear map commuting with the action of `X`.
* General properties: homomorphisms compose and invert, and may be checked on generators; their
  kernels and ranges are stable under the action, and over an algebraically closed field a
  homomorphism from a finite-dimensional irreducible representation to itself is a scalar; the
  inclusions and projections of a direct sum are homomorphisms; the tensor product is
  functorial and associative, with the trivial representation as unit; a group-like element acts
  diagonally on it, and an element with `Δ x = x ⊗ g + 1 ⊗ x` as `x ⊗ g + 1 ⊗ x`; the character of
  a tensor product is the convolution product of the characters, and one-dimensional
  representations multiply by convolution of their characters.
* The dual: the evaluation `V* ⊗ V → R` and, over a field, the coevaluation `k → V ⊗ V*` are
  homomorphisms, so that the dual is a left dual object; when the square of the antipode is
  conjugation by a group-like element, a representation maps to its double dual; the dual of a
  one-dimensional representation with character `χ` has character `χ ∘ S`; dualising reverses
  the order of a tensor product, and undoes the dual taken with the inverse of the antipode,
  which is a right dual: for it the evaluation `V ⊗ V* → R` and, over a field, the coevaluation
  `k → V* ⊗ V` are homomorphisms.
* Two further families of Hopf algebras. Over the functions on a finite group `G`, with
  `S f = f ∘ (·)⁻¹`, a representation is a `G`-graded module, and in its dual the indicator
  function of `g` acts by the transpose of that of `g⁻¹`, so that the component of degree `g` of
  the dual consists of the functionals vanishing on the components of degree other than `g⁻¹`;
  for the cyclic group of order three this is not the plain transpose. Over the dual `H*` of a
  finite free Hopf algebra `H`, a right `H`-comodule `V` with coaction `π` is a representation,
  and the action on its dual is `(φ • f) v = (f ⊗ φ) ((id ⊗ S) (π v))`, the formula for the dual
  comodule; in coordinates, the dual of the comodule with matrix of coefficients `c` is the
  comodule with matrix of coefficients `(S (c j i))`.
* Sweedler's four-dimensional Hopf algebra, with its two-dimensional representation `g ↦
  diag(1, -1)`, `x ↦ E₁₂` and its sign character: here the coproduct `Δ x = x ⊗ g + 1 ⊗ x` is not
  cocommutative and `S x = g x`, so the values below depend on the order of the two factors of
  the coproduct and on the use of the antipode; the flip of a tensor product and the evaluation
  `V ⊗ V* → ℚ` in the other order are not homomorphisms. The sign representation is its own
  dual and squares to the trivial representation; the dual of the two-dimensional representation
  is its tensor product with the sign representation and is not isomorphic to it; the action of
  `1 + g` on a tensor product is not the diagonal one.
-/

namespace Hopf.RepresentationSanity

open HopfAlgebra Coalgebra
open scoped TensorProduct

/-! ### Monoid, group and polynomial algebras: agreement with Mathlib -/

section MonoidAlgebra

variable {k G V W : Type*} [CommSemiring k] [Monoid G]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

/-- Over a monoid algebra, homomorphisms of representations are Mathlib's intertwining maps. -/
theorem isRepHom_monoid_iff (ρ : Representation k G V) (σ : Representation k G W)
    (f : V →ₗ[k] W) :
    IsRepHom ρ.asAlgebraHom σ.asAlgebraHom f ↔ Representation.IsIntertwiningMap ρ σ f :=
  isRepHom_asAlgebraHom_iff_isIntertwiningMap ρ σ f

/-- Over a monoid algebra, the tensor product is Mathlib's tensor product of representations,
on which `g` acts as `ρ g ⊗ σ g`. -/
theorem tensorRep_monoid (ρ : Representation k G V) (σ : Representation k G W) :
    tensorRep ρ.asAlgebraHom σ.asAlgebraHom = (ρ.tprod σ).asAlgebraHom :=
  tensorRep_asAlgebraHom ρ σ

/-- Over a group algebra, the dual is Mathlib's dual representation, on which `g` acts by the
transpose of the action of `g⁻¹`. -/
theorem dualRep_group {H : Type*} [Group H] (ρ : Representation k H V) :
    dualRep ρ.asAlgebraHom = ρ.dual.asAlgebraHom :=
  dualRep_asAlgebraHom ρ

/-- Over a polynomial algebra, with `X` acting by `N` on `V` and by `M` on `W`, the
homomorphisms of representations are the linear maps `f` with `f ∘ N = M ∘ f`. -/
theorem isRepHom_polynomial_iff (N : Module.End k V) (M : Module.End k W) (f : V →ₗ[k] W) :
    IsRepHom (Polynomial.aeval N) (Polynomial.aeval M) f ↔ f ∘ₗ N = M ∘ₗ f :=
  isRepHom_aeval_iff N M f

end MonoidAlgebra

/-! ### General properties -/

section General

variable {R A V W X V' W' : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] [AddCommMonoid X] [Module R X]
  [AddCommMonoid V'] [Module R V'] [AddCommMonoid W'] [Module R W']

/-- Homomorphisms of representations compose. -/
theorem isRepHom_comp {ρ : A →ₐ[R] Module.End R V} {σ : A →ₐ[R] Module.End R W}
    {τ : A →ₐ[R] Module.End R X} {f : V →ₗ[R] W} {h : W →ₗ[R] X}
    (hh : IsRepHom σ τ h) (hf : IsRepHom ρ σ f) : IsRepHom ρ τ (h ∘ₗ f) :=
  hh.comp hf

/-- The inverse of a bijective homomorphism of representations is a homomorphism. -/
theorem isRepHom_symm {ρ : A →ₐ[R] Module.End R V} {σ : A →ₐ[R] Module.End R W}
    {e : V ≃ₗ[R] W} (he : IsRepHom ρ σ e.toLinearMap) : IsRepHom σ ρ e.symm.toLinearMap :=
  he.symm

/-- A linear map that commutes with the action of a set of generators of the algebra is a
homomorphism of representations. -/
theorem isRepHom_of_generators {ρ : A →ₐ[R] Module.End R V} {σ : A →ₐ[R] Module.End R W}
    {f : V →ₗ[R] W} {s : Set A} (hs : Algebra.adjoin R s = ⊤)
    (h : ∀ a ∈ s, f ∘ₗ ρ a = σ a ∘ₗ f) : IsRepHom ρ σ f :=
  isRepHom_of_adjoin_eq_top hs h

/-- The kernel of a homomorphism of representations is stable under the action. -/
theorem isRepHom_ker {ρ : A →ₐ[R] Module.End R V} {σ : A →ₐ[R] Module.End R W}
    {f : V →ₗ[R] W} (hf : IsRepHom ρ σ f) (a : A) :
    LinearMap.ker f ≤ (LinearMap.ker f).comap (ρ a) := by
  intro v hv
  have h := LinearMap.congr_fun (hf a) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mem_ker.1 hv, map_zero] at h
  exact LinearMap.mem_ker.2 h

/-- The range of a homomorphism of representations is stable under the action. -/
theorem isRepHom_range {ρ : A →ₐ[R] Module.End R V} {σ : A →ₐ[R] Module.End R W}
    {f : V →ₗ[R] W} (hf : IsRepHom ρ σ f) (a : A) :
    LinearMap.range f ≤ (LinearMap.range f).comap (σ a) := by
  rintro _ ⟨v, rfl⟩
  exact ⟨ρ a v, LinearMap.congr_fun (hf a) v⟩

/-- The first inclusion into a direct sum is a homomorphism. -/
theorem isRepHom_prod_inl (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) :
    IsRepHom ρ ((LinearMap.prodMapAlgHom R V W).comp (ρ.prod σ)) (LinearMap.inl R V W) :=
  isRepHom_inl ρ σ

/-- The second projection of a direct sum is a homomorphism. -/
theorem isRepHom_prod_snd (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) :
    IsRepHom ((LinearMap.prodMapAlgHom R V W).comp (ρ.prod σ)) σ (LinearMap.snd R V W) :=
  isRepHom_snd ρ σ

/-- The tensor product of two homomorphisms is a homomorphism of the tensor products. -/
theorem tensorRep_map {ρ : A →ₐ[R] Module.End R V} {σ : A →ₐ[R] Module.End R W}
    {ρ' : A →ₐ[R] Module.End R V'} {σ' : A →ₐ[R] Module.End R W'}
    {f : V →ₗ[R] V'} {h : W →ₗ[R] W'} (hf : IsRepHom ρ ρ' f) (hh : IsRepHom σ σ' h) :
    IsRepHom (tensorRep ρ σ) (tensorRep ρ' σ') (TensorProduct.map f h) :=
  hf.tensor hh

/-- The tensor product of representations is associative. -/
theorem tensorRep_assoc (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W)
    (τ : A →ₐ[R] Module.End R X) :
    IsRepHom (tensorRep (tensorRep ρ σ) τ) (tensorRep ρ (tensorRep σ τ))
      (TensorProduct.assoc R V W X).toLinearMap :=
  isRepHom_assoc ρ σ τ

/-- The trivial representation, on which `a` acts on `R` by `ε a`, is a left unit for the tensor
product. -/
theorem tensorRep_unit_left (ρ : A →ₐ[R] Module.End R V) :
    IsRepHom (tensorRep ((Algebra.lmul R R).comp (Bialgebra.counitAlgHom R A)) ρ) ρ
      (TensorProduct.lid R V).toLinearMap :=
  isRepHom_lid ρ

/-- The trivial representation is a right unit for the tensor product. -/
theorem tensorRep_unit_right (ρ : A →ₐ[R] Module.End R V) :
    IsRepHom (tensorRep ρ ((Algebra.lmul R R).comp (Bialgebra.counitAlgHom R A))) ρ
      (TensorProduct.rid R V).toLinearMap :=
  isRepHom_rid ρ

/-- A group-like element acts on a tensor product diagonally. -/
theorem tensorRep_groupLike (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) {g : A}
    (hg : IsGroupLikeElem R g) : tensorRep ρ σ g = TensorProduct.map (ρ g) (σ g) :=
  tensorRep_of_isGroupLikeElem ρ σ hg

/-- An element with `Δ x = x ⊗ g + 1 ⊗ x` acts on a tensor product as `x ⊗ g + 1 ⊗ x`: the first
factor of the coproduct acts on the first factor of the tensor product. -/
theorem tensorRep_skewPrimitive (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W)
    {g x : A} (hx : Coalgebra.comul (R := R) x = x ⊗ₜ[R] g + 1 ⊗ₜ[R] x) :
    tensorRep ρ σ x = TensorProduct.map (ρ x) (σ g) + TensorProduct.map LinearMap.id (σ x) :=
  tensorRep_of_comul_eq ρ σ hx

/-- One-dimensional representations multiply by convolution: the tensor product of the
representations with characters `χ` and `ψ` is, through `R ⊗ R ≃ R`, the representation with
character `a ↦ ∑ χ a₁ * ψ a₂`. -/
theorem tensorRep_character (χ ψ : A →ₐ[R] R) :
    IsRepHom (tensorRep ((Algebra.lmul R R).comp χ) ((Algebra.lmul R R).comp ψ))
      ((Algebra.lmul R R).comp ((Algebra.TensorProduct.lmul' R).comp
        ((Algebra.TensorProduct.map χ ψ).comp (Bialgebra.comulAlgHom R A))))
      (TensorProduct.lid R R).toLinearMap := by
  intro a
  have key : ∀ t : A ⊗[R] A,
      (TensorProduct.lid R R).toLinearMap ∘ₗ
        Module.endTensorEndAlgHom (R := R) (S := R) (A := R) (Algebra.TensorProduct.map
          ((Algebra.lmul R R).comp χ) ((Algebra.lmul R R).comp ψ) t) =
      Algebra.lmul R R (Algebra.TensorProduct.lmul' R (Algebra.TensorProduct.map χ ψ t)) ∘ₗ
        (TensorProduct.lid R R).toLinearMap := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b c =>
      ext
      simp [Module.endTensorEndAlgHom_apply]
    | add t u ht hu => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, ht, hu]
  exact key (Coalgebra.comul a)

end General

section Schur

variable {k A V : Type*} [Field k] [IsAlgClosed k] [Ring A] [Algebra k A] [AddCommGroup V]
  [Module k V] [FiniteDimensional k V] [Nontrivial V]

/-- Schur's lemma: over an algebraically closed field, a homomorphism from a finite-dimensional
irreducible representation to itself is a scalar. -/
theorem isRepHom_eq_smul_of_irreducible (ρ : A →ₐ[k] Module.End k V)
    (hρ : ∀ U : Submodule k V, (∀ a, U ≤ U.comap (ρ a)) → U = ⊥ ∨ U = ⊤)
    {f : V →ₗ[k] V} (hf : IsRepHom ρ ρ f) : ∃ c : k, f = c • LinearMap.id := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  refine ⟨c, ?_⟩
  have hU : ∀ a, Module.End.eigenspace f c ≤ (Module.End.eigenspace f c).comap (ρ a) := by
    intro a v hv
    rw [Submodule.mem_comap, Module.End.mem_eigenspace_iff]
    have h := LinearMap.congr_fun (hf a) v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Module.End.mem_eigenspace_iff.1 hv,
      map_smul] at h
    exact h
  rcases hρ _ hU with h | h
  · exact absurd h hc
  · ext v
    have hv : v ∈ Module.End.eigenspace f c := h ▸ Submodule.mem_top
    simpa using Module.End.mem_eigenspace_iff.1 hv

end Schur

section Dual

variable {R A V W : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- The evaluation `V* ⊗ V → R` is a homomorphism to the trivial representation. -/
theorem dualRep_evaluation (ρ : A →ₐ[R] Module.End R V) :
    IsRepHom (tensorRep (dualRep ρ) ρ) ((Algebra.lmul R R).comp (Bialgebra.counitAlgHom R A))
      (contractLeft R V) :=
  isRepHom_contractLeft ρ

/-- When the square of the antipode is conjugation by a group-like element `g`, evaluation at
`g • v` is a homomorphism from a representation to its double dual. -/
theorem dualRep_dualRep {g : A} (hg : IsGroupLikeElem R g)
    (hS : ∀ a : A, antipode R (antipode R a) = g * a * antipode R g)
    (ρ : A →ₐ[R] Module.End R V) :
    IsRepHom ρ (dualRep (dualRep ρ)) (Module.Dual.eval R V ∘ₗ ρ g) :=
  (IsPivotalElem.mk hg hS).isRepHom_dualEval ρ

/-- The dual of the one-dimensional representation with character `χ` has character
`χ ∘ S`. -/
theorem dualRep_character (χ : A →ₐ[R] R) (a : A) (φ : Module.Dual R R) :
    dualRep ((Algebra.lmul R R).comp χ) a φ = χ (antipode R a) • φ := by
  ext
  simp only [dualRep_apply, LinearMap.comp_apply, AlgHom.comp_apply, LinearMap.smul_apply,
    smul_eq_mul]
  rw [← smul_eq_mul (χ _), ← map_smul, smul_eq_mul]
  simp

/-- Taking the left dual undoes taking the right dual: when `T` inverts the antipode and `τ` is
the representation on the dual of `V` in which `a` acts by the transpose of `ρ (T a)`, the
canonical map from `V` to its double dual is a homomorphism from `ρ` to the dual of `τ`. -/
theorem dualRep_rightDual {T : A → A} (hT : ∀ a, T (antipode R a) = a)
    (ρ : A →ₐ[R] Module.End R V) (τ : A →ₐ[R] Module.End R (Module.Dual R V))
    (hτ : ∀ (a : A) (φ : Module.Dual R V), τ a φ = φ ∘ₗ ρ (T a)) :
    IsRepHom ρ (dualRep τ) (Module.Dual.eval R V) := by
  intro a
  ext v φ
  simp [dualRep_apply, hτ, hT]

/-- Dualising reverses the order of a tensor product: the pairing
`(ψ ⊗ φ) (v ⊗ w) = φ v * ψ w` is a homomorphism from `W* ⊗ V*` to `(V ⊗ W)*`. This rests on the
antipode reversing the coproduct, `Δ (S a) = ∑ S a₂ ⊗ S a₁`. -/
theorem dualRep_tensorRep (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) :
    IsRepHom (tensorRep (dualRep σ) (dualRep ρ)) (dualRep (tensorRep ρ σ))
      (TensorProduct.dualDistrib R V W ∘ₗ
        (TensorProduct.comm R (Module.Dual R W) (Module.Dual R V)).toLinearMap) := by
  intro a
  have hS := comul_antipode_eq_sum (R := R) (x := a) (ℛ R a).index (ℛ R a).left (ℛ R a).right
    (ℛ R a).eq.symm
  apply TensorProduct.ext'
  intro ψ φ
  apply TensorProduct.ext'
  intro v w
  simp only [LinearMap.comp_apply]
  rw [tensorRep_eq_sum, dualRep_apply_apply, tensorRep_apply, hS]
  simp only [map_sum, LinearMap.sum_apply, Algebra.TensorProduct.map_tmul,
    Module.endTensorEndAlgHom_apply, TensorProduct.map_tmul,
    LinearEquiv.coe_coe, TensorProduct.comm_tmul, TensorProduct.dualDistrib_apply,
    dualRep_apply_apply, TensorProduct.AlgebraTensorModule.map_tmul]

end Dual

section RightDual

variable {R A V : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]
  [AddCommMonoid V] [Module R V]

/-- The right dual: when `T` inverts the antipode and `τ` is the representation on the dual of
`V` in which `a` acts by the transpose of `ρ (T a)`, the evaluation `V ⊗ V* → R` is a
homomorphism to the trivial representation. -/
theorem rightDual_evaluation {T : A → A} (hTS : ∀ a, T (antipode R a) = a)
    (hST : ∀ a, antipode R (T a) = a)
    (ρ : A →ₐ[R] Module.End R V) (τ : A →ₐ[R] Module.End R (Module.Dual R V))
    (hτ : ∀ (a : A) (φ : Module.Dual R V), τ a φ = φ ∘ₗ ρ (T a)) :
    IsRepHom (tensorRep ρ τ) ((Algebra.lmul R R).comp (Bialgebra.counitAlgHom R A))
      (contractRight R V) := by
  intro a
  have key : ∑ i ∈ (ℛ R a).index, T ((ℛ R a).right i) * (ℛ R a).left i =
      algebraMap R A (counit a) := by
    have h1 : antipode R (∑ i ∈ (ℛ R a).index, T ((ℛ R a).right i) * (ℛ R a).left i) =
        algebraMap R A (counit a) := by
      rw [map_sum]
      simp_rw [antipode_mul_antidistrib, hST]
      exact sum_antipode_mul_eq_algebraMap_counit (ℛ R a)
    have h2 := congrArg T h1
    have h3 : antipode R (algebraMap R A (counit a)) = algebraMap R A (counit a) := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, antipode_one]
    rw [hTS] at h2
    rw [h2, ← h3, hTS, h3]
  apply TensorProduct.ext'
  intro v φ
  simp only [LinearMap.comp_apply]
  rw [tensorRep_eq_sum]
  simp only [LinearMap.sum_apply, TensorProduct.map_tmul, map_sum, contractRight_apply, hτ,
    LinearMap.comp_apply]
  simp only [← Module.End.mul_apply, ← map_mul, ← LinearMap.sum_apply, ← map_sum, key]
  simp [Algebra.algebraMap_eq_smul_one]

/-- Taking the right dual undoes taking the left dual: when `T` inverts the antipode and `τ` is
the representation on the double dual of `V` in which `a` acts by the transpose of the action
of `T a` on the dual of `ρ`, the canonical map from `V` to its double dual is a homomorphism
from `ρ` to `τ`. -/
theorem rightDual_dualRep {T : A → A} (hST : ∀ a, antipode R (T a) = a)
    (ρ : A →ₐ[R] Module.End R V)
    (τ : A →ₐ[R] Module.End R (Module.Dual R (Module.Dual R V)))
    (hτ : ∀ (a : A) (Φ : Module.Dual R (Module.Dual R V)), τ a Φ = Φ ∘ₗ dualRep ρ (T a)) :
    IsRepHom ρ τ (Module.Dual.eval R V) := by
  intro a
  ext v φ
  simp [dualRep_apply, hτ, hST]

end RightDual

section DualRing

variable {R A V : Type*} [CommRing R] [Ring A] [HopfAlgebra R A] [AddCommGroup V] [Module R V]

/-- On the dual, an element with `Δ x = x ⊗ g + 1 ⊗ x`, for a group-like `g`, acts by the
negative of the transpose of the action of `x g⁻¹`. -/
theorem dualRep_skewPrimitive (ρ : A →ₐ[R] Module.End R V) {g x : A} (hg : IsGroupLikeElem R g)
    (hx : Coalgebra.comul (R := R) x = x ⊗ₜ[R] g + 1 ⊗ₜ[R] x) (φ : Module.Dual R V) :
    dualRep ρ x φ = -(φ ∘ₗ ρ (x * antipode R g)) :=
  dualRep_of_skewPrimitive ρ hg hx φ

end DualRing

section Coevaluation

variable {k A V : Type*} [Field k] [Ring A] [HopfAlgebra k A] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- Over a field, the coevaluation `k → V ⊗ V*` of a finite-dimensional representation is a
homomorphism from the trivial representation. -/
theorem dualRep_coevaluation (ρ : A →ₐ[k] Module.End k V) :
    IsRepHom ((Algebra.lmul k k).comp (Bialgebra.counitAlgHom k A)) (tensorRep ρ (dualRep ρ))
      (coevaluation k V) :=
  isRepHom_coevaluation ρ

end Coevaluation

section RightDualCoevaluation

variable {k A V : Type*} [Field k] [Ring A] [HopfAlgebra k A] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- The right dual has the usual coevaluation as well: when `T` inverts the antipode and `τ` is
the representation on the dual of `V` in which `a` acts by the transpose of `ρ (T a)`, the
coevaluation `k → V* ⊗ V`, `1 ↦ ∑ bᵢ* ⊗ bᵢ`, of a finite-dimensional representation over a field
is a homomorphism from the trivial representation. -/
theorem rightDual_coevaluation {T : A → A} (hTS : ∀ a, T (antipode k a) = a)
    (hST : ∀ a, antipode k (T a) = a)
    (ρ : A →ₐ[k] Module.End k V) (τ : A →ₐ[k] Module.End k (Module.Dual k V))
    (hτ : ∀ (a : A) (φ : Module.Dual k V), τ a φ = φ ∘ₗ ρ (T a)) :
    IsRepHom ((Algebra.lmul k k).comp (Bialgebra.counitAlgHom k A)) (tensorRep τ ρ)
      ((TensorProduct.comm k V (Module.Dual k V)).toLinearMap ∘ₗ coevaluation k V) := by
  have hinj : Function.Injective (antipode k : A → A) := Function.LeftInverse.injective hTS
  let T' : A →ₗ[k] A :=
    { toFun := T
      map_add' := fun x y => hinj (by simp [hST])
      map_smul' := fun c x => hinj (by simp [hST]) }
  have hτ' : τ = leftDualRep (T := T') hTS hST ρ := by
    ext a φ v
    rw [hτ]
    rfl
  rw [hτ']
  exact isRepHom_coevaluationFlip (T := T') hTS hST ρ

end RightDualCoevaluation

section Character

variable {R A V W : Type*} [CommRing R] [Ring A] [HopfAlgebra R A]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [Module.Free R V] [Module.Finite R V] [Module.Free R W] [Module.Finite R W]

/-- The trace of a group-like element is multiplicative over tensor products. -/
theorem trace_tensorRep_groupLike (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W)
    {g : A} (hg : IsGroupLikeElem R g) :
    LinearMap.trace R (V ⊗[R] W) (tensorRep ρ σ g) =
      LinearMap.trace R V (ρ g) * LinearMap.trace R W (σ g) :=
  quantumDim_tensorRep ρ σ hg

/-- The character of a tensor product is the convolution product of the characters:
`Tr_{V ⊗ W} (a) = ∑ Tr_V (a₁) * Tr_W (a₂)`. -/
theorem trace_tensorRep (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) (a : A) :
    LinearMap.trace R (V ⊗[R] W) (tensorRep ρ σ a) =
      LinearMap.mul' R R (TensorProduct.map (LinearMap.trace R V ∘ₗ ρ.toLinearMap)
        (LinearMap.trace R W ∘ₗ σ.toLinearMap) (Coalgebra.comul a)) :=
  trace_endTensorEnd_map ρ σ (Coalgebra.comul a)

/-- The character of the dual is the character composed with the antipode. -/
theorem trace_dualRep (ρ : A →ₐ[R] Module.End R V) (a : A) :
    LinearMap.trace R (Module.Dual R V) (dualRep ρ a) =
      LinearMap.trace R V (ρ (antipode R a)) :=
  quantumDim_dualRep ρ a

end Character

/-! ### Functions on a finite group, and comodules -/

section FunctionAlgebra

variable {R G V : Type*} [CommRing R] [Group G] [Fintype G] [DecidableEq G]
  [AddCommGroup V] [Module R V]

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra

/-- The Hopf algebra of functions on a finite group `G` has the coproduct
`Δ f = ∑ f (x y) δ_x ⊗ δ_y`, the value at the unit as counit and the antipode `S f = f ∘ (·)⁻¹`.
On the dual of a representation, a function `f` acts by the transpose of the action of
`x ↦ f x⁻¹`. -/
theorem dualRep_function (ρ : (G → R) →ₐ[R] Module.End R V) (f : G → R) :
    ((Hadic.FunctionMonoid.hopfAlgebra R G).comul f = ∑ x : G, ∑ y : G,
        f (x * y) • ((Pi.single x 1 : G → R) ⊗ₜ[R] (Pi.single y 1 : G → R)) ∧
      (Hadic.FunctionMonoid.hopfAlgebra R G).counit f = f 1 ∧
      antipode R f = fun x => f x⁻¹) ∧
    dualRep ρ f = Module.Dual.transpose (ρ fun x => f x⁻¹) :=
  ⟨⟨Hadic.FunctionMonoid.comul_apply R G f, rfl, rfl⟩, rfl⟩

/-- A representation of the functions on a finite group `G` is a `G`-graded module, the
indicator function of `g` acting as the projection to the component of degree `g`. In the dual
the indicator function of `g` acts by the transpose of that of `g⁻¹`: the component of degree
`g` of the dual is the dual of the component of degree `g⁻¹`. -/
theorem dualRep_function_single (ρ : (G → R) →ₐ[R] Module.End R V) (g : G) :
    dualRep ρ (Pi.single g 1) = Module.Dual.transpose (ρ (Pi.single g⁻¹ 1)) :=
  Hopf.dualRep_function_single ρ g

/-- The grading of the dual of a `G`-graded module `V`: the component of degree `g` of the dual,
the image of the indicator function of `g`, consists of the functionals that vanish on the
components of `V` of every degree other than `g⁻¹`. -/
theorem dualRep_function_range (ρ : (G → R) →ₐ[R] Module.End R V) (g : G) :
    (LinearMap.range (dualRep ρ (Pi.single g 1)) : Set (Module.Dual R V)) =
      {φ | ∀ h : G, h ≠ g⁻¹ → ∀ v : V, φ (ρ (Pi.single h 1) v) = 0} :=
  Hopf.range_dualRep_function_single ρ g

/-- The antipode cannot be left out: for the functions on the cyclic group of order three acting
on themselves by multiplication, the indicator function of the generator does not act on the
dual by its own transpose. -/
theorem dualRep_function_ne_transpose :
    dualRep (A := Multiplicative (ZMod 3) → ℚ) (Algebra.lmul ℚ (Multiplicative (ZMod 3) → ℚ))
        (Pi.single (Multiplicative.ofAdd (1 : ZMod 3)) 1) ≠
      Module.Dual.transpose (R := ℚ) (Algebra.lmul ℚ (Multiplicative (ZMod 3) → ℚ)
        (Pi.single (Multiplicative.ofAdd (1 : ZMod 3)) 1)) :=
  Hopf.dualRep_function_ne_transpose

end FunctionAlgebra

section Comodule

variable {R H V : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [Module.Free R H]
  [Module.Finite R H] [AddCommMonoid V] [Module R V]

/-- Duals of comodules. Let `H` be a finite free Hopf algebra and `π : V → V ⊗ H` a right
coaction, coassociative and counital. The dual Hopf algebra `H*`, whose antipode is the transpose
of `S`, acts on `V`, a functional `φ` acting as `(id ⊗ φ) ∘ π`. The action on the dual of `V`
is then `(φ • f) v = (f ⊗ φ) ((id ⊗ S) (π v))`: it comes from the coaction on the dual of `V`
that is transposed from `(id ⊗ S) ∘ π`. -/
theorem dualRep_comoduleRep (π : V →ₗ[R] V ⊗[R] H)
    (hπ : (TensorProduct.assoc R V H H).toLinearMap ∘ₗ LinearMap.rTensor H π ∘ₗ π =
      LinearMap.lTensor V (Coalgebra.comul (R := R) (A := H)) ∘ₗ π)
    (hε : (TensorProduct.rid R V).toLinearMap ∘ₗ
      LinearMap.lTensor V (Coalgebra.counit (R := R) (A := H)) ∘ₗ π = LinearMap.id)
    (φ : Dual R H) (f : Module.Dual R V) (v : V) :
    dualRep (Dual.comoduleRep π hπ hε) φ f v =
      LinearMap.mul' R R (TensorProduct.map f (Dual.linearEquiv R H φ)
        (LinearMap.lTensor V (antipode R) (π v))) := by
  rw [dualRep_apply_apply, Dual.comoduleRep_apply]
  induction π v using TensorProduct.induction_on with
  | zero => simp
  | tmul w h =>
    have h1 : (antipode R φ) h = φ (antipode R h) := rfl
    simp [h1, mul_comm]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The regular comodule: through the coproduct of `H` as coaction, a functional `φ` on a
finite free Hopf algebra `H` acts on `H` by `h ↦ ∑ φ h₂ • h₁`, and on a functional `f` in the
dual of this representation by `(φ • f) h = ∑ f h₁ * φ (S h₂)`. -/
theorem dualRep_comoduleRep_comul (φ : Dual R H) (f : Module.Dual R H) (h : H) :
    dualRep (Dual.comoduleRep (Coalgebra.comul (R := R) (A := H)) Coalgebra.coassoc
        (LinearMap.ext fun a => by simp)) φ f h =
      ∑ i ∈ (ℛ R h).index, f ((ℛ R h).left i) * φ (antipode R ((ℛ R h).right i)) := by
  rw [dualRep_comoduleRep]
  conv_lhs => rw [← (ℛ R h).eq]
  simp [Dual.linearEquiv_apply]

end Comodule

section Comatrix

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A] {d : ℕ}
  {c : Fin d → Fin d → A}

/-- The dual comodule in coordinates. Let `A` be a finite-dimensional Hopf algebra and `X` the
comodule `kᵈ` with the matrix of coefficients `c`, so that `Δ (c i j) = ∑ c i l ⊗ c l j`. The
dual comodule is `kᵈ` with the matrix of coefficients `(S (c j i))`. The forms on `A` act on both,
and the pairing of `kᵈ` with itself by the standard basis is a homomorphism from the dual
comodule to the dual of `X`; it is bijective. -/
theorem dualRep_comatrix (hc : FDComod.IsComatrix (k := k) c) :
    IsRepHom
        (FDComod.dualAlgRep
          (FDComod.ofMatrix (fun i j => antipode k (c j i)) hc.transpose_antipode))
        (dualRep (R := k) (A := Dual k A) (FDComod.dualAlgRep (FDComod.ofMatrix c hc)))
        (Pi.basisFun k (Fin d)).toDual ∧
      Function.Bijective (Pi.basisFun k (Fin d)).toDual :=
  ⟨FDComod.isRepHom_toDual_dualRep hc, FDComod.bijective_toDual k d⟩

end Comatrix

/-! ### Sweedler's Hopf algebra -/

section Sweedler

open Sweedler

/-- The line spanned by the first basis vector of the two-dimensional representation is a copy
of the trivial representation. -/
theorem sweedler_isRepHom_single :
    IsRepHom ((Algebra.lmul ℚ ℚ).comp (Bialgebra.counitAlgHom ℚ (Sweedler ℚ)))
      (rep : Sweedler ℚ →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ))
      (LinearMap.single ℚ (fun _ : Fin 2 => ℚ) 0) := by
  intro a
  ext i
  fin_cases i <;>
    simp [show Coalgebra.counit (R := ℚ) a = counitLin a from rfl, rep_apply, repMatrix_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The second coordinate is a homomorphism from the two-dimensional representation to the sign
representation. -/
theorem sweedler_isRepHom_proj :
    IsRepHom (rep : Sweedler ℚ →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ))
      ((Algebra.lmul ℚ ℚ).comp (signChar : Sweedler ℚ →ₐ[ℚ] ℚ))
      (LinearMap.proj 1) := by
  intro a
  ext i
  fin_cases i <;> simp [rep_apply, repMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The second basis vector does not span a subrepresentation: the inclusion of the sign
representation along it is not a homomorphism, since `x` sends it to the first basis vector. -/
theorem sweedler_not_isRepHom_single :
    ¬ IsRepHom ((Algebra.lmul ℚ ℚ).comp (signChar : Sweedler ℚ →ₐ[ℚ] ℚ))
      (rep : Sweedler ℚ →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ))
      (LinearMap.single ℚ (fun _ : Fin 2 => ℚ) 1) := by
  intro h
  have h1 := congrFun (LinearMap.congr_fun (h x) 1) 0
  simp [rep_apply, repMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1

/-- On the tensor product of the sign representation with the two-dimensional one, `x` acts
through `Δ x = x ⊗ g + 1 ⊗ x` as `1 ⊗ x`: it sends `1 ⊗ e₁` to `1 ⊗ e₀`. With the two factors
of the coproduct exchanged it would act as `g ⊗ x`, with the opposite sign. -/
theorem sweedler_tensorRep_x :
    tensorRep ((Algebra.lmul ℚ ℚ).comp (signChar : Sweedler ℚ →ₐ[ℚ] ℚ))
      (rep : Sweedler ℚ →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ)) x
      ((1 : ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ)) =
      (1 : ℚ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ) := by
  rw [tensorRep_apply, comul_x, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, map_add, Module.endTensorEndAlgHom_apply,
    Module.endTensorEndAlgHom_apply, LinearMap.add_apply,
    TensorProduct.AlgebraTensorModule.map_tmul, TensorProduct.AlgebraTensorModule.map_tmul]
  have h1 : rep (x : Sweedler ℚ) (Pi.single 1 1 : Fin 2 → ℚ) = Pi.single 0 1 := by
    ext i
    fin_cases i <;>
      simp [rep_apply, repMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [h1]
  simp

/-- In the dual of the two-dimensional representation, `x` sends the first coordinate
functional to the second: `(x • φ) v = φ (S x • v)` with `S x = g x`. With `S x` replaced by
`x` times the inverse of `g` on the other side the sign would change. -/
theorem sweedler_dualRep_x :
    dualRep (rep : Sweedler ℚ →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ)) x (LinearMap.proj 0) =
      LinearMap.proj 1 := by
  ext i
  fin_cases i <;>
    simp [dualRep_apply, rep_apply, repMatrix_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]

/-- The algebra `Sweedler ℚ` of these tests is Sweedler's Hopf algebra, with `g² = 1`, `x² = 0`,
`x g = -g x`, `Δ g = g ⊗ g`, `Δ x = x ⊗ g + 1 ⊗ x` and `S x = g x`; `rep` is its representation
`g ↦ diag(1, -1)`, `x ↦ E₁₂`, and `signChar` its character `g ↦ -1`, `x ↦ 0`. In the dual of
`rep`, the element `x` sends the first coordinate functional to the second. -/
theorem sweedler_presentation_and_dualRep_x :
    (g * g = (1 : Sweedler ℚ) ∧ x * x = (0 : Sweedler ℚ) ∧ x * g = -(g * x : Sweedler ℚ) ∧
      Coalgebra.comul (R := ℚ) (g : Sweedler ℚ) = g ⊗ₜ[ℚ] g ∧
      Coalgebra.comul (R := ℚ) (x : Sweedler ℚ) = x ⊗ₜ[ℚ] g + 1 ⊗ₜ[ℚ] x ∧
      antipode ℚ (x : Sweedler ℚ) = g * x ∧
      rep (g : Sweedler ℚ) = Matrix.toLin' !![1, 0; 0, -1] ∧
      rep (x : Sweedler ℚ) = Matrix.toLin' !![0, 1; 0, 0] ∧
      signChar (g : Sweedler ℚ) = -1 ∧ signChar (x : Sweedler ℚ) = 0) ∧
    dualRep (rep : Sweedler ℚ →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ)) x (LinearMap.proj 0) =
      LinearMap.proj 1 :=
  ⟨⟨g_mul_g, x_mul_x, by simp, comul_g, comul_x, by simp,
    by rw [rep_eq_toLin', repMatrix_g], by rw [rep_eq_toLin', repMatrix_x], by simp, by simp⟩,
    sweedler_dualRep_x⟩

/-- The tensor product is not commutative: the flip from the sign representation tensored with
the two-dimensional one to the tensor product in the other order is not a homomorphism. -/
theorem sweedler_not_isRepHom_comm :
    ¬ IsRepHom
      (tensorRep ((Algebra.lmul ℚ ℚ).comp (signChar : Sweedler ℚ →ₐ[ℚ] ℚ))
        (rep : Sweedler ℚ →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ)))
      (tensorRep (rep : Sweedler ℚ →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ))
        ((Algebra.lmul ℚ ℚ).comp (signChar : Sweedler ℚ →ₐ[ℚ] ℚ)))
      (TensorProduct.comm ℚ ℚ (Fin 2 → ℚ)).toLinearMap := by
  intro h
  have h1 := LinearMap.congr_fun (h x) ((1 : ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ))
  rw [LinearMap.comp_apply, sweedler_tensorRep_x, LinearMap.comp_apply] at h1
  simp only [LinearEquiv.coe_coe, TensorProduct.comm_tmul] at h1
  rw [tensorRep_of_comul_eq _ _ comul_x, LinearMap.add_apply, TensorProduct.map_tmul,
    TensorProduct.map_tmul] at h1
  have h2 := congrArg (TensorProduct.rid ℚ (Fin 2 → ℚ)) h1
  have h3 := congrFun h2 0
  simp [rep_apply, repMatrix_apply] at h3
  norm_num at h3

/-- The dual is a left dual only: the evaluation in the other order, `V ⊗ V* → ℚ`, is not a
homomorphism to the trivial representation for the two-dimensional representation. -/
theorem sweedler_not_isRepHom_contractRight :
    ¬ IsRepHom
      (tensorRep (rep : Sweedler ℚ →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ)) (dualRep rep))
      ((Algebra.lmul ℚ ℚ).comp (Bialgebra.counitAlgHom ℚ (Sweedler ℚ)))
      (contractRight ℚ (Fin 2 → ℚ)) := by
  intro h
  have h1 := LinearMap.congr_fun (h x)
    ((Pi.single 1 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (LinearMap.proj 0 : Module.Dual ℚ (Fin 2 → ℚ)))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorRep_of_comul_eq _ _ comul_x,
    LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, map_add,
    contractRight_apply, contractRight_apply, contractRight_apply] at h1
  simp [show Coalgebra.counit (R := ℚ) (x : Sweedler ℚ) = counitLin x from rfl, dualRep_apply,
    rep_apply, repMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1

/-- Sweedler's algebra is generated by `g` and `x`. -/
theorem sweedler_adjoin_g_x : Algebra.adjoin ℚ ({g, x} : Set (Sweedler ℚ)) = ⊤ := by
  refine eq_top_iff.2 fun a _ => ?_
  have hg : (g : Sweedler ℚ) ∈ Algebra.adjoin ℚ ({g, x} : Set (Sweedler ℚ)) :=
    Algebra.subset_adjoin (by simp)
  have hx : (x : Sweedler ℚ) ∈ Algebra.adjoin ℚ ({g, x} : Set (Sweedler ℚ)) :=
    Algebra.subset_adjoin (by simp)
  rw [eq_sum a, ← g_mul_x]
  exact add_mem (add_mem (add_mem (Subalgebra.smul_mem _ (one_mem _) _)
    (Subalgebra.smul_mem _ hg _)) (Subalgebra.smul_mem _ hx _))
    (Subalgebra.smul_mem _ (mul_mem hg hx) _)

/-- The sign representation is its own dual: the identification of `ℚ` with its dual is a
homomorphism from the sign representation to its dual. -/
theorem sweedler_dualRep_sign :
    IsRepHom ((Algebra.lmul ℚ ℚ).comp (signChar : Sweedler ℚ →ₐ[ℚ] ℚ))
      (dualRep ((Algebra.lmul ℚ ℚ).comp (signChar : Sweedler ℚ →ₐ[ℚ] ℚ)))
      (LinearMap.ringLmapEquivSelf ℚ ℚ ℚ).symm.toLinearMap := by
  intro a
  ext
  simp [dualRep_apply, antipode_apply]

/-- The sign representation squares to the unit: the identification `ℚ ⊗ ℚ ≃ ℚ` is a
homomorphism from its tensor square to the trivial representation. -/
theorem sweedler_tensorRep_sign_sign :
    IsRepHom
      (tensorRep ((Algebra.lmul ℚ ℚ).comp (signChar : Sweedler ℚ →ₐ[ℚ] ℚ))
        ((Algebra.lmul ℚ ℚ).comp (signChar : Sweedler ℚ →ₐ[ℚ] ℚ)))
      ((Algebra.lmul ℚ ℚ).comp (Bialgebra.counitAlgHom ℚ (Sweedler ℚ)))
      (TensorProduct.lid ℚ ℚ).toLinearMap := by
  refine isRepHom_of_adjoin_eq_top sweedler_adjoin_g_x fun a ha => ?_
  rcases ha with rfl | rfl
  · ext
    simp [tensorRep_of_isGroupLikeElem _ _ isGroupLikeElem_g]
  · ext
    simp [tensorRep_of_comul_eq _ _ comul_x]

/-- The dual of the two-dimensional representation in the basis of the coordinate functionals
`φ₀`, `φ₁`: `g` fixes `φ₀` and negates `φ₁`, and `x` sends `φ₀` to `φ₁` and kills `φ₁`. So in the
dual the vector killed by `x` has `g`-eigenvalue `-1`, whereas in the representation itself it
has `g`-eigenvalue `1`: the dual is the other two-dimensional indecomposable representation. -/
theorem sweedler_dualRep_values :
    dualRep (rep : Sweedler ℚ →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ)) g (LinearMap.proj 0) =
      LinearMap.proj 0 ∧
    dualRep (rep : Sweedler ℚ →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ)) g (LinearMap.proj 1) =
      -LinearMap.proj 1 ∧
    dualRep (rep : Sweedler ℚ →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ)) x (LinearMap.proj 0) =
      LinearMap.proj 1 ∧
    dualRep (rep : Sweedler ℚ →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ)) x (LinearMap.proj 1) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [dualRep_apply, rep_apply, repMatrix_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]

/-- The dual of the two-dimensional representation is its tensor product with the sign
representation: the isomorphism `1 ⊗ e₀ ↦ φ₁`, `1 ⊗ e₁ ↦ φ₀` is a homomorphism. -/
theorem sweedler_tensorRep_sign_rep_dualRep :
    IsRepHom
      (tensorRep ((Algebra.lmul ℚ ℚ).comp (signChar : Sweedler ℚ →ₐ[ℚ] ℚ))
        (rep : Sweedler ℚ →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ)))
      (dualRep (rep : Sweedler ℚ →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ)))
      ((TensorProduct.lid ℚ (Fin 2 → ℚ)).trans
        ((LinearEquiv.funCongrLeft ℚ ℚ (Equiv.swap (0 : Fin 2) 1)).trans
          (Module.piEquiv (Fin 2) ℚ ℚ))).toLinearMap := by
  refine isRepHom_of_adjoin_eq_top sweedler_adjoin_g_x fun a ha => ?_
  rcases ha with rfl | rfl
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tensorRep_of_isGroupLikeElem _ _ isGroupLikeElem_g, dualRep_apply, rep_apply,
        repMatrix_apply, Fin.sum_univ_two, Module.piEquiv_apply_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tensorRep_of_comul_eq _ _ comul_x, dualRep_apply, rep_apply, repMatrix_apply,
        Fin.sum_univ_two, Module.piEquiv_apply_apply]

/-- The two-dimensional representation is not isomorphic to its dual: a homomorphism to the
dual kills the first basis vector, which `x` kills and `g` fixes. -/
theorem sweedler_not_isRepHom_rep_dualRep
    (e : (Fin 2 → ℚ) ≃ₗ[ℚ] Module.Dual ℚ (Fin 2 → ℚ)) :
    ¬ IsRepHom (rep : Sweedler ℚ →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ)) (dualRep rep)
      e.toLinearMap := by
  intro hf
  have h0 : rep (x : Sweedler ℚ) (Pi.single 0 1 : Fin 2 → ℚ) = 0 := by
    ext i
    fin_cases i <;>
      simp [rep_apply, repMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : rep (g : Sweedler ℚ) (Pi.single 0 1 : Fin 2 → ℚ) = Pi.single 0 1 := by
    ext i
    fin_cases i <;>
      simp [rep_apply, repMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h2 : rep (antipode ℚ (x : Sweedler ℚ)) (Pi.single 1 1 : Fin 2 → ℚ) = Pi.single 0 1 := by
    ext i
    fin_cases i <;>
      simp [rep_apply, repMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h3 : rep (antipode ℚ (g : Sweedler ℚ)) (Pi.single 1 1 : Fin 2 → ℚ) =
      -Pi.single 1 1 := by
    ext i
    fin_cases i <;>
      simp [rep_apply, repMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx := LinearMap.congr_fun (LinearMap.congr_fun (hf x) (Pi.single 0 1)) (Pi.single 1 1)
  have hg := LinearMap.congr_fun (LinearMap.congr_fun (hf g) (Pi.single 0 1)) (Pi.single 1 1)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h0, map_zero, dualRep_apply_apply, h2] at hx
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, dualRep_apply_apply, h3, map_neg] at hg
  have hzero : e (Pi.single 0 1) = 0 := by
    apply LinearMap.pi_ext'
    intro i
    ext
    fin_cases i
    · simpa using hx.symm
    · simp only [LinearMap.zero_apply] at hx
      have : e (Pi.single 0 1) (Pi.single 1 1) = 0 := by
        simp only [LinearEquiv.coe_coe] at hg
        linarith
      simpa using this
  have h4 := congrFun (e.map_eq_zero_iff.1 hzero) 0
  simp at h4

/-- The action on a tensor product is linear in the element of the algebra, so it is not the
diagonal action `ρ a ⊗ σ a`, which is quadratic: `1 + g` acts on `e₀ ⊗ e₀` by `2`, whereas
`(1 + g) e₀ ⊗ (1 + g) e₀ = 4 e₀ ⊗ e₀`. -/
theorem sweedler_tensorRep_ne_map :
    tensorRep (rep : Sweedler ℚ →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ)) rep (1 + g) ≠
      TensorProduct.map (rep (1 + g)) (rep (1 + g)) := by
  intro h
  have h1 := LinearMap.congr_fun h
    ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ))
  have h2 := congrArg
    (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (LinearMap.proj 0) (LinearMap.proj 0)) h1
  rw [map_add, map_one, tensorRep_of_isGroupLikeElem _ _ isGroupLikeElem_g] at h2
  simp [rep_apply, repMatrix_apply] at h2

/-- The trace of `g` on the two-dimensional representation tensored with itself is `0`, although
its rank is `4`. -/
theorem sweedler_trace_tensorRep_g :
    LinearMap.trace ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ))
      (tensorRep (rep : Sweedler ℚ →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ)) rep g) = 0 := by
  have h := quantumDim_tensorRep (rep : Sweedler ℚ →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ)) rep
    isGroupLikeElem_g
  have h' : quantumDim (rep : Sweedler ℚ →ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ)) g = 0 := by
    rw [quantumDim_eq_trace, trace_rep_g]
  rw [h', zero_mul] at h
  exact h

end Sweedler

end Hopf.RepresentationSanity
