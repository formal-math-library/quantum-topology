/-
Tests for the h-adic completion of modules and of algebras and for completed tensor products.
-/
import Canon.Hadic.Completion
import Canon.Hadic.Basic.Sanity
import Canon.Lemmas.Hadic.Completion
import Canon.Lemmas.Hadic.Linear
import Canon.Lemmas.Hadic.ModuleAction
import Canon.Lemmas.Hadic.ModuleCompletion
import Canon.Lemmas.Hadic.PowerSeries
import Canon.Lemmas.Hadic.TensorSeparated
import Canon.Lemmas.Hadic.TopologicalBasis
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.AdicCompletion.Exactness
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.PowerSeries.Order

/-!
# Tests for `h`-adic completions and completed tensor products

* The ideals `hⁿ S`: membership, the values at `n = 0` and in `k⟦X⟧`, the link with Mathlib's
  submodules `(X)ⁿ • ⊤`.
* The completion: it is separated and complete, `S` is dense in it, it has the universal
  property of the completion and its module is Mathlib's adic completion. The ring `k⟦X⟧` is
  its own completion, the completion of the polynomial ring `k⟦X⟧[T]` is strictly bigger, and
  an algebra in which `h` is invertible has the zero ring as completion.
* The completed tensor product: completeness, convergence of Cauchy sequences of tensors, the
  universal property for maps with commuting images, the value `k⟦X⟧ ⊗̂ k⟦X⟧ = k⟦X⟧`, the
  calculus of the elements `a ⊗̂ b` and of the maps `f ⊗̂ g`.
* Topological bases: the elements `e i ⊗̂ e' j` form a topological basis of `A ⊗̂ B` when `e`
  and `e'` are topological bases of `A` and `B`, so that the completed tensor product of
  topologically free algebras is topologically free.
* Injectivity: `f ⊗̂ g` is injective for injective maps `f`, `g` of topologically free algebras,
  and need not be when the target is not separated.
* Modules: the completion of a module is separated and complete, contains the module densely
  and has the universal property; a module is separated or complete exactly when the natural
  map to its completion is injective or surjective; `k⟦X⟧` and the modules killed by `h` are
  their own completions, `k⟦X⟧[T]` is not, and a module on which `h` is surjective has zero
  completion. The completed tensor product of two modules is complete, has the universal
  property for bilinear maps, is functorial, has `k⟦X⟧` as a unit, and is zero when `h` is
  surjective on a factor.
* Free modules: the completion of the free module on a set `ι` has the images of the basis
  vectors as a topological basis and is the module of the `0`-convergent families indexed by
  `ι`; the source's module `A⟦h⟧`, the completion of `A ⊗ k⟦X⟧`, has the topological basis
  `1 ⊗ b i` for a basis `b` of the `k`-module `A`.
* Algebras as modules: the completion of an algebra and the completed tensor product of two
  algebras are, as modules, those of the underlying modules, by an identification that matches
  the natural maps, the components and the elements `a ⊗̂ b`.
* Actions: the completed tensor product `A ⊗̂ B` of two algebras acts on the completed tensor
  product `V ⊗̂ W` of an `A`-module and a `B`-module by `(a ⊗̂ b) (v ⊗̂ w) = a v ⊗̂ b w`, in
  exactly one way; on `A ⊗̂ B` itself this is the product. Through a coproduct
  `Δ : H → H ⊗̂ H` the completed tensor product of two `H`-modules is an `H`-module, on which
  primitive elements act by the Leibniz rule and group-like elements diagonally.
* Maps of completed tensor products as maps of modules: `f ⊗̂ g` carries a convergent sum of
  tensors `a i ⊗̂ b i` to the sum of the tensors `f (a i) ⊗̂ g (b i)`; on the underlying
  modules the map of completions induced by `f` is Mathlib's map of adic completions induced
  by the underlying linear map of `f`, and `f ⊗̂ g` is the one induced by the tensor product
  of the underlying linear maps of `f` and `g`.
* Surjectivity: the map of completions induced by a surjective map is surjective, and `f ⊗̂ g`
  is surjective when `f` and `g` are: its image is then all of `A' ⊗̂ B'`, with the sums of the
  convergent series of tensors, and not only the image of `A' ⊗ B'`.
* Counit laws: for a coproduct `Δ` and a counit `ε` the maps `(ε ⊗̂ id) Δ` and `(id ⊗̂ ε) Δ`
  are computed on an element with `Δ x = x ⊗̂ 1 + 1 ⊗̂ x` and `ε x = 0`, and for the variable
  `T` of the polynomial algebra `k⟦X⟧[T]` with `Δ T = T ⊗̂ 1 + 1 ⊗̂ T` and `ε T = 0`, also
  inside the completed tensor square of `k⟦X⟧[T]`, for the counit followed by the unit, on
  either factor.
* Induced maps are determined and are computed on limits: the map of completions induced by
  `f` is the only linear map that extends `f`, and `f ⊗̂ g` is the only linear map with the
  values `f a ⊗̂ g b` on the elements `a ⊗̂ b`; evaluation of polynomials at `T = c` sends the
  sum of the series `∑ hⁱ Tⁱ`, which is no polynomial, to the inverse of `1 - h c`.
* Over a field: the tensor product `A ⊗ B` of two topologically free algebras is separated, so
  that it embeds in `A ⊗̂ B`, where `f ⊗̂ g` restricts to `f ⊗ g`; and for injective maps `f`,
  `g` of topologically free algebras both `f ⊗ g` and `f ⊗̂ g` are injective.
-/

namespace Hadic

open PowerSeries TensorProduct

section PowIdeal

variable (k : Type*) [CommRing k] (S : Type*) [Ring S] [Algebra k⟦X⟧ S]

/-- The elements of `hⁿ S` are the multiples of `hⁿ`. -/
theorem mem_powIdeal_iff {n : ℕ} {x : S} :
    x ∈ powIdeal k S n ↔ ∃ y : S, x = (X ^ n : k⟦X⟧) • y :=
  (mem_powIdeal k S).trans ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩

/-- The filtration starts with the whole algebra: `h⁰ S = S`. -/
theorem powIdeal_zero_eq_top : powIdeal k S 0 = ⊤ :=
  powIdeal_zero k S

/-- The filtration is decreasing. -/
theorem powIdeal_antitone {m n : ℕ} (h : m ≤ n) : powIdeal k S n ≤ powIdeal k S m :=
  powIdeal_le k S h

/-- As a submodule, `hⁿ S` is Mathlib's `(X)ⁿ • ⊤`, the `n`-th term of the filtration that
defines the adic topology of the module `S`. -/
theorem restrictScalars_powIdeal_eq (n : ℕ) :
    (powIdeal k S n).restrictScalars k⟦X⟧ =
      (Ideal.span {(X : k⟦X⟧)} ^ n • ⊤ : Submodule k⟦X⟧ S) :=
  restrictScalars_powIdeal k S n

/-- In `k⟦X⟧` the ideal `hⁿ k⟦X⟧` consists of the series divisible by `Xⁿ`. -/
theorem mem_powIdeal_powerSeries {n : ℕ} {f : k⟦X⟧} :
    f ∈ powIdeal k k⟦X⟧ n ↔ (X : k⟦X⟧) ^ n ∣ f :=
  (mem_powIdeal_iff k k⟦X⟧).trans ⟨fun ⟨y, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, hy⟩⟩

/-- `X` is not in `h² k⟦X⟧`. -/
theorem X_notMem_powIdeal_two [Nontrivial k] : (X : k⟦X⟧) ∉ powIdeal k k⟦X⟧ 2 := by
  intro h
  obtain ⟨y, hy⟩ := (mem_powIdeal_powerSeries k).1 h
  have h1 := congrArg (coeff 1) hy
  rw [coeff_one_X, coeff_X_pow_mul', if_neg (by norm_num)] at h1
  exact one_ne_zero h1

/-- When `h` is invertible in `S`, every `hⁿ S` is the whole algebra. -/
theorem powIdeal_eq_top_of_isUnit (hX : IsUnit (algebraMap k⟦X⟧ S X)) (n : ℕ) :
    powIdeal k S n = ⊤ := by
  rw [powIdeal, map_pow]
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span rfl) (hX.pow n)

end PowIdeal

section Completion

variable (k : Type*) [CommRing k] (S : Type*) [Ring S] [Algebra k⟦X⟧ S]

/-- The completion is separated and complete. -/
theorem isAdicComplete_completion_self :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (completion k S) :=
  isAdicComplete_completion k S

/-- The components of the image of `s` in the completion are the classes of `s`. -/
theorem toCompletion_apply_eq_mk (s : S) (n : ℕ) :
    (toCompletion k S s).1 n = Ideal.Quotient.mk (powIdeal k S n) s :=
  rfl

/-- `S` is dense in its completion: every element is the image of an element of `S` up to a
multiple of `hⁿ`. -/
theorem exists_toCompletion_add_smul (x : completion k S) (n : ℕ) :
    ∃ (s : S) (y : completion k S), x = toCompletion k S s + (X ^ n : k⟦X⟧) • y :=
  exists_eq_toCompletion_add_smul k S x n

/-- The kernel of `S → completion k S` is the intersection of the `hⁿ S`. -/
theorem toCompletion_eq_zero_iff_forall_mem (s : S) :
    toCompletion k S s = 0 ↔ ∀ n : ℕ, s ∈ powIdeal k S n :=
  toCompletion_eq_zero_iff k S s

/-- Universal property: an algebra map from `S` to a separated and complete algebra extends
uniquely to the completion. -/
theorem existsUnique_algHom_comp_toCompletion {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] (f : S →ₐ[k⟦X⟧] B) :
    ∃! g : completion k S →ₐ[k⟦X⟧] B, ∀ s : S, g (toCompletion k S s) = f s :=
  ⟨completionLift k f, completionLift_toCompletion k f, fun g hg => completionLift_unique k f g hg⟩

/-- Link with Mathlib: the module of the completion is `AdicCompletion (X) S`, by an
isomorphism that matches the canonical maps from `S`. -/
theorem exists_linearEquiv_adicCompletion :
    ∃ e : completion k S ≃ₗ[k⟦X⟧] AdicCompletion (Ideal.span {(X : k⟦X⟧)}) S,
      ∀ s : S, e (toCompletion k S s) = AdicCompletion.of (Ideal.span {(X : k⟦X⟧)}) S s :=
  ⟨completionEquivAdicCompletion k S, completionEquivAdicCompletion_toCompletion k S⟩

/-- A separated and complete algebra is its own completion. -/
theorem toCompletion_bijective_of_isAdicComplete [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) S] :
    Function.Bijective (toCompletion k S) :=
  toCompletion_bijective k S

/-- The ring `k⟦X⟧` is its own completion: every compatible family of classes of power series
comes from a power series. -/
theorem toCompletion_surjective_powerSeries : Function.Surjective (toCompletion k k⟦X⟧) :=
  (toCompletion_bijective k k⟦X⟧).2

/-- The ring `k⟦X⟧` embeds in its completion. -/
theorem toCompletion_injective_powerSeries : Function.Injective (toCompletion k k⟦X⟧) :=
  (toCompletion_bijective k k⟦X⟧).1

/-- When `h` is invertible in `S` the completion is the zero ring, so that `S`, if not zero,
does not embed in it. -/
theorem subsingleton_completion_of_isUnit (hX : IsUnit (algebraMap k⟦X⟧ S X)) :
    Subsingleton (completion k S) := by
  refine ⟨fun x y => completion_ext k S fun n => ?_⟩
  have : Subsingleton (S ⧸ powIdeal k S n) :=
    Ideal.Quotient.subsingleton_iff.2 (powIdeal_eq_top_of_isUnit k S hX n)
  exact Subsingleton.elim _ _

/-- Cauchy sequences converge in the completion: a sequence of elements of `S` whose terms
`s m` and `s n` differ by a multiple of `hᵐ` for `m ≤ n` has a limit, the element with
components the classes of the `s n`. -/
theorem exists_completion_of_compatible (s : ℕ → S)
    (hs : ∀ m n : ℕ, m ≤ n → ∃ y : S, s n - s m = (X ^ m : k⟦X⟧) • y) :
    ∃ x : completion k S, ∀ n : ℕ, x.1 n = Ideal.Quotient.mk (powIdeal k S n) (s n) :=
  exists_completion_apply_eq_mk k S s hs

/-- The map of completions induced by an algebra map extends it. -/
theorem completionMap_toCompletion_eq {T : Type*} [Ring T] [Algebra k⟦X⟧ T] (f : S →ₐ[k⟦X⟧] T)
    (s : S) : completionMap k f (toCompletion k S s) = toCompletion k T (f s) :=
  completionMap_toCompletion k f s

/-- The map of completions induced by `f` is the only `k⟦X⟧`-linear map between the completions
that extends `f`: a linear map is continuous for the `h`-adic topologies, and `S` is dense in
its completion. No multiplicativity is asked of the other map. -/
theorem eq_completionMap_toLinearMap {T : Type*} [Ring T] [Algebra k⟦X⟧ T] (f : S →ₐ[k⟦X⟧] T)
    (φ : completion k S →ₗ[k⟦X⟧] completion k T)
    (hφ : ∀ s : S, φ (toCompletion k S s) = toCompletion k T (f s)) :
    φ = (completionMap k f).toLinearMap :=
  completion_linearMap_ext k fun s => by
    rw [hφ, AlgHom.toLinearMap_apply, completionMap_toCompletion]

end Completion

section Polynomial

variable (k : Type*) [CommRing k]

/-- The polynomial ring `k⟦X⟧[T]` is separated: it embeds in its completion. -/
theorem toCompletion_injective_polynomial :
    Function.Injective (toCompletion k (Polynomial k⟦X⟧)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  refine polynomial_eq_zero_of_forall_exists_eq_X_pow_smul fun n => ?_
  exact (mem_powIdeal_iff k _).1 ((toCompletion_eq_zero_iff k _ p).1 hp n)

/-- The polynomial ring `k⟦X⟧[T]` is not complete: its completion contains the sum of the
series `∑ hⁱ Tⁱ`, which is not the image of a polynomial. -/
theorem not_surjective_toCompletion_polynomial [Nontrivial k] :
    ¬ Function.Surjective (toCompletion k (Polynomial k⟦X⟧)) := by
  intro hsurj
  obtain ⟨x, hx⟩ := exists_completion_apply_eq_mk k (Polynomial k⟦X⟧)
    (fun n => ∑ i ∈ Finset.range n, (X ^ i : k⟦X⟧) • (Polynomial.X : Polynomial k⟦X⟧) ^ i)
    fun m n h => exists_partialSum_sub (X : k⟦X⟧) _ h
  obtain ⟨t, rfl⟩ := hsurj x
  obtain ⟨n, hn⟩ := exists_not_exists_polynomial_sub_sum_eq_smul t
  exact hn ((mem_powIdeal_iff k _).1 (Ideal.Quotient.eq.1 (hx n)))

/-- The induced map is computed on limits, not only on the image of the algebra. Let `x` be the
sum of the series `∑ hⁱ Tⁱ` in the completion of `k⟦X⟧[T]`, which is not the image of a
polynomial. The map induced by the evaluation of polynomials at `T = c` sends `x` to the sum of
the series `∑ hⁱ cⁱ`, the inverse of `1 - h c` in `k⟦X⟧`. -/
theorem completionMap_aeval_mul_of_geometric (c : k⟦X⟧) (x : completion k (Polynomial k⟦X⟧))
    (hx : ∀ n : ℕ, x.1 n = Ideal.Quotient.mk (powIdeal k (Polynomial k⟦X⟧) n)
      (∑ i ∈ Finset.range n, (X ^ i : k⟦X⟧) • (Polynomial.X : Polynomial k⟦X⟧) ^ i)) :
    completionMap k (Polynomial.aeval c) x * toCompletion k k⟦X⟧ (1 - X * c) = 1 := by
  refine completion_ext k k⟦X⟧ fun n => ?_
  have h1 := completionMap_apply_mk k (Polynomial.aeval c) x n _ (hx n)
  have h2 : Polynomial.aeval c
      (∑ i ∈ Finset.range n, (X ^ i : k⟦X⟧) • (Polynomial.X : Polynomial k⟦X⟧) ^ i) =
        ∑ i ∈ Finset.range n, (X * c) ^ i := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, map_pow, Polynomial.aeval_X, smul_eq_mul, mul_pow]
  rw [h2] at h1
  change (completionMap k (Polynomial.aeval c) x).1 n *
    Ideal.Quotient.mk (powIdeal k k⟦X⟧ n) (1 - X * c) = 1
  rw [h1, ← map_mul, geom_sum_mul_neg, ← map_one (Ideal.Quotient.mk (powIdeal k k⟦X⟧ n)),
    Ideal.Quotient.eq]
  exact (mem_powIdeal k k⟦X⟧).2 ⟨-c ^ n, by rw [smul_eq_mul, mul_pow]; ring⟩

end Polynomial

section Tensor

variable (k : Type*) [CommRing k] {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B]
  [Algebra k⟦X⟧ B]

/-- The completed tensor product is separated and complete. -/
theorem isAdicComplete_completedTensor :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (completedTensor k A B) :=
  isAdicComplete_completion k (A ⊗[k⟦X⟧] B)

/-- Cauchy sequences of tensors converge in the completed tensor product: a sequence of
elements of `A ⊗ B` whose terms `s m` and `s n` differ by a multiple of `hᵐ` for `m ≤ n` has a
limit in `A ⊗̂ B`. -/
theorem exists_completedTensor_of_compatible (s : ℕ → A ⊗[k⟦X⟧] B)
    (hs : ∀ m n : ℕ, m ≤ n → ∃ y : A ⊗[k⟦X⟧] B, s n - s m = (X ^ m : k⟦X⟧) • y) :
    ∃ x : completedTensor k A B,
      ∀ n : ℕ, x.1 n = Ideal.Quotient.mk (powIdeal k (A ⊗[k⟦X⟧] B) n) (s n) :=
  exists_completion_apply_eq_mk k (A ⊗[k⟦X⟧] B) s hs

/-- The components of `a ⊗̂ b` are the classes of the pure tensor `a ⊗ b`. -/
theorem tmul_apply_eq_mk (a : A) (b : B) (n : ℕ) :
    (tmul k a b).1 n = Ideal.Quotient.mk (powIdeal k (A ⊗[k⟦X⟧] B) n) (a ⊗ₜ[k⟦X⟧] b) :=
  rfl

/-- In the completed tensor square, `a ⊗̂ b` is the product of `a ⊗̂ 1` and `1 ⊗̂ b`, in this
order of the factors. -/
theorem tmul_eq_inl_mul_inr (a b : A) : tmul k a b = inl k A A a * inr k A A b :=
  (inl_mul_inr k a b).symm

/-- `a ⊗̂ b = (a ⊗̂ 1) (1 ⊗̂ b) = (1 ⊗̂ b) (a ⊗̂ 1)` for two algebras. -/
theorem inl_mul_inr_eq_tmul (a : A) (b : B) :
    inl k A B a * inr k A B b = tmul k a b ∧ inr k A B b * inl k A B a = tmul k a b :=
  ⟨inl_mul_inr k a b, inr_mul_inl k a b⟩

/-- Pure tensors multiply componentwise, and `1 ⊗̂ 1 = 1`. -/
theorem tmul_mul_tmul_eq (a a' : A) (b b' : B) :
    tmul k a b * tmul k a' b' = tmul k (a * a') (b * b') ∧ tmul k (1 : A) (1 : B) = 1 :=
  ⟨tmul_mul_tmul k a a' b b', tmul_one_one k⟩

/-- `⊗̂` is additive in each argument. -/
theorem tmul_add_eq (a a' : A) (b b' : B) :
    tmul k (a + a') b = tmul k a b + tmul k a' b ∧ tmul k a (b + b') = tmul k a b + tmul k a b' :=
  ⟨add_tmul k a a' b, tmul_add k a b b'⟩

/-- The tensor product is taken over `k⟦X⟧`: a scalar moves from one factor to the other, so
that `h a ⊗̂ b = a ⊗̂ h b = h (a ⊗̂ b)`. -/
theorem smul_tmul_eq (r : k⟦X⟧) (a : A) (b : B) :
    tmul k (r • a) b = r • tmul k a b ∧ tmul k a (r • b) = r • tmul k a b :=
  ⟨smul_tmul k r a b, tmul_smul k r a b⟩

/-- The flip sends `a ⊗̂ b` to `b ⊗̂ a` and is an involution. -/
theorem completedTensorComm_tmul_eq (a : A) (b : B) (x : completedTensor k A B) :
    completedTensorComm k A B (tmul k a b) = tmul k b a ∧
      completedTensorComm k B A (completedTensorComm k A B x) = x :=
  ⟨completedTensorComm_tmul k a b, completedTensorComm_completedTensorComm k x⟩

/-- The elements `T ⊗̂ 1` and `1 ⊗̂ T` of the completed tensor square of the polynomial ring
are different: the two factors are not interchanged. -/
theorem tmul_X_one_ne_tmul_one_X [Nontrivial k] :
    tmul k (Polynomial.X : Polynomial k⟦X⟧) (1 : Polynomial k⟦X⟧) ≠
      tmul k (1 : Polynomial k⟦X⟧) (Polynomial.X : Polynomial k⟦X⟧) := by
  intro h
  have h1 := congrArg (completedTensorLift k (Polynomial.aeval (0 : k⟦X⟧))
    (Polynomial.aeval (1 : k⟦X⟧)) fun _ _ => Commute.all _ _) h
  rw [completedTensorLift_tmul, completedTensorLift_tmul] at h1
  simp at h1

variable {A' B' : Type*} [Ring A'] [Algebra k⟦X⟧ A'] [Ring B'] [Algebra k⟦X⟧ B']

/-- `f ⊗̂ g` sends `a ⊗̂ b` to `f a ⊗̂ g b`, and it is the only algebra map that does. -/
theorem completedTensorMap_tmul_eq (f : A →ₐ[k⟦X⟧] A') (g : B →ₐ[k⟦X⟧] B') (a : A) (b : B) :
    completedTensorMap k f g (tmul k a b) = tmul k (f a) (g b) :=
  completedTensorMap_tmul k f g a b

/-- The first map acts on the first factor: on a completed tensor square,
`(f ⊗̂ id)(a ⊗̂ b) = f a ⊗̂ b`. -/
theorem completedTensorMap_id_right_tmul (f : A →ₐ[k⟦X⟧] A) (a b : A) :
    completedTensorMap k f (AlgHom.id k⟦X⟧ A) (tmul k a b) = tmul k (f a) b :=
  completedTensorMap_tmul k f (AlgHom.id k⟦X⟧ A) a b

/-- The second map acts on the second factor: on a completed tensor square,
`(id ⊗̂ g)(a ⊗̂ b) = a ⊗̂ g b`. -/
theorem completedTensorMap_id_left_tmul (g : A →ₐ[k⟦X⟧] A) (a b : A) :
    completedTensorMap k (AlgHom.id k⟦X⟧ A) g (tmul k a b) = tmul k a (g b) :=
  completedTensorMap_tmul k (AlgHom.id k⟦X⟧ A) g a b

/-- On the image of `A ⊗ B` the map `f ⊗̂ g` is the map `f ⊗ g` of tensor products of
algebras. -/
theorem completedTensorMap_toCompletion_eq (f : A →ₐ[k⟦X⟧] A') (g : B →ₐ[k⟦X⟧] B')
    (s : A ⊗[k⟦X⟧] B) :
    completedTensorMap k f g (toCompletion k (A ⊗[k⟦X⟧] B) s) =
      toCompletion k (A' ⊗[k⟦X⟧] B') (Algebra.TensorProduct.map f g s) :=
  completedTensorMap_toCompletion k f g s

/-- `f ⊗̂ g` is the only `k⟦X⟧`-linear map with the values `f a ⊗̂ g b` on the elements
`a ⊗̂ b`. No multiplicativity is asked of the other map: its values on the limits of sums of
such elements are forced. -/
theorem eq_completedTensorMap_toLinearMap (f : A →ₐ[k⟦X⟧] A') (g : B →ₐ[k⟦X⟧] B')
    (φ : completedTensor k A B →ₗ[k⟦X⟧] completedTensor k A' B')
    (hφ : ∀ (a : A) (b : B), φ (tmul k a b) = tmul k (f a) (g b)) :
    φ = (completedTensorMap k f g).toLinearMap :=
  completedTensor_linearMap_ext k fun a b => by
    rw [hφ, AlgHom.toLinearMap_apply, completedTensorMap_tmul]

/-- `f ⊗̂ g` is the only algebra map with the values `f a ⊗̂ 1` on `a ⊗̂ 1` and `1 ⊗̂ g b` on
`1 ⊗̂ b`. -/
theorem eq_completedTensorMap (f : A →ₐ[k⟦X⟧] A') (g : B →ₐ[k⟦X⟧] B')
    (φ : completedTensor k A B →ₐ[k⟦X⟧] completedTensor k A' B')
    (hl : ∀ a : A, φ (inl k A B a) = inl k A' B' (f a))
    (hr : ∀ b : B, φ (inr k A B b) = inr k A' B' (g b)) : φ = completedTensorMap k f g :=
  completedTensor_algHom_ext k
    (fun a => (hl a).trans (by rw [inl_apply, inl_apply, completedTensorMap_tmul, map_one]))
    fun b => (hr b).trans (by rw [inr_apply, inr_apply, completedTensorMap_tmul, map_one])

/-- The maps `f ⊗̂ g` compose factor by factor:
`(f' ⊗̂ g') ((f ⊗̂ g) x) = ((f' ∘ f) ⊗̂ (g' ∘ g)) x`. -/
theorem completedTensorMap_completedTensorMap {A'' B'' : Type*} [Ring A''] [Algebra k⟦X⟧ A'']
    [Ring B''] [Algebra k⟦X⟧ B''] (f' : A' →ₐ[k⟦X⟧] A'') (f : A →ₐ[k⟦X⟧] A')
    (g' : B' →ₐ[k⟦X⟧] B'') (g : B →ₐ[k⟦X⟧] B') (x : completedTensor k A B) :
    completedTensorMap k f' g' (completedTensorMap k f g x) =
      completedTensorMap k (f'.comp f) (g'.comp g) x := by
  have e : (completedTensorMap k f' g').comp (completedTensorMap k f g) =
      completedTensorMap k (f'.comp f) (g'.comp g) :=
    completedTensor_algHom_ext k (fun _ => rfl) fun _ => rfl
  exact AlgHom.congr_fun e x

/-- `id ⊗̂ id` is the identity. -/
theorem completedTensorMap_id_id :
    completedTensorMap k (AlgHom.id k⟦X⟧ A) (AlgHom.id k⟦X⟧ B) =
      AlgHom.id k⟦X⟧ (completedTensor k A B) :=
  completedTensor_algHom_ext k (fun _ => rfl) fun _ => rfl

/-- The flip intertwines `f ⊗̂ g` and `g ⊗̂ f`. -/
theorem completedTensorComm_completedTensorMap (f : A →ₐ[k⟦X⟧] A') (g : B →ₐ[k⟦X⟧] B')
    (x : completedTensor k A B) :
    completedTensorComm k A' B' (completedTensorMap k f g x) =
      completedTensorMap k g f (completedTensorComm k A B x) := by
  have e : (completedTensorComm k A' B').comp (completedTensorMap k f g) =
      (completedTensorMap k g f).comp (completedTensorComm k A B) :=
    completedTensor_algHom_ext k (fun _ => rfl) fun _ => rfl
  exact AlgHom.congr_fun e x

/-- Universal property of the completed tensor product: two algebra maps into a separated and
complete algebra whose images commute extend uniquely to `A ⊗̂ B`. -/
theorem existsUnique_algHom_inl_inr {D : Type*} [Ring D] [Algebra k⟦X⟧ D]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) D] (f : A →ₐ[k⟦X⟧] D) (g : B →ₐ[k⟦X⟧] D)
    (hfg : ∀ a b, Commute (f a) (g b)) :
    ∃! φ : completedTensor k A B →ₐ[k⟦X⟧] D,
      (∀ a : A, φ (inl k A B a) = f a) ∧ ∀ b : B, φ (inr k A B b) = g b :=
  ⟨completedTensorLift k f g hfg,
    ⟨fun a => by rw [inl_apply, completedTensorLift_tmul, map_one, mul_one],
      fun b => by rw [inr_apply, completedTensorLift_tmul, map_one, one_mul]⟩,
    fun φ hφ => completedTensorLift_unique k f g hfg φ hφ.1 hφ.2⟩

end Tensor

section Unit

variable (k : Type*) [CommRing k]

/-- In `k⟦X⟧ ⊗̂ k⟦X⟧` the element `a ⊗̂ b` is the scalar `a b`. -/
theorem tmul_powerSeries (a b : k⟦X⟧) :
    tmul k a b = algebraMap k⟦X⟧ (completedTensor k k⟦X⟧ k⟦X⟧) (a * b) := by
  have h : a ⊗ₜ[k⟦X⟧] b = (a * b) • (1 : k⟦X⟧ ⊗[k⟦X⟧] k⟦X⟧) := by
    rw [Algebra.TensorProduct.one_def, mul_smul, ← TensorProduct.tmul_smul, smul_eq_mul, mul_one,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [tmul, h, map_smul, map_one, Algebra.smul_def, mul_one]

/-- The unit object: `k⟦X⟧ ⊗̂ k⟦X⟧ = k⟦X⟧`, every element of the completed tensor square of
the ground ring is a scalar, in a unique way. -/
theorem bijective_algebraMap_completedTensor_powerSeries :
    Function.Bijective (algebraMap k⟦X⟧ (completedTensor k k⟦X⟧ k⟦X⟧)) := by
  constructor
  · intro r r' h
    have h1 := congrArg (completedTensorLift k (AlgHom.id k⟦X⟧ k⟦X⟧) (AlgHom.id k⟦X⟧ k⟦X⟧)
      fun _ _ => Commute.all _ _) h
    rwa [AlgHom.commutes, AlgHom.commutes] at h1
  · intro x
    have e : (completionMap k (Algebra.TensorProduct.rid k⟦X⟧ k⟦X⟧ k⟦X⟧).symm.toAlgHom).comp
        (completionMap k (Algebra.TensorProduct.rid k⟦X⟧ k⟦X⟧ k⟦X⟧).toAlgHom) =
          AlgHom.id k⟦X⟧ (completedTensor k k⟦X⟧ k⟦X⟧) := by
      rw [← completionMap_comp, ← completionMap_id]
      exact congrArg (completionMap k) (AlgEquiv.symm_comp _)
    obtain ⟨r, hr⟩ := toCompletion_surjective k k⟦X⟧
      (completionMap k (Algebra.TensorProduct.rid k⟦X⟧ k⟦X⟧ k⟦X⟧).toAlgHom x)
    refine ⟨r, ?_⟩
    have h1 := AlgHom.congr_fun e x
    rw [AlgHom.comp_apply, ← hr, completionMap_toCompletion] at h1
    rw [← AlgHom.id_apply (R := k⟦X⟧) x, ← h1]
    change _ = toCompletion k _ (r ⊗ₜ[k⟦X⟧] (1 : k⟦X⟧))
    rw [← tmul, tmul_powerSeries, mul_one]

end Unit

section TopologicalBasis

variable (k : Type*) [CommRing k] {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B]
  [Algebra k⟦X⟧ B] {ι κ : Type*}

/-- Sums may be multiplied in the completed tensor product: if the family `u` has sum `a` and
the family `v` has sum `b`, then the family of the `u i ⊗̂ v j` has sum `a ⊗̂ b`. -/
theorem hasSum_tmul {u : ι → A} {v : κ → B} {a : A} {b : B} (hu : HasSum k u a)
    (hv : HasSum k v b) :
    HasSum k (V := completedTensor k A B) (fun p : ι × κ => tmul k (u p.1) (v p.2))
      (tmul k a b) := by
  classical
  intro n
  obtain ⟨F₁, hF₁⟩ := hu n
  obtain ⟨G₁, hG₁⟩ := hv n
  obtain ⟨F₀, hF₀⟩ := (isZeroConvergent_iff k).1 (hu.isZeroConvergent k) n
  obtain ⟨G₀, hG₀⟩ := (isZeroConvergent_iff k).1 (hv.isZeroConvergent k) n
  refine ⟨(F₀ ∪ F₁) ×ˢ (G₀ ∪ G₁), fun P hP => ?_⟩
  obtain ⟨y₁, hy₁⟩ := hF₁ (F₀ ∪ F₁) Finset.subset_union_right
  obtain ⟨y₂, hy₂⟩ := hG₁ (G₀ ∪ G₁) Finset.subset_union_right
  obtain ⟨y₃, hy₃⟩ := exists_sum_eq_smul k (n := n)
    (x := fun p : ι × κ => tmul k (u p.1) (v p.2))
    (P \ (F₀ ∪ F₁) ×ˢ (G₀ ∪ G₁)) fun p hp => by
      rcases not_and_or.1 (fun h => (Finset.mem_sdiff.1 hp).2 (Finset.mem_product.2 h))
        with h1 | h2
      · obtain ⟨y, hy⟩ := hF₀ p.1 fun h => h1 (Finset.mem_union_left _ h)
        exact ⟨tmul k y (v p.2), (congrArg (fun z => tmul k z (v p.2)) hy).trans
          (smul_tmul k _ y (v p.2))⟩
      · obtain ⟨y, hy⟩ := hG₀ p.2 fun h => h2 (Finset.mem_union_left _ h)
        exact ⟨tmul k (u p.1) y, (congrArg (fun z => tmul k (u p.1) z) hy).trans
          (tmul_smul k _ (u p.1) y)⟩
  have hprod : ∑ p ∈ (F₀ ∪ F₁) ×ˢ (G₀ ∪ G₁), tmul k (u p.1) (v p.2) =
      tmul k (∑ i ∈ F₀ ∪ F₁, u i) (∑ j ∈ G₀ ∪ G₁, v j) :=
    (Finset.sum_product (F₀ ∪ F₁) (G₀ ∪ G₁) fun p : ι × κ => tmul k (u p.1) (v p.2)).trans
      ((Finset.sum_congr rfl fun i _ => (tmul_sum k (G₀ ∪ G₁) (u i) v).symm).trans
        (sum_tmul k (F₀ ∪ F₁) u (∑ j ∈ G₀ ∪ G₁, v j)).symm)
  have ha : a = (X ^ n : k⟦X⟧) • y₁ + ∑ i ∈ F₀ ∪ F₁, u i := eq_add_of_sub_eq hy₁
  have hb : b = (X ^ n : k⟦X⟧) • y₂ + ∑ j ∈ G₀ ∪ G₁, v j := eq_add_of_sub_eq hy₂
  refine ⟨tmul k y₁ b + tmul k (∑ i ∈ F₀ ∪ F₁, u i) y₂ - y₃, ?_⟩
  have e1 : tmul k a b = (X ^ n : k⟦X⟧) • tmul k y₁ b + tmul k (∑ i ∈ F₀ ∪ F₁, u i) b :=
    (congrArg (fun z => tmul k z b) ha).trans ((add_tmul k _ _ b).trans
      (congrArg (fun z => z + tmul k (∑ i ∈ F₀ ∪ F₁, u i) b) (smul_tmul k _ y₁ b)))
  have e2 : tmul k (∑ i ∈ F₀ ∪ F₁, u i) b =
      (X ^ n : k⟦X⟧) • tmul k (∑ i ∈ F₀ ∪ F₁, u i) y₂ +
        tmul k (∑ i ∈ F₀ ∪ F₁, u i) (∑ j ∈ G₀ ∪ G₁, v j) :=
    (congrArg (fun z => tmul k (∑ i ∈ F₀ ∪ F₁, u i) z) hb).trans ((tmul_add k _ _ _).trans
      (congrArg (fun z => z + tmul k (∑ i ∈ F₀ ∪ F₁, u i) (∑ j ∈ G₀ ∪ G₁, v j))
        (tmul_smul k _ (∑ i ∈ F₀ ∪ F₁, u i) y₂)))
  rw [← Finset.sum_sdiff hP, hy₃, hprod, e1, e2, smul_sub, smul_add]
  abel

/-- The products of the members of two `0`-convergent families of power series form a
`0`-convergent family. -/
theorem isZeroConvergent_mul {α : ι → k⟦X⟧} {β : κ → k⟦X⟧} (hα : IsZeroConvergent k α)
    (hβ : IsZeroConvergent k β) : IsZeroConvergent k fun p : ι × κ => α p.1 * β p.2 := by
  classical
  rw [isZeroConvergent_iff] at hα hβ ⊢
  intro n
  obtain ⟨F, hF⟩ := hα n
  obtain ⟨G, hG⟩ := hβ n
  refine ⟨F ×ˢ G, fun p hp => ?_⟩
  rcases not_and_or.1 (fun h => hp (Finset.mem_product.2 h)) with h1 | h2
  · obtain ⟨y, hy⟩ := hF p.1 h1
    exact ⟨y * β p.2, by rw [hy, smul_eq_mul, smul_eq_mul, mul_assoc]⟩
  · obtain ⟨y, hy⟩ := hG p.2 h2
    exact ⟨α p.1 * y, by rw [hy, smul_eq_mul, smul_eq_mul, mul_left_comm]⟩

/-- In a separated and complete module, summing the combinations of a family `E` with
`0`-convergent coefficients is a linear map. -/
theorem exists_linearMap_hasSum {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) V] (E : ι → V) :
    ∃ g : zeroConvergentSubmodule k ι k⟦X⟧ →ₗ[k⟦X⟧] V,
      ∀ a : zeroConvergentSubmodule k ι k⟦X⟧, HasSum k (fun i => a.1 i • E i) (g a) := by
  have hsum : ∀ a : zeroConvergentSubmodule k ι k⟦X⟧,
      ∃ s : V, HasSum k (fun i => a.1 i • E i) s := fun a =>
    (IsZeroConvergent.smul_right k a.2 E).exists_hasSum k
  choose σ hσ using hsum
  have hadd : ∀ a b, σ (a + b) = σ a + σ b := fun a b => by
    refine (hσ (a + b)).unique k ?_
    have h := (hσ a).add k (hσ b)
    have e' : (fun i => (a + b).1 i • E i) = (fun i => a.1 i • E i) + fun i => b.1 i • E i := by
      funext i
      simp [add_smul]
    rwa [e']
  have hsmul : ∀ (c : k⟦X⟧) a, σ (c • a) = c • σ a := fun c a => by
    refine (hσ (c • a)).unique k ?_
    have h := (hσ a).smul k c
    have e' : (fun i => (c • a).1 i • E i) = c • fun i => a.1 i • E i := by
      funext i
      simp [mul_smul]
    rwa [e']
  exact ⟨{ toFun := σ, map_add' := hadd, map_smul' := hsmul }, hσ⟩

/-- **Topological bases of a completed tensor product.**  If `e` is a topological basis of `A`
and `e'` is a topological basis of `B`, then the elements `e i ⊗̂ e' j` form a topological basis
of the completed tensor product `A ⊗̂ B`. -/
theorem isTopologicalBasis_tmul {e : ι → A} {e' : κ → B} (he : IsTopologicalBasis k e)
    (he' : IsTopologicalBasis k e') :
    IsTopologicalBasis k (V := completedTensor k A B) fun p : ι × κ =>
      tmul k (e p.1) (e' p.2) := by
  classical
  obtain ⟨f, hf⟩ := he.exists_linearEquiv k
  obtain ⟨f', hf'⟩ := he'.exists_linearEquiv k
  obtain ⟨g, hg⟩ := exists_linearMap_hasSum k fun p : ι × κ => tmul k (e p.1) (e' p.2)
  let φ : ι × κ → completedTensor k A B →ₗ[k⟦X⟧] k⟦X⟧ := fun p =>
    completedTensorForm k ((zeroConvergentProj k ι p.1).comp f.symm.toLinearMap)
      ((zeroConvergentProj k κ p.2).comp f'.symm.toLinearMap)
  have hφ : ∀ p q : ι × κ, φ p (tmul k (e q.1) (e' q.2)) = if q = p then 1 else 0 :=
    fun p q => by
      have h1 : (zeroConvergentProj k ι p.1).comp f.symm.toLinearMap (e q.1) =
          if p.1 = q.1 then 1 else 0 := by
        change (f.symm (e q.1)).1 p.1 = _
        rw [← hf q.1, f.symm_apply_apply, delta_apply]
      have h2 : (zeroConvergentProj k κ p.2).comp f'.symm.toLinearMap (e' q.2) =
          if p.2 = q.2 then 1 else 0 := by
        change (f'.symm (e' q.2)).1 p.2 = _
        rw [← hf' q.2, f'.symm_apply_apply, delta_apply]
      refine (completedTensorForm_tmul k _ _ (e q.1) (e' q.2)).trans ?_
      rw [h1, h2]
      by_cases h : q = p
      · subst h
        simp
      · rw [if_neg h]
        rcases not_and_or.1 (fun hh : p.1 = q.1 ∧ p.2 = q.2 =>
          h (Prod.ext hh.1.symm hh.2.symm)) with h' | h'
        · rw [if_neg h', zero_mul]
        · rw [if_neg h', mul_zero]
  have hcoord : ∀ (a : zeroConvergentSubmodule k (ι × κ) k⟦X⟧) (p : ι × κ),
      φ p (g a) = a.1 p := fun a p => by
    have h1 := (hg a).map k (φ p)
    have h2 := hasSum_of_eq_zero k
      (x := fun q : ι × κ => φ p (a.1 q • tmul k (e q.1) (e' q.2))) {p} fun q hq => by
        have hne : q ≠ p := by simpa using hq
        rw [map_smul, hφ, if_neg hne, smul_zero]
    rw [h1.unique k h2, Finset.sum_singleton, map_smul, hφ, if_pos rfl, smul_eq_mul, mul_one]
  have hinj : Function.Injective g := fun a b hab => Subtype.ext (funext fun p => by
    rw [← hcoord a p, ← hcoord b p, hab])
  have hpure : ∀ (a : A) (b : B), ∃ z, g z = tmul k a b := fun a b => by
    obtain ⟨α, ⟨hα, hsα⟩, -⟩ := he.existsUnique_coord a
    obtain ⟨β, ⟨hβ, hsβ⟩, -⟩ := he'.existsUnique_coord b
    refine ⟨⟨fun p => α p.1 * β p.2, isZeroConvergent_mul k hα hβ⟩, (hg _).unique k ?_⟩
    have h := hasSum_tmul k hsα hsβ
    have e0 : (fun p : ι × κ => tmul k (α p.1 • e p.1) (β p.2 • e' p.2)) =
        fun p : ι × κ => (α p.1 * β p.2) • tmul k (e p.1) (e' p.2) := funext fun p =>
      (smul_tmul k (α p.1) (e p.1) (β p.2 • e' p.2)).trans
        ((congrArg (fun z => α p.1 • z) (tmul_smul k (β p.2) (e p.1) (e' p.2))).trans
          (smul_smul _ _ _))
    rwa [e0] at h
  have hrange : ∀ s : A ⊗[k⟦X⟧] B, ∃ z, g z = toCompletion k (A ⊗[k⟦X⟧] B) s := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
    | tmul a b => exact hpure a b
    | add s t hs ht =>
      obtain ⟨z, hz⟩ := hs
      obtain ⟨w, hw⟩ := ht
      exact ⟨z + w, by rw [map_add, map_add, hz, hw]⟩
  have hsurj : Function.Surjective g := fun x => by
    obtain ⟨s, u, hx⟩ := exists_apply_eq_mk_add_sum k (A ⊗[k⟦X⟧] B) x
    have key : x = toCompletion k (A ⊗[k⟦X⟧] B) s +
        seriesSum k (A ⊗[k⟦X⟧] B) fun i => toCompletion k (A ⊗[k⟦X⟧] B) (u i) := by
      refine completion_ext k (A ⊗[k⟦X⟧] B) fun m => ?_
      rw [hx m, map_add, map_sum]
      exact congrArg _ (Finset.sum_congr rfl fun i _ =>
        map_smul (Ideal.Quotient.mkₐ k⟦X⟧ (powIdeal k (A ⊗[k⟦X⟧] B) m)) _ _)
    obtain ⟨z₀, hz₀⟩ := hrange s
    choose z hz using fun i => hrange (u i)
    have := isAdicComplete_zeroConvergentSubmodule k (ι × κ)
    obtain ⟨L, hL⟩ := exists_seriesLimit (X : k⟦X⟧) z
    refine ⟨z₀ + L, ?_⟩
    rw [map_add, hz₀, key]
    refine congrArg _ (seriesLimit_unique (X : k⟦X⟧)
      (fun i => toCompletion k (A ⊗[k⟦X⟧] B) (u i)) (fun n => ?_) fun n => ?_)
    · obtain ⟨y, hy⟩ := hL n
      refine ⟨g y, ?_⟩
      rw [← map_smul, ← hy, map_sub, map_sum]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [map_smul, hz])
    · exact ⟨seriesSum k (A ⊗[k⟦X⟧] B) fun j => toCompletion k (A ⊗[k⟦X⟧] B) (u (n + j)), by
        rw [seriesSum_eq_add k (A ⊗[k⟦X⟧] B) _ n, add_sub_cancel_left]⟩
  refine (isTopologicalBasis_iff_exists_linearEquiv k _).2
    ⟨LinearEquiv.ofBijective g ⟨hinj, hsurj⟩, fun p => ?_⟩
  change g (delta k (ι × κ) p) = _
  refine (hg _).unique k ?_
  have h := hasSum_of_eq_zero k
    (x := fun q : ι × κ => (delta k (ι × κ) p).1 q • tmul k (e q.1) (e' q.2)) {p} fun q hq => by
      have hne : q ≠ p := by simpa using hq
      simp [delta_apply, hne]
  simpa [delta_apply] using h

/-- The completed tensor product of two topologically free algebras is topologically free. -/
theorem isTopologicallyFree_completedTensor (hA : IsTopologicallyFree k A)
    (hB : IsTopologicallyFree k B) : IsTopologicallyFree k (completedTensor k A B) := by
  obtain ⟨s, hs⟩ := hA
  obtain ⟨t, ht⟩ := hB
  exact isTopologicallyFree_of_isTopologicalBasis k (isTopologicalBasis_tmul k hs ht)

end TopologicalBasis

section Injective

variable (k : Type*) [CommRing k] {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B]
  [Algebra k⟦X⟧ B] {ι κ : Type*}

/-- A family that vanishes outside the image of an injective map of index types has the sum of
its restriction along that map. -/
theorem hasSum_of_comp_injective {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] {y : ι → V}
    {s : V} {φ : κ → ι} (hφ : Function.Injective φ) (h0 : ∀ i, i ∉ Set.range φ → y i = 0)
    (h : HasSum k (y ∘ φ) s) : HasSum k y s := by
  classical
  intro n
  obtain ⟨F, hF⟩ := h n
  refine ⟨F.map ⟨φ, hφ⟩, fun G hG => ?_⟩
  obtain ⟨u, hu⟩ := hF (G.preimage φ hφ.injOn) fun i hi =>
    Finset.mem_preimage.2 (hG (Finset.mem_map_of_mem _ hi))
  refine ⟨u, ?_⟩
  rw [← hu, ← Finset.sum_preimage φ G hφ.injOn y fun i _ hi => h0 i hi]
  rfl

variable {A' B' : Type*} [Ring A'] [Algebra k⟦X⟧ A'] [Ring B'] [Algebra k⟦X⟧ B']

/-- If `A` and `B` have topological bases, `A'` is separated and complete and `f : A → A'` is an
injective algebra map, then `f ⊗̂ id : A ⊗̂ B → A' ⊗̂ B` is injective. -/
theorem completedTensorMap_id_injective [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A']
    {e : ι → A} {e' : κ → B} (he : IsTopologicalBasis k e) (he' : IsTopologicalBasis k e')
    {f : A →ₐ[k⟦X⟧] A'} (hf : Function.Injective f) :
    Function.Injective (completedTensorMap k f (AlgHom.id k⟦X⟧ B)) := by
  classical
  have hAB := isTopologicalBasis_tmul k he he'
  have hA := he.isAdicComplete
  obtain ⟨f', hf'⟩ := he'.exists_linearEquiv k
  let c : κ → B →ₗ[k⟦X⟧] k⟦X⟧ := fun j =>
    (zeroConvergentProj k κ j).comp f'.symm.toLinearMap
  have hc : ∀ j j' : κ, c j (e' j') = if j = j' then 1 else 0 := fun j j' => by
    change (f'.symm (e' j')).1 j = _
    rw [← hf' j', f'.symm_apply_apply, delta_apply]
  let ψ : κ → completedTensor k A' B →ₗ[k⟦X⟧] A' := fun j =>
    completionLinearLift k (TensorProduct.lift ((LinearMap.lsmul k⟦X⟧ A').comp (c j)).flip)
  have hψ : ∀ (j : κ) (a' : A') (b : B), ψ j (tmul k a' b) = c j b • a' := fun j a' b =>
    completionLinearLift_lift_tmul k _ a' b
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨a, ⟨ha, hs⟩, -⟩ := hAB.existsUnique_coord x
  have h1 := hs.map k (completedTensorMap k f (AlgHom.id k⟦X⟧ B)).toLinearMap
  have key : ∀ (j : κ) (i : ι), a (i, j) = 0 := fun j => by
    have h2 := h1.map k (ψ j)
    have e2 : (fun p : ι × κ => ψ j ((completedTensorMap k f (AlgHom.id k⟦X⟧ B)).toLinearMap
        (a p • tmul k (e p.1) (e' p.2)))) =
        fun p : ι × κ => (if j = p.2 then a p else 0) • f (e p.1) := funext fun p => by
      have e0 : (completedTensorMap k f (AlgHom.id k⟦X⟧ B)).toLinearMap
          (tmul k (e p.1) (e' p.2)) = tmul k (f (e p.1)) (e' p.2) := rfl
      rw [map_smul, map_smul, e0, hψ, hc]
      split_ifs <;> simp
    rw [e2, AlgHom.toLinearMap_apply, hx, map_zero] at h2
    have hcol : IsZeroConvergent k fun i => a (i, j) :=
      ha.comp_injective k (f := fun i : ι => (i, j)) fun _ _ h => (Prod.mk.inj h).1
    obtain ⟨s, hs'⟩ := (IsZeroConvergent.smul_right k hcol e).exists_hasSum k
    have h3 := hs'.map k f.toLinearMap
    have h4 : HasSum k (fun p : ι × κ => (if j = p.2 then a p else 0) • f (e p.1)) (f s) := by
      refine hasSum_of_comp_injective k (φ := fun i : ι => (i, j))
        (fun _ _ h => (Prod.mk.inj h).1) (fun p hp => ?_) ?_
      · have hne : j ≠ p.2 := fun h => hp ⟨p.1, by rw [h]⟩
        rw [if_neg hne, zero_smul]
      · have e3 : ((fun p : ι × κ => (if j = p.2 then a p else 0) • f (e p.1)) ∘
            fun i : ι => (i, j)) = fun i => f.toLinearMap (a (i, j) • e i) := funext fun i => by
          simp
        rw [e3]
        exact h3
    have hs0 : s = 0 := hf ((h4.unique k h2).trans (map_zero f).symm)
    obtain ⟨c0, -, hu⟩ := he.existsUnique_coord (0 : A)
    have e5 := hu (fun i => a (i, j)) ⟨hcol, hs0 ▸ hs'⟩
    have e6 := hu 0 ⟨isZeroConvergent_zero k, by
      have e' : (fun i => (0 : ι → k⟦X⟧) i • e i) = 0 := funext fun i => by simp
      rw [e']
      exact hasSum_zero k⟩
    exact fun i => congrFun (e5.trans e6.symm) i
  have e7 : (fun p : ι × κ => a p • tmul k (e p.1) (e' p.2)) = 0 := funext fun p => by
    rw [key p.2 p.1, zero_smul]
    rfl
  rw [e7] at hs
  exact hs.unique k (hasSum_zero k)

/-- If `A` and `B` have topological bases, `B'` is separated and complete and `g : B → B'` is an
injective algebra map, then `id ⊗̂ g : A ⊗̂ B → A ⊗̂ B'` is injective. -/
theorem completedTensorMap_id_left_injective [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B']
    {e : ι → A} {e' : κ → B} (he : IsTopologicalBasis k e) (he' : IsTopologicalBasis k e')
    {g : B →ₐ[k⟦X⟧] B'} (hg : Function.Injective g) :
    Function.Injective (completedTensorMap k (AlgHom.id k⟦X⟧ A) g) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have h1 : completedTensorMap k g (AlgHom.id k⟦X⟧ A) (completedTensorComm k A B x) = 0 := by
    rw [← completedTensorComm_completedTensorMap, hx, map_zero]
  have h2 : completedTensorComm k A B x = 0 :=
    (injective_iff_map_eq_zero _).1 (completedTensorMap_id_injective k he' he hg) _ h1
  rw [← completedTensorComm_completedTensorComm k x, h2, map_zero]

/-- **Injectivity of completed tensor products of maps** (Habiro–Lê, Proposition 2.3, for
algebras).  If `f : A → A'` and `g : B → B'` are injective maps of topologically free algebras,
then `f ⊗̂ g : A ⊗̂ B → A' ⊗̂ B'` is injective. -/
theorem completedTensorMap_injective (hA : IsTopologicallyFree k A)
    (hB : IsTopologicallyFree k B) (hA' : IsTopologicallyFree k A')
    (hB' : IsTopologicallyFree k B') {f : A →ₐ[k⟦X⟧] A'} {g : B →ₐ[k⟦X⟧] B'}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (completedTensorMap k f g) := by
  obtain ⟨s, hs⟩ := hA
  obtain ⟨t, ht⟩ := hB
  obtain ⟨s', hs'⟩ := hA'
  obtain ⟨t', ht'⟩ := hB'
  have := hs'.isAdicComplete
  have := ht'.isAdicComplete
  have h1 : Function.Injective (completedTensorMap k (AlgHom.id k⟦X⟧ A) g) :=
    completedTensorMap_id_left_injective k hs ht hg
  have h2 : Function.Injective (completedTensorMap k f (AlgHom.id k⟦X⟧ B')) :=
    completedTensorMap_id_injective k hs ht' hf
  have e : ∀ x, completedTensorMap k f g x =
      completedTensorMap k f (AlgHom.id k⟦X⟧ B') (completedTensorMap k (AlgHom.id k⟦X⟧ A) g x) :=
    fun x => (completedTensorMap_completedTensorMap k f (AlgHom.id k⟦X⟧ A)
      (AlgHom.id k⟦X⟧ B') g x).symm
  intro x y hxy
  rw [e x, e y] at hxy
  exact h1 (h2 hxy)

/-- Topological freeness cannot be left out of the injectivity of `f ⊗̂ g`. The ring
`k⟦X⟧[1/X]`, in which `h` is invertible, is not separated; the inclusion `f` of `k⟦X⟧` in it is
injective, but `f ⊗̂ id : k⟦X⟧ ⊗̂ k⟦X⟧ → k⟦X⟧[1/X] ⊗̂ k⟦X⟧` is not: its source is `k⟦X⟧` and its
target is zero. -/
theorem not_injective_completedTensorMap_localizationAway [Nontrivial k] :
    Function.Injective (Algebra.ofId k⟦X⟧ (Localization.Away (X : k⟦X⟧))) ∧
      ¬ Function.Injective (completedTensorMap k
        (Algebra.ofId k⟦X⟧ (Localization.Away (X : k⟦X⟧))) (AlgHom.id k⟦X⟧ k⟦X⟧)) := by
  constructor
  · refine IsLocalization.injective (Localization.Away (X : k⟦X⟧))
      (M := Submonoid.powers (X : k⟦X⟧)) ?_
    rintro _ ⟨n, rfl⟩
    exact pow_mem (mem_nonZeroDivisors_iff_right.2 fun y hy =>
      mul_X_cancel (hy.trans (zero_mul X).symm)) n
  · intro h
    have hunit : IsUnit (algebraMap k⟦X⟧ (Localization.Away (X : k⟦X⟧) ⊗[k⟦X⟧] k⟦X⟧) X) := by
      rw [Algebra.TensorProduct.algebraMap_apply]
      exact (IsLocalization.Away.algebraMap_isUnit (X : k⟦X⟧)).map
        (Algebra.TensorProduct.includeLeft :
          Localization.Away (X : k⟦X⟧) →ₐ[k⟦X⟧] Localization.Away (X : k⟦X⟧) ⊗[k⟦X⟧] k⟦X⟧)
    have := subsingleton_completion_of_isUnit k _ hunit
    have h01 : (0 : completedTensor k k⟦X⟧ k⟦X⟧) = 1 := h (Subsingleton.elim _ _)
    have h2 := (bijective_algebraMap_completedTensor_powerSeries k).1
      ((map_zero _).trans (h01.trans (map_one _).symm))
    exact zero_ne_one h2

end Injective

section Module

variable (k : Type*) [CommRing k] (V : Type*) [AddCommGroup V] [Module k⟦X⟧ V]

/-- The natural map from a module `V` to its completion sends `v` to the family of its classes
modulo the submodules `hⁿ V`. -/
theorem toModuleCompletion_val (v : V) (n : ℕ) :
    (toModuleCompletion k V v : moduleCompletion k V).val n =
      Submodule.Quotient.mk v :=
  rfl

/-- The `n`-th component of an element of the completion lives in `V ⧸ hⁿ V`: it is killed by
`hⁿ`. -/
theorem smul_val_eq_zero (x : moduleCompletion k V) (n : ℕ) :
    ((X ^ n : k⟦X⟧) • x).val n = 0 := by
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  rw [AdicCompletion.val_smul_apply, ← hv, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero]
  exact (mem_span_pow_smul_top (X : k⟦X⟧)).2 ⟨v, rfl⟩

/-- The kernel of the natural map `V → V̂` is the intersection of the submodules `hⁿ V`. -/
theorem toModuleCompletion_eq_zero_iff (v : V) :
    (toModuleCompletion k V v : moduleCompletion k V) = 0 ↔
      ∀ n : ℕ, ∃ y : V, v = (X ^ n : k⟦X⟧) • y := by
  constructor
  · intro h n
    have h0 : (toModuleCompletion k V v).val n = 0 := by
      rw [h]
      rfl
    exact (mem_span_pow_smul_top (X : k⟦X⟧)).1 ((Submodule.Quotient.mk_eq_zero _).1 h0)
  · intro h
    exact AdicCompletion.ext fun n => (Submodule.Quotient.mk_eq_zero _).2
      ((mem_span_pow_smul_top (X : k⟦X⟧)).2 (h n))

/-- A module is separated, that is, the natural map `V → V̂` is injective, exactly when `0` is
the only element divisible by every power of `h`. -/
theorem injective_toModuleCompletion_iff :
    Function.Injective (toModuleCompletion k V) ↔
      ∀ v : V, (∀ n : ℕ, ∃ y : V, v = (X ^ n : k⟦X⟧) • y) → v = 0 :=
  AdicCompletion.of_injective_iff.trans (isHausdorff_span_iff (X : k⟦X⟧))

/-- A module is complete, that is, the natural map `V → V̂` is surjective, exactly when every
series `∑ hⁱ bᵢ` has a limit in `V`. -/
theorem surjective_toModuleCompletion_iff :
    Function.Surjective (toModuleCompletion k V) ↔
      ∀ b : ℕ → V, ∃ L : V, ∀ n : ℕ, ∃ y : V,
        L - ∑ i ∈ Finset.range n, (X ^ i : k⟦X⟧) • b i = (X ^ n : k⟦X⟧) • y :=
  AdicCompletion.of_surjective_iff.trans (isPrecomplete_span_iff (X : k⟦X⟧))

/-- The completion of a module is separated and complete. -/
theorem isAdicComplete_moduleCompletion_self :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (moduleCompletion k V) :=
  inferInstance

/-- The module `V` is dense in its completion: modulo `hⁿ` every element of the completion is
the image of an element of `V`. -/
theorem exists_toModuleCompletion_add_smul (x : moduleCompletion k V) (n : ℕ) :
    ∃ (v : V) (y : moduleCompletion k V),
      x = toModuleCompletion k V v + (X ^ n : k⟦X⟧) • y :=
  exists_eq_toModuleCompletion_add_smul k V x n

/-- The universal property of the completion of a module: a linear map into a separated and
complete module extends uniquely to the completion. -/
theorem existsUnique_linearMap_comp_toModuleCompletion {N : Type*} [AddCommGroup N] [Module k⟦X⟧ N]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) N] (f : V →ₗ[k⟦X⟧] N) :
    ∃! g : moduleCompletion k V →ₗ[k⟦X⟧] N,
      ∀ v : V, g (toModuleCompletion k V v) = f v :=
  ⟨moduleCompletionLift k f, moduleCompletionLift_toModuleCompletion k f,
    fun g hg => moduleCompletionLift_unique k f g hg⟩

/-- A separated and complete module is its own completion. -/
theorem bijective_toModuleCompletion [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) V] :
    Function.Bijective (toModuleCompletion k V) :=
  AdicCompletion.of_bijective (Ideal.span {(X : k⟦X⟧)}) V

/-- The module `k⟦X⟧` is its own completion. -/
theorem bijective_toModuleCompletion_powerSeries :
    Function.Bijective (toModuleCompletion k k⟦X⟧) :=
  AdicCompletion.of_bijective (Ideal.span {(X : k⟦X⟧)}) k⟦X⟧

/-- A module on which `h` acts by zero, such as a `k`-module on which a power series acts
through its constant term, is its own completion. -/
theorem bijective_toModuleCompletion_of_smul_eq_zero (hV : ∀ v : V, (X : k⟦X⟧) • v = 0) :
    Function.Bijective (toModuleCompletion k V) := by
  have hpow : ∀ (n : ℕ) (v : V), (X ^ (n + 1) : k⟦X⟧) • v = 0 := fun n v => by
    rw [pow_succ, mul_smul, hV, smul_zero]
  refine AdicCompletion.of_bijective_iff.2
    { toIsHausdorff := (isHausdorff_span_iff (X : k⟦X⟧)).2 fun v hv => ?_
      toIsPrecomplete := (isPrecomplete_span_iff (X : k⟦X⟧)).2 fun b => ⟨b 0, fun n => ?_⟩ }
  · obtain ⟨y, rfl⟩ := hv 1
    exact hpow 0 y
  · cases n with
    | zero => exact ⟨b 0, by rw [Finset.sum_range_zero, sub_zero, pow_zero, one_smul]⟩
    | succ n =>
      refine ⟨0, ?_⟩
      rw [smul_zero, Finset.sum_range_succ', pow_zero, one_smul,
        Finset.sum_eq_zero fun i _ => hpow i (b (i + 1)), zero_add, sub_self]

/-- When `h` acts surjectively on `V`, for instance invertibly, the completion of `V` is zero,
whatever `V` is. -/
theorem subsingleton_moduleCompletion_of_smul_surjective
    (hV : ∀ v : V, ∃ w : V, v = (X : k⟦X⟧) • w) : Subsingleton (moduleCompletion k V) := by
  have hpow : ∀ (n : ℕ) (v : V), ∃ w : V, v = (X ^ n : k⟦X⟧) • w := fun n => by
    induction n with
    | zero => exact fun v => ⟨v, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      intro v
      obtain ⟨w, rfl⟩ := ih v
      obtain ⟨u, rfl⟩ := hV w
      exact ⟨u, by rw [pow_succ, mul_smul]⟩
  refine ⟨fun x y => AdicCompletion.ext fun n => ?_⟩
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.val n)
  rw [← ha, ← hb, Submodule.Quotient.eq]
  exact (mem_span_pow_smul_top (X : k⟦X⟧)).2 (hpow n (a - b))

variable {V} {W : Type*} [AddCommGroup W] [Module k⟦X⟧ W]

/-- The completion of modules is functorial: the map induced by `f` extends `f`. -/
theorem moduleCompletionMap_toModuleCompletion_eq (f : V →ₗ[k⟦X⟧] W) (v : V) :
    moduleCompletionMap k f (toModuleCompletion k V v) =
      toModuleCompletion k W (f v) :=
  moduleCompletionMap_toModuleCompletion k f v

end Module

section ModuleTensor

variable (k : Type*) [CommRing k] {V W : Type*} [AddCommGroup V] [Module k⟦X⟧ V]
  [AddCommGroup W] [Module k⟦X⟧ W]

/-- The completed tensor product of two modules is separated and complete. -/
theorem isAdicComplete_moduleCompletedTensor :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (moduleCompletedTensor k V W) :=
  inferInstance

/-- The universal property of the completed tensor product of two modules: a bilinear map into
a separated and complete module extends uniquely to a linear map on `V ⊗̂ W`. -/
theorem existsUnique_linearMap_toModuleCompletion_tmul {N : Type*} [AddCommGroup N] [Module k⟦X⟧ N]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) N] (φ : V →ₗ[k⟦X⟧] W →ₗ[k⟦X⟧] N) :
    ∃! g : moduleCompletedTensor k V W →ₗ[k⟦X⟧] N, ∀ (v : V) (w : W),
      g (toModuleCompletion k (V ⊗[k⟦X⟧] W) (v ⊗ₜ[k⟦X⟧] w)) = φ v w :=
  ⟨moduleCompletionLift k (TensorProduct.lift φ), moduleCompletionLift_lift_tmul k φ,
    fun g hg => moduleCompletedTensor_linearMap_ext k fun v w => by
      rw [hg, moduleCompletionLift_lift_tmul]⟩

variable {V' W' : Type*} [AddCommGroup V'] [Module k⟦X⟧ V'] [AddCommGroup W'] [Module k⟦X⟧ W']

/-- Two linear maps `f` and `g` of modules induce a map `f ⊗̂ g` of completed tensor products,
with the value `f v ⊗ g w` on `v ⊗ w`. -/
theorem moduleCompletionMap_map_tmul_eq (f : V →ₗ[k⟦X⟧] V') (g : W →ₗ[k⟦X⟧] W') (v : V)
    (w : W) :
    moduleCompletionMap k (TensorProduct.map f g)
      (toModuleCompletion k (V ⊗[k⟦X⟧] W) (v ⊗ₜ[k⟦X⟧] w)) =
      toModuleCompletion k (V' ⊗[k⟦X⟧] W') (f v ⊗ₜ[k⟦X⟧] g w) :=
  moduleCompletionMap_map_tmul k f g v w

/-- The module `k⟦X⟧` is a unit for the completed tensor product: `k⟦X⟧ ⊗̂ V` is the completion
of `V`, the image of `r ⊗ v` being the image of `r • v`. -/
theorem exists_linearEquiv_moduleCompletedTensor_powerSeries (V : Type*) [AddCommGroup V]
    [Module k⟦X⟧ V] :
    ∃ e : moduleCompletedTensor k k⟦X⟧ V ≃ₗ[k⟦X⟧] moduleCompletion k V, ∀ (r : k⟦X⟧) (v : V),
      e (toModuleCompletion k (k⟦X⟧ ⊗[k⟦X⟧] V) (r ⊗ₜ[k⟦X⟧] v)) =
        toModuleCompletion k V (r • v) :=
  ⟨(AdicCompletion.congr (Ideal.span {(X : k⟦X⟧)}) (TensorProduct.lid k⟦X⟧ V)).restrictScalars
      k⟦X⟧, fun r v => AdicCompletion.map_of (Ideal.span {(X : k⟦X⟧)})
        (TensorProduct.lid k⟦X⟧ V).toLinearMap (r ⊗ₜ[k⟦X⟧] v)⟩

/-- When `h` acts surjectively on the second factor, for instance invertibly, the completed
tensor product `V ⊗̂ W` is zero, whatever `V` is. -/
theorem subsingleton_moduleCompletedTensor_of_smul_surjective
    (hW : ∀ w : W, ∃ w' : W, w = (X : k⟦X⟧) • w') :
    Subsingleton (moduleCompletedTensor k V W) :=
  subsingleton_moduleCompletion_of_smul_surjective k (V ⊗[k⟦X⟧] W) fun z => by
    induction z with
    | zero => exact ⟨0, (smul_zero _).symm⟩
    | tmul v w =>
      obtain ⟨w', rfl⟩ := hW w
      exact ⟨v ⊗ₜ[k⟦X⟧] w', TensorProduct.tmul_smul _ _ _⟩
    | add a b ha hb =>
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      exact ⟨a' + b', (smul_add _ _ _).symm⟩

end ModuleTensor

section FreeModule

variable (k : Type*) [CommRing k] (ι : Type*)

/-- The source's example of a topologically free module: the completion of the free module
`ι →₀ k⟦X⟧` on a set `ι`, the module `A ⊗ k⟦X⟧` for the free `k`-module `A` on `ι`, has the
images of the basis vectors as a topological basis. -/
theorem isTopologicalBasis_toModuleCompletion_single :
    IsTopologicalBasis k fun i : ι =>
      toModuleCompletion k (ι →₀ k⟦X⟧) (Finsupp.single i 1) := by
  classical
  refine isTopologicalBasis_of_span_of_eq_zero _ inferInstance (fun x => ?_) fun a _ hsum => ?_
  · obtain ⟨f, y, rfl⟩ := exists_eq_toModuleCompletion_add_smul k _ x 1
    refine ⟨f.mapRange constantCoeff (map_zero _), y + f.sum fun i r =>
      (PowerSeries.mk fun p => coeff (p + 1) r) •
        toModuleCompletion k (ι →₀ k⟦X⟧) (Finsupp.single i 1), ?_⟩
    have hf : toModuleCompletion k (ι →₀ k⟦X⟧) f = f.sum fun i r =>
        r • toModuleCompletion k (ι →₀ k⟦X⟧) (Finsupp.single i 1) := by
      conv_lhs => rw [← Finsupp.sum_single f]
      rw [map_finsuppSum]
      exact Finsupp.sum_congr fun i _ => by rw [← map_smul, Finsupp.smul_single_one]
    rw [hf, Finsupp.sum_mapRange_index (fun i => by rw [map_zero, zero_smul]), pow_one, smul_add,
      Finsupp.smul_sum, add_left_comm, ← Finsupp.sum_add, add_comm]
    refine congrArg _ (Finsupp.sum_congr fun i _ => ?_)
    rw [smul_smul, ← add_smul, add_comm, ← eq_X_mul_shift_add_const]
  · funext j
    refine eq_zero_of_forall_exists_eq_X_pow_smul fun n => ?_
    obtain ⟨F, hF⟩ := hsum n
    obtain ⟨y, hy⟩ := hF (insert j F) (Finset.subset_insert j F)
    have h1 := congrArg (moduleCompletionLift k (Finsupp.lapply j : (ι →₀ k⟦X⟧) →ₗ[k⟦X⟧] k⟦X⟧)) hy
    rw [zero_sub, map_neg, map_sum, map_smul] at h1
    have h2 : ∑ i ∈ insert j F, moduleCompletionLift k
        (Finsupp.lapply j : (ι →₀ k⟦X⟧) →ₗ[k⟦X⟧] k⟦X⟧)
          (a i • toModuleCompletion k (ι →₀ k⟦X⟧) (Finsupp.single i 1)) = a j := by
      rw [Finset.sum_eq_single j]
      · rw [map_smul, moduleCompletionLift_toModuleCompletion, Finsupp.lapply_apply,
          Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · intro i _ hij
        rw [map_smul, moduleCompletionLift_toModuleCompletion, Finsupp.lapply_apply,
          Finsupp.single_apply, if_neg hij, smul_zero]
      · intro hj
        exact absurd (Finset.mem_insert_self j F) hj
    rw [h2] at h1
    exact ⟨-moduleCompletionLift k (Finsupp.lapply j : (ι →₀ k⟦X⟧) →ₗ[k⟦X⟧] k⟦X⟧) y, by
      rw [smul_neg, ← h1, neg_neg]⟩

/-- The completion of the free module on `ι` is topologically free. -/
theorem isTopologicallyFree_moduleCompletion_finsupp :
    IsTopologicallyFree k (moduleCompletion k (ι →₀ k⟦X⟧)) :=
  isTopologicallyFree_of_isTopologicalBasis k (isTopologicalBasis_toModuleCompletion_single k ι)

/-- The completion of the free module on `ι` is the module of the `0`-convergent families of
power series indexed by `ι`, the image of the basis vector of `i` being the family `δ_i`. -/
theorem exists_linearEquiv_moduleCompletion_finsupp [DecidableEq ι] :
    ∃ f : zeroConvergentSubmodule k ι k⟦X⟧ ≃ₗ[k⟦X⟧] moduleCompletion k (ι →₀ k⟦X⟧),
      ∀ i, f (delta k ι i) = toModuleCompletion k (ι →₀ k⟦X⟧) (Finsupp.single i 1) :=
  (isTopologicalBasis_toModuleCompletion_single k ι).exists_linearEquiv k

variable {ι}

/-- The module `A⟦h⟧` of the source, the completion of `A ⊗ k⟦X⟧`, for a free `k`-module `A`
with basis `b`: the images of the elements `1 ⊗ b i` form a topological basis, so that `A⟦h⟧`
is topologically free. -/
theorem isTopologicalBasis_toModuleCompletion_one_tmul {A : Type*} [AddCommGroup A]
    [Module k A] (b : Module.Basis ι k A) :
    IsTopologicalBasis k fun i : ι =>
      toModuleCompletion k (k⟦X⟧ ⊗[k] A) ((1 : k⟦X⟧) ⊗ₜ[k] b i) := by
  have h := (isTopologicalBasis_toModuleCompletion_single k ι).map_equiv k
    ((AdicCompletion.congr (Ideal.span {(X : k⟦X⟧)})
      (Algebra.TensorProduct.basis k⟦X⟧ b).repr.symm).restrictScalars k⟦X⟧)
  have e : (fun i : ι => toModuleCompletion k (k⟦X⟧ ⊗[k] A) ((1 : k⟦X⟧) ⊗ₜ[k] b i)) =
      fun i : ι => ((AdicCompletion.congr (Ideal.span {(X : k⟦X⟧)})
        (Algebra.TensorProduct.basis k⟦X⟧ b).repr.symm).restrictScalars k⟦X⟧)
          (toModuleCompletion k (ι →₀ k⟦X⟧) (Finsupp.single i 1)) := by
    funext i
    rw [← Algebra.TensorProduct.basis_apply, ← Module.Basis.repr_symm_single_one]
    exact (AdicCompletion.map_of (Ideal.span {(X : k⟦X⟧)})
      (Algebra.TensorProduct.basis k⟦X⟧ b).repr.symm.toLinearMap (Finsupp.single i 1)).symm
  rw [e]
  exact h

end FreeModule

section ModuleOfAlgebra

variable (k : Type*) [CommRing k] (S : Type*) [Ring S] [Algebra k⟦X⟧ S]

/-- The completion of an algebra is, as a module, the completion of its underlying module: the
identification matches the natural maps from `S`. -/
theorem completionEquivAdicCompletion_toCompletion_eq (s : S) :
    (completionEquivAdicCompletion k S (toCompletion k S s) : moduleCompletion k S) =
      toModuleCompletion k S s :=
  completionEquivAdicCompletion_toCompletion k S s

/-- The identification of the completion of an algebra with the completion of its underlying
module matches the components: the class of `x` modulo `hⁿ S` is the same on both sides. -/
theorem eval_completionEquivAdicCompletion_eq (x : completion k S) (n : ℕ) :
    AdicCompletion.eval (Ideal.span {(X : k⟦X⟧)}) S n
        (completionEquivAdicCompletion k S x : moduleCompletion k S) =
      quotientEquiv k S n (x.1 n) :=
  eval_completionEquivAdicCompletion k S x n

/-- The module `k⟦X⟧[T]` of polynomials is separated but not complete, also as a module: the
natural map to its completion is not surjective. -/
theorem not_surjective_toModuleCompletion_polynomial [Nontrivial k] :
    ¬ Function.Surjective (toModuleCompletion k (Polynomial k⟦X⟧)) := by
  intro hsurj
  refine not_surjective_toCompletion_polynomial k fun x => ?_
  obtain ⟨p, hp⟩ := hsurj (completionEquivAdicCompletion k (Polynomial k⟦X⟧) x)
  exact ⟨p, (completionEquivAdicCompletion k (Polynomial k⟦X⟧)).injective
    ((completionEquivAdicCompletion_toCompletion k _ p).trans hp)⟩

variable {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k⟦X⟧ B]

/-- The completed tensor product of two algebras is, as a module, the completed tensor product
of their underlying modules: the identification sends `a ⊗̂ b` to the image of `a ⊗ b`. -/
theorem completionEquivAdicCompletion_tmul_eq (a : A) (b : B) :
    (completionEquivAdicCompletion k (A ⊗[k⟦X⟧] B) (tmul k a b) : moduleCompletedTensor k A B) =
      toModuleCompletion k (A ⊗[k⟦X⟧] B) (a ⊗ₜ[k⟦X⟧] b) :=
  completionEquivAdicCompletion_tmul k a b

end ModuleOfAlgebra

section ModuleAction

variable (k : Type*) [CommRing k] {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B]
  [Algebra k⟦X⟧ B] (V W : Type*) [AddCommGroup V] [Module k⟦X⟧ V] [Module A V]
  [IsScalarTower k⟦X⟧ A V] [AddCommGroup W] [Module k⟦X⟧ W] [Module B W]
  [IsScalarTower k⟦X⟧ B W]

/-- The completed tensor product `A ⊗̂ B` of two algebras acts on the completed tensor product
`V ⊗̂ W` of an `A`-module and a `B`-module: there is exactly one map of algebras from `A ⊗̂ B`
to the endomorphisms of `V ⊗̂ W` with `(a ⊗̂ b) (v ⊗̂ w) = a v ⊗̂ b w`. -/
theorem existsUnique_algHom_completedTensor_end :
    ∃! ρ : completedTensor k A B →ₐ[k⟦X⟧] Module.End k⟦X⟧ (moduleCompletedTensor k V W),
      ∀ (a : A) (b : B) (v : V) (w : W),
        ρ (tmul k a b) (toModuleCompletion k (V ⊗[k⟦X⟧] W) (v ⊗ₜ[k⟦X⟧] w)) =
          toModuleCompletion k (V ⊗[k⟦X⟧] W) ((a • v) ⊗ₜ[k⟦X⟧] (b • w)) :=
  ⟨completedTensorAction k V W, completedTensorAction_tmul_tmul k V W,
    fun ρ hρ => completedTensorAction_unique k V W ρ hρ⟩

/-- On the algebras themselves the action is the product of `A ⊗̂ B`: under the identification
of `A ⊗̂ B` with the completed tensor product of the underlying modules, `z` acts on the image
of `y` with the image of `z * y` as value. -/
theorem completedTensorAction_completionEquivAdicCompletion (z y : completedTensor k A B) :
    completedTensorAction k A B z (completionEquivAdicCompletion k (A ⊗[k⟦X⟧] B) y) =
      completionEquivAdicCompletion k (A ⊗[k⟦X⟧] B) (z * y) := by
  have e : ((completionEquivAdicCompletion k (A ⊗[k⟦X⟧] B)).conjAlgEquiv k⟦X⟧ :
        Module.End k⟦X⟧ (completedTensor k A B) →ₐ[k⟦X⟧]
          Module.End k⟦X⟧ (moduleCompletedTensor k A B)).comp
      (Algebra.lmul k⟦X⟧ (completedTensor k A B)) = completedTensorAction k A B :=
    completedTensorAction_unique k A B _ fun a b a' b' => by
      change completionEquivAdicCompletion k (A ⊗[k⟦X⟧] B)
          (tmul k a b * (completionEquivAdicCompletion k (A ⊗[k⟦X⟧] B)).symm
            (toModuleCompletion k (A ⊗[k⟦X⟧] B) (a' ⊗ₜ[k⟦X⟧] b'))) = _
      rw [← completionEquivAdicCompletion_tmul k a' b', LinearEquiv.symm_apply_apply,
        tmul_mul_tmul, completionEquivAdicCompletion_tmul, smul_eq_mul, smul_eq_mul]
  rw [← e]
  change completionEquivAdicCompletion k (A ⊗[k⟦X⟧] B)
      (z * (completionEquivAdicCompletion k (A ⊗[k⟦X⟧] B)).symm
        (completionEquivAdicCompletion k (A ⊗[k⟦X⟧] B) y)) = _
  rw [LinearEquiv.symm_apply_apply]

end ModuleAction

section ModuleOfCoproduct

variable (k : Type*) [CommRing k] {H : Type*} [Ring H] [Algebra k⟦X⟧ H] (V W : Type*)
  [AddCommGroup V] [Module k⟦X⟧ V] [Module H V] [IsScalarTower k⟦X⟧ H V] [AddCommGroup W]
  [Module k⟦X⟧ W] [Module H W] [IsScalarTower k⟦X⟧ H W]

/-- Through a coproduct `Δ : H → H ⊗̂ H` the completed tensor product of two `H`-modules is an
`H`-module. An element with `Δ x = x ⊗̂ 1 + 1 ⊗̂ x` acts on it by the Leibniz rule. -/
theorem completedTensorAction_comul_of_primitive (Δ : H →ₐ[k⟦X⟧] completedTensor k H H) {x : H}
    (hx : Δ x = tmul k x 1 + tmul k 1 x) (v : V) (w : W) :
    (completedTensorAction k V W).comp Δ x
        (toModuleCompletion k (V ⊗[k⟦X⟧] W) (v ⊗ₜ[k⟦X⟧] w)) =
      toModuleCompletion k (V ⊗[k⟦X⟧] W) ((x • v) ⊗ₜ[k⟦X⟧] w + v ⊗ₜ[k⟦X⟧] (x • w)) := by
  rw [AlgHom.comp_apply, hx, map_add, LinearMap.add_apply, completedTensorAction_tmul_tmul,
    completedTensorAction_tmul_tmul, one_smul, one_smul, map_add]

/-- An element with `Δ g = g ⊗̂ g` acts on the completed tensor product of two `H`-modules
diagonally. -/
theorem completedTensorAction_comul_of_groupLike (Δ : H →ₐ[k⟦X⟧] completedTensor k H H) {g : H}
    (hg : Δ g = tmul k g g) (v : V) (w : W) :
    (completedTensorAction k V W).comp Δ g
        (toModuleCompletion k (V ⊗[k⟦X⟧] W) (v ⊗ₜ[k⟦X⟧] w)) =
      toModuleCompletion k (V ⊗[k⟦X⟧] W) ((g • v) ⊗ₜ[k⟦X⟧] (g • w)) := by
  rw [AlgHom.comp_apply, hg, completedTensorAction_tmul_tmul]

end ModuleOfCoproduct

section MapOfModules

variable (k : Type*) [CommRing k] {A B A' B' : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B]
  [Algebra k⟦X⟧ B] [Ring A'] [Algebra k⟦X⟧ A'] [Ring B'] [Algebra k⟦X⟧ B']

/-- The map of completions induced by an algebra map `f` is the completion of the linear map
`f`: under the identification of the completion of an algebra with the completion of its
underlying module, it is Mathlib's map of adic completions induced by the underlying linear map
of `f`. -/
theorem completionEquivAdicCompletion_completionMap (f : A →ₐ[k⟦X⟧] A') (x : completion k A) :
    (completionEquivAdicCompletion k A' (completionMap k f x) : moduleCompletion k A') =
      AdicCompletion.map (Ideal.span {(X : k⟦X⟧)}) f.toLinearMap
        (completionEquivAdicCompletion k A x) := by
  have e : ((completionEquivAdicCompletion k A').toLinearMap ∘ₗ (completionMap k f).toLinearMap :
        completion k A →ₗ[k⟦X⟧] _) =
      moduleCompletionMap k f.toLinearMap ∘ₗ (completionEquivAdicCompletion k A).toLinearMap :=
    completion_linearMap_ext k fun s => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        AlgHom.toLinearMap_apply, completionMap_toCompletion,
        completionEquivAdicCompletion_toCompletion, completionEquivAdicCompletion_toCompletion]
      exact (moduleCompletionMap_toModuleCompletion k f.toLinearMap s).symm
  exact LinearMap.congr_fun e x

/-- The value of `f ⊗̂ g` on a convergent sum of tensors: if `x` is the sum of the family
`a i ⊗̂ b i`, then `(f ⊗̂ g) x` is the sum of the family `f (a i) ⊗̂ g (b i)`. -/
theorem hasSum_completedTensorMap_tmul {ι : Type*} (f : A →ₐ[k⟦X⟧] A') (g : B →ₐ[k⟦X⟧] B')
    {a : ι → A} {b : ι → B} {x : completedTensor k A B}
    (hx : HasSum k (fun i => tmul k (a i) (b i)) x) :
    HasSum k (fun i => tmul k (f (a i)) (g (b i))) (completedTensorMap k f g x) := by
  have h := hx.map k (completedTensorMap k f g).toLinearMap
  simpa only [AlgHom.toLinearMap_apply, completedTensorMap_tmul] using h

/-- `f ⊗̂ g` is the completion of the linear map `f ⊗ g`: under the identification of the
completed tensor product of two algebras with the completed tensor product of their underlying
modules, it is Mathlib's map of adic completions induced by the tensor product of the
underlying linear maps of `f` and `g`. -/
theorem completionEquivAdicCompletion_completedTensorMap (f : A →ₐ[k⟦X⟧] A')
    (g : B →ₐ[k⟦X⟧] B') (x : completedTensor k A B) :
    (completionEquivAdicCompletion k (A' ⊗[k⟦X⟧] B') (completedTensorMap k f g x) :
        moduleCompletedTensor k A' B') =
      AdicCompletion.map (Ideal.span {(X : k⟦X⟧)})
        (TensorProduct.map f.toLinearMap g.toLinearMap)
        (completionEquivAdicCompletion k (A ⊗[k⟦X⟧] B) x) := by
  have e : ((completionEquivAdicCompletion k (A' ⊗[k⟦X⟧] B')).toLinearMap ∘ₗ
        (completedTensorMap k f g).toLinearMap : completedTensor k A B →ₗ[k⟦X⟧] _) =
      moduleCompletionMap k (TensorProduct.map f.toLinearMap g.toLinearMap) ∘ₗ
        (completionEquivAdicCompletion k (A ⊗[k⟦X⟧] B)).toLinearMap :=
    completion_linearMap_ext k fun s => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        AlgHom.toLinearMap_apply, completedTensorMap_toCompletion,
        completionEquivAdicCompletion_toCompletion, completionEquivAdicCompletion_toCompletion]
      exact (moduleCompletionMap_toModuleCompletion k
        (TensorProduct.map f.toLinearMap g.toLinearMap) s).symm
  exact LinearMap.congr_fun e x

/-- The map of completions induced by a surjective algebra map is surjective: every element of
the completion of the target, and not only the image of an element of the target, is a value. -/
theorem completionMap_surjective {f : A →ₐ[k⟦X⟧] A'} (hf : Function.Surjective f) :
    Function.Surjective (completionMap k f) := fun y => by
  obtain ⟨x, hx⟩ := AdicCompletion.map_surjective (Ideal.span {(X : k⟦X⟧)})
    (f := f.toLinearMap) hf (completionEquivAdicCompletion k A' y)
  refine ⟨(completionEquivAdicCompletion k A).symm x,
    (completionEquivAdicCompletion k A').injective ?_⟩
  rw [completionEquivAdicCompletion_completionMap, LinearEquiv.apply_symm_apply, hx]

/-- `f ⊗̂ g` is surjective when `f` and `g` are. In particular its values are not confined to
the image of `A' ⊗ B'`: for `f` and `g` the identity maps of algebras whose tensor product is
not complete, the sums of series that are no tensors are values too. -/
theorem completedTensorMap_surjective {f : A →ₐ[k⟦X⟧] A'} {g : B →ₐ[k⟦X⟧] B'}
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (completedTensorMap k f g) :=
  completionMap_surjective k (f := Algebra.TensorProduct.map f g)
    (TensorProduct.map_surjective hf hg)

/-- The image of `f ⊗̂ g` consists of the values of `f ⊗̂ g`. -/
theorem mem_completedTensorRange_iff (f : A →ₐ[k⟦X⟧] A') (g : B →ₐ[k⟦X⟧] B')
    (y : completedTensor k A' B') :
    y ∈ completedTensorRange k f g ↔ ∃ x : completedTensor k A B, completedTensorMap k f g x = y :=
  Iff.rfl

/-- The image of `f ⊗̂ g` is all of `A' ⊗̂ B'` when `f` and `g` are surjective: it contains the
sums of the convergent series of tensors, and not only the image of `A' ⊗ B'`. -/
theorem completedTensorRange_eq_top {f : A →ₐ[k⟦X⟧] A'} {g : B →ₐ[k⟦X⟧] B'}
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    completedTensorRange k f g = ⊤ :=
  (AlgHom.range_eq_top _).2 (completedTensorMap_surjective k hf hg)

end MapOfModules

section CounitLaw

variable (k : Type*) [CommRing k] {H : Type*} [Ring H] [Algebra k⟦X⟧ H]

/-- The counit law on the left for an element with `Δ x = x ⊗̂ 1 + 1 ⊗̂ x` and `ε x = 0`:
`(ε ⊗̂ id) (Δ x) = 1 ⊗̂ x`. -/
theorem completedTensorMap_counit_id_comul_of_primitive (Δ : H →ₐ[k⟦X⟧] completedTensor k H H)
    (ε : H →ₐ[k⟦X⟧] k⟦X⟧) {x : H} (hx : Δ x = tmul k x 1 + tmul k 1 x) (hε : ε x = 0) :
    completedTensorMap k ε (AlgHom.id k⟦X⟧ H) (Δ x) = tmul k (1 : k⟦X⟧) x := by
  rw [hx, map_add, completedTensorMap_tmul, completedTensorMap_tmul, hε, map_one, map_one,
    zero_tmul, zero_add, AlgHom.id_apply]

/-- The counit law on the right for an element with `Δ x = x ⊗̂ 1 + 1 ⊗̂ x` and `ε x = 0`:
`(id ⊗̂ ε) (Δ x) = x ⊗̂ 1`. -/
theorem completedTensorMap_id_counit_comul_of_primitive (Δ : H →ₐ[k⟦X⟧] completedTensor k H H)
    (ε : H →ₐ[k⟦X⟧] k⟦X⟧) {x : H} (hx : Δ x = tmul k x 1 + tmul k 1 x) (hε : ε x = 0) :
    completedTensorMap k (AlgHom.id k⟦X⟧ H) ε (Δ x) = tmul k x (1 : k⟦X⟧) := by
  rw [hx, map_add, completedTensorMap_tmul, completedTensorMap_tmul, hε, map_one, map_one,
    tmul_zero, add_zero, AlgHom.id_apply]

/-- The counit law on the polynomial algebra `k⟦X⟧[T]` with the coproduct given by
`Δ T = T ⊗̂ 1 + 1 ⊗̂ T` and the counit given by `ε T = 0`: the value of `(ε ⊗̂ id) Δ` at `T`
is `1 ⊗̂ T`. -/
theorem completedTensorMap_aeval_zero_id_aeval_polynomial_X :
    completedTensorMap k (Polynomial.aeval (0 : k⟦X⟧)) (AlgHom.id k⟦X⟧ (Polynomial k⟦X⟧))
        (Polynomial.aeval (tmul k (Polynomial.X : Polynomial k⟦X⟧) (1 : Polynomial k⟦X⟧) +
          tmul k (1 : Polynomial k⟦X⟧) (Polynomial.X : Polynomial k⟦X⟧))
          (Polynomial.X : Polynomial k⟦X⟧)) =
      tmul k (1 : k⟦X⟧) (Polynomial.X : Polynomial k⟦X⟧) :=
  completedTensorMap_counit_id_comul_of_primitive k _ _ (Polynomial.aeval_X _)
    (Polynomial.aeval_X _)

/-- The counit law inside the completed tensor square of the polynomial algebra `k⟦X⟧[T]`, with
`Δ T = T ⊗̂ 1 + 1 ⊗̂ T`: for the endomorphism `e` given by `e T = 0`, the counit followed by
the unit, the value of `(e ⊗̂ id) Δ` at `T` is `1 ⊗̂ T`. -/
theorem completedTensorMap_aeval_zero_polynomial_id_aeval_polynomial_X :
    completedTensorMap k (Polynomial.aeval (0 : Polynomial k⟦X⟧))
        (AlgHom.id k⟦X⟧ (Polynomial k⟦X⟧))
        (Polynomial.aeval (tmul k (Polynomial.X : Polynomial k⟦X⟧) (1 : Polynomial k⟦X⟧) +
          tmul k (1 : Polynomial k⟦X⟧) (Polynomial.X : Polynomial k⟦X⟧))
          (Polynomial.X : Polynomial k⟦X⟧)) =
      tmul k (1 : Polynomial k⟦X⟧) (Polynomial.X : Polynomial k⟦X⟧) := by
  rw [Polynomial.aeval_X, map_add, completedTensorMap_tmul, completedTensorMap_tmul,
    Polynomial.aeval_X, map_one, map_one, zero_tmul, zero_add, AlgHom.id_apply]

/-- The counit law on the other factor, inside the completed tensor square of the polynomial
algebra `k⟦X⟧[T]` with `Δ T = T ⊗̂ 1 + 1 ⊗̂ T`: for the endomorphism `e` given by `e T = 0`,
the value of `(id ⊗̂ e) Δ` at `T` is `T ⊗̂ 1`. -/
theorem completedTensorMap_id_aeval_zero_polynomial_aeval_polynomial_X :
    completedTensorMap k (AlgHom.id k⟦X⟧ (Polynomial k⟦X⟧))
        (Polynomial.aeval (0 : Polynomial k⟦X⟧))
        (Polynomial.aeval (tmul k (Polynomial.X : Polynomial k⟦X⟧) (1 : Polynomial k⟦X⟧) +
          tmul k (1 : Polynomial k⟦X⟧) (Polynomial.X : Polynomial k⟦X⟧))
          (Polynomial.X : Polynomial k⟦X⟧)) =
      tmul k (Polynomial.X : Polynomial k⟦X⟧) (1 : Polynomial k⟦X⟧) := by
  rw [Polynomial.aeval_X, map_add, completedTensorMap_tmul, completedTensorMap_tmul,
    Polynomial.aeval_X, map_one, map_one, tmul_zero, add_zero, AlgHom.id_apply]

end CounitLaw

section Field

variable (K : Type*) [Field K] {A B A' B' : Type*} [Ring A] [Algebra K⟦X⟧ A] [Ring B]
  [Algebra K⟦X⟧ B] [Ring A'] [Algebra K⟦X⟧ A'] [Ring B'] [Algebra K⟦X⟧ B']

/-- Over a field `K`, the tensor product `A ⊗ B` of two topologically free `K⟦X⟧`-algebras is
separated: it embeds in the completed tensor product `A ⊗̂ B`. -/
theorem toCompletion_tensor_injective (hA : IsTopologicallyFree K A)
    (hB : IsTopologicallyFree K B) : Function.Injective (toCompletion K (A ⊗[K⟦X⟧] B)) := by
  obtain ⟨s, hs⟩ := hA
  obtain ⟨t, ht⟩ := hB
  exact toCompletion_tensor_injective_of_isTopologicalBasis K hs ht

/-- **Injectivity of tensor products of maps** (Habiro–Lê, Proposition 2.3, for algebras over
a field `K`).  If `f : A → A'` and `g : B → B'` are injective maps of topologically free
`K⟦X⟧`-algebras, then both the map `f ⊗ g : A ⊗ B → A' ⊗ B'` of tensor products and the map
`f ⊗̂ g : A ⊗̂ B → A' ⊗̂ B'` of completed tensor products are injective. The first follows
from the second, of which it is the restriction to `A ⊗ B`, a part of `A ⊗̂ B`. -/
theorem injective_map_and_injective_completedTensorMap (hA : IsTopologicallyFree K A)
    (hB : IsTopologicallyFree K B) (hA' : IsTopologicallyFree K A')
    (hB' : IsTopologicallyFree K B') {f : A →ₐ[K⟦X⟧] A'} {g : B →ₐ[K⟦X⟧] B'}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (Algebra.TensorProduct.map f g) ∧
      Function.Injective (completedTensorMap K f g) := by
  have h := completedTensorMap_injective K hA hB hA' hB' hf hg
  refine ⟨fun x y hxy => toCompletion_tensor_injective K hA hB (h ?_), h⟩
  rw [completedTensorMap_toCompletion, completedTensorMap_toCompletion, hxy]

end Field

end Hadic
