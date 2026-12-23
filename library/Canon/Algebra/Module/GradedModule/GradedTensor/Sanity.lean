import Canon.Algebra.Module.GradedModule.GradedTensor
import Canon.Algebra.Module.GradedModule.TensorHom
import Mathlib.Data.DFinsupp.Encodable
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Tests for the tensor product and the graded Hom of graded modules

* A linear map out of `(A ⊗ B)_n` is the same as a family of bilinear maps on the
  `A_i × B_j` with `i + j = n`.
* Values: for a module `M` placed in degree `d` and a module `N` placed in degree `e`, the
  tensor product is `M ⊗ N` in degree `d + e` and zero in the other degrees; the graded Hom is
  `Hom(M, N)` in degree `e - d` and zero in the other degrees. For `R` in degree `0`:
  `(R ⊗ B)_n ≅ B_n` and `Hom^n(R, B) ≅ B_n`.
* For degrees in any commutative group, a graded module in the single degree `i` gives
  `(A ⊗ B)_n ≅ A_i ⊗ B_{n - i}`.
* The tensor product is a direct sum and the graded Hom is a product: for the graded module with
  the field of two elements in every degree, the pieces of the first are countable and those of
  the second are not. For the graded module with `R` in every degree, the identities form an
  element of `Hom^0` that is non-zero in every degree.
* `Hom(A ⊗ B, C) ≅ Hom(A, Hom(B, C))` in each degree.
* Over the integers as index, the tensor product is `GradedModule.Tensor`, which takes any index
  monoid, and the graded Hom is the product of the modules of linear maps `A_i → B_l` over the
  pairs `(i, l)` with `i + n = l`.
-/

namespace GradedModule.GradedTensorSanity

open scoped TensorProduct DirectSum

/-- The module `M` placed in degree `d`: the graded module whose piece of degree `k` is the
module of functions to `M` on the proofs of `k = d`; it is `M` for `k = d` and zero otherwise.
At `d = 0` this is a module without grading, seen as a graded module. -/
abbrev inDegree (d : ℤ) (M : Type*) (k : ℤ) : Type _ :=
  PLift (k = d) → M

/-- In its degree, a module placed in degree `d` is the module itself, by evaluation at the proof
of `d = d`. -/
def inDegreeEquiv (d : ℤ) (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    inDegree d M d ≃ₗ[R] M :=
  letI : Unique (PLift (d = d)) := ⟨⟨⟨rfl⟩⟩, fun _ => rfl⟩
  LinearEquiv.funUnique _ R M

/-- Off its degree, a module placed in degree `d` is zero. -/
theorem subsingleton_inDegree {d k : ℤ} (h : k ≠ d) (M : Type*) :
    Subsingleton (inDegree d M k) :=
  have : IsEmpty (PLift (k = d)) := ⟨fun p => h p.down⟩
  inferInstance

section General

variable (R : Type*) [CommRing R] (A B C : ℤ → Type*) [∀ i, AddCommGroup (A i)]
  [∀ i, Module R (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]
  [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]

/-! ### The tensor product -/

/-- The universal property: a family of bilinear maps on the `A_i × B_j` with `i + j = n` is
induced by exactly one linear map on `(A ⊗ B)_n`. -/
theorem existsUnique_linearMap_lof_tmul {M : Type*} [AddCommGroup M] [Module R M] (n : ℤ)
    (φ : ∀ i j : ℤ, i + j = n → A i →ₗ[R] B j →ₗ[R] M) :
    ∃! f : GradedTensor R A B n →ₗ[R] M, ∀ (i j : ℤ) (h : i + j = n) (a : A i) (b : B j),
      f (DirectSum.lof R _ (fun p : {p : ℤ × ℤ // p.1 + p.2 = n} => A p.1.1 ⊗[R] B p.1.2)
        ⟨(i, j), h⟩ (a ⊗ₜ b)) = φ i j h a b := by
  refine ⟨DirectSum.toModule R _ _ fun p => TensorProduct.lift (φ p.1.1 p.1.2 p.2), ?_, ?_⟩
  · intro i j h a b
    simp
  · intro g hg
    refine DirectSum.linearMap_ext R fun p => TensorProduct.ext' fun a b => ?_
    obtain ⟨⟨i, j⟩, h⟩ := p
    simpa using hg i j h a b

/-- If `A` lives in the single degree `i`, then `(A ⊗ B)_n ≅ A_i ⊗ B_j` for `i + j = n`. -/
theorem nonempty_gradedTensor_equiv_of_concentrated {i j n : ℤ} (h : i + j = n)
    (hA : ∀ k, k ≠ i → Subsingleton (A k)) :
    Nonempty (GradedTensor R A B n ≃ₗ[R] A i ⊗[R] B j) := by
  subst h
  let S : {p : ℤ × ℤ // p.1 + p.2 = i + j} → Type _ := fun p => A p.1.1 ⊗[R] B p.1.2
  let p₀ : {p : ℤ × ℤ // p.1 + p.2 = i + j} := ⟨(i, j), rfl⟩
  have key : ∀ (p : {p : ℤ × ℤ // p.1 + p.2 = i + j}) (t : S p),
      DirectSum.lof R _ S p₀ (DirectSum.component R _ S p₀ (DirectSum.lof R _ S p t)) =
        DirectSum.lof R _ S p t := by
    intro p t
    by_cases hp : p = p₀
    · subst hp
      rw [DirectSum.component.lof_self]
    · have hk : p.1.1 ≠ i := by
        intro hk
        apply hp
        obtain ⟨⟨k, l⟩, hkl⟩ := p
        simp only at hk hkl
        subst hk
        have hl : l = j := by omega
        subst hl
        rfl
      have := hA p.1.1 hk
      rw [Subsingleton.elim t 0, map_zero, map_zero, map_zero]
  refine ⟨LinearEquiv.ofLinearMap (DirectSum.component R _ S p₀) (DirectSum.lof R _ S p₀)
    ?_ ?_⟩
  · ext t
    simp
  · exact DirectSum.linearMap_ext R fun p => LinearMap.ext fun t => key p t

/-- A computed value: `M` in degree `d` tensor `N` in degree `e` is `M ⊗ N` in degree
`d + e`. -/
theorem nonempty_gradedTensor_inDegree_equiv (d e : ℤ) (M N : Type*) [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] :
    Nonempty (GradedTensor R (inDegree d M) (inDegree e N) (d + e) ≃ₗ[R] M ⊗[R] N) := by
  obtain ⟨f⟩ := nonempty_gradedTensor_equiv_of_concentrated R (inDegree d M) (inDegree e N)
    (rfl : d + e = d + e) fun k hk => subsingleton_inDegree hk M
  exact ⟨f.trans (TensorProduct.congr (inDegreeEquiv d R M) (inDegreeEquiv e R N))⟩

/-- A computed value: `M` in degree `d` tensor `N` in degree `e` is zero in every degree other
than `d + e`. In particular the piece of degree `n` of `A ⊗ B` is not `A_n ⊗ B_n`. -/
theorem subsingleton_gradedTensor_inDegree {d e n : ℤ} (h : n ≠ d + e) (M N : Type*)
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    Subsingleton (GradedTensor R (inDegree d M) (inDegree e N) n) := by
  have : ∀ p : {p : ℤ × ℤ // p.1 + p.2 = n},
      Subsingleton (inDegree d M p.1.1 ⊗[R] inDegree e N p.1.2) := by
    intro p
    by_cases hk : p.1.1 = d
    · have hl : p.1.2 ≠ e := fun hl => h (by rw [← p.2, hk, hl])
      have := subsingleton_inDegree hl N
      infer_instance
    · have := subsingleton_inDegree hk M
      infer_instance
  infer_instance

/-- The ring `R` in degree `0` is a unit for the tensor product: `(R ⊗ B)_n ≅ B_n`. -/
theorem nonempty_gradedTensor_inDegree_zero_equiv (n : ℤ) :
    Nonempty (GradedTensor R (inDegree 0 R) B n ≃ₗ[R] B n) := by
  obtain ⟨f⟩ := nonempty_gradedTensor_equiv_of_concentrated R (inDegree 0 R) B (zero_add n)
    fun k hk => subsingleton_inDegree hk R
  exact ⟨f.trans ((TensorProduct.congr (inDegreeEquiv 0 R R)
    (LinearEquiv.refl R (B n))).trans (TensorProduct.lid R (B n)))⟩

/-- The tensor product is a direct sum, not a product: for the graded module with the field of
two elements in every degree, the pieces of the tensor square are countable. -/
theorem countable_gradedTensor_zmod_two (n : ℤ) :
    Countable (GradedTensor (ZMod 2) (fun _ => ZMod 2) (fun _ => ZMod 2) n) := by
  have : Finite (ZMod 2 ⊗[ZMod 2] ZMod 2) :=
    Finite.of_equiv _ (TensorProduct.lid (ZMod 2) (ZMod 2)).symm.toEquiv
  exact inferInstanceAs
    (Countable (Π₀ _ : {p : ℤ × ℤ // p.1 + p.2 = n}, ZMod 2 ⊗[ZMod 2] ZMod 2))

/-- For degrees in any commutative group, for instance pairs of integers for bigraded modules: if
`A` lives in the single degree `i`, then `(A ⊗ B)_n ≅ A_i ⊗ B_{n - i}`. -/
theorem nonempty_gradedTensor_index_equiv {ι : Type*} [AddCommGroup ι] (A B : ι → Type*)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] [∀ i, AddCommGroup (B i)]
    [∀ i, Module R (B i)] (i n : ι) (hA : ∀ k, k ≠ i → Subsingleton (A k)) :
    Nonempty (GradedTensor R A B n ≃ₗ[R] A i ⊗[R] B (n - i)) := by
  classical
  let S : {p : ι × ι // p.1 + p.2 = n} → Type _ := fun p => A p.1.1 ⊗[R] B p.1.2
  let p₀ : {p : ι × ι // p.1 + p.2 = n} := ⟨(i, n - i), add_sub_cancel i n⟩
  have key : ∀ (p : {p : ι × ι // p.1 + p.2 = n}) (t : S p),
      DirectSum.lof R _ S p₀ (DirectSum.component R _ S p₀ (DirectSum.lof R _ S p t)) =
        DirectSum.lof R _ S p t := by
    intro p t
    by_cases hp : p = p₀
    · subst hp
      rw [DirectSum.component.lof_self]
    · have hk : p.1.1 ≠ i := fun hk =>
        hp (Subtype.ext (Prod.ext hk (eq_sub_of_add_eq' (by rw [← hk]; exact p.2))))
      have := hA p.1.1 hk
      rw [Subsingleton.elim t 0, map_zero, map_zero, map_zero]
  refine ⟨LinearEquiv.ofLinearMap (DirectSum.component R _ S p₀) (DirectSum.lof R _ S p₀) ?_ ?_⟩
  · ext t
    simp
  · exact DirectSum.linearMap_ext R fun p => LinearMap.ext fun t => key p t

/-- Over the index `ℤ` this is the tensor product `GradedModule.Tensor` of modules graded by
any monoid. -/
theorem gradedTensor_eq_tensor (n : ℤ) : GradedTensor R A B n = Tensor R A B n :=
  rfl

/-! ### The graded Hom -/

/-- If `A` lives in the single degree `i`, then `Hom^n(A, B) ≅ Hom(A_i, B_j)` for
`i + n = j`. -/
theorem nonempty_gradedHom_equiv_of_concentrated {i j n : ℤ} (h : i + n = j)
    (hA : ∀ k, k ≠ i → Subsingleton (A k)) :
    Nonempty (GradedHom R A B n ≃ₗ[R] (A i →ₗ[R] B j)) := by
  subst h
  refine ⟨LinearEquiv.ofBijective
    (LinearMap.proj (R := R) (φ := fun k : ℤ => A k →ₗ[R] B (k + n)) i) ⟨?_, ?_⟩⟩
  · intro f g hfg
    funext k
    by_cases hk : k = i
    · subst hk
      exact hfg
    · have := hA k hk
      exact LinearMap.ext fun a => by rw [Subsingleton.elim a 0, map_zero, map_zero]
  · intro g
    exact ⟨Pi.single i g, by simp⟩

/-- A computed value: the graded Hom from `M` in degree `d` to `N` in degree `e` is `Hom(M, N)`
in degree `e - d`. -/
theorem nonempty_gradedHom_inDegree_equiv (d e : ℤ) (M N : Type*) [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] :
    Nonempty (GradedHom R (inDegree d M) (inDegree e N) (e - d) ≃ₗ[R] (M →ₗ[R] N)) := by
  obtain ⟨f⟩ := nonempty_gradedHom_equiv_of_concentrated R (inDegree d M) (inDegree e N)
    (show d + (e - d) = e by ring) fun k hk => subsingleton_inDegree hk M
  exact ⟨f.trans (LinearEquiv.arrowCongr (inDegreeEquiv d R M) (inDegreeEquiv e R N))⟩

/-- A computed value: the graded Hom from `M` in degree `d` to `N` in degree `e` is zero in
every degree other than `e - d`. -/
theorem subsingleton_gradedHom_inDegree {d e n : ℤ} (h : n ≠ e - d) (M N : Type*)
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    Subsingleton (GradedHom R (inDegree d M) (inDegree e N) n) := by
  have : ∀ k : ℤ, Subsingleton (inDegree d M k →ₗ[R] inDegree e N (k + n)) := by
    intro k
    by_cases hk : k = d
    · have hl : k + n ≠ e := fun hl => h (by rw [← hl, hk]; ring)
      have := subsingleton_inDegree hl N
      exact ⟨fun f g => LinearMap.ext fun a => Subsingleton.elim _ _⟩
    · have := subsingleton_inDegree hk M
      exact ⟨fun f g => LinearMap.ext fun a => by
        rw [Subsingleton.elim a 0, map_zero, map_zero]⟩
  infer_instance

/-- Maps of degree `n` out of the ring `R` in degree `0` are the elements of degree `n`:
`Hom^n(R, B) ≅ B_n`. -/
theorem nonempty_gradedHom_inDegree_zero_equiv (n : ℤ) :
    Nonempty (GradedHom R (inDegree 0 R) B n ≃ₗ[R] B n) := by
  obtain ⟨f⟩ := nonempty_gradedHom_equiv_of_concentrated R (inDegree 0 R) B (zero_add n)
    fun k hk => subsingleton_inDegree hk R
  exact ⟨f.trans ((LinearEquiv.arrowCongr (inDegreeEquiv 0 R R)
    (LinearEquiv.refl R (B n))).trans (LinearMap.ringLmapEquivSelf R R (B n)))⟩

/-- An element of `Hom^0` that is non-zero in every degree: the family of the identities of the
graded module with `R` in every degree. -/
theorem exists_gradedHom_forall_eq_id :
    ∃ f : GradedHom R (fun _ => R) (fun _ => R) 0, ∀ i, f i = LinearMap.id :=
  ⟨fun _ => LinearMap.id, fun _ => rfl⟩

/-- A product over an index with a map onto `ℕ` of types with two distinct elements is not
countable. -/
theorem uncountable_pi {ι : Type*} {X : ι → Type*} [∀ i, Nontrivial (X i)] (f : ι → ℕ)
    (hf : Function.Surjective f) : Uncountable (∀ i, X i) := by
  rw [← not_countable_iff]
  intro h
  obtain ⟨e, he⟩ := exists_surjective_nat (∀ i, X i)
  choose d hd using fun i => exists_ne (e (f i) i)
  obtain ⟨m, hm⟩ := he d
  obtain ⟨i, hi⟩ := hf m
  exact hd i (by rw [hi, hm])

/-- The graded Hom is a product, not a direct sum: for the graded module with the field of two
elements in every degree, the pieces of the graded Hom to itself are not countable. -/
theorem uncountable_gradedHom_zmod_two (n : ℤ) :
    Uncountable (GradedHom (ZMod 2) (fun _ => ZMod 2) (fun _ => ZMod 2) n) := by
  have : Nontrivial (ZMod 2 →ₗ[ZMod 2] ZMod 2) :=
    ⟨⟨LinearMap.id, 0, fun h => one_ne_zero (LinearMap.congr_fun h (1 : ZMod 2))⟩⟩
  exact uncountable_pi Int.toNat fun m => ⟨m, Int.toNat_natCast m⟩

/-- The pairs `(i, l)` with `i + n = l` are indexed by their first entry. -/
def pairEquiv (n : ℤ) : {ij : ℤ × ℤ // ij.1 + n = ij.2} ≃ ℤ where
  toFun p := p.1.1
  invFun i := ⟨(i, i + n), rfl⟩
  left_inv := by
    rintro ⟨⟨i, l⟩, h⟩
    simp only at h
    subst h
    rfl
  right_inv _ := rfl

/-- `Hom(A ⊗ B, C) ≅ Hom(A, Hom(B, C))` for the products over pairs of indices,
`f ↦ g` with `g(a)(b) = f(a ⊗ b)`, in each degree `n`. -/
def tensorHomEquiv (n : ℤ) :
    (∀ p : {ij : ℤ × ℤ // ij.1 + n = ij.2}, Tensor R A B p.1.1 →ₗ[R] C p.1.2) ≃ₗ[R]
      (∀ p : {ij : ℤ × ℤ // ij.1 + n = ij.2},
        A p.1.1 →ₗ[R] ∀ q : {ij : ℤ × ℤ // ij.1 + p.1.2 = ij.2}, B q.1.1 →ₗ[R] C q.1.2) where
  toFun f p := LinearMap.pi fun q => TensorProduct.curry (f ⟨(p.1.1 + q.1.1, q.1.2), by
    have := p.2; have := q.2; dsimp only at *; omega⟩ ∘ₗ DirectSum.lof R _
      (fun r : {ij : ℤ × ℤ // ij.1 + ij.2 = p.1.1 + q.1.1} => A r.1.1 ⊗[R] B r.1.2)
      ⟨(p.1.1, q.1.1), rfl⟩)
  invFun g p := DirectSum.toModule R _ _ fun q => TensorProduct.lift
    (LinearMap.proj
        (φ := fun r : {kl : ℤ × ℤ // kl.1 + (q.1.1 + n) = kl.2} => B r.1.1 →ₗ[R] C r.1.2)
      ⟨(q.1.2, p.1.2), by have := p.2; have := q.2; dsimp only at *; omega⟩ ∘ₗ
      g ⟨(q.1.1, q.1.1 + n), rfl⟩)
  map_add' f g := by
    ext p a q b : 4
    simp only [Pi.add_apply, LinearMap.pi_apply, TensorProduct.curry_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.add_apply]
  map_smul' r f := by
    ext p a q b : 4
    simp only [Pi.smul_apply, LinearMap.pi_apply, TensorProduct.curry_apply, LinearMap.coe_comp,
      LinearMap.coe_smul, Function.comp_apply, RingHom.id_apply, LinearMap.smul_apply]
  left_inv f := by
    ext ⟨⟨k, l⟩, hp⟩ ⟨⟨i, j⟩, hq⟩ : 2
    refine TensorProduct.ext' fun a b => ?_
    dsimp only at hp hq; subst hp hq
    simp only [LinearMap.proj_pi, LinearMap.coe_comp, Function.comp_apply, DirectSum.toModule_lof,
      TensorProduct.lift.tmul, TensorProduct.curry_apply]
  right_inv g := by
    ext ⟨⟨i, m⟩, hp⟩ a ⟨⟨j, l⟩, hq⟩ b : 4
    dsimp only at hp hq; subst hp hq
    simp only [LinearMap.pi_apply, TensorProduct.curry_apply, LinearMap.coe_comp,
      Function.comp_apply, DirectSum.toModule_lof, TensorProduct.lift.tmul, LinearMap.coe_proj,
      Function.eval]

/-- The graded Hom is the product of the modules of linear maps `A_i → B_l` over the pairs
`(i, l)` with `i + n = l`. -/
def homEquivGradedHom (n : ℤ) :
    (∀ p : {ij : ℤ × ℤ // ij.1 + n = ij.2}, A p.1.1 →ₗ[R] B p.1.2) ≃ₗ[R] GradedHom R A B n :=
  LinearEquiv.piCongrLeft' R
    (fun p : {ij : ℤ × ℤ // ij.1 + n = ij.2} => A p.1.1 →ₗ[R] B p.1.2) (pairEquiv n)

/-- The component of index `i` of the image is the component of index `(i, i + n)`. -/
theorem homEquivGradedHom_apply (n : ℤ)
    (f : ∀ p : {ij : ℤ × ℤ // ij.1 + n = ij.2}, A p.1.1 →ₗ[R] B p.1.2) (i : ℤ) :
    homEquivGradedHom R A B n f i = f ⟨(i, i + n), rfl⟩ :=
  rfl

/-- The adjunction `Hom(A ⊗ B, C) ≅ Hom(A, Hom(B, C))` in each degree. -/
theorem nonempty_gradedHom_gradedTensor_equiv (n : ℤ) :
    Nonempty (GradedHom R (GradedTensor R A B) C n ≃ₗ[R]
      GradedHom R A (GradedHom R B C) n) :=
  ⟨(homEquivGradedHom R (Tensor R A B) C n).symm.trans ((tensorHomEquiv R A B C n).trans
    ((homEquivGradedHom R A (fun l => ∀ q : {ij : ℤ × ℤ // ij.1 + l = ij.2},
        B q.1.1 →ₗ[R] C q.1.2) n).trans (LinearEquiv.piCongrRight fun i =>
      LinearEquiv.congrRight (homEquivGradedHom R B C (i + n)))))⟩

end General

end GradedModule.GradedTensorSanity
