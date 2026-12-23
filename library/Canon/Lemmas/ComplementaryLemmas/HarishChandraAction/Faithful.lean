import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.HarishChandraAction
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.RingTheory.Filtration

/-!
# The functions on the group act faithfully in a weak action

Let an affine group scheme `H = Spec A` act weakly on a `k`-linear category `C`. If a function `r`
on `H` acts by zero on the family `act*(X)`, then it acts by zero on every map from `X` to every
family over `H`. In particular the category of finite-dimensional vector spaces over a field has no
weak action of an affine algebraic group that is not finite.
-/

open CategoryTheory Limits TensorProduct

namespace ComplementaryLemmas

universe u

namespace WeakCategoryAction

variable {k A : Type*} [CommRing k] [CommRing A] [HopfAlgebra k A]
  {C : Type*} [Category C] [Preadditive C] [Linear k C] (w : WeakCategoryAction k A C)

/-- Scalars commute with every map. -/
theorem ofId_comp {X Z : C} (f : X ⟶ Z) (s : k) :
    (Algebra.ofId k (End X) s : End X) ≫ f = f ≫ (Algebra.ofId k (End Z) s : End Z) := by
  simp only [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, End.one_def]
  exact (Linear.smul_comp ..).trans ((by simp : s • 𝟙 X ≫ f = s • f ≫ 𝟙 Z).trans
    (Linear.comp_smul ..).symm)

/-- The counit `act*(X) ⟶ X` is an epimorphism. -/
theorem epi_ε_app (X : C) : Epi (w.ε.app X) where
  left_cancellation {Z} f g h := by
    refine ((w.unit X).existsUnique (Algebra.ofId k (End Z)) (w.ε.app X ≫ f) fun r ↦ ?_).unique
      ⟨ofId_comp f, rfl⟩ ⟨ofId_comp g, h.symm⟩
    rw [← Category.assoc, (w.unit X).comm, Category.assoc, Category.assoc]
    exact congrArg (w.ε.app X ≫ ·) (ofId_comp f _)

/-- If `r` acts by zero on `act*(X)`, then it acts by zero on every map from `X` to a family. -/
theorem comp_eq_zero_of_smul_eq_zero {X Z : C} {r : A} (hr : w.smul X r = 0)
    (c : A →ₐ[k] End Z) (g : X ⟶ Z) : g ≫ (c r : End Z) = 0 := by
  let m : A ⊗[k] A →ₐ[k] A := Algebra.TensorProduct.lift (AlgHom.id k A)
    (HopfAlgebra.antipodeAlgHom k A) fun _ _ ↦ Commute.all _ _
  have hm (a : A) : m (Bialgebra.comulAlgHom k A a) = algebraMap k A (Coalgebra.counit a) := by
    have h : m.toLinearMap = LinearMap.mul' k A ∘ₗ (HopfAlgebra.antipode k).lTensor A := by
      ext; rfl
    exact (LinearMap.congr_fun h _).trans (HopfAlgebra.mul_antipode_lTensor_comul_apply a)
  obtain ⟨h, ⟨hh, hg⟩, -⟩ := (w.mult X).existsUnique (c.comp m) (w.ε.app X ≫ g) fun a ↦ by
    rw [← Category.assoc, (w.unit X).comm, Category.assoc, Category.assoc]
    refine congrArg (w.ε.app X ≫ ·) ((ofId_comp g _).trans (congrArg (g ≫ ·) ?_))
    rw [AlgHom.comp_apply, hm, AlgHom.commutes, Algebra.ofId_apply, Bialgebra.counitAlgHom_apply]
  have h1 : (c.comp m) (r ⊗ₜ 1) = c r := by simp [m]
  have h2 (H) : Algebra.TensorProduct.lift ((mapEndAlgHom w.toFunctor (w.obj X)).comp (w.smul X))
      (w.smul (w.obj X)) H (r ⊗ₜ 1) = 0 := by simp [hr]
  have h0 : h ≫ (c r : End Z) = 0 := by
    rw [← h1, ← hh (r ⊗ₜ 1)]
    exact (congrArg (· ≫ h) (h2 _)).trans zero_comp
  have := w.epi_ε_app X
  rw [← cancel_epi (w.ε.app X), ← Category.assoc, ← hg, Category.assoc, h0, comp_zero]
  exact comp_zero.symm

end WeakCategoryAction

section Finite

universe v

variable (k : Type u) [Field k] (A : Type v) [CommRing A]

/-- In an algebra of finite type over a field, every function that is not zero is not zero on some
finite closed subscheme. -/
theorem exists_notMem_finite_quotient [Algebra k A] [Algebra.FiniteType k A] {r : A} (hr : r ≠ 0) :
    ∃ I : Ideal A, r ∉ I ∧ Module.Finite k (A ⧸ I) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hne : Ideal.span {r} ≠ ⊥ := by simpa using hr
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Submodule.annihilator (Ideal.span {r})) fun h ↦
    hne (Submodule.annihilator_eq_top_iff.1 h)
  have hr' : ∃ n, r ∉ m ^ n := by
    by_contra! h
    have h1 : r ∈ (⨅ i : ℕ, m ^ i • ⊤ : Submodule A A) := by
      simpa [Submodule.mem_iInf] using h
    obtain ⟨s, hs⟩ := (m.mem_iInf_smul_pow_eq_bot_iff r).1 h1
    have h2 : 1 - (s : A) ∈ m := hle <| Submodule.mem_annihilator_span_singleton _ _ |>.2 <| by
      rw [sub_smul, one_smul, hs, sub_self]
    exact hm.ne_top ((Ideal.eq_top_iff_one m).2 (by simpa using add_mem h2 s.2))
  obtain ⟨n, hn⟩ := hr'
  refine ⟨m ^ n, hn, ?_⟩
  have : Ring.KrullDimLE 0 (A ⧸ m ^ n) := .mk₀ fun p hp ↦ by
    have hle : m ≤ p.comap (Ideal.Quotient.mk (m ^ n)) := Ideal.IsPrime.le_of_pow_le (n := n) <| by
      intro x hx
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hx]
      exact zero_mem p
    have hmax : (p.comap (Ideal.Quotient.mk (m ^ n))).IsMaximal := by
      rwa [← hm.eq_of_le (Ideal.comap_ne_top _ hp.ne_top) hle]
    have h := Ideal.map_eq_top_or_isMaximal_of_surjective _
      (Ideal.Quotient.mk_surjective (I := m ^ n)) hmax
    rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at h
    exact h.resolve_left hp.ne_top
  have : IsArtinianRing (A ⧸ m ^ n) :=
    isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.2 ⟨inferInstance, this⟩
  exact Module.finite_of_isArtinianRing k _

/-- The regular family over `Spec A`, restricted to a finite closed subscheme. -/
def quotientFamily [Algebra k A] (I : Ideal A) [Module.Finite k (A ⧸ I)] :
    A →ₐ[k] End (FGModuleCat.of k (A ⧸ I)) :=
  AlgHom.ofLinearMap
    { toFun r := FGModuleCat.ofHom (LinearMap.mulLeft k (Ideal.Quotient.mk I r))
      map_add' r s := FGModuleCat.hom_ext <| LinearMap.ext fun x ↦
        add_mul (Ideal.Quotient.mk I r) (Ideal.Quotient.mk I s) x
      map_smul' c r := FGModuleCat.hom_ext <| LinearMap.ext fun x ↦
        smul_mul_assoc c (Ideal.Quotient.mk I r) x }
    (FGModuleCat.hom_ext <| LinearMap.ext fun x ↦ one_mul x)
    fun r s ↦ FGModuleCat.hom_ext <| LinearMap.ext fun x ↦
      mul_assoc (Ideal.Quotient.mk I r) (Ideal.Quotient.mk I s) x

variable [HopfAlgebra k A]

/-- An affine algebraic group of positive dimension has no weak action on the category of
finite-dimensional vector spaces. -/
theorem isEmpty_weakCategoryAction_fgModuleCat [Algebra.FiniteType k A]
    (h : ¬ Module.Finite k A) : IsEmpty (WeakCategoryAction k A (FGModuleCat.{v} k)) where
  false w := by
    let X : FGModuleCat.{v} k := FGModuleCat.of k (Submodule.span k {(1 : A)})
    have : Module.Finite k (End (w.obj X)) :=
      inferInstanceAs (Module.Finite k (w.obj X ⟶ w.obj X))
    have hker : ¬ Function.Injective (w.smul X).toLinearMap := fun hi ↦
      h (Module.Finite.of_injective _ hi)
    obtain ⟨r, hr, hr0⟩ : ∃ r : A, w.smul X r = 0 ∧ r ≠ 0 := by
      simpa [injective_iff_map_eq_zero] using hker
    obtain ⟨I, hI, _⟩ := exists_notMem_finite_quotient k A hr0
    have h0 := w.comp_eq_zero_of_smul_eq_zero hr (quotientFamily k A I) <| FGModuleCat.ofHom
      ((Ideal.Quotient.mkₐ k I).toLinearMap ∘ₗ (Submodule.span k {(1 : A)}).subtype)
    have h1 : Ideal.Quotient.mk I r * Ideal.Quotient.mk I 1 = 0 :=
      congr(($h0).hom.hom ⟨1, Submodule.mem_span_singleton_self 1⟩)
    exact hI (Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using h1))

/-- The multiplicative group has no weak action on the category of finite-dimensional vector
spaces. -/
theorem isEmpty_weakCategoryAction_laurentPolynomial :
    IsEmpty (WeakCategoryAction k (LaurentPolynomial k) (FGModuleCat.{u} k)) :=
  isEmpty_weakCategoryAction_fgModuleCat k _ fun h ↦ by
    have := h.equiv (AddMonoidAlgebra.coeffLinearEquiv k)
    rw [Module.finite_finsupp_self_iff] at this
    exact this.elim (fun h ↦ not_subsingleton k h) fun h ↦ not_finite ℤ

end Finite

end ComplementaryLemmas
