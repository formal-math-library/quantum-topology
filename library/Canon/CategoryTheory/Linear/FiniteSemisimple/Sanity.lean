import Canon.CategoryTheory.Linear.FiniteSemisimple
import Canon.CategoryTheory.Linear.Semisimple.Sanity
import Canon.CategoryTheory.Monoidal.Fusion.GlobalDimension
import Canon.Lemmas.CategoryTheory.Linear.DivisionSemisimpleFinite
import Canon.Lemmas.CategoryTheory.SemisimpleFGModuleCat
import Canon.Lemmas.Semisimple.Projective
import Canon.Lemmas.TensorCat.VecG.SemisimpleCategory
import Canon.PrTensor.IndCompletion
import Canon.Published3.Category.SemisimpleAbelian
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Countable
import Mathlib.RingTheory.DualNumber

/-!
# Tests for finite semisimple categories

* Example: the finite-dimensional vector spaces over a field form a finite semisimple category,
  and the line represents its only isomorphism class of simple objects.
* Non-example: the finite-dimensional real vector spaces, regarded as a linear category over the
  rational numbers, are semisimple with one simple object up to isomorphism but are not finite
  semisimple, since the rational vector space of real-linear maps from the real line to itself
  is not finite-dimensional.
* Non-example: the finite-dimensional rational vector spaces graded by the integers, which are
  semisimple with finite-dimensional spaces of morphisms but have one simple object for each
  integer.
* Non-example: the finite-dimensional modules over the dual numbers, which have one simple object
  and finite-dimensional spaces of morphisms, but are not all direct sums of simple ones.
* The notion agrees with the class `CategoryTheory.IsFiniteSemisimpleCategory`; in particular
  the simple objects fall into finitely many classes under isomorphism.
* In a finite semisimple category every object is semisimple and the endomorphisms of an object
  form a finite-dimensional algebra.
* The namesake `CategoryTheory.Linear.IsSemisimple`, the linear categories equivalent to a direct
  sum of finitely many categories of finite-dimensional modules over division algebras, implies
  this notion.
* The finite semisimple categories are the finite abelian categories, in the sense of
  `TensorCat.IsFiniteAbelian`, that are semisimple in the sense of `TensorCat.IsSemisimple`. The
  namesake `PrTensor.IsFiniteSemisimple` describes their ind-completions.
-/

namespace CategoryTheory

universe w v u

/-- The finite-dimensional vector spaces over a field form a finite semisimple category. -/
theorem isFiniteSemisimple_fgModuleCat (k : Type) [Field k] :
    Linear.IsFiniteSemisimple k (FGModuleCat.{0} k) :=
  ⟨FGModuleCat.isSemisimpleCategory k, fun _ _ => inferInstance, {FGModuleCat.of k k}, fun T _ =>
    ⟨_, Finset.mem_singleton_self _, FGModuleCat.nonempty_iso_self_of_simple T⟩⟩

/-- In the finite semisimple category of finite-dimensional vector spaces the line is, up to
isomorphism, the only simple object: it is simple and every simple object is isomorphic to it. -/
theorem isFiniteSemisimple_fgModuleCat_simple_iff (k : Type) [Field k] (T : FGModuleCat.{0} k) :
    Linear.IsFiniteSemisimple k (FGModuleCat.{0} k) ∧
      (Simple T ↔ Nonempty (T ≅ FGModuleCat.of k k)) :=
  ⟨isFiniteSemisimple_fgModuleCat k, fun _ => FGModuleCat.nonempty_iso_self_of_simple T,
    fun ⟨e⟩ => have := FGModuleCat.simple_self k; Simple.of_iso e⟩

/-- The finite-dimensional real vector spaces, as a linear category over the rational numbers,
are not finite semisimple: the real-linear endomorphisms of the real line are not a
finite-dimensional rational vector space. -/
theorem not_isFiniteSemisimple_rat_fgModuleCat_real :
    ¬Linear.IsFiniteSemisimple ℚ (FGModuleCat.{0} ℝ) := by
  intro h
  have hfin := h.2.1 (FGModuleCat.of ℝ ℝ) (FGModuleCat.of ℝ ℝ)
  let φ : (FGModuleCat.of ℝ ℝ ⟶ FGModuleCat.of ℝ ℝ) →ₗ[ℚ] ℝ :=
    { toFun := fun f => f.hom.hom (1 : ℝ)
      map_add' := fun _ _ => rfl
      map_smul' := fun q f => by
        change (q : ℝ) • f.hom.hom (1 : ℝ) = q • f.hom.hom (1 : ℝ)
        rw [Rat.cast_smul_eq_qsmul] }
  have hφ : Function.Surjective φ := fun r =>
    ⟨FGModuleCat.ofHom (LinearMap.toSpanSingleton ℝ ℝ r), one_smul ℝ r⟩
  have : Module.Finite ℚ ℝ := Module.Finite.of_surjective φ hφ
  have : Countable ℝ := Finsupp.Countable.of_moduleFinite (R := ℚ)
  exact Cardinal.not_countable_real Set.countable_univ

open scoped DualNumber in
/-- The finite-dimensional modules over the dual numbers `k[ε]` are not finite semisimple: `ε`
vanishes on every simple object, so `k[ε]` is no direct sum of simple objects. -/
theorem not_isFiniteSemisimple_dualNumber (k : Type) [Field k] :
    ¬Linear.IsFiniteSemisimple k (FGModuleCat.{0} k[ε]) := by
  intro h
  have hC := h.1
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := hC.isSemisimpleObject (FGModuleCat.of k[ε] k[ε])
  have h0 (j : Fin n) : (DualNumber.eps : k[ε]) • 𝟙 (S j) = 0 := by
    have := hS j
    by_contra hj
    refine hC.comp_ne_zero hj hj ?_
    rw [Linear.smul_comp, Category.id_comp, smul_smul, DualNumber.eps_mul_eps]
    exact zero_smul k[ε] (𝟙 (S j))
  have h1 : (DualNumber.eps : k[ε]) • 𝟙 b.pt = 0 := by
    rw [← Limits.IsBilimit.total hb, Finset.smul_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Category.id_comp (b.ι j), ← Linear.comp_smul, ← Linear.smul_comp, h0 j,
      Limits.zero_comp, Limits.comp_zero]
  have h2 : (DualNumber.eps : k[ε]) • 𝟙 (FGModuleCat.of k[ε] k[ε]) = 0 := by
    rw [← e.inv_hom_id, ← Category.id_comp e.hom, ← Linear.comp_smul, ← Linear.smul_comp, h1,
      Limits.zero_comp, Limits.comp_zero]
  have h3 : (DualNumber.eps : k[ε]) • (1 : k[ε]) = 0 :=
    congrArg (fun f : FGModuleCat.of k[ε] k[ε] ⟶ FGModuleCat.of k[ε] k[ε] =>
      f.hom.hom (1 : k[ε])) h2
  exact one_ne_zero (α := k) (by simpa using congrArg TrivSqZeroExt.snd h3)

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- A linear category is finite semisimple exactly when it is finite semisimple in the sense of
the class `CategoryTheory.IsFiniteSemisimpleCategory`. -/
theorem isFiniteSemisimple_iff_isFiniteSemisimpleCategory :
    Linear.IsFiniteSemisimple k C ↔ IsFiniteSemisimpleCategory C k := by
  constructor
  · intro h
    have := h.1
    refine { finiteDimensional_hom := h.2.1, finite_simpleClasses := ?_ }
    obtain ⟨s, hs⟩ := h.2.2
    choose F hFs hF using
      fun x : {x : Quotient (isIsomorphicSetoid C) // Simple x.out} => hs x.1.out x.2
    refine Finite.of_injective (fun x => (⟨F x, hFs x⟩ : s)) fun x y hxy => ?_
    have hxy' : F x = F y := congrArg Subtype.val hxy
    obtain ⟨ex⟩ := hF x
    obtain ⟨ey⟩ := hF y
    apply Subtype.ext
    rw [← Quotient.out_eq x.1, ← Quotient.out_eq y.1]
    exact Quotient.sound ⟨ex ≪≫ eqToIso hxy' ≪≫ ey.symm⟩
  · intro h
    refine ⟨h.toIsSemisimpleCategory, h.finiteDimensional_hom, ?_⟩
    have := h.finite_simpleClasses
    classical
    have : Fintype {x : Quotient (isIsomorphicSetoid C) // Simple x.out} := Fintype.ofFinite _
    refine ⟨Finset.univ.image
      fun x : {x : Quotient (isIsomorphicSetoid C) // Simple x.out} => x.1.out, fun T hT => ?_⟩
    obtain ⟨e⟩ : Nonempty ((⟦T⟧ : Quotient (isIsomorphicSetoid C)).out ≅ T) :=
      Quotient.mk_out (s := isIsomorphicSetoid C) T
    have hS : Simple (⟦T⟧ : Quotient (isIsomorphicSetoid C)).out := Simple.of_iso e
    exact ⟨_, Finset.mem_image.mpr ⟨⟨⟦T⟧, hS⟩, Finset.mem_univ _, rfl⟩, ⟨e.symm⟩⟩

/-- In a finite semisimple category the simple objects fall into finitely many classes under
isomorphism. -/
theorem finite_simpleClasses_of_isFiniteSemisimple (h : Linear.IsFiniteSemisimple k C) :
    Finite {x : Quotient (isIsomorphicSetoid C) // Simple x.out} :=
  ((isFiniteSemisimple_iff_isFiniteSemisimpleCategory k).mp h).finite_simpleClasses

/-- In a finite semisimple category every object is a direct sum of finitely many simple
objects. -/
theorem isSemisimpleObject_of_isFiniteSemisimple (h : Linear.IsFiniteSemisimple k C) (X : C) :
    IsSemisimpleObject X :=
  have : IsPresemisimple C := h.1.toIsPresemisimple
  IsPresemisimple.isSemisimpleObject X

/-- In a finite semisimple category the endomorphisms of an object form a finite-dimensional
vector space. -/
theorem finite_end_of_isFiniteSemisimple (h : Linear.IsFiniteSemisimple k C) (X : C) :
    Module.Finite k (End X) :=
  h.2.1 X X

/-- The namesake `CategoryTheory.Linear.IsSemisimple` implies this notion: a linear category
that is equivalent to a direct sum of finitely many categories of finite-dimensional modules
over division algebras of finite dimension is finite semisimple. -/
theorem isFiniteSemisimple_of_isSemisimple (h : Linear.IsSemisimple k C) :
    Linear.IsFiniteSemisimple k C :=
  Linear.IsSemisimple.isFiniteSemisimple h

/-- Link. A linear category is finite semisimple exactly when it is a finite abelian category, in the
sense of `TensorCat.IsFiniteAbelian`, in which each object is a direct sum of finitely many simple
objects, in the sense of `TensorCat.IsSemisimple`: semisimple categories are abelian, their objects
have finite length and are projective. -/
theorem isFiniteSemisimple_iff_isFiniteAbelian_and_isSemisimple :
    Linear.IsFiniteSemisimple k C ↔ TensorCat.IsFiniteAbelian k C ∧ TensorCat.IsSemisimple C := by
  constructor
  · rintro ⟨h, hfin, s, hs⟩
    let a : Abelian C := Published3.semisimpleAbelian C
    have hC : TensorCat.IsSemisimple C := (isSemisimpleCategory_iff_tensorCat_isSemisimple C).1 h
    have : EnoughProjectives C := ⟨fun X => ⟨{
      p := X
      projective := Semisimple.projective_of_isSemisimple hC.isSemisimpleObject X
      f := 𝟙 X }⟩⟩
    classical
    let t := s.filter fun X => Simple X
    refine ⟨{ abelian := ⟨a, rfl⟩
              finite_hom := hfin
              hasFiniteLength := fun X => (hC.isSemisimpleObject X).hasFiniteLength
              enoughProjectives := this
              finite_simples := ⟨t.card, fun i => (t.equivFin.symm i : C),
                fun i => (Finset.mem_filter.1 (t.equivFin.symm i).2).2, fun X hX => ?_⟩ }, hC⟩
    obtain ⟨S, hS, ⟨e⟩⟩ := hs X hX
    have hS' : S ∈ t := Finset.mem_filter.2 ⟨hS, Simple.of_iso e.symm⟩
    exact ⟨t.equivFin ⟨S, hS'⟩, ⟨e ≪≫ eqToIso (by simp)⟩⟩
  · rintro ⟨hf, hC⟩
    have hfin := hf.finite_hom
    obtain ⟨n, S, -, hS⟩ := hf.finite_simples
    obtain ⟨a, rfl⟩ := hf.abelian
    classical
    exact ⟨(isSemisimpleCategory_iff_tensorCat_isSemisimple C).2 hC, hfin, Finset.univ.image S,
      fun T hT => (hS T hT).imp' S fun i h => ⟨Finset.mem_image_of_mem S (Finset.mem_univ i), h⟩⟩

/-- Link. The presentable linear categories that are finite semisimple in the sense of
`PrTensor.IsFiniteSemisimple` are the ind-completions of the present finite semisimple categories. -/
theorem prTensor_isFiniteSemisimple_iff (k : Type u) [Field k] (M : Type (u + 1)) [Category.{u} M]
    [Preadditive M] [Linear k M] :
    PrTensor.IsFiniteSemisimple k M ↔
      ∃ (M₀ : Type (u + 1)) (_ : Category.{u} M₀) (_ : Preadditive M₀) (_ : Linear k M₀)
        (I : M₀ ⥤ M) (_ : I.Additive),
        Linear.IsFiniteSemisimple k M₀ ∧ I.Linear k ∧ PrTensor.IsIndCompletion I := by
  refine ⟨fun ⟨M₀, c, p, l, I, hI, h₁, h₂, h₃⟩ => ⟨M₀, c, p, l, I, hI, ?_, h₃⟩,
    fun ⟨M₀, c, p, l, I, hI, h₁, h₂⟩ => ⟨M₀, c, p, l, I, hI, ?_⟩⟩
  · exact (isFiniteSemisimple_iff_isFiniteAbelian_and_isSemisimple k).2 ⟨h₁, h₂⟩
  · have h := (isFiniteSemisimple_iff_isFiniteAbelian_and_isSemisimple k).1 h₁
    exact ⟨h.1, h.2, h₂⟩

end General

open TensorCat in
/-- The finite-dimensional rational vector spaces graded by the integers are not finite
semisimple: the lines of distinct degrees are infinitely many simple objects, no two of them
isomorphic. -/
theorem not_isFiniteSemisimple_vecG_int : ¬Linear.IsFiniteSemisimple ℚ
    (VecG ℚ (1 : groupCohomology.mulCocycles₃ (Multiplicative ℤ) ℚˣ)) := fun h =>
  not_finite_iff_infinite.2 inferInstance
    ((VecG.finite_simpleClasses_iff 1).1 (finite_simpleClasses_of_isFiniteSemisimple ℚ h))

end CategoryTheory
