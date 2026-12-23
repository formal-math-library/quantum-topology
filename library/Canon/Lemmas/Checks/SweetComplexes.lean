/-
Tensor products of bounded complexes of sweet bimodules.
-/
import Canon.Lemmas.Checks.SweetBimodules
import Mathlib.Algebra.Homology.BifunctorHomotopy

/-!
# Complexes of sweet bimodules

Khovanov's functor takes a tangle to a bounded complex of sweet bimodules, up to homotopy, and a
composite of tangles to the tensor product of their complexes over the middle algebra.  That tensor
product is again a bounded complex of sweet bimodules, and tensoring with a fixed complex is a
functor between homotopy categories.

## Main results

* `Checks.SweetComplexes.isSweetBimodule_tensorComplex`,
  `Checks.SweetComplexes.isZero_tensorComplex`: the terms of the tensor product are sweet, and zero
  outside a bounded range.
* `Checks.SweetComplexes.exists_functor_tensorComplex`: tensoring with a complex is a functor of
  homotopy categories.
-/

open CategoryTheory Limits

namespace Checks.SweetComplexes

open RightGradedModuleCat RightGradedModuleCat.GradedBimodule

universe u v w

/-- A module is finitely generated and projective if its identity is a finite sum of maps through
such modules. -/
theorem finite_and_projective_of_sum {R X J : Type*} [Ring R] [AddCommGroup X] [Module R X]
    [Fintype J] {Y : J → Type*} [∀ j, AddCommGroup (Y j)] [∀ j, Module R (Y j)]
    (hf : ∀ j, Module.Finite R (Y j)) (hp : ∀ j, Module.Projective R (Y j))
    (s : ∀ j, X →ₗ[R] Y j) (r : ∀ j, Y j →ₗ[R] X) (h : ∀ x, ∑ j, r j (s j x) = x) :
    Module.Finite R X ∧ Module.Projective R X := by
  classical
  have : Module.Projective R (∀ j, Y j) :=
    .of_equiv' (DFinsupp.linearEquivFunOnFintype (R := R) (M := Y))
  let S : X →ₗ[R] ∀ j, Y j := LinearMap.pi s
  let T : (∀ j, Y j) →ₗ[R] X := ∑ j, r j ∘ₗ LinearMap.proj j
  have hTS : T ∘ₗ S = LinearMap.id := LinearMap.ext fun x => by simp [T, S, h]
  exact ⟨.of_surjective T fun x => ⟨S x, LinearMap.congr_fun hTS x⟩, .of_split S T hTS⟩

variable {k : Type w} [CommRing k] {A B C : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring C] [Algebra k C] {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
  {𝒞 : ℤ → Submodule k C} {Λ : Type v} [AddCommGroupWithOne Λ] [DecidableEq Λ]

/-- A graded bimodule is sweet if its identity is a finite sum of maps through sweet ones. -/
theorem isSweetBimodule_of_sum {J : Type*} [Fintype J] {X : GradedBimodule 𝒜 ℬ Λ}
    {Y : J → GradedBimodule 𝒜 ℬ Λ} (hY : ∀ j, IsSweetBimodule A B (Y j).carrier)
    (s : ∀ j, X ⟶ Y j) (r : ∀ j, Y j ⟶ X) (h : ∑ j, s j ≫ r j = 𝟙 X) :
    IsSweetBimodule A B X.carrier := by
  have h' (x : X.carrier) : ∑ j, (r j).1 ((s j).1 x) = x := by
    let ev : (X ⟶ X) →+ X.carrier := AddMonoidHom.mk' (fun f => f.1 x) fun _ _ => rfl
    exact (map_sum ev (fun j => s j ≫ r j) Finset.univ).symm.trans (congrArg ev h)
  have h₁ := finite_and_projective_of_sum (fun j => (hY j).finite_left)
    (fun j => (hY j).projective_left) (fun j => { (s j).1 with map_smul' := (s j).2.1 })
    (fun j => { (r j).1 with map_smul' := (r j).2.1 }) h'
  have h₂ := finite_and_projective_of_sum (fun j => (hY j).finite_right)
    (fun j => (hY j).projective_right) (fun j => { (s j).1 with map_smul' := (s j).2.2.1 })
    (fun j => { (r j).1 with map_smul' := (r j).2.2.1 }) h'
  exact ⟨h₁.1, h₁.2, h₂.1, h₂.2⟩

variable [GradedAlgebra ℬ] (K : CochainComplex (GradedBimodule 𝒜 ℬ Λ) ℤ)
  {L : CochainComplex (GradedBimodule ℬ 𝒞 Λ) ℤ} {N M : ℕ}

variable {K} in
/-- A summand of the tensor product is zero if one of its factors is. -/
theorem isZero_summand (hK : ∀ i : ℤ, N < |i| → IsZero (K.X i))
    (hL : ∀ i : ℤ, M < |i| → IsZero (L.X i)) {p q : ℤ} (h : N < |p| ∨ M < |q|) :
    IsZero (((tensorOver 𝒜 ℬ 𝒞 Λ).obj (K.X p)).obj (L.X q)) := by
  rcases h with h | h
  · exact ((tensorOver 𝒜 ℬ 𝒞 Λ).map_isZero (hK p h)).obj _
  · exact Functor.map_isZero _ (hL q h)

variable {K} in
/-- **The terms of the tensor product** of two bounded complexes of sweet bimodules are sweet. -/
theorem isSweetBimodule_tensorComplex (hK : ∀ i : ℤ, N < |i| → IsZero (K.X i))
    (hL : ∀ i : ℤ, M < |i| → IsZero (L.X i)) (hK' : ∀ i, IsSweetBimodule A B (K.X i).carrier)
    (hL' : ∀ i, IsSweetBimodule B C (L.X i).carrier) (n : ℤ) :
    IsSweetBimodule A C ((tensorComplex K L).X n).carrier := by
  classical
  change IsSweetBimodule A C
    ((HomologicalComplex.mapBifunctor K L (tensorOver 𝒜 ℬ 𝒞 Λ) (ComplexShape.up ℤ)).X n).carrier
  let J := ((Finset.Icc (-N : ℤ) N ×ˢ Finset.Icc (-M : ℤ) M).filter fun z => z.1 + z.2 = n)
  refine isSweetBimodule_of_sum (J := J)
    (Y := fun z => ((tensorOver 𝒜 ℬ 𝒞 Λ).obj (K.X z.1.1)).obj (L.X z.1.2))
    (fun z => SweetBimodules.isSweetBimodule_tensorOver _ _ (hK' _) (hL' _))
    (fun z => HomologicalComplex.mapBifunctorDesc fun p q h =>
      if e : p = z.1.1 ∧ q = z.1.2 then eqToHom (by rw [e.1, e.2]) else 0)
    (fun z => HomologicalComplex.ιMapBifunctor K L _ _ z.1.1 z.1.2 n
      (Finset.mem_filter.1 z.2).2) ?_
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q h => ?_
  by_cases hpq : (p, q) ∈ J
  · rw [Preadditive.comp_sum, Category.comp_id, Finset.sum_eq_single ⟨(p, q), hpq⟩]
    · rw [HomologicalComplex.ι_mapBifunctorDesc_assoc, dif_pos ⟨rfl, rfl⟩, eqToHom_refl,
        Category.id_comp]
    · intro z _ hz
      rw [HomologicalComplex.ι_mapBifunctorDesc_assoc, dif_neg, zero_comp]
      exact fun e => hz (Subtype.ext (Prod.ext e.1.symm e.2.symm))
    · exact fun h' => (h' (Finset.mem_univ _)).elim
  · refine (isZero_summand hK hL (by_contra fun h' => hpq ?_)).eq_of_src _ _
    rw [not_or, not_lt, not_lt, abs_le, abs_le] at h'
    simpa [J, show p + q = n from h, and_assoc] using h'

variable {K} in
/-- The tensor product of two bounded complexes is bounded. -/
theorem isZero_tensorComplex (hK : ∀ i : ℤ, N < |i| → IsZero (K.X i))
    (hL : ∀ i : ℤ, M < |i| → IsZero (L.X i)) {n : ℤ} (hn : N + M < |n|) :
    IsZero ((tensorComplex K L).X n) := by
  refine (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.mapBifunctor.hom_ext fun p q h => ?_)
  refine (isZero_summand hK hL (by_contra fun h' => ?_)).eq_of_src _ _
  rw [not_or, not_lt, not_lt] at h'
  have h1 : |n| ≤ |p| + |q| := (show p + q = n from h) ▸ abs_add_le p q
  omega

/-- **Tensoring with a complex is a functor of homotopy categories.** -/
theorem exists_functor_tensorComplex :
    ∃ F : HomotopyCategory (GradedBimodule ℬ 𝒞 Λ) (ComplexShape.up ℤ) ⥤
        HomotopyCategory (GradedBimodule 𝒜 𝒞 Λ) (ComplexShape.up ℤ),
      (∀ L, F.obj ((HomotopyCategory.quotient _ _).obj L) =
        (HomotopyCategory.quotient _ _).obj (tensorComplex K L)) ∧
      HomotopyCategory.quotient _ _ ⋙ F =
        ((tensorOver 𝒜 ℬ 𝒞 Λ).map₂CochainComplex).obj K ⋙ HomotopyCategory.quotient _ _ := by
  refine ⟨CategoryTheory.Quotient.lift _
    (((tensorOver 𝒜 ℬ 𝒞 Λ).map₂CochainComplex).obj K ⋙ HomotopyCategory.quotient _ _) ?_,
    fun L => rfl, CategoryTheory.Quotient.lift_spec _ _ _⟩
  rintro L L' f g ⟨h⟩
  exact HomotopyCategory.eq_of_homotopy _ _
    (HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 K) h _ _)

end Checks.SweetComplexes
