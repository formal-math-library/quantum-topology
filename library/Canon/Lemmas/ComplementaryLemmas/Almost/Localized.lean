import Canon.Lemmas.ComplementaryLemmas.Almost.ElementRing
import Canon.RingTheory.Almost.Basic

/-!
# Isomorphic almost algebras

If two `A`-algebras become isomorphic as almost algebras, there are almost isomorphisms from both to
one `A`-algebra: the ring of almost elements of one of them.
-/

universe w u

open CategoryTheory

namespace ComplementaryLemmas.Almost

variable {V : Type u} [CommRing V] {𝔪 : Ideal V} {A : Type u} [CommRing A] [Algebra V A]

/-- An `A`-algebra as an algebra over the base ring. -/
abbrev baseAlgebra (V : Type u) [CommRing V] [Algebra V A] (B : Type w) [CommRing B] [Algebra A B] :
    Algebra V B :=
  Algebra.compHom B (algebraMap V A)

theorem isScalarTower_baseAlgebra (B : Type w) [CommRing B] [Algebra A B] :
    letI := baseAlgebra (A := A) V B
    IsScalarTower V A B :=
  letI := baseAlgebra (A := A) V B
  .of_algebraMap_eq fun _ => rfl

variable [Module.Flat V 𝔪] (h𝔪 : IsIdempotentElem 𝔪)

/-- The functor that takes an `A`-algebra to its ring of almost elements. -/
noncomputable def elementFunctor : CommAlgCat.{w} A ⥤ CommAlgCat.{max u w} A where
  obj B :=
    letI := baseAlgebra (A := A) V B
    CommAlgCat.of A (ElementRing h𝔪 B)
  map {B C} f :=
    letI := baseAlgebra (A := A) V B
    letI := baseAlgebra (A := A) V C
    haveI := isScalarTower_baseAlgebra (V := V) (A := A) B
    haveI := isScalarTower_baseAlgebra (V := V) (A := A) C
    CommAlgCat.ofHom (ElementRing.map f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor of almost elements inverts the almost isomorphisms. -/
theorem isInvertedBy_elementFunctor :
    (Ideal.almostIsoAlgebra (𝔪.map (algebraMap V A))).IsInvertedBy
      (elementFunctor.{w} (A := A) h𝔪) := by
  intro B C f hf
  let := baseAlgebra (A := A) V B
  let := baseAlgebra (A := A) V C
  have := isScalarTower_baseAlgebra (V := V) (A := A) B
  have := isScalarTower_baseAlgebra (V := V) (A := A) C
  have h1 : Function.Bijective (ElementRing.map f.hom : ElementRing h𝔪 B →ₐ[A] ElementRing h𝔪 C) :=
    ElementRing.map_bijective f.hom (fun x hx ε hε => hf.1 x hx _ (Ideal.mem_map_of_mem _ hε))
      fun y ε hε => hf.2 y _ (Ideal.mem_map_of_mem _ hε)
  exact (CommAlgCat.isoMk (AlgEquiv.ofBijective _ h1)).isIso_hom

include h𝔪 in
/-- If two `A`-algebras are isomorphic as almost algebras, there are almost isomorphisms from both
to one `A`-algebra. -/
theorem exists_almostIso_of_iso {B C : Type w} [CommRing B] [Algebra V B] [Algebra A B]
    [IsScalarTower V A B] [CommRing C] [Algebra V C] [Algebra A C] [IsScalarTower V A C]
    (e : (Ideal.almostificationAlgebra (𝔪.map (algebraMap V A))).obj (CommAlgCat.of A B) ≅
      (Ideal.almostificationAlgebra (𝔪.map (algebraMap V A))).obj (CommAlgCat.of A C)) :
    ∃ (D : Type (max u w)) (_ : CommRing D) (_ : Algebra V D) (_ : Algebra A D)
      (_ : IsScalarTower V A D) (f : B →ₐ[A] D) (g : C →ₐ[A] D),
      ((∀ x, f x = 0 → ∀ ε ∈ 𝔪, ε • x = 0) ∧ ∀ y, ∀ ε ∈ 𝔪, ∃ x, f x = ε • y) ∧
      (∀ x, g x = 0 → ∀ ε ∈ 𝔪, ε • x = 0) ∧ ∀ y, ∀ ε ∈ 𝔪, ∃ x, g x = ε • y := by
  obtain rfl : ‹Algebra V B› = baseAlgebra (A := A) V B :=
    Algebra.algebra_ext _ _ fun v => IsScalarTower.algebraMap_apply V A B v
  obtain rfl : ‹Algebra V C› = baseAlgebra (A := A) V C :=
    Algebra.algebra_ext _ _ fun v => IsScalarTower.algebraMap_apply V A C v
  let := baseAlgebra (A := A) V B
  let := baseAlgebra (A := A) V C
  let e' : ElementRing h𝔪 B ≃ₐ[A] ElementRing h𝔪 C := CommAlgCat.algEquivOfIso
    ((Localization.Construction.lift _ (isInvertedBy_elementFunctor.{w} (A := A) h𝔪)).mapIso e)
  have h1 (S : Type w) [CommRing S] [Algebra V S] [Algebra A S] [IsScalarTower V A S]
      (φ : ElementRing h𝔪 S) (ε : V) (hε : ε ∈ 𝔪) :
      ElementRing.constAlgHom A (φ ⟨ε, hε⟩) = ε • φ := by
    rw [Algebra.smul_def]
    exact ElementRing.constHom_apply_eq φ ⟨ε, hε⟩
  refine ⟨ElementRing h𝔪 C, inferInstance, inferInstance, inferInstance, inferInstance,
    e'.toAlgHom.comp (ElementRing.constAlgHom A), ElementRing.constAlgHom A,
    ⟨fun x hx ε hε => ?_, fun y ε hε => ?_⟩, fun x hx ε hε => ?_, fun y ε hε => ?_⟩
  · refine ElementRing.smul_eq_zero_of_constHom (h𝔪 := h𝔪) (e'.injective ?_) hε
    exact hx.trans (map_zero e').symm
  · refine ⟨e'.symm y ⟨ε, hε⟩, (congrArg e' (h1 B (e'.symm y) ε hε)).trans ?_⟩
    rw [← algebraMap_smul A ε (e'.symm y), map_smul, AlgEquiv.apply_symm_apply, algebraMap_smul]
  · exact ElementRing.smul_eq_zero_of_constHom (h𝔪 := h𝔪) hx hε
  · exact ⟨y ⟨ε, hε⟩, h1 C y ε hε⟩

end ComplementaryLemmas.Almost
