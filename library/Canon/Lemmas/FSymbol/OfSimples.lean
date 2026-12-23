/-
Realisations of multiplicity-free fusion rules by the simple objects of a semisimple locally
finite linear monoidal category over an algebraically closed field.
-/
import Canon.Lemmas.FSymbol.OfDecomposition
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# Realisations by simple objects

Let `C` be a semisimple locally finite `k`-linear monoidal category over an algebraically closed
field `k`, and `X : S → C` a family of simple objects containing exactly one object of each
isomorphism class of simple objects.

* `FSymbol.homOrthogonal_of_simple`, `FSymbol.exists_eq_smul_id_of_simple`,
  `FSymbol.nonempty_decomposition_of_simple`: the family is Hom-orthogonal with scalar
  endomorphisms, and every object is a finite direct sum of its members.
* `FSymbol.finrank_hom_of_iso`: `dim Hom(X u, Z)` for an object `Z` isomorphic to `X r`.
* `FSymbol.Realization.exists_of_simples`: if `dim Hom(X u, X s ⊗ X t)` is `1` when `N s t u`
  and `0` otherwise, and the label `e` of the unit object is a unit for `N`, then `X` underlies a
  unital realisation of the fusion rules `N` that generates `C`.
-/

namespace FSymbol

open CategoryTheory MonoidalCategory TensorCat CategoryTheory.Semisimple Module

universe w v u uS

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [IsLocallyFinite k C] {S : Type uS} (X : S → C)

omit [IsAlgClosed k] in
include k in
/-- Schur's lemma for a family of pairwise non-isomorphic simple objects: there are no non-zero
morphisms between different members. -/
theorem homOrthogonal_of_simple (hX : ∀ s, Simple (X s))
    (hinj : ∀ s t, Nonempty (X s ≅ X t) → s = t) : HomOrthogonal X := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  intro s t hst
  have key : ∀ f : X s ⟶ X t, f = 0 := by
    intro f
    by_contra hf
    have := hX s
    have := hX t
    have := isIso_of_hom_simple hf
    exact hst (hinj s t ⟨asIso f⟩)
  exact ⟨fun f f' => by rw [key f, key f']⟩

/-- Schur's lemma: the endomorphisms of a simple object are scalars. -/
theorem exists_eq_smul_id_of_simple (Z : C) [Simple Z] (f : Z ⟶ Z) : ∃ c : k, f = c • 𝟙 Z :=
  exists_eq_smul_id_of_surjective_algebraMap
    (IsLocallyFinite.bijective_algebraMap_end k Z).2 f

omit [IsAlgClosed k] in
include k in
/-- Every object of a semisimple locally finite category is a finite direct sum of members of a
family of objects that contains an isomorphic copy of every simple object. -/
theorem nonempty_decomposition_of_simple [IsSemisimple C]
    (hsurj : ∀ Z : C, Simple Z → ∃ s, Nonempty (Z ≅ X s)) (Y : C) :
    Nonempty (Decomposition X Y) := by
  obtain ⟨D⟩ := IsSemisimpleObject.nonempty_decomposition (exists_bicone_simple k Y)
  choose σ hσ using fun a : SimpleClass C => hsurj a.out inferInstance
  exact ⟨D.mapIso σ fun a => (hσ a).some⟩

/-- For a family `X` of pairwise non-isomorphic simple objects and an object `Z` isomorphic to
`X r`, the space of morphisms `X u ⟶ Z` has dimension `1` if `u = r` and `0` otherwise. -/
theorem finrank_hom_of_iso [DecidableEq S] (hX : ∀ s, Simple (X s))
    (hinj : ∀ s t, Nonempty (X s ≅ X t) → s = t) {Z : C} {r : S} (e : Z ≅ X r) (u : S) :
    finrank k (X u ⟶ Z) = if u = r then 1 else 0 := by
  rw [(Linear.homCongr k (Iso.refl (X u)) e).finrank_eq]
  exact finrank_hom_family (homOrthogonal_of_simple (k := k) X hX hinj)
    (fun s f => have := hX s; exists_eq_smul_id_of_simple (X s) f)
    (fun s => have := hX s; id_nonzero (X s)) u r

variable [MonoidalCategory C] [IsSemisimple C] [Fintype S] [DecidableEq S]
  {N : S → S → S → Prop}

/-- A family `X` of simple objects containing exactly one object of each isomorphism class of
simple objects underlies a unital realisation of the fusion rules `N` generating the category,
provided that `X e` is isomorphic to the unit object, that `e` is a unit for `N`, and that the
space of morphisms `X u ⟶ X s ⊗ X t` has dimension `1` if `N s t u` and `0` otherwise. -/
theorem Realization.exists_of_simples (hX : ∀ s, Simple (X s))
    (hinj : ∀ s t, Nonempty (X s ≅ X t) → s = t)
    (hsurj : ∀ Z : C, Simple Z → ∃ s, Nonempty (Z ≅ X s)) (e : S)
    (hunit : Nonempty (𝟙_ C ≅ X e))
    (hl : ∀ s t, N e s t ↔ s = t) (hr : ∀ s t, N s e t ↔ s = t)
    (hone : ∀ s t u, N s t u → finrank k (X u ⟶ X s ⊗ X t) = 1)
    (hzero : ∀ s t u, ¬N s t u → finrank k (X u ⟶ X s ⊗ X t) = 0) :
    ∃ (R : Realization k C N) (ε : 𝟙_ C ≅ R.X e),
      R.IsUnital e ε ∧ R.Generates ∧ R.X = X := by
  obtain ⟨R, rfl⟩ := Realization.exists_of_decomposition (N := N) X
    (homOrthogonal_of_simple (k := k) X hX hinj)
    (fun s f => have := hX s; exists_eq_smul_id_of_simple (X s) f)
    (fun s => have := hX s; id_nonzero (X s))
    (fun s t => nonempty_decomposition_of_simple (k := k) X hsurj _) hone hzero
  obtain ⟨ε⟩ := hunit
  obtain ⟨g, hg⟩ := R.exists_rescale_isUnital e ε hl hr
  exact ⟨R.rescale g, ε, hg,
    (R.generates_of_decomposition (nonempty_decomposition_of_simple (k := k) R.X hsurj)).rescale g,
    rfl⟩

end FSymbol
