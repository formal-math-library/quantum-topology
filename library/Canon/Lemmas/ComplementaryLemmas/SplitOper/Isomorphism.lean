/-
Isomorphisms of opers on the trivial torsor.
-/
import Canon.Lemmas.ComplementaryLemmas.SplitOper.Torus
import Canon.RepresentationTheory.GeometricLanglands.Oper.Nilpotent

/-!
# Isomorphisms of opers on the trivial torsor

An isomorphism of two opers on the trivial torsor changes the value of the connection form at a
character of the group by the logarithmic derivative of a function without zeros.  On the affine
line such functions are constant, so the values are the same.  For a torus this is the only
condition.  So the opers `d + l dt` on the affine line, for `l` in the Lie algebra of the torus, are
pairwise not isomorphic.

## Main results

* `ComplementaryLemmas.OperIsomorphism.exists_unit_of_iso`: isomorphic opers at a character.
* `ComplementaryLemmas.OperIsomorphism.nonempty_iso_iff`: isomorphic opers for a torus.
* `ComplementaryLemmas.OperIsomorphism.exists_eq_of_iso`: opers that are not isomorphic.
-/

noncomputable section

open TensorProduct HopfAlgebra RootPairing Coalgebra

universe u v w

namespace ComplementaryLemmas.OperIsomorphism

open TrivialTorsor SplitOper

section Character

variable {k A H : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing H] [HopfAlgebra k H]
  {g : H} (hg : IsGroupLikeElem k g)
include hg

/-- An automorphism of the trivial torsor multiplies a character by a function on the base. -/
theorem apply_character (f : A ⊗[k] H ≃ₐ[A] A ⊗[k] H) (hf : ∀ z, coaction k A H (f z) =
    ((f : A ⊗[k] H →ₗ[A] A ⊗[k] H).restrictScalars k).rTensor H (coaction k A H z)) :
    f (1 ⊗ₜ g) = augment k A H (f (1 ⊗ₜ g)) ⊗ₜ g := by
  have h := augment_coaction (f (1 ⊗ₜ g))
  rw [hf, coaction_tmul, hg.comul_eq_tmul_self] at h
  exact h.symm

end Character

variable {k : Type u} [Field k] [CharZero k] {A : Type v} [CommRing A] [Algebra k A] {H : Type w}
  [CommRing H] [HopfAlgebra k H] [Module.FaithfullyFlat k H]
  [Module.Invertible A (Derivation k A A)] {I : Ideal H} {κ κ' : Type*}
  {O : Oper (torsor k A H) I κ} {O' : Oper (torsor k A H) I κ'}
  {s s' : Derivation k A A →ₗ[A] A ⊗[k] PointDerivation k H}

theorem coe_toLinearMap (hO : O.toHConnection = connection 1 s) (ξ : Derivation k A A) :
    (O.toLinearMap ξ : Derivation k (A ⊗[k] H) (A ⊗[k] H)) = field (s ξ, algebraMap k A 1 • ξ) := by
  rw [hO]
  rfl

/-- The logarithmic derivative of the function by which an isomorphism of opers multiplies a
character. -/
theorem derivation_augment (hO : O.toHConnection = connection 1 s)
    (hO' : O'.toHConnection = connection 1 s') (f : Oper.Iso O O') {g : H}
    (hg : IsGroupLikeElem k g) (ξ : Derivation k A A) :
    ξ (augment k A H (f.toEquiv (1 ⊗ₜ g))) =
      (form (s ξ) g - form (s' ξ) g) * augment k A H (f.toEquiv (1 ⊗ₜ g)) := by
  have h1 := f.map_conn ξ (1 ⊗ₜ g)
  rw [coe_toLinearMap hO, coe_toLinearMap hO', apply_character hg f.toEquiv f.map_coaction,
    field_character hg, field_character hg, map_one, one_smul, Derivation.map_one_eq_zero, one_mul,
    zero_sub] at h1
  have h2 : (-form (s' ξ) g) ⊗ₜ[k] g = (-form (s' ξ) g) • ((1 : A) ⊗ₜ[k] g) := by
    rw [smul_tmul', smul_eq_mul, mul_one]
  have h3 := congrArg (augment k A H) h1
  rw [h2, map_smul, map_smul, augment_tmul, hg.counit_eq_one, one_smul, smul_eq_mul] at h3
  linear_combination h3

/-- **Isomorphic opers** on the trivial torsor differ, at every character of the group, by the
logarithmic derivative of a function without zeros. -/
theorem exists_unit_of_iso (hO : O.toHConnection = connection 1 s)
    (hO' : O'.toHConnection = connection 1 s') (f : Oper.Iso O O') {g : H}
    (hg : IsGroupLikeElem k g) :
    ∃ u : Aˣ, ∀ ξ : Derivation k A A, ξ (u : A) = (form (s ξ) g - form (s' ξ) g) * u := by
  obtain ⟨u, hu⟩ : IsUnit (augment k A H (f.toEquiv (1 ⊗ₜ g))) :=
    (((hg.isUnit.map (Algebra.TensorProduct.includeRight (R := k) (A := A))).map f.toEquiv).map
      (augment k A H))
  exact ⟨u, fun ξ ↦ hu ▸ derivation_augment hO hO' f hg ξ⟩

section AffineLine

open Polynomial

variable [Module.Invertible k[X] (Derivation k k[X] k[X])] {O : Oper (torsor k k[X] H) I κ}
  {O' : Oper (torsor k k[X] H) I κ'}
  {s s' : Derivation k k[X] k[X] →ₗ[k[X]] k[X] ⊗[k] PointDerivation k H}

/-- Isomorphic opers on the affine line agree at the characters of the group. -/
theorem form_eq_of_iso (hO : O.toHConnection = connection 1 s)
    (hO' : O'.toHConnection = connection 1 s') (f : Oper.Iso O O') {g : H}
    (hg : IsGroupLikeElem k g) (ξ : Derivation k k[X] k[X]) : form (s ξ) g = form (s' ξ) g := by
  obtain ⟨u, hu⟩ := exists_unit_of_iso hO hO' f hg
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.1 u.isUnit
  have h := hu ξ
  rw [← hr, ← Polynomial.algebraMap_eq, Derivation.map_algebraMap, Polynomial.algebraMap_eq,
    hr] at h
  exact sub_eq_zero.1 ((Units.mul_left_eq_zero u).1 h.symm)

end AffineLine

section Torus

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {Z : Type u} [AddCommGroup Z]
  [Module.Free ℤ Z] [Module.Finite ℤ Z] [Module.FaithfullyFlat k (AddMonoidAlgebra k Z)]
  {A : Type w} [CommRing A] [Algebra k A] [Module.Invertible A (Derivation k A A)]
  {s s' : Derivation k A A →ₗ[A] A ⊗[k] PointDerivation k (AddMonoidAlgebra k Z)}
  {O O' : Oper (torsor k A (AddMonoidAlgebra k Z))
    ((torusDecomposition k Z).borelIdeal (MainEquivalence.torusBase Z)) PEmpty.{1}}

/-- **Opers for a torus** are isomorphic exactly when their connections differ by a gauge
transformation by a map from the curve to the torus. -/
theorem nonempty_iso_iff (hO : O.toHConnection = connection 1 s)
    (hO' : O'.toHConnection = connection 1 s') (hB : O.bBundle = torusStructure k Z A)
    (hB' : O'.bBundle = torusStructure k Z A) :
    Nonempty (Oper.Iso O O') ↔ ∃ u : Multiplicative Z →* Aˣ, ∀ (ξ : Derivation k A A) (z : Z),
      ξ (u (.ofAdd z) : A) = (form (s ξ) (AddMonoidAlgebra.single z 1) -
        form (s' ξ) (AddMonoidAlgebra.single z 1)) * u (.ofAdd z) := by
  have hg (z : Z) : IsGroupLikeElem k (AddMonoidAlgebra.single z (1 : k)) :=
    AddMonoidAlgebra.isGroupLikeElem_single_one z
  constructor
  · rintro ⟨f⟩
    let v : Multiplicative Z →* A :=
      { toFun z := augment k A (AddMonoidAlgebra k Z) (f.toEquiv (1 ⊗ₜ .single z.toAdd 1))
        map_one' := by
          rw [toAdd_one, ← AddMonoidAlgebra.one_def, ← Algebra.TensorProduct.one_def, map_one,
            map_one]
        map_mul' y z := by
          rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
            AddMonoidAlgebra.single_mul_single, one_mul, toAdd_mul] }
    exact ⟨v.toHomUnits, fun ξ z => derivation_augment hO hO' f (hg z) ξ⟩
  · rintro ⟨u, hu⟩
    let φ := (gaugeHom k u).toLinearMap.restrictScalars k
    let δ := (coaction k A (AddMonoidAlgebra k Z)).toLinearMap.restrictScalars k
    have h1 : δ ∘ₗ φ = φ.rTensor _ ∘ₗ δ := ext_character fun a z => by
      change coaction k A _ (gaugeHom k u _) = φ.rTensor _ (coaction k A _ _)
      rw [gaugeHom_tmul, coaction_tmul, coaction_tmul, (hg z).comul_eq_tmul_self]
      exact congrArg (· ⊗ₜ[k] _) (gaugeHom_tmul u a z).symm
    have h2 (ξ : Derivation k A A) : (field (s ξ, ξ)).toLinearMap ∘ₗ φ =
        φ ∘ₗ (field (s' ξ, ξ)).toLinearMap := ext_character fun a z => by
      change field _ (gaugeHom k u _) = gaugeHom k u (field _ _)
      rw [gaugeHom_tmul, field_character (hg z), field_character (hg z), gaugeHom_tmul,
        Derivation.leibniz, hu, smul_eq_mul, smul_eq_mul]
      congr 1
      ring
    refine ⟨⟨gaugeEquiv k u, LinearMap.congr_fun h1, fun p => ?_, fun ξ p => ?_⟩⟩
    · rw [hB, hB', ideal_torusStructure, Ideal.mem_bot, Ideal.mem_bot,
        EmbeddingLike.map_eq_zero_iff]
    · rw [coe_toLinearMap hO, coe_toLinearMap hO', map_one, one_smul]
      exact LinearMap.congr_fun (h2 ξ) p

variable (k Z) in
open Polynomial in
/-- **Opers that are not isomorphic**: on the affine line the connections `d + l dt` on the trivial
torsor of a torus, for `l` in its Lie algebra, are opers, and different `l` give opers that are not
isomorphic. -/
theorem exists_eq_of_iso [Module.Invertible k[X] (Derivation k k[X] k[X])] :
    ∃ O : (Z →+ k) → Oper (torsor k k[X] (AddMonoidAlgebra k Z))
      ((torusDecomposition k Z).borelIdeal (MainEquivalence.torusBase Z)) PEmpty.{1},
      (∀ l, (O l).toHConnection = connection 1 (formOf (bijective_smul_derivative k)
        (1 ⊗ₜ torusLie (BialgHom.id k (AddMonoidAlgebra k Z)) l))) ∧
      ∀ l l', Nonempty (Oper.Iso (O l) (O l')) → l = l' := by
  let s (l : Z →+ k) := formOf (bijective_smul_derivative k)
    ((1 : k[X]) ⊗ₜ[k] torusLie (BialgHom.id k (AddMonoidAlgebra k Z)) l)
  choose O hO _ using fun l ↦ exists_torusOper k Z (s l)
  refine ⟨O, hO, fun l l' ⟨f⟩ ↦ AddMonoidHom.ext fun z ↦ ?_⟩
  have h1 := form_eq_of_iso (hO l) (hO l') f (AddMonoidAlgebra.isGroupLikeElem_single_one z)
    derivative'
  have h2 (l : Z →+ k) : form (s l derivative') (AddMonoidAlgebra.single z 1) = C (l z) := by
    simp only [s, formOf_apply, form_tmul, toForm_torusLie]
    rw [one_mul, BialgHom.id_apply, characterForm_single, one_mul]
    rfl
  rw [h2, h2] at h1
  exact C_injective h1

end Torus

end ComplementaryLemmas.OperIsomorphism
