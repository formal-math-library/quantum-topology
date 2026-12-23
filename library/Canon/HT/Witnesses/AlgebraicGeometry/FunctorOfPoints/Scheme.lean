import Canon.AlgebraicGeometry.FunctorOfPoints.Scheme
import Canon.AlgebraicGeometry.FunctorOfPoints.Scheme.Sanity
import Mathlib.Algebra.Polynomial.AlgebraMap

universe v u

open CategoryTheory Opposite IsLocalization Localization

namespace HT.Witnesses.AlgebraicGeometry.FunctorOfPoints.Scheme

open _root_.AlgebraicGeometry.FunctorOfPoints

section Glue

variable {A : Type v} [CommRing A] {ι : Type*} (a : ι → A)

/-- The `A`-algebra map `A[c⁻¹] → A[d⁻¹]` for `c = d`. -/
noncomputable def castHom {c d : A} (h : c = d) : Away c →ₐ[A] Away d := by
  subst h
  exact AlgHom.id A _

/-- `A[c⁻¹] → A[(cd)⁻¹]` as an `A`-algebra map. -/
noncomputable def awayRightₐ (c d : A) : Away c →ₐ[A] Away (c * d) :=
  { Away.awayToAwayRight (P := Away (c * d)) c d with
    commutes' := fun r => Away.awayToAwayRight_eq c d r }

/-- `A[d⁻¹] → A[(cd)⁻¹]` as an `A`-algebra map. -/
noncomputable def awayLeftₐ (c d : A) : Away d →ₐ[A] Away (c * d) :=
  { Away.awayToAwayLeft (P := Away (c * d)) d c with
    commutes' := fun r => Away.awayToAwayLeft_eq d c r }

/-- The localisations `A → A[aᵢ⁻¹]` are jointly injective when the `aᵢ` generate `A`. -/
theorem eq_of_algebraMap_eq (hspan : Ideal.span (Set.range a) = ⊤) {r r' : A}
    (h : ∀ i, algebraMap A (Away (a i)) r = algebraMap A (Away (a i)) r') : r = r' := by
  apply algebraMap_injective_of_span_eq_top (Set.range a) hspan
  funext c
  obtain ⟨_, i, rfl⟩ := c
  exact h i

/-- Gluing for an indexed family of basic opens, with compatibility tested on every pair
of `A`-algebra maps out of `A[aᵢ⁻¹]` and `A[aⱼ⁻¹]` into a common `A`-algebra. -/
theorem exists_algebraMap_eq (hspan : Ideal.span (Set.range a) = ⊤) (f : ∀ i, Away (a i))
    (h : ∀ i j (C : Type v) [CommRing C] [Algebra A C] (φ : Away (a i) →ₐ[A] C)
      (ψ : Away (a j) →ₐ[A] C), φ (f i) = ψ (f j)) :
    ∃ r : A, ∀ i, algebraMap A (Away (a i)) r = f i := by
  let g : ∀ c : Set.range a, Away c.1 := fun c => castHom c.2.choose_spec (f c.2.choose)
  have hg : ∀ (c d : A) (i j : ι) (hi : a i = c) (hj : a j = d),
      Away.awayToAwayRight (P := Away (c * d)) c d (castHom hi (f i)) =
        Away.awayToAwayLeft d c (castHom hj (f j)) := by
    intro c d i j hi hj
    subst hi hj
    exact h i j _ (awayRightₐ (a i) (a j)) (awayLeftₐ (a i) (a j))
  obtain ⟨r, hr, -⟩ := existsUnique_algebraMap_eq_of_span_eq_top (Set.range a) hspan g
    (fun c d => hg _ _ _ _ _ _)
  refine ⟨r, fun i => ?_⟩
  have hi : a (Set.mem_range_self (f := a) i).choose = a i :=
    (Set.mem_range_self (f := a) i).choose_spec
  rw [hr ⟨a i, Set.mem_range_self i⟩]
  exact (h i _ _ (AlgHom.id A _) (castHom hi)).symm

end Glue

section Sheaf

variable {R : Type u} [CommRing R]

/-- Every affine scheme `Spec B` is a sheaf in the Zariski topology. -/
theorem isZariskiSheaf_coyoneda (B : CommAlgCat.{v} R) :
    IsZariskiSheaf (coyoneda.obj (op B)) := by
  intro A n a ha
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  have hspan : Ideal.span (Set.range a) = ⊤ :=
    (Ideal.eq_top_iff_one _).2
      (ha ▸ Submodule.sum_mem _ fun i _ => Ideal.subset_span ⟨i, rfl⟩)
  let y : ∀ i, B →ₐ[R] Away (a i) := fun i => (x i : B ⟶ CommAlgCat.of R (Away (a i))).hom
  have hcomp : ∀ (b : B) i j (C : Type v) [CommRing C] [Algebra A C] (φ : Away (a i) →ₐ[A] C)
      (ψ : Away (a j) →ₐ[A] C), φ (y i b) = ψ (y j b) := by
    intro b i j C _ _ φ ψ
    let _ : Algebra R C := ((algebraMap A C).comp (algebraMap R A)).toAlgebra
    have : IsScalarTower R A C := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have key := hx i j (op (CommAlgCat.of R C)) (CommAlgCat.ofHom (φ.restrictScalars R)).op
      (CommAlgCat.ofHom (ψ.restrictScalars R)).op (by
        apply Quiver.Hom.unop_inj
        ext c
        change φ (algebraMap A _ c) = ψ (algebraMap A _ c)
        rw [φ.commutes, ψ.commutes])
    exact congrArg (fun g : B ⟶ CommAlgCat.of R C => g.hom b) key
  choose r hr using fun b : B => exists_algebraMap_eq a hspan (fun i => y i b) (hcomp b)
  have hinj : ∀ {s s' : A}, (∀ i, algebraMap A (Away (a i)) s = algebraMap A _ s') → s = s' :=
    fun h => eq_of_algebraMap_eq a hspan h
  let t : B →ₐ[R] A :=
    { toFun := r
      map_one' := hinj fun i => by rw [hr, map_one, map_one]
      map_mul' := fun b b' => hinj fun i => by rw [hr, map_mul, map_mul, hr, hr]
      map_zero' := hinj fun i => by rw [hr, map_zero, map_zero]
      map_add' := fun b b' => hinj fun i => by rw [hr, map_add, map_add, hr, hr]
      commutes' := fun c => hinj fun i => by
        rw [hr, AlgHom.commutes, ← IsScalarTower.algebraMap_apply] }
  refine ⟨CommAlgCat.ofHom t, fun i => ?_, fun t' ht' => ?_⟩
  · change CommAlgCat.ofHom t ≫ _ = x i
    ext b
    exact hr b i
  · refine CommAlgCat.hom_ext (AlgHom.ext fun b => ?_)
    apply hinj
    intro i
    rw [show (CommAlgCat.ofHom t).hom b = r b from rfl, hr]
    exact congrArg (fun g : B ⟶ CommAlgCat.of R (Away (a i)) => g.hom b) (ht' i)

/-- Every affine scheme `Spec B` is a scheme over `R`. -/
theorem isScheme_coyoneda (B : CommAlgCat.{v} R) : IsScheme (coyoneda.obj (op B)) :=
  (isScheme_coyoneda_iff B).2 (isZariskiSheaf_coyoneda B)

end Sheaf

/-- The affine line `𝔸¹_ℤ = Spec ℤ[X]`, the functor `A ↦ A` of points, is a scheme over `ℤ`:
an instance of Goerss's Definition 1.1 (every `Spec B` is a scheme) at `B = ℤ[X]`. -/
theorem isScheme_affineLine :
    IsScheme (coyoneda.obj (op (CommAlgCat.of ℤ (Polynomial ℤ)))) :=
  isScheme_coyoneda _

end HT.Witnesses.AlgebraicGeometry.FunctorOfPoints.Scheme

