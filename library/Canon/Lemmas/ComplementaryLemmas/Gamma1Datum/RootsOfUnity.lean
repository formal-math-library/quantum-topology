import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Unramified.Basic

/-!
# The group scheme of roots of unity

Over a ring in which `N` is invertible the group scheme `μ_N` is unramified. So a morphism from `μ_N`
to a separated scheme is a closed immersion when it is injective on geometric points.
-/

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace ComplementaryLemmas

variable (A : Type u) [CommRing A] {N : ℕ}

/-- `A[ℤ/N]` is unramified over `A` if `N` is invertible in `A`. -/
theorem formallyUnramified_monoidAlgebra (hN : IsUnit (N : A)) :
    Algebra.FormallyUnramified A (MonoidAlgebra A (Multiplicative (ZMod N))) := by
  refine ⟨?_⟩
  set S := MonoidAlgebra A (Multiplicative (ZMod N))
  set D := KaehlerDifferential.D A S
  have hg (g : Multiplicative (ZMod N)) : D (MonoidAlgebra.of A _ g) = 0 := by
    have h1 : (MonoidAlgebra.of A (Multiplicative (ZMod N)) g) ^ N = 1 := by
      rw [← map_pow, ← ofAdd_toAdd g, ← ofAdd_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
        ofAdd_zero, map_one]
    have h2 := congrArg D h1
    rw [Derivation.map_one_eq_zero, Derivation.leibniz_pow] at h2
    rw [← Nat.cast_smul_eq_nsmul A, hN.smul_eq_zero] at h2
    exact (((Group.isUnit g).map (MonoidAlgebra.of A _)).pow (N - 1)).smul_eq_zero.1 h2
  have hD (x : S) : D x = 0 := by
    induction x using MonoidAlgebra.induction_on with
    | of g => exact hg g
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | smul a x hx => rw [Derivation.map_smul, hx, smul_zero]
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hx : x ∈ Submodule.span S (Set.range D) :=
    (KaehlerDifferential.span_range_derivation A S).symm ▸ Submodule.mem_top
  refine Submodule.span_induction ?_ rfl (fun _ _ _ _ h h' => ?_) (fun a _ _ h => ?_) hx
  · rintro _ ⟨y, rfl⟩
    exact hD y
  · rw [h, h', add_zero]
  · rw [h, smul_zero]

/-- `A[ℤ/N]` is finite over `A` if `N` is invertible in `A`. -/
theorem finite_monoidAlgebra (hN : IsUnit (N : A)) :
    Module.Finite A (MonoidAlgebra A (Multiplicative (ZMod N))) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · have := Module.subsingleton A (MonoidAlgebra A (Multiplicative (ZMod N)))
    infer_instance
  · have : NeZero N := ⟨by rintro rfl; exact not_isUnit_zero (Nat.cast_zero (R := A) ▸ hN)⟩
    exact .equiv (MonoidAlgebra.coeffLinearEquiv A).symm

/-- A morphism of `S`-schemes from a finite unramified scheme to a separated one is a closed immersion
if it is injective on geometric points. -/
theorem isClosedImmersion_of_injective {S : Scheme.{u}} {X Y : Over S} [IsFinite X.hom]
    [FormallyUnramified X.hom] [IsSeparated Y.hom] (f : X ⟶ Y)
    (hf : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      Function.Injective fun x : Over.mk s ⟶ X => x ≫ f) :
    IsClosedImmersion f.left := by
  have hX : f.left ≫ Y.hom = X.hom := Over.w f
  have : IsFinite (f.left ≫ Y.hom) := by rwa [hX]
  have : FormallyUnramified (f.left ≫ Y.hom) := by rwa [hX]
  have : IsFinite f.left := .of_comp f.left Y.hom
  have : FormallyUnramified f.left := .of_comp f.left Y.hom
  have : UniversallyInjective f.left := by
    refine ((tfae_universallyInjective f.left).out 0 1).2 ?_
    intro K _ g₁ g₂ hg
    have hw : g₂ ≫ X.hom = g₁ ≫ X.hom := by
      rw [← hX, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ Y.hom) hg.symm
    let i : Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of K) :=
      Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
    obtain ⟨_, _⟩ : Flat i ∧ Surjective i := (flat_and_surjective_SpecMap_iff _).2
      (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance)
    have : Epi i := Flat.epi_of_flat_of_surjective i
    rw [← cancel_epi i]
    have key := hf (AlgebraicClosure K) (i ≫ g₁ ≫ X.hom)
      (a₁ := Over.homMk (i ≫ g₁) (Category.assoc _ _ _))
      (a₂ := Over.homMk (i ≫ g₂) ((Category.assoc _ _ _).trans (congrArg (i ≫ ·) hw)))
      (Over.OverMorphism.ext ((Category.assoc _ _ _).trans
        ((congrArg (i ≫ ·) hg).trans (Category.assoc _ _ _).symm)))
    exact congrArg (·.left) key
  have : Surjective (pullback.diagonal f.left) := (UniversallyInjective.iff_diagonal f.left).1 this
  have : IsIso (pullback.diagonal f.left) :=
    (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨inferInstance, this⟩
  exact (IsClosedImmersion.iff_isFinite_and_mono f.left).2
    ⟨inferInstance, (pullback.isIso_diagonal_iff f.left).1 inferInstance⟩

/-- The scheme `μ_N` over `Spec A`. -/
noncomputable abbrev rootsOfUnity (N : ℕ) : Over (Spec (.of A)) :=
  (Spec (.of (MonoidAlgebra A (Multiplicative (ZMod N))))).asOver (Spec (.of A))

/-- `μ_N` is finite over `Spec A` if `N` is invertible in `A`. -/
theorem isFinite_rootsOfUnity (hN : IsUnit (N : A)) : IsFinite (rootsOfUnity A N).hom :=
  (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 (finite_monoidAlgebra A hN))

/-- `μ_N` is unramified over `Spec A` if `N` is invertible in `A`. -/
theorem formallyUnramified_rootsOfUnity (hN : IsUnit (N : A)) :
    FormallyUnramified (rootsOfUnity A N).hom :=
  HasRingHomProperty.Spec_iff.2
    (RingHom.formallyUnramified_algebraMap.2 (formallyUnramified_monoidAlgebra A hN))

end ComplementaryLemmas
