/-
Projective space over a ring, as a Proj, and immersions of affine schemes of finite type into it.
-/
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Projective space over a ring

`projectiveSpaceRing n A` is `Proj` of the polynomial ring in `n + 1` variables with its grading by
degree. It is proper over `Spec A`, and every affine scheme of finite type over `A` has an
immersion into one of them, through the chart where the first variable is invertible.
-/

open CategoryTheory HomogeneousLocalization MvPolynomial

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry

variable (n : ℕ) (A : Type u) [CommRing A]

/-- Projective `n`-space over a ring, as `Proj` of the polynomial ring in `n + 1` variables. -/
noncomputable abbrev projectiveSpaceRing : Scheme.{u} :=
  Proj (homogeneousSubmodule (Fin (n + 1)) A)

/-- The structure map of projective space to the spectrum of the base ring. -/
noncomputable def projectiveSpaceToBase : projectiveSpaceRing n A ⟶ Spec (.of A) :=
  Proj.toSpecZero (homogeneousSubmodule (Fin (n + 1)) A) ≫
    Spec.map (CommRingCat.ofHom (algebraMap A (homogeneousSubmodule (Fin (n + 1)) A 0)))

/-- Projective space is proper over its base ring. -/
instance isProper_projectiveSpaceToBase : IsProper (projectiveSpaceToBase n A) := by
  have : IsScalarTower A (homogeneousSubmodule (Fin (n + 1)) A 0) (MvPolynomial (Fin (n + 1)) A) :=
    IsScalarTower.of_algebraMap_eq (R := A) (S := homogeneousSubmodule (Fin (n + 1)) A 0)
      (A := MvPolynomial (Fin (n + 1)) A) fun _ => rfl
  have : Algebra.FiniteType (homogeneousSubmodule (Fin (n + 1)) A 0)
      (MvPolynomial (Fin (n + 1)) A) :=
    Algebra.FiniteType.of_restrictScalars_finiteType A _ _
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap A (homogeneousSubmodule (Fin (n + 1)) A 0)))) := by
    refine IsClosedImmersion.spec_of_surjective _ fun p => ?_
    obtain ⟨a, ha⟩ := Submodule.mem_one.mp
      ((homogeneousSubmodule_zero (σ := Fin (n + 1)) (R := A)).le p.2)
    exact ⟨a, Subtype.ext ha⟩
  unfold projectiveSpaceToBase
  infer_instance

variable {n A}

/-- A finitely generated algebra is a quotient of the ring of the first standard chart of
projective space, compatibly with the base ring. -/
theorem exists_away_surjective {B : Type u} [CommRing B] [Algebra A B]
    (f : MvPolynomial (Fin n) A →ₐ[A] B) (hf : Function.Surjective f) :
    ∃ φ : Away (homogeneousSubmodule (Fin (n + 1)) A) (X (0 : Fin (n + 1))) →+* B,
      Function.Surjective φ ∧
        (φ.comp (fromZeroRingHom _ _)).comp (algebraMap A _) = algebraMap A B := by
  let 𝒜 := homogeneousSubmodule (Fin (n + 1)) A
  let x₀ : MvPolynomial (Fin (n + 1)) A := X 0
  have hx₀ : x₀ ∈ 𝒜 1 := isHomogeneous_X A 0
  let e : MvPolynomial (Fin (n + 1)) A →ₐ[A] B := aeval (Fin.cons 1 fun i => f (X i))
  have he : e x₀ * 1 = 1 := by simp [e, x₀]
  let L : Localization.Away x₀ →+* B :=
    Localization.awayLift e.toRingHom x₀ (isUnit_iff_exists_inv.mpr ⟨1, he⟩)
  let φ : Away 𝒜 x₀ →+* B := L.comp (algebraMap (Away 𝒜 x₀) (Localization.Away x₀))
  have hmk (m : ℕ) (p : MvPolynomial (Fin (n + 1)) A) (hp : p ∈ 𝒜 (m • 1)) :
      φ (Away.mk 𝒜 hx₀ m p hp) = e p := by
    rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk]
    exact (Localization.awayLift_mk e.toRingHom x₀ p 1 he m).trans (by simp)
  have hzero : (φ.comp (fromZeroRingHom 𝒜 _)).comp (algebraMap A (𝒜 0)) = algebraMap A B := by
    refine RingHom.ext fun a => ?_
    have h1 : fromZeroRingHom 𝒜 (Submonoid.powers x₀) (algebraMap A (𝒜 0) a) =
        Away.mk 𝒜 hx₀ 0 (C a) (by rw [zero_smul]; exact isHomogeneous_C _ a) := by
      refine HomogeneousLocalization.val_injective _ ?_
      rw [Away.val_mk]
      rfl
    rw [RingHom.comp_apply, RingHom.comp_apply, h1, hmk]
    simp [e]
  refine ⟨φ, ?_, hzero⟩
  let ψ : MvPolynomial (Fin n) A →+* Away 𝒜 x₀ :=
    eval₂Hom ((fromZeroRingHom 𝒜 _).comp (algebraMap A (𝒜 0)))
      fun i => Away.mk 𝒜 hx₀ 1 (X i.succ) (by rw [one_smul]; exact isHomogeneous_X A _)
  have hψ : φ.comp ψ = f.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_
    · rw [RingHom.comp_apply, show ψ (C a) =
        fromZeroRingHom 𝒜 _ (algebraMap A (𝒜 0) a) from eval₂Hom_C _ _ a]
      exact (DFunLike.congr_fun hzero a).trans (f.commutes a).symm
    · rw [RingHom.comp_apply, eval₂Hom_X', hmk]
      simp [e]
  intro b
  obtain ⟨p, rfl⟩ := hf b
  exact ⟨ψ p, DFunLike.congr_fun hψ p⟩

/-- An affine scheme of finite type over a ring has an immersion into some projective space over
that ring. -/
theorem exists_isImmersion_projectiveSpace {Y : Scheme.{u}} [IsAffine Y] (s : Y ⟶ Spec (.of A))
    [LocallyOfFiniteType s] :
    ∃ (n : ℕ) (g : Y ⟶ projectiveSpaceRing n A),
      IsImmersion g ∧ g ≫ projectiveSpaceToBase n A = s := by
  let φ : CommRingCat.of A ⟶ Γ(Y, ⊤) := Spec.preimage (Y.isoSpec.inv ≫ s)
  have hs : s = Y.isoSpec.hom ≫ Spec.map φ := by simp [φ]
  have hft : φ.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), Spec.map_preimage]
    infer_instance
  let _ : Algebra A Γ(Y, ⊤) := RingHom.toAlgebra φ.hom
  have hfin : Algebra.FiniteType A Γ(Y, ⊤) := hft
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hfin
  obtain ⟨ψ, hψ, hψA⟩ := exists_away_surjective f hf
  have hX : (X 0 : MvPolynomial (Fin (n + 1)) A) ∈ homogeneousSubmodule (Fin (n + 1)) A 1 :=
    isHomogeneous_X A 0
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom ψ)) :=
    IsClosedImmersion.spec_of_surjective _ hψ
  refine ⟨n, Y.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ψ) ≫
    Proj.awayι (homogeneousSubmodule (Fin (n + 1)) A) (X 0) hX one_pos,
    inferInstance, ?_⟩
  rw [projectiveSpaceToBase, Category.assoc, Category.assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, hs]
  congr 2
  exact CommRingCat.hom_ext hψA

end AlgebraicGeometry
