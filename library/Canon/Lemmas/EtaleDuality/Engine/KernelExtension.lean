import Canon.Lemmas.GeometricCanonicalBasis.Duality.SelfExtension
import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# Natural extensions from nilpotent endomorphisms

Let `D` be an endomorphism of a functor `P` from an abelian category to itself. Suppose that the
kernel of `D` is the identity functor and that it is contained in the image of `D`. Then the inverse
image of the kernel under `D` is an extension of the identity functor by itself.

## Main definitions

* `SelfExtension.ofKernel`: this extension.
-/

open CategoryTheory Category Limits

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis.SelfExtension

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

variable {A : Type*} [Category* A] [Abelian A] {P : A ⥤ A} [P.Additive] {D : P ⟶ P}
  {i : ∀ K, K ⟶ P.obj K} (hi : ∀ {K L : A} (f : K ⟶ L), f ≫ i L = i K ≫ P.map f)

/-- The inverse image of the identity functor under an endomorphism `D` of a functor that contains
it. -/
@[simps]
def kernelFunctor (D : P ⟶ P) : A ⥤ A where
  obj K := pullback (D.app K) (i K)
  map {K L} f := pullback.lift (pullback.fst _ _ ≫ P.map f) (pullback.snd _ _ ≫ f) (by
    rw [assoc, assoc, D.naturality, hi, pullback.condition_assoc])
  map_comp f g := by
    refine pullback.hom_ext ?_ ?_ <;> simp

instance : (kernelFunctor hi D).Additive where
  map_add {K L f g} := by
    refine pullback.hom_ext ?_ ?_ <;> simp [Preadditive.add_comp]

variable (h₀ : ∀ K, i K ≫ D.app K = 0) [∀ K, Mono (i K)]
  (h₁ : ∀ K, (ShortComplex.mk _ _ (h₀ K)).Exact) (h₂ : ∀ K, i K ≫ cokernel.π (D.app K) = 0)

/-- Let `D` be an endomorphism of a functor whose kernel is the identity functor and contained in
the image. The inverse image of the kernel is an extension of the identity functor by itself. -/
@[simps functor]
def ofKernel : SelfExtension A where
  functor := kernelFunctor hi D
  additive := inferInstance
  ι :=
    { app K := pullback.lift (i K) 0 ((h₀ K).trans zero_comp.symm)
      naturality K L f := by
        refine pullback.hom_ext ?_ ?_ <;> simp [hi] }
  π := { app K := pullback.snd _ _ }
  comp_eq_zero K := pullback.lift_snd _ _ _
  shortExact K :=
    { exact := by
        rw [ShortComplex.exact_iff_exact_up_to_refinements]
        intro B x hx
        replace hx : x ≫ pullback.snd (D.app K) (i K) = 0 := hx
        obtain ⟨B', q, hq, a, ha⟩ := (h₁ K).exact_up_to_refinements
          (x ≫ pullback.fst (D.app K) (i K)) (by
            change (x ≫ pullback.fst _ _) ≫ D.app K = 0
            rw [assoc, pullback.condition, reassoc_of% hx, zero_comp])
        exact ⟨B', q, hq, a, pullback.hom_ext (by simpa using ha) (by simp [hx])⟩
      mono_f := by
        have : Mono (pullback.lift (i K) 0 ((h₀ K).trans zero_comp.symm) ≫
            pullback.fst (D.app K) (i K)) := by
          rw [pullback.lift_fst]
          infer_instance
        exact mono_of_mono _ (pullback.fst (D.app K) (i K))
      epi_g := by
        refine (epi_iff_surjective_up_to_refinements _).2 fun B (c : B ⟶ K) ↦ ?_
        obtain ⟨B', q, hq, x, hx⟩ := ((ShortComplex.mk _ _ (cokernel.condition
          (D.app K))).exact_of_g_is_cokernel (cokernelIsCokernel _)).exact_up_to_refinements
            (c ≫ i K) (by rw [assoc, h₂, comp_zero])
        exact ⟨B', q, hq, pullback.lift x (q ≫ c) (by rw [assoc]; exact hx.symm), by simp⟩ }

section Functor

variable {B : Type*} [Category* B] [Abelian B] {Q : B ⥤ B} [Q.Additive] {D' : Q ⟶ Q}
  {j : ∀ K, K ⟶ Q.obj K} (hj : ∀ {K L : B} (f : K ⟶ L), f ≫ j L = j K ≫ Q.map f)
  (h₀' : ∀ K, j K ≫ D'.app K = 0) [∀ K, Mono (j K)]
  (h₁' : ∀ K, (ShortComplex.mk _ _ (h₀' K)).Exact) (h₂' : ∀ K, j K ≫ cokernel.π (D'.app K) = 0)
  {R : B ⥤ A} [R.Additive] [PreservesFiniteLimits R] (θ : R ⋙ P ⟶ Q ⋙ R)
  (hθ : ∀ K, i (R.obj K) ≫ θ.app K = R.map (j K))
  (hD : ∀ K, D.app (R.obj K) ≫ θ.app K = θ.app K ≫ R.map (D'.app K))

include hθ hD in
/-- A left exact functor that is compatible with the endomorphisms is compatible with the
extensions. -/
theorem exists_ofKernel_map : ∃ θ' : R ⋙ (ofKernel hi h₀ h₁ h₂).functor ⟶
    (ofKernel hj h₀' h₁' h₂').functor ⋙ R,
      (∀ K, (ofKernel hi h₀ h₁ h₂).ι.app (R.obj K) ≫ θ'.app K =
        R.map ((ofKernel hj h₀' h₁' h₂').ι.app K)) ∧
      ∀ K, θ'.app K ≫ R.map ((ofKernel hj h₀' h₁' h₂').π.app K) =
        (ofKernel hi h₀ h₁ h₂).π.app (R.obj K) := by
  have h (K : B) := (IsPullback.of_hasPullback (D'.app K) (j K)).map R
  let l (K : B) : pullback (D.app (R.obj K)) (i (R.obj K)) ⟶ R.obj (pullback (D'.app K) (j K)) :=
    (h K).lift (pullback.fst _ _ ≫ θ.app K) (pullback.snd _ _)
      (by rw [assoc, ← hD, pullback.condition_assoc, hθ])
  have h₃ (K : B) : l K ≫ R.map (pullback.fst _ _) = pullback.fst _ _ ≫ θ.app K :=
    (h K).lift_fst _ _ _
  have h₄ (K : B) : l K ≫ R.map (pullback.snd _ _) = pullback.snd _ _ :=
    (h K).lift_snd _ _ _
  refine ⟨{ app := l, naturality K L f := (h L).hom_ext ?_ ?_ }, fun K ↦ (h K).hom_ext ?_ ?_, h₄⟩
  · have h₅ : P.map (R.map f) ≫ θ.app L = θ.app K ≫ R.map (Q.map f) := θ.naturality f
    have h₆ : (kernelFunctor hi D).map (R.map f) ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ P.map (R.map f) := pullback.lift_fst _ _ _
    have h₇ : (kernelFunctor hj D').map f ≫ pullback.fst _ _ = pullback.fst _ _ ≫ Q.map f :=
      pullback.lift_fst _ _ _
    have h₈ := congrArg (l K ≫ R.map ·) h₇
    simp only [R.map_comp, reassoc_of% h₃] at h₈
    refine (assoc _ _ _).trans ((congrArg (_ ≫ ·) (h₃ L)).trans ?_)
    refine (assoc _ _ _).symm.trans ((congrArg (· ≫ θ.app L) h₆).trans ((assoc _ _ _).trans ?_))
    exact (congrArg (_ ≫ ·) h₅).trans (h₈.symm.trans (assoc _ _ _).symm)
  · have h₇ : (kernelFunctor hj D').map f ≫ pullback.snd _ _ = pullback.snd _ _ ≫ f :=
      pullback.lift_snd _ _ _
    have h₈ := congrArg (l K ≫ R.map ·) h₇
    simp only [R.map_comp, reassoc_of% h₄] at h₈
    refine (assoc _ _ _).trans ((congrArg (_ ≫ ·) (h₄ L)).trans ?_)
    exact (pullback.lift_snd _ _ _).trans (h₈.symm.trans (assoc _ _ _).symm)
  · dsimp [ofKernel]
    rw [assoc, h₃, ← R.map_comp]
    simp [hθ]
  · dsimp [ofKernel]
    rw [assoc, h₄, ← R.map_comp]
    simp

end Functor

end ComparisonTheorems.GeometricCanonicalBasis.SelfExtension
