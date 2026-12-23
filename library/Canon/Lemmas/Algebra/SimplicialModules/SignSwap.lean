import Canon.Lemmas.Algebra.SimplicialModules.TensorHom
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian

/-!
# The symmetry of tensor products with signs

Let `e` be a sign on `K` and `P` the projection to the even part of `L`.  The symmetry
`K ⊗ L ≅ L ⊗ K` with the Koszul sign turns the differential `d ⊗ 1 + e ⊗ δ` into
`δ ⊗ 1 + (P - (1 - P)) ⊗ d`.

## Main definitions and results

* `SimplicialDifferential.signSwap e P`, an isomorphism by `isIso_signSwap`.
* `SimplicialDifferential.differential_comp_signSwap`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory TensorProduct

namespace SimplicialDifferential

variable {A : SimplicialObject CommRingCat.{u}}
  {K L : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)} (e : K ⟶ K) (P : L ⟶ L)

/-- The symmetry with the Koszul sign. -/
noncomputable def signSwap : K ⊗ L ⟶ L ⊗ K :=
  (β_ K L).hom ≫ (P ▷ K + (𝟙 L - P) ⊗ₘ e)

theorem signSwap_tmul (n : SimplexCategoryᵒᵖ) (x : K.obj n) (y : L.obj n) :
    (signSwap e P).app n (x ⊗ₜ[A.obj n] y) =
      P.app n y ⊗ₜ[A.obj n] x + (y - P.app n y) ⊗ₜ[A.obj n] e.app n x :=
  rfl

variable {e P}

/-- The symmetry with signs is invertible. -/
theorem isIso_signSwap (he : e ≫ e = 𝟙 K) (hP : P ≫ P = P) : IsIso (signSwap e P) := by
  have h : (P ▷ K + (𝟙 L - P) ⊗ₘ e) ≫ (P ▷ K + (𝟙 L - P) ⊗ₘ e) = 𝟙 (L ⊗ K) := by
    refine tensor_hom_ext fun n y x => ?_
    have he' : e.app n (e.app n x) = x := congrArg (fun f : K ⟶ K => f.app n x) he
    have hP' : P.app n (P.app n y) = P.app n y := congrArg (fun f : L ⟶ L => f.app n y) hP
    let T : L.obj n ⊗[A.obj n] K.obj n →ₗ[A.obj n] L.obj n ⊗[A.obj n] K.obj n :=
      ((P ▷ K + (𝟙 L - P) ⊗ₘ e).app n).hom
    have hT : ∀ v w, T (v ⊗ₜ[A.obj n] w) =
        P.app n v ⊗ₜ[A.obj n] w + (v - P.app n v) ⊗ₜ[A.obj n] e.app n w := fun v w => rfl
    change T (T (y ⊗ₜ[A.obj n] x)) = y ⊗ₜ[A.obj n] x
    rw [hT, map_add, hT, hT, map_sub, hP', he']
    simp only [sub_self, TensorProduct.zero_tmul, sub_zero, add_zero, zero_add]
    rw [← TensorProduct.add_tmul, add_sub_cancel]
  have : IsIso (P ▷ K + (𝟙 L - P) ⊗ₘ e) := ⟨_, h, h⟩
  exact IsIso.comp_isIso

/-- The symmetry with signs exchanges the differentials. -/
theorem differential_comp_signSwap (d : K ⟶ K) (δ : L ⟶ L) (he : e ≫ e = 𝟙 K) (hed : e ≫ d = -(d ≫ e))
    (hP : P ≫ P = P) (hPδ : P ≫ δ = δ ≫ (𝟙 L - P)) :
    (d ▷ L + e ⊗ₘ δ) ≫ signSwap e P = signSwap e P ≫ (δ ▷ K + (P - (𝟙 L - P)) ⊗ₘ d) := by
  refine tensor_hom_ext fun n x y => ?_
  have hP' : δ.app n (P.app n y) = δ.app n y - P.app n (δ.app n y) :=
    congrArg (fun f : L ⟶ L => f.app n y) hPδ
  have he₂ : e.app n (e.app n x) = x := congrArg (fun f : K ⟶ K => f.app n x) he
  have hP₂ : P.app n (P.app n y) = P.app n y := congrArg (fun f : L ⟶ L => f.app n y) hP
  have he' : d.app n (e.app n x) = -e.app n (d.app n x) :=
    congrArg (fun f : K ⟶ K => f.app n x) hed
  have hPP : ∀ v : L.obj n, (P - (𝟙 L - P)).app n v = P.app n v - (v - P.app n v) := fun v => rfl
  let S : K.obj n ⊗[A.obj n] L.obj n →ₗ[A.obj n] L.obj n ⊗[A.obj n] K.obj n :=
    ((signSwap e P).app n).hom
  let D : L.obj n ⊗[A.obj n] K.obj n →ₗ[A.obj n] L.obj n ⊗[A.obj n] K.obj n :=
    ((δ ▷ K + (P - (𝟙 L - P)) ⊗ₘ d).app n).hom
  have hS : ∀ v w, S (v ⊗ₜ[A.obj n] w) =
      P.app n w ⊗ₜ[A.obj n] v + (w - P.app n w) ⊗ₜ[A.obj n] e.app n v := fun v w => rfl
  have hD : ∀ v w, D (v ⊗ₜ[A.obj n] w) =
      δ.app n v ⊗ₜ[A.obj n] w + (P - (𝟙 L - P)).app n v ⊗ₜ[A.obj n] d.app n w := fun v w => rfl
  change S (d.app n x ⊗ₜ[A.obj n] y + e.app n x ⊗ₜ[A.obj n] δ.app n y) = D (S (x ⊗ₜ[A.obj n] y))
  rw [map_add, hS, hS, hS, map_add, hD, hD, hPP, hPP, map_sub, map_sub, hP', he', hP₂, he₂]
  simp only [TensorProduct.sub_tmul, TensorProduct.tmul_neg]
  abel

end SimplicialDifferential
