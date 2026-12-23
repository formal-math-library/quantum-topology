import Canon.Lemmas.EtaleDuality.SectionUnit
import Canon.Lemmas.GeometricCanonicalBasis.Duality.ProjectiveLine

/-!
# Duality for projective lines

Let `f : P ⟶ S` be a projective line and `K` a complex of étale sheaves on `P`. There is a morphism
`η : K ⟶ (f^* f_* K)⟦2⟧` such that the morphisms `f_* K ⟶ N` are the morphisms `K ⟶ (f^* N)⟦2⟧`, for
all complexes `N` on `S`. We deduce this from base change for projective lines, from the homotopy
invariance of affine lines and from a natural complement `N⟦-2⟧` of `N` in `f_* f^* N`, for all
schemes of a class that is stable under projective lines and open immersions.

## Main results

* `EtaleComplex.bijective_map_comp_directSumSnd_unit`: duality, with any complement of `N` in
  `f_* f^* N`.
* `EtaleComplex.exists_unit`: the morphism `η`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry
open ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality.EtaleComplex

variable {κ : Type u} [CommRing κ] {S P Q : Scheme.{u}} {f : P ⟶ S} {p₁ p₂ : Q ⟶ P}

/-- The morphisms `δ^! M ⟶ p_* M` for a common section `δ` of `p₁` and `p₂` become equal after
direct image along `f`. -/
theorem map_upperShriek_comp {δ : P ⟶ Q} [IsClosedImmersion δ] (h₁ : δ ≫ p₁ = 𝟙 P)
    (h₂ : δ ≫ p₂ = 𝟙 P) (w : p₁ ≫ f = p₂ ≫ f) (M : EtaleComplex κ Q) :
    (push κ f).map ((rightAdjointToSection (upperShriekAdj κ δ)
        ((pushId κ).inv ≫ (pushComp h₁).inv)).app M) ≫ (pushSquareIso w).hom.app M =
      (push κ f).map ((rightAdjointToSection (upperShriekAdj κ δ)
        ((pushId κ).inv ≫ (pushComp h₂).inv)).app M) := by
  have w₄ : δ ≫ p₂ ≫ f = f := by rw [reassoc_of% h₂]
  exact map_rightAdjointToSection_comp (upperShriekAdj κ δ) (pushId κ).inv
    (c := pushComp (Category.id_comp f)) (d := pushComp w₄)
    (fun A ↦ pushComp_assoc h₁ w _ w₄ A) (fun A ↦ pushComp_assoc h₂ rfl _ w₄ A) M

/-- The diagonal of a projective line gives complements of the units of both projections. -/
theorem exists_isDirectSum_diagonal (L : ProjectiveLine f) :
    ∃ (Q : Scheme.{u}) (p₁ p₂ : Q ⟶ P) (sq : IsPullback p₁ p₂ f f)
      (D : EtaleComplex κ Q ⥤ EtaleComplex κ P) (τ₁ : D ⟶ push κ p₁) (τ₂ : D ⟶ push κ p₂),
      (∀ M, (push κ f).map (τ₁.app M) ≫ (pushSquareIso sq.w).hom.app M =
        (push κ f).map (τ₂.app M)) ∧
      ∀ K : EtaleComplex κ P, (∀ {T : Scheme.{u}} (g : T ⟶ P) [IsOpenImmersion g],
        IsIso ((pullPushAdj κ (𝔸(PUnit.{u + 1}; T) ↘ T)).unit.app ((pull κ g).obj K))) →
        IsDirectSum ((pullPushAdj κ p₁).unit.app K) (τ₁.app ((pull κ p₁).obj K)) ∧
        IsDirectSum ((pullPushAdj κ p₂).unit.app K) (τ₂.app ((pull κ p₂).obj K)) := by
  obtain ⟨Q, V, p₁, p₂, δ, v, sq, h₁, h₂, _, _, hV⟩ := L.exists_diagonal
  refine ⟨Q, p₁, p₂, sq, _, _, _, map_upperShriek_comp h₁ h₂ sq.w, fun K hK ↦ ⟨?_, ?_⟩⟩
  · have := isIso_unit_of_section (L.baseChange sq.flip) h₁ hV hK
    exact isDirectSum_rightAdjointToSection h₁ hV K
  · have := isIso_unit_of_section (L.baseChange sq) h₂ hV hK
    exact isDirectSum_rightAdjointToSection h₂ hV K

variable (G : Scheme.{u} → Prop)
  (proj : ∀ {P S : Scheme.{u}} {f : P ⟶ S} (_ : ProjectiveLine f), G S → G P)
  (opens : ∀ {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j], G X → G U)
  (smooth : ∀ {Q P S : Scheme.{u}} {f : P ⟶ S} {p₁ p₂ : Q ⟶ P} (_ : ProjectiveLine f)
    (sq : IsPullback p₁ p₂ f f), G S → ∀ K : EtaleComplex κ P, IsIso ((baseChange sq.w).app K))
  (line : ∀ {X : Scheme.{u}}, G X → ∀ K : EtaleComplex κ X,
    IsIso ((pullPushAdj κ (𝔸(PUnit.{u + 1}; X) ↘ X)).unit.app K))
  (dir : ∀ {P S : Scheme.{u}} {f : P ⟶ S} (_ : ProjectiveLine f), G S →
    ∃ ξ : shiftFunctor (EtaleComplex κ S) (-2 : ℤ) ⟶ pull κ f ⋙ push κ f,
      ∀ N, IsDirectSum ((pullPushAdj κ f).unit.app N) (ξ.app N))
  (L : ProjectiveLine f) (hS : G S)

include proj opens smooth line dir L hS

/-- **Duality for a projective line**: morphisms to an inverse image from the base are the same as
morphisms of the direct images to the second summand. -/
theorem bijective_map_comp_directSumSnd_app (K : EtaleComplex κ P) (N : EtaleComplex κ S)
    {ξ : shiftFunctor (EtaleComplex κ S) (-2 : ℤ) ⟶ pull κ f ⋙ push κ f}
    (hξ : ∀ N, IsDirectSum ((pullPushAdj κ f).unit.app N) (ξ.app N)) :
    Function.Bijective fun h : K ⟶ (pull κ f).obj N ↦ (push κ f).map h ≫
      directSumSnd ((pullPushAdj κ f).unit.app N) (ξ.app N) := by
  obtain ⟨Q, p₁, p₂, sq, D, τ₁, τ₂, hτ, hD⟩ := exists_isDirectSum_diagonal (κ := κ) L
  have hP := proj L hS
  obtain ⟨ξ', hξ'⟩ := dir (L.baseChange sq.flip) hP
  have hD (K : EtaleComplex κ P) := hD K fun g _ ↦ line (opens g hP) _
  have := (hD K).1
  have := (hD ((pull κ f).obj N)).1
  have := (hD ((pull κ f).obj N)).2
  have h₁ := smooth L sq hS K
  have h₂ := smooth L sq hS ((pull κ f).obj N)
  rw [baseChange_eq] at h₁ h₂
  have := isDirectSum_squareMate (pullPushAdj κ f) (pullPushAdj κ p₁) (pullPushAdj κ p₂)
    (pushSquareIso sq.w).hom τ₂ N
  exact bijective_map_comp_directSumSnd (pullPushAdj κ f) (pullPushAdj κ p₁) (pullPushAdj κ p₂)
    (pushSquareIso sq.w).hom τ₁ τ₂ ξ ξ' hτ K N

/-- **Duality for projective lines**: the projection of `f_* f^* N` to a complement of `N`
identifies the morphisms `K ⟶ f^* N` with the morphisms from `f_* K` to this complement. -/
theorem bijective_map_comp_directSumSnd_unit (K : EtaleComplex κ P) {N B : EtaleComplex κ S}
    (v : B ⟶ (push κ f).obj ((pull κ f).obj N)) [IsDirectSum ((pullPushAdj κ f).unit.app N) v] :
    Function.Bijective fun h : K ⟶ (pull κ f).obj N ↦ (push κ f).map h ≫
      directSumSnd ((pullPushAdj κ f).unit.app N) v := by
  obtain ⟨ξ, hξ⟩ := dir L hS
  exact bijective_comp_directSumSnd (F := push κ f) _ (ξ.app N) v
    (bijective_map_comp_directSumSnd_app G proj opens smooth line dir L hS K N hξ)

/-- **Duality for projective lines**: the direct image is left adjoint to the inverse image, shifted
by two. -/
theorem exists_unit (K : EtaleComplex κ P) :
    ∃ η : K ⟶ ((pull κ f).obj ((push κ f).obj K))⟦(2 : ℤ)⟧, ∀ N, Function.Bijective
      fun g : (push κ f).obj K ⟶ N ↦ η ≫ ((pull κ f).map g)⟦(2 : ℤ)⟧' := by
  obtain ⟨ξ, hξ⟩ := dir L hS
  have h₃ (N : EtaleComplex κ S) :=
    bijective_map_comp_directSumSnd_app G proj opens smooth line dir L hS K (N⟦(2 : ℤ)⟧) hξ
  let e := shiftFunctorCompIsoId (EtaleComplex κ S) (2 : ℤ) (-2) (add_neg_cancel 2)
  obtain ⟨η, hη⟩ := (h₃ _).surjective (e.inv.app ((push κ f).obj K))
  refine ⟨η ≫ ((pull κ f).commShiftIso (2 : ℤ)).hom.app _, fun N ↦ ?_⟩
  refine bijective_comp_map_map e.symm ((pull κ f).commShiftIso (2 : ℤ)) (fun g ↦ ?_) hη (h₃ N)
  exact comp_directSumSnd_eq _ _ _ _ ((pullPushAdj κ f).unit.naturality _).symm
    (ξ.naturality _).symm

end EtaleDuality.EtaleComplex
