/-
Fused intertwiners and separable horizontal fusions.
-/
import Canon.Lemmas.ConformalNet.Intertwiners
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalHalves
import Canon.Lemmas.VonNeumann.StandardForm.Existence
import Canon.Lemmas.VonNeumann.StandardForm.SeparableSpace
import Canon.FieldTheoryResults.ConformalNets.Basic

/-!
# Functoriality of horizontal fusion

The fused map of two intertwiners commutes with the images of the two defects in each fused
defect, so it is an intertwiner of the horizontal fusions. Horizontal fusions of separable sectors
are separable.

## Main results

* `FieldTheoryResults.ConformalNets.exists_horizontalHom`: the fused intertwiner.
* `FieldTheoryResults.ConformalNets.exists_defectSector_horizontal`: separable horizontal fusions.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval

variable {A B C : Net} {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C}
  {F₁ F₂ : BicolouredNet A C} {H H' : Sector D₁ E₁} {K K' : Sector D₂ E₂}

/-- An operator of a sector read on a space unitarily equivalent to it. -/
theorem comp_apply_of_eq {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (U : X ≃ₗᵢ[ℂ] Y) (T : Y →L[ℂ] Y) (v : X) :
    U (((U.symm.toContinuousLinearEquiv : Y →L[ℂ] X) ∘L T ∘L
      (U.toContinuousLinearEquiv : X →L[ℂ] Y)) v) = T (U v) :=
  U.apply_symm_apply _

/-- Operators on either factor are carried by a fused map. -/
theorem fusedMap_comp_first {f : Sector.Hom H H'} {g : Sector.Hom K K'} {G : Sector.Gluing H K}
    {R : RelativeTensorProduct G.std H'.firstBimodule K'.secondBimodule}
    {T : G.space →L[ℂ] R.toBimodule.space} (hT : Sector.Gluing.IsFusedMap f g G R T)
    {a : H.space →L[ℂ] H.space} {a' : H'.space →L[ℂ] H'.space}
    {S : G.space →L[ℂ] G.space} {S' : R.toBimodule.space →L[ℂ] R.toBimodule.space}
    (ha : ∀ y, a ∘L (H.firstBimodule.right y).unop = (H.firstBimodule.right y).unop ∘L a)
    (hf : f.toCLM ∘L a = a' ∘L f.toCLM) (hS : G.ActsOnFirst a S)
    (hS' : (⟨G.std, R⟩ : Sector.Gluing H' K').ActsOnFirst a' S') : T ∘L S = S' ∘L T := by
  refine G.product.ext_tmul fun ξ η => ?_
  let ξa : G.std.boundedVectors H.firstBimodule :=
    ⟨_, comp_mem_boundedVectors G ha ξ⟩
  have hc : ∀ y, f.toCLM ∘L (H.firstBimodule.right y).unop =
      (H'.firstBimodule.right y).unop ∘L f.toCLM := fun y => f.comm_black _ _ _
  let ξf : G.std.boundedVectors H'.firstBimodule :=
    G.std.boundedVectorsComp (X := H.firstBimodule) (X' := H'.firstBimodule) f.toCLM hc ξ
  let ξaf : G.std.boundedVectors H'.firstBimodule :=
    G.std.boundedVectorsComp (X := H.firstBimodule) (X' := H'.firstBimodule) f.toCLM hc ξa
  show T (S (G.product.tmul ξ η)) = S' (T (G.product.tmul ξ η))
  rw [hS ξ ξa η rfl, hT ξa ξaf η rfl, hT ξ ξf η rfl]
  refine (hS' ξf ξaf (g.toCLM η) ?_).symm
  exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun hf (ξ.1 v)

/-- Operators on the second factor are carried by a fused map. -/
theorem fusedMap_comp_second {f : Sector.Hom H H'} {g : Sector.Hom K K'} {G : Sector.Gluing H K}
    {R : RelativeTensorProduct G.std H'.firstBimodule K'.secondBimodule}
    {T : G.space →L[ℂ] R.toBimodule.space} (hT : Sector.Gluing.IsFusedMap f g G R T)
    {b : K.space →L[ℂ] K.space} {b' : K'.space →L[ℂ] K'.space}
    {S : G.space →L[ℂ] G.space} {S' : R.toBimodule.space →L[ℂ] R.toBimodule.space}
    (hg : g.toCLM ∘L b = b' ∘L g.toCLM) (hS : G.ActsOnSecond b S)
    (hS' : (⟨G.std, R⟩ : Sector.Gluing H' K').ActsOnSecond b' S') : T ∘L S = S' ∘L T := by
  refine G.product.ext_tmul fun ξ η => ?_
  have hc : ∀ y, f.toCLM ∘L (H.firstBimodule.right y).unop =
      (H'.firstBimodule.right y).unop ∘L f.toCLM := fun y => f.comm_black _ _ _
  let ξf : G.std.boundedVectors H'.firstBimodule :=
    G.std.boundedVectorsComp (X := H.firstBimodule) (X' := H'.firstBimodule) f.toCLM hc ξ
  show T (S (G.product.tmul ξ η)) = S' (T (G.product.tmul ξ η))
  rw [hS ξ η, hT ξ ξf (b η) rfl, hT ξ ξf η rfl]
  refine Eq.trans ?_ (hS' ξf (g.toCLM η)).symm
  exact congrArg (fun v => R.tmul ξf v) (DFunLike.congr_fun hg η)

/-- **The fused map of two intertwiners is an intertwiner of the horizontal fusions.** -/
theorem exists_horizontalHom (hA : A.IsConformal) (hC : C.IsConformal) (hF₁ : F₁.IsDefect)
    (hF₂ : F₂.IsDefect) (φ : BicolouredNet.Fusion D₁ D₂ F₁) (ψ : BicolouredNet.Fusion E₁ E₂ F₂)
    (f : Sector.Hom H H') (g : Sector.Hom K K') (G : Sector.Gluing H K)
    (R : RelativeTensorProduct G.std H'.firstBimodule K'.secondBimodule)
    {T : G.space →L[ℂ] R.toBimodule.space} (hT : Sector.Gluing.IsFusedMap f g G R T)
    {L L' : Sector F₁ F₂} (U : G.space ≃ₗᵢ[ℂ] L.space)
    (U' : R.toBimodule.space ≃ₗᵢ[ℂ] L'.space)
    (h₁ : ∀ x, G.ActsOnFirst (H.upper _ isUpper_leftPart x)
      ((U.symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space) ∘L
        L.upper _ isUpper_standard (φ.left _ x) ∘L
          (U.toContinuousLinearEquiv : G.space →L[ℂ] L.space)))
    (h₂ : ∀ y, G.ActsOnSecond (K.upper _ isUpper_rightPart y)
      ((U.symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space) ∘L
        L.upper _ isUpper_standard (φ.right _ y) ∘L
          (U.toContinuousLinearEquiv : G.space →L[ℂ] L.space)))
    (h₃ : ∀ x, G.ActsOnFirst (H.lower _ isLower_leftPart x)
      ((U.symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space) ∘L
        L.lower _ isLower_standard_reverse (ψ.left _ x) ∘L
          (U.toContinuousLinearEquiv : G.space →L[ℂ] L.space)))
    (h₄ : ∀ y, G.ActsOnSecond (K.lower _ isLower_rightPart y)
      ((U.symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space) ∘L
        L.lower _ isLower_standard_reverse (ψ.right _ y) ∘L
          (U.toContinuousLinearEquiv : G.space →L[ℂ] L.space)))
    (h₁' : ∀ x, (⟨G.std, R⟩ : Sector.Gluing H' K').ActsOnFirst (H'.upper _ isUpper_leftPart x)
      ((U'.symm.toContinuousLinearEquiv : L'.space →L[ℂ] R.toBimodule.space) ∘L
        L'.upper _ isUpper_standard (φ.left _ x) ∘L
          (U'.toContinuousLinearEquiv : R.toBimodule.space →L[ℂ] L'.space)))
    (h₂' : ∀ y, (⟨G.std, R⟩ : Sector.Gluing H' K').ActsOnSecond (K'.upper _ isUpper_rightPart y)
      ((U'.symm.toContinuousLinearEquiv : L'.space →L[ℂ] R.toBimodule.space) ∘L
        L'.upper _ isUpper_standard (φ.right _ y) ∘L
          (U'.toContinuousLinearEquiv : R.toBimodule.space →L[ℂ] L'.space)))
    (h₃' : ∀ x, (⟨G.std, R⟩ : Sector.Gluing H' K').ActsOnFirst (H'.lower _ isLower_leftPart x)
      ((U'.symm.toContinuousLinearEquiv : L'.space →L[ℂ] R.toBimodule.space) ∘L
        L'.lower _ isLower_standard_reverse (ψ.left _ x) ∘L
          (U'.toContinuousLinearEquiv : R.toBimodule.space →L[ℂ] L'.space)))
    (h₄' : ∀ y, (⟨G.std, R⟩ : Sector.Gluing H' K').ActsOnSecond (K'.lower _ isLower_rightPart y)
      ((U'.symm.toContinuousLinearEquiv : L'.space →L[ℂ] R.toBimodule.space) ∘L
        L'.lower _ isLower_standard_reverse (ψ.right _ y) ∘L
          (U'.toContinuousLinearEquiv : R.toBimodule.space →L[ℂ] L'.space))) :
    ∃ k : Sector.Hom L L', ∀ v, k.toCLM (U v) = U' (T v) := by
  let W : L.space →L[ℂ] L'.space :=
    (U'.toContinuousLinearEquiv : R.toBimodule.space →L[ℂ] L'.space) ∘L T ∘L
      (U.symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space)
  -- an intertwined pair of operators gives one on the sectors
  have key : ∀ (S : L.space →L[ℂ] L.space) (S' : L'.space →L[ℂ] L'.space),
      T ∘L ((U.symm.toContinuousLinearEquiv : L.space →L[ℂ] G.space) ∘L S ∘L
          (U.toContinuousLinearEquiv : G.space →L[ℂ] L.space)) =
        ((U'.symm.toContinuousLinearEquiv : L'.space →L[ℂ] R.toBimodule.space) ∘L S' ∘L
          (U'.toContinuousLinearEquiv : R.toBimodule.space →L[ℂ] L'.space)) ∘L T →
      W ∘L S = S' ∘L W := fun S S' h => ContinuousLinearMap.ext fun v => by
    show U' (T (U.symm (S v))) = S' (U' (T (U.symm v)))
    have hv := DFunLike.congr_fun h (U.symm v)
    rw [show S v = S (U (U.symm v)) by rw [U.apply_symm_apply]]
    exact (congrArg U' hv).trans (comp_apply_of_eq U' S' _)
  have hu : ∀ z, W ∘L L.upper _ isUpper_standard z = L'.upper _ isUpper_standard z ∘L W :=
    Sector.comp_eq_of_generated (f₁ := φ.left standard)
      (f₂ := φ.right standard) (L.upper_normal _ _)
      (L'.upper_normal _ _) (fun x => map_star (φ.left standard).toStarAlgHom x)
      (fun y => map_star (φ.right standard).toStarAlgHom y) (φ.generate standard) W
      (fun x => key _ _ (fusedMap_comp_first hT (upper_leftPart_comp_right H isUpper_standard x)
        (f.comm_upper _ _ _) (h₁ x) (h₁' x)))
      fun y => key _ _ (fusedMap_comp_second hT (g.comm_upper _ _ _) (h₂ y) (h₂' y))
  have hl : ∀ z, W ∘L L.lower _ isLower_standard_reverse z =
      L'.lower _ isLower_standard_reverse z ∘L W :=
    Sector.comp_eq_of_generated
      (f₁ := ψ.left standard.reverse)
      (f₂ := ψ.right standard.reverse) (L.lower_normal _ _)
      (L'.lower_normal _ _) (fun x => map_star (ψ.left standard.reverse).toStarAlgHom x)
      (fun y => map_star (ψ.right standard.reverse).toStarAlgHom y)
      (ψ.generate standard.reverse) W
      (fun x => key _ _ (fusedMap_comp_first hT (lower_leftPart_comp_right H x)
        (f.comm_lower _ _ _) (h₃ x) (h₃' x)))
      fun y => key _ _ (fusedMap_comp_second hT (g.comm_lower _ _ _) (h₄ y) (h₄' y))
  obtain ⟨k, hk⟩ := Sector.exists_hom_of_halves hA hC hF₁ hF₂ W hu hl
  refine ⟨k, fun v => ?_⟩
  rw [hk]
  show U' (T (U.symm (U v))) = U' (T v)
  rw [U.symm_apply_apply]

/-- **A horizontal fusion of separable sectors exists as a separable sector.** -/
theorem exists_defectSector_horizontal {a b c : FiniteNet} {D₁ E₁ : Defect a b}
    {D₂ E₂ : Defect b c} {F₁ F₂ : Defect a c}
    (φ : BicolouredNet.Fusion D₁.net D₂.net F₁.net) (ψ : BicolouredNet.Fusion E₁.net E₂.net F₂.net)
    (H : DefectSector D₁ E₁) (K : DefectSector D₂ E₂) :
    ∃ L : DefectSector F₁ F₂, Sector.IsHorizontalFusion φ ψ H.sector K.sector L.sector := by
  obtain ⟨L, hL⟩ := exists_horizontalFusion a.isConformal b.isConformal c.isConformal φ ψ
    D₁.isDefect D₂.isDefect E₁.isDefect E₂.isDefect F₁.isDefect F₂.isDefect H.sector K.sector
  obtain ⟨G, U, -⟩ := id hL
  have := b.isConformal.separable gluingInterval
  have : TopologicalSpace.SeparableSpace G.std.space := G.std.separableSpace
  have : TopologicalSpace.SeparableSpace H.sector.firstBimodule.space := H.separable
  have : TopologicalSpace.SeparableSpace K.sector.secondBimodule.space := K.separable
  have : TopologicalSpace.SeparableSpace G.space := G.product.separableSpace
  exact ⟨⟨L, U.surjective.denseRange.separableSpace U.continuous⟩, hL⟩

end FieldTheoryResults.ConformalNets
