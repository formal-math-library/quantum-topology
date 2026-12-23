/-
Kirby-coloured homology as summands of the skein lasagna module: the assembly.
-/
import Canon.FoamCategories.Kirby.ColouredHomology
import Canon.FoamCategories.Kirby.FramedTube
import Canon.Lasagna.Cable.Proofs.HandleMapsExist
import Canon.Lasagna.CabledHomology.Proofs.KhRTwo
import Canon.Lasagna.KhovanovTheory.Proofs.Existence
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.Presentation
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.Value
import Canon.Lemmas.Kirby.TubeTrace

/-!
# Kirby-coloured homology and the summands of the skein lasagna module

The two-handle formula identifies the summand of the skein lasagna module of a 2-handlebody at a
class with the cabled homology at its coordinates, bidegree by bidegree, and the Kirby-coloured
homology of the framed link is made of the cabled homologies at the classes with entries `0` and
`1`, moved by the regradings of their parities.

## Main results

* `Lasagna.IsHandleCoordinates.unique`: the handle coordinates are unique.
* `FoamCat.KirbyColour.nonempty_equiv_classPieces`: a Kirby-coloured homology, regraded or not,
  as the sum of summands of the module.
-/

open scoped Manifold ContDiff DirectSum
open Metric AlgebraicTopology

noncomputable section

namespace Lasagna

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {o : Manifold.Orientation (𝓡∂ 4) W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W}

/-- **The coordinates of the handle cores are unique**: the classes of the single cores are taken
to the unit vectors. -/
theorem IsHandleCoordinates.unique
    {κ κ' : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin m → ℤ)}
    (h : IsHandleCoordinates o g η T κ) (h' : IsHandleCoordinates o g η T κ') : κ = κ' := by
  have key : κ.symm.trans κ' = LinearEquiv.refl ℤ (Fin m → ℤ) := by
    refine LinearEquiv.toLinearMap_injective ((Pi.basisFun ℤ (Fin m)).ext fun i => ?_)
    obtain ⟨F, hF, x, hx⟩ := h.2.1 (Pi.single i 1, 0)
    have e := h.2.2 _ F x hF hx
    have e' := h'.2.2 _ F x hF hx
    have hv : (Pi.basisFun ℤ (Fin m)) i = κ x := by
      rw [e]; funext j; simp [Pi.single_apply]
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.refl_apply]
    rw [hv, κ.symm_apply_apply, e, e']
  refine LinearEquiv.ext fun x => ?_
  simpa using (LinearEquiv.congr_fun key (κ x)).symm

end Lasagna

namespace FoamCat.KirbyColour

open Lasagna

variable {k : Type} [Field k] [CharZero k]

/-- What the two-handle formula says of an algebra, a tube and maps of its handles: coordinates
and an isomorphism of the sum of the cabled homologies with the module that takes each onto the
summand of its class, bidegree by bidegree. -/
abbrev HasTwoHandleEquiv (A : Theory.{0} k 2) {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube L)
    {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] (o : Manifold.Orientation (𝓡∂ 4) W)
    (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin n → ℂ × ℂ → W) : Prop :=
  ∃ κ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin n → ℤ),
    IsHandleCoordinates o g η T κ ∧
    ∃ Ψ : (⨁ α : Fin n → ℤ, CabledHomology A T α) ≃ₗ[k]
        SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W),
      (∀ α, LinearMap.range (Ψ.toLinearMap.comp
          (DirectSum.lof k (Fin n → ℤ) (fun β => CabledHomology A T β) α)) =
        SkeinModule.classPiece o A (κ.symm α)) ∧
      ∀ α p, (CabledHomology.gradedPiece A T α p).map (Ψ.toLinearMap.comp
          (DirectSum.lof k (Fin n → ℤ) (fun β => CabledHomology A T β) α)) =
        SkeinModule.classPiece o A (κ.symm α) ⊓
          SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) p

variable (A : Theory.{0} k 2) {n : ℕ}
  (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)

/-- What the comparison of cables says of an algebra and a framed link: every Kirby-coloured
homology is, for each tube that frames the link, the sum of the cabled homologies at the classes
with entries `0` and `1`, each in the bidegree moved by the regrading of its parity. -/
abbrev HasCabledValue (d : (Fin n → ZMod 2) → ℤ × ℤ) : Prop :=
  ∀ T : Knot.Tube L.toLink, L.IsFramedBy T → ∀ H : CategoryTheory.GradedObject (ℤ × ℤ) (ModuleCat.{0} k),
    IsKirbyColouredKhR A L H (d := d) → ∀ p : ℤ × ℤ, Nonempty (H p ≃ₗ[k] ((a : Fin n → Fin 2) →
      ↥(CabledHomology.gradedPiece A T (fun i => ((a i).val : ℤ))
        (p - d fun i => ((a i).val : ZMod 2)))))

variable {A L}

/-- **A Kirby-coloured homology as summands of the skein lasagna module**, each class in the
bidegree moved by the regrading of its parity. -/
theorem nonempty_equiv_classPieces {d : (Fin n → ZMod 2) → ℤ × ℤ}
    (hval : HasCabledValue A L d) {T : Knot.Tube L.toLink} (hT : L.IsFramedBy T)
    {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
    {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin n → ℂ × ℂ → W}
    (hΨ : HasTwoHandleEquiv A T o g η)
    {κ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin n → ℤ)}
    (hκ : IsHandleCoordinates o g η T κ)
    {H : CategoryTheory.GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (hH : IsKirbyColouredKhR A L H (d := d)) (p : ℤ × ℤ) :
    Nonempty (H p ≃ₗ[k] ((a : Fin n → Fin 2) →
      ↥(SkeinModule.classPiece o A (κ.symm fun i => ((a i).val : ℤ)) ⊓
        SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W)
          (p - d fun i => ((a i).val : ZMod 2))))) := by
  obtain ⟨κ', hκ', Ψ, -, hg⟩ := hΨ
  obtain rfl := hκ.unique hκ'
  obtain ⟨e⟩ := hval T hT H hH p
  exact ⟨e.trans (LinearEquiv.piCongrRight fun a =>
    (Submodule.equivMapOfInjective (Ψ.toLinearMap.comp
        (DirectSum.lof k (Fin n → ℤ) (fun β => CabledHomology A T β) fun i => ((a i).val : ℤ)))
      (Ψ.injective.comp (DirectSum.of_injective _)) _).trans (LinearEquiv.ofEq _ _ (hg _ _)))⟩

end FoamCat.KirbyColour

end
