/-
Fixed caps from a loop detected on the fibre over coloured curves with continuous parameters.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.Curves
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.Main
import Canon.FusionFieldTheory.Proofs.FixedPoints.ComponentFibres

/-!
# Fixed caps from detected loops

A map out of the fibre over a theory that forgets the colours whose homotopy fibres fill the
boundaries of positive dimension reflects null loops. So a cap whose translate along the loop of
one turn has null image underlies, carried to the fibre over the constant colour of the smooth
curves, a homotopy fixed point of the rotations.

* `FusionFieldTheory.exists_filler_of_comp_of_liftsFrom`: the reflection.
* `FusionFieldTheory.TwoDim.exists_triangle_constantFibre_of_fieldsFibre`: the null loop in the
  fibre over the constant colour.
* `FusionFieldTheory.TwoDim.exists_constantFibreFixedPoint_of_fieldsFibre`: the fixed cap.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism
open CobordismLow.DualLink (IsComponentInclusion)

noncomputable section

namespace FusionFieldTheory

universe u in
/-- A map whose homotopy fibres fill boundaries of positive dimension reflects the extensions
along a monomorphism which is bijective on vertices. -/
theorem exists_filler_of_comp_of_liftsFrom {A B W P : SSet.{u}} (j : A ⟶ B) [Mono j]
    (hj : Function.Surjective (j.app (op ⦋0⦌))) [SSet.KanComplex W] [SSet.KanComplex P]
    {m : W ⟶ P} (hm : LiftsFrom (hoPullback.snd m (𝟙 P)) 1) (a : A ⟶ W)
    (h : ∃ b, j ≫ b = a ≫ m) : ∃ b, j ≫ b = a := by
  let S := Canon.componentsSubcomplex P (Set.range (SSet.mapπ₀ m))
  let k : W ⟶ (S : SSet.{u}) := Canon.componentsLift _ m (Canon.mapπ₀_mem_range m)
  have : SSet.KanComplex (S : SSet.{u}) :=
    (CobordismLow.Powers.isComponentInclusion_componentsSubcomplex _).kanComplex
  obtain ⟨b, hb⟩ := h
  have hv : ∀ x : B _⦋0⦌, SSet.π₀.mk (b.app _ x) ∈ Set.range (SSet.mapπ₀ m) := fun x => by
    obtain ⟨y, rfl⟩ := hj x
    have e : b.app _ (j.app _ y) = m.app _ (a.app _ y) := congrArg (fun φ => φ.app _ y) hb
    rw [e]
    exact ⟨SSet.π₀.mk (a.app _ y), SSet.mapπ₀_mk _ _⟩
  refine exists_filler_of_comp j (Φ := k) ((Bridge.isWeakEquivalence_iff _).1
    (isWeakEquivalence_componentsLift_range_of_liftsFrom m hm)) a
    ⟨Canon.componentsLift _ b hv, ?_⟩
  rw [← cancel_mono S.ι, Category.assoc, Category.assoc, Canon.componentsLift_ι,
    Canon.componentsLift_ι, hb]

namespace TwoDim

open RotationSphere (fieldsFibre fieldsFibreModObj fibreComparison smoothTheory)

/-- **Null loops in the fibre over a constant colour**: a loop with null image under a map out of
the fibre over a theory that forgets the colours, whose homotopy fibres fill boundaries of
positive dimension, is null once carried to the fibre over the constant colour. -/
theorem exists_triangle_constantFibre_of_fieldsFibre {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C)
    (u : (coherentNat (CobordismLow.Slices.forgetLast ⋙
        CobordismLow.Opens.fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌)
    (w : (fieldsFibre C u) _⦋0⦌) {K : SSet.{0}} [SSet.KanComplex K] (m : fieldsFibre C u ⟶ K)
    (hm : LiftsFrom (hoPullback.snd m (𝟙 K)) 1)
    (hθ : letI := fieldsFibreModObj C u
      ∃ s : K _⦋2⦌, K.δ 0 s = K.σ 0 (m.app _ w) ∧
        K.δ 1 s = m.app _ (smulApp planeRotations _ rotationLoop ((fieldsFibre C u).σ 0 w)) ∧
        K.δ 2 s = K.σ 0 (m.app _ w)) :
    letI := constantFibreModObj C ((smoothTheory C).app (op ⦋0⦌) u)
    ∃ s : (constantFibre C ((smoothTheory C).app (op ⦋0⦌) u)) _⦋2⦌,
      (constantFibre C _).δ 0 s =
          (constantFibre C _).σ 0 ((fibreComparison C u).app (op ⦋0⦌) w) ∧
        (constantFibre C _).δ 1 s = smulApp planeRotations _ rotationLoop
          ((constantFibre C _).σ 0 ((fibreComparison C u).app (op ⦋0⦌) w)) ∧
        (constantFibre C _).δ 2 s =
          (constantFibre C _).σ 0 ((fibreComparison C u).app (op ⦋0⦌) w) := by
  let z := (smoothTheory C).app (op ⦋0⦌) u
  let φ : fieldsFibre C u ⟶ constantFibre C z := fibreComparison C u
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d ↦ (hC.2 d.1).2.1 d.2.unop
  have := HigherCat.Bridge.kanComplex_coherentNat
    (CobordismLow.Opens.fieldBord (frameType 2 2)) hK
  have := HigherCat.Bridge.kanComplex_coherentNat
    (CobordismLow.Slices.colouredFields CobordismLow.Slices.Directions) hK
  have := HigherCat.kanComplex_stdSimplex_zero.{0}
  have : SSet.KanComplex (fieldsFibre C u) := kanComplex_hoPullback _ _
  let _ := fieldsFibreModObj C u
  let _ := constantFibreModObj C z
  have hφ : IsModHom planeRotations φ := RotationSphere.isModHom_fibreComparison C u
  obtain ⟨s, h₀, h₁, h₂⟩ := exists_triangle_rotationLoop_of_comp w m
    (exists_filler_of_comp_of_liftsFrom (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).ι
      (fun x => ⟨⟨x, by simp [SSet.boundary_obj_eq_univ 0 2 (by omega)]⟩, rfl⟩) hm) hθ
  refine ⟨φ.app _ s, ?_, ?_, ?_⟩
  · exact (NatTrans.naturality_apply φ _ _).symm.trans
      ((congrArg (φ.app _) h₀).trans (NatTrans.naturality_apply φ _ _))
  · refine (NatTrans.naturality_apply φ _ _).symm.trans ((congrArg (φ.app _) h₁).trans ?_)
    refine ((isModHom_iff_smulApp planeRotations _ _ φ).1 hφ _ _ _).trans ?_
    exact congrArg (smulApp planeRotations _ rotationLoop) (NatTrans.naturality_apply φ _ _)
  · exact (NatTrans.naturality_apply φ _ _).symm.trans
      ((congrArg (φ.app _) h₂).trans (NatTrans.naturality_apply φ _ _))

variable {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {ι : D ⟶ A}

/-- **Fixed caps from detected loops.** In the truncation of a union of components of a target
with 3-truncated objects, let `m` be a map out of the fibre over a theory `u` that forgets the
colours whose homotopy fibres fill boundaries of positive dimension, and `w` a vertex whose
translate along the loop of one turn has null image. Then `w`, carried to the fibre over the
constant colour of the smooth curves, underlies a homotopy fixed point of the rotations. -/
theorem exists_constantFibreFixedPoint_of_fieldsFibre
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K))
    (hA : IsTruncatedSpace 3 (A.obj (1 : ℕ)).core)
    (hC : IsSymmetricMonoidalComplete (D ⋙ NUpleSimplicialSpace.truncation 2 1))
    (hD : HasDuals (D ⋙ NUpleSimplicialSpace.truncation 2 1))
    (u : (coherentNat (CobordismLow.Slices.forgetLast ⋙
        CobordismLow.Opens.fieldBord (frameType 1 1))
      (Functor.uncurry.obj (D ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)
    (w : (fieldsFibre (D ⋙ NUpleSimplicialSpace.truncation 2 1) u) _⦋0⦌)
    {K : SSet.{0}} [SSet.KanComplex K]
    (m : fieldsFibre (D ⋙ NUpleSimplicialSpace.truncation 2 1) u ⟶ K)
    (hm : LiftsFrom (hoPullback.snd m (𝟙 K)) 1)
    (hθ : letI := fieldsFibreModObj (D ⋙ NUpleSimplicialSpace.truncation 2 1) u
      ∃ s : K _⦋2⦌, K.δ 0 s = K.σ 0 (m.app _ w) ∧
        K.δ 1 s = m.app _ (smulApp planeRotations _ rotationLoop
          ((fieldsFibre (D ⋙ NUpleSimplicialSpace.truncation 2 1) u).σ 0 w)) ∧
        K.δ 2 s = K.σ 0 (m.app _ w)) :
    letI := constantFibreModObj (D ⋙ NUpleSimplicialSpace.truncation 2 1)
      ((smoothTheory (D ⋙ NUpleSimplicialSpace.truncation 2 1)).app (op ⦋0⦌) u)
    ∃ h : (homotopyFixedPoints planeRotations
        (constantFibre (D ⋙ NUpleSimplicialSpace.truncation 2 1)
          ((smoothTheory (D ⋙ NUpleSimplicialSpace.truncation 2 1)).app (op ⦋0⦌) u))) _⦋0⦌,
      (homotopyFixedPoints.forget planeRotations _).app (op ⦋0⦌) h =
        (fibreComparison (D ⋙ NUpleSimplicialSpace.truncation 2 1) u).app (op ⦋0⦌) w := by
  let C := D ⋙ NUpleSimplicialSpace.truncation 2 1
  let z := (smoothTheory C).app (op ⦋0⦌) u
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d ↦ (hC.2 d.1).2.1 d.2.unop
  have := HigherCat.Bridge.kanComplex_coherentNat
    (CobordismLow.Opens.fieldBord (frameType 2 2)) hK
  have := HigherCat.Bridge.kanComplex_coherentNat curveSource hK
  have := HigherCat.kanComplex_stdSimplex_zero.{0}
  have : SSet.KanComplex (constantFibre C z) := kanComplex_hoPullback _ _
  exact exists_constantFibreFixedPoint_of_rotationLoop hι hA hC hD z _ (𝟙 _)
    (HigherCat.isWeakEquivalence_id _) (exists_triangle_constantFibre_of_fieldsFibre hC u w m hm hθ)

end TwoDim

end FusionFieldTheory
