import Canon.Bridge.Proofs.InfinityCat.IndCompletion.YonedaInputs
import Canon.Lemmas.InfinityCat.Filtered.CommaLeft
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowUnique

/-!
# A representable presheaf is a value of a Yoneda embedding

An initial element `(x, u)` of a presheaf `F` is a universal arrow from the point to the evaluation
at `x`, as is the identity of the representable presheaf of `x`; two universal arrows have
equivalent objects.

See more: Lurie, *Higher topos theory*, Lemma 5.1.5.2.

## Main results

* `InfinityCat.exists_isInvertibleEdge_of_isRepresentable`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open InfinityFoundations (IsYonedaEmbedding classifiedFibration)

namespace InfinityCat

variable {C : SSet.{w + 1}} [Quasicategory C]

/-- Every representable presheaf is equivalent to a value of a Yoneda embedding, if diagrams of
spaces have colimits along the vertices. -/
theorem exists_isInvertibleEdge_of_hasColimitsAlong {j : C ⟶ presheaves.{w} C}
    (hj : IsYonedaEmbedding j)
    (hcol : ∀ (x : C.op _⦋0⦌) (F : (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w}),
      KanExtensions.HasColimitsAlong (SSet.const x) F)
    {F : (presheaves.{w} C) _⦋0⦌} (hF : SSet.presheaves.IsRepresentable F) :
    ∃ (c : C _⦋0⦌) (g : Edge (j.app _ c) F), IsInvertibleEdge g := by
  have : kanComplexNerve.{w}.Quasicategory := CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  let f : C.op ⟶ kanComplexNerve.{w} := homOfVertex F
  have hf : diagramVertex f = F := SSet.diagramVertex_homOfVertex_eq _
  obtain ⟨v, hv⟩ := hF
  -- the initial element among the objects of `C.op` with a point of their value
  obtain ⟨a, b, hba, hab⟩ := exists_classifiedFibration_elements F
  let π : altSliceUnder kanComplexNerve.point.{w} ⟶ kanComplexNerve.{w} := altSlice.forget _
  let e : (SSet.baseChange.complex π f : SSet.{w + 1}) ≅ classifiedFibration f :=
    (SSet.baseChange.isPullback π f).flip.isoPullback
  let e' : classifiedFibration f ≅ SSet.presheaves.elements F := ⟨b, a, hba, hab⟩
  have : Quasicategory (SSet.presheaves.elements F) := by
    have h := (leftFibrations_comma_const_snd kanComplexNerve.point.{w} f).innerFibration
    exact quasicategory_of_innerFibration
      (comma.toProd (SSet.const (X := (Δ[0] : SSet.{w + 1})) kanComplexNerve.point.{w}) f ≫
        snd _ _)
  have hz : IsStronglyInitial ((e ≪≫ e').inv.app _ v) :=
    (isStronglyInitial_app_iff_of_isIso (e ≪≫ e').inv v).2 (isStronglyInitial_of_isHomInitial hv)
  obtain ⟨⟨⟨x, u⟩, hm⟩, hi⟩ :
      ∃ z : (SSet.baseChange.complex π f : SSet.{w + 1}) _⦋0⦌, IsStronglyInitial z := ⟨_, hz⟩
  have hm' : f.app _ x = π.app _ u := hm
  let η₀ : SSet.Edge kanComplexNerve.point (f.app _ x) :=
    SSet.Edge.mk (SSet.yonedaEquiv (altSliceUnder.edge u))
      ((δ_yonedaEquiv_eq_app _ 1).trans (altSliceUnder.edge_app_zero u))
      (((δ_yonedaEquiv_eq_app _ 0).trans (altSliceUnder.forget_app u).symm).trans hm'.symm)
  have hu₀ : IsUniversalArrow f η₀ :=
    isUniversalArrow_of_isStronglyInitial (SSet.baseChange.isPullback π f) hi
      (altSliceUnder.yonedaEquiv_edge_snd f ⟨_, hm⟩)
  obtain ⟨ψ, -, hψ⟩ := exists_universalArrow_evalAt_of_isUniversalArrow x f η₀ hu₀
    (hcol x) fun d θ hθ ↦
      isColimitCylinder_of_isWeakEquivalence_points _ _ θ rfl
        ((HigherCat.Bridge.isWeakEquivalence_iff θ).1 hθ)
  obtain ⟨-, -, -, η, -, hη⟩ := InfinityFoundations.exists_corepresented hj hcol
    (fun k z θ ↦ isColimitCylinder_of_isWeakEquivalence_points k z θ) x
  obtain ⟨g, hg⟩ := hη.exists_isInvertibleEdge hψ
  revert g
  rw [hf]
  exact fun g hg ↦ ⟨_, g, hg⟩

variable [∀ n, Small.{w} (C.obj n)]

/-- Every representable presheaf is equivalent to a value of a Yoneda embedding. -/
theorem exists_isInvertibleEdge_of_isRepresentable {j : C ⟶ presheaves.{w} C}
    (hj : IsYonedaEmbedding j) {F : (presheaves.{w} C) _⦋0⦌}
    (hF : SSet.presheaves.IsRepresentable F) :
    ∃ (c : C _⦋0⦌) (g : Edge (j.app _ c) F), IsInvertibleEdge g :=
  exists_isInvertibleEdge_of_hasColimitsAlong hj InfinityFoundations.hasColimitsAlong_vertex hF

end InfinityCat
