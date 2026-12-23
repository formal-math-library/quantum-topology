import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.CrossedLines
import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.CotangentSpaces
import Canon.Lemmas.InfinityCat.SolutionSet.CompactSolutionSet
import Canon.Lemmas.InfinityCat.UniversalMapExtension
import Canon.Lemmas.InfinityCat.UniversalMapPoints
import Canon.Lemmas.InfinityCat.UpwardClosed

/-!
# Pro-cotangent spaces

Two points of a pro-corepresentable functor have a common lower bound: both come from objects of the
cofiltered diagram.  The tangent vectors of the two axes of the plane at the origin have none, so
the union of the axes has no pro-cotangent space there.

## Main results

* `ComplementaryLemmas.DeformationTheory.IsProCorepresentable.exists_lowerBound`
* `ComplementaryLemmas.DeformationTheory.hasProCotangentSpaces_zero_iff`: connective pro-cotangent spaces.
* `ComplementaryLemmas.DeformationTheory.not_hasProCotangentSpaces_axes`: the union of the axes.
-/

universe u

open CategoryTheory Limits Opposite SSet Simplicial MonoidalCategory
open InfinityCat DerivedGeometry

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

section

variable {C : SSet.{u + 1}} [Quasicategory C]

/-- Every point of a freely generated left fibration comes from the diagram. -/
theorem exists_edge_of_isUniversalMapTo {T W : Over C} {η : T ⟶ W} (hη : IsUniversalMapTo ⊤ η)
    (w : W.left _⦋0⦌) : ∃ t, Nonempty (Edge (η.left.app _ t) w) := by
  have : InnerFibration W.hom := hη.1.innerFibration
  have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
  have hS : ∀ x y : W.left _⦋0⦌, Edge x y → (∃ t, Nonempty (Edge (η.left.app _ t) x)) →
      ∃ t, Nonempty (Edge (η.left.app _ t) y) := fun x y e =>
    Exists.imp fun t ⟨d⟩ => nonempty_edge_trans d e
  refine hη.mem {w | ∃ t, Nonempty (Edge (η.left.app _ t) w)} (fun z l hl => ?_)
    (leftFibrations.comp (leftFibrations_fullSubcomplex_ι _ hS) hη.1) trivial
    (fun t => ⟨t, ⟨Edge.id _⟩⟩) w
  obtain ⟨I⟩ : W.left.IsInvertibleEdge (SSet.yonedaEquiv l) := by
    refine hη.1.isInvertibleEdge_of_map ?_
    rw [← SSet.yonedaEquiv_comp, hl]
    exact isInvertibleEdge_map_const z
  rw [← δ_one_yonedaEquiv, ← δ_zero_yonedaEquiv]
  exact ⟨hS _ _ (Edge.mk _ rfl rfl), hS _ _ I.inv⟩

/-- **Two points of a pro-corepresentable functor have a common lower bound.** -/
theorem IsProCorepresentable.exists_lowerBound {W : Over C} (h : IsProCorepresentable W)
    (w w' : W.left _⦋0⦌) : ∃ v, Nonempty (Edge v w) ∧ Nonempty (Edge v w') := by
  obtain ⟨J, _, _, T, η, hη⟩ := h
  have : InnerFibration W.hom := hη.1.innerFibration
  have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
  have : IsCofiltered (AsSmall.{u + 1} J) := IsCofiltered.of_equivalence AsSmall.equiv
  obtain ⟨t, ⟨e⟩⟩ := exists_edge_of_isUniversalMapTo hη w
  obtain ⟨t', ⟨e'⟩⟩ := exists_edge_of_isUniversalMapTo hη w'
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective t
  obtain ⟨a', rfl⟩ := nerveEquiv.symm.surjective t'
  exact ⟨_, nonempty_edge_trans ((nerve.edgeMk (IsCofiltered.minToLeft a a')).map η.left) e,
    nonempty_edge_trans ((nerve.edgeMk (IsCofiltered.minToRight a a')).map η.left) e'⟩

/-- A functor equivalent to a pro-corepresentable one is pro-corepresentable. -/
theorem IsProCorepresentable.of_isEquivalenceOver {V W : Over C} (h : IsProCorepresentable V)
    (hW : leftFibrations W.hom) {c : V.left ⟶ W.left} (hc : IsEquivalenceOver V.hom W.hom c) :
    IsProCorepresentable W := by
  obtain ⟨J, _, _, T, η, hη⟩ := h
  have := hW.innerFibration
  let c' : V ⟶ W := Over.homMk c hc.1
  exact ⟨J, inferInstance, inferInstance, T, η ≫ c',
    (hη.isUniversalMapTo_iff_isEquivalenceOver (c := c') hW trivial
      (CatTransfer.areNaturallyEquivalentOver_rfl _)).2 hc⟩

/-- A functor `M ↦ V(M[0])` is `V`. -/
theorem isDesuspension_isProCorepresentable_zero_iff {W : Over C} (hW : leftFibrations W.hom) :
    IsDesuspension IsProCorepresentable 0 W ↔ IsProCorepresentable W := by
  have hp {V : Over C} (hV : leftFibrations V.hom) : leftFibrations (pullback.snd V.hom (𝟙 C)) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hV
  let i (V : Over C) : V ≅ Over.mk (pullback.snd V.hom (𝟙 C)) :=
    (Over.isoMk (asIso (pullback.fst V.hom (𝟙 C))) (by simp [pullback.condition])).symm
  refine ⟨?_, fun h => ⟨𝟙 C, rfl, W, hW, h, _, isEquivalenceOver_of_overIso hW (hp hW) (i W)⟩⟩
  rintro ⟨S, rfl, V, hV, h, e, he⟩
  obtain ⟨e', he'⟩ := IsEquivalenceOver.exists_overHom_inverse (X := W)
    (Y := Over.mk (pullback.snd V.hom (𝟙 C))) (e := Over.homMk e he.1) hW (hp hV) he
  exact (h.of_isEquivalenceOver (hp hV)
    (isEquivalenceOver_of_overIso hV (hp hV) (i V))).of_isEquivalenceOver hW he'

end

variable {k : Type u} [CommRing k] {Y : Prestack k}

/-- **Connective pro-cotangent spaces**: the deformations of each point are pro-corepresentable. -/
theorem hasProCotangentSpaces_zero_iff : HasProCotangentSpaces Y 0 ↔
    ∀ y : Y.points _⦋0⦌, IsProCorepresentable (Over.mk (deformationsAt.module Y y)) :=
  forall_congr' fun y =>
    have := Cotangent.quasicategory_modulesOver (Y.proj.app _ y)
    isDesuspension_isProCorepresentable_zero_iff (leftFibrations_module Y y)

/-- **The union of the axes of the plane** has no pro-cotangent space at the origin. -/
theorem not_hasProCotangentSpaces_axes [Nontrivial k] :
    ¬ HasProCotangentSpaces (functorPrestack (axes k)) 0 := fun h => by
  obtain ⟨y, w, hw⟩ := exists_forall_isEmpty_edge_axes k
  have := Cotangent.quasicategory_modulesOver ((functorPrestack (axes k)).proj.app _ y)
  obtain ⟨v, h₀, h₁⟩ := (hasProCotangentSpaces_zero_iff.1 h y).exists_lowerBound (w false) (w true)
  obtain ⟨i, hi⟩ := hw v
  cases i
  exacts [not_isEmpty_iff.2 h₀ hi, not_isEmpty_iff.2 h₁ hi]

end ComplementaryLemmas.DeformationTheory

end
