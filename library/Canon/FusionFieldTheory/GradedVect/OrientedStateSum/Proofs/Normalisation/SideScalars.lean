/-
The sides of a selected sphere have only scalar transformations of themselves.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutEdgeReading
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CyclicHalf
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.Point
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.PartLabels

/-!
# The scalars of the sides of a selected sphere

The label of the disc of a selected point has a one-dimensional value after its right adjoint, so
both labels have only scalar transformations of themselves.  An edge read as such a label between
invertible 1-morphisms has then only scalar transformations of itself.

## Main results

* `FusionFieldTheory.Handles.exists_eq_smul_id_leftAdjoint`: from a right adjoint to the left one.
* `FusionFieldTheory.Handles.exists_eq_smul_id_of_conj`: between invertible 1-morphisms.
* `FusionFieldTheory.SelectedPointData.isSemisimple_disc`: the composite of the disc is semisimple.
* `FusionFieldTheory.SelectedPointData.exists_eq_smul_id_disc`: **the two sides of a disc.**
* `FusionFieldTheory.Handles.exists_eq_smul_id_of_arrowComponent`: **an edge in the component of
  an arrow with scalar transformations.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge TensorCat Module
open HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open TensorCat (FinTensorCat FinBimodCat TCPresentation oneHom)
open TensorCat.FinTensorCat (vect)
open TensorCat.FinBimodCat (regular)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

section Adjoint

variable {k : Type} [Field k] {Q : FinBimodCat k (vect k) (vect k)}
  {p : regular (vect k) ⟶ Q} {t : Q ⟶ regular (vect k)}

/-- A left adjoint of a label with only scalar transformations of itself has only scalar ones. -/
theorem exists_eq_smul_id_leftAdjoint (a : Bicategory.Adjunction p t)
    (hend : ∀ u : t ⟶ t, ∃ c : k, u = c • 𝟙 t) (x : p ⟶ p) : ∃ c : k, x = c • 𝟙 p := by
  let mate : (t ⟶ t) → (p ⟶ p) := fun u =>
    (λ_ p).inv ≫ a.homEquiv₂.symm (a.homEquiv₁.symm ((ρ_ t).hom ≫ u))
  have hsurj : Function.Surjective mate := fun y => ⟨(ρ_ t).inv ≫ a.homEquiv₁
    (a.homEquiv₂ ((λ_ p).hom ≫ y)), by simp [mate]⟩
  have hmate : ∀ c : k, mate (c • 𝟙 t) = c • mate (𝟙 t) := fun c => by
    have hw : ∀ z : 𝟙 (regular (vect k)) ⟶ p ≫ t, (c • z) ▷ p = c • z ▷ p := fun z =>
      (Bicategory.postcomp (regular (vect k)) p).map_smul (f := z) c
    simp only [mate, Linear.comp_smul, homEquiv₁_symm_smul,
      Bicategory.Adjunction.homEquiv₂_symm_apply, hw, Linear.smul_comp]
  have hline : ∀ y : p ⟶ p, ∃ c : k, y = c • mate (𝟙 t) := fun y => by
    obtain ⟨u, rfl⟩ := hsurj y
    obtain ⟨c, rfl⟩ := hend u
    exact ⟨c, hmate c⟩
  obtain ⟨c₀, hc₀⟩ := hline (𝟙 p)
  obtain ⟨c, hc⟩ := hline x
  by_cases h₀ : c₀ = 0
  · have h : 𝟙 p = 0 := by rw [hc₀, h₀, zero_smul]
    exact ⟨0, by rw [zero_smul, ← Category.comp_id x, h, Limits.comp_zero]⟩
  · exact ⟨c / c₀, by rw [hc, hc₀, smul_smul, div_mul_cancel₀ c h₀]⟩

end Adjoint

variable {k : Type} [Field k] {C D : FinTensorCat.{0, 0, 1} k}

/-- A 1-morphism isomorphic to one with only scalar transformations of itself between invertible
1-morphisms has only scalar ones. -/
theorem exists_eq_smul_id_of_conj {M M' N' N : FinBimodCat k C D} {u : M ⟶ M'} {s : M' ⟶ N'}
    {v : N' ⟶ N} (hu : IsInvertible u) (hv : IsInvertible v)
    (hs : ∀ x : s ⟶ s, ∃ r : k, x = r • 𝟙 s) {f : M ⟶ N} (e : f ≅ u ≫ s ≫ v) (x : f ⟶ f) :
    ∃ r : k, x = r • 𝟙 f := by
  have := Extension.isEquivalence_precomp_postcomp hu hv
  let F := Bicategory.precomp N' u ⋙ Bicategory.postcomp M v
  let e' : f ≅ F.obj s := e ≪≫ (α_ u s v).symm
  obtain ⟨y, hy⟩ := F.map_surjective (e'.inv ≫ x ≫ e'.hom)
  obtain ⟨r, rfl⟩ := hs y
  have h : F.map (r • 𝟙 s) = r • 𝟙 (F.obj s) :=
    ((congrArg (Bicategory.postcomp M v).map
        ((Bicategory.precomp N' u).map_smul (f := 𝟙 s) r)).trans
      ((Bicategory.postcomp M v).map_smul r _)).trans (congrArg (r • ·) (F.map_id s))
  rw [h] at hy
  refine ⟨r, ?_⟩
  rw [← cancel_epi e'.inv, ← cancel_mono e'.hom, Category.assoc, ← hy]
  simp

variable [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation k A)
  {H : NUpleSimplicialSpace.{0} 2} (hH : IsCompleteNFoldSegal H)
  (Φ : oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D) ⟶ H)
  {Y : SimplicialObject (SimplicialObject SSet.{0})}
  {hr : ∀ a, IsSegalSpace (Y.obj a)} {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
  (ψ : Y ⟶ H.cells 1) {ι : Type} {a : ι → MarkedBicat (isMarked_pinned hr hc)}
  {M : ι → FinBimodCat k C D}
  {e : ∀ i, Bicategory.Equivalence ((hubMap P hH Φ).pseudofunctor.obj (Dualizable.twoPt P (M i)))
    ((markMapToHub hH hr hc ψ).pseudofunctor.obj (a i))}
  (E : HomReading a M) (hΦ : ∀ K, IsWeakEquivalence (Φ.app K))
  (hE : ∀ i j, Nonempty (E.hom i j ⋙ (twoReading P M).hom i j ⋙
      (hubMap P hH Φ).pseudofunctor.toPrelaxFunctor.mapFunctor _ _ ≅
    (markMapToHub hH hr hc ψ).pseudofunctor.toPrelaxFunctor.mapFunctor (a i) (a j) ⋙
      HomReading.conjFunctor (e i) (e j)))

include hΦ hE in
/-- **An edge in the component of an arrow with only scalar transformations is read with only
scalar ones.** -/
theorem exists_eq_smul_id_of_arrowComponent {i j : ι} (f : a i ⟶ a j) (s : M i ⟶ M j)
    (hs : ∀ x : s ⟶ s, ∃ r : k, x = r • 𝟙 s)
    (z : (H.obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) _⦋0⦌)
    (hf : SSet.π₀.mk (mapPoint ψ (mapPoint (pinnedι Y) f.edge)) = edgePlace z)
    (hz : SSet.π₀.mk z = arrowComponent P Φ s) (x : (E.hom i j).obj f ⟶ (E.hom i j).obj f) :
    ∃ r : k, x = r • 𝟙 _ := by
  obtain ⟨u, v, hu, hv, ⟨i'⟩⟩ := exists_reading_iso_conj P hH Φ ψ E hΦ hE f s z hf hz
  exact exists_eq_smul_id_of_conj hu hv hs i' x

end FusionFieldTheory.Handles

namespace FusionFieldTheory

open CobordismLow.DualLink
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)
open CobordismLow.Opens (fieldBord)
open FusionFieldTheory.TwoDim HigherBord Canon.Bordism CobordismLow

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {P : TCPresentation k A}
  {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)}
  {hD₃ : IsSymmetricMonoidalComplete D} {ι : D ⟶ A}
  {u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)} {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {E : FinTensorCat.{0, 0, 1} k}
  {T : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E}
  {pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
  {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
  {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
  {f₁ : a ⟶ b} {f₂ : b ⟶ a}
  {h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1}
  {h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2}
  {c : FinBimodCat k (vect k) E} {Q : FinBimodCat k (vect k) (vect k)}
  (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c)
  (cQ : FinBimodCat.Composite c T.evaluation Q)

omit [IsAlgClosed k] in
include S cQ in
/-- The composite of the disc of a selected point is semisimple. -/
theorem SelectedPointData.isSemisimple_disc : IsSemisimple Q.carrier := by
  have hV := Dualizable.isSplitSeparable_finTensorCat_vecG (k := k) ω
  have : IsSemisimple (VecG.finTensorCat k ω).carrier := hV.separable.2.1.toIsSemisimple
  have := Boundary.simple_unit_vecG (k := k) ω
  exact Boundary.isSemisimple_composite_evaluation T S.cap.reading S.selection.cap
    (Separable.isSeparable_product T hV.separable (FinTensorCat.isSeparable_mop _ hV.separable))
    (Dualizable.exists_eq_smul_id_product T hV.scalar
      (Dualizable.exists_eq_smul_id_mop hV.scalar)) hV.scalar cQ

include S cQ in
/-- **The two sides of a disc.** The label of the disc of a selected point and every label right
adjoint to it have only scalar transformations of themselves. -/
theorem SelectedPointData.exists_eq_smul_id_disc {s : regular (vect k) ⟶ Q}
    (hs : S.cap.reading.two s = (S.cap.reading.unit (vect k)).hom ≫ S.selection.cap.unit ≫
      (S.cap.reading.comp cQ).hom)
    {t : Q ⟶ regular (vect k)} (adj : Bicategory.Adjunction s t) :
    (∀ x : s ⟶ s, ∃ r : k, x = r • 𝟙 s) ∧ ∀ y : t ⟶ t, ∃ r : k, y = r • 𝟙 t := by
  have hV := Dualizable.isSplitSeparable_finTensorCat_vecG (k := k) ω
  have : IsSemisimple (VecG.finTensorCat k ω).carrier := hV.separable.2.1.toIsSemisimple
  have := Boundary.simple_unit_vecG (k := k) ω
  have h₁ : finrank k (t ⟶ t) = 1 := (Handles.finrank_hom_of_adjunction adj t).trans
    (Normalisation.finrank_comp_unit_label_rightAdjoint T S.cap.reading
      (Separable.isSeparable_product T hV.separable
        (FinTensorCat.isSeparable_mop _ hV.separable))
      (Dualizable.exists_eq_smul_id_product T hV.scalar
        (Dualizable.exists_eq_smul_id_mop hV.scalar)) hV.scalar S.selection.cap cQ hs adj)
  have ht : ∀ y : t ⟶ t, ∃ r : k, y = r • 𝟙 t := fun y => by
    by_cases h₀ : 𝟙 t = 0
    · exact ⟨0, by rw [zero_smul, ← Category.comp_id y, h₀, Limits.comp_zero]⟩
    · exact ((finrank_eq_one_iff_of_nonzero' (𝟙 t) h₀).1 h₁ y).imp fun _ h => h.symm
  exact ⟨fun x => Handles.exists_eq_smul_id_leftAdjoint adj ht x, ht⟩

end FusionFieldTheory
