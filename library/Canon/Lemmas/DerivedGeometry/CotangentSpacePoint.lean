import Canon.DerivedGeometry.CotangentSpace
import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.InitialObject
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.Quasicategory
import Canon.Lemmas.InfinityCat.DerivedRectification.InvertibleEdge
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.LeftStraighten.PushforwardRetract
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant
import Canon.Lemmas.InfinityCat.UnderVertex.InitialTrivial
import Canon.Lemmas.InfinityCat.UniversalMapFactor
import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# The cotangent space of the point

A point of the point prestack deforms uniquely, and contractible complexes are strongly initial,
so bounded below contractible complexes of projective modules are cotangent spaces of the
point.

## Main results

* `DerivedGeometry.CotangentSpacePoint.isCotangentSpace_of_homotopy`.
-/

namespace DerivedGeometry.CotangentSpacePoint

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits SSet
open DerivedGeometry.Prestack InfinityCat

noncomputable section

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

/-- The point of the point over `K`. -/
abbrev pointVertex (K : CommAlgCat.{u} k) : (Prestack.point k).points _⦋0⦌ :=
  (animatedAlgebras.ofSimplicialAlgebraFunctor k).app _
    (ComposableArrows.mk₀ (constantSimplicialAlgebra K))

/-- The last vertex of the edge of a simplicial module is the algebra `K`. -/
theorem augmentations_evalAt_one :
    augmentations K ≫ evalAt _ (stdSimplex.obj₀Equiv.symm (Fin.last 1)) =
      SSet.const ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app _
        (ComposableArrows.mk₀ (constantSimplicialAlgebra K))) := by
  have h : ι₁ ≫ nerveHomotopy (simplicialAugmentation K) =
      SSet.const (nerveEquiv.symm (constantSimplicialAlgebra K)) :=
    (ι₁_nerveHomotopy _).trans (nerveMap_const _)
  rw [SSet.evalAt, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
    ← Category.id_comp (augmentations K), ← comp_const (𝟙 _) (stdSimplex.obj₀Equiv.symm _)]
  rw [← lift_whiskerLeft, Category.assoc]
  erw [MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
  have h' : lift (const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 _) ≫
      (β_ (Δ[1] : SSet.{u + 1}) (nerve (SimplicialObject (ModuleCat.{u} K)))).hom = ι₁ := by
    ext n x <;> rfl
  rw [comp_const, reassoc_of% h', reassoc_of% h]
  exact const_comp _ _

/-- Every deformation of the point is determined by its simplicial module. -/
theorem isIso_deformations_proj_point :
    IsIso (deformations.proj K (Prestack.point k) (pointVertex K)) := by
  have hproj : (ihom (Δ[1] : SSet.{u + 1})).map (Prestack.point k).proj = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  have : IsIso ((ihom (Δ[1] : SSet.{u + 1})).map (Prestack.point k).proj) := by
    rw [hproj]
    exact inferInstanceAs (IsIso (𝟙 _))
  let P : SSet.{u + 1} :=
    pullback ((ihom (Δ[1] : SSet.{u + 1})).map (Prestack.point k).proj) (augmentations K)
  let last := evalAt (Prestack.point k).points
    (stdSimplex.obj₀Equiv.{u + 1}.symm (Fin.last 1))
  have he : (pullback.fst _ _ : P ⟶ _) = pullback.snd _ _ ≫ augmentations K := by
    have h := pullback.condition (f := (ihom (Δ[1] : SSet.{u + 1})).map (Prestack.point k).proj)
      (g := augmentations K)
    rw [hproj] at h
    exact (Category.comp_id _).symm.trans h
  have hlast : (pullback.fst _ _ : P ⟶ _) ≫ last = SSet.const (pointVertex K) := by
    rw [he]
    exact (Category.assoc _ _ _).trans
      ((congrArg (pullback.snd _ _ ≫ ·) augmentations_evalAt_one).trans (comp_const _ _))
  have htop : deformations K (Prestack.point k) (pointVertex K) = ⊤ := by
    refine top_unique fun n x _ => ?_
    change ((pullback.fst _ _ : P ⟶ _) ≫ last).app n x ∈
      (Subcomplex.ofSimplex (pointVertex K)).obj n
    rw [hlast]
    exact ⟨(SimplexCategory.isTerminalZero.from _).op, rfl⟩
  have : IsIso (deformations K (Prestack.point k) (pointVertex K)).ι := by
    rw [htop]
    infer_instance
  exact inferInstanceAs (IsIso (_ ≫ _))

/-- A zero complex is strongly initial in the differential graded nerve. -/
theorem isStronglyInitial_complexVertex_of_isZero {Z : ChainComplex (ModuleCat.{u} K) ℤ}
    (hZ : ∀ i, IsZero (Z.X i)) : IsStronglyInitial (complexVertex Z) := by
  intro n σ hσ
  have hT : ∀ (V : ChainComplex (ModuleCat.{u} K) ℤ) (p : ℤ),
      Subsingleton ((EnrichedDGCategory.hom (k := ℤ) Z V).X p) := fun V p =>
    ⟨fun a b => CochainComplex.HomComplex.Cochain.ext _ _ fun i j _ => (hZ (-i)).eq_of_src _ _⟩
  let D := InfinityCat.dgNerve ℤ (ChainComplex (ModuleCat.{u} K) ℤ)
  have hmem : ∀ (m : SimplexCategoryᵒᵖ) (x : D.obj m),
      x ∈ (InfinityCat.fullSubcomplex D {x | DGNerve.Simplex.obj x 0 ∈ (Set.univ : Set _)}).obj m :=
    fun _ _ _ => Set.mem_univ _
  obtain ⟨τ, hτ⟩ := DGNerve.isStronglyInitial_of_subsingleton_hom (P := Set.univ) hT
    (v := ⟨complexVertex Z, hmem _ _⟩) rfl n
    (Subcomplex.lift σ (fun m y _ => hmem m y)) (Subtype.ext hσ)
  refine ⟨τ ≫ Subcomplex.ι _, ?_⟩
  rw [reassoc_of% hτ]
  exact Subcomplex.lift_ι _ _

/-- A contractible complex is strongly initial in the differential graded nerve. -/
theorem isStronglyInitial_complexVertex {L : ChainComplex (ModuleCat.{u} K) ℤ}
    (H : _root_.Homotopy (𝟙 (EnrichedDGCategory.reindexUp _ L)) 0) :
    IsStronglyInitial (complexVertex L) := by
  let Z : ChainComplex (ModuleCat.{u} K) ℤ :=
    (HomologicalComplex.single _ _ (0 : ℤ)).obj (ModuleCat.of K PUnit.{u + 1})
  have h0 : IsZero (ModuleCat.of K PUnit.{u + 1}) := ModuleCat.isZero_of_subsingleton _
  have hZ : ∀ i, IsZero (Z.X i) := fun i => by
    by_cases hi : i = 0
    · subst hi
      exact h0.of_iso (HomologicalComplex.singleObjXSelf _ _ _)
    · exact HomologicalComplex.isZero_single_obj_X _ _ _ _ hi
  have hid : 𝟙 (EnrichedDGCategory.reindexUp _ Z) = 0 :=
    HomologicalComplex.hom_ext _ _ fun i => (hZ (-i)).eq_of_src _ _
  obtain ⟨z, hz⟩ := CochainComplex.HomComplex.Cochain.equivHomotopy _ _ H
  rw [CochainComplex.HomComplex.Cochain.ofHom_zero, add_zero] at hz
  let D := InfinityCat.dgNerve ℤ (ChainComplex (ModuleCat.{u} K) ℤ)
  let τ : D _⦋2⦌ := DerivedRectification.triangle (a := Z) (b := L) (d := Z) 0 0 (𝟙 _) 0 (by
    simp [hid])
  let τ' : D _⦋2⦌ := DerivedRectification.triangle (a := L) (b := Z) (d := L) 0 0 (𝟙 _) (-z) (by
    simp [hz])
  have hv : ∀ {v w : D _⦋0⦌}, DGNerve.Simplex.obj v = DGNerve.Simplex.obj w → v = w :=
    fun h => DerivedRectification.simplex_zero_ext h
  let e : SSet.Edge (complexVertex Z) (complexVertex L) := SSet.Edge.mk (D.δ 2 τ)
    (hv (funext fun i => by fin_cases i; rfl)) (hv (funext fun i => by fin_cases i; rfl))
  let e' : SSet.Edge (complexVertex L) (complexVertex Z) := SSet.Edge.mk (D.δ 0 τ)
    (hv (funext fun i => by fin_cases i; rfl)) (hv (funext fun i => by fin_cases i; rfl))
  refine (isStronglyInitial_complexVertex_of_isZero hZ).of_invStruct (e := e)
    { inv := e'
      homInvId := SSet.Edge.CompStruct.mk τ rfl rfl ?_
      invHomId := SSet.Edge.CompStruct.mk τ' ?_ ?_ ?_ }
  all_goals exact (DerivedRectification.simplex_one_ext (A := ModuleCat.{u} K)
    (funext fun i => by fin_cases i <;> rfl) (heq_of_eq rfl))

/-- A bounded below contractible complex of projective modules is a cotangent space of the
point. -/
theorem isCotangentSpace_of_homotopy {L : ChainComplex (ModuleCat.{u} K) ℤ}
    (H : _root_.Homotopy (𝟙 (EnrichedDGCategory.reindexUp _ L)) 0)
    (hP : ∀ i, Projective (L.X i)) (hb : ∃ n : ℤ, ∀ i < n, IsZero (L.X i)) :
    IsCotangentSpace K (Prestack.point k) (pointVertex K) L := by
  have := isIso_deformations_proj_point (K := K)
  have hR : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (mapsFrom.proj L) :=
    MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
      (IsPullback.of_hasPullback _ _)
      (underVertex.rlp_monomorphisms_forget (isStronglyInitial_complexVertex H))
  obtain ⟨s, -, hs⟩ := exists_lift_of_rlp_mono hR
    (⊥ : (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}).Subcomplex).ι
    (Subcomplex.isInitialBot.to _) (𝟙 _) (Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨G, hG, hG₀, hG₁, -⟩ := LeftStraighten.exists_contraction_of_section hR hs
  have hl : leftFibrations (mapsFrom.proj L) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback _ _) (underVertex.leftFibrations_forget _)
  have hE : InnerFibration (deformations.proj K (Prestack.point k) (pointVertex K)) := by
    infer_instance
  let q := asIso (deformations.proj K (Prestack.point k) (pointVertex K))
  refine ⟨rfl, hP, hb, q.hom ≫ s, ?_, mapsFrom.proj L ≫ q.inv, ?_, ?_, ?_⟩
  · rw [Category.assoc, hs, Category.comp_id, asIso_hom]
  · simp [q]
  · rw [show (q.hom ≫ s) ≫ mapsFrom.proj L ≫ q.inv = 𝟙 _ by simp [reassoc_of% hs]]
    exact CatTransfer.areNaturallyEquivalentOver_rfl _
  · have hB : (SSet.Quasicategory (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) :=
      inferInstance
    rw [show (mapsFrom.proj L ≫ q.inv) ≫ q.hom ≫ s = mapsFrom.proj L ≫ s by simp]
    exact CatTransfer.areNaturallyEquivalentOver_symm (leftFibrations.isCoCartesianFibration hl)
      (areNaturallyEquivalentOver_of_overHomotopy (T := Over.mk (mapsFrom.proj L))
        (Q := Over.mk (mapsFrom.proj L)) hl G hG₀ hG₁ hG)

/-- Zero complexes are cotangent spaces of the point. -/
theorem isCotangentSpace_of_isZero {L : ChainComplex (ModuleCat.{u} K) ℤ}
    (hL : ∀ i, IsZero (L.X i)) :
    IsCotangentSpace K (Prestack.point k) (pointVertex K) L :=
  isCotangentSpace_of_homotopy (Homotopy.ofEq
      (HomologicalComplex.hom_ext _ _ fun i => (hL (-i)).eq_of_src _ _))
    (fun i => (hL i).projective) ⟨0, fun i _ => hL i⟩

end

end DerivedGeometry.CotangentSpacePoint
