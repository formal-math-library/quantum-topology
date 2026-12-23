import Canon.FactorizationHomology.SurfaceHomologyFunctor
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Proofs.Composites
import Canon.Lemmas.FactorizationHomology.Particles.Arrows
import Canon.Lemmas.FactorizationHomology.Particles.Proofs.KanExtension
import Canon.Lemmas.FactorizationHomology.Particles.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.LeftKanExtensionAlong
import Canon.Lemmas.InfinityCat.Proofs.SpacesTimesColimits

/-!
# Arrows of spaces and factorization homology

Arrows of spaces, with their products, are a symmetric monoidal infinity-category that is compatible
with small colimits. A functor from surfaces to arrows of spaces is symmetric monoidal, or a left
Kan extension from the disks, when this is so at both ends of the arrows.

## Main results

* `InfinityCat.SpaceArrows.isSymMonFunctor_of_eval`
* `InfinityCat.SpaceArrows.isLeftKanExtendedFromDisk2_of_eval`
-/

universe u

open CategoryTheory SSet Simplicial Opposite SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.strongMaps

variable {B N K J : SSet.{u}}

/-- The map of fibres of an identity is an isomorphism. -/
theorem isIso_fibreMap_id {p q : B ⟶ N} (h : 𝟙 B ≫ p = q) (s : N _⦋0⦌) :
    IsIso (fibreMap (𝟙 B) h s) := by
  obtain rfl : p = q := (Category.id_comp p).symm.trans h
  have : fibreMap (𝟙 B) h s = 𝟙 _ := by
    rw [← cancel_mono (fibre p s).ι]
    rfl
  rw [this]
  infer_instance

/-- Cocones of arrows are colimit cocones if their values are. -/
theorem isColimitCocone_of_fibreEval {D : Type u} [Category.{0} D] {p : B ⟶ nerve D}
    (hp : InnerFibration p) (v₀ : K _⦋0⦌) (s : (nerve D) _⦋0⦌)
    {h : J ⊗ Δ[1] ⟶ (fibre (proj (𝟙 B) p v₀) s : SSet.{u})}
    {x : (fibre (proj (𝟙 B) p v₀) s : SSet.{u}) _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x)
    (H : ∀ v, IsColimitCocone (h ≫ fibreEval v₀ s v) ((fibreEval v₀ s v).app _ x)) :
    IsColimitCocone h x := by
  have := quasicategory_fibre p s
  obtain ⟨a, b, sq, ha, hb⟩ := exists_isPullback_fibre (d := 𝟙 B) (p := p) v₀ s
  have := isIso_fibreMap_id (rfl : 𝟙 B ≫ p = _) s
  have : IsIso b := by
    have : IsIso ((ihom (vertices K : SSet.{u})).map (fibreMap (𝟙 B) (rfl : 𝟙 B ≫ p = _) s)) :=
      inferInstance
    exact sq.isIso_snd_of_isIso
  refine (isColimitCocone_comp_iso_iff b h x).1 (isColimitCocone_of_evalAt
    (ι₁_comp_comp_eq_const _ hx) fun v => ?_)
  rw [Category.assoc, hb]
  have := (isColimitCocone_comp_iso_iff (fibreMap (𝟙 B) (rfl : 𝟙 B ≫ p = _) s) _ _).2 (H v)
  rw [Category.assoc] at this
  exact (congrArg (fun φ => IsColimitCocone (h ≫ fibreEval v₀ s v ≫ fibreMap (𝟙 B) rfl s)
    (φ.app _ x)) (hb v)).mpr this

end InfinityCat.strongMaps

namespace InfinityCat.SpaceArrows

open FactorizationHomology

/-- Arrows of spaces are a symmetric monoidal infinity-category. -/
instance : IsSymmetricMonoidal SpaceArrows.proj :=
  strongMaps.isSymmetricMonoidal_proj (by rw [Category.id_comp]; infer_instance) inferInstance
    (fun e he => by rw [Category.id_comp] at he; exact he) _

/-- Arrows of spaces are compatible with small colimits. -/
theorem isCompatibleWithColimitsOfShape_proj {J : SSet.{1}} (hJ : ∀ m, Small.{0} (J.obj m)) :
    IsCompatibleWithColimitsOfShape J (𝟙 NFin.{1}) SpaceArrows.proj :=
  strongMaps.isCompatibleWithColimitsOfShape_proj (by rw [Category.id_comp]; infer_instance)
    inferInstance (fun e he => by rw [Category.id_comp] at he; exact he) _
    (by rw [Category.id_comp]; exact SpacesTimes.isCompatibleWithColimitsOfShape_proj hJ)
    fun h x hx => by
      have := strongMaps.isIso_fibreMap_id (rfl : 𝟙 SpacesTimes.{0} ≫ SpacesTimes.proj = _)
        (NFin.pt 1)
      exact (isColimitCocone_comp_iso_iff _ _ _).2 hx

variable {s : Bool}

/-- A functor from surfaces to arrows of spaces is symmetric monoidal if its values are. -/
theorem isSymMonFunctor_of_eval {F : (Mfld2Op.{0} s).1 ⟶ SpaceArrows}
    (hF : F ≫ SpaceArrows.proj = (Mfld2Op.{0} s).2)
    (H : ∀ v, IsSymMonFunctor (Mfld2Op.{0} s).2 SpacesTimes.proj (F ≫ strongMaps.eval _ _ v)) :
    IsSymMonFunctor (Mfld2Op.{0} s).2 SpaceArrows.proj F := by
  have h : 𝟙 SpacesTimes.{0} ≫ SpacesTimes.proj = SpacesTimes.proj := Category.id_comp _
  exact ⟨hF, fun e he => (strongMaps.isCoCartesianEdge_proj_iff (d := 𝟙 SpacesTimes.{0})
    ((congrArg IsCoCartesianFibration h).mpr SpacesTimes.isCoCartesianFibration_proj)
    SpacesTimes.isCoCartesianFibration_proj
    (fun e he => (congrArg (IsCoCartesianEdge · e) h).mp he) _ _).2 fun v =>
      (congrArg (IsCoCartesianEdge · _) h).mpr ((H v).2 e he)⟩

/-- A functor from surfaces to arrows of spaces is a left Kan extension from the disks if its values
are. -/
theorem isLeftKanExtendedFromDisk2_of_eval {F : (Mfld2Op.{0} s).1 ⟶ SpaceArrows}
    (hF : F ≫ SpaceArrows.proj = (Mfld2Op.{0} s).2)
    (H : ∀ v, IsLeftKanExtendedFromDisk2.{0, 0} s false SpacesTimes.proj
      (F ≫ strongMaps.eval _ _ v)) :
    IsLeftKanExtendedFromDisk2.{0, 0} s false SpaceArrows.proj F := fun M hM => by
  have h (v) : (F ≫ strongMaps.eval _ _ v) ≫ SpacesTimes.proj = (Mfld2Op.{0} s).2 := by
    have := strongMaps.eval_comp_comp (𝟙 SpacesTimes.{0}) SpacesTimes.proj v
      (stdSimplex.obj₀Equiv.symm 0)
    rw [Category.id_comp] at this
    rw [Category.assoc, this, hF]
  refine (isColimitCocone_subcomplexOverCocone_underlyingMap_iff _ _ hF).1
    (strongMaps.isColimitCocone_of_fibreEval SpacesTimes.isCoCartesianFibration_proj.1 _ _ ?_
      fun v => ?_)
  · exact ι₁_comp_comp_eq_const _ (ι₁_subcomplexOverCocone _ _ _)
  · have := (isColimitCocone_subcomplexOverCocone_underlyingMap_iff _ _ (h v)).2 (H v M hM)
    have h' := strongMaps.isIso_fibreMap_id (rfl : 𝟙 SpacesTimes.{0} ≫ SpacesTimes.proj = _)
      (NFin.pt 1)
    exact (@isColimitCocone_comp_iso_iff _ _ _ _ h' _ _).1 this

end InfinityCat.SpaceArrows

end
