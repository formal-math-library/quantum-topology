/-
Excision at a collar-gluing from left Kan extension.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Conical.CollarConstancyEdge
import Canon.Bridge.Proofs.FactorizationHomology.Conical.Theories.EmbeddedDescent
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.ContainsEndsColimit
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Gaps.RelativeTensor

/-!
# Excision at a collar-gluing

At a collar-gluing of a `B`-manifold the preimages of the disc-like subsets with both end points
have a member around each finite set of points, and those containing a given disk are closed under
intersections.  So for a functor left Kan extended from disks their values have colimit the value
at the manifold, and if the functor is symmetric monoidal it satisfies ⊗-excision, the spaces of
embeddings being Kan complexes.

## Main results

* `BManifold.isColimitCocone_containsEnds_of_leftKanExtended`
* `BManifold.isExcisive_of_leftKanExtended`

See more: Ayala, Francis, Tanaka, *Factorization homology of stratified spaces*, Lemma 2.25.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial SSet Topology InfinityCat Set
open FactorizationHomology.IntervalOp (Disc EndsSet)
open FactorizationHomology.Bridge (endsChains endsInverse isIso_endsChains)

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  {V : SSet.{1}} {q : V ⟶ NFin.{1}} [IsSymmetricMonoidal q]
  {F : mfldTensor B P ⟶ V} [IsManifoldProperty P] [Quasicategory snglrNerve]
  [∀ X Y : SnglrFam, KanComplex (SimplicialCategory.sHom X Y)]
  [∀ X Y : ConicallySmoothStratifiedSpace, KanComplex (embeddingSpace X Y)]
  {M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌} {f : C(Points M, ℝ)}
  {T : (FactorizationHomology.IntervalOp.{0} (Icc (-1 : ℝ) 1)).1 ⟶ mfldTensor B P}
  {d : nerve (Disc.{0} (Icc (-1 : ℝ) 1)) ⟶ altSliceOver (SSet.yonedaEquiv.symm M)}

/-- The values on the preimages of the subsets with both end points have colimit the value at the
manifold. -/
theorem isColimitCocone_containsEnds_of_leftKanExtended (hF : F ≫ q = mfldTensor.proj B P)
    (hlan : IsLeftKanExtendedFromDisks B q F)
    (hM : IsCollarGluing M f) (hd : IsCollarAlgebra M f T d) :
    IsColimitCocone
      ((nerveMap Disc.containsEnds.{0}.ι ≫ d) ▷ Δ[1] ≫ altSliceOver.cocone M ≫ underlyingMap F hF)
      ((underlyingMap F hF).app _ M) := by
  have : Quasicategory (underlying q : SSet.{1}) := quasicategory_fibre q _
  let J : nerve EndsSet.{0} ⟶ nerve (Disc.{0} (Icc (-1 : ℝ) 1)) :=
    { app := fun _ => ↾fun x => x ⋙ endsInverse.{0} ⋙ Disc.containsEnds.ι
      naturality := fun _ _ _ => rfl }
  let e := J ≫ d
  have hrange : ∀ t : EndsSet.{0},
      overRange M (e.app _ (nerveEquiv.symm t)) = f ⁻¹' t.down.1 := fun t => by
    have h := hd.2.2.2.1 (nerveEquiv.symm ((endsInverse.obj t).obj))
    rw [Equiv.apply_symm_apply] at h
    have hJ : J.app (op ⦋0⦌) (nerveEquiv.symm t) = nerveEquiv.symm (endsInverse.obj t).obj :=
      ComposableArrows.ext₀ rfl
    show overRange M (d.app _ (J.app (op ⦋0⦌) (nerveEquiv.symm t))) = _
    rw [hJ]
    exact h
  have he : IsByEmbeddings B
      ((e ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι) := by
    obtain ⟨s, hs⟩ := hd.2.2.2.2.2.2
    refine ⟨J ▷ Δ[1] ≫ s, ?_⟩
    rw [Category.assoc, hs]
    simp only [e, comp_whiskerRight, Category.assoc]
    rfl
  have hcol := isColimitCocone_of_isByEmbeddings hF hlan e he (fun A hA => ?_)
    fun A ⟨t₀, ht₀⟩ => ?_
  · have := isIso_endsChains.{0}
    have hJ : endsChains.{0} ≫ J = nerveMap Disc.containsEnds.{0}.ι := SSet.hom_ext fun _ =>
      ConcreteCategory.hom_ext _ _ fun x => CategoryTheory.Functor.ext (fun _ => rfl)
        fun _ _ _ => ULift.ext _ _ (Subsingleton.elim _ _)
    have h' := Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso endsChains.{0}
      (isColimitCocone_iff_isColimitCylinder.1 hcol)
    refine isColimitCocone_iff_isColimitCylinder.2 ?_
    rw [← hJ, Category.assoc, comp_whiskerRight_assoc]
    exact h'
  · obtain ⟨U, hU, h₁, h₂, hPU⟩ :=
      FactorizationHomology.IntervalOp.exists_isDiscLike_superset_of_finite (hA.image f)
        (fun _ ⟨x, _, e⟩ => e ▸ hM.1 x)
    exact ⟨⟨⟨U, hU, h₁, h₂⟩⟩, fun x hx => (hrange _).ge (hPU ⟨x, hx, rfl⟩)⟩
  · have : Quiver.IsThin (ObjectProperty.FullSubcategory fun t : EndsSet.{0} =>
        A ⊆ overRange M (e.app _ (nerveEquiv.symm t))) := fun _ _ =>
      ⟨fun _ _ => InducedCategory.hom_ext (Subsingleton.elim _ _)⟩
    refine isWeakEquivalence_terminalFrom_nerve_of_choice
      (fun t => ⟨⟨⟨t.obj.down.1 ∩ t₀.down.1, t.obj.down.2.1.inter t₀.down.2.1,
        ⟨t.obj.down.2.2.1, t₀.down.2.2.1⟩, ⟨t.obj.down.2.2.2, t₀.down.2.2.2⟩⟩⟩,
        fun p hp => (hrange _).ge ⟨(hrange _).le (t.property hp), (hrange _).le (ht₀ hp)⟩⟩)
      ⟨t₀, ht₀⟩ (fun t => ?_) (fun t => ?_) fun {t t'} a => ?_
    · exact ⟨ObjectProperty.homMk (homOfLE fun _ hx => hx.1)⟩
    · exact ⟨ObjectProperty.homMk (homOfLE fun _ hx => hx.2)⟩
    · exact ⟨ObjectProperty.homMk (homOfLE fun _ hx => ⟨(leOfHom a.hom) hx.1, hx.2⟩)⟩

/-- **Excision from left Kan extension.**  A symmetric monoidal functor on `B`-manifolds left Kan
extended from disks satisfies ⊗-excision, if the spaces of embeddings are Kan complexes. -/
theorem isExcisive_of_leftKanExtended (hF : IsSymMonFunctor (mfldTensor.proj B P) q F)
    (hlan : IsLeftKanExtendedFromDisks B q F) :
    IsExcisive B q F := by
  refine ⟨hF, fun M f hM T d hd => ?_⟩
  obtain ⟨-, j, X₀, φ, ψ, -⟩ := id hM
  have hconst := isInvertibleEdge_map_inclEdge hM hd
  have hT := isAlgebra_collarAlgebra_comp hF hd hconst
  let h := d ▷ Δ[1] ≫ altSliceOver.cocone M ≫ underlyingMap F hF.1
  let x := (underlyingMap F hF.1).app _ M
  have hh : h ≫ (underlying q).ι =
      d ▷ Δ[1] ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι ≫ F := by
    simp only [h, Category.assoc, underlyingMap_ι]
  have hx : ι₁ ≫ h = SSet.const x := by
    rw [ι₁_comp_assoc, reassoc_of% (altSliceOver.ι₁_cocone M), SSet.const_comp, SSet.comp_const]
  have h₀ : ι₀ ≫ h ≫ (underlying q).ι =
      nerveMap (Disc.single (Icc (-1 : ℝ) 1)) ≫ T ≫ F := by
    rw [hh, ι₀_comp_assoc, reassoc_of% (altSliceOver.ι₀_cocone M)]
    have e := congrArg (· ≫ F) hd.2.2.1
    simp only [Category.assoc] at e ⊢
    exact e
  have hcol := isColimitCocone_containsEnds_of_leftKanExtended hF.1 hlan hM hd
  rw [comp_whiskerRight_assoc] at hcol
  refine ⟨FactorizationHomology.IntervalOp.reparam ψ ≫ T ≫ F,
    isModulePair_collarAlgebra_comp hF hd hconst ψ, ?_, h, x, hh, hx,
    FactorizationHomology.Bridge.exists_bar_of_isColimitCocone hT h₀ hx hcol⟩
  exact h₀ ▸ (congrArg (ι₀ ≫ ·) hh.symm)

end BManifold

end
