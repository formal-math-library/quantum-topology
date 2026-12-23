import Canon.Bridge.Proofs.InfinityCat.KanExtensions.BaseChange
import Canon.Bridge.Proofs.InfinityCat.LeftBaseChange.SmoothFibres
import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedInitial
import Canon.Bridge.Proofs.InfinityCat.Presheaves.DensityExtension
import Canon.Bridge.Proofs.InfinityCat.Presheaves.LeftFibrationClassifier
import Canon.Bridge.Proofs.InfinityCat.Presheaves.PointFamilies
import Canon.Lemmas.InfinityCat.ConstantDiagramColimit
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance
import Canon.Lemmas.InfinityCat.StronglyInitialContraction

/-!
# A left fibration has one classifying functor to spaces

For `p : E ⟶ B` call a map from the collage of `p` to spaces pointed if it is the point on `E` and,
at every vertex `b`, gives a weak equivalence from the slice of `E` over `b` to the points of its
value.  It is then a pointwise left Kan extension of the point along `p`, so two pointed maps have
equivalent restrictions to `B`.  Pointed maps pull back along fibrewise weak equivalences over maps
of bases.  The universal left fibration has one whose restriction is equivalent to the identity,
as both it and the projection are pointed for the inclusion of the point.  So functors with
equivalent classified fibrations are equivalent.

See more: Lurie, *Higher topos theory*, Theorem 2.2.1.2 and Proposition 4.3.2.15.

## Main results

* `InfinityFoundations.areNaturallyEquivalent_of_isEquivalenceOver`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe w u

noncomputable section

namespace SSet.mapCollage

variable {C D : SSet.{u}} (f : C ⟶ D)

/-- The fibre over a vertex in the slice over it. -/
def fibreToSlice (b : D _⦋0⦌) : (InfinityCat.fibre f b : SSet.{u}) ⟶
    (baseChange.complex f (overVertex.forget b) : SSet.{u}) :=
  Subcomplex.lift (lift (SSet.const (overVertex.idVertex b)) (InfinityCat.fibre f b).ι) (by
    rintro m - ⟨z, rfl⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.const_comp
      (X := (InfinityCat.fibre f b : SSet.{u})) (overVertex.idVertex b) (overVertex.forget b)) m)
      z).trans ?_
    rw [overVertex.forget_idVertex]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (InfinityCat.fibre_ι_comp f b) m) z).symm)

@[reassoc]
theorem fibreToSlice_ι (b : D _⦋0⦌) :
    fibreToSlice f b ≫ (baseChange.complex f (overVertex.forget b)).ι =
      lift (SSet.const (overVertex.idVertex b)) (InfinityCat.fibre f b).ι :=
  rfl

variable {f} in
/-- The fibre of a left fibration is right anodyne in the slice. -/
theorem rightAnodyne_fibreToSlice (hf : leftFibrations f) (b : D _⦋0⦌) :
    rightAnodyne (fibreToSlice f b) := by
  have h : (SSet.const (overVertex.idVertex b) : Δ[0] ⟶ overVertex b) ≫
      overVertex.forget b = SSet.const b := by
    rw [SSet.const_comp, overVertex.forget_idVertex]
  have hr := hf.preservesRightAnodyne _ (SSet.const b) (overVertex.forget b) h
    (overVertex.rightAnodyne_const_idVertex b)
  let e := baseChange.isPullback f (SSet.const b : Δ[0] ⟶ D)
  let a := e.lift (InfinityCat.fibre f b).ι (stdSimplex.isTerminalObj₀.from _)
    (InfinityCat.isPullback_fibre f b).w
  have : IsIso a := by
    have hz : a = ((InfinityCat.isPullback_fibre f b).isoIsPullback _ _ e).hom :=
      e.hom_ext (by rw [e.lift_fst, IsPullback.isoIsPullback_hom_fst])
        (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [hz]
    infer_instance
  have he : fibreToSlice f b = a ≫ baseChange.map f _ h := by
    rw [← cancel_mono (baseChange.complex f (overVertex.forget b)).ι, fibreToSlice_ι]
    have e₂ : a ≫ (baseChange.complex f _).ι ≫ snd _ _ = (InfinityCat.fibre f b).ι :=
      e.lift_fst _ _ _
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [CartesianMonoidalCategory.lift_fst]
      exact SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
    · rw [CartesianMonoidalCategory.lift_snd]
      exact e₂.symm.trans (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  rw [he]
  exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _) hr

end SSet.mapCollage

namespace InfinityFoundations

open InfinityCat InfinityCat.KanExtensions
open CobordismGeneral.Localisation
open SSet (mapCollage NatEquiv)
open SSet.mapCollage (IsSource inclSource inclBase mapSquare sliceMap toSlice fibreToSlice)

variable {B B' E E' : SSet.{w + 1}} {p : E ⟶ B} {p' : E' ⟶ B'}

/-- A pointed map from a collage to spaces: the point on the source and, at each vertex of the
base, a weak equivalence from the slice to the points of the value. -/
def IsPointed (G : mapCollage p ⟶ SSet.kanComplexNerve.{w}) : Prop :=
  inclSource p ≫ G = SSet.const SSet.kanComplexNerve.point ∧
    ∀ b : B _⦋0⦌,
      ∃ θ : (SSet.baseChange.complex p (SSet.overVertex.forget b) : SSet.{w + 1}) ⟶
          SSet.mapSpace SSet.kanComplexNerve.{w} SSet.kanComplexNerve.point
            (G.app _ ((inclBase p).app _ b)),
        HigherCat.IsWeakEquivalence θ ∧ MapSpace.family θ = toSlice p b ▷ Δ[1] ≫
          KanExtensions.sliceCylinder (IsSource p) ((inclBase p).app _ b) ≫ G

/-- The cylinders of the slices begin at the point. -/
theorem ι₀_sliceCone {G : mapCollage p ⟶ SSet.kanComplexNerve.{w}}
    (hG : inclSource p ≫ G = SSet.const SSet.kanComplexNerve.point) (b : B _⦋0⦌) :
    SSet.ι₀ ≫ toSlice p b ▷ Δ[1] ≫
        KanExtensions.sliceCylinder (IsSource p) ((inclBase p).app _ b) ≫ G =
      SSet.const SSet.kanComplexNerve.point := by
  rw [SSet.ι₀_comp_assoc, reassoc_of% KanExtensions.ι₀_sliceCylinder]
  refine (Eq.trans ?_ (congrArg (fun k ↦ k ≫ G) (SSet.mapCollage.toSlice_forget p b))).trans ?_
  · simp only [Category.assoc]
    rfl
  · simp only [Category.assoc]
    rw [hG, SSet.comp_const, SSet.comp_const]

/-- The cylinders of the slices end at the value. -/
theorem ι₁_sliceCone (G : mapCollage p ⟶ SSet.kanComplexNerve.{w}) (b : B _⦋0⦌) :
    SSet.ι₁ ≫ toSlice p b ▷ Δ[1] ≫
        KanExtensions.sliceCylinder (IsSource p) ((inclBase p).app _ b) ≫ G =
      SSet.const (G.app _ ((inclBase p).app _ b)) := by
  rw [SSet.ι₁_comp_assoc, reassoc_of% KanExtensions.ι₁_sliceCylinder, SSet.const_comp,
    SSet.comp_const]

/-- A pointed map is a pointwise left Kan extension of the point. -/
theorem IsPointed.isColimitCylinder {G : mapCollage p ⟶ SSet.kanComplexNerve.{w}} (hG : IsPointed G)
    (b : B _⦋0⦌) :
    SSet.IsColimitCylinder (toSlice p b ▷ Δ[1] ≫
        KanExtensions.sliceCylinder (IsSource p) ((inclBase p).app _ b) ≫ G)
      (G.app _ ((inclBase p).app _ b)) := by
  obtain ⟨θ, hθ, e⟩ := hG.2 b
  exact isColimitCylinder_of_isWeakEquivalence_points _ _ θ e hθ

/-- **Pointed maps restrict to equivalent functors.** -/
theorem IsPointed.areNaturallyEquivalent [SSet.Quasicategory E] [SSet.Quasicategory B]
    {G H : mapCollage p ⟶ SSet.kanComplexNerve.{w}} (hG : IsPointed G) (hH : IsPointed H) :
    AreNaturallyEquivalent (inclBase p ≫ G) (inclBase p ≫ H) := by
  have : SSet.Quasicategory SSet.kanComplexNerve.{w} :=
    SSet.quasicategory_infinityCategoryOfSpaces
  have : SSet.Quasicategory (Δ[0] : SSet.{w + 1}) := HomInitial.quasicategory_point
  let G' : mapCollage p ⊗ (Δ[0] : SSet.{w + 1}) ⟶ SSet.kanComplexNerve.{w} := fst _ _ ≫ G
  let H' : mapCollage p ⊗ (Δ[0] : SSet.{w + 1}) ⟶ SSet.kanComplexNerve.{w} := fst _ _ ≫ H
  have hsrc : inclSource p ▷ _ ≫ G' = inclSource p ▷ _ ≫ H' := by
    simp only [G', H', CartesianMonoidalCategory.whiskerRight_fst_assoc, hG.1, hH.1]
  have hincl : ∀ (y : (Δ[0] : SSet.{w + 1}) _⦋0⦌) (K : mapCollage p ⟶ SSet.kanComplexNerve.{w}),
      fibreIncl y ≫ fst _ _ ≫ K = K := fun y K ↦ by
    rw [fibreIncl, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  have hext : ∀ {K : mapCollage p ⟶ SSet.kanComplexNerve.{w}}, IsPointed K →
      IsLeftExtended p (fst _ _ ≫ K : mapCollage p ⊗ (Δ[0] : SSet.{w + 1}) ⟶ _) := by
    intro K hK b y
    rw [IsExtendedAt, hincl]
    have h := Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso (inv (toSlice p b))
      (hK.isColimitCylinder b)
    rwa [← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight, Category.id_comp] at h
  have hcol : ∀ y, HasColimitsAlong p (inclSource p ≫ fibreIncl y ≫ G') := fun y b ↦
    ⟨_, _, by rw [ι₀_sliceCone hG.1, hincl, hG.1, SSet.comp_const, SSet.comp_const],
      hG.isColimitCylinder b⟩
  obtain ⟨G₀, a, c, hG₀, a₀, a₁, c₀, c₁, ha, hc⟩ := exists_isLeftExtended_span hsrc hcol
  have hai : IsInvertibleTransformation a :=
    isInvertibleTransformation_of_isLeftExtended a ha (a₀.symm ▸ hG₀) (a₁.symm ▸ hext hG)
  have hci : IsInvertibleTransformation c :=
    isInvertibleTransformation_of_isLeftExtended c hc (c₀.symm ▸ hG₀) (c₁.symm ▸ hext hH)
  let j : B ⟶ mapCollage p ⊗ (Δ[0] : SSet.{w + 1}) :=
    inclBase p ≫ fibreIncl (SSet.stdSimplex.obj₀Equiv.symm 0)
  have key : ∀ {K : mapCollage p ⟶ SSet.kanComplexNerve.{w}},
      AreNaturallyEquivalent G₀ (fst _ _ ≫ K) → NatEquiv (j ≫ G₀) (inclBase p ≫ K) := fun h ↦ by
    have e := natEquiv_comp_left j (areNaturallyEquivalent_iff_natEquiv.1 h)
    simp only [j, Category.assoc, hincl] at e ⊢
    exact e
  exact areNaturallyEquivalent_iff_natEquiv.2 (natEquiv_trans
    (natEquiv_symm (key ⟨a, a₀, a₁, hai⟩)) (key ⟨c, c₀, c₁, hci⟩))

/-- **Base change of pointed maps**: along a square whose maps of slices are weak equivalences. -/
theorem IsPointed.mapSquare {a : E ⟶ E'} {g : B ⟶ B'} (w : p ≫ g = a ≫ p')
    {G : mapCollage p' ⟶ SSet.kanComplexNerve.{w}} (hG : IsPointed G)
    (hw : ∀ b, HigherCat.IsWeakEquivalence (sliceMap w b)) :
    IsPointed (SSet.mapCollage.mapSquare w ≫ G) := by
  refine ⟨by rw [SSet.mapCollage.inclSource_mapSquare_assoc, hG.1, SSet.comp_const], fun b ↦ ?_⟩
  obtain ⟨θ, hθ, e⟩ := hG.2 (g.app _ b)
  have hv : (SSet.mapCollage.mapSquare w ≫ G).app _ ((inclBase p).app _ b) =
      G.app _ ((inclBase p').app _ (g.app _ b)) :=
    congrArg (G.app _) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (SSet.mapCollage.inclBase_mapSquare w) _) b)
  rw [hv]
  refine ⟨sliceMap w b ≫ θ, (hw b).comp hθ, ?_⟩
  rw [MapSpace.family_comp, e]
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ (congrArg (G.app m) ?_).symm
  refine (NatTrans.naturality_apply (SSet.mapCollage.mapSquare w) _ _).trans ?_
  exact congrArg ((mapCollage p').map _) (SSet.mapCollage.mapSquare_sliceSimplex w b z.1)

/-- A map of left fibrations that is a weak equivalence on fibres is one on slices. -/
theorem isWeakEquivalence_sliceMap {a : E ⟶ E'} {g : B ⟶ B'} (w : p ≫ g = a ≫ p')
    (hp : SSet.leftFibrations p) (hp' : SSet.leftFibrations p') (b : B _⦋0⦌)
    {φ : (fibre p b : SSet.{w + 1}) ⟶ (fibre p' (g.app _ b) : SSet.{w + 1})}
    (hφι : φ ≫ (fibre p' (g.app _ b)).ι = (fibre p b).ι ≫ a)
    (hφ : HigherCat.IsWeakEquivalence φ) : HigherCat.IsWeakEquivalence (sliceMap w b) := by
  have key : fibreToSlice p b ≫ sliceMap w b = φ ≫ fibreToSlice p' (g.app _ b) := by
    rw [← cancel_mono (SSet.baseChange.complex p' (SSet.overVertex.forget (g.app _ b))).ι,
      Category.assoc, SSet.mapCollage.sliceMap_ι, SSet.mapCollage.fibreToSlice_ι_assoc,
      Category.assoc, SSet.mapCollage.fibreToSlice_ι, CartesianMonoidalCategory.lift_map,
      CartesianMonoidalCategory.comp_lift, hφι, SSet.comp_const, SSet.const_comp]
    congr 2
    exact Subtype.ext (NatTrans.naturality_apply g _ _)
  have hr : ∀ {A C : SSet.{w + 1}} {i : A ⟶ C}, SSet.rightAnodyne i →
      HigherCat.IsWeakEquivalence i := fun hi ↦ (HigherCat.Bridge.isWeakEquivalence_iff _).1
    (Canon.IsWeakEquivalence.of_anodyne (SSet.anodyneExtensions_of_rightAnodyne hi))
  exact HigherCat.IsWeakEquivalence.of_comp_left
    (hr (SSet.mapCollage.rightAnodyne_fibreToSlice hp b))
    (key ▸ hφ.comp (hr (SSet.mapCollage.rightAnodyne_fibreToSlice hp' _)))

/-- The universal left fibration is a left fibration. -/
theorem leftFibrations_pointedSpacesProjection :
    SSet.leftFibrations pointedSpacesProjection.{w} :=
  have : SSet.Quasicategory SSet.kanComplexNerve.{w} :=
    SSet.quasicategory_infinityCategoryOfSpaces
  altSlice.leftFibrations_forget _

/-- The fibres of the universal left fibration are the points. -/
theorem exists_isIso_pointsFibre (X : SSet.kanComplexNerve.{w} _⦋0⦌) :
    ∃ θ : (fibre pointedSpacesProjection.{w} X : SSet.{w + 1}) ⟶
        SSet.mapSpace SSet.kanComplexNerve.{w} SSet.kanComplexNerve.point X,
      IsIso θ := by
  let s := SSet.kanComplexNerve.point.{w}
  let j : (fibre pointedSpacesProjection X : SSet.{w + 1}) ⟶ _ :=
    (fibre pointedSpacesProjection.{w} X).ι
  have h := isPullback_fibre pointedSpacesProjection X
  obtain ⟨θ, hθ⟩ := MapSpace.exists_family_eq (a := s) (b := X) (altSlice.family j)
    (altSlice.ι₀_family j) (by
      rw [altSlice.ι₁_family]
      exact h.w.trans (SSet.comp_const _ _))
  obtain ⟨f, hf⟩ := altSlice.exists_family_eq
    (mapSpaceEval SSet.kanComplexNerve.{w} s X) MapSpace.ι₀_eval
  let ψ := h.lift f (SSet.stdSimplex.isTerminalObj₀.from _) (by
    change f ≫ altSlice.forget _ = _
    rw [← altSlice.ι₁_family, hf, MapSpace.ι₁_eval, SSet.comp_const])
  refine ⟨θ, ψ, h.hom_ext (altSlice.family_injective ?_)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _), MapSpace.family_injective ?_⟩
  · rw [Category.assoc, h.lift_fst, altSlice.family_comp, hf, Category.id_comp, ← hθ]
    rfl
  · rw [MapSpace.family_comp, hθ, ← altSlice.family_comp, h.lift_fst, hf, MapSpace.family_id]

/-- The universal left fibration has a pointed map. -/
theorem exists_isPointed :
    ∃ G : mapCollage pointedSpacesProjection.{w} ⟶ SSet.kanComplexNerve.{w}, IsPointed G := by
  have : SSet.Quasicategory SSet.kanComplexNerve.{w} :=
    SSet.quasicategory_infinityCategoryOfSpaces
  let π := pointedSpacesProjection.{w}
  have hπ : SSet.leftFibrations π := leftFibrations_pointedSpacesProjection
  have := hπ.innerFibration
  have : SSet.Quasicategory (altSlice (SSet.const SSet.kanComplexNerve.point :
      (Δ[0] : SSet.{w + 1}) ⟶ SSet.kanComplexNerve.{w})) :=
    SSet.quasicategory_of_innerFibration π
  have := SSet.mapCollage.quasicategory π
  have : ∀ X, Mono (fibreToSlice π X) := fun X ↦
    have : Mono (fibreToSlice π X ≫
        (SSet.baseChange.complex π (SSet.overVertex.forget X)).ι ≫ snd _ _) := by
      rw [SSet.mapCollage.fibreToSlice_ι_assoc, CartesianMonoidalCategory.lift_snd]
      infer_instance
    mono_of_mono (fibreToSlice π X)
      ((SSet.baseChange.complex π (SSet.overVertex.forget X)).ι ≫ snd _ _)
  have hfib : ∀ X, ∃ θ : (fibre π X : SSet.{w + 1}) ⟶
      SSet.mapSpace SSet.kanComplexNerve.{w} SSet.kanComplexNerve.point X,
      HigherCat.IsWeakEquivalence θ ∧ SSet.IsColimitCylinder (MapSpace.family θ) X := fun X ↦ by
    obtain ⟨θ, hθ⟩ := exists_isIso_pointsFibre X
    exact ⟨θ, HigherCat.isWeakEquivalence_of_isIso θ,
      isColimitCylinder_of_isWeakEquivalence_points _ _ θ rfl
        (HigherCat.isWeakEquivalence_of_isIso θ)⟩
  have hcol : HasColimitsAlong π (SSet.const SSet.kanComplexNerve.point) := fun X ↦ by
    obtain ⟨θ, -, hθ⟩ := hfib X
    have hr := SSet.mapCollage.rightAnodyne_fibreToSlice hπ X
    obtain ⟨k, hk₀, hk₁, hka⟩ := SSet.exists_cylinder_extension_rightAnodyne _ hr
      (SSet.const SSet.kanComplexNerve.point) (k' := MapSpace.family θ) (z := X)
      (by rw [MapSpace.ι₀_family, SSet.comp_const]) (MapSpace.ι₁_family θ)
    refine ⟨k, X, by rw [hk₀, SSet.comp_const, SSet.comp_const],
      (SSet.IsColimitCylinder.precomp_iff_rightAnodyne hk₁ _ hr).1 ?_⟩
    rwa [hka]
  obtain ⟨G, hG, hGcol⟩ := KanExtensions.exists_extension (P := IsSource π)
    ((SSet.mapCollage.sourceIso π).inv ≫ SSet.const SSet.kanComplexNerve.point) (fun x hx ↦ by
      rw [← KanExtensions.exists_eq_inclBase π x hx]
      exact hcol.exists_colimit x.base)
  have hGs : inclSource π ≫ G = SSet.const SSet.kanComplexNerve.point := by
    rw [← SSet.mapCollage.sourceIso_hom_ι, Category.assoc, hG, Iso.hom_inv_id_assoc]
  refine ⟨G, hGs, fun X ↦ ?_⟩
  obtain ⟨θ, hθ⟩ := MapSpace.exists_family_eq _ (ι₀_sliceCone hGs X) (ι₁_sliceCone G X)
  refine ⟨θ, ?_, hθ⟩
  -- on the fibre it is a colimit cocone, so a weak equivalence
  have hr := SSet.mapCollage.rightAnodyne_fibreToSlice hπ X
  have hc : SSet.IsColimitCylinder (MapSpace.family (fibreToSlice π X ≫ θ))
      (G.app _ ((inclBase π).app _ X)) := by
    rw [MapSpace.family_comp, hθ]
    exact (SSet.IsColimitCylinder.precomp_iff_rightAnodyne (ι₁_sliceCone G X) _ hr).2
      (Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso (toSlice π X)
        (hGcol _ (KanExtensions.not_isSource_inclBase π X)))
  obtain ⟨ν, hν, hνc⟩ := hfib X
  have hw := isWeakEquivalence_of_isColimitCocone_family
    (isColimitCocone_iff_isColimitCylinder.2 hc)
    (isColimitCocone_iff_isColimitCylinder.2 hνc) hν
  exact HigherCat.IsWeakEquivalence.of_comp_left ((HigherCat.Bridge.isWeakEquivalence_iff _).1
    (Canon.IsWeakEquivalence.of_anodyne (SSet.anodyneExtensions_of_rightAnodyne hr))) hw

/-- The projection from the collage of the point's inclusion is pointed. -/
theorem isPointed_proj :
    IsPointed (SSet.mapCollage.proj
      (SSet.const SSet.kanComplexNerve.point : (Δ[0] : SSet.{w + 1}) ⟶
        SSet.kanComplexNerve.{w})) := by
  have : SSet.Quasicategory SSet.kanComplexNerve.{w} :=
    SSet.quasicategory_infinityCategoryOfSpaces
  refine ⟨SSet.mapCollage.inclSource_proj _, fun X ↦ ?_⟩
  obtain ⟨θ, hθ, e⟩ := exists_slimFibre_mapSpace
    (SSet.baseChange.isPullback (SSet.const SSet.kanComplexNerve.point :
      (Δ[0] : SSet.{w + 1}) ⟶ SSet.kanComplexNerve.{w}) (SSet.overVertex.forget X)).flip
  exact ⟨θ, hθ, e.trans (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)⟩

/-- The map of slices of the point's inclusion into those of the universal left fibration, over
the identity, is a weak equivalence. -/
theorem isWeakEquivalence_sliceMap_point
    {s : (Δ[0] : SSet.{w + 1}) ⟶ altSlice (SSet.const SSet.kanComplexNerve.point :
      (Δ[0] : SSet.{w + 1}) ⟶ SSet.kanComplexNerve.{w})}
    (hs : SSet.leftAnodyne s)
    (w : (SSet.const SSet.kanComplexNerve.point : (Δ[0] : SSet.{w + 1}) ⟶ _) ≫ 𝟙 _ =
      s ≫ pointedSpacesProjection) (X : SSet.kanComplexNerve.{w} _⦋0⦌) :
    HigherCat.IsWeakEquivalence (sliceMap w X) := by
  have : SSet.Quasicategory SSet.kanComplexNerve.{w} :=
    SSet.quasicategory_infinityCategoryOfSpaces
  rw [Category.comp_id] at w
  let q : (Δ[0] : SSet.{w + 1}) ⟶ SSet.kanComplexNerve.{w} :=
    SSet.const SSet.kanComplexNerve.point
  let ω := SSet.overVertex.forget X
  have hl := SSet.leftAnodyne_baseChange_map
    (SSet.liftsHomotopiesFromOne_overVertex_forget X) hs (w.symm : s ≫ _ = q)
  let swap : ∀ {Z : SSet.{w + 1}} (f : Z ⟶ SSet.kanComplexNerve.{w}),
      (SSet.baseChange.complex f ω : SSet.{w + 1}) ≅ SSet.baseChange.complex ω f := fun f ↦
    (SSet.baseChange.isPullback f ω).flip.isoIsPullback _ _ (SSet.baseChange.isPullback ω f)
  have key : sliceMap (b := 𝟙 SSet.kanComplexNerve.{w}) ((Category.comp_id q).trans w) X =
      (swap q).hom ≫ SSet.baseChange.map ω s w.symm ≫ (swap pointedSpacesProjection).inv := by
    refine (Eq.trans ?_ (Category.assoc _ _ _))
    refine (Iso.eq_comp_inv _).2 ?_
    have h₁ : ∀ {Z : SSet.{w + 1}} (f : Z ⟶ SSet.kanComplexNerve.{w}),
        (swap f).hom ≫ (SSet.baseChange.complex ω f).ι ≫ snd _ _ =
          (SSet.baseChange.complex f ω).ι ≫ fst _ _ := fun f ↦
      IsPullback.isoIsPullback_hom_fst _ _ _ _
    have h₂ : ∀ {Z : SSet.{w + 1}} (f : Z ⟶ SSet.kanComplexNerve.{w}),
        (swap f).hom ≫ (SSet.baseChange.complex ω f).ι ≫ fst _ _ =
          (SSet.baseChange.complex f ω).ι ≫ snd _ _ := fun f ↦
      IsPullback.isoIsPullback_hom_snd _ _ _ _
    refine (SSet.baseChange.isPullback ω _).hom_ext ?_ ?_
    · have e₁ : SSet.baseChange.map ω s w.symm ≫
          (SSet.baseChange.complex ω pointedSpacesProjection).ι ≫ snd _ _ =
            (SSet.baseChange.complex ω q).ι ≫ snd _ _ :=
        SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h₁ _)).trans ?_)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine (Eq.trans ?_ (h₁ q).symm).trans (congrArg ((swap q).hom ≫ ·) e₁).symm
      exact SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
    · have e₂ : SSet.baseChange.map ω s w.symm ≫
          (SSet.baseChange.complex ω pointedSpacesProjection).ι ≫ fst _ _ =
            ((SSet.baseChange.complex ω q).ι ≫ fst _ _) ≫ s :=
        SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h₂ _)).trans ?_)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine ((Eq.trans ?_ (congrArg (· ≫ s) (h₂ q)).symm).trans (Category.assoc _ _ _)).trans
        (congrArg ((swap q).hom ≫ ·) e₂).symm
      exact SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  rw [key]
  let e := swap pointedSpacesProjection
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    ((SSet.isWeakEquivalence_of_leftAnodyne hl).comp
      (HigherCat.isWeakEquivalence_of_isIso e.inv))

/-- A pointed map of the universal left fibration restricts to the identity of spaces. -/
theorem IsPointed.areNaturallyEquivalent_id
    {G : mapCollage pointedSpacesProjection.{w} ⟶ SSet.kanComplexNerve.{w}} (hG : IsPointed G) :
    AreNaturallyEquivalent (inclBase pointedSpacesProjection ≫ G)
      (𝟙 SSet.kanComplexNerve.{w}) := by
  have : SSet.Quasicategory SSet.kanComplexNerve.{w} :=
    SSet.quasicategory_infinityCategoryOfSpaces
  have : SSet.Quasicategory (Δ[0] : SSet.{w + 1}) := HomInitial.quasicategory_point
  let pt := SSet.kanComplexNerve.point.{w}
  obtain ⟨v, hv, hvX⟩ : ∃ v : (altSlice (SSet.const pt : (Δ[0] : SSet.{w + 1}) ⟶
      SSet.kanComplexNerve.{w})) _⦋0⦌, IsStronglyInitial v ∧
        pointedSpacesProjection.{w}.app _ v = pt :=
    ⟨_, InfinityCat.HomInitial.isStronglyInitial_identity pt, SSet.yonedaEquiv_const pt⟩
  have w : (SSet.const pt : (Δ[0] : SSet.{w + 1}) ⟶ _) ≫ 𝟙 _ =
      SSet.yonedaEquiv.symm v ≫ pointedSpacesProjection.{w} := by
    refine SSet.yonedaEquiv.injective ?_
    rw [Category.comp_id, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
    exact hvX.symm
  have h := isPointed_proj.{w}.areNaturallyEquivalent
    (hG.mapSquare w (isWeakEquivalence_sliceMap_point hv.leftAnodyne w))
  rw [SSet.mapCollage.inclBase_proj, SSet.mapCollage.inclBase_mapSquare_assoc, Category.id_comp] at h
  exact h.symm

/-- **Functors to spaces with equivalent classified fibrations are naturally equivalent.** -/
theorem areNaturallyEquivalent_of_isEquivalenceOver [SSet.Quasicategory B]
    {F H : B ⟶ SSet.kanComplexNerve.{w}} {χ : classifiedFibration F ⟶ classifiedFibration H}
    (hχ : IsEquivalenceOver (classifiedFibration.proj F) (classifiedFibration.proj H) χ) :
    AreNaturallyEquivalent F H := by
  have : SSet.Quasicategory SSet.kanComplexNerve.{w} :=
    SSet.quasicategory_infinityCategoryOfSpaces
  obtain ⟨G, hG⟩ := exists_isPointed.{w}
  let π := pointedSpacesProjection.{w}
  have hπ : SSet.leftFibrations π := leftFibrations_pointedSpacesProjection
  have hpb : ∀ F : B ⟶ SSet.kanComplexNerve.{w},
      IsPullback (pullback.snd F π : classifiedFibration F ⟶ _) (classifiedFibration.proj F) π F :=
    fun F ↦ (IsPullback.of_hasPullback F π).flip
  have hl : ∀ F : B ⟶ SSet.kanComplexNerve.{w}, SSet.leftFibrations (classifiedFibration.proj F) :=
    fun F ↦ MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (hpb F) hπ
  -- the base change to the fibration classified by `F`
  have hF : ∀ F : B ⟶ SSet.kanComplexNerve.{w},
      IsPointed (SSet.mapCollage.mapSquare (hpb F).w.symm ≫ G) := fun F ↦
    hG.mapSquare _ fun b ↦ by
      have h := (isPullback_fibre (classifiedFibration.proj F) b).paste_horiz (hpb F)
      rw [SSet.const_comp] at h
      refine isWeakEquivalence_sliceMap _ (hl F) hπ b
        (φ := (h.isoIsPullback _ _ (isPullback_fibre π _)).hom) ?_
        (HigherCat.isWeakEquivalence_of_isIso _)
      rw [IsPullback.isoIsPullback_hom_fst]
  have := (hl F).innerFibration
  have : SSet.Quasicategory (classifiedFibration F) :=
    SSet.quasicategory_of_innerFibration (classifiedFibration.proj F)
  have wχ : classifiedFibration.proj F ≫ 𝟙 B = χ ≫ classifiedFibration.proj H := by
    rw [Category.comp_id, hχ.1]
  have hH : IsPointed
      (SSet.mapCollage.mapSquare wχ ≫ SSet.mapCollage.mapSquare (hpb H).w.symm ≫ G) := by
    refine (hF H).mapSquare wχ fun b ↦ ?_
    let eF := (isPullback_fibre (classifiedFibration.proj F) b).isoPullback
    let eH := (isPullback_fibre (classifiedFibration.proj H) b).isoPullback
    refine isWeakEquivalence_sliceMap _ (hl F) (hl H) b
      (φ := eF.hom ≫ SSet.leftFibrations.onFibre χ hχ.1 (SSet.const b) ≫ eH.inv) ?_
      ((HigherCat.isWeakEquivalence_of_isIso eF.hom).comp
        ((hχ.isWeakEquivalence_onFibre _).comp (HigherCat.isWeakEquivalence_of_isIso eH.inv)))
    refine (Category.assoc _ _ _).trans ((congrArg (eF.hom ≫ ·) (Category.assoc _ _ _)).trans ?_)
    refine (congrArg (fun k ↦ eF.hom ≫ SSet.leftFibrations.onFibre χ hχ.1 (SSet.const b) ≫ k)
      (isPullback_fibre (classifiedFibration.proj H) b).isoPullback_inv_fst).trans ?_
    rw [SSet.leftFibrations.onFibre, pullback.lift_fst]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ χ) (isPullback_fibre (classifiedFibration.proj F) b).isoPullback_hom_fst)
  have : SSet.Quasicategory (pullback F π) := ‹SSet.Quasicategory (classifiedFibration F)›
  have h := (hF F).areNaturallyEquivalent hH
  have e : ∀ K : B ⟶ SSet.kanComplexNerve.{w},
      inclBase (classifiedFibration.proj K) ≫ SSet.mapCollage.mapSquare (hpb K).w.symm ≫ G =
        K ≫ inclBase π ≫ G := fun K ↦
    SSet.mapCollage.inclBase_mapSquare_assoc _ _
  have h' : NatEquiv (F ≫ inclBase π ≫ G) (H ≫ inclBase π ≫ G) :=
    (congrArg₂ NatEquiv (e F)
      ((SSet.mapCollage.inclBase_mapSquare_assoc wχ _).trans ((Category.id_comp _).trans (e H)))).mp
      (areNaturallyEquivalent_iff_natEquiv.1 h)
  have hid := areNaturallyEquivalent_iff_natEquiv.1 hG.areNaturallyEquivalent_id
  have key : ∀ K : B ⟶ SSet.kanComplexNerve.{w}, NatEquiv (K ≫ inclBase π ≫ G) K := fun K ↦ by
    simpa only [Category.comp_id] using natEquiv_comp_left K hid
  exact areNaturallyEquivalent_iff_natEquiv.2 (natEquiv_trans (natEquiv_symm (key F))
    (natEquiv_trans h' (key H)))

end InfinityFoundations
