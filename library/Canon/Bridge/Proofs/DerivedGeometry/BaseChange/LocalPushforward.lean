import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.AffineSource
import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.SliceExchange
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.BaseChange.PointwiseFinal
import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.InfinityCat.Proofs.InvertibleFromAdjoint
import Canon.Lemmas.InfinityCat.Proofs.RightAdjointSquareColimits

/-!
# Pushforward from the base change of a map to an affine

Let `π : X ⟶ Y` be a map with compactly generated sheaves on `X` whose pushforward preserves
colimits, `u : U ⟶ Y` an affine map from a prestack whose sheaves are modules, as the slice of
`Y` under a dg point, and `W` their fibre product with projections `v : W ⟶ X` and `π' : W ⟶ U`.
The sheaves on `W` need not have a compact unit, be locally small by definition or be perfect,
but the pullbacks of compact sheaves from `X` generate them as pushforward along `v` preserves
colimits and is conservative.  So pullback along `π'` has a right adjoint, which preserves
colimits, and it is pointwise (Ben-Zvi, Francis and Nadler, proof of Proposition 3.10).

## Main results

* `DerivedGeometry.Prestack.satisfiesProjectionFormula_of_conservative_pushforward`: for maps to
  `W`.
* `DerivedGeometry.Prestack.exists_adjunction_localPushforward`: pushforward along `π'`.
* `DerivedGeometry.Prestack.hasPointwisePushforward_local`: it is pointwise.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory
open scoped Cardinal

namespace DerivedGeometry.Prestack

open InfinityFoundations CategoryTheory.Pretriangulated

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))
  (htri : ∀ C : SSet.{u + 1}, IsStableCategory C →
    ∃ (_ : Limits.HasZeroObject (hoFunctor.obj C)) (_ : Preadditive (hoFunctor.obj C))
      (_ : HasShift (hoFunctor.obj C) ℤ)
      (_ : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive)
      (_ : Pretriangulated (hoFunctor.obj C))
      (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))),
        CategoryTheory.IsTriangulated (hoFunctor.obj C) ∧
          ∀ T : Triangle (hoFunctor.obj C),
            T ∈ distTriang (hoFunctor.obj C) ↔ IsCofiberTriangle φ T)

include hq htri in
/-- **The projection formula to a base change of an affine map**: if compact sheaves on `X` are
dualisable and generate and pushforward along `v : W ⟶ X` preserves colimits and is conservative,
then pullback along every map to `W` satisfies the projection formula as soon as a right adjoint
preserves colimits. -/
theorem satisfiesProjectionFormula_of_conservative_pushforward {W' W X : Prestack k} (v : W ⟶ X)
    (hX : InfinityCat.IsCompactlyGenerated.{u} (QCoh X : SSet.{u + 1}))
    (hXdual : ∀ x : (QCoh X : SSet.{u + 1}) _⦋0⦌,
      SSet.IsCardinalCompact.{u} ℵ₀ x → IsDualisable (qcohProj X) x)
    {Gv : underlyingQCat (qcohMonoidal hq W) ⟶ underlyingQCat (qcohMonoidal hq X)}
    (adjv : InfinityCat.Adjunction
      (underlyingFunctor (C := qcohMonoidal hq X) (D := qcohMonoidal hq W)
        (isSymMonFunctor_pullback hq v)) Gv)
    (hv : SSet.PreservesSmallColimits.{u} Gv.hom) (hvc : IsConservative Gv.hom) (a : W' ⟶ W)
    {Ga : underlyingQCat (qcohMonoidal hq W') ⟶ underlyingQCat (qcohMonoidal hq W)}
    (adja : InfinityCat.Adjunction
      (underlyingFunctor (C := qcohMonoidal hq W) (D := qcohMonoidal hq W')
        (isSymMonFunctor_pullback hq a)) Ga)
    (ha : SSet.PreservesSmallColimits.{u} Ga.hom) :
    SatisfiesProjectionFormula (C := qcohMonoidal hq W) (D := qcohMonoidal hq W')
      (isSymMonFunctor_pullback hq a) adja := by
  have hW₀ : Quasicategory (underlying (qcohMonoidal hq W).proj : SSet.{u + 1}) :=
    (underlyingQCat (qcohMonoidal hq W)).property
  have : Quasicategory (underlying (qcohMonoidal hq W').proj : SSet.{u + 1}) :=
    (underlyingQCat (qcohMonoidal hq W')).property
  have hcW := (qcoh_stable_cocomplete hq.1 exists_isPresentable_moduleCategory
    (fun R => isStableCategory_moduleCategory R) exists_adjunction_baseChange W).2.1
  intro M N
  refine ⟨Operators.exists_isProjectionMap _ adja M N, fun P Q d hd => ?_⟩
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct (qcohMonoidal hq W)
  obtain ⟨T', hT'⟩ := Operators.exists_tensorProduct (qcohMonoidal hq W')
  obtain ⟨τ, e₀, e₁, hτ⟩ := Operators.exists_projectionTransformation _ adja hT hT' M (𝟙 _)
  have h₀ : SSet.PreservesSmallColimits.{u} (ι₀ ≫ τ) :=
    e₀ ▸ (preservesColimitsInEachVariable_qcoh_of_field hq W hT).2 _
  have h₁ : SSet.PreservesSmallColimits.{u} (ι₁ ≫ τ) := by
    rw [e₁, Category.id_comp]
    have e : lift (SSet.const M) ((underlyingFunctor (C := qcohMonoidal hq W)
          (D := qcohMonoidal hq W') (isSymMonFunctor_pullback hq a)).hom) ≫ T' ≫ Ga.hom =
        (underlyingFunctor (C := qcohMonoidal hq W) (D := qcohMonoidal hq W')
          (isSymMonFunctor_pullback hq a)).hom ≫ (lift (SSet.const M) (𝟙 _) ≫ T') ≫ Ga.hom := by
      rw [Category.assoc (lift _ _), comp_lift_assoc, comp_const, Category.comp_id]
    rw [e]
    exact PresentableObj.preservesSmallColimits_comp ((preservesSmallColimits_iff _).2
      fun _ _ _ _ hh => adja.isColimitCocone_comp hh)
      (PresentableObj.preservesSmallColimits_comp
        ((preservesColimitsInEachVariable_qcoh_of_field hq W' hT').2 M) ha)
  have : Quasicategory (underlyingQCat (qcohMonoidal hq X)).obj :=
    (underlyingQCat (qcohMonoidal hq X)).property
  let F := (underlyingFunctor (C := qcohMonoidal hq X) (D := qcohMonoidal hq W)
    (isSymMonFunctor_pullback hq v)).hom
  have hF : SSet.PreservesSmallColimits.{u} F :=
    (preservesSmallColimits_iff _).2 fun _ _ _ _ hh => adjv.isColimitCocone_comp hh
  -- invertible at the pullbacks of all sheaves on `X`
  have hinv : IsInvertibleTransformation (F ▷ Δ[1] ≫ τ) := by
    refine hX.isInvertibleTransformation _ ?_ ?_ fun s hs => ?_
    · rw [ι₀_comp_assoc]
      exact PresentableObj.preservesSmallColimits_comp hF h₀
    · rw [ι₁_comp_assoc]
      exact PresentableObj.preservesSmallColimits_comp hF h₁
    · obtain ⟨P', Q', d', hd'⟩ := Operators.exists_isProjectionMap _ adja M (F.app _ s)
      have := (hτ (F.app _ s) P' Q' d' hd').1 (Operators.isInvertibleEdge_projectionMap _ adja hd'
        (Operators.isDualisable_map (C := qcohMonoidal hq X) (D := qcohMonoidal hq W)
          (isSymMonFunctor_pullback hq v) (hXdual s hs)))
      exact isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (f' := Edge.mk' _)
        (HoCat.component_whiskerRight τ F s).symm this
  refine (hτ N P Q d hd).2 ?_
  exact isInvertibleTransformation_of_adjunction htri (isStableCategory_qcoh X)
    (C := underlyingQCat (qcohMonoidal hq X)) (D := underlyingQCat (qcohMonoidal hq W))
    (E := underlyingQCat (qcohMonoidal hq W))
    (isStableCategory_qcoh W) (isStableCategory_qcoh W)
    (fun K hK p => hX.2.1 K hK p) hcW adjv hv hvc
    (F₀ := ObjectProperty.homMk (ι₀ ≫ τ)) (F₁ := ObjectProperty.homMk (ι₁ ≫ τ)) h₀ h₁ τ rfl rfl
    (fun c => (isInvertibleEdge_iff_isIso_class _).1
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' _)
        (HoCat.component_whiskerRight τ F c) (hinv c))) N

include hq in
/-- Maps out of unit sheaves form small sets on a prestack over one on which they do, when
pullback has a right adjoint. -/
theorem small_hom_unit_of_adjunction {W X : Prestack k} (v : W ⟶ X)
    {Gv : underlyingQCat (qcohMonoidal hq W) ⟶ underlyingQCat (qcohMonoidal hq X)}
    (adjv : InfinityCat.Adjunction
      (underlyingFunctor (C := qcohMonoidal hq X) (D := qcohMonoidal hq W)
        (isSymMonFunctor_pullback hq v)) Gv)
    (hX : ∀ z : (underlyingQCat (qcohMonoidal hq X)).obj _⦋0⦌,
      (qcohMonoidal hq X).IsUnitObject z → ∀ d, Small.{u} (hoObj z ⟶ hoObj d))
    {z' : (underlyingQCat (qcohMonoidal hq W)).obj _⦋0⦌}
    (hz' : (qcohMonoidal hq W).IsUnitObject z') (d : (underlyingQCat (qcohMonoidal hq W)).obj _⦋0⦌) :
    Small.{u} (hoObj z' ⟶ hoObj d) := by
  obtain ⟨z, hz⟩ := Operators.exists_unitObject (qcohMonoidal hq X)
  obtain ⟨i⟩ := Operators.nonempty_iso_app_of_isUnitObject (C := qcohMonoidal hq X)
    (D := qcohMonoidal hq W) (isSymMonFunctor_pullback hq v) hz hz'
  exact @small_map _ (hoObj z ⟶ hoObj (Gv.hom.app _ d)) (hX z hz _)
    ((Iso.homCongr i.symm (Iso.refl _)).trans
      (adjv.homotopyCategoryAdjunction.homEquiv (hoObj z) (hoObj d)))

variable {X Y U W : Prestack k} {π : X ⟶ Y} {u : U ⟶ Y} {v : W ⟶ X} {π' : W ⟶ U}
  {x : (dgPoints U : SSet.{u + 1}) _⦋0⦌}
  (hE : InfinityCat.IsEquivalence (underlyingEvaluation U x))

include hq htri hE in
/-- Pullback to `Z` from an affine prestack has a right adjoint if the maps out of the unit sheaves
of `Z` form small sets. -/
theorem exists_adjunction_of_small_hom_unit {Z : Prestack k} (g : Z ⟶ U)
    (hsmall : ∀ z : (underlyingQCat (qcohMonoidal hq Z)).obj _⦋0⦌,
      (qcohMonoidal hq Z).IsUnitObject z → ∀ d, Small.{u} (hoObj z ⟶ hoObj d)) :
    ∃ G, Nonempty (InfinityCat.Adjunction
      (underlyingFunctor (C := qcohMonoidal hq U) (D := qcohMonoidal hq Z)
        (isSymMonFunctor_pullback hq g)) G) := by
  obtain ⟨z₀, hz₀⟩ := Operators.exists_unitObject (qcohMonoidal hq U)
  obtain ⟨z, hz⟩ := Operators.exists_unitObject (qcohMonoidal hq Z)
  obtain ⟨i⟩ := Operators.nonempty_iso_app_of_isUnitObject (C := qcohMonoidal hq U)
    (D := qcohMonoidal hq Z) (isSymMonFunctor_pullback hq g) hz₀ hz
  exact exists_adjunction_underlyingPullback_of_affine hq hE g htri hz₀
    (fun d => @small_map _ _ (hsmall z hz d) (Iso.homCongr i (Iso.refl (hoObj d))))
    (underlyingQCat (qcohMonoidal hq U)).property (underlyingQCat (qcohMonoidal hq Z)).property

variable (hX : InfinityCat.IsCompactlyGenerated.{u} (QCoh X : SSet.{u + 1}))
  {Gv : underlyingQCat (qcohMonoidal hq W) ⟶ underlyingQCat (qcohMonoidal hq X)}
  (adjv : InfinityCat.Adjunction
    (underlyingFunctor (C := qcohMonoidal hq X) (D := qcohMonoidal hq W)
      (isSymMonFunctor_pullback hq v)) Gv)

omit htri in
include hX adjv in
/-- Maps out of the unit sheaves on the base change form small sets. -/
theorem small_hom_unit_baseChange {z : (underlyingQCat (qcohMonoidal hq W)).obj _⦋0⦌}
    (hz : (qcohMonoidal hq W).IsUnitObject z) (d : (underlyingQCat (qcohMonoidal hq W)).obj _⦋0⦌) :
    Small.{u} (hoObj z ⟶ hoObj d) := by
  have : Quasicategory (QCoh X : SSet.{u + 1}) := hX.1
  exact small_hom_unit_of_adjunction hq v adjv
    (fun z _ d => (hasSmallFillers_of_locallySmall hX.2.2.1).small_hom z d) hz d

include htri hE hX adjv in
/-- **Pushforward from the base change of a map to an affine.** -/
theorem exists_adjunction_localPushforward :
    ∃ G, Nonempty (InfinityCat.Adjunction
      (underlyingFunctor (C := qcohMonoidal hq U) (D := qcohMonoidal hq W)
        (isSymMonFunctor_pullback hq π')) G) :=
  exists_adjunction_of_small_hom_unit hq htri hE π' fun _ hz d =>
    small_hom_unit_baseChange hq hX adjv hz d

variable {Gπ : underlyingQCat (qcohMonoidal hq X) ⟶ underlyingQCat (qcohMonoidal hq Y)}
  (adjπ : InfinityCat.Adjunction
    (underlyingFunctor (C := qcohMonoidal hq Y) (D := qcohMonoidal hq X)
      (isSymMonFunctor_pullback hq π)) Gπ)
  (hπ : SSet.PreservesSmallColimits.{u} Gπ.hom)
  {Gu : underlyingQCat (qcohMonoidal hq U) ⟶ underlyingQCat (qcohMonoidal hq Y)}
  (adju : InfinityCat.Adjunction
    (underlyingFunctor (C := qcohMonoidal hq Y) (D := qcohMonoidal hq U)
      (isSymMonFunctor_pullback hq u)) Gu)
  (hu : SSet.PreservesSmallColimits.{u} Gu.hom) (huc : IsConservative Gu.hom)
  (hv : SSet.PreservesSmallColimits.{u} Gv.hom)

omit htri in
include adjv hv adjπ hπ adju hu huc in
/-- Pushforward from the base change to the affine preserves small colimits. -/
theorem preservesSmallColimits_localPushforward (w : π' ≫ u = v ≫ π)
    {G' : underlyingQCat (qcohMonoidal hq W) ⟶ underlyingQCat (qcohMonoidal hq U)}
    (adj' : InfinityCat.Adjunction
      (underlyingFunctor (C := qcohMonoidal hq U) (D := qcohMonoidal hq W)
        (isSymMonFunctor_pullback hq π')) G') :
    SSet.PreservesSmallColimits.{u} G'.hom := by
  have hcol : ∀ (Z : Prestack k) (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n)),
      HasColimitsOfShape K (underlyingQCat (qcohMonoidal hq Z)).obj := fun Z K hK =>
    have : Quasicategory (QCoh Z : SSet.{u + 1}) := (underlyingQCat (qcohMonoidal hq Z)).property
    hasColimitsOfShape_of_isCocomplete (qcoh_stable_cocomplete hq.1
      exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
      exists_adjunction_baseChange Z).2.1 hK
  exact Adjunction.preservesSmallColimits_of_square adju adj' adjπ adjv
    (Operators.underlyingFunctor_square (Y := qcohMonoidal hq Y) (X₁ := qcohMonoidal hq X)
      (X₂ := qcohMonoidal hq U) (X := qcohMonoidal hq W) (isSymMonFunctor_pullback hq π)
      (isSymMonFunctor_pullback hq u) (isSymMonFunctor_pullback hq v)
      (isSymMonFunctor_pullback hq π') (pullback_square w))
    (hcol U) (hcol Y) hπ hv hu huc

variable (hXdual : ∀ e : (QCoh X : SSet.{u + 1}) _⦋0⦌,
    SSet.IsCardinalCompact.{u} ℵ₀ e → IsDualisable (qcohProj X) e)
  (hvc : IsConservative Gv.hom)

include htri hE hX hXdual adjv hv hvc adjπ hπ adju hu huc in
/-- **Pushforward from the base change to the affine is pointwise** if it is so along the slices of
the affine and pushforwards along these and along their base changes preserve colimits and, for
the slices, are conservative. -/
theorem hasPointwisePushforward_local (w : π' ≫ u = v ≫ π)
    (hπl : leftFibrations (dgPointsMap π'))
    (hslice : ∀ p : (dgPoints U : SSet.{u + 1}) _⦋0⦌,
      ∃ (U' W' : Prestack k) (r : U' ⟶ U) (a : W' ⟶ W) (π'' : W' ⟶ U')
        (x' : (dgPoints U' : SSet.{u + 1}) _⦋0⦌), π'' ≫ r = a ≫ π' ∧
        IsPullback (dgPointsMap a) (dgPointsMap π'') (dgPointsMap π') (dgPointsMap r) ∧
        leftFibrations (dgPointsMap r) ∧ (dgPointsMap r).app _ x' = p ∧ IsStronglyInitial x' ∧
        InfinityCat.IsEquivalence (underlyingEvaluation U' x') ∧ HasPointwisePushforward r ∧
        (∀ (G : underlyingQCat (qcohMonoidal hq U') ⟶ underlyingQCat (qcohMonoidal hq U))
          (_ : InfinityCat.Adjunction
            (underlyingFunctor (C := qcohMonoidal hq U) (D := qcohMonoidal hq U')
              (isSymMonFunctor_pullback hq r)) G),
          SSet.PreservesSmallColimits.{u} G.hom ∧ IsConservative G.hom) ∧
        ∃ G, ∃ _ : InfinityCat.Adjunction
            (underlyingFunctor (C := qcohMonoidal hq W) (D := qcohMonoidal hq W')
              (isSymMonFunctor_pullback hq a)) G,
          SSet.PreservesSmallColimits.{u} G.hom) :
    HasPointwisePushforward π' := by
  have := quasicategory_dgPoints U
  have := quasicategory_dgPoints W
  have hq₁ : IsCoCartesianFibration (moduleOneProj k) :=
    hq.1.of_isPullback isPullback_moduleOneProj
  obtain ⟨G', ⟨adj'⟩⟩ :=
    exists_adjunction_localPushforward (π' := π') hq htri hE hX adjv
  have hG' := preservesSmallColimits_localPushforward hq adjv adjπ hπ adju hu huc hv w adj'
  refine exists_isPointwiseFinal_of_isStronglyFinal_mapSquare hq.1 hq₁ π' rfl adj' fun p => ?_
  obtain ⟨U', W', r, a, π'', x', wr, hsq, hr, hrx, hx', hE', hPr, hGr, Ga, adja, ha⟩ := hslice p
  have hQ : underlyingPullback π' ≫ underlyingPullback a =
      underlyingPullback r ≫ underlyingPullback π'' := by
    rw [← underlyingPullback_comp, ← underlyingPullback_comp, wr]
  refine ⟨U', W', r, a, π'', hQ, x', hsq, hr, hrx, hx', ?_⟩
  have := quasicategory_dgPoints U'
  obtain ⟨Gr, ⟨adjr⟩⟩ := exists_adjunction_of_extensions hq.1 r rfl hq₁ hPr
    (underlyingQCat (qcohMonoidal hq U')).property (underlyingQCat (qcohMonoidal hq U)).property
  obtain ⟨G'', ⟨adj''⟩⟩ := exists_adjunction_of_small_hom_unit hq htri hE' π'' fun z hz d =>
    small_hom_unit_of_adjunction hq a adja
      (fun z hz d => small_hom_unit_baseChange hq hX adjv hz d) hz d
  obtain ⟨e₀, he₀⟩ := Operators.exists_unitObject (qcohMonoidal hq U')
  obtain ⟨d, hd, hdi⟩ := Adjunction.isExchangeEquivalence_of_isStronglyFinal adjr adja
    (ObjectProperty.homMk (underlyingPullback π')) (ObjectProperty.homMk (underlyingPullback π''))
    hQ.symm fun y => isStronglyFinal_mapSquare_counitObject hq.1 r rfl hq₁ hPr adjr hπl hsq.flip
      hQ.symm y
  exact Adjunction.isStronglyFinal_mapSquare_counitObject adj' adj''
    (ObjectProperty.homMk (underlyingPullback r)) (ObjectProperty.homMk (underlyingPullback a)) hQ
    (Operators.isExchangeEquivalence_of_projectionFormula
      (Y := qcohMonoidal hq U) (X₁ := qcohMonoidal hq W) (X₂ := qcohMonoidal hq U')
      (X := qcohMonoidal hq W') (isSymMonFunctor_pullback hq π') (isSymMonFunctor_pullback hq r)
      (isSymMonFunctor_pullback hq a) (isSymMonFunctor_pullback hq π'') adj' adjr adja adj''
      (pullback_square wr)
      (satisfiesProjectionFormula_underlyingPullback_of_affine hq hE π' adj' hG')
      (satisfiesProjectionFormula_underlyingPullback_of_affine hq hE r adjr (hGr Gr adjr).1)
      (satisfiesProjectionFormula_of_conservative_pushforward hq htri v hX hXdual adjv hv hvc a
        adja ha)
      (hGr Gr adjr).2 hd he₀ (isInvertibleEdge_of_edge_eq (f := Edge.mk' _)
        (Eq.refl (SSet.yonedaEquiv _)) (hdi _)))

end DerivedGeometry.Prestack
