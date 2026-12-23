import Canon.Bridge.Proofs.InfinityCat.Presheaves.Limits
import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.LimitCones
import Canon.Lemmas.ComplementaryLemmas.ExcisiveFunctors.Invariance
import Canon.Lemmas.InfinityCat.PathFibreProduct.SliceBase
import Canon.Lemmas.InfinityCat.SpacesInvertible
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ChartSelfIntersection
import Canon.Lemmas.FurtherNotions.AffineLine.PointFamilies
import Canon.Lemmas.SSet.ComponentSubcomplex
import Canon.Lemmas.SSet.UliftWeakEquivalence
import Canon.Lemmas.StatementNotions.Yoneda.UniversalFibration

/-!
# Locality is the limit condition

A left fibration over `B` classified by a functor `F` to spaces is local along the inclusion of a
diagram in a cone exactly when `F` carries the cone to a limit.

## Main results

* `SSet.isInvertibleEdge_of_isLocalAlong`: families of pointed spaces detect invertible edges.
* `SSet.isLocalAlong_base_iff_isLimitOfDiagram`: locality along a cone.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat InfinityFoundations ComplementaryLemmas ComplementaryLemmas.DeformationTheory

noncomputable section

namespace SSet

/-- **Families of pointed spaces detect invertible edges**: if restriction to the end of an edge of
spaces is an equivalence, then the edge is invertible. -/
theorem isInvertibleEdge_of_isLocalAlong {t : Δ[1] ⟶ kanComplexNerve.{w}}
    (h : IsLocalAlong (Over.homMk (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 1)) rfl :
      Over.mk (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 1) ≫ t) ⟶ Over.mk t)
        (Over.mk pointedSpacesProjection.{w})) :
    kanComplexNerve.{w}.IsInvertibleEdge (SSet.yonedaEquiv t) := by
  have hq := FurtherNotions.leftFibrations_pointedSpacesProjection.{w}
  obtain ⟨P, Y, f, hf⟩ : ∃ (P Y : kanComplexNerve.KanCat.{w}) (f : P ⟶ Y),
      (CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f) = SSet.yonedaEquiv t :=
    ⟨_, _, _, (CoherentNerve.eq_ofOrderFunctor_mk₁ (SSet.yonedaEquiv t)).symm⟩
  have {A : SSet.{w + 1}} (p : A ⟶ kanComplexNerve.{w}) :
      KanComplex (mapOver p pointedSpacesProjection) := hq.kanComplex_mapOver p
  have h' : HigherCat.IsWeakEquivalence
      (mapOver.precomp (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 1)) rfl
        pointedSpacesProjection : mapOver t _ ⟶ _) :=
    (isEquivalence_iff_isWeakEquivalence _).1 ((isLocalAlong_iff_isEquivalence_precomp _ _).1 h)
  obtain ⟨a, b, ha, hb, e⟩ := FurtherNotions.exists_square f
    ((Equiv.symm_apply_eq _).2 hf) (rfl : _ ≫ t = _)
  have hf' : HigherCat.IsWeakEquivalence f.hom :=
    (Ulift.isWeakEquivalence_iff_higherCat _).1 ((Ulift.isWeakEquivalence_map_iff.{w + 1} _).1
      ((Ulift.isWeakEquivalence_iff_higherCat _).2 (hb.of_comp_right (e ▸ ha.comp h'))))
  have : KanComplex P.obj := P.property
  have : KanComplex Y.obj := Y.property
  exact hf ▸ isInvertibleEdge_ofNerve f (isHomotopyEquivalence_of_isWeakEquivalence hf')

/-- The vertices of a cone are its apex and the vertices of its base. -/
theorem cylinderCone_vertex_cases {L : SSet.{w}} (k : (cylinderCone L) _⦋0⦌) :
    k = cylinderCone.apex L ∨ ∃ l, (cylinderCone.base L).app _ l = k := by
  have h₀ (z : (Δ[0] : SSet.{w}) _⦋0⦌) :
      (pushout.inl _ _ : Δ[0] ⟶ cylinderCone L).app _ z = cylinderCone.apex L :=
    congrArg _ (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  obtain ⟨z, rfl⟩ | ⟨⟨l, i⟩, rfl⟩ := Types.eq_or_eq_of_isPushout
    ((IsPushout.of_hasPushout (stdSimplex.isTerminalObj₀.from L)
      (ι₀ : L ⟶ L ⊗ Δ[1])).map ((evaluation _ _).obj (op ⦋0⦌))) k
  · exact .inl (h₀ z)
  · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    fin_cases i
    · refine .inl (Eq.trans ?_ ((congrArg (fun φ : L ⟶ cylinderCone L => φ.app _ l)
        pushout.condition).symm.trans (h₀ _)))
      rfl
    · exact .inr ⟨l, rfl⟩

/-- A cone of spaces is a limit cone exactly when pointed spaces are local along its base. -/
theorem isLocalAlong_pointedSpaces_iff {L : SSet.{w + 1}} (hL : ∀ n, Small.{w} (L.obj n))
    (c : cylinderCone L ⟶ kanComplexNerve.{w}) :
    IsLocalAlong (Over.homMk (cylinderCone.base L) rfl :
      Over.mk (cylinderCone.base L ≫ c) ⟶ Over.mk c) (Over.mk pointedSpacesProjection.{w}) ↔
      IsFinalCone (pushout.inr _ _ ≫ c) (c.app _ (cylinderCone.apex L)) := by
  have hq := FurtherNotions.leftFibrations_pointedSpacesProjection.{w}
  have : Quasicategory kanComplexNerve.{w} := SSet.quasicategory_infinityCategoryOfSpaces
  obtain ⟨o, -, ho, -⟩ := StatementNotions.Yoneda.exists_zero_pointedSpaces.{w}
  refine ⟨fun h => ?_, fun h => isLocalAlong_base_of_isFinalCone c h hq ho⟩
  obtain ⟨d, y, hd₁, hd₀, hd⟩ := exists_isFinalCone_kanComplexNerve hL (cylinderCone.base L ≫ c)
  let v : Δ[0] ⟶ cylinderCone L := pushout.inl _ _
  have hv : leftAnodyne v := by
    have h := cylinderCone.leftAnodyne_const_apex L
    rwa [cylinderCone.const_apex] at h
  let s : cylinderCone L ⟶ kanComplexNerve.{w} :=
    pushout.desc (SSet.const y) d ((comp_const _ _).trans hd₀.symm)
  have hsd : pushout.inr _ _ ≫ s = d := pushout.inr_desc _ _ _
  have hsy : s.app _ (cylinderCone.apex L) = y :=
    (SSet.yonedaEquiv_comp v s).symm.trans
      ((congrArg SSet.yonedaEquiv (pushout.inl_desc _ _ _)).trans (yonedaEquiv_const y))
  have hs : cylinderCone.base L ≫ s = cylinderCone.base L ≫ c := by
    rw [Category.assoc, hsd, hd₁]
  have hds : IsFinalCone (pushout.inr _ _ ≫ s) (s.app _ (cylinderCone.apex L)) := by
    rwa [hsd, hsy]
  obtain ⟨Φ, h₀, h₁, hΦ⟩ := exists_homotopy_of_isFinalOver_pre (cylinderCone.base L)
    (s₀ := c) (s₁ := s) hs.symm (isFinalOver_pre_base s hds)
  have key : ∀ {e : L ⟶ kanComplexNerve.{w}} (he : cylinderCone.base L ≫ s = e),
      IsLocalAlong (Over.homMk (cylinderCone.base L) he : Over.mk e ⟶ Over.mk s)
        (Over.mk pointedSpacesProjection.{w}) := by
    rintro _ rfl
    exact isLocalAlong_base_of_isFinalCone s hds hq ho
  have ht := isInvertibleEdge_of_isLocalAlong ((isLocalAlong_ι₁_iff hq _).1
    ((isLocalAlong_iff_of_homotopy hq (cylinderCone.base L) hv Φ h₀ h₁
      (hΦ.trans (congrArg (fst _ _ ≫ ·) hs)) rfl hs (key hs)).1 h))
  refine (isFinalCone_comp_iff_of_areNaturallyEquivalent ⟨Φ, h₀, h₁, fun k => ?_⟩ ?_).2 hds
  · obtain rfl | ⟨l, rfl⟩ := cylinderCone_vertex_cases k
    · obtain ⟨I⟩ := ht
      have e : intervalToCylinder ≫ v ▷ Δ[1] = lift (SSet.const (cylinderCone.apex L)) (𝟙 Δ[1]) :=
        (lift_whiskerRight _ _ _).trans (congrArg (lift · _)
          ((congrArg (_ ≫ ·) (cylinderCone.const_apex L).symm).trans (comp_const _ _)))
      exact isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (congrArg SSet.yonedaEquiv
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Φ) e))) (isInvertibleEdge_of_invStruct I)
    · have e : lift (SSet.const ((cylinderCone.base L).app _ l)) (𝟙 Δ[1]) ≫ Φ =
          SSet.const ((cylinderCone.base L ≫ s).app _ l) :=
        calc _ = lift (SSet.const l ≫ cylinderCone.base L) (𝟙 Δ[1]) ≫ Φ := by rw [const_comp]
          _ = lift (SSet.const l) (𝟙 Δ[1]) ≫ cylinderCone.base L ▷ Δ[1] ≫ Φ :=
            (congrArg (· ≫ Φ) (lift_whiskerRight _ _ _).symm).trans (Category.assoc _ _ _)
          _ = SSet.const l ≫ cylinderCone.base L ≫ s := by rw [hΦ, lift_fst_assoc]
          _ = _ := const_comp _ _
      refine isInvertibleEdge_of_edge_eq (f := Edge.id _) (f' := Edge.mk' _) ?_
        (isInvertibleEdge_id ((cylinderCone.base L ≫ s).app _ l))
      exact ((congrArg SSet.yonedaEquiv e).trans (yonedaEquiv_const_one _)).symm
  · refine pushout.condition.symm.trans ?_
    exact (congrArg (_ ≫ ·) (cylinderCone.const_apex L).symm).trans (comp_const _ _)

/-- Locality of the base change of a left fibration along `F` is locality along the images. -/
theorem isLocalAlong_pullback_iff {B C E' : SSet.{w}} {F : B ⟶ C} {E : Over C} {p : E' ⟶ B}
    {t : E' ⟶ E.left} (sq : IsPullback t p E.hom F) {K K' : SSet.{w}} (i : K ⟶ K') (s : K' ⟶ B) :
    IsLocalAlong (Over.homMk i rfl : Over.mk (i ≫ s) ⟶ Over.mk s) (Over.mk p) ↔
      IsLocalAlong (Over.homMk i rfl : Over.mk (i ≫ s ≫ F) ⟶ Over.mk (s ≫ F)) E := by
  rw [isLocalAlong_iff_isEquivalence_precomp, isLocalAlong_iff_isEquivalence_precomp]
  change IsEquivalence (mapOver.precomp i (rfl : i ≫ s = _) p) ↔
    IsEquivalence (mapOver.precomp i (rfl : i ≫ s ≫ F = _) E.hom)
  have key {d d' : K ⟶ C} (e : d = d') (h : i ≫ s ≫ F = d) (h' : i ≫ s ≫ F = d') :
      IsEquivalence (mapOver.precomp i h E.hom) ↔ IsEquivalence (mapOver.precomp i h' E.hom) := by
    subst e
    rfl
  refine Iff.trans ?_ (key (Category.assoc i s F) (Category.assoc i s F).symm rfl)
  have e := mapOverIsoOfIsPullback_precomp sq i (rfl : i ≫ s = _)
  constructor
  · intro h
    have h' := h.iso_comp_iso (mapOverIsoOfIsPullback sq s).symm (mapOverIsoOfIsPullback sq (i ≫ s))
    rwa [e, Iso.symm_hom, Iso.inv_hom_id_assoc] at h'
  · intro h
    have h' := h.iso_comp_iso (mapOverIsoOfIsPullback sq s) (mapOverIsoOfIsPullback sq (i ≫ s)).symm
    rwa [← reassoc_of% e, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id] at h'

/-- **Locality along a cone is the limit condition**: the left fibration classified by a functor to
spaces is local along the base of a cone exactly when the functor carries the cone to a limit. -/
theorem isLocalAlong_base_iff_isLimitOfDiagram {B L : SSet.{w + 1}}
    (hL : ∀ n, Small.{w} (L.obj n)) {W : Over B} {F : B ⟶ kanComplexNerve.{w}}
    (hF : IsClassifiedBySpaces W.hom F) (s : cylinderCone L ⟶ B)
    {c : ConeOver (cylinderCone.base L ≫ s ≫ F)} (hc : coneCylinder c = pushout.inr _ _ ≫ s ≫ F)
    (hc' : coneApex c = (s ≫ F).app _ (cylinderCone.apex L)) :
    IsLocalAlong (Over.homMk (cylinderCone.base L) rfl :
      Over.mk (cylinderCone.base L ≫ s) ⟶ Over.mk s) W ↔ IsLimitOfDiagram _ c := by
  have : Quasicategory kanComplexNerve.{w} := SSet.quasicategory_infinityCategoryOfSpaces
  have h := isLimitCone_iff_isFinalCone c
  rw [hc, hc', ← isLocalAlong_pointedSpaces_iff hL] at h
  refine Iff.trans ?_ h.symm
  obtain ⟨hW, χ, hχ⟩ := hF
  have hp : leftFibrations (classifiedFibration.proj F) :=
    MorphismProperty.pullback_fst (P := SSet.leftHornInclusions.rlp) _ _
      FurtherNotions.leftFibrations_pointedSpacesProjection.{w}
  let φ : W ⟶ Over.mk (classifiedFibration.proj F) := Over.homMk χ hχ.1
  obtain ⟨ψ, hψ⟩ := IsEquivalenceOver.exists_overHom_inverse (e := φ) hW hp hχ
  refine Iff.trans ⟨LanglandsSpectral.isLocalAlong_of_isEquivalenceOver _ hp hW ψ hψ,
    LanglandsSpectral.isLocalAlong_of_isEquivalenceOver _ hW hp φ hχ⟩ ?_
  have sq : IsPullback (pullback.snd F pointedSpacesProjection.{w}) (classifiedFibration.proj F)
      (Over.mk pointedSpacesProjection.{w}).hom F := (IsPullback.of_hasPullback _ _).flip
  exact isLocalAlong_pullback_iff sq (cylinderCone.base L) s

end SSet
