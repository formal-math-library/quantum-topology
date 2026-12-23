import Canon.HigherFusion.Ribbon.Proofs.Completion.InnerUniversal
import Canon.HigherFusion.Ribbon.Proofs.Completion.RibbonLocalisation

/-!
# The localisation of a flagged ribbon category lies over its inner completion

A map of the pictures of a flagged ribbon category to a local diagram that local diagrams invert
lands in the values of the inner completion, compatibly with the comparison: the local diagram is
indexed by numbers of intervals and has complete inner parts, and inner completions are universal
among these.

## Main results

* `StatementNotions.RibbonCompletion.exists_comparison_of_localisation`
-/

open CategoryTheory Simplicial Opposite HigherCat
open HigherFusion
open Canon (mapSpace IsLevelwiseWeakEquivalence)
open Canon.InjectiveReplacement (unit isInjectivelyFibrant isLevelwiseWeakEquivalence_unit)

noncomputable section

namespace StatementNotions.RibbonCompletion

variable {J : Type} [SmallCategory J] {A B W : J ⥤ SSet.{0}}

/-- A map in the component of a levelwise weak equivalence into a fibrant diagram is one. -/
theorem isLevelwiseWeakEquivalence_of_π₀_eq {u v : A ⟶ B} (hB : Canon.IsInjectivelyFibrant B)
    (h : SSet.π₀.mk (mapSpace.ofHom u) = SSet.π₀.mk (mapSpace.ofHom v))
    (hu : IsLevelwiseWeakEquivalence u) : IsLevelwiseWeakEquivalence v := fun j =>
  isWeakEquivalence_of_isHomotopic (Canon.mapSpace.isHomotopic_app_of_π₀_eq hB h j) (hu j)

/-- When two maps are levelwise weak equivalences after an equivalence, so is the second. -/
theorem isLevelwiseWeakEquivalence_of_comp {a : A ⟶ B} {b : B ⟶ W}
    (ha : IsLevelwiseWeakEquivalence a) (h : IsLevelwiseWeakEquivalence (a ≫ b)) :
    IsLevelwiseWeakEquivalence b := fun j =>
  (Canon.IsWeakEquivalence.comp_iff_right (ha j)).1 (h j)

/-- **The comparison of the localisation with the inner completion.** -/
theorem exists_comparison_of_localisation (C : RotatedPictureExtension)
    {T : NUpleSimplicialSpace.{0} 3} {c : C.Y ⟶ T}
    (hc : Canon.MultiSimplicialSpace.IsInnerCompletion (k := 2) (n := 1) c)
    (hT : IsKMonoidal 2 0 T) (hA : HasAdjoints T) {Z : PictureCellᵒᵖ ⥤ SSet.{0}} {η : C.G ⟶ Z}
    (hZ : ∀ K, SSet.KanComplex (Z.obj K)) (hl : IsBoxLocal (BoxCell.toPicture.op ⋙ Z))
    (hu : ∀ H : BoxCellᵒᵖ ⥤ SSet.{0}, (∀ J, SSet.KanComplex (H.obj J)) →
      HasInvariantLifts boxParam H → IsBoxLocal H →
        IsWeakEquivalence (coherentNat.precomp (Functor.whiskerLeft BoxCell.toPicture.op η) H)) :
    ∃ d : (coherentNat (BoxCell.toPicture.op ⋙ Z) (BoxCell.toIndex.op ⋙ T)) _⦋0⦌,
      (∀ J, IsWeakEquivalence (coherentNat.component d J)) ∧
        SSet.π₀.mk ((coherentNat.precomp (Functor.whiskerLeft BoxCell.toPicture.op η)
            (BoxCell.toIndex.op ⋙ T)).app (op ⦋0⦌) d) =
          SSet.π₀.mk ((coherentNat.postcomp (BoxCell.toPicture.op ⋙ C.G)
            (Functor.whiskerLeft BoxCell.toIndex.op c)).app (op ⦋0⦌) C.comparison) := by
  let Q := BoxCell.toPicture.op ⋙ Z
  let π := BoxCell.toIndex.op
  have kT : ∀ k, SSet.KanComplex (T.obj k) := fun k => hT.1.1.kanComplex_level k
  have kX : ∀ k, SSet.KanComplex (C.Y.obj k) := fun k => C.isPresentation.1.kanComplex_level k
  have kQ : ∀ J, SSet.KanComplex (Q.obj J) := fun J => hZ _
  have fQ := isInjectivelyFibrant kQ
  have fπT := isInjectivelyFibrant (Y := π ⋙ T) fun J => kT _
  have lQ := hu Q kQ (hasInvariantLifts_of_isBoxLocal kQ hl) hl
  obtain ⟨Y, v, kY, hv⟩ := exists_indexed_of_isBoxLocal kQ hl
  have fπY := isInjectivelyFibrant (Y := π ⋙ Y) fun J => kY _
  have fY := isInjectivelyFibrant (Y := Y) kY
  -- the comparison of `C`, extended to the replacement of the values of its Segal space
  let a := strictMap C.comparison
  have ha : IsLevelwiseWeakEquivalence a :=
    (isLevelwiseWeakEquivalence_strictMap_iff _).2 C.isWeakEquivalence_comparison
  obtain ⟨a', ha'⟩ := exists_extension
    (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise ha fQ)
    (Functor.whiskerLeft BoxCell.toPicture.op η ≫ unit Q)
  -- the local diagram is indexed by numbers of intervals
  obtain ⟨K', hK'⟩ := exists_extension (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
    (isLevelwiseWeakEquivalence_unit (π ⋙ Y)) fQ) (strictMap v)
  have wK' : IsLevelwiseWeakEquivalence K' :=
    isLevelwiseWeakEquivalence_of_comp (isLevelwiseWeakEquivalence_unit _)
      (isLevelwiseWeakEquivalence_of_π₀_eq fQ hK'.symm
        ((isLevelwiseWeakEquivalence_strictMap_iff _).2 hv))
  have wr : ∀ (S : NUpleSimplicialSpace.{0} 3),
      IsLevelwiseWeakEquivalence (Canon.InjectiveReplacement.reindex π S) := fun S =>
    isLevelwiseWeakEquivalence_of_comp (a := Functor.whiskerLeft π (unit S))
      (fun J => isLevelwiseWeakEquivalence_unit S _) (by
        rw [Canon.InjectiveReplacement.whiskerLeft_unit_reindex]
        exact isLevelwiseWeakEquivalence_unit _)
  let K := Canon.InjectiveReplacement.reindex π Y ≫ K'
  have wK : IsLevelwiseWeakEquivalence K := fun J => (wr Y J).comp (wK' J)
  -- the Segal space maps to the indexing diagram
  let b₀ := unit (π ⋙ C.Y) ≫ a'
  obtain ⟨x, hx⟩ := (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise wK' fπY fQ
    (π ⋙ C.Y)).bijective_mapπ₀.2 (SSet.π₀.mk (mapSpace.ofHom b₀))
  obtain ⟨x, rfl⟩ := x.mk_surjective
  obtain ⟨w, rfl⟩ := Canon.mapSpace.ofHom_surjective x
  rw [SSet.mapπ₀_mk, Canon.mapSpace.postcomp_ofHom] at hx
  obtain ⟨ψ, rfl⟩ := exists_strictMap_eq w
  obtain ⟨φ, hφ⟩ := ((Bridge.isWeakEquivalence_iff _).2
    (isWeakEquivalence_reindex_toIndex kY C.Y)).bijective_mapπ₀.2 (SSet.π₀.mk ψ)
  obtain ⟨φ, rfl⟩ := φ.mk_surjective
  rw [SSet.mapπ₀_mk, π₀_mk_eq_iff, strictMap_reindex] at hφ
  let θ := strictMap φ
  have hθ : SSet.π₀.mk (mapSpace.ofHom (Functor.whiskerLeft π θ ≫ K)) =
      SSet.π₀.mk (mapSpace.ofHom b₀) := by
    have h := (Canon.mapSpace.π₀_mk_ofHom_comp_right hφ K').trans hx
    rwa [Category.assoc] at h
  have inv : ∀ S : NUpleSimplicialSpace.{0} 3, (∀ k, SSet.KanComplex (S.obj k)) →
      IsWeakEquivalence (coherentNat.precomp (Functor.whiskerLeft BoxCell.toPicture.op η)
        (π ⋙ S)) →
      Canon.IsWeakEquivalence (mapSpace.precomp θ (Canon.InjectiveReplacement.obj S)) := by
    intro S kS h
    have fS := isInjectivelyFibrant (Y := π ⋙ S) fun J => kS _
    rw [← isWeakEquivalence_coherentNat_precomp_iff, ← isWeakEquivalence_precomp_toIndex_iff kS,
      isWeakEquivalence_coherentNat_precomp_iff]
    rw [isWeakEquivalence_coherentNat_precomp_iff] at h
    have h₁ : Canon.IsWeakEquivalence (mapSpace.precomp (a ≫ a')
        (Canon.InjectiveReplacement.obj (π ⋙ S))) := by
      refine isWeakEquivalence_precomp_of_π₀_eq fQ ha'.symm ?_
      rw [Canon.mapSpace.precomp_comp]
      exact (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
        (isLevelwiseWeakEquivalence_unit Q) fS).comp h
    rw [Canon.mapSpace.precomp_comp, Canon.IsWeakEquivalence.comp_iff_left
      (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise ha fS)] at h₁
    have h₂ : Canon.IsWeakEquivalence (mapSpace.precomp (Functor.whiskerLeft π θ ≫ K)
        (Canon.InjectiveReplacement.obj (π ⋙ S))) := by
      refine isWeakEquivalence_precomp_of_π₀_eq fQ hθ.symm ?_
      rw [Canon.mapSpace.precomp_comp]
      exact h₁.comp (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
        (isLevelwiseWeakEquivalence_unit _) fS)
    rwa [Canon.mapSpace.precomp_comp, Canon.IsWeakEquivalence.comp_iff_right
      (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise wK fS)] at h₂
  have fromQ : ∀ {A B : BoxCellᵒᵖ ⥤ SSet.{0}} (m : A ⟶ B),
      IsWeakEquivalence (coherentNat.precomp m Q) →
        IsWeakEquivalence (coherentNat.precomp m (π ⋙ Y)) := fun m hm =>
    isWeakEquivalence_precomp_of_component v hv (fun J => kY _) kQ m hm
  obtain ⟨p, wp, hp⟩ := exists_comparison_innerCompletion (k := 2) (n := 1) hc fY
    (fun i => isCompleteNFoldSegalSpace_innerPart kY (fun s =>
      (isWeakEquivalence_coherentNat_precomp_iff _ Y).1
        ((isWeakEquivalence_precomp_toIndex_iff kY _).1 (fromQ _ (hl.inner s)))) i)
    (θ := θ) (inv Y kY (fromQ _ lQ))
    (inv T kT (isWeakEquivalence_precomp_of_isKMonoidal hu hT hA))
  -- the comparison
  obtain ⟨L, hL⟩ := exists_extension (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise wK fπT)
    (Functor.whiskerLeft π p ≫ Canon.InjectiveReplacement.reindex π T)
  have wL : IsLevelwiseWeakEquivalence L := isLevelwiseWeakEquivalence_of_comp wK
    (isLevelwiseWeakEquivalence_of_π₀_eq fπT hL.symm fun J => (wp _).comp (wr T J))
  obtain ⟨d, hd⟩ := exists_strictMap_eq (unit Q ≫ L)
  refine ⟨d, (isLevelwiseWeakEquivalence_strictMap_iff _).1
    (hd ▸ fun J => (isLevelwiseWeakEquivalence_unit Q J).comp (wL J)), ?_⟩
  rw [π₀_mk_eq_iff, strictMap_precomp, strictMap_postcomp, hd, ← Category.assoc]
  refine (Canon.mapSpace.π₀_mk_ofHom_comp_right ha'.symm L).trans ?_
  rw [Category.assoc]
  refine Canon.mapSpace.π₀_mk_ofHom_comp_left a (π₀_eq_of_precomp
    (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
      (isLevelwiseWeakEquivalence_unit (π ⋙ C.Y)) fπT) ?_)
  rw [Canon.InjectiveReplacement.unit_map, ← Category.assoc]
  refine (Canon.mapSpace.π₀_mk_ofHom_comp_right hθ.symm L).trans ?_
  rw [Category.assoc]
  refine (Canon.mapSpace.π₀_mk_ofHom_comp_left (Functor.whiskerLeft π θ) hL).trans ?_
  rw [← Category.assoc, ← Functor.whiskerLeft_comp]
  refine (Canon.mapSpace.π₀_mk_ofHom_comp_right
    (Canon.mapSpace.π₀_mk_ofHom_whiskerLeft π (isInjectivelyFibrant kT) hp)
    (Canon.InjectiveReplacement.reindex π T)).trans ?_
  rw [Functor.whiskerLeft_comp, Category.assoc,
    Canon.InjectiveReplacement.whiskerLeft_unit_reindex]

end StatementNotions.RibbonCompletion

end
