import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PointwiseCriterion
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableEverywhere
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableSquares
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.CoCartesianSectionsCover
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ValuesAlongLeft
import Canon.Lemmas.InfinityCat.Proofs.ConservativeGeneration
import Canon.Lemmas.InfinityCat.SolutionSet.UnderObjectsEdge
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Pullback along a universally left adjointable map has a left adjoint that commutes with base change

For a universally left adjointable map `φ : X ⟶ Y` over a field of characteristic zero pullback of
sheaves has a left adjoint. The universal arrow out of a sheaf has fibrewise initial values at all
points, so its pullback to the path replacement of any `g : U ⟶ Y` has initial values there: base
change keeps it universal, and `φ` is left adjointable at every map into its target.

## Main results

* `DerivedGeometry.Prestack.IsUniversallyLeftAdjointable.exists_isKeptUniversal`: universal arrows
  kept by every base change.
* `DerivedGeometry.Prestack.IsUniversallyLeftAdjointable.exists_adjunction_underlyingPullback`: the
  left adjoint.
* `DerivedGeometry.Prestack.IsUniversallyLeftAdjointable.isLeftAdjointableAt_field`: left
  adjointability at every map into the target.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {X Y U : Prestack k}

/-- An arrow under a vertex keeps a strongly initial object when the targets change along a map
through an isomorphism. -/
theorem isStronglyInitial_ofEdge_map {C C₁ C' D D' : SSet.{u + 1}} {G : D ⟶ C} {G₁ : D' ⟶ C₁}
    {G' : D' ⟶ C'} {R₀ : C ⟶ C₁} {R : C₁ ⟶ C'} [IsIso R] {ψ : C ⟶ C'} {w : D ⟶ D'}
    (hGR : G₁ ≫ R = G') (hR₀R : R₀ ≫ R = ψ) {c : C _⦋0⦌} {d : D _⦋0⦌} (e : Edge c (G.app _ d))
    (he : ψ.app _ (G.app _ d) = G'.app _ (w.app _ d)) {v : (underObjects G₁ (R₀.app _ c)) _⦋0⦌}
    (hv : IsStronglyInitial v)
    (hb : SSet.yonedaEquiv.symm v ≫ underObjects.base G₁ (R₀.app _ c) = SSet.const d ≫ w)
    (hh : underObjects.homotopy (SSet.yonedaEquiv.symm v) =
      underObjects.homotopy (SSet.yonedaEquiv.symm (underObjects.ofEdge (G := G) e)) ≫ R₀) :
    IsStronglyInitial (underObjects.ofEdge (G := G') ((e.map ψ).ofEq rfl he)) := by
  subst hR₀R
  refine (isStronglyInitial_iff_of_isIso_comp (c' := (R₀ ≫ R).app _ c) R hGR
    (NatTrans.comp_app_apply _ _ _ _).symm ?_ ?_).2 hv
  · refine SSet.yonedaEquiv.symm.injective ?_
    rw [underObjects.base_ofEdge]
    exact (SSet.yonedaEquiv_symm_comp _ _).symm.trans
      ((congrArg (· ≫ w) (SSet.yonedaEquiv_symm_zero _)).trans
        (hb.symm.trans (SSet.yonedaEquiv_symm_comp _ _)))
  · rw [hh, SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero,
      underObjects.homotopy_const_ofEdge, underObjects.homotopy_const_ofEdge, Category.assoc,
      Category.assoc]
    exact congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv_symm_comp e.edge (R₀ ≫ R)).symm

/-- An arrow to a pullback whose object is strongly initial is universal. -/
theorem isUniversalArrowTo_homMk_of_isStronglyInitial (φ : X ⟶ Y)
    {c : (QCoh X : SSet.{u + 1}) _⦋0⦌} {d : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (e : Edge c ((underlyingPullback φ).app _ d))
    (hv : IsStronglyInitial (underObjects.ofEdge (G := underlyingPullback φ) e)) :
    (sheafPullback φ).IsUniversalArrowTo (M := (SSet.hoObj c : qcohHo.obj (op X)))
      (N := SSet.hoObj d) (HomotopyCategory.homMk e.toTruncated) := by
  have := (isStableCategory_qcoh X).quasicategory
  have := (isStableCategory_qcoh Y).quasicategory
  intro W
  obtain ⟨w, rfl⟩ : ∃ w : (QCoh Y : SSet.{u + 1}) _⦋0⦌,
      (SSet.hoObj w : qcohHo.obj (op Y)) = W := ⟨_, rfl⟩
  exact (underObjects.isUniversalArrow_of_isStronglyInitial hv).bijective_homMk w

/-- An arrow to a pullback is kept universal when its restriction gives a strongly initial
object. -/
theorem isKeptUniversal_homMk_of_isStronglyInitial {S S' T T' : Prestack k} {v : S' ⟶ S}
    {a : S ⟶ T} {a' : S' ⟶ T'} {w : T' ⟶ T} (h : v ≫ a = a' ≫ w)
    {c : (QCoh S : SSet.{u + 1}) _⦋0⦌} {d : (QCoh T : SSet.{u + 1}) _⦋0⦌}
    (e : Edge c ((underlyingPullback a).app _ d))
    (he : (underlyingPullback v).app _ ((underlyingPullback a).app _ d) =
      (underlyingPullback a').app _ ((underlyingPullback w).app _ d))
    (hv : IsStronglyInitial (underObjects.ofEdge (G := underlyingPullback a')
      ((e.map (underlyingPullback v)).ofEq rfl he))) :
    IsKeptUniversal h (M := (SSet.hoObj c : qcohHo.obj (op S))) (N := SSet.hoObj d)
      (HomotopyCategory.homMk e.toTruncated) := by
  have hu := isUniversalArrowTo_homMk_of_isStronglyInitial a' _ hv
  refine (congrArg (fun η => (sheafPullback a').IsUniversalArrowTo η) ?_).mpr hu
  exact (homMk_ofEq (e.map (underlyingPullback v)) rfl he rfl (congrArg SSet.hoObj he)).trans
    (Category.id_comp _)

/-- The map to the path replacement is universally left adjointable with the map itself. -/
theorem IsUniversallyLeftAdjointable.toPathReplacement {φ : X ⟶ Y}
    (hφ : IsUniversallyLeftAdjointable φ) (g : U ⟶ Y) :
    IsUniversallyLeftAdjointable (fibreProduct.toPathReplacement φ g) := by
  have := quasicategory_dgAlgebra k
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  exact (hφ.baseChange g).of_square (a := 𝟙 _) (b := fibreProduct.snd (𝟙 Y) g)
    (isPointwiseEquivalence_of_rlp (by
      change (MorphismProperty.monomorphisms _).rlp (𝟙 _)
      exact CategoryTheory.MorphismProperty.rlp_of_isIso (T := _) _))
    (isPointwiseEquivalence_of_rlp
      (InfinityCat.pathFibreProduct.trivialFibrations_snd_id g.hom Y.property))
    (by rw [Category.id_comp, fibreProduct.toPathReplacement_snd])

/-- **An object with fibrewise initial values is universal after every base change.** -/
theorem IsUniversallyLeftAdjointable.isKeptUniversal_of_values
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {φ : X ⟶ Y}
    (hφ : IsUniversallyLeftAdjointable φ) (g : U ⟶ Y)
    {F : (dgPoints X : SSet.{u + 1}) ⟶ pointModules Y}
    (hF : F ≫ pointModulesProj Y = dgPointsMap φ)
    (hFe : ∀ x, IsCoCartesianEdge (pointModulesProj Y) (F.app _ x))
    {c : (QCoh X : SSet.{u + 1}) _⦋0⦌}
    (hc : ∀ T : SSet.{u + 1}, fibreSections.family (SSet.const (X := T) c : T ⟶ _) =
      fst _ T ≫ F ≫ pullback.fst _ _)
    {d : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (e : Edge c ((underlyingPullback φ).app _ d))
    {Φs : (dgPoints Y : SSet.{u + 1}) ⊗ Δ[0] ⟶ pointModules Y}
    (hΦs : Φs ≫ pointModulesProj Y = fst _ _)
    (hΦsX : Φs ≫ pullback.fst _ _ = fibreSections.family
      (SSet.yonedaEquiv.symm (underObjects.ofEdge e) ≫ underObjects.base (underlyingPullback φ) c))
    (fs : Over.mk Φs ⟶ arrowsPushforward (pointModulesProj Y) (dgPointsMap φ) F)
    (hfs : sectionArrows.arrow (arrowsPushforward.restrict hΦs fs) ≫ pullback.fst _ _ =
      paramCylinder (dgPoints X : SSet.{u + 1}) Δ[0] ≫
        fibreSections.family (underObjects.homotopy
          (SSet.yonedaEquiv.symm (underObjects.ofEdge (G := underlyingPullback φ) e))))
    (hvals : ∀ y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
      IsFibrewiseInitialOver (arrowsPushforwardProj (pointModulesProj Y) (dgPointsMap φ) F) (𝟙 _)
        (fs.left.app _ ((y, stdSimplex.obj₀Equiv.symm 0) :
          ((dgPoints Y : SSet.{u + 1}) ⊗ Δ[0] : SSet.{u + 1}) _⦋0⦌))) :
    IsKeptUniversal (M := (SSet.hoObj c : qcohHo.obj (op X))) (N := SSet.hoObj d)
      (fibreProduct.toPathReplacement_proj φ g).symm (HomotopyCategory.homMk e.toTruncated) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have := (leftFibrations_dgPointsAlgebra Y).innerFibration
  have : Quasicategory (dgPoints Y : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (dgPoints.algebra Y)
  let p := pointModulesProj Y
  let h := dgPointsMap φ
  let Q := pathReplacement g
  let τ : fibreProduct φ g ⟶ Q := fibreProduct.toPathReplacement φ g
  let ψ : fibreProduct φ g ⟶ X := fibreProduct.fst φ g
  let b : (dgPoints Q : SSet.{u + 1}) ⟶ dgPoints Y := dgPointsMap (pathReplacement.proj g)
  have hb : SSet.leftFibrations b :=
    leftFibrations_dgPointsMap _ (pathReplacement.leftFibrations_points g)
  have hg₁ : b ▷ InfinityCat.NFin.{u + 1} ≫ dgPoints.algebra Y ▷ _ = dgPoints.algebra Q ▷ _ := by
    rw [← comp_whiskerRight, dgPointsMap_algebra]
  let ι₁ : (dgPoints (fibreProduct φ g) : SSet.{u + 1}) ⟶ Limits.pullback h b :=
    pullback.lift (dgPointsMap ψ) (dgPointsMap τ)
      (isPullback_dgPoints_toPathReplacement φ g).w.symm
  have : IsIso ι₁ := by
    have := isIso_pullbackLift_of_isPullback (ι := 𝟙 _) (Category.id_comp h)
      (isPullback_dgPoints_toPathReplacement φ g)
    simpa only [Category.comp_id] using this
  have hι₁ : ι₁ ≫ pullback.snd h b = dgPointsMap τ := pullback.lift_snd _ _ _
  have hι₁' : ι₁ ≫ pullback.fst h b = dgPointsMap ψ := pullback.lift_fst _ _ _
  obtain ⟨G₁, hG₁⟩ := fibreSections.exists_restrict (q := moduleFamilyProj k)
    (t := InfinityCat.NFin.pt.{u + 1} 1) (g := dgPoints.algebra Q ▷ InfinityCat.NFin.{u + 1})
    (g' := pullback.snd h b ▷ _ ≫ _) (a := pullback.snd h b) rfl
  obtain ⟨R₀, hR₀⟩ := fibreSections.exists_restrict (q := moduleFamilyProj k)
    (t := InfinityCat.NFin.pt.{u + 1} 1) (g := dgPoints.algebra X ▷ InfinityCat.NFin.{u + 1})
    (g' := pullback.snd h b ▷ _ ≫ dgPoints.algebra Q ▷ _) (a := pullback.fst h b) (by
      rw [← comp_whiskerRight, ← comp_whiskerRight, ← dgPointsMap_algebra φ,
        ← dgPointsMap_algebra (pathReplacement.proj g), pullback.condition_assoc])
  obtain ⟨R, hR⟩ := fibreSections.exists_restrict (q := moduleFamilyProj k)
    (t := InfinityCat.NFin.pt.{u + 1} 1)
    (g := pullback.snd h b ▷ _ ≫ dgPoints.algebra Q ▷ InfinityCat.NFin.{u + 1})
    (g' := dgPoints.algebra (fibreProduct φ g) ▷ InfinityCat.NFin.{u + 1}) (a := ι₁) (by
      rw [← comp_whiskerRight_assoc, hι₁, ← comp_whiskerRight, dgPointsMap_algebra])
  have : IsIso R := fibreSections.isIso_restrict (a := ι₁) (by
    rw [← comp_whiskerRight_assoc, hι₁, ← comp_whiskerRight, dgPointsMap_algebra]) hR
  have hGR : G₁ ≫ R = underlyingPullback τ :=
    restrict_comp_restrict hG₁ hR (fun χ => family_underlyingPullback τ χ) hι₁
  have hR₀R : R₀ ≫ R = underlyingPullback ψ :=
    restrict_comp_restrict hR₀ hR (fun χ => family_underlyingPullback ψ χ) hι₁'
  have hF₁e : ∀ T : SSet.{u + 1},
      fibreSections.family (SSet.const (X := T) (R₀.app _ c) : T ⟶ _) =
        fst _ T ≫ pullback.fst h b ≫ F ≫ pullback.fst _ _ := fun T => by
    refine (congrArg fibreSections.family (SSet.const_comp c R₀).symm).trans
      ((hR₀ _).trans ((congrArg (pullback.fst h b ▷ T ≫ ·) (hc T)).trans ?_))
    rw [whiskerRight_fst_assoc]
  have hsq₁ : IsPullback (pullback.fst p b ≫ pullback.fst _ _) (pullback.snd p b)
      (moduleFamilyProj k)
      (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (InfinityCat.NFin.pt.{u + 1} 1)) ≫
        dgPoints.algebra Q ▷ InfinityCat.NFin.{u + 1}) := by
    rw [sectionUnder.base_comp (a := b) hg₁]
    exact (IsPullback.of_hasPullback p b).paste_horiz (IsPullback.of_hasPullback _ _)
  have hFe₁ : ∀ x, IsCoCartesianEdge (pullback.snd p b)
      ((arrowsPushforward.pulledSection p h b F hF).app _ x) := fun x =>
    (Straightening.isCoCartesianEdge_app_iff_of_isPullback
      (hq.of_isPullback (IsPullback.of_hasPullback _ _)) (IsPullback.of_hasPullback p b) _).1 (by
        rw [← NatTrans.comp_app_apply, arrowsPushforward.pulledSection_fst, NatTrans.comp_app_apply]
        exact hFe _)
  have hcrit₁ := fun y => exists_isFibrewiseInitialOver_of_isUniversallyLeftAdjointable hT τ
    (hφ.toPathReplacement g) ι₁ hι₁ hsq₁ (arrowsPushforward.pulledSection_snd hF) hFe₁ y
  obtain ⟨v₁, hv₁, hv₁b, hv₁h⟩ := sectionUnder.exists_isStronglyInitial_pulled hq
    (IsPullback.of_hasPullback _ _) hF hFe hΦs hΦsX fs hfs hvals hb hg₁ rfl hG₁ hF₁e
    (fun w => (hcrit₁ w).1) fun z z' x hz hx => (hcrit₁ _).2 z z' x rfl hz hx
  have he := underlyingPullback_app_of_eq (fibreProduct.toPathReplacement_proj φ g).symm d
  refine isKeptUniversal_homMk_of_isStronglyInitial _ e he
    (isStronglyInitial_ofEdge_map hGR hR₀R e he hv₁ (fibreSections.hom_ext ?_)
      (fibreSections.hom_ext (hv₁h.trans (hR₀ _).symm)))
  refine hv₁b.trans ((congrArg (fun x => b ▷ Δ[0] ≫ fibreSections.family x) ?_).trans
    (family_underlyingPullback _ _).symm)
  exact (SSet.yonedaEquiv_symm_comp _ _).trans
    ((congrArg SSet.yonedaEquiv.symm (underObjects.base_ofEdge _)).trans
      (SSet.yonedaEquiv_symm_zero _))

/-- **A universal arrow to pullback along a universally left adjointable map which every base
change keeps.** -/
theorem IsUniversallyLeftAdjointable.exists_isKeptUniversal
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {φ : X ⟶ Y}
    (hφ : IsUniversallyLeftAdjointable φ) (M : qcohHo.obj (op X)) :
    ∃ (N : qcohHo.obj (op Y)) (η : M ⟶ (sheafPullback φ).obj N),
      (sheafPullback φ).IsUniversalArrowTo η ∧ ∀ (U : Prestack k) (g : U ⟶ Y),
        IsKeptUniversal (fibreProduct.toPathReplacement_proj φ g).symm η := by
  obtain ⟨c, rfl⟩ : ∃ c : (QCoh X : SSet.{u + 1}) _⦋0⦌, (SSet.hoObj c : qcohHo.obj (op X)) = M :=
    ⟨_, rfl⟩
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have := (leftFibrations_dgPointsAlgebra Y).innerFibration
  have : Quasicategory (dgPoints Y : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (dgPoints.algebra Y)
  have hsq : IsPullback (pullback.fst _ _) (pointModulesProj Y) (moduleFamilyProj k) _ :=
    IsPullback.of_hasPullback _ _
  have hga : dgPointsMap φ ▷ InfinityCat.NFin.{u + 1} ≫ dgPoints.algebra Y ▷ _ =
      dgPoints.algebra X ▷ _ := by
    rw [← comp_whiskerRight, dgPointsMap_algebra]
  obtain ⟨F, hF, hFe, hc⟩ := sectionUnder.exists_section hsq hq hga c
  have hcrit := fun y => exists_isFibrewiseInitialOver_of_isUniversallyLeftAdjointable hT φ hφ
    (𝟙 _) (Category.id_comp _) hsq hF hFe y
  obtain ⟨v, Φs, hΦs, fs, hv, hΦsX, hfs, hvals⟩ := sectionUnder.exists_isStronglyInitial_values
    (G := underlyingPullback φ) hsq hga hF hFe (fun χ => family_underlyingPullback φ χ) hc hq
    (fun y => (hcrit y).1) fun z z' e hz he => (hcrit _).2 z z' e rfl hz he
  obtain ⟨d, e, rfl⟩ := underObjects.exists_ofEdge_eq v
  exact ⟨(SSet.hoObj d : qcohHo.obj (op Y)), HomotopyCategory.homMk e.toTruncated,
    isUniversalArrowTo_homMk_of_isStronglyInitial φ e hv,
    fun U g => hφ.isKeptUniversal_of_values hT g hF hFe hc e hΦs hΦsX fs hfs hvals⟩

/-- **Pullback along a universally left adjointable map has a left adjoint.** -/
theorem IsUniversallyLeftAdjointable.exists_adjunction_underlyingPullback {φ : X ⟶ Y}
    (hφ : IsUniversallyLeftAdjointable φ) (hX : Quasicategory (QCoh X : SSet.{u + 1}))
    (hY : Quasicategory (QCoh Y : SSet.{u + 1})) :
    ∃ L : (⟨_, hX⟩ : QCat.{u + 1}) ⟶ ⟨_, hY⟩, Nonempty (InfinityCat.Adjunction L
      (ObjectProperty.homMk (underlyingPullback φ))) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have := hq.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have hcrit := fun F (hF : F ≫ pointModulesProj Y = dgPointsMap φ)
      (hFe : ∀ e, IsCoCartesianEdge (pointModulesProj Y) (F.app _ e)) y =>
    exists_isFibrewiseInitialOver_of_isUniversallyLeftAdjointable (isEquivalence_toAnimated k) φ hφ
      (𝟙 _) (Category.id_comp _) (IsPullback.of_hasPullback _ _) hF hFe y
  obtain ⟨_, _, L, hL⟩ := exists_isLeftAdjoint_underlyingPullback φ
    (fun F hF hFe y => (hcrit F hF hFe y).1)
    fun F hF hFe z z' e hz he => (hcrit F hF hFe _).2 z z' e rfl hz he
  exact ⟨L, hL.nonempty_adjunction⟩

/-- **Every universal arrow to pullback along a universally left adjointable map is kept by every
base change.** -/
theorem IsUniversallyLeftAdjointable.isKeptUniversal_proj {φ : X ⟶ Y}
    (hφ : IsUniversallyLeftAdjointable φ) {M : qcohHo.obj (op X)} {N : qcohHo.obj (op Y)}
    (η : M ⟶ (sheafPullback φ).obj N) (hη : (sheafPullback φ).IsUniversalArrowTo η) (g : U ⟶ Y) :
    IsKeptUniversal (fibreProduct.toPathReplacement_proj φ g).symm η := by
  obtain ⟨N₀, η₀, hη₀, hk⟩ := hφ.exists_isKeptUniversal (isEquivalence_toAnimated k) M
  exact CategoryTheory.Functor.IsUniversalArrowTo.map_of_unique
    (sheafPullback_square (fibreProduct.toPathReplacement_proj φ g).symm) hη₀ hη (hk U g)

/-- **A universally left adjointable map is left adjointable at every map into its target.** -/
theorem IsUniversallyLeftAdjointable.isLeftAdjointableAt_field {f : X ⟶ Y}
    (hf : IsUniversallyLeftAdjointable f) (g : U ⟶ Y) : IsLeftAdjointableAt f g := by
  have := quasicategory_dgAlgebra k
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  refine hf.isLeftAdjointableAt (fun X' V' φ hφ M => ?_)
    (fun X' V' φ hφ {M N} η hη U' r => hφ.isKeptUniversal_proj η hη r) g
  obtain ⟨N, η, hη, -⟩ := hφ.exists_isKeptUniversal (isEquivalence_toAnimated k) M
  exact ⟨N, η, hη⟩

end DerivedGeometry.Prestack
