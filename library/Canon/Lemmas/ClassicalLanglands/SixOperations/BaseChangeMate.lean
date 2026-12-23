import Canon.Lemmas.CategoryTheory.Adjunction.InvertibleMate
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicOperations

/-!
# The base change map along a projection

Let `r : W × Y → Y` be the projection and `f₁ = id × f` the base change of `f : X → Y` along it.
On holonomic complexes there is an isomorphism `f₁^* r^! ≅ r''^! f^*`, `r''` the projection of
`W × X`, whose mate `r^! f_* ⟶ f₁_* r''^!` under `f^* ⊣ f_*` and `f₁^* ⊣ f₁_*` is invertible:
`f` is its graph followed by a projection, and the mate is invertible for both.

## Main results

* `ClassicalLanglands.ProperComparison.HolonomicInputs.exists_isIso_mate_projection`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry

noncomputable section

namespace ClassicalLanglands.ProperComparison

namespace HolonomicInputs

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)

omit [IsAlgClosed k] in
include I in
/-- The twist commutes with direct images along closed immersions over the first factor. -/
theorem nonempty_twistPush {X Y Y' : SmoothVariety k} (h : Y' ⟶ Y)
    (q : pullbackVariety (toPoint X) (toPoint Y') ⟶ pullbackVariety (toPoint X) (toPoint Y))
    [hq : IsClosedImmersion (toSchemeHom q)]
    (hq₁ : q ≫ pullbackFst _ _ = pullbackFst _ _)
    (hq₂ : q ≫ pullbackSnd _ _ = pullbackSnd _ _ ≫ h) :
    Nonempty (I.twist X Y' ⋙ P.holPush q ≅ P.holPush q ⋙ I.twist X Y) := by
  have := I.isEquivalence_twist X Y
  have := I.isEquivalence_twist X Y'
  let E := (I.twist X Y).asEquivalence
  let E' := (I.twist X Y').asEquivalence
  let adj := (I.closedAdj q hq).choose
  obtain ⟨e⟩ := I.twistComm X Y Y' h q hq₁ hq₂
  let l : P.holPush q ⋙ E.inverse ≅ E'.inverse ⋙ P.holPush q :=
    ((adj.comp E.symm.toAdjunction).ofNatIsoRight e).leftAdjointUniq
      (E'.symm.toAdjunction.comp adj)
  exact ⟨(Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ E.counitIso.symm ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight l _ ≪≫ Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E'.unitIso.symm _ ≪≫
    Functor.leftUnitor _⟩

include I in
/-- The inverse images along projections commute with those along maps over the first factor
that are closed immersions. -/
theorem nonempty_pull_star_projection {W X Y : SmoothVariety k} (h : X ⟶ Y)
    (q : pullbackVariety (toPoint W) (toPoint X) ⟶ pullbackVariety (toPoint W) (toPoint Y))
    [IsClosedImmersion (toSchemeHom q)]
    (hq₁ : q ≫ pullbackFst _ _ = pullbackFst _ _)
    (hq₂ : q ≫ pullbackSnd _ _ = pullbackSnd _ _ ≫ h) :
    Nonempty (P.holPull (pullbackSnd (toPoint W) (toPoint Y)) ⋙ P.holStar q ≅
      P.holStar h ⋙ P.holPull (pullbackSnd (toPoint W) (toPoint X))) := by
  let O := I.operations
  obtain ⟨t⟩ := I.nonempty_twistPush h q hq₁ hq₂
  exact ⟨(((I.pullAdj W Y).some.comp (O.starAdj q)).ofNatIsoRight
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight t.symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
        ((O.pushComp q _).some ≪≫ eqToIso (congrArg P.holPush hq₂) ≪≫
          (O.pushComp _ h).some.symm) ≪≫
      (Functor.associator _ _ _).symm)).leftAdjointUniq
    ((O.starAdj h).comp (I.pullAdj W X).some)⟩

include I in
/-- The comparison of inverse images along two projections with invertible mate. -/
theorem exists_isIso_mate_projection_projection (W X Y : SmoothVariety k)
    (q : pullbackVariety (toPoint X) (toPoint (pullbackVariety (toPoint W) (toPoint Y))) ⟶
      pullbackVariety (toPoint X) (toPoint Y))
    (hq₁ : q ≫ pullbackFst _ _ = pullbackFst _ _)
    (hq₂ : q ≫ pullbackSnd _ _ = pullbackSnd _ _ ≫ pullbackSnd (toPoint W) (toPoint Y)) :
    ∃ e : P.holPull (pullbackSnd (toPoint W) (toPoint Y)) ⋙
        P.holStar (pullbackSnd (toPoint X) (toPoint (pullbackVariety (toPoint W) (toPoint Y)))) ≅
      P.holStar (pullbackSnd (toPoint X) (toPoint Y)) ⋙ P.holPull q,
      IsIso (mateEquiv (I.operations.starAdj (pullbackSnd (toPoint X) (toPoint Y)))
        (I.operations.starAdj (pullbackSnd (toPoint X) (toPoint _)))
        (TwoSquare.mk _ _ _ _ e.hom)).natTrans := by
  let O := I.operations
  let Pr := pullbackVariety (toPoint W) (toPoint Y)
  let p := pullbackSnd (toPoint X) (toPoint Y)
  let p' := pullbackSnd (toPoint X) (toPoint Pr)
  let r := pullbackSnd (toPoint W) (toPoint Y)
  let aY := (I.pullAdj X Y).some
  let aP := (I.pullAdj X Pr).some
  let e₁ : P.holPull r ⋙ P.holPull p' ≅ P.holPull p ⋙ P.holPull q :=
    (O.pullComp p' r).some ≪≫ eqToIso (congrArg P.holPull hq₂.symm) ≪≫ (O.pullComp q p).some.symm
  let e₂ := (I.twistComm X Y Pr r q hq₁ hq₂).some
  have := I.isEquivalence_twist X Y
  have := I.isEquivalence_twist X Pr
  have : IsIso (mateEquiv aY aP (TwoSquare.mk _ _ _ _ e₁.hom)).natTrans :=
    isIso_mate_projection_projection (fun f => P.holPull f) (fun f => P.holPush f)
      P.nonempty_holPullComp (fun g hg => (I.closedAdj g hg).choose)
      (fun g hg => (I.closedAdj g hg).choose_spec)
      (fun g hg U hU M => P.isZero_holPull_holPush g (fun x => by
        rw [← SetLike.mem_coe, hU]; exact fun h => h ⟨x, rfl⟩) M)
      (fun g hg U hU M hM => by
        have := hg
        have := (I.closedAdj g hg).choose_spec
        exact P.essImage_holPush g (I.closedAdj g hg).choose hU hM)
      P.nonempty_holPull_id
      (fun M hM => IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _
        (isZero_of_shriekPullback_at_points M.property fun x =>
          (holonomicComplexes (point (k := k)).obj).ι.map_isZero (hM x)))
      I.twist (fun X Y => (I.pullAdj X Y).some) W X Y q hq₁ hq₂ e₁
  exact Adjunction.exists_isIso_mate_of_equivalence aY aP (O.starAdj p) (O.starAdj p') e₁ e₂

omit [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- A map is its graph followed by a projection, also after base change along a projection. -/
theorem exists_graph_projection {W X Y : SmoothVariety k} (f : X ⟶ Y)
    (f₁ : pullbackVariety (toPoint W) (toPoint X) ⟶ pullbackVariety (toPoint W) (toPoint Y))
    (hf₁ : f₁ ≫ pullbackFst _ _ = pullbackFst _ _)
    (hf₂ : f₁ ≫ pullbackSnd _ _ = pullbackSnd _ _ ≫ f) :
    ∃ (γ : X ⟶ pullbackVariety (toPoint X) (toPoint Y))
      (q : pullbackVariety (toPoint X) (toPoint (pullbackVariety (toPoint W) (toPoint Y))) ⟶
        pullbackVariety (toPoint X) (toPoint Y))
      (γ₁ : pullbackVariety (toPoint W) (toPoint X) ⟶
        pullbackVariety (toPoint X) (toPoint (pullbackVariety (toPoint W) (toPoint Y))))
      (γ₂ : pullbackVariety (toPoint W) (toPoint X) ⟶
        pullbackVariety (toPoint W) (toPoint (pullbackVariety (toPoint X) (toPoint Y))))
      (σ : pullbackVariety (toPoint X) (toPoint (pullbackVariety (toPoint W) (toPoint Y))) ⟶
        pullbackVariety (toPoint W) (toPoint (pullbackVariety (toPoint X) (toPoint Y)))),
      IsClosedImmersion (toSchemeHom γ) ∧ IsClosedImmersion (toSchemeHom γ₁) ∧
      IsClosedImmersion (toSchemeHom γ₂) ∧ IsOpenImmersion (toSchemeHom σ) ∧
      γ ≫ pullbackSnd _ _ = f ∧ γ₁ ≫ pullbackSnd _ _ = f₁ ∧ γ₁ ≫ σ = γ₂ ∧
      γ₂ ≫ pullbackFst _ _ = pullbackFst _ _ ∧ γ₂ ≫ pullbackSnd _ _ = pullbackSnd _ _ ≫ γ ∧
      q ≫ pullbackFst _ _ = pullbackFst _ _ ∧
      q ≫ pullbackSnd _ _ = pullbackSnd _ _ ≫ pullbackSnd (toPoint W) (toPoint Y) ∧
      σ ≫ pullbackSnd _ _ = q ∧
      IsPullback (toSchemeHom (pullbackSnd (toPoint W) (toPoint X))) (toSchemeHom γ₁)
        (toSchemeHom γ) (toSchemeHom q) := by
  let π := pullbackSnd (toPoint X) (toPoint Y)
  let π₁ := pullbackSnd (toPoint X) (toPoint (pullbackVariety (toPoint W) (toPoint Y)))
  let r := pullbackSnd (toPoint W) (toPoint Y)
  let r' := pullbackSnd (toPoint W) (toPoint (pullbackVariety (toPoint X) (toPoint Y)))
  let r'' := pullbackSnd (toPoint W) (toPoint X)
  obtain ⟨γ, hγ₁, hγ₂⟩ := exists_lift (toPoint X) (toPoint Y) (𝟙 X) f ((eq_toPoint _).trans (eq_toPoint _).symm)
  obtain ⟨q, hq₁, hq₂⟩ := exists_lift (toPoint X) (toPoint Y)
    (pullbackFst (toPoint X) (toPoint (pullbackVariety (toPoint W) (toPoint Y)))) (π₁ ≫ r)
    ((eq_toPoint _).trans (eq_toPoint _).symm)
  obtain ⟨γ₁, hγ₁₁, hγ₁₂⟩ := exists_lift (toPoint X)
    (toPoint (pullbackVariety (toPoint W) (toPoint Y))) r'' f₁ ((eq_toPoint _).trans (eq_toPoint _).symm)
  obtain ⟨γ₂, hγ₂₁, hγ₂₂⟩ := exists_lift (toPoint W)
    (toPoint (pullbackVariety (toPoint X) (toPoint Y))) (pullbackFst (toPoint W) (toPoint X))
    (r'' ≫ γ)
    ((eq_toPoint _).trans (eq_toPoint _).symm)
  obtain ⟨σ, hσ₁, hσ₂⟩ := exists_lift (toPoint W)
    (toPoint (pullbackVariety (toPoint X) (toPoint Y)))
    (π₁ ≫ pullbackFst (toPoint W) (toPoint Y)) q
    ((eq_toPoint _).trans (eq_toPoint _).symm)
  obtain ⟨s, hs₁, hs₂⟩ := exists_lift (toPoint W) (toPoint Y)
    (pullbackFst (toPoint W) (toPoint (pullbackVariety (toPoint X) (toPoint Y)))) (r' ≫ π)
    ((eq_toPoint _).trans (eq_toPoint _).symm)
  obtain ⟨τ, hτ₁, hτ₂⟩ := exists_lift (toPoint X)
    (toPoint (pullbackVariety (toPoint W) (toPoint Y)))
    (r' ≫ pullbackFst (toPoint X) (toPoint Y)) s
    ((eq_toPoint _).trans (eq_toPoint _).symm)
  have hσ : IsIso σ := ⟨τ, pullbackVariety_hom_ext
    (by rw [Category.assoc, hτ₁, ← Category.assoc, hσ₂, hq₁, Category.id_comp])
    (by
      rw [Category.assoc, hτ₂, Category.id_comp]
      exact pullbackVariety_hom_ext (by rw [Category.assoc, hs₁, hσ₁])
        (by rw [Category.assoc, hs₂, ← Category.assoc, hσ₂, hq₂])),
    pullbackVariety_hom_ext
      (by rw [Category.assoc, hσ₁, ← Category.assoc, hτ₂, hs₁, Category.id_comp])
      (by
        rw [Category.assoc, hσ₂, Category.id_comp]
        exact pullbackVariety_hom_ext (by rw [Category.assoc, hq₁, hτ₁])
          (by rw [Category.assoc, hq₂, ← Category.assoc, hτ₂, hs₂]))⟩
  have : IsIso (toSchemeHom σ) := ⟨toSchemeHom (inv σ),
    congrArg toSchemeHom (IsIso.hom_inv_id σ), congrArg toSchemeHom (IsIso.inv_hom_id σ)⟩
  have hw : γ₁ ≫ q = r'' ≫ γ := pullbackVariety_hom_ext
    (by rw [Category.assoc, hq₁, hγ₁₁, Category.assoc, hγ₁, Category.comp_id])
    (by rw [Category.assoc, hq₂, ← Category.assoc, hγ₁₂, hf₂, Category.assoc, hγ₂])
  have hγ₁σ : γ₁ ≫ σ = γ₂ := pullbackVariety_hom_ext
    (by rw [Category.assoc, hσ₁, ← Category.assoc, hγ₁₂, hf₁, hγ₂₁])
    (by rw [Category.assoc, hσ₂, hw, hγ₂₂])
  have : IsClosedImmersion (toSchemeHom γ) := isClosedImmersion_of_comp_eq_id hγ₁
  have hsq : IsPullback (toSchemeHom r'') (toSchemeHom f₁) (toSchemeHom f) (toSchemeHom r) := by
    refine IsPullback.of_bot ?_ (congrArg toSchemeHom hf₂).symm
      (isPullback_pullbackVariety (toPoint W) (toPoint Y)).flip
    rw [show toSchemeHom f₁ ≫ toSchemeHom (pullbackFst (toPoint W) (toPoint Y)) =
        toSchemeHom (pullbackFst (toPoint W) (toPoint X)) from congrArg toSchemeHom hf₁,
      show toSchemeHom f ≫ toSchemeHom (toPoint Y) = toSchemeHom (toPoint X) from
        congrArg toSchemeHom (eq_toPoint (f ≫ toPoint Y))]
    exact (isPullback_pullbackVariety (toPoint W) (toPoint X)).flip
  have hq : IsPullback (toSchemeHom q) (toSchemeHom π₁) (toSchemeHom π) (toSchemeHom r) := by
    refine IsPullback.of_right ?_ (congrArg toSchemeHom hq₂)
      (isPullback_pullbackVariety (toPoint X) (toPoint Y))
    rw [show toSchemeHom q ≫ toSchemeHom (pullbackFst (toPoint X) (toPoint Y)) =
        toSchemeHom (pullbackFst (toPoint X) _) from congrArg toSchemeHom hq₁,
      show toSchemeHom r ≫ toSchemeHom (toPoint Y) = toSchemeHom (toPoint _) from
        congrArg toSchemeHom (eq_toPoint (r ≫ toPoint Y))]
    exact isPullback_pullbackVariety _ _
  have hl : IsPullback (toSchemeHom r'') (toSchemeHom γ₁) (toSchemeHom γ) (toSchemeHom q) := by
    refine IsPullback.of_bot ?_ (congrArg toSchemeHom hw).symm hq
    rw [show toSchemeHom γ₁ ≫ toSchemeHom π₁ = toSchemeHom f₁ from congrArg toSchemeHom hγ₁₂,
      show toSchemeHom γ ≫ toSchemeHom π = toSchemeHom f from congrArg toSchemeHom hγ₂]
    exact hsq
  have : IsClosedImmersion (toSchemeHom γ₁) := MorphismProperty.of_isPullback hl inferInstance
  have : IsClosedImmersion (toSchemeHom γ₂) := by
    rw [← hγ₁σ]
    exact inferInstanceAs (IsClosedImmersion (toSchemeHom γ₁ ≫ toSchemeHom σ))
  exact ⟨γ, q, γ₁, γ₂, σ, inferInstance, inferInstance, inferInstance,
    inferInstanceAs (IsOpenImmersion (toSchemeHom σ)), hγ₂, hγ₁₂, hγ₁σ, hγ₂₁, hγ₂₂, hq₁, hq₂,
    hσ₂, hl⟩

include I in
/-- **The comparison along a projection with invertible mate.** -/
theorem exists_isIso_mate_projection {W X Y : SmoothVariety k} (f : X ⟶ Y)
    (f₁ : pullbackVariety (toPoint W) (toPoint X) ⟶ pullbackVariety (toPoint W) (toPoint Y))
    (hf₁ : f₁ ≫ pullbackFst _ _ = pullbackFst _ _)
    (hf₂ : f₁ ≫ pullbackSnd _ _ = pullbackSnd _ _ ≫ f) :
    ∃ e : P.holPull (pullbackSnd (toPoint W) (toPoint Y)) ⋙ P.holStar f₁ ≅
        P.holStar f ⋙ P.holPull (pullbackSnd (toPoint W) (toPoint X)),
      IsIso (mateEquiv (I.operations.starAdj f) (I.operations.starAdj f₁)
        (TwoSquare.mk _ _ _ _ e.hom)).natTrans :=
  (exists_graph_projection f f₁ hf₁ hf₂).elim fun γ h => h.elim fun q h => h.elim fun γ₁ h =>
  h.elim fun γ₂ h => h.elim fun σ ⟨hc, hc₁, hc₂, hσ, hγ₂, hγ₁₂, hγ₁σ, hγ₂₁, hγ₂₂, hq₁, hq₂, hσ₂, hl⟩ => by
  let O := I.operations
  let π := pullbackSnd (toPoint X) (toPoint Y)
  let π₁ := pullbackSnd (toPoint X) (toPoint (pullbackVariety (toPoint W) (toPoint Y)))
  let r' := pullbackSnd (toPoint W) (toPoint (pullbackVariety (toPoint X) (toPoint Y)))
  let r'' := pullbackSnd (toPoint W) (toPoint X)
  let eπ := (I.exists_isIso_mate_projection_projection W X Y q hq₁ hq₂).choose
  have := (I.exists_isIso_mate_projection_projection W X Y q hq₁ hq₂).choose_spec
  let eγ : P.holPull q ⋙ P.holStar γ₁ ≅ P.holStar γ ⋙ P.holPull r'' :=
    Functor.isoWhiskerRight ((O.pullComp σ r').some ≪≫ eqToIso (congrArg P.holPull hσ₂)).symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
        (Functor.isoWhiskerRight (O.nonempty_star_iso_pull σ).some.symm _ ≪≫
          (O.starComp γ₁ σ).some ≪≫ eqToIso (congrArg P.holStar hγ₁σ)) ≪≫
      (I.nonempty_pull_star_projection γ γ₂ hγ₂₁ hγ₂₂).some
  have := (O.pushFullyFaithful_of_isClosedImmersion γ).full
  have := (O.pushFullyFaithful_of_isClosedImmersion γ).faithful
  have := (O.pushFullyFaithful_of_isClosedImmersion γ₁).full
  have := (O.pushFullyFaithful_of_isClosedImmersion γ₁).faithful
  have : IsIso (mateEquiv (O.starAdj γ) (O.starAdj γ₁) (TwoSquare.mk _ _ _ _ eγ.hom)).natTrans :=
    Adjunction.isIso_mate_of_essImage _ _ eγ fun M =>
      ⟨_, ⟨((O.baseChange r'' γ₁ γ q hl).some.app M).symm⟩⟩
  exact Adjunction.exists_isIso_mate_paste (O.starAdj π) (O.starAdj π₁) (O.starAdj γ)
    (O.starAdj γ₁) (O.starAdj f) (O.starAdj f₁)
    ((eqToIso (congrArg P.holStar hγ₂.symm)) ≪≫ (O.starComp γ π).some.symm)
    ((eqToIso (congrArg P.holStar hγ₁₂.symm)) ≪≫ (O.starComp γ₁ π₁).some.symm) eπ eγ

end HolonomicInputs

end ClassicalLanglands.ProperComparison
