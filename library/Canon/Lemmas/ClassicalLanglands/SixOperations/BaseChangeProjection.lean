import Canon.Lemmas.CategoryTheory.Adjunction.SliceMate
import Canon.Lemmas.ClassicalLanglands.SixOperations.BaseChangeClosedVariety

/-!
# Base change along a projection

For direct and extraordinary inverse images on triangulated categories over smooth varieties,
base change along a projection `W × Y → Y` follows from Kashiwara's equivalence, the detection of
zero by points and an adjunction between the extraordinary inverse image along `X × Y → Y` and the
direct image up to an automorphism. A direct image along a closed immersion commutes with any
extraordinary inverse image, as both sides live on the closed subscheme. A map is a projection
after its graph, and for two projections the mate comparing them is inverted by every slice
`{w} × Y`.

## Main results

* `ClassicalLanglands.ProperComparison.nonempty_baseChange_of_closedImmersion_left`
* `ClassicalLanglands.ProperComparison.nonempty_baseChange_of_projection`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k]

/-- There is one map to the point. -/
theorem eq_toPoint {X : SmoothVariety k} (f : X ⟶ point) : f = toPoint X :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((Category.comp_id _).symm.trans (Over.w f.hom)))

/-- Maps into a fibre product are equal if their projections are. -/
theorem pullbackVariety_hom_ext {X Y Z W : SmoothVariety k} {f : X ⟶ Z}
    [Smooth (toSchemeHom f)] {g : Y ⟶ Z} {a b : W ⟶ pullbackVariety f g}
    (h₁ : a ≫ pullbackFst f g = b ≫ pullbackFst f g)
    (h₂ : a ≫ pullbackSnd f g = b ≫ pullbackSnd f g) : a = b :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (pullback.hom_ext (congrArg toSchemeHom h₁) (congrArg toSchemeHom h₂)))

variable {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  (pull : ∀ {X Y : SmoothVariety k}, (X ⟶ Y) → (H Y ⥤ H X))
  (push : ∀ {X Y : SmoothVariety k}, (X ⟶ Y) → (H X ⥤ H Y))
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)]
  [∀ {X Y : SmoothVariety k} (f : X ⟶ Y), (pull f).CommShift ℤ]
  [∀ {X Y : SmoothVariety k} (f : X ⟶ Y), (pull f).IsTriangulated]
  (pullComp : ∀ {X Y Z : SmoothVariety k} (f : X ⟶ Y) (g : Y ⟶ Z),
    Nonempty (pull g ⋙ pull f ≅ pull (f ≫ g)))
  (closedAdj : ∀ {X Y : SmoothVariety k} (g : X ⟶ Y), IsClosedImmersion (toSchemeHom g) →
    (push g ⊣ pull g))
  (hunit : ∀ {X Y : SmoothVariety k} (g : X ⟶ Y) (hg : IsClosedImmersion (toSchemeHom g)),
    IsIso (closedAdj g hg).unit)
  (hvanish : ∀ {X Y : SmoothVariety k} (g : X ⟶ Y) (_ : IsClosedImmersion (toSchemeHom g))
    (U : Y.obj.left.Opens) (_ : (U : Set Y.obj.left) = (Set.range (toSchemeHom g))ᶜ) (M : H X),
    IsZero ((pull (openInclusion Y U)).obj ((push g).obj M)))
  (hker : ∀ {X Y : SmoothVariety k} (g : X ⟶ Y) (_ : IsClosedImmersion (toSchemeHom g))
    (U : Y.obj.left.Opens) (_ : (U : Set Y.obj.left) = (Set.range (toSchemeHom g))ᶜ) (M : H Y),
    IsZero ((pull (openInclusion Y U)).obj M) → (push g).essImage M)

include pullComp closedAdj hunit hvanish hker

/-- Base change of the direct image along a closed immersion, along any map. -/
theorem nonempty_baseChange_of_closedImmersion_left {X Y W V : SmoothVariety k} (g' : V ⟶ X)
    (f' : V ⟶ W) (f : X ⟶ Y) (g : W ⟶ Y) [hf : IsClosedImmersion (toSchemeHom f)]
    (h : IsPullback (toSchemeHom g') (toSchemeHom f') (toSchemeHom f) (toSchemeHom g)) :
    Nonempty (push f ⋙ pull g ≅ pull g' ⋙ push f') := by
  have hf' : IsClosedImmersion (toSchemeHom f') := MorphismProperty.of_isPullback h hf
  let U : Y.obj.left.Opens :=
    ⟨(Set.range (toSchemeHom f))ᶜ, (toSchemeHom f).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hU' : ((toSchemeHom g ⁻¹ᵁ U : W.obj.left.Opens) : Set W.obj.left) =
      (Set.range (toSchemeHom f'))ᶜ := by
    rw [← h.flip.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp,
      Function.Surjective.range_comp (f := ⇑h.flip.isoPullback.hom)
        h.flip.isoPullback.hom.homeomorph.surjective, Scheme.Pullback.range_fst]
    rfl
  let adj := closedAdj f hf
  let adj' := closedAdj f' hf'
  have := hunit f hf
  have := hunit f' hf'
  have := adj'.fullyFaithfulLOfIsIsoUnit.full
  have := adj'.fullyFaithfulLOfIsIsoUnit.faithful
  have : ∀ M, IsIso (adj'.counit.app ((pull g).obj ((push f).obj M))) := fun M => by
    refine adj'.isIso_counit_app_iff_mem_essImage.2 (hker f' hf' _ hU' _ ?_)
    refine ((pull (restrictHom g U _ le_rfl)).map_isZero (hvanish f hf U rfl M)).of_iso ?_
    exact ((pullComp (openInclusion W _) g).some ≪≫
      eqToIso (congrArg pull (restrictHom_comp g U _ le_rfl).symm) ≪≫
      (pullComp (restrictHom g U _ le_rfl) (openInclusion Y U)).some.symm).app ((push f).obj M)
  let e : (push f ⋙ pull g) ⋙ pull f' ⋙ push f' ≅ push f ⋙ pull g :=
    NatIso.ofComponents (fun M => asIso (adj'.counit.app ((pull g).obj ((push f).obj M))))
      fun {M N} φ => adj'.counit.naturality _
  have hw : f' ≫ g = g' ≫ f :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.w.symm)
  let e' : push f ⋙ pull g ⋙ pull f' ≅ pull g' :=
    Functor.isoWhiskerLeft (push f) ((pullComp f' g).some ≪≫ eqToIso (congrArg pull hw) ≪≫
      (pullComp g' f).some.symm) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (asIso adj.unit).symm _ ≪≫ Functor.leftUnitor _
  exact ⟨e.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫ e') (push f')⟩

variable
  (pullId : ∀ X : SmoothVariety k, Nonempty (pull (𝟙 X) ≅ 𝟭 (H X)))
  (hpoint : ∀ {X : SmoothVariety k} (M : H X),
    (∀ x : point ⟶ X, IsZero ((pull x).obj M)) → IsZero M)
  (twist : ∀ X Y : SmoothVariety k,
    H (pullbackVariety (toPoint X) (toPoint Y)) ⥤ H (pullbackVariety (toPoint X) (toPoint Y)))
  (htwist : ∀ X Y, (twist X Y).IsEquivalence)
  (projectionAdj : ∀ X Y : SmoothVariety k,
    pull (pullbackSnd (toPoint X) (toPoint Y)) ⊣
      twist X Y ⋙ push (pullbackSnd (toPoint X) (toPoint Y)))
  (twistComm : ∀ (X Y Y' : SmoothVariety k) (h : Y' ⟶ Y)
    (q : pullbackVariety (toPoint X) (toPoint Y') ⟶ pullbackVariety (toPoint X) (toPoint Y)),
    q ≫ pullbackFst _ _ = pullbackFst _ _ → q ≫ pullbackSnd _ _ = pullbackSnd _ _ ≫ h →
      Nonempty (twist X Y ⋙ pull q ≅ pull q ⋙ twist X Y'))

include pullId hpoint projectionAdj in
/-- The mate of any comparison of inverse images along two projections is invertible: every slice
`{w} × Y` inverts it. -/
theorem isIso_mate_projection_projection (W X Y : SmoothVariety k)
    (q : pullbackVariety (toPoint X) (toPoint (pullbackVariety (toPoint W) (toPoint Y))) ⟶
      pullbackVariety (toPoint X) (toPoint Y))
    (hq₁ : q ≫ pullbackFst _ _ = pullbackFst _ _)
    (hq₂ : q ≫ pullbackSnd _ _ = pullbackSnd _ _ ≫ pullbackSnd (toPoint W) (toPoint Y))
    (e : pull (pullbackSnd (toPoint W) (toPoint Y)) ⋙
        pull (pullbackSnd (toPoint X) (toPoint (pullbackVariety (toPoint W) (toPoint Y)))) ≅
      pull (pullbackSnd (toPoint X) (toPoint Y)) ⋙ pull q) :
    IsIso (mateEquiv (projectionAdj X Y) (projectionAdj X (pullbackVariety (toPoint W) (toPoint Y)))
      (TwoSquare.mk _ _ _ _ e.hom)).natTrans := by
  let P := pullbackVariety (toPoint W) (toPoint Y)
  let p := pullbackSnd (toPoint X) (toPoint Y)
  let p' := pullbackSnd (toPoint X) (toPoint P)
  let r := pullbackSnd (toPoint W) (toPoint Y)
  let φ := (mateEquiv (projectionAdj X Y) (projectionAdj X P)
    (TwoSquare.mk _ _ _ _ e.hom)).natTrans
  suffices ∀ M, IsIso (φ.app M) from NatIso.isIso_of_isIso_app φ
  intro M
  obtain ⟨C, a, b, hT⟩ := distinguished_cocone_triangle (φ.app M)
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (hpoint C fun x => ?_)
  -- the slice through the point `x`
  obtain ⟨s, hs₁, hs₂⟩ := exists_lift (toPoint W) (toPoint Y)
    (toPoint Y ≫ x ≫ pullbackFst _ _) (𝟙 Y)
    ((eq_toPoint _).trans (eq_toPoint _).symm)
  have hs := isClosedImmersion_of_comp_eq_id hs₂
  obtain ⟨s', hs'₁, hs'₂⟩ := exists_lift (toPoint X) (toPoint P) (pullbackFst _ _) (p ≫ s)
    ((eq_toPoint _).trans (eq_toPoint _).symm)
  have hs'q : s' ≫ q = 𝟙 _ := pullbackVariety_hom_ext
    (by rw [Category.assoc, hq₁, hs'₁, Category.id_comp])
    (by rw [Category.assoc, hq₂, ← Category.assoc, hs'₂, Category.assoc, hs₂, Category.comp_id,
      Category.id_comp])
  have hs' := isClosedImmersion_of_comp_eq_id hs'q
  have hx : (x ≫ r) ≫ s = x := pullbackVariety_hom_ext
    (by rw [Category.assoc, hs₁, ← Category.assoc, eq_toPoint ((x ≫ r) ≫ toPoint Y),
      ← eq_toPoint (𝟙 point), Category.id_comp])
    (by rw [Category.assoc, hs₂, Category.comp_id])
  have hsq : IsPullback (toSchemeHom p) (toSchemeHom s') (toSchemeHom s) (toSchemeHom p') := by
    refine IsPullback.of_bot ?_ (congrArg toSchemeHom hs'₂).symm
      (isPullback_pullbackVariety (toPoint X) (toPoint P)).flip
    rw [show toSchemeHom s' ≫ toSchemeHom (pullbackFst (toPoint X) (toPoint P)) =
        toSchemeHom (pullbackFst (toPoint X) (toPoint Y)) from congrArg toSchemeHom hs'₁,
      show toSchemeHom s ≫ toSchemeHom (toPoint P) = toSchemeHom (toPoint Y) from
        congrArg toSchemeHom (eq_toPoint (s ≫ toPoint P))]
    exact (isPullback_pullbackVariety (toPoint X) (toPoint Y)).flip
  obtain ⟨ec⟩ := nonempty_baseChange_of_closedImmersion_left pull push pullComp closedAdj
    hunit hvanish hker p s' s p' (hf := hs) hsq
  have := hunit s hs
  have := hunit s' hs'
  have : IsIso ((pull s).map (φ.app M)) :=
    Adjunction.isIso_map_mate_app (projectionAdj X Y) (projectionAdj X P) e
      ((pullComp s r).some ≪≫ eqToIso (congrArg pull hs₂) ≪≫ (pullId Y).some)
      ((pullComp s' q).some ≪≫ eqToIso (congrArg pull hs'q) ≪≫ (pullId _).some)
      (closedAdj s hs) (closedAdj s' hs')
      ((pullComp p s).some ≪≫ eqToIso (congrArg pull hs'₂.symm) ≪≫ (pullComp s' p').some.symm)
      (fun A => ⟨_, ⟨(ec.app A).symm⟩⟩) M
  have hC : IsZero ((pull s).obj C) :=
    Triangle.isZero₃_of_isIso₁ _ ((pull s).map_distinguished _ hT) this
  exact ((pull (x ≫ r)).map_isZero hC).of_iso
    (((pullComp (x ≫ r) s).some ≪≫ eqToIso (congrArg pull hx)).app C).symm

include pullId hpoint htwist projectionAdj twistComm

/-- Base change of the direct image along a projection, along a projection. -/
theorem nonempty_baseChange_projection_projection (W X Y : SmoothVariety k)
    (q : pullbackVariety (toPoint X) (toPoint (pullbackVariety (toPoint W) (toPoint Y))) ⟶
      pullbackVariety (toPoint X) (toPoint Y))
    (hq₁ : q ≫ pullbackFst _ _ = pullbackFst _ _)
    (hq₂ : q ≫ pullbackSnd _ _ = pullbackSnd _ _ ≫ pullbackSnd (toPoint W) (toPoint Y)) :
    Nonempty (push (pullbackSnd (toPoint X) (toPoint Y)) ⋙
        pull (pullbackSnd (toPoint W) (toPoint Y)) ≅
      pull q ⋙
        push (pullbackSnd (toPoint X) (toPoint (pullbackVariety (toPoint W) (toPoint Y))))) := by
  let P := pullbackVariety (toPoint W) (toPoint Y)
  let p := pullbackSnd (toPoint X) (toPoint Y)
  let p' := pullbackSnd (toPoint X) (toPoint P)
  let r := pullbackSnd (toPoint W) (toPoint Y)
  let e : pull r ⋙ pull p' ≅ pull p ⋙ pull q :=
    (pullComp p' r).some ≪≫ eqToIso (congrArg pull hq₂.symm) ≪≫ (pullComp q p).some.symm
  let φ := (mateEquiv (projectionAdj X Y) (projectionAdj X P)
    (TwoSquare.mk _ _ _ _ e.hom)).natTrans
  have : IsIso φ := isIso_mate_projection_projection pull push pullComp closedAdj hunit hvanish
    hker pullId hpoint twist projectionAdj W X Y q hq₁ hq₂ e
  obtain ⟨et⟩ := twistComm X Y P r q hq₁ hq₂
  have := htwist X Y
  let e₁ : twist X Y ⋙ push p ⋙ pull r ≅ twist X Y ⋙ pull q ⋙ push p' :=
    (Functor.associator _ _ _).symm ≪≫ asIso φ ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight et.symm (push p') ≪≫ Functor.associator _ _ _
  exact ⟨(Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (twist X Y).asEquivalence.counitIso.symm _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e₁ ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (twist X Y).asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _⟩

/-- **Base change along a projection.** -/
theorem nonempty_baseChange_of_projection
    (pushComp : ∀ {X Y Z : SmoothVariety k} (f : X ⟶ Y) (g : Y ⟶ Z),
      Nonempty (push f ⋙ push g ≅ push (f ≫ g)))
    {X Y W V : SmoothVariety k} (f : X ⟶ Y) (q' : V ⟶ X)
    (f' : V ⟶ pullbackVariety (toPoint W) (toPoint Y))
    (h : IsPullback (toSchemeHom q') (toSchemeHom f') (toSchemeHom f)
      (toSchemeHom (pullbackSnd (toPoint W) (toPoint Y)))) :
    Nonempty (push f ⋙ pull (pullbackSnd (toPoint W) (toPoint Y)) ≅ pull q' ⋙ push f') := by
  let P := pullbackVariety (toPoint W) (toPoint Y)
  let p := pullbackSnd (toPoint X) (toPoint Y)
  let p' := pullbackSnd (toPoint X) (toPoint P)
  let r := pullbackSnd (toPoint W) (toPoint Y)
  obtain ⟨γ, hγ₁, hγ₂⟩ := exists_lift (toPoint X) (toPoint Y) (𝟙 X) f
    ((eq_toPoint _).trans (eq_toPoint _).symm)
  have hγ := isClosedImmersion_of_comp_eq_id hγ₁
  obtain ⟨q, hq₁, hq₂⟩ := exists_lift (toPoint X) (toPoint Y) (pullbackFst (toPoint X) (toPoint P))
    (p' ≫ r) ((eq_toPoint _).trans (eq_toPoint _).symm)
  obtain ⟨γ', hγ'₁, hγ'₂⟩ := exists_lift (toPoint X) (toPoint P) q' f'
    ((eq_toPoint _).trans (eq_toPoint _).symm)
  have hq : IsPullback (toSchemeHom q) (toSchemeHom p') (toSchemeHom p) (toSchemeHom r) := by
    refine IsPullback.of_right ?_ (congrArg toSchemeHom hq₂)
      (isPullback_pullbackVariety (toPoint X) (toPoint Y))
    rw [show toSchemeHom q ≫ toSchemeHom (pullbackFst (toPoint X) (toPoint Y)) =
        toSchemeHom (pullbackFst (toPoint X) (toPoint P)) from congrArg toSchemeHom hq₁,
      show toSchemeHom r ≫ toSchemeHom (toPoint Y) = toSchemeHom (toPoint P) from
        congrArg toSchemeHom (eq_toPoint (r ≫ toPoint Y))]
    exact isPullback_pullbackVariety _ _
  have hw : γ' ≫ q = q' ≫ γ := pullbackVariety_hom_ext
    (by rw [Category.assoc, hq₁, hγ'₁, Category.assoc, hγ₁, Category.comp_id])
    (by rw [Category.assoc, hq₂, ← Category.assoc, hγ'₂, Category.assoc, hγ₂]
        exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.w.symm))
  have hl : IsPullback (toSchemeHom q') (toSchemeHom γ') (toSchemeHom γ) (toSchemeHom q) := by
    refine IsPullback.of_bot ?_ (congrArg toSchemeHom hw).symm hq
    rw [show toSchemeHom γ' ≫ toSchemeHom p' = toSchemeHom f' from congrArg toSchemeHom hγ'₂,
      show toSchemeHom γ ≫ toSchemeHom p = toSchemeHom f from congrArg toSchemeHom hγ₂]
    exact h
  obtain ⟨e₁⟩ := nonempty_baseChange_of_closedImmersion_left pull push pullComp closedAdj hunit
    hvanish hker q' γ' γ q (hf := hγ) hl
  obtain ⟨e₂⟩ := nonempty_baseChange_projection_projection pull push pullComp closedAdj hunit
    hvanish hker pullId hpoint twist htwist projectionAdj twistComm W X Y q hq₁ hq₂
  exact ⟨Functor.isoWhiskerRight ((pushComp γ p).some ≪≫ eqToIso (congrArg push hγ₂)).symm _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e₂ ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₁ _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((pushComp γ' p').some ≪≫ eqToIso (congrArg push hγ'₂))⟩

end ClassicalLanglands.ProperComparison
