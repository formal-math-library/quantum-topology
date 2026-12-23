import Canon.DerivedGeometry.ClassicalPoints
import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.SectionDescent
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.LocalOverBaseIso
import Canon.Lemmas.InfinityCat.NerveAsSmall

/-!
# Values of a stack on diagrams of ordinary algebras

Let a map from the points of a prestack in groupoids to a prestack over animated algebras be a weak
equivalence on the fibres over each ordinary algebra.  Then the maps from a diagram of ordinary
algebras into it are the nerve of the category of sections of the points along the diagram.

## Main definitions

* `DerivedGeometry.DiagramValues.toMapOver`: the map of the sections.
* `DerivedGeometry.DiagramValues.curried`: the family of sections of a functor of two variables.

## Main results

* `DerivedGeometry.DiagramValues.isWeakEquivalence_toMapOver`
* `DerivedGeometry.DiagramValues.isEquivalence_curried`
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat DerivedGeometry.ClassicalPrestack

noncomputable section

namespace DerivedGeometry.DiagramValues

variable {k : Type u} [CommRing k] {T : ClassicalPrestack k} {K : Type (u + 1)} [Category.{u} K]

/-- A diagram of algebras, between small categories. -/
abbrev smallValues (D : K ⥤ CommAlgCat.{u} k) :
    AsSmall.{u + 1} K ⥤ AsSmall.{u + 1} (CommAlgCat.{u} k) :=
  AsSmall.down ⋙ D ⋙ AsSmall.up

variable (T) in
/-- The sections of the points along a diagram of algebras. -/
abbrev Sections (D : K ⥤ CommAlgCat.{u} k) : Type (u + 1) :=
  SectionCat T.smallProjection (smallValues D)

variable (D : K ⥤ CommAlgCat.{u} k)

variable (T) in
/-- The points of the sections. -/
def evaluation : nerve K ⊗ nerve (Sections T D) ⟶ T.points :=
  (nerveToAsSmall K ▷ _) ≫ (nerveProdIso (AsSmall.{u + 1} K) (Sections T D)).inv ≫
    nerveMap (SectionCat.evalFunctor T.smallProjection (smallValues D)) ≫
      nerveOfAsSmall T.obj

/-- They lie over the diagram. -/
theorem evaluation_projection :
    evaluation T D ≫ T.pointsProjection = fst _ _ ≫ nerveMap D := by
  have h := congrArg (fun G ↦ (nerveToAsSmall K ▷ nerve (Sections T D)) ≫
    (nerveProdIso (AsSmall.{u + 1} K) (Sections T D)).inv ≫ nerveMap G ≫
      nerveOfAsSmall (CommAlgCat.{u} k))
    (SectionCat.evalFunctor_comp T.smallProjection (smallValues D))
  exact Eq.trans rfl (h.trans rfl)

variable {Z : Prestack k} (ψ : T.animatedPoints ⟶ Z.obj)

/-- The points of the sections, as points of the prestack, lie over the diagram. -/
theorem evaluation_comp_hom :
    (evaluation T D ≫ ψ.left) ≫ Z.obj.hom =
      fst _ _ ≫ nerveMap D ≫ animatedAlgebras.ofAlgebraFunctor k := by
  refine (Category.assoc _ _ _).trans ((congrArg (evaluation T D ≫ ·) (Over.w ψ)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k) (evaluation_projection D)).trans
      (Category.assoc _ _ _))

/-- **Maps into the points are maps into the prestack**, over any diagram of ordinary algebras,
when the map from the points is a weak equivalence on the fibres over ordinary algebras. -/
theorem isWeakEquivalence_curry_ev_comp
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map T.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm A))
        Z.obj.hom (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    {M : SSet.{u + 1}} (g : M ⟶ nerve (CommAlgCat.{u} k))
    (h : (mapOver.ev g T.pointsProjection ≫ ψ.left) ≫ Z.obj.hom =
      fst _ _ ≫ g ≫ animatedAlgebras.ofAlgebraFunctor k) :
    HigherCat.IsWeakEquivalence (mapOver.curry (g ≫ animatedAlgebras.ofAlgebraFunctor k) Z.obj.hom
      (mapOver.ev g T.pointsProjection ≫ ψ.left) h) := by
  have sq := IsPullback.of_hasPullback Z.obj.hom (animatedAlgebras.ofAlgebraFunctor k)
  let ψ₀ : T.points ⟶ pullback Z.obj.hom (animatedAlgebras.ofAlgebraFunctor k) :=
    pullback.lift ψ.left T.pointsProjection (Over.w ψ)
  have hψ₀ : ψ₀ ≫ pullback.snd Z.obj.hom (animatedAlgebras.ofAlgebraFunctor k) =
      T.pointsProjection :=
    pullback.lift_snd _ _ _
  have hψ₁ : ψ₀ ≫ pullback.fst Z.obj.hom (animatedAlgebras.ofAlgebraFunctor k) = ψ.left :=
    pullback.lift_fst _ _ _
  have h₃ : HigherCat.IsWeakEquivalence (mapOver.postcomp g ψ₀ hψ₀) := by
    refine mapOver.isWeakEquivalence_postcomp_of_fibrewise _
      T.leftFibrations_pointsProjection
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq Z.property) _ hψ₀
      fun v ↦ ?_
    obtain ⟨A, hA⟩ := nerveEquiv.symm.surjective (g.app _ v)
    rw [← hA]
    let e : pullback (pullback.snd Z.obj.hom (animatedAlgebras.ofAlgebraFunctor k))
          (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) ≅
        pullback Z.obj.hom (SSet.const (X := Δ[0])
          ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A))) :=
      pullbackLeftPullbackSndIso Z.obj.hom (animatedAlgebras.ofAlgebraFunctor k) _ ≪≫
        pullback.congrHom rfl (SSet.const_comp _ _)
    refine HigherCat.IsWeakEquivalence.of_comp_right
      (HigherCat.isWeakEquivalence_of_isIso e.hom) ?_
    convert hψ A using 1
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [e, hψ₁, Iso.trans_hom, pullback.congrHom_hom, pullback.map, Category.assoc,
      pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id,
      pullbackLeftPullbackSndIso_hom_fst]
  have key : mapOver.curry (g ≫ animatedAlgebras.ofAlgebraFunctor k) Z.obj.hom
      (mapOver.ev g T.pointsProjection ≫ ψ.left) h =
      mapOver.postcomp g ψ₀ hψ₀ ≫ (mapOverIsoOfIsPullback sq g).hom := by
    apply mapOver.hom_ext
    rw [mapOver.whiskerLeft_curry_ev]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOverIsoOfIsPullback,
      mapOver.whiskerLeft_curry_ev]
    rw [reassoc_of% (mapOver.whiskerLeft_postcomp_ev g ψ₀ hψ₀), hψ₁]
  rw [key]
  exact h₃.comp (HigherCat.isWeakEquivalence_of_isIso _)

/-- **Sections of the points as maps into the prestack.** -/
def toMapOver :
    nerve (Sections T D) ⟶
      mapOver (nerveMap D ≫ animatedAlgebras.ofAlgebraFunctor k) Z.obj.hom :=
  mapOver.curry _ _ _ (evaluation_comp_hom D ψ)

/-- The map of the sections is their points. -/
theorem whiskerLeft_toMapOver_ev :
    (nerve K ◁ toMapOver D ψ) ≫
        mapOver.ev (nerveMap D ≫ animatedAlgebras.ofAlgebraFunctor k) Z.obj.hom =
      evaluation T D ≫ ψ.left :=
  mapOver.whiskerLeft_curry_ev _ _ _ _

/-- **Maps into the prestack are sections of the points**, when the map from the points is a weak
equivalence on the fibres over ordinary algebras. -/
theorem isWeakEquivalence_toMapOver
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map T.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm A))
        Z.obj.hom (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm))) :
    HigherCat.IsWeakEquivalence (toMapOver D ψ) := by
  let πS := nerveMap T.smallProjection
  let up := nerveToAsSmall K
  let down := nerveOfAsSmall K
  let α := nerveToAsSmall (CommAlgCat.{u} k)
  let i : T.points ≅ nerve (AsSmall.{u + 1} T.obj) :=
    ⟨nerveToAsSmall _, nerveOfAsSmall _, rfl, rfl⟩
  have hup : up ≫ nerveMap (smallValues D) = nerveMap D ≫ α := rfl
  have hdown : down ≫ nerveMap D ≫ α = nerveMap (smallValues D) := rfl
  have hiso : IsIso (mapOver.precomp up hup πS) := by
    refine ⟨mapOver.precomp down hdown πS, ?_, ?_⟩ <;>
      refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext ?_
    · change (down ▷ _) ≫ (up ▷ _) ≫ h.1 = h.1
      rw [← comp_whiskerRight_assoc, show down ≫ up = 𝟙 _ from rfl, id_whiskerRight,
        Category.id_comp]
    · change (up ▷ _) ≫ (down ▷ _) ≫ h.1 = h.1
      rw [← comp_whiskerRight_assoc, show up ≫ down = 𝟙 _ from rfl, id_whiskerRight,
        Category.id_comp]
  let β := mapOver.baseIso (nerveMap D) (q := T.pointsProjection) (q' := πS) α i rfl
  have hev : (nerve K ◁ β.inv) ≫ mapOver.ev (nerveMap D) T.pointsProjection =
      mapOver.ev (nerveMap D ≫ α) πS ≫ i.inv := rfl
  have key₀ : (nerve K ◁ sectionsToMapOver T.smallProjection (smallValues D)) ≫
      (nerve K ◁ mapOver.precomp up hup πS) ≫ (nerve K ◁ β.inv) ≫
        mapOver.ev (nerveMap D) T.pointsProjection = evaluation T D := by
    rw [hev, reassoc_of% (mapOver.whiskerLeft_precomp_ev up hup πS), whisker_exchange_assoc,
      sectionsToMapOver, reassoc_of% (mapOver.whiskerLeft_curry_ev)]
    simp only [evaluation, Category.assoc]
    rfl
  have hw : (mapOver.ev (nerveMap D) T.pointsProjection ≫ ψ.left) ≫ Z.obj.hom =
      fst _ _ ≫ nerveMap D ≫ animatedAlgebras.ofAlgebraFunctor k :=
    (Category.assoc _ _ _).trans ((congrArg (mapOver.ev _ _ ≫ ·) (Over.w ψ)).trans
      ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k) (mapOver.ev_comp _ _)).trans
        (Category.assoc _ _ _))))
  have key : toMapOver D ψ =
      sectionsToMapOver T.smallProjection (smallValues D) ≫
        mapOver.precomp up hup πS ≫ β.inv ≫ mapOver.curry _ Z.obj.hom
          (mapOver.ev (nerveMap D) T.pointsProjection ≫ ψ.left) hw := by
    apply mapOver.hom_ext
    rw [whiskerLeft_toMapOver_ev]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev]
    exact (congrArg (· ≫ ψ.left) key₀).symm.trans
      ((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
        (congrArg _ (Category.assoc _ _ _)))))
  rw [key]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp ((HigherCat.isWeakEquivalence_of_isIso _).comp
    ((HigherCat.isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_curry_ev_comp ψ hψ _ hw)))

section Curried

variable {K C : Type (u + 1)} [Category.{u} K] [Category.{u} C] {D : K ⥤ CommAlgCat.{u} k}
  {G : K × C ⥤ T.obj} (hG : G ⋙ T.p = CategoryTheory.Prod.fst K C ⋙ D)

/-- The functor in the second variable. -/
abbrev slices (G : K × C ⥤ T.obj) : C ⥤ K ⥤ T.obj :=
  Functor.curry.obj (CategoryTheory.Prod.swap C K ⋙ G)

include hG in
/-- Its values lie over the diagram. -/
theorem slices_obj_forget (c : C) :
    (slices G).obj c ⋙ T.p = D :=
  CategoryTheory.Functor.ext (fun z ↦ Functor.congr_obj hG (z, c)) fun z w f ↦
    Functor.congr_hom hG ((f, 𝟙 c) : (z, c) ⟶ (w, c))

/-- **The family of sections of a functor of two variables.** -/
def curried : AsSmall.{u + 1} C ⥤ Sections T D where
  obj c := ⟨downSmall.{u} ⋙ (slices G).obj (downSmall.{u}.obj c) ⋙ upSmall.{u},
    congrArg (fun T : K ⥤ CommAlgCat.{u} k ↦ downSmall.{u} ⋙ T ⋙ upSmall.{u})
      (slices_obj_forget hG (downSmall.{u}.obj c))⟩
  map g :=
    ⟨Functor.whiskerLeft downSmall.{u}
        (Functor.whiskerRight ((slices G).map (downSmall.{u}.map g)) upSmall.{u}), fun z ↦ by
      refine (congrArg upSmall.{u}.map (Functor.congr_hom hG
        ((𝟙 (downSmall.{u}.obj z), downSmall.{u}.map g) :
          (downSmall.{u}.obj z, _) ⟶ (downSmall.{u}.obj z, _)))).trans ?_
      simp [eqToHom_map]
      rfl⟩
  map_id c := SectionCat.Hom.ext (NatTrans.ext (funext fun z ↦ by
    refine (congrArg upSmall.{u}.map (congr_app ((congrArg (slices G).map
      (downSmall.{u}.map_id c)).trans ((slices G).map_id _)) (downSmall.{u}.obj z))).trans ?_
    exact upSmall.{u}.map_id _))
  map_comp g g' := SectionCat.Hom.ext (NatTrans.ext (funext fun z ↦ by
    refine (congrArg upSmall.{u}.map (congr_app ((congrArg (slices G).map
      (downSmall.{u}.map_comp g g')).trans ((slices G).map_comp _ _)) (downSmall.{u}.obj z))).trans
        ?_
    exact upSmall.{u}.map_comp _ _))

/-- The adjunct of the family is the functor. -/
theorem whiskerLeft_curried_evaluation :
    (nerveProdIso K C).hom ≫ (nerve K ◁ (nerveToAsSmall C ≫ nerveMap (curried hG))) ≫
        evaluation T D = nerveMap G := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  refine CategoryTheory.Functor.ext (fun i ↦ rfl) fun i j f ↦ ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change G.map (((s.map f).1, 𝟙 (s.obj i).2) : s.obj i ⟶ ((s.obj j).1, (s.obj i).2)) ≫
      G.map ((𝟙 (s.obj j).1, (s.map f).2) : ((s.obj j).1, (s.obj i).2) ⟶ s.obj j) = G.map (s.map f)
  exact (G.map_comp _ _).symm.trans (congrArg G.map (Prod.ext (Category.comp_id _)
    (Category.id_comp _)))

/-- **A family of sections is an equivalence** if it is fully faithful and essentially surjective
among the functors of points over the diagram. -/
theorem isEquivalence_curried
    (hfaith : ∀ {c c' : C} (g g' : c ⟶ c'),
      (∀ z, ((slices G).map g).app z = ((slices G).map g').app z) → g = g')
    (hfull : ∀ {c c' : C} (θ : (slices G).obj c ⟶ (slices G).obj c'),
      (∀ z, (T.p).map (θ.app z) =
        eqToHom ((Functor.congr_obj (slices_obj_forget hG c) z).trans
          (Functor.congr_obj (slices_obj_forget hG c') z).symm)) →
      ∃ g, (slices G).map g = θ)
    (hess : ∀ (S : K ⥤ T.obj) (hS : S ⋙ T.p = D),
      ∃ (c : C) (η : (slices G).obj c ≅ S), ∀ z,
        (T.p).map (η.hom.app z) =
        eqToHom ((Functor.congr_obj (slices_obj_forget hG c) z).trans
          (Functor.congr_obj hS z).symm)) :
    (curried hG).IsEquivalence where
  faithful := ⟨fun {c c'} g g' h => by
    refine ULift.ext g g' (hfaith _ _ fun z => ?_)
    exact congrArg (fun m => downSmall.{u}.map (m.app.app (upSmall.{u}.obj z))) h⟩
  full := ⟨fun {c c'} h => by
    let θ : (slices G).obj (downSmall.{u}.obj c) ⟶ (slices G).obj (downSmall.{u}.obj c') :=
      { app := fun z => downSmall.{u}.map (h.app.app (upSmall.{u}.obj z))
        naturality := fun z w f =>
          congrArg downSmall.{u}.map (h.app.naturality (upSmall.{u}.map f)) }
    obtain ⟨g, hg⟩ := hfull θ fun z =>
      (congrArg downSmall.{u}.map (h.w (upSmall.{u}.obj z))).trans (eqToHom_map _ _)
    refine ⟨upSmall.{u}.map g, SectionCat.Hom.ext (NatTrans.ext (funext fun z => ?_))⟩
    exact congrArg upSmall.{u}.map (congr_app hg (downSmall.{u}.obj z))⟩
  essSurj := ⟨fun s => by
    obtain ⟨c, η, hη⟩ := hess (upSmall.{u} ⋙ s.toFunctor ⋙ downSmall.{u})
      (congrArg (fun T => upSmall.{u} ⋙ T ⋙ downSmall.{u}) s.comp_eq)
    let α := Functor.whiskerLeft downSmall.{u} (Functor.whiskerRight η.hom upSmall.{u})
    let β := Functor.whiskerLeft downSmall.{u} (Functor.whiskerRight η.inv upSmall.{u})
    have hη' : ∀ z, (T.p).map (η.inv.app z) =
        eqToHom (((Functor.congr_obj (slices_obj_forget hG c) z).trans (Functor.congr_obj
          (congrArg (fun T => upSmall.{u} ⋙ T ⋙ downSmall.{u}) s.comp_eq) z).symm).symm) :=
      fun z =>
        have h : (T.p).mapIso (η.app z) =
            eqToIso ((Functor.congr_obj (slices_obj_forget hG c) z).trans (Functor.congr_obj
              (congrArg (fun T => upSmall.{u} ⋙ T ⋙ downSmall.{u}) s.comp_eq) z).symm) :=
          Iso.ext (hη z)
        congrArg Iso.inv h
    refine ⟨upSmall.{u}.obj c,
      ⟨{ hom := ⟨α, fun z => ?_⟩
         inv := ⟨β, fun z => ?_⟩
         hom_inv_id := SectionCat.Hom.ext (NatTrans.ext (funext fun z =>
           congrArg upSmall.{u}.map (η.hom_inv_id_app (downSmall.{u}.obj z))))
         inv_hom_id := SectionCat.Hom.ext (NatTrans.ext (funext fun z =>
           congrArg upSmall.{u}.map (η.inv_hom_id_app (downSmall.{u}.obj z)))) }⟩⟩
    · exact (congrArg upSmall.{u}.map (hη _)).trans (eqToHom_map _ _)
    · exact (congrArg upSmall.{u}.map (hη' _)).trans (eqToHom_map _ _)⟩

end Curried

end DerivedGeometry.DiagramValues

end
