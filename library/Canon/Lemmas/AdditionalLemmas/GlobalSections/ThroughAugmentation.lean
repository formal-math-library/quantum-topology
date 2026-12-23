import Canon.Lemmas.AdditionalLemmas.GlobalSections.AlgebraEdge
import Canon.Lemmas.AdditionalLemmas.GlobalSections.RegularModuleMaps
import Canon.Lemmas.AdditionalLemmas.GlobalSections.RightAdjoint
import Canon.Lemmas.AdditionalLemmas.GlobalSections.ThroughTrivial
import Canon.Lemmas.InfinityCat.CommutativeModules.Insertion
import Canon.Lemmas.InfinityCat.CommutativeModules.MembersUnique
import Canon.Lemmas.InfinityCat.UnderlyingMap
import Canon.Lemmas.InfinityCat.UnitVertexUnique

/-!
# An action through an augmentation

Let `F : C ⟶ D` be a symmetric monoidal functor with right adjoint `G`, and `P : D ⟶ C` a
retraction of it, both over pointed finite sets.  The algebra `G 𝒪` of global sections, for the unit
`𝒪` of `D`, then has an augmentation, the image under `P` of the counit at `𝒪`, and acts through it
on every object of `C`.  If the global sections of the unit, with this action, are isomorphic to
`G 𝒪` as a module over itself, then `P` is faithful on the endomorphisms of the unit.

## Main results

* `AdditionalLemmas.exists_action_through_augmentation`
-/

universe u v v' v'' u' u''

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Operators
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open SSet.Truncated (HomotopyCategory)

namespace AdditionalLemmas

/-- If a functor `Q` is faithful on the image of a left adjoint `L` and makes the counit at `y`
monic, then it is injective on the maps from the image of `L` to `y`. -/
theorem eq_of_mono_map_counit {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {E : Type u''} [Category.{v''} E] {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R) (Q : D ⥤ E)
    [(L ⋙ Q).Faithful] {x : C} {y : D} (h : Mono (Q.map (a.counit.app y))) {f g : L.obj x ⟶ y}
    (hfg : Q.map f = Q.map g) : f = g := by
  have e (f : L.obj x ⟶ y) : L.map (a.homEquiv x y f) ≫ a.counit.app y = f :=
    (a.homEquiv_counit x y _).symm.trans ((a.homEquiv x y).symm_apply_apply f)
  refine (a.homEquiv x y).injective ((L ⋙ Q).map_injective
    ((cancel_mono (Q.map (a.counit.app y))).1 ?_))
  rw [Functor.comp_map, Functor.comp_map, ← Q.map_comp, ← Q.map_comp, e, e, hfg]

/-- A functor that identifies two endomorphisms identifies their conjugates. -/
theorem map_conj_eq {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
    {x y : C} (θ : x ≅ y) {f g : x ⟶ x} (h : F.map f = F.map g) :
    F.map (θ.inv ≫ f ≫ θ.hom) = F.map (θ.inv ≫ g ≫ θ.hom) := by
  rw [F.map_comp, F.map_comp, h, ← F.map_comp, ← F.map_comp]

/-- Maps of the underlying category of a symmetric monoidal `∞`-category are determined by their
images in the total space. -/
theorem eq_of_map_underlying_ι (C : SymmetricMonoidalInfinityCategory.{u})
    {x y : (underlying C.proj : SSet.{u}) _⦋0⦌} {f g : hoObj x ⟶ hoObj y}
    (h : (mapHo (underlying C.proj).ι).map f = (mapHo (underlying C.proj).ι).map g) : f = g := by
  have : InnerFibration C.proj := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (underlying C.proj : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq f
  obtain ⟨b, rfl⟩ := TwoCells.exists_homMk_eq g
  exact homMk_fibre_eq h

/-- Maps of the underlying category with equal images under the functor that a map `P` over finite
pointed sets induces have equal images under `P`. -/
theorem map_underlying_ι_eq {C D : SymmetricMonoidalInfinityCategory.{u}} {P : D.total ⟶ C.total}
    (hP : P ≫ C.proj = D.proj) {x y : (underlying D.proj : SSet.{u}) _⦋0⦌} {f g : hoObj x ⟶ hoObj y}
    (h : (mapHo (underlyingMap P hP)).map f = (mapHo (underlyingMap P hP)).map g) :
    (mapHo P).map ((mapHo (underlying D.proj).ι).map f) =
      (mapHo P).map ((mapHo (underlying D.proj).ι).map g) := by
  have e : mapHo (underlying D.proj).ι ⋙ mapHo P = mapHo (underlyingMap P hP) ⋙
      mapHo (underlying C.proj).ι :=
    (mapHo_comp _ _).symm.trans ((congrArg mapHo (underlyingMap_ι _ _).symm).trans (mapHo_comp _ _))
  refine (Functor.congr_hom e f).trans (.trans ?_ (Functor.congr_hom e g).symm)
  exact congrArg (fun φ => eqToHom _ ≫ (mapHo (underlying C.proj).ι).map φ ≫ eqToHom _) h

/-- A map of infinity-operads followed by a symmetric monoidal functor is one. -/
theorem isOperadMap_comp {X Y Z : SSet.{u}} {p : X ⟶ NFin.{u}} {q : Y ⟶ NFin.{u}}
    {r : Z ⟶ NFin.{u}} {G : X ⟶ Y} {V : Y ⟶ Z} (hG : IsOperadMap p q G)
    (hV : IsSymMonFunctor q r V) : IsOperadMap p r (G ≫ V) :=
  ⟨by rw [Category.assoc, hV.1, hG.1], fun e he => ⟨(congrArg NFin.IsInertEdge
    (ConcreteCategory.congr_hom (NatTrans.congr_app hV.1 (op ⦋1⦌)) _)).mpr (hG.2 e he).1,
      hV.2 _ (hG.2 e he).2⟩⟩

variable {C D M : SymmetricMonoidalInfinityCategory.{u}} {F : C.total ⟶ D.total}
  {P : D.total ⟶ C.total} {V : C.total ⟶ M.total}
  (hF : IsSymMonFunctor C.proj D.proj F) (hP : P ≫ C.proj = D.proj)
  (hFP : F ≫ P = 𝟙 _) (hV : IsSymMonFunctor C.proj M.proj V)
  {G : (⟨D.total, inferInstance⟩ : QCat.{u}) ⟶ ⟨C.total, inferInstance⟩}
  {adj : InfinityCat.Adjunction (ObjectProperty.homMk F) G} (hadj : adj.IsOver C.proj D.proj)

include hF hFP hV hadj in
/-- **An action through an augmentation.**  Every object of `D` has global sections on which the
algebra `A` of global sections of the unit acts through its augmentation.  At the unit they are
isomorphic to `A` as a module over itself only if `P` is faithful on the endomorphisms. -/
theorem exists_action_through_augmentation [(mapHo V).Faithful] :
    ∃ (𝒪 : (commutativeAlgebras D.proj) _⦋0⦌) (A : (commutativeAlgebras M.proj) _⦋0⦌)
      (Φ : (underlying D.proj : SSet.{u}) ⟶ underlying (commutativeModulesOver.proj M.proj A)),
      (∀ e, IsCoCartesianEdge D.proj ((algebraSection _ 𝒪).app _ e)) ∧
      algebraSection _ 𝒪 ≫ G.hom ≫ V = algebraSection _ A ∧
      Φ ≫ moduleForget _ A ≫ (underlying M.proj).ι = (underlying D.proj).ι ≫ G.hom ≫ V ∧
      ∀ o : (underlying D.proj : SSet.{u}) _⦋0⦌, IsUnitVertex D.proj o.1 →
        Nonempty (hoObj (Φ.app _ o) ≅ hoObj (regularModule _ A)) →
          ∀ f g : hoObj o ⟶ hoObj o, (mapHo (underlyingMap P hP)).map f =
            (mapHo (underlyingMap P hP)).map g → f = g := by
  obtain ⟨s, hs, hsc⟩ := FurtherNotions.exists_coCartesianSection C
  have hΓ : IsOperadMap D.proj M.proj (G.hom ≫ V) :=
    isOperadMap_comp (isOperadMap_rightAdjoint hF hadj) hV
  obtain ⟨𝒪, h𝒪⟩ := FurtherNotions.exists_algebraSection_eq (q := D.proj) (F := s ≫ F)
    (by rw [Category.assoc, hF.1, hs]) fun e => hF.2 _ (hsc e)
  obtain ⟨T, hT⟩ := FurtherNotions.exists_algebraSection_eq (q := M.proj) (F := s ≫ V)
    (by rw [Category.assoc, hV.1, hs]) fun e => hV.2 _ (hsc e)
  have hA : IsOperadMap (𝟙 NFin.{u}) M.proj (algebraSection _ 𝒪 ≫ G.hom ≫ V) :=
    ⟨by rw [Category.assoc, hΓ.1, (isOperadMap_algebraSection _ _).1],
      fun e he => hΓ.2 _ ((isOperadMap_algebraSection _ 𝒪).2 e he)⟩
  let A := algebraOfOperadMap hA
  let H : NFin.{u} ⊗ Δ[1] ⟶ M.total := algebraSection _ 𝒪 ▷ Δ[1] ≫ adj.counit ≫ P ≫ V
  obtain ⟨ε, hε⟩ := exists_algebraEdge (A := A) (T := T) H
    (by
      rw [Category.assoc, Category.assoc, Category.assoc, hV.1, hP]
      refine (congrArg (algebraSection _ 𝒪 ▷ Δ[1] ≫ ·) hadj.2.2.2.1).trans
        ((whiskerRight_fst_assoc _ _ _).trans ?_)
      rw [(isOperadMap_algebraSection _ 𝒪).1, Category.comp_id])
    (by
      rw [ι₀_comp_assoc, reassoc_of% adj.ι₀_counit, algebraSection_algebraOfOperadMap]
      exact congrArg (fun φ => algebraSection _ 𝒪 ≫ G.hom ≫ φ) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ V) hFP).trans (Category.id_comp _))))
    (by
      rw [ι₁_comp_assoc, reassoc_of% adj.ι₁_counit, hT, h𝒪, Category.assoc, reassoc_of% hFP])
  obtain ⟨Φ, hΦ, hk⟩ := exists_modules_throughTrivial ε (by rw [hT]; exact hV.2 _ (hsc _))
    (underlyingMap (p := D.proj) (q := M.proj) (G.hom ≫ V) hΓ.1)
  refine ⟨𝒪, A, Φ, fun e => h𝒪 ▸ hF.2 _ (hsc e), (algebraSection_algebraOfOperadMap hA).symm,
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (underlying M.proj).ι) hΦ).trans
      (underlyingMap_ι _ _)), fun o ho ⟨i⟩ f g h => ?_⟩
  have hs' : (s ≫ F) ≫ D.proj = 𝟙 _ := by rw [Category.assoc, hF.1, hs]
  let o₁ : (underlying D.proj : SSet.{u}) _⦋0⦌ := ⟨(s ≫ F).app _ (NFin.pt 1),
    (vertex_mem_fibre_iff _ _ _).2 (ConcreteCategory.congr_hom (NatTrans.congr_app hs' (op ⦋0⦌)) _)⟩
  have ho₁ : IsUnitVertex D.proj o₁.1 :=
    ⟨_, ConcreteCategory.congr_hom (NatTrans.congr_app hs' (op ⦋1⦌)) _, hF.2 _ (hsc _),
      ((NFin.fold 0).map (s ≫ F)).tgt_eq⟩
  obtain ⟨θ⟩ := IsUnitVertex.nonempty_iso D.isSymmetricMonoidal ho ho₁
  obtain ⟨M', N, e, ν, he, h₁, h₂, hν⟩ := hk o₁
  have : InnerFibration M.proj := M.isSymmetricMonoidal.isCoCartesianFibration.1
  have : InnerFibration (commutativeModulesOver.proj M.proj A) :=
    commutativeModulesOver.innerFibration_proj M.proj A
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (underlying (commutativeModulesOver.proj M.proj A) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : IsIso (HomotopyCategory.homMk e.toTruncated) := (isInvertibleEdge_iff_isIso_class e).1 he
  let j : hoObj (regularModule M.proj A) ≅ hoObj M' := i.symm ≪≫ (mapHo Φ).mapIso θ ≪≫
    (asIso (HomotopyCategory.homMk e.toTruncated)).symm
  obtain ⟨e', he'⟩ := TwoCells.exists_homMk_eq j.hom
  have hm := mono_of_regularModule ((isInvertibleEdge_iff_isIso_class e').2 (he' ▸ j.isIso_hom))
    h₁ h₂ hν
  let F' : (⟨C.total, inferInstance⟩ : QCat.{u}) ⟶ ⟨D.total, inferInstance⟩ :=
    ObjectProperty.homMk F
  let c := TwoCells.componentEdge (f := G ≫ F') (g := 𝟙 _) adj.counit
    adj.ι₀_counit adj.ι₁_counit o₁.1
  have hc : (ε.map (algebraObject M)).edge = ((c.map P).map V).edge := by
    have h₁ : lift (SSet.const (NFin.pt 1)) (𝟙 Δ[1]) ≫ algebraSection _ 𝒪 ▷ Δ[1] =
        lift (SSet.const o₁.1) (𝟙 Δ[1]) := by
      rw [lift_whiskerRight, h𝒪, const_comp]
    have h₂ := congrArg (fun φ => SSet.yonedaEquiv (φ ≫ adj.counit ≫ P ≫ V)) h₁
    refine hε.trans ((congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans (h₂.trans ?_))
    exact (SSet.yonedaEquiv_comp (lift (SSet.const o₁.1) (𝟙 Δ[1]) ≫ adj.counit) (P ≫ V))
  have hm' : Mono ((mapHo P ⋙ mapHo V).map
      (adj.homotopyCategoryAdjunction.counit.app (hoObj o₁.1))) := mono_homMk_congr hc hm
  have hQ : (HoCat.functor F' ⋙ mapHo P ⋙ mapHo V).Faithful := by
    have e : mapHo F ⋙ mapHo P ⋙ mapHo V = mapHo V := by
      rw [← mapHo_comp, ← mapHo_comp, reassoc_of% hFP]
    exact Functor.Faithful.of_iso (eqToIso e.symm)
  have key : (mapHo (underlying D.proj).ι).map (θ.inv ≫ f ≫ θ.hom) =
      (mapHo (underlying D.proj).ι).map (θ.inv ≫ g ≫ θ.hom) := by
    refine eq_of_mono_map_counit adj.homotopyCategoryAdjunction (mapHo P ⋙ mapHo V)
      (x := hoObj (s.app _ (NFin.pt 1))) (y := hoObj o₁.1) hm'
      (congrArg (mapHo V).map (map_underlying_ι_eq hP ?_))
    exact map_conj_eq (mapHo (underlyingMap P hP)) θ h
  exact (cancel_mono θ.hom).1 ((cancel_epi θ.inv).1 (eq_of_map_underlying_ι D key))

end AdditionalLemmas
