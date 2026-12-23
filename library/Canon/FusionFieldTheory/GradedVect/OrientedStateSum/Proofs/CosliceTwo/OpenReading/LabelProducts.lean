/-
Homotopy fibre products of families over labels: their maps, extensions and moves along paths.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LabelFamilies
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PathProducts

/-!
# Homotopy fibre products of families

The maps, the extensions with a prescribed second part, the resolved cells and the moves of
images along paths of homotopy fibre products are natural in the label.  When one label has maps
to all others, uniquely, a family constant in the label is mapped by its value there alone; when
one has maps from all others, uniquely, it is fibrant with that value.

## Main definitions and results

* `FusionFieldTheory.hoFamilyMap`, `resolvedFamily`, `movedFamily`: the constructions.
* `FusionFieldTheory.IsFibrantFamily.exists_imageExtension`: **extensions with prescribed image.**
* `FusionFieldTheory.sameFamily_of_initial`: **maps out of constant families are rigid.**
* `FusionFieldTheory.isFibrantFamily_const`: constant families are fibrant.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (lift fst snd)

noncomputable section

namespace FusionFieldTheory

variable {J K : Type} [SmallCategory J] [SmallCategory K]
  {A B F G H F' G' H' F'' G'' H'' : J ⥤ K ⥤ SSet.{0}} {f : F ⟶ H} {g : G ⟶ H} {f' : F' ⟶ H'}
  {g' : G' ⟶ H'} {f'' : F'' ⟶ H''} {g'' : G'' ⟶ H''}

section HoPullback

variable (f g) in
/-- The second part of a homotopy fibre product of families. -/
def hoFamilySnd : hoFamily f g ⟶ G where
  app _ := HigherCat.hoPullbackFunctor.snd _ _
  naturality _ _ u := NatTrans.ext (funext fun k ↦
    (HigherCat.hoPullbackFunctor.snd (valuesAt f k) (valuesAt g k)).naturality u)

/-- The map of homotopy fibre products of a square of maps of families. -/
def hoFamilyMap (a : F ⟶ F') (b : G ⟶ G') (c : H ⟶ H') (h : f ≫ c = a ≫ f')
    (h' : g ≫ c = b ≫ g') : hoFamily f g ⟶ hoFamily f' g' where
  app j := HigherCat.hoPullbackFunctor.map (a.app j) (b.app j) (c.app j) (NatTrans.congr_app h j)
    (NatTrans.congr_app h' j)
  naturality _ _ u :=
    (HigherCat.hoPullbackFunctor.map_comp _ _ _ (f.naturality u).symm (g.naturality u).symm
      _ _ _ _ _).trans ((HigherCat.hoPullbackFunctor.map_congr _ _ (a.naturality u)
        (b.naturality u) (c.naturality u)).trans
          (HigherCat.hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _
            (f'.naturality u).symm (g'.naturality u).symm).symm)

/-- Maps of homotopy fibre products of families compose. -/
theorem hoFamilyMap_comp (a : F ⟶ F') (b : G ⟶ G') (c : H ⟶ H') (h : f ≫ c = a ≫ f')
    (h' : g ≫ c = b ≫ g') (a' : F' ⟶ F'') (b' : G' ⟶ G'') (c' : H' ⟶ H'')
    (k : f' ≫ c' = a' ≫ f'') (k' : g' ≫ c' = b' ≫ g'') :
    hoFamilyMap a b c h h' ≫ hoFamilyMap a' b' c' k k' =
      hoFamilyMap (a ≫ a') (b ≫ b') (c ≫ c')
        (by rw [← Category.assoc, h, Category.assoc, k, Category.assoc])
        (by rw [← Category.assoc, h', Category.assoc, k', Category.assoc]) :=
  NatTrans.ext (funext fun j ↦ HigherCat.hoPullbackFunctor.map_comp _ _ _
    (NatTrans.congr_app h j) (NatTrans.congr_app h' j) _ _ _
    (NatTrans.congr_app k j) (NatTrans.congr_app k' j))

/-- Maps of homotopy fibre products of families given by equal parts are equal. -/
theorem hoFamilyMap_congr {a a' : F ⟶ F'} {b b' : G ⟶ G'} {c c' : H ⟶ H'} (h : f ≫ c = a ≫ f')
    (h' : g ≫ c = b ≫ g') (ha : a = a') (hb : b = b') (hc : c = c') :
    hoFamilyMap a b c h h' = hoFamilyMap a' b' c' (ha ▸ hc ▸ h) (hb ▸ hc ▸ h') := by
  subst ha hb hc
  rfl

/-- The first part of a map of homotopy fibre products of families. -/
theorem hoFamilyMap_fst (a : F ⟶ F') (b : G ⟶ G') (c : H ⟶ H') (h : f ≫ c = a ≫ f')
    (h' : g ≫ c = b ≫ g') :
    hoFamilyMap a b c h h' ≫ hoFamilyFst f' g' = hoFamilyFst f g ≫ a :=
  NatTrans.ext (funext fun j ↦ HigherCat.hoPullbackFunctor.map_fst _ _ _
    (NatTrans.congr_app h j) (NatTrans.congr_app h' j))

/-- Maps to a homotopy fibre product of families are determined by their three parts. -/
theorem hoFamily_ext {u v : A ⟶ hoFamily f g} (hf : u ≫ hoFamilyFst f g = v ≫ hoFamilyFst f g)
    (hg : u ≫ hoFamilySnd f g = v ≫ hoFamilySnd f g)
    (hp : u ≫ hoFamilyPaths f g = v ≫ hoFamilyPaths f g) : u = v :=
  NatTrans.ext (funext fun j ↦ hoPullback_ext (NatTrans.congr_app hf j) (NatTrans.congr_app hg j)
    (NatTrans.congr_app hp j))

variable {a : A ⟶ F} {b : A ⟶ G} {q : A ⟶ pathFamily H}
  (h₀ : q ≫ pathFamilyEval H 0 = a ≫ f) (h₁ : q ≫ pathFamilyEval H 1 = b ≫ g)

/-- The first part of a map given by its parts. -/
theorem hoFamilyMk_fst : hoFamilyMk a b q h₀ h₁ ≫ hoFamilyFst f g = a :=
  NatTrans.ext (funext fun j ↦
    hoPullbackMk_fst _ _ _ (NatTrans.congr_app h₀ j) (NatTrans.congr_app h₁ j))

/-- The second part of a map given by its parts. -/
theorem hoFamilyMk_snd : hoFamilyMk a b q h₀ h₁ ≫ hoFamilySnd f g = b :=
  NatTrans.ext (funext fun j ↦
    hoPullbackMk_snd _ _ _ (NatTrans.congr_app h₀ j) (NatTrans.congr_app h₁ j))

/-- The paths of a map given by its parts. -/
theorem hoFamilyMk_path : hoFamilyMk a b q h₀ h₁ ≫ hoFamilyPaths f g = q :=
  NatTrans.ext (funext fun j ↦
    hoPullbackMk_path _ _ _ (NatTrans.congr_app h₀ j) (NatTrans.congr_app h₁ j))

omit h₀ h₁ in
/-- The paths of a homotopy fibre product of families end at the second part. -/
theorem hoFamilyPaths_eval_one (f : F ⟶ H) (g : G ⟶ H) :
    hoFamilyPaths f g ≫ pathFamilyEval H 1 = hoFamilySnd f g ≫ g :=
  NatTrans.ext (funext fun _ ↦ hoPullbackPaths_end _ _)

omit h₀ h₁ in
/-- A map of homotopy fibre products of families is injective with its three parts. -/
theorem mono_hoFamilyMap_app (a : F ⟶ F') (b : G ⟶ G') (c : H ⟶ H') (h : f ≫ c = a ≫ f')
    (h' : g ≫ c = b ≫ g') (ha : ∀ j k, Mono ((a.app j).app k))
    (hb : ∀ j k, Mono ((b.app j).app k)) (hc : ∀ j k, Mono ((c.app j).app k)) (j : J) (k : K) :
    Mono (((hoFamilyMap a b c h h').app j).app k) := by
  have := ha j k
  have := hb j k
  have := hc j k
  have : Mono ((ihom (Δ[1] : SSet.{0})).map ((c.app j).app k)) := inferInstance
  have p₁ := NatTrans.congr_app (NatTrans.congr_app h j) k
  have p₂ := NatTrans.congr_app (NatTrans.congr_app h' j) k
  refine ⟨fun x y e ↦ HigherCat.hoPullback.hom_ext ?_ ?_ ?_⟩
  · refine (cancel_mono ((a.app j).app k)).1 ((Category.assoc _ _ _).trans (Eq.trans ?_
      (Category.assoc _ _ _).symm))
    exact (congrArg (x ≫ ·) (HigherCat.hoPullback.map_fst _ _ _ p₁ p₂).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans
        (congrArg (y ≫ ·) (HigherCat.hoPullback.map_fst _ _ _ p₁ p₂)))))
  · refine (cancel_mono ((b.app j).app k)).1 ((Category.assoc _ _ _).trans (Eq.trans ?_
      (Category.assoc _ _ _).symm))
    exact (congrArg (x ≫ ·) (HigherCat.hoPullback.map_snd _ _ _ p₁ p₂).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans
        (congrArg (y ≫ ·) (HigherCat.hoPullback.map_snd _ _ _ p₁ p₂)))))
  · refine (cancel_mono ((ihom (Δ[1] : SSet.{0})).map ((c.app j).app k))).1
      ((Category.assoc _ _ _).trans (Eq.trans ?_
      (Category.assoc _ _ _).symm))
    exact (congrArg (x ≫ ·) (HigherCat.hoPullback.map_path _ _ _ p₁ p₂).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans
        (congrArg (y ≫ ·) (HigherCat.hoPullback.map_path _ _ _ p₁ p₂)))))

omit h₀ h₁ in
/-- A map of homotopy fibre products of families of Kan complexes given by weak equivalences is
one. -/
theorem isWeakEquivalence_hoFamilyMap (a : F ⟶ F') (b : G ⟶ G') (c : H ⟶ H')
    (h : f ≫ c = a ≫ f') (h' : g ≫ c = b ≫ g') (j : J)
    (kF : ∀ k, SSet.KanComplex ((F.obj j).obj k)) (kG : ∀ k, SSet.KanComplex ((G.obj j).obj k))
    (kH : ∀ k, SSet.KanComplex ((H.obj j).obj k)) (kF' : ∀ k, SSet.KanComplex ((F'.obj j).obj k))
    (kG' : ∀ k, SSet.KanComplex ((G'.obj j).obj k))
    (kH' : ∀ k, SSet.KanComplex ((H'.obj j).obj k))
    (ha : ∀ k, HigherCat.IsWeakEquivalence ((a.app j).app k))
    (hb : ∀ k, HigherCat.IsWeakEquivalence ((b.app j).app k))
    (hc : ∀ k, HigherCat.IsWeakEquivalence ((c.app j).app k)) :
    Canon.IsLevelwiseWeakEquivalence ((hoFamilyMap a b c h h').app j) := fun k ↦
  have := kF k; have := kG k; have := kH k; have := kF' k; have := kG' k; have := kH' k
  (HigherCat.Bridge.isWeakEquivalence_iff _).2
    (HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (ha k) (hb k) (hc k)
      (NatTrans.congr_app (NatTrans.congr_app h j) k)
      (NatTrans.congr_app (NatTrans.congr_app h' j) k))

end HoPullback

/-- **Extensions with prescribed image, natural in the label.** -/
theorem IsFibrantFamily.exists_imageExtension (hF : IsFibrantFamily F) (hH : IsFibrantFamily H)
    (i : A ⟶ B) (hi : ∀ j k, Mono ((i.app j).app k))
    (hw : ∀ j, Canon.IsLevelwiseWeakEquivalence (i.app j)) (u : A ⟶ hoFamily f g) (v : B ⟶ G)
    (hv : i ≫ v = u ≫ hoFamilySnd f g) :
    ∃ r : B ⟶ hoFamily f g, i ≫ r = u ∧ r ≫ hoFamilySnd f g = v := by
  obtain ⟨a, ha⟩ := hF.exists_extension i hi hw (u ≫ hoFamilyFst f g)
  obtain ⟨q, hq, he⟩ := exists_familyPaths_extension hH i hi hw (u ≫ hoFamilyPaths f g)
    ![a ≫ f, v ≫ g] fun e ↦ by
      fin_cases e
      · change (u ≫ hoFamilyPaths f g) ≫ pathFamilyEval H 0 = i ≫ a ≫ f
        rw [Category.assoc, hoFamilyPaths_eval_zero, ← Category.assoc, ← ha, Category.assoc]
      · change (u ≫ hoFamilyPaths f g) ≫ pathFamilyEval H 1 = i ≫ v ≫ g
        rw [Category.assoc, hoFamilyPaths_eval_one, ← Category.assoc, ← hv, Category.assoc]
  have e₀ : q ≫ pathFamilyEval H 0 = a ≫ f := he 0
  have e₁ : q ≫ pathFamilyEval H 1 = v ≫ g := he 1
  refine ⟨hoFamilyMk a v q e₀ e₁, hoFamily_ext ?_ ?_ ?_, hoFamilyMk_snd _ _⟩
  · rw [Category.assoc, hoFamilyMk_fst, ha]
  · rw [Category.assoc, hoFamilyMk_snd, hv]
  · rw [Category.assoc, hoFamilyMk_path, hq]

section Resolved

variable {R : J ⥤ K ⥤ SSet.{0}} (p : R ⟶ H)

/-- The cells resolved along a map of families. -/
abbrev resolvedFamily : J ⥤ K ⥤ SSet.{0} :=
  hoFamily p (𝟙 H)

/-- The cells as resolved cells, over all labels. -/
def resolveFamily : R ⟶ resolvedFamily p :=
  hoFamilyMk (𝟙 R) p (p ≫ constPathFamily H)
    (by rw [Category.assoc, constPathFamily_eval, Category.comp_id, Category.id_comp])
    (by rw [Category.assoc, constPathFamily_eval, Category.comp_id])

/-- The cells inject into the resolved cells. -/
theorem mono_resolveFamily_app (j : J) (k : K) : Mono (((resolveFamily p).app j).app k) :=
  mono_of_mono_fac (h := 𝟙 _) (NatTrans.congr_app (resolve_cell (p.app j)) k)

variable {p}

/-- Cells are equivalent to resolved cells. -/
theorem isWeakEquivalence_resolveFamily (hR : IsFibrantFamily R) (hH : IsFibrantFamily H)
    (j : J) : Canon.IsLevelwiseWeakEquivalence ((resolveFamily p).app j) := fun k ↦
  (HigherCat.Bridge.isWeakEquivalence_iff _).2
    (isWeakEquivalence_resolve (p.app j) (hR.obj j) (hH.obj j) k)

variable (τ : resolvedFamily p ⟶ R)

/-- **A map of families with its image moved along paths from it.** -/
def movedFamily (a : A ⟶ R) (π : A ⟶ pathFamily H)
    (h : π ≫ pathFamilyEval H 0 = a ≫ p) : A ⟶ R :=
  hoFamilyMk a (π ≫ pathFamilyEval H 1) π h (Category.comp_id _).symm ≫ τ

end Resolved

/-- A pair of paths of families as a path in the product. -/
def pairedPathsFamily (π : A ⟶ pathFamily F) (π' : A ⟶ pathFamily G) :
    A ⟶ pathFamily (F ⊗ G) where
  app j := pairedPaths (π.app j) (π'.app j)
  naturality j j' u := by
    refine NatTrans.ext (funext fun k ↦ ?_)
    refine (MonoidalClosed.curry_natural_left _ _).symm.trans ?_
    refine Eq.trans (congrArg MonoidalClosed.curry ?_) (MonoidalClosed.curry_natural_right _ _)
    refine (CartesianMonoidalCategory.comp_lift _ _ _).trans
      (Eq.trans ?_ (CartesianMonoidalCategory.lift_map _ _ ((F.map u).app k)
        ((G.map u).app k)).symm)
    exact congrArg₂ lift
      ((MonoidalClosed.uncurry_natural_left _ _).symm.trans
        ((congrArg MonoidalClosed.uncurry (NatTrans.congr_app (π.naturality u) k)).trans
          (MonoidalClosed.uncurry_natural_right _ _)))
      ((MonoidalClosed.uncurry_natural_left _ _).symm.trans
        ((congrArg MonoidalClosed.uncurry (NatTrans.congr_app (π'.naturality u) k)).trans
          (MonoidalClosed.uncurry_natural_right _ _)))

/-- The ends of a pair of paths of families. -/
theorem pairedPathsFamily_eval (π : A ⟶ pathFamily F) (π' : A ⟶ pathFamily G) (e : Fin 2) :
    pairedPathsFamily π π' ≫ pathFamilyEval (F ⊗ G) e =
      lift (π ≫ pathFamilyEval F e) (π' ≫ pathFamilyEval G e) :=
  NatTrans.ext (funext fun _ ↦ pairedPaths_eval _ _ e)

section Constant

/-- **Maps out of a constant family are rigid**: when one label has maps to all others, uniquely,
such maps in one class there are in one class. -/
theorem sameFamily_of_initial (o : J) (i : ∀ j, o ⟶ j) (hi : ∀ {j} (u v : o ⟶ j), u = v)
    (hG : IsFibrantFamily G) {W : K ⥤ SSet.{0}} {α β : (Functor.const J).obj W ⟶ G}
    (h : SameClass (α.app o) (β.app o)) : SameFamily α β := by
  obtain ⟨P, h₀, h₁⟩ := exists_homotopy_of_sameClass (hG.obj o) h
  let q : (Functor.const J).obj W ⟶ pathFamily G :=
    { app := fun j ↦ pathsOf P ≫ Functor.whiskerRight (G.map (i j)) (ihom Δ[1])
      naturality := fun j j' u ↦ by
        refine (Category.id_comp _).trans ?_
        refine Eq.trans (congrArg (pathsOf P ≫ ·) ?_) (Category.assoc _ _ _).symm
        exact (congrArg (Functor.whiskerRight · (ihom Δ[1]))
          ((congrArg G.map (hi _ _)).trans (G.map_comp _ _))).trans
          (Functor.whiskerRight_comp _ _ _) }
  have he : ∀ (e : Fin 2) (γ : (Functor.const J).obj W ⟶ G),
      pathsOf P ≫ Canon.pathDiagram.eval _ e = γ.app o → q ≫ pathFamilyEval G e = γ := by
    intro e γ hγ
    refine NatTrans.ext (funext fun j ↦ (Category.assoc _ _ _).trans ?_)
    refine (congrArg (pathsOf P ≫ ·) (CosliceTwo.whiskerRight_eval _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G.map (i j)) hγ).trans ?_))
    exact (γ.naturality (i j)).symm.trans (Category.id_comp _)
  have hs := sameFamily_of_paths hG q
  rwa [he 0 α (NatTrans.ext (funext fun k ↦ (pathsOf_eval P 0 k).trans (h₀ k))),
    he 1 β (NatTrans.ext (funext fun k ↦ (pathsOf_eval P 1 k).trans (h₁ k)))] at hs

/-- A constant family over labels with a last one is fibrant with its value. -/
theorem isFibrantFamily_const (o : J) (t : ∀ j, j ⟶ o) (ht : ∀ {j} (u v : j ⟶ o), u = v)
    {W : K ⥤ SSet.{0}} (hW : Canon.IsInjectivelyFibrant W) :
    IsFibrantFamily ((Functor.const J).obj W) := by
  intro A B i hi hw u
  let i₀ := Functor.whiskerLeft (CategoryTheory.Prod.sectR o K) i
  let u₀ : CategoryTheory.Prod.sectR o K ⋙ A ⟶ W :=
    { app := fun k ↦ u.app (o, k)
      naturality := fun _ _ h ↦
        (u.naturality _).trans (congrArg (_ ≫ ·) (Category.id_comp _)) }
  have : ∀ k, Mono (i₀.app k) := fun k ↦ inferInstanceAs (Mono (i.app (o, k)))
  obtain ⟨v₀, hv⟩ := hW i₀ (NatTrans.mono_of_mono_app _) (fun k ↦ hw (o, k)) u₀
  let e : ∀ x : J × K, x ⟶ (o, x.2) := fun x ↦ (t x.1, 𝟙 x.2)
  refine ⟨{ app := fun x ↦ B.map (e x) ≫ v₀.app x.2
            naturality := fun x y v ↦ ?_ }, NatTrans.ext (funext fun x ↦ ?_)⟩
  · have h : v ≫ e y = e x ≫ ((𝟙 o, v.2) : (o, x.2) ⟶ (o, y.2)) :=
      Prod.ext (ht _ _) ((Category.comp_id v.2).trans (Category.id_comp v.2).symm)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ v₀.app y.2)
      ((B.map_comp _ _).symm.trans ((congrArg B.map h).trans (B.map_comp _ _))))).trans ?_
    refine (Category.assoc _ _ _).trans
      ((congrArg (B.map (e x) ≫ ·) (v₀.naturality v.2)).trans ?_)
    exact (congrArg (fun z ↦ B.map (e x) ≫ v₀.app x.2 ≫ z) (Category.id_comp _).symm).trans
      (Category.assoc _ _ _).symm
  · change i.app x ≫ B.map (e x) ≫ v₀.app x.2 = u.app x
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v₀.app x.2)
      (i.naturality (e x)).symm).trans ((Category.assoc _ _ _).trans ?_))
    refine (congrArg (A.map (e x) ≫ ·) (NatTrans.congr_app hv x.2)).trans ?_
    refine (u.naturality (e x)).trans ((congrArg (u.app x ≫ ·) ?_).trans (Category.comp_id _))
    exact (Category.id_comp _).trans (W.map_id x.2)

end Constant

end FusionFieldTheory
