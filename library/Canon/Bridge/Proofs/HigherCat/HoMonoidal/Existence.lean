import Canon.Bridge.Proofs.HigherCat.HoMonoidal.Diagram
import Canon.Lemmas.HigherCat.HoMonoidalBraided

/-!
# The structure of the diagram of homotopy categories is read off the Segal space

The symmetric monoidal structure that the diagram of homotopy categories of a symmetric monoidal
Segal space gives on the homotopy category of the value at `⟨1⟩` is read off it: the comparisons
are the lifts of pairs to `⟨2⟩`, folded, up to identities of objects.

## Main results

* `HigherCat.IsSymmetricMonoidal.nonempty_inducedComparisons_hoMonoidal`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace HigherCat.Bridge

section Transport

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- An expression of the left unitor moved along equalities of the objects. -/
theorem leftUnitor_of_eq {X Y Z Z' W W' : C} (hX : X = Y) (hZ : Z = Z') (hW : W = Y) (hW' : W' = Y)
    (z : 𝟙_ C ⟶ Z') (s : Z' ⊗ Y ⟶ Y) (i : X ⟶ W) (hi : i = eqToHom (hX.trans hW.symm)) (j : W' ⟶ X)
    (hj : j = eqToHom (hW'.trans hX.symm)) (e : (λ_ Y).hom = z ▷ Y ≫ s) :
    (λ_ X).hom = ((z ≫ eqToHom hZ.symm) ⊗ₘ i) ≫
      ((eqToHom hZ ⊗ₘ eqToHom hW) ≫ s ≫ eqToHom hW'.symm) ≫ j := by
  subst hX hZ hW hW' hi hj
  simpa using e

end Transport

open Canon (GammaCategory)

section Diagram

variable {P : GammaCategory} {m k : ℕ} {a b c : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk 1}

/-- The comparisons of a decomposition, as a natural isomorphism. -/
noncomputable def sumNatIso (e : Canon.SegalGamma.IsSum a b c) :
    (P.pr a).prod' (P.pr b) ⋙ tensor P.Underlying ≅ P.pr c :=
  NatIso.ofComponents (fun W => GammaCategory.sumIso e W)
    (fun φ => GammaCategory.sumIso_naturality e φ)

/-- The comparison at an image is that of the composite decomposition. -/
theorem sumIso_levelFunctor_of_eq {a' b' c' : Canon.SegalGamma.mk k ⟶ Canon.SegalGamma.mk 1}
    (e : Canon.SegalGamma.IsSum a' b' c') (h : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk k)
    (ha : h ≫ a' = a) (hb : h ≫ b' = b) (hc : h ≫ c' = c) (e' : Canon.SegalGamma.IsSum a b c)
    (W : P.Level m) {V : P.Level k} (hV : V = (P.levelFunctor h).obj W) {Xa Xb Xc : P.Underlying}
    (ga : Xa = (P.pr a').obj V) (gb : Xb = (P.pr b').obj V) (gc : (P.pr c').obj V = Xc)
    (ka : Xa = (P.pr a).obj W) (kb : Xb = (P.pr b).obj W) (kc : (P.pr c).obj W = Xc) :
    (eqToHom ga ⊗ₘ eqToHom gb) ≫ (GammaCategory.sumIso e V).hom ≫ eqToHom gc =
      (eqToHom ka ⊗ₘ eqToHom kb) ≫ (GammaCategory.sumIso e' W).hom ≫ eqToHom kc := by
  subst hV ga gb gc
  have h' := GammaCategory.sumIso_levelFunctor (P := P) e h ha hb hc e' W
  simp only [GammaCategory.cmp_hom_app] at h'
  calc _ = (GammaCategory.sumIso e ((P.levelFunctor h).obj W)).hom := by simp
    _ = _ := by
      rw [← cancel_mono (eqToHom kc.symm)]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      exact h'.symm

/-- The unit comparison at an image is that at the object. -/
theorem baseIso_levelFunctor_of_eq (h : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk k)
    (W : P.Level m) {V : P.Level k} (hV : V = (P.levelFunctor h).obj W) {Y Y' X : P.Underlying}
    (g : (P.pr (Canon.SegalGamma.base k)).obj V = Y) (g₁ : Y = X)
    (g' : (P.pr (Canon.SegalGamma.base m)).obj W = Y') (g₁' : Y' = X) :
    ((GammaCategory.baseIso V).hom ≫ eqToHom g) ≫ eqToHom g₁ =
      ((GammaCategory.baseIso W).hom ≫ eqToHom g') ≫ eqToHom g₁' := by
  subst hV g g₁ g'
  rw [← GammaCategory.baseIso_levelFunctor (P := P) h W, GammaCategory.cmp_hom_app]
  simp

/-- The left unitor at an image is the comparison of a decomposition with an empty part. -/
theorem leftUnitor_pr {z : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk 1}
    (hz : z = Canon.SegalGamma.base m) (e : Canon.SegalGamma.IsSum z a a) (W : P.Level m)
    (g : (P.pr (Canon.SegalGamma.base m)).obj W = (P.pr z).obj W) :
    (λ_ ((P.pr a).obj W)).hom =
      ((GammaCategory.baseIso W).hom ≫ eqToHom g) ▷ (P.pr a).obj W ≫
        (GammaCategory.sumIso e W).hom := by
  subst hz
  simp only [eqToHom_refl, Category.comp_id]
  exact GammaCategory.leftIso_eq a W

end Diagram

/-- The functor induced by an identity morphism of `Γ`, on objects. -/
theorem hoGammaIdIso_obj {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace (n + 1)) {m : SegalGamma}
    (T : hoCat (A.obj m)) : (hoCat.map (A.map (𝟙 m))).obj T = T := by
  rw [A.map_id, hoCat.map_id]
  rfl

/-- The functor induced by a composite of `Γ`, on objects. -/
theorem hoGammaComp_obj {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace (n + 1))
    {m m₁ m' : SegalGamma} (f : m ⟶ m₁) (g : m₁ ⟶ m') {c : m ⟶ m'} (h : f ≫ g = c)
    (T : hoCat (A.obj m)) :
    (hoCat.map (A.map c)).obj T = (hoCat.map (A.map g)).obj ((hoCat.map (A.map f)).obj T) := by
  subst h
  rw [A.map_comp]
  rfl

/-- A natural isomorphism out of a constant functor moved along an equality of functors. -/
noncomputable def constNatIsoOfEq {D C : Type*} [Category D] [Category C] {u : C} {F F' : D ⥤ C}
    (hF : F = F') (η : ∀ W, u ≅ F'.obj W)
    (h : ∀ {W W' : D} (φ : W ⟶ W'), (η W).hom ≫ F'.map φ = (η W').hom) :
    (Functor.const D).obj u ≅ F :=
  NatIso.ofComponents (fun W => η W ≪≫ eqToIso (Functor.congr_obj hF W).symm) (by
    subst hF
    intro W W' φ
    simpa using (h φ).symm)

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)} (hA : IsSymmetricMonoidal A)

/-- The monoidal structure given by the diagram of homotopy categories. -/
noncomputable abbrev hoMonoidal : MonoidalCategory (hoCat (A.obj (1 : ℕ))) :=
  inferInstanceAs (MonoidalCategory (hoGammaCategory hA).Underlying)

/-- The symmetry given by the diagram of homotopy categories. -/
noncomputable abbrev hoSymmetric :
    @SymmetricCategory (hoCat (A.obj (1 : ℕ))) _ (hoMonoidal hA) :=
  inferInstanceAs (SymmetricCategory (hoGammaCategory hA).Underlying)

/-- The functor of the diagram at a morphism, on objects. -/
theorem levelFunctor_toCanonGamma_obj {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k)
    (W : hoCat (A.obj m)) :
    @Eq (hoCat (A.obj k)) ((hoCat.map (A.map f)).obj W)
      (((hoGammaCategory hA).levelFunctor (toCanonGamma.map f)).obj W) :=
  congrArg (fun g => (hoCat.map (A.map g)).obj W) (fromCanonGamma_map_toCanonGamma f).symm

/-- The functor to `⟨1⟩` at a morphism, on objects. -/
theorem pr_toCanonGamma_obj {m : ℕ} (f : @Quiver.Hom SegalGamma _ m (1 : ℕ))
    (W : hoCat (A.obj m)) :
    @Eq (hoCat (A.obj (1 : ℕ))) ((hoCat.map (A.map f)).obj W)
      (((hoGammaCategory hA).pr (toCanonGamma.map f)).obj W) :=
  levelFunctor_toCanonGamma_obj hA f W

/-- The two Segal morphisms of `⟨2⟩` sum to the fold map, also after a morphism into `⟨2⟩`. -/
theorem isSum_toCanonGamma {m : ℕ} (f : @Quiver.Hom SegalGamma _ m (2 : ℕ))
    {a b c : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (ha : f ≫ SegalGamma.segalMorphism 2 0 = a)
    (hb : f ≫ SegalGamma.segalMorphism 2 1 = b) (hc : f ≫ SegalGamma.ofFun ![1, 1] = c) :
    Canon.SegalGamma.IsSum (toCanonGamma.map a) (toCanonGamma.map b) (toCanonGamma.map c) := by
  have h : Canon.SegalGamma.IsSum (toCanonGamma.map (SegalGamma.segalMorphism 2 0))
      (toCanonGamma.map (SegalGamma.segalMorphism 2 1))
      (toCanonGamma.map (SegalGamma.ofFun ![1, 1])) := by
    unfold Canon.SegalGamma.IsSum
    decide
  rw [← ha, ← hb, ← hc, toCanonGamma.map_comp, toCanonGamma.map_comp, toCanonGamma.map_comp]
  exact h.comp _

/-- The comparison of the tensor product with the fold. -/
noncomputable def hoTensorIso : letI := hoMonoidal hA
    (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).prod'
          (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))) ⋙
        tensor (hoCat (A.obj (1 : ℕ))) ≅ hoCat.map (A.map (SegalGamma.ofFun ![1, 1])) :=
  letI := hoMonoidal hA
  tensorNatIsoOfEq (pr_toCanonGamma hA _).symm (pr_toCanonGamma hA _).symm
    (pr_toCanonGamma hA _).symm
    (sumNatIso (P := hoGammaCategory hA) (isSum_toCanonGamma (𝟙 _) (Category.id_comp _)
      (Category.id_comp _) (Category.id_comp _)))

/-- The map from `⟨0⟩` is the base point. -/
theorem toCanonGamma_map_unitHom :
    toCanonGamma.map (SegalGamma.unitHom (1 : ℕ)) = Canon.SegalGamma.base 0 :=
  Canon.SegalGamma.hom_ext fun i => i.elim0

/-- The comparison of the unit with the image of the value at `⟨0⟩`. -/
noncomputable def hoUnitIso : letI := hoMonoidal hA
    (Functor.const (hoCat (A.obj (0 : ℕ)))).obj (𝟙_ (hoCat (A.obj (1 : ℕ)))) ≅
      hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ))) :=
  letI := hoMonoidal hA
  constNatIsoOfEq ((congrArg (hoGammaCategory hA).pr toCanonGamma_map_unitHom).symm.trans
      (pr_toCanonGamma hA _)).symm
    (fun W => GammaCategory.baseIso (P := hoGammaCategory hA) (m := 0) W)
    (fun φ => GammaCategory.baseIso_naturality (P := hoGammaCategory hA) (m := 0) φ)

/-- The comparison along a morphism into `⟨2⟩` is that of the diagram. -/
theorem tensorIsoAt_hoTensorIso {m : ℕ} (f : @Quiver.Hom SegalGamma _ m (2 : ℕ))
    {a b c : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (ha : f ≫ SegalGamma.segalMorphism 2 0 = a)
    (hb : f ≫ SegalGamma.segalMorphism 2 1 = b) (hc : f ≫ SegalGamma.ofFun ![1, 1] = c)
    (W : hoCat (A.obj m)) : letI := hoMonoidal hA
    (tensorIsoAt A (hoTensorIso hA) f ha hb hc W).hom =
      (eqToHom (pr_toCanonGamma_obj hA a W) ⊗ₘ eqToHom (pr_toCanonGamma_obj hA b W)) ≫
        (GammaCategory.sumIso (P := hoGammaCategory hA) (isSum_toCanonGamma f ha hb hc) W).hom ≫
          eqToHom (pr_toCanonGamma_obj hA c W).symm := by
  let := hoMonoidal hA
  simp only [tensorIsoAt, hoTensorIso, tensorNatIsoOfEq, hoGammaCompIso, Iso.trans_hom,
    tensorIso_hom, eqToIso.hom, Iso.app_hom, Iso.symm_hom, eqToIso.inv,
    NatIso.ofComponents_hom_app, Category.assoc, eqToHom_trans]
  rw [tensorHom_comp_tensorHom_assoc]
  simp only [eqToHom_trans]
  exact sumIso_levelFunctor_of_eq (P := hoGammaCategory hA) _ (toCanonGamma.map f)
    ((toCanonGamma.map_comp _ _).symm.trans (congrArg _ ha))
    ((toCanonGamma.map_comp _ _).symm.trans (congrArg _ hb))
    ((toCanonGamma.map_comp _ _).symm.trans (congrArg _ hc)) _ W
    (levelFunctor_toCanonGamma_obj hA f W) _ _ _ _ _ _

end HigherCat.Bridge

namespace HigherCat

open Bridge
open Canon (GammaCategory)

/-- The symmetric monoidal structure of the diagram of homotopy categories is read off the Segal
space. -/
theorem IsSymmetricMonoidal.nonempty_inducedComparisons_hoMonoidal
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)} (hA : IsSymmetricMonoidal A) :
    Nonempty (@InducedComparisons _ A (hoMonoidal hA) (hoSymmetric hA)) := by
  let m := hoMonoidal hA
  let s := hoSymmetric hA
  refine ⟨⟨hA, hoTensorIso hA, hoUnitIso hA, fun T => ?_, fun T => ?_, fun X => ?_⟩⟩
  · rw [tensorIsoAt_hoTensorIso hA, tensorIsoAt_hoTensorIso hA, tensorIsoAt_hoTensorIso hA,
      tensorIsoAt_hoTensorIso hA]
    exact assoc_of_eq (pr_toCanonGamma_obj hA _ T) (pr_toCanonGamma_obj hA _ T)
      (pr_toCanonGamma_obj hA _ T) (pr_toCanonGamma_obj hA _ T) (pr_toCanonGamma_obj hA _ T)
      (pr_toCanonGamma_obj hA _ T) _ _ _ _ (GammaCategory.assocIso_eq _ _ _ _ _)
  · rw [tensorIsoAt_hoTensorIso hA]
    exact braiding_of_eq (pr_toCanonGamma_obj hA _ T) (pr_toCanonGamma_obj hA _ T)
      (pr_toCanonGamma_obj hA _ T) _ _
      (GammaCategory.braidIso_eq (P := hoGammaCategory hA)
        (isSum_toCanonGamma (𝟙 _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _))
        T)
  · rw [tensorIsoAt_hoTensorIso hA]
    let f₀ : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) := SegalGamma.ofFun (m' := 0) ![0]
    have hz : toCanonGamma.map (f₀ ≫ SegalGamma.unitHom (1 : ℕ)) = Canon.SegalGamma.base 1 :=
      Canon.SegalGamma.hom_ext (by decide)
    have g := congrArg (fun z => ((hoGammaCategory hA).pr z).obj X) hz.symm
    have hX : X = ((hoGammaCategory hA).pr
        (toCanonGamma.map (@CategoryStruct.id SegalGamma _ (1 : ℕ)))).obj X :=
      (hoGammaIdIso_obj A X).symm.trans
        (pr_toCanonGamma_obj hA _ X)
    have hε : (hoUnitIso hA).hom.app ((hoCat.map (A.map f₀)).obj X) ≫
          (hoGammaCompIso A f₀ (SegalGamma.unitHom (1 : ℕ)) rfl X).inv =
        ((GammaCategory.baseIso (P := hoGammaCategory hA) (m := 1) X).hom ≫ eqToHom g) ≫
          eqToHom (pr_toCanonGamma_obj hA _ X).symm := by
      exact baseIso_levelFunctor_of_eq (P := hoGammaCategory hA) (toCanonGamma.map f₀) X
        (levelFunctor_toCanonGamma_obj hA f₀ X)
        ((congrArg (fun z => ((hoGammaCategory hA).pr z).obj _) toCanonGamma_map_unitHom).symm.trans
          (pr_toCanonGamma_obj hA _ _).symm)
        (hoGammaComp_obj A f₀ (SegalGamma.unitHom (1 : ℕ)) rfl X).symm g
        (pr_toCanonGamma_obj hA _ X).symm
    rw [hε]
    have e := isSum_toCanonGamma (m := 1) (SegalGamma.ofFun ![2])
      (a := f₀ ≫ SegalGamma.unitHom (1 : ℕ)) (b := 𝟙 _) (c := 𝟙 _)
      (SegalGamma.hom_ext (by decide)) (SegalGamma.hom_ext (by decide))
      (SegalGamma.hom_ext (by decide))
    have p₁ := pr_toCanonGamma_obj hA (@CategoryStruct.id SegalGamma _ (1 : ℕ)) X
    have p₀ := pr_toCanonGamma_obj hA (f₀ ≫ SegalGamma.unitHom (1 : ℕ)) X
    have u := leftUnitor_pr (P := hoGammaCategory hA) hz e X g
    exact leftUnitor_of_eq (C := hoCat (A.obj (1 : ℕ))) hX p₀ p₁ p₁
      ((GammaCategory.baseIso (P := hoGammaCategory hA) (m := 1) X).hom ≫ eqToHom g)
      (GammaCategory.sumIso (P := hoGammaCategory hA) e X).hom
      (hoGammaIdIso A X).inv rfl (hoGammaIdIso A X).hom rfl u

end HigherCat
