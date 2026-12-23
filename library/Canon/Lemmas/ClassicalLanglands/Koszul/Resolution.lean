import Canon.Lemmas.ClassicalLanglands.Koszul.Polynomial
import Canon.Lemmas.ClassicalLanglands.Koszul.Untwist

/-!
# Resolving an object by the iterated cone of a polynomial object

Let `G` be an exact conservative functor. If commuting endomorphisms of `L` become twisted
variables of the polynomial object over `G M` after applying `G`, then their iterated cone
resolves `M`. So `M` lies in every triangulated property that contains `L`. With `L = D ⊗ M` for
a `D`-module `M` this is the Spencer resolution and shows that induced modules generate.

## Main results

* `CochainComplex.quasiIso_iteratedConeAug_of_twisted`: the resolution.
* `CochainComplex.quasiIso_map_iteratedConeAug_of_twisted`: the same after applying `G`, which
  need not be exact or conservative.
* `CochainComplex.prop_Q_of_twisted`: the consequence for the derived category.
-/

noncomputable section

open CategoryTheory Limits Pretriangulated

universe w v v' u u'

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  (G : C ⥤ D) [G.Additive]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- An additive functor commutes with the maps between mapping cones. -/
theorem map_mappingCone_map_comp_iso {A B A' B' : CochainComplex C ℤ} (φ : A ⟶ B) (φ' : A' ⟶ B')
    (a : A ⟶ A') (b : B ⟶ B') (comm : φ ≫ b = a ≫ φ') :
    (G.mapHomologicalComplex _).map (mappingCone.map φ φ' a b comm) ≫
        (mappingCone.mapHomologicalComplexIso φ' G).hom =
      (mappingCone.mapHomologicalComplexIso φ G).hom ≫
        mappingCone.map _ _ ((G.mapHomologicalComplex _).map a)
          ((G.mapHomologicalComplex _).map b) (by simp only [← Functor.map_comp, comm]) := by
  ext n
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    mappingCone.mapHomologicalComplexIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    mappingCone.mapHomologicalComplexXIso_eq _ _ n (n + 1) rfl,
    mappingCone.mapHomologicalComplexXIso'_hom, mappingCone.map,
    mappingCone.desc_f _ _ _ _ n (n + 1) rfl, Functor.mapHomologicalComplex_obj_X,
    CochainComplex.HomComplex.Cochain.zero_cochain_comp_v,
    CochainComplex.HomComplex.Cochain.ofHom_v, Preadditive.comp_add, Preadditive.add_comp,
    Category.assoc, ← G.map_comp_assoc]
  simp

/-- An additive functor commutes with iterated cones. -/
def iteratedConeMapIso : ∀ (n : ℕ) {L : CochainComplex C ℤ} (f : Fin n → (L ⟶ L))
    (h : ∀ i j, f i ≫ f j = f j ≫ f i),
    (G.mapHomologicalComplex _).obj (iteratedCone n L f h) ≅
      iteratedCone n ((G.mapHomologicalComplex _).obj L)
        (fun i => (G.mapHomologicalComplex _).map (f i))
        (fun i j => by simp only [← Functor.map_comp, h])
  | 0, _, _, _ => Iso.refl _
  | n + 1, _, f, _ => iteratedConeMapIso n _ _ ≪≫
      iteratedConeIso n _ _ _ _ (mappingCone.mapHomologicalComplexIso (f 0) G) fun _ =>
        map_mappingCone_map_comp_iso G _ _ _ _ _

/-- An additive functor commutes with the maps out of iterated cones. -/
theorem map_iteratedConeAug : ∀ (n : ℕ) {L M : CochainComplex C ℤ} (f : Fin n → (L ⟶ L))
    (h : ∀ i j, f i ≫ f j = f j ≫ f i) (a : L ⟶ M) (ha : ∀ i, f i ≫ a = 0),
    (G.mapHomologicalComplex _).map (iteratedConeAug n f h a ha) =
      (iteratedConeMapIso G n f h).hom ≫ iteratedConeAug n _ _
        ((G.mapHomologicalComplex _).map a)
        (fun i => by rw [← Functor.map_comp, ha, Functor.map_zero])
  | 0, _, _, _, _, _, _ => (Category.id_comp ((G.mapHomologicalComplex _).map _)).symm
  | n + 1, _, _, f, _, a, ha => by
    refine (map_iteratedConeAug n _ _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc (iteratedConeMapIso G n _ _).hom
      (iteratedConeMap n _ _ _ _ (mappingCone.mapHomologicalComplexIso (f 0) G).hom _) _).symm
    refine congrArg ((iteratedConeMapIso G n _ _).hom ≫ ·) ?_
    refine Eq.trans ?_ (iteratedConeMap_aug n _ _ _ _ _ _ _ _).symm
    exact iteratedConeAug_congr n _ _
      (mappingCone.mapHomologicalComplexIso_hom_descShortComplex G
        (ShortComplex.mk (f 0) a (ha 0))).symm

variable [HasCountableCoproducts D] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [G.ReflectsIsomorphisms] {n : ℕ} {L M : CochainComplex C ℤ} (f : Fin n → (L ⟶ L))
  (h : ∀ i j, f i ≫ f j = f j ≫ f i) (a : L ⟶ M) (ha : ∀ i, f i ≫ a = 0)

attribute [local instance] hasExponentCoproducts

variable (η : Fin n → ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj M ⟶
    (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj M))
  (e : (G.mapHomologicalComplex _).obj L ≅ polyObj ((G.mapHomologicalComplex _).obj M) n)

omit [PreservesFiniteLimits G] [PreservesFiniteColimits G] [G.ReflectsIsomorphisms] in
/-- If after applying `G` the endomorphisms are twisted variables of a polynomial object, and `a`
fixes its constants, then after applying `G` the iterated cone resolves `M`. -/
theorem quasiIso_map_iteratedConeAug_of_twisted (hη : ∀ i j, η i ≫ η j = η j ≫ η i)
    (he : ∀ i, (G.mapHomologicalComplex _).map (f i) ≫ e.hom = e.hom ≫ polyTwistVar η i)
    (h₀ : Sigma.ι (fun _ : Fin n → ℕ => (G.mapHomologicalComplex _).obj M) 0 ≫ e.inv ≫
      (G.mapHomologicalComplex _).map a = 𝟙 _) :
    QuasiIso ((G.mapHomologicalComplex _).map (iteratedConeAug n f h a ha)) := by
  let Gc := G.mapHomologicalComplex (ComplexShape.up ℤ)
  let e' : Gc.obj L ≅ polyObj (Gc.obj M) n := e ≪≫ (untwistIso η hη).symm
  have he' : ∀ i, Gc.map (f i) ≫ e'.hom = e'.hom ≫ polyVar (Gc.obj M) n i := fun i => by
    simp only [e', Iso.trans_hom, Iso.symm_hom]
    rw [reassoc_of% he i, Category.assoc]
    congr 1
    change polyTwistVar η i ≫ (untwistIso η hη).inv = (untwistIso η hη).inv ≫ polyVar _ n i
    rw [Iso.eq_inv_comp, untwistIso_hom, ← reassoc_of% polyVar_untwist η hη i,
      untwistIso_inv, untwist_untwist_neg η hη, Category.comp_id]
  have ha' : e'.inv ≫ Gc.map a = polyAug (Gc.obj M) n := by
    refine eq_polyAug _ n _ (fun i => ?_) ?_
    · rw [← cancel_epi e'.hom, ← reassoc_of% he' i, e'.hom_inv_id_assoc, comp_zero,
        ← Gc.map_comp, ha, Gc.map_zero]
    · simp only [e', Iso.trans_inv, Iso.symm_inv, untwistIso_hom, Category.assoc]
      rw [reassoc_of% ι_zero_untwist η]
      exact h₀
  rw [map_iteratedConeAug]
  have hq : QuasiIso ((iteratedConeIso n (fun i => Gc.map (f i)) _
      (fun i j => by simp only [← Functor.map_comp, h]) (polyVar_comm _ n) e' he').hom ≫
        koszulAug (Gc.obj M) n) := by
    have := quasiIso_koszulAug (Gc.obj M) n
    infer_instance
  have haug : Gc.map a = e'.hom ≫ polyAug (Gc.obj M) n := by rw [← ha', e'.hom_inv_id_assoc]
  rw [iteratedConeIso_hom, iteratedConeMap_aug] at hq
  simp only [← haug] at hq
  exact quasiIso_comp _ _

/-- If after applying `G` the endomorphisms are twisted variables of a polynomial object, and `a`
fixes its constants, then the iterated cone resolves `M`. -/
theorem quasiIso_iteratedConeAug_of_twisted (hη : ∀ i j, η i ≫ η j = η j ≫ η i)
    (he : ∀ i, (G.mapHomologicalComplex _).map (f i) ≫ e.hom = e.hom ≫ polyTwistVar η i)
    (h₀ : Sigma.ι (fun _ : Fin n → ℕ => (G.mapHomologicalComplex _).obj M) 0 ≫ e.inv ≫
      (G.mapHomologicalComplex _).map a = 𝟙 _) :
    QuasiIso (iteratedConeAug n f h a ha) := by
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ G]
  exact quasiIso_map_iteratedConeAug_of_twisted G f h a ha η e hη he h₀

/-- A triangulated property containing a complex contains the iterated cones of its commuting
endomorphisms. -/
theorem prop_Q_iteratedCone [HasDerivedCategory.{w} C] (P : ObjectProperty (DerivedCategory C))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] : ∀ (n : ℕ) {L : CochainComplex C ℤ}
    (f : Fin n → (L ⟶ L)) (h : ∀ i j, f i ≫ f j = f j ≫ f i),
    P (DerivedCategory.Q.obj L) → P (DerivedCategory.Q.obj (iteratedCone n L f h))
  | 0, _, _, _, hL => hL
  | n + 1, _, f, _, hL => prop_Q_iteratedCone P n _ _
      (P.ext_of_isTriangulatedClosed₃ _
        (DerivedCategory.mappingCone_triangle_distinguished (f 0)) hL hL)

/-- In the situation of `quasiIso_iteratedConeAug_of_twisted`, a triangulated property containing
`L` contains `M`. -/
theorem prop_Q_of_twisted [HasDerivedCategory.{w} C] (h : ∀ i j, f i ≫ f j = f j ≫ f i)
    (ha : ∀ i, f i ≫ a = 0) (P : ObjectProperty (DerivedCategory C))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] (hη : ∀ i j, η i ≫ η j = η j ≫ η i)
    (he : ∀ i, (G.mapHomologicalComplex _).map (f i) ≫ e.hom = e.hom ≫ polyTwistVar η i)
    (h₀ : Sigma.ι (fun _ : Fin n → ℕ => (G.mapHomologicalComplex _).obj M) 0 ≫ e.inv ≫
      (G.mapHomologicalComplex _).map a = 𝟙 _)
    (hL : P (DerivedCategory.Q.obj L)) : P (DerivedCategory.Q.obj M) := by
  have := quasiIso_iteratedConeAug_of_twisted G f h a ha η e hη he h₀
  have : IsIso (DerivedCategory.Q.map (iteratedConeAug n f h a ha)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := C) _).2 this
  exact P.prop_of_iso (asIso (DerivedCategory.Q.map (iteratedConeAug n f h a ha)))
    (prop_Q_iteratedCone P n f h hL)

end CochainComplex

end
