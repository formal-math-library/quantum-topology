import Canon.Lemmas.Algebra.Homology.AlternatingCech.Complexes
import Canon.Lemmas.Algebra.Homology.AlternatingCech.MapIso

/-!
# Naturality of alternating Čech complexes of complexes of diagrams

The total complex of the diagram of a complex is natural in the functor to diagrams, and commutes
with additive functors applied before it or, if they preserve finite products, after it, all
compatibly with shifts.

## Main results

* `CategoryTheory.AlternatingCech.totalOnMap`, `totalOnIso`: naturality in the functor.
* `CategoryTheory.AlternatingCech.totalOnPrecompIso`: additive functors applied before.
* `CategoryTheory.AlternatingCech.totalOnPostcompIso`: additive functors applied after.
-/

universe w v v' v'' u u' u''

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.AlternatingCech

variable {ι : Type w} [LinearOrder ι] {E : Type u'} [Category.{v'} E] [Preadditive E]
  {A : Type u} [Category.{v} A] [Preadditive A] [HasFiniteProducts A]
  {Φ Φ' : E ⥤ Finset ι ⥤ A} [Φ.Additive] [Φ'.Additive]
  {U : Finset (Finset ι)} (hU : IsUpperFamily U)

/-- The map of diagrams of complexes induced by a transformation of functors to diagrams. -/
abbrev systemMap (τ : Φ ⟶ Φ') : system Φ ⟶ system Φ' :=
  Functor.whiskerRight (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)) _

/-- The transformation of total complexes induced by a transformation of functors to diagrams. -/
def totalOnMap (τ : Φ ⟶ Φ') : totalOn Φ hU ⟶ totalOn Φ' hU :=
  Functor.whiskerRight (systemMap τ) (totalFunctor hU)

lemma totalOnMap_app_f (τ : Φ ⟶ Φ') (K : CochainComplex E ℤ) (n : ℤ) :
    ((totalOnMap hU τ).app K).f n = mapObj U ((systemMap τ).app K) n := rfl

/-- Isomorphic functors to diagrams have isomorphic total complexes. -/
def totalOnIso (e : Φ ≅ Φ') : totalOn Φ hU ≅ totalOn Φ' hU :=
  Functor.isoWhiskerRight
    (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)) _) _

lemma totalOnIso_hom (e : Φ ≅ Φ') : (totalOnIso hU e).hom = totalOnMap hU e.hom := rfl

omit [LinearOrder ι] [HasFiniteProducts A] in
lemma systemMap_f_comp_shiftComparison (τ : Φ ⟶ Φ') (K : CochainComplex E ℤ) (s : Finset ι)
    {n p q : ℤ} (h : p + n = q) :
    (((systemMap τ).app (K⟦n⟧)).app s).f p ≫ shiftComparison Φ' K s h =
      shiftComparison Φ K s h ≫ (((systemMap τ).app K).app s).f q := by
  subst h
  change (τ.app (K.X (p + n))).app s ≫ (Φ'.map (𝟙 _)).app s =
    (Φ.map (𝟙 _)).app s ≫ (τ.app (K.X (p + n))).app s
  simp

instance (τ : Φ ⟶ Φ') : NatTrans.CommShift (totalOnMap hU τ) ℤ where
  shift_comm a := by
    ext K : 2
    refine HomologicalComplex.hom_ext _ _ fun m ↦ hom_ext fun s _ q _ ↦ ?_
    change (totalOnShiftHom Φ hU a K m ≫ mapObj U ((systemMap τ).app K) (m + a)) ≫
        proj ((system Φ').obj K) U (m + a) s q =
      (mapObj U ((systemMap τ).app (K⟦a⟧)) m ≫ totalOnShiftHom Φ' hU a K m) ≫
        proj ((system Φ').obj K) U (m + a) s q
    rw [Category.assoc, Category.assoc, mapObj_proj, totalOnShiftHom_proj,
      Preadditive.comp_zsmul, mapObj_proj_assoc, systemMap_f_comp_shiftComparison,
      ← Category.assoc, totalOnShiftHom_proj, Preadditive.zsmul_comp, Category.assoc]

instance (e : Φ ≅ Φ') : NatTrans.CommShift (totalOnIso hU e).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift (totalOnMap hU e.hom) ℤ)

section Precomp

variable {E' : Type u''} [Category.{v''} E'] [Preadditive E'] (G : E' ⥤ E) [G.Additive]

variable (Φ) in
/-- The diagram of the image of a complex is the diagram for the composite. -/
def systemPrecompIso :
    G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ system Φ ≅ system (G ⋙ Φ) :=
  NatIso.ofComponents
    (fun K ↦ NatIso.ofComponents
      (fun s ↦ HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _)
        fun p q _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm)
      fun {s t} f ↦ by
        refine HomologicalComplex.hom_ext _ _ fun p ↦ ?_
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
    fun {K L} f ↦ by
      refine NatTrans.ext (funext fun s ↦ HomologicalComplex.hom_ext _ _ fun p ↦ ?_)
      exact (Category.comp_id _).trans (Category.id_comp _).symm

variable (Φ) in
/-- **The total complex commutes with additive functors applied before it.** -/
def totalOnPrecompIso :
    G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ totalOn Φ hU ≅ totalOn (G ⋙ Φ) hU :=
  NatIso.ofComponents (fun K ↦ (totalFunctor hU).mapIso ((systemPrecompIso Φ G).app K))
    fun f ↦ (Functor.whiskerRight (systemPrecompIso Φ G).hom (totalFunctor hU)).naturality f

variable (Φ U) in
/-- The typed form of the comparison in one degree. -/
def precompHom (K : CochainComplex E' ℤ) (n : ℤ) :
    obj ((system Φ).obj ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) U n ⟶
      obj ((system (G ⋙ Φ)).obj K) U n :=
  mapObj U ((systemPrecompIso Φ G).hom.app K) n

variable (Φ) in
lemma precompHom_proj (K : CochainComplex E' ℤ) (n : ℤ) (s : Finset ι) (p : ℤ) :
    precompHom Φ U G K n ≫ proj ((system (G ⋙ Φ)).obj K) U n s p =
      proj ((system Φ).obj ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) U n s p :=
  (mapObj_proj _ n s p).trans (Category.comp_id _)

variable (Φ) in
lemma totalOnPrecompIso_hom_app_f (K : CochainComplex E' ℤ) (n : ℤ) :
    ((totalOnPrecompIso Φ hU G).hom.app K).f n = precompHom Φ U G K n := rfl

instance : NatTrans.CommShift (totalOnPrecompIso Φ hU G).hom ℤ where
  shift_comm a := by
    ext K : 2
    refine HomologicalComplex.hom_ext _ _ fun m ↦ hom_ext fun s _ q _ ↦ ?_
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.commShiftIso_comp_hom_app]
    change ((mapObj U ((system Φ).map
        (((G.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso a).hom.app K)) m ≫
          totalOnShiftHom Φ hU a ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) m) ≫
        precompHom Φ U G K (m + a)) ≫
          proj ((system (G ⋙ Φ)).obj K) U (m + a) s q =
      (precompHom Φ U G (K⟦a⟧) m ≫ totalOnShiftHom (G ⋙ Φ) hU a K m) ≫
        proj ((system (G ⋙ Φ)).obj K) U (m + a) s q
    rw [Category.assoc, precompHom_proj, Category.assoc]
    refine ((Category.assoc _ _ _).trans
      ((congrArg (fun z ↦ mapObj U ((system Φ).map
        (((G.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso a).hom.app K)) m ≫ z)
          (totalOnShiftHom_proj Φ hU a _ m s q)).trans (Preadditive.comp_zsmul _ _ _))).trans ?_
    rw [totalOnShiftHom_proj, Preadditive.comp_zsmul]
    refine congrArg (cochainSign a s • ·) ?_
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (mapObj_proj _ m s (q - a)))).trans ?_
    rw [← Category.assoc (precompHom Φ U G (K⟦a⟧) m), precompHom_proj]
    refine (Category.assoc _ _ _).trans ?_
    refine congrArg (proj _ U m s (q - a) ≫ ·) ?_
    have key : ∀ (p r : ℤ) (e : p = r),
        (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).XIsoOfEq e).hom =
          G.map (K.XIsoOfEq e).hom := by
      rintro p r rfl
      simp
      rfl
    change (Φ.map (𝟙 _)).app s ≫ (Φ.map _).app s =
      (Φ.map (G.map (K.XIsoOfEq (sub_add_cancel q a)).hom)).app s
    rw [key, Φ.map_id, NatTrans.id_app]
    exact Category.id_comp _

end Precomp

section Postcomp

variable {B : Type u''} [Category.{v''} B] [Preadditive B] [HasFiniteProducts B] (H : A ⥤ B)
  [H.Additive] [∀ (G : Finset ι ⥤ CochainComplex A ℤ) (n : ℤ), PreservesLimit
    (Discrete.functor fun s : U ↦ (G.obj s.1).X (n + 1 - (s.1.card : ℤ))) H]

variable (Φ) in
/-- The image of the diagram of a complex is the diagram for the composite. -/
def systemPostcompIso (K : CochainComplex E ℤ) :
    (system Φ).obj K ⋙ H.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      (system (Φ ⋙ (Functor.whiskeringRight _ _ _).obj H)).obj K :=
  NatIso.ofComponents
    (fun s ↦ HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _)
      fun p q _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm)
    fun {s t} f ↦ by
      refine HomologicalComplex.hom_ext _ _ fun p ↦ ?_
      exact (Category.comp_id _).trans (Category.id_comp _).symm

variable (Φ U) in
/-- The typed form of the comparison in one degree. -/
def postcompHom (K : CochainComplex E ℤ) (n : ℤ) :
    H.obj (obj ((system Φ).obj K) U n) ⟶
      obj ((system (Φ ⋙ (Functor.whiskeringRight _ _ _).obj H)).obj K) U n :=
  (mapObjIso H U ((system Φ).obj K) n).hom ≫ mapObj U (systemPostcompIso Φ H K).hom n

variable (Φ) in
@[reassoc]
lemma postcompHom_proj (K : CochainComplex E ℤ) (n : ℤ) (s : Finset ι) (p : ℤ) :
    postcompHom Φ U H K n ≫
        proj ((system (Φ ⋙ (Functor.whiskeringRight _ _ _).obj H)).obj K) U n s p =
      H.map (proj ((system Φ).obj K) U n s p) := by
  rw [postcompHom, Category.assoc, mapObj_proj, ← Category.assoc, mapObjIso_hom_proj]
  exact Category.comp_id _

variable (Φ) in
/-- **The total complex commutes with additive functors preserving finite products.** -/
def totalOnPostcompIso :
    totalOn Φ hU ⋙ H.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      totalOn (Φ ⋙ (Functor.whiskeringRight _ _ _).obj H) hU :=
  NatIso.ofComponents
    (fun K ↦ mapTotalIso H hU ((system Φ).obj K) ≪≫
      (totalFunctor hU).mapIso (systemPostcompIso Φ H K))
    fun {K L} f ↦ HomologicalComplex.hom_ext _ _ fun n ↦ hom_ext fun s _ p _ ↦ by
      change (H.map (mapObj U ((system Φ).map f) n) ≫ postcompHom Φ U H L n) ≫ _ =
        (postcompHom Φ U H K n ≫
          mapObj U ((system (Φ ⋙ (Functor.whiskeringRight _ _ _).obj H)).map f) n) ≫ _
      rw [Category.assoc, postcompHom_proj, Category.assoc, mapObj_proj]
      exact (((H.map_comp _ _).symm.trans (congrArg H.map (mapObj_proj _ n s p))).trans
        (H.map_comp _ _)).trans ((congrArg (· ≫ _) (postcompHom_proj Φ H K n s p).symm).trans
          (Category.assoc _ _ _))

variable (Φ) in
lemma totalOnPostcompIso_hom_app_f (K : CochainComplex E ℤ) (n : ℤ) :
    ((totalOnPostcompIso Φ hU H).hom.app K).f n = postcompHom Φ U H K n := rfl

instance : NatTrans.CommShift (totalOnPostcompIso Φ hU H).hom ℤ where
  shift_comm a := by
    ext K : 2
    refine HomologicalComplex.hom_ext _ _ fun m ↦ hom_ext fun s _ q _ ↦ ?_
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.commShiftIso_comp_hom_app]
    change ((H.map (totalOnShiftHom Φ hU a K m) ≫ 𝟙 (H.obj (obj ((system Φ).obj K) U (m + a)))) ≫
        postcompHom Φ U H K (m + a)) ≫
          proj ((system (Φ ⋙ (Functor.whiskeringRight _ _ _).obj H)).obj K) U (m + a) s q =
      (postcompHom Φ U H (K⟦a⟧) m ≫
        totalOnShiftHom (Φ ⋙ (Functor.whiskeringRight _ _ _).obj H) hU a K m) ≫
          proj ((system (Φ ⋙ (Functor.whiskeringRight _ _ _).obj H)).obj K) U (m + a) s q
    rw [Category.comp_id, Category.assoc, postcompHom_proj, Category.assoc, totalOnShiftHom_proj,
      Preadditive.comp_zsmul]
    refine ((H.map_comp _ _).symm.trans ((congrArg H.map
      (totalOnShiftHom_proj Φ hU a K m s q)).trans (H.map_zsmul ..))).trans ?_
    refine congrArg (cochainSign a s • ·) ?_
    refine (H.map_comp _ _).trans (((congrArg (· ≫ _)
      (postcompHom_proj Φ H (K⟦a⟧) m s (q - a)).symm).trans (Category.assoc _ _ _)))

end Postcomp

end CategoryTheory.AlternatingCech
