import Canon.Lemmas.Algebra.Homology.AlternatingCech.Complexes
import Canon.Lemmas.Algebra.Homology.AlternatingCech.MapIso
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Swap

/-!
# Exchanging composites of alternating Čech complexes

Two composites of alternating Čech complexes of complexes of diagrams, taken in the two orders,
are isomorphic, compatibly with shifts, when the values on pairs of subsets are, as for the
pushforwards along two factors of a product.

## Main results

* `CategoryTheory.AlternatingCech.compositeSwapIso`: the natural isomorphism.
-/

universe w w' v v' v₁ v₂ u u' u₁ u₂

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.AlternatingCech

variable {ι : Type w} [LinearOrder ι] {κ : Type w'} [LinearOrder κ]
  {E : Type u'} [Category.{v'} E] [Preadditive E]
  {A : Type u₁} [Category.{v₁} A] [Preadditive A] [HasFiniteProducts A]
  {B : Type u} [Category.{v} B] [Preadditive B] [HasFiniteProducts B]
  (Φ : E ⥤ Finset ι ⥤ A) [Φ.Additive] (Ψ : A ⥤ Finset κ ⥤ B) [Ψ.Additive]
  {U : Finset (Finset ι)} (hU : IsUpperFamily U) {V : Finset (Finset κ)} (hV : IsUpperFamily V)

/-- The values at pairs of subsets of the two diagram functors applied in turn. -/
abbrev mixedSystem (K : CochainComplex E ℤ) : Finset ι ⥤ Finset κ ⥤ CochainComplex B ℤ :=
  (system Φ).obj K ⋙ system Ψ

/-- The inner total complex taken at each outer subset. -/
def innerTotalIso (K : CochainComplex E ℤ) :
    (system Ψ).obj ((totalOn Φ hU).obj K) ≅ (mixedSystem Φ Ψ K).flip ⋙ totalFunctor hU :=
  NatIso.ofComponents
    (fun t ↦ mapTotalIso (Ψ ⋙ (evaluation (Finset κ) B).obj t) hU ((system Φ).obj K))
    fun {t t'} g ↦ HomologicalComplex.hom_ext _ _ fun n ↦ hom_ext fun s _ q _ ↦ by
      change ((Ψ.obj (obj ((system Φ).obj K) U n)).map g ≫
          (mapObjIso (Ψ ⋙ (evaluation (Finset κ) B).obj t') U ((system Φ).obj K) n).hom) ≫
          proj ((mixedSystem Φ Ψ K).flip.obj t') U n s q =
        ((mapObjIso (Ψ ⋙ (evaluation (Finset κ) B).obj t) U ((system Φ).obj K) n).hom ≫
          mapObj U ((mixedSystem Φ Ψ K).flip.map g) n) ≫ _
      refine ((Category.assoc _ _ _).trans (congrArg
        (fun z ↦ (Ψ.obj (obj ((system Φ).obj K) U n)).map g ≫ z)
          (mapObjIso_hom_proj _ ((system Φ).obj K) n s q))).trans ?_
      refine Eq.trans ?_ ((((congrArg (fun z ↦ z ≫ _)
        (mapObjIso_hom_proj _ ((system Φ).obj K) n s q).symm).trans (Category.assoc _ _ _)).trans
          (congrArg (fun z ↦ (mapObjIso (Ψ ⋙ (evaluation (Finset κ) B).obj t) U
            ((system Φ).obj K) n).hom ≫ z) (mapObj_proj _ n s q).symm)).trans
              (Category.assoc _ _ _).symm)
      exact (Ψ.map (proj ((system Φ).obj K) U n s q)).naturality g

/-- The projection of the composite to the part of degree `q` at a pair of subsets. -/
def compositeProj (K : CochainComplex E ℤ) (n : ℤ) (t : Finset κ) (s : Finset ι) (q : ℤ) :
    obj ((system Ψ).obj ((totalOn Φ hU).obj K)) V n ⟶
      (Ψ.obj ((Φ.obj (K.X q)).obj s)).obj t :=
  proj ((system Ψ).obj ((totalOn Φ hU).obj K)) V n t (q + s.card - 1) ≫
    (Ψ.map (proj ((system Φ).obj K) U (q + s.card - 1) s q)).app t

lemma mapObj_innerTotalIso_pairProj (K : CochainComplex E ℤ) (n : ℤ) (t : Finset κ)
    (s : Finset ι) (q : ℤ) :
    mapObj V (innerTotalIso Φ Ψ hU K).hom n ≫ pairProj (mixedSystem Φ Ψ K).flip hU n t s q =
      compositeProj Φ Ψ hU K n t s q := by
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (fun z ↦ z ≫ proj ((mixedSystem Φ Ψ K).flip.obj t) U (q + s.card - 1) s q)
      (mapObj_proj _ n t (q + s.card - 1))).trans ((Category.assoc _ _ _).trans ?_))
  exact congrArg (fun z ↦ proj ((system Ψ).obj ((totalOn Φ hU).obj K)) V n t (q + s.card - 1) ≫ z)
    (mapObjIso_hom_proj _ ((system Φ).obj K) (q + s.card - 1) s q)

include hV in
lemma compositeProj_ext {K : CochainComplex E ℤ} {n : ℤ} {Z : B}
    {f g : Z ⟶ obj ((system Ψ).obj ((totalOn Φ hU).obj K)) V n}
    (h : ∀ t ∈ V, ∀ s ∈ U, ∀ q : ℤ, q + (t.card : ℤ) + s.card = n + 2 →
      f ≫ compositeProj Φ Ψ hU K n t s q = g ≫ compositeProj Φ Ψ hU K n t s q) : f = g := by
  have : IsIso (mapObj V (innerTotalIso Φ Ψ hU K).hom n) :=
    inferInstanceAs (IsIso (((totalFunctor hV).map (innerTotalIso Φ Ψ hU K).hom).f n))
  rw [← cancel_mono (mapObj V (innerTotalIso Φ Ψ hU K).hom n)]
  refine hom_ext₂ _ hU fun t ht s hs q hq ↦ ?_
  rw [Category.assoc, Category.assoc, mapObj_innerTotalIso_pairProj]
  exact h t ht s hs q hq

lemma compositeProj_eq (K : CochainComplex E ℤ) (n : ℤ) (t : Finset κ) (s : Finset ι) (q r : ℤ)
    (hr : q + s.card - 1 = r) :
    compositeProj (V := V) Φ Ψ hU K n t s q =
      proj ((system Ψ).obj ((totalOn Φ hU).obj K)) V n t r ≫
        (Ψ.map (proj ((system Φ).obj K) U r s q)).app t := by
  subst hr
  rfl

@[reassoc]
lemma map_compositeProj {K L : CochainComplex E ℤ} (f : K ⟶ L) (n : ℤ) (t : Finset κ)
    (s : Finset ι) (q : ℤ) :
    mapObj V ((system Ψ).map ((totalOn Φ hU).map f)) n ≫ compositeProj Φ Ψ hU L n t s q =
      compositeProj Φ Ψ hU K n t s q ≫ (Ψ.map ((Φ.map (f.f q)).app s)).app t := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (fun z ↦ z ≫ _)
    (mapObj_proj _ n t (q + s.card - 1))).trans ((Category.assoc _ _ _).trans ?_))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (fun z ↦ proj ((system Ψ).obj ((totalOn Φ hU).obj K)) V n t _ ≫ z) ?_
  refine (NatTrans.comp_app _ _ t).symm.trans ?_
  refine Eq.trans ?_ (NatTrans.comp_app _ _ t)
  refine congrArg (fun g : Ψ.obj _ ⟶ Ψ.obj _ ↦ g.app t) ?_
  refine (Ψ.map_comp _ _).symm.trans (Eq.trans ?_ (Ψ.map_comp _ _))
  exact congrArg Ψ.map (mapObj_proj _ (q + s.card - 1) s q)

/-- The two signs of the shift at a pair of subsets. -/
lemma shift_compositeProj (K : CochainComplex E ℤ) (a m : ℤ) (t : Finset κ) (s : Finset ι)
    (q : ℤ) :
    (mapObj V ((system Ψ).map ((totalOnCommShiftIso Φ hU a).hom.app K)) m ≫
        totalOnShiftHom Ψ hV a ((totalOn Φ hU).obj K) m) ≫ compositeProj Φ Ψ hU K (m + a) t s q =
      (cochainSign a t * cochainSign a s) • (compositeProj Φ Ψ hU (K⟦a⟧) m t s (q - a) ≫
        (Ψ.map ((Φ.map (K.XIsoOfEq (sub_add_cancel q a)).hom).app s)).app t) := by
  have hs : (totalOnShiftHom Φ hU a K (q + s.card - 1 - a) ≫
      (((totalOn Φ hU).obj K).XIsoOfEq (sub_add_cancel (q + (s.card : ℤ) - 1) a)).hom) ≫
        proj ((system Φ).obj K) U (q + s.card - 1) s q =
      cochainSign a s • (proj ((system Φ).obj (K⟦a⟧)) U (q + s.card - 1 - a) s (q - a) ≫
        shiftComparison Φ K s (sub_add_cancel q a)) :=
    (comp_totalXIsoOfEq_proj hU ((system Φ).obj K) _ _ s q).trans
      (totalOnShiftHom_proj Φ hU a K _ s q)
  rw [compositeProj_eq Φ Ψ hU (K⟦a⟧) m t s (q - a) (q + s.card - 1 - a) (by omega)]
  refine (Category.assoc _ _ _).trans ((whisker_eq _
      ((Category.assoc _ _ _).symm.trans ((eq_whisker
        (totalOnShiftHom_proj Ψ hV a _ m t (q + s.card - 1)) _).trans
          (Preadditive.zsmul_comp _ _ _)))).trans ?_)
  refine (Preadditive.comp_zsmul _ _ _).trans ?_
  rw [mul_smul]
  refine congrArg (cochainSign a t • ·) ?_
  refine ((whisker_eq _ (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans
      ((eq_whisker (mapObj_proj _ m t _) _).trans (Category.assoc _ _ _)))).trans ?_
  refine Eq.trans ?_ ((congrArg (cochainSign a s • ·) (Category.assoc _ _ _).symm).trans
    rfl)
  refine Eq.trans ?_ (Preadditive.comp_zsmul _ _ _)
  refine whisker_eq _ ?_
  change (Ψ.map _).app t ≫ (Ψ.map _).app t ≫ (Ψ.map _).app t =
    cochainSign a s • ((Ψ.map _).app t ≫ (Ψ.map _).app t)
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← NatTrans.comp_app, ← NatTrans.app_zsmul]
  refine congrArg (fun g : Ψ.obj _ ⟶ Ψ.obj _ ↦ g.app t) ?_
  exact ((whisker_eq _ (Ψ.map_comp _ _).symm).trans (Ψ.map_comp _ _).symm).trans
    ((congrArg Ψ.map ((Category.assoc _ _ _).symm.trans hs)).trans
      ((Ψ.map_zsmul ..).trans (congrArg (cochainSign a s • ·) (Ψ.map_comp _ _))))

variable {A' : Type u₂} [Category.{v₂} A'] [Preadditive A'] [HasFiniteProducts A']
  (Φ' : E ⥤ Finset κ ⥤ A') [Φ'.Additive] (Ψ' : A' ⥤ Finset ι ⥤ B) [Ψ'.Additive]
  (e : (Φ ⋙ (Functor.whiskeringRight _ _ _).obj Ψ) ⋙ flipFunctor _ _ _ ≅
    Φ' ⋙ (Functor.whiskeringRight _ _ _).obj Ψ')

/-- The component of the comparison at one object and one pair of subsets. -/
abbrev pairIso (X : E) (t : Finset κ) (s : Finset ι) :
    (Ψ.obj ((Φ.obj X).obj s)).obj t ⟶ (Ψ'.obj ((Φ'.obj X).obj t)).obj s :=
  ((e.hom.app X).app t).app s

/-- The comparison of the values at pairs of subsets, on complexes. -/
def mixedIso (K : CochainComplex E ℤ) :
    (mixedSystem Φ Ψ K).flip ≅ mixedSystem Φ' Ψ' K :=
  NatIso.ofComponents
    (fun t ↦ NatIso.ofComponents
      (fun s ↦ HomologicalComplex.Hom.isoOfComponents
        (fun p ↦ ((e.app (K.X p)).app t).app s)
        fun p q _ ↦ (NatTrans.congr_app (NatTrans.congr_app (e.hom.naturality (K.d p q)) t) s).symm)
      fun {s s'} f ↦ HomologicalComplex.hom_ext _ _ fun p ↦
        ((e.hom.app (K.X p)).app t).naturality f)
    fun {t t'} g ↦ by
      refine NatTrans.ext (funext fun s ↦ HomologicalComplex.hom_ext _ _ fun p ↦ ?_)
      exact NatTrans.congr_app ((e.hom.app (K.X p)).naturality g) s

/-- The comparison at one complex. -/
def compositeSwapApp (K : CochainComplex E ℤ) :
    (totalOn Ψ hV).obj ((totalOn Φ hU).obj K) ≅ (totalOn Ψ' hU).obj ((totalOn Φ' hV).obj K) :=
  (totalFunctor hV).mapIso (innerTotalIso Φ Ψ hU K) ≪≫
    swapIso (mixedSystem Φ Ψ K).flip hV hU ≪≫
    (totalFunctor hU).mapIso
      (Functor.isoWhiskerRight ((flipFunctor _ _ _).mapIso (mixedIso Φ Ψ Φ' Ψ' e K))
        (totalFunctor hV) ≪≫ (innerTotalIso Φ' Ψ' hV K).symm)

/-- The typed form of the comparison in one degree. -/
def compositeSwapHom (K : CochainComplex E ℤ) (n : ℤ) :
    obj ((system Ψ).obj ((totalOn Φ hU).obj K)) V n ⟶
      obj ((system Ψ').obj ((totalOn Φ' hV).obj K)) U n :=
  (compositeSwapApp Φ Ψ hU hV Φ' Ψ' e K).hom.f n

/-- The comparison at a pair of subsets is the given one with the sign of the exchange. -/
@[reassoc]
lemma compositeSwapHom_proj (K : CochainComplex E ℤ) (n : ℤ) (s : Finset ι) (t : Finset κ)
    (q : ℤ) :
    compositeSwapHom Φ Ψ hU hV Φ' Ψ' e K n ≫ compositeProj Φ' Ψ' hV K n s t q =
      swapSign t s • (compositeProj Φ Ψ hU K n t s q ≫ pairIso Φ Ψ Φ' Ψ' e (K.X q) t s) := by
  have h : mapObj U ((Functor.isoWhiskerRight ((flipFunctor _ _ _).mapIso
        (mixedIso Φ Ψ Φ' Ψ' e K)) (totalFunctor hV) ≪≫ (innerTotalIso Φ' Ψ' hV K).symm).hom) n ≫
      mapObj U (innerTotalIso Φ' Ψ' hV K).hom n =
        mapObj U (Functor.whiskerRight ((flipFunctor _ _ _).map (mixedIso Φ Ψ Φ' Ψ' e K).hom)
          (totalFunctor hV)) n := by
    change ((totalFunctor hU).map _).f n ≫ ((totalFunctor hU).map _).f n =
      ((totalFunctor hU).map _).f n
    rw [← HomologicalComplex.comp_f, ← Functor.map_comp]
    simp
  change (mapObj V (innerTotalIso Φ Ψ hU K).hom n ≫
    swapHom (mixedSystem Φ Ψ K).flip hV hU n ≫ mapObj U _ n) ≫ _ = _
  rw [← mapObj_innerTotalIso_pairProj]
  refine (Category.assoc _ _ _).trans
    ((congrArg (fun z ↦ mapObj V (innerTotalIso Φ Ψ hU K).hom n ≫ z)
      (Category.assoc _ _ _)).trans ?_)
  refine Eq.trans (congrArg (fun z ↦ mapObj V (innerTotalIso Φ Ψ hU K).hom n ≫
    swapHom (mixedSystem Φ Ψ K).flip hV hU n ≫ z)
      ((Category.assoc _ _ _).symm.trans (congrArg (fun z ↦ z ≫ _) h))) ?_
  refine Eq.trans (congrArg (fun z ↦ mapObj V (innerTotalIso Φ Ψ hU K).hom n ≫ z)
    ((congrArg (fun z ↦ swapHom (mixedSystem Φ Ψ K).flip hV hU n ≫ z)
      (mapObj_pairProj hV _ n s t q)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (fun z ↦ z ≫ _)
      (swapHom_pairProj (mixedSystem Φ Ψ K).flip hV hU n s t q)).trans
        (Preadditive.zsmul_comp _ _ _))))) ?_
  refine (Preadditive.comp_zsmul _ _ _).trans (congrArg (swapSign t s • ·) ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (fun z ↦ z ≫ _) (mapObj_innerTotalIso_pairProj Φ Ψ hU K n t s q)

omit [LinearOrder ι] [LinearOrder κ] [Preadditive E] [Preadditive A] [HasFiniteProducts A]
  [Preadditive B] [HasFiniteProducts B] [Φ.Additive] [Ψ.Additive] [Preadditive A']
  [HasFiniteProducts A'] [Φ'.Additive] [Ψ'.Additive] in
lemma pairIso_natural {X Y : E} (g : X ⟶ Y) (t : Finset κ) (s : Finset ι) :
    (Ψ.map ((Φ.map g).app s)).app t ≫ pairIso Φ Ψ Φ' Ψ' e Y t s =
      pairIso Φ Ψ Φ' Ψ' e X t s ≫ (Ψ'.map ((Φ'.map g).app t)).app s :=
  NatTrans.congr_app (NatTrans.congr_app (e.hom.naturality g) t) s

/-- **The two orders of composing alternating Čech complexes of complexes agree.** -/
def compositeSwapIso : totalOn Φ hU ⋙ totalOn Ψ hV ≅ totalOn Φ' hV ⋙ totalOn Ψ' hU :=
  NatIso.ofComponents (compositeSwapApp Φ Ψ hU hV Φ' Ψ' e) fun {K L} f ↦
    HomologicalComplex.hom_ext _ _ fun n ↦ compositeProj_ext Φ' Ψ' hV hU fun s _ t _ q _ ↦ by
      change (mapObj V ((system Ψ).map ((totalOn Φ hU).map f)) n ≫
          compositeSwapHom Φ Ψ hU hV Φ' Ψ' e L n) ≫ compositeProj Φ' Ψ' hV L n s t q =
        (compositeSwapHom Φ Ψ hU hV Φ' Ψ' e K n ≫
          mapObj U ((system Ψ').map ((totalOn Φ' hV).map f)) n) ≫
            compositeProj Φ' Ψ' hV L n s t q
      refine ((Category.assoc _ _ _).trans ((whisker_eq _ (compositeSwapHom_proj ..)).trans
        (Preadditive.comp_zsmul _ _ _))).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((whisker_eq _ (map_compositeProj ..)).trans
        ((Category.assoc _ _ _).symm.trans ((eq_whisker (compositeSwapHom_proj ..) _).trans
          (Preadditive.zsmul_comp _ _ _))))).symm
      refine congrArg (swapSign t s • ·) ?_
      exact ((Category.assoc _ _ _).symm.trans ((eq_whisker (map_compositeProj ..) _).trans
        ((Category.assoc _ _ _).trans (whisker_eq _ (pairIso_natural ..))))).trans
          (Category.assoc _ _ _).symm

lemma compositeSwapIso_hom_app_f (K : CochainComplex E ℤ) (n : ℤ) :
    ((compositeSwapIso Φ Ψ hU hV Φ' Ψ' e).hom.app K).f n =
      compositeSwapHom Φ Ψ hU hV Φ' Ψ' e K n := rfl

instance : NatTrans.CommShift (compositeSwapIso Φ Ψ hU hV Φ' Ψ' e).hom ℤ where
  shift_comm a := by
    ext K : 2
    refine HomologicalComplex.hom_ext _ _ fun m ↦
      compositeProj_ext Φ' Ψ' hV hU fun s _ t _ q _ ↦ ?_
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app]
    change ((mapObj V ((system Ψ).map ((totalOnCommShiftIso Φ hU a).hom.app K)) m ≫
        totalOnShiftHom Ψ hV a ((totalOn Φ hU).obj K) m) ≫
          compositeSwapHom Φ Ψ hU hV Φ' Ψ' e K (m + a)) ≫
            compositeProj Φ' Ψ' hV K (m + a) s t q =
      (compositeSwapHom Φ Ψ hU hV Φ' Ψ' e (K⟦a⟧) m ≫
        (mapObj U ((system Ψ').map ((totalOnCommShiftIso Φ' hV a).hom.app K)) m ≫
          totalOnShiftHom Ψ' hU a ((totalOn Φ' hV).obj K) m)) ≫
            compositeProj Φ' Ψ' hV K (m + a) s t q
    have hl := compositeSwapHom_proj Φ Ψ hU hV Φ' Ψ' e K (m + a) s t q
    have hr := compositeSwapHom_proj Φ Ψ hU hV Φ' Ψ' e (K⟦a⟧) m s t (q - a)
    have hl' := shift_compositeProj Φ Ψ hU hV K a m t s q
    have hr' := shift_compositeProj Φ' Ψ' hV hU K a m s t q
    refine ((Category.assoc _ _ _).trans ((whisker_eq _ hl).trans
      ((Preadditive.comp_zsmul _ _ _).trans (congrArg (swapSign t s • ·)
        ((Category.assoc _ _ _).symm.trans ((eq_whisker hl' _).trans
          (Preadditive.zsmul_comp _ _ _))))))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((whisker_eq _ hr').trans
      ((Preadditive.comp_zsmul _ _ _).trans (congrArg (_ • ·)
        ((Category.assoc _ _ _).symm.trans ((eq_whisker hr _).trans
          (Preadditive.zsmul_comp _ _ _))))))).symm
    rw [smul_smul, smul_smul]
    exact congrArg₂ (· • ·) (by ring) ((Category.assoc _ _ _).trans
      ((whisker_eq _ (pairIso_natural ..)).trans (Category.assoc _ _ _).symm))

end CategoryTheory.AlternatingCech
