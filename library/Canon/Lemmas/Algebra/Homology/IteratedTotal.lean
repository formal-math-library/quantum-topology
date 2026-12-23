import Canon.Lemmas.Algebra.Homology.TotalDifferential
import Canon.Lemmas.Algebra.Homology.TotalFunctorShift
import Canon.Lemmas.Algebra.Homology.TotalisationAdditive
import Canon.Lemmas.Algebra.Homology.Totalisation
import Canon.Lemmas.Algebra.Homology.MapTotal
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Iterated total complexes

The two total complexes of a tricomplex, totalising first the outer pair of directions or first
the inner pair, are isomorphic without signs, compatibly with the shifts in the outermost
direction.  So composing totalisations of complex-valued functors is totalising a composite.

## Main results

* `HomologicalComplex₂.iteratedTotalIso`: the natural isomorphism.
* `HomologicalComplex₂.totalisationTotalisationIso`: the totalisation of `Γ₁` followed by that
  of `Γ₂` is the totalisation of `Γ₁ ⋙ totalisation Γ₂`.
-/

noncomputable section

open CategoryTheory Limits ComplexShape

universe v u

namespace HomologicalComplex₂

attribute [local instance] HomologicalComplex₂.totalFunctorCommShift

variable {B : Type u} [Category.{v} B] [Preadditive B]
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]

variable [∀ K : HomologicalComplex₂ (CochainComplex B ℤ) (up ℤ) (up ℤ), K.HasTotal (up ℤ)]

/-- The bicomplex at one outermost degree. -/
abbrev slice (W : HomologicalComplex₂ (CochainComplex B ℤ) (up ℤ) (up ℤ)) (a : ℤ) :
    HomologicalComplex₂ B (up ℤ) (up ℤ) :=
  W.X a

/-- The total complexes of the slices. -/
abbrev totalSlices (W : HomologicalComplex₂ (CochainComplex B ℤ) (up ℤ) (up ℤ)) :
    HomologicalComplex₂ B (up ℤ) (up ℤ) :=
  ((totalFunctor B (up ℤ) (up ℤ) (up ℤ)).mapHomologicalComplex (up ℤ)).obj W

/-- The total complex of the outer pair of directions, as a bicomplex. -/
abbrev outerTotal (W : HomologicalComplex₂ (CochainComplex B ℤ) (up ℤ) (up ℤ)) :
    HomologicalComplex₂ B (up ℤ) (up ℤ) :=
  W.total (up ℤ)

/-- The comparison in one degree. -/
def iteratedTotalHom (W : HomologicalComplex₂ (CochainComplex B ℤ) (up ℤ) (up ℤ)) (n : ℤ) :
    ((totalSlices W).total (up ℤ)).X n ⟶ ((outerTotal W).total (up ℤ)).X n :=
  (totalSlices W).totalDesc fun a r h ↦ (slice W a).totalDesc fun b c h' ↦
    (W.ιTotal (up ℤ) a b (a + b) rfl).f c ≫ (outerTotal W).ιTotal (up ℤ) (a + b) c n (by
      change a + r = n at h
      change b + c = r at h'
      change a + b + c = n
      omega)

@[reassoc]
lemma ι_iteratedTotalHom (W : HomologicalComplex₂ (CochainComplex B ℤ) (up ℤ) (up ℤ))
    {a b c r n p : ℤ} (h₁ : b + c = r) (h₂ : a + r = n) (h₃ : a + b = p) :
    (slice W a).ιTotal (up ℤ) b c r h₁ ≫ (totalSlices W).ιTotal (up ℤ) a r n h₂ ≫
        iteratedTotalHom W n =
      (W.ιTotal (up ℤ) a b p h₃).f c ≫
        (outerTotal W).ιTotal (up ℤ) p c n (show p + c = n by omega) := by
  subst h₃
  exact (whisker_eq _ ((totalSlices W).ι_totalDesc _ a r h₂)).trans
    ((slice W a).ι_totalDesc _ b c h₁)

/-- The comparison, a map of complexes. -/
def iteratedTotalMap (W : HomologicalComplex₂ (CochainComplex B ℤ) (up ℤ) (up ℤ)) :
    (totalSlices W).total (up ℤ) ⟶ (outerTotal W).total (up ℤ) where
  f := iteratedTotalHom W
  comm' n n' hn := by
    obtain rfl : n + 1 = n' := hn
    refine total.hom_ext _ fun a r h ↦ total.hom_ext _ fun b c h' ↦ ?_
    change a + r = n at h
    change b + c = r at h'
    have hl : ((slice W a).ιTotal (up ℤ) b c r h' ≫ (totalSlices W).ιTotal (up ℤ) a r n h ≫
        iteratedTotalHom W n ≫ ((outerTotal W).total (up ℤ)).d n (n + 1)) =
        ((W.d a (a + 1)).f b).f c ≫ (W.ιTotal (up ℤ) (a + 1) b (a + b + 1)
            (show a + 1 + b = a + b + 1 by omega)).f c ≫
          (outerTotal W).ιTotal (up ℤ) (a + b + 1) c (n + 1)
            (show a + b + 1 + c = n + 1 by omega) +
        (a.negOnePow : ℤ) • (((W.X a).d b (b + 1)).f c ≫ (W.ιTotal (up ℤ) a (b + 1) (a + b + 1)
            (show a + (b + 1) = a + b + 1 by omega)).f c ≫
          (outerTotal W).ιTotal (up ℤ) (a + b + 1) c (n + 1)
            (show a + b + 1 + c = n + 1 by omega)) +
        ((a + b).negOnePow : ℤ) • (((W.X a).X b).d c (c + 1) ≫
          (W.ιTotal (up ℤ) a b (a + b) rfl).f (c + 1) ≫
            (outerTotal W).ιTotal (up ℤ) (a + b) (c + 1) (n + 1)
              (show a + b + (c + 1) = n + 1 by omega)) := by
      refine ((whisker_eq _ (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
        ((eq_whisker (ι_iteratedTotalHom W h' h rfl) _).trans ((Category.assoc _ _ _).trans
          (whisker_eq _ (ι_total_d (outerTotal W) (a + b) (a + b + 1) c n (n + 1) rfl
            (show a + b + c = n by omega) rfl)))))).trans ?_
      rw [Preadditive.comp_add, Preadditive.comp_zsmul]
      refine congrArg₂ (· + ·) ?_ (congrArg (_ • ·) ?_)
      · refine (Category.assoc _ _ _).symm.trans ((eq_whisker (congrArg
          (fun f : (W.X a).X b ⟶ (W.total (up ℤ)).X (a + b + 1) ↦ f.f c)
            (ι_total_d W a (a + 1) b (a + b) (a + b + 1) rfl rfl rfl)) _).trans ?_)
        rw [HomologicalComplex.add_f_apply, HomologicalComplex.zsmul_f_apply]
        refine (Preadditive.add_comp _ _ _ _ _ _).trans (congrArg₂ (· + ·) (Category.assoc _ _ _)
          ((Preadditive.zsmul_comp _ _ _).trans (congrArg (_ • ·) (Category.assoc _ _ _))))
      · exact (Category.assoc _ _ _).symm.trans ((eq_whisker
          ((W.ιTotal (up ℤ) a b (a + b) rfl).comm c (c + 1)) _).trans (Category.assoc _ _ _))
    have hd₁ : (slice W a).ιTotal (up ℤ) b c r h' ≫
        (total.map (W.d a (a + 1)) (up ℤ)).f r ≫ (totalSlices W).ιTotal (up ℤ) (a + 1) r (n + 1)
          (show a + 1 + r = n + 1 by omega) ≫ iteratedTotalHom W (n + 1) =
        ((W.d a (a + 1)).f b).f c ≫ (W.ιTotal (up ℤ) (a + 1) b (a + b + 1)
            (show a + 1 + b = a + b + 1 by omega)).f c ≫
          (outerTotal W).ιTotal (up ℤ) (a + b + 1) c (n + 1)
            (show a + b + 1 + c = n + 1 by omega) :=
      (Category.assoc _ _ _).symm.trans ((eq_whisker (ιTotal_map _ _ _ (up ℤ) b c r h') _).trans
        ((Category.assoc _ _ _).trans (whisker_eq _ (ι_iteratedTotalHom W h' _ _))))
    have hd₂ : (slice W a).ιTotal (up ℤ) b c r h' ≫ ((slice W a).total (up ℤ)).d r (r + 1) ≫
        (totalSlices W).ιTotal (up ℤ) a (r + 1) (n + 1) (show a + (r + 1) = n + 1 by omega) ≫
          iteratedTotalHom W (n + 1) =
        ((W.X a).d b (b + 1)).f c ≫ (W.ιTotal (up ℤ) a (b + 1) (a + b + 1)
            (show a + (b + 1) = a + b + 1 by omega)).f c ≫
          (outerTotal W).ιTotal (up ℤ) (a + b + 1) c (n + 1)
            (show a + b + 1 + c = n + 1 by omega) +
        (b.negOnePow : ℤ) • (((W.X a).X b).d c (c + 1) ≫
          (W.ιTotal (up ℤ) a b (a + b) rfl).f (c + 1) ≫
            (outerTotal W).ιTotal (up ℤ) (a + b) (c + 1) (n + 1)
              (show a + b + (c + 1) = n + 1 by omega)) := by
      refine ((Category.assoc _ _ _).symm.trans
        (eq_whisker (ι_total_d (slice W a) b (b + 1) c r (r + 1) rfl h' rfl) _)).trans ?_
      refine (Preadditive.add_comp _ _ _ _ _ _).trans (congrArg₂ (· + ·) ?_
        ((Preadditive.zsmul_comp _ _ _).trans (congrArg (_ • ·) ?_)))
      · exact (Category.assoc _ _ _).trans (whisker_eq _ (ι_iteratedTotalHom W _ _ _))
      · exact (Category.assoc _ _ _).trans (whisker_eq _ (ι_iteratedTotalHom W _ _ _))
    refine hl.trans (Eq.symm ?_)
    refine (whisker_eq _ ((Category.assoc _ _ _).symm.trans ((eq_whisker
      (ι_total_d (totalSlices W) a (a + 1) r n (n + 1) rfl h rfl) _).trans
        ((Preadditive.add_comp _ _ _ _ _ _).trans (congrArg₂ (· + ·) (Category.assoc _ _ _)
          ((Preadditive.zsmul_comp _ _ _).trans (congrArg (_ • ·)
            (Category.assoc _ _ _)))))))).trans
      ((Preadditive.comp_add _ _ _ _ _ _).trans ?_)
    refine (congrArg₂ (· + ·) hd₁ ((Preadditive.comp_zsmul _ _ _).trans
      (congrArg (_ • ·) hd₂))).trans ?_
    rw [smul_add, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    exact (add_assoc _ _ _).symm

section Iso

variable [∀ J : Type, HasColimitsOfShape (Discrete J) B]

/-- In each degree, the outer total complex is a coproduct. -/
def outerTotalIsColimit (W : HomologicalComplex₂ (CochainComplex B ℤ) (up ℤ) (up ℤ)) (p c : ℤ) :
    IsColimit (Cofan.mk (((W.total (up ℤ)).X p).X c)
      fun i : {ab : ℤ × ℤ // π (up ℤ) (up ℤ) (up ℤ) ab = p} ↦
        (W.ιTotal (up ℤ) i.1.1 i.1.2 p i.2).f c) :=
  isColimitCofanMkObjOfIsColimit (HomologicalComplex.eval B (up ℤ) c) _ _
    (W.toGradedObject.isColimitCofanMapObj _ p)

/-- The inverse comparison in one degree. -/
def iteratedTotalInv (W : HomologicalComplex₂ (CochainComplex B ℤ) (up ℤ) (up ℤ)) (n : ℤ) :
    ((outerTotal W).total (up ℤ)).X n ⟶ ((totalSlices W).total (up ℤ)).X n :=
  (outerTotal W).totalDesc fun p c h ↦ Cofan.IsColimit.desc (outerTotalIsColimit W p c) fun i ↦
    (slice W i.1.1).ιTotal (up ℤ) i.1.2 c (i.1.2 + c) rfl ≫
      (totalSlices W).ιTotal (up ℤ) i.1.1 (i.1.2 + c) n (by
        have h' : i.1.1 + i.1.2 = p := i.2
        change p + c = n at h
        change i.1.1 + (i.1.2 + c) = n
        omega)

lemma ι_iteratedTotalInv (W : HomologicalComplex₂ (CochainComplex B ℤ) (up ℤ) (up ℤ))
    {a b c r n p : ℤ} (h₁ : b + c = r) (h₂ : a + b = p) (h₃ : p + c = n) :
    (W.ιTotal (up ℤ) a b p h₂).f c ≫ (outerTotal W).ιTotal (up ℤ) p c n h₃ ≫
        iteratedTotalInv W n =
      (slice W a).ιTotal (up ℤ) b c r h₁ ≫
        (totalSlices W).ιTotal (up ℤ) a r n (show a + r = n by omega) := by
  subst h₁
  exact (whisker_eq _ ((outerTotal W).ι_totalDesc _ p c h₃)).trans
    (Cofan.IsColimit.fac (outerTotalIsColimit W p c) _ ⟨(a, b), h₂⟩)

/-- **The two total complexes of a tricomplex are isomorphic.** -/
def iteratedTotalAppIso (W : HomologicalComplex₂ (CochainComplex B ℤ) (up ℤ) (up ℤ)) :
    (totalSlices W).total (up ℤ) ≅ (outerTotal W).total (up ℤ) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      { hom := iteratedTotalHom W n
        inv := iteratedTotalInv W n
        hom_inv_id := total.hom_ext _ fun a r h ↦ total.hom_ext _ fun b c h' ↦ by
          change a + r = n at h
          change b + c = r at h'
          refine ((whisker_eq _ (Category.assoc _ _ _).symm).trans
            ((Category.assoc _ _ _).symm.trans
            ((eq_whisker (ι_iteratedTotalHom W h' h (p := a + b) rfl) _).trans
              ((Category.assoc _ _ _).trans
                (ι_iteratedTotalInv W h' rfl (show a + b + c = n by omega)))))).trans ?_
          exact (whisker_eq _ (Category.comp_id _)).symm
        inv_hom_id := total.hom_ext _ fun p c h ↦ by
          refine Cofan.IsColimit.hom_ext (outerTotalIsColimit W p c) _ _ fun ⟨⟨a, b⟩, h'⟩ ↦ ?_
          change p + c = n at h
          change a + b = p at h'
          refine ((whisker_eq _ (Category.assoc _ _ _).symm).trans
            ((Category.assoc _ _ _).symm.trans
            ((eq_whisker (ι_iteratedTotalInv W (r := b + c) rfl h' h) _).trans
              ((Category.assoc _ _ _).trans (ι_iteratedTotalHom W rfl _ h'))))).trans ?_
          exact (whisker_eq _ (Category.comp_id _)).symm })
    (iteratedTotalMap W).comm'

/-- The comparison, natural in the tricomplex. -/
def iteratedTotalIso :
    (totalFunctor B (up ℤ) (up ℤ) (up ℤ)).mapHomologicalComplex (up ℤ) ⋙
        totalFunctor B (up ℤ) (up ℤ) (up ℤ) ≅
      totalFunctor (CochainComplex B ℤ) (up ℤ) (up ℤ) (up ℤ) ⋙
        totalFunctor B (up ℤ) (up ℤ) (up ℤ) :=
  NatIso.ofComponents iteratedTotalAppIso fun {W W'} f ↦
    HomologicalComplex.hom_ext _ _ fun n ↦ total.hom_ext _ fun a r h ↦
      total.hom_ext _ fun b c h' ↦ by
        change a + r = n at h
        change b + c = r at h'
        refine ((whisker_eq _ ((Category.assoc _ _ _).symm.trans ((eq_whisker
          (ιTotal_map (totalSlices W) (totalSlices W')
            (((totalFunctor B (up ℤ) (up ℤ) (up ℤ)).mapHomologicalComplex (up ℤ)).map f)
              (up ℤ) a r n h) _).trans (Category.assoc _ _ _)))).trans
            ((Category.assoc _ _ _).symm.trans ((eq_whisker
              (ιTotal_map (slice W a) (slice W' a) (f.f a) (up ℤ) b c r h') _).trans
              ((Category.assoc _ _ _).trans (whisker_eq _
                (ι_iteratedTotalHom W' h' h (p := a + b) rfl)))))).trans ?_
        refine Eq.trans ?_ ((whisker_eq _ (Category.assoc _ _ _).symm).trans
          ((Category.assoc _ _ _).symm.trans ((eq_whisker
            (ι_iteratedTotalHom W h' h (p := a + b) rfl) _).trans ((Category.assoc _ _ _).trans
              (whisker_eq _ (ιTotal_map _ _ _ (up ℤ) (a + b) c n _)))))).symm
        refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
        exact eq_whisker (congrArg
          (fun g : (W.X a).X b ⟶ (HomologicalComplex₂.total W' (up ℤ)).X (a + b) ↦ g.f c)
          (ιTotal_map _ _ f (up ℤ) a b (a + b) rfl).symm) _

lemma iteratedTotalIso_hom_app_f (W : HomologicalComplex₂ (CochainComplex B ℤ) (up ℤ) (up ℤ))
    (n : ℤ) : (iteratedTotalIso.hom.app W).f n = iteratedTotalHom W n := rfl

instance : NatTrans.CommShift (iteratedTotalIso (B := B)).hom ℤ where
  shift_comm x := by
    ext W : 2
    refine HomologicalComplex.hom_ext _ _ fun n ↦ total.hom_ext _ fun a r h ↦
      total.hom_ext _ fun b c h' ↦ ?_
    change a + r = n at h
    change b + c = r at h'
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app]
    change (slice (W⟦x⟧) a).ιTotal (up ℤ) b c r h' ≫
        (totalSlices (W⟦x⟧)).ιTotal (up ℤ) a r n h ≫
          ((total.map ((((totalFunctor B (up ℤ) (up ℤ) (up ℤ)).mapHomologicalComplex
            (up ℤ)).commShiftIso x).hom.app W) (up ℤ)).f n ≫
              (totalShift₁Iso (totalSlices W) x).hom.f n) ≫ iteratedTotalHom W (n + x) =
      (slice (W⟦x⟧) a).ιTotal (up ℤ) b c r h' ≫
        (totalSlices (W⟦x⟧)).ιTotal (up ℤ) a r n h ≫ iteratedTotalHom (W⟦x⟧) n ≫
          (total.map (totalShift₁Iso W x).hom (up ℤ)).f n ≫
            (totalShift₁Iso (outerTotal W) x).hom.f n
    refine (whisker_eq _ ((Category.assoc _ _ _).symm.trans ((eq_whisker
      ((Category.assoc _ _ _).symm.trans ((eq_whisker (ιTotal_map (totalSlices (W⟦x⟧))
        ((shiftFunctor₁ B x).obj (totalSlices W)) ((((totalFunctor B (up ℤ) (up ℤ)
          (up ℤ)).mapHomologicalComplex (up ℤ)).commShiftIso x).hom.app W) (up ℤ) a r n h) _).trans
          ((Category.assoc _ _ _).trans
        ((Category.id_comp _).trans ((ι_totalShift₁Iso_hom_f (totalSlices W) x a r n h _ rfl _
          rfl).trans ((Category.id_comp _).trans (Category.comp_id _))))))) _)))).trans ?_
    refine (ι_iteratedTotalHom W (a := a + x) (p := a + b + x) h' _ (by omega)).trans ?_
    refine Eq.trans ?_ ((whisker_eq _ (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((eq_whisker
        (ι_iteratedTotalHom (W⟦x⟧) h' h (p := a + b) rfl) _).trans ((Category.assoc _ _ _).trans
          (whisker_eq _ ((Category.assoc _ _ _).symm.trans ((eq_whisker
            (ιTotal_map _ _ _ (up ℤ) (a + b) c n _) _).trans ((Category.assoc _ _ _).trans
              (whisker_eq _ ((ι_totalShift₁Iso_hom_f (outerTotal W) x (a + b) c n (by omega) _ rfl _
                rfl).trans ((Category.id_comp _).trans (Category.comp_id _)))))))))))).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine eq_whisker ?_ _
    exact (congrArg (fun g : (W.X (a + x)).X b ⟶
      (HomologicalComplex₂.total W (up ℤ)).X (a + b + x) ↦ g.f c)
      ((ι_totalShift₁Iso_hom_f W x a b (a + b) rfl _ rfl _ rfl).trans
        ((Category.id_comp _).trans (Category.comp_id _)))).symm

end Iso

section Totalisation

/-- Transformations totalise to transformations commuting with shifts. -/
instance {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    [∀ K : HomologicalComplex₂ D (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
    {F G : C ⥤ CochainComplex D ℤ} [F.Additive] [G.Additive] (α : F ⟶ G) :
    NatTrans.CommShift (totalisationMap α) ℤ := by
  have : NatTrans.CommShift (NatTrans.mapHomologicalComplex α (up ℤ)) ℤ := ⟨fun x => by
    ext K n
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      HomologicalComplex.comp_f]
    exact (Category.id_comp _).trans (Category.comp_id _).symm⟩
  infer_instance

/-- Composites of functors applied termwise commute with shifts. -/
instance {C D D' : Type*} [Category C] [Category D] [Category D'] [Preadditive C] [Preadditive D]
    [Preadditive D'] {F : C ⥤ D} {G : D ⥤ D'} {H : C ⥤ D'} [F.Additive] [G.Additive] [H.Additive]
    (e : F ⋙ G ≅ H) :
    NatTrans.CommShift (Functor.mapHomologicalComplexCompIso e (up ℤ)).hom ℤ where
  shift_comm x := by
    ext K n
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.commShiftIso_comp_hom_app, HomologicalComplex.comp_f]
    change (G.map (𝟙 _) ≫ 𝟙 _) ≫ e.hom.app _ = e.hom.app _ ≫ 𝟙 _
    rw [G.map_id, Category.comp_id, Category.comp_id]
    exact Category.id_comp _

variable {A₂ : Type*} [Category A₂] [Preadditive A₂]
  [∀ K : HomologicalComplex₂ A₂ (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  {A : Type*} [Category A] [Preadditive A]

/-- Additive functors preserving coproducts commute with totalisations compatibly with shifts. -/
instance {B' : Type*} [Category B'] [Preadditive B']
    [∀ K : HomologicalComplex₂ B' (up ℤ) (up ℤ), K.HasTotal (up ℤ)] (G : A₂ ⥤ B') [G.Additive]
    [∀ J : Type, PreservesColimitsOfShape (Discrete J) G] (Φ : A ⥤ CochainComplex A₂ ℤ)
    [Φ.Additive] : NatTrans.CommShift (totalisationMapIso G Φ).hom ℤ where
  shift_comm x := by
    ext K : 2
    refine HomologicalComplex.hom_ext _ _ fun n ↦ total.hom_ext _ fun a b h ↦ ?_
    change a + b = n at h
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app,
      Functor.commShiftIso_comp_hom_app]
    change (mapEntries G ((Φ.mapHomologicalComplex (up ℤ)).obj (K⟦x⟧))).ιTotal (up ℤ) a b n h ≫
        ((total.map ((((Φ ⋙ G.mapHomologicalComplex (up ℤ)).mapHomologicalComplex
          (up ℤ)).commShiftIso x).hom.app K) (up ℤ)).f n ≫
            (totalShift₁Iso (mapEntries G ((Φ.mapHomologicalComplex (up ℤ)).obj K)) x).hom.f n) ≫
          (totalMapComparison G ((Φ.mapHomologicalComplex (up ℤ)).obj K)).f (n + x) =
      (mapEntries G ((Φ.mapHomologicalComplex (up ℤ)).obj (K⟦x⟧))).ιTotal (up ℤ) a b n h ≫
        (totalMapComparison G ((Φ.mapHomologicalComplex (up ℤ)).obj (K⟦x⟧))).f n ≫
          G.map ((total.map (((Φ.mapHomologicalComplex (up ℤ)).commShiftIso x).hom.app K)
            (up ℤ)).f n ≫
              (totalShift₁Iso ((Φ.mapHomologicalComplex (up ℤ)).obj K) x).hom.f n) ≫
            𝟙 (G.obj ((HomologicalComplex₂.total
              ((Φ.mapHomologicalComplex (up ℤ)).obj K) (up ℤ)).X (n + x)))
    refine ((Category.assoc _ _ _).symm.trans (eq_whisker ((Category.assoc _ _ _).symm.trans
      ((eq_whisker (ιTotal_map _ _ _ (up ℤ) a b n h) _).trans ((Category.assoc _ _ _).trans
        ((Category.id_comp _).trans ((ι_totalShift₁Iso_hom_f (mapEntries G
          ((Φ.mapHomologicalComplex (up ℤ)).obj K)) x a b n h _ rfl _ rfl).trans
            ((Category.id_comp _).trans (Category.comp_id _))))))) _)).trans
      ((ι_totalMapComparison_f G _ (a + x) b (n + x) (show a + x + b = n + x by omega)).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (((eq_whisker (ι_totalMapComparison_f G
      ((Φ.mapHomologicalComplex (up ℤ)).obj (K⟦x⟧)) a b n h) _).trans
        ((whisker_eq _ (Category.comp_id _)).trans (G.map_comp _ _).symm)))).symm
    refine congrArg G.map (Eq.symm ?_)
    exact (Category.assoc _ _ _).symm.trans ((eq_whisker (ιTotal_map _ _ _ (up ℤ) a b n h) _).trans
      ((Category.assoc _ _ _).trans ((Category.id_comp _).trans
        ((ι_totalShift₁Iso_hom_f ((Φ.mapHomologicalComplex (up ℤ)).obj K) x a b n h _ rfl _
          rfl).trans ((Category.id_comp _).trans (Category.comp_id _))))))

/-- **A composite of totalisations is a totalisation.** -/
def totalisationTotalisationIso [∀ J : Type, HasColimitsOfShape (Discrete J) B]
    (Γ₁ : A ⥤ CochainComplex A₂ ℤ) [Γ₁.Additive] (Γ₂ : A₂ ⥤ CochainComplex B ℤ) [Γ₂.Additive]
    [∀ J : Type, PreservesColimitsOfShape (Discrete J) Γ₂] :
    totalisation Γ₁ ⋙ totalisation Γ₂ ≅ totalisation (Γ₁ ⋙ totalisation Γ₂) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (totalisationMapIso Γ₂ Γ₁).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ iteratedTotalIso.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso (Functor.associator _ _ _) (up ℤ)) _

instance [∀ J : Type, HasColimitsOfShape (Discrete J) B]
    (Γ₁ : A ⥤ CochainComplex A₂ ℤ) [Γ₁.Additive] (Γ₂ : A₂ ⥤ CochainComplex B ℤ) [Γ₂.Additive]
    [∀ J : Type, PreservesColimitsOfShape (Discrete J) Γ₂] :
    NatTrans.CommShift (totalisationTotalisationIso Γ₁ Γ₂).hom ℤ := by
  dsimp only [totalisationTotalisationIso, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom]
  infer_instance

end Totalisation

end HomologicalComplex₂
