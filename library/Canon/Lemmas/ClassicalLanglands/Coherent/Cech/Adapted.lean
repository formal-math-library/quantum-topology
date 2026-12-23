import Canon.Lemmas.Algebra.Homology.AlternatingCech.Splitting
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.ComplexResolution
import Mathlib.CategoryTheory.Shift.Basic

/-!
# Čech resolutions are acyclic for sections over every open

The augmentation of the Čech resolution of a Čech resolution stays a quasi-isomorphism on sections
over every open, affine or not: this is clear for a complex supported in a member of the cover, and
a Čech resolution is a finite degreewise split extension of such complexes.

## Main results

* `Scheme.Modules.quasiIso_sections_cechUnit_of_restrict_bijective`
* `Scheme.Modules.quasiIso_sections_cechUnit_cechFunctor`
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

variable {ι : Type} [LinearOrder ι] [Fintype ι] (U : ι → X.Opens)
  [∀ s : Finset ι, QuasiCompact (s.inf U).ι]

/-- If the sections of every term do not change by intersection with `U j`, the augmentation is a
quasi-isomorphism on sections over every open. -/
theorem quasiIso_sections_cechUnit_of_restrict_bijective (K : CochainComplex (qcProp
    X).FullSubcategory ℤ) (j : ι)
    (hK : ∀ n (V : X.Opens), Function.Bijective ((K.X n).obj.res (inf_le_left : V ⊓ U j ≤ V)))
    (V : X.Opens) :
    QuasiIso (((affineSections V).mapHomologicalComplex (.up ℤ)).map ((cechUnit U).app K)) := by
  let F := affineSections (X := X) V
  let G := (qcCechComplexSystem U).obj K
  let e : K ⟶ G.obj ∅ := (Functor.mapHomologicalComplexIdIso _ (.up ℤ)).inv.app K ≫
    (NatTrans.mapHomologicalComplex (qcCechEmptyUnit U) (.up ℤ)).app K
  have : IsIso ((F.mapHomologicalComplex (.up ℤ)).map e) := by
    have (n : ℤ) : IsIso (((F.mapHomologicalComplex (.up ℤ)).map e).f n) := by
      have : e.f n = (qcCechEmptyUnit U).app (K.X n) := Category.id_comp _
      rw [Functor.mapHomologicalComplex_map_f, this, ConcreteCategory.isIso_iff_bijective]
      exact bijective_extendUnit_empty U (K.X n).obj V
    exact HomologicalComplex.Hom.isIso_of_components _
  have (s : Finset ι) : IsIso (FinsetComplex.trans (G ⋙ F.mapHomologicalComplex (.up ℤ))
      (Finset.subset_insert j s)) := by
    have (n : ℤ) : IsIso ((FinsetComplex.trans (G ⋙ F.mapHomologicalComplex (.up ℤ))
        (Finset.subset_insert j s)).f n) := by
      let M := (K.X n).obj
      have hm : (insert j s).inf U ≤ s.inf U := Finset.inf_mono (Finset.subset_insert j s)
      have he : (insert j s).inf U ⊓ V = (s.inf U ⊓ V) ⊓ U j := by
        rw [Finset.inf_insert]; ac_rfl
      rw [ConcreteCategory.isIso_iff_bijective]
      have h : (fun x ↦ extendEquiv ((insert j s).inf U) M V ((extendMap hm M).app V x)) =
          M.res he.le ∘ M.res inf_le_left ∘ extendEquiv (s.inf U) M V := funext fun x ↦ by
        simp only [Function.comp_apply]
        rw [extendEquiv_map, res_res]
      have hb : Function.Bijective (M.res he.le) :=
        ⟨res_injective_of_le _ he.ge,
          fun y ↦ ⟨M.res he.ge y, (res_res _ _ _).trans (res_self y)⟩⟩
      have := hb.comp ((hK n (s.inf U ⊓ V)).comp (extendEquiv (s.inf U) M V).bijective)
      rw [← h] at this
      exact (Function.Bijective.of_comp_iff' (extendEquiv _ M V).bijective _).1 this
    exact HomologicalComplex.Hom.isIso_of_components _
  have : QuasiIso (AlternatingCech.augmentation (G ⋙ F.mapHomologicalComplex (.up ℤ))) :=
    (inferInstance : QuasiIso (AlternatingCech.contractionEquiv
      (G ⋙ F.mapHomologicalComplex (.up ℤ)) j).hom)
  have : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map (AlternatingCech.augmentation G)) := by
    rw [← quasiIso_iff_comp_right _
      (AlternatingCech.mapTotalIso F (AlternatingCech.isUpperFamily_nonemptyFamily ι) G).hom,
      AlternatingCech.map_augmentation_mapTotalIso]
    infer_instance
  have h : (cechUnit U).app K = e ≫ AlternatingCech.augmentation G :=
    (Category.assoc _ _ _).symm
  rw [h, Functor.map_comp]
  infer_instance

omit [LinearOrder ι] [Fintype ι] [∀ s : Finset ι, QuasiCompact (s.inf U).ι] in
/-- An extension from an intersection containing `U j` as a factor is supported in `U j`. -/
lemma bijective_res_extendOpen {s : Finset ι} {j : ι} (hj : j ∈ s) (M : X.Modules) (V : X.Opens) :
    Function.Bijective ((extendOpen (s.inf U) M).res (inf_le_left : V ⊓ U j ≤ V)) := by
  have hle : s.inf U ⊓ V ≤ s.inf U ⊓ (V ⊓ U j) :=
    le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans (Finset.inf_le hj)))
  have hle' : s.inf U ⊓ (V ⊓ U j) ≤ s.inf U ⊓ V := inf_le_inf_left _ inf_le_left
  refine ⟨fun x y hxy ↦ (extendEquiv _ M V).injective (res_injective_of_le hle' hle ?_),
    fun y ↦ ⟨(extendEquiv _ M V).symm (M.res hle (extendEquiv _ M _ y)),
      (extendEquiv _ M _).injective ?_⟩⟩
  · have := congrArg (extendEquiv _ M _) hxy
    rwa [extendEquiv_res, extendEquiv_res] at this
  · rw [extendEquiv_res, AddEquiv.apply_symm_apply, res_res]
    exact res_self _

/-- The Čech functor keeps degreewise split sequences short exact on sections. -/
lemma shortExact_map_cechFunctor_sections {V : X.Opens} {S : ShortComplex (CochainComplex (qcProp
    X).FullSubcategory ℤ)}
    (hS : ∀ n, (S.map (HomologicalComplex.eval (qcProp X).FullSubcategory (ComplexShape.up ℤ)
      n)).Splitting)
    (w : ((affineSections (X := X) V).mapHomologicalComplex (.up ℤ)).map ((cechFunctor U).map S.f) ≫
      ((affineSections V).mapHomologicalComplex (.up ℤ)).map ((cechFunctor U).map S.g) = 0) :
    (ShortComplex.mk _ _ w).ShortExact := by
  let L (s : Finset ι) := (qcCechSystem U).flip.obj s
  let σ (s : Finset ι) (p : ℤ) := (hS p).map (L s)
  have w' : (AlternatingCech.totalFunctor (AlternatingCech.isUpperFamily_nonemptyFamily ι)).map
      ((qcCechComplexSystem U).map S.f) ≫
      (AlternatingCech.totalFunctor (AlternatingCech.isUpperFamily_nonemptyFamily ι)).map
      ((qcCechComplexSystem U).map S.g) = 0 := by
    rw [← Functor.map_comp, ← Functor.map_comp, S.zero]
    exact HomologicalComplex.hom_ext _ _ fun n ↦ AlternatingCech.hom_ext fun s _ p _ ↦ by
      change AlternatingCech.mapObj _ _ n ≫ _ = 0 ≫ _
      rw [AlternatingCech.mapObj_proj, zero_comp]
      change _ ≫ (L s).map 0 = 0
      rw [(L s).map_zero, comp_zero]
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  exact ((AlternatingCech.totalSplitting (AlternatingCech.isUpperFamily_nonemptyFamily ι)
    (w := w') (fun s p ↦ (σ s p).r) (fun s p ↦ (σ s p).s) (fun s p ↦ (σ s p).f_r)
    (fun s p ↦ (σ s p).s_g) (fun s p ↦ (σ s p).id) n).map (affineSections V)).shortExact

/-- The property of a complex that the augmentation is a quasi-isomorphism on sections passes to
degreewise split extensions. -/
lemma quasiIso_sections_cechUnit_of_splitting {S : ShortComplex (CochainComplex (qcProp
    X).FullSubcategory ℤ)}
    (hS : ∀ n, (S.map (HomologicalComplex.eval (qcProp X).FullSubcategory (ComplexShape.up ℤ)
      n)).Splitting) {V : X.Opens}
    (h₁ : QuasiIso (((affineSections V).mapHomologicalComplex (.up ℤ)).map ((cechUnit U).app S.X₁)))
    (h₃ : QuasiIso (((affineSections V).mapHomologicalComplex (.up ℤ)).map ((cechUnit U).app
      S.X₃))) :
    QuasiIso (((affineSections V).mapHomologicalComplex (.up ℤ)).map ((cechUnit U).app S.X₂)) := by
  let Φ := (affineSections V).mapHomologicalComplex (.up ℤ)
  have w : Φ.map ((cechFunctor U).map S.f) ≫ Φ.map ((cechFunctor U).map S.g) = 0 := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
    change (affineSections V).map _ ≫ (affineSections V).map _ = 0
    rw [← Functor.map_comp, ← HomologicalComplex.comp_f, ← Functor.map_comp, S.zero]
    change (affineSections V).map (AlternatingCech.mapObj _ _ n) = 0
    have : AlternatingCech.mapObj (AlternatingCech.nonemptyFamily ι)
        ((qcCechComplexSystem U).map (0 : S.X₁ ⟶ S.X₃)) n = 0 :=
      AlternatingCech.hom_ext fun s _ p _ ↦ by
        rw [AlternatingCech.mapObj_proj, zero_comp]
        change _ ≫ ((qcCechSystem U).flip.obj s).map 0 = 0
        rw [Functor.map_zero, comp_zero]
    rw [this, Functor.map_zero]
  have e₁₂ := (cechUnit U).naturality S.f
  have e₂₃ := (cechUnit U).naturality S.g
  let φ : S.map Φ ⟶ ShortComplex.mk _ _ w :=
    { τ₁ := Φ.map ((cechUnit U).app S.X₁)
      τ₂ := Φ.map ((cechUnit U).app S.X₂)
      τ₃ := Φ.map ((cechUnit U).app S.X₃)
      comm₁₂ := (Φ.map_comp _ _).symm.trans ((congrArg Φ.map e₁₂).symm.trans (Φ.map_comp _ _))
      comm₂₃ := (Φ.map_comp _ _).symm.trans ((congrArg Φ.map e₂₃).symm.trans (Φ.map_comp _ _)) }
  exact AlternatingCech.quasiIso_τ₂_of_shortExact φ
    (HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
      ((hS n).map (affineSections V)).shortExact)
    (shortExact_map_cechFunctor_sections U hS w) h₁ h₃

/-- **Totalisations of supported systems are adapted to sections**: for a system of complexes
over an upper family whose members are supported in members of the cover, the augmentation of the
Čech resolution of the total complex is a quasi-isomorphism on sections over every open. -/
theorem quasiIso_sections_cechUnit_total {F : Finset (Finset ι)}
    (hF : AlternatingCech.IsUpperFamily F)
    (G : Finset ι ⥤ CochainComplex (qcProp X).FullSubcategory ℤ)
    (hG : ∀ s ∈ F, ∃ j, ∀ n (W : X.Opens),
      Function.Bijective (((G.obj s).X n).obj.res (inf_le_left : W ⊓ U j ≤ W)))
    (V : X.Opens) :
    QuasiIso (((affineSections V).mapHomologicalComplex (.up ℤ)).map
      ((cechUnit U).app (AlternatingCech.total G hF))) := by
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    rcases F.eq_empty_or_nonempty with rfl | hne'
    · have hz (p : ℤ) : IsZero ((AlternatingCech.total G hF).X p) :=
        (IsZero.iff_id_eq_zero _).2
          (AlternatingCech.hom_ext fun s hs ↦ absurd hs (Finset.notMem_empty s))
      rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
      · have hz' (p : ℤ) : IsZero (((cechFunctor U).obj (AlternatingCech.total G hF)).X p) :=
          (IsZero.iff_id_eq_zero _).2 (AlternatingCech.hom_ext fun s hs ↦
            absurd (AlternatingCech.mem_nonemptyFamily.1 hs) fun ⟨a, _⟩ ↦ isEmptyElim a)
        have (p : ℤ) : IsIso ((((affineSections V).mapHomologicalComplex (.up ℤ)).map
            ((cechUnit U).app (AlternatingCech.total G hF))).f p) :=
          ⟨0, ((affineSections V).map_isZero (hz p)).eq_of_src _ _,
            ((affineSections V).map_isZero (hz' p)).eq_of_src _ _⟩
        have := HomologicalComplex.Hom.isIso_of_components
          (((affineSections V).mapHomologicalComplex (.up ℤ)).map
            ((cechUnit U).app (AlternatingCech.total G hF)))
        infer_instance
      · refine quasiIso_sections_cechUnit_of_restrict_bijective U _ j (fun p W ↦ ?_) V
        have h (W : X.Opens) (x : (affineSections W).obj ((AlternatingCech.total G hF).X p)) :
            x = 0 :=
          congr($(((affineSections W).map_isZero (hz p)).eq_of_src (𝟙 _) 0) x)
        exact ⟨fun x y _ ↦ (h W x).trans (h W y).symm, fun y ↦ ⟨0, (map_zero _).trans (h _ y).symm⟩⟩
    · obtain ⟨s, hs, hmin⟩ := F.exists_min_image Finset.card hne'
      refine quasiIso_sections_cechUnit_of_splitting U
        (S := AlternatingCech.levelSequence G hF hmin)
        (AlternatingCech.levelSplitting G hF hs hmin) ?_ ?_
      · exact ih _ (hn ▸ Finset.card_erase_lt_of_mem hs) (AlternatingCech.isUpperFamily_erase hF hmin)
          (fun t ht ↦ hG t (Finset.mem_of_mem_erase ht)) rfl
      · obtain ⟨j, hj⟩ := hG s hs
        exact quasiIso_sections_cechUnit_of_restrict_bijective U _ j
          (fun p W ↦ hj (p + ((1 : ℤ) - s.card)) W) V

/-- **Čech resolutions are adapted to sections**: the augmentation of the Čech resolution of a
Čech resolution is a quasi-isomorphism on sections over every open. -/
theorem quasiIso_sections_cechUnit_cechFunctor (K : CochainComplex (qcProp X).FullSubcategory ℤ)
    (V : X.Opens) :
    QuasiIso (((affineSections V).mapHomologicalComplex (.up ℤ)).map
      ((cechUnit U).app ((cechFunctor U).obj K))) := by
  refine quasiIso_sections_cechUnit_total U (AlternatingCech.isUpperFamily_nonemptyFamily ι) _
    (fun s hs ↦ ?_) V
  obtain ⟨j, hj⟩ := AlternatingCech.mem_nonemptyFamily.1 hs
  exact ⟨j, fun n W ↦ bijective_res_extendOpen U hj (K.X n).obj W⟩

end AlgebraicGeometry.Scheme.Modules
