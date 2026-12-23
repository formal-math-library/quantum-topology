import Canon.Bridge.Proofs.DerivedGeometry.SupportedCoherentStable
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DenseTransport
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.RightExactInclusion
import Canon.InfinityCat.FibrewiseIndCompletion
import Canon.Lemmas.InfinityCat.StableSections.RightExact

/-!
# Restriction of supported coherent sheaves to ind-coherent sections is right exact

The fibre of the family of supported coherent modules over an affine smooth over a prestack is a
full subcategory of the modules over its algebra, and restriction of sheaves to it followed by this
inclusion is evaluation.  So restriction keeps finite colimits when evaluation detects colimits of
quasi-coherent sheaves, the inclusion in a fibrewise Ind-completion keeps them on each fibre, and
colimits of coCartesian sections are taken pointwise.

## Main results

* `DerivedGeometry.Prestack.exists_isFullInclusion_supportedModulesFibre`
* `DerivedGeometry.Prestack.isRightExact_supportedRestrictionAt`
* `DerivedGeometry.Prestack.isRightExact_of_restriction_eq`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} (N : SupportCondition Y)
  (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)

/-- The fibre of the supported coherent modules over an affine smooth over a prestack is a full
part of the modules over its algebra. -/
theorem exists_isFullInclusion_supportedModulesFibre :
    ∃ j : (InfinityCat.fibre (supportedModulesProj Y N) y : SSet.{u + 1}) ⟶
        (underlying (modProj ((dgPoints.algebra Y).app _ y.1)) : SSet.{u + 1}),
      SSet.IsFullInclusion j ∧
      j ≫ (underlying _).ι ≫ (Mod _).ι = (InfinityCat.fibre (supportedModulesProj Y N) y).ι ≫
        (supportedModules Y N).ι ≫ modulesOverPoints.module Y := by
  let p := supportedModulesProj Y N
  have hpt : (InfinityCat.fibre p y).ι ≫ (supportedModules Y N).ι ≫ modulesOverPoints.proj Y =
      SSet.const y.1 :=
    ((congrArg ((InfinityCat.fibre p y).ι ≫ ·) (Subcomplex.lift_ι _ _).symm).trans
      (Category.assoc _ _ _).symm).trans
        ((congrArg (· ≫ (smoothPoints Y).ι) (fibre_ι_comp p y)).trans (const_comp _ _))
  let b := (InfinityCat.fibre p y).ι ≫ (supportedModules Y N).ι ≫ modulesOverPoints.module Y
  have halg : b ≫ moduleFamilyToAlgebra k = SSet.const ((dgPoints.algebra Y).app _ y.1) := by
    refine Eq.trans (?_ : _ = ((InfinityCat.fibre p y).ι ≫ (supportedModules Y N).ι ≫
      modulesOverPoints.proj Y) ≫ dgPoints.algebra Y)
      ((congrArg (· ≫ dgPoints.algebra Y) hpt).trans (const_comp _ _))
    ext d x
    exact x.1.1.2.1.symm
  let j₀ : (InfinityCat.fibre p y : SSet.{u + 1}) ⟶ Mod ((dgPoints.algebra Y).app _ y.1) :=
    Subcomplex.lift b (InfinityCat.range_le_fibre _ _ _ halg)
  have hfst : ∀ {d} (x : (InfinityCat.fibre p y : SSet.{u + 1}).obj d),
      x.1.1.1.1 = (SSet.const y.1 : (InfinityCat.fibre p y : SSet.{u + 1}) ⟶ _).app d x :=
    fun {d} (x : (InfinityCat.fibre (supportedModulesProj Y N) y : SSet.{u + 1}).obj d) =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app hpt d) x :)
  have hj : Subcomplex.range j₀ ≤ underlying (modProj ((dgPoints.algebra Y).app _ y.1)) := by
    rintro d _ ⟨x, rfl⟩
    exact x.1.1.2.2
  let j := Subcomplex.lift j₀ hj
  refine ⟨j, ⟨?_, fun {T} f hf => ?_⟩, ?_⟩
  · have : ∀ d, Mono (j.app d) := fun d => by
      refine (mono_iff_injective _).2 fun x x' h => ?_
      refine Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext ((hfst x).trans (hfst x').symm) ?_)))
      exact congrArg (fun z => z.1.1) h
    exact NatTrans.mono_of_mono_app j
  · let g := lift (SSet.const y.1 : T ⟶ (dgPoints Y : SSet.{u + 1}))
      (f ≫ (underlying _).ι ≫ (Mod _).ι)
    have hg : Subcomplex.range g ≤ modulesOverPoints Y := by
      rintro d _ ⟨t, rfl⟩
      refine ⟨?_, (f.app d t).2⟩
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp (moduleFamilyToAlgebra k)
        ((dgPoints.algebra Y).app _ y.1)) d) (f.app d t).1).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app
            (const_comp (X := T) y.1 (dgPoints.algebra Y)) d) t).symm |>.symm
    have hg' : Subcomplex.range (Subcomplex.lift g hg) ≤ supportedModules Y N := by
      refine le_inf ?_ (range_le_fullSubcomplex _ fun t => ?_)
      · rintro d _ ⟨t, rfl⟩
        exact (smoothPoints Y).map (SimplexCategory.const d.unop ⦋0⦌ 0).op y.2
      · obtain ⟨s, hs⟩ := hf t
        have e : s.1.1 = (Subcomplex.lift g hg).app _ t :=
          Subtype.ext (Prod.ext ((hfst s).trans (SSet.const_app_vertex y.1 s)|>.trans
            (SSet.const_app_vertex y.1 t).symm) (congrArg (fun z => z.1.1) hs))
        exact Set.mem_of_eq_of_mem e.symm ((vertex_mem_fullSubcomplex_iff _).1 s.1.2.2)
    refine ⟨Subcomplex.lift (Subcomplex.lift (Subcomplex.lift g hg) hg')
      (InfinityCat.range_le_fibre _ _ _ ?_), ?_⟩
    · rw [← cancel_mono (smoothPoints Y).ι]
      refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _))).trans ?_
      exact (const_comp (X := T) y (smoothPoints Y).ι).symm
    · ext d t
      rfl
  · exact (Subcomplex.lift_ι_assoc _ _ _).trans (Subcomplex.lift_ι _ _)

/-- Restriction of a supported coherent sheaf to one affine smooth over a prestack. -/
noncomputable def supportedRestrictionAt :
    (supportedCoherent Y N : SSet.{u + 1}) ⟶
      (InfinityCat.fibre (supportedModulesProj Y N) y : SSet.{u + 1}) :=
  Subcomplex.lift (lift (SSet.const y) (𝟙 _) ≫ supportedRestriction Y N)
    (InfinityCat.range_le_fibre _ _ _ (by
      rw [Category.assoc, supportedRestriction_proj, lift_fst]))

/-- Restriction at an affine followed by the inclusion in the modules is evaluation. -/
theorem supportedRestrictionAt_module :
    supportedRestrictionAt N y ≫ (InfinityCat.fibre (supportedModulesProj Y N) y).ι ≫
        (supportedModules Y N).ι ≫ modulesOverPoints.module Y =
      ((supportedCoherent Y N).ι ≫ underlyingEvaluation Y y.1) ≫ (underlying _).ι ≫ (Mod _).ι := by
  have hl : lift (SSet.const y) (𝟙 (supportedCoherent Y N : SSet.{u + 1})) ≫
      ((smoothPoints Y).ι ⊗ₘ (supportedCoherent Y N).ι) =
        (supportedCoherent Y N).ι ≫ lift (SSet.const y.1) (𝟙 _) := by
    rw [lift_map, Category.id_comp, comp_lift, Category.comp_id]
    exact congrArg (lift · _) ((const_comp _ _).trans (comp_const _ _).symm)
  have hev : underlyingEvaluation Y y.1 ≫ (underlying _).ι ≫ (Mod _).ι =
      lift (SSet.const y.1) (𝟙 _) ≫ qcohEvaluation Y := by
    refine (Subcomplex.lift_ι_assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg ((QCoh Y).ι ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_
    rw [qcohEvaluation, MonoidalClosed.uncurry_natural_left, coCartesianSectionsEval]
    rfl
  rw [Category.assoc, hev, ← reassoc_of% hl]
  refine (Subcomplex.lift_ι_assoc _ _ _).trans ((Category.assoc _ _ _).trans
    (congrArg (lift (SSet.const y) (𝟙 _) ≫ ·) ?_))
  refine (Subcomplex.lift_ι_assoc _ _ _).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ?_))
  exact (Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _)

/-- A corestriction of restriction has at each affine the value of restriction there. -/
theorem coCartesianSectionsEval_of_restriction_eq {Z : SSet.{u + 1}}
    {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})} {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z}
    {Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
      (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})}
    (hΘ : Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
      MonoidalClosed.curry (supportedRestriction Y N ≫ i)) :
    Θ ≫ coCartesianSectionsEval q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) y =
      supportedRestrictionAt N y ≫ (InfinityCat.fibre (supportedModulesProj Y N) y).ι ≫ i := by
  rw [supportedRestrictionAt, Subcomplex.lift_ι_assoc, coCartesianSectionsEval, Category.assoc]
  refine Eq.trans ?_ ((congrArg (fun φ => lift (SSet.const y) (𝟙 _) ≫ φ)
    ((MonoidalClosed.uncurry_curry _).symm.trans (congrArg MonoidalClosed.uncurry hΘ.symm)))).symm
  rw [MonoidalClosed.uncurry_natural_left Θ, ← Category.assoc, ← Category.assoc, comp_lift,
    lift_whiskerLeft, comp_const, Category.id_comp, Category.comp_id]

section

variable [Quasicategory (supportedCoherent Y N : SSet.{u + 1})]
  [Quasicategory (QCoh Y : SSet.{u + 1})]
  (hι : SSet.IsRightExact (supportedCoherent Y N).ι)
  (hdet : ∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n))
    (d : K ⊗ Δ[1] ⟶ (QCoh Y : SSet.{u + 1})) (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌),
    ι₁ ≫ d = const x → (InfinityCat.IsColimitCocone d x ↔
      ∀ z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
        InfinityCat.IsColimitCocone (d ≫ underlyingEvaluation Y z)
          ((underlyingEvaluation Y z).app _ x)))

include hι hdet

/-- **Restriction of supported coherent sheaves to an affine is right exact.** -/
theorem isRightExact_supportedRestrictionAt
    [Quasicategory (InfinityCat.fibre (supportedModulesProj Y N) y : SSet.{u + 1})] :
    SSet.IsRightExact (supportedRestrictionAt N y) := by
  have : Quasicategory (underlying (modProj ((dgPoints.algebra Y).app _ y.1)) : SSet.{u + 1}) :=
    (isStableCategory_underlying_modProj (k := k)).quasicategory
  obtain ⟨j, hj, hjι⟩ := exists_isFullInclusion_supportedModulesFibre N y
  have hr : supportedRestrictionAt N y ≫ j =
      (supportedCoherent Y N).ι ≫ underlyingEvaluation Y y.1 := by
    rw [← cancel_mono (underlying _).ι, ← cancel_mono (Mod _).ι]
    simp only [Category.assoc]
    rw [hjι]
    exact (supportedRestrictionAt_module N y).trans (Category.assoc _ _ _)
  refine (isRightExact_iff_isColimitCocone _).2 fun L _ h x hh =>
    IsColimitCocone.of_fullInclusion hj ?_
  have hx := (isRightExact_iff_isColimitCocone _).1 hι L h x hh
  have hL : ∀ n, Small.{u} (L.obj n) := fun n => Countable.toSmall _
  have := (hdet L hL _ _ hx.choose).1 hx y.1
  have e : (supportedRestrictionAt N y ≫ j).app _ x =
      ((supportedCoherent Y N).ι ≫ underlyingEvaluation Y y.1).app _ x :=
    congrArg (fun φ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
      (underlying (modProj ((dgPoints.algebra Y).app _ y.1)) : SSet.{u + 1}) => φ.app _ x) hr
  exact cast (congrArg₂ InfinityCat.IsColimitCocone
    (((Category.assoc _ _ _).trans (congrArg (h ≫ ·) hr.symm)).trans (Category.assoc _ _ _).symm)
    e.symm) this

/-- **Restriction of supported coherent sheaves to the ind-coherent sections is right exact.**
A functor into the coCartesian sections of a fibrewise Ind-completion of the supported coherent
modules whose family is the restriction is right exact, when the fibres have finite colimits and
the transports preserve them. -/
theorem isRightExact_of_restriction_eq {Z : SSet.{u + 1}}
    [Quasicategory (smoothPoints Y : SSet.{u + 1})] [Quasicategory Z]
    {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})}
    {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z}
    (hi : IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i)
    [Quasicategory (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
      SSet.{u + 1})]
    (hcol : ∀ (L : SSet.{u + 1}) [L.Finite] (s : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌),
      HasColimitsOfShape L (InfinityCat.fibre q s : SSet.{u + 1}))
    (hF : ∀ (L : SSet.{u + 1}) [L.Finite] {s t : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌}
      (f : Edge s t), ∃ F, IsAssociatedFunctor q f F ∧ PreservesColimitsOfShape L F)
    {Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
      (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})}
    (hΘ : Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
      MonoidalClosed.curry (supportedRestriction Y N ≫ i)) :
    SSet.IsRightExact Θ := by
  obtain ⟨-, hq, -, ⟨h, hind⟩, -⟩ := hi
  have hq' : ∀ s, Quasicategory (InfinityCat.fibre q s : SSet.{u + 1}) :=
    fun s => (hind s).choose_spec.choose
  let g := fst (smoothPoints Y : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})
  refine isRightExact_coCartesianSections_of_values (M := 𝟙 _) hq (Category.comp_id _).symm hcol hF
    (fun z => Subcomplex.lift (coCartesianSectionsEval q g z)
      (InfinityCat.range_le_fibre _ _ _ ((coCartesianSectionsEval_comp q g z).trans
        (lift_fst _ _)))) (fun z => Subcomplex.lift_ι _ _) fun z => ?_
  have : Quasicategory (InfinityCat.fibre (supportedModulesProj Y N) z : SSet.{u + 1}) :=
    (hind z).choose
  have hfac : Θ ≫ Subcomplex.lift (coCartesianSectionsEval q g z)
      (InfinityCat.range_le_fibre _ _ _ ((coCartesianSectionsEval_comp q g z).trans
        (lift_fst _ _))) = supportedRestrictionAt N z ≫ InfinityCat.fibreMap i h z := by
    rw [← cancel_mono (InfinityCat.fibre q z).ι, Category.assoc, Category.assoc, Subcomplex.lift_ι,
      InfinityCat.fibreMap, Subcomplex.lift_ι]
    exact coCartesianSectionsEval_of_restriction_eq N z hΘ
  exact hfac ▸ (isRightExact_comp (isRightExact_supportedRestrictionAt N z hι hdet)
    ((hind z).isRightExact fun L _ => hcol L z))

end

end DerivedGeometry.Prestack
