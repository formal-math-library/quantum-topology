/-
Pushforwards of modules supported where the projection is an isomorphism.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Pushforward
import Canon.Lemmas.Algebra.Homology.AlternatingCech.ExtendEmpty
import Canon.Lemmas.Algebra.Homology.AlternatingCech.LocalizationCover
import Canon.Lemmas.Algebra.Homology.AlternatingCech.MapAugmentation
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackSections

/-!
# Pushforwards of modules cut out of the second factor by a cover

Let a module `L` on the second factor map compatibly to the restrictions of a module `M` on a
product.  If on every open the sums of weights of these restrictions are localisations of that of
`L` at products of functions generating the unit ideal with an annihilator of `L`, then the derived
pushforward of `M` is `L`, in degree zero.

## Main results

* `GradedRingDiagram.quasiIso_of_totFunctor`
* `GradedRingDiagram.nonempty_derivedPushforwardSnd_single_iso`
-/

open CategoryTheory Limits HomologicalComplex ComplexShape

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

section Test

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

/-- Quasi-isomorphisms are tested on the sums of weights. -/
theorem quasiIso_of_totFunctor {K L : CochainComplex X.Modules ℤ} (f : K ⟶ L)
    (h : ∀ U, QuasiIso (((totFunctor U).mapHomologicalComplex (up ℤ)).map f)) : QuasiIso f := by
  refine ⟨fun i => ?_⟩
  rw [quasiIsoAt_iff]
  let φ := (shortComplexFunctor X.Modules (up ℤ) i).map f
  let γ : ShortComplex.LeftHomologyMapData φ _ _ :=
    ShortComplex.leftHomologyMapData φ (K.sc i).leftHomologyData (L.sc i).leftHomologyData
  refine γ.quasiIso_iff.2 ?_
  refine isIso_of_bijective_totMap _ fun U => ?_
  have hU : ShortComplex.QuasiIso ((totFunctor U).mapShortComplex.map φ) := by
    have := ((h U).quasiIsoAt i)
    rwa [quasiIsoAt_iff] at this
  have := (γ.quasiIso_map_iff (totFunctor U)).1 hU
  exact (ConcreteCategory.isIso_iff_bijective _).1 this

end Test

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Y : GradedRingDiagram Q}

/-- The system of a module in one degree is that of the module, in that degree. -/
def systemSingleIso (M : (X.prod Y).Modules) :
    (AlternatingCech.system (sndSystem (X := X) (Y := Y) chartPos fun hS h => chartPos_mono hS h)).obj
        ((single (X.prod Y).Modules (up ℤ) 0).obj M) ≅
      (sndSystem chartPos fun hS h => chartPos_mono hS h).obj M ⋙ single Y.Modules (up ℤ) 0 :=
  NatIso.ofComponents
    (fun S => (singleMapHomologicalComplex
      (sndSystem (X := X) (Y := Y) chartPos (fun hS h => chartPos_mono hS h) ⋙
        (evaluation _ _).obj S) (up ℤ) 0).app M)
    fun {S T} f => hom_ext _ _ fun p => by
      by_cases hp : p = 0
      · subst hp
        show ((sndSystem chartPos fun hS h => chartPos_mono hS h).obj _).map f ≫ _ =
          _ ≫ ((single Y.Modules (up ℤ) 0).map _).f 0
        simp [singleMapHomologicalComplex, single_map_f_self]
        rfl
      · exact (isZero_single_obj_X (up ℤ) 0 _ p hp).eq_of_tgt _ _

omit [LinearOrder ι] in
/-- The system vanishes at the empty set. -/
theorem isZero_sndObj_empty (M : (X.prod Y).Modules) :
    IsZero (sndObj chartPos M (∅ : Finset ι)) :=
  CategoryTheory.Linear.RightModule.isZero_of_valueAt fun _ => ModuleCat.isZero_iff_subsingleton.2
    ⟨fun _ _ => funext fun h => absurd h.down Finset.not_nonempty_empty⟩

/-- A map isomorphic to a localisation is one. -/
theorem isLocalizedModule_of_iso {B : Type} [CommRing B] (T : Submonoid B)
    {M M' N N' : ModuleCat.{0} B} (f : M ⟶ N) (a : M' ≅ M) (b : N ≅ N')
    [IsLocalizedModule T f.hom] : IsLocalizedModule T (a.hom ≫ f ≫ b.hom).hom := by
  have := IsLocalizedModule.of_linearEquiv T f.hom b.toLinearEquiv
  exact IsLocalizedModule.of_linearEquiv_right T (b.toLinearEquiv.toLinearMap ∘ₗ f.hom)
    a.toLinearEquiv

/-- A map of zero modules is a localisation. -/
theorem isLocalizedModule_of_subsingleton {B : Type} [CommRing B] (T : Submonoid B) {M N : Type}
    [AddCommGroup M] [AddCommGroup N] [Module B M] [Module B N] [Subsingleton M] [Subsingleton N]
    (f : M →ₗ[B] N) : IsLocalizedModule T f where
  map_units _ := (Module.End.isUnit_iff _).2
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  surj _ := ⟨(0, 1), Subsingleton.elim _ _⟩
  exists_of_eq _ := ⟨1, Subsingleton.elim _ _⟩

variable (M : (X.prod Y).Modules) (L : Y.Modules)
  (ψ : ∀ S : Finset ι, S.Nonempty → (L ⟶ sndObj chartPos M S))

/-- **The pushforward of a module that is locally cut out of the second factor.** -/
theorem nonempty_derivedPushforwardSnd_single_iso
    (hψ : ∀ {S T : Finset ι} (hS : S.Nonempty) (h : S ⊆ T),
      ψ S hS ≫ sndTrans chartPos (fun hS h => chartPos_mono hS h) M h = ψ T (hS.mono h))
    (hloc : ∀ V : Q, ∃ (g : ι → Y.ring V) (I : Ideal (Y.ring V)),
      Ideal.span (Set.range g) ⊔ I = ⊤ ∧ (∀ b ∈ I, ∀ x : Tot L V, b • x = 0) ∧
        ∀ (S : Finset ι) (hS : S.Nonempty),
          IsLocalizedModule (Submonoid.powers (∏ i ∈ S, g i)) (totMap V (ψ S hS))) :
    Nonempty ((derivedPushforwardSnd X Y).obj
        ((DerivedCategory.singleFunctor (X.prod Y).Modules 0).obj M) ≅
      (DerivedCategory.singleFunctor Y.Modules 0).obj L) := by
  let Φ := sndSystem (X := X) (Y := Y) chartPos fun hS h => chartPos_mono hS h
  let G := Φ.obj M ⋙ single Y.Modules (up ℤ) 0
  let ψ' : ∀ S : Finset ι, S.Nonempty → ((single Y.Modules (up ℤ) 0).obj L ⟶ G.obj S) :=
    fun S hS => (single Y.Modules (up ℤ) 0).map (ψ S hS)
  have hψ' : ∀ {S T : Finset ι} (hS : S.Nonempty) (h : S ⊆ T),
      ψ' S hS ≫ G.map (homOfLE h) = ψ' T (hS.mono h) := fun {S T} hS h =>
    ((single Y.Modules (up ℤ) 0).map_comp _ _).symm.trans
      (congrArg (single Y.Modules (up ℤ) 0).map (hψ hS h))
  have h0 : IsZero (G.obj ∅) :=
    (single Y.Modules (up ℤ) 0).map_isZero (isZero_sndObj_empty M)
  let E := FinsetComplex.extendEmpty G ψ' hψ'
  have : QuasiIso (AlternatingCech.augmentation E) := quasiIso_of_totFunctor _ fun V => by
    let F := totFunctor (X := Y) V
    obtain ⟨g, I, hspan, hI, hg⟩ := hloc V
    let C := F.mapHomologicalComplex (up ℤ)
    let Fs := single Y.Modules (up ℤ) 0
    let a : C.obj (E.obj ∅) ≅ C.obj (Fs.obj L) :=
      C.mapIso (FinsetComplex.extendObjEmptyIso G (Fs.obj L) Finset.not_nonempty_empty)
    have : QuasiIso (AlternatingCech.augmentation (E ⋙ F.mapHomologicalComplex (up ℤ))) := by
      refine AlternatingCech.quasiIso_augmentation_of_span_sup_eq_top (g := g)
        (fun S p => ?_) I (fun p b hb x => ?_) hspan
      · rcases S.eq_empty_or_nonempty with rfl | hS
        · rw [show FinsetComplex.trans (E ⋙ C) (Finset.empty_subset ∅) = 𝟙 _ from
            (congrArg C.map (E.map_id ∅)).trans (C.map_id _)]
          refine (show ∀ T : Submonoid (Y.ring V), T = ⊥ → IsLocalizedModule T
            (LinearMap.id : ((E ⋙ C).obj ∅).X p →ₗ[Y.ring V] _) from fun T hT => ?_) _ (by simp)
          subst hT
          exact ⟨fun x => by rw [show (x : Y.ring V) = 1 from x.2, map_one]; exact isUnit_one,
            fun y => ⟨(y, 1), by simp⟩, fun h => ⟨1, by simpa using h⟩⟩
        · let b : C.obj (Fs.obj ((Φ.obj M).obj S)) ≅ C.obj (E.obj S) :=
            C.mapIso (FinsetComplex.extendObjIso G (Fs.obj L) hS).symm
          rw [show FinsetComplex.trans (E ⋙ C) (Finset.empty_subset S) =
              a.hom ≫ C.map (Fs.map (ψ S hS)) ≫ b.hom from
            (congrArg C.map (FinsetComplex.extendEmpty_trans_empty G ψ' hψ' hS)).trans
              ((C.map_comp _ _).trans (congrArg (a.hom ≫ ·) (C.map_comp _ _)))]
          have : IsLocalizedModule (Submonoid.powers (∏ i ∈ S, g i))
              ((C.map (Fs.map (ψ S hS))).f p).hom := by
            by_cases hp : p = 0
            · subst hp
              have := hg S hS
              have h₀ : (C.map (Fs.map (ψ S hS))).f 0 =
                  (F.mapIso (singleObjXSelf (up ℤ) 0 L)).hom ≫ F.map (ψ S hS) ≫
                    (F.mapIso (singleObjXSelf (up ℤ) 0 ((Φ.obj M).obj S)).symm).hom :=
                (congrArg F.map (single_map_f_self _ _ _)).trans
                  ((F.map_comp _ _).trans (congrArg (_ ≫ ·) (F.map_comp _ _)))
              rw [h₀]
              have : IsLocalizedModule (Submonoid.powers (∏ i ∈ S, g i))
                  (F.map (ψ S hS)).hom := hg S hS
              exact isLocalizedModule_of_iso _ _ _ _
            · have hz : ∀ N : Y.Modules, Subsingleton ((C.obj (Fs.obj N)).X p) := fun N =>
                ModuleCat.subsingleton_of_isZero (F.map_isZero (isZero_single_obj_X _ 0 N p hp))
              have := hz L
              have := hz ((Φ.obj M).obj S)
              exact isLocalizedModule_of_subsingleton _ _
          exact @isLocalizedModule_of_iso _ _ _ _ _ _ _ ((C.map (Fs.map (ψ S hS))).f p)
            ((HomologicalComplex.eval _ _ p).mapIso a) ((HomologicalComplex.eval _ _ p).mapIso b)
            this
      · let ea := ((HomologicalComplex.eval _ _ p).mapIso a).toLinearEquiv
        refine ea.map_eq_zero_iff.1 ((ea.map_smul b x).trans ?_)
        by_cases hp : p = 0
        · subst hp
          let e := (F.mapIso (singleObjXSelf (up ℤ) 0 L)).toLinearEquiv
          exact e.map_eq_zero_iff.1 ((e.map_smul b _).trans (hI b hb _))
        · exact (ModuleCat.subsingleton_of_isZero (F.map_isZero
            (isZero_single_obj_X (up ℤ) 0 L p hp))).elim _ _
    rw [← quasiIso_iff_comp_right _ (AlternatingCech.mapTotalIso F
      (AlternatingCech.isUpperFamily_nonemptyFamily ι) E).hom,
      AlternatingCech.map_augmentation_mapTotalIso]
    infer_instance
  obtain ⟨e⟩ := AlternatingCech.nonempty_Q_obj_iso_cech G ψ' hψ' h0
  exact ⟨(derivedPushforwardSnd X Y).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M) ≪≫
    (CochainComplex.descendFactors (pushforwardComplex X Y)).app _ ≪≫
    DerivedCategory.Q.mapIso ((AlternatingCech.cech ι Y.Modules).mapIso (systemSingleIso M)) ≪≫
    e.symm ≪≫ ((DerivedCategory.singleFunctorIsoCompQ _ 0).app L).symm⟩

end AlgebraicGeometry.GradedRingDiagram

end
