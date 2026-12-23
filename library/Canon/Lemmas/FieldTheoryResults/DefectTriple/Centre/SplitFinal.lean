/-
Final actions on an object from final pointed actions.
-/
import Canon.Lemmas.InfinityCat.Limits.FinalConeUnique
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.PairedLetters
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.RetractFinal
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SplitConservative

/-!
# Actions have a final object when pointed actions have one

Giving a split family its own letters makes the actions on `b` a retract of the maps on lettered
families, which have a final vertex.  Its restriction to the small families is equivalent to the
final pointed action through the families with their letters and one more, so it is final, and
hence the image of the final vertex is a final action (Lurie, *Higher algebra*, 4.7.1.34).

## Main results

* `FieldTheoryResults.DefectTriple.exists_isStronglyFinal_splitSectionsAt`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.SectionKan MonoidalClosed ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- An identification is inert. -/
theorem fibre_eqToHom_eq_singleton {X Y : SplitFamily.{u}} (e : X = Y)
    (t : SplitFamily.Points Y) : ∃ i, (eqToHom e).hom.1.1.fibre t = [i] := by
  subst e
  exact ⟨t, rfl⟩

/-- The homotopy of an identification is constant. -/
theorem nerveHomotopy_eqToHom {J D : Type u} [Category.{0} J] [Category.{0} D] {F F' : J ⥤ D}
    (e : F = F') : nerveHomotopy (eqToHom e) = fst (nerve J) Δ[1] ≫ nerveMap F := by
  subst e
  exact nerveHomotopy_id F

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {b : V _⦋0⦌} [IsSymmetricMonoidal q]

namespace IsCentreSection

variable {z : (smallSections q b : SSet.{u}) _⦋0⦌} {G : nerve LetteredFamily.{u} ⟶ V}

omit [IsSymmetricMonoidal q] in
/-- A functor over the small families takes the module colour to itself. -/
theorem family_obj_smallModule {F : SmallFamily.{u} ⥤ LetteredFamily.{u}}
    (hF : F ⋙ LetteredFamily.toFamily = isSmall.ι) :
    (F.obj smallModule).family = moduleColour :=
  Functor.congr_obj hF smallModule

/-- The section along a functor from the small families over the families is a pointed
action. -/
theorem along_mem (hG : IsCentreSection q z G) (hz : IsStronglyFinal z)
    (F : SmallFamily.{u} ⥤ LetteredFamily.{u})
    (hF : F ⋙ LetteredFamily.toFamily = isSmall.ι) :
    homVertexEquiv _ V (nerveMap F ≫ G) ∈ (smallSections q b).obj (op ⦋0⦌) := by
  refine homVertexEquiv_mem_relativeSections _ ?_ ?_ fun e he => ?_
  · rw [Category.assoc, hG.comp_eq]
    exact congrArg (fun K : SmallFamily.{u} ⥤ SplitFamily.{u} =>
      nerveMap (K ⋙ splitInclusion ⋙ ModuleFamily.indexFunctor)) hF
  · have hmem : nerveEquiv.symm (F.obj smallModule) ∈
        (chainsInSome IsModuleLettered.{u}).obj (op ⦋0⦌) :=
      ⟨(), fun _ => family_obj_smallModule hF⟩
    refine ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (fun φ : Δ[0] ⟶ nerve LetteredFamily.{u} => φ ≫ G)
      (?_ : _ = SSet.const (⟨_, hmem⟩ : (chainsInSome IsModuleLettered.{u} : SSet.{u}) _⦋0⦌) ≫
        (chainsInSome IsModuleLettered).ι)).trans ?_
    · refine (SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
    · rw [Category.assoc, hG.module_eq]
      exact SSet.comp_const _ _
  · obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    refine (congrArg (fun e => IsCoCartesianEdge q (G.app (op ⦋1⦌) e))
      (nerveMap_app_mk₁ F f)).mpr (hG.isCoCartesianEdge hz _ fun t => ?_)
    have h : IsCoCartesianEdge moduleEnvelope
        ((nerveMap (F ⋙ LetteredFamily.toFamily ⋙ splitInclusion)).app _
          (ComposableArrows.mk₁ f)) := by
      refine (congrArg (fun K : SmallFamily.{u} ⥤ SplitFamily.{u} => IsCoCartesianEdge
        moduleEnvelope ((nerveMap (K ⋙ splitInclusion)).app _ (ComposableArrows.mk₁ f))) hF).mpr ?_
      exact he
    obtain ⟨ι, hι⟩ := exists_fibre_singleton _
      ((congrArg (IsCoCartesianEdge moduleEnvelope) (nerveMap_app_mk₁ _ f)).mp h)
    exact ⟨ι t, hι t⟩

/-- The section along a functor from the small families. -/
def along (hG : IsCentreSection q z G) (hz : IsStronglyFinal z)
    (F : SmallFamily.{u} ⥤ LetteredFamily.{u})
    (hF : F ⋙ LetteredFamily.toFamily = isSmall.ι) : (smallSections q b : SSet.{u}) _⦋0⦌ :=
  ⟨_, hG.along_mem hz F hF⟩

/-- Its map. -/
theorem smallMap_along (hG : IsCentreSection q z G) (hz : IsStronglyFinal z)
    (F : SmallFamily.{u} ⥤ LetteredFamily.{u})
    (hF : F ⋙ LetteredFamily.toFamily = isSmall.ι) :
    smallMap (hG.along hz F hF) = nerveMap F ≫ G :=
  lift_uncurry_eq _ _

/-- **A change of letters gives an invertible edge of pointed actions.** -/
theorem exists_invertible_edge (hG : IsCentreSection q z G) (hz : IsStronglyFinal z)
    {F F' : SmallFamily.{u} ⥤ LetteredFamily.{u}} (α : F ⟶ F')
    (hF : F ⋙ LetteredFamily.toFamily = isSmall.ι)
    (hF' : F' ⋙ LetteredFamily.toFamily = isSmall.ι)
    (hα : Functor.whiskerRight α LetteredFamily.toFamily = eqToHom (hF.trans hF'.symm)) :
    ∃ e : Edge (hG.along hz F hF) (hG.along hz F' hF'), IsInvertibleEdge e := by
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q))
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  let H : nerve SmallFamily.{u} ⊗ Δ[1] ⟶ V := nerveHomotopy α ≫ G
  let at' : Fin 2 → (smallSections q b : SSet.{u}) _⦋0⦌ :=
    ![hG.along hz F hF, hG.along hz F' hF']
  have hvert : ∀ i, lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H =
      smallMap (at' i) := fun i => by
    fin_cases i
    · exact (ι₀_nerveHomotopy_assoc α G).trans (hG.smallMap_along hz F hF).symm
    · exact (ι₁_nerveHomotopy_assoc α G).trans (hG.smallMap_along hz F' hF').symm
  have hidx : nerveHomotopy α ≫ nerveMap letteredIndex =
      fst (nerve SmallFamily.{u}) Δ[1] ≫ smallEnvelope := by
    refine (congrArg (· ≫ nerveMap (splitInclusion ⋙ ModuleFamily.indexFunctor))
      (nerveHomotopy_comp_nerveMap_eq_whiskerRight α LetteredFamily.toFamily)).trans ?_
    rw [hα, nerveHomotopy_eqToHom, hF]
    rfl
  have hH : Subcomplex.range (curry H) ≤ smallSections q b := by
    refine range_curry_le_relativeSections H ?_ ?_ fun t => ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hG.comp_eq).trans hidx)
    · ext d ⟨p, t⟩
      let x : (nerve LetteredFamily.{u}).obj d := (nerveHomotopy α).app d
        ((nerve SmallFamily.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
          (nerveEquiv.symm smallModule.{u}), t)
      have hx : x ∈ (chainsInSome IsModuleLettered).obj d := ⟨(), fun i => by
        change ((transformationFunctor α).obj
          (((stdSimplex.objEquiv t).toOrderHom i), smallModule)).family = moduleColour
        generalize (stdSimplex.objEquiv t).toOrderHom i = ε
        fin_cases ε
        exacts [family_obj_smallModule hF, family_obj_smallModule hF']⟩
      exact congrArg (fun φ => φ.app d ⟨x, hx⟩) hG.module_eq
    · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      rw [hvert i]
      exact (relativeSections_vertex (at' i)).1
  let E : (smallSections q b : SSet.{u}) _⦋1⦌ :=
    (Subcomplex.lift (curry H) hH).app _ (SSet.yonedaEquiv (𝟙 Δ[1]))
  have hval : ∀ i, (Subcomplex.lift (curry H) hH).app _ (stdSimplex.obj₀Equiv.symm i) = at' i :=
    fun i => by
    refine Subtype.ext ((homVertexEquiv _ V).symm.injective ?_)
    refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry (curry H) _).trans ?_
    rw [uncurry_curry, hvert i]
    exact (homVertexEquiv_symm_app_eq_lift_comp_uncurry (smallSections q b).ι (at' i)).symm
  have h₁ : (smallSections q b : SSet.{u}).δ 1 E = at' 0 := by
    refine (δ_naturality_apply _ 1 _).symm.trans (Eq.trans ?_ (hval 0))
    exact congrArg _ (stdSimplex.obj₀Equiv.injective (by simp; rfl))
  have h₀ : (smallSections q b : SSet.{u}).δ 0 E = at' 1 := by
    refine (δ_naturality_apply _ 0 _).symm.trans (Eq.trans ?_ (hval 1))
    exact congrArg _ (stdSimplex.obj₀Equiv.injective (by simp; rfl))
  refine ⟨Edge.mk E h₁ h₀, ?_⟩
  have : Mono (SSet.const (nerveEquiv.symm smallModule.{u}) :
      (Δ[0] : SSet.{u}) ⟶ nerve SmallFamily.{u}) := stdSimplex.isTerminalObj₀.mono_from _
  have hB : (SSet.const b : (Δ[0] : SSet.{u}) ⟶ V) ≫ q =
      SSet.const (nerveEquiv.symm smallModule.{u}) ≫ smallEnvelope := by
    have hbz : SSet.const (nerveEquiv.symm smallModule.{u}) ≫ smallMap z =
        (SSet.const b : (Δ[0] : SSet.{u}) ⟶ V) :=
      (SSet.const_comp _ _).trans (congrArg SSet.const (smallMap_smallModule z))
    exact (hbz =≫ q).symm.trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (relativeSections_vertex z).2))
  refine isInvertibleEdge_of_edge_eq (f := Edge.mk' E) rfl
    (isInvertibleEdge_relativeSections hB E H ?_ fun k => ?_)
  · exact (SSet.yonedaEquiv_comp (𝟙 _) (curry H)).symm.trans
      (congrArg SSet.yonedaEquiv (Category.id_comp _))
  · obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective k
    let a := ComposableArrows.mk₁ (α.app X)
    have hc : IsCoCartesianEdge q (G.app (op ⦋1⦌) a) := hG.isCoCartesianEdge hz _ fun t => by
      have hX : (α.app X).onFamily =
          eqToHom (Functor.congr_obj (hF.trans hF'.symm) X) :=
        (congrArg (fun β => β.app X) hα).trans (eqToHom_app _ X)
      rw [hX]
      exact fibre_eqToHom_eq_singleton _ t
    have he : SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm X)) (𝟙 Δ[1]) ≫ H) =
        G.app (op ⦋1⦌) a :=
      (component_eq_app_σ H _).trans (congrArg (G.app (op ⦋1⦌)) (nerveHomotopy_app_σ α _))
    obtain ⟨J⟩ := hc.invStruct_of_degenerate (s := smallEnvelope.app _ (nerveEquiv.symm X)) (by
      refine (congrArg (fun φ => φ.app (op ⦋1⦌) a) hG.comp_eq).trans ?_
      refine Eq.trans (congrArg ((nerveMap letteredIndex).app (op ⦋1⦌))
        (nerveHomotopy_app_σ α (nerveEquiv.symm X)).symm) ?_
      refine (congrArg (fun φ => φ.app (op ⦋1⦌) ((nerve SmallFamily.{u}).σ 0
        (nerveEquiv.symm X), SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) hidx).trans ?_
      exact σ_naturality_apply smallEnvelope 0 _)
    exact CoreKan.isInvertibleEdge_of_invStruct (J.ofEq he.symm)

end IsCentreSection

/-- **Final actions.**  When the pointed actions on `b` have a final vertex, so have the
actions, and it restricts to a final pointed action. -/
theorem exists_isStronglyFinal_splitSectionsAt (hb : q.app _ b = NFin.pt 1)
    (h : ∃ z : (smallSections q b : SSet.{u}) _⦋0⦌, IsStronglyFinal z) :
    ∃ z : (splitSectionsAt q b : SSet.{u}) _⦋0⦌,
      IsStronglyFinal z ∧ IsStronglyFinal ((toSmallSections q b).app _ z) := by
  obtain ⟨z, hz⟩ := h
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q))
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory (splitSectionsAt q b : SSet.{u}) := quasicategory_relativeSections
  have : Quasicategory (smallSections q b : SSet.{u}) := quasicategory_relativeSections
  obtain ⟨t, G, hd, ht, hG⟩ := exists_isCentreSection q hb hz
  let own : nerve SplitFamily.{u} ⟶ nerve LetteredFamily.{u} :=
    nerveMap LetteredFamily.ownLetters
  let forget : nerve LetteredFamily.{u} ⟶ nerve SplitFamily.{u} :=
    nerveMap LetteredFamily.toFamily
  have hof : own ≫ forget = 𝟙 _ :=
    congrArg (fun K : SplitFamily.{u} ⥤ SplitFamily.{u} => nerveMap K)
      LetteredFamily.ownLetters_comp_toFamily
  have hmc : nerveEquiv.symm (LetteredFamily.ownLetters.obj moduleColour.{u}) ∈
      (chainsInSome IsModuleLettered.{u}).obj (op ⦋0⦌) := ⟨(), fun _ => rfl⟩
  let i : (splitSectionsAt q b : SSet.{u}) ⟶ (letteredSections q b : SSet.{u}) :=
    restrictSections forget rfl (stdSimplex.isTerminalObj₀.from _)
      (module_comp_toFamily.trans (SSet.comp_const _ _).symm) (SSet.comp_const _ _)
      fun g _ hg => ⟨fun S x y f hf => by
        refine (congrArg (fun e => IsCoCartesianEdge q (g.app (op ⦋1⦌)
          ((nerveMap LetteredFamily.toFamily).app _ e)))
          (nerveMap_app_mk₁ Functor.Fiber.fiberInclusion f)).mpr ?_
        refine (congrArg (fun e => IsCoCartesianEdge q (g.app (op ⦋1⦌) e))
          (nerveMap_app_mk₁ LetteredFamily.toFamily f.1)).mpr (hg _ ?_)
        exact (congrArg (IsCoCartesianEdge moduleEnvelope) (nerveMap_app_mk₁ _ _)).mpr
          ((LetterFibre.isInertHom_iff f).1 hf),
        by
          rw [← Category.assoc, show nerveMap LetteredFamily.ownLetters ≫ forget = 𝟙 _ from hof,
            Category.id_comp]
          exact hg⟩
  let r : (letteredSections q b : SSet.{u}) ⟶ (splitSectionsAt q b : SSet.{u}) :=
    restrictSections own ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (nerveMap splitInclusion.{u} ≫ moduleEnvelope)) hof).trans
        (Category.id_comp _)))
      (SSet.const (⟨_, hmc⟩ : (chainsInSome IsModuleLettered.{u} : SSet.{u}) _⦋0⦌))
      (by
        refine (SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
        exact congrArg SSet.const (ComposableArrows.ext₀ rfl))
      ((SSet.const_comp _ _).trans (congrArg SSet.const (const_app_zero b _)))
      fun g _ hg => hg.2
  have hir : i ≫ r = 𝟙 _ := by
    rw [← cancel_mono (splitSectionsAt q b).ι, Category.assoc, Category.id_comp]
    refine uncurry_injective ?_
    rw [uncurry_natural_left, uncurry_natural_left]
    refine (congrArg (nerve SplitFamily.{u} ◁ i ≫ ·)
      (whiskerLeft_restrictSections own _ _ _ _ _)).trans ?_
    refine (whisker_exchange_assoc _ _ _).trans ((congrArg (own ▷ _ ≫ ·)
      (whiskerLeft_restrictSections forget _ _ _ _ _)).trans ?_)
    rw [← comp_whiskerRight_assoc, hof, id_whiskerRight, Category.id_comp]
  let v := hG.vertex hz
  obtain ⟨e⟩ := (hG.isStronglyFinal_vertex hz hd ht).nonempty_edge (i.app _ (r.app _ v))
  -- the restriction of the image to the small families is final
  obtain ⟨e₁, he₁⟩ := hG.exists_invertible_edge hz pairedToOne rfl rfl
    (NatTrans.ext (funext fun _ => rfl))
  obtain ⟨e₂, he₂⟩ := hG.exists_invertible_edge hz pairedToOwn rfl rfl
    (NatTrans.ext (funext fun _ => rfl))
  have hone : hG.along hz (LetterFibre.ofSmall (S := oneLetter) (0 : Fin 1) ⋙
      ObjectProperty.ι _ ⋙ Functor.Fiber.fiberInclusion) rfl = z :=
    relativeSections_ext ((hG.smallMap_along hz _ rfl).trans (hG.nerveMap_ofSmall (0 : Fin 1)))
  have hone' := hone.symm ▸ hz
  have hown := (hone'.of_edge_to he₁).of_edge_from he₂
  have hrv : (toSmallSections q b).app _ (r.app _ v) =
      hG.along hz (isSmall.ι ⋙ LetteredFamily.ownLetters) rfl := by
    refine relativeSections_ext ?_
    refine (lift_restrictSections _ _ _ _ _ _ _).trans ?_
    refine Eq.trans (congrArg (smallInclusion ≫ ·) ((lift_restrictSections _ _ _ _ _ _ v).trans
      (congrArg (own ≫ ·) (lift_uncurry_eq G _)))) ?_
    exact (hG.smallMap_along hz (isSmall.ι ⋙ LetteredFamily.ownLetters) rfl).symm
  have hfin : IsStronglyFinal ((toSmallSections q b).app _ (r.app _ v)) := by
    rw [hrv]
    exact hown
  refine ⟨r.app _ v, isStronglyFinal_of_retract i r hir (hG.isStronglyFinal_vertex hz hd ht) e
    (isInvertibleEdge_of_toSmallSections hb _ ?_), hfin⟩
  have hsrc : r.app _ (i.app _ (r.app _ v)) = r.app _ v :=
    congrArg (fun φ => φ.app (op ⦋0⦌) (r.app _ v)) hir
  exact IsStronglyFinal.isInvertibleEdge (hsrc.symm ▸ hfin) hfin _

end FieldTheoryResults.DefectTriple

end
