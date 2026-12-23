/-
Restriction of actions to the small families is conservative.
-/
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.LetteredFinalVertex
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.RestrictSections

/-!
# Restriction to small families is conservative

An edge between inert-preserving maps on split families that are `b` at the module colour is
invertible as soon as its restriction to the small families is: its component at a family
projects to the components at the families of its single points, which are small (Lurie, *Higher
algebra*, Lemma 3.2.2.6).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.toSmallSections`, with `isInvertibleEdge_of_toSmallSections`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.SectionKan MonoidalClosed ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {b : V _⦋0⦌}

/-- An action restricted to the small families. -/
def toSmallSections (q : V ⟶ NFin.{u}) (b : V _⦋0⦌) :
    (splitSectionsAt q b : SSet.{u}) ⟶ (smallSections q b : SSet.{u}) :=
  restrictSections smallInclusion rfl (𝟙 _)
    ((SSet.const_comp _ smallInclusion).trans
      ((congrArg SSet.const (ComposableArrows.ext₀ rfl)).trans (Category.id_comp _).symm))
    (Category.id_comp _) fun _ _ hg _ he => hg _ he

/-- The family of restricted actions. -/
theorem whiskerLeft_toSmallSections (q : V ⟶ NFin.{u}) (b : V _⦋0⦌) :
    nerve SmallFamily.{u} ◁ toSmallSections q b ≫ uncurry (smallSections q b).ι =
      smallInclusion ▷ _ ≫ uncurry (splitSectionsAt q b).ι :=
  whiskerLeft_restrictSections _ _ _ _ _ _

variable [IsSymmetricMonoidal q]

/-- **Restriction to small families is conservative.** -/
theorem isInvertibleEdge_of_toSmallSections (hb : q.app _ b = NFin.pt 1)
    {x y : (splitSectionsAt q b : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (he : IsInvertibleEdge (e.map (toSmallSections q b))) : IsInvertibleEdge e := by
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q))
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  let mc : (nerve SplitFamily.{u}) _⦋0⦌ := nerveEquiv.symm moduleColour.{u}
  have : Mono (SSet.const mc : (Δ[0] : SSet.{u}) ⟶ nerve SplitFamily.{u}) :=
    stdSimplex.isTerminalObj₀.mono_from _
  have : Quasicategory (smallSections q b : SSet.{u}) := quasicategory_relativeSections
  let X := splitSectionsAt q b
  let c : Δ[1] ⟶ (X : SSet.{u}) := SSet.yonedaEquiv.symm e.edge
  let h : nerve SplitFamily.{u} ⊗ Δ[1] ⟶ V := nerve SplitFamily.{u} ◁ c ≫ uncurry X.ι
  -- the components at small families
  have hsmall : ∀ Z : SmallFamily.{u},
      V.IsInvertibleEdge
        (SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm Z.obj)) (𝟙 Δ[1]) ≫ h)) := fun Z => by
    let at' : (smallSections q b : SSet.{u}) ⟶ V :=
      lift (SSet.const (nerveEquiv.symm Z)) (𝟙 _) ≫ uncurry (smallSections q b).ι
    obtain ⟨J⟩ :=
      LocalizationExistence.isInvertibleEdge_app at' ((isInvertibleEdge_iff_edge _).1 he)
    refine ⟨J.ofEq ?_⟩
    refine Eq.trans ?_ (component_eq_app_σ h (nerveEquiv.symm Z.obj)).symm
    refine (congrArg (fun φ => φ.app (op ⦋1⦌) ((nerve SmallFamily.{u}).σ 0 (nerveEquiv.symm Z),
      e.edge)) (whiskerLeft_toSmallSections q b)).trans ?_
    refine congrArg (fun p => (uncurry X.ι).app (op ⦋1⦌) p) (Prod.ext ?_ ?_)
    · exact (σ_naturality_apply smallInclusion 0 (nerveEquiv.symm Z)).trans
        (congrArg ((nerve SplitFamily.{u}).σ 0) (ComposableArrows.ext₀ rfl))
    · exact (SSet.yonedaEquiv.apply_symm_apply e.edge).symm
  -- the maps at the ends and on the morphisms
  let h' : nerve (SplitFamily.{u} × Fin 2) ⟶ V :=
    lift (nerveMap (CategoryTheory.Prod.fst _ _)) (timeMap SplitFamily.{u} 1) ≫ h
  have hh'q : h' ≫ q =
      nerveMap (CategoryTheory.Prod.fst SplitFamily.{u} (Fin 2) ⋙ splitInclusion ⋙
        ModuleFamily.indexFunctor) := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (nerve SplitFamily.{u} ◁ c ≫ ·) uncurry_relativeSections_comp).trans
        (whiskerLeft_fst_assoc _ _ _)))).trans ?_)
    rfl
  let end' : Fin 2 → (nerve SplitFamily.{u} ⟶ V) := fun i =>
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ h
  have hend : ∀ i, IsSplitInert q (end' i) := fun i => by
    have e₁ : end' i = lift (𝟙 _) (SSet.const (c.app _ (stdSimplex.obj₀Equiv.symm i))) ≫
        uncurry X.ι := by
      simp only [end', h]
      rw [lift_whiskerLeft_assoc, const_comp]
    rw [e₁]
    exact (relativeSections_vertex _).1
  have hinert : ∀ {a a' : SplitFamily.{u}} (π : a ⟶ a') (i : Fin 2),
      (∀ t, ∃ s, π.hom.1.1.fibre t = [s]) →
      IsCoCartesianEdge q (sectionEdge h' ((π, 𝟙 i) : (a, i) ⟶ (a', i))).edge :=
    fun {a a'} π i hπ => by
    refine cast (congrArg (IsCoCartesianEdge q) ?_) (hend i (ComposableArrows.mk₁ π)
      ((congrArg (IsCoCartesianEdge moduleEnvelope) (nerveMap_app_mk₁ splitInclusion π)).mpr
        (ModuleFamily.isCoCartesianEdge_of_fibre_singleton _ (fun t => (hπ t).choose)
          fun t => (hπ t).choose_spec)))
    refine congrArg (fun p => h.app (op ⦋1⦌) p) (Prod.ext ?_ (stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => ?_)))))
    · exact (nerveMap_app_mk₁ (CategoryTheory.Prod.fst SplitFamily.{u} (Fin 2))
        ((π, 𝟙 i) : (a, i) ⟶ (a', i))).symm
    · fin_cases l <;> rfl
  let step : ∀ a : SplitFamily.{u}, ((a, 0) : SplitFamily.{u} × Fin 2) ⟶ (a, 1) :=
    fun a => (𝟙 a, homOfLE (Fin.zero_le _))
  have hcomp : ∀ a : SplitFamily.{u}, (sectionEdge h' (step a)).edge =
      SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm a)) (𝟙 Δ[1]) ≫ h) := fun a => by
    refine Eq.trans ?_ (component_eq_app_σ h (nerveEquiv.symm a)).symm
    refine congrArg (fun p => h.app (op ⦋1⦌) p) (Prod.ext ?_ (stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => ?_)))))
    · refine (nerveMap_app_mk₁ (CategoryTheory.Prod.fst SplitFamily.{u} (Fin 2)) (step a)).trans ?_
      exact ComposableArrows.ext₁ rfl rfl rfl
    · fin_cases l <;> rfl
  -- every component
  have hall : IsInvertibleTransformation h := fun k => by
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective k
    let a' : LetterFibre (LetteredFamily.ownLetters.obj a).letters :=
      ⟨LetteredFamily.ownLetters.obj a, rfl⟩
    have hidx : ∀ {p p' : SplitFamily.{u} × Fin 2} (φ : p ⟶ p'),
        q.app _ (sectionEdge h' φ).edge = ComposableArrows.mk₁
          ((splitInclusion ⋙ ModuleFamily.indexFunctor).map φ.1) := fun φ =>
      (congrArg (fun ψ => ψ.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) hh'q).trans
        (nerveMap_app_mk₁ _ φ)
    have hc : IsCoCartesianEdge q (sectionEdge h' (step a)).edge := by
      refine NonAbsorbing.isCoCartesianEdge_of_rho inferInstance (sectionEdge h' (step a))
        (n := a.obj.card)
        ((congrArg (fun ψ => ψ.app (op ⦋0⦌) (nerveEquiv.symm ((a, (1 : Fin 2)) :
          SplitFamily.{u} × Fin 2))) hh'q).trans (ComposableArrows.ext₀ rfl)) fun i => ?_
      obtain ⟨j, rfl⟩ := (SplitFamily.member a).surjective i
      let Z : SplitFamily.{u} := (LetterFibre.single a' j).1.family
      let π : a ⟶ Z := (LetterFibre.toPart a' (· = j)).1.onFamily
      have hπ : ∀ t, ∃ s, π.hom.1.1.fibre t = [s] := LetterFibre.isInertHom_toPart a' (· = j)
      have hZ : isSmall Z := fun s s' _ => (LetterFibre.partEquiv a' (· = j)).injective
        (Subtype.ext (((LetterFibre.partEquiv a' (· = j)) s).2.trans
          ((LetterFibre.partEquiv a' (· = j)) s').2.symm))
      let g : ((a, 1) : SplitFamily.{u} × Fin 2) ⟶ (Z, 1) := (π, 𝟙 _)
      let g₀ : ((a, 0) : SplitFamily.{u} × Fin 2) ⟶ (Z, 0) := (π, 𝟙 _)
      refine ⟨_, sectionEdge h' g, sectionEdge h' (step a ≫ g), hinert π 1 hπ, ?_,
        nonempty_compStruct_sectionEdge h' (step a) g, ?_⟩
      · exact (hidx g).trans (LetterFibre.fibreIndex_toPart_single a' j)
      · have e₂ : step a ≫ g = g₀ ≫ step Z :=
          Prod.ext ((Category.id_comp π).trans (Category.comp_id π).symm) (Subsingleton.elim _ _)
        rw [e₂]
        obtain ⟨σ⟩ := nonempty_compStruct_sectionEdge h' g₀ (step Z)
        have hs : IsCoCartesianEdge q (sectionEdge h' (step Z)).edge := by
          rw [hcomp]
          exact isCoCartesianEdge_of_isInvertibleEdge hq.1 (Edge.mk' _) (hsmall ⟨Z, hZ⟩)
        have h₃ := IsCoCartesianEdge.long_of_triangle hq.1 σ.simplex
          (σ.d₂.symm ▸ hinert π 0 hπ) (σ.d₀.symm ▸ hs)
        exact (congrArg (IsCoCartesianEdge q) σ.d₁).mp h₃
    obtain ⟨J⟩ := hc.invStruct_of_degenerate (s := nerveEquiv.symm
        ((splitInclusion ⋙ ModuleFamily.indexFunctor).obj a)) ((hidx (step a)).trans (by
      refine (congrArg ComposableArrows.mk₁ (CategoryTheory.Functor.map_id _ a)).trans ?_
      exact (nerve.σ_zero_nerveEquiv_symm _).symm))
    exact CoreKan.isInvertibleEdge_of_invStruct (J.ofEq (hcomp a))
  have hB : (SSet.const b : (Δ[0] : SSet.{u}) ⟶ V) ≫ q =
      SSet.const mc ≫ nerveMap splitInclusion ≫ moduleEnvelope := by
    rw [const_comp, const_comp, hb]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl).symm
  refine isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) rfl
    (isInvertibleEdge_relativeSections hB e.edge h ?_ hall)
  refine Eq.trans ?_ (congrArg SSet.yonedaEquiv
    ((curry_natural_left c (uncurry X.ι)).trans (congrArg (c ≫ ·) (curry_uncurry X.ι))).symm)
  exact ((SSet.yonedaEquiv_comp c X.ι).trans
    (congrArg (X.ι.app _) (SSet.yonedaEquiv.apply_symm_apply e.edge))).symm

end FieldTheoryResults.DefectTriple

end
