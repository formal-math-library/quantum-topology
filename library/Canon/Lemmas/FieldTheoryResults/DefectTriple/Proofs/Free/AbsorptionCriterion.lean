/-
Recognition of free modules among sections on split families.
-/
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.UniversalArrowFullyFaithful
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Free.Doubling
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Free.KeepingInclusion
import Canon.InfinityCat.PresentableTensor.Proofs.UniversalArrow

/-!
# Free modules are recognised at the absorption

A map from sections without absorption to the restriction of a section on split families is
universal as soon as it is invertible at the algebra colour and, followed by the absorption of
the algebra colour set before the module colour, coCartesian: then it is so followed by every
absorption, as one sees at the points of the target (Lurie, *Higher algebra*, Proposition
4.2.4.2).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.HasFreeAbsorption`
* `FieldTheoryResults.DefectTriple.isUniversalArrow_restrictNonAbsorbing`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.SectionKan ChainFactorization
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace FieldTheoryResults.DefectTriple

open SplitFamily

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}
  {a : (NonAbsorbing.keepingSections q : SSet.{u}) _⦋0⦌}
  {d : (splitKeepingSections q : SSet.{u}) _⦋0⦌}

/-- The component of a map of non-absorbing sections at a family. -/
abbrev absorbingComponent (e : Edge a ((restrictNonAbsorbing q).app _ d))
    (Y : NonAbsorbing.{u}) : V _⦋1⦌ :=
  (evalVertex V (nerveEquiv.symm Y : (nerve NonAbsorbing.{u}) _⦋0⦌)).app _ e.edge.1

/-- The component at the doubled family followed by the absorption is coCartesian. -/
def HasFreeAbsorption (e : Edge a ((restrictNonAbsorbing q).app _ d)) (X : SplitFamily.{u}) :
    Prop :=
  ∃ σ : V _⦋2⦌, V.δ 2 σ = absorbingComponent e ⟨doubled X⟩ ∧
    V.δ 0 σ = ((homVertexEquiv (nerve SplitFamily.{u}) V).symm d.1).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (absorption X)) ∧
    IsCoCartesianEdge q (V.δ 1 σ)

/-- A map of non-absorbing sections is natural: the edges of both sections and its components. -/
theorem exists_naturality_square (e : Edge a ((restrictNonAbsorbing q).app _ d))
    {Y Z : NonAbsorbing.{u}} (h : Y ⟶ Z) :
    ∃ σ σ' : V _⦋2⦌,
      V.δ 2 σ = ((homVertexEquiv (nerve NonAbsorbing.{u}) V).symm a.1).app (op ⦋1⦌)
          (ComposableArrows.mk₁ h) ∧
        V.δ 0 σ = absorbingComponent e Z ∧ V.δ 2 σ' = absorbingComponent e Y ∧
        V.δ 0 σ' = ((homVertexEquiv (nerve SplitFamily.{u}) V).symm d.1).app (op ⦋1⦌)
          (ComposableArrows.mk₁ h.hom) ∧ V.δ 1 σ = V.δ 1 σ' := by
  let Z₀ := NonAbsorbing.keepingSections q
  let g := SSet.yonedaEquiv.symm e.edge ≫ Z₀.ι
  let H : nerve NonAbsorbing.{u} ⊗ Δ[1] ⟶ V := MonoidalClosed.uncurry g
  have hend : ∀ W : NonAbsorbing.{u}, (homotopyEdge H (nerveEquiv.symm W)).edge =
      absorbingComponent e W := fun W => by
    refine (component_eq_app_σ H _).symm.trans
      ((congrArg SSet.yonedaEquiv (comp_evalVertex g (nerveEquiv.symm W)).symm).trans ?_)
    refine (SSet.yonedaEquiv_comp g _).trans (congrArg ((evalVertex V _).app (op ⦋1⦌)) ?_)
    exact (SSet.yonedaEquiv_comp _ _).trans
      (congrArg (Z₀.ι.app (op ⦋1⦌)) (SSet.yonedaEquiv.apply_symm_apply e.edge))
  have h₀ : ι₀ ≫ H = (homVertexEquiv (nerve NonAbsorbing.{u}) V).symm a.1 :=
    (homVertexEquiv_symm_app_eq_lift_comp_uncurry g (stdSimplex.obj₀Equiv.symm 0)).symm.trans
      (congrArg (homVertexEquiv _ V).symm (congrArg Subtype.val
        ((SSet.yonedaEquiv_symm_app_vertex_zero e.edge).trans e.src_eq)))
  have h₁ : ι₁ ≫ H = nerveMap nonAbsorbingInclusion.{u} ≫
      (homVertexEquiv (nerve SplitFamily.{u}) V).symm d.1 := by
    refine ((homVertexEquiv_symm_app_eq_lift_comp_uncurry g
      (stdSimplex.obj₀Equiv.symm 1)).symm.trans
      (congrArg (homVertexEquiv _ V).symm (congrArg Subtype.val
        ((SSet.yonedaEquiv_symm_app_vertex_one e.edge).trans e.tgt_eq)))).trans ?_
    exact homVertexEquiv_symm_restrictNonAbsorbing q d
  let U := homotopyUpper H (nerve.edgeMk h)
  let L := homotopyLower H (nerve.edgeMk h)
  refine ⟨U.simplex, L.simplex, U.d₂.trans ?_, U.d₀.trans (hend Z), L.d₂.trans (hend Y),
    L.d₀.trans ?_, U.d₁.trans L.d₁.symm⟩
  · exact congrArg (fun φ : nerve NonAbsorbing.{u} ⟶ V => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ h))
      h₀
  · refine (congrArg (fun φ : nerve NonAbsorbing.{u} ⟶ V =>
      φ.app (op ⦋1⦌) (ComposableArrows.mk₁ h)) h₁).trans ?_
    exact congrArg (((homVertexEquiv (nerve SplitFamily.{u}) V).symm d.1).app _)
      (nerveMap_app_mk₁ nonAbsorbingInclusion h)

/-- Where there is no module colour, an invertible component is coCartesian after the
absorption. -/
theorem hasFreeAbsorption_of_isAlgebra (hq : IsCoCartesianFibration q)
    (e : Edge a ((restrictNonAbsorbing q).app _ d)) (P : NonAbsorbing.{u})
    (hP : NonAbsorbing.IsAlgebra P) (he : V.IsInvertibleEdge (absorbingComponent e P)) :
    HasFreeAbsorption e P.obj := by
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  let h : (⟨doubled P.obj⟩ : NonAbsorbing.{u}) ⟶ P :=
    NonAbsorbing.homToAlgebra hP (absorption P.obj)
  obtain ⟨σ, σ', hσ₂, hσ₀, hσ'₂, hσ'₀, hσ₁⟩ := exists_naturality_square e h
  refine ⟨σ', hσ'₂, hσ'₀, hσ₁ ▸ IsCoCartesianEdge.long_of_triangle hq.1 σ ?_ ?_⟩
  · refine hσ₂.symm ▸ ((vertex_mem_fullSubcomplex_iff _).1 a.2.2) _ _ h ?_
    refine ModuleFamily.isCoCartesianEdge_of_fibre_singleton _
      (fun j => doubledEquiv P.obj (.inl j)) fun j => ?_
    exact dif_neg (hP j)
  · obtain ⟨I⟩ := he
    exact hσ₀.symm ▸ isCoCartesianEdge_of_invStruct q ⟨I⟩

/-- **The absorption at every family is free when it is at the two colours.** -/
theorem hasFreeAbsorption_of_colours (hq : IsSymmetricMonoidal q)
    (e : Edge a ((restrictNonAbsorbing q).app _ d))
    (halg : V.IsInvertibleEdge (absorbingComponent e NonAbsorbing.algebraPoint))
    (hmod : HasFreeAbsorption e moduleColour) (X : SplitFamily.{u}) :
    HasFreeAbsorption e X := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  let D := (homVertexEquiv (nerve SplitFamily.{u}) V).symm d.1
  have hDq : D ≫ q = nerveMap splitInclusion.{u} ≫ moduleEnvelope :=
    sections_vertex_comp ((Subcomplex.homOfLE inf_le_left).app _ d)
  let v : SplitFamily.{u} → V _⦋0⦌ := fun Y => D.app (op ⦋0⦌) (nerveEquiv.symm Y)
  -- the component at a doubled family and the absorption compose
  obtain ⟨σ₀, hσ₀₂, hσ₀₀, hσ₀', hσ₀'₀, -⟩ :=
    exists_naturality_square e (𝟙 (⟨doubled X⟩ : NonAbsorbing.{u}))
  let cR : Edge (V.δ 1 (absorbingComponent e ⟨doubled X⟩)) (v (doubled X)) :=
    Edge.mk (absorbingComponent e ⟨doubled X⟩) rfl (by
      obtain ⟨σ, σ', -, -, hσ'₂, hσ'₀, -⟩ :=
        exists_naturality_square e (𝟙 (⟨doubled X⟩ : NonAbsorbing.{u}))
      rw [← hσ'₂]
      exact ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ').trans
        (congrArg (V.δ 1) hσ'₀)).trans ((nerve.edgeMk (𝟙 (doubled X))).map D).src_eq)
  obtain ⟨c, hc'⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk cR.toTruncated ≫
    HomotopyCategory.homMk (sectionEdge D (absorption X)).toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff cR (sectionEdge D (absorption X)) c).2 hc'.symm
  refine ⟨s.simplex, s.d₂, s.d₀, s.d₁.symm ▸ ?_⟩
  refine NonAbsorbing.isCoCartesianEdge_of_rho hq c (n := X.obj.card)
    ((congrArg (fun φ : nerve SplitFamily.{u} ⟶ NFin.{u} => φ.app (op ⦋0⦌) (nerveEquiv.symm X))
      hDq).trans (ComposableArrows.ext₀ rfl)) fun m => ?_
  obtain ⟨i, rfl⟩ := (member X).surjective m
  obtain ⟨P, π, ι, hι, hπρ, hP⟩ : ∃ (P : SplitFamily.{u}) (π : X ⟶ P)
      (ι : Points P → Points X), (∀ j, π.hom.1.1.fibre j = [ι j]) ∧
        (nerveMap splitInclusion.{u} ≫ moduleEnvelope).app (op ⦋1⦌) (ComposableArrows.mk₁ π) =
          (NFin.rho X.obj.card (member X i)).edge ∧ HasFreeAbsorption e P := by
    by_cases hi : i ∈ X.obj.points.2
    · refine ⟨_, toModule X hi, fun _ => i, fun _ => rfl, ?_, hmod⟩
      refine (nerveMap_app_mk₁ (splitInclusion ⋙ ModuleFamily.indexFunctor) _).trans ?_
      exact congrArg ComposableArrows.mk₁ (NonAbsorbing.index_toModule ⟨X⟩ ⟨i, hi⟩)
    · refine ⟨_, (NonAbsorbing.toPoint ⟨X⟩ ⟨i, hi⟩).hom, fun _ => i, fun _ => rfl, ?_,
        hasFreeAbsorption_of_isAlgebra hc e _ NonAbsorbing.isAlgebra_algebraPoint halg⟩
      refine (nerveMap_app_mk₁ (splitInclusion ⋙ ModuleFamily.indexFunctor) _).trans ?_
      exact congrArg ComposableArrows.mk₁ (NonAbsorbing.index_toPoint ⟨X⟩ ⟨i, hi⟩)
  obtain ⟨g, κ, hg, hgπ, hκ⟩ := exists_doubled_singletons π ι hι
  obtain ⟨σ, σ', hσ₂, hσR, hσ'₂, hσ'₀, hσ₁⟩ :=
    exists_naturality_square e (⟨g, hg⟩ : (⟨doubled X⟩ : NonAbsorbing.{u}) ⟶ ⟨doubled P⟩)
  obtain ⟨τ, hτ₂, hτ₀, hτ⟩ := hP
  have hd : ∀ {Y Z : SplitFamily.{u}} (f : Y ⟶ Z) (k : Points Z → Points Y),
      (∀ j, f.hom.1.1.fibre j = [k j]) → IsCoCartesianEdge q (sectionEdge D f).edge :=
    fun f k hk => (vertex_mem_fullSubcomplex_iff _).1 d.2.2 _
      ((congrArg (IsCoCartesianEdge moduleEnvelope) (nerveMap_app_mk₁ splitInclusion f)).mpr
        (ModuleFamily.isCoCartesianEdge_of_fibre_singleton _ k hk))
  -- the component at the doubled point and the absorption, and the mixed composite
  let cP : Edge (V.δ 1 (absorbingComponent e ⟨doubled P⟩)) (v (doubled P)) :=
    Edge.mk (absorbingComponent e ⟨doubled P⟩) rfl (by
      rw [← hτ₂]
      exact ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).trans
        (congrArg (V.δ 1) hτ₀)).trans (sectionEdge D (absorption P)).src_eq)
  let fP : Edge (V.δ 1 (absorbingComponent e ⟨doubled P⟩)) (v P) := Edge.mk (V.δ 1 τ)
    ((δ_comp_δ_self_apply (i := 1) τ).trans (congrArg (V.δ 1) hτ₂))
    ((δ_comp_δ_self_apply (i := 0) τ).symm.trans ((congrArg (V.δ 0) hτ₀).trans
      (sectionEdge D (absorption P)).tgt_eq))
  let sA : Edge (V.δ 1 (absorbingComponent e ⟨doubled X⟩))
      (V.δ 1 (absorbingComponent e ⟨doubled P⟩)) := Edge.mk (V.δ 2 σ)
    (((δ_comp_δ_self_apply (i := 1) σ).symm.trans (congrArg (V.δ 1) hσ₁)).trans
      ((δ_comp_δ_self_apply (i := 1) σ').trans (congrArg (V.δ 1) hσ'₂)))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).trans (congrArg (V.δ 1) hσR))
  let mid : Edge (V.δ 1 (absorbingComponent e ⟨doubled X⟩)) (v (doubled P)) :=
    Edge.mk (V.δ 1 σ) ((δ_comp_δ_self_apply (i := 1) σ).trans sA.src_eq)
      ((δ_comp_δ_self_apply (i := 0) σ).symm.trans ((congrArg (V.δ 0) hσR).trans cP.tgt_eq))
  have k₁ : Edge.CompStruct sA cP mid := Edge.CompStruct.mk σ rfl hσR rfl
  have k₂ : Edge.CompStruct cR (sectionEdge D g) mid :=
    Edge.CompStruct.mk σ' hσ'₂ hσ'₀ hσ₁.symm
  have k₃ : Edge.CompStruct cP (sectionEdge D (absorption P)) fP :=
    Edge.CompStruct.mk τ hτ₂ hτ₀ rfl
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk sA.toTruncated ≫ HomotopyCategory.homMk fP.toTruncated)
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff sA fP f).2 hf.symm
  have hsum : ∀ {Y Z W : SplitFamily.{u}} (f₁ : Y ⟶ Z) (f₂ : Z ⟶ W),
      HomotopyCategory.homMk (sectionEdge D f₁).toTruncated ≫
          HomotopyCategory.homMk (sectionEdge D f₂).toTruncated =
        HomotopyCategory.homMk (sectionEdge D (f₁ ≫ f₂)).toTruncated := fun f₁ f₂ => by
    obtain ⟨k⟩ := nonempty_compStruct_sectionEdge D f₁ f₂
    exact HomotopyCategory.homMk_comp_homMk k.toTruncated
  refine ⟨v P, sectionEdge D π, f, hd π ι hι, ?_, (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_,
    ?_⟩
  · exact (congrArg (fun φ : nerve SplitFamily.{u} ⟶ NFin.{u} =>
      φ.app (op ⦋1⦌) (ComposableArrows.mk₁ π)) hDq).trans hπρ
  · rw [hc', hf, Category.assoc, hsum, ← hgπ, ← hsum,
      ← HomotopyCategory.homMk_comp_homMk k₃.toTruncated, ← Category.assoc,
      HomotopyCategory.homMk_comp_homMk k₂.toTruncated, ← Category.assoc,
      HomotopyCategory.homMk_comp_homMk k₁.toTruncated]
  · refine t.d₁ ▸ IsCoCartesianEdge.long_of_triangle hc.1 t.simplex (t.d₂.symm ▸ ?_)
      (t.d₀.symm ▸ hτ)
    change IsCoCartesianEdge q (V.δ 2 σ)
    rw [hσ₂]
    exact (vertex_mem_fullSubcomplex_iff _).1 a.2.2 _ _ _
      (ModuleFamily.isCoCartesianEdge_of_fibre_singleton _ κ hκ)

/-- **A map is a free module when it is invertible at the algebra colour and free at the
absorption.** -/
theorem isUniversalArrow_restrictNonAbsorbing (hq : IsSymmetricMonoidal q)
    (e : Edge a ((restrictNonAbsorbing q).app _ d))
    (halg : V.IsInvertibleEdge (absorbingComponent e NonAbsorbing.algebraPoint))
    (hmod : HasFreeAbsorption e moduleColour) :
    IsUniversalArrow (restrictNonAbsorbing q) e := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  have : Quasicategory (splitKeepingSections q : SSet.{u}) := quasicategory_fullSections q _ _
  have : Quasicategory (NonAbsorbing.keepingSections q : SSet.{u}) :=
    quasicategory_fullSections q _ _
  have : Quasicategory (baseSections q splitIndex.{u} : SSet.{u}) :=
    quasicategory_fullSections q _ _
  have : Quasicategory (widePartSections nonAbsorbing q splitIndex.{u} : SSet.{u}) :=
    quasicategory_fullSections q _ _
  let i₀ := splitKeepingInclusion q
  let i₁ := keepingInclusion q
  have hsq := congrArg (fun φ : (splitKeepingSections q : SSet.{u}) ⟶ _ => φ.app (op ⦋0⦌) d)
    (splitKeepingInclusion_restrictWide q)
  let e₁ : Edge (i₁.app _ a) ((restrictWide nonAbsorbing q splitIndex).app _ (i₀.app _ d)) :=
    (e.map i₁).ofEq rfl hsq.symm
  have hcounit : HasCoCartesianCounits absorption e₁ := fun X => by
    obtain ⟨σ, h₂, h₀, h₁⟩ := hasFreeAbsorption_of_colours hq e halg hmod X
    refine ⟨σ, h₂.trans ?_, h₀.trans ?_, h₁⟩
    · exact (congrArg (fun φ : (NonAbsorbing.keepingSections q : SSet.{u}) ⟶ V =>
        φ.app (op ⦋1⦌) e.edge) (keepingInclusion_wideValue q (doubled X))).symm
    · exact congrArg (fun φ : nerve SplitFamily.{u} ⟶ V =>
        φ.app (op ⦋1⦌) (ComposableArrows.mk₁ (absorption X)))
          (homVertexEquiv_symm_splitKeepingInclusion q d).symm
  have hu := isUniversalArrow_restrictWide (G := splitIndex) hc existsUnique_doubled hcounit
  have h₂ : IsUniversalArrow (i₀ ≫ restrictWide nonAbsorbing q splitIndex) (d := d) e₁ :=
    hu.comp_of_compStruct (isUniversalArrow_id_of_isHomotopyEquivalence i₀ fun w =>
      isFullyFaithful_iff.1 (isFullyFaithful_splitKeepingInclusion q) d w)
      ((Edge.map_id (i₀.app _ d) (restrictWide nonAbsorbing q splitIndex)).symm ▸
        Edge.CompStruct.compId e₁)
  refine IsUniversalArrow.of_map_fullyFaithful (G := restrictNonAbsorbing q) (H := i₁)
    (isFullyFaithful_keepingInclusion q) ?_
  have key : ∀ (F : (splitKeepingSections q : SSet.{u}) ⟶
      (widePartSections nonAbsorbing q splitIndex.{u} : SSet.{u})),
      i₀ ≫ restrictWide nonAbsorbing q splitIndex = F →
      ∀ e' : Edge (i₁.app _ a) (F.app _ d), e'.edge = e₁.edge → IsUniversalArrow F e' :=
    fun F hF e' he' => by
      subst hF
      rwa [Edge.ext he']
  exact key _ (splitKeepingInclusion_restrictWide q) (e.map i₁) rfl

end FieldTheoryResults.DefectTriple

end
