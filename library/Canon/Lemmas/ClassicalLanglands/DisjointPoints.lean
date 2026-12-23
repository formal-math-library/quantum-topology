import Canon.ClassicalLanglands.GraphNeighbourhood
import Canon.Lemmas.LanglandsSpectral.SL.CurveCuttingFunctions
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Points in the graphs of disjoint points

Over a reduced base a point of a separated scheme that lies in the graphs of finitely many disjoint
points is locally one of them.

## Main results

* `ClassicalLanglands.exists_eq_choice`: locally constant choices among points are points.
* `ClassicalLanglands.nonempty_locallyConstant_equiv`: the points in the graphs of disjoint points.
-/

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace ClassicalLanglands

variable {B : Scheme.{u}} {S X : Over B} {ι : Type v}

/-- A locally constant choice among points of a scheme is a point. -/
theorem exists_eq_choice (x : ι → (S ⟶ X)) (φ : LocallyConstant S.left ι) :
    ∃ z : S ⟶ X, ∀ t, S.left.fromSpecResidueField t ≫ z.left =
      S.left.fromSpecResidueField t ≫ (x (φ t)).left := by
  let U (i : ι) : S.left.Opens := ⟨φ ⁻¹' {i}, φ.isLocallyConstant.isOpen_fiber i⟩
  have hU : IsOpenCover U := .mk (top_le_iff.1 fun t _ => Opens.mem_iSup.2 ⟨φ t, rfl⟩)
  let 𝒰 := S.left.openCoverOfIsOpenCover U hU
  let g (i : 𝒰.I₀) : 𝒰.X i ⟶ X.left := (U i).ι ≫ (x i).left
  have hg (i j : 𝒰.I₀) :
      pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j := by
    by_cases h : i = j
    · subst h
      exact pullback.condition_assoc _
    · have : IsEmpty ↑(pullback (𝒰.f i) (𝒰.f j)) := ⟨fun t ↦ h ?_⟩
      · exact isInitialOfIsEmpty.hom_ext _ _
      · have h' (i : ι) (y : U i) : φ ((U i).ι y) = i := y.2
        exact (h' i _).symm.trans ((congrArg φ
          congr($(pullback.condition (f := 𝒰.f i) (g := 𝒰.f j)) t)).trans (h' j _))
  have h (i : 𝒰.I₀) : 𝒰.f i ≫ 𝒰.glueMorphisms g hg = g i := Scheme.Cover.ι_glueMorphisms 𝒰 g hg i
  refine ⟨Over.homMk (𝒰.glueMorphisms g hg) (𝒰.hom_ext _ _ fun i => ?_), fun t => ?_⟩
  · rw [reassoc_of% h i]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w (x i)))
  · let f : (U (φ t)).toScheme ⟶ S.left := (U (φ t)).ι
    let s : (U (φ t)).toScheme := ⟨t, rfl⟩
    have e : Spec.map (f.residueFieldMap s) ≫ S.left.fromSpecResidueField t =
        (U (φ t)).toScheme.fromSpecResidueField s ≫ f :=
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f s
    refine (cancel_epi (Spec.map (f.residueFieldMap s))).1 ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (_ ≫ ·) (h (φ t))).trans ?_
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e.symm)).trans (Category.assoc _ _ _)

/-- **Points in the graphs of disjoint points** of a separated scheme with values in a reduced
scheme are the locally constant choices among these points. -/
theorem nonempty_locallyConstant_equiv [IsReduced S.left] [IsSeparated X.hom] [Finite ι]
    (x : ι → (S ⟶ X)) (hx : ∀ i j, i ≠ j →
      LiesOffGraphs (fun _ : PUnit.{1} => (x i).left) (𝟙 _) (x j).left) :
    Nonempty (LocallyConstant S.left ι ≃
      {z : S ⟶ X // LiesInGraphs (fun i => (x i).left) (𝟙 _) z.left}) := by
  choose F hF using exists_eq_choice x
  have hx' {i j : ι} {t : S.left} (h : S.left.fromSpecResidueField t ≫ (x j).left =
      S.left.fromSpecResidueField t ≫ (x i).left) : i = j := by
    by_contra hne
    exact hx i j hne t PUnit.unit (h.trans (congrArg (_ ≫ ·) (Category.id_comp _).symm))
  refine ⟨Equiv.ofBijective (fun φ => ⟨F φ, fun t => ⟨φ t, (hF φ t).trans
    (congrArg (_ ≫ ·) (Category.id_comp _).symm)⟩⟩) ⟨fun φ ψ h => LocallyConstant.ext fun t =>
      hx' ((hF ψ t).symm.trans ((congrArg (fun z => _ ≫ z.1.left) h.symm).trans (hF φ t))),
    fun ⟨z, h⟩ => ?_⟩⟩
  simp only [LiesInGraphs, Category.id_comp] at h
  choose i hi using h
  have hc (s : Set ι) : IsClosed (i ⁻¹' s) := by
    have : i ⁻¹' s = ⋃ j ∈ s, {t : S.left | S.left.fromSpecResidueField t ≫ z.left =
        S.left.fromSpecResidueField t ≫ (x j).left} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      exact ⟨fun h => ⟨i t, h, hi t⟩, fun ⟨j, hj, h⟩ => hx' (h.symm.trans (hi t)) ▸ hj⟩
    rw [this]
    exact s.toFinite.isClosed_biUnion fun j _ =>
      LanglandsSpectral.isClosed_setOf_fromSpecResidueField_eq X.hom
        ((Over.w z).trans (Over.w (x j)).symm)
  let φ : LocallyConstant S.left ι := ⟨i, fun s => isClosed_compl_iff.1 (hc sᶜ)⟩
  refine ⟨φ, Subtype.ext (Over.OverMorphism.ext ?_)⟩
  exact ext_of_fromSpecResidueField_eq _ _ X.hom Set.univ dense_univ
    (fun t _ => (hF φ t).trans (hi t).symm) ((Over.w _).trans (Over.w z).symm)

end ClassicalLanglands
