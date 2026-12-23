/-
Equivalences over families of boxes give the comparison of Lurie's theorem.
-/
import Canon.FactorizationHomology.BoxComparison
import Canon.FactorizationHomology.LocallyConstant
import Canon.HomologyTheories.Proofs.Currying.Invertible
import Canon.Lemmas.FactorizationHomology.BoxOperad.Readings
import Canon.Lemmas.InfinityCat.EquivalenceCalculus

/-!
# The comparison of algebras through families of boxes

If locally constant factorization algebras on `ℝⁿ` and `E_n`-algebras both restrict by
equivalences to one simplicial set of maps out of families of boxes in `ℝⁿ`, then the composite
equivalence is compared on boxes: its value at the one cube is the value at `ℝⁿ` by local
constancy.

## Main results

* `FactorizationHomology.areNaturallyEquivalent_pre_openBox_pre_top`
* `FactorizationHomology.exists_equivalence_isComparedOnBoxes`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  TopologicalSpace Opposite InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {C : SymmetricMonoidalInfinityCategory.{u}}


/-- The total space of a symmetric monoidal ∞-category is a quasicategory. -/
theorem quasicategory_total (C : SymmetricMonoidalInfinityCategory.{u}) :
    Quasicategory C.total :=
  have : InnerFibration (show C.total ⟶ nerve FinPtd.{u} from C.proj) :=
    C.isSymmetricMonoidal.isCoCartesianFibration.1
  SSet.quasicategory_of_innerFibration (show C.total ⟶ nerve FinPtd.{u} from C.proj)

/-- For locally constant factorization algebras the values at a box and at `ℝⁿ` are naturally
equivalent. -/
theorem areNaturallyEquivalent_pre_openBox_pre_top (a : RnBox n) :
    AreNaturallyEquivalent
      ((locallyConstantFactorizationAlgebras (ULift.{u} (Fin n → ℝ)) n C).ι ≫
        (pre (SSet.const (X := Δ[0])
          (ComposableArrows.mk₀ (OpenFam.single.obj a.openSet) :
            (nerve (OpenFam (ULift.{u} (Fin n → ℝ)))) _⦋0⦌))).app C.total)
      ((locallyConstantFactorizationAlgebras (ULift.{u} (Fin n → ℝ)) n C).ι ≫
        (pre (SSet.const (X := Δ[0])
          (ComposableArrows.mk₀ (OpenFam.single.obj (⊤ : Opens (ULift.{u} (Fin n → ℝ)))) :
            (nerve (OpenFam (ULift.{u} (Fin n → ℝ)))) _⦋0⦌))).app C.total) := by
  let O : SSet.{u} := nerve (OpenFam (ULift.{u} (Fin n → ℝ)))
  let S := locallyConstantFactorizationAlgebras (ULift.{u} (Fin n → ℝ)) n C
  let e : O _⦋1⦌ := ComposableArrows.mk₁ (OpenFam.single.map
    (homOfLE (le_top : a.openSet ≤ ⊤)))
  have := quasicategory_total C
  let W : Δ[0] ⊗ ((S : SSet.{u}) ⊗ Δ[1]) ⟶ C.total :=
    lift (snd _ _ ≫ snd _ _ ≫ yonedaEquiv.symm e) (snd _ _ ≫ fst _ _ ≫ S.ι) ≫
      (ihom.ev O).app C.total
  refine ⟨curry W, uncurry_injective ?_, uncurry_injective ?_, ?_⟩
  · rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_pre]
    simp only [W, ← Category.assoc]
    refine congrArg (· ≫ (ihom.ev O).app C.total) ?_
    ext : 3
    rfl
  · rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_pre]
    simp only [W, ← Category.assoc]
    refine congrArg (· ≫ (ihom.ev O).app C.total) ?_
    ext : 3
    rfl
  · refine HomologyTheories.isInvertibleTransformation_ihom _ fun k => ?_
    rw [uncurry_curry]
    have hlc : IsLocallyConstantFactorizationAlgebra n C
        ((homVertexEquiv O C.total).symm k.2.1) :=
      (vertex_mem_fullSubcomplex_iff k.2.1).1 k.2.2.2
    refine isInvertibleEdge_of_edge_eq
      (f := Edge.mk' (((homVertexEquiv O C.total).symm k.2.1).app _ e))
      ?_ (hlc.2 _ _ le_top ?_ ⟨(Homeomorph.Set.univ _).trans Homeomorph.ulift⟩)
    · rfl
    · exact RnBox.nonempty_openSet_homeomorph _

/-- If locally constant factorization algebras on `ℝⁿ` and `E_n`-algebras are both equivalent,
by restriction, to one simplicial set of maps out of families of boxes, then they are equivalent
by an equivalence that is compared on boxes. -/
theorem exists_equivalence_isComparedOnBoxes
    {T : ((ihom (boxTuples.{u} n)).obj C.total).Subcomplex}
    {R : (locallyConstantFactorizationAlgebras (ULift.{u} (Fin n → ℝ)) n C : SSet.{u}) ⟶ T}
    {R' : (littleCubesAlgebras n C : SSet.{u}) ⟶ T}
    (hR : R ≫ T.ι = (locallyConstantFactorizationAlgebras _ n C).ι ≫
      (pre (boxTupleToOpens.{u} n)).app C.total)
    (hR' : R' ≫ T.ι = (littleCubesAlgebras n C).ι ≫ (pre (boxTupleToCubes.{u} n)).app C.total)
    (h : IsEquivalence R) (h' : IsEquivalence R') :
    ∃ Φ : (locallyConstantFactorizationAlgebras (ULift.{u} (Fin n → ℝ)) n C : SSet.{u}) ⟶
        (littleCubesAlgebras n C : SSet.{u}),
      IsEquivalence Φ ∧
      IsComparedOnBoxes n (locallyConstantFactorizationAlgebras (ULift.{u} (Fin n → ℝ)) n C)
        (littleCubesAlgebras n C) Φ := by
  have := quasicategory_total C
  obtain ⟨hA, hT, G, h₁, h₂⟩ := h'
  have hG : IsEquivalence G := ⟨hT, hA, R', h₂.symm, h₁.symm⟩
  refine ⟨R ≫ G, h.comp hG, ?_⟩
  have hbox := (h₂.symm.comp_left R).comp_right T.ι
  have hfirst : AreNaturallyEquivalent
      ((locallyConstantFactorizationAlgebras _ n C).ι ≫ (pre (boxTupleToOpens.{u} n)).app C.total)
      ((R ≫ G) ≫ (littleCubesAlgebras n C).ι ≫ (pre (boxTupleToCubes.{u} n)).app C.total) := by
    simpa only [Category.comp_id, Category.assoc, hR, hR'] using hbox
  refine ⟨hfirst, ?_⟩
  obtain ⟨a⟩ : Nonempty (RnBox n) := inferInstance
  let v : (boxTuples.{u} n) _⦋0⦌ :=
    ULift.up (ComposableArrows.mk₀ (⟨1, fun _ => a⟩ : BoxTuple n))
  have ho : SSet.const (X := Δ[0]) v ≫ boxTupleToOpens.{u} n = SSet.const (ComposableArrows.mk₀
      (OpenFam.single.obj a.openSet) : (nerve _) _⦋0⦌) := by
    rw [SSet.const_comp]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  have hc : SSet.const (X := Δ[0]) v ≫ boxTupleToCubes.{u} n =
      SSet.const (ULift.up (LittleCubesOperad.vertex n 1) :
        (LittleCubesOperad.lift.{u} n) _⦋0⦌) := by
    rw [SSet.const_comp]
    refine congrArg SSet.const (congrArg ULift.up
      (congrArg ((LittleCubesOperad.ofNerve n).app _) ?_))
    exact ComposableArrows.ext₀ rfl
  have hcube := hfirst.comp_right ((pre (SSet.const (X := Δ[0]) v)).app C.total)
  simp only [Category.assoc, ← NatTrans.comp_app, ← pre_map, ho, hc] at hcube
  exact ((areNaturallyEquivalent_pre_openBox_pre_top a).symm).trans hcube

end FactorizationHomology

end
