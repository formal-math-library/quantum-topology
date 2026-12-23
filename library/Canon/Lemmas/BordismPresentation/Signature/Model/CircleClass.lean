/-
The first cohomology classes of maps to the circle.
-/
import Canon.Lemmas.Manifold.TorusFirstCohomology
import Canon.Lemmas.SingularCohomology.Chains

/-!
# Classes of maps to the circle

A map to `ℝ / ℤ` has a real class of degree one, pulled back from the winding class of the first
factor of the torus.  It only depends on the homotopy class of the map, is additive and is natural,
so it vanishes for a map with a real lift.  A map which extends gives a class of the restriction.

## Main definitions

* `BordismPresentation.SignatureLayer.circleClass`: this class.

## Main results

* `BordismPresentation.SignatureLayer.circleClass_comp`.
* `BordismPresentation.SignatureLayer.circleClass_eq_of_lift`.
* `BordismPresentation.SignatureLayer.circleClass_add`.
* `BordismPresentation.SignatureLayer.circleClass_fst`, `circleClass_snd`: the winding classes of
  the torus.
* `BordismPresentation.SignatureLayer.circleClass_mem_range`.
-/

open AlgebraicTopology AlgebraicTopology.TorusCup CategoryTheory

noncomputable section

namespace BordismPresentation.SignatureLayer

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The class of a map to the circle. -/
def circleClass (g : C(X, UnitAddCircle)) : singularCohomologyB ℝ X ℝ 1 :=
  singularCohomologyB.map ℝ ℝ 1 (g.prodMk (ContinuousMap.const X (0 : UnitAddCircle)))
    (windClassOne ℝ)

/-- The class of a composite is the pulled back class. -/
theorem circleClass_comp (h : C(X, Y)) (g : C(Y, UnitAddCircle)) :
    circleClass (g.comp h) = singularCohomologyB.map ℝ ℝ 1 h (circleClass g) := by
  rw [circleClass, circleClass]
  exact LinearMap.congr_fun
    (singularCohomologyB.map_comp ℝ ℝ 1 (g.prodMk (ContinuousMap.const Y (0 : UnitAddCircle))) h)
    (windClassOne ℝ)

/-- Homotopic maps have one class. -/
theorem circleClass_eq_of_homotopic {g g' : C(X, UnitAddCircle)} (h : g.Homotopic g') :
    circleClass g = circleClass g' :=
  LinearMap.congr_fun (singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1
    (h.prodMk (ContinuousMap.Homotopic.refl (ContinuousMap.const X (0 : UnitAddCircle))))) _

/-- Maps which differ by a real function have one class. -/
theorem circleClass_eq_of_lift {g g' : C(X, UnitAddCircle)} (ℓ : C(X, ℝ))
    (h : ∀ x, g' x = g x + (ℓ x : UnitAddCircle)) : circleClass g = circleClass g' := by
  refine circleClass_eq_of_homotopic ⟨{
    toFun := fun p => g p.2 + (((p.1 : ℝ) * ℓ p.2 : ℝ) : UnitAddCircle)
    continuous_toFun := by
      refine (g.continuous.comp continuous_snd).add ((AddCircle.continuous_mk' 1).comp ?_)
      fun_prop
    map_zero_left := fun x => by simp
    map_one_left := fun x => by simp [h x] }⟩

/-- A map which extends gives a class of the restriction. -/
theorem circleClass_mem_range {ι : C(X, Y)} {g : C(X, UnitAddCircle)} {G : C(Y, UnitAddCircle)}
    (h : ∀ x, G (ι x) = g x) :
    circleClass g ∈ LinearMap.range (singularCohomologyB.map ℝ ℝ 1 ι) := by
  refine ⟨circleClass G, ?_⟩
  rw [← circleClass_comp]
  exact congrArg circleClass (ContinuousMap.ext h)

/-- The first coordinate of the torus. -/
def fstMap : C(TorusCup.Torus, UnitAddCircle) := ⟨Prod.fst, continuous_fst⟩

/-- The second coordinate of the torus. -/
def sndMap : C(TorusCup.Torus, UnitAddCircle) := ⟨Prod.snd, continuous_snd⟩

/-- The value on the loop of a segment with integer ends. -/
theorem circleClass_segLoop (g : C(TorusCup.Torus, UnitAddCircle)) (P Q : ℝ × ℝ)
    (hP : cover P = base) (hQ : cover Q = base) (k : ℤ) (hg : ∀ t : ℝ, g (cover
      ((1 - t) • P + t • Q)) = ((t * k : ℝ) : UnitAddCircle)) :
    singularCohomologyOneEquivHom ℝ TorusCup.Torus ℝ base (circleClass g)
        (Additive.ofMul (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (segLoop P Q hP hQ)))) = k := by
  have h0 : cover ((0 : ℝ), (0 : ℝ)) = base := cover_zero
  have hk : cover ((k : ℝ), (0 : ℝ)) = base := by
    simp [TorusCup.cover, TorusCup.base]
  rw [circleClass, windClassOne, singularCohomologyB.map_mk, singularCohomologyOneEquivHom_mk,
    coe_singularCocycleMap, singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath]
  have e : SingularSimplex.ofPath ((segLoop P Q hP hQ).map
      (g.prodMk (ContinuousMap.const TorusCup.Torus (0 : UnitAddCircle))).continuous) =
      SingularSimplex.seg cover ((0 : ℝ), (0 : ℝ)) ((k : ℝ), (0 : ℝ)) := by
    rw [seg_cover_eq _ _ h0 hk]
    refine SingularSimplex.ext_toMap fun z => ?_
    rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath]
    simp only [Path.map_coe, Function.comp_apply]
    refine Prod.ext ?_ ?_
    · exact (hg _).trans (by simp [segLoop, TorusCup.cover])
    · simp [segLoop, TorusCup.cover]
  rw [e]
  exact congrArg (Int.cast : ℤ → ℝ) (windCochainOne_seg _ _ h0 hk k (by simp))

/-- A map linear on the two circles has the class of the same combination of winding classes. -/
theorem circleClass_linear (g : C(TorusCup.Torus, UnitAddCircle)) (i j : ℤ)
    (hg : ∀ p : TorusCup.Torus, g p = i • p.1 + j • p.2) :
    circleClass g = (i : ℝ) • windClassOne ℝ + (j : ℝ) • windClassTwo ℝ := by
  rw [eq_smul_windClassOne_add_smul_windClassTwo ℝ (circleClass g)]
  have h₁ : singularCohomologyOneEquivHom ℝ TorusCup.Torus ℝ base (circleClass g) loopOne = i :=
    circleClass_segLoop g (0, 0) (1, 0) cover_zero cover_one_zero i fun t => by
      rw [hg]
      simp [TorusCup.cover, ← AddCircle.coe_zsmul, mul_comm]
  have h₂ : singularCohomologyOneEquivHom ℝ TorusCup.Torus ℝ base (circleClass g) loopTwo = j :=
    circleClass_segLoop g (0, 0) (0, 1) cover_zero cover_zero_one j fun t => by
      rw [hg]
      simp [TorusCup.cover, ← AddCircle.coe_zsmul, mul_comm]
  rw [h₁, h₂]

/-- The class of the first coordinate is the first winding class. -/
theorem circleClass_fst : circleClass fstMap = windClassOne ℝ := by
  simp [circleClass_linear fstMap 1 0 fun p => by simp [fstMap]]

/-- The class of the second coordinate is the second winding class. -/
theorem circleClass_snd : circleClass sndMap = windClassTwo ℝ := by
  simp [circleClass_linear sndMap 0 1 fun p => by simp [sndMap]]

/-- The class of an integral combination of two maps. -/
theorem circleClass_add (g g' : C(X, UnitAddCircle)) (i j : ℤ) :
    circleClass (i • g + j • g') = (i : ℝ) • circleClass g + (j : ℝ) • circleClass g' := by
  have e₁ : circleClass g = singularCohomologyB.map ℝ ℝ 1 (g.prodMk g') (windClassOne ℝ) := by
    rw [← circleClass_fst, ← circleClass_comp]
    rfl
  have e₂ : circleClass g' = singularCohomologyB.map ℝ ℝ 1 (g.prodMk g') (windClassTwo ℝ) := by
    rw [← circleClass_snd, ← circleClass_comp]
    rfl
  rw [e₁, e₂, ← map_smul, ← map_smul, ← map_add,
    ← circleClass_linear (i • fstMap + j • sndMap) i j fun p => by simp [fstMap, sndMap],
    ← circleClass_comp]
  exact congrArg circleClass (ContinuousMap.ext fun x => by simp [fstMap, sndMap])

end BordismPresentation.SignatureLayer
