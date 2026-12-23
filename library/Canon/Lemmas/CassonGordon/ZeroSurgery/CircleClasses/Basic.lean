import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.SingularHomology.CircleDegree
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# The generator of the first homology of the circle

* `SingularHomology.integralH1.circleGenerator`: the class of the identity loop of the circle.
* `SingularHomology.integralH1.circleHomologyOneEquiv_circleGenerator`: the generator has winding
  number one.
* `SingularHomology.integralH1.exists_zsmul_circleGenerator`: every class of the circle is a
  multiple of the class of the identity loop.
* `SingularHomology.integralH1.map_zpowMap_circleGenerator`: the power map multiplies the generator
  by the exponent.
* `SingularHomology.integralH1.map_circleGenerator`: a closed curve carries the generator to the
  class of the loop around it.
* `SingularHomology.integralH1.map_fst_add_map_snd`: the first homology class of a based loop of a
  product is the sum of those of the coordinate loops pushed along the two slices.
-/

open CategoryTheory AlgebraicTopology FundamentalGroup

noncomputable section

namespace SingularHomology

namespace integralH1

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The class of the identity loop of the circle. -/
def circleGenerator : integralH1 Circle :=
  Hurewicz.loopClass (coeffEquiv.{0} ℤ) 1
    (Additive.ofMul (circleClass (ContinuousMap.id Circle)))

/-- The generator has winding number one. -/
theorem circleHomologyOneEquiv_circleGenerator :
    Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ) circleGenerator = 1 := by
  refine (Hurewicz.circleHomologyOneEquiv_loopClass (coeffEquiv.{0} ℤ) (1 : Circle) _).trans ?_
  exact congrArg (fun m : Multiplicative ℤ => ((m.toAdd : ℤ) : ℤ))
    Circle.fundamentalGroupEquiv_circleClass_id

/-- Every class of the circle is a multiple of the class of the identity loop. -/
theorem exists_zsmul_circleGenerator (c : integralH1 Circle) :
    ∃ k : ℤ, c = k • circleGenerator := by
  refine ⟨Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ) c,
    (Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)).injective ?_⟩
  rw [map_zsmul, circleHomologyOneEquiv_circleGenerator, smul_eq_mul, mul_one]

/-- The power map multiplies the generator by the exponent. -/
theorem map_zpowMap_circleGenerator (n : ℤ) :
    map (Circle.zpowMap n) circleGenerator = n • circleGenerator := by
  apply (Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)).injective
  rw [map_zsmul, circleHomologyOneEquiv_circleGenerator, smul_eq_mul]
  refine (Hurewicz.circleHomologyOneEquiv_map_zpowMap (coeffEquiv.{0} ℤ) n circleGenerator).trans ?_
  rw [circleHomologyOneEquiv_circleGenerator]

/-- A closed curve carries the generator to the class of the loop around it. -/
theorem map_circleGenerator (γ : C(Circle, X)) :
    map γ circleGenerator =
      Hurewicz.loopClass (coeffEquiv.{0} ℤ) (γ 1) (Additive.ofMul (circleClass γ)) := by
  exact (Hurewicz.loopClass_map (coeffEquiv.{0} ℤ) γ 1 _).trans rfl

/-- The first homology class of a based loop of a product is the sum of those of the coordinate
loops pushed along the two slices. -/
theorem map_fst_add_map_snd (c : integralH1 (Circle × Circle)) :
    map ((sliceLeft (1 : Circle)).comp ContinuousMap.fst) c +
      map ((sliceRight (1 : Circle)).comp ContinuousMap.snd) c = c := by
  obtain ⟨p, rfl⟩ := Hurewicz.loopClass_surjective (ψ := coeffEquiv.{0} ℤ)
    ((1 : Circle), (1 : Circle)) c
  induction p using Additive.rec with | ofMul p =>
  have h1 := Hurewicz.loopClass_map (coeffEquiv.{0} ℤ)
    ((sliceLeft (1 : Circle)).comp ContinuousMap.fst) ((1 : Circle), (1 : Circle))
    (Additive.ofMul p)
  have h2 := Hurewicz.loopClass_map (coeffEquiv.{0} ℤ)
    ((sliceRight (1 : Circle)).comp ContinuousMap.snd) ((1 : Circle), (1 : Circle))
    (Additive.ofMul p)
  refine (congrArg₂ (· + ·) h1 h2).trans ?_
  let a : FundamentalGroup (Circle × Circle) (1, 1) :=
    FundamentalGroup.map (sliceLeft (1 : Circle)) 1 (FundamentalGroup.map ContinuousMap.fst _ p)
  let b : FundamentalGroup (Circle × Circle) (1, 1) :=
    FundamentalGroup.map (sliceRight (1 : Circle)) 1 (FundamentalGroup.map ContinuousMap.snd _ p)
  have hab : a * b = p := (prodMulEquiv (1 : Circle) (1 : Circle)).injective (by
    refine (map_mul _ a b).trans ?_
    refine (congrArg₂ (· * ·) (prodMulEquiv_map_inl (1 : Circle) (1 : Circle) _)
      (prodMulEquiv_map_inr (1 : Circle) (1 : Circle) _)).trans ?_
    exact Prod.ext (mul_one _) (one_mul _))
  have ha : FundamentalGroup.map ((sliceLeft (1 : Circle)).comp ContinuousMap.fst)
      ((1 : Circle), (1 : Circle)) p = a := by
    induction p using Quotient.inductionOn with | _ l => rfl
  have hb : FundamentalGroup.map ((sliceRight (1 : Circle)).comp ContinuousMap.snd)
      ((1 : Circle), (1 : Circle)) p = b := by
    induction p using Quotient.inductionOn with | _ l => rfl
  change Hurewicz.loopClass (coeffEquiv.{0} ℤ) ((1 : Circle), (1 : Circle)) (Additive.ofMul
      (FundamentalGroup.map ((sliceLeft (1 : Circle)).comp ContinuousMap.fst) _ p)) +
    Hurewicz.loopClass (coeffEquiv.{0} ℤ) ((1 : Circle), (1 : Circle)) (Additive.ofMul
      (FundamentalGroup.map ((sliceRight (1 : Circle)).comp ContinuousMap.snd) _ p)) = _
  rw [ha, hb]
  exact (map_add _ _ _).symm.trans (congrArg (fun q => Hurewicz.loopClass (coeffEquiv.{0} ℤ)
    ((1 : Circle), (1 : Circle)) (Additive.ofMul q)) hab)

end integralH1

end SingularHomology
