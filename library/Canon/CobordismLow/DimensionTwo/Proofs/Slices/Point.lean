import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Regular
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Suspension

/-!
# The point as a product with the interval

The framed point of dimension one, coloured by the direction of the last time, has the positively
framed point of dimension two as its product with the interval, and that point has no critical
point of the last time.

## Main definitions

* `CobordismLow.Slices.baseDirection`: the direction of the last time.
* `CobordismLow.Slices.colouredPoint b`: the framed point of dimension one with the colour `b`.

## Main results

* `CobordismLow.Slices.suspension_app_colouredPoint`: the product of the point with the interval.
* `CobordismLow.Slices.continuousPoint_mem_regularSub`: the point is regular.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism

noncomputable section

namespace CobordismLow.Slices

/-- The direction of the last time: the value of its differential on the standard frame. -/
def baseDirection : Directions :=
  ⟨Pi.single 1 1, fun h ↦ one_ne_zero ((Pi.single_eq_same 1 1).symm.trans (congrFun h 1))⟩

/-- The framed point of dimension one with a colour. -/
def colouredPoint (b : Directions) :
    ((Opens.fieldBord (colouredFrameType Directions)).obj (objectIndex 1)) _⦋0⦌ :=
  ⟨BordismFamily.point 1 0,
    ({ value := fun p ↦ ((Framing.standard 1 ⦋0⦌).toTangentField.value p, b)
       continuous_value :=
        (Framing.standard 1 ⦋0⦌).toTangentField.continuous_value.prodMk continuous_const
       isAdmissible := fun p ↦ ⟨(Framing.standard 1 ⦋0⦌).toTangentField.isAdmissible p, trivial⟩ } :
      TangentField (colouredFrameType Directions) (BordismFamily.point 1 0).total)⟩

/-- The product of the point with the interval is the point. -/
theorem suspBordism_point (l : ℕ) :
    suspBordism (k := fun _ : Fin 2 ↦ 0) (BordismFamily.point 1 l) = BordismFamily.point 2 l :=
  BordismFamily.ext (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) (funext fun _ ↦ Set.ext fun _ ↦
    ⟨fun h ↦ ⟨h.2.1, Fin.forall_fin_two.2 ⟨h.2.2 0, h.1⟩⟩,
      fun h ↦ ⟨h.2 1, h.1, fun _ ↦ h.2 0⟩⟩)

/-- **The product with the interval of the point coloured by the direction of the last time is
the positively framed point.** -/
theorem suspension_app_colouredPoint :
    (suspension.app (objectIndex 2)).app (op ⦋0⦌) (colouredPoint baseDirection) =
      continuousPoint 2 := by
  show suspFamily (k := fun _ : Fin 2 ↦ 0) (a := ⦋0⦌) (colouredPoint baseDirection) = _
  refine StructuredFamily.eq_of_vec_eq (suspBordism_point 0) fun p hp hp' ↦ ?_
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    refine Prod.ext ?_ (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;>
    simp [suspFamily, suspFraming, suspFrame, Opens.value, colouredPoint, baseDirection,
      continuousPoint, Canon.PBordFr.point, Framing.standard, Framing.toTangentField]

/-- The positively framed point has no critical point of the last time. -/
theorem continuousPoint_mem_regularSub (n : ℕ) :
    (regularSub (framingStructure (n + 1))).Mem (d := objectIndex (n + 1)) (l := op ⦋0⦌)
      (continuousPoint (n + 1)) := by
  show IsRegular (BordismFamily.point (n + 1) 0)
  intro p hp w
  rw [BordismFamily.total_point] at hp
  refine ⟨(0, w), ?_, fun _ _ ↦ rfl⟩
  rw [BordismFamily.total_point, verticalTangent_cubeFamily hp,
    show ((0, w) : Ambient (n + 1)) = ∑ i, w i • ((0, Pi.single i 1) : Ambient (n + 1)) from
      Prod.ext (by simp [Prod.fst_sum]) (by ext j; simp [Prod.snd_sum, Pi.single_apply])]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

end CobordismLow.Slices
