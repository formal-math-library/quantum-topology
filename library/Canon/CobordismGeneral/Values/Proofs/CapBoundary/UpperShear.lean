import Canon.CobordismGeneral.Values.Proofs.CapBoundary.ShearedSphere
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.UpperImage

/-!
# The upper image of sheared families

A shear in a time commutes with the reflection of another time and with the flip of sliced values.
So the upper image of the sheared lower hemisphere is the sheared upper hemisphere.

## Main results

* `CobordismGeneral.Values.reverseStructured_liftStructured`: shears and reflections commute.
* `CobordismGeneral.Values.upperImageMap_liftStructured`: so do shears and upper images.
* `CobordismGeneral.Values.upperImageMap_hemisphereMember`: upper images of lower hemispheres.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismLow (Local.Index)
open CobordismLow.Opens (value mapValue)
open CobordismGeneral.Slices (slicedType)

noncomputable section

namespace CobordismGeneral.Values

variable {N m l : ℕ} {a : SimplexCategory} {k k' : Fin N → ℕ} {r i : Fin N}

/-- A shear commutes with the reflection of another time. -/
theorem liftTime_reflectTimes (h : r ≠ i) (t : ℝ) (e : Ambient N) :
    liftTime r t (reflectTimes i e) = reflectTimes i (liftTime r t e) := by
  refine Prod.ext (by simp) (funext fun j ↦ ?_)
  rcases eq_or_ne j r with rfl | hj
  · simp [timeSign_of_ne i h, liftTime_snd_self]
  · simp [liftTime_snd_of_ne r _ _ hj]

/-- A shear of points commutes with the reflection of another time. -/
theorem liftPoint_reversePoint (h : r ≠ i) (c : C(TopologicalSimplex l, ℝ)) (p : Point N l) :
    liftPoint r c (reversePoint i p) = reversePoint i (liftPoint r c p) :=
  Prod.ext (liftTime_reflectTimes h _ _) rfl

/-- **Shears and reflections commute.** -/
theorem reverseStructured_liftStructured {D : FieldType N} {J : IntervalGrid k' a.len}
    {c : C(TopologicalSimplex a.len, ℝ)} (hri : r ≠ i)
    (hD : ∀ t x, D.map (reflectTimes i : Ambient N →ₗ[ℝ] Ambient N)
        (D.map (liftTime r t : Ambient N →ₗ[ℝ] Ambient N) x) =
      D.map (liftTime r t : Ambient N →ₗ[ℝ] Ambient N)
        (D.map (reflectTimes i : Ambient N →ₗ[ℝ] Ambient N) x))
    (σ : StructuredFamily (fieldStructure D) m k a) (h : IsLiftable r σ.family J c)
    (h' : IsLiftable r (reverseStructured i σ).family (reverseGrid i J) c) :
    reverseStructured i (liftStructured σ h) = liftStructured (reverseStructured i σ) h' := by
  refine StructuredFamily.eq_of_value_eq
    (BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ ?_
  · change liftPoint r (-c) (reversePoint i p) ∈ σ.family.part β ∧
        timeParam (reversePoint i p) ∈ J.box ↔
      reversePoint i (liftPoint r (-c) p) ∈ σ.family.part β ∧
        timeParam p ∈ (reverseGrid i J).box
    rw [liftPoint_reversePoint hri, timeParam_mem_box_reverseGrid]
  · refine (hD _ _).trans (congrArg (fun x ↦ D.map _ (D.map _ x)) ?_)
    exact (σ.str : TangentField D σ.family.total).value_congr
      (liftPoint_reversePoint hri (-c) p) _ _

variable {n : ℕ}

/-- On sliced values shears commute with reflections of other times. -/
theorem map_reflectTimes_map_liftTime {s : Fin (n + 1)} (h : s ≠ Fin.last n) (t : ℝ)
    (x : (slicedType (n + 1)).Value) :
    (slicedType (n + 1)).map
        (reflectTimes (Fin.last n) : Ambient (n + 1) →ₗ[ℝ] Ambient (n + 1))
        ((slicedType (n + 1)).map (liftTime s t : Ambient (n + 1) →ₗ[ℝ] Ambient (n + 1)) x) =
      (slicedType (n + 1)).map (liftTime s t : Ambient (n + 1) →ₗ[ℝ] Ambient (n + 1))
        ((slicedType (n + 1)).map
          (reflectTimes (Fin.last n) : Ambient (n + 1) →ₗ[ℝ] Ambient (n + 1)) x) :=
  Prod.ext (funext fun _ ↦ (liftTime_reflectTimes h t _).symm) rfl

variable {j : ℕ} {d : Local.Index (j + 1 + 1)} {L : SimplexCategoryᵒᵖ}
  {κ : Fin (j + 1 + 1) → ℕ} {J : IntervalGrid (fun i ↦ (d.2.unop i).len) L.unop.len}
  {c : C(TopologicalSimplex L.unop.len, ℝ)}

/-- **Upper images of sheared families.** -/
theorem upperImageMap_liftStructured
    (σ : StructuredFamily (fieldStructure (slicedType (j + 1 + 1)))
      (HigherCat.Bridge.toCanonGamma.obj d.1).card κ L.unop)
    (h : IsLiftable (cutDir j) σ.family J c)
    (hσ : ∀ p : (reverseStructured (Fin.last (j + 1)) σ).family.total,
      (slicedType (j + 1 + 1)).IsAdmissible
        (verticalTangent (reverseStructured (Fin.last (j + 1)) σ).family.total p.1)
        (flipLast (value (reverseStructured (Fin.last (j + 1)) σ) p)))
    (h' : IsLiftable (cutDir j) (reverseStructured (Fin.last (j + 1)) σ).family
      (reverseGrid (Fin.last (j + 1)) J) c) :
    ((upperImageMap (j + 1)).app d).app L (liftStructured σ h) =
      liftStructured (mapValue flipLast (reverseStructured (Fin.last (j + 1)) σ) hσ) h' := by
  have e := reverseStructured_liftStructured cutDir_ne_levelDir
    (map_reflectTimes_map_liftTime cutDir_ne_levelDir) σ h h'
  refine Eq.trans ?_ (mapValue_liftStructured _ (fun _ x ↦ flipLast_map _ x) _ h' hσ fun p ↦ ?_)
  · exact StructuredFamily.eq_of_value_eq (congrArg (fun τ ↦ τ.family) e :) fun p hp hp' ↦
      congrArg flipLast (StructuredFamily.value_congr e hp hp')
  · exact isAdmissible_flipLast _ _
      (((liftStructured (reverseStructured (Fin.last (j + 1)) σ) h').str :
        TangentField (slicedType (j + 1 + 1)) _).isAdmissible p)

/-- **The upper image of a sheared lower hemisphere is the sheared upper hemisphere.** -/
theorem upperImageMap_hemisphereMember {a : SimplexCategory}
    (g : C(TopologicalSimplex a.len, unitInterval)) {c : C(TopologicalSimplex a.len, ℝ)}
    (h : IsLiftable (cutDir j) (hemisphereMember (n := j + 1) g).family
      (hemisphereMember (n := j + 1) g).family.intervals c)
    (h' : IsLiftable (cutDir j) (upperMember (n := j + 1) g).family
      (upperMember (n := j + 1) g).family.intervals c) :
    ((upperImageMap (j + 1)).app (cubeCell (j + 1))).app (Opposite.op a)
        (liftStructured (hemisphereMember (n := j + 1) g) h) =
      liftStructured (upperMember (n := j + 1) g) h' :=
  upperImageMap_liftStructured (d := cubeCell (j + 1)) (L := Opposite.op a)
    (hemisphereMember (n := j + 1) g) h _ h'

end CobordismGeneral.Values
