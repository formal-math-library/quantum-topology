import Canon.CobordismLow.DimensionOne.Proofs.Open.ArcMap
import Canon.CobordismLow.DimensionOne.Proofs.Open.Straighten

/-!
# The two ends of straightened arcs

Straightened arcs start at the arcs and end at arcs independent of the parameter, so that they
give a homotopy from the map of the arcs to a constant one.

## Main results

* `CobordismLow.DimensionOne.Arcs.IsCut.ι₀_toOpenBord_straighten`: straightened arcs start at the
  arcs.
* `CobordismLow.DimensionOne.Arcs.IsCut.ι₁_toOpenBord_straighten`: they end at a constant map.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon.Bordism
open scoped unitInterval

namespace CobordismLow.DimensionOne.Arcs

variable {P : Type} [TopologicalSpace P]

section Simplex

variable {m : ℕ} {A : Arcs P m} {k : Fin 1 → ℕ} {D : IntervalData P (k 0)} {s₀ : P}
  {D' : IntervalData (P × I) (k 0)}

/-- Over the start of straightening straightened arcs give the families of the arcs. -/
theorem IsCut.simplex_straighten_zero (hA : A.IsCut D) (hB : (A.straighten s₀).IsCut D')
    (hc : D'.centre = (D.straighten s₀).centre) (hr : ∀ s, D'.radius (s, 0) = D.radius s)
    {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P)) :
    hA.simplex (k := k) g = hB.simplex (g.prodMk (ContinuousMap.const _ 0)) := by
  obtain ⟨h₀, h₁, -⟩ := stage_zero_one
  refine hA.simplex_congr g hB _ (Equiv.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl) ?_ (fun i u s ↦ ?_)
    fun i u s ↦ ?_
  · refine funext fun i ↦ ?_
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    ext <;> simp [hr, hc, IntervalData.straighten_centre, h₁]
  · change inclLinear 1 (2 * A.coords + 3) ((A.straighten s₀).curve i (u, g s, 0)) =
      inclLinear 1 A.coords (A.curve i (u, g s))
    rw [← inclLinear_shiftCoords_zero (A.curve i (u, g s)).1 (A.curve i (u, g s)).2]
    refine congrArg _ (Prod.ext ?_ (funext fun n ↦ ?_))
    · simp [straighten, h₀, h₁]
    · obtain rfl : n = 0 := Fin.fin_one_eq_zero n
      simp [straighten, time, h₁]
  · change (A.straighten s₀).speed i (u, g s, 0) •
      inclLinear 1 (2 * A.coords + 3) ((A.straighten s₀).velocity i (u, g s, 0)) = _
    refine congrArg₂ _ (by simp [straighten, h₁]) ?_
    rw [← inclLinear_shiftCoords_zero (A.velocity i (u, g s)).1 (A.velocity i (u, g s)).2,
      velocity_straighten]
    refine congrArg _ (Prod.ext ?_ (funext fun n ↦ ?_))
    · simp only [h₀, h₁, sub_zero, one_smul, zero_smul]
      exact add_zero _
    · obtain rfl : n = 0 := Fin.fin_one_eq_zero n
      simp [h₁]

/-- Over the end of straightening straightened arcs do not depend on the parameter. -/
theorem IsCut.simplex_straighten_one (hB : (A.straighten s₀).IsCut D')
    (hc : D'.centre = (D.straighten s₀).centre)
    (hr : ∀ s, D'.radius (s, 1) = D'.radius (s₀, 1))
    {a : SimplexCategory} (g g' : C(Canon.TopologicalSimplex a.len, P)) :
    hB.simplex (k := k) (g.prodMk (ContinuousMap.const _ 1)) =
      hB.simplex (g'.prodMk (ContinuousMap.const _ 1)) := by
  obtain ⟨-, -, h₁⟩ := stage_zero_one
  refine hB.simplex_congr _ hB _ (Equiv.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl) ?_ (fun i u s ↦ ?_)
    fun i u s ↦ ?_
  · refine funext fun i ↦ ?_
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    ext j s <;> simp [hr (g s), hr (g' s), hc, IntervalData.straighten_centre, h₁]
  · refine congrArg (inclLinear 1 _) ?_
    simp [straighten, h₁]
    exact ⟨rfl, rfl⟩
  · exact congrArg₂ _ (by simp [straighten, h₁]) (congrArg _
      (((velocity_straighten A s₀ i u (g' s) 1).trans (by simp [h₁])).trans
        (velocity_straighten A s₀ i u (g s) 1).symm))

end Simplex

variable {d : Index} {A : Arcs P d.1} {D : IntervalData P (d.2.unop 0).len} {s₀ : P}
  {D' : IntervalData (P × I) (d.2.unop 0).len} {K : SSet.{0}}

/-- The homotopy of straightened arcs starts at the map of the arcs. -/
theorem IsCut.ι₀_toOpenBord_straighten (hA : A.IsCut D) (hB : (A.straighten s₀).IsCut D')
    (hc : D'.centre = (D.straighten s₀).centre) (hr : ∀ s, D'.radius (s, 0) = D.radius s)
    (R : SimplexReading K P) :
    SSet.ι₀ ≫ hB.toOpenBord (d := d) R.cylinder = hA.toOpenBord R := by
  ext L x
  refine Subtype.ext (Eq.trans ?_ (hA.simplex_straighten_zero hB hc hr (R.read x)).symm)
  exact congrArg (fun g ↦ hB.simplex (k := fun i ↦ (d.2.unop i).len) g)
    (ContinuousMap.ext fun s ↦ Prod.ext rfl (Subtype.ext (edgeParam_ι₀ x s)))

/-- The homotopy of straightened arcs ends at a constant map. -/
theorem IsCut.ι₁_toOpenBord_straighten (hB : (A.straighten s₀).IsCut D')
    (hc : D'.centre = (D.straighten s₀).centre)
    (hr : ∀ s, D'.radius (s, 1) = D'.radius (s₀, 1)) (R : SimplexReading K P) :
    SSet.ι₁ ≫ hB.toOpenBord (d := d) R.cylinder =
      SSet.const (show (openBord.obj d) _⦋0⦌ from
        ⟨hB.simplex (k := fun i ↦ (d.2.unop i).len) (a := ⦋0⦌) (ContinuousMap.const _ (s₀, 1)),
          hB.hasNoCompactPiece_simplex _⟩) := by
  ext L x
  refine Subtype.ext (Eq.trans ?_ (hB.simplex_comp_map _ _))
  refine (congrArg (fun g ↦ hB.simplex (k := fun i ↦ (d.2.unop i).len) g)
    (ContinuousMap.ext fun s ↦ Prod.ext (by rfl) (Subtype.ext (edgeParam_ι₁ x s)))).trans
    (hB.simplex_straighten_one hc hr (R.read x) (ContinuousMap.const _ s₀))

end CobordismLow.DimensionOne.Arcs
