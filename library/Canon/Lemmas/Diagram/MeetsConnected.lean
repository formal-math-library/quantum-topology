/-
Diagrams in one piece: the components are chained by common points.
-/
import Canon.Diagram.SphereIsotopy
import Canon.Lemmas.Diagram.MoveCrossings
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants

/-!
# Plane diagrams in one piece

Two components of a plane diagram meet if they have a point in common.  The diagram is in one
piece if any two components are joined by a chain of components, each meeting the next.

## Main results

* `Diagram.PlaneDiagram.MeetsConnected.of_sphereIsotopic`: an isotopy of the sphere keeps this.
* `Diagram.PlaneDiagram.AddsBigon.meets`, `Diagram.PlaneDiagram.AddsBigon.meets_of_meets`: after
  pushing one strand over another the two strands meet, and what met before still meets.
-/

namespace Diagram

/-- The plane is put into the sphere injectively: stereographic projection undoes it. -/
theorem toTwoSphere_injective' : Function.Injective toTwoSphere := by
  refine Function.LeftInverse.injective (g := fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    => !₂[p.1 0 / (1 - p.1 2), p.1 1 / (1 - p.1 2)]) fun x => ?_
  have h : ‖twoSphereVec x‖ = x 0 ^ 2 + x 1 ^ 2 + 1 := by
    rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [twoSphereVec]
    ring
  have h0 : x 0 ^ 2 + x 1 ^ 2 + 1 ≠ 0 := by positivity
  have v0 : twoSphereVec x 0 = 2 * x 0 := rfl
  have v1 : twoSphereVec x 1 = 2 * x 1 := rfl
  have v2 : twoSphereVec x 2 = x 0 ^ 2 + x 1 ^ 2 - 1 := rfl
  have h2 : 1 - (x 0 ^ 2 + x 1 ^ 2 + 1)⁻¹ * (x 0 ^ 2 + x 1 ^ 2 - 1) =
      2 / (x 0 ^ 2 + x 1 ^ 2 + 1) := by
    field_simp
    ring
  ext l
  fin_cases l <;> simp [toTwoSphere, h, v0, v1, v2, h2] <;> field_simp

namespace PlaneDiagram

open Set

variable {n : ℕ} {D D' : PlaneDiagram n}

/-- The `i`-th and the `j`-th component have a point in common. -/
def Meets (D : PlaneDiagram n) (i j : Fin n) : Prop :=
  ∃ s t, D i s = D j t

/-- Any two components are joined by a chain of components, each meeting the next. -/
def MeetsConnected (D : PlaneDiagram n) : Prop :=
  ∀ i j, Relation.ReflTransGen D.Meets i j

/-- Meeting of components is symmetric. -/
theorem Meets.symm {i j : Fin n} (h : D.Meets i j) : D.Meets j i := by
  obtain ⟨s, t, h⟩ := h
  exact ⟨t, s, h.symm⟩

/-- An isotopy of the sphere carries components that meet to components that meet. -/
theorem SphereIsotopic.exists_meets_iff (h : D.SphereIsotopic D') :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j, D'.Meets i j ↔ D.Meets (σ i) (σ j) := by
  obtain ⟨σ, φ, hφ, ⟨-, -, ψ, -, -, h1⟩, -⟩ := h
  have key : ∀ i j s t, D' i s = D' j t ↔ D (σ i) (φ i s) = D (σ j) (φ j t) := fun i j s t => by
    have e1 := congrFun h1 (i, s)
    have e2 := congrFun h1 (j, t)
    simp only [Function.comp_apply] at e1 e2
    rw [← toTwoSphere_injective'.eq_iff, ← e1, ← e2]
    exact (ψ 1).injective.eq_iff.trans toTwoSphere_injective'.eq_iff
  refine ⟨σ, fun i j => ⟨fun ⟨s, t, h⟩ => ⟨_, _, (key i j s t).1 h⟩, fun ⟨s, t, h⟩ => ?_⟩⟩
  obtain ⟨s', rfl⟩ := (hφ i).surjective s
  obtain ⟨t', rfl⟩ := (hφ j).surjective t
  exact ⟨s', t', (key i j s' t').2 h⟩

/-- An isotopy of the sphere keeps a diagram in one piece. -/
theorem MeetsConnected.of_sphereIsotopic (hc : D.MeetsConnected) (h : D.SphereIsotopic D') :
    D'.MeetsConnected := by
  obtain ⟨σ, hσ⟩ := h.exists_meets_iff
  intro i j
  have := Relation.ReflTransGen.lift (p := D'.Meets) σ.symm
    (fun a b hab => (hσ _ _).2 (by simpa using hab)) _ _ (hc (σ i) (σ j))
  simpa [Function.onFun] using this

variable {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j : Fin n} {a b a' b' : ℝ} {p q : ℝ × ℝ}

/-- After pushing one strand over another the two strands meet. -/
theorem AddsBigon.meets (h : AddsBigon D D' c r i j a b a' b' p q) : D'.Meets i j :=
  ⟨p.1, p.2, h.fst_mem_arcMeet.2.2⟩

/-- After pushing one strand over another, components that met before still meet. -/
theorem AddsBigon.meets_of_meets (h : AddsBigon D D' c r i j a b a' b' p q) {l m : Fin n}
    (hlm : D.Meets l m) : D'.Meets l m := by
  obtain ⟨s, t, hst⟩ := hlm
  by_cases hl : l = m
  · subst hl
    exact ⟨s, s, rfl⟩
  have hcr : D l s ∈ D.crossings := ⟨l, m, s, t, rfl, hst.symm, fun hs => hl hs.1⟩
  have hout : D l s ∉ Metric.closedBall c r := fun hb =>
    h.notMem_crossings_of_mem_closedBall hb hcr
  have hkeep : ∀ k u, D k u = D l s → D' k u = D l s := fun k u hku => by
    refine ((h.1.1 k u fun hO => hout ?_).1).trans hku
    exact hku ▸ Metric.ball_subset_closedBall ((h.1.2.1.2 k u).2 hO)
  exact ⟨s, t, (hkeep l s rfl).trans (hkeep m t hst.symm).symm⟩

/-- After pushing one strand over another a diagram in one piece is in one piece. -/
theorem MeetsConnected.of_addsBigon (hc : D.MeetsConnected)
    (h : AddsBigon D D' c r i j a b a' b' p q) : D'.MeetsConnected :=
  fun l m => Relation.ReflTransGen.mono (fun _ _ h' => h.meets_of_meets h') _ _ (hc l m)

end PlaneDiagram

end Diagram
