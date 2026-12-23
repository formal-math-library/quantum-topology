/-
Triangles are not constant, and configurations at different vertices are apart.
-/
import Canon.FloerAnalysis.MultiDiagram
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.TRI.TriangleVertices
import Canon.Lemmas.FloerAnalysis.TRI.VertexGluing

/-!
# Configurations at different vertices

In a multi-diagram no point lies on the tori of three families, so the three vertices of a
triangle have different values and it is not constant in the coordinates of any vertex.  A
triangle that breaks at one vertex converges to the limit triangle near the others, so it is not
near a configuration with a disc at another vertex.

## Main results

* `FloerAnalysis.MultiDiagram.notMem_torus_of_mem`: no point lies on three tori.
* `FloerAnalysis.IsWhitneyTriangle.apply_vertexPoint_ne`,
  `FloerAnalysis.IsWhitneyTriangle.exists_vertexReading_ne`: triangles are not constant.
* `FloerAnalysis.exists_forall_not_isNearVertex_vertexReading`: disjointness.
-/

open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-- **No point lies on the tori of three families.** -/
theorem MultiDiagram.notMem_torus_of_mem {n : ℕ} (D : MultiDiagram n) {i j l : Fin n}
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {p : SymmetricProductSpace D.Surface D.d}
    (hi : p ∈ torus (range ∘ D.curve i)) (hj : p ∈ torus (range ∘ D.curve j)) :
    p ∉ torus (range ∘ D.curve l) := fun hl => by
  obtain ⟨a, ha, rfl⟩ := hi
  obtain ⟨b, hb, hab⟩ := hj
  obtain ⟨c, hc, hac⟩ := hl
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff a b).1 hab.symm
  obtain ⟨τ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff a c).1 hac.symm
  set m : Fin D.d := ⟨0, D.d_pos⟩
  have h₁ : a m ∈ range (D.curve i m) := ha m
  have h₂ : a m ∈ range (D.curve j (σ.symm m)) := by simpa using hb (σ.symm m)
  have h₃ : a m ∈ range (D.curve l (τ.symm m)) := by simpa using hc (τ.symm m)
  exact (D.no_triple_point i j l hij hjl hil m (σ.symm m) (τ.symm m)).le ⟨⟨h₁, h₂⟩, h₃⟩

variable {X : Type*}

/-- **The values at two vertices differ** when the three sets have no common point. -/
theorem IsWhitneyTriangle.apply_vertexPoint_ne [TopologicalSpace X] {Tα Tβ Tγ : Set X}
    {x y v : X} {u : C(Metric.closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u)
    (hT : ∀ p, p ∈ Tα → p ∈ Tβ → p ∉ Tγ) (k : Fin 3) :
    u (vertexPoint (k - 1)) ≠ u (vertexPoint k) := by
  obtain ⟨-, -, -, ha, hb, hc⟩ := hu
  have hI : u (vertexPoint 0) ∈ Tα ∧ u (vertexPoint 0) ∈ Tγ :=
    ⟨ha _ (by simp [vertexPoint]) (by simp [vertexPoint]),
      hc _ (by simp [vertexPoint]) (by simp [vertexPoint]) (by simp [vertexPoint])⟩
  have h1 : u (vertexPoint 1) ∈ Tβ ∧ u (vertexPoint 1) ∈ Tγ :=
    ⟨hb _ (by simp [vertexPoint]) (by simp [vertexPoint]) (by simp [vertexPoint]),
      hc _ (by simp [vertexPoint]) (by simp [vertexPoint]) (by simp [vertexPoint])⟩
  have h2 : u (vertexPoint 2) ∈ Tα ∧ u (vertexPoint 2) ∈ Tβ :=
    ⟨ha _ (by simp [vertexPoint]) (by simp [vertexPoint]),
      hb _ (by simp [vertexPoint]) (by simp [vertexPoint]) (by simp [vertexPoint])⟩
  fin_cases k <;> intro e
  · exact hT _ h2.1 h2.2 (e ▸ hI.2 : u (vertexPoint 2) ∈ Tγ)
  · exact hT _ hI.1 (e ▸ h1.1 : u (vertexPoint 0) ∈ Tβ) hI.2
  · exact hT _ (e ▸ h2.1 : u (vertexPoint 1) ∈ Tα) h1.1 h1.2

/-- **A triangle is not constant in the coordinates of a vertex.** -/
theorem IsWhitneyTriangle.exists_vertexReading_ne [MetricSpace X] {Tα Tβ Tγ : Set X}
    {x y v : X} {u : C(Metric.closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u)
    (hT : ∀ p, p ∈ Tα → p ∈ Tβ → p ∉ Tγ) (k : Fin 3) :
    ∃ s t, u (vertexReading k s t) ≠ u (vertexPoint (k - 1)) := by
  obtain ⟨R, hR⟩ := (hasLimits_vertexReading u k).atTop _
    (dist_pos.2 (hu.apply_vertexPoint_ne hT k))
  refine ⟨0, R, fun e => ?_⟩
  have h := hR 0 R le_rfl
  rw [e] at h
  exact lt_irrefl _ h

/-- **Configurations at two vertices are apart.** -/
theorem exists_forall_not_isNearVertex_vertexReading [MetricSpace X] {A : Type*}
    [TopologicalSpace A] {ev : A → C(Metric.closedBall (0 : ℂ) 1, X)} {j k : Fin 3} (hjk : j ≠ k)
    (U : C(Metric.closedBall (0 : ℂ) 1, X)) {f₂ f₁' f₂' : Icc (0 : ℝ) 1 → ℝ → X}
    (hne : ∃ s t, f₂' s t ≠ U (vertexPoint j)) :
    ∃ ε > 0, ∀ a : A, ¬ (IsNearVertex (fun s t => U (vertexReading k s t)) f₂ ε
        (fun s t => ev a (vertexReading k s t)) ∧
      IsNearVertex f₁' f₂' ε fun s t => ev a (vertexReading j s t)) :=
  exists_forall_not_isNearVertex U (fun _ _ => rfl)
    (fun s _ ht => exists_vertexReading_eq hjk s ht)
    (fun η hη => (hasLimits_vertexReading U j).atTop η hη) hne

end FloerAnalysis
