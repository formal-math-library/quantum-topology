/-
Moving the basepoint of a Heegaard diagram with one basepoint.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface

/-!
# Moving the basepoint of a Heegaard diagram

With one basepoint the surface without the lower circles is connected, and so is the surface
without the upper circles, so any point of the surface off all circles can serve as the basepoint.
-/

open scoped Manifold ContDiff

namespace FloerAnalysis

open HeegaardFloer

/-- In a pointed diagram with one basepoint the basepoint can be moved to any point of the
surface off all circles. -/
theorem isPointedHeegaardDiagram_basepoint {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ}
    {H₁ H₂ : Set M} {α β : Fin (g + 1 - 1) → Circle → M} {w : Fin 1 → M}
    (h : Manifold3.IsPointedHeegaardDiagram g 1 H₁ H₂ α β w) {w' : M}
    (hw : w' ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β)) :
    Manifold3.IsPointedHeegaardDiagram g 1 H₁ H₂ α β fun _ => w' := by
  have key : ∀ {A : Set M}, w' ∈ (H₁ ∩ H₂) \ A →
      (∀ x ∈ (H₁ ∩ H₂) \ A, ∃! i, w i ∈ connectedComponentIn ((H₁ ∩ H₂) \ A) x) →
      ∀ x ∈ (H₁ ∩ H₂) \ A, ∃! _i : Fin 1, w' ∈ connectedComponentIn ((H₁ ∩ H₂) \ A) x := by
    intro A hA hc x hx
    obtain ⟨i, hi, -⟩ := hc x hx
    obtain ⟨j, hj, -⟩ := hc w' hA
    obtain rfl := Subsingleton.elim i j
    refine ⟨0, ?_, fun _ _ => Subsingleton.elim _ _⟩
    rw [(connectedComponentIn_eq hi).trans (connectedComponentIn_eq hj).symm]
    exact mem_connectedComponentIn hA
  exact
    { h with
      basepoint_injective := fun _ _ _ => Subsingleton.elim _ _
      basepoint_mem := fun _ => hw
      lower_component := key ⟨hw.1, fun h' => hw.2 (Or.inl h')⟩ h.lower_component
      upper_component := key ⟨hw.1, fun h' => hw.2 (Or.inr h')⟩ h.upper_component }

/-- On the Riemann surface of a diagram with one basepoint, the basepoint can be moved to any
point off the curves of the surface. -/
theorem isComplexHeegaardDiagram_basepoint {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {S : Type*}
    [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} {H₁ H₂ : Set M}
    {a b : Fin (g + 1 - 1) → Circle → S} {w : Fin 1 → M} {ι : S → M}
    (h : IsComplexHeegaardDiagram o g 1 H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) w ι)
    {z : S} (hz : ∀ i, z ∉ Set.range (a i) ∧ z ∉ Set.range (b i)) :
    IsComplexHeegaardDiagram o g 1 H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i)
      (fun _ => ι z) ι :=
  { isPointed := isPointedHeegaardDiagram_basepoint h.isPointed
      ⟨h.complexStructure.range_eq ▸ Set.mem_range_self z, by
        rintro (h' | h') <;> obtain ⟨k, u, hu⟩ := Set.mem_iUnion.1 h'
        · exact (hz k).1 ⟨u, h.complexStructure.isEmbedding.injective hu⟩
        · exact (hz k).2 ⟨u, h.complexStructure.isEmbedding.injective hu⟩⟩
    complexStructure := h.complexStructure
    lower_isSmoothEmbedding := h.lower_isSmoothEmbedding
    upper_isSmoothEmbedding := h.upper_isSmoothEmbedding
    exists_crossing := h.exists_crossing }

end FloerAnalysis
