/-
One pair of diagrams on which surface decomposition modulo two holds.
-/
import Canon.Bridge.Proofs.Sutured.AdmissibleDiagramExistence
import Canon.Bridge.Proofs.Sutured.Decomposition.Complexes
import Canon.Lemmas.Sutured.Decomposition.Outer.DecomposedAdmissible
import Canon.Lemmas.Sutured.Decomposition.Outer.OuterSummands
import Canon.Lemmas.Sutured.GenericPaths
import Canon.Lemmas.Sutured.HomologyEndpoints

/-!
# One pair of diagrams for surface decomposition modulo two

Given that for generic paths the differentials of a diagram with a nice picture and of the
decomposed diagram count the domains of index one, and that counted disks keep the `Spin^c` class,
the homology of the decomposed diagram is the sum of the outer summands.  So good surfaces,
adapted diagrams, nice pictures and decomposed diagrams give the pair that invariance asks for.

## Main results

* `Sutured.BalancedDiagram.IsAdaptedTo.holdsForGenericPath_equiv_outer`: the pair of an adapted
  diagram.
* `Sutured.DecomposingSurface.exists_pair_equiv_directSum_outer`: such a pair exists.
-/

open scoped Manifold ContDiff DirectSum
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'} {S : DecomposingSurface γ}
  {D : BalancedDiagram γ} {D' : BalancedDiagram γ'} {C : SurfaceCut D.Surface}

/-- Two tori meet when the tori with the indices numbered afresh do. -/
private theorem nonempty_of_cast {R : Type*} [TopologicalSpace R] {m n : ℕ} (h : m = n)
    {a b : Fin n → Set R}
    (hne : (torus (fun k => a (Fin.cast h k)) ∩ torus fun k => b (Fin.cast h k)).Nonempty) :
    (torus a ∩ torus b).Nonempty := by
  subst h
  exact hne

/-- The decomposed diagram of a diagram without generators has none. -/
theorem BalancedDiagram.isEmpty_generator_of_decomposed [IsEmpty D.Generator]
    (hd : D'.size = D.size)
    (e : D'.Surface ≃ₜ C.Decomposed)
    (hel : ∀ k, e '' range (D'.lower k) = C.lowerLift (range ∘ D.lower) (Fin.cast hd k))
    (heu : ∀ k, e '' range (D'.upper k) = C.upperLift (range ∘ D.upper) (Fin.cast hd k)) :
    IsEmpty D'.Generator := by
  refine ⟨fun x => ?_⟩
  obtain ⟨z, hz⟩ := nonempty_of_cast hd (a := C.lowerLift (range ∘ D.lower))
    (b := C.upperLift (range ∘ D.upper))
    ⟨_, (BalancedDiagram.NicePicture.torusMapEquiv e hel heu x).2⟩
  exact IsEmpty.false ((C.outerEquiv (range ∘ D.lower) (range ∘ D.upper) ⟨z, hz⟩).1 : D.Generator)

variable [Nonempty D.Surface] [Nonempty D'.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
  {T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)}

/-- **The decomposed diagram of an adapted diagram with a nice picture.**  Its homology is the
sum of the outer summands, given the counts and that counted disks keep the class. -/
theorem BalancedDiagram.IsAdaptedTo.holdsForGenericPath_equiv_outer (ha : D.IsAdaptedTo C S)
    (hpic : Nonempty D.Generator → Nonempty (D.NicePicture C)) (hd : D'.size = D.size)
    (e : D'.Surface ≃ₜ C.Decomposed) (he : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (C.proj ∘ e))
    (hel : ∀ k, e '' range (D'.lower k) = C.lowerLift (range ∘ D.lower) (Fin.cast hd k))
    (heu : ∀ k, e '' range (D'.upper k) = C.upperLift (range ∘ D.upper) (Fin.cast hd k))
    (hsame : ∀ x y φ s, D.IsCounted x y φ → (D.IsGeneratorSpinc x s ↔ D.IsGeneratorSpinc y s))
    (hcount : D.NicePicture C → T.HoldsForGenericPath fun J =>
      D.CountsDomains J.1 {x | ∀ p ∈ SymmetricProductSpace.points x.1, p ∉ C.region})
    (hcount' : D.NicePicture C → T'.HoldsForGenericPath fun J' => D'.CountsDomains J'.1 univ) :
    T.HoldsForGenericPath fun J => T'.HoldsForGenericPath fun J' =>
      Nonempty (D'.homologyModTwo T' J' ≃ₗ[ZMod 2]
        ⨁ s : {s : γ.Spinc // S.IsOuter s}, D.spincHomologyModTwo T J s.1) := by
  by_cases hgen : Nonempty D.Generator
  · obtain ⟨N⟩ := hpic hgen
    refine (hcount N).mono fun J hJ => (hcount' N).mono fun J' hJ' => ?_
    obtain ⟨e₁⟩ := N.nonempty_homologyModTwo_equiv ha.frontier_eq ha.disjoint_lower
      ha.disjoint_upper hd e he hel heu T T' J J' hJ hJ'
    obtain ⟨e₂⟩ := ha.nonempty_outer_equiv_directSum T J hsame
    exact ⟨e₁.trans e₂⟩
  · have : IsEmpty D.Generator := not_nonempty_iff.1 hgen
    have := BalancedDiagram.isEmpty_generator_of_decomposed hd e hel heu
    refine SurfaceFloerData.holdsForGenericPath_of_forall fun J =>
      SurfaceFloerData.holdsForGenericPath_of_forall fun J' => ?_
    have := D'.subsingleton_homologyModTwo_of_isEmpty T' J'
    have : ∀ s : {s : γ.Spinc // S.IsOuter s}, Subsingleton (D.spincHomologyModTwo T J s.1) :=
      fun s => by
        unfold BalancedDiagram.spincHomologyModTwo BalancedDiagram.homologyModTwoOn
          HeegaardFloer.differentialHomology
        exact (Submodule.mkQ_surjective _).subsingleton
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

omit [Nonempty D.Surface] [Nonempty D'.Surface] in
/-- **One pair exists.**  A balanced manifold with a decomposition along a nice surface has a pair
of admissible diagrams on which the decomposition holds, given good surfaces, adapted diagrams,
nice pictures, decomposed diagrams, the counts, and that counted disks keep the class. -/
theorem DecomposingSurface.exists_pair_equiv_directSum_outer (hγ : γ.IsBalanced)
    (hγ' : γ'.IsBalanced)
    (hgood : ∃ S' : DecomposingSurface γ, S'.IsGood ∧ S'.IsDecomposition γ' ∧
      ∀ s, S'.IsOuter s ↔ S.IsOuter s)
    (hadapted : Nonempty M → ∀ S' : DecomposingSurface γ, S'.IsGood → S'.IsDecomposition γ' →
      ∃ (D : BalancedDiagram γ) (C : SurfaceCut D.Surface) (S₁ : DecomposingSurface γ),
        Nonempty D.Surface ∧ D.IsAdmissible ∧ D.IsAdaptedTo C S₁ ∧ S₁.IsDecomposition γ' ∧
        ∀ s, S₁.IsOuter s ↔ S'.IsOuter s)
    (hnice : ∀ (D : BalancedDiagram γ) (C : SurfaceCut D.Surface) (S₁ : DecomposingSurface γ),
      D.IsAdaptedTo C S₁ → D.IsAdmissible → Nonempty D.Generator → S₁.IsDecomposition γ' →
      ∃ (D₂ : BalancedDiagram γ) (C₂ : SurfaceCut D₂.Surface) (S₂ : DecomposingSurface γ),
        D₂.IsAdaptedTo C₂ S₂ ∧ D₂.IsAdmissible ∧ Nonempty (D₂.NicePicture C₂) ∧
        S₂.IsDecomposition γ' ∧ ∀ s, S₂.IsOuter s ↔ S₁.IsOuter s)
    (hdecomposed : ∀ (D : BalancedDiagram γ) (C : SurfaceCut D.Surface)
      (S₁ : DecomposingSurface γ), D.IsAdaptedTo C S₁ → S₁.IsDecomposition γ' →
      ∃ (D' : BalancedDiagram γ') (hd : D'.size = D.size) (e : D'.Surface ≃ₜ C.Decomposed),
        MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (C.proj ∘ e) ∧
        (∀ k, e '' range (D'.lower k) = C.lowerLift (range ∘ D.lower) (Fin.cast hd k)) ∧
        ∀ k, e '' range (D'.upper k) = C.upperLift (range ∘ D.upper) (Fin.cast hd k))
    (hsame : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
      ∀ x y φ s, D.IsCounted x y φ → (D.IsGeneratorSpinc x s ↔ D.IsGeneratorSpinc y s))
    (hcount : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface] (C : SurfaceCut D.Surface)
      (S₁ : DecomposingSurface γ), D.IsAdaptedTo C S₁ → D.IsAdmissible → D.NicePicture C →
      ∀ T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper), T.HoldsForGenericPath fun J =>
        D.CountsDomains J.1 {x | ∀ p ∈ SymmetricProductSpace.points x.1, p ∉ C.region})
    (hcount' : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface] (C : SurfaceCut D.Surface)
      (S₁ : DecomposingSurface γ), D.IsAdaptedTo C S₁ → D.NicePicture C →
      ∀ (D' : BalancedDiagram γ') [Nonempty D'.Surface] (hd : D'.size = D.size)
        (e : D'.Surface ≃ₜ C.Decomposed), MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (C.proj ∘ e) →
      (∀ k, e '' range (D'.lower k) = C.lowerLift (range ∘ D.lower) (Fin.cast hd k)) →
      (∀ k, e '' range (D'.upper k) = C.upperLift (range ∘ D.upper) (Fin.cast hd k)) →
      D'.IsAdmissible → ∀ T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper),
        T'.HoldsForGenericPath fun J' => D'.CountsDomains J'.1 univ) :
    Nonempty M → Nonempty M' → ∃ (D₀ : BalancedDiagram γ) (D₀' : BalancedDiagram γ')
        (_ : Nonempty D₀.Surface) (_ : Nonempty D₀'.Surface)
        (T₀ : SurfaceFloerData (range ∘ D₀.lower) (range ∘ D₀.upper))
        (T₀' : SurfaceFloerData (range ∘ D₀'.lower) (range ∘ D₀'.upper)),
        D₀.IsAdmissible ∧ D₀'.IsAdmissible ∧
          T₀.HoldsForGenericPath fun J₀ => T₀'.HoldsForGenericPath fun J₀' =>
            Nonempty (D₀'.homologyModTwo T₀' J₀' ≃ₗ[ZMod 2]
              ⨁ s : {s : γ.Spinc // S.IsOuter s}, D₀.spincHomologyModTwo T₀ J₀ s.1) := by
  intro _ _
  obtain ⟨S', hS', hdec', hO'⟩ := hgood
  obtain ⟨D, C, S₁, -, hD, ha, hdec, hO⟩ := hadapted inferInstance S' hS' hdec'
  obtain ⟨D₂, C₂, S₂, ha₂, hD₂, hpic, hdec₂, hO₂⟩ :
      ∃ (D₂ : BalancedDiagram γ) (C₂ : SurfaceCut D₂.Surface) (S₂ : DecomposingSurface γ),
        D₂.IsAdaptedTo C₂ S₂ ∧ D₂.IsAdmissible ∧
        (Nonempty D₂.Generator → Nonempty (D₂.NicePicture C₂)) ∧
        S₂.IsDecomposition γ' ∧ ∀ s, S₂.IsOuter s ↔ S.IsOuter s := by
    by_cases hgen : Nonempty D.Generator
    · obtain ⟨D₂, C₂, S₂, ha₂, hD₂, hN, hdec₂, hO₂⟩ := hnice D C S₁ ha hD hgen hdec
      exact ⟨D₂, C₂, S₂, ha₂, hD₂, fun _ => hN, hdec₂,
        fun s => (hO₂ s).trans ((hO s).trans (hO' s))⟩
    · exact ⟨D, C, S₁, ha, hD, fun h => absurd h hgen, hdec, fun s => (hO s).trans (hO' s)⟩
  obtain ⟨D', hd, e, he, hel, heu⟩ := hdecomposed D₂ C₂ S₂ ha₂ hdec₂
  have := D₂.nonempty_surface hγ
  have := D'.nonempty_surface hγ'
  have hD' := BalancedDiagram.isAdmissible_of_decomposed hD₂ hd e hel heu
  obtain ⟨T⟩ := D₂.nonempty_surfaceFloerData
  obtain ⟨T'⟩ := D'.nonempty_surfaceFloerData
  refine ⟨D₂, D', inferInstance, inferInstance, T, T', hD₂, hD', ?_⟩
  rw [show S.IsOuter = S₂.IsOuter from funext fun s => propext (hO₂ s).symm]
  exact ha₂.holdsForGenericPath_equiv_outer hpic hd e he hel heu (hsame D₂ hD₂)
    (fun N => hcount D₂ C₂ S₂ ha₂ hD₂ N T)
    fun N => hcount' D₂ C₂ S₂ ha₂ N D' hd e he hel heu hD' T'

end Sutured
