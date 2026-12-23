/-
The invariance theorem of sutured Floer homology from its analytic inputs.
-/
import Canon.Bridge.Proofs.Sutured.AdmissibleDiagramExistence
import Canon.Bridge.Proofs.Sutured.Moves.Connect
import Canon.Lemmas.Sutured.GenericPaths
import Canon.Lemmas.Sutured.Orientations.Equivalent

/-!
# Invariance of sutured Floer homology from independence of the choices

Admissible diagrams exist and are connected by moves.  Given coherent systems on every admissible
diagram, independence of the generic path and one system on every other diagram and data with the
same homology, all clauses over the integers follow: a system extends to one family, and equivalent
systems differ at the generators, so they give the same group.

## Main results

* `Sutured.SuturedManifold.IsBalanced.exists_isSFH_of_orientations`: a sutured Floer homology
  exists.
* `Sutured.SuturedManifold.exists_compatible_orientations`: one family of systems.
* `Sutured.SurfaceFloerData.AreEquivalentOrientations.holdsForGenericPath_equiv`: equivalent
  systems.
* `Sutured.SuturedManifold.IsBalanced.invariance_of_independence`: the invariance theorem.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- Two groups that generic paths of two choices give are compared path by path. -/
theorem SurfaceFloerData.HoldsForGenericPath.equiv_of_equiv {D D' : BalancedDiagram γ}
    [Nonempty D.Surface] [Nonempty D'.Surface]
    {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
    {T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)}
    {or : T.Orientations} {or' : T'.Orientations} {A : Type} [AddCommGroup A]
    (h : T.HoldsForGenericPath fun J => Nonempty (T.homology J or univ ≃+ A))
    (h' : T'.HoldsForGenericPath fun J => Nonempty (T'.homology J or' univ ≃+ A)) :
    T.HoldsForGenericPath fun J => T'.HoldsForGenericPath fun J' =>
      Nonempty (T.homology J or univ ≃+ T'.homology J' or' univ) :=
  h.mono fun _ ⟨e⟩ => h'.mono fun _ ⟨e'⟩ => ⟨e.trans e'.symm⟩

/-- **Equivalent systems give the same group**, when one of them gives one for a generic path. -/
theorem SurfaceFloerData.AreEquivalentOrientations.holdsForGenericPath_equiv
    {D : BalancedDiagram γ} [Nonempty D.Surface]
    {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} {or or' : T.Orientations}
    (hor : T.AreEquivalentOrientations or or') {A : Type} [AddCommGroup A]
    (h : T.HoldsForGenericPath fun J => Nonempty (T.homology J or univ ≃+ A)) :
    T.HoldsForGenericPath fun J => Nonempty (T.homology J or' univ ≃+ A) :=
  h.mono fun J ⟨e⟩ => (hor.nonempty_homology_equiv J univ).map fun e' => e'.symm.trans e

namespace SuturedManifold

variable
  (hpath : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
    ∀ (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (or : T.Orientations),
      ∃ (A : Type) (_ : AddCommGroup A),
        T.HoldsForGenericPath fun J => Nonempty (T.homology J or univ ≃+ A))

include hpath in
/-- **A sutured Floer homology exists** where coherent systems exist and the group of a system
does not depend on the generic path. -/
theorem IsBalanced.exists_isSFH_of_orientations (hγ : γ.IsBalanced)
    (hO : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
      ∀ T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper), Nonempty T.Orientations) :
    ∃ (A : Type) (_ : AddCommGroup A), γ.IsSFH A := by
  obtain ⟨D, hD, -⟩ := hγ.exists_admissibleDiagram
  rcases isEmpty_or_nonempty D.Surface with hS | hS
  · exact ⟨_, inferInstance, D, hD, Or.inl ⟨hS, ⟨AddEquiv.refl (D.Generator →₀ ℤ)⟩⟩⟩
  · obtain ⟨T⟩ := D.nonempty_surfaceFloerData
    obtain ⟨or⟩ := hO D hD T
    obtain ⟨A, hA, h⟩ := hpath D hD T or
    exact ⟨A, hA, D, hD, Or.inr ⟨hS, T, or, h⟩⟩

variable
  (hext : ∀ (D D' : BalancedDiagram γ) [Nonempty D.Surface] [Nonempty D'.Surface],
    D.IsAdmissible → D'.IsAdmissible →
    ∀ (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (or : T.Orientations)
      (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)),
      ∃ or' : T'.Orientations, ∀ (A : Type) [AddCommGroup A],
        T.HoldsForGenericPath (fun J => Nonempty (T.homology J or univ ≃+ A)) →
          T'.HoldsForGenericPath fun J => Nonempty (T'.homology J or' univ ≃+ A))

include hpath hext in
/-- **One family of systems.** A coherent system on one diagram extends to a choice for all
admissible diagrams and data with pairwise isomorphic homology for generic paths. -/
theorem exists_compatible_orientations (D₀ : BalancedDiagram γ) [Nonempty D₀.Surface]
    (h₀ : D₀.IsAdmissible) (T₀ : SurfaceFloerData (range ∘ D₀.lower) (range ∘ D₀.upper))
    (or₀ : T₀.Orientations) :
    ∃ ors : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
        ∀ T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper), T.Orientations,
      ors D₀ h₀ T₀ = or₀ ∧
        ∀ (D D' : BalancedDiagram γ) [Nonempty D.Surface] [Nonempty D'.Surface]
          (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
          (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))
          (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)),
          T.HoldsForGenericPath fun J => T'.HoldsForGenericPath fun J' =>
            Nonempty (T.homology J (ors D hD T) univ ≃+
              T'.homology J' (ors D' hD' T') univ) := by
  obtain ⟨A, hA, h⟩ := hpath D₀ h₀ T₀ or₀
  have key : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
      ∀ T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper), ∃ or : T.Orientations,
        T.HoldsForGenericPath (fun J => Nonempty (T.homology J or univ ≃+ A)) ∧
          (D = D₀ → HEq T T₀ → HEq or or₀) := by
    intro D _ hD T
    by_cases hDT : D = D₀ ∧ HEq T T₀
    · obtain ⟨rfl, hT⟩ := hDT
      obtain rfl := eq_of_heq hT
      exact ⟨or₀, h, fun _ _ => HEq.rfl⟩
    · obtain ⟨or, hor⟩ := hext D₀ D h₀ hD T₀ or₀ T
      exact ⟨or, hor A h, fun e e' => absurd ⟨e, e'⟩ hDT⟩
  choose ors hors heq using key
  exact ⟨ors, eq_of_heq (heq D₀ h₀ T₀ rfl HEq.rfl), fun D D' _ _ hD hD' T T' =>
    (hors D hD T).equiv_of_equiv (hors D' hD' T')⟩

include hpath hext in
/-- **Invariance from independence of the choices.** -/
theorem IsBalanced.invariance_of_independence (hγ : γ.IsBalanced)
    (hO : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
      ∀ T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper), Nonempty T.Orientations)
    (hmod : ∀ (D D' : BalancedDiagram γ) [Nonempty D.Surface] [Nonempty D'.Surface],
      D.IsAdmissible → D'.IsAdmissible →
      ∀ (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))
        (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)),
        T.HoldsForGenericPath fun J => T'.HoldsForGenericPath fun J' =>
          Nonempty (D.homologyModTwo T J ≃+ D'.homologyModTwo T' J')) :
    (∃ D : BalancedDiagram γ, D.IsAdmissible) ∧
    (∃ (A : Type) (_ : AddCommGroup A), γ.IsSFH A) ∧
    (∀ D D' : BalancedDiagram γ, D.IsAdmissible → D'.IsAdmissible →
      ∃ D'' : BalancedDiagram γ, Relation.ReflTransGen BalancedDiagram.IsAdmissibleMove D D'' ∧
        D''.AreDiffeomorphic D') ∧
    (∀ (D₀ : BalancedDiagram γ) [Nonempty D₀.Surface] (h₀ : D₀.IsAdmissible)
        (T₀ : SurfaceFloerData (range ∘ D₀.lower) (range ∘ D₀.upper))
        (or₀ : T₀.Orientations),
      ∃ ors : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
          ∀ T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper), T.Orientations,
        ors D₀ h₀ T₀ = or₀ ∧
          ∀ (D D' : BalancedDiagram γ) [Nonempty D.Surface] [Nonempty D'.Surface]
            (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
            (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))
            (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)),
            T.HoldsForGenericPath fun J => T'.HoldsForGenericPath fun J' =>
              Nonempty (T.homology J (ors D hD T) univ ≃+
                T'.homology J' (ors D' hD' T') univ)) ∧
    (∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
      ∀ (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (or or' : T.Orientations),
      T.AreEquivalentOrientations or or' →
        T.HoldsForGenericPath fun J => T.HoldsForGenericPath fun J' =>
          Nonempty (T.homology J or univ ≃+ T.homology J' or' univ)) ∧
    ∀ (D D' : BalancedDiagram γ) [Nonempty D.Surface] [Nonempty D'.Surface],
      D.IsAdmissible → D'.IsAdmissible →
      ∀ (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))
        (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)),
        T.HoldsForGenericPath fun J => T'.HoldsForGenericPath fun J' =>
          Nonempty (D.homologyModTwo T J ≃+ D'.homologyModTwo T' J') := by
  refine ⟨?_, hγ.exists_isSFH_of_orientations hpath hO,
    fun D D' hD hD' => Moves.exists_admissibleMoves D D' hD hD',
    exists_compatible_orientations hpath hext, fun D _ hD T or or' hor => ?_, hmod⟩
  · obtain ⟨D, hD, -⟩ := hγ.exists_admissibleDiagram
    exact ⟨D, hD⟩
  · obtain ⟨A, hA, h⟩ := hpath D hD T or
    exact h.equiv_of_equiv (hor.holdsForGenericPath_equiv h)

end SuturedManifold

end Sutured

end
