import Canon.Lemmas.FoundationalLemmas.Spectrification.GridStages
import Canon.Lemmas.InfinityCat.Limits.PullbackDiagrams
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.SpectrumObjectsLimits

/-!
# Limits of spectrum objects on the grid

A spectrum object of an ∞-category, in the form of `SSet.stabilization`, is a diagram on `ℤ × ℤ`
with final objects off the diagonal and pullback squares on it, so limits of spectrum objects are
taken vertex by vertex.

## Main results

* `ComplementaryLemmas.mem_stabilization_iff`: spectrum objects, by the squares on the diagonal.
* `ComplementaryLemmas.exists_isZeroVertex_stabilization`: a zero object.
* `ComplementaryLemmas.exists_isFinalCone_stabilization`: pullbacks.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open FoundationalLemmas.Spectrification

noncomputable section

namespace ComplementaryLemmas

variable {X : SSet.{u}} [Quasicategory X]

omit [Quasicategory X] in
/-- A diagram on the grid is a spectrum object when it is final off the diagonal and its squares on
the diagonal are pullback squares. -/
theorem mem_stabilization_iff (x : ((ihom (nerve (ULift.{u} (ℤ × ℤ)))).obj X) _⦋0⦌) :
    x ∈ (stabilization X).obj (op ⦋0⦌) ↔
      (∀ i j : ℤ, i ≠ j → IsHomTerminal X ((homOfVertex x).app _ (gridVertex (i, j)))) ∧
        ∀ k : ℤ, IsPullbackSquare ((unitSquareTriangle 0 1).map (squareMap k ≫ homOfVertex x))
          ((unitSquareTriangle 1 0).map (squareMap k ≫ homOfVertex x)) := by
  rw [stabilization, SSet.vertex_mem_fullSubcomplex_iff_pred]
  refine and_congr_right' ⟨fun h k => (hasPullbackSquaresBelow_iff (k + 1) _).2 (fun i _ => h i) k
    (lt_add_one k), fun h k => (hasPullbackSquaresBelow_iff (k + 1) _).1 (fun i _ => h i) k
      (lt_add_one k)⟩

omit [Quasicategory X] in
/-- Spectrum objects, by their final objects and pullback squares. -/
theorem stabilization_eq_pullbackDiagrams :
    stabilization X = pullbackDiagrams {v | ∃ i j : ℤ, i ≠ j ∧ gridVertex (i, j) = v}
      (Set.range squareMap) X := by
  refine Subfunctor.ext (funext fun n => Set.ext fun s => forall_congr' fun f => ?_)
  refine (SSet.vertex_mem_fullSubcomplex_iff_pred _ _).symm.trans
    ((mem_stabilization_iff _).trans ?_)
  change _ ↔ (∀ t ∈ _, _) ∧ ∀ q ∈ _, _
  simp only [Set.forall_mem_range, evalAt_app_eq_homOfVertex_app]
  exact and_congr_left' ⟨fun h _ ⟨i, j, hij, e⟩ => e ▸ h i j hij,
    fun h i j hij => h _ ⟨i, j, hij, rfl⟩⟩

/-- A diagram of zero objects on the grid is a spectrum object. -/
theorem mem_stabilization_of_isZeroVertex {x : ((ihom (nerve (ULift.{u} (ℤ × ℤ)))).obj X) _⦋0⦌}
    (hx : ∀ p, IsZeroVertex X ((homOfVertex x).app (op ⦋0⦌) p)) :
    x ∈ (stabilization X).obj (op ⦋0⦌) :=
  (mem_stabilization_iff x).2 ⟨fun _ _ _ => (hx _).2, fun k =>
    isPullbackSquare_map_of_isHomTerminal _ fun i j =>
      (hx ((squareMap k).app _ (unitSquareVertex i j))).2⟩

/-- A spectrum object whose values are zero objects is a zero object. -/
theorem isZeroVertex_stabilization {F : (stabilization X : SSet.{u}) _⦋0⦌}
    (hF : ∀ p, IsZeroVertex X ((homOfVertex F.1).app (op ⦋0⦌) p)) :
    IsZeroVertex (stabilization X : SSet.{u}) F :=
  (SSet.isFullInclusion_fullSubcomplex _).isZeroVertex_of_app (isZeroVertex_of_evalAt fun k => by
    have := hF k
    rw [← evalAt_app_eq_homOfVertex_app] at this
    exact this)

/-- **Spectrum objects have a zero object.** -/
theorem exists_isZeroVertex_stabilization (h₀ : ∃ z, IsZeroVertex X z) :
    ∃ E, IsZeroVertex (stabilization X : SSet.{u}) E := by
  obtain ⟨z, hz⟩ := h₀
  have h : ∀ p, IsZeroVertex X ((homOfVertex (diagramVertex
      (SSet.const z : nerve (ULift.{u} (ℤ × ℤ)) ⟶ X))).app (op ⦋0⦌) p) := fun p => by
    rw [homOfVertex_diagramVertex_eq, SSet.const_app_vertex]
    exact hz
  exact ⟨⟨_, mem_stabilization_of_isZeroVertex h⟩, isZeroVertex_stabilization h⟩

/-- An ∞-category with a zero object and pullbacks has fibres. -/
theorem exists_fibreSquare_of_isFinalCone
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ (c : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ X) (y : X _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y)
    (h₀ : ∃ z, IsZeroVertex X z) {x y : X _⦋0⦌} (f : Edge x y) :
    ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, z.app _ (unitSquareEdge 1 0 1 1).edge = f.edge ∧
      IsZeroVertex X (z.app _ (unitSquareVertex 0 1)) ∧
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  obtain ⟨o, ho⟩ := h₀
  obtain ⟨g⟩ := (isStronglyInitial_of_isHomInitial ho.1).nonempty_edge y
  obtain ⟨c, v, hc, hv, hf⟩ := hX (hornCospan f g)
  obtain ⟨z, hz, hpb⟩ := exists_pullbackSquare hv hf
  rw [hc, ι₁_cospanCollapse_comp] at hz
  have hf := congrArg (fun φ => SSet.yonedaEquiv (horn₂₂.ι₀₂ ≫ φ)) hz
  have hg := congrArg (fun φ => SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ φ)) hz
  simp only [hornCospan, horn₂₂.isPushout.inl_desc, horn₂₂.isPushout.inr_desc,
    Equiv.apply_symm_apply] at hf hg
  exact ⟨z, hf, (congrArg (IsZeroVertex X) (((unitSquareEdge 0 1 1 1).map z).src_eq.symm.trans
    ((congrArg (X.δ 1) hg).trans g.src_eq))).mpr ho, hpb⟩

/-- **Spectrum objects have pullbacks.** -/
theorem exists_isFinalCone_stabilization
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ (c : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ X) (y : X _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y) (h₀ : ∃ z, IsHomTerminal X z)
    (q : (Λ[2, 2] : SSet.{u}) ⟶ (stabilization X : SSet.{u})) :
    ∃ (h : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ (stabilization X : SSet.{u}))
      (x : (stabilization X : SSet.{u}) _⦋0⦌),
      ι₁ ≫ h = q ∧ ι₀ ≫ h = const x ∧ IsFinalCone h x := by
  revert q
  rw [stabilization_eq_pullbackDiagrams]
  exact exists_isFinalCone_pullbackDiagrams hX h₀ hX

end ComplementaryLemmas
