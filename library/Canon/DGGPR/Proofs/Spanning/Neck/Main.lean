/-
The neck step of the spanning theorem from a cut relation.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.CylinderCut
import Canon.DGGPR.Proofs.Spanning.Neck.Decomposition
import Canon.DGGPR.Proofs.Spanning.Neck.RowColour
import Canon.DGGPR.Proofs.Spanning.Setting

/-!
# The neck step

A surface without first cohomology that has projective points splits off a sphere with a row of
points, one colour of which is projective.  The identity cylinder of such a sphere is cut through
the unit by every pair of coupons on the row.  So when the closed invariant of a cobordism is `D`
times the sum over dual families of the invariants of its cuts along a sphere, the identity of
the sphere decomposes through the unit and the surface is spanned by surfaces of smaller
complexity.

## Main results

* `DGGPR.Spanning.IsInvariantExtension.neck_of_cutRelation`: the neck step for an extension of the
  renormalised invariant.
-/

open CategoryTheory MonoidalCategory DGGPR.Universal

noncomputable section

universe v

namespace DGGPR.Spanning

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D dm : k}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}

/-- **The neck step.** For an extension of the invariant, the cut relation of dual families gives
the neck step. -/
theorem IsInvariantExtension.neck_of_cutRelation (hC : TensorCat.IsFiniteTensorCategory k C)
    (h1 : Simple (𝟙_ C)) (hu : TensorCat.IsDistinguishedInvertible (𝟙_ C))
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (ht0 : t ≠ 0)
    (hZ : IsInvariantExtension θ hF Λ t D dm Z)
    (hrel : ∀ (row : List (C × Bool)) (h : ∃ a ∈ row, Projective a.1) (hrow : row ≠ [])
      (n : ℕ) (x : Module.Basis (Fin n) k (𝟙_ C ⟶ rowObj row))
      (y : Fin n → (rowObj row ⟶ 𝟙_ C)),
      (∀ a b, t ⟨rowObj row, isProjective_rowObj row h⟩ (y a ≫ x b) = if a = b then 1 else 0) →
      IsCutRelation Z
        (fun q : (rowObj row ⟶ 𝟙_ C) × (𝟙_ C ⟶ rowObj row) => capFigure row hrow q.1)
        (fun q => cupFigure row hrow q.2) (fun j => (y j, x j)) fun _ => D)
    (S : DecoratedSurface C) (hP : HasProjectivePoints S) (hb : betti S = 0)
    (hne : Nonempty S.surface.carrier) :
    ∃ (n : ℕ) (R : Fin n → DecoratedSurface C)
      (G : ∀ a, (⟨R a⟩ : Cob (cobordismLaws C)) ⟶ ⟨S⟩),
      SpansBeside (value hZ.congr) G ∧ ∀ a, complexity (R a) < complexity S := by
  refine neck_of_rowSphere (fun row h => ?_) S hP hb hne
  have hrow : row ≠ [] := fun he => by
    obtain ⟨a, ha, -⟩ := h
    simp [he] at ha
  obtain ⟨n, x, y, hxy⟩ := exists_row_dualFamily hC h1 hu ht ht0 row h
  obtain ⟨f, G, hfG⟩ :=
    exists_rowSphere_decomposition (hcongr := hZ.congr) hrow
      (isCutThroughUnit_rowSphere row hrow h) x y (hrel row h hrow n x y hxy)
  exact ⟨n, f, G, fun _ => D, hfG⟩

end DGGPR.Spanning

end
