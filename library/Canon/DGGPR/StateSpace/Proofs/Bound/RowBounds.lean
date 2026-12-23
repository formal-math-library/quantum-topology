import Canon.DGGPR.StateSpace.Proofs.Bound.Dimension
import Canon.DGGPR.StateSpace.Proofs.Handle.Curves
import Canon.DGGPR.StateSpace.Proofs.Handle.Model

/-!
# The bounds on the standard surfaces with rows

The surface of genus `g + 1` with a row of marks is connected and its first Betti number is
`2 (g + 1)`.  So for the normalised trace its space is bounded by the invariants of the row beside
`F^{⊗ (g + 1)}`.

## Main results

* `FieldTheoryResults.DGGPR.betti_rowSurface`: the first Betti number.
* `FieldTheoryResults.DGGPR.hasRowBounds`: the bounds.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory BordismB
open _root_.DGGPR _root_.DGGPR.Spanning _root_.DGGPR.Universal _root_.DGGPR.StateSpace

noncomputable section

namespace FieldTheoryResults.DGGPR

universe v u

/-- The surface of genus `g + 1` with a row has first Betti number `2 (g + 1)`. -/
theorem betti_rowSurface {C : Type u} (g : ℕ) (s : Shrink) (row : List (C × Bool)) :
    betti (rowSurface g s row) = 2 * (g + 1) :=
  ClosedOrientedManifold.finrank_cohomologyOne_of_homeomorph (.refl _)

/-- The marks of the surface with a row are the row, up to order. -/
theorem marksRow_rowSurface_perm {C : Type u} (g : ℕ) (s : Shrink) (row : List (C × Bool)) :
    (marksRow (rowSurface g s row)).Perm row := by
  refine ((marksRow_perm (S := rowSurface g s row) (ms := List.ofFn (rowMark g s row))
    (List.nodup_ofFn.2 fun i j h => injective_pt_rowMark g s row (congrArg MarkedPoint.pt h))
      fun p => List.mem_ofFn).trans (List.Perm.of_eq ?_))
  rw [List.map_ofFn]
  exact List.ofFn_get row

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C]

/-- **The bounds on the surfaces with rows.** -/
theorem hasRowBounds (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
    (hu : TensorCat.IsDistinguishedInvertible (𝟙_ C))
    {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {hF : TensorCat.IsDualCoend (𝟭 C) F i}
    {w : F ⊗ F ⟶ 𝟙_ C} (hw : TensorCat.IsLeftCoendPairing F i w)
    (hnd : TensorCat.IsNondegeneratePairing w)
    {m : F ⊗ F ⟶ F} (hm : TensorCat.IsDualCoendMul (𝟭 C) hF m) {ε : F ⟶ 𝟙_ C}
    (hε : TensorCat.IsCoendCounit (𝟭 C) F i ε) {θF : F ≅ F}
    (hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
    {Λ : 𝟙_ C ⟶ F} (hΛ : Λ ≠ 0) (hΛi : TensorCat.IsTwoSidedIntegral m ε Λ) {dp dm : k}
    (hdp : Λ ≫ θF.hom ≫ ε = dp • 𝟙 (𝟙_ C)) (hdm : Λ ≫ θF.inv ≫ ε = dm • 𝟙 (𝟙_ C))
    (hd : dp * dm ≠ 0) {D : k} (hD : D ^ 2 = dp * dm)
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hN : ∀ (P : C) (p : P ⟶ 𝟙_ C) (hp : IsUniversalProjectiveCover p) (L : P ⟶ P),
      i P ≫ (λ_ F).inv ≫ (Λ ▷ F) ≫ w = (L ▷ (ᘁP : C)) ≫ ε_ (ᘁP : C) P →
      t ⟨P, hp.projective⟩ L = dp * dm)
    {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → k}
    (hZ : IsInvariantExtension θ hF Λ t D dm Z) (g : ℕ) :
    HasRowBounds (value (L := cobordismLaws C) hZ.congr) g F := by
  intro s row hP
  obtain ⟨j, hj⟩ := hP
  exact finrank_space_le hC h1 hθ hu hw hnd hm hε hθF hΛ hΛi hdp hdm hd hD ht hN hZ
    (inferInstanceAs (ConnectedSpace (Handlebody.surface g).carrier)) (betti_rowSurface g s row)
    (marksRow_rowSurface_perm g s row) ⟨row.get j, List.get_mem row j, hj⟩

end FieldTheoryResults.DGGPR
