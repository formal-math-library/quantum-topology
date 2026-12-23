/-
Cells with fibrant ends in subspaces.
-/
import Canon.Bridge.Proofs.HigherCat.Completion.Extension
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Cells.Exhaustion
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion

/-!
# Cells with fibrant ends in subspaces

If a multi-simplicial space is included in another one by monomorphisms that are Kan fibrations,
then its spaces of morphisms are included in the same way.  So labelled cells have fibrant ends if
their images have fibrant ends.  This applies to unions of path components.

* `ComparisonTheorems.TCPresentation.Cells.HasFibrantEnds.of_mono`: the result.
* `ComparisonTheorems.TCPresentation.Cells.HasFibrantEnds.of_isComponentInclusion`: unions of components.
-/

universe a u

open CategoryTheory Opposite HomotopicalAlgebra SSet.modelCategoryQuillen Canon
open Canon.MultiSimplicialSpace
open BraidedDualizability.BrTensModel.Small (UTrans UHom)

namespace ComparisonTheorems.TCPresentation

section Hom

open MonoidalCategory CartesianMonoidalCategory Simplicial Limits

variable {n : ℕ} {X Z : MultiSimplicialSpace.{a} (n + 1)} {φ : X ⟶ Z}
  (h₁ : ∀ k, Mono (φ.app k))

include h₁

/-- The morphisms between objects of a subspace are the morphisms between their images that lie in
the subspace. -/
theorem isPullback_mapHom (x y : X.Object) (k : (MultiSimplex n)ᵒᵖ) :
    IsPullback ((homι x y).app k) ((mapHom φ x y).app k) ((sliceMap φ (op ⦋1⦌)).app k)
      ((homι (x.map φ) (y.map φ)).app k) := by
  refine IsPullback.of_forall_isPullback_app fun l => (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · ext σ
    rfl
  · exact fun σ τ h => Subtype.ext h.1
  · intro σ τ h
    have key : ∀ (z : X.Object) (θ : ⦋0⦌ ⟶ ⦋1⦌), ((Z.slice.map θ.op).app k).app l τ.1 ∈
        (SSet.Subcomplex.ofSimplex (objectSimplex (z.map φ) k.unop)).obj l →
        ((X.slice.map θ.op).app k).app l σ ∈
          (SSet.Subcomplex.ofSimplex (objectSimplex z k.unop)).obj l := fun z θ hz => by
      obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hz
      have : Mono ((sliceMap φ (op ⦋0⦌)).app k) := h₁ _
      refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨f,
        (mono_iff_injective (((sliceMap φ (op ⦋0⦌)).app k).app l)).1 inferInstance ?_⟩
      have e : ((sliceMap φ (op ⦋0⦌)).app k).app _ (objectSimplex z k.unop) =
          objectSimplex (z.map φ) k.unop := map_degenerate φ z _
      rw [NatTrans.naturality_apply, e]
      exact hf.trans ((congrArg (((Z.slice.map θ.op).app k).app l) h.symm).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality _) l) σ).symm)
    exact ⟨⟨σ, key x _ τ.2.1, key y _ τ.2.2⟩, rfl, Subtype.ext h⟩

/-- The spaces of morphisms of a subspace are subspaces. -/
theorem mono_mapHom (x y : X.Object) (k : (MultiSimplex n)ᵒᵖ) : Mono ((mapHom φ x y).app k) := by
  have : Mono ((sliceMap φ (op ⦋1⦌)).app k) := h₁ _
  have : Mono ((homι x y).app k) := inferInstanceAs (Mono (homSubcomplex x y k.unop).ι)
  exact mono_of_mono_fac (isPullback_mapHom h₁ x y k).w.symm

variable (h₂ : ∀ k, Fibration (φ.app k))

include h₂

/-- The spaces of morphisms of a subspace are included by Kan fibrations if the subspace is. -/
theorem fibration_mapHom (x y : X.Object) (k : (MultiSimplex n)ᵒᵖ) :
    Fibration ((mapHom φ x y).app k) := by
  have : Fibration ((sliceMap φ (op ⦋1⦌)).app k) := h₂ _
  exact HigherCat.fibration_of_isPullback (isPullback_mapHom h₁ x y k)

/-- Fibrant ends pass to subspaces that are included by Kan fibrations. -/
theorem hasFibrantEnds_of_mono (hZ : MultiSimplicialSpace.HasFibrantEnds Z) :
    MultiSimplicialSpace.HasFibrantEnds X := fun k => by
  have := hZ k
  have : Fibration ((sliceMap φ (op ⦋1⦌)).app k) := h₂ _
  let f := (sliceMap φ (op ⦋0⦌)).app k
  have hf : Mono f := h₁ _
  have : Mono (f ⊗ₘ f) := ⟨fun a b h => CartesianMonoidalCategory.hom_ext _ _
    ((cancel_mono f).1 (by simpa using h =≫ fst _ _))
    ((cancel_mono f).1 (by simpa using h =≫ snd _ _))⟩
  have w : lift (X.sourceMap.app k) (X.targetMap.app k) ≫ (f ⊗ₘ f) =
      (sliceMap φ (op ⦋1⦌)).app k ≫ lift (Z.sourceMap.app k) (Z.targetMap.app k) := by
    rw [lift_map, comp_lift]
    congr 1 <;> exact φ.naturality _
  refine fibration_of_comp_mono (i := f ⊗ₘ f) ?_
  rw [w]
  infer_instance

end Hom

namespace Cells

/-- Labelled cells have fibrant ends if their images in a space that contains the given one by Kan
fibrations have fibrant ends. -/
theorem HasFibrantEnds.of_mono : ∀ {n : ℕ} {I : CellLabels.{u} n}
    {X Z : MultiSimplicialSpace.{a} n} {φ : X ⟶ Z} (_ : ∀ k, Mono (φ.app k))
    (_ : ∀ k, Fibration (φ.app k)) {c : Cells I X} (_ : (c.map (ofHom φ)).HasFibrantEnds),
    c.HasFibrantEnds
  | _, .last _, _, _, _, _, _, _, _ => trivial
  | _, .cons _ _, _, _, _, h₁, h₂, _, hc => ⟨hasFibrantEnds_of_mono h₁ h₂ hc.1, fun i j =>
      of_mono (mono_mapHom h₁ _ _) (fibration_mapHom h₁ h₂ _ _) (hc.2 i j)⟩

end Cells

/-! ### Unions of path components -/

open Simplicial CobordismLow.DualLink in
/-- A union of path components is included by a Kan fibration. -/
theorem fibration_of_isComponentInclusion {A X : SSet.{u}} {i : A ⟶ X}
    (hi : IsComponentInclusion i) : Fibration i := by
  have := hi.mono
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro B L j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨m, ⟨j⟩⟩ := hj
  refine ⟨fun {f g} w => ?_⟩
  obtain ⟨l, hl⟩ := exists_ne j
  let b : (Λ[m + 1, j] : SSet.{u}) _⦋0⦌ :=
    (SSet.horn.ι j l hl).app _ (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin (m + 1)))
  have e (x : (Δ[m + 1] : SSet.{u}) _⦋0⦌) : x = (Δ[m + 1] : SSet.{u}).map
      (SSet.stdSimplex.objEquiv x).op (SSet.stdSimplex.objEquiv.symm (𝟙 _)) :=
    SSet.stdSimplex.objEquiv.injective (Category.comp_id (SSet.stdSimplex.objEquiv x)).symm
  obtain ⟨h, hh⟩ := hi.exists_lift g fun x => by
    have h : SSet.π₀.mk (g.app _ x) = SSet.π₀.mk (g.app _ (Λ[m + 1, j].ι.app _ b)) := by
      rw [e x, e (Λ[m + 1, j].ι.app _ b), NatTrans.naturality_apply, NatTrans.naturality_apply,
        π₀_mk_vertex, π₀_mk_vertex]
    exact (hi.mem_range_of_π₀_eq h).2 ⟨f.app _ b,
      ConcreteCategory.congr_hom (NatTrans.congr_app w.w _) b⟩
  exact CommSq.HasLift.mk' ⟨h, (cancel_mono i).1 (by rw [Category.assoc, hh, w.w]), hh⟩

open HigherCat.Bridge CobordismLow.DualLink in
/-- Labelled cells of a union of path components have fibrant ends if all cells of the ambient space
have fibrant ends. -/
theorem Cells.HasFibrantEnds.of_isComponentInclusion {n : ℕ}
    {T A : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{a} n} {i : T ⟶ A}
    (hi : ∀ K, IsComponentInclusion ((i.app (1 : ℕ)).app K)) {I : CellLabels.{u} n}
    (h : ∀ c : Cells I (A.obj (1 : ℕ)), c.HasFibrantEnds) (c : Cells I ((toGammaSpace T).level 1)) :
    c.HasFibrantEnds := by
  let φ : (toGammaSpace T).level 1 ⟶ A.obj (1 : ℕ) := (toGammaSpaceLevel T 1).hom ≫ i.app (1 : ℕ)
  have hφ (K) : φ.app K = (i.app (1 : ℕ)).app K := Category.id_comp _
  exact of_mono (φ := φ) (fun K => (hφ K).symm ▸ (hi K).mono)
    (fun K => (hφ K).symm ▸ fibration_of_isComponentInclusion (hi K)) (h _)

end ComparisonTheorems.TCPresentation
