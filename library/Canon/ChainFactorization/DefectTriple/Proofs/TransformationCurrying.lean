/-
Currying transformations into simplicial sets of symmetric monoidal functors.
-/
import Canon.HomologyTheories.Proofs.Currying.Basic
import Canon.HomologyTheories.Proofs.Currying.Invertible
import Canon.ChainFactorization.DefectTriple.Proofs.TrackPropagation

/-!
# Transformations between families of symmetric monoidal functors

A transformation over finite pointed sets between two families of symmetric monoidal functors is
a transformation of the maps into symmetric monoidal functors, invertible where its tracks are.

See more: Lurie, *Higher algebra*, Definition 2.1.3.7.

## Main results

* `FieldTheoryResults.DefectTriple.exists_transformation_of_family`
* `FieldTheoryResults.DefectTriple.isInvertibleTransformation_of_tracks`
* `FieldTheoryResults.DefectTriple.homVertexEquiv_symm_eq_atVertex_comp`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat HomologyTheories

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {X L V : SSet.{u}} {p : X ⟶ NFin.{u}} {q : V ⟶ NFin.{u}}

/-- The functor at a vertex of a family is the member of the family at that vertex. -/
theorem homVertexEquiv_symm_eq_atVertex_comp (f : L ⟶ (FunTensor p q : SSet.{u})) (l : L _⦋0⦌) :
    (homVertexEquiv X V).symm (f.app _ l).1 =
      atVertex l ≫ MonoidalClosed.uncurry (f ≫ (FunTensor p q).ι) :=
  homVertexEquiv_symm_app_eq_lift_comp_uncurry (f ≫ (FunTensor p q).ι) l

/-- A family over finite pointed sets with symmetric monoidal members is a map into symmetric
monoidal functors. -/
theorem range_curry_le_funTensor (G : X ⊗ L ⟶ V) (hG : G ≫ q = fst X L ≫ p)
    (hm : ∀ l, IsSymMonFunctor p q (atVertex l ≫ G)) :
    Subcomplex.range (MonoidalClosed.curry G) ≤ FunTensor p q :=
  le_inf (range_curry_le_fibre q p G hG) (range_le_fullSubcomplex _ fun l ↦
    (congrArg (IsSymMonFunctor p q) ((homVertexEquiv_symm_app_eq_lift_comp_uncurry
      (MonoidalClosed.curry G) l).trans (by rw [MonoidalClosed.uncurry_curry]))).mpr (hm l))

/-- A cylinder with symmetric monoidal ends has symmetric monoidal vertices. -/
theorem range_le_fullSubcomplex_of_ends {f g : L ⟶ (FunTensor p q : SSet.{u})}
    (K : L ⊗ Δ[1] ⟶ (ihom X).obj V) (e₀ : ι₀ ≫ K = f ≫ (FunTensor p q).ι)
    (e₁ : ι₁ ≫ K = g ≫ (FunTensor p q).ι) :
    Subcomplex.range K ≤ InfinityCat.fullSubcomplex ((ihom X).obj V)
      {x | IsSymMonFunctor p q ((homVertexEquiv X V).symm x)} := by
  refine range_le_fullSubcomplex _ fun y ↦ ?_
  have hy : ∃ z : L _⦋0⦌, (ι₀ : L ⟶ L ⊗ Δ[1]).app _ z = y ∨
      (ι₁ : L ⟶ L ⊗ Δ[1]).app _ z = y := by
    obtain ⟨z, t⟩ := y
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact ⟨z, Or.inl (ι₀_app_zero z)⟩
    · exact ⟨z, Or.inr (ι₁_app_zero z)⟩
  obtain ⟨z, rfl | rfl⟩ := hy
  · have h := congrArg (fun k : L ⟶ (ihom X).obj V ↦ k.app (op ⦋0⦌) z) e₀
    exact (congrArg (fun w ↦ IsSymMonFunctor p q ((homVertexEquiv X V).symm w)) h).mpr
      ((vertex_mem_fullSubcomplex_iff _).1 (f.app _ z).2.2)
  · have h := congrArg (fun k : L ⟶ (ihom X).obj V ↦ k.app (op ⦋0⦌) z) e₁
    exact (congrArg (fun w ↦ IsSymMonFunctor p q ((homVertexEquiv X V).symm w)) h).mpr
      ((vertex_mem_fullSubcomplex_iff _).1 (g.app _ z).2.2)

/-- A transformation over finite pointed sets between families of symmetric monoidal functors is
a transformation of the maps into symmetric monoidal functors. -/
theorem exists_transformation_of_family {f g : L ⟶ (FunTensor p q : SSet.{u})}
    (H : (X ⊗ L) ⊗ Δ[1] ⟶ V) (h₀ : ι₀ ≫ H = MonoidalClosed.uncurry (f ≫ (FunTensor p q).ι))
    (h₁ : ι₁ ≫ H = MonoidalClosed.uncurry (g ≫ (FunTensor p q).ι))
    (hH : H ≫ q = fst _ _ ≫ fst X L ≫ p) :
    ∃ T : L ⊗ Δ[1] ⟶ (FunTensor p q : SSet.{u}), ι₀ ≫ T = f ∧ ι₁ ≫ T = g ∧
      (α_ X L Δ[1]).hom ≫ MonoidalClosed.uncurry (T ≫ (FunTensor p q).ι) = H := by
  let K := MonoidalClosed.curry ((α_ X L Δ[1]).inv ≫ H)
  have e₀ : ι₀ ≫ K = f ≫ (FunTensor p q).ι := by
    rw [← MonoidalClosed.curry_natural_left, MonoidalClosed.curry_eq_iff, ← h₀]
    rfl
  have e₁ : ι₁ ≫ K = g ≫ (FunTensor p q).ι := by
    rw [← MonoidalClosed.curry_natural_left, MonoidalClosed.curry_eq_iff, ← h₁]
    rfl
  have hle : Subcomplex.range K ≤ FunTensor p q := le_inf
    (range_curry_le_fibre q p _ (by rw [Category.assoc, hH, associator_inv_fst_fst_assoc]))
    (range_le_fullSubcomplex_of_ends K e₀ e₁)
  refine ⟨Subcomplex.lift K hle, ?_, ?_, ?_⟩
  · rw [← cancel_mono (FunTensor p q).ι, Category.assoc, Subcomplex.lift_ι, e₀]
  · rw [← cancel_mono (FunTensor p q).ι, Category.assoc, Subcomplex.lift_ι, e₁]
  · rw [Subcomplex.lift_ι, MonoidalClosed.uncurry_curry, Iso.hom_inv_id_assoc]

/-- A transformation of maps into symmetric monoidal functors whose values are tracks that are
all invertible is invertible. -/
theorem isInvertibleTransformation_of_tracks [InnerFibration q] [Quasicategory V]
    {W : SSet.{u}} (T : L ⊗ Δ[1] ⟶ (FunTensor p q : SSet.{u})) {H : W ⊗ Δ[1] ⟶ V}
    {ψ : X ⊗ L ⟶ W}
    (h : (α_ X L Δ[1]).hom ≫ MonoidalClosed.uncurry (T ≫ (FunTensor p q).ι) = ψ ▷ Δ[1] ≫ H)
    (ht : ∀ z, IsEquivalenceEdge_o (Edge.mk' (track H (ψ.app _ z)))) :
    IsInvertibleTransformation T := by
  refine isInvertibleTransformation_funTensor T ?_
  rw [h]
  refine (isInvertibleTransformation_iff_edges _).2 fun z ↦ ?_
  exact (congrArg (fun e ↦ IsEquivalenceEdge_o (Edge.mk' e))
    (track_whiskerRight_comp ψ H z)).mpr (ht z)

end FieldTheoryResults.DefectTriple
