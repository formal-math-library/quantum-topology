import Canon.CategoryTheory.Homotopical.Cisinski
import Canon.CategoryTheory.Homotopical.Cisinski.Sanity
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MorphismProperty Simplicial

namespace HT.Witnesses.CategoryTheory.Homotopical.Cisinski

/-- Kan's anodyne extensions are monomorphisms: they are retracts of transfinite compositions
of pushouts of coproducts of horn inclusions, and monomorphisms of simplicial sets are closed
under each of these operations. -/
theorem anodyneExtensions_le_monomorphisms :
    SSet.anodyneExtensions.{u} ≤ monomorphisms SSet.{u} := by
  rw [SSet.anodyneExtensions_eq_retracts_transfiniteCompositionsOfShape]
  refine (retracts_monotone (transfiniteCompositionsOfShape_monotone ℕ (pushouts_monotone
    (coproducts_monotone SSet.modelCategoryQuillen.J_le_monomorphisms)))).trans ?_
  refine (retracts_monotone (transfiniteCompositionsOfShape_monotone ℕ
    (pushouts_monotone (coproducts_le _)))).trans ?_
  refine (retracts_monotone (transfiniteCompositionsOfShape_monotone ℕ pushouts_le)).trans ?_
  exact (retracts_monotone (transfiniteCompositionsOfShape_le _ ℕ)).trans (retracts_le _)

/-- The Kan–Quillen homotopical structure `(Δ[1] ⊗ −, An)` on simplicial sets: the cylinder
`X ⊗ Δ[1]` with ends `∂₀, ∂₁` at the vertices `0, 1` and projection to `X`, and `An` the
anodyne extensions of Kan (the left lifting class of Kan fibrations).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 2.4.18.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definitions
4.5.4(iv), 5.1.2; Corollary 5.1.6; Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-weak-equivalence. -/
noncomputable def kanQuillen : HomotopicalStructure SSet.{u} where
  cyl := tensorRight Δ[1]
  ι₀ := { app X := SSet.ι₀, naturality _ _ f := (SSet.ι₀_comp f).symm }
  ι₁ := { app X := SSet.ι₁, naturality _ _ f := (SSet.ι₁_comp f).symm }
  σ := { app X := fst X Δ[1], naturality _ _ f := whiskerRight_fst f Δ[1] }
  ι₀_σ := by ext X : 2; exact SSet.ι₀_fst X
  ι₁_σ := by ext X : 2; exact SSet.ι₁_fst X
  map_mono f _ := ⟨fun g h e => CartesianMonoidalCategory.hom_ext _ _
    ((cancel_mono f).1 (by simpa using congrArg (· ≫ fst _ Δ[1]) e))
    (by simpa using congrArg (· ≫ snd _ Δ[1]) e)⟩
  disjoint {X Z} a b h W g g' := by
    ext ⟨n⟩ z
    induction n using SimplexCategory.rec with | _ m
    have h' := congrArg (fun k => (k.app _ z).2 0) h
    have h01 : (0 : Fin 2) = 1 := h'
    exact absurd h01 (by decide)
  anodyne := SSet.anodyneExtensions
  anodyne_le := anodyneExtensions_le_monomorphisms
  llp_rlp := llp_rlp_llp _

/-- The minimum `Δ[1] ⊗ Δ[1] ⟶ Δ[1]`, `(s, t) ↦ min s t` on vertices. -/
noncomputable def minMap : Δ[1] ⊗ Δ[1] ⟶ Δ[1] where
  app m := TypeCat.ofHom fun p : (Δ[1] ⊗ Δ[1]).obj m => SSet.stdSimplex.objMk
    { toFun j := min (SSet.stdSimplex.asOrderHom p.1 j) (SSet.stdSimplex.asOrderHom p.2 j)
      monotone' _ _ h := min_le_min ((SSet.stdSimplex.asOrderHom p.1).monotone h)
        ((SSet.stdSimplex.asOrderHom p.2).monotone h) }
  naturality _ _ _ := rfl

/-- The elementary homotopy `(x, s, t) ↦ (x, min s t)` on `(X ⊗ Δ[1]) ⊗ Δ[1]`, from `∂₀ σ` to
the identity of `X ⊗ Δ[1]`. -/
noncomputable def minHomotopy (X : SSet.{u}) : (X ⊗ Δ[1]) ⊗ Δ[1] ⟶ X ⊗ Δ[1] :=
  lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ minMap)

/-- At the end `0`, `minHomotopy` is `∂₀ σ`: `(x, min s 0) = (x, 0)`. -/
lemma ι₀_minHomotopy (X : SSet.{u}) : SSet.ι₀ ≫ minHomotopy X = fst X Δ[1] ≫ SSet.ι₀ := by
  ext ⟨n⟩ ⟨x, s⟩
  · rfl
  · induction n using SimplexCategory.rec with | _ m
    ext j
    exact min_eq_right (Fin.zero_le _)

/-- At the end `1`, `minHomotopy` is the identity: `(x, min s 1) = (x, s)`. -/
lemma ι₁_minHomotopy (X : SSet.{u}) : SSet.ι₁ ≫ minHomotopy X = 𝟙 _ := by
  ext ⟨n⟩ ⟨x, s⟩
  · rfl
  · induction n using SimplexCategory.rec with | _ m
    ext j
    exact min_eq_left (Fin.le_last _)

/-- For the Kan–Quillen homotopical structure the projection
`σ_X : X ⊗ Δ[1] ⟶ X` is a weak equivalence for every simplicial set `X`. It is an `I`-homotopy
equivalence with inverse `∂₀`: `σ ∂₀ = 1`, and `∂₀ σ ~ 1` through `minHomotopy`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 2.4.18.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definitions
4.5.4(iv), 5.1.2; Corollary 5.1.6; Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-weak-equivalence. -/
theorem kanQuillen_isWeakEquivalence_σ (X : SSet.{u}) :
    kanQuillen.IsWeakEquivalence (kanQuillen.σ.app X) :=
  kanQuillen.isWeakEquivalence_σ_app ⟨minHomotopy X, ι₀_minHomotopy X, ι₁_minHomotopy X⟩

end HT.Witnesses.CategoryTheory.Homotopical.Cisinski
