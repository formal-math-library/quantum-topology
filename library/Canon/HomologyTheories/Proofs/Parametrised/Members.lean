/-
Transformations of families of symmetric monoidal functors.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Uniqueness.Tracks
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.InfinityCat.SymmetricMonoidal

/-!
# Transformations of families of symmetric monoidal functors

A family of maps out of `X` with parameters in `C` is a map out of `X ⊗ C`.  A transformation of
families is invertible at `(x, c)` exactly when its restriction at the parameter `c` is invertible
at `x`.  So a transformation over pointed finite sets between families of symmetric monoidal
functors is invertible as soon as it is at the members, the ends of coCartesian edges over the
projections to one point.

## Main results

* `HomologyTheories.track_restrict`
* `HomologyTheories.isInvertibleTransformation_of_members`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

noncomputable section

namespace HomologyTheories

section Restriction

variable {X C V B : SSet.{u}}

/-- The track at `x` of the restriction at the parameter `c` of a transformation of families is
its track at `(x, c)`. -/
theorem track_restrict (H : (X ⊗ C) ⊗ Δ[1] ⟶ V) (c : C _⦋0⦌) (x : X _⦋0⦌) :
    track (lift (𝟙 X) (SSet.const c) ▷ Δ[1] ≫ H) x = track H (x, c) :=
  congrArg (H.app (op ⦋1⦌)) (Prod.ext (Prod.ext rfl (const_app_one_eq_σ c (X.σ 0 x))) rfl)

/-- The restriction at a parameter of a transformation of families that is constant over the
base is constant over the base. -/
theorem restrict_comp_eq_fst_comp {q : V ⟶ B} {π : X ⟶ B} {H : (X ⊗ C) ⊗ Δ[1] ⟶ V}
    (hH : H ≫ q = fst _ _ ≫ fst X C ≫ π) (c : C _⦋0⦌) :
    (lift (𝟙 X) (SSet.const c) ▷ Δ[1] ≫ H) ≫ q = fst _ _ ≫ π := by
  rw [Category.assoc, hH, whiskerRight_fst_assoc, lift_fst_assoc, Category.id_comp]

end Restriction

section Members

variable {X C V : SSet.{u}} {q : V ⟶ NFin.{u}} {π : X ⟶ NFin.{u}}

/-- A transformation over pointed finite sets between families of symmetric monoidal functors
is invertible as soon as it is invertible, for every parameter, at the vertices with a property
`T`, provided that every vertex over `⟨m⟩` has, for each of the `m` projections to `⟨1⟩`, a
coCartesian edge over it that ends at a vertex with that property. -/
theorem isInvertibleTransformation_of_members [hq : IsSymmetricMonoidal q] {T : X _⦋0⦌ → Prop}
    (hT : ∀ x, ∃ m, π.app _ x = NFin.pt m ∧ ∀ i : Fin m, ∃ r : X _⦋1⦌, X.δ 1 r = x ∧
      π.app _ r = (NFin.rho m i).edge ∧ IsCoCartesianEdge π r ∧ T (X.δ 0 r))
    {F G : X ⊗ C ⟶ V} {H : (X ⊗ C) ⊗ Δ[1] ⟶ V} (h₀ : ι₀ ≫ H = F) (h₁ : ι₁ ≫ H = G)
    (hH : H ≫ q = fst _ _ ≫ fst X C ≫ π)
    (hF : ∀ c, IsSymMonFunctor π q (lift (𝟙 X) (SSet.const c) ≫ F))
    (hG : ∀ c, IsSymMonFunctor π q (lift (𝟙 X) (SSet.const c) ≫ G))
    (hHT : ∀ x (c : C _⦋0⦌), T x → IsEquivalenceEdge_o (Edge.mk' (track H (x, c)))) :
    IsInvertibleTransformation H := by
  have : InnerFibration q := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  refine (isInvertibleTransformation_iff_edges H).2 fun v => ?_
  obtain ⟨m, hm, hrho⟩ := hT v.1
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (track_restrict H v.2 v.1)
    (isEquivalenceEdge_track_of_forall_rho (restrict_comp_eq_fst_comp hH v.2) v.1 hm fun i => ?_)
  obtain ⟨r, hr, hrf, hrc, hrT⟩ := hrho i
  refine ⟨r, hr, hrf, ?_, ?_, isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
    (track_restrict H v.2 _).symm (hHT _ v.2 hrT)⟩
  · rw [ι₀_comp_assoc, h₀]
    exact (hF v.2).2 r hrc
  · rw [ι₁_comp_assoc, h₁]
    exact (hG v.2).2 r hrc

end Members

end HomologyTheories

end
