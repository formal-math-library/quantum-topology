/-
Infection by a solvable knot raises the level of a solution by one.
-/
import Canon.Bridge.Proofs.Knot.Solvable.SpliceBordism
import Canon.Lemmas.TopologicalTheories.Rank.DerivedDepth
import Canon.Lemmas.TopologicalTheories.Rank.InfectionHomology
import Canon.Lemmas.TopologicalTheories.Rank.Interface
import Canon.Lemmas.Knot.Solvable.H1Bordism

/-!
# Solutions of infections

Let `W₁` be an `(h + 1)`-solution for `M₁` and `W₂` an `h`-solution for `M₂`, glued along solid
tori of their boundaries of which the first is null-homologous and the second carries the first
homology.  The result is an `(h + 1)`-solution: loops of `W₂` become products of commutators.

Route: Proposition 3.1 of Cochran, Harvey and Leidy: the homology is
`FarTopology.Rank.homology_of_infection`, the glued manifold that of a splice, and the depth
`FarTopology.Rank.map_derivedSeries_le_succ`.

## Main results

* `FarTopology.Rank.exists_piece_of_infection`.
-/

open CategoryTheory AlgebraicTopology Function Supplements Set Topology TopManifold

noncomputable section

namespace FarTopology.Rank

/-- **Infection raises the level.**  The space covered by the complement of a null-homologous
solid torus in `∂W₁` and that of a solid torus carrying the first homology in `∂W₂`, where `W₁`
is an `((m + 2)/2)`-solution and `W₂` an `(m/2)`-solution, has an `((m + 2)/2)`-solution in which
`W₂` lies as a piece that is zero on first homology, the second homology being the sum. -/
theorem exists_piece_of_infection {m : ℕ} {M₁ M₂ M W₁ W₂ : Type} [TopologicalSpace M₁]
    [TopologicalSpace M₂] [TopologicalSpace M] [TopologicalSpace W₁] [TopologicalSpace W₂]
    {i₁ : C(M₁, W₁)} {i₂ : C(M₂, W₂)} (h₁ : IsSolution (m + 2) i₁) (h₂ : IsSolution m i₂)
    {z₁ : C(Circle × ℂ, M₁)} {z₂ : C(Circle × ℂ, M₂)} (hz₁ : IsOpenEmbedding z₁)
    (hz₂ : IsOpenEmbedding z₂)
    (hH₁ : ∀ p, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom z₁)).hom p = 0)
    (hH₂ : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom z₂)))
    {a₁ : C(↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ, M)} {a₂ : C(↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ, M)}
    (ha₁ : IsClosedEmbedding a₁) (ha₂ : IsClosedEmbedding a₂)
    {c₂ : C(Circle, ↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ)} (hc₂ : ∀ u, (c₂ u : M₂) = z₂ (u, 1))
    (hC₂ : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c₂)))
    (hcov : Set.range a₁ ∪ Set.range a₂ = Set.univ)
    (hmeet : ∀ x y, a₁ x = a₂ y ↔ ∃ u, ‖u.2‖ = 1 ∧ z₁ u = x.1 ∧ z₂ u = y.1) :
    ∃ (W : Type) (_ : TopologicalSpace W) (i : C(M, W)) (e₁ : C(W₁, W)) (e₂ : C(W₂, W)),
      IsSolution (m + 2) i ∧ IsPiece e₂ ∧
        (∀ v, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₂)).hom v = 0) ∧
        (Bijective fun p : _ × _ => ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₁))).hom p.1 +
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₂))).hom p.2) ∧
        ∀ y, i (a₂ y) = e₂ (i₂ y.1) := by
  obtain ⟨W, _, i, e₁, e₂, hW, hWc, hi, hib, he₁, he₂, hecov, hemeet, hf₁, hf₂, hia₁, hia₂,
    hspin⟩ := h₁.isH1Bordism.exists_glued h₂.isH1Bordism hz₁ hz₂
      (bijective_homology_complement hH₂ hc₂ hC₂) ha₁ ha₂ hcov hmeet
  obtain ⟨⟨hW₁, hWc₁, -⟩, hconn₁, hi₁, hb₁, hiH₁⟩ := h₁.isH1Bordism
  obtain ⟨⟨hW₂, hWc₂, -⟩, hconn₂, hi₂, hb₂, hiH₂⟩ := h₂.isH1Bordism
  obtain ⟨hconn, hiH, hsurj, hzero, hH⟩ := homology_of_infection hW₁ hW₂ hi₁ hi₂ hb₁ hb₂ hiH₁
    hiH₂ hz₁ hz₂ hH₁ hH₂ ha₁ ha₂ hc₂ hC₂ hcov hmeet he₁ he₂ hecov hemeet hia₁
  have hU₂ : IsOpen (boundary 4 W₂)ᶜ :=
    (isClosed_boundary_of_forall_exists_chart hW₂.exists_halfSpace_chart).isOpen_compl
  have := hW.t2Space
  have := hW.pathConnectedSpace
  have := isTorsionFree_of_isSolution h₁
  have := isTorsionFree_of_isSolution h₂
  have := isTorsionFree_of_bijective hH
  refine ⟨W, _, i, e₁, e₂, HasDualClasses.isSolution (.of_pair hW₁ hW₂ hW
    (hspin hconn hsurj).2.2.1 hf₁ hf₂ (disjoint_left.2 ?_) hH (by omega)
    (fun v => map_derivedSeries_le_derivedSeries _ _)
    (fun v => map_derivedSeries_le_derivedSeries _ _)
    (fun v => (map_derivedSeries_le_succ e₂ hzero v _).trans (derivedSeries_antitone _ (by omega)))
    (fun v => (map_derivedSeries_le_succ e₂ hzero v _).trans (derivedSeries_antitone _ (by omega)))
    (hasDualClasses_of_isSolution h₁) (hasDualClasses_of_isSolution h₂))
    ⟨hspin hconn hsurj, hconn, hi, hib, hiH⟩, ⟨he₂, fun x hx hxb => ?_, hf₂⟩, hzero, hH, hia₂⟩
  · rintro _ ⟨x, hx, rfl⟩ ⟨y, -, h⟩
    obtain ⟨u, -, rfl, -⟩ := (hemeet x y).1 h.symm
    exact hx (hb₁ ▸ mem_range_self _)
  · have h := (mem_boundary_iff_of_isOpenEmbedding (n := 4) hf₂ ⟨x, hx⟩).1 hxb
    rw [boundary_subtype_of_isOpen hU₂] at h
    exact hx h

end FarTopology.Rank

end
