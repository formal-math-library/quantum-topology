/-
Two bordisms glued along solid tori of their boundaries give a bordism of the splice.
-/
import Canon.Bridge.Proofs.Knot.Solvable.SpliceSpin
import Canon.Knot.Solvable.Lagrangian
import Canon.Lemmas.Knot.Solvable.LagrangianPieces
import Canon.Lemmas.Knot.Solvable.SpliceGluedHomology
import Canon.Lemmas.TopManifold.OrientationCriterion
import Canon.Lemmas.TopManifold.SolidTorusGluingBoundary

/-!
# Bordisms of splices

Let `W₁` and `W₂` be `H₁`-bordisms for `M₁` and `M₂`, and let solid tori in `M₁` and `M₂` carry the
first homology.  Gluing `W₁` and `W₂` along the solid tori gives an `H₁`-bordism for the splice: the
homology splits, and the manifold is again spin.

Route: the glued manifold is the straightened union; orientability follows as one piece surjects on
first homology, the spin condition from the squares in the pieces.

## Main results

* `TopManifold.IsH1Bordism.exists_glued`: the glued manifold.
* `TopManifold.IsH1Bordism.exists_splice`: the bordism of the splice and its two pieces.
-/

open Supplements CategoryTheory AlgebraicTopology Function Set Topology

noncomputable section

namespace TopManifold

/-- The complement of a solid torus that carries the first homology, with a longitude that does,
carries it as well. -/
theorem bijective_homology_complement {M : Type} [TopologicalSpace M] {z : C(Circle × ℂ, M)}
    (hH : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom z)))
    {c : C(Circle, ↥(z '' {u | ‖u.2‖ < 1})ᶜ)} (hc : ∀ u, (c u : M) = z (u, 1))
    (hC : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c))) :
    Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ((ContinuousMap.id M).restrict (z '' {u | ‖u.2‖ < 1})ᶜ))) := by
  let l : C(Circle, Circle × ℂ) := ⟨fun u => (u, 1), by fun_prop⟩
  have e : TopCat.ofHom c ≫
      TopCat.ofHom ((ContinuousMap.id M).restrict (z '' {u | ‖u.2‖ < 1})ᶜ) =
      TopCat.ofHom l ≫ TopCat.ofHom z := TopCat.ext fun u => hc u
  have h := hH.comp (bijective_homology_circle_prod_one 1)
  rwa [← ConcreteCategory.coe_comp, ← Functor.map_comp, ← e, Functor.map_comp,
    ConcreteCategory.coe_comp, Bijective.of_comp_iff _ hC] at h

variable {M₁ M₂ M W₁ W₂ : Type} [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace M]
  [TopologicalSpace W₁] [TopologicalSpace W₂] {i₁ : C(M₁, W₁)} {i₂ : C(M₂, W₂)}

open SolidTorusGluing in
/-- **The glued manifold** of two `H₁`-bordisms along solid tori of their boundaries, whose boundary
is the splice `M`.  If the first piece carries the first homology, the manifold is spin. -/
theorem IsH1Bordism.exists_glued (h₁ : IsH1Bordism i₁) (h₂ : IsH1Bordism i₂)
    {z₁ : C(Circle × ℂ, M₁)} {z₂ : C(Circle × ℂ, M₂)} (hz₁ : IsOpenEmbedding z₁)
    (hz₂ : IsOpenEmbedding z₂)
    (hX₂ : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ((ContinuousMap.id M₂).restrict (z₂ '' {u | ‖u.2‖ < 1})ᶜ))))
    {a₁ : C(↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ, M)} {a₂ : C(↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ, M)}
    (ha₁ : IsClosedEmbedding a₁) (ha₂ : IsClosedEmbedding a₂) (hcov : range a₁ ∪ range a₂ = univ)
    (hmeet : ∀ x y, a₁ x = a₂ y ↔ ∃ u, ‖u.2‖ = 1 ∧ z₁ u = x.1 ∧ z₂ u = y.1) :
    ∃ (W : Type) (_ : TopologicalSpace W) (i : C(M, W)) (e₁ : C(W₁, W)) (e₂ : C(W₂, W)),
      IsTopologicalManifold 4 W ∧ CompactSpace W ∧ IsEmbedding i ∧ range i = boundary 4 W ∧
      IsClosedEmbedding e₁ ∧ IsClosedEmbedding e₂ ∧ range e₁ ∪ range e₂ = univ ∧
      (∀ x y, e₁ x = e₂ y ↔ ∃ u : Circle × ℂ, ‖u.2‖ ≤ 1 ∧ i₁ (z₁ u) = x ∧ i₂ (z₂ u) = y) ∧
      IsOpenEmbedding ((boundary 4 W₁)ᶜ.domRestrict e₁) ∧
      IsOpenEmbedding ((boundary 4 W₂)ᶜ.domRestrict e₂) ∧
      (∀ x, i (a₁ x) = e₁ (i₁ x.1)) ∧ (∀ y, i (a₂ y) = e₂ (i₂ y.1)) ∧
      (ConnectedSpace W → Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₁)) → IsSpinFourManifold W) := by
  obtain ⟨hspin₁, hconn₁, hi₁, hb₁, hiH₁⟩ := h₁
  obtain ⟨hspin₂, hconn₂, hi₂, hb₂, hiH₂⟩ := h₂
  obtain ⟨hW₁, hWc₁, ⟨o₁⟩, -⟩ := id hspin₁
  obtain ⟨hW₂, hWc₂, -, -⟩ := id hspin₂
  have hj₁ : IsEmbedding (i₁ ∘ z₁) := hi₁.comp hz₁.isEmbedding
  have hj₂ : IsEmbedding (i₂ ∘ z₂) := hi₂.comp hz₂.isEmbedding
  have hs₁ : range (i₁ ∘ z₁) ⊆ boundary 4 W₁ := (range_comp_subset_range _ _).trans hb₁.subset
  have hs₂ : range (i₂ ∘ z₂) ⊆ boundary 4 W₂ := (range_comp_subset_range _ _).trans hb₂.subset
  obtain ⟨i, hi, hib, hia₁, hia₂⟩ :=
    exists_boundaryMap hW₁ hW₂ hi₁ hi₂ hb₁ hb₂ hz₁ hz₂ ha₁ ha₂ hcov hmeet
  have he₁ := isClosedEmbedding_inlMap hW₁ hj₁ hW₂ hj₂
  have he₂ := isClosedEmbedding_inrMap hW₁ hj₁ hW₂ hj₂
  have hecov : range (inlMap (i₁ ∘ z₁) (i₂ ∘ z₂)) ∪ range (inrMap (i₁ ∘ z₁) (i₂ ∘ z₂)) = univ :=
    eq_univ_of_forall fun x => (GluedSpace.exists_inl_or_inr x).imp
      (fun ⟨p, hp⟩ => ⟨p, hp.symm⟩) fun ⟨q, hq⟩ => ⟨q, hq.symm⟩
  have hX := isTopologicalManifold_glued hW₁ hj₁ hs₁ hW₂ hj₂ hs₂
  have hf₁ := isOpenEmbedding_inlMap_interior hW₁ hj₁ hs₁ hW₂ hj₂
  refine ⟨Glued (i₁ ∘ z₁) (i₂ ∘ z₂), inferInstance, i, _, _, hX, inferInstance, hi, hib, he₁, he₂,
    hecov, fun x y => inlMap_eq_inrMap_iff hj₁.injective hj₂.injective, hf₁,
    isOpenEmbedding_inrMap_interior hW₁ hj₁ hW₂ hj₂ hs₂, hia₁, hia₂, fun _ hsurj =>
    ⟨hX, inferInstance, nonempty_orientation_of_surjective_homology hX hW₁ o₁ _ hf₁ hsurj,
      fun φ hφ => ?_⟩⟩
  exact cochainCup_self_mem_relativeCoboundaries_of_splice hspin₂ hspin₁ hX hi₂ hi₁ hb₂ hb₁ hiH₂
    hz₂ hX₂ ((union_comm _ _).trans hcov) he₂ he₁ ((union_comm _ _).trans hecov)
    (fun y x => eq_comm.trans ((inlMap_eq_inrMap_iff hj₁.injective hj₂.injective).trans
      ⟨fun ⟨u, hu, h, h'⟩ => ⟨u, hu, h', h⟩, fun ⟨u, hu, h, h'⟩ => ⟨u, hu, h', h⟩⟩))
    hib hia₂ hia₁ hφ

/-- **The bordism of a splice.**  Two `H₁`-bordisms glued along solid tori that carry the first
homology give one for the splice.  Each of the two pieces carries the first homology, and their
second homologies add.  So Lagrangians with duals of the pieces form one of the whole. -/
theorem IsH1Bordism.exists_splice (h₁ : IsH1Bordism i₁) (h₂ : IsH1Bordism i₂)
    {z₁ : C(Circle × ℂ, M₁)} {z₂ : C(Circle × ℂ, M₂)} (hz₁ : IsOpenEmbedding z₁)
    (hz₂ : IsOpenEmbedding z₂)
    (hH₁ : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom z₁)))
    (hH₂ : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom z₂)))
    {a₁ : C(↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ, M)} {a₂ : C(↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ, M)}
    (ha₁ : IsClosedEmbedding a₁) (ha₂ : IsClosedEmbedding a₂)
    {c₁ : C(Circle, ↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ)} {c₂ : C(Circle, ↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ)}
    (hc₁ : ∀ u, (c₁ u : M₁) = z₁ (u, 1)) (hc₂ : ∀ u, (c₂ u : M₂) = z₂ (u, 1))
    (hC₁ : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c₁)))
    (hC₂ : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c₂)))
    (hcov : range a₁ ∪ range a₂ = univ)
    (hmeet : ∀ x y, a₁ x = a₂ y ↔ ∃ u, ‖u.2‖ = 1 ∧ z₁ u = x.1 ∧ z₂ u = y.1) :
    ∃ (W : Type) (_ : TopologicalSpace W) (i : C(M, W)) (e₁ : C(W₁, W)) (e₂ : C(W₂, W)),
      IsH1Bordism i ∧ IsClosedEmbedding e₁ ∧ IsClosedEmbedding e₂ ∧
      range e₁ ∪ range e₂ = univ ∧
      (∀ x y, e₁ x = e₂ y ↔ ∃ u : Circle × ℂ, ‖u.2‖ ≤ 1 ∧ i₁ (z₁ u) = x ∧ i₂ (z₂ u) = y) ∧
      IsOpenEmbedding ((boundary 4 W₁)ᶜ.domRestrict e₁) ∧
      IsOpenEmbedding ((boundary 4 W₂)ᶜ.domRestrict e₂) ∧
      (∀ x, i (a₁ x) = e₁ (i₁ x.1)) ∧ (∀ y, i (a₂ y) = e₂ (i₂ y.1)) ∧
      Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₁)) ∧
      Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₂)) ∧
      (Bijective fun p : _ × _ => ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₁))).hom p.1 +
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₂))).hom p.2) ∧
      ∀ {a b : ℕ}, b ≤ a → HasDualClasses a b W₁ → HasDualClasses a b W₂ →
        HasDualClasses a b W := by
  obtain ⟨W, _, i, e₁, e₂, hW, hWc, hi, hib, he₁, he₂, hecov, hemeet, hf₁, hf₂, hia₁, hia₂,
    hspin⟩ := h₁.exists_glued h₂ hz₁ hz₂ (bijective_homology_complement hH₂ hc₂ hC₂) ha₁ ha₂ hcov
      hmeet
  obtain ⟨⟨hW₁, hWc₁, -⟩, hconn₁, hi₁, hb₁, hiH₁⟩ := h₁
  obtain ⟨⟨hW₂, hWc₂, -⟩, hconn₂, hi₂, hb₂, hiH₂⟩ := h₂
  obtain ⟨hconn, hiH, hsurj₁, hH⟩ := homology_of_splice hW₁ hW₂ hi₁ hi₂ hb₁ hb₂ hiH₁ hiH₂ hz₁ hz₂
    hH₁ hH₂ ha₁ ha₂ hc₁ hc₂ hC₁ hC₂ hcov hmeet he₁ he₂ hecov hemeet hia₁
  obtain ⟨-, -, hsurj₂, -⟩ := homology_of_splice hW₂ hW₁ hi₂ hi₁ hb₂ hb₁ hiH₂ hiH₁ hz₂ hz₁ hH₂ hH₁
    ha₂ ha₁ hc₂ hc₁ hC₂ hC₁ ((union_comm _ _).trans hcov)
    (fun y x => eq_comm.trans ((hmeet x y).trans ⟨fun ⟨u, hu, h, h'⟩ => ⟨u, hu, h', h⟩,
      fun ⟨u, hu, h, h'⟩ => ⟨u, hu, h', h⟩⟩))
    he₂ he₁ ((union_comm _ _).trans hecov)
    (fun y x => eq_comm.trans ((hemeet x y).trans ⟨fun ⟨u, hu, h, h'⟩ => ⟨u, hu, h', h⟩,
      fun ⟨u, hu, h, h'⟩ => ⟨u, hu, h', h⟩⟩)) hia₂
  have hlevel : ∀ {V : Type} [TopologicalSpace V] (f : C(V, W)) (n : ℕ) (v : V),
      (derivedSeries (FundamentalGroup V v) n).map (FundamentalGroup.map f v) ≤
        derivedSeries (FundamentalGroup W (f v)) n := fun f n v =>
    map_derivedSeries_le_derivedSeries _ n
  refine ⟨W, _, i, e₁, e₂, ⟨hspin hconn hsurj₁, hconn, hi, hib, hiH⟩, he₁, he₂, hecov, hemeet, hf₁,
    hf₂, hia₁, hia₂, hsurj₁, hsurj₂, hH, fun hab => .of_pair hW₁ hW₂ hW
      (hspin hconn hsurj₁).2.2.1 hf₁ hf₂ (Set.disjoint_left.2 ?_) hH hab (hlevel e₁ _)
      (hlevel e₁ _) (hlevel e₂ _) (hlevel e₂ _)⟩
  rintro _ ⟨x, hx, rfl⟩ ⟨y, -, h⟩
  obtain ⟨u, -, rfl, -⟩ := (hemeet x y).1 h.symm
  exact hx (hb₁ ▸ mem_range_self _)

end TopManifold

end
