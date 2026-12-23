/-
Intersection numbers with the translates of a class.
-/
import Canon.Lemmas.MixedLemmas.HalfSolvable.CycleDual
import Canon.FurtherNotions.IntersectionNumber
import Canon.TopManifold.OrientationPreserving.Sanity

/-!
# Intersection numbers with translates

Only finitely many covering transformations of a regular covering move a compact set to one that
meets another compact set.  So only finitely many translates of a cycle meet the support of a dual
cocycle, and a class has non-zero intersection numbers with finitely many translates of another one.

## Main definitions

* `FurtherNotions.Wall.H k X`: the homology group `H_k(X; ℤ)`.
* `FurtherNotions.Wall.push f`: the map of homology groups that `f` induces.

## Main results

* `FurtherNotions.Wall.finite_setOf_deck_mem`: finitely many translates meet a compact set.
* `FurtherNotions.Wall.exists_finsupp`: the intersection numbers with the translates.
-/

open AlgebraicTopology CategoryTheory Set TopManifold Topology

noncomputable section

namespace FurtherNotions.Wall

section Maps

/-- The homology group `H_k(X; ℤ)`. -/
abbrev H (k : ℕ) (X : Type) [TopologicalSpace X] : ModuleCat ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
    (TopCat.of X)

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {k : ℕ}

/-- The map of homology groups that a continuous map induces. -/
abbrev push (f : C(X, Y)) : H k X →ₗ[ℤ] H k Y :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
    (TopCat.ofHom f)).hom

/-- Composites. -/
theorem push_push (g : C(Y, Z)) (f : C(X, Y)) (z : H k X) :
    push g (push f z) = push (g.comp f) z := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp, ← TopCat.ofHom_comp]

/-- The identity. -/
theorem push_id (z : H k X) : push (.id X) z = z := by
  rw [push, TopCat.ofHom_id, CategoryTheory.Functor.map_id]
  rfl

end Maps

/-- **Finitely many translates** of a compact subset of a regular covering space of a Hausdorff
space meet another compact subset. -/
theorem finite_setOf_deck_mem {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] [T2Space B]
    [PreconnectedSpace E] {p : E → B} (hp : IsNormalCovering p) {C K : Set E} (hC : IsCompact C)
    (hK : IsCompact K) : {τ : deckTransformations p | ∃ x ∈ C, τ.1 x ∈ K}.Finite := by
  have hc := hp.isCoveringMap
  have hτ : ∀ (τ : deckTransformations p) x, p (τ.1 x) = p x := fun τ => congrFun τ.2
  have heq : ∀ {τ σ : deckTransformations p} {x}, τ.1 x = σ.1 x → τ = σ := fun {τ σ x} h =>
    Subtype.ext (Homeomorph.ext (congrFun (hc.eq_of_comp_eq τ.1.continuous σ.1.continuous
      (τ.2.trans σ.2.symm) x h)))
  have key : ∀ q : E × E, ∃ W ∈ 𝓝 q, {τ : deckTransformations p | ∃ x, (x, τ.1 x) ∈ W}.Finite := by
    rintro ⟨x, y⟩
    by_cases hxy : p x = p y
    · obtain ⟨σ, hσ, rfl⟩ := hp.exists_deck x y hxy
      obtain ⟨φ, hx, hφ⟩ := hc.isLocalHomeomorph x
      refine ⟨φ.source ×ˢ (σ '' φ.source), prod_mem_nhds (φ.open_source.mem_nhds hx)
        (σ.isOpenMap.image_mem_nhds (φ.open_source.mem_nhds hx)),
        (finite_singleton ⟨σ, hσ⟩).subset ?_⟩
      rintro τ ⟨z, hz, u, hu, hzu : σ u = τ.1 z⟩
      obtain rfl : u = z := φ.injOn hu hz (by
        rw [← hφ, ← hτ τ z, ← hzu]
        exact (congrFun hσ u).symm)
      exact heq hzu.symm
    · obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := t2_separation hxy
      refine ⟨(p ⁻¹' A) ×ˢ (p ⁻¹' B), prod_mem_nhds ((hA.preimage hc.continuous).mem_nhds hxA)
        ((hB.preimage hc.continuous).mem_nhds hyB), finite_empty.subset ?_⟩
      rintro τ ⟨z, hzA, hzB⟩
      exact disjoint_left.1 hAB hzA (hτ τ z ▸ hzB)
  choose W hW hfin using key
  obtain ⟨s, -, hs⟩ := (hC.prod hK).elim_nhds_subcover W fun q _ => hW q
  refine (s.finite_toSet.biUnion fun q _ => hfin q).subset ?_
  rintro τ ⟨x, hx, hτx⟩
  obtain ⟨q, hq, h⟩ := mem_iUnion₂.1 (hs (mk_mem_prod hx hτx))
  exact mem_iUnion₂.2 ⟨q, hq, x, h⟩

variable {E : Type} [TopologicalSpace E] {k : ℕ} {o : Orientation (k + k) E} {x y : H k E}

/-- **Intersection numbers with translates.**  Let only finitely many of the homeomorphisms `ρ a`
move a compact subset to one that meets a given compact subset.  If a class has an intersection
number with another one, then it has intersection numbers with all translates, and only finitely
many of them are not zero. -/
theorem exists_finsupp {A : Type*} {ρ : A → (E ≃ₜ E)} {m : ℤ}
    (hρ : ∀ C K : Set E, IsCompact C → IsCompact K → {a | ∃ x ∈ C, ρ a x ∈ K}.Finite)
    (h : MixedLemmas.IsIntersectionNumber o x y m) :
    ∃ f : A →₀ ℤ, ∀ a, MixedLemmas.IsIntersectionNumber o x (push (ρ a : C(E, E)) y) (f a) := by
  obtain ⟨x', y', K, μ, α, hx, rfl, hK, hμ, hμo, hcap, -⟩ := h
  obtain ⟨b, hb, rfl⟩ := MixedLemmas.exists_chainClass_eq y'
  let h : A → (↥(manifoldInterior (k + k) E) ≃ₜ ↥(manifoldInterior (k + k) E)) := fun a =>
    (ρ a).subtype fun x =>
      (mem_manifoldInterior_iff_of_isOpenEmbedding (ρ a).isOpenEmbedding x).symm
  let g : A → C(↥(manifoldInterior (k + k) E), ↥(manifoldInterior (k + k) E)) := fun a => h a
  have hg : ∀ a, singularChainBoundary _ k (singularChainPush k (g a) b) = 0 := fun a => by
    rw [singularChainBoundary_singularChainPush, hb, map_zero]
  let c : A → ℤ := fun a => Finsupp.linearCombination ℤ α.1 (singularChainPush k (g a) b)
  have hfin : (Function.support c).Finite := by
    let L := ⋃ σ ∈ b.support, range (SingularSimplex.toMap σ)
    have hL : IsCompact L :=
      b.support.isCompact_biUnion fun σ _ => isCompact_range (SingularSimplex.toMap σ).continuous
    refine (hρ _ _ (hL.image continuous_subtype_val)
      (hK.image continuous_subtype_val)).subset fun a ha => ?_
    by_contra h0
    exact ha (linearCombination_eq_zero_of_mem_relativeCochains α.2.1
      (singularChainPush_mem_singularChainsIn (S := L) (T := Kᶜ) k (g a)
        (fun x hx hxK => h0 ⟨x, ⟨x, hx, rfl⟩, _, hxK, rfl⟩)
        ((mem_singularChainsIn_iff b).2 fun σ hσ s => mem_biUnion hσ (mem_range_self s))))
  refine ⟨Finsupp.ofSupportFinite c hfin, fun a => ⟨x',
    MixedLemmas.chainClass (singularChainPush k (g a) b), K, μ, α, hx, ?_, hK, hμ, hμo, hcap,
    MixedLemmas.singularCocycleEval_chainClass _ (hg a)⟩⟩
  rw [← MixedLemmas.map_chainClass _ hb]
  exact (push_push _ _ _).trans
    (push_push (ρ a : C(E, E)) ⟨Subtype.val, continuous_subtype_val⟩ _).symm

end FurtherNotions.Wall
