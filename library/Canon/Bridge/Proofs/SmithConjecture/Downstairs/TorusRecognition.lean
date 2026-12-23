/-
A surface covered by a polyhedral surface of Euler characteristic zero is a torus.
-/
import Canon.Bridge.Proofs.TorusTheorem.Surface.SurfaceGroup
import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.SmallGroups
import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialFour.Counts
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.PL.LevelEuler
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.SmoothSubdivision
import Mathlib.Topology.Homotopy.Lifting

/-!
# Recognising a torus by a covering

The alternating count of the faces of a finite complex is the Euler characteristic of its space.
So a connected cover of a closed orientable surface which is homeomorphic to the space of a
complex of count zero is a torus; its group is free abelian of rank two and maps injectively into
that of the surface, which is therefore a torus, too.

## Main results

* `SmithConjecture.eulerCharacteristic_of_hasPLEulerChar`
* `SmithConjecture.nonempty_homeomorph_torus_of_covering`
-/

open Set Function Topology Geometry

namespace SmithConjecture

open Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The alternating count of the faces is the singular Euler characteristic, read on a space
homeomorphic to that of the complex. -/
theorem eulerCharacteristic_of_hasPLEulerChar {X : Type} [TopologicalSpace X] {A : Set E} {χ χ' : ℤ}
    (hA : HasPLEulerChar A χ) (h : X ≃ₜ A) (hX : HasEulerChar X χ') : χ' = χ := by
  classical
  obtain ⟨L, hL, rfl, rfl⟩ := hA
  obtain ⟨N, C, ι, e, hC, he⟩ := exists_realization_homeomorph hL
  have hχ := (hX.of_homeomorph (h.trans e.symm)).eulerCharacteristic_eq
  rw [eulerCharacteristic_geometricRealization] at hχ
  rw [← hχ]
  refine Finset.sum_nbij' (fun s ↦ s.map ι) (fun u ↦ Finset.univ.filter fun i ↦ ι i ∈ u)
    (fun s hs ↦ hL.mem_toFinset.2 ((hC s).1 (Finset.mem_filter.1 hs).2)) (fun u hu ↦ ?_)
    (fun s _ ↦ by ext i; simp) (fun u hu ↦ ?_) fun s hs ↦ ?_
  rotate_right
  · have hne : 1 ≤ s.card := by
      simpa using (L.nonempty_of_mem_faces ((hC s).1 (Finset.mem_filter.1 hs).2)).card_pos
    rw [Finset.card_map]
    obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 := ⟨s.card - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, pow_succ, pow_succ, mul_neg_one, mul_neg_one, neg_neg]
  all_goals
    have hu' : u ∈ L.faces := by simpa using hu
    have hrange : ∀ v ∈ u, ∃ i, ι i = v := by
      intro v hv
      have hv' : {v} ∈ L.faces :=
        L.down_closed hu' (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
      obtain ⟨x, hx⟩ := e.surjective ⟨v, L.convexHull_subset_space hv'
        (subset_convexHull ℝ _ (by simp))⟩
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 x.2
      have hvs : v ∈ convexHull ℝ ((s.map ι : Finset E) : Set E) := by
        rw [show v = ∑ i, (x : Fin N → ℝ) i • ι i from (congrArg Subtype.val hx).symm.trans (he x),
          ← Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by rw [hxs.2 i hi, zero_smul]]
        refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hxs.1.1 i) ?_ fun i hi ↦
          subset_convexHull ℝ _ (Finset.mem_map_of_mem ι hi)
        exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ hxs.2 i hi).trans hxs.1.2
      obtain ⟨i, -, hi⟩ := Finset.mem_map.1 ((L.vertex_mem_convexHull_iff hv' ((hC s).1 hs)).1 hvs)
      exact ⟨i, hi⟩
    have hmap : (Finset.univ.filter fun i ↦ ι i ∈ u).map ι = u := by
      ext v
      constructor
      · intro hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hv
        exact (Finset.mem_filter.1 hi).2
      · intro hv
        obtain ⟨i, rfl⟩ := hrange v hv
        exact Finset.mem_map_of_mem ι (by simpa using hv)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hC _).2 (hmap.symm ▸ hu')⟩
  · exact hmap

/-- **The torus by a covering.** A closed connected orientable surface with a connected covering
homeomorphic to the space of a finite complex of alternating count zero is a torus. -/
theorem nonempty_homeomorph_torus_of_covering [FiniteDimensional ℝ E] {S S₂ : Type}
    [TopologicalSpace S] [TopologicalSpace S₂] [CompactSpace S] [ConnectedSpace S]
    [ConnectedSpace S₂] (hor : IsOrientableManifold 2 S) (hint : manifoldInterior 2 S = univ)
    {q : S₂ → S} (hq : IsCoveringMap q) {A : Set E} (e : S₂ ≃ₜ A) (hA : HasPLEulerChar A 0) :
    Nonempty (S ≃ₜ Circle × Circle) := by
  obtain ⟨L, hL, hLA, -⟩ := id hA
  have hAc : IsCompact A := hLA ▸ hL.isCompact_biUnion fun s _ ↦
    s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have := isCompact_iff_compactSpace.1 hAc
  have : CompactSpace S₂ := e.symm.compactSpace
  have : T2Space S₂ := e.symm.t2Space
  have : SecondCountableTopology S₂ := e.isInducing.secondCountableTopology
  have hlh := hq.isLocalHomeomorph
  have hm : IsTopologicalManifoldWithBoundary 2 S₂ := ⟨inferInstance, inferInstance, fun x ↦ by
    obtain ⟨c, hc⟩ := hor.1.exists_chart (q x)
    obtain ⟨d, hd, hdq⟩ := hlh x
    exact ⟨d.trans c, hd, show d x ∈ c.source from hdq ▸ hc⟩⟩
  have hor₂ := hor.of_isLocalHomeomorph hm hlh
  have hint₂ : manifoldInterior 2 S₂ = univ := eq_univ_of_forall fun x ↦ by
    obtain ⟨d, hd, -⟩ := hlh x
    exact (OpenPartialHomeomorph.mem_manifoldInterior_iff d hd).2 (hint.symm ▸ mem_univ _)
  obtain ⟨g, hgχ, hg⟩ := hor₂.exists_surfaceGroup hint₂
  obtain rfl : g = 1 := by
    have := eulerCharacteristic_of_hasPLEulerChar hA e hgχ
    omega
  obtain ⟨x⟩ := (inferInstance : Nonempty S₂)
  obtain ⟨d⟩ := hg x
  obtain ⟨T⟩ := CharacterVariety.nonempty_mulEquiv_orientableWord_one
  let ψ : FundamentalGroup S₂ x ≃* Multiplicative (ℤ × ℤ) := d.trans T
  let φ := FundamentalGroup.map (⟨q, hq.continuous⟩ : C(S₂, S)) x
  have hφ : Injective φ := hq.injective_path_homotopic_map x x
  have hinj : ∃ f : Multiplicative (ℤ × ℤ) →* FundamentalGroup S (q x), Injective f :=
    ⟨φ.comp ψ.symm.toMonoidHom, hφ.comp ψ.symm.injective⟩
  have : Nontrivial (FundamentalGroup S (q x)) := hinj.choose_spec.nontrivial
  refine TorusTheorem.nonempty_homeomorph_torus_of_commute hor hint (x := q x) ?_
  by_contra! hna
  exact TorusTheorem.not_exists_injective_hom_of_not_commute hor hint hna hinj

end SmithConjecture
