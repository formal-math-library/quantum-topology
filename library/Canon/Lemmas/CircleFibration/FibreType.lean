/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Manifold3.ThurstonNormOfHom
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.TypeCircle
import Canon.Lemmas.Topology.CircleFibre

/-!
# The type of the fibre of a fibration over the circle

The complexity `χ₋` of a compact orientable surface is read on a decomposition into open pieces
which are surfaces of some types (`Surface.HasChiMinus`).  The pieces are the connected
components of the surface.  If the homeomorphisms of the surface permute its components
transitively, all components are homeomorphic, so all pieces have one type `(g, n)` and the
complexity is the number of components times the contribution of that type.  This is the case
for the fibre of a fibration over the circle, whose components are permuted by the powers of
the monodromy.

## Main results

* `Surface.connectedComponent_eq_of_mem_of_iUnion_eq_univ`: the pieces of a decomposition of a
  space into disjoint connected open sets are its connected components.
* `Surface.card_connectedComponents_eq_of_iUnion_eq_univ`: the number of the pieces is the number
  of the components.
* `Surface.HasChiMinus.exists_cover_isOfType`: a surface whose components are permuted
  transitively by its homeomorphisms is cut into pieces of one type, as many as it has components.
* `Surface.HasChiMinus.exists_isOfType_connectedComponent`: a surface whose components are
  permuted transitively by its homeomorphisms has the complexity of one component times the
  number of the components.
* `Topology.CircleBundle.exists_isOfType_component_and_hasChiMinus`: the same for the fibre of a
  map to the circle, the component being taken in the total space.
* `Topology.CircleBundle.thurstonNormOfHom_le_of_hasChiMinus_fibre`: the complexity of a fibre of
  a locally trivial map to the circle is an upper bound for the Thurston norm of its class.
-/

open Set Bundle

namespace Surface

variable {S : Type*} [TopologicalSpace S]

/-- The pieces of a decomposition of a space into pairwise disjoint connected open sets are its
connected components. -/
theorem connectedComponent_eq_of_mem_of_iUnion_eq_univ {ι : Type*} {C : ι → Set S}
    (hopen : ∀ j, IsOpen (C j)) (hdisj : Pairwise fun i j => Disjoint (C i) (C j))
    (hcover : ⋃ j, C j = univ) (hconn : ∀ j, IsConnected (C j)) {j : ι} {y : S} (hy : y ∈ C j) :
    connectedComponent y = C j := by
  refine Subset.antisymm (IsClopen.connectedComponent_subset ⟨?_, hopen j⟩ hy)
    ((hconn j).isPreconnected.subset_connectedComponent hy)
  have hcompl : (C j)ᶜ = ⋃ i ∈ {i | i ≠ j}, C i := by
    ext z
    simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover ▸ mem_univ z)
      exact ⟨i, fun hij => hz (hij ▸ hi), hi⟩
    · rintro ⟨i, hij, hi⟩ hz
      exact (disjoint_left.1 (hdisj hij) hi) hz
  rw [← isOpen_compl_iff, hcompl]
  exact isOpen_biUnion fun i _ => hopen i

/-- A decomposition of a space into finitely many pairwise disjoint connected open sets has as
many pieces as the space has connected components. -/
theorem card_connectedComponents_eq_of_iUnion_eq_univ {k : ℕ} {C : Fin k → Set S}
    (hopen : ∀ j, IsOpen (C j)) (hdisj : Pairwise fun i j => Disjoint (C i) (C j))
    (hcover : ⋃ j, C j = univ) (hconn : ∀ j, IsConnected (C j)) :
    Nat.card (ConnectedComponents S) = k := by
  choose y hy using fun j => (hconn j).nonempty
  have hcomp : ∀ {j : Fin k} {z : S}, z ∈ C j → connectedComponent z = C j := fun hz =>
    connectedComponent_eq_of_mem_of_iUnion_eq_univ hopen hdisj hcover hconn hz
  have hbij : Function.Bijective fun j : Fin k => (y j : ConnectedComponents S) := by
    constructor
    · intro i j hij
      by_contra hne
      have h1 : y i ∈ connectedComponent (y j) := ConnectedComponents.coe_eq_coe'.1 hij
      rw [hcomp (hy j)] at h1
      exact disjoint_left.1 (hdisj hne) (hy i) h1
    · intro c
      obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover ▸ mem_univ z)
      refine ⟨j, ConnectedComponents.coe_eq_coe'.2 ?_⟩
      rw [hcomp hj]
      exact hy j
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_fin]

/-- **The pieces of a surface with homeomorphic components.**  If the homeomorphisms of a compact
orientable surface permute its connected components transitively, then the surface is cut into
as many open pieces as it has components, pairwise disjoint, which all have one type `(g, n)`,
and this is the type of the component of any point. -/
theorem HasChiMinus.exists_cover_isOfType {c : ℕ} (h : HasChiMinus S c)
    (htrans : ∀ y z : S, ∃ e : S ≃ₜ S, e y ∈ connectedComponent z) (y₀ : S) :
    ∃ (g n k : ℕ) (C : Fin k → Set S), k = Nat.card (ConnectedComponents S) ∧
      (∀ i, IsOpen (C i)) ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧ ⋃ i, C i = univ ∧
      (∀ i, IsOfType ↥(C i) g n 0) ∧ IsOfType ↥(connectedComponent y₀) g n 0 := by
  obtain ⟨k, C, g, n, hopen, hdisj, hcover, htype, -⟩ := h
  have hconn : ∀ j, IsConnected (C j) := fun j =>
    isConnected_iff_connectedSpace.2 (htype j).connectedSpace
  have hcomp : ∀ {j : Fin k} {z : S}, z ∈ C j → connectedComponent z = C j := fun hz =>
    connectedComponent_eq_of_mem_of_iUnion_eq_univ hopen hdisj hcover hconn hz
  obtain ⟨j₀, hj₀⟩ := mem_iUnion.1 (hcover ▸ mem_univ y₀)
  refine ⟨g j₀, n j₀, k, C,
    (card_connectedComponents_eq_of_iUnion_eq_univ hopen hdisj hcover hconn).symm, hopen, hdisj,
    hcover, fun j => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := (hconn j).nonempty
    obtain ⟨e, he⟩ := htrans y y₀
    have himage : e '' C j = C j₀ := by
      rw [← hcomp hy, e.isQuotientMap.image_connectedComponent
        (fun z => by simp [isConnected_singleton]) y, ← connectedComponent_eq he, hcomp hj₀]
    exact (htype j₀).of_homeomorph ((e.image (C j)).trans (Homeomorph.setCongr himage)).symm
  · rw [hcomp hj₀]
    exact htype j₀

/-- **The complexity of a surface with homeomorphic components.**  If the homeomorphisms of a
compact orientable surface permute its connected components transitively, then the component of
any point has a type `(g, n)`, and the complexity of the surface is the number of its components
times the contribution of that type. -/
theorem HasChiMinus.exists_isOfType_connectedComponent {c : ℕ} (h : HasChiMinus S c)
    (htrans : ∀ y z : S, ∃ e : S ≃ₜ S, e y ∈ connectedComponent z) (y₀ : S) :
    ∃ g n : ℕ, IsOfType ↥(connectedComponent y₀) g n 0 ∧
      HasChiMinus S (Nat.card (ConnectedComponents S) * chiMinusOfType g n) := by
  obtain ⟨g, n, k, C, hk, hopen, hdisj, hcover, htype, hy₀⟩ := h.exists_cover_isOfType htrans y₀
  refine ⟨g, n, hy₀, k, C, fun _ => g, fun _ => n, hopen, hdisj, hcover, htype, ?_⟩
  rw [← hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end Surface

namespace Topology.CircleBundle

variable {N : Type*} [TopologicalSpace N] {x₀ : N} (f : C(N, Circle))

/-- **The type of the fibre.**  If the fibre of the base point of a map to the circle is a
compact orientable surface with `d` components which are permuted transitively by the
homeomorphisms of the fibre, then its component of the base point has a type `(g, n)` and the
complexity of the fibre is `d` times the contribution of that type. -/
theorem exists_isOfType_component_and_hasChiMinus {d : ℕ}
    (hcard : Nat.card (ConnectedComponents ↥(f ⁻¹' {f x₀})) = d)
    (htrans : ∀ y z : ↥(f ⁻¹' {f x₀}), ∃ e : ↥(f ⁻¹' {f x₀}) ≃ₜ ↥(f ⁻¹' {f x₀}),
      e y ∈ connectedComponent z)
    (hsurf : ∃ c, Surface.HasChiMinus ↥(f ⁻¹' {f x₀}) c) :
    ∃ g n : ℕ, Surface.IsOfType ↥(connectedComponentIn (f ⁻¹' {f x₀}) x₀) g n 0 ∧
      Surface.HasChiMinus ↥(f ⁻¹' {f x₀}) (d * Surface.chiMinusOfType g n) := by
  obtain ⟨c, hc⟩ := hsurf
  have hx₀ : x₀ ∈ f ⁻¹' {f x₀} := rfl
  obtain ⟨g, n, htype, hchi⟩ := hc.exists_isOfType_connectedComponent htrans ⟨x₀, hx₀⟩
  rw [hcard] at hchi
  refine ⟨g, n, htype.of_homeomorph ?_, hchi⟩
  exact (Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans
    (Homeomorph.setCongr (connectedComponentIn_eq_image hx₀).symm)

/-- **The fibre bounds the Thurston norm.**  The fibre of the base point of a locally trivial map
to the circle is a surface dual to the class of the map, so its complexity is an upper bound for
the Thurston norm of the class. -/
theorem thurstonNormOfHom_le_of_hasChiMinus_fibre
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (hf : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet)
    (hfφ : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ)
    {c : ℕ} (hc : Surface.HasChiMinus ↥(f ⁻¹' {f x₀}) c) :
    Manifold3.thurstonNormOfHom φ ≤ c := by
  obtain ⟨e, he⟩ := hf (f x₀)
  obtain ⟨h, hh⟩ := e.exists_homeomorph_preimage_baseSet
  have hdual : Manifold3.IsDualSurface φ (f ⁻¹' {f x₀}) :=
    ⟨f, f x₀, e.baseSet, h, e.open_baseSet, he, rfl, hh, hfφ⟩
  exact iInf_le_of_le _ (iInf_le_of_le c (iInf_le_of_le hdual (iInf_le _ hc)))

end Topology.CircleBundle
