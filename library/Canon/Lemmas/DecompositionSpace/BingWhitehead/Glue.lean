import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.LocallyFinite

/-!
# Homeomorphisms glued along disjoint embedded pieces

Finitely many disjoint copies of a compact space `W`, each meeting the rest of `X` only in the
image of the complement of a set `O`, allow us to glue homeomorphisms of `W` which are the
identity outside `O` to one homeomorphism of `X`.
-/

open Set Function Topology

namespace DecompositionSpace

variable {ι W X : Type*}

open Classical in
/-- On the `j`-th piece the conjugate of `H j`, elsewhere the identity. -/
noncomputable def glueFun (e : ι → W → X) (H : ι → W → W) (x : X) : X :=
  if h : ∃ p : ι × W, e p.1 p.2 = x then e h.choose.1 (H h.choose.1 h.choose.2) else x

variable {e : ι → W → X} {H G : ι → W → W}

/-- The glued map on a piece, for pieces which are embedded and disjoint. -/
theorem glueFun_apply (he : ∀ j, Injective (e j))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j))) (j : ι) (q : W) :
    glueFun e H (e j q) = e j (H j q) := by
  have h : ∃ p : ι × W, e p.1 p.2 = e j q := ⟨(j, q), rfl⟩
  rw [glueFun, dif_pos h]
  have h1 := h.choose_spec
  have hj : h.choose.1 = j := by
    by_contra hne
    exact disjoint_left.1 (hd hne) ⟨h.choose.2, h1⟩ ⟨q, rfl⟩
  rw [hj] at h1
  rw [he j h1, hj]

/-- The glued map away from all pieces. -/
theorem glueFun_of_notMem {x : X} (hx : ∀ j, x ∉ range (e j)) : glueFun e H x = x := by
  rw [glueFun, dif_neg]
  rintro ⟨⟨j, q⟩, rfl⟩
  exact hx j ⟨q, rfl⟩

/-- The glued map fixes everything outside the images of `O`. -/
theorem glueFun_eq_self (he : ∀ j, Injective (e j))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j))) {O : Set W}
    (hO : ∀ j, ∀ q ∉ O, H j q = q) {x : X} (hx : ∀ j, x ∉ e j '' O) : glueFun e H x = x := by
  by_cases h : ∃ j, x ∈ range (e j)
  · obtain ⟨j, q, rfl⟩ := h
    rw [glueFun_apply he hd, hO j q fun hq => hx j ⟨q, hq, rfl⟩]
  · exact glueFun_of_notMem (not_exists.1 h)

variable [TopologicalSpace W] [CompactSpace W] [TopologicalSpace X] [T2Space X] [Finite ι]

/-- Gluing of continuous maps supported in `O` is continuous when all `e j '' O` are open. -/
theorem continuous_glueFun (hc : ∀ j, Continuous (e j)) (he : ∀ j, Injective (e j))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j))) {O : Set W}
    (ho : ∀ j, IsOpen (e j '' O)) (hH : ∀ j, Continuous (H j))
    (hO : ∀ j, ∀ q ∉ O, H j q = q) : Continuous (glueFun e H) := by
  let K : Option ι → Set X := fun o => o.elim (⋃ j, e j '' O)ᶜ fun j => range (e j)
  refine (locallyFinite_of_finite K).continuous ?_ ?_ ?_
  · refine eq_univ_of_forall fun x => ?_
    by_cases h : x ∈ ⋃ j, e j '' O
    · obtain ⟨j, q, -, rfl⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨some j, q, rfl⟩
    · exact mem_iUnion.2 ⟨none, h⟩
  · rintro (_ | j)
    · exact (isOpen_iUnion ho).isClosed_compl
    · exact (isCompact_range (hc j)).isClosed
  · rintro (_ | j)
    · exact continuousOn_id.congr fun x hx =>
        glueFun_eq_self he hd hO fun j hj => hx (mem_iUnion.2 ⟨j, hj⟩)
    · have hemb : IsClosedEmbedding (e j) := (hc j).isClosedEmbedding (he j)
      show ContinuousOn (glueFun e H) (range (e j))
      rw [continuousOn_iff_continuous_domRestrict]
      have : (range (e j)).domRestrict (glueFun e H) =
          fun x => e j (H j (hemb.toHomeomorph.symm x)) := by
        funext ⟨x, q, hq⟩
        subst hq
        rw [domRestrict_apply, glueFun_apply he hd]
        exact congrArg (fun r => e j (H j r)) (hemb.toHomeomorph.symm_apply_apply q).symm
      rw [this]
      exact (hc j).comp ((hH j).comp hemb.toHomeomorph.symm.continuous)

/-- Homeomorphisms of `W` fixed outside `O` extend, conjugated by the disjoint embeddings `e j`,
to a homeomorphism of `X` which is fixed outside the images of `O`. -/
theorem exists_glue_homeomorph (hc : ∀ j, Continuous (e j)) (he : ∀ j, Injective (e j))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j))) {O : Set W}
    (ho : ∀ j, IsOpen (e j '' O)) (H : ι → W ≃ₜ W) (hO : ∀ j, ∀ q ∉ O, H j q = q) :
    ∃ G : X ≃ₜ X, (∀ j q, G (e j q) = e j (H j q)) ∧
      (∀ x, (∀ j, x ∉ e j '' O) → G x = x) := by
  have hO' : ∀ j, ∀ q ∉ O, (H j).symm q = q := fun j q hq => by
    conv_lhs => rw [← hO j q hq]
    exact (H j).symm_apply_apply q
  have key : ∀ (A B : ι → W → W), (∀ j q, A j (B j q) = q) → ∀ x,
      glueFun e A (glueFun e B x) = x := by
    intro A B hAB x
    by_cases h : ∃ j, x ∈ range (e j)
    · obtain ⟨j, q, rfl⟩ := h
      rw [glueFun_apply he hd, glueFun_apply he hd, hAB]
    · rw [glueFun_of_notMem (not_exists.1 h), glueFun_of_notMem (not_exists.1 h)]
  refine ⟨{
    toFun := glueFun e fun j => H j
    invFun := glueFun e fun j => (H j).symm
    left_inv := key _ _ fun j q => (H j).symm_apply_apply q
    right_inv := key _ _ fun j q => (H j).apply_symm_apply q
    continuous_toFun := continuous_glueFun hc he hd ho (fun j => (H j).continuous) hO
    continuous_invFun := continuous_glueFun hc he hd ho (fun j => (H j).symm.continuous) hO' },
    fun j q => glueFun_apply (H := fun j => ⇑(H j)) he hd j q,
    fun x hx => glueFun_eq_self (H := fun j => ⇑(H j)) he hd hO hx⟩

end DecompositionSpace
