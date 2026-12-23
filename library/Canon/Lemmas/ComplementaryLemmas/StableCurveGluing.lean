/-
The Euler characteristic of stable curves adds up under gluing.
-/
import Canon.AlgebraicTopology.TQFT.TCFT.ModuliSpace
import Canon.Lemmas.StableMappingClass.Moduli.Maps.DisjointUnion

/-!
# The Euler characteristic of a glued stable curve

A possibly disconnected stable curve is given by its normalisation with pairs of points glued.  The
number `∑ (2 - 2 g_v) - 2 #nodes - #marks` is additive when curves are glued along marked points,
since every glued pair of marks becomes a node.

## Main results

* `finsum_connectedComponents_sum`: a sum over the components of a disjoint union.
* `finsum_components_of_isGluing`, `eulerNumber_of_isGluing`: additivity under gluing.
-/

open Function Set Topology

noncomputable section

namespace ComplementaryLemmas.StableCurveGluing

open StableMappingClass.Moduli

section Components

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A summand of a disjoint union lies in it as an open and closed piece. -/
theorem isOpenEmbedding_inl_comp (e : X ⊕ Y ≃ₜ Z) :
    IsOpenEmbedding (fun x => e (.inl x)) ∧ IsClosed (range fun x => e (.inl x)) :=
  ⟨e.isOpenEmbedding.comp .inl, (e.isClosedEmbedding.comp .inl).isClosed_range⟩

/-- The second summand of a disjoint union lies in it as an open and closed piece. -/
theorem isOpenEmbedding_inr_comp (e : X ⊕ Y ≃ₜ Z) :
    IsOpenEmbedding (fun y => e (.inr y)) ∧ IsClosed (range fun y => e (.inr y)) :=
  ⟨e.isOpenEmbedding.comp .inr, (e.isClosedEmbedding.comp .inr).isClosed_range⟩

/-- An open and closed piece keeps its components apart. -/
theorem mk_apply_eq_mk_iff {φ : X → Z} (hφ : IsOpenEmbedding φ) (hc : IsClosed (range φ)) (x : X)
    (z : Z) : ConnectedComponents.mk z = ConnectedComponents.mk (φ x) ↔
      ∃ x', φ x' = z ∧ ConnectedComponents.mk x' = ConnectedComponents.mk x := by
  rw [ConnectedComponents.coe_eq_coe', ← image_connectedComponent_eq hφ hc]
  exact exists_congr fun x' => and_comm.trans (and_congr_right fun _ =>
    ConnectedComponents.coe_eq_coe'.symm)

/-- The components of a disjoint union of two spaces are those of the two summands. -/
theorem bijective_connectedComponents_sum (e : X ⊕ Y ≃ₜ Z) :
    Bijective (Sum.elim (isOpenEmbedding_inl_comp e).1.continuous.connectedComponentsMap
      (isOpenEmbedding_inr_comp e).1.continuous.connectedComponentsMap) := by
  obtain ⟨hl, hcl⟩ := isOpenEmbedding_inl_comp e
  obtain ⟨hr, hcr⟩ := isOpenEmbedding_inr_comp e
  refine ⟨?_, fun K => ?_⟩
  · rintro (K | K) (L | L) h <;> obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K <;>
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe L
    · obtain ⟨x', hx', h'⟩ := (mk_apply_eq_mk_iff hl hcl y (e (.inl x))).1 h
      rw [← h', hl.injective hx']
    · obtain ⟨x', hx', -⟩ := (mk_apply_eq_mk_iff hr hcr y (e (.inl x))).1 h
      exact absurd (e.injective hx') Sum.inr_ne_inl
    · obtain ⟨x', hx', -⟩ := (mk_apply_eq_mk_iff hl hcl y (e (.inr x))).1 h
      exact absurd (e.injective hx') Sum.inl_ne_inr
    · obtain ⟨x', hx', h'⟩ := (mk_apply_eq_mk_iff hr hcr y (e (.inr x))).1 h
      rw [← h', hr.injective hx']
  · obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe K
    obtain ⟨x | y, rfl⟩ := e.surjective z
    exacts [⟨.inl (.mk x), rfl⟩, ⟨.inr (.mk y), rfl⟩]

/-- A component of an open and closed piece is homeomorphic to its image. -/
theorem genus_component_apply {φ : X → Z} (hφ : IsOpenEmbedding φ) (hc : IsClosed (range φ))
    (K : ConnectedComponents X) :
    Surface.genus {z // ConnectedComponents.mk z = hφ.continuous.connectedComponentsMap K} =
      Surface.genus {x // ConnectedComponents.mk x = K} := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
  have h : {z | ConnectedComponents.mk z = ConnectedComponents.mk (φ x)} =
      φ '' {x' | ConnectedComponents.mk x' = ConnectedComponents.mk x} := by
    ext z
    exact (mk_apply_eq_mk_iff hφ hc x z).trans (exists_congr fun _ => and_comm)
  exact genus_eq_of_homeomorph
    ((Homeomorph.setCongr h).trans (hφ.isEmbedding.homeomorphImage _).symm)

/-- **A sum over the components of a disjoint union** of quantities that depend on the genus alone
is the sum of the two sums. -/
theorem finsum_connectedComponents_sum [Finite (ConnectedComponents X)]
    [Finite (ConnectedComponents Y)] (e : X ⊕ Y ≃ₜ Z) {A : Type*} [AddCommMonoid A] (f : ℕ → A) :
    (∑ᶠ K : ConnectedComponents Z, f (Surface.genus {z // ConnectedComponents.mk z = K})) =
      (∑ᶠ K : ConnectedComponents X, f (Surface.genus {x // ConnectedComponents.mk x = K})) +
        ∑ᶠ K : ConnectedComponents Y, f (Surface.genus {y // ConnectedComponents.mk y = K}) := by
  classical
  have := Fintype.ofFinite (ConnectedComponents X)
  have := Fintype.ofFinite (ConnectedComponents Y)
  obtain ⟨hl, hcl⟩ := isOpenEmbedding_inl_comp e
  obtain ⟨hr, hcr⟩ := isOpenEmbedding_inr_comp e
  rw [← finsum_comp_equiv (Equiv.ofBijective _ (bijective_connectedComponents_sum e)),
    finsum_eq_sum_of_fintype, Fintype.sum_sum_type, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype]
  exact congrArg₂ _ (Finset.sum_congr rfl fun K _ => congrArg f (genus_component_apply hl hcl K))
    (Finset.sum_congr rfl fun K _ => congrArg f (genus_component_apply hr hcr K))

end Components

/-- A compact Riemann surface has finitely many components. -/
theorem finite_connectedComponents (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    [CompactSpace X] : Finite (ConnectedComponents X) :=
  have := ChartedSpace.locallyConnectedSpace ℂ X
  finite_of_compact_of_discrete

section Gluing

variable {l m n : ℕ} {C : StableCurve l m} {D : StableCurve m n} {E : StableCurve l n}

/-- A sum over the components of the normalisation adds up when stable curves are glued. -/
theorem finsum_components_of_isGluing (h : C.IsGluing D E) {A : Type*} [AddCommMonoid A]
    (f : ℕ → A) :
    (∑ᶠ K : ConnectedComponents E.carrier,
        f (Surface.genus {x // ConnectedComponents.mk x = K})) =
      (∑ᶠ K : ConnectedComponents C.carrier,
        f (Surface.genus {x // ConnectedComponents.mk x = K})) +
      ∑ᶠ K : ConnectedComponents D.carrier,
        f (Surface.genus {x // ConnectedComponents.mk x = K}) := by
  obtain ⟨e, -, -⟩ := h
  have := C.compactSpace
  have := D.compactSpace
  have := finite_connectedComponents C.carrier
  have := finite_connectedComponents D.carrier
  exact finsum_connectedComponents_sum
    ⟨e.toEquiv, e.mdifferentiable_toFun.continuous, e.mdifferentiable_invFun.continuous⟩ f

/-- **The Euler characteristic is additive under gluing** of stable curves along marked points: it
counts `2 - 2 g` for a component, `-2` for a node and `-1` for a marked point, and every pair of
marked points that is glued becomes a node. -/
theorem eulerNumber_of_isGluing (h : C.IsGluing D E) :
    (∑ᶠ K : ConnectedComponents E.carrier,
        (2 - 2 * (Surface.genus {x // ConnectedComponents.mk x = K} : ℤ))) - 2 * E.nodes - l - n =
      ((∑ᶠ K : ConnectedComponents C.carrier,
        (2 - 2 * (Surface.genus {x // ConnectedComponents.mk x = K} : ℤ))) -
          2 * C.nodes - l - m) +
      ((∑ᶠ K : ConnectedComponents D.carrier,
        (2 - 2 * (Surface.genus {x // ConnectedComponents.mk x = K} : ℤ))) -
          2 * D.nodes - m - n) := by
  rw [finsum_components_of_isGluing h fun g => (2 - 2 * (g : ℤ))]
  obtain ⟨-, τ, -⟩ := h
  have hn := Fintype.card_congr τ
  simp only [Fintype.card_fin, Fintype.card_sum] at hn
  rw [hn]
  push_cast
  ring

end Gluing

end ComplementaryLemmas.StableCurveGluing
