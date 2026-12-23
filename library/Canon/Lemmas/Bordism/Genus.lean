import Canon.Lemmas.Bordism.CircleParam
import Canon.Lemmas.Bordism.Cospan
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.Generation
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.Topology.BruschlinskyClosure
import Canon.Lemmas.Topology.BruschlinskyCylinder

/-!
# The genus of the components of a two-dimensional bordism

A two-dimensional bordism `W : M → N` is a compact oriented surface whose boundary circles are
the components of `M` and of `N`.  The genus of a component `c` of `W` is defined here without
homology, as half the rank of the group of classes of continuous maps from `W` to the circle,
modulo the maps with a continuous logarithm, that are supported on `c` and have degree zero
along every boundary circle (`BordismB.genus`).  For a closed surface this group is the first
cohomology group, of rank twice the genus.

## Main definitions

* `BordismB.ClosedOrientedManifold.param M c`: a chosen parametrisation of the component `c` of
  a closed oriented one-manifold by the circle, compatible with the orientation.
* `BordismB.endCircles W`, `BordismB.endSign M N`: the boundary circles of a bordism, with the
  sign `1` for the incoming and `-1` for the outgoing circles.
* `BordismB.genusModule W c`, `BordismB.genus W c`: the classes on the component `c` with degree
  zero along the boundary circles, and half the rank of this group.
* `BordismB.HasGenus W`: the bordism behaves as a compact oriented surface with respect to
  maps to the circle: the degrees of the classes along the boundary circles are the families
  whose signed sum over the circles of each component vanishes, and the groups `genusModule W c`
  have finite even rank.

## Main results

* `BordismB.IsGluing.isCircleGluing`: a gluing of bordisms is a gluing of spaces along the
  circles of the middle manifold.
* `BordismB.genus_homeomorph`, `BordismB.genus_reverse`, `BordismB.genus_sum_inl`,
  `BordismB.genus_sum_inr`: the genus is invariant under homeomorphisms that respect the ends and
  under reversal, and it is computed componentwise on disjoint unions.
* `BordismB.HasGenus.of_equiv`, `BordismB.HasGenus.reverse`, `BordismB.HasGenus.sum`: bordisms
  that behave as surfaces are closed under equivalence, reversal and disjoint union.
* `BordismB.HasGenus.glue`, `BordismB.genus_glue`: a gluing of two bordisms that behave as
  surfaces behaves as a surface, and the genus of each of its components is the sum of the
  genera of the components of the pieces in it, plus the number of circles of the middle
  manifold in it, minus the number of these components, plus one.
* `BordismB.hasGenus_disc`, `BordismB.genus_disc`, `BordismB.hasGenus_pants`,
  `BordismB.genus_pants`: the disc and the pair of pants behave as surfaces, of genus zero.
* `BordismB.hasGenus_ofDiffeo`, `BordismB.genus_ofDiffeo`: mapping cylinders behave as surfaces,
  of genus zero.
* `BordismB.hasGenus`: every two-dimensional bordism behaves as a surface, by induction over the
  generation of the bordisms by mapping cylinders, discs and pairs of pants.
* `BordismB.genusData`: the genus satisfies the laws of `BordismB.GenusData`, from which the state
  sum theory of a commutative Frobenius algebra is built.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Module

noncomputable section

namespace BordismB

open Bruschlinsky

namespace ClosedOrientedManifold

variable {M : ClosedOrientedManifold 1}

/-- A chosen parametrisation of a component of a closed oriented one-manifold by the circle,
compatible with the orientation. -/
def param (M : ClosedOrientedManifold 1) (c : ConnectedComponents M.carrier) :
    C(Circle, M.carrier) :=
  Classical.choose (exists_isParam M c)

/-- The chosen parametrisation of a component parametrises it. -/
theorem isParam_param (M : ClosedOrientedManifold 1) (c : ConnectedComponents M.carrier) :
    IsParam M c (M.param c) :=
  Classical.choose_spec (exists_isParam M c)

/-- The chosen parametrisation of a component takes its values in the component. -/
@[simp]
theorem mk_param (M : ClosedOrientedManifold 1) (c : ConnectedComponents M.carrier)
    (z : Circle) : ConnectedComponents.mk (M.param c z) = c :=
  ((M.isParam_param c).eq_mk z).symm

/-- The chosen parametrisations of the components of a closed oriented one-manifold cover it
bijectively: the manifold is the disjoint union of these circles. -/
theorem bijective_param (M : ClosedOrientedManifold 1) :
    Bijective fun p : ConnectedComponents M.carrier × Circle => M.param p.1 p.2 := by
  refine ⟨fun p q h => ?_, fun x => ?_⟩
  · have hc : p.1 = q.1 := by
      rw [← M.mk_param p.1 p.2, ← M.mk_param q.1 q.2]
      exact congrArg ConnectedComponents.mk h
    obtain ⟨c, z⟩ := p
    obtain ⟨c', z'⟩ := q
    obtain rfl : c = c' := hc
    exact Prod.ext rfl ((M.isParam_param c).injective h)
  · have hx : x ∈ range (M.param (ConnectedComponents.mk x)) := by
      rw [(M.isParam_param _).range_eq]
      rfl
    obtain ⟨z, hz⟩ := hx
    exact ⟨(ConnectedComponents.mk x, z), hz⟩

/-- The degree of a class along the image of a component of a closed oriented one-manifold
under a continuous map does not depend on the parametrisation of the component. -/
theorem IsParam.degree_comp_eq {X : Type*} [TopologicalSpace X]
    {c : ConnectedComponents M.carrier} {φ : C(Circle, M.carrier)} (h : IsParam M c φ)
    (f : C(M.carrier, X)) (α : H1 X) :
    degree (f.comp φ) α = degree (f.comp (M.param c)) α := by
  obtain ⟨u, rfl⟩ := cls_surjective α
  rw [degree_cls, degree_cls]
  exact h.degree_eq (M.isParam_param c) (u.comp f)

end ClosedOrientedManifold

open ClosedOrientedManifold

variable {M N L : ClosedOrientedManifold 1}

/-- The boundary circles of a two-dimensional bordism: the components of the incoming and of
the outgoing end, parametrised by the circle compatibly with their orientations. -/
def endCircles (W : BordismB M N) :
    ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier → C(Circle, W.carrier) :=
  Sum.elim (fun i => (Colouring.inMap W).comp (M.param i))
    fun j => (Colouring.outMap W).comp (N.param j)

/-- The incoming boundary circles of a bordism. -/
@[simp]
theorem endCircles_inl (W : BordismB M N) (i : ConnectedComponents M.carrier) :
    endCircles W (Sum.inl i) = (Colouring.inMap W).comp (M.param i) :=
  rfl

/-- The outgoing boundary circles of a bordism. -/
@[simp]
theorem endCircles_inr (W : BordismB M N) (j : ConnectedComponents N.carrier) :
    endCircles W (Sum.inr j) = (Colouring.outMap W).comp (N.param j) :=
  rfl

/-- The component of an incoming boundary circle of a bordism. -/
theorem mk_endCircles_inl (W : BordismB M N) (i : ConnectedComponents M.carrier) (z : Circle) :
    ConnectedComponents.mk (endCircles W (Sum.inl i) z) = W.compIn i := by
  conv_rhs => rw [← M.mk_param i z]
  rfl

/-- The component of an outgoing boundary circle of a bordism. -/
theorem mk_endCircles_inr (W : BordismB M N) (j : ConnectedComponents N.carrier) (z : Circle) :
    ConnectedComponents.mk (endCircles W (Sum.inr j) z) = W.compOut j := by
  conv_rhs => rw [← N.mk_param j z]
  rfl

/-- The signs of the boundary circles of a bordism: `1` for the incoming and `-1` for the
outgoing circles. -/
def endSign (M N : ClosedOrientedManifold 1) :
    ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier → ℤ :=
  Sum.elim (fun _ => 1) fun _ => -1

/-- The sign of an incoming boundary circle is `1`. -/
@[simp]
theorem endSign_inl (i : ConnectedComponents M.carrier) : endSign M N (Sum.inl i) = 1 :=
  rfl

/-- The sign of an outgoing boundary circle is `-1`. -/
@[simp]
theorem endSign_inr (j : ConnectedComponents N.carrier) : endSign M N (Sum.inr j) = -1 :=
  rfl

/-- The classes of maps to the circle on a component of a two-dimensional bordism with degree
zero along all the boundary circles. -/
def genusModule (W : BordismB M N) (c : ConnectedComponents W.carrier) :
    Submodule ℤ (H1 W.carrier) :=
  kernelAt ConnectedComponents.mk (endCircles W) c

/-- The genus of a component of a two-dimensional bordism: half the rank of the group of
classes of maps to the circle on the component with degree zero along the boundary circles. -/
def genus (W : BordismB M N) (c : ConnectedComponents W.carrier) : ℕ :=
  finrank ℤ (genusModule W c) / 2

/-- The bordism behaves as a compact oriented surface with respect to maps to the circle: the
families of degrees of the classes along the boundary circles are the families whose signed sum
over the circles of each component vanishes, the classes with degree zero along the boundary
circles form a finitely generated group, and those on each component have even rank. -/
structure HasGenus (W : BordismB M N) : Prop where
  isSurface : IsSurface (ConnectedComponents.mk : W.carrier → ConnectedComponents W.carrier)
    (endCircles W) (endSign M N)
  even : ∀ c, Even (finrank ℤ (genusModule W c))

/-- A gluing of two bordisms is a gluing of spaces along the circles of the middle manifold:
the two pieces are mapped injectively, they cover, and they meet exactly along the circles. -/
theorem IsGluing.isCircleGluing {W₁ : BordismB M N} {W₂ : BordismB N L} {X : BordismB M L}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    IsCircleGluing (⟨j₁, h.continuous_left⟩ : C(W₁.carrier, X.carrier))
      (⟨j₂, h.continuous_right⟩ : C(W₂.carrier, X.carrier))
      (fun e : ConnectedComponents N.carrier => (Colouring.outMap W₁).comp (N.param e))
      (fun e : ConnectedComponents N.carrier => (Colouring.inMap W₂).comp (N.param e)) where
  injective_left := h.injective_left
  injective_right := h.injective_right
  cover := fun y => by
    have hy : y ∈ range j₁ ∪ range j₂ := h.range_union ▸ mem_univ y
    exact hy.imp id id
  comm := fun e z => (h.eq_iff _ _).2 ⟨N.param e z, rfl, rfl⟩
  eq_imp := fun p q hpq => by
    obtain ⟨y, rfl, rfl⟩ := (h.eq_iff p q).1 hpq
    obtain ⟨⟨e, z⟩, rfl⟩ := N.bijective_param.2 y
    exact ⟨e, z, rfl, rfl⟩
  injective_seam := fun x x' hx => by
    have h1 : ((Manifold.halfLineMk 0 : EuclideanHalfSpace 1), N.param x.1 x.2) =
        (Manifold.halfLineMk 0, N.param x'.1 x'.2) := W₂.injective_inCollar hx
    exact N.bijective_param.1 (congrArg Prod.snd h1)

/-! ### Gluing -/

section Glue

variable {W₁ : BordismB M N} {W₂ : BordismB N L} {X : BordismB M L} {j₁ : W₁.carrier → X.carrier}
  {j₂ : W₂.carrier → X.carrier}

/-- The boundary circles of a gluing are the incoming circles of the first piece and the
outgoing circles of the second piece. -/
theorem IsGluing.endCircles_eq (h : IsGluing W₁ W₂ X j₁ j₂) :
    endCircles X = Sum.elim
      (fun i => (⟨j₁, h.continuous_left⟩ : C(W₁.carrier, X.carrier)).comp
        ((Colouring.inMap W₁).comp (M.param i)))
      fun o => (⟨j₂, h.continuous_right⟩ : C(W₂.carrier, X.carrier)).comp
        ((Colouring.outMap W₂).comp (L.param o)) := by
  funext x
  rcases x with i | o
  · exact ContinuousMap.ext fun z => (h.inCollar_zero _).symm
  · exact ContinuousMap.ext fun z => (h.outCollar_zero _).symm

/-- The rank of the classes of a component of a gluing, in terms of the two pieces. -/
theorem IsGluing.finrank_genusModule (h : IsGluing W₁ W₂ X j₁ j₂) (h₁ : HasGenus W₁)
    (h₂ : HasGenus W₂) (c : ConnectedComponents X.carrier) :
    finrank ℤ (genusModule X c) + 2 * (Fintype.card {v // h.compMap (Sum.inl v) = c} +
        Fintype.card {v' // h.compMap (Sum.inr v') = c}) =
      ∑ v with h.compMap (Sum.inl v) = c, finrank ℤ (genusModule W₁ v) +
        ∑ v' with h.compMap (Sum.inr v') = c, finrank ℤ (genusModule W₂ v') +
        2 * (Fintype.card
          {e : ConnectedComponents N.carrier // h.compMap (Sum.inl (W₁.compOut e)) = c} + 1) := by
  have key := h.isCircleGluing.finrank_kernelAt (sgn := fun _ => 1) (sgn' := fun _ => -1)
    h₁.isSurface h₂.isSurface isComponentMap_mk h.compMap (fun _ => rfl) (fun _ => rfl) c
  rw [← h.endCircles_eq] at key
  have he : ∀ e : ConnectedComponents N.carrier,
      ConnectedComponents.mk (((Colouring.outMap W₁).comp (N.param e)) 1) = W₁.compOut e :=
    fun e => mk_endCircles_inr W₁ e 1
  simp only [he] at key
  exact key

/-- A gluing of two bordisms that behave as surfaces behaves as a surface. -/
theorem HasGenus.glue (h : IsGluing W₁ W₂ X j₁ j₂) (h₁ : HasGenus W₁) (h₂ : HasGenus W₂) :
    HasGenus X where
  isSurface := by
    have key := h.isCircleGluing.isSurface (sgn := fun _ => 1) (sgn' := fun _ => -1)
      h₁.isSurface h₂.isSurface isComponentMap_mk
    rw [← h.endCircles_eq] at key
    exact key
  even := fun c => by
    have key := h.finrank_genusModule h₁ h₂ c
    have e1 : Even (∑ v with h.compMap (Sum.inl v) = c, finrank ℤ (genusModule W₁ v)) :=
      Finset.even_sum _ fun v _ => h₁.even v
    have e2 : Even (∑ v' with h.compMap (Sum.inr v') = c, finrank ℤ (genusModule W₂ v')) :=
      Finset.even_sum _ fun v _ => h₂.even v
    rw [Nat.even_iff] at e1 e2 ⊢
    omega

/-- **The genus of a gluing.**  For a component `c` of a gluing of two bordisms that behave as
surfaces, the genus of `c` plus the number of components of the two pieces in `c` is the sum of
their genera plus the number of circles of the middle manifold in `c` plus one. -/
theorem genus_glue (h : IsGluing W₁ W₂ X j₁ j₂) (h₁ : HasGenus W₁) (h₂ : HasGenus W₂)
    (c : ConnectedComponents X.carrier) :
    genus X c + Fintype.card {v // h.compMap v = c} =
      ∑ v with h.compMap v = c, Sum.elim (genus W₁) (genus W₂) v +
        Fintype.card {e : ConnectedComponents N.carrier // h.compMap (Sum.inl (W₁.compOut e)) = c}
        + 1 := by
  have key := h.finrank_genusModule h₁ h₂ c
  have hcard : Fintype.card {v // h.compMap v = c} =
      Fintype.card {v // h.compMap (Sum.inl v) = c} +
        Fintype.card {v' // h.compMap (Sum.inr v') = c} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype, Finset.card_eq_sum_ones,
      Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
    exact Finset.sum_filter_sum_type (fun v => h.compMap v = c) fun _ => 1
  have hsum : ∑ v with h.compMap v = c, Sum.elim (genus W₁) (genus W₂) v =
      ∑ v with h.compMap (Sum.inl v) = c, genus W₁ v +
        ∑ v' with h.compMap (Sum.inr v') = c, genus W₂ v' :=
    Finset.sum_filter_sum_type (fun v => h.compMap v = c) _
  have e1 : ∑ v with h.compMap (Sum.inl v) = c, finrank ℤ (genusModule W₁ v) =
      2 * ∑ v with h.compMap (Sum.inl v) = c, genus W₁ v := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => (Nat.two_mul_div_two_of_even (h₁.even v)).symm
  have e2 : ∑ v' with h.compMap (Sum.inr v') = c, finrank ℤ (genusModule W₂ v') =
      2 * ∑ v' with h.compMap (Sum.inr v') = c, genus W₂ v' := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => (Nat.two_mul_div_two_of_even (h₂.even v)).symm
  rw [hcard, hsum, genus]
  omega

end Glue

/-! ### Homeomorphisms, equivalences, reversal -/

/-- The degrees along the boundary circles of a bordism correspond under a homeomorphism that
respects the ends. -/
theorem degree_endCircles_of_homeomorph {W W' : BordismB M N} (ψ : W.carrier ≃ₜ W'.carrier)
    (hin : ∀ x, ψ (Colouring.inMap W x) = Colouring.inMap W' x)
    (hout : ∀ y, ψ (Colouring.outMap W y) = Colouring.outMap W' y)
    (i : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier) (α : H1 W'.carrier) :
    degree (endCircles W' i) α = degree (endCircles W i) (pullbackEquiv ψ α) := by
  have hc : endCircles W' i = (ψ : C(W.carrier, W'.carrier)).comp (endCircles W i) := by
    rcases i with i | j
    · exact ContinuousMap.ext fun z => (hin _).symm
    · exact ContinuousMap.ext fun z => (hout _).symm
  rw [pullbackEquiv_apply, degree_pullback, hc]

/-- The rank of the classes of a component of a bordism is invariant under homeomorphisms that
respect the ends. -/
theorem finrank_genusModule_of_homeomorph {W W' : BordismB M N} (ψ : W.carrier ≃ₜ W'.carrier)
    (hin : ∀ x, ψ (Colouring.inMap W x) = Colouring.inMap W' x)
    (hout : ∀ y, ψ (Colouring.outMap W y) = Colouring.outMap W' y)
    (c : ConnectedComponents W.carrier) :
    finrank ℤ (genusModule W' (ψ.connectedComponentsEquiv c)) = finrank ℤ (genusModule W c) :=
  finrank_kernelAt_of_homeomorph ψ (_root_.Equiv.refl _)
    (fun i α => degree_endCircles_of_homeomorph ψ hin hout i α)
    fun x => ψ.connectedComponentsEquiv.apply_eq_iff_eq (x := ConnectedComponents.mk x)

/-- The genus of a component of a bordism is invariant under homeomorphisms that respect the
ends. -/
theorem genus_homeomorph {W W' : BordismB M N} (ψ : W.carrier ≃ₜ W'.carrier)
    (hin : ∀ x, ψ (Colouring.inMap W x) = Colouring.inMap W' x)
    (hout : ∀ y, ψ (Colouring.outMap W y) = Colouring.outMap W' y)
    (c : ConnectedComponents W.carrier) :
    genus W' (ψ.connectedComponentsEquiv c) = genus W c := by
  rw [genus, genus, finrank_genusModule_of_homeomorph ψ hin hout c]

/-- A bordism equivalent to a bordism that behaves as a surface behaves as a surface. -/
theorem HasGenus.of_equiv {W W' : BordismB M N} (h : W.Equiv W') (hW : HasGenus W) :
    HasGenus W' := by
  obtain ⟨ψ, hin, hout⟩ := h.exists_homeomorph
  refine ⟨hW.isSurface.of_homeomorph ψ (_root_.Equiv.refl _) ψ.connectedComponentsEquiv
    (fun _ => rfl) (fun i α => degree_endCircles_of_homeomorph ψ hin hout i α) ?_ fun _ => rfl,
    fun c => ?_⟩
  · rintro (i | j)
    · exact congrArg ConnectedComponents.mk (hin _).symm
    · exact congrArg ConnectedComponents.mk (hout _).symm
  · obtain ⟨c, rfl⟩ := ψ.connectedComponentsEquiv.surjective c
    rw [finrank_genusModule_of_homeomorph ψ hin hout c]
    exact hW.even c

/-- The boundary circles of the reversed bordism are the boundary circles of the bordism, the
incoming and the outgoing ones exchanged. -/
theorem endCircles_reverse (W : BordismB M N)
    (i : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier) :
    endCircles W.reverse (_root_.Equiv.sumComm _ _ i) = endCircles W i := by
  rcases i with i | j <;> rfl

/-- The rank of the classes of a component of the reversed bordism. -/
theorem finrank_genusModule_reverse (W : BordismB M N) (c : ConnectedComponents W.carrier) :
    finrank ℤ (genusModule W.reverse c) = finrank ℤ (genusModule W c) :=
  finrank_kernelAt_of_homeomorph (Homeomorph.refl W.carrier) (_root_.Equiv.sumComm _ _)
    (c := endCircles W) (c' := endCircles W.reverse) (κ := ConnectedComponents.mk)
    (κ' := ConnectedComponents.mk)
    (fun i α => by
      rw [endCircles_reverse, pullbackEquiv_apply]
      exact congrArg _ (pullback_id α).symm)
    fun _ => Iff.rfl

/-- The genus of a component of the reversed bordism is its genus in the bordism. -/
theorem genus_reverse (W : BordismB M N) (c : ConnectedComponents W.carrier) :
    genus W.reverse c = genus W c := by
  unfold genus
  rw [finrank_genusModule_reverse]

/-- The reverse of a bordism that behaves as a surface behaves as a surface. -/
theorem HasGenus.reverse {W : BordismB M N} (hW : HasGenus W) : HasGenus W.reverse := by
  refine ⟨hW.isSurface.neg.of_homeomorph (Homeomorph.refl W.carrier) (_root_.Equiv.sumComm _ _)
    (_root_.Equiv.refl _) (fun _ => rfl) (fun i α => ?_) (fun i => ?_) fun i => ?_, fun c => ?_⟩
  · rw [endCircles_reverse, pullbackEquiv_apply]
    exact congrArg _ (pullback_id α).symm
  · rw [endCircles_reverse]
    rfl
  · rcases i with i | j
    · rfl
    · exact (neg_neg (1 : ℤ)).symm
  · exact (finrank_genusModule_reverse W c).symm ▸ hW.even c

/-! ### Disjoint unions -/

section Sum

variable {M' N' : ClosedOrientedManifold 1} (W : BordismB M N) (W' : BordismB M' N')

/-- The boundary circles of the two summands of a disjoint union of bordisms, as circles of the
disjoint union. -/
def sumEndCircles :
    (ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier) ⊕
      (ConnectedComponents M'.carrier ⊕ ConnectedComponents N'.carrier) →
        C(Circle, W.carrier ⊕ W'.carrier) :=
  Sum.elim
    (fun i => (⟨Sum.inl, continuous_inl⟩ : C(W.carrier, W.carrier ⊕ W'.carrier)).comp
      (endCircles W i))
    fun j => (⟨Sum.inr, continuous_inr⟩ : C(W'.carrier, W.carrier ⊕ W'.carrier)).comp
      (endCircles W' j)

/-- The bijection between the boundary circles of the two summands and the boundary circles of
a disjoint union of bordisms. -/
def sumEndEquiv (M N M' N' : ClosedOrientedManifold 1) :
    (ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier) ⊕
      (ConnectedComponents M'.carrier ⊕ ConnectedComponents N'.carrier) ≃
        ConnectedComponents (M.sum M').carrier ⊕ ConnectedComponents (N.sum N').carrier :=
  (_root_.Equiv.sumSumSumComm _ _ _ _).trans
    (_root_.Equiv.sumCongr (ConnectedComponents.equivSum M.carrier M'.carrier).symm
      (ConnectedComponents.equivSum N.carrier N'.carrier).symm)

/-- The components of a disjoint union of bordisms are the components of the summands. -/
def sumCompEquiv :
    ConnectedComponents W.carrier ⊕ ConnectedComponents W'.carrier ≃
      ConnectedComponents (W.sum W').carrier :=
  (ConnectedComponents.equivSum W.carrier W'.carrier).symm

/-- The disjoint union of the underlying spaces of two bordisms is the underlying space of their
disjoint union. -/
def sumHomeomorph : W.carrier ⊕ W'.carrier ≃ₜ (W.sum W').carrier :=
  Homeomorph.refl _

/-- The degree of a class along the image of a component of the first summand of a disjoint
union of closed oriented one-manifolds, for the chosen parametrisations. -/
theorem degree_comp_param_sum_inl (M M' : ClosedOrientedManifold 1)
    (a : ConnectedComponents M.carrier) {X : Type*} [TopologicalSpace X]
    (g : C((M.sum M').carrier, X)) (α : H1 X) :
    degree (g.comp ((M.sum M').param
      ((ConnectedComponents.equivSum M.carrier M'.carrier).symm (Sum.inl a)))) α =
      degree (g.comp ((⟨Sum.inl, continuous_inl⟩ : C(M.carrier, (M.sum M').carrier)).comp
        (M.param a))) α := by
  have h := (M.isParam_param a).inl M'
  have hc : ((ConnectedComponents.equivSum M.carrier M'.carrier).symm (Sum.inl a) :
      ConnectedComponents (M.sum M').carrier) =
        (ConnectedComponents.mk (Sum.inl (M.param a 1)) :
          ConnectedComponents (M.sum M').carrier) := by
    conv_lhs => rw [← M.mk_param a 1]
    rfl
  rw [hc]
  exact (h.degree_comp_eq g α).symm

/-- The degree of a class along the image of a component of the second summand of a disjoint
union of closed oriented one-manifolds, for the chosen parametrisations. -/
theorem degree_comp_param_sum_inr (M M' : ClosedOrientedManifold 1)
    (a : ConnectedComponents M'.carrier) {X : Type*} [TopologicalSpace X]
    (g : C((M.sum M').carrier, X)) (α : H1 X) :
    degree (g.comp ((M.sum M').param
      ((ConnectedComponents.equivSum M.carrier M'.carrier).symm (Sum.inr a)))) α =
      degree (g.comp ((⟨Sum.inr, continuous_inr⟩ : C(M'.carrier, (M.sum M').carrier)).comp
        (M'.param a))) α := by
  have h := (M'.isParam_param a).inr M
  have hc : ((ConnectedComponents.equivSum M.carrier M'.carrier).symm (Sum.inr a) :
      ConnectedComponents (M.sum M').carrier) =
        (ConnectedComponents.mk (Sum.inr (M'.param a 1)) :
          ConnectedComponents (M.sum M').carrier) := by
    conv_lhs => rw [← M'.mk_param a 1]
    rfl
  rw [hc]
  exact (h.degree_comp_eq g α).symm

/-- The degrees of a class of a disjoint union of bordisms along its boundary circles are its
degrees along the boundary circles of the summands. -/
theorem degree_endCircles_sum (i) (α : H1 (W.sum W').carrier) :
    degree (endCircles (W.sum W') (sumEndEquiv M N M' N' i)) α =
      degree (sumEndCircles W W' i) α := by
  rcases i with (a | b) | (a | b)
  · exact degree_comp_param_sum_inl M M' a (Colouring.inMap (W.sum W')) α
  · exact degree_comp_param_sum_inl N N' b (Colouring.outMap (W.sum W')) α
  · exact degree_comp_param_sum_inr M M' a (Colouring.inMap (W.sum W')) α
  · exact degree_comp_param_sum_inr N N' b (Colouring.outMap (W.sum W')) α

/-- The component of a boundary circle of a disjoint union of bordisms. -/
theorem mk_endCircles_sum (i) :
    ConnectedComponents.mk (endCircles (W.sum W') (sumEndEquiv M N M' N' i) 1) =
      sumCompEquiv W W'
        (Sum.map ConnectedComponents.mk ConnectedComponents.mk (sumEndCircles W W' i 1)) := by
  rcases i with (a | b) | (a | b)
  · refine (mk_endCircles_inl (W.sum W') _ 1).trans ?_
    conv_lhs => rw [← M.mk_param a 1]
    rfl
  · refine (mk_endCircles_inr (W.sum W') _ 1).trans ?_
    conv_lhs => rw [← N.mk_param b 1]
    rfl
  · refine (mk_endCircles_inl (W.sum W') _ 1).trans ?_
    conv_lhs => rw [← M'.mk_param a 1]
    rfl
  · refine (mk_endCircles_inr (W.sum W') _ 1).trans ?_
    conv_lhs => rw [← N'.mk_param b 1]
    rfl

/-- The rank of the classes of a component of a disjoint union of bordisms, read on the
disjoint union of the underlying spaces with the boundary circles of the summands. -/
theorem finrank_genusModule_sum
    (v : ConnectedComponents W.carrier ⊕ ConnectedComponents W'.carrier) :
    finrank ℤ (genusModule (W.sum W') (sumCompEquiv W W' v)) =
      finrank ℤ (kernelAt (Sum.map ConnectedComponents.mk ConnectedComponents.mk)
        (sumEndCircles W W') v) := by
  refine finrank_kernelAt_of_homeomorph (sumHomeomorph W W') (sumEndEquiv M N M' N')
    (fun i α => ?_) fun x => ?_
  · rw [pullbackEquiv_apply]
    exact (degree_endCircles_sum W W' i α).trans (congrArg _ (pullback_id α).symm)
  · rw [← (sumCompEquiv W W').apply_eq_iff_eq]
    rcases x with x | x <;> exact Iff.rfl

/-- The genus of a component of the first summand of a disjoint union of bordisms. -/
theorem genus_sum_inl (x : W.carrier) :
    genus (W.sum W') (ConnectedComponents.mk (Sum.inl x)) = genus W (ConnectedComponents.mk x) := by
  unfold genus
  refine congrArg (· / 2) ?_
  exact (finrank_genusModule_sum W W' (Sum.inl (ConnectedComponents.mk x))).trans
    (finrank_kernelAt_sum_inl _ _ _ _ _)

/-- The genus of a component of the second summand of a disjoint union of bordisms. -/
theorem genus_sum_inr (x : W'.carrier) :
    genus (W.sum W') (ConnectedComponents.mk (Sum.inr x)) =
      genus W' (ConnectedComponents.mk x) := by
  unfold genus
  refine congrArg (· / 2) ?_
  exact (finrank_genusModule_sum W W' (Sum.inr (ConnectedComponents.mk x))).trans
    (finrank_kernelAt_sum_inr _ _ _ _ _)

variable {W W'}

/-- The disjoint union of two bordisms that behave as surfaces behaves as a surface. -/
theorem HasGenus.sum (hW : HasGenus W) (hW' : HasGenus W') : HasGenus (W.sum W') := by
  refine ⟨(hW.isSurface.sum hW'.isSurface).of_homeomorph (sumHomeomorph W W')
    (sumEndEquiv M N M' N') (sumCompEquiv W W') (fun x => ?_) (fun i α => ?_)
    (fun i => mk_endCircles_sum W W' i) (fun i => ?_), fun c => ?_⟩
  · rcases x with x | x <;> rfl
  · rw [pullbackEquiv_apply]
    exact (degree_endCircles_sum W W' i α).trans (congrArg _ (pullback_id α).symm)
  · rcases i with (a | b) | (a | b) <;> rfl
  · obtain ⟨v, rfl⟩ := (sumCompEquiv W W').surjective c
    rw [finrank_genusModule_sum]
    rcases v with v | v
    · rw [sumEndCircles, finrank_kernelAt_sum_inl]
      exact hW.even v
    · rw [sumEndCircles, finrank_kernelAt_sum_inr]
      exact hW'.even v

end Sum

end BordismB

namespace BordismB

open Bruschlinsky ClosedOrientedManifold

variable {M N : ClosedOrientedManifold 1}

/-! ### The disc and the pair of pants -/

/-- When no non-zero class has degree zero along all the boundary circles of a bordism, no
component carries such a class. -/
theorem genusModule_eq_bot (W : BordismB M N) (h : kernel (endCircles W) = ⊥)
    (c : ConnectedComponents W.carrier) : genusModule W c = ⊥ := by
  rw [genusModule, kernelAt, h, bot_inf_eq]

/-- The standard embedding of the disc is the inclusion on its boundary circle. -/
theorem IsStandardDisc.apply_outMap {W : BordismB (ClosedOrientedManifold.empty 1) circle}
    {ι : W.carrier → ℂ} (h : IsStandardDisc W ι) (z : Circle) :
    ι (Colouring.outMap W z) = z := by
  have h1 := h.2.2 ((halfLineMk 0, z) : EuclideanHalfSpace 1 × circle.carrier)
  refine h1.trans ?_
  simp [halfLineMk]

/-- The disc has no non-zero class of maps to the circle. -/
theorem eq_zero_of_disc (α : H1 disc.carrier) : α = 0 := by
  obtain ⟨ι, hι⟩ := disc_spec
  exact eq_zero_of_range_eq_closedBall ⟨ι, hι.1.continuous⟩ hι.1.1 hι.2.1 α

/-- The disc behaves as a surface: its only boundary circle carries no degree. -/
theorem hasGenus_disc : HasGenus disc := by
  have hk : kernel (endCircles disc) = ⊥ :=
    eq_bot_iff.2 fun α _ => (Submodule.mem_bot ℤ).2 (eq_zero_of_disc α)
  have hcirc := connectedSpace_circle
  have hidx : ∀ i : ConnectedComponents (ClosedOrientedManifold.empty 1).carrier ⊕
      ConnectedComponents circle.carrier, i = Sum.inr (ConnectedComponents.mk (1 : Circle)) := by
    rintro (i | j)
    · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe i
      exact isEmptyElim x
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  refine ⟨⟨isComponentMap_mk, fun d => ⟨?_, fun h => ⟨0, fun i => ?_⟩⟩, ?_⟩, fun c => ?_⟩
  · rintro ⟨α, hα⟩ v
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← hα i, eq_zero_of_disc α, map_zero, mul_zero]
  · have h2 := h (ConnectedComponents.mk (endCircles disc i 1))
    have h4 : ∑ j with ConnectedComponents.mk (endCircles disc j 1) =
        ConnectedComponents.mk (endCircles disc i 1),
        endSign (ClosedOrientedManifold.empty 1) circle j * d j =
        endSign (ClosedOrientedManifold.empty 1) circle i * d i :=
      Finset.sum_eq_single i (fun b _ hb => absurd ((hidx b).trans (hidx i).symm) hb)
        fun hi => (hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩)).elim
    have h3 : endSign (ClosedOrientedManifold.empty 1) circle i = -1 := by
      rw [hidx i]
      rfl
    rw [h4, h3] at h2
    rw [map_zero]
    linarith
  · rw [hk]
    infer_instance
  · rw [genusModule_eq_bot disc hk c, finrank_bot]
    exact ⟨0, rfl⟩

/-- The components of the disc have genus zero. -/
theorem genus_disc (c : ConnectedComponents disc.carrier) : genus disc c = 0 := by
  have hk : kernel (endCircles disc) = ⊥ :=
    eq_bot_iff.2 fun α _ => (Submodule.mem_bot ℤ).2 (eq_zero_of_disc α)
  rw [genus, genusModule_eq_bot disc hk c, finrank_bot]

/-- The standard embedding of the pair of pants on its first incoming circle. -/
theorem IsStandardPants.apply_inMap_inl {W : BordismB (circle.sum circle) circle}
    {ι : W.carrier → ℂ} (h : IsStandardPants W ι) (z : Circle) :
    ι (Colouring.inMap W (Sum.inl z)) = -1 / 4 + (z : ℂ) / 12 := by
  have h1 := h.2.2.1 ((halfLineMk 0, z) : EuclideanHalfSpace 1 × Circle)
  refine h1.trans ?_
  simp [halfLineMk]
  ring

/-- The standard embedding of the pair of pants on its second incoming circle. -/
theorem IsStandardPants.apply_inMap_inr {W : BordismB (circle.sum circle) circle}
    {ι : W.carrier → ℂ} (h : IsStandardPants W ι) (z : Circle) :
    ι (Colouring.inMap W (Sum.inr z)) = 1 / 4 + (z : ℂ) / 12 := by
  have h1 := h.2.2.2.1 ((halfLineMk 0, z) : EuclideanHalfSpace 1 × Circle)
  refine h1.trans ?_
  simp [halfLineMk]
  ring

/-- The standard embedding of the pair of pants is the inclusion on its outgoing circle. -/
theorem IsStandardPants.apply_outMap {W : BordismB (circle.sum circle) circle}
    {ι : W.carrier → ℂ} (h : IsStandardPants W ι) (z : Circle) :
    ι (Colouring.outMap W z) = z := by
  have h1 := h.2.2.2.2 ((halfLineMk 0, z) : EuclideanHalfSpace 1 × circle.carrier)
  refine h1.trans ?_
  simp [halfLineMk]

/-- The degrees of a class of the pair of pants along its three boundary circles are its
degrees along the images of the circle under the two incoming and the outgoing inclusions. -/
theorem degree_endCircles_pants (α : H1 pants.carrier) :
    degree (endCircles pants (Sum.inl (ConnectedComponents.mk (Sum.inl (1 : Circle))))) α =
        degree ((Colouring.inMap pants).comp
          ((⟨Sum.inl, continuous_inl⟩ : C(circle.carrier, circle.carrier ⊕ circle.carrier)).comp
            (ContinuousMap.id Circle))) α ∧
      degree (endCircles pants (Sum.inl (ConnectedComponents.mk (Sum.inr (1 : Circle))))) α =
        degree ((Colouring.inMap pants).comp
          ((⟨Sum.inr, continuous_inr⟩ : C(circle.carrier, circle.carrier ⊕ circle.carrier)).comp
            (ContinuousMap.id Circle))) α ∧
      degree (endCircles pants (Sum.inr (ConnectedComponents.mk (1 : Circle)))) α =
        degree ((Colouring.outMap pants).comp (ContinuousMap.id Circle)) α :=
  ⟨((isParam_circle.inl circle).degree_comp_eq (Colouring.inMap pants) α).symm,
    ((isParam_circle.inr circle).degree_comp_eq (Colouring.inMap pants) α).symm,
    (isParam_circle.degree_comp_eq (Colouring.outMap pants) α).symm⟩

/-- A class of the pair of pants with degree zero along its boundary circles is zero. -/
theorem kernel_endCircles_pants : kernel (endCircles pants) = ⊥ := by
  obtain ⟨ι, hι⟩ := pants_spec
  refine eq_bot_iff.2 fun α hα => (Submodule.mem_bot ℤ).2 ?_
  have hd := degree_endCircles_pants α
  rw [mem_kernel] at hα
  exact eq_zero_of_degree_pants ⟨ι, hι.1.continuous⟩ hι.1.1 hι.2.1 _ _
    (fun z => hι.apply_inMap_inl z) (fun z => hι.apply_inMap_inr z) α
    (hd.1 ▸ hα _) (hd.2.1 ▸ hα _)

/-- The pair of pants behaves as a surface: the degrees of its classes along the two incoming
circles add up to the degree along the outgoing circle, and nothing else is required. -/
theorem hasGenus_pants : HasGenus pants := by
  obtain ⟨ι, hι⟩ := pants_spec
  have hk := kernel_endCircles_pants
  have hcirc := connectedSpace_circle
  have hconn := connectedSpace_pants
  -- the three boundary circles
  obtain ⟨i₁, hi₁⟩ : ∃ i : ConnectedComponents (circle.sum circle).carrier ⊕
      ConnectedComponents circle.carrier,
      i = Sum.inl (ConnectedComponents.mk (Sum.inl (1 : Circle))) := ⟨_, rfl⟩
  obtain ⟨i₂, hi₂⟩ : ∃ i : ConnectedComponents (circle.sum circle).carrier ⊕
      ConnectedComponents circle.carrier,
      i = Sum.inl (ConnectedComponents.mk (Sum.inr (1 : Circle))) := ⟨_, rfl⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i : ConnectedComponents (circle.sum circle).carrier ⊕
      ConnectedComponents circle.carrier,
      i = Sum.inr (ConnectedComponents.mk (1 : Circle)) := ⟨_, rfl⟩
  have h12 : i₁ ≠ i₂ := by
    rw [hi₁, hi₂]
    exact fun h => Sum.inl_ne_inr
      (congrArg (ConnectedComponents.equivSum circle.carrier circle.carrier) (Sum.inl_injective h))
  have h10 : i₁ ≠ i₀ := by
    rw [hi₁, hi₀]
    exact Sum.inl_ne_inr
  have h20 : i₂ ≠ i₀ := by
    rw [hi₂, hi₀]
    exact Sum.inl_ne_inr
  have hidx : ∀ i, i = i₁ ∨ i = i₂ ∨ i = i₀ := by
    rw [hi₁, hi₂, hi₀]
    rintro (a | b)
    · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
      rcases x with z | z
      · exact Or.inl (congrArg Sum.inl
          ((ConnectedComponents.equivSum circle.carrier circle.carrier).injective
            (congrArg Sum.inl (Subsingleton.elim _ _))))
      · exact Or.inr (Or.inl (congrArg Sum.inl
          ((ConnectedComponents.equivSum circle.carrier circle.carrier).injective
            (congrArg Sum.inr (Subsingleton.elim _ _)))))
    · exact Or.inr (Or.inr (congrArg Sum.inr (Subsingleton.elim _ _)))
  have hs₁ : endSign (circle.sum circle) circle i₁ = 1 := by
    rw [hi₁]
    rfl
  have hs₂ : endSign (circle.sum circle) circle i₂ = 1 := by
    rw [hi₂]
    rfl
  have hs₀ : endSign (circle.sum circle) circle i₀ = -1 := by
    rw [hi₀]
    rfl
  -- the signed sum over the boundary circles of the only component
  have hsum : ∀ (d : ConnectedComponents (circle.sum circle).carrier ⊕
      ConnectedComponents circle.carrier → ℤ) (v : ConnectedComponents pants.carrier),
      ∑ i with ConnectedComponents.mk (endCircles pants i 1) = v,
        endSign (circle.sum circle) circle i * d i = d i₁ + d i₂ - d i₀ := by
    intro d v
    have huniv : (Finset.univ : Finset (ConnectedComponents (circle.sum circle).carrier ⊕
        ConnectedComponents circle.carrier)) = {i₁, i₂, i₀} := by
      refine (Finset.eq_univ_of_forall fun i => ?_).symm
      rcases hidx i with rfl | rfl | rfl <;> simp
    rw [Finset.filter_true_of_mem fun i _ => Subsingleton.elim _ _, huniv,
      Finset.sum_insert (by simp [h12, h10]), Finset.sum_insert (by simp [h20]),
      Finset.sum_singleton, hs₁, hs₂, hs₀]
    ring
  -- the degrees along the three circles
  have hd : ∀ α : H1 pants.carrier,
      degree (endCircles pants i₁) α = degree ((Colouring.inMap pants).comp
        ((⟨Sum.inl, continuous_inl⟩ : C(circle.carrier, circle.carrier ⊕ circle.carrier)).comp
          (ContinuousMap.id Circle))) α ∧
      degree (endCircles pants i₂) α = degree ((Colouring.inMap pants).comp
        ((⟨Sum.inr, continuous_inr⟩ : C(circle.carrier, circle.carrier ⊕ circle.carrier)).comp
          (ContinuousMap.id Circle))) α ∧
      degree (endCircles pants i₀) α =
        degree ((Colouring.outMap pants).comp (ContinuousMap.id Circle)) α := by
    rw [hi₁, hi₂, hi₀]
    exact degree_endCircles_pants
  have key := fun d₁ d₂ d₀ : ℤ => exists_degree_pants_iff ⟨ι, hι.1.continuous⟩ hι.1.1 hι.2.1
    ((Colouring.inMap pants).comp
      ((⟨Sum.inl, continuous_inl⟩ : C(circle.carrier, circle.carrier ⊕ circle.carrier)).comp
        (ContinuousMap.id Circle)))
    ((Colouring.inMap pants).comp
      ((⟨Sum.inr, continuous_inr⟩ : C(circle.carrier, circle.carrier ⊕ circle.carrier)).comp
        (ContinuousMap.id Circle)))
    ((Colouring.outMap pants).comp (ContinuousMap.id Circle))
    (fun z => hι.apply_inMap_inl z) (fun z => hι.apply_inMap_inr z)
    (fun z => hι.apply_outMap z) d₁ d₂ d₀
  refine ⟨⟨isComponentMap_mk, fun d => ⟨?_, fun h => ?_⟩, ?_⟩, fun c => ?_⟩
  · rintro ⟨α, hα⟩ v
    rw [hsum d v, sub_eq_zero]
    exact (key _ _ _).1 ⟨α, (hd α).1 ▸ hα i₁, (hd α).2.1 ▸ hα i₂, (hd α).2.2 ▸ hα i₀⟩
  · have h2 := h (ConnectedComponents.mk (endCircles pants i₀ 1))
    rw [hsum d _, sub_eq_zero] at h2
    obtain ⟨α, h1, h2', h0⟩ := (key _ _ _).2 h2
    refine ⟨α, fun i => ?_⟩
    rcases hidx i with rfl | rfl | rfl
    · exact (hd α).1.trans h1
    · exact (hd α).2.1.trans h2'
    · exact (hd α).2.2.trans h0
  · rw [hk]
    infer_instance
  · rw [genusModule_eq_bot pants hk c, finrank_bot]
    exact ⟨0, rfl⟩

/-- The pair of pants has genus zero. -/
theorem genus_pants (c : ConnectedComponents pants.carrier) : genus pants c = 0 := by
  rw [genus, genusModule_eq_bot pants kernel_endCircles_pants c, finrank_bot]

/-! ### Mapping cylinders -/

section OfDiffeo

variable (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f)

/-- The degree of a class of a mapping cylinder along an outgoing boundary circle is the degree
of its restriction to the incoming end along the corresponding circle of the incoming end. -/
theorem degree_endCircles_ofDiffeo_inr (i : ConnectedComponents M.carrier)
    (α : H1 (ofDiffeo f hf).carrier) :
    degree (endCircles (ofDiffeo f hf) (Sum.inr (f.toHomeomorph.connectedComponentsEquiv i))) α =
      degree (M.param i) (pullback (Colouring.inMap (ofDiffeo f hf)) α) := by
  set j := f.toHomeomorph.connectedComponentsEquiv i with hj
  -- the outgoing end, read on `M`
  let s₁ : C(M.carrier, (ofDiffeo f hf).carrier) :=
    (Colouring.outMap (ofDiffeo f hf)).comp ⟨f, f.continuous⟩
  -- the circle `f⁻¹ ∘ param j` parametrises the component `i` of `M`
  have hp := (N.isParam_param j).comp_diffeomorph f.symm (preserves_symm f hf)
  have hi : ConnectedComponents.mk (f.symm (N.param j 1)) = i := by
    apply f.toHomeomorph.connectedComponentsEquiv.injective
    rw [← hj, Homeomorph.connectedComponentsEquiv_mk]
    show ConnectedComponents.mk (f (f.symm (N.param j 1))) = j
    rw [f.apply_symm_apply, N.mk_param]
  rw [hi] at hp
  have h1 : endCircles (ofDiffeo f hf) (Sum.inr j) =
      s₁.comp ((⟨f.symm, f.symm.continuous⟩ : C(N.carrier, M.carrier)).comp (N.param j)) := by
    refine ContinuousMap.ext fun z => ?_
    show Colouring.outMap (ofDiffeo f hf) (N.param j z) =
      Colouring.outMap (ofDiffeo f hf) (f (f.symm (N.param j z)))
    rw [f.apply_symm_apply]
  rw [h1, hp.degree_comp_eq s₁ α, ← degree_pullback]
  congr 1
  -- the two ends of the cylinder are homotopic
  have hout : ∀ x, cylinderDiffeomorph M (Colouring.outMap (ofDiffeo f hf) (f x)) =
      (⟨1, by simp⟩, x) := fun x => by
    have h2 := cylinderDiffeomorph_ofDiffeo_outCollar_zero f hf (f x)
    rwa [f.symm_apply_apply] at h2
  have hin : ∀ x, cylinderDiffeomorph M (Colouring.inMap (ofDiffeo f hf) x) =
      (⟨0, by simp⟩, x) := fun x => cylinderDiffeomorph_inCollar_zero x
  refine pullback_eq_of_homotopic ⟨⟨⟨fun p => (cylinderDiffeomorph M).symm
    (unitInterval.symm p.1, p.2), ?_⟩, fun x => ?_, fun x => ?_⟩⟩ α
  · exact (cylinderDiffeomorph M).symm.continuous.comp (by fun_prop)
  · show (cylinderDiffeomorph M).symm (unitInterval.symm 0, x) = s₁ x
    rw [← (cylinderDiffeomorph M).symm_apply_apply (s₁ x)]
    refine congrArg _ ?_
    rw [show cylinderDiffeomorph M (s₁ x) = (⟨1, by simp⟩, x) from hout x, unitInterval.symm_zero]
    rfl
  · show (cylinderDiffeomorph M).symm (unitInterval.symm 1, x) =
      Colouring.inMap (ofDiffeo f hf) x
    rw [← (cylinderDiffeomorph M).symm_apply_apply (Colouring.inMap (ofDiffeo f hf) x)]
    refine congrArg _ ?_
    rw [hin x, unitInterval.symm_one]
    rfl

/-- The mapping cylinder of an orientation-preserving diffeomorphism behaves as a surface, and
it has no non-zero class with degree zero along the boundary circles. -/
theorem isSurface_ofDiffeo :
    IsSurface (ConnectedComponents.mk : (ofDiffeo f hf).carrier → _) (endCircles (ofDiffeo f hf))
      (endSign M N) ∧ kernel (endCircles (ofDiffeo f hf)) = ⊥ := by
  have hb : Bijective (pullback (Colouring.inMap (ofDiffeo f hf))) :=
    bijective_pullback_of_homeomorph_prod (cylinderDiffeomorph M).toHomeomorph
      (Colouring.inMap (ofDiffeo f hf)) 0 fun x => cylinderDiffeomorph_inCollar_zero x
  exact isSurface_of_bijective_pullback M.param M.bijective_param
    (Colouring.inMap (ofDiffeo f hf)) hb isComponentMap_mk
    (fun i => (Colouring.inMap (ofDiffeo f hf)).comp (M.param i))
    (fun j => (Colouring.outMap (ofDiffeo f hf)).comp (N.param j))
    f.toHomeomorph.connectedComponentsEquiv
    (fun i α => (degree_pullback _ _ α).symm)
    (fun i α => degree_endCircles_ofDiffeo_inr f hf i α)
    (fun i => by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe i
      exact (mk_endCircles_inr (ofDiffeo f hf) _ 1).trans
        ((compOut_ofDiffeo f hf x).trans (mk_endCircles_inl (ofDiffeo f hf) _ 1).symm))
    (fun i i' h => (bijective_compIn_ofDiffeo f hf).1
      ((mk_endCircles_inl (ofDiffeo f hf) i 1).symm.trans
        (h.trans (mk_endCircles_inl (ofDiffeo f hf) i' 1))))

/-- A mapping cylinder has no non-zero class on a component with degree zero along the
boundary circles. -/
theorem genusModule_ofDiffeo (c : ConnectedComponents (ofDiffeo f hf).carrier) :
    genusModule (ofDiffeo f hf) c = ⊥ :=
  genusModule_eq_bot _ (isSurface_ofDiffeo f hf).2 c

/-- The mapping cylinder of an orientation-preserving diffeomorphism behaves as a surface. -/
theorem hasGenus_ofDiffeo : HasGenus (ofDiffeo f hf) :=
  ⟨(isSurface_ofDiffeo f hf).1, fun c => by
    rw [genusModule_ofDiffeo, finrank_bot]
    exact Even.zero⟩

/-- The components of a mapping cylinder have genus zero. -/
theorem genus_ofDiffeo (c : ConnectedComponents (ofDiffeo f hf).carrier) :
    genus (ofDiffeo f hf) c = 0 := by
  rw [genus, genusModule_ofDiffeo, finrank_bot]

end OfDiffeo

/-! ### All bordisms -/

/-- Every bordism generated by the mapping cylinders, the disc, the cap, the pair of pants and
the reversed pair of pants under equivalence, gluing and disjoint union behaves as a surface. -/
theorem HasGenus.of_generated {W : BordismB M N} (hW : Generated W) : HasGenus W := by
  induction hW with
  | equiv h _ ih => exact ih.of_equiv h
  | glue h _ _ ih₁ ih₂ => exact ih₁.glue h ih₂
  | sum _ _ ih ih' => exact ih.sum ih'
  | ofDiffeo f hf => exact hasGenus_ofDiffeo f hf
  | disc => exact hasGenus_disc
  | cap => exact hasGenus_disc.reverse
  | pants => exact hasGenus_pants
  | copants => exact hasGenus_pants.reverse

/-- Every two-dimensional bordism behaves as a compact oriented surface with respect to maps to
the circle. -/
theorem hasGenus (W : BordismB M N) : HasGenus W :=
  HasGenus.of_generated (generated W)

/-- **The genus of the components of two-dimensional bordisms.**  The genus defined through
the classes of maps to the circle satisfies the laws used by the state sum construction:
invariance under homeomorphisms that respect the ends, the formula for a gluing, disjoint
unions, reversal, and the value zero on mapping cylinders, the disc and the pair of pants. -/
def genusData : GenusData where
  genus := genus
  genus_homeomorph := fun ψ hin hout c => genus_homeomorph ψ hin hout c
  genus_glue := fun h c => genus_glue h (hasGenus _) (hasGenus _) c
  genus_sum_inl := genus_sum_inl
  genus_sum_inr := genus_sum_inr
  genus_ofDiffeo := genus_ofDiffeo
  genus_disc := genus_disc
  genus_pants := genus_pants
  genus_reverse := genus_reverse

/-- A genus of the components of two-dimensional bordisms with the laws used by the state sum
construction exists. -/
theorem nonempty_genusData : Nonempty GenusData :=
  ⟨genusData⟩

end BordismB
