/-
Cancellation of a matched family in the realisation of a restriction of a spatial refinement.
-/
import Canon.Lemmas.Burnside.CubeEdgeClosed
import Canon.Lemmas.Burnside.RealizationContractible
import Canon.Lemmas.Burnside.RestrictCofibre
import Canon.Lemmas.Topology.CollapseStable

/-!
# Cancellation of a matched family

Let `F` be a diagram in the Burnside category of the shape of the cube `2^n`, let `P` be a
convex family of subsets of the sets of `F`, and let `Q ≤ P` be a family that the
correspondences of the edges do not lead out of inside `P`, forwards or backwards, and that is
matched in a direction `i`: along every edge in direction `i`, the elements of the
correspondence between elements of `Q` give a bijection between the elements of `Q` at the two
ends. Then, for a spatial refinement `R` of `F`, the realisations of the restrictions of `R` to
`P` and to `P ∖ Q` are stably homotopy equivalent: the restriction to `Q` is a subdiagram or a
quotient diagram of the restriction to `P`, with the restriction to `P ∖ Q` as quotient or as
subdiagram, and its realisation is contractible.

## Main results

* `Burnside.Correspondence.bijective_restrict_source`,
  `Burnside.Correspondence.bijective_restrict_target`: the source and target maps of a
  restricted correspondence are bijective when the correspondence matches the two subsets.
* `Burnside.SpatialRefinement.restrict_realization_stablyEquivalent_diff`: the cancellation of
  a matched family.
-/

universe u

open CategoryTheory HomotopyCoherentDiagram BoxMap Set Topology Function

namespace Burnside

namespace Correspondence

variable {X Y : FiniteSet.{u}} (A : Correspondence X Y) (P : Set X.carrier) (Q : Set Y.carrier)

/-- If every element of `P` is the source of exactly one element of a correspondence with
target in `Q`, the source map of the restriction of the correspondence to `P` and `Q` is
bijective. -/
theorem bijective_restrict_source
    (h : ∀ x ∈ P, ∃! t : A.carrier, A.source t = x ∧ A.target t ∈ Q) :
    Bijective (A.restrict P Q).source := by
  constructor
  · intro a b hab
    have hx : A.source b.1 = A.source a.1 := (congrArg Subtype.val hab).symm
    exact Subtype.ext ((h _ a.2.1).unique ⟨rfl, a.2.2⟩ ⟨hx, b.2.2⟩)
  · intro x
    obtain ⟨t, ⟨ht, ht'⟩, -⟩ := h x.1 x.2
    exact ⟨⟨t, ⟨ht ▸ x.2, ht'⟩⟩, Subtype.ext ht⟩

/-- If every element of `Q` is the target of exactly one element of a correspondence with
source in `P`, the target map of the restriction of the correspondence to `P` and `Q` is
bijective. -/
theorem bijective_restrict_target
    (h : ∀ y ∈ Q, ∃! t : A.carrier, A.target t = y ∧ A.source t ∈ P) :
    Bijective (A.restrict P Q).target := by
  constructor
  · intro a b hab
    have hy : A.target b.1 = A.target a.1 := (congrArg Subtype.val hab).symm
    exact Subtype.ext ((h _ a.2.2).unique ⟨rfl, a.2.1⟩ ⟨hy, b.2.1⟩)
  · intro y
    obtain ⟨t, ⟨ht, ht'⟩, -⟩ := h y.1 y.2
    exact ⟨⟨t, ⟨ht', ht ▸ y.2⟩⟩, Subtype.ext ht⟩

end Correspondence

namespace SpatialRefinement

variable {n k : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}
  (R : SpatialRefinement F k) {P Q : ∀ v : Cube n, Set (F.obj ⟨v⟩).carrier}

/-- **Cancellation of a matched family.** Let `P` be a convex family of subsets of the sets of
a diagram `F` in the Burnside category of the shape of the cube `2^n`, and `Q ≤ P` a family
that the correspondences of the edges do not lead out of inside `P`, forwards or backwards, and
such that along every edge in a direction `i` the elements of the correspondence between
elements of `Q` match the elements of `Q` at the two ends bijectively.  Then the realisations
of the restrictions of a spatial refinement of `F` to `P` and to `P ∖ Q` are stably homotopy
equivalent. -/
theorem restrict_realization_stablyEquivalent_diff
    (hP : IsConvexFamily F P) (hQP : ∀ v, Q v ⊆ P v)
    (hclosed :
      (∀ (s : Fin n → Bool) (c : Fin n), s c = false →
        ∀ (f : (⟨⟨update s c true⟩⟩ : LocallyDiscrete (Cube n)) ⟶ ⟨⟨s⟩⟩) (t : (F.map f).carrier),
          (F.map f).source t ∈ Q ⟨update s c true⟩ → (F.map f).target t ∈ P ⟨s⟩ →
            (F.map f).target t ∈ Q ⟨s⟩) ∨
      (∀ (s : Fin n → Bool) (c : Fin n), s c = false →
        ∀ (f : (⟨⟨update s c true⟩⟩ : LocallyDiscrete (Cube n)) ⟶ ⟨⟨s⟩⟩) (t : (F.map f).carrier),
          (F.map f).target t ∈ Q ⟨s⟩ → (F.map f).source t ∈ P ⟨update s c true⟩ →
            (F.map f).source t ∈ Q ⟨update s c true⟩))
    (i : Fin n)
    (hbij : ∀ (s : Fin n → Bool), s i = false →
      ∀ (f : (⟨⟨update s i true⟩⟩ : LocallyDiscrete (Cube n)) ⟶ ⟨⟨s⟩⟩),
        (∀ x ∈ Q ⟨update s i true⟩,
          ∃! t : (F.map f).carrier, (F.map f).source t = x ∧ (F.map f).target t ∈ Q ⟨s⟩) ∧
        (∀ y ∈ Q ⟨s⟩,
          ∃! t : (F.map f).carrier, (F.map f).target t = y ∧
            (F.map f).source t ∈ Q ⟨update s i true⟩))
    (hPQ : IsConvexFamily F fun v => P v \ Q v) :
    (R.restrict hP).realization.StablyEquivalent (R.restrict hPQ).realization := by
  have hconv : ∀ {u v w : Cube n} (f : u ⟶ v) (g : v ⟶ w)
      (p : (F.map f.toLoc ≫ F.map g.toLoc).carrier), (F.map f.toLoc).source p.1.2 ∈ P u →
      (F.map g.toLoc).target p.1.1 ∈ P w → (F.map f.toLoc).target p.1.2 ∈ P v :=
    fun f g p hs ht => hP f g p.1.2 p.1.1 p.2 hs ht
  -- the contraction of the realisation of the restriction to the matched family
  have hK : ∀ hQ : IsConvexFamily F Q,
      ∃ K : C(unitInterval × (R.restrict hQ).realization.space.right,
          (R.restrict hQ).realization.space.right),
        (∀ z, K (0, z) = z) ∧ (∀ z, K (1, z) = (R.restrict hQ).realization.space.pt) ∧
          ∀ u, K (u, (R.restrict hQ).realization.space.pt) =
            (R.restrict hQ).realization.space.pt := fun hQ =>
    (R.restrict hQ).exists_contraction_realization_of_bijective i fun s hs f =>
      ⟨Correspondence.bijective_restrict_source _ _ _ (hbij s hs f).1,
        Correspondence.bijective_restrict_target _ _ _ (hbij s hs f).2⟩
  rcases hclosed with hedge | hedge
  · -- `Q` is closed forwards in `P`: a subdiagram, with quotient the restriction to `P ∖ Q`
    have hfwd : ∀ ⦃x y : Cube n⦄ (f : x ⟶ y) (a : (F.map f.toLoc).carrier),
        (F.map f.toLoc).source a ∈ Q x → (F.map f.toLoc).target a ∈ P y →
        (F.map f.toLoc).target a ∈ Q y :=
      fun _ _ f a hs ht => Cube.target_mem_of_edges hQP hconv hedge f a hs ht
    have hQ : IsConvexFamily F Q := fun x y z f g a b hab hs ht =>
      hfwd f a hs (hP f g a b hab (hQP x hs) (hQP z ht))
    have hseq := R.isCofibreSequence_restrictStrictMap hQ hP hPQ hQP (fun _ => rfl)
      (fun x _ _ _ hs _ _ => hQP x hs) (fun _ _ f a hs _ ht => hfwd f a hs ht)
      (fun _ _ f a hs _ ht => ⟨hs, fun hsQ => ht.2 (hfwd f a hsQ ht.1)⟩)
      (fun _ _ _ _ _ _ ht => ht.1)
    obtain ⟨K, hK0, hK1, hKb⟩ := hK hQ
    exact FormalSuspension.stablyEquivalent_collapse_of_contraction _ hseq.isEmbedding
      hseq.map_pt hseq.cofibred _ hseq.isCollapse hseq.collapse_pt K hK0 hK1 hKb (-(k : ℤ))
  · -- `Q` is closed backwards in `P`: a quotient diagram, of the subdiagram on `P ∖ Q`
    have hbwd : ∀ ⦃x y : Cube n⦄ (f : x ⟶ y) (a : (F.map f.toLoc).carrier),
        (F.map f.toLoc).target a ∈ Q y → (F.map f.toLoc).source a ∈ P x →
        (F.map f.toLoc).source a ∈ Q x :=
      fun _ _ f a ht hs => Cube.source_mem_of_edges hQP hconv hedge f a ht hs
    have hQ : IsConvexFamily F Q := fun x y z f g a b hab hs ht =>
      hab ▸ hbwd g b ht (hab ▸ hP f g a b hab (hQP x hs) (hQP z ht))
    have hseq := R.isCofibreSequence_restrictStrictMap hPQ hP hQ (fun _ => sdiff_subset)
      (fun v => (sdiff_sdiff_eq_self (hQP v)).symm)
      (fun _ _ _ _ hs _ _ => hs.1)
      (fun _ _ f a hs _ ht => ⟨ht, fun htQ => hs.2 (hbwd f a htQ hs.1)⟩)
      (fun _ _ f a hs _ ht => hbwd f a ht hs) (fun _ y _ _ _ _ ht => hQP y ht)
    obtain ⟨L, hL0, hL1, hLb⟩ := hK hQ
    exact (FormalSuspension.stablyEquivalent_of_collapse_contraction _ hseq.isEmbedding
      hseq.map_pt hseq.cofibred _ hseq.isCollapse hseq.collapse_pt L hL0 hL1 hLb
      (-(k : ℤ))).symm

end SpatialRefinement

end Burnside
