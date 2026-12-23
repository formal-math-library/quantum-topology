import Canon.Bordism.DisjointUnion
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.InverseDiffeomorph

/-!
# Closed oriented manifolds are disjoint unions of connected ones

A closed oriented manifold has finitely many connected components, each of which is open and
closed, hence again a closed oriented manifold; and the manifold is the disjoint union of its
components.  This file states this as an induction principle: a property of closed oriented
manifolds of dimension `m` which is invariant under orientation-preserving diffeomorphisms, holds
for the empty manifold, and passes from `N` to `C ⊔ N` for connected `C`, holds for all closed
oriented manifolds of dimension `m`.

## Main definitions and results

* `BordismB.ClosedOrientedManifold.restrictOpens`: an open and closed subset of a closed oriented
  manifold, as a closed oriented manifold.
* `BordismB.ClosedOrientedManifold.exists_diffeomorph_sum_restrictOpens`: a closed oriented
  manifold is the disjoint union of two complementary open and closed subsets.
* `BordismB.ClosedOrientedManifold.induction_on_components`: the induction principle.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismB

namespace ClosedOrientedManifold

/-- In an open and closed subset `V` of a topological space, two points which lie in the same
connected component of the space lie in the same connected component of `V`. -/
theorem mem_connectedComponent_subtype {X : Type*} [TopologicalSpace X] {V : Set X}
    (hV : IsClopen V) {a b : X} (ha : a ∈ V) (hb : b ∈ V) (hab : b ∈ connectedComponent a) :
    (⟨b, hb⟩ : V) ∈ connectedComponent (⟨a, ha⟩ : V) := by
  have hK : connectedComponent a ⊆ V :=
    isPreconnected_connectedComponent.subset_isClopen hV ⟨a, mem_connectedComponent, ha⟩
  have himg : (Subtype.val : V → X) '' (Subtype.val ⁻¹' connectedComponent a) =
      connectedComponent a := by
    rw [Subtype.image_preimage_coe]
    exact inter_eq_right.2 hK
  have hpre : IsPreconnected ((Subtype.val : V → X) ⁻¹' connectedComponent a) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg]
    exact isPreconnected_connectedComponent
  exact hpre.subset_connectedComponent (x := (⟨a, ha⟩ : V)) mem_connectedComponent hab

variable {m : ℕ}

/-- An open and closed subset of a closed oriented manifold, as a closed oriented manifold: the
open subset with the restricted charts and the restricted orientation; it is compact because it
is closed. -/
def restrictOpens (M : ClosedOrientedManifold m) (U : TopologicalSpace.Opens M.carrier)
    (hU : IsClosed (U : Set M.carrier)) : ClosedOrientedManifold m where
  carrier := U
  compactSpace := isCompact_iff_compactSpace.1 hU.isCompact
  orientation := M.orientation.restrictOpens U

/-- A closed oriented manifold is the disjoint union of two complementary open and closed
subsets: the map which is the inclusion on each of them is an orientation-preserving
diffeomorphism. -/
theorem exists_diffeomorph_sum_restrictOpens (M : ClosedOrientedManifold m)
    (U V : TopologicalSpace.Opens M.carrier) (hU : IsClosed (U : Set M.carrier))
    (hV : IsClosed (V : Set M.carrier)) (hUV : (V : Set M.carrier) = (U : Set M.carrier)ᶜ) :
    ∃ φ : ((M.restrictOpens U hU).sum (M.restrictOpens V hV)).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier,
      ((M.restrictOpens U hU).sum (M.restrictOpens V hV)).orientation.Preserves
        M.orientation φ := by
  let f : U ⊕ V → M.carrier := Sum.elim Subtype.val Subtype.val
  have hf : ContMDiff (𝓡 m) (𝓡 m) ∞ f :=
    ContMDiff.sumElim contMDiff_subtype_val contMDiff_subtype_val
  have hbij : Bijective f := by
    constructor
    · rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exfalso
        have hb : (b : M.carrier) ∈ (V : Set M.carrier) := b.2
        rw [hUV] at hb
        have h' : (a : M.carrier) = (b : M.carrier) := h
        exact hb (h' ▸ a.2)
      · exfalso
        have ha : (a : M.carrier) ∈ (V : Set M.carrier) := a.2
        rw [hUV] at ha
        have h' : (a : M.carrier) = (b : M.carrier) := h
        exact ha (h' ▸ b.2)
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro z
      by_cases hz : z ∈ (U : Set M.carrier)
      · exact ⟨Sum.inl ⟨z, hz⟩, rfl⟩
      · have hz' : z ∈ (V : Set M.carrier) := by
          rw [hUV]
          exact hz
        exact ⟨Sum.inr ⟨z, hz'⟩, rfl⟩
  have hd : ∀ p, Bijective (mfderiv (𝓡 m) (𝓡 m) f p) := by
    rintro (a | a)
    · rw [← Manifold.mfderiv_comp_inl f a]
      have h : f ∘ Sum.inl = (Subtype.val : U → M.carrier) := rfl
      rw [h, Manifold.mfderiv_opens_subtype_val]
      exact bijective_id
    · rw [← Manifold.mfderiv_comp_inr f a]
      have h : f ∘ Sum.inr = (Subtype.val : V → M.carrier) := rfl
      rw [h, Manifold.mfderiv_opens_subtype_val]
      exact bijective_id
  obtain ⟨φ, hφ⟩ : ∃ φ : ((M.restrictOpens U hU).sum (M.restrictOpens V hV)).carrier
      ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier, ⇑φ = f :=
    Manifold.exists_diffeomorph_of_bijective_mfderiv (by simp) hf hbij hd
  have hpres : ((M.orientation.restrictOpens U).sum (M.orientation.restrictOpens V)).Preserves
      M.orientation f :=
    (Manifold.Orientation.preserves_sum_iff _ _ _ f).2
      ⟨M.orientation.restrictOpens_preserves U, M.orientation.restrictOpens_preserves V⟩
  refine ⟨φ, ?_⟩
  rw [hφ]
  exact hpres

/-- **Induction over connected components.**  A property of closed oriented manifolds of
dimension `m` holds for all of them as soon as it is invariant under orientation-preserving
diffeomorphisms, holds for the empty manifold, and holds for the disjoint union `C ⊔ N` of a
connected manifold `C` and a manifold `N` for which it holds. -/
theorem induction_on_components {P : ClosedOrientedManifold m → Prop}
    (hdiff : ∀ (M N : ClosedOrientedManifold m) (φ : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier),
      M.orientation.Preserves N.orientation φ → P M → P N)
    (hempty : P (empty m))
    (hsum : ∀ C N : ClosedOrientedManifold m, ConnectedSpace C.carrier → P N → P (C.sum N))
    (M : ClosedOrientedManifold m) : P M := by
  classical
  -- the statement for manifolds covered by the components of at most `n` points
  have key : ∀ (n : ℕ) (M : ClosedOrientedManifold m) (F : Finset M.carrier), F.card ≤ n →
      (∀ z, ∃ x ∈ F, z ∈ connectedComponent x) → P M := by
    intro n
    induction n with
    | zero =>
      intro M F hF hcov
      have hF0 : F = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hF)
      have hM : IsEmpty M.carrier := ⟨fun z => by
        obtain ⟨x, hx, -⟩ := hcov z
        rw [hF0] at hx
        exact absurd hx (Finset.notMem_empty x)⟩
      let φ : (empty m).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier :=
        { toEquiv := Equiv.equivOfIsEmpty _ _
          contMDiff_toFun := fun x => isEmptyElim x
          contMDiff_invFun := fun x => isEmptyElim x }
      exact hdiff _ _ φ (Manifold.Orientation.preserves_of_isEmpty _ _ _) hempty
    | succ n ih =>
      intro M F hF hcov
      rcases F.eq_empty_or_nonempty with hF0 | ⟨x, hx⟩
      · have hM : IsEmpty M.carrier := ⟨fun z => by
          obtain ⟨x, hx, -⟩ := hcov z
          rw [hF0] at hx
          exact absurd hx (Finset.notMem_empty x)⟩
        let φ : (empty m).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier :=
          { toEquiv := Equiv.equivOfIsEmpty _ _
            contMDiff_toFun := fun x => isEmptyElim x
            contMDiff_invFun := fun x => isEmptyElim x }
        exact hdiff _ _ φ (Manifold.Orientation.preserves_of_isEmpty _ _ _) hempty
      · have hlc : LocallyConnectedSpace M.carrier :=
          ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin m)) M.carrier
        let U : TopologicalSpace.Opens M.carrier :=
          ⟨connectedComponent x, isOpen_connectedComponent⟩
        have hUc : IsClosed (U : Set M.carrier) := isClosed_connectedComponent
        let V : TopologicalSpace.Opens M.carrier :=
          ⟨(connectedComponent x)ᶜ, isClosed_connectedComponent.isOpen_compl⟩
        have hVc : IsClosed (V : Set M.carrier) := isOpen_connectedComponent.isClosed_compl
        have hVclopen : IsClopen (V : Set M.carrier) := ⟨hVc, V.2⟩
        obtain ⟨φ, hφ⟩ := M.exists_diffeomorph_sum_restrictOpens U V hUc hVc rfl
        have hconn : ConnectedSpace (M.restrictOpens U hUc).carrier :=
          isConnected_iff_connectedSpace.1 (isConnected_connectedComponent (x := x))
        -- the points of `F` outside the component of `x` cover the complement
        let F' : Finset (M.restrictOpens V hVc).carrier :=
          F.subtype (· ∈ (V : Set M.carrier))
        have hF' : F'.card ≤ n := by
          have h1 : F'.card = (F.filter (· ∈ (V : Set M.carrier))).card := Finset.card_subtype _ _
          have h2 : F.filter (· ∈ (V : Set M.carrier)) ⊂ F :=
            (Finset.filter_ssubset).2 ⟨x, hx, fun h => h mem_connectedComponent⟩
          have h3 := Finset.card_lt_card h2
          exact Nat.le_of_lt_succ ((h1.trans_lt h3).trans_le hF)
        have hcov' : ∀ z : (M.restrictOpens V hVc).carrier, ∃ y ∈ F', z ∈ connectedComponent y := by
          intro (z : V)
          obtain ⟨y, hy, hzy⟩ := hcov (z : M.carrier)
          have hyV : y ∈ (V : Set M.carrier) := by
            intro hyU
            have h1 : connectedComponent x = connectedComponent y := connectedComponent_eq hyU
            rw [← h1] at hzy
            exact z.2 hzy
          exact ⟨⟨y, hyV⟩, Finset.mem_subtype.2 hy,
            mem_connectedComponent_subtype hVclopen hyV z.2 hzy⟩
        exact hdiff _ _ φ hφ (hsum _ _ hconn (ih _ F' hF' hcov'))
  have hlc : LocallyConnectedSpace M.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin m)) M.carrier
  obtain ⟨F, -, hF⟩ := isCompact_univ.elim_nhds_subcover (fun x : M.carrier => connectedComponent x)
    (fun x _ => isOpen_connectedComponent.mem_nhds mem_connectedComponent)
  refine key F.card M F le_rfl fun z => ?_
  obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 (hF (mem_univ z))
  exact ⟨x, hx, hz⟩

end ClosedOrientedManifold

end BordismB
