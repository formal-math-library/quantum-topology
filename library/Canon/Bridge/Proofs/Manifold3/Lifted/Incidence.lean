/-
The incidence of lifted faces with the lifted pieces of a cut.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.Cocompact
import Canon.Bridge.Proofs.Manifold3.Lifted.Faces
import Canon.Lemmas.Manifold3.Pattern.Skeleton

/-!
# The skeleton of a cut

Faces have connected places in the universal cover and adjacent faces are joined by links, each
of which lies over the cut set off the two places or avoids it there.  Then adjacent faces meet at
some lifted piece, and as one of the two places is compact they meet at finitely many.  With
finitely many faces and adjacencies up to the group and places compact modulo stabilisers this
gives the skeleton of the cut.

## Main results

* `Canon.TwoSidedCut.exists_mem_vertexSet_of_link`: adjacent faces meet at a piece.
* `Manifold3.Pattern.skeletonOfCut`: the skeleton.
-/

noncomputable section

open Set Topology Filter
open scoped Pointwise

universe u v

namespace Canon.TwoSidedCut

variable {M : Type v} {W : Type u} [TopologicalSpace M] [TopologicalSpace W] {p : W → M}
  (C : TwoSidedCut M) (hp : IsUniversalCover p) (w₀ : W) [LocallyPathConnectedSpace W] [T2Space M]

/-- A connected set off the cut set lies in one piece of the complement. -/
theorem exists_subset_pieceSet_compl {K : Set W} (hK : IsPreconnected K)
    (hKS : Disjoint K (p ⁻¹' C.surface)) {x : W} (hx : x ∈ K) :
    ∃ r : Piece (p w₀) C.surfaceᶜ, K ⊆ hp.pieceSet w₀ r := by
  have hKO : K ⊆ p ⁻¹' C.surfaceᶜ := fun z hz h => hKS.notMem_of_mem_left hz h
  have := isPreconnected_iff_preconnectedSpace.1 hK
  let f : K → Piece (p w₀) C.surfaceᶜ := fun z => hp.pieceAt w₀ C.surfaceᶜ z (hKO z.2)
  have hf : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq _).2 fun z =>
    (continuous_subtype_val.continuousAt.eventually
      (hp.eventually_pieceAt_eq w₀ C.isCompact.isClosed.isOpen_compl (hKO z.2))).mono
        fun y ⟨_, hy⟩ => hy
  exact ⟨f ⟨x, hx⟩, fun z hz => ⟨hKO hz, hf.apply_eq_of_preconnectedSpace ⟨z, hz⟩ ⟨x, hx⟩⟩⟩

/-- **Adjacent faces meet at a piece.**  If what a connected link has off two sets is connected
and lies over the cut set or avoids it, the two sets meet one closed region. -/
theorem exists_mem_vertexSet_of_link {P Q L : Set W} (hL : IsPreconnected L)
    (hP : IsClosed (L ∩ P)) (hQ : IsClosed (L ∩ Q)) (hPne : (L ∩ P).Nonempty)
    (hQne : (L ∩ Q).Nonempty) (hdiff : IsPreconnected (L \ (P ∪ Q)))
    (hside : L \ (P ∪ Q) ⊆ p ⁻¹' C.surface ∨ Disjoint (L \ (P ∪ Q)) (p ⁻¹' C.surface)) :
    ∃ r, r ∈ C.vertexSet hp w₀ P ∧ r ∈ C.vertexSet hp w₀ Q := by
  set K := L \ (P ∪ Q)
  by_cases hPQ : (L ∩ P ∩ Q).Nonempty
  · obtain ⟨w, ⟨-, hwP⟩, hwQ⟩ := hPQ
    obtain ⟨r, hr⟩ := C.exists_mem_region hp w₀ w
    exact ⟨r, ⟨w, hwP, hr⟩, w, hwQ, hr⟩
  have hsplit : ∀ {P Q : Set W}, IsClosed (L ∩ P) → IsClosed (L ∩ Q) → (L ∩ P).Nonempty →
      (L ∩ Q).Nonempty → ¬ (L ∩ P ∩ Q).Nonempty →
      (L ∩ P ∩ closure (L \ (P ∪ Q))).Nonempty := fun {P Q} hP hQ hPne hQne hPQ => by
    by_contra hcon
    obtain ⟨x, hx⟩ := isPreconnected_closed_iff.1 hL (L ∩ P) (L ∩ Q ∪ closure (L \ (P ∪ Q))) hP
      (hQ.union isClosed_closure)
      (fun z hz => by
        by_cases hzP : z ∈ P
        · exact .inl ⟨hz, hzP⟩
        by_cases hzQ : z ∈ Q
        · exact .inr (.inl ⟨hz, hzQ⟩)
        · exact .inr (.inr (subset_closure ⟨hz, fun h => h.elim hzP hzQ⟩)))
      (hPne.mono fun z hz => ⟨hz.1, hz⟩) (hQne.mono fun z hz => ⟨hz.1, .inl hz⟩)
    rcases hx.2.2 with h | h
    · exact hPQ ⟨x, hx.2.1, h.2⟩
    · exact hcon ⟨x, hx.2.1, h⟩
  obtain ⟨a, ⟨-, haP⟩, ha⟩ := hsplit hP hQ hPne hQne hPQ
  obtain ⟨b, ⟨-, hbQ⟩, hb⟩ := hsplit hQ hP hQne hPne
    fun ⟨z, hz⟩ => hPQ ⟨z, ⟨hz.1.1, hz.2⟩, hz.1.2⟩
  rw [union_comm] at hb
  have hKne : K.Nonempty := closure_nonempty_iff.1 ⟨a, ha⟩
  obtain ⟨x, hx⟩ := hKne
  obtain ⟨r, hr⟩ : ∃ r, K ⊆ C.region hp w₀ r := by
    rcases hside with h | h
    · have he := C.subset_pieceSet_of_isPreconnected hp w₀ hdiff h
        (e := hp.pieceAt w₀ C.surface x (h hx)) ⟨x, hx, h hx, rfl⟩
      exact ⟨C.minus _, fun z hz => C.pieceSet_subset_region hp w₀ (.inl rfl) (he hz)⟩
    · obtain ⟨r, hr⟩ := C.exists_subset_pieceSet_compl hp w₀ hdiff h hx
      exact ⟨r, fun z hz => .inl (hr hz)⟩
  have hcl := closure_minimal hr (C.isClosed_region hp w₀ r)
  exact ⟨r, ⟨a, haP, hcl ha⟩, b, hbQ, hcl hb⟩

end Canon.TwoSidedCut

namespace Manifold3.Pattern

open Canon

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {p : W → X}
  (C : TwoSidedCut X) (hp : IsUniversalCover p) (w₀ : W) [LocallyPathConnectedSpace W]
  [LocallyCompactSpace W] [T2Space X] [CompactSpace X] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X]
  (hloc : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ (a : X) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))
  {G : Type} [Group G] [MulAction G (Piece (p w₀) C.surfaceᶜ)] {F : Type} [MulAction G F]
  {D : SimpleGraph F}

/-- **The skeleton of a cut.**  The group acts by deck transformations `deck`, on the vertices
through their loops; the faces at a vertex are those whose places meet its closed region. -/
def skeletonOfCut (deck : G ≃* Canon.deckTransformations p)
    (hsmul : ∀ g (v : Piece (p w₀) C.surfaceᶜ), g • v = hp.deckLoop w₀ (deck g) • v)
    (place : F → Set W) (link : F → F → Set W) (hD : CoxeterExtension.IsInvariant G D)
    (htf : ∀ (g : G) (k : ℕ), k ≠ 0 → g ^ k = 1 → g = 1)
    (hcolour : ∃ (n : ℕ) (c : F → Fin n),
      (∀ u v, D.Adj u v → c u ≠ c v) ∧ ∀ (g : G) u, c (g • u) = c u)
    (hfaces : ∃ E : Finset F, ∀ u, ∃ g : G, g • u ∈ E)
    (hadj : ∃ E : Finset (F × F), ∀ u v, D.Adj u v → ∃ g : G, (g • u, g • v) ∈ E)
    (hplace : ∀ (g : G) u, place (g • u) = (deck g • ·) '' place u)
    (hne : ∀ u, (place u).Nonempty) (hconn : ∀ u, IsPreconnected (place u))
    (hcocompact : ∀ u, ∃ K : Set W, IsCompact K ∧
      ∀ w ∈ place u, ∃ g : G, g • u = u ∧ deck g • w ∈ K)
    (hlink : ∀ u v, D.Adj u v → IsPreconnected (link u v) ∧
      IsClosed (link u v ∩ place u) ∧ IsClosed (link u v ∩ place v) ∧
      (link u v ∩ place u).Nonempty ∧ (link u v ∩ place v).Nonempty ∧
      IsPreconnected (link u v \ (place u ∪ place v)) ∧
      (link u v \ (place u ∪ place v) ⊆ p ⁻¹' C.surface ∨
        Disjoint (link u v \ (place u ∪ place v)) (p ⁻¹' C.surface)))
    (hone : ∀ u v, D.Adj u v → IsCompact (place u) ∨ IsCompact (place v)) :
    Skeleton G D (Piece (p w₀) C.surfaceᶜ) where
  T := C.graph (p w₀)
  S x := {u | x ∈ C.vertexSet hp w₀ (place u)}
  isTree := C.isTree_graph hloc
  adj_smul g {x y} h := by
    rw [hsmul, hsmul]
    exact C.preservesAdj _ h
  not_inversion g {x y} h := fun ⟨h₁, h₂⟩ => by
    rw [hsmul] at h₁ h₂
    exact C.noInversion hloc _ h h₁ h₂
  finite_edges := by
    obtain ⟨E, hE⟩ := C.exists_finset_edges hp w₀
    refine ⟨E, fun x y h => ?_⟩
    obtain ⟨γ, hγ⟩ := hE x y h
    obtain ⟨δ, rfl⟩ := hp.deckLoop_surjective w₀ γ
    exact ⟨deck.symm δ, by rwa [hsmul, hsmul, deck.apply_symm_apply]⟩
  finite_vertices := by
    obtain ⟨E, hE⟩ := C.exists_finset_vertices hp w₀
    refine ⟨E, fun x => ?_⟩
    obtain ⟨γ, hγ⟩ := hE x
    obtain ⟨δ, rfl⟩ := hp.deckLoop_surjective w₀ γ
    exact ⟨deck.symm δ, by rwa [hsmul, deck.apply_symm_apply]⟩
  isInvariant := hD
  smul_mem g {x u} h := by
    show g • x ∈ C.vertexSet hp w₀ (place (g • u))
    rw [hplace, C.vertexSet_smul hp w₀, hsmul]
    exact ⟨x, h, rfl⟩
  exists_mem u := by
    obtain ⟨w, hw⟩ := hne u
    obtain ⟨x, hx⟩ := C.exists_mem_region hp w₀ w
    exact ⟨x, w, hw, hx⟩
  exists_mem_of_adj {u v} h := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hlink u v h
    exact C.exists_mem_vertexSet_of_link hp w₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  preconnected u := C.preconnected_induce_vertexSet hp w₀ hloc (hconn u)
  finite_incidence := by
    classical
    obtain ⟨Ef, hEf⟩ := hfaces
    obtain ⟨Ea, hEa⟩ := hadj
    choose K hK hKmem using hcocompact
    have hpair : ∀ d ∈ (Ea : Set (F × F)) ∩ {d | D.Adj d.1 d.2},
        (C.vertexSet hp w₀ (place d.1) ∩ C.vertexSet hp w₀ (place d.2)).Finite := fun d hd =>
      (hone _ _ hd.2).elim
        (fun h => (C.finite_vertexSet_of_isCompact hp w₀ h).subset inter_subset_left)
        (fun h => (C.finite_vertexSet_of_isCompact hp w₀ h).subset inter_subset_right)
    have h₁ : (⋃ u ∈ (Ef : Set F), (fun x => (x, u, u)) '' C.vertexSet hp w₀ (K u)).Finite :=
      Ef.finite_toSet.biUnion fun u _ =>
        (C.finite_vertexSet_of_isCompact hp w₀ (hK u)).image _
    have h₂ : (⋃ d ∈ (Ea : Set (F × F)) ∩ {d | D.Adj d.1 d.2},
        (fun x => (x, d.1, d.2)) ''
          (C.vertexSet hp w₀ (place d.1) ∩ C.vertexSet hp w₀ (place d.2))).Finite :=
      (Ea.finite_toSet.subset inter_subset_left).biUnion fun d hd => (hpair d hd).image _
    refine ⟨(h₁.union h₂).toFinset, fun x u v hu hv huv => ?_⟩
    have move : ∀ (g : G) {u : F}, x ∈ C.vertexSet hp w₀ (place u) →
        g • x ∈ C.vertexSet hp w₀ (place (g • u)) := fun g u h => by
      rw [hplace, C.vertexSet_smul hp w₀, hsmul]
      exact ⟨x, h, rfl⟩
    rcases huv with rfl | huv
    · obtain ⟨g, hg⟩ := hEf u
      obtain ⟨w, hw, hwx⟩ := move g hu
      obtain ⟨k, hku, hk⟩ := hKmem _ w hw
      refine ⟨k * g, (h₁.union h₂).mem_toFinset.2 (.inl (mem_iUnion₂.2 ⟨g • u, hg,
        k • g • x, ⟨_, hk, ?_⟩, ?_⟩))⟩
      · rw [hsmul k]
        exact (C.smul_mem_smul_region_iff hp w₀ _).2 hwx
      · simp only [mul_smul, hku]
    · obtain ⟨g, hg⟩ := hEa u v huv
      exact ⟨g, (h₁.union h₂).mem_toFinset.2 (.inr (mem_iUnion₂.2 ⟨(g • u, g • v),
        ⟨hg, hD g huv⟩, g • x, ⟨move g hu, move g hv⟩, rfl⟩))⟩
  torsionFree := htf
  exists_colouring := hcolour

end Manifold3.Pattern

end
