/-
The cells of a framed state, mapped into the plane, as planar tangles.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.VertexBox
import Canon.Lemmas.Skein.StripGraph.Pieces

/-!
# Cells of a state as tangles

A cell of a framed state that a map injective on it carries into a slab, the marked points to a
row on each side and nothing else of the state to the sides, becomes a planar tangle whose
matching is the pairing of the marked points.

## Main results

* `Canon.BHMVPlanar.exists_strip_tangle`, `Canon.BHMVPlanar.exists_disc_tangle`
-/

noncomputable section

open Set Function Sum
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Canon.Skein (IsPlanarTangle stripEnd)

variable {m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ} {lo hi : ℝ}

/-- A cell cut into arcs between marked points, carried into a slab, is a planar tangle of the
pairing of the points. -/
theorem exists_isPlanarTangle_of_cell {F : Type*} [TopologicalSpace F] (hlohi : lo < hi)
    (hx : StrictMono x) (hy : StrictMono y) {S : Set F} {ψ : F → ℝ × ℝ}
    (hψ : ContinuousOn ψ S) (hψi : InjOn ψ S) {P : Fin m ⊕ Fin n → F}
    {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n} (hf : Involutive f) (hne : ∀ z, f z ≠ z)
    (hP : ∀ z, ψ (P z) = stripEnd x y lo hi z)
    (harc : ∀ z, Jordan.IsArc (connectedComponentIn S (P z)) (P z) (P (f z)))
    (hmark : ∀ z, connectedComponentIn S (P z) ∩ range P = {P z, P (f z)})
    (hcov : ∀ p ∈ S, ∃ z, p ∈ connectedComponentIn S (P z))
    (hslab : ∀ p ∈ S, (ψ p).2 ∈ Icc lo hi)
    (hside : ∀ p ∈ S, (ψ p).2 = lo ∨ (ψ p).2 = hi → p ∈ range P) :
    ∃ M : PlanarMatching m n, M.partner = f ∧ IsPlanarTangle x y lo hi (ψ '' S) M 0 := by
  set K : Fin m ⊕ Fin n → Set (ℝ × ℝ) := fun z => ψ '' connectedComponentIn S (P z) with hK
  have hsub : ∀ z, connectedComponentIn S (P z) ⊆ S := fun z => connectedComponentIn_subset _ _
  have hsame : ∀ z w, P w ∈ connectedComponentIn S (P z) →
      connectedComponentIn S (P w) = connectedComponentIn S (P z) := fun z w h =>
    (connectedComponentIn_eq h).symm
  have hinjP : Injective P := fun z w h => by
    have h' := congrArg ψ h
    rw [hP, hP] at h'
    rcases z with i | i <;> rcases w with k | k <;>
      simp only [stripEnd, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, and_true] at h'
    · rw [hx.injective h']
    · exact absurd h'.2 hlohi.ne
    · exact absurd h'.2 hlohi.ne'
    · rw [hy.injective h']
  have hset : ψ '' S = ⋃ z, K z := by
    simp only [hK, ← image_iUnion]
    congr 1
    exact Subset.antisymm (fun p hp => mem_iUnion.2 (hcov p hp)) (iUnion_subset hsub)
  rw [hset]
  refine Skein.exists_isPlanarTangle_of_pieces hlohi hx hy hf hne (fun z => ?_) (fun z => ?_)
    (fun z => hP z ▸ mem_image_of_mem ψ (harc z).left_mem)
    (fun z => congrArg (ψ '' ·) (hsame z (f z) (harc z).right_mem)) (fun z => ?_) (fun z => ?_)
    fun z w h1 h2 => ?_
  · exact (harc z).isCompact.image_of_continuousOn (hψ.mono (hsub z))
  · obtain ⟨γ, hγ, -, him, -, -⟩ := harc z
    show IsPathConnected (ψ '' connectedComponentIn S (P z))
    rw [← him]
    exact (((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.2 zero_le_one)).image' hγ).image'
      (hψ.mono (him.symm ▸ hsub z))
  · rintro _ ⟨p, hp, rfl⟩
    exact hslab p (hsub z hp)
  · rintro _ ⟨p, hp, rfl⟩ hs
    have hpz : p ∈ ({P z, P (f z)} : Set F) := hmark z ▸ ⟨hp, hside p (hsub z hp) hs⟩
    rcases hpz with rfl | rfl
    exacts [.inl (hP z), .inr (hP (f z))]
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    obtain rfl := hψi (hsub w hq) (hsub z hp) e
    have hc : connectedComponentIn S (P z) = connectedComponentIn S (P w) :=
      (connectedComponentIn_eq hp).trans (connectedComponentIn_eq hq).symm
    have hw : P w ∈ ({P z, P (f z)} : Set F) :=
      hmark z ▸ ⟨hc ▸ (harc w).left_mem, mem_range_self w⟩
    rcases hw with h | h
    exacts [h1 (hinjP h), h2 (hinjP h)]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE : ℕ} {G : _root_.Skein.StripGraph F nV nE}
  {colour : Fin nE → ℕ} {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {C : Set F}
  {L : _root_.Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)} {ψ : F → ℝ × ℝ}

/-- The part of a state in a strip, carried into a slab, is a tangle of the diagram of the
edge. -/
theorem exists_strip_tangle (hC : G.IsState colour D C)
    (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1) (e : Fin nE)
    (hψ : ContinuousOn ψ (G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hψi : InjOn ψ (G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1))) (hlohi : lo < hi)
    (hx : StrictMono x) (hy : StrictMono y)
    (E : Fin m ⊕ Fin n ≃ Fin (colour e) ⊕ Fin (colour e))
    (hE : ∀ z, ψ (G.diagramPoint colour e (E z)) = stripEnd x y lo hi z)
    (hslab : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (ψ (G.strip e q)).2 ∈ Icc lo hi)
    (hside : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      (ψ (G.strip e q)).2 = lo ∨ (ψ (G.strip e q)).2 = hi → q.1 = 0 ∨ q.1 = 1) :
    ∃ M : PlanarMatching m n, (∀ z, E (M.partner z) = (D e).1 (E z)) ∧
      IsPlanarTangle x y lo hi (ψ '' (C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1))) M 0 := by
  have hrange : range (fun z => G.diagramPoint colour e (E z)) = range (G.diagramPoint colour e) :=
    E.surjective.range_comp _
  obtain ⟨M, hM, hT⟩ := exists_isPlanarTangle_of_cell hlohi hx hy
    (hψ.mono inter_subset_right) (hψi.mono inter_subset_right)
    (P := fun z => G.diagramPoint colour e (E z)) (f := fun z => E.symm ((D e).1 (E z)))
    (fun z => by simp [(D e).2.1 (E z)])
    (fun z h => (D e).2.2.1 (E z) ((Equiv.symm_apply_eq E).1 h)) hE
    (fun z => by
      simp only [Equiv.apply_symm_apply]
      exact (_root_.Skein.StripGraph.isArc_strip_piece hC hL e (E z)).2)
    (fun z => by
      simp only [Equiv.apply_symm_apply, hrange]
      exact (_root_.Skein.StripGraph.isArc_strip_piece hC hL e (E z)).1)
    (fun p hp => by
      obtain ⟨u, hu⟩ := _root_.Skein.StripGraph.exists_mem_strip_piece hC e hp
      exact ⟨E.symm u, by rwa [E.apply_symm_apply]⟩)
    (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := hp.2
      exact hslab q hq)
    fun p hp hs => by
      obtain ⟨q, hq, rfl⟩ := hp.2
      have key : ∀ b : Bool, q.1 = (if b then 1 else 0) →
          G.strip e q ∈ range (G.endPoint colour e b) := fun b hb => by
        rw [← hC.2.1 e b]
        exact ⟨hp.1, q.2, hq.2, by rw [← hb]⟩
      rw [hrange]
      rcases hside q hq hs with h | h
      · obtain ⟨k, hk⟩ := key false (by simpa using h)
        exact ⟨inl k, hk⟩
      · obtain ⟨k, hk⟩ := key true (by simpa using h)
        exact ⟨inr k, hk⟩
  exact ⟨M, fun z => by rw [hM]; simp, hT⟩

/-- The part of a state in a disc, carried into a slab, is a tangle that joins different half
edges. -/
theorem exists_disc_tangle (hC : G.IsState colour D C)
    (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1) (v : Fin nV)
    (hψ : ContinuousOn ψ (G.disc v)) (hψi : InjOn ψ (G.disc v)) (hlohi : lo < hi)
    (hx : StrictMono x) (hy : StrictMono y)
    (E : Fin m ⊕ Fin n ≃ Σ h : G.halfEdges v, Fin (colour h.1.1))
    (hE : ∀ z, ψ (G.endPoint colour (E z).1.1.1 (E z).1.1.2 (E z).2) = stripEnd x y lo hi z)
    (hslab : ∀ p ∈ G.disc v, (ψ p).2 ∈ Icc lo hi)
    (hside : ∀ p ∈ C ∩ G.disc v,
      (ψ p).2 = lo ∨ (ψ p).2 = hi → p ∈ G.vertexPoints colour v) :
    ∃ M : PlanarMatching m n, (∀ z, (E (M.partner z)).1 ≠ (E z).1) ∧
      IsPlanarTangle x y lo hi (ψ '' (C ∩ G.disc v)) M 0 := by
  obtain ⟨f, hff, hf1, hf2, hcov⟩ := _root_.Skein.StripGraph.exists_disc_pieces hC hL v
  let pt : (Σ h : G.halfEdges v, Fin (colour h.1.1)) → F := fun i =>
    G.endPoint colour i.1.1.1 i.1.1.2 i.2
  have hrange : range (fun z => pt (E z)) = G.vertexPoints colour v := by
    rw [show (fun z => pt (E z)) = pt ∘ E from rfl, E.surjective.range_comp]
    ext p
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.1.1, i.1.2, i.2, rfl⟩
    · rintro ⟨h, hh, k, rfl⟩
      exact ⟨⟨⟨h, hh⟩, k⟩, rfl⟩
  have hEf : ∀ z, pt (E (E.symm (f (E z)))) = pt (f (E z)) := fun z =>
    congrArg pt (E.apply_symm_apply _)
  obtain ⟨M, hM, hT⟩ := exists_isPlanarTangle_of_cell hlohi hx hy
    (hψ.mono inter_subset_right) (hψi.mono inter_subset_right)
    (P := fun z => pt (E z)) (f := fun z => E.symm (f (E z))) (fun z => by simp [hff (E z)])
    (fun z h => hf1 (E z) (congrArg Sigma.fst ((Equiv.symm_apply_eq E).1 h))) hE
    (fun z => by
      rw [hEf]
      exact (hf2 (E z)).2)
    (fun z => by
      rw [hEf, hrange]
      exact (hf2 (E z)).1)
    (fun p hp => by
      obtain ⟨i, hi⟩ := hcov p hp
      refine ⟨E.symm i, ?_⟩
      show p ∈ connectedComponentIn (C ∩ G.disc v) (pt (E (E.symm i)))
      rwa [congrArg pt (E.apply_symm_apply i)])
    (fun p hp => hslab p hp.2) fun p hp hs => hrange ▸ hside p hp hs
  exact ⟨M, fun z => by rw [hM, Equiv.apply_symm_apply]; exact hf1 (E z), hT⟩

end Canon.BHMVPlanar

end
