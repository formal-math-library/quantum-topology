/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.CollectionCurves
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.ModelTriangulation
import Canon.Bridge.Proofs.MarkedSkein.DisjointLoops
import Canon.Lemmas.MarkedSurface.ArcCurve.Tame
import Canon.Lemmas.MarkedSurface.Basis.SubIrreducible

/-!
# Models of curves and triangles

Finitely many connected irreducible curves, in groups of curves that meet one another in marked
points only, are isotopic, group by group, to smooth curves of one model whose triangulation lies
over the triangles of a given realisation.

## Main results

* `MarkedSurface.exists_transverse_position`: a position in which one group does not move.
* `MarkedSurface.exists_triangulatedModel_of_groups`: the model.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace MarkedSurface

section Position

variable {X : Type*} [TopologicalSpace X] [T2Space X] {M : Set X}

/-- A member of a group of curves meeting in marked points only is transverse to whatever the
union of the group is transverse to, and forms a diagram with it. -/
theorem Transverse.member_left {n : ℕ} {A : Fin n → Set X} {J : Set X} (hM : M.Finite)
    (hA : ∀ i, IsCurveDiagram M (A i)) (hd : Pairwise fun i j => A i ∩ A j ⊆ M)
    (hJ : IsCurveDiagram M J) (hT : Transverse M (⋃ i, A i) J)
    (hU : IsCurveDiagram M ((⋃ i, A i) ∪ J)) (i : Fin n) :
    Transverse M (A i) J ∧ IsCurveDiagram M (A i ∪ J) := by
  classical
  set s : Finset (Fin n) := Finset.univ.erase i
  have hu : (⋃ j, A j) = (⋃ j ∈ s, A j) ∪ A i := by
    ext x
    simp only [mem_iUnion, mem_union, exists_prop]
    constructor
    · rintro ⟨j, hx⟩
      by_cases hj : j = i
      · exact .inr (hj ▸ hx)
      · exact .inl ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩, hx⟩
    · rintro (⟨j, -, hx⟩ | hx)
      exacts [⟨j, hx⟩, ⟨i, hx⟩]
  rw [hu] at hT hU
  have hK : IsCurveDiagram M (⋃ j ∈ s, A j) :=
    isCurveDiagram_biUnion s (fun j _ => hA j) fun j _ k _ h => hd h
  have hKi : (⋃ j ∈ s, A j) ∩ A i ⊆ M := by
    rintro x ⟨hx, hxi⟩
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨j, hj, hxj⟩ := hx
    exact hd (Finset.mem_erase.1 hj).1 ⟨hxj, hxi⟩
  obtain ⟨h1, h2, -⟩ :=
    Transverse.union_assoc hK (hA i) hJ (transverse_of_inter_subset hM hKi) hT hU
  exact ⟨h1, h2⟩

/-- Groups of curves meeting in marked points only are isotopic, group by group, to groups in
which any two curves are transverse and all together form a diagram; the first group stays. -/
theorem exists_transverse_position (hM : M.Finite) {k : ℕ} {n : Fin (k + 1) → ℕ}
    (C : ∀ a, Fin (n a) → Set X) (hC : ∀ a i, IsCurveDiagram M (C a i))
    (hd : ∀ a, Pairwise fun i j => C a i ∩ C a j ⊆ M) :
    ∃ C' : ∀ a, Fin (n a) → Set X, (∀ a i, AmbientIsotopic M (C a i) (C' a i)) ∧
      (∀ a, Pairwise fun i j => C' a i ∩ C' a j ⊆ M) ∧ C' 0 = C 0 ∧
      (∀ a i b j, (⟨a, i⟩ : Σ a, Fin (n a)) ≠ ⟨b, j⟩ → Transverse M (C' a i) (C' b j)) ∧
      IsCurveDiagram M (⋃ a, ⋃ i, C' a i) := by
  classical
  have hG : ∀ a, IsCurveDiagram M (⋃ i, C a i) := fun a => by
    simpa using isCurveDiagram_biUnion Finset.univ (fun i _ => hC a i) fun i _ j _ h => hd a h
  obtain ⟨G, hiso, -, hgen⟩ := exists_inGeneralPosition_family hM _ hG
  choose φ hφc hφ0 hφM hφG using hiso
  -- undo the motion of the first group on every group
  obtain ⟨ψ, hψc, hψ0, hψM, hψG⟩ := exists_isotopy_symm (M := M) (K := (φ 0 1).symm '' univ)
    (K' := (φ 0 1) '' ((φ 0 1).symm '' univ))
    ⟨φ 0, hφc 0, hφ0 0, hφM 0, rfl⟩
  set e : X ≃ₜ X := (φ 0 1).symm
  have heM : ∀ x ∈ M, e x = x := fun x hx => (φ 0 1).symm_apply_eq.2 (hφM 0 1 x hx).symm
  let C' : ∀ a, Fin (n a) → Set X := fun a i => e '' (φ a 1 '' C a i)
  have hd' : ∀ a, Pairwise fun i j => C' a i ∩ C' a j ⊆ M := fun a i j hij => by
    rintro x ⟨⟨_, ⟨y, hy, rfl⟩, rfl⟩, _, ⟨z, hz, rfl⟩, hzy⟩
    obtain rfl : z = y := (φ a 1).injective (e.injective hzy)
    rw [hφM a 1 z (hd a hij ⟨hy, hz⟩), heM z (hd a hij ⟨hy, hz⟩)]
    exact hd a hij ⟨hy, hz⟩
  have hC' : ∀ a i, AmbientIsotopic M (C a i) (C' a i) := fun a i => by
    refine exists_isotopy_trans (K' := φ a 1 '' C a i) ⟨φ a, hφc a, hφ0 a, hφM a, rfl⟩ ?_
    refine exists_isotopy_symm ⟨φ 0, hφc 0, hφ0 0, hφM 0, ?_⟩
    show φ 0 1 '' (e '' _) = _
    rw [← image_comp]
    simp [e]
  have hD : ∀ a i, IsCurveDiagram M (C' a i) := fun a i => (hC' a i).isCurveDiagram (hC a i)
  have hGU : ∀ a, e '' G a = ⋃ i, C' a i := fun a => by
    rw [← hφG a, image_iUnion, image_iUnion]
  have hpair : ∀ a b, a ≠ b → InGeneralPosition M (⋃ i, C' a i) (⋃ i, C' b i) := fun a b h => by
    rw [← hGU, ← hGU]
    exact InGeneralPosition.image_of_forall_eq
      (by simpa using hgen {a} {b} (by simpa using h)) e heM
  refine ⟨C', hC', hd', ?_, ?_, ?_⟩
  · funext i
    show e '' (φ 0 1 '' C 0 i) = C 0 i
    rw [← image_comp]
    simp [e]
  · intro a i b j hne
    by_cases hab : a = b
    · subst hab
      exact transverse_of_inter_subset hM (hd' a fun h => hne (h ▸ rfl))
    · obtain ⟨h1, h2⟩ := hpair a b hab
      have hb' : IsCurveDiagram M (⋃ j, C' b j) := by
        simpa using
          isCurveDiagram_biUnion Finset.univ (fun j _ => hD b j) fun p _ q _ h => hd' b h
      obtain ⟨t1, t2⟩ := Transverse.member_left hM (hD a) (hd' a) hb' h1 h2 i
      exact transverse_comm.1 (Transverse.member_left hM (hD b) (hd' b) (hD a i)
        (transverse_comm.1 t1) (union_comm (C' a i) _ ▸ t2) j).1
  · have h := InGeneralPosition.image_of_forall_eq
      (hgen Finset.univ ∅ (Finset.disjoint_empty_right _)) e heM
    have h' := h.2
    simp only [Finset.mem_univ, iUnion_true, Finset.notMem_empty, iUnion_of_empty, iUnion_empty,
      image_empty, union_empty, image_iUnion] at h'
    simpa only [hGU] using h'

end Position

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M}

omit [T2Space S] [CompactSpace S] [ConnectedSpace S] in
/-- Two inner edges of a realisation, with their ends added, meet in marked points only. -/
theorem Realisation.closure_edgeSet_inter_subset (R : Realisation o T) {i j : ι} (h : i ≠ j) :
    closure (Subtype.val '' R.triangulation.edgeSet (Sum.inl i)) ∩
      closure (Subtype.val '' R.triangulation.edgeSet (Sum.inl j)) ⊆ (↑M : Set S) := by
  rintro x ⟨hx, hx'⟩
  by_contra hxM
  have key : ∀ k, x ∈ closure (Subtype.val '' R.triangulation.edgeSet k) →
      (⟨x, hxM⟩ : {x : S // x ∉ M}) ∈ R.triangulation.edgeSet k := fun k hk => by
    rw [← (R.triangulation.isClosed_edgeSet k).closure_eq]
    exact closure_subtype.2 hk
  exact Set.disjoint_left.1 (R.triangulation.edgeSet_disjoint
    (fun e => h (Sum.inl.inj e))) (key _ hx) (key _ hx')

/-- **Models of groups of curves.** Groups of connected irreducible curves, meeting in marked
points only within a group, are isotopic group by group to diagrams of one triangulated model. -/
theorem exists_triangulatedModel_of_groups [Finite ι] (R : Realisation o T)
    (hb : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) {k : ℕ} {n : Fin k → ℕ}
    (C : ∀ a, Fin (n a) → Set S)
    (hC : ∀ a i, IsIrreducible (↑M : Set S) (C a i) ∧ IsConnected (C a i \ ↑M))
    (hd : ∀ a, Pairwise fun i j => C a i ∩ C a j ⊆ (↑M : Set S)) :
    ∃ (m : TriangulatedModel R) (C' : ∀ a, Fin (n a) → Set S),
      (∀ a i, AmbientIsotopic (↑M) (C a i) (C' a i)) ∧
      (∀ a, Pairwise fun i j => C' a i ∩ C' a j ⊆ (↑M : Set S)) ∧
      ∀ a i, ∃ D : Canon.MarkedSurface.CurveDiagram m.X, D.numCurves = 1 ∧ D.IsCrossingless ∧
        m.h '' D.image = C' a i := by
  classical
  have := Fintype.ofFinite ι
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S
  let eι := Fintype.equivFin ι
  -- the edges are the first group
  let nn : Fin (k + 1) → ℕ := Fin.cons (Fintype.card ι) n
  let A : ∀ a, Fin (nn a) → Set S := Fin.cons
    (fun i => closure (Subtype.val '' R.triangulation.edgeSet (Sum.inl (eι.symm i)))) C
  have hA : ∀ a i, IsIrreducible (↑M : Set S) (A a i) ∧ IsConnected (A a i \ ↑M) := fun a => by
    induction a using Fin.cases with
    | zero => exact fun i => (R.isRepresentative (eι.symm i)).elim fun hC _ =>
        ⟨hC.isIrreducible.1, hC.isIrreducible.2.1⟩
    | succ a => exact hC a
  have hAd : ∀ a, Pairwise fun i j => A a i ∩ A a j ⊆ (↑M : Set S) := fun a => by
    induction a using Fin.cases with
    | zero => exact fun i j h => R.closure_edgeSet_inter_subset fun e => h (eι.symm.injective e)
    | succ a => exact hd a
  obtain ⟨A', hiso, hd', h0, hT, hK⟩ :=
    exists_transverse_position M.finite_toSet A (fun a i => (hA a i).1.1) hAd
  let N := Fintype.equivFin (Σ a, Fin (nn a))
  let B : Fin (Fintype.card (Σ a, Fin (nn a))) → Set S :=
    fun q => A' (N.symm q).1 (N.symm q).2
  have hB : ∀ a i, IsIrreducible (↑M : Set S) (A' a i) ∧ IsConnected (A' a i \ ↑M) := fun a i => by
    refine ⟨(hiso a i).isIrreducible (hA a i).1, ?_⟩
    obtain ⟨g, -, -, hgM, hg⟩ := hiso a i
    have himg : g 1 '' (↑M : Set S) = ↑M := image_marked_eq_of_fixed (g 1) (hgM 1)
    rw [← hg, ← himg, ← image_sdiff (g 1).injective]
    exact (hA a i).2.image _ (g 1).continuous.continuousOn
  have hBu : (⋃ q, B q) = ⋃ a, ⋃ i, A' a i := by
    rw [← iUnion_sigma fun p : Σ a, Fin (nn a) => A' p.1 p.2]
    exact N.symm.surjective.iUnion_comp fun p : Σ a, Fin (nn a) => A' p.1 p.2
  obtain ⟨X, h, hmark, hX⟩ := Canon.MarkedSurface.exists_smoothModel o
    ⟨finrank_euclideanSpace_fin, M.finite_toSet⟩ B (fun q => hB _ _)
    (fun p q hpq => hT _ _ _ _ fun e => hpq (N.symm.injective e)) (hBu ▸ hK)
  have hA' : ∀ a i, ∃ D : Canon.MarkedSurface.CurveDiagram X, D.numCurves = 1 ∧
      D.IsCrossingless ∧ h '' D.image = A' a i := fun a i => by
    have hX' := hX (N ⟨a, i⟩)
    simp only [B] at hX'
    rwa [N.symm_apply_apply] at hX'
  obtain ⟨m, hm⟩ := exists_triangulatedModel R hb X h hmark fun i => by
    have := hA' 0 (eι i)
    rwa [h0, show A 0 (eι i) = closure (Subtype.val '' R.triangulation.edgeSet (Sum.inl i)) by
      show closure (Subtype.val '' R.triangulation.edgeSet (Sum.inl (eι.symm (eι i)))) = _
      rw [eι.symm_apply_apply]] at this
  exact ⟨m, fun a i => A' a.succ i, fun a i => hiso a.succ i, fun a => hd' a.succ,
    fun a i => hm _ (hA' a.succ i)⟩

end MarkedSurface

end
