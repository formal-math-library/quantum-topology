/-
Classes carried by surfaces and their complexity in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.SingularChain
import Canon.Bridge.Proofs.Surface.OfType
import Canon.Lemmas.SingularHomology.SurfaceClassPieces
import Canon.Lemmas.Surface.ClosedType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Manifold3.ThurstonNorm
import Canon.Other.Proofs.Lemmas.Manifold.DisjointUnion
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.TopHomology
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalClass
import Canon.Other.Proofs.Manifold.ThurstonNorm

/-!
# Surface classes and the Thurston norm in the two parts of the library

A class carried by a triangulated surface is the sum, over the components, of the images of
free generators of their second homology, that is of fundamental classes; and `χ₋` is the
complexity of the other part of the library. So the class is represented by the surface in that library, and
a norm there is the norm here as soon as some surface here attains it.

## Main results

* `AlgebraicTopology.IsSurfaceClass.isFundamentalClass_other`: the class of a connected surface
  is a fundamental class.
* `AlgebraicTopology.IsSurfaceClass.representedBySurface`: the carrier represents the class, with
  the same complexity.
* `Manifold3.thurstonNorm_eq_of_hasThurstonNorm`: the two norms agree where one surface attains
  the norm.
-/

open Set Topology

noncomputable section

namespace Canon

/-- A manifold cut into disjoint open orientable pieces is orientable. -/
theorem isOrientableManifold_of_pieces {n : ℕ} [NeZero n] {M ι : Type*} [TopologicalSpace M]
    (hM : IsTopologicalManifoldWithBoundary n M) (C : ι → Set M) (hopen : ∀ i, IsOpen (C i))
    (hdisj : Pairwise fun i j => Disjoint (C i) (C j)) (hcover : ⋃ i, C i = univ)
    (ho : ∀ i, IsOrientableManifold n (C i)) : IsOrientableManifold n M := by
  choose A hA hA' using fun i => (ho i).2
  refine ⟨hM, {d | ∃ (i : ι) (_ : Nonempty (C i)), ∃ e ∈ A i,
    d = ((hopen i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).symm.trans e},
    fun x hx => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ x)
    have : Nonempty (C i) := ⟨⟨x, hi⟩⟩
    have hint : (⟨x, hi⟩ : C i) ∈ manifoldInterior n (C i) := by
      obtain ⟨e, he⟩ := hx
      exact ⟨((hopen i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans e,
        by simpa⟩
    obtain ⟨e, he, hxe⟩ := hA i _ hint
    refine ⟨_, ⟨i, this, e, he, rfl⟩, ?_⟩
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target, Subtype.range_coe, mem_inter_iff,
      mem_preimage]
    refine ⟨hi, ?_⟩
    rw [show x = ((⟨x, hi⟩ : C i) : M) from rfl,
      IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    exact hxe
  · rintro _ ⟨i, _, e, he, rfl⟩ _ ⟨k, _, e', he', rfl⟩ x ⟨hx, hx'⟩
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target, Subtype.range_coe, mem_inter_iff,
      mem_preimage] at hx hx'
    obtain rfl : i = k := by
      by_contra hne
      exact (hdisj hne).le_bot ⟨hx.1, hx'.1⟩
    obtain ⟨y, rfl⟩ : ∃ y : C i, (y : M) = x := ⟨⟨x, hx.1⟩, rfl⟩
    simp only [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv] at hx hx'
    convert hA' i e he e' he' y ⟨hx.2, hx'.2⟩ using 2
    · ext v : 1
      simp [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    · simp [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

end Canon

namespace Surface

/-- A surface of type `(g, n, 0)` all of whose points have plane charts has no boundary. -/
theorem IsOfType.eq_zero_of_forall_isPlanarAt {S : Type*} [TopologicalSpace S] {g n : ℕ}
    (h : IsOfType S g n 0) (hp : ∀ s : S, IsPlanarAt s) : n = 0 := by
  obtain ⟨D, P, hD, hdisj, hDP, hP, ⟨e⟩⟩ := h
  have hP' : P = ∅ := Finset.card_eq_zero.1 hP
  subst hP'
  have hM : ∀ x : standard g, IsPlanarAt x := StandardModel.exists_chart g
  exact (forall_isPlanarAt_iff_of_homeomorph (M := standard g) D
    ((∅ : Finset (standard g)) : Set (standard g)) hM (fun j => (hD j).continuous)
    (fun j => (hD j).injective) hdisj (Finset.finite_toSet _) hDP e).1 hp

/-- A closed surface of genus `g` has complexity `max (2 g - 2) 0`. -/
theorem IsOfType.hasChiMinus_closed {S : Type*} [TopologicalSpace S] {g : ℕ}
    (h : IsOfType S g 0 0) : HasChiMinus S (2 * g - 2) := by
  refine ⟨1, fun _ => univ, fun _ => g, fun _ => 0, fun _ => isOpen_univ,
    fun i j hij => absurd (Subsingleton.elim i j) hij, iUnion_const _, fun _ => ?_, ?_⟩
  · obtain ⟨D, P, hD, hdisj, hDP, hP, ⟨e⟩⟩ := h
    exact ⟨D, P, hD, hdisj, hDP, hP, ⟨(Homeomorph.Set.univ S).trans e⟩⟩
  · simp [chiMinusOfType]

end Surface

namespace AlgebraicTopology

/-- **The class of a closed connected surface is a fundamental class** of the other part of the library. -/
theorem IsSurfaceClass.isFundamentalClass_other {C : Type} [TopologicalSpace C] {g : ℕ}
    {α : singularHomology ℤ 2 C} (h : IsSurfaceClass (univ : Set C) α)
    (hg : Surface.IsOfType C g 0 0) :
    Canon.IsFundamentalClass 2 C (otherHomologyEquiv 2 C α) := by
  have hC := hg.isSurfaceOfType
  have := hC.compactSpace
  have := hC.connectedSpace
  have hint : Canon.manifoldInterior 2 C = univ :=
    eq_univ_of_forall fun x => hg.isPlanarAt_of_closed x
  obtain ⟨c, hc⟩ :=
    hC.orientable.exists_isFundamentalClass (Canon.manifoldBoundary_eq_empty_iff.2 hint)
  obtain ⟨n, hn⟩ := hc.bijective.2 (otherHomologyEquiv 2 C α)
  have hα : α = n • (otherHomologyEquiv 2 C).symm c := by
    rw [← map_zsmul]
    exact ((LinearEquiv.symm_apply_eq _).2 hn).symm
  rcases h.eq_one_or_eq_neg_one_of_univ hα with rfl | rfl
  · rw [← hn]
    simpa using hc
  · rw [← hn]
    simpa using hc.neg

/-- **A carried class is represented by its carrier in the other part of the library**, with the same
complexity, when the carrier is two-sided in a 3-manifold. -/
theorem IsSurfaceClass.representedBySurface {W : Type} [TopologicalSpace W]
    (hW : Canon.IsTopologicalManifoldWithBoundary 3 W) {S : Set W}
    {α : singularHomology ℤ 2 W} (h : IsSurfaceClass S α) {c : ℕ} (hc : Surface.HasChiMinus S c)
    (h2 : Canon.IsTwoSided S) :
    Canon.IsRepresentedBySurface S (otherHomologyEquiv 2 W α) ∧
      Canon.HasThurstonComplexity S (c : ℤ) := by
  have : T2Space W := hW.t2Space
  have : SecondCountableTopology W := hW.secondCountable
  have hScpt : CompactSpace S := isCompact_iff_compactSpace.1 h.isCompact
  obtain ⟨k, C, g, n, hopen, hdisj, hcover, htype, rfl⟩ := hc
  have hplanar : ∀ x : S, Surface.IsPlanarAt x := h.2.1
  have hn : ∀ j, n j = 0 := fun j => (htype j).eq_zero_of_forall_isPlanarAt fun y => by
    obtain ⟨e, he⟩ := hplanar (y : S)
    have : Nonempty (C j) := ⟨y⟩
    exact ⟨((hopen j).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans e,
      by simpa⟩
  have htype0 : ∀ j, Surface.IsOfType (C j) (g j) 0 0 := fun j => hn j ▸ htype j
  have hint : Canon.manifoldInterior 2 S = univ := eq_univ_of_forall hplanar
  have hScl : Canon.IsClosedTopologicalManifold 2 S :=
    ⟨hScpt, inferInstance, inferInstance, hint⟩
  -- the pieces as subsets of the space
  let E : ∀ j, C j ≃ₜ (Subtype.val '' C j : Set W) := fun j =>
    IsEmbedding.subtypeVal.homeomorphImage (C j)
  have hfam : Canon.IsComponentFamily S fun j => Subtype.val '' C j := by
    have hne : ∀ j, (C j).Nonempty := fun j =>
      nonempty_coe_sort.1 (htype0 j).connectedSpace.toNonempty
    have hcomp : ∀ j, ∀ x ∈ C j, connectedComponent x = C j := fun j x hx => by
      have hconn : IsConnected (C j) := isConnected_iff_connectedSpace.2 (htype0 j).connectedSpace
      refine Subset.antisymm ?_ (hconn.isPreconnected.subset_connectedComponent hx)
      refine IsClopen.connectedComponent_subset ⟨?_, hopen j⟩ hx
      have hce : C j = (⋃ i ∈ {i | i ≠ j}, C i)ᶜ := by
        ext y
        simp only [mem_compl_iff, mem_iUnion, not_exists]
        refine ⟨fun hy i hi hyi => (hdisj hi).le_bot ⟨hyi, hy⟩, fun hy => ?_⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ y)
        by_cases hij : i = j
        · exact hij ▸ hi
        · exact absurd hi (hy i hij)
      rw [hce]
      exact (isOpen_biUnion fun i _ => hopen i).isClosed_compl
    refine ⟨fun i j hij => ?_, Set.ext fun T => ⟨?_, ?_⟩⟩
    · by_contra hne'
      have hij' : C i = C j := Subtype.val_injective.image_injective hij
      obtain ⟨x, hx⟩ := hne i
      exact (hdisj hne').le_bot ⟨hx, hij' ▸ hx⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨x, hx⟩ := hne j
      exact ⟨x, x.2, by rw [connectedComponentIn_eq_image x.2, hcomp j x hx]⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ (⟨x, hx⟩ : S))
      exact ⟨j, by rw [connectedComponentIn_eq_image hx, hcomp j _ hj]⟩
  have hor : Canon.IsOrientableManifold 2 S :=
    Canon.isOrientableManifold_of_pieces
      (Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hint) C hopen hdisj
      hcover fun j => (htype0 j).isSurfaceOfType.orientable
  obtain ⟨γ, hγ, hsum⟩ := h.exists_sum_of_partition C hopen hdisj hcover
  refine ⟨⟨hW, ⟨hScl, hor, h2⟩, k, _,
    fun j => Canon.singularHomologyMap 2 ⟨E j, (E j).continuous⟩
      (otherHomologyEquiv 2 (C j) (γ j)), hfam,
    fun j => ((hγ j).isFundamentalClass_other (htype0 j)).map_homeomorph (E j), ?_⟩, ?_⟩
  · refine (congrArg _ hsum).trans ((map_sum (otherHomologyEquiv 2 W).toAddMonoidHom _ _).trans
      (Finset.sum_congr rfl fun j _ => ?_))
    rw [← Canon.singularHomologyMap_comp]
    exact otherHomologyEquiv_naturality _ 2 (γ j)
  · refine ⟨k, _, g, n, hfam, fun j => ?_, ?_⟩
    · rw [hn j]
      exact (htype0 j).isSurfaceOfType.of_homeomorph (E j)
    · rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hn j, Surface.chiMinusOfType, Canon.surfaceEulerChar]
      omega

end AlgebraicTopology

namespace Manifold3

open AlgebraicTopology

/-- **The Thurston norms of the two parts of the library agree** at a class whose norm there is attained by
a surface here, in a 3-manifold where surfaces of finite complexity are two-sided. -/
theorem thurstonNorm_eq_of_hasThurstonNorm {W : Type} [TopologicalSpace W]
    (hside : ∀ (S : Set W) (c : ℕ), TopManifold.IsProperSubmanifold 3 2 S →
      Surface.HasChiMinus S c → Canon.IsTwoSided S)
    {α : singularHomology ℤ 2 W} {m : ℕ}
    (hn : Canon.HasThurstonNorm (otherHomologyEquiv 2 W α) (m : ℤ))
    {S : Set W} (hS : TopManifold.IsProperSubmanifold 3 2 S) (hα : IsSurfaceClass S α)
    (hc : Surface.HasChiMinus S m) : thurstonNorm α = (m : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · exact iInf_le_of_le S (iInf_le_of_le m (iInf_le_of_le hS (iInf_le_of_le hα
      (iInf_le_of_le hc le_rfl))))
  · refine le_iInf fun S' => le_iInf fun c => le_iInf fun hS' => le_iInf fun hα' =>
      le_iInf fun hc' => ?_
    have := hn.1.t2Space
    have := hn.1.secondCountable
    obtain ⟨h1, h2⟩ := hα'.representedBySurface
      (Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hn.1.interior_eq_univ)
      hc' (hside S' c hS' hc')
    exact_mod_cast (hn.2.2.2 ⟨S', h1, h2⟩ : (m : ℤ) ≤ c)

end Manifold3

namespace Canon

/-- A class represented by a connected surface is the image of a fundamental class of it. -/
theorem IsRepresentedBySurface.exists_isFundamentalClass {N : Type} [TopologicalSpace N] {S : Set N}
    {α : singularHomology 2 N} (hS : IsConnected S) (hα : IsRepresentedBySurface S α) :
    ∃ c : singularHomology 2 S, IsFundamentalClass 2 S c ∧
      α = singularHomologyMap 2 ⟨Subtype.val, continuous_subtype_val⟩ c := by
  obtain ⟨-, -, k, C, γ, hfam, hγ, rfl⟩ := hα
  obtain ⟨x, hx⟩ := hS.nonempty
  have hCS : ∀ i, C i = S := fun i => by
    obtain ⟨y, hy, hyi⟩ := hfam.2.subset (mem_range_self i)
    rw [← hyi]
    exact hS.isPreconnected.connectedComponentIn hy
  obtain ⟨i, hi⟩ := hfam.2.symm.subset ⟨x, hx, rfl⟩
  have huniq : ∀ j, j = i := fun j => hfam.1 ((hCS j).trans (hCS i).symm)
  rw [Finset.sum_eq_single i (fun j _ hj => absurd (huniq j) hj)
    (fun h => absurd (Finset.mem_univ i) h)]
  refine ⟨_, (hγ i).map_homeomorph (Homeomorph.setCongr (hCS i)), ?_⟩
  rw [← singularHomologyMap_comp]
  rfl

/-- Two classes represented by the same connected surface are equal or opposite. -/
theorem IsRepresentedBySurface.eq_or_eq_neg {N : Type} [TopologicalSpace N] {S : Set N}
    {α β : singularHomology 2 N} (hS : IsConnected S) (hα : IsRepresentedBySurface S α)
    (hβ : IsRepresentedBySurface S β) : β = α ∨ β = -α := by
  obtain ⟨a, ha, rfl⟩ := hα.exists_isFundamentalClass hS
  obtain ⟨b, hb, rfl⟩ := hβ.exists_isFundamentalClass hS
  have : ConnectedSpace S := isConnected_iff_connectedSpace.1 hS
  obtain ⟨n, hn⟩ := ha.bijective.2 b
  obtain ⟨m, hm⟩ := hb.bijective.2 a
  have hmn : m * n = 1 := ha.bijective.1 (show (m * n) • a = (1 : ℤ) • a by
    rw [mul_zsmul, one_zsmul]; exact (congrArg (m • ·) hn).trans hm)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hmn with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact Or.inl (by rw [← hn]; simp)
  · exact Or.inr (by rw [← hn]; simp)

end Canon
