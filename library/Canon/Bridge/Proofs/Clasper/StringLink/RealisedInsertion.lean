/-
Realised braids inserted in boxes by surgery on tree claspers in star charts.
-/
import Canon.Bridge.Proofs.Clasper.Assemble.For
import Canon.Bridge.Proofs.Clasper.CarriedGluing
import Canon.Bridge.Proofs.Clasper.GluingRegluing
import Canon.Bridge.Proofs.Clasper.Model.ForthTame
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Clasper.AEquivalence
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.RealisationObstacles

/-!
# Realised braids as surgery on star chart claspers

A word that is realised in a box by a tree in hairpin charts is inserted, with any obstacles but
all slots, by surgery on a tree clasper in star charts which stays inside the box and off the
obstacles.  It needs maps between the models of the two kinds of claspers, in both directions.

## Main results

* `Canon.SlabTangle.IsRealised.exists_tree_insertion`: the tree in hairpin charts.
* `Canon.SlabTangle.IsRealised.exists_surgery_insertion`: the clasper in star charts.
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon

/-- A tree clasper in hairpin charts has two constituents more than twice its nodes. -/
theorem GraphClasper.IsTree.numConstituents_eq {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold J ∞ M] {o : ManifoldOrientation J M} {G : GraphClasper o}
    (h : G.IsTree) :
    G.numConstituents = 2 * (Finset.univ.filter fun v => G.kind v = .node).card + 2 := by
  have hends : ∀ k : Clasper.Constituent, k.numEnds = 1 + if k = .node then 2 else 0 := by
    rintro (_ | _ | _) <;> rfl
  have hsum := Fintype.card_congr G.endEquiv
  simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, hends,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    ← Finset.sum_filter] at hsum
  have := h.2
  omega

namespace SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {N : ℕ}

open Canon.Clasper in
/-- A realised word is inserted, with any obstacles but all slots, by surgery on an admissible
tree off the obstacles.  The tree has two nodes less than there are slots, and its A-degree counts
them and the slots which are no obstacles. -/
theorem IsRealised.exists_tree_insertion {k : ℕ} {w : BraidWord N} (h : IsRealised k w)
    {obst : Finset (Fin N)} (hobst : obst ≠ Finset.univ) :
    ∃ (X : Fin N → Set V) (G : GraphClasper (standardOrientation 3)) (ψ : V → V),
      IsInsertion obst (BraidGroup.ofWord w) X ∧ G.IsTree ∧ G.IsAdmissible ∧
      G.region ⊆ interior (slotBox N) \ ⋃ p ∈ obst, slot p ∧
      G.IsSimpleFor (⋃ p ∉ obst, slot p) ∧ G.aDegree + obst.card + 2 = 2 * N ∧
      G.IsTamingMap ψ ∧ (∀ i, Disjoint (G.halfEdgeImage i hairpin) (⋃ p : Fin N, slot p)) ∧
      ∀ p, ψ '' slot p = X p := by
  classical
  obtain ⟨T, leaf, φ, Φ, htree, hstrict, -, hreg, ⟨hfor, hsimple⟩, hleaf, hsurj, hmeet, hφ, hΦ,
    hstr⟩ := h
  have hinj : Function.Injective leaf := fun p q e => by
    obtain ⟨x, hx, hxq⟩ := (hmeet q).1
    exact ((hmeet p).2 q x hx (e ▸ hxq)).1.symm
  set s := obst.image leaf with hs'
  have hs : ∀ v ∈ s, T.kind v = .diskLeaf := by
    simp only [hs', Finset.mem_image]
    rintro _ ⟨p, -, rfl⟩
    exact hleaf p
  obtain ⟨q₀, hq₀⟩ : ∃ q, q ∉ obst := by
    by_contra! hne
    exact hobst (Finset.eq_univ_of_forall hne)
  have htree' := htree.asLeaves T hs
  have hadm : (T.asLeaves hs).IsAdmissible := htree.isAdmissible_asLeaves T hs (hleaf q₀)
    fun hm => by
      simp only [hs', Finset.mem_image] at hm
      obtain ⟨p, hp, e⟩ := hm
      exact hq₀ (hinj e ▸ hp)
  obtain ⟨ψ, hψ⟩ := GraphClasper.exists_isTamingMap_of_isAdmissible htree' hadm
  have hring : ∀ v ∈ s, Disjoint (T.constituentChart v '' Constituent.leaf.region)
      (⋃ p : Fin N, slot p) := by
    intro v hv
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hv
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ hm
    obtain ⟨q, hq⟩ := mem_iUnion.1 hm
    linarith [((hmeet p).2 q x hx.1 hq).2, hx.2.out]
  have hcases : ∀ v ∉ s, T.kind v = .diskLeaf →
      ∀ x ∈ Clasper.slab, ∀ q, T.constituentChart v x ∈ slot q → q ∉ obst := by
    intro v hv hk x hx q hq hmem
    obtain ⟨p, rfl⟩ := hsurj v hk
    obtain rfl := ((hmeet p).2 q x hx hq).1
    exact hv (Finset.mem_image_of_mem _ hmem)
  have hoff : Disjoint (T.asLeaves hs).region (⋃ p ∈ obst, slot p) := by
    refine disjoint_left.2 fun y hy hm => ?_
    obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hm
    rcases hy with hy | hy
    · obtain ⟨v, x, hx, rfl⟩ := mem_iUnion.1 hy
      change x ∈ (T.asLeavesKind s v).region at hx
      by_cases hv : v ∈ s
      · rw [show T.asLeavesKind s v = .leaf from if_pos hv] at hx
        exact disjoint_left.1 (hring v hv) (mem_image_of_mem _ hx) (mem_iUnion.2 ⟨q, hyq⟩)
      rw [show T.asLeavesKind s v = T.kind v from if_neg hv] at hx
      by_cases hk : T.kind v = .diskLeaf
      · exact hcases v hv hk x (by rwa [hk] at hx) q hyq hq
      · exact disjoint_left.1 ((hfor.2 v).2 hk) (mem_image_of_mem _ hx) (mem_iUnion.2 ⟨q, hyq⟩)
    · obtain ⟨e, he⟩ := mem_iUnion.1 hy
      exact disjoint_left.1 (hfor.1 e) he (mem_iUnion.2 ⟨q, hyq⟩)
  have hfree : ∀ v ∉ s, T.kind v = .diskLeaf → ∀ x ∈ Clasper.slab,
      (T.constituentChart v x ∈ ⋃ p ∉ obst, slot p ↔ T.constituentChart v x ∈ ⋃ p : Fin N, slot
          p) := by
    intro v hv hk x hx
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨q, -, hq⟩ := mem_iUnion₂.1 h
      exact mem_iUnion.2 ⟨q, hq⟩
    · obtain ⟨q, hq⟩ := mem_iUnion.1 h
      exact mem_iUnion₂.2 ⟨q, hcases v hv hk x hx q hq, hq⟩
  have hhair : ∀ i, Disjoint (T.halfEdgeImage i hairpin) (⋃ p : Fin N, slot p) := fun i =>
    disjoint_left.2 fun y hy => GraphClasper.notMem_halfEdgeImage_hairpin hfor i hy
  -- the two maps differ by a diffeomorphism fixed outside the box
  have hcl : IsClosed ((⋃ p : Fin N, slot p) ∪ (interior (slotBox N))ᶜ) :=
    (isClosed_iUnion_of_finite isClosed_slot).union isOpen_interior.isClosed_compl
  obtain ⟨D, -, hD⟩ := hφ.exists_diffeomorph (GraphClasper.IsTamingMap.of_asLeaves T hs hψ) hcl
    fun i => by
      refine disjoint_union_right.2 ⟨hhair i, (subset_compl_iff_disjoint_right.1 ?_)⟩
      obtain ⟨τ, σ, ⟨-, hτ⟩, -, -⟩ := hφ
      rw [compl_compl, ← (hτ i).2.1]
      exact (coreCircle_subset_range _).trans ((hτ i).1.trans (interior_subset.trans hreg))
  have houtside : ∀ y ∉ slotBox N, D y = y := fun y hy => by
    obtain ⟨-, -, -, -, h₁⟩ := hφ
    obtain ⟨-, -, -, -, h₂⟩ := hψ
    have hyT : y ∉ T.region := fun hm => hy (interior_subset (hreg hm))
    have := hD y (.inr fun hm => hy (interior_subset hm))
    rwa [h₁ y hyT, h₂ y fun hm => hyT (T.region_asLeaves_subset hs hm)] at this
  have hfix : ∀ p ∈ obst, ψ '' slot p = slot p := by
    obtain ⟨-, -, -, -, hout⟩ := hψ
    intro p hp
    refine (image_congr fun y hy => hout y fun hm => ?_).trans (image_id _)
    exact disjoint_left.1 hoff hm (mem_iUnion₂.2 ⟨p, hp, hy⟩)
  refine ⟨fun p => ψ '' slot p, T.asLeaves hs, ψ,
    ⟨w, Φ.trans D, rfl, fun x hx => ?_, fun p => ?_, fun p hp => hfix p hp⟩, htree', hadm,
    fun y hy => ⟨hreg (T.region_asLeaves_subset hs hy), fun hm => disjoint_left.1 hoff hy hm⟩,
    ?_, ?_, hψ, fun i => ?_, fun p => rfl⟩
  · show D (Φ x) = x
    rw [hΦ x hx, houtside x hx]
  · have e : ψ '' slot p = D '' (φ '' slot p) := by
      rw [image_image]
      exact image_congr fun y hy => (hD y (.inl (mem_iUnion.2 ⟨p, hy⟩))).symm
    show ψ '' slot p = (fun x => D (Φ x)) '' _
    rw [e, hstr p, image_image]
  · have hsub : (⋃ p ∉ obst, slot p) ⊆ ⋃ p : Fin N, slot p :=
      iUnion₂_subset fun p _ => subset_iUnion (fun p : Fin N => slot p) p
    refine ⟨T.isFor_asLeaves hs (fun e => (hfor.1 e).mono_right hsub) (fun v hv hk => ?_)
      (fun v hk => ((hfor.2 v).2 hk).mono_right hsub) fun v hv => (hring v hv).mono_right hsub,
      fun v hk => ?_⟩
    · obtain ⟨P, hP, hmem⟩ := (hfor.2 v).1 hk
      exact ⟨P, hP, fun x hx => (hfree v hv hk x hx).trans (hmem x hx)⟩
    · change T.asLeavesKind s v = .diskLeaf at hk
      by_cases hv : v ∈ s
      · rw [show T.asLeavesKind s v = .leaf from if_pos hv] at hk
        exact Constituent.noConfusion hk
      rw [show T.asLeavesKind s v = T.kind v from if_neg hv] at hk
      obtain ⟨P, ⟨hP, hmem⟩, hc⟩ := hsimple v hk
      exact ⟨P, ⟨hP, fun x hx => (hfree v hv hk x hx).trans (hmem x hx)⟩, hc⟩
  · have hdeg := htree.asLeaves_aDegree T hs hstrict
    have hcard : s.card = obst.card := Finset.card_image_of_injective _ hinj
    have hdisk : (Finset.univ.filter fun v => T.kind v = .diskLeaf) =
        Finset.univ.image leaf := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨hsurj v, fun ⟨p, hp⟩ => hp ▸ hleaf p⟩
    have hsum := GraphClasper.IsStrict.card_filter_eq T hstrict
    rw [hdisk, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hsum
    have := htree.numConstituents_eq
    omega
  · exact (hhair i).mono_left (T.halfEdgeImage_asLeaves hs i hairpin).subset

open Canon.Clasper in
/-- **A realised word is inserted by surgery on a clasper in star charts.**  Given maps of the
models of the two parts of the library in both directions, the word is inserted, with any obstacles but all
slots, by surgery on an admissible simple tree clasper inside the box, off the obstacles, whose
A-degree is twice the number of slots without the obstacles and two more. -/
theorem IsRealised.exists_surgery_insertion (m : _root_.Clasper.StarModel)
    {μ : Constituent → _root_.Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)}
    (hm : m.IsCarrying μ)
    (haxis : ∀ p ∈ m.body .diskLeaf,
      (m.bodyMap .diskLeaf p 0 = 0 ∧ m.bodyMap .diskLeaf p 1 = 0) ↔ p.2 = 0)
    (S : _root_.Clasper.ForthModel)
    {k : ℕ} {w : BraidWord N} (h : IsRealised k w)
    {obst : Finset (Fin N)} (hobst : obst ≠ Finset.univ) :
    ∃ (X : Fin N → Set V)
      (G : _root_.Clasper.GraphClasper (Manifold.Orientation.euclidean 3) (⋃ p ∉ obst, slot p))
      (f : V → V) (U : Set V) (κ ν : Fin G.numEdges × Bool → ℝ × ℂ → V),
      IsInsertion obst (BraidGroup.ofWord w) X ∧ G.IsTree ∧ G.IsAdmissible ∧ G.IsSimple ∧
      G.aDegree + obst.card + 2 = 2 * N ∧ G.IsSurgeryTube U κ ∧
      U ⊆ interior (slotBox N) \ ⋃ p ∈ obst, slot p ∧
      (∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ p ∉ K, f p = p) ∧
      _root_.Clasper.IsTubeExchange (Manifold.Orientation.euclidean 3) κ ν f ∧
      ∀ p, f '' slot p = X p := by
  obtain ⟨X, P, ψ, hX, hPt, hPa, hPreg, hPfor, hdeg, hψ, hhair, hψX⟩ :=
    h.exists_tree_insertion hobst
  revert P
  rw [← Manifold.Orientation.toOther_euclidean 3]
  intro P hPt hPa hPreg hPfor hdeg hψ hhair
  set W : Set V := interior (slotBox N) \ ⋃ p ∈ obst, slot p with hW
  obtain ⟨G, U, τ, Φ, e, hGt, hGa, hGs, hGd, -, hU, hUP, hΦ, hΦout, hΦγ, hcarr⟩ :=
    m.exists_starTree hm haxis P hPt hPa hPfor
  have hUW : U ⊆ W := hUP.trans hPreg
  have hfix : ∀ p, p ∈ (⋃ p ∉ obst, slot p) ∨ p ∉ W → Φ p = p := fun p hp =>
    hp.elim (hΦγ p) fun hp => hΦout p fun h => hp (hPreg h)
  obtain ⟨σ, f, gf, K, hK, hKU, hfK⟩ := S.exists_gluing_id_off hGt hGa hU hcarr.link
  -- the closed set on which the maps are compared
  set A : Set V := (⋃ p : Fin N, slot p) ∪ (interior (slotBox N))ᶜ with hA
  have hAcl : IsClosed A :=
    (isClosed_iUnion_of_finite isClosed_slot).union isOpen_interior.isClosed_compl
  obtain ⟨τ₀, σ₀, hτ₀, g₀, hψout⟩ := hψ
  have hAd : ∀ i, Disjoint (P.halfEdgeImage i hairpin) A := fun i => by
    refine disjoint_union_right.2 ⟨hhair i, subset_compl_iff_disjoint_right.1 ?_⟩
    rw [compl_compl, ← (hτ₀.2 i).2.1]
    exact (coreCircle_subset_range _).trans
      ((hτ₀.2 i).1.trans (interior_subset.trans (hPreg.trans sdiff_subset)))
  have hΦA : ∀ x ∈ A, Φ x = x := by
    rintro x (hx | hx)
    · obtain ⟨p, hp⟩ := mem_iUnion.1 hx
      by_cases hpo : p ∈ obst
      · exact hfix x (.inr fun hw => hw.2 (mem_iUnion₂.2 ⟨p, hpo, hp⟩))
      · exact hfix x (.inl (mem_iUnion₂.2 ⟨p, hpo, hp⟩))
    · exact hfix x (.inr fun hw => hx hw.1)
  obtain ⟨σ₁, f₀, gf₀, hf₀⟩ := hcarr.exists_gluing hΦ hτ₀ g₀ hAcl hAd
  obtain ⟨D, -, hD⟩ := gf₀.exists_diffeomorph gf
  have hcore : ∀ x ∈ A, x ∈ (⋃ i, coreCircle (τ i))ᶜ := by
    intro x hx hm
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 hm
    have h2 : Φ (τ i (z, 0)) ∈ coreCircle (Φ ∘ τ i) := ⟨z, rfl⟩
    rw [hcarr.core i, show τ i (z, 0) = x from hz, hΦA x hx] at h2
    exact disjoint_left.1 (hAd _) h2 hx
  have hfA : ∀ x ∈ A, f x = D (ψ x) := fun x hx => by
    rw [← hD x (hcore x hx), hf₀ x (by rwa [hΦA x hx]), hΦA x hx]
  have hout : ∀ x ∉ slotBox N, D x = x := by
    intro x hx
    have hxA : x ∈ A := .inr fun hm => hx (interior_subset hm)
    have h1 := hfA x hxA
    rw [hψout x fun hm => hx (interior_subset (hPreg hm).1),
      hfK x fun hm => hx (interior_subset (hUW (hKU hm)).1)] at h1
    exact h1.symm
  obtain ⟨u, Φ₀, hu, hΦ₀, hXs, -⟩ := hX
  have hslot : ∀ p, f '' slot p = D '' X p := fun p => by
    rw [← hψX p, image_image]
    exact image_congr fun x hx => hfA x (.inl (mem_iUnion.2 ⟨p, hx⟩))
  refine ⟨fun p => f '' slot p, G, f, U, _, fun i => Manifold3.reversedCover (σ i),
    ⟨u, Φ₀.trans D, hu, fun x hx => ?_, fun p => ?_, fun p hp => ?_⟩, hGt, hGa, hGs, hGd ▸ hdeg,
    hU, hUW, ⟨K, hK, hKU, hfK⟩, gf.isFramedSurgery.2, fun p => rfl⟩
  · show D (Φ₀ x) = x
    rw [hΦ₀ x hx, hout x hx]
  · show f '' slot p = (fun x => D (Φ₀ x)) '' _
    rw [hslot, hXs p, image_image]
  · refine (image_congr fun x hx => hfK x fun hm => ?_).trans (image_id _)
    exact (hUW (hKU hm)).2 (mem_iUnion₂.2 ⟨p, hp, hx⟩)

end SlabTangle

end Canon
