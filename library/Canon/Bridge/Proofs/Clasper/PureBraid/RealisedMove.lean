/-
A realised braid is put in a ball by a simple move of links.
-/
import Canon.Bridge.Proofs.Clasper.Assemble.For
import Canon.Bridge.Proofs.Clasper.CarriedGluing
import Canon.Bridge.Proofs.Clasper.GluingRegluing
import Canon.Bridge.Proofs.Clasper.Model.ForthTame
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Clasper.CMove
import Canon.Lemmas.Clasper.ClasperSum
import Canon.Lemmas.Clasper.CompositionMove
import Canon.Lemmas.Clasper.Link
import Canon.Lemmas.Clasper.SurgeryLink
import Canon.Lemmas.Manifold.RightInverseCorners
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.CkMoveVassiliev
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.RealisationObstacles

/-!
# Realised braids as simple moves

A word on `N + 2` slots which a tree with `N` nodes realises is, up to a diffeomorphism fixed
outside the box, what surgery on a simple strict tree clasper of degree `N + 1` makes of the
straight slots.  An open embedding of space pushes the clasper into any manifold, so a link which
crosses the image of the box in straight slots has a simple `C_(N+1)`-move to one which crosses
it in the word.

## Main results

* `Canon.SlabTangle.IsRealised.exists_simple_surgery`
* `Clasper.Link.exists_isSimpleCMove_of_isRealised`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.SlabTangle

open Canon.Clasper (hairpin)

variable {N : ℕ}

/-- A realised word is, up to a diffeomorphism fixed outside the box, the effect on the straight
slots of surgery on a simple strict tree clasper inside the box of degree one more than its
nodes. -/
theorem IsRealised.exists_simple_surgery (m : _root_.Clasper.StarModel)
    {μ : Clasper.Constituent → _root_.Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)}
    (hm : m.IsCarrying μ)
    (haxis : ∀ p ∈ m.body .diskLeaf,
      (m.bodyMap .diskLeaf p 0 = 0 ∧ m.bodyMap .diskLeaf p 1 = 0) ↔ p.2 = 0)
    (S : _root_.Clasper.ForthModel) {w : BraidWord (N + 2)} (h : IsRealised N w) :
    ∃ (G : _root_.Clasper.GraphClasper (Manifold.Orientation.euclidean 3)
        (⋃ p : Fin (N + 2), slot p))
      (f : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (U : Set (EuclideanSpace ℝ (Fin
          3))) (κ ν : Fin G.numEdges × Bool → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3)))
      (Φ : (EuclideanSpace ℝ (Fin 3)) ≃ₘ⟮𝓡 3, 𝓡 3⟯ (EuclideanSpace ℝ (Fin 3))),
      G.IsTree ∧ G.IsStrict ∧ G.IsSimple ∧ G.degree = N + 1 ∧ G.IsSurgeryTube U κ ∧
      U ⊆ interior (slotBox (N + 2)) ∧ (∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ p ∉ K, f p = p) ∧
      _root_.Clasper.IsTubeExchange (Manifold.Orientation.euclidean 3) κ ν f ∧
      (∀ x ∉ slotBox (N + 2), Φ x = x) ∧
      ∀ p, f '' slot p = Φ '' (BraidWord.strand w p '' Icc (-1) 2) := by
  classical
  obtain ⟨T, leaf, φ, Φ₀, htree, hstrict, -, hreg, hsimple, hleaf, hsurj, hmeet, hφ, hΦ₀,
    hstr⟩ := h
  have hinj : Injective leaf := fun p q e => by
    obtain ⟨x, hx, hxq⟩ := (hmeet q).1
    exact ((hmeet p).2 q x hx (e ▸ hxq)).1.symm
  have hnodes : T.numNodes = N := by
    have hdisk : (Finset.univ.filter fun v => T.kind v = .diskLeaf) =
        Finset.univ.image leaf := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨hsurj v, fun ⟨p, hp⟩ => hp ▸ hleaf p⟩
    have := GraphClasper.IsTree.card_diskLeaves htree hstrict
    rw [hdisk, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hhair : ∀ i, Disjoint (T.halfEdgeImage i hairpin) (⋃ p : Fin (N + 2), slot p) := fun i =>
    disjoint_left.2 fun y hy => GraphClasper.notMem_halfEdgeImage_hairpin hsimple.1 i hy
  revert T
  rw [← Manifold.Orientation.toOther_euclidean 3]
  intro P leaf htree hstrict hreg hsimple hleaf hsurj hmeet hφ hinj hnodes hhair
  obtain ⟨G, U, τ, Φ, e, hGt, hGa, hGs, -, hGd, hU, hUP, hΦ, hΦout, hΦγ, hcarr⟩ :=
    m.exists_starTree hm haxis P htree hstrict.1 hsimple
  obtain ⟨hGS, hdeg⟩ := hGd hstrict
  obtain ⟨σ, f, gf, K, hK, hKU, hfK⟩ := S.exists_gluing_id_off hGt hGa hU hcarr.link
  -- the closed set on which the maps are compared
  set A : Set (EuclideanSpace ℝ (Fin 3)) := (⋃ p : Fin (N + 2), slot p) ∪ (interior (slotBox (N +
      2)))ᶜ with hA
  have hAcl : IsClosed A :=
    (isClosed_iUnion_of_finite isClosed_slot).union isOpen_interior.isClosed_compl
  obtain ⟨τ₀, σ₀, hτ₀, g₀, hφout⟩ := hφ
  have hAd : ∀ i, Disjoint (P.halfEdgeImage i hairpin) A := fun i => by
    refine disjoint_union_right.2 ⟨hhair i, subset_compl_iff_disjoint_right.1 ?_⟩
    rw [compl_compl, ← (hτ₀.2 i).2.1]
    exact (coreCircle_subset_range _).trans ((hτ₀.2 i).1.trans (interior_subset.trans hreg))
  have hΦA : ∀ x ∈ A, Φ x = x := by
    rintro x (hx | hx)
    · exact hΦγ x hx
    · exact hΦout x fun hm => hx (hreg hm)
  obtain ⟨σ₁, f₀, gf₀, hf₀⟩ := hcarr.exists_gluing hΦ hτ₀ g₀ hAcl hAd
  obtain ⟨D, -, hD⟩ := gf₀.exists_diffeomorph gf
  have hcore : ∀ x ∈ A, x ∈ (⋃ i, coreCircle (τ i))ᶜ := by
    intro x hx hm
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 hm
    have h2 : Φ (τ i (z, 0)) ∈ coreCircle (Φ ∘ τ i) := ⟨z, rfl⟩
    rw [hcarr.core i, show τ i (z, 0) = x from hz, hΦA x hx] at h2
    exact disjoint_left.1 (hAd _) h2 hx
  have hfA : ∀ x ∈ A, f x = D (φ x) := fun x hx => by
    rw [← hD x (hcore x hx), hf₀ x (by rwa [hΦA x hx]), hΦA x hx]
  have hout : ∀ x ∉ slotBox (N + 2), D x = x := by
    intro x hx
    have hxA : x ∈ A := .inr fun hm => hx (interior_subset hm)
    have h1 := hfA x hxA
    rw [hφout x fun hm => hx (interior_subset (hreg hm)),
      hfK x fun hm => hx (interior_subset (hreg (hUP (hKU hm))))] at h1
    exact h1.symm
  refine ⟨G, f, U, _, fun i => Manifold3.reversedCover (σ i), Φ₀.trans D, hGt, hGS, hGs,
    ?_, hU, hUP.trans hreg, ⟨K, hK, hKU, hfK⟩, gf.isFramedSurgery.2, fun x hx => ?_, fun p => ?_⟩
  · rw [hdeg, P.treeDegree_eq htree.1, hnodes]
  · show D (Φ₀ x) = x
    rw [hΦ₀ x hx, hout x hx]
  · rw [Diffeomorph.coe_trans, image_comp, ← hstr p, image_image D φ]
    exact image_congr fun x hx => hfA x (.inl (mem_iUnion.2 ⟨p, hx⟩))

end Canon.SlabTangle

namespace Clasper

open Canon.SlabTangle (slot slotBox IsRealised)

/-- A clasper in an open set keeps its properties when read for a set with the same points there. -/
theorem GraphClasper.exists_isSurgeryMap_of_inter_eq {A B : Set (EuclideanSpace ℝ (Fin 3))} {W :
    Set (EuclideanSpace ℝ (Fin 3))}
    (hAB : ∀ x ∈ W, (x ∈ B ↔ x ∈ A)) {G : GraphClasper (Manifold.Orientation.euclidean 3) A}
    {f : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))} {U : Set (EuclideanSpace ℝ (Fin
        3))} {κ ν : Fin G.numEdges × Bool → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))}
    (hκ : G.IsSurgeryTube U κ) (hUW : U ⊆ W) {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact
        K) (hKU : K ⊆ U)
    (hfK : ∀ p ∉ K, f p = p)
    (hex : IsTubeExchange (Manifold.Orientation.euclidean 3) κ ν f) :
    ∃ G' : GraphClasper (Manifold.Orientation.euclidean 3) B, G'.IsSurgeryMap f ∧
      G'.numNodes = G.numNodes ∧ (G.IsTree → G'.IsTree) ∧ (G.IsStrict → G'.IsStrict) ∧
      (G.IsSimple → G'.IsSimple) := by
  have hint : ∀ x ∈ W, (id x : (EuclideanSpace ℝ (Fin 3))) ∈ (𝓡 3).interior (EuclideanSpace ℝ (Fin
      3)) := fun x _ =>
    BoundarylessManifold.isInteriorPoint (I := 𝓡 3) (x := x)
  set G' := G.mapOn (Manifold.Orientation.euclidean 3) B id W ⟨U, κ, hκ, hUW⟩
    (fun x _ => contMDiffAt_id) (injOn_id W)
    (fun x _ => Manifold.Orientation.preservesAt_id _ x) hint hAB
  have hc : G'.carrier = G.carrier :=
    (G.carrier_mapOn _ _ _ _ _ _).trans (image_id _)
  have hd : ∀ d : Fin G.numDiskLeaves, G'.diskLeaf d = G.diskLeaf d := fun d => image_id _
  refine ⟨G', GraphClasper.isSurgeryMap_iff_exists_isTubeExchange.2
    ⟨id '' U, fun x => id ∘ κ x, ν, hκ.mapOn _ _ _ _ _ hUW,
      ⟨K, hK, by rwa [image_id], hfK⟩, hex⟩, rfl, fun hT => ?_, fun hS => ⟨fun y hy => ?_, hS.2⟩,
    fun hS d => ?_⟩
  · refine ⟨hc ▸ hT.1, ?_⟩
    have e : ((⋃ v, G'.node v) ∪ ⋃ e, G'.edge e) = (⋃ v, G.node v) ∪ ⋃ e, G.edge e :=
      congrArg₂ (· ∪ ·) (iUnion_congr fun v => image_id _) (iUnion_congr fun e => image_id _)
    rw [e]
    exact hT.2
  · rw [hc] at hy ⊢
    obtain ⟨d, hd'⟩ := hS.1 y hy
    exact ⟨d, (hd d).trans_subset hd'⟩
  · obtain ⟨x, hx⟩ := hS d
    refine ⟨x, ?_⟩
    rw [hd d, ← hx]
    ext y
    refine and_congr_right fun hy => hAB y (hUW (hκ.carrier_subset_tube ?_))
    exact Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨d, hy⟩)))

namespace Link

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M
    : Type*}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold J ∞ M] {a c N : ℕ}
  {P : Fin a × Bool → M} {o : Manifold.Orientation J M}

/-- **A realised word is put in a ball by a simple move.**  A link crossing the image of the box
in straight slots under an open embedding of space has a simple move to one crossing it in the
word, moved by a diffeomorphism of the box that does not depend on the embedding, and equal to
the first outside. -/
theorem exists_isSimpleCMove_of_isRealised (m : StarModel)
    {μ : Canon.Clasper.Constituent → SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)}
    (hm : m.IsCarrying μ)
    (haxis : ∀ p ∈ m.body .diskLeaf,
      (m.bodyMap .diskLeaf p 0 = 0 ∧ m.bodyMap .diskLeaf p 1 = 0) ↔ p.2 = 0)
    (S : ForthModel) {w : Canon.BraidWord (N + 2)} (h : IsRealised N w) :
    ∃ Φ : (EuclideanSpace ℝ (Fin 3)) ≃ₘ⟮𝓡 3, 𝓡 3⟯ (EuclideanSpace ℝ (Fin 3)), (∀ x ∉ slotBox (N +
        2), Φ x = x) ∧
      ∀ {j : (EuclideanSpace ℝ (Fin 3)) → M}, IsOpenEmbedding j → ContMDiff (𝓡 3) J ∞ j →
        (Manifold.Orientation.euclidean 3).Preserves o j →
        ∀ γ : Link J M P c,
          γ.carrier ∩ j '' slotBox (N + 2) = j '' ⋃ p : Fin (N + 2), slot p →
          ∃ γ₁ : Link J M P c, γ.IsSimpleCMove o (N + 1) γ₁ ∧
            γ₁.carrier = (γ.carrier \ j '' slotBox (N + 2)) ∪
              j '' ⋃ p, Φ '' (Canon.BraidWord.strand w p '' Icc (-1) 2) ∧
            (∀ i t, γ.arc i t ∉ j '' slotBox (N + 2) → γ₁.arc i t = γ.arc i t) ∧
            ∀ i s, γ.toFun i s ∉ j '' slotBox (N + 2) → γ₁.toFun i s = γ.toFun i s := by
  obtain ⟨G, f, U, κ, ν, Φ, hT, hS, hs, hdeg, hκ, hU, ⟨K, hK, hKU, hfK⟩, hex, hΦ, hfX⟩ :=
    h.exists_simple_surgery m hm haxis S
  refine ⟨Φ, hΦ, fun {j} hj hjs hor γ hγ => ?_⟩
  have hbox : ∀ x ∈ interior (slotBox (N + 2)),
      (x ∈ j ⁻¹' γ.carrier ↔ x ∈ ⋃ p : Fin (N + 2), slot p) := fun x hx => by
    rw [← hj.injective.mem_set_image (s := ⋃ p : Fin (N + 2), slot p), ← hγ]
    exact (and_iff_left (mem_image_of_mem j (interior_subset hx))).symm
  obtain ⟨G₁, hG₁, hn₁, hT₁, hS₁, hs₁⟩ :=
    GraphClasper.exists_isSurgeryMap_of_inter_eq hbox hκ hU hK hKU hfK hex
  have hbij : ∀ q, Bijective (mfderiv (𝓡 3) J j q) := fun q =>
    Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hor q)
  have hk : ∀ q ∈ (𝓡 3).interior (EuclideanSpace ℝ (Fin 3)), ContMDiffAt J (𝓡 3) ∞ (invFun j) (j q)
      ∧
      invFun j (j q) = q ∧ ∀ᶠ z in 𝓝 (j q), j (invFun j z) = z := fun q _ =>
    ⟨Manifold.contMDiffAt_of_comp_eventuallyEq_of_corners (f := j) (f' := id) (by simp) (hjs q)
        (hbij q) contMDiffAt_id (Eventually.of_forall (leftInverse_invFun hj.injective)),
      leftInverse_invFun hj.injective q,
      eventually_of_mem (hj.isOpen_range.mem_nhds (mem_range_self q)) fun z hz => invFun_eq hz⟩
  obtain ⟨G', hG', -, -, ⟨hT', hS', hs'⟩, hn'⟩ :=
    GraphClasper.exists_isSurgeryMap_image hG₁ hjs hj.isEmbedding (fun q _ => hor q)
      (fun q _ => (hjs.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
        (hbij q).2 BoundarylessManifold.isInteriorPoint)
      hk (γ' := γ.carrier) (fun q _ => Iff.rfl)
  obtain ⟨γ₁, hγ₁, harc, hcirc⟩ := exists_isSurgery_of_isSurgeryMap hG'
  set g : M → M := extend j (j ∘ f) id
  have hgj : ∀ x, g (j x) = j (f x) := fun x => hj.injective.extend_apply _ _ x
  have hfbox : ∀ x ∉ slotBox (N + 2), f x = x := fun x hx =>
    hfK x fun hm => hx (interior_subset (hU (hKU hm)))
  have hgout : ∀ y ∉ j '' slotBox (N + 2), g y = y := by
    intro y hy
    by_cases hr : y ∈ range j
    · obtain ⟨x, rfl⟩ := hr
      rw [hgj, hfbox x fun hx => hy (mem_image_of_mem j hx)]
    · exact extend_apply' _ _ _ hr
  refine ⟨γ₁, ⟨G', γ₁, hT' (hT₁ hT), hS' (hS₁ hS), hs' (hs₁ hs), ?_, hγ₁, Equivalent.refl _⟩, ?_,
    fun i t ht => (harc i t).trans (hgout _ ht), fun i s hs => (hcirc i s).trans (hgout _ hs)⟩
  · rw [GraphClasper.degree, hn', hn₁]
    exact hdeg
  have hcar : γ₁.carrier = g '' γ.carrier := by
    unfold carrier Knot.Link.carrier
    rw [image_union, image_iUnion, image_iUnion]
    exact congrArg₂ (· ∪ ·)
      (iUnion_congr fun i => (congrArg range (funext (harc i))).trans (range_comp g (γ.arc i)))
      (iUnion_congr fun i => (congrArg range (funext (hcirc i))).trans (range_comp g (γ.toFun i)))
  rw [hcar]
  conv_lhs => rw [← sdiff_union_inter γ.carrier (j '' slotBox (N + 2))]
  rw [image_union, hγ, image_congr fun y hy => hgout y hy.2, image_id', image_image]
  congr 1
  simp only [hgj, image_iUnion, ← hfX, image_image]

end Link

end Clasper
