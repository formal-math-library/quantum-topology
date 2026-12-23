/-
The orientation of the glued manifold.
-/
import Canon.Lemmas.CassonGordon.Signature.CycleOrientation
import Canon.Lemmas.CassonGordon.Twisted.InteriorChain
import Canon.Lemmas.CassonGordon.Uniqueness.GluedCopies
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.Duality.OrientationGluing

/-!
# The orientation of the glued manifold

Let two manifolds with fundamental chains be glued along copies of a closed manifold which the
chains bound, up to boundaries of chains in the boundary.  The sum of the first chains minus
that of the second ones is, up to such chains, a cycle whose local classes orient the gluing.

## Main results

* `Knot.CassonGordon.SeamGluing.exists_orientation`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Topology AlgebraicTopology

noncomputable section

namespace AlgebraicTopology

/-- An open embedding carries the class of an orientation at a point to that of a chart. -/
theorem exists_chart_isOrientationCycleAt_push {U X : Type} [TopologicalSpace U]
    [TopologicalSpace X] {n : ℕ} {O : singularChain U n → U → Prop} (hO : IsOrientation O)
    {j : C(U, X)} (hj : IsOpenEmbedding j) {c : singularChain U n} {x : U} (h : O c x) :
    ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)),
      j x ∈ e.source ∧ IsOrientationCycleAt (⇑e) (singularChainPush n j c) (j x) := by
  obtain ⟨e, hx, he⟩ := hO x
  have : Nonempty U := ⟨x⟩
  let φ := hj.toOpenPartialHomeomorph
  have hφ : ∀ y, φ.symm (j y) = y := fun y => φ.left_inv (mem_univ y)
  refine ⟨φ.symm.trans e, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨φ.map_source (mem_univ x), by rw [mem_preimage, hφ]; exact hx⟩
  · refine IsOrientationCycleAt.singularChainPush_of_eventually hj.injective ?_ (fun _ _ => rfl)
      (Eventually.of_forall fun y => ?_) ((he x hx c).1 h)
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨φ.map_source (mem_univ x), by rw [mem_preimage, hφ]; exact hx⟩
    · rw [OpenPartialHomeomorph.coe_trans, comp_apply, hφ]

end AlgebraicTopology

namespace Knot.CassonGordon

variable {W W' N : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W']
  [IsManifold (𝓡∂ 4) ∞ W'] [TopologicalSpace N] {X : Type} [TopologicalSpace X]

/-- A map of a manifold with boundary which is open on the interior carries the class of a
fundamental chain at an interior point to that of a chart. -/
theorem exists_chart_isOrientationCycleAt_of_interior [T2Space W]
    {oW : Manifold.Orientation (𝓡∂ 4) W} {z : singularChain W 4}
    (hz : Manifold.IsFundamentalCycle oW z) {j : C(W, X)} (hinj : Injective j)
    (hopen : ∀ A : Set W, IsOpen A → A ⊆ ((𝓡∂ 4).boundary W)ᶜ → IsOpen (j '' A)) {x : W}
    (hx : x ∉ (𝓡∂ 4).boundary W) :
    ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4)),
      j x ∈ e.source ∧ IsOrientationCycleAt (⇑e) (singularChainPush 4 j z) (j x) := by
  obtain ⟨O, hO, hOK⟩ := exists_orientation_interior_restrict (by norm_num) hz
  obtain ⟨c, hc, hzc⟩ := hOK {⟨x, hx⟩} isCompact_singleton
  set U : Set W := ((𝓡∂ 4).boundary W)ᶜ
  have hU : IsOpen U :=
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 4) (n := 1) one_ne_zero).isOpen_compl
  have hemb : IsOpenEmbedding (j.comp (subsetInclusion U)) := by
    refine .of_continuous_injective_isOpenMap (j.comp (subsetInclusion U)).continuous
      (hinj.comp Subtype.val_injective) fun A hA => ?_
    rw [show ⇑(j.comp (subsetInclusion U)) = j ∘ (Subtype.val : U → W) from rfl, image_comp]
    exact hopen _ (hU.isOpenMap_subtype_val A hA) (image_subset_iff.2 fun y _ => y.2)
  obtain ⟨e, he, hce⟩ := exists_chart_isOrientationCycleAt_push hO hemb (hc.2 ⟨x, hx⟩ rfl)
  refine ⟨e, he, hce.of_homologousRel ?_⟩
  have h := hzc.singularChainPush_compl (f := j) hinj
  rw [image_singleton, image_singleton, ← singularChainPush_comp] at h
  exact h.symm

variable {r r' : ℕ} {g : Fin r → C(N, W)} {g' : Fin r' → C(N, W')} (S : SeamGluing g g' X)

/-- **The orientation of the glued manifold**, with the chain which gives it. -/
theorem SeamGluing.exists_orientation_eq [CompactSpace W] [CompactSpace W'] [T2Space W] [T2Space W']
    [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
    (hgr : range (fun x : Fin r × N => g x.1 x.2) = (𝓡∂ 4).boundary W)
    (hgr' : range (fun x : Fin r' × N => g' x.1 x.2) = (𝓡∂ 4).boundary W')
    {oW : Manifold.Orientation (𝓡∂ 4) W} {z : singularChain W 4}
    (hz : Manifold.IsFundamentalCycle oW z)
    {oW' : Manifold.Orientation (𝓡∂ 4) W'} {z' : singularChain W' 4}
    (hz' : Manifold.IsFundamentalCycle oW' z') {zN : singularChain N 3}
    {b : singularChain W 4} (hb : b ∈ singularChainsIn W ((𝓡∂ 4).boundary W) 4)
    {b' : singularChain W' 4} (hb' : b' ∈ singularChainsIn W' ((𝓡∂ 4).boundary W') 4)
    (hzb : singularChainBoundary W 4 z =
      ∑ j, singularChainPush 3 (g j) zN + singularChainBoundary W 4 b)
    (hzb' : singularChainBoundary W' 4 z' =
      ∑ i, singularChainPush 3 (g' i) zN + singularChainBoundary W' 4 b') :
    ∃ zX : singularChain X 4, singularChainBoundary X 4 zX = 0 ∧
      IsOrientation (fun c x => HomologousRel {x}ᶜ zX c) ∧
      (∀ i, ∀ x ∉ (𝓡∂ 4).boundary W, HomologousRel {S.leftCopy i x}ᶜ zX
        (singularChainPush 4 (S.leftCopy i) z)) ∧
      (∀ j, ∀ y ∉ (𝓡∂ 4).boundary W', HomologousRel {S.rightCopy j y}ᶜ zX
        (-singularChainPush 4 (S.rightCopy j) z')) ∧
      zX = ∑ i, singularChainPush 4 (S.leftCopy i) (z - b) -
        ∑ j, singularChainPush 4 (S.rightCopy j) (z' - b') := by
  classical
  set L : Fin r' → singularChain X 4 := fun i => singularChainPush 4 (S.leftCopy i) (z - b)
  set R : Fin r → singularChain X 4 := fun j => singularChainPush 4 (S.rightCopy j) (z' - b')
  have hseam : ∀ i j, (S.leftCopy i).comp (g j) = (S.rightCopy j).comp (g' i) := fun i j =>
    ContinuousMap.ext fun v => (S.left_eq_right_iff _ _ _ _).2 ⟨v, rfl, rfl⟩
  have hmem : ∀ j v, g j v ∈ (𝓡∂ 4).boundary W := fun j v => hgr ▸ mem_range_self (j, v)
  have hmem' : ∀ i v, g' i v ∈ (𝓡∂ 4).boundary W' := fun i v => hgr' ▸ mem_range_self (i, v)
  -- other copies avoid an interior point
  have hleft : ∀ i, ∀ x ∉ (𝓡∂ 4).boundary W, ∀ w i', i' ≠ i →
      S.leftCopy i' w ≠ S.leftCopy i x :=
    fun i x _ w i' hne h => hne (Prod.ext_iff.1 (S.injective_left h)).1
  have hright : ∀ j, ∀ y ∉ (𝓡∂ 4).boundary W', ∀ w j', j' ≠ j →
      S.rightCopy j' w ≠ S.rightCopy j y :=
    fun j y _ w j' hne h => hne (Prod.ext_iff.1 (S.injective_right h)).1
  have hlr : ∀ i x, x ∉ (𝓡∂ 4).boundary W → ∀ j y, S.rightCopy j y ≠ S.leftCopy i x :=
    fun i x hx j y h => by
      obtain ⟨v, rfl, -⟩ := (S.left_eq_right_iff _ _ _ _).1 h.symm
      exact hx (hmem j v)
  have hrl : ∀ j y, y ∉ (𝓡∂ 4).boundary W' → ∀ i x, S.leftCopy i x ≠ S.rightCopy j y :=
    fun j y hy i x h => by
      obtain ⟨v, -, rfl⟩ := (S.left_eq_right_iff _ _ _ _).1 h
      exact hy (hmem' i v)
  have hin : ∀ i, ∀ x ∉ (𝓡∂ 4).boundary W, HomologousRel {S.leftCopy i x}ᶜ
      (∑ i, L i - ∑ j, R j) (singularChainPush 4 (S.leftCopy i) z) := fun i x hx => by
    refine HomologousRel.symm (HomologousRel.of_sub (HomologousRel.of_mem ?_))
    rw [← Finset.sum_erase_add _ L (Finset.mem_univ i),
      show L i = singularChainPush 4 (S.leftCopy i) z - singularChainPush 4 (S.leftCopy i) b from
        map_sub _ _ _,
      show ∀ A P Q B : singularChain X 4, A + (P - Q) - B - P = A - Q - B from
        fun A P Q B => by abel]
    refine sub_mem (sub_mem (Submodule.sum_mem _ fun i' hi' => ?_) ?_)
      (Submodule.sum_mem _ fun j _ => ?_)
    · exact singularChainPush_mem_singularChainsIn_of_forall 4 _
        (fun w => hleft i x hx w i' (Finset.ne_of_mem_erase hi')) _
    · exact singularChainPush_mem_singularChainsIn 4 (S.leftCopy i) (T := {S.leftCopy i x}ᶜ)
        (fun w hw (h : S.leftCopy i w = S.leftCopy i x) =>
          hx ((show w = x from (Prod.ext_iff.1 (S.injective_left h)).2) ▸ hw)) hb
    · exact singularChainPush_mem_singularChainsIn_of_forall 4 _ (hlr i x hx j) _
  have hin' : ∀ j, ∀ y ∉ (𝓡∂ 4).boundary W', HomologousRel {S.rightCopy j y}ᶜ
      (∑ i, L i - ∑ j, R j) (-singularChainPush 4 (S.rightCopy j) z') := fun j y hy => by
    refine HomologousRel.symm (HomologousRel.of_sub (HomologousRel.of_mem ?_))
    rw [← Finset.sum_erase_add _ R (Finset.mem_univ j),
      show R j = singularChainPush 4 (S.rightCopy j) z' - singularChainPush 4 (S.rightCopy j) b'
        from map_sub _ _ _,
      show ∀ A P Q B : singularChain X 4, A - (B + (P - Q)) - -P = A - B + Q from
        fun A P Q B => by abel]
    refine add_mem (sub_mem (Submodule.sum_mem _ fun i _ => ?_)
      (Submodule.sum_mem _ fun j' hj' => ?_)) ?_
    · exact singularChainPush_mem_singularChainsIn_of_forall 4 _ (hrl j y hy i) _
    · exact singularChainPush_mem_singularChainsIn_of_forall 4 _
        (fun w => hright j y hy w j' (Finset.ne_of_mem_erase hj')) _
    · exact singularChainPush_mem_singularChainsIn 4 (S.rightCopy j) (T := {S.rightCopy j y}ᶜ)
        (fun w hw (h : S.rightCopy j w = S.rightCopy j y) =>
          hy ((show w = y from (Prod.ext_iff.1 (S.injective_right h)).2) ▸ hw)) hb'
  have hd : singularChainBoundary X 4 (∑ i, L i - ∑ j, R j) = 0 := by
    simp only [L, R, map_sub, map_sum, singularChainBoundary_singularChainPush, hzb, hzb',
      map_add, add_sub_cancel_right, ← singularChainPush_comp, hseam]
    rw [sub_eq_zero, Finset.sum_comm]
  set D : Set X := {p | (∃ i, ∃ x ∉ (𝓡∂ 4).boundary W, S.leftCopy i x = p) ∨
    ∃ j, ∃ y ∉ (𝓡∂ 4).boundary W', S.rightCopy j y = p}
  -- the seam has no interior
  have hD : Dense D := by
    refine dense_iff_inter_open.2 fun A hA ⟨p, hp⟩ => ?_
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hout : ∀ q ∈ A, q ∉ D := fun q hq hqD => (hne.subset ⟨hq, hqD⟩ : q ∈ (∅ : Set X))
    obtain ⟨v, rfl⟩ : ∃ v, S.collar (0, v) = p := by
      rcases S.range_union.ge (mem_univ p) with ⟨⟨i, x⟩, rfl⟩ | ⟨⟨j, y⟩, rfl⟩
      · obtain ⟨⟨j, w⟩, rfl⟩ := hgr.ge (not_not.1 fun h => hout _ hp (Or.inl ⟨i, x, h, rfl⟩))
        exact ⟨(i, j, w), S.collar_zero _⟩
      · obtain ⟨⟨i, w⟩, rfl⟩ := hgr'.ge (not_not.1 fun h => hout _ hp (Or.inr ⟨j, y, h, rfl⟩))
        exact ⟨(i, j, w), (S.collar_zero (i, j, w)).trans
          ((S.left_eq_right_iff _ _ _ _).2 ⟨w, rfl, rfl⟩)⟩
    have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ), S.collar (t, v) ∈ A :=
      ((S.collar.continuous.comp (Continuous.prodMk_left v)).tendsto' 0 _ rfl).eventually
        (hA.mem_nhds hp) |>.filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ht, htA⟩ := (eventually_nhdsWithin_of_forall (s := Iio (0 : ℝ))
      (fun t ht => ht)).and hev |>.exists
    obtain ⟨x, hx, he⟩ := S.collar_neg t ht v
    exact hout _ htA (Or.inl ⟨v.1, x, hx, he.symm⟩)
  refine ⟨∑ i, L i - ∑ j, R j, hd, isOrientation_of_cycle (by norm_num)
    (fun x => ⟨chartAt _ x, mem_chart_source _ x⟩) hd hD ?_, hin, hin', rfl⟩
  rintro _ (⟨i, x, hx, rfl⟩ | ⟨j, y, hy, rfl⟩)
  · obtain ⟨e, he, hce⟩ := exists_chart_isOrientationCycleAt_of_interior hz
      (j := S.leftCopy i) (fun _ _ h => (Prod.ext_iff.1 (S.injective_left h)).2) (fun A hA hAs => by
        have := S.isOpen_image_left ({i} ×ˢ A) ((isOpen_discrete _).prod hA)
          (prod_mono (subset_univ _) hAs)
        rwa [singleton_prod, image_image] at this) hx
    exact ⟨e, he, hce.of_homologousRel (hin i x hx).symm⟩
  · obtain ⟨e, he, hce⟩ := exists_chart_isOrientationCycleAt_of_interior hz'
      (j := S.rightCopy j) (fun _ _ h => (Prod.ext_iff.1 (S.injective_right h)).2)
      (fun A hA hAs => by
        have := S.isOpen_image_right ({j} ×ˢ A) ((isOpen_discrete _).prod hA)
          (prod_mono (subset_univ _) hAs)
        rwa [singleton_prod, image_image] at this) hy
    obtain ⟨Rf, hRR, hdet⟩ := exists_linearIsometryEquiv_det_neg (n := 4) (by norm_num)
    refine ⟨e.transHomeomorph Rf.toHomeomorph, he, IsOrientationCycleAt.of_homologousRel
      ((isOrientationCycleAt_transHomeomorph_iff_neg (e := e) hRR hdet he _).2 ?_)
      (hin' j y hy).symm⟩
    rwa [neg_neg]

/-- **The orientation of the glued manifold.** -/
theorem SeamGluing.exists_orientation [CompactSpace W] [CompactSpace W'] [T2Space W] [T2Space W']
    [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
    (hgr : range (fun x : Fin r × N => g x.1 x.2) = (𝓡∂ 4).boundary W)
    (hgr' : range (fun x : Fin r' × N => g' x.1 x.2) = (𝓡∂ 4).boundary W')
    {oW : Manifold.Orientation (𝓡∂ 4) W} {z : singularChain W 4}
    (hz : Manifold.IsFundamentalCycle oW z)
    {oW' : Manifold.Orientation (𝓡∂ 4) W'} {z' : singularChain W' 4}
    (hz' : Manifold.IsFundamentalCycle oW' z') {zN : singularChain N 3}
    {b : singularChain W 4} (hb : b ∈ singularChainsIn W ((𝓡∂ 4).boundary W) 4)
    {b' : singularChain W' 4} (hb' : b' ∈ singularChainsIn W' ((𝓡∂ 4).boundary W') 4)
    (hzb : singularChainBoundary W 4 z =
      ∑ j, singularChainPush 3 (g j) zN + singularChainBoundary W 4 b)
    (hzb' : singularChainBoundary W' 4 z' =
      ∑ i, singularChainPush 3 (g' i) zN + singularChainBoundary W' 4 b') :
    ∃ zX : singularChain X 4, singularChainBoundary X 4 zX = 0 ∧
      IsOrientation (fun c x => HomologousRel {x}ᶜ zX c) ∧
      (∀ i, ∀ x ∉ (𝓡∂ 4).boundary W, HomologousRel {S.leftCopy i x}ᶜ zX
        (singularChainPush 4 (S.leftCopy i) z)) ∧
      ∀ j, ∀ y ∉ (𝓡∂ 4).boundary W', HomologousRel {S.rightCopy j y}ᶜ zX
        (-singularChainPush 4 (S.rightCopy j) z') :=
  let ⟨zX, h1, h2, h3, h4, _⟩ := S.exists_orientation_eq hgr hgr' hz hz' hb hb' hzb hzb'
  ⟨zX, h1, h2, h3, h4⟩

end Knot.CassonGordon
