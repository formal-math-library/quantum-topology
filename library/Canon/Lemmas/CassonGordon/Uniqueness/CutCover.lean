/-
Covers of a gluing, cut along the seam.
-/
import Canon.Lemmas.CassonGordon.Signature.Cut
import Canon.Lemmas.CassonGordon.Signature.InducedPiece
import Canon.Lemmas.CassonGordon.Signature.TubePush
import Canon.Lemmas.CassonGordon.Uniqueness.GluedCocycle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Covers of a gluing, cut along the seam

Over the gluing of copies of two manifolds along their boundaries let a finite abelian group act on
a covering by maps over the identity, keeping an orientation.  A slide of the collar lifts to the
covering and pushes a neighbourhood of the seam into the first copies, so each weighted signature
of the covering is the sum of those of the parts over the interiors of the copies.

## Main results

* `Knot.CassonGordon.SeamGluing.signatureOn_weighted_of_cover`.
-/

open scoped Manifold Topology unitInterval Pointwise
open Set Function Topology AlgebraicTopology

noncomputable section

namespace Knot.CassonGordon.SeamGluing

variable {W W' N : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W'] [TopologicalSpace N]
  {r r' : ℕ} {g : Fin r → C(N, W)} {g' : Fin r' → C(N, W')} {X : Type} [TopologicalSpace X]
  (S : SeamGluing g g' X)

/-- The part of a first copy off the seam is open. -/
theorem isOpen_image_leftCopy_interior [CompactSpace W'] [T2Space X]
    (hgr : range (fun x : Fin r × N => g x.1 x.2) = (𝓡∂ 4).boundary W) (i : Fin r') :
    IsOpen (S.leftCopy i '' ((𝓡∂ 4).boundary W)ᶜ) := by
  have hb : (𝓡∂ 4).boundary W = S.leftCopy i ⁻¹' range S.right := by
    ext x
    refine ⟨fun hx => ?_, fun ⟨⟨j, y⟩, hy⟩ => ?_⟩
    · obtain ⟨⟨j, v⟩, rfl⟩ := hgr.ge hx
      exact ⟨(j, g' i v), ((S.left_eq_right_iff _ _ _ _).2 ⟨v, rfl, rfl⟩).symm⟩
    · obtain ⟨v, rfl, -⟩ := (S.left_eq_right_iff _ _ _ _).1 hy.symm
      exact hgr ▸ mem_range_self (j, v)
  have hA : IsOpen (({i} : Set (Fin r')) ×ˢ ((𝓡∂ 4).boundary W)ᶜ) := by
    rw [hb]
    exact (isOpen_discrete _).prod
      ((isCompact_range S.right.continuous).isClosed.preimage
        (S.leftCopy i).continuous).isOpen_compl
  have h := S.isOpen_image_left _ hA (prod_mono (subset_univ _) Subset.rfl)
  rwa [singleton_prod, image_image] at h

/-- The part of a second copy off the seam is open. -/
theorem isOpen_image_rightCopy_interior [CompactSpace W] [T2Space X]
    (hgr' : range (fun x : Fin r' × N => g' x.1 x.2) = (𝓡∂ 4).boundary W') (j : Fin r) :
    IsOpen (S.rightCopy j '' ((𝓡∂ 4).boundary W')ᶜ) := by
  have hb : (𝓡∂ 4).boundary W' = S.rightCopy j ⁻¹' range S.left := by
    ext y
    refine ⟨fun hy => ?_, fun ⟨⟨i, x⟩, hx⟩ => ?_⟩
    · obtain ⟨⟨i, v⟩, rfl⟩ := hgr'.ge hy
      exact ⟨(i, g j v), (S.left_eq_right_iff _ _ _ _).2 ⟨v, rfl, rfl⟩⟩
    · obtain ⟨v, -, rfl⟩ := (S.left_eq_right_iff _ _ _ _).1 hx
      exact hgr' ▸ mem_range_self (i, v)
  have hA : IsOpen (({j} : Set (Fin r)) ×ˢ ((𝓡∂ 4).boundary W')ᶜ) := by
    rw [hb]
    exact (isOpen_discrete _).prod
      ((isCompact_range S.left.continuous).isClosed.preimage
        (S.rightCopy j).continuous).isOpen_compl
  have h := S.isOpen_image_right _ hA (prod_mono (subset_univ _) Subset.rfl)
  rwa [singleton_prod, image_image] at h

/-- The copies off the seam and the middle of the collar cover. -/
theorem mem_interior_or_collar
    (hgr : range (fun x : Fin r × N => g x.1 x.2) = (𝓡∂ 4).boundary W)
    (hgr' : range (fun x : Fin r' × N => g' x.1 x.2) = (𝓡∂ 4).boundary W') (x : X) :
    (∃ i, x ∈ S.leftCopy i '' ((𝓡∂ 4).boundary W)ᶜ) ∨
      (∃ j, x ∈ S.rightCopy j '' ((𝓡∂ 4).boundary W')ᶜ) ∨
      x ∈ S.collar '' (Ioo (-1 : ℝ) 1 ×ˢ univ) := by
  rcases S.range_union.ge (mem_univ x) with ⟨⟨i, w⟩, rfl⟩ | ⟨⟨j, w⟩, rfl⟩
  · by_cases hw : w ∈ (𝓡∂ 4).boundary W
    · obtain ⟨⟨j, v⟩, rfl⟩ := hgr.ge hw
      exact Or.inr (Or.inr ⟨(0, (i, j, v)), ⟨⟨by norm_num, by norm_num⟩, trivial⟩,
        S.collar_zero _⟩)
    · exact Or.inl ⟨i, w, hw, rfl⟩
  · by_cases hw : w ∈ (𝓡∂ 4).boundary W'
    · obtain ⟨⟨i, v⟩, rfl⟩ := hgr'.ge hw
      exact Or.inr (Or.inr ⟨(0, (i, j, v)), ⟨⟨by norm_num, by norm_num⟩, trivial⟩,
        S.collar_zero_right _⟩)
    · exact Or.inr (Or.inl ⟨j, w, hw, rfl⟩)

include S in
/-- The seam is compact. -/
theorem compactSpace_seam [CompactSpace W] [CompactSpace W'] [T2Space X] :
    CompactSpace (Fin r' × Fin r × N) := by
  have hemb : IsEmbedding fun v : Fin r' × Fin r × N => S.collar (0, v) :=
    S.isOpenEmbedding_collar.isEmbedding.comp (isEmbedding_prodMkRight (0 : ℝ))
  have hrange : range (fun v : Fin r' × Fin r × N => S.collar (0, v)) =
      range S.left ∩ range S.right := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact ⟨⟨_, (S.collar_zero v).symm⟩, ⟨_, (S.collar_zero_right v).symm⟩⟩
    · rintro _ ⟨⟨⟨i, w⟩, rfl⟩, ⟨⟨j, y⟩, hy⟩⟩
      obtain ⟨v, rfl, -⟩ := (S.left_eq_right_iff _ _ _ _).1 hy.symm
      exact ⟨(i, j, v), S.collar_zero _⟩
  refine ⟨?_⟩
  rw [hemb.isCompact_iff, image_univ, hrange]
  exact (isCompact_range S.left.continuous).inter (isCompact_range S.right.continuous)

/-- A homotopy from the identity which slides the middle of the collar into the first copies. -/
theorem exists_homotopy_collar_slide [CompactSpace W] [CompactSpace W'] [T2Space X] :
    ∃ H : C(I × X, X), (∀ x, H (0, x) = x) ∧
      ∀ x ∈ S.collar '' (Ioo (-1 : ℝ) 1 ×ˢ univ),
        H (1, x) ∈ ⋃ i, S.leftCopy i '' ((𝓡∂ 4).boundary W)ᶜ := by
  have := S.compactSpace_seam
  set b : ℝ → ℝ := fun t => max 0 (min 1 (2 - |t|)) with hb
  let Ψ : C(I × (ℝ × (Fin r' × Fin r × N)), ℝ × (Fin r' × Fin r × N)) :=
    ⟨fun q => (q.2.1 - 2 * (q.1 : ℝ) * b q.2.1, q.2.2), by fun_prop⟩
  have h0 : ∀ d, Ψ (0, d) = d := fun d => by simp [Ψ]
  have hsupp : ∀ t, ∀ d ∉ Icc (-2 : ℝ) 2 ×ˢ (univ : Set (Fin r' × Fin r × N)), Ψ (t, d) = d := by
    intro t d hd
    have h2 : 2 < |d.1| := by
      by_contra h
      exact hd ⟨abs_le.1 (not_lt.1 h), trivial⟩
    have : b d.1 = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    simp [Ψ, this]
  obtain ⟨h, hh, hh1, -⟩ := exists_homotopic_id_extend (T := S.collar) S.isOpenEmbedding_collar Ψ
    h0 (isCompact_Icc.prod isCompact_univ) hsupp
  obtain ⟨F⟩ := hh.symm
  refine ⟨F.toContinuousMap, fun x => F.apply_zero x, ?_⟩
  rintro _ ⟨⟨t, v⟩, ⟨ht, -⟩, rfl⟩
  have h1 : F.toContinuousMap (1, S.collar (t, v)) = h (S.collar (t, v)) := F.apply_one _
  rw [h1, hh1]
  have hb1 : b t = 1 := by
    have h2 : |t| < 1 := abs_lt.2 ⟨ht.1, ht.2⟩
    rw [hb]
    simp only
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hneg : t - 2 * ((1 : I) : ℝ) * b t < 0 := by
    rw [hb1, Set.Icc.coe_one]
    linarith [ht.2]
  obtain ⟨x, hx, he⟩ := S.collar_neg _ hneg v
  exact mem_iUnion.2 ⟨v.1, x, hx, he.symm⟩

/-- **A weighted signature of a cover of a gluing is the sum of those of the parts over the
copies.** -/
theorem signatureOn_weighted_of_cover [CompactSpace W] [CompactSpace W'] [T2Space X]
    (hgr : range (fun x : Fin r × N => g x.1 x.2) = (𝓡∂ 4).boundary W)
    (hgr' : range (fun x : Fin r' × N => g' x.1 x.2) = (𝓡∂ 4).boundary W')
    {G : Type} [CommGroup G] [Fintype G] {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [MulAction G Y] [ContinuousConstSMul G Y] (q : C(Y, X))
    (hc : IsCoveringMap q) (hqt : ∀ (a : G) y, q (a • y) = q y)
    {O : singularChain Y 4 → Y → Prop} (hO : IsOrientation O)
    (hg : ∀ a : G, MapsOrientation ((Homeomorph.smul a : Y ≃ₜ Y) : C(Y, Y)) O O)
    {w : MonoidAlgebra ℚ G} (hu : IsUnit w) (hw : w.mapDomain (·⁻¹) = w) :
    ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G Y 2) w).signatureOn ⊤ =
      (∑ i, ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G Y 2) w).signatureOn
          (classesIn (q ⁻¹' (S.leftCopy i '' ((𝓡∂ 4).boundary W)ᶜ)) 2)) +
        ∑ j, ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G Y 2) w).signatureOn
          (classesIn (q ⁻¹' (S.rightCopy j '' ((𝓡∂ 4).boundary W')ᶜ)) 2) := by
  have := Oriented.finiteDimensional_middle hO (by norm_num) (rfl : 2 + 2 = 4)
  set L : Fin r' → Set Y := fun i => q ⁻¹' (S.leftCopy i '' ((𝓡∂ 4).boundary W)ᶜ) with hL
  set R : Fin r → Set Y := fun j => q ⁻¹' (S.rightCopy j '' ((𝓡∂ 4).boundary W')ᶜ) with hR
  have hinv : ∀ (a : G) (A : Set X), a • (q ⁻¹' A) = q ⁻¹' A := fun a A => by
    ext y
    rw [mem_smul_set_iff_inv_smul_mem, mem_preimage, mem_preimage, hqt]
  have hLo : ∀ i, IsOpen (L i) := fun i =>
    (S.isOpen_image_leftCopy_interior hgr i).preimage q.continuous
  have hRo : ∀ j, IsOpen (R j) := fun j =>
    (S.isOpen_image_rightCopy_interior hgr' j).preimage q.continuous
  have hLL : Pairwise (onFun Disjoint L) := fun i i' hii' => by
    refine Disjoint.preimage _ (disjoint_left.2 ?_)
    rintro _ ⟨x, -, rfl⟩ ⟨x', -, he⟩
    exact hii' (Prod.ext_iff.1 (S.injective_left he)).1.symm
  have hRR : Pairwise (onFun Disjoint R) := fun j j' hjj' => by
    refine Disjoint.preimage _ (disjoint_left.2 ?_)
    rintro _ ⟨y, -, rfl⟩ ⟨y', -, he⟩
    exact hjj' (Prod.ext_iff.1 (S.injective_right he)).1.symm
  have hLR : Disjoint (⋃ i, L i) (⋃ j, R j) := by
    simp only [disjoint_iUnion_left, disjoint_iUnion_right]
    intro i j
    refine Disjoint.preimage _ (disjoint_left.2 ?_)
    rintro _ ⟨x, hx, rfl⟩ ⟨y, -, he⟩
    obtain ⟨v, rfl, -⟩ := (S.left_eq_right_iff _ _ _ _).1 he.symm
    exact hx (hgr ▸ mem_range_self (_, v))
  obtain ⟨H, hH0, hH1⟩ := S.exists_homotopy_collar_slide
  -- the lifted slide
  let HY : C(I × Y, X) := H.comp ((ContinuousMap.id I).prodMap q)
  have hHY0 : ∀ y, HY (0, y) = q (ContinuousMap.id Y y) := fun y => hH0 (q y)
  let F := hc.liftHomotopy HY (ContinuousMap.id Y) hHY0
  let h : C(Y, Y) := F.comp ((ContinuousMap.const Y (1 : I)).prodMk (ContinuousMap.id Y))
  have hh : h.Homotopic (ContinuousMap.id Y) := by
    refine ⟨ContinuousMap.Homotopy.symm ⟨F, fun y => ?_, fun y => rfl⟩⟩
    exact hc.liftHomotopy_zero HY _ hHY0 y
  have hmaps : MapsTo h (q ⁻¹' (S.collar '' (Ioo (-1 : ℝ) 1 ×ˢ univ))) (⋃ i, L i) := fun y hy => by
    have he : q (h y) = H (1, q y) := congrFun (hc.liftHomotopy_lifts HY _ hHY0) (1, y)
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hH1 _ hy)
    exact mem_iUnion.2 ⟨i, show q (h y) ∈ _ by rw [he]; exact hi⟩
  have hcov : (⋃ i, L i) ∪ (⋃ j, R j) ∪ q ⁻¹' (S.collar '' (Ioo (-1 : ℝ) 1 ×ˢ univ)) = univ := by
    refine eq_univ_of_forall fun y => ?_
    rcases S.mem_interior_or_collar hgr hgr' (q y) with ⟨i, hi⟩ | ⟨j, hj⟩ | hN
    · exact Or.inl (Or.inl (mem_iUnion.2 ⟨i, hi⟩))
    · exact Or.inl (Or.inr (mem_iUnion.2 ⟨j, hj⟩))
    · exact Or.inr hN
  rw [Oriented.signatureOn_weighted_of_cut hO hg (by norm_num) rfl (⟨1, rfl⟩ : Even 2) hu hw
    (isOpen_iUnion hLo) (isOpen_iUnion hRo)
    ((S.isOpenEmbedding_collar.isOpenMap _ (isOpen_Ioo.prod isOpen_univ)).preimage q.continuous)
    hcov hLR (fun a => by rw [smul_set_iUnion]; exact iUnion_congr fun i => hinv a _)
    (fun a => by rw [smul_set_iUnion]; exact iUnion_congr fun j => hinv a _)
    fun b hb hbL _ => mem_coboundariesOn_of_homotopic hb hbL hh hmaps]
  have hsymm := LinearMap.BilinForm.weighted_isSymm
    (Oriented.selfPairing_isSymm hO (k := 2) rfl ⟨1, rfl⟩)
    (Oriented.selfPairing_cohomologyRep hO hg rfl) hw
  have horth : ∀ {A B : Set Y}, IsOpen B → Disjoint A B → (∀ a : G, a • B = B) →
      ∀ x ∈ classesIn A 2, ∀ y ∈ classesIn B 2,
        (Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G Y 2) w x y = 0 :=
    fun {A B} hB hd hBi x hx y hy => Oriented.selfPairing_eq_zero_of_disjoint hO rfl hB hd hx
      ((cohomologyRep G Y 2).asAlgebraHom_mem_of_invariant (fun a z hz => by
        have h1 := cohomologyRep_mem_classesIn a hz
        rwa [hBi a] at h1) w hy)
  rw [classesIn_iUnion_of_pairwise_disjoint hLo hLL,
    classesIn_iUnion_of_pairwise_disjoint hRo hRR,
    LinearMap.BilinForm.signatureOn_iSup_of_orthogonal hsymm
      fun i i' hii' => horth (hLo i') (hLL hii') fun a => hinv a _,
    LinearMap.BilinForm.signatureOn_iSup_of_orthogonal hsymm
      fun j j' hjj' => horth (hRo j') (hRR hjj') fun a => hinv a _]

end Knot.CassonGordon.SeamGluing
