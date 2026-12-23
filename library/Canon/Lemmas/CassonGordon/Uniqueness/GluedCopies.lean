/-
Copies of two manifolds glued along their common boundary.
-/
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.Bordism.SeamSignature
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.EmbeddedCollar
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Manifold.ModelChangeEuclidean

/-!
# Copies of two manifolds glued along their common boundary

Let the boundary of `W` be `r` and that of `W'` be `r'` embedded copies of a closed 3-manifold `N`.
Then `r'` copies of `W` and `r` copies of `W'`, glued along the `r' r` copies of `N`, form a closed
smooth 4-manifold with a two-sided collar of the seam.

## Main definitions

* `Knot.CassonGordon.SeamGluing`: the maps of a gluing and the two-sided collar.

## Main results

* `Knot.CassonGordon.exists_seamGluing`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Topology Manifold

noncomputable section

/-- The projection of discretely many copies of a space is a local homeomorphism. -/
theorem isLocalHomeomorph_snd_of_discreteTopology {ι X : Type*} [TopologicalSpace ι]
    [DiscreteTopology ι] [TopologicalSpace X] : IsLocalHomeomorph (Prod.snd : ι × X → X) :=
  isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun a =>
    ⟨{a.1} ×ˢ univ, ((isOpen_discrete _).prod isOpen_univ).mem_nhds ⟨rfl, trivial⟩,
      .of_continuous_injective_isOpenMap (continuous_snd.comp continuous_subtype_val)
        (fun x y h => Subtype.ext (Prod.ext (x.2.1.trans y.2.1.symm) h))
        (isOpenMap_snd.comp ((isOpen_discrete _).prod isOpen_univ).isOpenMap_subtype_val)⟩

namespace Knot.CassonGordon

variable {W W' N : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W'] [TopologicalSpace N]
  {r r' : ℕ}

/-- A gluing of `r'` copies of `W` and `r` copies of `W'` along copies of `N`. -/
structure SeamGluing (g : Fin r → C(N, W)) (g' : Fin r' → C(N, W')) (X : Type)
    [TopologicalSpace X] where
  /-- The copies of the first manifold. -/
  left : C(Fin r' × W, X)
  /-- The copies of the second manifold. -/
  right : C(Fin r × W', X)
  /-- The copies of the first manifold are embedded. -/
  injective_left : Injective left
  /-- The copies of the second manifold are embedded. -/
  injective_right : Injective right
  /-- The copies cover. -/
  range_union : range left ∪ range right = univ
  /-- The copies meet along the boundaries. -/
  left_eq_right_iff : ∀ i x j y, left (i, x) = right (j, y) ↔ ∃ v, x = g j v ∧ y = g' i v
  /-- The interiors of the first copies are openly embedded. -/
  isOpen_image_left : ∀ A : Set (Fin r' × W), IsOpen A →
    A ⊆ univ ×ˢ ((𝓡∂ 4).boundary W)ᶜ → IsOpen (left '' A)
  /-- The interiors of the second copies are openly embedded. -/
  isOpen_image_right : ∀ A : Set (Fin r × W'), IsOpen A →
    A ⊆ univ ×ˢ ((𝓡∂ 4).boundary W')ᶜ → IsOpen (right '' A)
  /-- The two-sided collar. -/
  collar : C(ℝ × (Fin r' × Fin r × N), X)
  /-- The collar is openly embedded. -/
  isOpenEmbedding_collar : IsOpenEmbedding collar
  /-- Its middle is the seam. -/
  collar_zero : ∀ v, collar (0, v) = left (v.1, g v.2.1 v.2.2)
  /-- Its negative side lies in the interiors of the first copies. -/
  collar_neg : ∀ t < (0 : ℝ), ∀ v, ∃ x ∉ (𝓡∂ 4).boundary W, collar (t, v) = left (v.1, x)
  /-- Its positive side lies in the interiors of the second copies. -/
  collar_pos : ∀ t > (0 : ℝ), ∀ v, ∃ y ∉ (𝓡∂ 4).boundary W', collar (t, v) = right (v.2.1, y)

namespace SeamGluing

variable {g : Fin r → C(N, W)} {g' : Fin r' → C(N, W')} {X : Type} [TopologicalSpace X]
  (S : SeamGluing g g' X)

/-- One copy of the first manifold. -/
def leftCopy (i : Fin r') : C(W, X) :=
  S.left.comp ((ContinuousMap.const W i).prodMk (ContinuousMap.id W))

/-- One copy of the second manifold. -/
def rightCopy (j : Fin r) : C(W', X) :=
  S.right.comp ((ContinuousMap.const W' j).prodMk (ContinuousMap.id W'))

/-- A copy is embedded. -/
theorem isEmbedding_leftCopy [CompactSpace W] [T2Space X] (i : Fin r') :
    IsEmbedding (S.leftCopy i) :=
  ((S.leftCopy i).continuous.isClosedEmbedding fun _ _ h =>
    (Prod.ext_iff.1 (S.injective_left h)).2).isEmbedding

/-- A copy is embedded. -/
theorem isEmbedding_rightCopy [CompactSpace W'] [T2Space X] (j : Fin r) :
    IsEmbedding (S.rightCopy j) :=
  ((S.rightCopy j).continuous.isClosedEmbedding fun _ _ h =>
    (Prod.ext_iff.1 (S.injective_right h)).2).isEmbedding

end SeamGluing

/-- The collar of finitely many embedded copies filling the boundary. -/
theorem exists_collar_of_copies [T2Space W] [CompactSpace W] [IsManifold (𝓡∂ 4) ∞ W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [CompactSpace N]
    {g : Fin r → C(N, W)} (hg : ∀ j, ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (g j))
    (hgd : ∀ j v, Injective (mfderiv (𝓡 3) (𝓡∂ 4) (g j) v))
    (hginj : Injective fun x : Fin r × N => g x.1 x.2)
    (hgr : range (fun x : Fin r × N => g x.1 x.2) = (𝓡∂ 4).boundary W) :
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Fin r × N) :=
      isLocalHomeomorph_snd_of_discreteTopology.pullbackChartedSpace
    ∃ c : EuclideanHalfSpace 1 × (Fin r × N) → W,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c ∧ Injective c ∧
      (∀ v, c (halfLineMk 0, v) = g v.1 v.2) ∧
      ∀ t v, c (t, v) ∈ (𝓡∂ 4).boundary W ↔ halfLineCoord t = 0 := by
  have hsnd : IsLocalHomeomorph (Prod.snd : Fin r × N → N) :=
    isLocalHomeomorph_snd_of_discreteTopology
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Fin r × N) := hsnd.pullbackChartedSpace
  have : IsManifold (𝓡 3) ∞ (Fin r × N) := hsnd.isManifold_pullbackChartedSpace (𝓡 3) ∞
  have hπ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Prod.snd : Fin r × N → N) :=
    hsnd.isLocalDiffeomorph_pullbackChartedSpace (𝓡 3) ∞
  set G : Fin r × N → W := fun x => g x.1 x.2
  have hev : ∀ x : Fin r × N, G =ᶠ[𝓝 x] (g x.1 ∘ Prod.snd) := fun x => by
    filter_upwards [(isOpen_discrete ({x.1} : Set (Fin r))).preimage
      (continuous_fst (X := Fin r) (Y := N)) |>.mem_nhds rfl] with y hy
    show g y.1 y.2 = g x.1 y.2
    rw [show y.1 = x.1 from hy]
  have hG : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ G := fun x =>
    ((hg x.1).comp hπ.contMDiff x).congr_of_eventuallyEq (hev x)
  have hGd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡∂ 4) G x) := fun x => by
    rw [(hev x).mfderiv_eq, mfderiv_comp x ((hg x.1).mdifferentiableAt (by simp))
      (hπ.contMDiff.mdifferentiableAt (by simp))]
    exact (hgd x.1 x.2).comp ((hπ x).mfderivToContinuousLinearEquiv (by simp)).injective
  obtain ⟨c, hc, hci, hc0⟩ := Manifold.exists_collar_of_embedding (j := G) hG hginj
    (fun x => (show G x ∈ (𝓡∂ 4).boundary W from hgr ▸ mem_range_self x)) hGd
  refine ⟨c, hc, hci, hc0, fun t v => ?_⟩
  have hb := Set.ext_iff.1 (hc.preimage_boundary (by simp)) (t, v)
  rw [ModelWithCorners.boundary_of_boundaryless_right] at hb
  exact hb.trans ((and_iff_left (mem_univ _)).trans (mem_boundary_euclideanHalfSpace_iff _))

/-- **The glued manifold.** -/
theorem exists_seamGluing [T2Space W] [CompactSpace W] [IsManifold (𝓡∂ 4) ∞ W] [T2Space W']
    [CompactSpace W'] [IsManifold (𝓡∂ 4) ∞ W'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space N]
    {g : Fin r → C(N, W)} (hg : ∀ j, ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (g j))
    (hgd : ∀ j v, Injective (mfderiv (𝓡 3) (𝓡∂ 4) (g j) v))
    (hginj : Injective fun x : Fin r × N => g x.1 x.2)
    (hgr : range (fun x : Fin r × N => g x.1 x.2) = (𝓡∂ 4).boundary W)
    {g' : Fin r' → C(N, W')} (hg' : ∀ i, ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (g' i))
    (hgd' : ∀ i v, Injective (mfderiv (𝓡 3) (𝓡∂ 4) (g' i) v))
    (hginj' : Injective fun x : Fin r' × N => g' x.1 x.2)
    (hgr' : range (fun x : Fin r' × N => g' x.1 x.2) = (𝓡∂ 4).boundary W') :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) X) (_ : IsManifold (𝓡 4) ∞ X),
      Nonempty (SeamGluing g g' X) := by
  have hsnd : ∀ (k : ℕ) (Y : Type) [TopologicalSpace Y],
      IsLocalHomeomorph (Prod.snd : Fin k × Y → Y) := fun k Y _ =>
    isLocalHomeomorph_snd_of_discreteTopology
  have hρ : IsLocalHomeomorph fun v : Fin r' × Fin r × N => v.2.2 :=
    (hsnd r N).comp (hsnd r' (Fin r × N))
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Fin r × N) := (hsnd r N).pullbackChartedSpace
  have : IsManifold (𝓡 3) ∞ (Fin r × N) := (hsnd r N).isManifold_pullbackChartedSpace (𝓡 3) ∞
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Fin r' × N) := (hsnd r' N).pullbackChartedSpace
  have : IsManifold (𝓡 3) ∞ (Fin r' × N) := (hsnd r' N).isManifold_pullbackChartedSpace (𝓡 3) ∞
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Fin r' × Fin r × N) := hρ.pullbackChartedSpace
  have : IsManifold (𝓡 3) ∞ (Fin r' × Fin r × N) := hρ.isManifold_pullbackChartedSpace (𝓡 3) ∞
  let _ : ChartedSpace (EuclideanHalfSpace 4) (Fin r' × W) := (hsnd r' W).pullbackChartedSpace
  have : IsManifold (𝓡∂ 4) ∞ (Fin r' × W) := (hsnd r' W).isManifold_pullbackChartedSpace (𝓡∂ 4) ∞
  let _ : ChartedSpace (EuclideanHalfSpace 4) (Fin r × W') := (hsnd r W').pullbackChartedSpace
  have : IsManifold (𝓡∂ 4) ∞ (Fin r × W') := (hsnd r W').isManifold_pullbackChartedSpace (𝓡∂ 4) ∞
  obtain ⟨c, hc, hci, hc0, hcb⟩ := exists_collar_of_copies hg hgd hginj hgr
  obtain ⟨c', hc', hci', hc0', hcb'⟩ := exists_collar_of_copies hg' hgd' hginj' hgr'
  have hρd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun v : Fin r' × Fin r × N => v.2.2 :=
    hρ.isLocalDiffeomorph_pullbackChartedSpace (𝓡 3) ∞
  -- the parts of the projection
  let π : Fin r' × Fin r × N → Fin r × N := fun v => v.2
  let π' : Fin r' × Fin r × N → Fin r' × N := fun v => (v.1, v.2.2)
  have hπ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π := fun v => IsLocalDiffeomorphAt.of_comp_left
    continuous_snd.continuousAt ((hsnd r N).isLocalDiffeomorph_pullbackChartedSpace (𝓡 3) ∞ _)
    (hρd v)
  have hπc' : Continuous π' := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hπ' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π' := fun v => IsLocalDiffeomorphAt.of_comp_left
    hπc'.continuousAt ((hsnd r' N).isLocalDiffeomorph_pullbackChartedSpace (𝓡 3) ∞ _) (hρd v)
  have hid : IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ (id : EuclideanHalfSpace 1 → _) :=
    (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
  -- the two collars
  let c₁ : EuclideanHalfSpace 1 × (Fin r' × Fin r × N) → Fin r' × W :=
    fun p => (p.2.1, c (p.1, p.2.2))
  let c₂ : EuclideanHalfSpace 1 × (Fin r' × Fin r × N) → Fin r × W' :=
    fun p => (p.2.2.1, c' (p.1, (p.2.1, p.2.2.2)))
  have hc₁c : Continuous c₁ := (continuous_fst.comp continuous_snd).prodMk
    (hc.contMDiff.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have hc₂c : Continuous c₂ := (continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
    (hc'.contMDiff.continuous.comp (continuous_fst.prodMk (hπc'.comp continuous_snd)))
  have hc₁ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c₁ := fun p =>
    IsLocalDiffeomorphAt.of_comp_left hc₁c.continuousAt
      ((hsnd r' W).isLocalDiffeomorph_pullbackChartedSpace (𝓡∂ 4) ∞ _)
      (IsLocalDiffeomorphAt.comp _ _ ((hid.prodMap hπ) p) (hc _))
  have hc₂ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ c₂ := fun p =>
    IsLocalDiffeomorphAt.of_comp_left hc₂c.continuousAt
      ((hsnd r W').isLocalDiffeomorph_pullbackChartedSpace (𝓡∂ 4) ∞ _)
      (IsLocalDiffeomorphAt.comp _ _ ((hid.prodMap hπ') p) (hc' _))
  have hi₁ : Injective c₁ := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (hci h2)
    exact Prod.ext h3 (Prod.ext h1 h4)
  have hi₂ : Injective c₂ := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (hci' h2)
    obtain ⟨h5, h6⟩ := Prod.ext_iff.1 h4
    exact Prod.ext h3 (Prod.ext h5 (Prod.ext h1 h6))
  let a : Fin r' × Fin r × N → Fin r' × W := fun v => (v.1, g v.2.1 v.2.2)
  let b : Fin r' × Fin r × N → Fin r × W' := fun v => (v.2.1, g' v.1 v.2.2)
  have h₁ : ∀ v, c₁ (halfLineMk 0, v) = a v := fun v => Prod.ext rfl (hc0 v.2)
  have h₂ : ∀ v, c₂ (halfLineMk 0, v) = b v := fun v => Prod.ext rfl (hc0' (v.1, v.2.2))
  have haemb : IsClosedEmbedding a :=
    isClosedEmbedding_of_collar hc₁.contMDiff.continuous hi₁ h₁
  have hbemb : IsClosedEmbedding b :=
    isClosedEmbedding_of_collar hc₂.contMDiff.continuous hi₂ h₂
  have hra : range a = univ ×ˢ (𝓡∂ 4).boundary W := by
    refine Set.ext fun x => ⟨?_, fun hx => ?_⟩
    · rintro ⟨v, rfl⟩
      exact ⟨trivial, hgr ▸ mem_range_self v.2⟩
    · obtain ⟨v, hv⟩ := hgr.ge hx.2
      exact ⟨(x.1, v), Prod.ext rfl hv⟩
  have hrb : range b = univ ×ˢ (𝓡∂ 4).boundary W' := by
    refine Set.ext fun x => ⟨?_, fun hx => ?_⟩
    · rintro ⟨v, rfl⟩
      exact ⟨trivial, hgr' ▸ mem_range_self (v.1, v.2.2)⟩
    · obtain ⟨v, hv⟩ := hgr'.ge hx.2
      exact ⟨(v.1, x.1, v.2), Prod.ext rfl hv⟩
  let X := GluedSpace a b
  let _ : ChartedSpace (EuclideanHalfSpace 4) X := gluedChartedSpace hc₁ hi₁ hc₂ hi₂ h₁ h₂
  have : IsManifold (𝓡∂ 4) ∞ X := isManifold_gluedChartedSpace hc₁ hi₁ hc₂ hi₂ h₁ h₂
  have : T2Space X := GluedSpace.t2Space haemb hbemb
  have : CompactSpace X := inferInstanceAs (CompactSpace (Quot _))
  let β : ℝ × (Fin r' × Fin r × N) → X := glueBicollar a b c₁ c₂
  have hq := isLocalDiffeomorph_gluePieceMap hc₁ hi₁ hc₂ hi₂ h₁ h₂
  have : BoundarylessManifold (𝓡∂ 4) X := ⟨fun x => by
    rcases GluedSpace.exists_inl_or_inr x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · by_cases hw : w ∈ range a
      · obtain ⟨v, rfl⟩ := hw
        rw [show GluedSpace.inl a b (a v) = β (0, v) by
          simp [β, glueBicollar, h₁]]
        exact ((isLocalDiffeomorphAt_glueBicollar_of_gluePieceMap haemb hbemb hc₁ hi₁ hc₂ hi₂ h₁
          h₂ hq (0, v)).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
      · refine ((isLocalDiffeomorphAt_glue_inl hc₁ hi₁ hc₂ hi₂ h₁ h₂ hw).isInteriorPoint_iff
          (by simp)).1 ?_
        refine (((hsnd r' W).isLocalDiffeomorph_pullbackChartedSpace (𝓡∂ 4) ∞ w).isInteriorPoint_iff
          (by simp)).2 ?_
        exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2
          fun h => hw (hra ▸ ⟨trivial, h⟩)
    · by_cases hw : w ∈ range b
      · obtain ⟨v, rfl⟩ := hw
        rw [show GluedSpace.inr a b (b v) = β (0, v) by
          simp [β, glueBicollar, h₁, GluedSpace.inl_seam]]
        exact ((isLocalDiffeomorphAt_glueBicollar_of_gluePieceMap haemb hbemb hc₁ hi₁ hc₂ hi₂ h₁
          h₂ hq (0, v)).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
      · refine ((isLocalDiffeomorphAt_glue_inr hc₁ hi₁ hc₂ hi₂ h₁ h₂ hw).isInteriorPoint_iff
          (by simp)).1 ?_
        refine (((hsnd r W').isLocalDiffeomorph_pullbackChartedSpace (𝓡∂ 4) ∞ w).isInteriorPoint_iff
          (by simp)).2 ?_
        exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2
          fun h => hw (hrb ▸ ⟨trivial, h⟩)⟩
  refine ⟨OverEuclidean 4 X, inferInstance, inferInstanceAs (T2Space X),
    inferInstanceAs (CompactSpace X), inferInstance, inferInstance, ?_⟩
  show Nonempty (SeamGluing g g' X)
  have hβ : IsOpenEmbedding β := isOpenEmbedding_glueBicollar haemb.injective hbemb.injective
    (hc₁.isLocalHomeomorph.isOpenEmbedding_of_injective hi₁)
    (hc₂.isLocalHomeomorph.isOpenEmbedding_of_injective hi₂) h₁ h₂
  refine ⟨{
    left := ⟨GluedSpace.inl a b, GluedSpace.continuous_inl⟩
    right := ⟨GluedSpace.inr a b, GluedSpace.continuous_inr⟩
    injective_left := GluedSpace.inl_injective haemb.injective hbemb.injective
    injective_right := GluedSpace.inr_injective haemb.injective hbemb.injective
    range_union := eq_univ_of_forall fun x => (GluedSpace.exists_inl_or_inr x).imp
      (fun ⟨w, hw⟩ => ⟨w, hw.symm⟩) fun ⟨w, hw⟩ => ⟨w, hw.symm⟩
    left_eq_right_iff := fun i x j y => by
      rw [ContinuousMap.coe_mk, ContinuousMap.coe_mk,
        GluedSpace.inl_eq_inr_iff haemb.injective hbemb.injective]
      constructor
      · rintro ⟨v, hx, hy⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hx
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hy
        exact ⟨v.2.2, rfl, rfl⟩
      · rintro ⟨v, rfl, rfl⟩
        exact ⟨(i, j, v), rfl, rfl⟩
    isOpen_image_left := fun A hA hAi => ?_
    isOpen_image_right := fun A hA hAi => ?_
    collar := ⟨β, hβ.continuous⟩
    isOpenEmbedding_collar := hβ
    collar_zero := fun v => by simp [β, glueBicollar, h₁, a]
    collar_neg := fun t ht v => ⟨c (halfLineMk (-t), v.2), fun h => ?_,
      (glueBicollar_of_nonpos ht.le v).trans rfl⟩
    collar_pos := fun t ht v => ⟨c' (halfLineMk t, (v.1, v.2.2)), fun h => ?_,
      (glueBicollar_of_nonneg h₁ h₂ ht.le v).trans rfl⟩ }⟩
  · exact IsLocalDiffeomorphAt.isOpen_image_of_forall hA fun w hw =>
      isLocalDiffeomorphAt_glue_inl hc₁ hi₁ hc₂ hi₂ h₁ h₂
        fun h => (hAi hw).2 (hra.le h).2
  · exact IsLocalDiffeomorphAt.isOpen_image_of_forall hA fun w hw =>
      isLocalDiffeomorphAt_glue_inr hc₁ hi₁ hc₂ hi₂ h₁ h₂
        fun h => (hAi hw).2 (hrb.le h).2
  · rw [hcb, halfLineCoord_mk, max_eq_left (by linarith)] at h
    linarith
  · rw [hcb', halfLineCoord_mk, max_eq_left ht.le] at h
    linarith

end Knot.CassonGordon
