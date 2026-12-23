/-
A topological product structure off a spine gives a smooth one.
-/
import Canon.Homfly.GraphBasis.Proofs.Spine.CollarStraighten
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.Manifold.CollarSqueeze
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Manifold.ModelChangeEuclidean
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# The smooth product structure off a spine

Let `c` be a collar of the whole boundary of a three-manifold `X` over a closed surface `B`, and
`G` a closed set which near the boundary consists of the segments over a finite set `P`.  If
`X ∖ G` is homeomorphic to `(B ∖ P) × [0, 1)` fixing the boundary, then the interior of `X ∖ G` is
diffeomorphic to `(0, 1) × (B ∖ P)` by a map which is the inverse of the collar on a band.

The homeomorphism is straightened along the collar, so that it is a local diffeomorphism on a
closed band, and the uniqueness of smooth structures on three-manifolds gives a diffeomorphism
equal to it there.

## Main results

* `SkeinStructure.GraphBasis.exists_diffeomorph_product`.
-/

open Set Function Manifold Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.GraphBasis

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [IsManifold (𝓡∂ 3) ∞ X]
  {B : Type} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]
  [IsManifold (𝓡 2) ∞ B] {G : Set X} {P : Set B}

/-- The interior of a manifold off a closed set, as an open set. -/
def openCompl (hG : IsClosed G) : Opens X :=
  ⟨(𝓡∂ 3).interior X \ G, ((𝓡∂ 3).isOpen_interior (M := X) (n := ∞) (by simp)).sdiff hG⟩

/-- The interior of a manifold off a closed set has no boundary. -/
instance boundarylessManifold_openCompl (hG : IsClosed G) :
    BoundarylessManifold (𝓡∂ 3) (openCompl hG) where
  isInteriorPoint' x := by
    have h : x ∈ Subtype.val ⁻¹' (𝓡∂ 3).interior X := x.2.1
    rwa [← ModelWithCorners.interior_open] at h

/-- The open product `(0, 1) × (B ∖ P)`. -/
def openProduct (hP : IsClosed P) : Opens (ℝ × B) :=
  ⟨Ioo 0 1 ×ˢ Pᶜ, isOpen_Ioo.prod hP.isOpen_compl⟩

variable [CompactSpace B] [T2Space X] [CompactSpace X]
  {c : EuclideanHalfSpace 1 × B → X}

omit [IsManifold (𝓡∂ 3) ∞ X] [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]
  [IsManifold (𝓡 2) ∞ B] [CompactSpace B] [T2Space X] [CompactSpace X] in
/-- The points of the collar of positive depth are interior. -/
theorem collar_mem_interior (hbd : (𝓡∂ 3).boundary X = c '' {q | halfLineCoord q.1 = 0})
    (hinj : Injective c) {q : EuclideanHalfSpace 1 × B} (hq : halfLineCoord q.1 ≠ 0) :
    c q ∈ (𝓡∂ 3).interior X := by
  rw [← ModelWithCorners.compl_boundary, hbd]
  rintro ⟨q', hq', e⟩
  exact hq (hinj e ▸ hq')

/-- **The smooth product off a spine.** -/
theorem exists_diffeomorph_product (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c)
    (hinj : Injective c) (hbd : (𝓡∂ 3).boundary X = c '' {q | halfLineCoord q.1 = 0})
    (hGc : IsClosed G) (hP : IsClosed P) {ε : ℝ} (hε : 0 < ε)
    (hG : ∀ q, halfLineCoord q.1 < ε → (c q ∈ G ↔ q.2 ∈ P))
    (h : {x // x ∉ G} ≃ₜ {p : B // p ∉ P} × Ico (0 : ℝ) 1)
    (h0 : ∀ x p, x.1 = c (halfLineMk 0, p.1) → h x = (p, ⟨0, le_rfl, zero_lt_one⟩)) :
    ∃ (s : ℝ) (Φ : openCompl hGc ≃ₘ⟮𝓡∂ 3, 𝓘(ℝ).prod (𝓡 2)⟯ openProduct hP),
      0 < s ∧ s < 1 ∧ s < ε ∧
      ∀ (y : openProduct hP) (x : openCompl hGc), y.1.1 ≤ s →
        x.1 = c (halfLineMk y.1.1, y.1.2) → Φ x = y := by
  have hc' : IsOpenEmbedding c := IsOpenEmbedding.of_continuous_injective_isOpenMap
    hc.contMDiff.continuous hinj hc.isOpenMap
  obtain ⟨s, h', hs0, hs1, hsε, hband⟩ := exists_homeomorph_straight hc' hε hG h h0
  -- the interior points are those of positive height
  have hint : ∀ x : {x // x ∉ G}, x.1 ∈ (𝓡∂ 3).interior X ↔ 0 < ((h' x).2 : ℝ) := by
    intro x
    rw [← ModelWithCorners.compl_boundary, hbd]
    refine ⟨fun hx => (h' x).2.2.1.lt_of_ne fun he => hx ?_, ?_⟩
    · have hb : c (halfLineMk 0, (h' x).1.1) ∉ G := fun hm => (h' x).1.2
        ((hG _ (by rw [halfLineCoord_mk_of_nonneg le_rfl]; exact hε)).1 hm)
      have h1 := hband ⟨_, hb⟩ (h' x).1 (halfLineMk 0)
        (by rw [halfLineCoord_mk_of_nonneg le_rfl]; exact hs0.le) rfl
      have hx0 : x = ⟨_, hb⟩ := h'.injective (Prod.ext h1.1.symm (Subtype.ext (by
        rw [h1.2, halfLineCoord_mk_of_nonneg le_rfl]; exact he.symm)))
      exact ⟨_, halfLineCoord_mk_of_nonneg le_rfl, (congrArg Subtype.val hx0).symm⟩
    · rintro hpos ⟨⟨t, p⟩, ht, e⟩
      have hp : p ∉ P := fun hp => x.2 (e ▸ (hG (t, p) (lt_of_eq_of_lt ht hε)).2 hp)
      rw [(hband x ⟨p, hp⟩ t (le_of_eq_of_le ht hs0.le) e.symm).2] at hpos
      exact hpos.ne' ht
  -- the restriction to the interiors
  let F₀ : openCompl hGc ≃ₜ openProduct hP :=
    { toFun := fun x => ⟨((h' ⟨x.1, x.2.2⟩).2, (h' ⟨x.1, x.2.2⟩).1.1),
        ⟨(hint ⟨x.1, x.2.2⟩).1 x.2.1, (h' ⟨x.1, x.2.2⟩).2.2.2⟩, (h' ⟨x.1, x.2.2⟩).1.2⟩
      invFun := fun y => ⟨(h'.symm (⟨y.1.2, y.2.2⟩, ⟨y.1.1, y.2.1.1.le, y.2.1.2⟩)).1,
        (hint _).2 (by rw [h'.apply_symm_apply]; exact y.2.1.1), (h'.symm _).2⟩
      left_inv := fun x => Subtype.ext (by
        show (h'.symm _).1 = x.1
        exact congrArg Subtype.val (h'.symm_apply_apply ⟨x.1, x.2.2⟩))
      right_inv := fun y => Subtype.ext (by
        show (((h' _).2 : ℝ), (h' _).1.1) = y.1
        rw [Subtype.coe_eta, h'.apply_symm_apply])
      continuous_toFun := by
        have := h'.continuous.comp (continuous_subtype_val.subtype_mk
          fun x : openCompl hGc => x.2.2)
        exact ((continuous_subtype_val.comp this.snd).prodMk
          (continuous_subtype_val.comp this.fst)).subtype_mk _
      continuous_invFun := by
        refine (continuous_subtype_val.comp (h'.symm.continuous.comp ?_)).subtype_mk _
        exact ((continuous_snd.comp continuous_subtype_val).subtype_mk _).prodMk
          ((continuous_fst.comp continuous_subtype_val).subtype_mk _) }
  -- both sides over Euclidean space
  let dO := OverEuclidean.diffeomorph 3 (openCompl hGc) ∞
  let dT := (RealProdOverHalfSpace.diffeomorph 2 (openProduct hP) ∞).trans
    (OverEuclidean.diffeomorph 3 (RealProdOverHalfSpace 2 (openProduct hP)) ∞)
  let F : OverEuclidean 3 (openCompl hGc) ≃ₜ
      OverEuclidean 3 (RealProdOverHalfSpace 2 (openProduct hP)) :=
    (dO.symm.toHomeomorph.trans F₀).trans dT.toHomeomorph
  let K : Set (OverEuclidean 3 (openCompl hGc)) :=
    (fun x => (dO.symm x).1) ⁻¹' (c '' {q | halfLineCoord q.1 ≤ s / 2})
  have hK : IsClosed K := (isClosed_image_halfLineCoord_le hc'.continuous _).preimage
    (continuous_subtype_val.comp dO.symm.continuous)
  -- on the band the map is the inverse of the collar
  have hKr : K ⊆ Canon.Smoothing.regularSet F := by
    rintro x ⟨⟨t, p⟩, ht, e⟩
    have hxG : c (t, p) ∉ G := e ▸ (dO.symm x).2.2
    have hp : p ∉ P := fun hp => hxG
      ((hG (t, p) (lt_of_le_of_lt (show halfLineCoord t ≤ s / 2 from ht) (by linarith))).2 hp)
    have ht0 : 0 < halfLineCoord t := (halfLineCoord_nonneg t).lt_of_ne fun h0' => by
      have hx1 : (dO.symm x).1 ∈ (𝓡∂ 3).interior X := (dO.symm x).2.1
      rw [← ModelWithCorners.compl_boundary, hbd] at hx1
      exact hx1 ⟨(t, p), h0'.symm, e⟩
    let U : Opens (openProduct hP) :=
      ⟨{y | y.1.1 < s}, isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const⟩
    have hcU : ∀ y : U, c (halfLineMk y.1.1.1, y.1.1.2) ∈ openCompl hGc := fun y => by
      have hy0 : (0 : ℝ) < y.1.1.1 := y.1.2.1.1
      refine ⟨collar_mem_interior hbd hinj ?_, fun hm => y.1.2.2 ((hG _ ?_).1 hm)⟩
      · rw [halfLineCoord_mk_of_nonneg hy0.le]; exact hy0.ne'
      · rw [halfLineCoord_mk_of_nonneg hy0.le]
        exact (show y.1.1.1 < s from y.2).trans hsε
    let γ : U → openCompl hGc := fun y => ⟨_, hcU y⟩
    let y₀ : U := ⟨⟨(halfLineCoord t, p),
      ⟨ht0, lt_of_le_of_lt (show halfLineCoord t ≤ s / 2 from ht) (by linarith)⟩, hp⟩,
      show halfLineCoord t < s from lt_of_le_of_lt (show halfLineCoord t ≤ s / 2 from ht)
        (by linarith)⟩
    have hγd : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ γ y₀ := by
      refine IsLocalDiffeomorphAt.of_comp_left (q := Subtype.val) ?_
        (isLocalDiffeomorph_subtype_val (openCompl hGc) (γ y₀)) ?_
      · refine (((hc'.continuous.comp ((continuous_halfLineMk.comp
          continuous_fst).prodMk continuous_snd)).comp
          (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk hcU).continuousAt
      · have h2 := isLocalDiffeomorphAt_prod_halfLineMk_add (J := 𝓡 2) (a := 0)
          (p := y₀.1.1) (by simpa using ht0)
        have h3 := (((isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ).prod (𝓡 2)) (n := ∞) U) y₀).comp
          (K := 𝓘(ℝ).prod (𝓡 2))
          (P := ℝ × B) (isLocalDiffeomorph_subtype_val (openProduct hP) _))
        have h4 := (h3.comp (K := (𝓡∂ 1).prod (𝓡 2)) (P := EuclideanHalfSpace 1 × B) h2).comp
          (K := 𝓡∂ 3) (P := X) (hc _)
        simpa [comp_def, γ] using h4
    have hFγ : ∀ y : U, F₀ (γ y) = y.1 := fun y => by
      have hy0 : (0 : ℝ) < y.1.1.1 := y.1.2.1.1
      have h1 := hband ⟨(γ y).1, (γ y).2.2⟩ ⟨y.1.1.2, y.1.2.2⟩ (halfLineMk y.1.1.1)
        (by rw [halfLineCoord_mk_of_nonneg hy0.le]; exact (show y.1.1.1 < s from y.2).le) rfl
      refine Subtype.ext (Prod.ext ?_ (congrArg Subtype.val h1.1))
      show ((h' _).2 : ℝ) = _
      rw [h1.2, halfLineCoord_mk_of_nonneg hy0.le]
    have hx : x = dO (γ y₀) := by
      rw [← dO.apply_symm_apply x]
      exact congrArg dO (Subtype.ext (e.symm.trans
        (congrArg c (Prod.ext (halfLineMk_coord t).symm rfl))))
    rw [hx]
    refine IsLocalDiffeomorphAt.of_comp_right (f := fun y => dO (γ y))
      (hγd.comp (K := 𝓡 3) (P := OverEuclidean 3 (openCompl hGc)) (dO.isLocalDiffeomorph _)) ?_
    have hFγ' : F ∘ (fun y => dO (γ y)) = fun y : U => dT y.1 := funext fun y => by
      show dT (F₀ (dO.symm (dO (γ y)))) = _
      rw [dO.symm_apply_apply, hFγ]
    rw [hFγ']
    exact ((isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ).prod (𝓡 2)) (n := ∞) U) y₀).comp
      (K := 𝓡 3) (P := OverEuclidean 3 (RealProdOverHalfSpace 2 (openProduct hP)))
      (dT.isLocalDiffeomorph _)
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) X
  obtain ⟨Ψ, hΨ⟩ := Manifold3.SmoothUniqueness.exists_diffeomorph_eqOn F hK hKr
  refine ⟨s / 2, (dO.trans Ψ).trans dT.symm, by positivity, by linarith, by linarith,
    fun y x hy hx => ?_⟩
  have hy0 : (0 : ℝ) < y.1.1 := y.2.1.1
  have hxK : dO x ∈ K := ⟨(halfLineMk y.1.1, y.1.2), by
    show halfLineCoord (halfLineMk y.1.1) ≤ s / 2
    rw [halfLineCoord_mk_of_nonneg hy0.le]; exact hy, by
    show _ = (dO.symm (dO x)).1
    rw [dO.symm_apply_apply]; exact hx.symm⟩
  show dT.symm (Ψ (dO x)) = y
  rw [hΨ hxK]
  show dT.symm (dT (F₀ (dO.symm (dO x)))) = y
  rw [dO.symm_apply_apply, dT.symm_apply_apply]
  have h1 := hband ⟨x.1, x.2.2⟩ ⟨y.1.2, y.2.2⟩ (halfLineMk y.1.1)
    (by rw [halfLineCoord_mk_of_nonneg hy0.le]; linarith) hx
  refine Subtype.ext (Prod.ext ?_ (congrArg Subtype.val h1.1))
  show ((h' _).2 : ℝ) = _
  rw [h1.2, halfLineCoord_mk_of_nonneg hy0.le]

end SkeinStructure.GraphBasis

end
