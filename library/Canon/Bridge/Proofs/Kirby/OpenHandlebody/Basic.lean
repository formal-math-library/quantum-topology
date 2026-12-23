import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SignatureBoxes

/-!
# Open embeddings of the interior of a handlebody

The computation of the signature of a handlebody in the other part of the library uses of the maps of the
dotted ball and of the handles little more than that they are open embeddings glued along the
collars of the tubes.  It is redone here for such maps, so that it applies to a manifold made of
topological copies of the handles; this file has the embeddings and their compact pieces.

## Main definitions

* `Canon.SpatialFramedLink.IsOpenHandlebodyEmbedding`: open embeddings exhibiting the interior of
  the handlebody of a framed link with dotted components in a space.
* `Canon.SpatialFramedLink.IsOpenHandlebodyEmbedding.handleBox`: the box of a handle.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Metric Filter Topology

namespace Canon

open BoxCochain

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

namespace SpatialFramedLink

/-- The maps `ψ` and `σ i` exhibit in the space `W` the interior of the handlebody of the framed
link `F` with dotted components `S`, without smoothness: `ψ` is an open embedding of the dotted
ball, each `σ i` one of the handle `ℂ × ℂ`, the handles are disjoint, and the part of a handle
over `‖a‖ > 1` is the radial collar of the tube `τ i`, the rest being outside the ball. -/
structure IsOpenHandlebodyEmbedding {W : Type*} [TopologicalSpace W] (F : SpatialFramedLink)
    (S : Finset (Fin F.numComponents))
    (τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
    (Δ : Fin F.numComponents → ℂ → EuclideanSpace ℝ (Fin 3))
    (ψ : EuclideanSpace ℝ (Fin 4) → W) (σ : {i // i ∉ S} → ℂ × ℂ → W) : Prop where
  tubes : F.toLink.HasTubeFramings τ F.framingNumber
  discs : F.toLink.IsSpanningDiscs S Δ
  isOpenEmbedding_ball :
    Topology.IsOpenEmbedding fun x : ↥(F.toLink.dottedBall S Δ) => ψ x
  isOpenEmbedding_handle : ∀ i, Topology.IsOpenEmbedding (σ i)
  attach : ∀ (i : {i // i ∉ S}) (t : ℝ) (z : ℂ) (r : ℝ), 1 < r →
    σ i (r * unitPoint t, z) = ψ (Link.collarRadius r • (toSphereThree (τ i (t, z))).1)
  handle_injective : ∀ i j p q, σ i p = σ j q → i = j ∧ p = q
  core_notMem : ∀ i p, ‖p.1‖ ≤ 1 → σ i p ∉ ψ '' F.toLink.dottedBall S Δ

/-- The map of the dotted ball is injective there. -/
theorem IsOpenHandlebodyEmbedding.ball_injective {W : Type*} [TopologicalSpace W]
    {F : SpatialFramedLink} {S : Finset (Fin F.numComponents)}
    {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {Δ : Fin F.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)}
    {ψ : EuclideanSpace ℝ (Fin 4) → W} {σ : {i // i ∉ S} → ℂ × ℂ → W}
    (h : F.IsOpenHandlebodyEmbedding S τ Δ ψ σ) : InjOn ψ (F.toLink.dottedBall S Δ) :=
  fun x hx y hy e => congrArg Subtype.val
    (h.isOpenEmbedding_ball.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) e)

namespace IsOpenHandlebodyEmbedding

open Link

variable {W : Type*} [TopologicalSpace W]
  {F : SpatialFramedLink} {S : Finset (Fin F.numComponents)}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {Δ : Fin F.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : E4 → W}
  {σ : {i // i ∉ S} → ℂ × ℂ → W}

/-- The collar of an undotted tube is in the dotted ball. -/
theorem smul_mem_dottedBall (h : F.IsOpenHandlebodyEmbedding S τ Δ ψ σ) (i : {i // i ∉ S}) (t : ℝ)
    (z : ℂ) {s : ℝ} (hs : s ∈ Ico (√2)⁻¹ 1) :
    s • (toSphereThree (τ i (t, z))).1 ∈ F.toLink.dottedBall S Δ := by
  have h0 : 0 ≤ s := le_trans (by positivity) hs.1
  refine ⟨by rw [mem_ball_zero_iff, norm_smul_toSphereThree h0]; exact hs.2,
    fun hp => disjoint_left.1 (h.tubes.1.disjoint_pushedDiscs_tubeCone ‖z‖) hp
      ⟨i, i.2, t, z, le_rfl, s, Ico_subset_Icc_self hs, rfl⟩⟩

/-- A handle point off the new part is a point of the collar. -/
theorem exists_collar (h : F.IsOpenHandlebodyEmbedding S τ Δ ψ σ) (i : {i // i ∉ S}) {p : ℂ × ℂ}
    (hp : 1 < ‖p.1‖) :
    ∃ t, p.1 = ‖p.1‖ * unitPoint t ∧
      σ i p = ψ (collarRadius ‖p.1‖ • (toSphereThree (τ i (t, p.2))).1) := by
  obtain ⟨r, t, hr, he⟩ := exists_eq_mul_unitPoint (z := p.1) (norm_pos_iff.1 (by linarith))
  have hn : ‖p.1‖ = r := by
    rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, unitPoint, Circle.norm_coe,
      mul_one]
  refine ⟨t, by rw [hn]; exact he, ?_⟩
  rw [hn, ← h.attach i t p.2 r (hn ▸ hp), ← he]

/-- A point of a handle is in the image of the ball exactly on the collar. -/
theorem handle_mem_image_ball_iff (h : F.IsOpenHandlebodyEmbedding S τ Δ ψ σ) (i : {i // i ∉ S})
    (p : ℂ × ℂ) : σ i p ∈ ψ '' F.toLink.dottedBall S Δ ↔ 1 < ‖p.1‖ := by
  refine ⟨fun hm => not_le.1 fun hle => h.core_notMem i p hle hm, fun hp => ?_⟩
  obtain ⟨t, -, he⟩ := h.exists_collar i hp
  exact ⟨_, h.smul_mem_dottedBall i t p.2 (Ioo_subset_Ico_self (collarRadius_mem hp)), he.symm⟩

/-- The kept set is compact. -/
theorem isCompact_keptSet (h : F.IsOpenHandlebodyEmbedding S τ Δ ψ σ) {ε r : ℝ} (hε : 0 < ε)
    (hr : 1 < r) (R : ℝ) : IsCompact (F.toLink.keptSet S Δ ψ σ ε r R) := by
  have hsub : closedBall 0 (collarRadius r) \ thickening ε (F.toLink.pushedDiscs S Δ) ⊆
      F.toLink.dottedBall S Δ := fun x hx =>
    ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hx.1).trans_lt (collarRadius_mem hr).2),
      fun hd => hx.2 (self_subset_thickening hε _ hd)⟩
  refine (((isCompact_closedBall _ _).diff isOpen_thickening).image_of_continuousOn
    ((continuousOn_iff_continuous_domRestrict.2 h.isOpenEmbedding_ball.continuous).mono hsub)).union
      (isCompact_iUnion fun i => ?_)
  exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
    (h.isOpenEmbedding_handle i).continuous

/-- The complement of a piece in the dotted ball is the free region. -/
theorem ball_mem_keptSet_iff (h : F.IsOpenHandlebodyEmbedding S τ Δ ψ σ) {ε r R : ℝ} (hε : 0 < ε)
    (hr : 1 < r) (ha : Disjoint (thickening ε (F.toLink.pushedDiscs S Δ)) (F.toLink.tubeCone S τ R))
    (x : ↥(F.toLink.dottedBall S Δ)) :
    ψ x ∈ F.toLink.keptSet S Δ ψ σ ε r R ↔ x ∉ F.toLink.freeRegion S τ Δ ε (collarRadius r) R := by
  have hx1 : ‖x.1‖ < 1 := mem_ball_zero_iff.1 x.2.1
  constructor
  · rintro hx hfree
    rcases hx with ⟨y, hy, he⟩ | hx
    · have hyC : y ∈ F.toLink.dottedBall S Δ :=
        ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hy.1).trans_lt (collarRadius_mem hr).2),
          fun hd => hy.2 (self_subset_thickening hε _ hd)⟩
      obtain rfl := h.ball_injective hyC x.2 he
      rcases hfree with hf | ⟨hf, -⟩
      exacts [hy.2 hf, absurd (mem_closedBall_zero_iff.1 hy.1) (not_le.2 hf)]
    · obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 hx
      have hp1 : 1 < ‖p.1‖ := (h.handle_mem_image_ball_iff i p).1 (he ▸ mem_image_of_mem ψ x.2)
      obtain ⟨t, -, hc⟩ := h.exists_collar i hp1
      have hx' : x.1 = collarRadius ‖p.1‖ • (toSphereThree (τ i (t, p.2))).1 :=
        h.ball_injective x.2 (h.smul_mem_dottedBall i t p.2
          (Ioo_subset_Ico_self (collarRadius_mem hp1))) (he.symm.trans hc)
      have hcone : x.1 ∈ F.toLink.tubeCone S τ R :=
        ⟨i, i.2, t, p.2, mem_closedBall_zero_iff.1 hp.2, _,
          Ioo_subset_Icc_self (collarRadius_mem hp1), hx'⟩
      rcases hfree with hf | ⟨-, hf⟩
      exacts [disjoint_left.1 ha hf hcone, hf hcone]
  · intro hfree
    simp only [Link.freeRegion, mem_ofPred_eq, not_or, not_and, not_not] at hfree
    by_cases hle : ‖x.1‖ ≤ collarRadius r
    · exact .inl ⟨x, ⟨mem_closedBall_zero_iff.2 hle, hfree.1⟩, rfl⟩
    · obtain ⟨i, hi, t, z, hz, s, hs, he⟩ := hfree.2 (not_le.1 hle)
      have hsn : ‖x.1‖ = s := by
        rw [he, norm_smul_toSphereThree (le_trans (by positivity) hs.1)]
      obtain ⟨r', hr', rfl⟩ := exists_collarRadius_eq (ρ := s)
        ⟨((collarRadius_mem hr).1.trans (not_le.1 hle)).trans_eq hsn, hsn ▸ hx1⟩
      have hlt : r' < r :=
        (collarRadius_lt_iff (by linarith) (by linarith)).1 (hsn ▸ not_le.1 hle)
      refine .inr (mem_iUnion.2 ⟨⟨i, hi⟩, (r' * unitPoint t, z), ⟨?_, ?_⟩, ?_⟩)
      · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, unitPoint, Circle.norm_coe,
          mul_one, Real.norm_of_nonneg (by linarith)]
        exact hlt.le
      · exact mem_closedBall_zero_iff.2 hz
      · rw [h.attach ⟨i, hi⟩ t z r' hr', he]

/-- Handle points with a short second coordinate are kept. -/
theorem handle_mem_keptSet (h : F.IsOpenHandlebodyEmbedding S τ Δ ψ σ) {ε r R : ℝ} (hr : 1 < r)
    (ha : Disjoint (thickening ε (F.toLink.pushedDiscs S Δ)) (F.toLink.tubeCone S τ R))
    (i : {i // i ∉ S}) {p : ℂ × ℂ} (hp : ‖p.2‖ ≤ R) :
    σ i p ∈ F.toLink.keptSet S Δ ψ σ ε r R := by
  by_cases hle : ‖p.1‖ ≤ r
  · exact .inr (mem_iUnion.2
      ⟨i, p, ⟨mem_closedBall_zero_iff.2 hle, mem_closedBall_zero_iff.2 hp⟩, rfl⟩)
  · have hp1 : 1 < ‖p.1‖ := hr.trans (not_le.1 hle)
    obtain ⟨t, -, hc⟩ := h.exists_collar i hp1
    refine .inl ⟨_, ⟨?_, fun ht => disjoint_left.1 ha ht
      ⟨i, i.2, t, p.2, hp, _, Ioo_subset_Icc_self (collarRadius_mem hp1), rfl⟩⟩, hc.symm⟩
    rw [mem_closedBall_zero_iff, norm_smul_toSphereThree (collarRadius_nonneg _)]
    exact (collarRadius_le_iff (by linarith) (by linarith)).2 (not_le.1 hle).le

/-- Handle points below the radius `r` with a long second coordinate are not kept. -/
theorem handle_notMem_keptSet (h : F.IsOpenHandlebodyEmbedding S τ Δ ψ σ) {ε r R : ℝ} (hε : 0 < ε)
    (hr : 1 < r) (i : {i // i ∉ S}) {p : ℂ × ℂ} (hpr : ‖p.1‖ < r) (hpR : R < ‖p.2‖) :
    σ i p ∉ F.toLink.keptSet S Δ ψ σ ε r R := by
  rintro (⟨y, hy, he⟩ | hm)
  · have hyC : y ∈ F.toLink.dottedBall S Δ :=
      ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hy.1).trans_lt (collarRadius_mem hr).2),
        fun hd => hy.2 (self_subset_thickening hε _ hd)⟩
    have hp1 : 1 < ‖p.1‖ := (h.handle_mem_image_ball_iff i p).1 (he ▸ mem_image_of_mem ψ hyC)
    obtain ⟨t, -, hc⟩ := h.exists_collar i hp1
    have hy' := h.ball_injective hyC (h.smul_mem_dottedBall i t p.2
      (Ioo_subset_Ico_self (collarRadius_mem hp1))) (he.trans hc)
    have hn := mem_closedBall_zero_iff.1 hy.1
    rw [hy', norm_smul_toSphereThree (collarRadius_nonneg _),
      collarRadius_le_iff (by linarith) (by linarith)] at hn
    linarith
  · obtain ⟨j, q, hq, he⟩ := mem_iUnion.1 hm
    obtain ⟨-, rfl⟩ := h.handle_injective j i q p he
    linarith [mem_closedBall_zero_iff.1 hq.2]

/-- Every compact set of the interior of the handlebody is in one of the pieces. -/
theorem exists_subset_keptSet (h : F.IsOpenHandlebodyEmbedding S τ Δ ψ σ) {K : Set W}
    (hK : IsCompact K) (hKX : K ⊆ ψ '' F.toLink.dottedBall S Δ ∪ ⋃ i, range (σ i)) :
    ∃ ε r R : ℝ, 0 < ε ∧ 1 < r ∧ 0 ≤ R ∧
      Disjoint (thickening ε (F.toLink.pushedDiscs S Δ)) (F.toLink.tubeCone S τ R) ∧
      K ⊆ F.toLink.keptSet S Δ ψ σ ε r R := by
  set C := F.toLink.dottedBall S Δ
  set D := F.toLink.pushedDiscs S Δ
  let a : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have ha0 : ∀ n, 0 < a n := fun n => by positivity
  let U : ℕ → Set E4 := fun n => ball 0 (1 - a n) \ cthickening (a n) D
  let Ω : ℕ → Set W := fun n =>
    (fun x : ↥C => ψ x) '' (Subtype.val ⁻¹' U n) ∪
      ⋃ i, σ i '' (ball 0 n ×ˢ ball 0 n)
  have hopen : ∀ n, IsOpen (Ω n) := fun n =>
    (h.isOpenEmbedding_ball.isOpenMap _ ((isOpen_ball.sdiff isClosed_cthickening).preimage
      continuous_subtype_val)).union (isOpen_iUnion fun i =>
        (h.isOpenEmbedding_handle i).isOpenMap _ (isOpen_ball.prod isOpen_ball))
  have hanti : ∀ {m n : ℕ}, m ≤ n → a n ≤ a m := fun hmn =>
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hmono : Monotone Ω := fun m n hmn => union_subset_union
    (image_mono (preimage_mono (sdiff_subset_sdiff (ball_subset_ball (by linarith [hanti hmn]))
      (cthickening_mono (hanti hmn) _))))
    (iUnion_mono fun i => image_mono (prod_mono (ball_subset_ball (by exact_mod_cast hmn))
      (ball_subset_ball (by exact_mod_cast hmn))))
  have hcover : K ⊆ ⋃ n, Ω n := fun w hw => by
    rcases hKX hw with ⟨x, hx, rfl⟩ | hw
    · have hD : IsClosed D := (isCompact_pushedDiscs h.discs).isClosed
      obtain ⟨δ, hδ, hd⟩ : ∃ δ > 0, x ∉ cthickening δ D := by
        have h' : x ∉ closure D := by rw [hD.closure_eq]; exact hx.2
        rw [closure_eq_iInter_cthickening] at h'
        simpa only [mem_iInter, not_forall, exists_prop] using h'
      have hx1 := mem_ball_zero_iff.1 hx.1
      obtain ⟨n, hn⟩ := exists_nat_gt (max δ⁻¹ (1 - ‖x‖)⁻¹)
      have hn1 : a n < δ ∧ a n < 1 - ‖x‖ := by
        constructor <;>
        · rw [show a n = ((n : ℝ) + 1)⁻¹ from one_div _, inv_lt_comm₀ (by positivity) (by linarith)]
          linarith [le_max_left δ⁻¹ (1 - ‖x‖)⁻¹, le_max_right δ⁻¹ (1 - ‖x‖)⁻¹]
      exact mem_iUnion.2 ⟨n, .inl ⟨⟨x, hx⟩, ⟨mem_ball_zero_iff.2 (by linarith [hn1.2]),
        fun hc => hd (cthickening_mono hn1.1.le _ hc)⟩, rfl⟩⟩
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hw
      obtain ⟨n, hn⟩ := exists_nat_gt (max ‖p.1‖ ‖p.2‖)
      exact mem_iUnion.2 ⟨n, .inr (mem_iUnion.2 ⟨i, p,
        ⟨mem_ball_zero_iff.2 ((le_max_left _ _).trans_lt hn),
          mem_ball_zero_iff.2 ((le_max_right _ _).trans_lt hn)⟩, rfl⟩)⟩
  obtain ⟨n, hn⟩ := hK.elim_directed_cover Ω hopen hcover hmono.directed_le
  obtain ⟨ε₀, hε₀, had⟩ := h.tubes.1.exists_disjoint_thickening h.discs (n : ℝ)
  obtain ⟨r, hr, hrn⟩ : ∃ r, 1 < r ∧ 1 - a n < collarRadius r := by
    have ht : ∀ᶠ r in 𝓝 (1 : ℝ), 1 - a n < collarRadius r :=
      continuous_collarRadius_comp.eventually_const_lt (by rw [collarRadius_one]; linarith [ha0 n])
    exact (eventually_nhdsWithin_of_forall (s := Ioi (1 : ℝ)) fun _ h => h).and
      (nhdsWithin_le_nhds ht) |>.exists
  refine ⟨min ε₀ (a n), r, n, lt_min hε₀ (ha0 n), hr, Nat.cast_nonneg n,
    had.mono_left (thickening_mono (min_le_left _ _) _), fun w hw => ?_⟩
  rcases hn hw with ⟨x, ⟨hx1, hx2⟩, rfl⟩ | hw
  · exact .inl ⟨x, ⟨mem_closedBall_zero_iff.2 ((mem_ball_zero_iff.1 hx1).trans hrn).le,
      fun ht => hx2 (thickening_subset_cthickening _ _ (thickening_mono (min_le_right _ _) _ ht))⟩,
        rfl⟩
  · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hw
    exact h.handle_mem_keptSet hr (had.mono_left (thickening_mono (min_le_left _ _) _)) i
      (mem_ball_zero_iff.1 hp.2).le

section

variable {W : Type} [TopologicalSpace W]
  {F : SpatialFramedLink} {S : Finset (Fin F.numComponents)}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {Δ : Fin F.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : EuclideanSpace ℝ (Fin 4) → W} {σ : {i // i ∉ S} → ℂ × ℂ → W}

/-- The handle `j` as a continuous map. -/
def handleMap (h : F.IsOpenHandlebodyEmbedding S τ Δ ψ σ) (j : {i // i ∉ S}) : C(ℂ × ℂ, W) :=
  ⟨σ j, (h.isOpenEmbedding_handle j).continuous⟩

/-- The box of the handle `j` for the sign `e`. -/
def handleBox (h : F.IsOpenHandlebodyEmbedding S τ Δ ψ σ) (e : {i // i ∉ S} → ℝ)
    (j : {i // i ∉ S}) : C(Fin 4 → ℝ, W) :=
  (h.handleMap j).comp (Link.boxMap (e j))

/-- The box of a handle is openly embedded in the manifold. -/
theorem isOpenEmbedding_handleBox (h : F.IsOpenHandlebodyEmbedding S τ Δ ψ σ)
    {e : {i // i ∉ S} → ℝ} (j : {i // i ∉ S}) (he : e j ≠ 0) :
    IsOpenEmbedding (h.handleBox e j) :=
  (h.isOpenEmbedding_handle j).comp (Link.isOpenEmbedding_boxMap he)

end

end IsOpenHandlebodyEmbedding

end SpatialFramedLink

end Canon

end
