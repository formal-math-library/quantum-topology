/-
Sphere systems can be cut until they meet the boundary of each tetrahedron in rims of discs.
-/
import Canon.Bridge.Proofs.KneserMilnor.Basic
import Canon.Bridge.Proofs.KneserMilnor.TetraFrame

/-!
# Disc rims for a sphere system

In each tetrahedron of a mesh the zeros of a sphere system are tubes near the boundary.  Handle
cuts at innermost circles of levels of the height close the lower parts of the tubes to discs with
rims on the boundary; what is above floats inside the tetrahedron.  The cuts are inside the
tetrahedra, so they keep the zeros on the triangles, and a step that keeps sphere systems and does
not lower the number of good pieces is all that is needed of a cut.

* `KneserMilnor.exists_hasDiscRims_of_step`
-/

open Set Metric Filter Function Topology Geometry Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N]
  {K : SimplicialComplex ℝ E} {φ : E → N} {h h₁ : N → ℝ} {σ τ : ℝ}

/-- A cut along a meridian disc keeps sphere systems and loses no good piece. -/
private def CutStep (K : SimplicialComplex ℝ E) (φ : E → N) : Prop :=
  ∀ (h h₁ : N → ℝ) (σ τ : ℝ) (e : OpenPartialHomeomorph (ℂ × ℝ) N), IsSphereSystem h →
    (σ = 1 ∨ σ = -1) → IsMeridianChart (fun x => σ * h x) e →
    IsHandleCut (fun x => σ * h x) e τ h₁ → e '' slab τ ⊆ interior (φ '' K.space) →
    IsSphereSystem (fun x => σ * h₁ x) ∧
      (goodPieces K φ h).encard ≤ (goodPieces K φ fun x => σ * h₁ x).encard

/-- A sphere system inside the mesh and in general position with it. -/
private structure IsAdmissible (K : SimplicialComplex ℝ E) (φ : E → N) (h : N → ℝ) : Prop where
  isSphereSystem : IsSphereSystem h
  zero_subset : {x | h x = 0} ⊆ interior (φ '' K.space)
  isTransverseTo : IsTransverseTo K (h ∘ φ)

/-- The system `h'` has no more crossings and no fewer good pieces than `h`. -/
private def IsBetter (K : SimplicialComplex ℝ E) (φ : E → N) (h h' : N → ℝ) : Prop :=
  crossingNumber K (h' ∘ φ) ≤ crossingNumber K (h ∘ φ) ∧
    (goodPieces K φ h).encard ≤ (goodPieces K φ h').encard

/-- In the tetrahedron `s` the zeros that reach the boundary form discs with rims there. -/
private def HasRimsIn (s : Finset E) (f : E → ℝ) : Prop :=
  ∃ D, IsClopenPart D ({x | f x = 0} ∩ convexHull ℝ (s : Set E)) ∧
    AreDiscs {x | ∃ v ∈ s, x ∈ convexHull ℝ ((s : Set E) \ {v})} D ∧
    ∀ x ∈ {x | f x = 0} ∩ convexHull ℝ (s : Set E),
      (∃ v ∈ s, x ∈ convexHull ℝ ((s : Set E) \ {v})) → x ∈ D

/-- Off the slab the sign times the cut function has the signs of the old one. -/
private theorem sign_mul_iff {e : OpenPartialHomeomorph (ℂ × ℝ) N} (hσ : σ = 1 ∨ σ = -1)
    (hc : IsHandleCut (fun x => σ * h x) e τ h₁) {x : N} (hx : x ∉ e '' slab τ) :
    (0 < σ * h₁ x ↔ 0 < h x) ∧ (σ * h₁ x = 0 ↔ h x = 0) :=
  sign_mul_iff_of_iff hσ (hc.pos_iff x hx) (hc.eq_zero_iff x hx)

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- A cut with slab inside one open tetrahedron keeps a system admissible, makes it no worse and
changes no zero in the other faces. -/
private theorem IsAdmissible.handleCut (hstep : CutStep K φ) (hK : IsMesh K φ)
    (ha : IsAdmissible K φ h) {e : OpenPartialHomeomorph (ℂ × ℝ) N} (hσ : σ = 1 ∨ σ = -1)
    (he : IsMeridianChart (fun x => σ * h x) e) (hc : IsHandleCut (fun x => σ * h x) e τ h₁)
    (hslab : e '' slab τ ⊆ interior (φ '' K.space)) {s : Finset E} (h4 : s.card = 4)
    (hdisj : ∀ t ∈ K.faces, ¬ s ⊆ t → Disjoint (φ '' convexHull ℝ (t : Set E)) (e '' slab τ)) :
    IsAdmissible K φ (fun x => σ * h₁ x) ∧ IsBetter K φ h (fun x => σ * h₁ x) ∧
      ∀ t ∈ K.faces, ¬ s ⊆ t → {x | σ * h₁ (φ x) = 0} ∩ convexHull ℝ (t : Set E) =
        {x | h (φ x) = 0} ∩ convexHull ℝ (t : Set E) := by
  obtain ⟨hs', hle⟩ := hstep h h₁ σ τ e ha.isSphereSystem hσ he hc hslab
  have hlow : ∀ t ∈ K.faces, t.card ≤ 3 → ¬ s ⊆ t := fun t _ h3 hst => by
    have := Finset.card_le_card hst
    omega
  have hoff : ∀ t ∈ K.faces, ¬ s ⊆ t → ∀ x ∈ convexHull ℝ (t : Set E), φ x ∉ e '' slab τ :=
    fun t ht hst x hx => disjoint_left.1 (hdisj t ht hst) (mem_image_of_mem φ hx)
  have hsame : ∀ t ∈ K.faces, ¬ s ⊆ t → {x | σ * h₁ (φ x) = 0} ∩ convexHull ℝ (t : Set E) =
      {x | h (φ x) = 0} ∩ convexHull ℝ (t : Set E) := fun t ht hst => Set.ext fun x =>
    and_congr_left fun hx => (sign_mul_iff hσ hc (hoff t ht hst x hx)).2
  refine ⟨⟨hs', fun x hx => ?_, ?_⟩, ⟨le_of_eq (congrArg ncard ?_), hle⟩, hsame⟩
  · by_cases hxs : x ∈ e '' slab τ
    exacts [hslab hxs, ha.zero_subset ((sign_mul_iff hσ hc hxs).2.1 hx)]
  · refine isTransverseTo_of_eventually_pos hK ha.isSphereSystem.contMDiff hs'.contMDiff
      hs'.regular ha.isTransverseTo fun t ht h3 x hxt hx0 => ?_
    have hxs := hoff t ht (hlow t ht h3) x hxt
    refine ⟨(sign_mul_iff hσ hc hxs).2.1 hx0, ?_⟩
    filter_upwards [((isCompact_slab τ).image_of_continuousOn
      (e.continuousOn.mono hc.slab_subset)).isClosed.isOpen_compl.mem_nhds hxs] with y hy
    exact (sign_mul_iff hσ hc hy).1.2
  · ext x
    refine ⟨fun ⟨h0, t, ht, h2, hxt⟩ => ⟨?_, t, ht, h2, hxt⟩,
      fun ⟨h0, t, ht, h2, hxt⟩ => ⟨?_, t, ht, h2, hxt⟩⟩
    · exact ((hsame t ht (hlow t ht (by omega))).subset ⟨h0, hxt⟩).1
    · exact ((hsame t ht (hlow t ht (by omega))).symm.subset ⟨h0, hxt⟩).1

variable [FiniteDimensional ℝ E] {s : Finset E} {b : AffineBasis (Fin 4) ℝ E3}
  {a : E3 →ᵃ[ℝ] E} {ψ : OpenPartialHomeomorph E3 N}

/-- The tubes near the boundary of one tetrahedron are cut one after another. -/
private theorem exists_rims_of_shellPart (hstep : CutStep K φ) (hK : IsMesh K φ)
    (hF : IsTetraFrame K φ s b a ψ) {ε : ℝ} {X : Type} [TopologicalSpace X] [CompactSpace X]
    [Finite (ConnectedComponents X)] {G : X × Icc (0 : ℝ) ε → E3} (hG : IsEmbedding G)
    (hht : ∀ q, baryHeight b (G q) = q.2) {h₀ : E3 → ℝ} (hd₀ : ContDiff ℝ ∞ h₀)
    (hreg₀ : ∀ x ∈ convexHull ℝ (range b), h₀ x = 0 → fderiv ℝ h₀ x ≠ 0)
    (hker : ∀ x ∈ convexHull ℝ (range b), h₀ x = 0 → 0 < baryHeight b x →
      baryHeight b x ≤ ε → ∃ v, fderiv ℝ h₀ x v = 0 ∧ fderiv ℝ (baryHeight b) x v ≠ 0) (M : ℕ) :
    ∀ (h : N → ℝ) (lo hi : ℝ) (A : Set (ConnectedComponents X)), A.ncard = M →
      IsAdmissible K φ h → 0 < lo → lo < hi → hi ≤ ε →
      IsShellPart b G (fun x => h (ψ x)) h₀ lo hi A →
      ∃ h', IsAdmissible K φ h' ∧ IsBetter K φ h h' ∧
        (∀ t ∈ K.faces, ¬ s ⊆ t → {x | h' (φ x) = 0} ∩ convexHull ℝ (t : Set E) =
          {x | h (φ x) = 0} ∩ convexHull ℝ (t : Set E)) ∧
        HasRimsIn s (h' ∘ φ) := by
  induction M using Nat.strong_induction_on with
  | _ M ih => ?_
  intro h lo hi A hM ha hlo hlohi hhi hp
  set Δ := convexHull ℝ (range b)
  obtain ⟨D, hDc, hDlo, hD, -, heq⟩ := hp.exists_discs
  rcases A.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
  · -- no tube is left: the low zeros are the discs
    refine ⟨h, ha, ⟨le_rfl, le_rfl⟩, fun _ _ _ => rfl, a '' D, ?_⟩
    rw [tube, show {q : X × Icc (0 : ℝ) ε | ConnectedComponents.mk q.1 ∈
      (∅ : Set (ConnectedComponents X)) ∧ (q.2 : ℝ) ≤ hi} = ∅ from
        eq_empty_of_forall_notMem fun q hq => hq.1, image_empty, union_empty] at heq
    have hDsub : D ⊆ {x | h (ψ x) = 0} ∩ Δ := fun x hx => (heq.symm.subset hx).1
    rw [← hF.image_frontier, show {x | (h ∘ φ) x = 0} ∩ convexHull ℝ (s : Set E) =
      a '' ({x | h (ψ x) = 0} ∩ Δ) from (hF.image_zeros h).symm]
    refine ⟨⟨image_mono hDsub, ?_, ?_⟩, hD.image hF.isEmbedding, ?_⟩
    · exact (((finite_range b).isCompact_convexHull (𝕜 := ℝ)).of_isClosed_subset hDc
        (hDsub.trans inter_subset_right) |>.image a.continuous_of_finiteDimensional).isClosed
    · rintro _ ⟨x, hx, rfl⟩
      have hev : ∀ᶠ y in 𝓝 x, y ∈ {x | h (ψ x) = 0} ∩ Δ → y ∈ D := by
        filter_upwards [(continuous_baryHeight b).continuousAt.eventually_lt_const
          ((hDlo x hx).trans hlohi)] with y hy hyZ
        exact heq.subset ⟨hyZ, hy.le⟩
      rw [hF.isEmbedding.nhds_eq_comap, eventually_comap] at hev
      filter_upwards [hev] with z hz
      rintro ⟨y, hy, rfl⟩
      exact mem_image_of_mem a (hz y rfl hy)
    · rintro _ ⟨x, hx, rfl⟩ hxf
      have hxfr : a x ∈ a '' frontier Δ := hF.image_frontier.symm ▸ hxf
      rw [hF.injective.mem_set_image] at hxfr
      refine mem_image_of_mem a (heq.subset ⟨hx, show baryHeight b x ≤ hi from ?_⟩)
      refine le_trans (not_lt.1 fun hpos => hxfr.2 ?_) (hlo.trans hlohi).le
      exact (mem_interior_convexHull_iff_baryHeight_pos b x).2 ⟨hx.2, hpos⟩
  -- the next circle
  obtain ⟨x₀, rfl⟩ := ConnectedComponents.surjective_coe c₀
  set m := (lo + hi) / 2 with hmdef
  obtain ⟨H, hH, hHe, hHreg, -⟩ := hF.exists_contDiff hK ha.isSphereSystem.contMDiff
    ha.isSphereSystem.regular
  have hHval : ∀ x ∈ Δ, H x = h (ψ x) := fun x hx => hHe.self_of_nhdsSet hx
  have htr := hp.exists_kernel_vector (m := m) hH hHe hd₀ hreg₀
    (fun x hx h0 hxm => hker x hx h0 (by linarith) (by linarith)) (by linarith) (by linarith)
  obtain ⟨-, -, σ, hσ, e, he, hheight, hint, -⟩ := exists_levelChart b (I := {0})
    (h := fun _ => H) (fun _ _ => hH) (fun _ _ => hHreg) (by simp) (show 0 < m by linarith)
    (fun _ _ => htr) (by
      have hmI : m ∈ Icc (0 : ℝ) ε := ⟨by linarith, by linarith⟩
      refine ⟨0, by simp, G (x₀, ⟨m, hmI⟩), ?_⟩
      obtain ⟨⟨h1, h2⟩, -⟩ := heq.symm.subset
        (.inr ⟨(x₀, ⟨m, hmI⟩), ⟨hc₀, show m ≤ hi by linarith⟩, rfl⟩)
      exact ⟨h2, (hHval _ h2).trans h1, hht _⟩)
  obtain ⟨τ₀, hτ₀, hslab⟩ := exists_slab_subset e.open_source he.disc_subset
  set τ := min (τ₀ / 2) ((hi - lo) / 8)
  have hτ : 0 < τ := lt_min (half_pos hτ₀) (by linarith)
  have hτle : τ ≤ τ₀ / 2 ∧ τ ≤ (hi - lo) / 8 := ⟨min_le_left _ _, min_le_right _ _⟩
  have hsrc : slab (2 * τ) ⊆ e.source := hslab _ (by linarith [hτle.1])
  have hesrc : e.target ⊆ ψ.source := fun y hy => hF.subset_source (interior_subset (hint hy))
  have hhe : ∀ y ∈ e.target, σ * H y = σ * h (ψ y) := fun y hy =>
    congrArg (σ * ·) (hHval y (interior_subset (hint hy)))
  have he' : IsMeridianChart (fun x => σ * h (ψ x)) e :=
    ⟨he.contMDiffOn, he.contMDiffOn_symm, he.disc_subset,
      fun p hp' => (iff_of_eq (congrArg (0 < ·) (hhe _ (e.map_source hp')).symm)).trans
        (he.pos_iff p hp'),
      fun p hp' => (iff_of_eq (congrArg (· = 0) (hhe _ (e.map_source hp')).symm)).trans
        (he.eq_zero_iff p hp')⟩
  have heN : IsMeridianChart (fun x => σ * h x) (e.trans ψ) :=
    he.trans hF.contMDiffOn hF.contMDiffOn_symm hesrc hhe
  have hτsrc : slab τ ⊆ e.source := hslab τ (by linarith [hτle.1])
  have hτN : slab τ ⊆ (e.trans ψ).source := fun p hp' =>
    ⟨hτsrc hp', hesrc (e.map_source (hτsrc hp'))⟩
  obtain ⟨h₁, hc⟩ := heN.exists_isHandleCut (contMDiff_const.mul ha.isSphereSystem.contMDiff)
    (fun x hx => mfderiv_sign_mul_ne_zero hσ ha.isSphereSystem.regular hx) hτ hτN
  have hslabI : (e.trans ψ) '' slab τ ⊆ ψ '' interior Δ := by
    rintro _ ⟨p, hp', rfl⟩
    exact mem_image_of_mem ψ (hint (e.map_source (hτsrc hp')))
  obtain ⟨ha', hb, hsame⟩ := ha.handleCut hstep hK hσ heN hc
    (hslabI.trans hF.image_interior_subset) hF.card_eq
    fun t ht hst => (hF.disjoint_face_interior hK ht hst).mono_right hslabI
  -- one tube fewer
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨lo', hi', A', h1, h2, h3, hA', hp'⟩ := hp.exists_handleCut hG hht hlo hhi hσ0 he'
    hheight hint hτ hsrc (by linarith [hτle.2]) (by linarith [hτle.2])
    (k := fun x => σ * h₁ (ψ x))
    (fun x hx hxs => sign_mul_iff hσ hc (by
      rintro ⟨p, hp', hpx⟩
      exact hxs ⟨p, hp', ψ.injOn (hesrc (e.map_source (hτsrc hp'))) (hF.subset_source hx) hpx⟩))
    (fun p hp' => (mul_eq_zero_iff_left hσ0).trans (hc.eq_zero_iff_chart p (hτN hp')))
  obtain ⟨h', ha'', hb', hsame', hrims⟩ := ih A'.ncard
    (hM ▸ ncard_lt_ncard hA' (toFinite _)) (fun x => σ * h₁ x) lo' hi' A' rfl ha'
    (hlo.trans_le h1) h2 (h3.trans hhi) hp'
  exact ⟨h', ha'', ⟨hb'.1.trans hb.1, hb.2.trans hb'.2⟩,
    fun t ht hst => (hsame' t ht hst).trans (hsame t ht hst), hrims⟩

/-- In one tetrahedron a system can be cut to have rims, the zeros in the other faces staying. -/
private theorem IsAdmissible.exists_rimsIn (hstep : CutStep K φ) (hK : IsMesh K φ)
    (ha : IsAdmissible K φ h) (hs : s ∈ K.faces) (h4 : s.card = 4) :
    ∃ h', IsAdmissible K φ h' ∧ IsBetter K φ h h' ∧
      (∀ t ∈ K.faces, ¬ s ⊆ t → {x | h' (φ x) = 0} ∩ convexHull ℝ (t : Set E) =
        {x | h (φ x) = 0} ∩ convexHull ℝ (t : Set E)) ∧
      HasRimsIn s (h' ∘ φ) := by
  obtain ⟨b, a, ψ, hF⟩ := exists_tetraFrame hK hs h4
  set Δ := convexHull ℝ (range b)
  obtain ⟨H, hH, hHe, hHreg, hHT⟩ := hF.exists_contDiff hK ha.isSphereSystem.contMDiff
    ha.isSphereSystem.regular
  obtain ⟨ε, hε, hker, hGex⟩ := exists_shell b (n := 0) (f := fun _ => H) (fun _ _ => hH)
    fun _ _ => hHT ha.isTransverseTo
  obtain ⟨G, hG, hGr, hht, -⟩ := hGex 0 le_rfl
  have hHval : {x | H x = 0} ∩ Δ = {x | h (ψ x) = 0} ∩ Δ := Set.ext fun x =>
    and_congr_left fun hx => iff_of_eq (congrArg (· = 0) (hHe.self_of_nhdsSet hx))
  have hGr' : range G = {x | h (ψ x) = 0} ∩ Δ ∩ {x | baryHeight b x ≤ ε} :=
    hGr.trans (congrArg (· ∩ _) hHval)
  let X : Type := {x : E3 // x ∈ {x | H x = 0} ∩ Δ ∧ baryHeight b x = ε}
  have : CompactSpace X := isCompact_iff_compactSpace.1 <|
    (((finite_range b).isCompact_convexHull (𝕜 := ℝ)).inter_left
      (isClosed_eq hH.continuous continuous_const)).inter_right
      (isClosed_eq (continuous_baryHeight b) continuous_const)
  have hsys := ha.isSphereSystem
  have : Finite (ConnectedComponents X) :=
    hF.finite_tubes hsys.contMDiff hsys.regular hsys.isCompact_zeros hε hG hGr' hht
  exact exists_rims_of_shellPart hstep hK hF hG hht hH hHreg
    (fun x hx h0 => hker 0 le_rfl x ⟨h0, hx⟩) _ h (ε / 2) ε univ rfl ha (half_pos hε)
    (half_lt_self hε) le_rfl (isShellPart_univ (ε / 2) hGr' hHe)

/-- A sphere system in the mesh can be cut, with no more crossings and no fewer good pieces, to
one whose spheres meet the boundary of each tetrahedron in rims of discs. -/
theorem exists_hasDiscRims_of_step
    (hstep : ∀ (h h₁ : N → ℝ) (σ τ : ℝ) (e : OpenPartialHomeomorph (ℂ × ℝ) N),
      IsSphereSystem h → (σ = 1 ∨ σ = -1) → IsMeridianChart (fun x => σ * h x) e →
      IsHandleCut (fun x => σ * h x) e τ h₁ → e '' slab τ ⊆ interior (φ '' K.space) →
      IsSphereSystem (fun x => σ * h₁ x) ∧
        (goodPieces K φ h).encard ≤ (goodPieces K φ fun x => σ * h₁ x).encard)
    (hK : IsMesh K φ) (hh : IsSphereSystem h) (hz : {x | h x = 0} ⊆ interior (φ '' K.space))
    (hT : IsTransverseTo K (h ∘ φ)) :
    ∃ h', IsSphereSystem h' ∧ {x | h' x = 0} ⊆ interior (φ '' K.space) ∧
      IsTransverseTo K (h' ∘ φ) ∧ crossingNumber K (h' ∘ φ) ≤ crossingNumber K (h ∘ φ) ∧
      (goodPieces K φ h).encard ≤ (goodPieces K φ h').encard ∧ HasDiscRims K (h' ∘ φ) := by
  classical
  set T := hK.finite.toFinset.filter fun t => t.card = 4
  suffices key : ∀ S ⊆ T, ∃ h', IsAdmissible K φ h' ∧ IsBetter K φ h h' ∧
      ∀ t ∈ S, HasRimsIn t (h' ∘ φ) by
    obtain ⟨h', ha, hb, hr⟩ := key T subset_rfl
    refine ⟨h', ha.isSphereSystem, ha.zero_subset, ha.isTransverseTo, hb.1, hb.2,
      fun t ht h4 x hx hxf => ?_⟩
    obtain ⟨D, hD, hDd, hmem⟩ := hr t (Finset.mem_filter.2 ⟨hK.finite.mem_toFinset.2 ht, h4⟩)
    obtain ⟨e, he⟩ := hDd x (hmem x hx hxf)
    exact ⟨e.trans (Homeomorph.setCongr (hD.connectedComponentIn_eq (hmem x hx hxf))), he⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    exact fun _ => ⟨h, ⟨hh, hz, hT⟩, ⟨le_rfl, le_rfl⟩, fun t ht => (Finset.notMem_empty t ht).elim⟩
  | insert s S hsS ih =>
    intro hsub
    obtain ⟨h', ha, hb, hr⟩ := ih fun t ht => hsub (Finset.mem_insert_of_mem ht)
    obtain ⟨hsK, h4⟩ := Finset.mem_filter.1 (hsub (Finset.mem_insert_self s S))
    obtain ⟨h'', ha', hb', hsame, hrs⟩ :=
      ha.exists_rimsIn hstep hK (hK.finite.mem_toFinset.1 hsK) h4
    refine ⟨h'', ha', ⟨hb'.1.trans hb.1, hb.2.trans hb'.2⟩, fun t ht => ?_⟩
    rcases Finset.mem_insert.1 ht with rfl | htS
    · exact hrs
    · obtain ⟨htK, ht4⟩ := Finset.mem_filter.1 (hsub ht)
      have hst : ¬ s ⊆ t := fun hst => hsS <|
        (Finset.eq_of_subset_of_card_le hst (ht4.trans h4.symm).le).symm ▸ htS
      have heq := hsame t (hK.finite.mem_toFinset.1 htK) hst
      have hrt := hr t htS
      simp only [HasRimsIn, comp_apply, heq] at hrt ⊢
      exact hrt

end KneserMilnor
