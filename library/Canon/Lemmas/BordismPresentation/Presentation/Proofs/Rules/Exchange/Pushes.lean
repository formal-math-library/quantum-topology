/-
Isotopies of closed surfaces used to separate and to smooth the data of two handles.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.DiscSquash
import Canon.Lemmas.Surface.EndIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlaneExhaustion
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDiscNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDiscParam
import Canon.Other.Proofs.Lemmas.Topology.Plane.EmbeddingExtension
import Canon.Other.Proofs.Lemmas.Topology.Plane.Smoothing.Small
import Canon.Other.Proofs.Manifold.Isotopy

/-!
# Pushes of closed surfaces

A motion with compact support of an open piece of a compact surface extends to a family of
homeomorphisms of the surface.  So a compact set which misses the middle circle of an open tube
can be pushed off the band of width one, fixing that circle, and an embedded closed disc can be
moved onto a smooth one by an isotopy supported in a given neighbourhood.

## Main results

* `BordismPresentation.Surgery.exists_family_extend`: the extension.
* `BordismPresentation.Surgery.exists_family_off_band`: pushing off a band.
* `BordismPresentation.Surgery.exists_family_smooth_plane`: smoothing a disc.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology

noncomputable section

namespace BordismPresentation.Surgery

section Extend

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [CompactSpace X]

/-- A motion with compact support of an open piece extends by the identity to a family of
homeomorphisms of a compact space. -/
theorem exists_family_extend {j : Y → X} (hj : IsOpenEmbedding j) {g : I → Y → Y}
    (hg : Continuous fun p : I × Y => g p.1 p.2) (hb : ∀ t, Bijective (g t))
    (h0 : ∀ y, g 0 y = y) {S : Set Y} (hS : IsCompact S) (hgS : ∀ t y, y ∉ S → g t y = y) :
    ∃ P : I → X ≃ₜ X, Continuous (fun p : I × X => P p.1 p.2) ∧ P 0 = Homeomorph.refl X ∧
      (∀ t y, P t (j y) = j (g t y)) ∧ ∀ t x, x ∉ j '' S → P t x = x := by
  have hc := Surface.continuous_extendThrough hj hg hS hgS
  have hj' : ∀ t y, Surface.extendThrough j (g t) (j y) = j (g t y) := fun t y =>
    Surface.extendThrough_apply hj.injective _ y
  have hout : ∀ t x, x ∉ range j → Surface.extendThrough j (g t) x = x := fun t x hx =>
    Surface.extendThrough_of_notMem _ hx
  have hbij : ∀ t, Bijective (Surface.extendThrough j (g t)) := fun t => by
    refine ⟨fun x x' h => ?_, fun x => ?_⟩
    · by_cases hx : x ∈ range j <;> by_cases hx' : x' ∈ range j
      · obtain ⟨y, rfl⟩ := hx
        obtain ⟨y', rfl⟩ := hx'
        rw [hj', hj'] at h
        rw [(hb t).1 (hj.injective h)]
      · obtain ⟨y, rfl⟩ := hx
        rw [hj', hout t x' hx'] at h
        exact absurd ⟨_, h⟩ hx'
      · obtain ⟨y', rfl⟩ := hx'
        rw [hout t x hx, hj'] at h
        exact absurd ⟨_, h.symm⟩ hx
      · rwa [hout t x hx, hout t x' hx'] at h
    · by_cases hx : x ∈ range j
      · obtain ⟨y, rfl⟩ := hx
        obtain ⟨y', rfl⟩ := (hb t).2 y
        exact ⟨j y', hj' t y'⟩
      · exact ⟨x, hout t x hx⟩
  refine ⟨fun t => Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hbij t))
    (hc.comp (Continuous.prodMk_right t)), hc, Homeomorph.ext fun x => ?_, hj',
    fun t x hx => Surface.extendThrough_of_notMem_image hj.injective (hgS t) hx⟩
  show Surface.extendThrough j (g 0) x = x
  by_cases hx : x ∈ range j
  · obtain ⟨y, rfl⟩ := hx
    rw [hj', h0]
  · exact hout 0 x hx

/-- **Pushing off a band.**  A compact set which misses the middle circle of an open tube is
pushed off the band of width one by a family of homeomorphisms which fix that circle. -/
theorem exists_family_off_band {τ : Circle × ℝ → X} (hτ : IsOpenEmbedding τ) {C : Set X}
    (hC : IsCompact C) (hC0 : Disjoint C (τ '' (univ ×ˢ {0}))) :
    ∃ P : I → X ≃ₜ X, Continuous (fun p : I × X => P p.1 p.2) ∧ P 0 = Homeomorph.refl X ∧
      (∀ t u, P t (τ (u, 0)) = τ (u, 0)) ∧
      Disjoint (P 1 '' C) (τ '' (univ ×ˢ Icc (-1 : ℝ) 1)) := by
  -- the heights at which the set meets the band stay away from zero
  have hA : IsCompact ((univ ×ˢ Icc (-1 : ℝ) 1) ∩ τ ⁻¹' C) :=
    (isCompact_univ.prod isCompact_Icc).inter_right (hC.isClosed.preimage hτ.continuous)
  obtain ⟨δ, hδ, hδA⟩ := (hA.image (continuous_abs.comp continuous_snd)).exists_forall_le'
    (f := id) continuousOn_id (a := 0) (by
      rintro _ ⟨⟨u, r⟩, ⟨-, hp⟩, rfl⟩
      refine (abs_nonneg r).lt_of_ne fun h => disjoint_left.1 hC0 hp ⟨(u, r), ⟨mem_univ _, ?_⟩, rfl⟩
      exact abs_eq_zero.1 h.symm)
  -- the push of the half line, fixing the rest
  let f : ℝ → ℝ → ℝ := fun k u => max u (min (k * u) (3 / 2 + u / 2))
  let g : I → ℝ → ℝ := fun t u => f (1 + t * (2 / min δ 1)) (-f (1 + t * (2 / min δ 1)) (-u))
  have hd : 0 < min δ 1 := lt_min hδ one_pos
  have hk : ∀ t : I, 1 ≤ 1 + (t : ℝ) * (2 / min δ 1) := fun t =>
    le_add_of_nonneg_right (mul_nonneg t.2.1 (div_pos two_pos hd).le)
  have hf0 : ∀ k, 1 ≤ k → ∀ u ≤ 0, f k u = u := fun k hk u hu =>
    max_eq_left ((min_le_left _ _).trans (by nlinarith))
  have hf3 : ∀ k u, 3 ≤ u → f k u = u := fun k u hu =>
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hfm : ∀ k, 1 ≤ k → StrictMono (f k) := fun k hk u u' h =>
    max_lt_max h (min_lt_min (by nlinarith) (by linarith))
  have hf1 : ∀ u, f 1 u = u := fun u => max_eq_left (by simp)
  have hgc : Continuous fun p : I × ℝ => g p.1 p.2 := by
    simp only [g, f]
    fun_prop
  have hg3 : ∀ t u, u ∉ Icc (-3 : ℝ) 3 → g t u = u := fun t u hu => by
    simp only [mem_Icc, not_and_or, not_le] at hu
    rcases hu with hu | hu
    · simp only [g]
      rw [hf3 _ (-u) (by linarith), neg_neg, hf0 _ (hk t) u (by linarith)]
    · simp only [g]
      rw [hf0 _ (hk t) (-u) (by linarith), neg_neg, hf3 _ u hu.le]
  have hgm : ∀ t, StrictMono (g t) := fun t u u' h =>
    hfm _ (hk t) (neg_lt_neg (hfm _ (hk t) (neg_lt_neg h)))
  have hgs : ∀ t, Surjective (g t) := fun t y => by
    refine intermediate_value_univ (min y (-4)) (max y 4)
      (hgc.comp (Continuous.prodMk_right t)) ⟨?_, ?_⟩
    · show g t _ ≤ y
      rw [hg3 t _ fun h => by linarith [h.1, min_le_right y (-4)]]
      exact min_le_left _ _
    · show y ≤ g t _
      rw [hg3 t _ fun h => by linarith [h.2, le_max_right y 4]]
      exact le_max_left _ _
  have hg00 : ∀ t, g t 0 = 0 := fun t => by
    simp only [g, neg_zero, hf0 _ (hk t) 0 le_rfl]
  obtain ⟨P, hP, hP0, hPj, -⟩ := exists_family_extend hτ
    (g := fun t p => (p.1, g t p.2))
    ((continuous_fst.comp continuous_snd).prodMk
      (hgc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
    (fun t => bijective_id.prodMap ⟨(hgm t).injective, hgs t⟩)
    (fun p => Prod.ext rfl (by simp [g, hf1])) (isCompact_univ.prod (isCompact_Icc (a := (-3 : ℝ))
      (b := 3))) fun t p hp => Prod.ext rfl (hg3 t p.2 fun h => hp ⟨mem_univ _, h⟩)
  refine ⟨P, hP, hP0, fun t u => by rw [hPj, hg00], disjoint_left.2 ?_⟩
  rintro _ ⟨x, hx, rfl⟩ ⟨⟨θ, s⟩, ⟨-, hs⟩, he⟩
  obtain ⟨r, rfl⟩ := hgs 1 s
  obtain rfl : τ (θ, r) = x := (P 1).injective ((hPj 1 (θ, r)).trans he)
  simp only [mem_Icc] at hs
  have hfl : ∀ v, v ≤ f (1 + (1 : I) * (2 / min δ 1)) v := fun v => le_max_left _ _
  have hbig : ∀ v, min δ 1 ≤ v → 1 < f (1 + (1 : I) * (2 / min δ 1)) v := fun v hv => by
    refine lt_max_of_lt_right (lt_min ?_ (by linarith))
    have h2 : min δ 1 * (2 / min δ 1) = 2 := mul_div_cancel₀ _ hd.ne'
    have h3 := mul_le_mul_of_nonneg_right hv (div_pos two_pos hd).le
    rw [Icc.coe_one, one_mul]
    nlinarith
  rcases le_total 0 r with hr | hr
  · have hgr : g 1 r = f (1 + (1 : I) * (2 / min δ 1)) r := by
      simp only [g]
      rw [hf0 _ (hk 1) (-r) (by linarith), neg_neg]
    rcases lt_or_ge r (min δ 1) with h | h
    · have : |r| ∈ (abs ∘ Prod.snd) '' ((univ ×ˢ Icc (-1 : ℝ) 1) ∩ τ ⁻¹' C) :=
        ⟨(θ, r), ⟨⟨mem_univ _, by linarith, by linarith [min_le_right δ 1]⟩, hx⟩, rfl⟩
      have := hδA _ this
      simp only [id, abs_of_nonneg hr] at this
      linarith [min_le_left δ 1]
    · linarith [hgr ▸ hs.2, hbig r h]
  · have hgr : g 1 r = -f (1 + (1 : I) * (2 / min δ 1)) (-r) := by
      simp only [g]
      rw [hf0 _ (hk 1) (-f _ (-r)) (by linarith [hfl (-r)])]
    rcases lt_or_ge (-r) (min δ 1) with h | h
    · have : |r| ∈ (abs ∘ Prod.snd) '' ((univ ×ˢ Icc (-1 : ℝ) 1) ∩ τ ⁻¹' C) :=
        ⟨(θ, r), ⟨⟨mem_univ _, by linarith [min_le_right δ 1], by linarith⟩, hx⟩, rfl⟩
      have := hδA _ this
      simp only [id, abs_of_nonpos hr] at this
      linarith [min_le_left δ 1]
    · linarith [hgr ▸ hs.1, hbig (-r) h]

end Extend

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]

/-- **Topological discs are tame.**  An embedded closed disc is moved by an isotopy supported in
a prescribed neighbourhood onto the closed unit disc of a smooth plane with range in a compact
subset of that neighbourhood. -/
theorem exists_family_smooth_plane {F : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → S}
    (hF : Continuous F) (hFi : Injective F) {W : Set S} (hW : IsOpen W) (hFW : range F ⊆ W) :
    ∃ (P : I → S ≃ₜ S) (d : EuclideanSpace ℝ (Fin 2) → S) (K : Set S),
      Continuous (fun p : I × S => P p.1 p.2) ∧ P 0 = Homeomorph.refl S ∧
        (∀ t x, x ∉ W → P t x = x) ∧ IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d ∧ Injective d ∧
          IsCompact K ∧ K ⊆ W ∧ range d ⊆ K ∧ ∀ v, P 1 (F v) = d v := by
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S
  classical
  set L := Complex.orthonormalBasisOneI.repr with hL
  have hLm : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 → L z ∈ closedBall 0 1 := fun hz => by
    simpa using hz
  let g : ℂ → S := fun z =>
    if h : L z ∈ closedBall 0 1 then F ⟨L z, h⟩ else F ⟨0, mem_closedBall_self zero_le_one⟩
  have hgF : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), g z = F ⟨L z, hLm hz⟩ := fun z hz =>
    dif_pos (hLm hz)
  have hg : Canon.IsDiscMap g :=
    ⟨continuousOn_iff_continuous_domRestrict.2 ((hF.comp ((L.continuous.comp
        continuous_subtype_val).subtype_mk fun z => hLm z.2)).congr fun z => (hgF z z.2).symm),
      fun z hz z' hz' h => by
        rw [hgF z hz, hgF z' hz'] at h
        exact L.injective (congrArg Subtype.val (hFi h))⟩
  have hgW : g '' closedBall 0 1 ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact hFW ⟨_, (hgF z hz).symm⟩
  obtain ⟨e, he, hes, hed, hge, heW⟩ := hg.exists_smooth_plane hW hgW
  have hel : ∀ z, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ e z := fun z =>
    Canon.isLocalDiffeomorphAt_of_injOn isOpen_univ hes.contMDiffOn he.injective.injOn
      (fun y _ => ⟨hed y, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e y).toLinearMap)
        (Complex.finrank_real_complex.trans finrank_euclideanSpace_fin.symm)).1 (hed y)⟩)
      (mem_univ z)
  let Φ := he.toOpenPartialHomeomorph e
  have hΦ : ∀ z ∈ closedBall (0 : ℂ) 1, e (Φ.symm (g z)) = g z := fun z hz => by
    obtain ⟨w, hw⟩ := hge ⟨z, hz, rfl⟩
    rw [← hw, he.toOpenPartialHomeomorph_left_inv]
  obtain ⟨E, hE, hEq⟩ := Canon.exists_isOpenEmbedding_eqOn_closedBall
    (G := fun z => Φ.symm (g z))
    ((Φ.continuousOn_symm.mono (by simp [Φ])).comp hg.continuousOn fun z hz => hge ⟨z, hz, rfl⟩)
    fun a ha b hb hab => hg.injOn ha hb (by rw [← hΦ a ha, ← hΦ b hb]; exact congrArg e hab)
  obtain ⟨τ, hτ, -, O, hO, -, hCO, hreg⟩ := Canon.exists_small_motion_regular (V := univ) (g := E)
    (O := ∅) (K := ∅) isOpen_univ hE.continuous.continuousOn hE.injective.injOn isOpen_empty
    (empty_subset _) (fun z hz => hz.elim) (by simp) (empty_subset _)
    (C := closedBall (0 : ℂ) 2) (isCompact_closedBall 0 2) (subset_univ _) one_pos
  obtain ⟨T, hT, -, hTe⟩ := hτ.exists_support
  obtain ⟨P, hP, hP0, hPj, hPout⟩ := exists_family_extend (he.comp hE) hτ.continuous
    hτ.bijective hτ.zero hT hTe
  obtain ⟨r, hr, hri, hr2, hr1⟩ :=
    Handle.exists_squash (EuclideanSpace ℝ (Fin 2)) (show (1 : ℝ) < 4 by norm_num)
  have hU : ∀ v, L.symm (r v) ∈ closedBall (0 : ℂ) 2 := fun v => by
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    nlinarith [hr2 v, norm_nonneg (r v)]
  refine ⟨P, fun v => e (E (τ 1 (L.symm (r v)))), (fun z => e (E (τ 1 z))) '' closedBall 0 2,
    hP, hP0, fun t x hx => hPout t x fun ⟨z, _, hz⟩ => hx (heW ⟨E z, hz⟩), fun v => ?_,
    fun v w h => hri (L.symm.injective ((hτ.bijective 1).1 (hE.injective (he.injective h)))),
    (isCompact_closedBall _ _).image (he.continuous.comp (hE.continuous.comp
      (hτ.continuous.comp (Continuous.prodMk_right 1)))), ?_,
    range_subset_iff.2 fun v => ⟨_, hU v, rfl⟩, fun v => ?_⟩
  · have h2 : IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ L.symm (r v) :=
      L.symm.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph (r v)
    have h3 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (E ∘ τ 1) (L.symm (r v)) :=
      Canon.isLocalDiffeomorphAt_of_isRegularAt hO hreg (hCO (.inr (hU v)))
    exact (((hr v).comp (K := 𝓘(ℝ, ℂ)) (P := ℂ) h2).comp (K := 𝓘(ℝ, ℂ)) (P := ℂ) h3).comp
      (K := 𝓡 2) (P := S) (hel (E (τ 1 (L.symm (r v)))))
  · rintro _ ⟨z, -, rfl⟩
    exact heW (mem_range_self _)
  · have hv : L.symm (v : EuclideanSpace ℝ (Fin 2)) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
      exact mem_closedBall_zero_iff.1 v.2
    have hFv : F v = e (E (L.symm v)) := by
      rw [hEq hv, hΦ _ hv, hgF _ hv]
      exact congrArg F (Subtype.ext (L.apply_symm_apply _).symm)
    show P 1 (F v) = e (E (τ 1 (L.symm (r v))))
    rw [hFv, hr1 v (mem_closedBall_zero_iff.1 v.2)]
    exact hPj 1 _

end BordismPresentation.Surgery
