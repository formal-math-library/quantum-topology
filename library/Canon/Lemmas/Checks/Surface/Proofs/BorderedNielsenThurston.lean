/-
The two definitions of pseudo-Anosov mapping classes agree on surfaces with boundary.
-/
import Canon.Lemmas.Checks.Surface.Proofs.CollarDiffeomorph
import Canon.Lemmas.Checks.Surface.Proofs.InteriorClasses
import Canon.Lemmas.Links.Proofs.Surface.PseudoAnosov.ReduciblePower
import Canon.Lemmas.Surface.InteriorDiscs
import Canon.QuantumTeichmuller.HyperbolicShadow.Proofs.FoliationPseudoAnosov

/-!
# Pseudo-Anosov classes of surfaces with boundary and marked points

Birman and Brendle (p. 73) call a mapping class pseudo-Anosov when it is neither reducible nor
periodic, and `Surface.Mod.IsPseudoAnosov` says the same.  On a compact surface with boundary and
marked points the other definition turns the boundary circles and the marked points into punctures,
and asks for a homeomorphism of the punctured surface, isotopic to the restriction of the
diffeomorphism, that stretches a pair of measured foliations.  On surfaces of negative Euler
characteristic the two agree: a class is periodic or reducible exactly when its restriction is.

## Main results

* `Checks.NielsenThurston.smoothIsotopicThrough_one_of_restrict`: isotopies to the identity of the
  punctured surface and of the surface.
* `Checks.NielsenThurston.isPseudoAnosov_iff_restrict`: a class and its restriction to the punctured
  surface.
* `Checks.NielsenThurston.isPseudoAnosov_iff_exists_isPseudoAnosovMap`: the two definitions agree.
-/

open Set Function Topology Manifold TopologicalSpace Surface Published.Links.PseudoAnosov
open StatementNotions.OpenModuli FurtherNotions.CircleCapping StableMappingClass.EarleEells
open scoped Manifold ContDiff

noncomputable section

namespace Checks.NielsenThurston

/-- The end of an isotopy that fixes the marked points is isotopic to the identity. -/
theorem smoothIsotopicThrough_one_of_move {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {P : Set S} {A : Move (𝓡∂ 2) ℝ S}
    (h0 : ∀ x, A.toFun (0, x) = x) (hP : ∀ t, ∀ p ∈ P, A.toFun (t, p) = p) {k : S ≃ₜ S}
    (hk : ∀ x, A.toFun (1, x) = k x) :
    SmoothIsotopicThrough (𝓡∂ 2) (orientationPreserving o ⊓ Homeomorph.preserving P) k 1 :=
  SmoothIsotopicThrough.symm ⟨fun t => (member A t).toHomeomorph, fun t =>
    ⟨⟨(member A t).contMDiff, (member A t).symm.contMDiff,
      o.preserves_of_diffeomorph_family (member A) A.contMDiff_toFun (Diffeomorph.ext h0) t⟩,
      (image_congr (hP t)).trans (image_id P)⟩, A.contMDiff_toFun, Homeomorph.ext h0,
    Homeomorph.ext hk⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {P : Set S}

omit [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] in
/-- A collar can be shrunk into a neighbourhood of the boundary circle. -/
theorem exists_small_collar {c : Cylinder → S}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hi : Injective c) {U : Set S}
    (hU : IsOpen U) (h0 : ∀ y, c (halfLineMk 0, y) ∈ U) :
    ∃ c' : Cylinder → S, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c' ∧ Injective c' ∧
      (∀ y, c' (halfLineMk 0, y) = c (halfLineMk 0, y)) ∧ range c' ⊆ range c ∩ U := by
  obtain ⟨δ, hδ, hδU⟩ :=
    exists_forall_halfLineCoord_lt_mem (hU.preimage hc.contMDiff.continuous) h0
  let σ : Cylinder → Cylinder :=
    fun z => (halfLineMk (δ * halfLineCoord z.1 / (1 + halfLineCoord z.1)), z.2)
  have hσ : ∀ z, halfLineCoord (σ z).1 = δ * halfLineCoord z.1 / (1 + halfLineCoord z.1) :=
    fun z => halfLineCoord_mk_of_nonneg (by have := halfLineCoord_nonneg z.1; positivity)
  have hσd : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ σ := fun z => by
    refine isRealCoord_halfLine.isLocalDiffeomorphAt_prod (I := 𝓡 1) (N := Circle)
      isRealCoord_halfLine (U := Ioi (-1)) (V := Iio δ) (φ := fun t => δ * t / (1 + t))
      (ψ := fun s => s / (δ - s)) isOpen_Ioi isOpen_Iio ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact (contDiffOn_const.mul contDiffOn_id).div (by fun_prop) fun t ht => by
        have : -1 < t := ht
        linarith
    · exact contDiffOn_id.div (by fun_prop) fun t ht => by
        have : t < δ := ht
        linarith
    · intro t _ (ht : 0 ≤ t)
      have h : δ * t / (1 + t) < δ := (div_lt_iff₀ (by positivity)).2 (by linarith)
      exact ⟨h, by show 0 ≤ δ * t / (1 + t); positivity⟩
    · intro s (hs : s < δ) (hs' : 0 ≤ s)
      have h : 0 ≤ s / (δ - s) := div_nonneg hs' (by linarith)
      exact ⟨lt_of_lt_of_le (by norm_num) h, h⟩
    · intro t _ (ht : 0 ≤ t)
      have : 1 + t ≠ 0 := by positivity
      field_simp
      ring
    · intro s (hs : s < δ) _
      have h1 : δ - s ≠ 0 := by linarith
      have h2 : 1 + s / (δ - s) = δ / (δ - s) := by field_simp; ring
      show δ * (s / (δ - s)) / (1 + s / (δ - s)) = s
      rw [h2]
      field_simp
    · exact lt_of_lt_of_le (by norm_num) (halfLineCoord_nonneg z.1)
  have hσi : Injective σ := fun z w h => by
    have h1 := hσ z
    have hz := halfLineCoord_nonneg z.1
    have hw := halfLineCoord_nonneg w.1
    rw [h, hσ, div_eq_div_iff (by positivity) (by positivity)] at h1
    exact Prod.ext (halfLine_ext (mul_left_cancel₀ hδ.ne' (by linarith)))
      (congrArg (fun q : Cylinder => q.2) h :)
  refine ⟨c ∘ σ, fun z => IsLocalDiffeomorphAt.comp _ _ (hσd z) (hc _), hi.comp hσi, fun y => ?_,
    ?_⟩
  · show c (halfLineMk _, y) = _
    rw [halfLineCoord_mk_of_nonneg le_rfl, mul_zero, zero_div]
  · rintro _ ⟨z, rfl⟩
    have hz := halfLineCoord_nonneg z.1
    refine ⟨mem_range_self _, hδU _ ?_⟩
    rw [hσ, div_lt_iff₀ (by positivity)]
    linarith

variable [CompactSpace S] {o : Manifold.Orientation (𝓡∂ 2) S} {W : Opens S}

/-- **Marked points, boundary circles and punctures.**  A diffeomorphism of a compact surface that
fixes the boundary and finitely many marked points is isotopic to the identity, by an isotopy that
keeps the marked points and may turn the boundary circles, if its restriction to the interior
without the marked points is isotopic to the identity. -/
theorem smoothIsotopicThrough_one_of_restrict [BoundarylessManifold (𝓡∂ 2) W] (hP : P.Finite)
    (hW : (W : Set S) = (𝓡∂ 2).interior S \ P) (hPi : P ⊆ (𝓡∂ 2).interior S) {f : S ≃ₜ S}
    (hf : f ∈ diffeoGroup o P) (hfP : ∀ p ∈ P, f p = p) {k : W ≃ₜ W} (hk : ∀ x, (k x : S) = f x)
    (h : SmoothIsotopicThrough (𝓡∂ 2) (diffeoGroup (o.restrictOpens W) (∅ : Set W)) k 1) :
    SmoothIsotopicThrough (𝓡∂ 2) (orientationPreserving o ⊓ Homeomorph.preserving P) f 1 := by
  classical
  have := hP.fintype
  have := (𝓡∂ 2).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S
  have := finite_connectedComponents_boundary (S := S)
  let _ := Fintype.ofFinite (ConnectedComponents ((𝓡∂ 2).boundary S))
  -- discs about the marked points, and collars that do not meet them
  obtain ⟨e, he, hei, he0, -, hd⟩ := exists_discs_interior hP hPi (U := univ) fun _ _ =>
    Filter.univ_mem
  obtain ⟨c₀, hc₀, hci₀, hcd₀, hcb₀⟩ := exists_circle_collars o
  let U : Set S := (⋃ p, e p '' Metric.closedBall 0 2)ᶜ
  have hU : IsOpen U := (isCompact_iUnion fun p => (isCompact_closedBall 0 2).image
    (he p).contMDiff.continuous).isClosed.isOpen_compl
  have hbU : ∀ j y, c₀ j (halfLineMk 0, y) ∈ U := fun j y h => by
    obtain ⟨p, z, -, hz⟩ := mem_iUnion.1 h
    refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 ?_ (isBoundaryPoint_end (hc₀ j) y)
    rw [← hz]
    exact ((he p z).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  choose c hc hci hc0 hcU using fun j => exists_small_collar (hc₀ j) (hci₀ j) hU (hbU j)
  have heU : ∀ p z, ‖z‖ ≤ 2 → e p z ∉ U := fun p z hz h =>
    h (mem_iUnion.2 ⟨p, z, mem_closedBall_zero_iff.2 hz, rfl⟩)
  have heo : ∀ p, IsOpenMap (e p) := fun p => (he p).isOpenMap
  have hco : ∀ j, IsOpenMap (c j) := fun j => (hc j).isOpenMap
  have hmem : ∀ x ∉ W, x ∉ P → ∃ j y, c j (halfLineMk 0, y) = x := fun x hx hxP => by
    obtain ⟨j, y, hy⟩ := hcb₀ x (not_not.1 fun h => hx (hW.symm.subset
      ⟨(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x |>.2 h, hxP⟩))
    exact ⟨j, y, (hc0 j y).trans hy⟩
  have hcW : ∀ j y, c j (halfLineMk 0, y) ∉ W := fun j y h =>
    (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1 (hW.subset h).1
      (isBoundaryPoint_end (hc j) y)
  -- first the map is made the identity off the discs and the collars
  let O : Set S := (⋃ p, e p '' Metric.ball 0 1) ∪ ⋃ j, c j '' {z | halfLineCoord z.1 < 1}
  have hO : IsOpen O := (isOpen_iUnion fun p => heo p _ Metric.isOpen_ball).union
    (isOpen_iUnion fun j => hco j _ (isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
      continuous_const))
  have hOW : Oᶜ ⊆ W := fun x hx => by
    by_contra hxW
    by_cases hxP : x ∈ P
    · exact hx (.inl (mem_iUnion.2 ⟨⟨x, hxP⟩, 0, by simp, he0 _⟩))
    · obtain ⟨j, y, rfl⟩ := hmem x hxW hxP
      refine hx (.inr (mem_iUnion.2 ⟨j, _, ?_, rfl⟩))
      show halfLineCoord (halfLineMk 0) < 1
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      exact one_pos
  obtain ⟨g, hg, hgW, hgK⟩ := exists_smoothIsotopicThrough_eqOn hW h
    ((IsInducing.subtypeVal.isCompact_preimage_iff (by simpa using hOW)).2
      hO.isClosed_compl.isCompact)
  have hq : ∀ x, g x = f x → (g⁻¹ * f) x = x := fun x hx => by
    show g.symm (f x) = x
    rw [Homeomorph.symm_apply_eq, hx]
  have hqW : ∀ x ∉ W, (g⁻¹ * f) x = x := fun x hx => hq x (by
    rw [hgW x hx]
    by_cases hxP : x ∈ P
    · exact (hfP x hxP).symm
    · exact (hf.1.2 x (not_not.1 fun h => hx (hW.symm.subset
        ⟨(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x |>.2 h, hxP⟩))).symm)
  -- then the parts in the discs and the collars are undone
  let J := ConnectedComponents ((𝓡∂ 2).boundary S)
  let V : P ⊕ J → Set S := Sum.elim (fun p => e p '' Metric.ball 0 2) fun j => range (c j)
  let C : P ⊕ J → Set S := Sum.elim (fun p => e p '' Metric.closedBall 0 1)
    fun j => c j '' {z | halfLineCoord z.1 ≤ 1}
  have hKc : IsCompact {z : Cylinder | halfLineCoord z.1 ≤ 1} := by
    have h := (isCompact_halfLineCoord_le 1).prod (isCompact_univ (X := Circle))
    rwa [prod_univ] at h
  have h1 := smoothIsotopicThrough_one_of_pieces (o := o) (P := P)
    (G := orientationPreserving o ⊓ Homeomorph.preserving P) (s := Finset.univ) (V := V) (C := C)
    (g := g⁻¹ * f) ?_ ?_ ?_ ?_ ?_ (mul_mem (inv_mem hg.mem_left.1.1) hf.1.1)
    (fun p hp => hqW p fun h => (hW.subset h).2 hp) ?_ ?_ ?_
  · have h2 := (hg.mono diffeoGroup_le).mul h1
    rwa [mul_inv_cancel_left, one_mul] at h2
  · rintro (p | j)
    · exact heo p _ Metric.isOpen_ball
    · exact (hc j).isOpen_range
  · rintro (p | j)
    · exact (convex_ball (0 : ℂ) 2).isPreconnected.image _ (he p).contMDiff.continuous.continuousOn
    · have : PreconnectedSpace (EuclideanHalfSpace 1) := ⟨by
        rw [← (LeftInverse.surjective (g := halfLineCoord) halfLineMk_coord).range_eq]
        exact isPreconnected_range continuous_halfLineMk⟩
      exact isPreconnected_range (hc j).contMDiff.continuous
  · have hpc : ∀ p j, Disjoint (V (.inl p)) (V (.inr j)) := fun p j => by
      rw [disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ hz'
      exact heU p z (mem_ball_zero_iff.1 hz).le (hcU j hz').2
    rintro (p | j) (p' | j') h
    · exact (hd fun h' => h (congrArg _ h')).mono (image_subset_range _ _) (image_subset_range _ _)
    · exact hpc p j'
    · exact (hpc p' j).symm
    · exact (hcd₀ fun h' => h (congrArg _ h')).mono ((hcU j).trans inter_subset_left)
        ((hcU j').trans inter_subset_left)
  · rintro (p | j)
    · exact ((isCompact_closedBall 0 1).image (he p).contMDiff.continuous).isClosed
    · exact (hKc.image (hc j).contMDiff.continuous).isClosed
  · rintro (p | j)
    · exact image_mono (Metric.closedBall_subset_ball one_lt_two)
    · exact image_subset_range _ _
  · intro x hx
    have hxO : x ∈ Oᶜ := fun h => by
      rcases h with h | h
      · obtain ⟨p, hp⟩ := mem_iUnion.1 h
        exact hx (.inl p) (Finset.mem_univ _) (image_mono Metric.ball_subset_closedBall hp)
      · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 h
        exact hx (.inr j) (Finset.mem_univ _) ⟨z, (show halfLineCoord z.1 < 1 from hz).le, rfl⟩
    exact hq x ((hgK ⟨x, hOW hxO⟩ hxO).trans (hk _))
  · rintro (p | j)
    · exact ⟨p, ⟨0, by simp, he0 p⟩, hqW p fun h => (hW.subset h).2 p.2⟩
    · exact ⟨_, mem_range_self (halfLineMk 0, 1), hqW _ (hcW j 1)⟩
  · rintro (p | j) - k' hk' hk'V hk'C
    · refine (smoothIsotopicThrough_one_of_disc (he p) (hei p) (fun z hz => ?_) hk'
        (isCompact_closedBall 0 1) hk'C ?_).mono diffeoGroup_le
      · by_contra hz0
        by_cases hp : p = ⟨e p z, hz⟩
        · exact hz0 (hei p (by rw [he0]; exact (congrArg Subtype.val hp).symm))
        · exact disjoint_left.1 (hd hp) (mem_range_self z) ⟨0, he0 ⟨e p z, hz⟩⟩
      · rw [hk'V _ ⟨0, by simp, rfl⟩, he0]
        exact hqW p fun h => (hW.subset h).2 p.2
    · obtain ⟨A, hA0, hA1, hAc⟩ := exists_move_of_collar (hc j) (hci j)
        (φ := ⟨k'.toEquiv, hk'.1.1, hk'.1.2.1⟩) hk'C fun y =>
          (hk'V _ (mem_range_self _)).trans (hqW _ (hcW j y))
      refine smoothIsotopicThrough_one_of_move hA0 (fun t p hp => hAc t p fun h => ?_) hA1
      refine heU ⟨p, hp⟩ 0 (by simp) ?_
      rw [he0]
      exact (hcU j (image_subset_range _ _ h)).2

/-- The class of a diffeomorphism of a compact surface with boundary and marked points is
pseudo-Anosov exactly when the class of its restriction to the interior without the marked points
is. -/
theorem isPseudoAnosov_iff_restrict [BoundarylessManifold (𝓡∂ 2) W] {g n m : ℕ}
    (hS : IsOfType S g n 0) (hP : P.Finite) (hPi : P ⊆ (𝓡∂ 2).interior S)
    (hW : (W : Set S) = (𝓡∂ 2).interior S \ P)
    (hWt : IsOfType W g 0 m) {ψ : diffeoGroup o P} {k : diffeoGroup (o.restrictOpens W) (∅ : Set W)}
    (hk : ∀ x, ((k : W ≃ₜ W) x : S) = (ψ : S ≃ₜ S) x) :
    Mod.IsPseudoAnosov (QuotientGroup.mk ψ : Mod o P) ↔
      Mod.IsPseudoAnosov (QuotientGroup.mk k : Mod (o.restrictOpens W) (∅ : Set W)) := by
  have := (𝓡∂ 2).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S
  have hper : Mod.IsPeriodic (QuotientGroup.mk ψ : Mod o P) ↔
      Mod.IsPeriodic (QuotientGroup.mk k : Mod (o.restrictOpens W) (∅ : Set W)) := by
    refine ⟨isPeriodic_restrict hW hk, fun h => ?_⟩
    obtain ⟨m, hm, h⟩ := (Mod.isPeriodic_mk_iff k).1 h
    rw [← diffeoGroup_eq_of_boundaryless] at h
    obtain ⟨l, hl, hfl⟩ := exists_pow_apply_eq_self hP ψ.2.2
    have h1 := h.pow l
    rw [one_pow, ← pow_mul] at h1
    refine (Mod.isPeriodic_mk_iff ψ).2 ⟨m * l, Nat.mul_ne_zero hm hl.ne',
      smoothIsotopicThrough_one_of_restrict hP hW hPi (pow_mem ψ.2 _) (fun p hp => ?_)
        (pow_restrict hk _) h1⟩
    rw [pow_mul']
    generalize (ψ : S ≃ₜ S) ^ l = f at hfl ⊢
    clear * - hfl hp
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ']
      exact (congrArg f ih).trans (hfl p hp)
  have hred : Mod.IsReducible (QuotientGroup.mk ψ : Mod o P) ↔
      Mod.IsReducible (QuotientGroup.mk k : Mod (o.restrictOpens W) (∅ : Set W)) :=
    ⟨isReducible_restrict hW hk, isReducible_of_restrict hW hk⟩
  unfold Mod.IsPseudoAnosov
  rw [hper, hred]
  exact ⟨fun h => ⟨⟨g, 0, m, hWt⟩, finite_empty, empty_subset _, h.2.2.2⟩,
    fun h => ⟨⟨g, n, 0, hS⟩, hP, hPi, h.2.2.2⟩⟩

/-- **The two definitions of pseudo-Anosov classes agree** on surfaces with boundary and marked
points.  Let `S` be a compact oriented surface of genus `g` with `n` boundary circles and a finite
set `P` of marked points in its interior, and let `ι` present the interior without the marked
points, `W`, as a closed surface less `m ≥ 1` points, of negative Euler characteristic.  The class
of a diffeomorphism of `(S, P)` is neither reducible nor periodic exactly when its restriction to
`W` is isotopic to a homeomorphism that stretches a pair of measured foliations. -/
theorem isPseudoAnosov_iff_exists_isPseudoAnosovMap {g n m : ℕ} (hS : IsOfType S g n 0)
    (hP : P.Finite) (hPi : P ⊆ (𝓡∂ 2).interior S) (hW : (W : Set S) = (𝓡∂ 2).interior S \ P)
    (hm : 0 < m) (hgm : 2 < 2 * g + m) {N : Type*} [TopologicalSpace N] {ι : W → N}
    (hι : IsPuncturedSurface ι g m) (ψ : diffeoGroup o P) {k : W ≃ₜ W}
    (hk : ∀ x, (k x : S) = (ψ : S ≃ₜ S) x) :
    Mod.IsPseudoAnosov (QuotientGroup.mk ψ : Mod o P) ↔
      ∃ θ : W ≃ₜ W, k.IsotopicB θ ∧ IsPseudoAnosovMap ι θ := by
  have : BoundarylessManifold (𝓡∂ 2) W := ⟨fun x =>
    ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) W x).isInteriorPoint_iff (by simp)).2
      (hW.subset x.2).1⟩
  have hk' : k ∈ diffeoGroup (o.restrictOpens W) (∅ : Set W) :=
    (smoothIsotopicThrough_restrict hW (.refl (diffeoGroup_le ψ.2) ψ.2.1.1.1) hk hk).mem_left
  rw [isPseudoAnosov_iff_restrict hS hP hPi hW hι.isOfType (k := ⟨k, hk'⟩) hk,
    ← hι.isHomotopicallyAperiodic_iff_isPseudoAnosov hm hgm,
    MixedLemmas.isHomotopicallyAperiodic_iff_exists_isPseudoAnosovMap hι hm hgm]

end Checks.NielsenThurston
