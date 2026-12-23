/-
A deck transformation fixing a lifted surface and a lifted part of the space.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.CuspPieces
import Canon.Bridge.Proofs.Manifold3.Lifted.Incidence

/-!
# A fixed piece beside a fixed lifted surface

Let a set `O` be kept by the collar of a cut near the cut set, as an open part of the boundary is.
When each lift of `O` meets each lifted surface in a connected set it leaves one component in each
lifted piece of the complement. So a deck transformation that preserves a lift of `O` and a
lifted surface off it preserves a component of the lift of `O` off the surface and a lifted
surface off the lift of `O` at the same piece: the last edge of the tree towards the vertices of
the lift.

## Main results

* `Canon.TwoSidedCut.isPreconnected_inter_piece`: one component in each piece.
* `Canon.TwoSidedCut.connectedComponentIn_preimage_diff`: it is a component off the surface.
* `Canon.TwoSidedCut.image_connectedComponentIn_preimage_diff`: when it is preserved.
* `Canon.TwoSidedCut.exists_fixed_piece`: the fixed surface next to the lift.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology Filter

namespace Canon

/-- A set that is dense in a preconnected one, and near each point of which the points of a
dense part reach a given point of that part by connected sets in it, is preconnected. -/
theorem isPreconnected_of_eventually {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hB : IsPreconnected B) (hAB : A ⊆ B) (hBA : B ⊆ closure A)
    (h : ∀ b ∈ B, ∃ a ∈ A, ∀ V ∈ 𝓝 a, ∀ᶠ z in 𝓝 b, z ∈ A →
      ∃ K, IsPreconnected K ∧ K ⊆ A ∧ z ∈ K ∧ (K ∩ V).Nonempty) : IsPreconnected A := by
  classical
  refine isPreconnected_iff_preconnectedSpace.2 (preconnectedSpace_iff_clopen.2 fun C hC => ?_)
  let f : X → Prop := fun z => ∃ hz : z ∈ A, (⟨z, hz⟩ : A) ∈ C
  choose a haA ha using h
  have hnear : ∀ b (hb : b ∈ B), ∀ᶠ z in 𝓝 b, z ∈ A → (f z ↔ f (a b hb)) := fun b hb => by
    obtain ⟨V, hV, hVC⟩ : ∃ V ∈ 𝓝 (a b hb), ∀ z ∈ V, ∀ hz : z ∈ A,
        ((⟨z, hz⟩ : A) ∈ C ↔ f (a b hb)) := by
      have hev : ∀ᶠ z : A in 𝓝 ⟨a b hb, haA b hb⟩, z ∈ C ↔ f (a b hb) := by
        by_cases hf : (⟨a b hb, haA b hb⟩ : A) ∈ C
        · exact (hC.isOpen.eventually_mem hf).mono fun z hz => iff_of_true hz ⟨_, hf⟩
        · exact (hC.compl.isOpen.eventually_mem hf).mono fun z hz =>
            iff_of_false hz fun ⟨_, h⟩ => hf h
      rw [nhds_subtype, eventually_comap] at hev
      exact ⟨_, hev, fun z hz hzA => hz ⟨z, hzA⟩ rfl⟩
    filter_upwards [ha b hb V hV] with z hz hzA
    obtain ⟨K, hK, hKA, hzK, k, hk, hkV⟩ := hz hzA
    have := isPreconnected_iff_preconnectedSpace.1 hK
    have hcl : IsClopen ((fun y : K => (⟨y.1, hKA y.2⟩ : A)) ⁻¹' C) := hC.preimage (by fun_prop)
    rw [← hVC k hkV (hKA hk)]
    refine ⟨fun ⟨_, hzC⟩ => ?_, fun hkC => ⟨hzA, ?_⟩⟩
    · exact (hcl.eq_univ ⟨⟨z, hzK⟩, hzC⟩).ge (mem_univ (⟨k, hk⟩ : K))
    · exact (hcl.eq_univ ⟨⟨k, hk⟩, hkC⟩).ge (mem_univ (⟨z, hzK⟩ : K))
  let F : B → Prop := fun b => f (a b.1 b.2)
  have hF : IsLocallyConstant F := (IsLocallyConstant.iff_eventually_eq _).2 fun b => by
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (hnear b.1 b.2).eventually_nhds] with y hy
    obtain ⟨z, ⟨h1, h2⟩, hzA⟩ := mem_closure_iff_nhds.1 (hBA y.2) _ (hy.and (hnear y.1 y.2))
    exact propext ((h2 hzA).symm.trans (h1 hzA))
  have := isPreconnected_iff_preconnectedSpace.1 hB
  have hFf : ∀ z (hz : z ∈ A), f z ↔ F ⟨z, hAB hz⟩ := fun z hz =>
    (hnear z (hAB hz)).self_of_nhds hz
  by_contra hcon
  rw [not_or, ← ne_eq, ← nonempty_iff_ne_empty] at hcon
  obtain ⟨⟨⟨x, hx⟩, hxC⟩, hne⟩ := hcon
  obtain ⟨⟨y, hy⟩, hyC⟩ := (ne_univ_iff_exists_notMem C).1 hne
  obtain ⟨_, h'⟩ := (hFf y hy).2 <| (hF.apply_eq_of_preconnectedSpace
    ⟨x, hAB hx⟩ ⟨y, hAB hy⟩).mp ((hFf x hx).1 ⟨hx, hxC⟩)
  exact hyC h'

/-- A deck transformation carries a component over a set to the component of its image. -/
theorem image_connectedComponentIn_preimage {M W : Type*} [TopologicalSpace M] [TopologicalSpace W]
    {p : W → M} (g : deckTransformations p) {A : Set M} {w : W} (hw : p w ∈ A) :
    (g • ·) '' connectedComponentIn (p ⁻¹' A) w = connectedComponentIn (p ⁻¹' A) (g • w) := by
  have h := g.1.image_connectedComponentIn (show w ∈ p ⁻¹' A from hw)
  have hpre : g.1 '' (p ⁻¹' A) = p ⁻¹' A := by
    rw [g.1.image_eq_preimage_symm]
    ext y
    simp only [mem_preimage]
    rw [← g.2, g.1.apply_symm_apply]
  rw [hpre] at h
  exact h

namespace TwoSidedCut

universe u v

variable {M : Type v} {W : Type u} [TopologicalSpace M] [TopologicalSpace W] {p : W → M}
  (C : TwoSidedCut M) (hp : IsUniversalCover p) (w₀ : W)
  [LocallyPathConnectedSpace W] [T2Space M]

/-- A piece of the complement is a component of what lies over it. -/
theorem connectedComponentIn_preimage_compl {z : W} (hz : p z ∉ C.surface) :
    connectedComponentIn (p ⁻¹' C.surfaceᶜ) z =
      hp.pieceSet w₀ (hp.pieceAt w₀ C.surfaceᶜ z hz) := by
  refine Subset.antisymm ?_ ((hp.isPathConnected_pieceSet w₀ _).isConnected.isPreconnected
    |>.subset_connectedComponentIn ⟨hz, rfl⟩ fun y hy => hy.1)
  obtain ⟨r, hr⟩ := C.exists_subset_pieceSet_compl hp w₀
    (isPreconnected_connectedComponentIn (F := p ⁻¹' C.surfaceᶜ) (x := z))
    (Set.disjoint_left.2 fun y hy hyS => connectedComponentIn_subset _ _ hy hyS)
    (mem_connectedComponentIn hz)
  obtain ⟨h, rfl⟩ := hr (mem_connectedComponentIn hz)
  exact hr

variable [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))

include hloc

/-- A chart of the cover at a point of a region over the set: a half of a box in the collar is the
piece of the region, and a given property of the box holds. -/
theorem exists_sheet {w : W} (hw : p w ∈ C.surface) {r : Piece (p w₀) C.surfaceᶜ}
    (hr : w ∈ C.region hp w₀ r) {P : C.surface × ℝ → Prop}
    (hP : ∀ᶠ q in 𝓝 ((⟨p w, hw⟩ : C.surface), (0 : ℝ)), P q) :
    ∃ (sgn ε : ℝ) (V : Set C.surface) (Φ : C.surface × ℝ → W), (sgn = 1 ∨ sgn = -1) ∧ 0 < ε ∧
      V ∈ 𝓝 ⟨p w, hw⟩ ∧ ContinuousOn Φ (V ×ˢ Ioo (-ε) ε) ∧ Φ (⟨p w, hw⟩, 0) = w ∧
      (∀ q ∈ V ×ˢ Ioo (-ε) ε, p (Φ q) = C.collar q ∧ P q ∧
        (Φ q ∈ hp.pieceSet w₀ r ↔ 0 < sgn * q.2)) ∧
      ∀ V' ∈ 𝓝 (⟨p w, hw⟩ : C.surface), ∀ᶠ z in 𝓝 w,
        ∃ q ∈ V ×ˢ Ioo (-ε) ε, q.1 ∈ V' ∧ Φ q = z := by
  set s : C.surface := ⟨p w, hw⟩
  set e := hp.pieceAt w₀ C.surface w hw with he
  obtain ⟨φ, hwφ, hφ⟩ := hp.isCoveringMap.isLocalHomeomorph w
  have hφ' : ∀ z, φ z = p z := fun z => (congrFun hφ z).symm
  have hs : C.collar (s, 0) = φ w := (C.collar_zero s).trans (hφ' w).symm
  have h1 : ∀ᶠ q in 𝓝 (s, (0 : ℝ)), C.collar q ∈ φ.target :=
    C.isOpenEmbedding.continuous.continuousAt.preimage_mem_nhds
      (hs ▸ φ.open_target.mem_nhds (φ.map_source hwφ))
  have h2 : ∀ᶠ q in 𝓝 (s, (0 : ℝ)), φ.symm (C.collar q) ∈ C.slab hp w₀ e := by
    have hc : ContinuousAt (φ.symm ∘ C.collar) (s, (0 : ℝ)) :=
      (hs ▸ φ.continuousAt_symm (φ.map_source hwφ)).comp C.isOpenEmbedding.continuous.continuousAt
    refine hc.eventually ((C.isOpen_slab hp w₀ e).eventually_mem ?_)
    show φ.symm (C.collar (s, 0)) ∈ _
    rw [hs, φ.left_inv hwφ]
    exact ⟨C.surface_subset_range hw, C.edgeOver_of_mem hp w₀ hw⟩
  obtain ⟨V, hV, T, hT, hVT⟩ := mem_nhds_prod_iff.1 (h1.and (h2.and hP))
  obtain ⟨ε, hε, hεT⟩ := Metric.mem_nhds_iff.1 hT
  have hbox : ∀ q ∈ V ×ˢ Ioo (-ε) ε, C.collar q ∈ φ.target ∧
      φ.symm (C.collar q) ∈ C.slab hp w₀ e ∧ P q := fun q hq =>
    hVT ⟨hq.1, hεT (by simpa [Real.dist_eq, abs_lt] using hq.2)⟩
  obtain ⟨sgn, hsgn, hside⟩ : ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ ∀ t : ℝ, t ≠ 0 →
      ((t ≤ 0 ∧ C.minus e = r ∨ 0 ≤ t ∧ C.plus e = r) ↔ 0 < sgn * t) := by
    rcases hr with ⟨h, -⟩ | ⟨_, hm | hpl⟩
    · exact absurd hw h
    · refine ⟨-1, .inr rfl, fun t ht => ?_⟩
      rw [← he] at hm
      have hpl : C.plus e ≠ r := fun h => C.minus_ne_plus_self hloc e (hm.trans h.symm)
      simp only [hm, hpl, and_true, and_false, or_false, neg_one_mul, neg_pos]
      exact ⟨fun h => lt_of_le_of_ne h ht, le_of_lt⟩
    · refine ⟨1, .inl rfl, fun t ht => ?_⟩
      rw [← he] at hpl
      have hm : C.minus e ≠ r := fun h => C.minus_ne_plus_self hloc e (h.trans hpl.symm)
      simp only [hm, hpl, and_true, and_false, false_or, one_mul]
      exact ⟨fun h => lt_of_le_of_ne h (Ne.symm ht), le_of_lt⟩
  refine ⟨sgn, ε, V, φ.symm ∘ C.collar, hsgn, hε, hV,
    φ.continuousOn_symm.comp C.isOpenEmbedding.continuous.continuousOn fun q hq => (hbox q hq).1,
    (congrArg φ.symm hs).trans (φ.left_inv hwφ), fun q hq => ?_, fun V' hV' => ?_⟩
  · obtain ⟨h1, ⟨hc, hce⟩, hPq⟩ := hbox q hq
    have hpq : p (φ.symm (C.collar q)) = C.collar q := by rw [← hφ', φ.right_inv h1]
    refine ⟨hpq, hPq, ?_⟩
    have hh : C.height (φ.symm (C.collar q)) hc = q.2 :=
      congrArg Prod.snd (C.isOpenEmbedding.injective ((C.collar_coord ⟨_, hc⟩).trans hpq))
    have hreg := C.mem_region_iff_of_mem_slab hp w₀ (r := r) hc hce
    rw [hh] at hreg
    by_cases ht : q.2 = 0
    · simp only [ht, mul_zero, lt_irrefl, iff_false]
      exact fun h => h.1 ((C.height_eq_zero_iff hc).1 (hh.trans ht))
    · refine Iff.trans ⟨fun h => hreg.1 (.inl h), fun h => ?_⟩ (hside _ ht)
      exact (hreg.2 h).resolve_right fun ⟨hS, _⟩ =>
        ht (hh.symm.trans ((C.height_eq_zero_iff hc).2 hS))
  · have hnhds : C.collar '' ((V ∩ V') ×ˢ Ioo (-ε) ε) ∈ 𝓝 (p w) := by
      have h := C.isOpenEmbedding.isOpenMap.image_mem_nhds
        (prod_mem_nhds (inter_mem hV hV') (Ioo_mem_nhds (neg_lt_zero.2 hε) hε) :
          (V ∩ V') ×ˢ Ioo (-ε) ε ∈ 𝓝 (s, (0 : ℝ)))
      rwa [C.collar_zero] at h
    filter_upwards [φ.open_source.mem_nhds hwφ,
      hp.isCoveringMap.continuous.continuousAt.preimage_mem_nhds hnhds] with z hz hzq
    obtain ⟨q, ⟨⟨hqV, hqV'⟩, hqt⟩, hqz⟩ := hzq
    exact ⟨q, ⟨hqV, hqt⟩, hqV', by
      show φ.symm (C.collar q) = z
      rw [hqz, ← hφ', φ.left_inv hz]⟩

omit hloc [PathConnectedSpace M] [LocallyPathConnectedSpace M] [LocallyPathConnectedSpace W]
  [T2Space M] in
/-- The sheet along a fibre of a box stays in the component over a set. -/
private theorem fibre_subset {O : Set M} {v : W} {ε : ℝ} {V : Set C.surface}
    {Φ : C.surface × ℝ → W} (hΦ : ContinuousOn Φ (V ×ˢ Ioo (-ε) ε))
    (hP : ∀ q ∈ V ×ˢ Ioo (-ε) ε, p (Φ q) = C.collar q ∧ (C.collar q ∈ O ↔ (q.1 : M) ∈ O))
    {s : C.surface} (hs : s ∈ V) (hsO : (s : M) ∈ O) {t : ℝ} (ht : t ∈ Ioo (-ε) ε)
    (hv : Φ (s, t) ∈ connectedComponentIn (p ⁻¹' O) v) :
    ∀ t' ∈ Ioo (-ε) ε, Φ (s, t') ∈ connectedComponentIn (p ⁻¹' O) v := by
  intro t' ht'
  rw [connectedComponentIn_eq hv]
  refine (isPreconnected_Ioo.image (fun τ => Φ (s, τ))
    (hΦ.comp (by fun_prop) fun τ hτ => ⟨hs, hτ⟩)).subset_connectedComponentIn ⟨t, ht, rfl⟩ ?_
    ⟨t', ht', rfl⟩
  rintro _ ⟨τ, hτ, rfl⟩
  obtain ⟨h1, h2⟩ := hP (s, τ) ⟨hs, hτ⟩
  show p (Φ (s, τ)) ∈ O
  exact h1 ▸ h2.2 hsO

variable {O : Set M}
  (hO : ∀ s : C.surface, (s : M) ∈ O →
    ∀ᶠ q in 𝓝 (s, (0 : ℝ)), C.collar q ∈ O ↔ (q.1 : M) ∈ O)

include hO

/-- A component over `O` meets a region only in the closure of what it has in the piece. -/
theorem mem_closure_inter_pieceSet {v w : W} {r : Piece (p w₀) C.surfaceᶜ}
    (hw : w ∈ connectedComponentIn (p ⁻¹' O) v) (hr : w ∈ C.region hp w₀ r) :
    w ∈ closure (connectedComponentIn (p ⁻¹' O) v ∩ hp.pieceSet w₀ r) := by
  by_cases hS : p w ∈ C.surface
  · obtain ⟨sgn, ε, V, Φ, hsgn, hε, hV, hΦ, hΦ0, hbox, -⟩ :=
      C.exists_sheet hp w₀ hloc hS hr (hO ⟨p w, hS⟩ (connectedComponentIn_subset (p ⁻¹' O) v hw))
    have hmem : ((⟨p w, hS⟩ : C.surface), (0 : ℝ)) ∈ V ×ˢ Ioo (-ε) ε :=
      ⟨mem_of_mem_nhds hV, by simpa using hε⟩
    have hfib := C.fibre_subset hΦ (fun q hq => ⟨(hbox q hq).1, (hbox q hq).2.1⟩)
      (mem_of_mem_nhds hV) (connectedComponentIn_subset (p ⁻¹' O) v hw) hmem.2 (hΦ0.symm ▸ hw)
    refine mem_closure_iff_nhds.2 fun N hN => ?_
    have hc : ContinuousAt (fun t : ℝ => Φ (⟨p w, hS⟩, sgn * t)) 0 :=
      ContinuousAt.comp (g := Φ) (by
        simpa using hΦ.continuousAt (prod_mem_nhds hV (Ioo_mem_nhds (neg_lt_zero.2 hε) hε)))
        (by fun_prop)
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhds_iff.1 (hc.preimage_mem_nhds (show N ∈ 𝓝 (Φ (⟨p w, hS⟩, sgn * 0)) by
        rwa [mul_zero, hΦ0]))
    have hd : 0 < min δ ε / 2 := by positivity
    have h1 := min_le_left δ ε
    have h2 := min_le_right δ ε
    have ht : sgn * (min δ ε / 2) ∈ Ioo (-ε) ε := by
      rcases hsgn with rfl | rfl <;> constructor <;> linarith
    refine ⟨Φ (⟨p w, hS⟩, sgn * (min δ ε / 2)), hball ?_, hfib _ ht,
      (hbox (⟨p w, hS⟩, sgn * (min δ ε / 2)) ⟨mem_of_mem_nhds hV, ht⟩).2.2.2 ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hd]
      linarith
    · show 0 < sgn * (sgn * (min δ ε / 2))
      rcases hsgn with rfl | rfl <;> linarith
  · exact subset_closure ⟨hw, hr.resolve_right fun ⟨h, _⟩ => hS h⟩

include hp w₀ in
/-- **One component in each piece**: if each lifted surface meets a component over `O` in a
connected set, so does each piece of the complement. -/
theorem isPreconnected_inter_piece {v : W}
    (honce : ∀ u, IsPreconnected (connectedComponentIn (p ⁻¹' C.surface) u ∩
      connectedComponentIn (p ⁻¹' O) v)) (x : W) :
    IsPreconnected (connectedComponentIn (p ⁻¹' O) v ∩
      connectedComponentIn (p ⁻¹' C.surfaceᶜ) x) := by
  by_cases hx : p x ∈ C.surface
  · rw [connectedComponentIn_eq_empty (F := p ⁻¹' C.surfaceᶜ) (fun h => h hx), inter_empty]
    exact isPreconnected_empty
  rw [C.connectedComponentIn_preimage_compl hp w₀ hx]
  set U := connectedComponentIn (p ⁻¹' O) v
  set r := hp.pieceAt w₀ C.surfaceᶜ x hx
  have hcut : ∀ e, IsPreconnected (U ∩ hp.pieceSet w₀ e) := fun e => by
    obtain ⟨u, hu, rfl⟩ := hp.exists_pieceAt_eq w₀ e
    rw [← C.connectedComponentIn_preimage_surface hp w₀ hu, inter_comm]
    exact honce u
  refine isPreconnected_of_eventually
    (C.isPreconnected_inter_region hp w₀ hloc isPreconnected_connectedComponentIn hcut r)
    (inter_subset_inter_right _ subset_union_left)
    (fun b hb => C.mem_closure_inter_pieceSet hp w₀ hloc hO hb.1 hb.2) fun b ⟨hbU, hbr⟩ => ?_
  by_cases hbS : p b ∈ C.surface
  · obtain ⟨sgn, ε, V, Φ, hsgn, hε, hV, hΦ, hΦ0, hbox, hnear⟩ :=
      C.exists_sheet hp w₀ hloc hbS hbr
        (hO ⟨p b, hbS⟩ (connectedComponentIn_subset (p ⁻¹' O) v hbU))
    have hP : ∀ q ∈ V ×ˢ Ioo (-ε) ε, p (Φ q) = C.collar q ∧ (C.collar q ∈ O ↔ (q.1 : M) ∈ O) :=
      fun q hq => ⟨(hbox q hq).1, (hbox q hq).2.1⟩
    have hzero : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.2 hε, hε⟩
    have hhalf : sgn * (ε / 2) ∈ Ioo (-ε) ε := by
      rcases hsgn with rfl | rfl <;> constructor <;> linarith
    have hpos : 0 < sgn * (sgn * (ε / 2)) := by rcases hsgn with rfl | rfl <;> linarith
    have hfib := C.fibre_subset hΦ hP (mem_of_mem_nhds hV)
      (connectedComponentIn_subset (p ⁻¹' O) v hbU) hzero (hΦ0.symm ▸ hbU)
    refine ⟨_, ⟨hfib _ hhalf, (hbox _ ⟨mem_of_mem_nhds hV, hhalf⟩).2.2.2 hpos⟩, fun N hN => ?_⟩
    have hc : ContinuousAt (fun s' => Φ (s', sgn * (ε / 2))) ⟨p b, hbS⟩ :=
      ContinuousAt.comp (g := Φ)
        (hΦ.continuousAt (prod_mem_nhds hV (Ioo_mem_nhds hhalf.1 hhalf.2))) (by fun_prop)
    filter_upwards [hnear _ (hc.preimage_mem_nhds hN)] with z hz ⟨hzU, hzr⟩
    obtain ⟨⟨s', t⟩, hq, hqN, rfl⟩ := hz
    have ht : 0 < sgn * t := (hbox _ hq).2.2.1 hzr
    have hs'O : (s' : M) ∈ O :=
      (hP _ hq).2.1 ((hP _ hq).1 ▸ connectedComponentIn_subset (p ⁻¹' O) v hzU)
    set T := Ioo (-ε) ε ∩ {τ | 0 < sgn * τ}
    have hT : Convex ℝ T := (convex_Ioo _ _).inter <| by
      rcases hsgn with rfl | rfl
      · simp only [one_mul]
        exact convex_Ioi (0 : ℝ)
      · simp only [neg_one_mul, neg_pos]
        exact convex_Iio (0 : ℝ)
    refine ⟨(fun τ => Φ (s', τ)) '' T,
      hT.isPreconnected.image _ (hΦ.comp (by fun_prop) fun τ hτ => ⟨hq.1, hτ.1⟩), ?_,
      ⟨t, ⟨hq.2, ht⟩, rfl⟩, _, ⟨_, ⟨hhalf, hpos⟩, rfl⟩, hqN⟩
    rintro _ ⟨τ, hτ, rfl⟩
    exact ⟨C.fibre_subset hΦ hP hq.1 hs'O hq.2 hzU τ hτ.1, (hbox (s', τ) ⟨hq.1, hτ.1⟩).2.2.2 hτ.2⟩
  · refine ⟨b, ⟨hbU, hbr.resolve_right fun ⟨h, _⟩ => hbS h⟩, fun N hN => ?_⟩
    filter_upwards [hN] with z hz hzA
    exact ⟨{z}, isPreconnected_singleton, singleton_subset_iff.2 hzA, rfl, z, rfl, hz⟩

include hp w₀ in
/-- Such a component is a component over `O` off the surface. -/
theorem connectedComponentIn_preimage_diff {v x : W}
    (honce : ∀ u, IsPreconnected (connectedComponentIn (p ⁻¹' C.surface) u ∩
      connectedComponentIn (p ⁻¹' O) v))
    (hx : x ∈ connectedComponentIn (p ⁻¹' O) v) (hxS : p x ∉ C.surface) :
    connectedComponentIn (p ⁻¹' (O \ C.surface)) x =
      connectedComponentIn (p ⁻¹' O) v ∩ connectedComponentIn (p ⁻¹' C.surfaceᶜ) x := by
  refine Subset.antisymm (subset_inter ?_ (connectedComponentIn_mono x fun y hy => hy.2)) ?_
  · rw [connectedComponentIn_eq hx]
    exact connectedComponentIn_mono x fun y hy => hy.1
  · exact (C.isPreconnected_inter_piece hp w₀ hloc hO honce x).subset_connectedComponentIn
      ⟨hx, mem_connectedComponentIn hxS⟩
      fun y hy => ⟨connectedComponentIn_subset (p ⁻¹' O) v hy.1,
        connectedComponentIn_subset (p ⁻¹' C.surfaceᶜ) x hy.2⟩

include hp w₀ in
/-- A deck transformation preserving a component over `O` and a piece of the complement preserves
the component over `O` off the surface in both. -/
theorem image_connectedComponentIn_preimage_diff {v x : W}
    (honce : ∀ u, IsPreconnected (connectedComponentIn (p ⁻¹' C.surface) u ∩
      connectedComponentIn (p ⁻¹' O) v))
    (hx : x ∈ connectedComponentIn (p ⁻¹' O) v) (hxS : p x ∉ C.surface) (g : deckTransformations p)
    (hgv : (g • ·) '' connectedComponentIn (p ⁻¹' O) v = connectedComponentIn (p ⁻¹' O) v)
    (hgx : (g • ·) '' connectedComponentIn (p ⁻¹' C.surfaceᶜ) x =
      connectedComponentIn (p ⁻¹' C.surfaceᶜ) x) :
    (g • ·) '' connectedComponentIn (p ⁻¹' (O \ C.surface)) x =
      connectedComponentIn (p ⁻¹' (O \ C.surface)) x := by
  rw [C.connectedComponentIn_preimage_diff hp w₀ hloc hO honce hx hxS,
    image_inter (MulAction.injective g), hgv, hgx]

include hp w₀ in
/-- **A fixed piece**: a deck transformation preserving a lifted surface and a component over `O`
off it preserves a component of the latter off the surface and a lifted surface off it at the
same piece of the complement. -/
theorem exists_fixed_piece {v e : W}
    (honce : ∀ u, IsPreconnected (connectedComponentIn (p ⁻¹' C.surface) u ∩
      connectedComponentIn (p ⁻¹' O) v))
    (he : p e ∈ C.surface) (hv : p v ∈ O) (g : deckTransformations p)
    (hge : (g • ·) '' connectedComponentIn (p ⁻¹' C.surface) e =
      connectedComponentIn (p ⁻¹' C.surface) e)
    (hgv : (g • ·) '' connectedComponentIn (p ⁻¹' O) v = connectedComponentIn (p ⁻¹' O) v)
    (hev : Disjoint (connectedComponentIn (p ⁻¹' C.surface) e)
      (connectedComponentIn (p ⁻¹' O) v)) :
    ∃ x z, x ∈ connectedComponentIn (p ⁻¹' O) v ∧ p x ∉ C.surface ∧ p z ∈ C.surface ∧
      Disjoint (connectedComponentIn (p ⁻¹' C.surface) z) (connectedComponentIn (p ⁻¹' O) v) ∧
      (g • ·) '' connectedComponentIn (p ⁻¹' C.surface) z =
        connectedComponentIn (p ⁻¹' C.surface) z ∧
      (g • ·) '' connectedComponentIn (p ⁻¹' (O \ C.surface)) x =
        connectedComponentIn (p ⁻¹' (O \ C.surface)) x ∧
      z ∈ closure (connectedComponentIn (p ⁻¹' C.surfaceᶜ) x) := by
  classical
  set U := connectedComponentIn (p ⁻¹' O) v with hU
  set Γ := hp.deckLoop w₀ g
  set T := C.graph (p w₀)
  set Sv := C.vertexSet hp w₀ U
  have hsmul : ∀ {A : Set M} {y : W}, p y ∈ A → p (g • y) ∈ A := fun {A y} hy =>
    (g.2 y).symm ▸ hy
  -- a preserved lifted surface is a fixed edge
  set E := hp.pieceAt w₀ C.surface e he
  have hE : Γ • E = E := by
    have h : g • e ∈ hp.pieceSet w₀ E := by
      rw [← C.connectedComponentIn_preimage_surface hp w₀ he, ← hge]
      exact mem_image_of_mem _ (mem_connectedComponentIn (F := p ⁻¹' C.surface) he)
    obtain ⟨h1, h2⟩ := h
    exact ((hp.pieceAt_deck w₀ g e he h1).symm.trans h2)
  have hUS : (C.graph (p w₀)).induce Sv |>.Preconnected :=
    C.preconnected_induce_vertexSet hp w₀ hloc isPreconnected_connectedComponentIn
  have hSv : ∀ a ∈ Sv, Γ • a ∈ Sv := fun a ha => by
    show Γ • a ∈ C.vertexSet hp w₀ U
    rw [← hgv, C.vertexSet_smul hp w₀ g U]
    exact mem_image_of_mem _ ha
  obtain ⟨s₀, hs₀⟩ : Sv.Nonempty := by
    obtain ⟨a, ha⟩ := C.exists_mem_region hp w₀ v
    exact ⟨a, v, mem_connectedComponentIn hv, ha⟩
  have hadj : TreeSplitting.PreservesAdj (FundamentalGroup M (p w₀)) T :=
    fun h a a' haa => (C.graph_adj_iff hloc).2 (((C.graph_adj_iff hloc).1 haa).imp
      (fun ⟨e, h₁, h₂⟩ => ⟨h • e, by rw [C.minus_smul, h₁], by rw [C.plus_smul, h₂]⟩)
      fun ⟨e, h₁, h₂⟩ => ⟨h • e, by rw [C.minus_smul, h₁], by rw [C.plus_smul, h₂]⟩)
  -- a fixed edge leaving the vertices of the component
  have hout : ∀ n b, Γ • b = b → b ∉ Sv → T.dist s₀ b ≤ n →
      ∃ a ∈ Sv, ∃ c ∉ Sv, T.Adj a c ∧ Γ • a = a ∧ Γ • c = c := by
    intro n
    induction n with
    | zero =>
      intro b _ hb hd
      exact absurd (((C.isTree_graph hloc).1.dist_eq_zero_iff).1 (Nat.le_zero.1 hd) ▸ hs₀) hb
    | succ n ih =>
      intro b hb hbS hd
      obtain ⟨y, hby, hy, hys⟩ := TreeSplitting.exists_fixed_adj (C.isTree_graph hloc) hadj hUS
        hSv hs₀ hb hbS
      by_cases hyS : y ∈ Sv
      · exact ⟨y, hyS, b, hbS, hby.symm, hy, hb⟩
      · refine ih y hy hyS ?_
        have := (TreePotential.onSide_iff_mem_half (C.isTree_graph hloc) hby.symm).2 hys
        simp only [TreePotential.OnSide] at this
        change T.dist s₀ b = T.dist s₀ y + 1 at this
        change T.dist s₀ b ≤ n + 1 at hd
        omega
  obtain ⟨b, hb, hbS⟩ : ∃ b, Γ • b = b ∧ b ∉ Sv := by
    by_contra h
    push Not at h
    obtain ⟨y, hy, hyE⟩ := (C.inter_pieceSet_nonempty_iff hp w₀ hloc
      isPreconnected_connectedComponentIn E).2
      ⟨h _ (by rw [← C.minus_smul, hE]), h _ (by rw [← C.plus_smul, hE])⟩
    refine hev.notMem_of_mem_left ?_ hy
    rw [C.connectedComponentIn_preimage_surface hp w₀ he]
    exact hyE
  obtain ⟨a, ⟨w, hwU, hwa⟩, c, hc, hac, hga, hgc⟩ := hout _ b hb hbS le_rfl
  obtain ⟨e', hge', hea⟩ : ∃ e', Γ • e' = e' ∧
      (C.minus e' = a ∧ C.plus e' = c ∨ C.minus e' = c ∧ C.plus e' = a) := by
    rcases (C.graph_adj_iff hloc).1 hac with ⟨e', h₁, h₂⟩ | ⟨e', h₁, h₂⟩
    · exact ⟨e', C.ends_injective hloc (by rw [C.minus_smul, h₁, hga])
        (by rw [C.plus_smul, h₂, hgc]), .inl ⟨h₁, h₂⟩⟩
    · exact ⟨e', C.ends_injective hloc (by rw [C.minus_smul, h₁, hgc])
        (by rw [C.plus_smul, h₂, hga]), .inr ⟨h₁, h₂⟩⟩
  obtain ⟨z, hz, rfl⟩ := hp.exists_pieceAt_eq w₀ e'
  obtain ⟨x, hxU, hxS, rfl⟩ :=
    (closure_nonempty_iff.1 ⟨w, C.mem_closure_inter_pieceSet hp w₀ hloc hO hwU hwa⟩)
  have hzcl : z ∈ closure (connectedComponentIn (p ⁻¹' C.surfaceᶜ) x) := by
    rw [C.connectedComponentIn_preimage_compl hp w₀ hxS]
    refine closure_mono inter_subset_right (C.mem_closure_inter_pieceSet (O := univ) hp w₀ hloc
      (fun s _ => Eventually.of_forall fun q => by simp)
      (mem_connectedComponentIn (F := p ⁻¹' univ) (x := z) trivial)
      (C.pieceSet_subset_region hp w₀ (hea.imp And.left And.right) ⟨hz, rfl⟩))
  refine ⟨x, z, hxU, hxS, hz, Set.disjoint_left.2 fun y hy hyU => hc ?_, ?_, ?_, hzcl⟩
  · rw [C.connectedComponentIn_preimage_surface hp w₀ hz] at hy
    exact ⟨y, hyU, C.pieceSet_subset_region hp w₀ (hea.symm.imp And.left And.right) hy⟩
  · rw [image_connectedComponentIn_preimage g hz,
      C.connectedComponentIn_preimage_surface hp w₀ (hsmul hz),
      C.connectedComponentIn_preimage_surface hp w₀ hz, hp.pieceAt_deck w₀ g z hz (hsmul hz),
      hge']
  · refine C.image_connectedComponentIn_preimage_diff hp w₀ hloc hO honce hxU hxS g hgv ?_
    rw [image_connectedComponentIn_preimage g (show p x ∈ C.surfaceᶜ from hxS),
      C.connectedComponentIn_preimage_compl hp w₀ (show p (g • x) ∉ C.surface from
        (g.2 x).symm ▸ hxS),
      C.connectedComponentIn_preimage_compl hp w₀ hxS,
      hp.pieceAt_deck w₀ g x hxS ((g.2 x).symm ▸ hxS), hga]

end TwoSidedCut

end Canon

end
