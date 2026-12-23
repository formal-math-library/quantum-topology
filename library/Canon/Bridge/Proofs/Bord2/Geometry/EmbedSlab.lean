/-
Collared one-dimensional bordisms embedded in the slab over the unit interval.
-/
import Canon.Bordism.Unoriented.Basic
import Canon.Bridge.Proofs.Bord2.Geometry.EmbedCollar
import Canon.Bridge.Proofs.Bord2.Geometry.EmbedPoints
import Canon.Lemmas.Bordism.Unoriented.Boundary
import Canon.Lemmas.Bordism.Unoriented.Collar

/-!
# Bordisms embedded in a slab

A collared bordism of dimension one between embedded ends embeds in `[0, 1] × ℓ²` so that near
the ends it is read by the profile of the collars, all times before `3 / 4` lie on the incoming
collar and all late times on the outgoing one.

## Main results

* `Bridge.Bord2.exists_slab_map`: the embedding.
-/

open Set Filter Topology Module Function
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open BordismB

variable {M N : Unoriented.BordismB.ClosedManifold 0}

/-- The profile of collars is monotone on nonnegative numbers. -/
theorem collarProfile_le_collarProfile {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    collarProfile s ≤ collarProfile t := by
  rw [collarProfile, collarProfile, div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- A point of the half line before a positive coordinate in profile is before it. -/
theorem coord_lt_of_profile_lt {ε : ℝ} (hε : 0 < ε) (t : EuclideanHalfSpace 1)
    (h : collarProfile (t.1 0) < collarProfile ε) : t.1 0 < ε :=
  lt_of_not_ge fun h' => absurd (collarProfile_le_collarProfile hε.le h') (not_le.2 h)

/-- The profile of a collar determines the point of the half line. -/
theorem profile_injective {s t : EuclideanHalfSpace 1}
    (h : collarProfile (s.1 0) = collarProfile (t.1 0)) : s = t := by
  refine Manifold.halfLine_ext ?_
  have h1 := collarProfileInv_collarProfile (t := s.1 0)
    (by linarith [Manifold.halfLineCoord_nonneg s, show Manifold.halfLineCoord s = s.1 0 from rfl])
  have h2 := collarProfileInv_collarProfile (t := t.1 0)
    (by linarith [Manifold.halfLineCoord_nonneg t, show Manifold.halfLineCoord t = t.1 0 from rfl])
  exact h1.symm.trans ((congrArg collarProfileInv h).trans h2)

/-- A collar coordinate with given profile. -/
theorem exists_profile_eq {τ : ℝ} (h0 : 0 ≤ τ) (h : τ < 1 / 2) :
    ∃ t : EuclideanHalfSpace 1, collarProfile (t.1 0) = τ := by
  refine ⟨Manifold.halfLineMk (collarProfileInv τ), ?_⟩
  have := Manifold.halfLineCoord_mk_of_nonneg (collarProfileInv_nonneg h0 h)
  rw [show (Manifold.halfLineMk (collarProfileInv τ)).1 0 = collarProfileInv τ from this]
  exact collarProfile_collarProfileInv h

/-- A collar read by a time of nonzero speed and a map of the zero-manifold is an immersion. -/
theorem injective_mfderiv_time {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) X] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hd : ∀ t, deriv f t ≠ 0) {e : X → V}
    (he : ContMDiff (𝓡 0) 𝓘(ℝ, V) ∞ e) (p : EuclideanHalfSpace 1 × X) :
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 0)) 𝓘(ℝ, ℝ × V) ∞
      (fun z : EuclideanHalfSpace 1 × X => (f (collarProfile (z.1.1 0)), e z.2)) p ∧
    Injective (mfderiv ((𝓡∂ 1).prod (𝓡 0)) 𝓘(ℝ, ℝ × V)
      (fun z : EuclideanHalfSpace 1 × X => (f (collarProfile (z.1.1 0)), e z.2)) p) := by
  have hg : ContMDiff ((𝓡∂ 1).prod (𝓡 0)) 𝓘(ℝ, ℝ × V) ∞
      fun z : EuclideanHalfSpace 1 × X => (f (collarProfile (z.1.1 0)), e z.2) :=
    ((hf.contMDiff.comp contMDiff_profile).comp contMDiff_fst).prodMk_space (he.comp contMDiff_snd)
  refine ⟨hg p, (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
  have hcomp := (((ContinuousLinearMap.fst ℝ ℝ V).hasMFDerivAt).comp p
    (hg.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt).mfderiv
  have htime := ((hasMFDerivAt_time p.1 ((hf.differentiable (by simp) _).hasDerivAt)).comp p
    (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡 0) (M := EuclideanHalfSpace 1) (M' := X) (x :=
        p))).mfderiv
  have h := (DFunLike.congr_fun (htime.symm.trans hcomp) v).trans
    (congrArg (Prod.fst : ℝ × V → ℝ) hv)
  have h' : deriv f (collarProfile (p.1.1 0)) * (1 / (1 + 2 * p.1.1 0) ^ 2) *
      (id (α := EuclideanSpace ℝ (Fin 1)) v.1) 0 = 0 := h
  have hpos : (0 : ℝ) < 1 + 2 * p.1.1 0 := by
    linarith [Manifold.halfLineCoord_nonneg p.1, show Manifold.halfLineCoord p.1 = p.1.1 0 from rfl]
  rcases mul_eq_zero.1 h' with h'' | h''
  · rcases mul_eq_zero.1 h'' with h3 | h3
    · exact absurd h3 (hd _)
    · exact absurd h3 (by positivity)
  · refine Prod.ext ?_ (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
    exact (WithLp.ofLp_injective 2 (funext fun i => by
      rw [Subsingleton.elim i 0]; exact h''))

/-- `F` embeds the bordism `W` in the slab over `[0, 1]`: collars shorter than `ε` are read by
the profile of the collars followed by the time change `h`, which is the identity at the ends, all
times before `3 / 4` lie on the incoming collar and all times after `b` on the outgoing one. -/
structure IsSlabMap (W : Unoriented.BordismB M N) (eM : M.carrier → Canon.BordismAmbient)
    (eN : N.carrier → Canon.BordismAmbient) (F : W.carrier → ℝ × Canon.BordismAmbient)
    (h : ℝ → ℝ) (ε b : ℝ) : Prop where
  contMDiff : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ × Canon.BordismAmbient) ∞ F
  isClosedEmbedding : IsClosedEmbedding F
  injective_mfderiv : ∀ x, Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ × Canon.BordismAmbient) F x)
  contDiff_time : ContDiff ℝ ∞ h
  deriv_time_pos : ∀ t, 0 < deriv h t
  pos : 0 < ε
  three_quarters_lt : 3 / 4 < b
  lt_one : b < 1
  apply_inCollar : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
    F (W.inCollar p) = (h (collarProfile (p.1.1 0)), eM p.2)
  apply_outCollar : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
    F (W.outCollar p) = (h (1 - collarProfile (p.1.1 0)), eN p.2)
  time_eventually_zero : ∀ᶠ t in 𝓝 0, h t = t
  time_eventually_one : ∀ᶠ t in 𝓝 1, h t = t
  exists_inCollar : ∀ x, (F x).1 < 3 / 4 → ∃ p : EuclideanHalfSpace 1 × M.carrier,
    p.1.1 0 < ε ∧ W.inCollar p = x
  exists_coord_low : ∀ τ, 0 ≤ τ → τ < 3 / 4 → ∃ t : EuclideanHalfSpace 1,
    t.1 0 < ε ∧ h (collarProfile (t.1 0)) = τ
  exists_outCollar : ∀ x, b < (F x).1 → ∃ p : EuclideanHalfSpace 1 × N.carrier,
    p.1.1 0 < ε ∧ W.outCollar p = x
  exists_coord_high : ∀ τ, b < τ → τ ≤ 1 → ∃ t : EuclideanHalfSpace 1,
    t.1 0 < ε ∧ h (1 - collarProfile (t.1 0)) = τ
  mem_slab : ∀ x, (F x).1 ∈ Icc 0 1 ∧ ((𝓡∂ 1).IsInteriorPoint x → (F x).1 ∈ Ioo 0 1)

/-- The boundary of an embedded bordism lies over the ends of the unit interval. -/
theorem IsSlabMap.isInteriorPoint {W : Unoriented.BordismB M N}
    {eM : M.carrier → Canon.BordismAmbient} {eN : N.carrier → Canon.BordismAmbient}
    {F : W.carrier → ℝ × Canon.BordismAmbient} {h : ℝ → ℝ} {ε b : ℝ}
    (hF : IsSlabMap W eM eN F h ε b) {x : W.carrier} (hx : (F x).1 ∈ Ioo 0 1) :
    (𝓡∂ 1).IsInteriorPoint x := by
  refine ((𝓡∂ 1).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun hb => ?_
  have hx' : x ∈ (𝓡∂ 1).boundary W.carrier := hb
  rw [W.boundary_eq] at hx'
  rcases hx' with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;> have hp' : p.1.1 0 = 0 := hp
  · rw [hF.apply_inCollar p (lt_of_eq_of_lt hp' hF.pos), hp', collarProfile_zero,
      hF.time_eventually_zero.self_of_nhds] at hx
    exact lt_irrefl _ hx.1
  · rw [hF.apply_outCollar p (lt_of_eq_of_lt hp' hF.pos), hp', collarProfile_zero, sub_zero,
      hF.time_eventually_one.self_of_nhds] at hx
    exact lt_irrefl _ hx.2

/-- A collared bordism embeds in the slab over `[0, 1]`, rel collars. -/
theorem exists_slab_map (W : Unoriented.BordismB M N) {eM : M.carrier → Canon.BordismAmbient}
    (heM : ContMDiff (𝓡 0) 𝓘(ℝ, Canon.BordismAmbient) ∞ eM) (hMi : Injective eM)
    {eN : N.carrier → Canon.BordismAmbient}
    (heN : ContMDiff (𝓡 0) 𝓘(ℝ, Canon.BordismAmbient) ∞ eN) (hNi : Injective eN) :
    ∃ (F : W.carrier → ℝ × Canon.BordismAmbient) (h : ℝ → ℝ) (ε b : ℝ),
      IsSlabMap W eM eN F h ε b := by
  classical
  set gi : EuclideanHalfSpace 1 × M.carrier → ℝ × Canon.BordismAmbient :=
    fun z => (collarProfile (z.1.1 0), eM z.2)
  set go : EuclideanHalfSpace 1 × N.carrier → ℝ × Canon.BordismAmbient :=
    fun z => (1 - collarProfile (z.1.1 0), eN z.2)
  set G := extend W.inCollar gi (extend W.outCollar go 0)
  have hGi : ∀ p, G (W.inCollar p) = gi p := W.injective_inCollar.extend_apply _ _
  have hGo : ∀ p, G (W.outCollar p) = go p := fun p => by
    show extend W.inCollar gi _ _ = _
    rw [extend_apply' _ _ _ fun ⟨q, hq⟩ => W.inCollar_ne_outCollar q p hq,
      W.injective_outCollar.extend_apply]
  set U := range W.inCollar ∪ range W.outCollar
  have hU : IsOpen U :=
    W.isOpenEmbedding_inCollar.isOpen_range.union W.isOpenEmbedding_outCollar.isOpen_range
  have hGU : ∀ x ∈ U, ContMDiffAt (𝓡∂ 1) 𝓘(ℝ, ℝ × Canon.BordismAmbient) ∞ G x ∧
      Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ × Canon.BordismAmbient) G x) := by
    rintro x (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · obtain ⟨h1, h2⟩ := injective_mfderiv_time (f := id) contDiff_id (by simp) heM p
      obtain ⟨h3, h4⟩ := contMDiffAt_and_injective_of_comp (W.isLocalDiffeomorph_inCollar p) (G :=
          G) h1
        (Eventually.of_forall fun q => hGi q)
      exact ⟨h3, h4 h2⟩
    · obtain ⟨h1, h2⟩ := injective_mfderiv_time (f := fun t => 1 - t) (by fun_prop) (by simp) heN p
      obtain ⟨h3, h4⟩ := contMDiffAt_and_injective_of_comp (W.isLocalDiffeomorph_outCollar p) (G :=
          G) h1
        (Eventually.of_forall fun q => hGo q)
      exact ⟨h3, h4 h2⟩
  have hco : ∀ {X : Type} (z : EuclideanHalfSpace 1 × X),
      collarProfile (z.1.1 0) ∈ Ico (0 : ℝ) (1 / 2) := fun z =>
    ⟨collarProfile_nonneg (Manifold.halfLineCoord_nonneg z.1),
      collarProfile_lt_half (Manifold.halfLineCoord_nonneg z.1)⟩
  have hinj : InjOn G U := by
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩) _ (⟨q, rfl⟩ | ⟨q, rfl⟩) hpq <;>
      simp only [hGi, hGo, gi, go, Prod.mk.injEq] at hpq
    · exact congrArg _ (Prod.ext (profile_injective hpq.1) (hMi hpq.2))
    · exact absurd hpq.1 (by linarith [(hco p).2, (hco q).2])
    · exact absurd hpq.1 (by linarith [(hco p).2, (hco q).2])
    · exact congrArg _ (Prod.ext (profile_injective (by linarith [hpq.1])) (hNi hpq.2))
  set B := (𝓡∂ 1).boundary W.carrier
  have hBU : B ⊆ U := by
    rw [show B = _ from W.boundary_eq]
    rintro _ (⟨p, -, rfl⟩ | ⟨p, -, rfl⟩)
    exacts [Or.inl ⟨p, rfl⟩, Or.inr ⟨p, rfl⟩]
  have hBzero : ∀ {X : Type} (z : EuclideanHalfSpace 1 × X), collarProfile (z.1.1 0) ≤ 0 →
      z.1.1 0 = 0 := fun z hz =>
    (collarProfile_eq_zero_iff (Manifold.halfLineCoord_nonneg z.1)).1 (le_antisymm hz (hco z).1)
  obtain ⟨F₀, hF₀, hF₀emb, hF₀d, hF₀G, hF₀C⟩ :=
    Manifold.exists_embedding_eq_nhdsSet (I := 𝓡∂ 1) not_finiteDimensional_bordismAmbient
      (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 1) (M := W.carrier) (n := ∞) (by simp))
      hU hBU (fun x hx => (hGU x hx).1.contMDiffWithinAt) hinj (fun x hx => (hGU x hx).2)
      (convex_Icc (0 : ℝ) 1) (c := 1 / 2) (by rw [interior_Icc]; norm_num) (by
        rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
        · rw [hGi]; exact ⟨(hco p).1, by linarith [(hco p).2]⟩
        · rw [hGo]; exact ⟨by linarith [(hco p).2], by linarith [(hco p).1]⟩) (by
        rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩) hpB <;>
          rw [interior_Icc]
        · rw [hGi]
          refine ⟨(hco p).1.lt_of_ne fun h => hpB ?_, by linarith [(hco p).2]⟩
          rw [W.boundary_eq]
          exact Or.inl ⟨p, hBzero p h.ge, rfl⟩
        · rw [hGo]
          refine ⟨by linarith [(hco p).2], lt_of_le_of_ne (by linarith [(hco p).1]) fun h => hpB ?_⟩
          rw [W.boundary_eq]
          exact Or.inr ⟨p, hBzero p (le_of_eq (by
            have : (1 - collarProfile (p.1.1 0) : ℝ) = 1 := h
            linarith)), rfl⟩)
  -- a strip of collar on which the embedding is the prescribed germ
  obtain ⟨O, hO, hBO, hFO⟩ := (eventually_nhdsSet_iff_exists.1 hF₀G)
  have hB0 : ∀ x, W.inCollar (Manifold.halfLineMk 0, x) ∈ B := fun x => by
    rw [show B = _ from W.boundary_eq]
    exact Or.inl ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  have hB1 : ∀ y, W.outCollar (Manifold.halfLineMk 0, y) ∈ B := fun y => by
    rw [show B = _ from W.boundary_eq]
    exact Or.inr ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  obtain ⟨ε₀, hε₀, hin⟩ := Manifold.exists_forall_halfLineCoord_lt_mem
    (hO.preimage W.continuous_inCollar) fun x => hBO (hB0 x)
  obtain ⟨ε₁, hε₁, hout⟩ := Manifold.exists_forall_halfLineCoord_lt_mem
    (hO.preimage W.continuous_outCollar) fun y => hBO (hB1 y)
  set ε := min ε₀ ε₁
  have hε : 0 < ε := lt_min hε₀ hε₁
  have hFi : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε → F₀ (W.inCollar p) = gi p :=
    fun p hp => (hFO _ (hin p (hp.trans_le (min_le_left _ _)))).trans (hGi p)
  have hFo : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε → F₀ (W.outCollar p) = go p :=
    fun p hp => (hFO _ (hout p (hp.trans_le (min_le_right _ _)))).trans (hGo p)
  have hzero : ∀ x, (F₀ x).1 ≤ 0 → x ∈ W.inCollar '' {p | p.1.1 0 < ε} := fun x hx => by
    by_cases hxB : x ∈ B
    · have hxB' := hxB
      rw [show B = _ from W.boundary_eq] at hxB'
      rcases hxB' with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · exact ⟨p, show p.1.1 0 < ε from lt_of_eq_of_lt hp hε, rfl⟩
      · rw [hFo p (lt_of_eq_of_lt hp hε)] at hx
        exact absurd hx (by simp only [go]; linarith [(hco p).2])
    · exact absurd hx (not_le.2 (interior_Icc (a := (0 : ℝ)) (b := 1) ▸ (hF₀C x).2 hxB).1)
  have hone : ∀ x, 1 - (F₀ x).1 ≤ 0 → x ∈ W.outCollar '' {p | p.1.1 0 < ε} := fun x hx => by
    by_cases hxB : x ∈ B
    · have hxB' := hxB
      rw [show B = _ from W.boundary_eq] at hxB'
      rcases hxB' with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · rw [hFi p (lt_of_eq_of_lt hp hε)] at hx
        exact absurd hx (by simp only [gi]; linarith [(hco p).2])
      · exact ⟨p, show p.1.1 0 < ε from lt_of_eq_of_lt hp hε, rfl⟩
    · exact absurd hx (not_le.2 (sub_pos.2 (interior_Icc (a := (0 : ℝ)) (b := 1) ▸ (hF₀C x).2
          hxB).2))
  have hopen : IsOpen {p : EuclideanHalfSpace 1 × M.carrier | p.1.1 0 < ε} :=
    isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
  have hopen' : IsOpen {p : EuclideanHalfSpace 1 × N.carrier | p.1.1 0 < ε} :=
    isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
  obtain ⟨d₀, hd₀, hlow⟩ := exists_pos_forall_lt_mem hF₀.continuous.fst
    (W.isOpenEmbedding_inCollar.isOpenMap _ hopen) hzero
  obtain ⟨d₁, hd₁, hhigh⟩ := exists_pos_forall_lt_mem (continuous_const.sub hF₀.continuous.fst)
    (W.isOpenEmbedding_outCollar.isOpenMap _ hopen') hone
  have hφε : 0 < collarProfile ε := by rw [collarProfile]; positivity
  set δ := min (min d₀ d₁) (min (collarProfile ε) (1 / 4))
  have hδ : 0 < δ := lt_min (lt_min hd₀ hd₁) (lt_min hφε (by norm_num))
  have hδ4 : δ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hδε : δ ≤ collarProfile ε := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨h, hh, hhd, hh0, hh1, hhδ⟩ := exists_push hδ hδ4
  have hmono : StrictMono h := strictMono_of_deriv_pos hhd
  set b := max (19 / 20) (1 - δ)
  have hb : ∀ τ, b < h τ → 1 - δ < τ := fun τ hτ => lt_of_not_ge fun h' => by
    rcases le_or_gt (19 / 20) τ with h19 | h19
    · rw [hh1 τ h19] at hτ
      linarith [le_max_right (19 / 20 : ℝ) (1 - δ)]
    · have := hmono.monotone h19.le
      rw [hh1 _ le_rfl] at this
      linarith [le_max_left (19 / 20 : ℝ) (1 - δ)]
  set F : W.carrier → ℝ × Canon.BordismAmbient := fun x => (h (F₀ x).1, (F₀ x).2)
  have hF : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ × Canon.BordismAmbient) ∞ F :=
    ((hh.comp contDiff_fst).prodMk contDiff_snd).contMDiff.comp hF₀
  have h01 : h 0 = 0 ∧ h 1 = 1 := ⟨hh0 0 (by linarith), hh1 1 (by norm_num)⟩
  refine ⟨F, h, ε, b, hF, hF.continuous.isClosedEmbedding fun x y hxy => ?_, fun x => ?_,
    hh, hhd, hε, lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith),
    fun p hp => by simp [F, hFi p hp, gi], fun p hp => by simp [F, hFo p hp, go],
    (gt_mem_nhds (show (0 : ℝ) < δ / 2 by linarith)).mono fun t ht => hh0 t ht.le,
    (lt_mem_nhds (show (19 / 20 : ℝ) < 1 by norm_num)).mono fun t ht => hh1 t ht.le,
    fun x hx => ?_, fun τ h0 hτ => ?_, fun x hx => ?_, fun τ hτ hτ' => ?_,
    fun x => ⟨⟨?_, ?_⟩, fun hx => ?_⟩⟩
  · simp only [F, Prod.mk.injEq] at hxy
    exact hF₀emb.injective (Prod.ext (hmono.injective hxy.1) hxy.2)
  · have hΦ : HasFDerivAt (fun q : ℝ × Canon.BordismAmbient => (h q.1, q.2))
        (((deriv h (F₀ x).1) • ContinuousLinearMap.fst ℝ ℝ Canon.BordismAmbient).prod
          (ContinuousLinearMap.snd ℝ ℝ Canon.BordismAmbient)) (F₀ x) := by
      refine HasFDerivAt.prodMk ?_ hasFDerivAt_snd
      exact ((hh.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt _ hasFDerivAt_fst
    have hcomp := (hΦ.hasMFDerivAt.comp x (hF₀.mdifferentiableAt (x := x) (by
        simp)).hasMFDerivAt).mfderiv
    show Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ × Canon.BordismAmbient) F x)
    rw [show F = (fun q : ℝ × Canon.BordismAmbient => (h q.1, q.2)) ∘ F₀ from rfl, hcomp]
    intro u v huv
    refine hF₀d x ?_
    have h1 := congrArg Prod.fst huv
    have h2 := congrArg Prod.snd huv
    exact Prod.ext (mul_left_cancel₀ (hhd _).ne' h1) h2
  · have hx' : (F₀ x).1 < δ := lt_of_not_ge fun h' =>
      absurd ((hhδ _ h').trans_lt (show h (F₀ x).1 < 3 / 4 from hx)) (lt_irrefl _)
    obtain ⟨p, hp, rfl⟩ := hlow x (hx'.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    exact ⟨p, hp, rfl⟩
  · have hrange : ∃ s ∈ Icc (0 : ℝ) δ, h s = τ :=
      intermediate_value_Icc hδ.le hh.continuous.continuousOn
        ⟨h01.1.symm ▸ h0, (hτ.le.trans (hhδ δ le_rfl))⟩
    obtain ⟨s, hs, hsτ⟩ := hrange
    have hsδ : s < δ := lt_of_not_ge fun h' => absurd ((hhδ s h').trans_lt (hsτ ▸ hτ)) (lt_irrefl _)
    obtain ⟨t, ht⟩ := exists_profile_eq hs.1 (by linarith)
    exact ⟨t, coord_lt_of_profile_lt hε t (ht ▸ hsδ.trans_le hδε), ht ▸ hsτ⟩
  · have := hb _ hx
    have hδ₁ : δ ≤ d₁ := (min_le_left _ _).trans (min_le_right _ _)
    obtain ⟨p, hp, rfl⟩ := hhigh x (show 1 - (F₀ x).1 < d₁ by linarith)
    exact ⟨p, hp, rfl⟩
  · obtain ⟨s, hs, hsτ⟩ := intermediate_value_Icc (show (1 - δ : ℝ) ≤ 1 by linarith)
      hh.continuous.continuousOn (show τ ∈ Icc (h (1 - δ)) (h 1) from ⟨le_of_not_gt fun h' => by
        have := hb (1 - δ) (hτ.trans h')
        linarith, h01.2.symm ▸ hτ'⟩)
    have hsδ : 1 - δ < s := hb s (hsτ ▸ hτ)
    obtain ⟨t, ht⟩ := exists_profile_eq (τ := 1 - s) (by linarith [hs.2]) (by linarith)
    refine ⟨t, coord_lt_of_profile_lt hε t (ht ▸ by linarith), ?_⟩
    rw [ht, sub_sub_cancel, hsτ]
  · exact h01.1 ▸ hmono.monotone (hF₀C x).1.1
  · exact le_of_le_of_eq (hmono.monotone (hF₀C x).1.2) h01.2
  · have h' := (hF₀C x).2 fun hB => (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint x).1
      hB hx
    rw [interior_Icc] at h'
    exact ⟨h01.1.symm.trans_lt (hmono h'.1), (hmono h'.2).trans_eq h01.2⟩

end Bridge.Bord2
