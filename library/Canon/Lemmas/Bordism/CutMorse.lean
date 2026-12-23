/-
Cutting an adapted Morse function on a two-dimensional bordism at a regular level.
-/
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.Bordism.MorseChart
import Canon.Lemmas.Manifold.MorseInvariance

/-!
# Cutting an adapted Morse function at a regular level

Let `f` be an adapted Morse function on a two-dimensional bordism `W` from `M` to `N`
(`BordismB.IsMorseOn W f a b`) and let `β : ℝ × L → W` be a bicollar of the level set `f = c`, on
which `f` is `c` plus the first coordinate.  The part `c ≤ f` of `W` is then a bordism `W'` from
`L` to `N` (`BordismB.exists_isGluing_of_bicollar`), and this file shows that `f` restricts to an
adapted Morse function on `W'` with values in `[c, b]`, whose critical points are the critical
points of `f` above the level `c`.

## Main results

* `BordismB.IsMorseOn.apply_mem_Icc`: an adapted Morse function takes its values in `[a, b]`.
* `BordismB.IsMorseOn.comp_of_cut`: the restriction of an adapted Morse function to an upper part.
* `BordismB.IsMorseOn.exists_isGluing_of_bicollar`: the cut of a bordism with an adapted Morse
  function along a bicollared level set, with the Morse function of the upper part.
* `BordismB.IsMorseOn.ncard_preimage_criticalSet_lt`: the upper part has fewer critical points
  as soon as one critical point lies below the level.
* `BordismB.IsMorseOn.ncard_preimage_criticalSet_add_one`: it has exactly one fewer when exactly
  one critical point lies below the level.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BordismB

variable {M N L : ClosedOrientedManifold 1} {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}

/-- An adapted Morse function takes the value `a` on the incoming end. -/
theorem IsMorseOn.apply_inCollar_of_eq_zero (h : IsMorseOn W f a b)
    {p : EuclideanHalfSpace 1 × M.carrier} (hp : p.1.1 0 = 0) : f (W.inCollar p) = a := by
  obtain ⟨ε, hε, hf⟩ := h.inCollar
  rw [hf p (by rw [hp]; exact hε), hp, add_zero]

/-- An adapted Morse function takes the value `b` on the outgoing end. -/
theorem IsMorseOn.apply_outCollar_of_eq_zero (h : IsMorseOn W f a b)
    {p : EuclideanHalfSpace 1 × N.carrier} (hp : p.1.1 0 = 0) : f (W.outCollar p) = b := by
  obtain ⟨ε, hε, hf⟩ := h.outCollar
  rw [hf p (by rw [hp]; exact hε), hp, sub_zero]

/-- An adapted Morse function takes its values in `[a, b]`. -/
theorem IsMorseOn.apply_mem_Icc (h : IsMorseOn W f a b) (x : W.carrier) : f x ∈ Icc a b := by
  by_cases hx : x ∈ (𝓡∂ 2).boundary W.carrier
  · rw [W.boundary_eq] at hx
    rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · rw [h.apply_inCollar_of_eq_zero hp]
      exact left_mem_Icc.2 h.lt.le
    · rw [h.apply_outCollar_of_eq_zero hp]
      exact right_mem_Icc.2 h.lt.le
  · exact Ioo_subset_Icc_self (h.mem_Ioo x hx)

/-- An adapted Morse function takes the value `b` only on the outgoing end. -/
theorem IsMorseOn.mem_image_outCollar_of_apply_eq (h : IsMorseOn W f a b) {x : W.carrier}
    (hx : f x = b) : x ∈ W.outCollar '' {p | p.1.1 0 = 0} := by
  by_cases hb : x ∈ (𝓡∂ 2).boundary W.carrier
  · rw [W.boundary_eq] at hb
    rcases hb with ⟨p, hp, rfl⟩ | hb
    · exact absurd ((h.apply_inCollar_of_eq_zero hp).symm.trans hx) h.lt.ne
    · exact hb
  · exact absurd hx (h.mem_Ioo x hb).2.ne

/-- An adapted Morse function takes the value `a` only on the incoming end. -/
theorem IsMorseOn.mem_image_inCollar_of_apply_eq (h : IsMorseOn W f a b) {x : W.carrier}
    (hx : f x = a) : x ∈ W.inCollar '' {p | p.1.1 0 = 0} := by
  by_cases hb : x ∈ (𝓡∂ 2).boundary W.carrier
  · rw [W.boundary_eq] at hb
    rcases hb with hb | ⟨p, hp, rfl⟩
    · exact hb
    · exact absurd ((h.apply_outCollar_of_eq_zero hp).symm.trans hx) h.lt.ne'
  · exact absurd hx (h.mem_Ioo x hb).1.ne'

/-- The points at which an adapted Morse function takes a value strictly between `a` and `b` are
interior points. -/
theorem IsMorseOn.isInteriorPoint_of_mem_Ioo (h : IsMorseOn W f a b) {x : W.carrier}
    (hx : f x ∈ Ioo a b) : (𝓡∂ 2).IsInteriorPoint x := by
  rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x with hi | hb
  · exact hi
  · have hb' : x ∈ (𝓡∂ 2).boundary W.carrier := hb
    rw [W.boundary_eq] at hb'
    rcases hb' with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact absurd (h.apply_inCollar_of_eq_zero hp) hx.1.ne'
    · exact absurd (h.apply_outCollar_of_eq_zero hp) hx.2.ne

/-- **An adapted Morse function restricts to an upper part.**  Let `f` be an adapted Morse
function on `W` with values in `[a, b]`, let `a < c < b` and let `j : W' → W` be a smooth
injective map of a bordism `W'` from `L` to `N` into the part `c ≤ f` of `W`, which is a local
diffeomorphism off the incoming end of `W'`, carries only the incoming end to the level `c`,
satisfies `f (j (W'.inCollar (s, y))) = c + s` for small `s` and agrees with the out-collars near
the outgoing end.  Then `f ∘ j` is an adapted Morse function on `W'` with values in `[c, b]`, and
its critical points are the points sent by `j` to critical points of `f`. -/
theorem IsMorseOn.comp_of_cut (h : IsMorseOn W f a b) {c : ℝ} (hac : a < c) (hcb : c < b)
    {W' : BordismB L N} {j : W'.carrier → W.carrier}
    (hj : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ j) (hinj : Injective j) (hrange : ∀ w, c ≤ f (j w))
    (hlevel : ∀ w, f (j w) = c → w ∈ W'.inCollar '' {p | p.1.1 0 = 0})
    (hloc : ∀ w, w ∉ W'.inCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ j w)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε →
      f (j (W'.inCollar p)) = c + p.1.1 0)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      j (W'.outCollar p) = W.outCollar p) :
    IsMorseOn W' (f ∘ j) c b ∧ criticalSet W' (f ∘ j) = j ⁻¹' criticalSet W f := by
  obtain ⟨ε₁, hε₁, hin⟩ := hin
  obtain ⟨ε₂, hε₂, hout⟩ := hout
  obtain ⟨ε₃, hε₃, hfout⟩ := h.outCollar
  have hfd : ∀ y, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) f y := fun y =>
    (h.contMDiff y).mdifferentiableAt (by simp)
  have hjd : ∀ x, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) j x := fun x =>
    (hj x).mdifferentiableAt (by simp)
  -- the values of `f ∘ j` near the outgoing end
  have hout' : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < min ε₂ ε₃ →
      f (j (W'.outCollar p)) = b - p.1.1 0 := fun p hp => by
    rw [hout p (hp.trans_le (min_le_left _ _)), hfout p (hp.trans_le (min_le_right _ _))]
  -- interior points of `W'` have values strictly between `c` and `b`
  have hIoo : ∀ x, x ∉ (𝓡∂ 2).boundary W'.carrier → f (j x) ∈ Ioo c b := by
    intro x hx
    rw [W'.boundary_eq] at hx
    refine ⟨lt_of_le_of_ne (hrange x) fun hc => hx (Or.inl (hlevel x hc.symm)), ?_⟩
    refine lt_of_le_of_ne (h.apply_mem_Icc _).2 fun hb => hx (Or.inr ?_)
    obtain ⟨p, hp, hpx⟩ := h.mem_image_outCollar_of_apply_eq hb
    refine ⟨p, hp, hinj ?_⟩
    rw [hout p (by rw [show p.1.1 0 = 0 from hp]; exact hε₂), hpx]
  -- `f ∘ j` has no critical point on the boundary of `W'`
  have hnot_in : ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε₁ →
      ¬ Manifold.IsCriticalPoint (𝓡∂ 2) (f ∘ j) (W'.inCollar p) := by
    intro p hp
    refine Manifold.not_isCriticalPoint_of_comp_eventuallyEq (a := c) (σ := 1) one_ne_zero
      ((W'.isLocalDiffeomorph_inCollar p).contMDiffAt.mdifferentiableAt (by simp)) ?_
    have hopen : IsOpen {q : EuclideanHalfSpace 1 × L.carrier |
        Manifold.halfLineCoord q.1 < ε₁} :=
      isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
    filter_upwards [hopen.mem_nhds hp] with q hq
    rw [Function.comp_apply, Function.comp_apply, hin q hq, one_mul]
    rfl
  have hnot_out : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < min ε₂ ε₃ →
      ¬ Manifold.IsCriticalPoint (𝓡∂ 2) (f ∘ j) (W'.outCollar p) := by
    intro p hp
    refine Manifold.not_isCriticalPoint_of_comp_eventuallyEq (a := b) (σ := -1)
      (neg_ne_zero.2 one_ne_zero)
      ((W'.isLocalDiffeomorph_outCollar p).contMDiffAt.mdifferentiableAt (by simp)) ?_
    have hopen : IsOpen {q : EuclideanHalfSpace 1 × N.carrier |
        Manifold.halfLineCoord q.1 < min ε₂ ε₃} :=
      isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
    filter_upwards [hopen.mem_nhds hp] with q hq
    rw [Function.comp_apply, Function.comp_apply, hout' q hq, neg_one_mul, ← sub_eq_add_neg]
    rfl
  have hint : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) (f ∘ j) x →
      x ∉ (𝓡∂ 2).boundary W'.carrier := by
    intro x hx hb
    rw [W'.boundary_eq] at hb
    rcases hb with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact hnot_in p (by rw [show p.1.1 0 = 0 from hp]; exact hε₁) hx
    · exact hnot_out p (by rw [show p.1.1 0 = 0 from hp]; exact lt_min hε₂ hε₃) hx
  have hlocal : ∀ x, x ∉ (𝓡∂ 2).boundary W'.carrier →
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ j x := fun x hx =>
    hloc x fun hmem => hx (by rw [W'.boundary_eq]; exact Or.inl hmem)
  have hcrit : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 2) (f ∘ j) x ↔
      Manifold.IsCriticalPoint (𝓡∂ 2) f (j x) := by
    intro x
    constructor
    · intro hx
      exact (Manifold.isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (hlocal x (hint x hx))
        (hfd _)).1 hx
    · rintro ⟨hd, h0⟩
      refine ⟨hd.comp x (hjd x), ?_⟩
      rw [mfderiv_comp x hd (hjd x), h0]
      exact ContinuousLinearMap.zero_comp _
  refine ⟨⟨h.contMDiff.comp hj, hcb, ⟨ε₁, hε₁, hin⟩, ⟨min ε₂ ε₃, lt_min hε₂ hε₃, hout'⟩,
    hIoo, ?_⟩, ?_⟩
  · intro x hx
    have hxi : x ∉ (𝓡∂ 2).boundary W'.carrier := hint x hx
    have hxi' : (𝓡∂ 2).IsInteriorPoint x :=
      ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x).resolve_right hxi
    have hjx : (𝓡∂ 2).IsInteriorPoint (j x) :=
      h.isInteriorPoint_of_mem_Ioo ⟨hac.trans (hIoo x hxi).1, (hIoo x hxi).2⟩
    exact (Manifold.isNondegenerateCriticalPoint_comp_iff_of_isLocalDiffeomorphAt
      (hlocal x hxi) (Eventually.of_forall fun y => h.contMDiff y) hxi' hjx).2
      (h.nondegenerate _ ((hcrit x).1 hx))
  · ext x
    exact hcrit x

/-- **Cutting a bordism with an adapted Morse function along a bicollared level set.**  Let `f`
be an adapted Morse function on `W` with values in `[a, b]` and let `β : ℝ × L → W` be a
bicollar of the level set `f = c`: for `|s| < δ` it is an injective local diffeomorphism with
`f (β (s, y)) = c + s`, which covers the set `|f - c| < δ` and whose restriction to
`[0, δ) × L` preserves orientation, where `a + δ < c` and `c + δ < b`.  Then the part `c ≤ f` of
`W` is a bordism `W'` from `L` to `N`, with the collar `(t, y) ↦ β (t, y)` near its new end, on
which `f` is an adapted Morse function with values in `[c, b]` whose critical points are the
critical points of `f` in that part, and any bordism `E` from `M` to `L` which is embedded onto
the part `f ≤ c` with the collar `(t, y) ↦ β (-t, y)` near its new end glues with `W'` to `W`. -/
theorem IsMorseOn.exists_isGluing_of_bicollar (h : IsMorseOn W f a b) {c δ : ℝ} (hδ : 0 < δ)
    (hac : a + δ < c) (hcb : c + δ < b) (β : ℝ × L.carrier → W.carrier)
    (hβ : ∀ p : ℝ × L.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ β p)
    (hβinj : Set.InjOn β {p | |p.1| < δ})
    (hβo : ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < δ →
      (BordismB.halfLine.prod L.orientation).PreservesAt W.orientation
        (fun q : EuclideanHalfSpace 1 × L.carrier => β (q.1.1 0, q.2)) p)
    (hfβ : ∀ p : ℝ × L.carrier, |p.1| < δ → f (β p) = c + p.1)
    (hcover : ∀ x, |f x - c| < δ → x ∈ β '' {p | |p.1| < δ}) :
    ∃ (W' : BordismB L N) (j₂ : W'.carrier → W.carrier),
      IsMorseOn W' (f ∘ j₂) c b ∧ criticalSet W' (f ∘ j₂) = j₂ ⁻¹' criticalSet W f ∧
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ j₂ ∧ Function.Injective j₂ ∧
      Set.range j₂ = {x | c ≤ f x} ∧
      (∀ w, w ∉ W'.inCollar '' {p | p.1.1 0 = 0} →
        IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ j₂ w ∧
          W'.orientation.PreservesAt W.orientation j₂ w) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε →
        j₂ (W'.inCollar p) = β (p.1.1 0, p.2)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
        j₂ (W'.outCollar p) = W.outCollar p) ∧
      ∀ (E : BordismB M L) (j₁ : E.carrier → W.carrier), Continuous j₁ → Function.Injective j₁ →
        Set.range j₁ = {x | f x ≤ c} →
        (∀ w, w ∉ E.outCollar '' {p | p.1.1 0 = 0} →
          IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ j₁ w ∧
            E.orientation.PreservesAt W.orientation j₁ w) →
        (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε →
          j₁ (E.outCollar p) = β (-(p.1.1 0), p.2)) →
        (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
          j₁ (E.inCollar p) = W.inCollar p) →
        IsGluing E W' W j₁ j₂ := by
  obtain ⟨ε₁, hε₁, hfin⟩ := h.inCollar
  obtain ⟨ε₂, hε₂, hfout⟩ := h.outCollar
  have hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      f (W.inCollar p) - c ≤ -δ := by
    refine ⟨min ε₁ (c - δ - a), lt_min hε₁ (by linarith), fun p hp => ?_⟩
    have h1 := hfin p (hp.trans_le (min_le_left _ _))
    have h2 := hp.trans_le (min_le_right _ _)
    linarith
  have hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      δ ≤ f (W.outCollar p) - c := by
    refine ⟨min ε₂ (b - c - δ), lt_min hε₂ (by linarith), fun p hp => ?_⟩
    have h1 := hfout p (hp.trans_le (min_le_left _ _))
    have h2 := hp.trans_le (min_le_right _ _)
    linarith
  obtain ⟨W', j₂, hj, hinj, hrange, hloc, ⟨ε₃, hε₃, hcol⟩, hocol, hglue⟩ :=
    BordismB.exists_isGluing_of_bicollar W β (fun x => f x - c) hδ
      (h.contMDiff.continuous.sub continuous_const) hβ hβinj hβo
      (fun p hp => by rw [hfβ p hp]; ring) hcover hin hout
  have hrange' : Set.range j₂ = {x | c ≤ f x} := by
    rw [hrange]
    ext x
    exact (sub_nonneg (a := f x) (b := c))
  have hge : ∀ w, c ≤ f (j₂ w) := fun w => by
    have h1 : j₂ w ∈ {x | c ≤ f x} := hrange' ▸ mem_range_self w
    exact h1
  have hlevel : ∀ w, f (j₂ w) = c → w ∈ W'.inCollar '' {p | p.1.1 0 = 0} := by
    intro w hw
    obtain ⟨⟨t, y⟩, ht, hty⟩ := hcover (j₂ w) (by rw [hw, sub_self, abs_zero]; exact hδ)
    have ht0 : t = 0 := by
      have h1 := hfβ (t, y) ht
      rw [hty, hw] at h1
      linarith
    have hz : (Manifold.halfLineMk 0).1 0 = 0 :=
      Manifold.halfLineCoord_mk_of_nonneg le_rfl
    refine ⟨(Manifold.halfLineMk 0, y), hz, hinj ?_⟩
    rw [hcol _ (by rw [hz]; exact hε₃), ← hty, ht0, hz]
  have hfcol : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε →
      f (j₂ (W'.inCollar p)) = c + p.1.1 0 := by
    refine ⟨min ε₃ δ, lt_min hε₃ hδ, fun p hp => ?_⟩
    rw [hcol p (hp.trans_le (min_le_left _ _))]
    refine hfβ (p.1.1 0, p.2) ?_
    have h0 : 0 ≤ p.1.1 0 := Manifold.halfLineCoord_nonneg p.1
    change |p.1.1 0| < δ
    rw [abs_of_nonneg h0]
    exact hp.trans_le (min_le_right _ _)
  obtain ⟨hmorse, hcrit⟩ := h.comp_of_cut (c := c) (by linarith) (by linarith) hj hinj hge hlevel
    (fun w hw => (hloc w hw).1) hfcol hocol
  refine ⟨W', j₂, hmorse, hcrit, hj, hinj, hrange', hloc, ⟨ε₃, hε₃, hcol⟩, hocol, ?_⟩
  intro E j₁ h1 h2 h3 h4 h5 h6
  refine hglue E j₁ h1 h2 ?_ h4 h5 h6
  rw [h3]
  ext x
  exact (sub_nonpos (a := f x) (b := c)).symm

/-- If a critical point of `f` is not in the image of an injective map `j`, fewer points are
sent by `j` to critical points of `f` than `f` has critical points. -/
theorem IsMorseOn.ncard_preimage_criticalSet_lt (h : IsMorseOn W f a b) {X : Type*}
    {j : X → W.carrier} (hj : Injective j) {x : W.carrier} (hx : x ∈ criticalSet W f)
    (hxr : x ∉ range j) : (j ⁻¹' criticalSet W f).ncard < (criticalSet W f).ncard := by
  have h1 : j ⁻¹' criticalSet W f = j ⁻¹' (criticalSet W f ∩ range j) := by
    rw [preimage_inter, preimage_range, inter_univ]
  rw [h1, ncard_preimage_of_injective_subset_range hj inter_subset_right]
  refine ncard_lt_ncard ⟨inter_subset_left, fun hsub => hxr (hsub hx).2⟩ h.finite_criticalSet

/-- If exactly one critical point `p` of `f` is not in the image of an injective map `j`, the
points sent by `j` to critical points of `f` are one fewer than the critical points of `f`. -/
theorem IsMorseOn.ncard_preimage_criticalSet_add_one (h : IsMorseOn W f a b) {X : Type*}
    {j : X → W.carrier} (hj : Injective j) {p : W.carrier} (hp : p ∈ criticalSet W f)
    (hpr : p ∉ range j) (hall : ∀ x ∈ criticalSet W f, x ≠ p → x ∈ range j) :
    (j ⁻¹' criticalSet W f).ncard + 1 = (criticalSet W f).ncard := by
  have h1 : j ⁻¹' criticalSet W f = j ⁻¹' (criticalSet W f \ {p}) := by
    ext x
    refine ⟨fun hx => ⟨hx, fun hxp => hpr ⟨x, hxp⟩⟩, fun hx => hx.1⟩
  have h2 : criticalSet W f \ {p} ⊆ range j := fun x hx => hall x hx.1 hx.2
  rw [h1, ncard_preimage_of_injective_subset_range hj h2]
  exact ncard_sdiff_singleton_add_one hp h.finite_criticalSet

end BordismB
