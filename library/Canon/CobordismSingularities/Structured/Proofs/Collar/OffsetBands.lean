import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetWalls

/-!
# The walls of offsets near the corners and the deepest stratum

Within a width that serves near each time and parameter the offsets commute with the moves of the
radial coordinates and the projections to the deeper strata, so their walls are translated near
the corners of the links, and seen from a point of a stratum of the link the walls of lower
codimension use only the coordinates of the link of that stratum.  Near the deepest stratum they
are constant along the rays and zero on the radial vector.

## Main definitions

* `CobordismSingularities.Collar.IsBandWidthAt σ ι h hM hr x c`: a width of the bands over `x`.

## Main results

* `CobordismSingularities.Collar.IsOffsetData.isTranslated_offsetWalls`: they are translated.
* `CobordismSingularities.Collar.IsOffsetData.nested_offsetWalls`: they are nested.
* `CobordismSingularities.Collar.IsOffsetData.const_offsetWalls`: they are constant along rays.
-/

open Set Filter Canon.Bordism
open CobordismSingularities.Excision (fold)
open CobordismSingularities.Structured.Excision (ConfigShape StratumRep IsTranslated IsLinkData
  boxComb boxFrame compWalls)
open CobordismSingularities.StrataSmoothing (radialIndex)
open HigherBord (extendZero extendZero_injective)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

/-- A combination with the only component on the radial vector. -/
theorem boxComb_eq_smul {n k : ℕ} (hk : k < n) (f : Fin n → Ambient n) {b : Fin n → ℝ}
    (hb : ∀ d : Fin n, (d : ℕ) ≠ k → b d = 0) :
    boxComb (k + 1) f b = b ⟨k, hk⟩ • f ⟨n - (k + 1), by omega⟩ := by
  rw [boxComb, Finset.sum_eq_single (⟨k, hk⟩ : Fin n)
    (fun d _ hd ↦ by rw [hb d fun e ↦ hd (Fin.ext e), zero_smul])
    fun hd ↦ absurd (Finset.mem_univ _) hd]
  simp [boxFrame]

variable {n k m M N r : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {ι : Fin (k + 1) → Point n a.len → (Fin M → ℝ) → (Fin r → ℝ)}
  {h : Fin (k + 1) → Point n a.len × (Fin r → ℝ) →
    (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ)}
  {hM : k ≤ M} {hr : k ≤ r}

variable (σ ι h hM hr) in
/-- Over `x` the offsets commute below `c` with the moves of the radial coordinates and with the
projections to the deeper strata, and so do the lifts. -/
def IsBandWidthAt (x : Point n a.len) (c : ℝ) : Prop :=
  ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ e ∈ pointLink σ j M x,
    |(linkStrataCoords hM).radial i e| < c →
      (linkStrataCoords hM).proj i.succ e ∈ pointLink σ i.succ M x ∧
      ι i.succ x ((linkStrataCoords hM).proj i.succ e) =
        (linkStrataCoords hr).proj i.succ (ι j x e) ∧
      (∀ b : ℝ, |b| < c → (linkStrataCoords hM).slide i b e ∈ pointLink σ j M x ∧
        ι j x ((linkStrataCoords hM).slide i b e) = (linkStrataCoords hr).slide i b (ι j x e) ∧
        h j (x, (linkStrataCoords hr).slide i b (ι j x e)) = h j (x, ι j x e)) ∧
      ∀ v, (linkStrataCoords hr).radial i (h j (x, ι j x e) v) = 0 ∧
        (linkStrataCoords hr).proj i.succ (h j (x, ι j x e) v) =
          h i.succ (x, (linkStrataCoords hr).proj i.succ (ι j x e)) v

/-- In a band the offsets keep the radial coordinate. -/
theorem IsBandWidthAt.radial_eq {x : Point n a.len} {c : ℝ} (hc : IsBandWidthAt σ ι h hM hr x c)
    {i : Fin k} {j : Fin (k + 1)} (hji : j ≤ i.castSucc) {e : Fin M → ℝ}
    (he : e ∈ pointLink σ j M x) (hlt : |(linkStrataCoords hM).radial i e| < c) :
    (linkStrataCoords hr).radial i (ι j x e) = (linkStrataCoords hM).radial i e := by
  obtain ⟨-, hι, -⟩ := (hc i j hji e he hlt).2.2.1 _ hlt
  have hself : (linkStrataCoords hM).slide i ((linkStrataCoords hM).radial i e) e = e := by
    simp [StrataSmoothing.StrataCoords.slide]
  rw [hself] at hι
  calc (linkStrataCoords hr).radial i (ι j x e)
      = (linkStrataCoords hr).radial i
          ((linkStrataCoords hr).slide i ((linkStrataCoords hM).radial i e) (ι j x e)) :=
        congrArg _ hι
    _ = _ := by rw [StrataSmoothing.StrataCoords.radial_slide, if_pos rfl]

namespace IsOffsetData

/-- **One width near each time and parameter.** -/
theorem exists_bandWidth (hk : k < n) (hσ : IsClassConfig σ)
    (hι : IsOffsetData σ univ ι h hM hr)
    {q₀ : (Fin n → ℝ) × Canon.TopologicalSimplex a.len} (hq : q₀ ∈ σ.family.intervals.box) :
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧
      ∀ x ∈ doubleOn σ univ, timeParam x ∈ O → IsBandWidthAt σ ι h hM hr x c := by
  obtain ⟨ε, hεc, hεpos, hbands⟩ := hι.bands
  obtain ⟨L, hL, hqL, hLbox⟩ := exists_compact_subset σ.family.intervals.isOpen_box hq
  let C : Set (Point n a.len) := ⋃ β, classDouble σ β k ∩ timeParam ⁻¹' L
  have hC : IsCompact C := isCompact_iUnion fun β ↦
    ((hσ β).isBordismFamilyOfDim_classDouble hk.le).proper L hL hLbox
  have hCsub : C ⊆ doubleOn σ univ := fun x hx ↦ by
    obtain ⟨β, hβ, -⟩ := mem_iUnion.1 hx
    exact ⟨trivial, β, hβ⟩
  obtain ⟨c, hc, hle⟩ : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ C, c ≤ ε x := by
    rcases C.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hC.exists_isMinOn h (hεc.mono hCsub)
      exact ⟨ε x₀, hεpos x₀ (hCsub hx₀), fun x hx ↦ hmin hx⟩
  refine ⟨interior L, isOpen_interior, hqL, c, hc, fun x hx hxL i j hji e he hlt ↦ ?_⟩
  have hcx : c ≤ ε x := hle x (by
    obtain ⟨-, β, hβ⟩ := hx
    exact mem_iUnion.2 ⟨β, hβ, (interior_subset hxL :)⟩)
  obtain ⟨hmem, heq, hslide, hh⟩ := (hbands i j hji x hx e he).2 (hlt.trans_le hcx)
  exact ⟨hmem, heq, fun b hb ↦ hslide b (hb.trans_le hcx), hh⟩

section Point

variable (hk : k < n) (hX : IsLinkData X) (hσ : IsClassConfig σ)
  (hι : IsOffsetData σ univ ι h hM hr) {β : Fin m} {x : Point n a.len}
  {v : Excision.ConfigValue (pointShape n k)} {u : X.Frame (Fin.last k).succ}
  (hS : (x, (v, u)) ∈ liftStrata σ β) (hc : Excision.codim v = k)

include hk hX hσ hι hS hc

/-- **The walls are translated** near the corners of the links. -/
theorem isTranslated_offsetWalls {c : ℝ} (hw : IsBandWidthAt σ ι h hM hr x c)
    (i' : Fin ((Fin.last k : Fin (k + 1)) : ℕ)) {z : StratumRep X (Fin.last k).succ}
    (hz : z.walls = offsetWalls σ ι h ((collarMove k x.1.1, x.1.2), x.2) u) :
    IsTranslated (Fin.last k) i' c z := by
  obtain ⟨hx, -, hu⟩ := point_mem hk hσ hS hc
  intro j hj e' W pt V hmem h0 s b hs hsc
  rw [hz, mem_offsetWalls_iff hk hX hσ hι hS hc] at hmem ⊢
  obtain ⟨hjk, e, U, ⟨rep, hrep, hspan⟩, he₁, hU₁, hv⟩ := hmem
  obtain rfl : e' = extendZero M e := he₁
  obtain ⟨he, hUt, hpos, hbox⟩ := wall_data hk hX hσ hι hS hc hrep hspan hU₁
  let i : Fin k := ⟨i', i'.isLt⟩
  have hji : (⟨j, hjk⟩ : Fin (k + 1)) ≤ i.castSucc := hj
  have he0 : (linkStrataCoords hM).radial i e = 0 := by
    rw [StrataSmoothing.standardCoords_radial, ← StrataSmoothing.extendZero_radialCoord hM i e]
    exact h0
  have hlt : |(linkStrataCoords hM).radial i e| < c := by
    rw [he0, abs_zero]
    exact hs.trans_lt hsc
  obtain ⟨-, -, hslide, -⟩ := hw i ⟨j, hjk⟩ hji e he hlt
  obtain ⟨hmem', hι', hh⟩ := hslide s (by rwa [abs_of_nonneg hs])
  have hr0 := hw.radial_eq hji he hlt
  rw [he0] at hr0
  simp only [StrataSmoothing.StrataCoords.slide, he0, hr0, sub_zero] at hmem' hι' hh
  set dM := (linkStrataCoords hM).dir i
  set dr := (linkStrataCoords hr).dir i
  have hd : ∀ e', DifferentiableAt ℝ (ι ⟨j, hjk⟩ x) e' :=
    fun e' ↦ ((hι.smooth ⟨j, hjk⟩).1 x hx).differentiable (by simp) e'
  -- the band of the moves
  let B : Set (Fin M → ℝ) := {y | |(linkStrataCoords hM).radial i y| < c} ∩
    {y | |(linkStrataCoords hM).radial i y + s| < c}
  have hB : IsOpen B :=
    (isOpen_lt ((linkStrataCoords hM).radial i).continuous.abs continuous_const).inter
      (isOpen_lt (((linkStrataCoords hM).radial i).continuous.add continuous_const).abs
        continuous_const)
  have heB : e ∈ B := ⟨hlt, by
    show |_ + s| < c
    rwa [he0, zero_add, abs_of_nonneg hs]⟩
  have hmove : ∀ y ∈ pointLink σ ⟨j, hjk⟩ M x ∩ B, y + s • dM ∈ pointLink σ ⟨j, hjk⟩ M x ∧
      ι ⟨j, hjk⟩ x (y + s • dM) = ι ⟨j, hjk⟩ x y + s • dr := fun y ⟨hy, hy₁, hy₂⟩ ↦ by
    obtain ⟨h₁, h₂, -⟩ := (hw i _ hji y hy hy₁).2.2.1 _ hy₂
    simp only [StrataSmoothing.StrataCoords.slide, hw.radial_eq hji hy hy₁,
      add_sub_cancel_left] at h₁ h₂
    exact ⟨h₁, h₂⟩
  have htan : tangentConeAt ℝ (pointLink σ ⟨j, hjk⟩ M x ∩ B) e =
      tangentConeAt ℝ (pointLink σ ⟨j, hjk⟩ M x) e :=
    tangentConeAt_inter_nhds (hB.mem_nhds heB)
  have hU' : U ∈ Submodule.span ℝ
      (tangentConeAt ℝ (pointLink σ ⟨j, hjk⟩ M x) (e + s • dM)) := by
    refine Submodule.span_le.2 (fun w hw' ↦ Submodule.subset_span ?_) hUt
    rw [← htan] at hw'
    have := ((hasFDerivAt_id (𝕜 := ℝ) e).add_const (s • dM)).hasFDerivWithinAt
      (s := pointLink σ ⟨j, hjk⟩ M x ∩ B) |>.mapsTo_tangent_cone hw'
    refine tangentConeAt_mono ?_ this
    rintro _ ⟨y, hy, rfl⟩
    exact (hmove y hy).1
  -- the derivative is the same along the move
  have hderiv : fderiv ℝ (ι ⟨j, hjk⟩ x) (e + s • dM) U = fderiv ℝ (ι ⟨j, hjk⟩ x) e U := by
    have := fderiv_eq_of_eventuallyEq (f := fun y ↦ ι ⟨j, hjk⟩ x (y + s • dM))
      (g := fun y ↦ ι ⟨j, hjk⟩ x y + s • dr)
      ((hd _).comp e (differentiableAt_id.add_const _)) ((hd e).add_const _)
      ((hmove e ⟨he, heB⟩).2)
      (eventuallyEq_of_mem (inter_mem_nhdsWithin _ (hB.mem_nhds heB)) fun y hy ↦ (hmove y hy).2)
      hUt
    rwa [fderiv_comp_add_right, fderiv_add_const] at this
  -- the radial direction
  set δ : ℝ := (c - s) / 2 with hδ
  have hδpos : 0 < δ := by linarith
  have hseg : ∀ y ∈ segment ℝ (e + s • dM) (e + s • dM + δ • dM),
      y ∈ pointLink σ ⟨j, hjk⟩ M x ∧ ι ⟨j, hjk⟩ x y =
        ι ⟨j, hjk⟩ x e + (linkStrataCoords hM).radial i y • dr := by
    intro y hy
    rw [segment_eq_image'] at hy
    obtain ⟨θ, ⟨hθ₀, hθ₁⟩, rfl⟩ := hy
    have hy : e + s • dM + θ • (e + s • dM + δ • dM - (e + s • dM)) = e + (s + θ * δ) • dM := by
      module
    simp only [hy]
    have hθδ : θ * δ ≤ δ := mul_le_of_le_one_left hδpos.le hθ₁
    have hpos' : 0 ≤ s + θ * δ := by positivity
    obtain ⟨h₁, h₂, -⟩ := (hw i _ hji e he hlt).2.2.1 (s + θ * δ)
      (by rw [abs_of_nonneg hpos']; linarith)
    simp only [StrataSmoothing.StrataCoords.slide, he0, hr0, sub_zero] at h₁ h₂
    refine ⟨h₁, h₂.trans ?_⟩
    rw [map_add, map_smul, he0, StrataSmoothing.StrataCoords.radial_dir, if_pos rfl, smul_eq_mul,
      mul_one, zero_add]
  have hdir : δ • dM ∈ tangentConeAt ℝ (segment ℝ (e + s • dM) (e + s • dM + δ • dM))
      (e + s • dM) := by
    simpa using mem_tangentConeAt_of_segment_subset
      (subset_refl (segment ℝ (e + s • dM) (e + s • dM + δ • dM)))
  have hdM : dM ∈ Submodule.span ℝ
      (tangentConeAt ℝ (pointLink σ ⟨j, hjk⟩ M x) (e + s • dM)) := by
    have h₁ := Submodule.smul_mem _ δ⁻¹ (Submodule.subset_span (R := ℝ)
      (tangentConeAt_mono (fun y hy ↦ (hseg y hy).1) hdir))
    rwa [smul_smul, inv_mul_cancel₀ hδpos.ne', one_smul] at h₁
  have hderdir : fderiv ℝ (ι ⟨j, hjk⟩ x) (e + s • dM) dM = dr := by
    have hs' : dM ∈ Submodule.span ℝ (tangentConeAt ℝ
        (segment ℝ (e + s • dM) (e + s • dM + δ • dM)) (e + s • dM)) := by
      have h₁ := Submodule.smul_mem _ δ⁻¹ (Submodule.subset_span (R := ℝ) hdir)
      rwa [smul_smul, inv_mul_cancel₀ hδpos.ne', one_smul] at h₁
    have := fderiv_eq_of_eventuallyEq (f := ι ⟨j, hjk⟩ x)
      (g := fun y ↦ ι ⟨j, hjk⟩ x e + (((linkStrataCoords hM).radial i).smulRight dr) y)
      (hd _) ((ContinuousLinearMap.differentiableAt _).const_add _)
      (hseg _ (left_mem_segment _ _ _)).2
      (eventuallyEq_nhdsWithin_of_eqOn fun y hy ↦ (hseg y hy).2) hs'
    rw [fderiv_const_add, ContinuousLinearMap.fderiv] at this
    rw [this]
    simp [dM, StrataSmoothing.StrataCoords.radial_dir]
  -- the moved point is one of the link
  obtain ⟨rep', hrep'⟩ := exists_link_of_nonneg hu hM hmem' fun i₁ hi₁ ↦ by
    rw [map_add, map_smul, StrataSmoothing.StrataCoords.radial_dir]
    split_ifs with hii
    · subst hii
      rw [he0]
      simpa using hs
    · simpa using hpos i₁ hi₁
  have hU₂ : ((Pi.single (radialCoord k i) b, (0 : Fin n → ℝ)) + W : Ambient n).1 =
      extendZero M (U + b • dM) := by
    rw [extendZero_add_smul_dir hM i U b, ← (hU₁ : W.1 = _)]
    rfl
  refine ⟨hjk, e + s • dM, U + b • dM, ⟨rep', hrep', ?_⟩,
    (extendZero_add_smul_dir hM i e s).symm, hU₂, ?_⟩
  · refine (mem_span_vec_iff hu (hι.links x hx) hX hrep').2 ⟨_,
      Submodule.add_mem _ hU' (Submodule.smul_mem _ b hdM), hU₂, fun d hd ↦ ?_⟩
    show (0 : Fin n → ℝ) d + W.2 d = 0
    rw [Pi.zero_apply, zero_add]
    exact hbox d hd
  · have hpt : pt = _ := congrArg Prod.fst hv
    have hV : V = _ := congrArg Prod.snd hv
    rw [hpt, hV]
    have hb : ((Pi.single (radialCoord k i) b, (0 : Fin n → ℝ)) + W : Ambient n).2 = W.2 :=
      zero_add _
    simp only [offsetValue, hι', hh, map_add, map_smul, hderiv, hderdir]
    rw [show (i' : ℕ) = (i : ℕ) from rfl, ← linkLift_smul_dir hr i s,
      ← linkLift_smul_dir hr i b]
    simp only [map_smul, Fin.val_last]
    rw [hb]
    refine Prod.ext ?_ ?_ <;> simp only <;> abel

/-- **The walls are nested.** Seen from a point of a stratum of the link the walls of lower
codimension use only the coordinates of the link of that stratum. -/
theorem nested_offsetWalls (hB : HasBandedLinks X) {i : Fin k} {e : ℕ → ℝ}
    {rep : StratumRep X (i.succ.castLE (Nat.succ_le_succ (Fin.last k).isLt.le))}
    (hrep : (e, rep) ∈ X.link (Fin.last k) u i.succ) {j : ℕ}
    {w : ((ℕ → ℝ) × Ambient n) × ((ℕ → ℝ) × (ℕ → ℝ))}
    (hw : w ∈ compWalls (offsetWalls σ ι h ((collarMove k x.1.1, x.1.2), x.2) u) e rep j) {p : ℕ}
    (hp : p ∉ range (linkCoord (k + 1) i)) : w.2.1 p = 0 ∧ w.2.2 p = 0 := by
  obtain ⟨hx, -, -⟩ := point_mem hk hσ hS hc
  obtain ⟨O, -, hO, c, hc₀, hwidth⟩ := exists_bandWidth hk hσ hι
    (((hσ β).isBordismFamilyOfDim_classDouble hk.le).mem_box x
      ((hσ β).mem_classDouble_of_mem_liftStrata hk.le hS hc).1)
  replace hwidth := hwidth x hx hO
  obtain ⟨p', u', pt₀, V₀, pt₁, V₁, hr₁, h₀, h₁, hd⟩ := hw
  obtain ⟨⟨hjj, -⟩, hzero⟩ := hB.wall u i.succ e rep hrep j _ hr₁
  rw [mem_offsetWalls_iff hk hX hσ hι hS hc] at h₀ h₁
  obtain ⟨_, e₀, U₀, ⟨_, hr₀', hs₀⟩, he₀, hU₀, hv₀⟩ := h₀
  obtain ⟨hj₁, e₁, U₁, ⟨_, hr₁', hs₁⟩, he₁, hU₁, hv₁⟩ := h₁
  obtain ⟨hm₀, ht₀, -⟩ := wall_data hk hX hσ hι hS hc hr₀' hs₀ hU₀
  obtain ⟨hm₁, ht₁, -⟩ := wall_data hk hX hσ hι hS hc hr₁' hs₁ hU₁
  replace he₀ : e = extendZero M e₀ := he₀
  replace he₁ : e + p' = extendZero M e₁ := he₁
  replace hU₀ : (boxComb (i.succ : ℕ) rep.vec w.1.2.2).1 = extendZero M U₀ := hU₀
  replace hU₁ : u' + (boxComb (i.succ : ℕ) rep.vec w.1.2.2).1 = extendZero M U₁ := hU₁
  have hji : (⟨j, hj₁⟩ : Fin (k + 1)) ≤ i.castSucc := Nat.lt_succ_iff.1 hjj
  obtain ⟨hfix₀, hfixt₀⟩ :=
    proj_eq_self_of_mem_tangent (σ := σ) (x := x) (j := i.succ) hB hM
  have hread : ∀ {y y₀ : Fin M → ℝ} {q : ℕ → ℝ}, extendZero M y = q + extendZero M y₀ →
      (linkStrataCoords hM).proj i.succ y₀ = y₀ →
      (∀ d, d ∈ stratumCoords k (i.succ : ℕ) ∨ d + (i.succ : ℕ) = k → q d = 0) →
      (linkStrataCoords hM).proj i.succ y = y₀ ∧ (linkStrataCoords hM).radial i y = 0 := by
    intro y y₀ q hy hy₀ hq
    have hoff : ∀ d ∉ stratumCoords k (i.succ : ℕ), extendZero M y₀ d = 0 := fun d hd ↦
      StrataSmoothing.extendZero_eq_zero_of_proj_eq_self hM (fun _ h ↦ h.elim) _ hy₀
        fun h' ↦ hd h'.1
    refine ⟨extendZero_injective M ?_, ?_⟩
    · rw [StrataSmoothing.extendZero_proj hM (fun _ h ↦ h.elim) _ (fun _ h ↦ h.elim), hy]
      funext d
      by_cases hd : d ∈ stratumCoords k (i.succ : ℕ)
      · rw [indicator_of_mem hd, Pi.add_apply, hq d (Or.inl hd), zero_add]
      · rw [indicator_of_notMem hd, hoff d hd]
    · rw [StrataSmoothing.standardCoords_radial,
        ← StrataSmoothing.extendZero_radialCoord hM i y, hy,
        Pi.add_apply, hq _ (Or.inr (by simp only [radialCoord, Fin.val_succ]; omega)),
        hoff _ (by simpa using Extend.radialCoord_notMem_stratumCoords i.isLt),
        zero_add]
  obtain ⟨hpe, hre⟩ := hread (y := e₁) (y₀ := e₀) (q := p')
    (by rw [← he₁, ← he₀, add_comm]) (hfix₀ e₀ hm₀) fun d hd ↦ (hzero d hd).1
  obtain ⟨hpU, hrU⟩ := hread (y := U₁) (y₀ := U₀) (q := u')
    (by rw [← hU₁, ← hU₀]) (hfixt₀ e₀ hm₀ U₀ ht₀) fun d hd ↦ (hzero d hd).2
  have hlt : |(linkStrataCoords hM).radial i e₁| < c := by rwa [hre, abs_zero]
  obtain ⟨-, hιp, -, hh⟩ := hwidth i _ hji e₁ hm₁ hlt
  rw [hpe] at hιp
  have hd' : ∀ j' e', DifferentiableAt ℝ (ι j' x) e' :=
    fun j' e' ↦ ((hι.smooth j').1 x hx).differentiable (by simp) e'
  let B : Set (Fin M → ℝ) := {y | |(linkStrataCoords hM).radial i y| < c}
  have hB' : B ∈ 𝓝 e₁ :=
    (isOpen_lt ((linkStrataCoords hM).radial i).continuous.abs continuous_const).mem_nhds hlt
  have hdp : (linkStrataCoords hr).proj i.succ (fderiv ℝ (ι ⟨j, hj₁⟩ x) e₁ U₁) =
      fderiv ℝ (ι i.succ x) e₀ U₀ := by
    have := fderiv_eq_of_eventuallyEq
      (f := (linkStrataCoords hr).proj i.succ ∘ ι ⟨j, hj₁⟩ x)
      (g := ι i.succ x ∘ (linkStrataCoords hM).proj i.succ)
      (((linkStrataCoords hr).proj i.succ).differentiableAt.comp e₁ (hd' _ _))
      ((hd' _ _).comp e₁ ((linkStrataCoords hM).proj i.succ).differentiableAt)
      (by simp [hpe, hιp])
      (eventuallyEq_of_mem (inter_mem_nhdsWithin _ hB')
        fun y hy ↦ ((hwidth i _ hji y hy.1 hy.2).2.1).symm) ht₁
    rw [fderiv_comp e₁ ((linkStrataCoords hr).proj _).differentiableAt (hd' _ _),
      fderiv_comp e₁ (hd' _ _) ((linkStrataCoords hM).proj _).differentiableAt,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv, hpe] at this
    simpa [hpU] using this
  have hdr : (linkStrataCoords hr).radial i (fderiv ℝ (ι ⟨j, hj₁⟩ x) e₁ U₁) = 0 := by
    have := fderiv_eq_of_eventuallyEq
      (f := (linkStrataCoords hr).radial i ∘ ι ⟨j, hj₁⟩ x)
      (g := (linkStrataCoords hM).radial i)
      (((linkStrataCoords hr).radial i).differentiableAt.comp e₁ (hd' _ _))
      ((linkStrataCoords hM).radial i).differentiableAt (hwidth.radial_eq hji hm₁ hlt)
      (eventuallyEq_of_mem (inter_mem_nhdsWithin _ hB')
        fun y hy ↦ hwidth.radial_eq hji hy.1 hy.2) ht₁
    rw [fderiv_comp e₁ ((linkStrataCoords hr).radial i).differentiableAt (hd' _ _),
      ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv] at this
    simpa [hrU] using this
  have hs₀' := hι.support i.succ x hx e₀ hm₀
  have hrad₀ : ∀ y : Fin r → ℝ, (linkStrataCoords hr).proj i.succ y = y →
      (linkStrataCoords hr).radial i y = 0 := fun y hy ↦ by
    rw [← hy, StrataSmoothing.StrataCoords.radial_proj]
    simp
  have hfixd : (linkStrataCoords hr).proj i.succ (fderiv ℝ (ι i.succ x) e₀ U₀) =
      fderiv ℝ (ι i.succ x) e₀ U₀ := by
    rw [← hdp, ← ContinuousLinearMap.comp_apply,
      ((linkStrataCoords hr).proj_comp le_rfl).1]
  -- the differences have neither a component in the stratum nor a radial one
  have key : ∀ D : Fin r → ℝ, (linkStrataCoords hr).proj i.succ D = 0 →
      (linkStrataCoords hr).radial i D = 0 → linkEmb (k + 1) k (extendZero r D) p = 0 := by
    intro D hD hD'
    by_cases hpk : ∃ q, linkCoord (k + 1) k q = p
    · obtain ⟨q, rfl⟩ := hpk
      rw [linkEmb_apply_linkCoord k.le_succ]
      have hq : q ∉ range (linkCoord k i) := by
        rintro ⟨q', rfl⟩
        exact hp ⟨q', (linkCoord_linkCoord i.isLt k.le_succ q').symm⟩
      rw [Extend.mem_range_linkCoord i.isLt, not_and_or, not_not, not_not] at hq
      rcases hq with hq | rfl
      · have := StrataSmoothing.extendZero_proj hr (fun _ h ↦ h.elim) i.succ
          (T := ∅) (v := D) (fun _ h ↦ h.elim)
        rw [hD] at this
        have h' := congrFun this q
        rw [indicator_of_mem (by simpa using hq)] at h'
        simpa [extendZero] using h'.symm
      · rw [StrataSmoothing.extendZero_radialCoord hr,
          ← StrataSmoothing.standardCoords_radial (T := ∅) hr (fun _ h ↦ h.elim) i D]
        exact hD'
    · exact linkEmb_eq_zero (fun q hq ↦ hpk ⟨q, hq⟩) _
  have hpt₀ : pt₀ = linkLift k r (ι i.succ x e₀) := congrArg Prod.fst hv₀
  have hV₀ : V₀ = linkLift k r (fderiv ℝ (ι i.succ x) e₀ U₀ + h i.succ (x, ι i.succ x e₀)
      (projLinear n N (boxComb (k + 1) v.2 (boxComb (i.succ : ℕ) rep.vec w.1.2.2).2))) :=
    congrArg Prod.snd hv₀
  have hpt₁ : pt₁ = linkLift k r (ι ⟨j, hj₁⟩ x e₁) := congrArg Prod.fst hv₁
  have hV₁ : V₁ = linkLift k r (fderiv ℝ (ι ⟨j, hj₁⟩ x) e₁ U₁ + h ⟨j, hj₁⟩ (x, ι ⟨j, hj₁⟩ x e₁)
      (projLinear n N
        (boxComb (k + 1) v.2 (0 + (boxComb (i.succ : ℕ) rep.vec w.1.2.2).2)))) :=
    congrArg Prod.snd hv₁
  rw [zero_add] at hV₁
  rw [hd, hpt₀, hV₀, hpt₁, hV₁]
  constructor
  · simp only
    rw [← map_sub]
    refine key _ ?_ ?_
    · rw [map_sub, ← hιp]
      exact sub_eq_zero.2 hs₀'.1.symm
    · rw [map_sub, hwidth.radial_eq hji hm₁ hlt, hre, hrad₀ _ hs₀'.1, sub_zero]
  · simp only
    rw [← map_sub]
    refine key _ ?_ ?_
    · rw [map_sub, map_add, map_add, hdp, (hh _).2, ← hιp, hfixd, (hs₀'.2 _)]
      exact sub_self _
    · rw [map_sub, map_add, map_add, hdr, (hh _).1, hrad₀ _ hfixd, hrad₀ _ (hs₀'.2 _)]
      simp

end Point

/-- The walls over a point of the deepest stratum are zero on the radial vector. -/
theorem radial_offsetWalls (hk : k < n) (hX : IsLinkData X) (hσ : IsClassConfig σ)
    (hι : IsOffsetData σ univ ι h hM hr) {β : Fin m}
    {zS : Point n a.len × (Excision.ConfigValue (pointShape n k) × X.Frame (Fin.last k).succ)}
    (hS : zS ∈ liftStrata σ β) (hc : Excision.codim zS.2.1 = k + 1) {j : ℕ} {e pt V : ℕ → ℝ}
    {b : Fin n → ℝ} (hb : ∀ d : Fin n, (d : ℕ) ≠ k → b d = 0)
    (hw : ((e, (0, b)), (pt, V)) ∈
      offsetWalls σ ι h ((collarMove k zS.1.1.1, zS.1.1.2), zS.1.2) zS.2.2 j) : V = 0 := by
  have hbox : timeParam zS.1 ∈ σ.family.intervals.box :=
    ((hσ β).isBordismFamilyOfDim_classDouble (show k + 1 ≤ n by omega)).mem_box _
      ((hσ β).mem_classDouble_of_mem_liftStrata (by omega) hS hc).1
  obtain ⟨O, -, hO, c, hc₀, hcone⟩ := (hσ β).exists_coneLift hk hbox
  obtain ⟨v, hv, hvk, hvf⟩ := hcone zS hS hc hO 0 le_rfl hc₀
  rw [Pi.single_zero, zero_add] at hv
  rw [mem_offsetWalls_iff hk hX hσ hι hv hvk] at hw
  obtain ⟨hj, e₀, U, ⟨rep, hrep, hspan⟩, -, hU, hval⟩ := hw
  obtain ⟨he, -⟩ := wall_data hk hX hσ hι hv hvk hrep hspan hU
  obtain ⟨hx, -, -⟩ := point_mem hk hσ hv hvk
  have h0 : zS.1.1.1 0 = 0 := (hσ β).apply_zero_of_codim hk hS hc
  obtain rfl : U = 0 := extendZero_injective M ((hU.symm : extendZero M U = 0).trans
    (StrataSmoothing.extendZero_zero_vector M).symm)
  have hV : V = _ := congrArg Prod.snd hval
  have hx₀ : (((Function.update zS.1.1.1 0 0, zS.1.1.2), zS.1.2) : Point n a.len) = zS.1 :=
    Prod.ext (Prod.ext (Function.update_eq_self_iff.2 h0.symm) rfl) rfl
  obtain ⟨O', -, hO', c', hc', hray⟩ := hι.ray _ hbox trivial
  obtain ⟨-, -, hkill⟩ := hray zS.1 hx hO' (by rw [h0, abs_zero]; exact hc') ⟨j, hj⟩ e₀
    (by rw [hx₀]; exact he)
  simp only [offsetValue] at hV
  rw [hV, map_zero, zero_add, boxComb_eq_smul hk _ hb, hvf, coneFrame, if_neg (lt_irrefl _),
    if_pos rfl, map_smul, map_smul, hkill (projLinear n N ((Pi.single 0 1, 0) : Ambient n)) rfl
      (fun q hq ↦ Pi.single_eq_of_ne hq _), smul_zero, map_zero]

/-- The walls are constant along the rays near the deepest stratum. -/
theorem const_offsetWalls (hk : k < n) (hX : IsLinkData X) (hσ : IsClassConfig σ)
    (hι : IsOffsetData σ univ ι h hM hr)
    {q₀ : (Fin n → ℝ) × Canon.TopologicalSimplex a.len} (hq : q₀ ∈ σ.family.intervals.box) :
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧
      ∀ β, ∀ z ∈ movedLift σ β (k + 1), timeParam z.1 ∈ O → ∀ s : ℝ, 0 ≤ s → s < c →
        offsetWalls σ ι h ((Pi.single 0 s + z.1.1.1, z.1.1.2), z.1.2) z.2.2 =
          offsetWalls σ ι h z.1 z.2.2 := by
  obtain ⟨O, hO, hqO, c, hc, hray⟩ := hι.ray q₀ hq trivial
  choose O' hO' hqO' c' hc' hcone using fun β ↦ (hσ β).exists_coneLift hk hq
  refine ⟨O ∩ ⋂ β, O' β, hO.inter (isOpen_iInter_of_finite hO'),
    ⟨hqO, mem_iInter.2 hqO'⟩, min c (Finset.univ.inf' Finset.univ_nonempty
      fun o : Option (Fin m) ↦ o.elim 1 c'), ?_, fun β z hz hzO s hs hsc ↦ ?_⟩
  · refine lt_min hc ((Finset.lt_inf'_iff _).2 fun o _ ↦ ?_)
    cases o with
    | none => exact one_pos
    | some β => exact hc' β
  · obtain ⟨zS, hS, hck, h₁, h₂⟩ := hz
    rw [h₁] at hzO ⊢
    rw [show z.2.2 = zS.2.2 from congrArg Prod.snd h₂]
    have hsc' : s < c' β := hsc.trans_le ((min_le_right _ _).trans
      (Finset.inf'_le (fun o : Option (Fin m) ↦ o.elim 1 c') (Finset.mem_univ (some β))))
    have hOβ := mem_iInter.1 hzO.2 β
    obtain ⟨v₀, hv₀, hck₀, hvf₀⟩ := hcone β zS hS hck hOβ 0 le_rfl (hc' β)
    obtain ⟨v, hv, hckv, hvf⟩ := hcone β zS hS hck hOβ s hs hsc'
    rw [Pi.single_zero, zero_add] at hv₀
    obtain ⟨hx₀, -, hu₀⟩ := point_mem hk hσ hv₀ hck₀
    obtain ⟨hx, -, hu⟩ := point_mem hk hσ hv hckv
    have h0 : zS.1.1.1 0 = 0 := (hσ β).apply_zero_of_codim hk hS hck
    set x : Point n a.len := ((Pi.single 0 s + zS.1.1.1, zS.1.1.2), zS.1.2)
    have hmoved : (((Pi.single 0 s + collarMove k zS.1.1.1, zS.1.1.2), zS.1.2) : Point n a.len) =
        ((collarMove k x.1.1, x.1.2), x.2) := by
      show _ = ((collarMove k (Pi.single 0 s + zS.1.1.1), _), _)
      rw [collarMove_add, collarMove_single_zero]
    have hupd : (((Function.update x.1.1 0 0, x.1.2), x.2) : Point n a.len) = zS.1 := by
      refine Prod.ext (Prod.ext (funext fun q ↦ ?_) rfl) rfl
      by_cases hq0 : q = 0
      · subst hq0
        simp [h0]
      · simp [x, hq0]
    have hlink : ∀ j, pointLink σ j M x = pointLink σ j M zS.1 := fun j ↦ by
      simp only [pointLink, hu, hu₀]
    have hval : ∀ j e U b, e ∈ pointLink σ j M zS.1 →
        U ∈ Submodule.span ℝ (tangentConeAt ℝ (pointLink σ j M zS.1) e) →
        offsetValue ι h j x v.2 e U b = offsetValue ι h j zS.1 v₀.2 e U b := by
      intro j e U b he hU
      have habs : |x.1.1 0| < c := by
        simpa [x, h0, abs_of_nonneg hs] using hsc.trans_le (min_le_left _ _)
      obtain ⟨hιe, hhe, -⟩ := hray x hx hzO.1 habs j e (by rw [hupd]; exact he)
      rw [hupd] at hιe hhe
      have hder : fderiv ℝ (ι j x) e U = fderiv ℝ (ι j zS.1) e U :=
        fderiv_eq_of_eventuallyEq (((hι.smooth j).1 x hx).differentiable (by simp) e)
          (((hι.smooth j).1 zS.1 hx₀).differentiable (by simp) e) hιe
          (eventuallyEq_nhdsWithin_of_eqOn fun e' he' ↦ by
            have := (hray x hx hzO.1 habs j e' (by rw [hupd]; exact he')).1
            rwa [hupd] at this) hU
      simp only [offsetValue, hvf, hvf₀, hder]
      rw [hhe, hιe]
    rw [hmoved]
    funext j
    ext w
    rw [mem_offsetWalls_iff hk hX hσ hι hv hckv, mem_offsetWalls_iff hk hX hσ hι hv₀ hck₀]
    refine exists₃_congr fun hj e U ↦ and_congr_right fun ⟨rep, hrep, hspan⟩ ↦
      and_congr_right fun _ ↦ and_congr_right fun hU ↦ ?_
    obtain ⟨he, hUt, -⟩ := wall_data hk hX hσ hι hv₀ hck₀ hrep hspan hU
    rw [hval _ e U _ he hUt]

end IsOffsetData

end CobordismSingularities.Collar
