/-
One step of pushing a raised boundary back into a polyhedron.
-/
import Canon.Other.Proofs.Lemmas.Manifold.PL.Chart
import Canon.Other.Proofs.Lemmas.Manifold.PL.Coordinates
import Canon.Other.Proofs.Lemmas.Manifold.PL.ManifoldAtlas
import Canon.Other.Proofs.Lemmas.Manifold.PL.Piece

/-!
# Lowering a raised boundary in one chart

A height is a non-negative function which vanishes off a set in the boundary of a polyhedron `X`
and is piecewise affine on the boundary.  It raises over `X` the set of the pairs `(x, t)` with
`0 ≤ t ≤ δ x`.  In one chart the height is lowered by at most the size of the chart, and the raised
set is carried to the lower one by pushing along the first coordinate.

## Main definitions and results

* `Canon.Ends.raised`, `Canon.Ends.IsHeight`: raised sets and heights.
* `Canon.Ends.collarPush`, `Canon.Ends.collarPull`: the push of the line and its inverse.
* `Canon.Ends.exists_lower`: lowering in one chart.
-/

noncomputable section

open Set Topology Function Geometry

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The points over `X` up to the height `δ`. -/
def raised (X : Set E) (δ : E → ℝ) : Set (E × ℝ) :=
  {p | p.1 ∈ X ∧ 0 ≤ p.2 ∧ p.2 ≤ δ p.1}

/-- A non-negative function vanishing off `A`, piecewise affine on the boundary of `X`. -/
structure IsHeight (n : ℕ) (X A : Set E) (δ : E → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ δ x
  eq_zero : ∀ x ∉ A, δ x = 0
  isPiecewiseAffineOn : IsPiecewiseAffineOn δ (plBoundary (n + 1) X)

/-- The raised set of a compact set is compact. -/
theorem IsHeight.isCompact_raised {n : ℕ} {X A : Set E} {δ : E → ℝ} (h : IsHeight n X A δ)
    (hX : IsCompact X) (hA : IsCompact A) (hAX : A ⊆ plBoundary (n + 1) X) :
    IsCompact (raised X δ) := by
  have hcont : ContinuousOn (fun p : E × ℝ ↦ (p.1, p.2 * δ p.1)) (A ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_fst.prodMk (continuousOn_snd.mul
      ((h.isPiecewiseAffineOn.1.mono hAX).comp continuousOn_fst fun p hp ↦ hp.1))
  rw [show raised X δ = X ×ˢ {(0 : ℝ)} ∪
    (fun p : E × ℝ ↦ (p.1, p.2 * δ p.1)) '' (A ×ˢ Icc (0 : ℝ) 1) from ?_]
  · exact (hX.prod isCompact_singleton).union
      ((hA.prod isCompact_Icc).image_of_continuousOn hcont)
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro ⟨x, t⟩ ⟨hx, h0, ht⟩
    rcases h0.eq_or_lt with rfl | hpos
    · exact .inl ⟨hx, rfl⟩
    · have hδ : 0 < δ x := hpos.trans_le ht
      have hxA : x ∈ A := by
        by_contra hxA
        exact hδ.ne' (h.eq_zero x hxA)
      refine .inr ⟨(x, t / δ x), ⟨hxA, div_nonneg h0 hδ.le, (div_le_one hδ).2 ht⟩, ?_⟩
      simp [div_mul_cancel₀ _ hδ.ne']
  · rintro ⟨x, t⟩ ⟨hx, rfl : t = 0⟩
    exact ⟨hx, le_rfl, h.nonneg x⟩
  · rintro _ ⟨⟨x, t⟩, ⟨hx, ht0, ht1⟩, rfl⟩
    exact ⟨(hAX hx).1, mul_nonneg ht0 (h.nonneg x), mul_le_of_le_one_left (h.nonneg x) ht1⟩

/-- The piecewise-linear push of the line which moves the points below zero up by `d` and fixes
those from `2 * d` on. -/
def collarPush (d s : ℝ) : ℝ :=
  max s (min (s + d) (s / 2 + d))

/-- The inverse of the push of the line. -/
def collarPull (d s : ℝ) : ℝ :=
  min s (max (s - d) (2 * (s - d)))

/-- The pull undoes the push. -/
theorem collarPull_collarPush {d : ℝ} (hd : 0 ≤ d) (s : ℝ) :
    collarPull d (collarPush d s) = s := by
  simp only [collarPush, collarPull, max_def, min_def]
  split_ifs <;> linarith

/-- The push undoes the pull. -/
theorem collarPush_collarPull {d : ℝ} (hd : 0 ≤ d) (s : ℝ) :
    collarPush d (collarPull d s) = s := by
  simp only [collarPush, collarPull, max_def, min_def]
  split_ifs <;> linarith

/-- The push of a point from `2 * d` on. -/
theorem collarPush_of_le {d s : ℝ} (h : 2 * d ≤ s) : collarPush d s = s := by
  simp only [collarPush, max_def, min_def]
  split_ifs <;> linarith

/-- The push of a point below zero. -/
theorem collarPush_of_nonpos {d s : ℝ} (hd : 0 ≤ d) (h : s ≤ 0) : collarPush d s = s + d := by
  simp only [collarPush, max_def, min_def]
  split_ifs <;> linarith

/-- A push by nothing changes nothing. -/
theorem collarPush_zero (s : ℝ) : collarPush 0 s = s :=
  max_eq_left ((min_le_left _ _).trans (add_zero s).le)

/-- The range of a push. -/
theorem collarPush_mem {d s : ℝ} (hd : 0 ≤ d) :
    collarPush d s ∈ Icc (min s 0 + d) (max s (2 * d)) := by
  simp only [collarPush, max_def, min_def, mem_Icc]
  constructor <;> split_ifs <;> linarith

/-- The range of a pull. -/
theorem collarPull_mem {d s : ℝ} (hd : 0 ≤ d) :
    collarPull d s ∈ Icc (min (s - d) 0) s := by
  simp only [collarPull, max_def, min_def, mem_Icc]
  constructor <;> split_ifs <;> linarith

section PiecewiseAffine

variable {s : Set E} {f g : E → ℝ}

/-- The sum of two real piecewise-affine functions is piecewise affine. -/
theorem isPiecewiseAffineOn_add (hf : IsPiecewiseAffineOn f s) (hg : IsPiecewiseAffineOn g s) :
    IsPiecewiseAffineOn (fun x ↦ f x + g x) s :=
  (isPiecewiseAffineOn_continuousAffineMap
    (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
      univ).comp (hf.prodMk hg) (mapsTo_univ _ _)

/-- A multiple of a real piecewise-affine function is piecewise affine. -/
theorem isPiecewiseAffineOn_const_mul (c : ℝ) (hf : IsPiecewiseAffineOn f s) :
    IsPiecewiseAffineOn (fun x ↦ c * f x) s :=
  (isPiecewiseAffineOn_continuousAffineMap
    (c • ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap univ).comp hf (mapsTo_univ _ _)

/-- The difference of two real piecewise-affine functions is piecewise affine. -/
theorem isPiecewiseAffineOn_sub (hf : IsPiecewiseAffineOn f s) (hg : IsPiecewiseAffineOn g s) :
    IsPiecewiseAffineOn (fun x ↦ f x - g x) s :=
  (isPiecewiseAffineOn_continuousAffineMap
    (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
      univ).comp (hf.prodMk hg) (mapsTo_univ _ _)

/-- A piecewise-affine map into a power of the line with one coordinate replaced by a
piecewise-affine function is piecewise affine. -/
theorem isPiecewiseAffineOn_update {ι : Type*} [Fintype ι] [DecidableEq ι] {F : E → ι → ℝ}
    (i : ι) (hF : IsPiecewiseAffineOn F s) (hg : IsPiecewiseAffineOn g s) :
    IsPiecewiseAffineOn (fun x ↦ update (F x) i (g x)) s := by
  refine isPiecewiseAffineOn_pi fun j ↦ ?_
  rcases eq_or_ne j i with rfl | hj
  · simpa using hg
  · simp only [update_of_ne hj]
    exact (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).toContinuousAffineMap univ).comp
        hF (mapsTo_univ _ _)

end PiecewiseAffine

/-- Replacing a coordinate by that of `c` brings a point nearer to `c`. -/
theorem norm_update_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] (u c : ι → ℝ) (i : ι) {a : ℝ}
    (h : a = c i) : ‖update u i a - c‖ ≤ ‖u - c‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ ?_
  rcases eq_or_ne j i with rfl | hj
  · simp [h]
  · simpa [update_of_ne hj] using norm_le_pi_norm (u - c) j

variable [FiniteDimensional ℝ E] {n : ℕ} {A : Set E} {δ : E → ℝ} {K : SimplicialComplex ℝ E}

/-- Near a boundary point a height at most `r` can be lowered to zero, the raised sets being
carried onto each other, the top onto the top and the part of the base outside a given open set
fixed. -/
theorem exists_lower (hK : K.faces.Finite) (hA : IsCompact A)
    (hAX : A ⊆ plBoundary (n + 1) K.space) {z : E} (hz : z ∈ plBoundary (n + 1) K.space)
    {N : Set E} (hN : IsOpen N) (hzN : z ∈ N) :
    ∃ r > 0, ∃ V ∈ 𝓝[K.space] z, ∀ δ, IsHeight n K.space A δ →
      ∃ δ', IsHeight n K.space A δ' ∧ (∀ x, δ' x ≤ δ x) ∧
        (∀ x ∈ V, δ x ≤ r → δ' x = 0) ∧
        ∃ k : E × ℝ → E × ℝ,
          IsPiecewiseAffineBijOn k (raised K.space δ) (raised K.space δ') ∧
          (∀ x ∈ plBoundary (n + 1) K.space, k (x, δ x) = (x, δ' x)) ∧
          ∀ x ∈ K.space \ N, k (x, 0) = (x, 0) := by
  classical
  set X := K.space
  have hX : IsCompact X :=
    hK.isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨hzX, U, f, hf₀, hzU, hz0⟩ := hz
  have hf : IsPLChartOn (n + 1) X (U ∩ N) f := hf₀.mono (hf₀.isOpen.inter hN) inter_subset_left
  have hzU' : z ∈ X ∩ (U ∩ N) := ⟨hzX, hzU, hzN⟩
  have : Nonempty E := ⟨z⟩
  obtain ⟨W, hW, hWeq⟩ := hf.exists_isOpen
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hW.mem_nhds (hWeq.subset (mem_image_of_mem f hzU')).1)
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, R = 2 * r := ⟨R / 2, half_pos hR, by ring⟩
  set c := f z
  let B : Set (Fin (n + 1) → ℝ) := {u | 0 ≤ u 0 ∧ ‖u - c‖ ≤ 2 * r}
  have hBsub : B ⊆ f '' (X ∩ (U ∩ N)) := fun u hu ↦
    hWeq.superset ⟨hball (by simpa [dist_eq_norm] using hu.2), hu.1⟩
  have hBc : IsCompact B := (isCompact_closedBall c (2 * r)).of_isClosed_subset
    ((isClosed_le continuous_const (continuous_apply 0)).inter
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
    fun u hu ↦ by simpa [dist_eq_norm] using hu.2
  set g := invFunOn f (X ∩ (U ∩ N))
  have hgPA : IsPiecewiseAffineOn g (f '' (X ∩ (U ∩ N))) := hf.isPiecewiseAffineOn_invFunOn hK
  have hgmem : ∀ u ∈ B, g u ∈ X ∩ (U ∩ N) := fun u hu ↦ invFunOn_mem (hBsub hu)
  have hfg : ∀ u ∈ B, f (g u) = u := fun u hu ↦ invFunOn_eq (hBsub hu)
  have hgf : ∀ x ∈ X ∩ (U ∩ N), g (f x) = x := fun x hx ↦ hf.injOn.leftInvOn_invFunOn hx
  set C := g '' B
  have hCc : IsCompact C := hBc.image_of_continuousOn (hgPA.1.mono hBsub)
  have hCsub : C ⊆ X ∩ (U ∩ N) := by
    rintro _ ⟨u, hu, rfl⟩
    exact hgmem u hu
  have hCiff : ∀ x ∈ X ∩ (U ∩ N), (x ∈ C ↔ ‖f x - c‖ ≤ 2 * r) := fun x hx ↦ by
    refine ⟨?_, fun h ↦ ⟨f x, ⟨hf.nonneg hx, h⟩, hgf x hx⟩⟩
    rintro ⟨u, hu, rfl⟩
    exact (hfg u hu).symm ▸ hu.2
  let V : Set E := {x | x ∈ X ∩ (U ∩ N) ∧ ‖f x - c‖ ≤ r}
  have hV : V ∈ 𝓝[X] z := by
    obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1 hf.continuousOn _
      (Metric.isOpen_ball (x := c) (ε := r))
    refine Filter.mem_of_superset (inter_mem_nhdsWithin X ((hO.inter hf.isOpen).mem_nhds
      ⟨(hOeq.subset ⟨Metric.mem_ball_self hr, hzU'⟩).1, hzU'.2⟩)) ?_
    rintro x ⟨hxX, hxO, hxU⟩
    exact ⟨⟨hxX, hxU⟩,
      by simpa [dist_eq_norm] using (hOeq.superset ⟨hxO, hxX, hxU⟩).1.le⟩
  refine ⟨r, hr, V, hV, fun δ hδ ↦ ?_⟩
  let fade : (Fin (n + 1) → ℝ) → ℝ := fun u ↦ max 0 (min r (2 * r - ‖u - c‖))
  have hfadePA : ∀ s, IsPiecewiseAffineOn fade s := by
    intro s
    obtain ⟨S, hS, hSu⟩ := exists_finite_selection_norm (n + 1)
    have hn : IsPiecewiseAffineOn (fun u : Fin (n + 1) → ℝ ↦ ‖u‖) univ :=
      isPiecewiseAffineOn_of_selection continuous_norm.continuousOn S hS fun u _ ↦ hSu u
    have hc : ∀ a : ℝ, IsPiecewiseAffineOn (fun _ : Fin (n + 1) → ℝ ↦ a) s := fun a ↦
      (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ _ a) s).congr
        fun _ _ ↦ rfl
    have hn' : IsPiecewiseAffineOn (fun u ↦ ‖u - c‖) s := (hn.comp
      (isPiecewiseAffineOn_continuousAffineMap
        (ContinuousAffineMap.id ℝ (Fin (n + 1) → ℝ) - ContinuousAffineMap.const ℝ _ c) s)
      (mapsTo_univ _ _)).congr fun u _ ↦ by simp
    exact (hc 0).max ((hc r).min (isPiecewiseAffineOn_sub (hc _) hn'))
  have hfade_nonneg : ∀ u, 0 ≤ fade u := fun u ↦ le_max_left _ _
  have hfade_le : ∀ u, fade u ≤ r := fun u ↦ max_le hr.le (min_le_left _ _)
  have hfade_zero : ∀ u, 2 * r ≤ ‖u - c‖ → fade u = 0 := fun u hu ↦
    max_eq_left ((min_le_right _ _).trans (by linarith))
  set bd := plBoundary (n + 1) X
  have hbd : ∀ x ∈ X ∩ (U ∩ N), (x ∈ bd ↔ f x 0 = 0) := fun x hx ↦ hf.mem_plBoundary_iff hx
  let d : E → ℝ := fun x ↦ if x ∈ bd ∩ C then min (δ x) (fade (f x)) else 0
  have hd_on : ∀ x ∈ bd ∩ (U ∩ N), d x = min (δ x) (fade (f x)) := fun x hx ↦ by
    by_cases hxC : x ∈ C
    · exact if_pos ⟨hx.1, hxC⟩
    · have hne : ¬ ‖f x - c‖ ≤ 2 * r := fun h ↦ hxC ((hCiff x ⟨hx.1.1, hx.2⟩).2 h)
      simp only [d, if_neg fun h : x ∈ bd ∩ C ↦ hxC h.2, hfade_zero _ (not_le.1 hne).le]
      exact (min_eq_right (hδ.nonneg x)).symm
  have hd0 : ∀ x, 0 ≤ d x := fun x ↦ by
    simp only [d]
    split_ifs
    exacts [le_min (hδ.nonneg x) (hfade_nonneg _), le_rfl]
  have hdle : ∀ x, d x ≤ δ x := fun x ↦ by
    simp only [d]
    split_ifs
    exacts [min_le_left _ _, hδ.nonneg x]
  have hdr : ∀ x, d x ≤ r := fun x ↦ by
    simp only [d]
    split_ifs
    exacts [(min_le_right _ _).trans (hfade_le _), hr.le]
  let δ' : E → ℝ := fun x ↦ δ x - d x
  have hδ' : IsHeight n X A δ' := by
    refine ⟨fun x ↦ sub_nonneg.2 (hdle x), fun x hx ↦ ?_,
      isPiecewiseAffineOn_of_locally fun x hx ↦ ?_⟩
    · have := hδ.eq_zero x hx
      simp only [δ']
      linarith [hd0 x, hdle x]
    by_cases hxC : x ∈ C
    · refine ⟨U ∩ N, hf.isOpen, (hCsub hxC).2, ?_⟩
      refine (isPiecewiseAffineOn_sub (hδ.isPiecewiseAffineOn.mono inter_subset_left)
        ((hδ.isPiecewiseAffineOn.mono inter_subset_left).min ((hfadePA univ).comp
          (hf.isPiecewiseAffineOn.mono fun y hy ↦ ⟨hy.1.1, hy.2⟩) (mapsTo_univ _ _)))).congr
        fun y hy ↦ ?_
      simp only [δ', hd_on y hy]
      rfl
    · refine ⟨Cᶜ, hCc.isClosed.isOpen_compl, hxC, ?_⟩
      refine (hδ.isPiecewiseAffineOn.mono inter_subset_left).congr fun y hy ↦ ?_
      have : d y = 0 := if_neg fun h ↦ hy.2 h.2
      simp [δ', this]
  -- the coordinates of the raised set over the box
  let base : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun u ↦ update u 0 0
  let top : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun u ↦ update u 0 (max (u 0) 0)
  have hc0 : c 0 = 0 := hz0
  let img : (E → ℝ) → Set (Fin (n + 1) → ℝ) := fun h ↦
    {u | ‖top u - c‖ ≤ 2 * r ∧ -h (g (base u)) ≤ u 0}
  have htop : ∀ u, ‖top u - c‖ ≤ 2 * r → top u ∈ B ∧ base u ∈ B := by
    intro u hu
    refine ⟨⟨by simp [top], hu⟩, by simp [base], ?_⟩
    have h := norm_update_sub_le (top u) c 0 hc0.symm
    rw [update_idem] at h
    exact h.trans hu
  have hbase_bd : ∀ u, ‖top u - c‖ ≤ 2 * r → g (base u) ∈ bd ∩ C := fun u hu ↦ by
    have hb := (htop u hu).2
    exact ⟨(hbd _ (hgmem _ hb)).2 (by simp [hfg _ hb, base]), base u, hb, rfl⟩
  let χ : E × ℝ → (Fin (n + 1) → ℝ) := fun p ↦ update (f p.1) 0 (f p.1 0 - p.2)
  let ω : (Fin (n + 1) → ℝ) → E × ℝ := fun u ↦ (g (top u), max (-u 0) 0)
  have hbij : ∀ h, IsHeight n X A h →
      BijOn χ (raised X h ∩ C ×ˢ univ) (img h) ∧ BijOn ω (img h) (raised X h ∩ C ×ˢ univ) ∧
        ∀ p ∈ raised X h ∩ C ×ˢ univ, ω (χ p) = p := by
    intro h hh
    have hχ : ∀ p ∈ raised X h ∩ C ×ˢ univ, χ p ∈ img h ∧ ω (χ p) = p := by
      rintro ⟨x, t⟩ ⟨⟨hxX, ht0, htx⟩, hxC, -⟩
      have hxU := hCsub hxC
      rcases ht0.eq_or_lt with ht | ht
      · subst ht
        have hu : χ (x, 0) = f x := by simp [χ]
        have ht : top (f x) = f x := by simp [top, max_eq_left (hf.nonneg hxU)]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [hu, ht]
          exact (hCiff x hxU).1 hxC
        · rw [hu]
          exact (neg_nonpos.2 (hh.nonneg _)).trans (hf.nonneg hxU)
        · rw [hu]
          simp [ω, ht, hgf x hxU, max_eq_right (neg_nonpos.2 (hf.nonneg hxU))]
      · have hxA : x ∈ A := by
          by_contra hxA
          exact (ht.trans_le htx).ne' (hh.eq_zero x hxA)
        have hx0 := (hbd x hxU).1 (hAX hxA)
        have ht' : top (χ (x, t)) = f x := by simp [top, χ, hx0, max_eq_right (neg_nonpos.2 ht0)]
        have hb : base (χ (x, t)) = f x := by simp [base, χ, ← hx0]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [ht']
          exact (hCiff x hxU).1 hxC
        · rw [hb, hgf x hxU]
          simpa [χ, hx0] using htx
        · simp only [ω, ht', hgf x hxU]
          simp [χ, hx0, ht0]
    have hω : ∀ u ∈ img h, ω u ∈ raised X h ∩ C ×ˢ univ ∧ χ (ω u) = u := by
      rintro u ⟨hu, hu0⟩
      have ht := (htop u hu).1
      refine ⟨⟨⟨(hgmem _ ht).1, le_max_right _ _, ?_⟩, ⟨top u, ht, rfl⟩, trivial⟩, ?_⟩
      · rcases le_total 0 (u 0) with h0 | h0
        · simpa [ω, max_eq_right (neg_nonpos.2 h0)] using hh.nonneg _
        · have : top u = base u := by simp [top, base, max_eq_right h0]
          simp only [ω, this, max_eq_left (neg_nonneg.2 h0)]
          linarith
      · simp only [χ, ω, hfg _ ht, top, update_idem, update_self]
        rcases le_total 0 (u 0) with h0 | h0 <;> simp [h0]
    refine ⟨⟨fun p hp ↦ (hχ p hp).1, fun p hp q hq he ↦ ?_,
      fun u hu ↦ ⟨ω u, (hω u hu).1, (hω u hu).2⟩⟩, ⟨fun u hu ↦ (hω u hu).1, fun u hu v hv he ↦ ?_,
      fun p hp ↦ ⟨χ p, (hχ p hp).1, (hχ p hp).2⟩⟩, fun p hp ↦ (hχ p hp).2⟩
    · rw [← (hχ p hp).2, ← (hχ q hq).2, he]
    · rw [← (hω u hu).2, ← (hω v hv).2, he]
  -- the push
  let D : (Fin (n + 1) → ℝ) → ℝ := fun u ↦ d (g (base u))
  let Ψ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun u ↦ update u 0 (collarPush (D u) (u 0))
  have hbase : ∀ (u : Fin (n + 1) → ℝ) a, base (update u 0 a) = base u := fun u a ↦ by simp [base]
  have htop_le : ∀ (u : Fin (n + 1) → ℝ) a, ‖top u - c‖ ≤ 2 * r → max a 0 ≤ 2 * r →
      ‖top (update u 0 a) - c‖ ≤ 2 * r := by
    intro u a hu ha
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j ↦ ?_
    rcases eq_or_ne j 0 with rfl | hj
    · simpa [top, hc0, abs_of_nonneg (le_max_right a 0)] using ha
    · simpa [top, update_of_ne hj] using (norm_le_pi_norm (top u - c) j).trans hu
  have hu0le : ∀ u, ‖top u - c‖ ≤ 2 * r → max (u 0) 0 ≤ 2 * r := fun u hu ↦ by
    simpa [top, hc0, abs_of_nonneg (le_max_right (u 0) 0)] using
      (norm_le_pi_norm (top u - c) 0).trans hu
  have hΨ : BijOn Ψ (img δ) (img δ') := by
    let Ψ' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun u ↦
      update u 0 (collarPull (D u) (u 0))
    have hm : MapsTo Ψ (img δ) (img δ') := by
      rintro u ⟨hu, hu0⟩
      obtain ⟨hlo, hhi⟩ := collarPush_mem (s := u 0) (hd0 (g (base u)))
      refine ⟨htop_le u _ hu (max_le (hhi.trans (max_le ?_ ?_)) (by linarith)), ?_⟩
      · exact (le_max_left _ _).trans (hu0le u hu)
      · linarith [hdr (g (base u))]
      · simp only [Ψ, hbase, update_self, δ', D]
        have : -δ (g (base u)) ≤ min (u 0) 0 := le_min hu0 (neg_nonpos.2 (hδ.nonneg _))
        linarith
    have hm' : MapsTo Ψ' (img δ') (img δ) := by
      rintro u ⟨hu, hu0⟩
      obtain ⟨hlo, hhi⟩ := collarPull_mem (s := u 0) (hd0 (g (base u)))
      refine ⟨htop_le u _ hu ((max_le_max_right 0 hhi).trans (hu0le u hu)), ?_⟩
      simp only [Ψ', hbase, update_self, D]
      refine le_trans (le_min ?_ (neg_nonpos.2 (hδ.nonneg _))) hlo
      simp only [δ'] at hu0
      linarith
    refine InvOn.bijOn (f' := Ψ') ⟨fun u _ ↦ ?_, fun u _ ↦ ?_⟩ hm hm'
    · simp [Ψ, Ψ', D, hbase, collarPull_collarPush (hd0 _)]
    · simp [Ψ, Ψ', D, hbase, collarPush_collarPull (hd0 _)]
  obtain ⟨hχbij, -, hωχ⟩ := hbij δ hδ
  obtain ⟨-, hωbij, -⟩ := hbij δ' hδ'
  have hproj : ∀ (j : Fin (n + 1)) s, IsPiecewiseAffineOn (fun u : Fin (n + 1) → ℝ ↦ u j) s :=
    fun j s ↦ isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) j).toContinuousAffineMap s
  have hconst : ∀ (a : ℝ) (s : Set (Fin (n + 1) → ℝ)), IsPiecewiseAffineOn (fun _ ↦ a) s :=
    fun a s ↦ (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ _ a) s).congr
      fun _ _ ↦ rfl
  have hid : ∀ s : Set (Fin (n + 1) → ℝ), IsPiecewiseAffineOn (fun u ↦ u) s := fun s ↦
    isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ _) s
  have hχPA : IsPiecewiseAffineOn χ (raised X δ ∩ C ×ˢ univ) := by
    have hfst : IsPiecewiseAffineOn (fun p : E × ℝ ↦ f p.1) (raised X δ ∩ C ×ˢ univ) :=
      hf.isPiecewiseAffineOn.comp (isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap _) fun p hp ↦ hCsub hp.2.1
    exact isPiecewiseAffineOn_update 0 hfst (isPiecewiseAffineOn_sub
      ((hproj 0 univ).comp hfst (mapsTo_univ _ _)) (isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap _))
  have hDPA : IsPiecewiseAffineOn D (img δ) := by
    have hd' : IsPiecewiseAffineOn d (bd ∩ C) :=
      ((hδ.isPiecewiseAffineOn.mono inter_subset_left).min ((hfadePA univ).comp
        (hf.isPiecewiseAffineOn.mono fun x hx ↦ hCsub hx.2) (mapsTo_univ _ _))).congr
        fun x hx ↦ if_pos hx
    exact hd'.comp (hgPA.comp (isPiecewiseAffineOn_update 0 (hid _) (hconst 0 _))
      fun u hu ↦ hBsub (htop u hu.1).2) fun u hu ↦ hbase_bd u hu.1
  have hΨPA : IsPiecewiseAffineOn Ψ (img δ) :=
    isPiecewiseAffineOn_update 0 (hid _) <| (hproj 0 _).max <|
      (isPiecewiseAffineOn_add (hproj 0 _) hDPA).min
        ((isPiecewiseAffineOn_add (isPiecewiseAffineOn_const_mul 2⁻¹ (hproj 0 _)) hDPA).congr
          fun u _ ↦ by ring)
  have hωPA : IsPiecewiseAffineOn ω (img δ') := by
    refine (hgPA.comp (isPiecewiseAffineOn_update 0 (hid _) ((hproj 0 _).max (hconst 0 _)))
      fun u hu ↦ hBsub (htop u hu.1).1).prodMk ?_
    exact ((isPiecewiseAffineOn_const_mul (-1) (hproj 0 _)).max (hconst 0 _)).congr
      fun u _ ↦ by simp
  have hin : IsPiecewiseAffineBijOn (ω ∘ Ψ ∘ χ) (raised X δ ∩ C ×ˢ univ)
      (raised X δ' ∩ C ×ˢ univ) :=
    ⟨hωPA.comp (hΨPA.comp hχPA hχbij.mapsTo) (hΨ.mapsTo.comp hχbij.mapsTo),
      hωbij.comp (hΨ.comp hχbij)⟩
  -- the rest of the raised set
  set O := closure (X \ C)
  have hOX : O ⊆ X := closure_minimal sdiff_subset hX.isClosed
  have hedge : ∀ x ∈ O ∩ C, ‖f x - c‖ = 2 * r := by
    rintro x ⟨hxO, hxC⟩
    have hxU := hCsub hxC
    refine le_antisymm ((hCiff x hxU).1 hxC) (not_lt.1 fun hlt ↦ ?_)
    obtain ⟨O', hO', hO'eq⟩ := continuousOn_iff'.1 hf.continuousOn _
      (Metric.isOpen_ball (x := c) (ε := 2 * r))
    have hxmem : x ∈ O' ∩ (U ∩ N) :=
      ⟨(hO'eq.subset ⟨by simpa [dist_eq_norm] using hlt, hxU⟩).1, hxU.2⟩
    obtain ⟨y, hy, hyX, hyC⟩ := mem_closure_iff.1 hxO _ (hO'.inter hf.isOpen) hxmem
    have h := (hO'eq.superset ⟨hy.1, hyX, hy.2⟩).1
    exact hyC ((hCiff y ⟨hyX, hy.2⟩).2 (by simpa [dist_eq_norm] using h.le))
  have hdO : ∀ x ∈ O, d x = 0 := by
    intro x hx
    by_cases h : x ∈ bd ∩ C
    · rw [hd_on x ⟨h.1, (hCsub h.2).2⟩, hfade_zero _ (hedge x ⟨hx, h.2⟩).ge]
      exact min_eq_right (hδ.nonneg x)
    · exact if_neg h
  have hid_eq : ∀ p ∈ raised X δ ∩ C ×ˢ univ, p.1 ∈ O → (ω ∘ Ψ ∘ χ) p = p := by
    rintro ⟨x, t⟩ hp hxO
    have hxU := hCsub hp.2.1
    have hnorm := hedge x ⟨hxO, hp.2.1⟩
    suffices h : Ψ (χ (x, t)) = χ (x, t) by
      rw [Function.comp_apply, Function.comp_apply, h]
      exact hωχ _ hp
    have hb : base (χ (x, t)) = base (f x) := hbase _ _
    simp only [Ψ, D, hb]
    rcases eq_or_ne ‖base (f x) - c‖ (2 * r) with he | he
    · have hB : base (f x) ∈ B := ⟨by simp [base], he.le⟩
      have : d (g (base (f x))) = 0 := by
        rw [hd_on _ ⟨(hbd _ (hgmem _ hB)).2 (by simp [hfg _ hB, base]), (hgmem _ hB).2⟩,
          hfg _ hB, hfade_zero _ he.ge]
        exact min_eq_right (hδ.nonneg _)
      rw [this, collarPush_zero, update_eq_self]
    · have hlt : ‖base (f x) - c‖ < 2 * r :=
        lt_of_le_of_ne ((norm_update_sub_le (f x) c 0 hc0.symm).trans hnorm.le) he
      have h0 : f x 0 = 2 * r := by
        refine le_antisymm (((le_abs_self _).trans ?_).trans hnorm.le) (not_lt.1 fun h ↦ ?_)
        · simpa [hc0] using norm_le_pi_norm (f x - c) 0
        refine (pi_norm_lt_iff (by linarith)).2 (fun j ↦ ?_) |>.ne hnorm
        rcases eq_or_ne j 0 with rfl | hj
        · simpa [hc0, abs_of_nonneg (hf.nonneg hxU)] using h
        · simpa [base, update_of_ne hj] using
            (norm_le_pi_norm (base (f x) - c) j).trans_lt hlt
      have ht : t = 0 := le_antisymm (not_lt.1 fun ht ↦ ?_) hp.1.2.1
      · rw [collarPush_of_le, update_eq_self]
        simp [χ, ht, h0, hdr]
      have hxA : x ∈ A := by
        by_contra hxA
        exact (ht.trans_le hp.1.2.2).ne' (hδ.eq_zero x hxA)
      linarith [(hbd x hxU).1 (hAX hxA)]
  have hout : BijOn id (raised X δ ∩ O ×ˢ univ) (raised X δ' ∩ O ×ˢ univ) := by
    have : raised X δ ∩ O ×ˢ univ = raised X δ' ∩ O ×ˢ univ := by
      ext ⟨x, t⟩
      simp only [mem_inter_iff, raised, mem_ofPred_eq, mem_prod, mem_univ, and_true, δ']
      constructor <;> rintro ⟨⟨h1, h2, h3⟩, h4⟩ <;> refine ⟨⟨h1, h2, ?_⟩, h4⟩ <;>
        linarith [hdO x h4]
    rw [this]
    exact bijOn_id _
  have hclT : ∀ {S : Set E}, IsClosed S → IsClosed (raised X δ ∩ S ×ˢ univ) := fun hS ↦
    (hδ.isCompact_raised hX hA hAX).isClosed.inter (hS.prod isClosed_univ)
  have hcap : raised X δ' ∩ C ×ˢ univ ∩ (raised X δ' ∩ O ×ˢ univ) ⊆
      (ω ∘ Ψ ∘ χ) '' (raised X δ ∩ C ×ˢ univ ∩ (raised X δ ∩ O ×ˢ univ)) := by
    rintro ⟨x, t⟩ ⟨⟨hp, hxC, -⟩, -, hxO, -⟩
    have hp' : (x, t) ∈ raised X δ := ⟨hp.1, hp.2.1, by
      have := hp.2.2
      simp only [δ'] at this
      linarith [hdO x hxO]⟩
    exact ⟨(x, t), ⟨⟨hp', hxC, trivial⟩, hp', hxO, trivial⟩, hid_eq _ ⟨hp', hxC, trivial⟩ hxO⟩
  obtain ⟨k, hk, hkin, hkout⟩ := hin.exists_union (hclT hCc.isClosed) (hclT isClosed_closure)
    ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ (E × ℝ)) _, hout⟩
    (fun p hp ↦ hid_eq p hp.1 hp.2.2.1) hcap
  have hsplit : ∀ h : E → ℝ,
      raised X h ∩ C ×ˢ univ ∪ raised X h ∩ O ×ˢ univ = raised X h := fun h ↦ by
    rw [← inter_union_distrib_left, inter_eq_left]
    intro p hp
    by_cases hpC : p.1 ∈ C
    · exact .inl ⟨hpC, trivial⟩
    · exact .inr ⟨subset_closure ⟨hp.1, hpC⟩, trivial⟩
  rw [hsplit, hsplit] at hk
  refine ⟨δ', hδ', fun x ↦ sub_le_self _ (hd0 x), fun x hx hxr ↦ ?_, k, hk, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · by_cases hxb : x ∈ bd
    · have : fade (f x) = r := by
        simp only [fade]
        rw [min_eq_left (by linarith [hx.2]), max_eq_right hr.le]
      simp [δ', hd_on x ⟨hxb, hx.1.2⟩, this, min_eq_left hxr]
    · exact hδ'.eq_zero x fun h ↦ hxb (hAX h)
  · have hp : (x, δ x) ∈ raised X δ := ⟨hx.1, hδ.nonneg x, le_rfl⟩
    by_cases hxC : x ∈ C
    · rw [hkin ⟨hp, hxC, trivial⟩]
      have hxU := hCsub hxC
      have hx0 := (hbd x hxU).1 hx
      have hu : χ (x, δ x) = update (f x) 0 (-δ x) := by simp [χ, hx0]
      have hD : D (χ (x, δ x)) = d x := by
        simp only [D, hu, hbase]
        rw [show base (f x) = f x by simp [base, ← hx0], hgf x hxU]
      have hΨx : Ψ (χ (x, δ x)) = update (f x) 0 (-δ' x) := by
        simp only [Ψ, hD]
        rw [hu, update_self, update_idem,
          collarPush_of_nonpos (hd0 x) (neg_nonpos.2 (hδ.nonneg x))]
        congr 1
        simp only [δ']
        ring
      have htopx : top (update (f x) 0 (-δ' x)) = f x := by
        simp only [top, update_idem, update_self, max_eq_right (neg_nonpos.2 (hδ'.nonneg x))]
        rw [← hx0, update_eq_self]
      simp [ω, hΨx, htopx, hgf x hxU, max_eq_left (hδ'.nonneg x)]
    · have hxO : x ∈ O := subset_closure ⟨hx.1, hxC⟩
      rw [hkout ⟨hp, hxO, trivial⟩]
      simp [δ', hdO x hxO]
  · have hxC : x ∉ C := fun h ↦ hx.2 (hCsub h).2.2
    rw [hkout ⟨⟨hx.1, le_rfl, hδ.nonneg x⟩, subset_closure ⟨hx.1, hxC⟩, trivial⟩]
    rfl

end Canon.Ends
