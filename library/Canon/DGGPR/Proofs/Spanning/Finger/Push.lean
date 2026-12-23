/-
The diffeomorphism of space which pushes a placed ribbon down to a scaled arch.
-/
import Canon.DGGPR.Proofs.LawsHold.SupportClosed
import Canon.DGGPR.Proofs.Spanning.Finger.Place
import Canon.Other.Proofs.Lemmas.Manifold.ArchPush

/-!
# Pushing a placed ribbon down

The windows of a placed ribbon hold a closed set covered by curves, which is the placed segment
near its middle and is absent below a positive height.  So a diffeomorphism of space with compact
support in the slab brings a part of the segment onto the arch, scaled in height into a small
`ε`, and leaves nothing else below the height `ε`.

## Main definitions

* `DGGPR.Finger.vertical φ`: the change of height by `φ`.
* `DGGPR.Finger.archScale`: the height in `[0, ε]` of a height of the arch.

## Main results

* `DGGPR.Finger.exists_heightTwist`: the change of height which undoes the scaling.
* `DGGPR.Finger.Placement.exists_fingerMove`: the push.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function Manifold

noncomputable section

universe v u

namespace DGGPR.Finger

/-- The change of height by a diffeomorphism of the line. -/
def vertical (φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3 where
  toFun p := !₂[p 0, p 1, φ (p 2)]
  invFun p := !₂[p 0, p 1, φ.symm (p 2)]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  contMDiff_toFun := (contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp
    exacts [by fun_prop, by fun_prop,
      φ.contMDiff.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff]).contMDiff
  contMDiff_invFun := (contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp
    exacts [by fun_prop, by fun_prop,
      φ.symm.contMDiff.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff]).contMDiff

theorem vertical_apply (φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (p : E3) :
    vertical φ p = !₂[p 0, p 1, φ (p 2)] :=
  rfl

theorem vertical_symm_apply (φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (p : E3) :
    (vertical φ).symm p = !₂[p 0, p 1, φ.symm (p 2)] :=
  rfl

@[simp]
theorem planePart_vertical (φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (p : E3) :
    planePart (vertical φ p) = planePart p := by
  simp [planePart_eq, vertical_apply]

/-- A change of height keeps the direction across the arch. -/
theorem fderiv_vertical_acrossDir (φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (p : E3) :
    fderiv ℝ (vertical φ) p acrossDir = acrossDir := by
  have h1 : HasDerivAt (fun s : ℝ => p + s • acrossDir) acrossDir 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const acrossDir).const_add p
  have h2 := ((vertical φ).contDiff.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) h1 (by simp)
  refine h2.unique ((((hasDerivAt_id (0 : ℝ)).smul_const acrossDir).const_add
    (vertical φ p)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_) |>.congr_deriv
      (one_smul ℝ acrossDir))
  show vertical φ (p + s • acrossDir) = vertical φ p + s • acrossDir
  ext i
  fin_cases i <;> simp [vertical_apply, acrossDir]

/-- Scaling the line by a positive factor. -/
def scaleLine (ε : ℝ) (hε : 0 < ε) : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ where
  toFun t := ε * t
  invFun t := t / ε
  left_inv _ := mul_div_cancel_left₀ _ hε.ne'
  right_inv _ := mul_div_cancel₀ _ hε.ne'
  contMDiff_toFun := (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => ε * t).contMDiff
  contMDiff_invFun := (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => t / ε).contMDiff

@[simp]
theorem scaleLine_apply (ε : ℝ) (hε : 0 < ε) (t : ℝ) : scaleLine ε hε t = ε * t :=
  rfl

/-- The height in `[0, ε]` which is scaled and raised to a height of the arch. -/
def archScale (ε : ℝ) (hε : 0 < ε) : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
  rise.symm.trans (scaleLine ε hε)

theorem archScale_apply (ε : ℝ) (hε : 0 < ε) (u : ℝ) : archScale ε hε u = ε * rise.symm u :=
  rfl

theorem archScale_zero (ε : ℝ) (hε : 0 < ε) : archScale ε hε 0 = 0 := by
  have h : rise.symm 0 = 0 := by
    conv_lhs => rw [← rise_of_le (show (0 : ℝ) ≤ 3 / 10 by norm_num), rise.symm_apply_apply]
  rw [archScale_apply, h, mul_zero]

theorem deriv_archScale_pos (ε : ℝ) (hε : 0 < ε) (u : ℝ) : 0 < deriv (archScale ε hε) u := by
  have h1 : HasDerivAt rise.symm (deriv rise.symm u) u :=
    (rise.symm.contMDiff.contDiff.differentiable (by simp) u).hasDerivAt
  have h2 : HasDerivAt rise (deriv rise (rise.symm u)) (rise.symm u) :=
    (rise.contMDiff.contDiff.differentiable (by simp) _).hasDerivAt
  have h := (h2.comp u h1).congr_of_eventuallyEq (Eventually.of_forall fun t =>
    (rise.apply_symm_apply t).symm : (id : ℝ → ℝ) =ᶠ[𝓝 u] _) |>.unique (hasDerivAt_id u)
  have hpos : 0 < deriv rise.symm u :=
    (pos_iff_pos_of_mul_pos (h.symm ▸ one_pos)).1 (deriv_rise_pos _)
  have hd : HasDerivAt (archScale ε hε) (ε * deriv rise.symm u) u := h1.const_mul ε
  rw [hd.deriv]
  exact mul_pos hε hpos

/-- The height of the scaled arch. -/
theorem archScale_arch (ε : ℝ) (hε : 0 < ε) (b : ℝ) :
    archScale ε hε (arch b 2) = ε * ((1 + b ^ 2) / 2) := by
  rw [archScale_apply, arch_apply_two, rise.symm_apply_apply]

/-- A change of height of the half line which is the identity near the end and far from it and
takes the scaled heights between `ε / 4` and `ε` back to the heights of the arch. -/
theorem exists_heightTwist {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ χ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, StrictMono χ ∧ (∀ t, 0 < deriv χ t) ∧
      (∀ t, t ≤ ε / 8 → χ t = t) ∧ (∀ t ∈ Icc (ε / 4) ε, χ t = rise (t / ε)) ∧
      ∀ t, 30 ≤ t → χ t = t := by
  obtain ⟨G₁, hm₁, hd₁, hl₁, hr₁, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := ε / 8) (b := ε / 4) (α₀ := 1) (β₀ := 0) (α₁ := 1 / ε) (β₁ := 0) (by linarith) one_pos
    (by positivity) (by field_simp; linarith)
  obtain ⟨G₂, hm₂, hd₂, hl₂, hr₂, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := 1) (b := 2 / ε) (α₀ := 1) (β₀ := 0) (α₁ := ε) (β₁ := 0)
    ((by norm_num : (1 : ℝ) < 2).trans_le ((le_div_iff₀ hε).2 (by linarith))) one_pos hε
    (by field_simp; norm_num)
  have hG : ∀ t, (G₁.trans (G₂.trans rise)) t = rise (G₂ (G₁ t)) := fun t => rfl
  refine ⟨G₁.trans (G₂.trans rise), fun a b h => strictMono_rise (hm₂ (hm₁ h)), fun t => ?_,
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have h : ∀ (f : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (s : ℝ), HasDerivAt f (deriv f s) s := fun f s =>
      (f.contMDiff.contDiff.differentiable (by simp) s).hasDerivAt
    have hd : HasDerivAt (G₁.trans (G₂.trans rise))
        (deriv rise (G₂ (G₁ t)) * (deriv G₂ (G₁ t) * deriv G₁ t)) t :=
      (h rise _).comp t ((h G₂ _).comp t (h G₁ t))
    rw [hd.deriv]
    exact mul_pos (deriv_rise_pos _) (mul_pos (hd₂ _) (hd₁ _))
  · rw [hG, hl₁ t ht, hl₂ _ (by linarith), show 1 * (1 * t + 0) + 0 = t by ring,
      rise_of_le (by linarith)]
  · have h1 : 1 / ε * t + 0 = t / ε := by ring
    rw [hG, hr₁ t ht.1, h1, hl₂ _ (by rw [div_le_one hε]; exact ht.2), one_mul, add_zero]
  · have h1 : 1 / ε * t + 0 = t / ε := by ring
    rw [hG, hr₁ t (by linarith), h1,
      hr₂ _ (div_le_div_of_nonneg_right (by linarith) hε.le),
      show ε * (t / ε) + 0 = t by rw [add_zero, mul_div_cancel₀ _ hε.ne'], rise_of_ge ht]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R S : DecoratedSurface C} {σ : Site S} {W : BordismB R.surface S.surface}
  {T : CobordismGraph (S := R) (S' := S) W}

namespace Placement

variable (P : Placement σ T)

/-- The column of a placement. -/
abbrev column : E3 → ℝ × ℝ × ℝ :=
  windowMap P.center P.width P.height

theorem isLocalDiffeomorph_column : IsLocalDiffeomorph (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ P.column :=
  Canon.isLocalDiffeomorph_of_bijective_mfderiv
    (contDiff_windowMap P.contDiff_height).contMDiff fun p => by
      obtain ⟨A, hA, -⟩ := preservesAt_windowMap (c := P.center) P.width_pos P.contDiff_height
        (P.deriv_height_neg (p 2))
      rw [show ⇑(mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) P.column p) = A from funext fun v => (hA v).symm]
      exact A.bijective

theorem injective_column : Function.Injective P.column :=
  injective_windowMap (strictAnti_of_deriv_neg P.deriv_height_neg).injective

theorem column_mem_openCube {p : E3} (hp : 0 < p 2) : P.column p ∈ openCube :=
  ⟨P.mem_openSquare (planePart p), P.height_pos _,
    P.height_zero ▸ (strictAnti_of_deriv_neg P.deriv_height_neg) hp⟩

/-- The window is off the graph below the clear height. -/
theorem outWindow_notMem {p : E3} (h0 : 0 ≤ p 2) (hp : p 2 < P.clear) :
    σ.outWindow W p ∉ T.support := fun hmem => by
  obtain ⟨m, hm, e⟩ := (P.isStraightBelow.1 _ (show halfLineCoord (halfLineMk (p 2)) < P.clear by
    rwa [halfLineCoord_mk_of_nonneg h0])).1 hmem
  exact σ.plane_ne hm _ e.symm

/-- A point of the window on the graph below `level + radius` is on a ribbon. -/
theorem exists_strand_of_outWindow_mem {p : E3} (h0 : 0 < p 2)
    (hp : p 2 < P.level + P.radius) (hmem : σ.outWindow W p ∈ T.support) :
    ∃ (h : T.nhd.Nonempty) (r : Fin T.diagram.graph.ribbons), ∃ s ∈ Icc (0 : ℝ) 1,
      T.diagram.strand r s ∈ openCube ∧ T.chart h (T.diagram.strand r s) = σ.outWindow W p := by
  rcases hmem with (hmem | ⟨y, -, hy⟩) | ⟨y, -, hy⟩
  · obtain ⟨h, x, ⟨hx, hxc⟩, e⟩ := mem_iUnion.1 hmem
    rcases hx with hx | hx
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hx
      exact ⟨h, r, s, hs, hxc, e⟩
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
      refine absurd (show σ.outWindow W p ∈ W.outCollar '' {q | halfLineCoord q.1 < P.level +
          P.radius} from ⟨_, show halfLineCoord (halfLineMk (p 2)) < _ by
            rwa [halfLineCoord_mk_of_nonneg h0.le], rfl⟩) ?_
      exact disjoint_left.1 (P.disjoint_coupon _ ((T.mem_figure_snd_iff
        (T.chart h ∘ unitSquare.domRestrict (T.diagram.plaque c),
          Arrow.mk (T.diagram.colouring.coupon c))).2
            ⟨h, _, ⟨c, rfl⟩, rfl, IsSameCoupon.refl _⟩)) ⟨⟨q, hq⟩, e⟩
  · exact absurd hy (fun h => disjoint_left.1 W.disjoint_range ⟨_, rfl⟩ ⟨_, h.symm⟩)
  · have := congrArg (fun q => halfLineCoord q.1) (W.injective_outCollar hy)
    rw [halfLineCoord_mk_of_nonneg le_rfl, halfLineCoord_mk_of_nonneg h0.le] at this
    exact absurd this h0.ne

/-- In the box the two windows meet the drawing and the graph only in the segment. -/
theorem window_mem_iff {p : E3} (h0 : |p 0| < P.radius) (h1 : |p 1| < P.radius)
    (h2 : |p 2 - P.level| < P.radius) :
    (P.column p ∈ T.diagram.support ↔ p 0 = 0 ∧ p 2 = P.level) ∧
      (σ.outWindow W p ∈ T.support ↔ p 0 = 0 ∧ p 2 = P.level) := by
  have hz : 0 < p 2 := by
    linarith [(abs_lt.1 h2).1, P.clear_pos, P.clear_lt]
  have haxis : p 0 = 0 ∧ p 2 = P.level → P.column p ∈ T.diagram.support := by
    rintro ⟨e0, e2⟩
    have hp : p = !₂[0, p 1, P.level] := by ext i; fin_cases i <;> simp [e0, e2]
    rw [hp]
    show windowMap _ _ _ _ ∈ _
    rw [← (P.strand_axis _ h1).1]
    exact T.diagram.strand_mem_support _ (Ioo_subset_Icc_self (P.base_mem _ h1))
  have hcol : P.column p ∈ T.diagram.support → p 0 = 0 ∧ p 2 = P.level := by
    rintro (hp | hp)
    · obtain ⟨r, s, hs, e⟩ := mem_iUnion.1 hp
      obtain ⟨-, e0, e2, -⟩ := P.strand_box p h0 h1 h2 r s hs e
      exact ⟨e0, e2⟩
    · obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 hp
      exact absurd e (P.plaque_ne c q hq p)
  obtain ⟨hN, hchart⟩ := P.chart_window p h0 h1 h2
  refine ⟨⟨hcol, haxis⟩, fun hmem => ?_, fun hp => ?_⟩
  · obtain ⟨h, r, s, hs, hc, e⟩ := P.exists_strand_of_outWindow_mem hz
      (by linarith [(abs_lt.1 h2).2]) hmem
    refine hcol ?_
    have e' : T.diagram.strand r s = P.column p :=
      T.injOn_chart h (T.support_subset_nhd ⟨T.diagram.strand_mem_support r hs, hc⟩) hN
        (e.trans hchart.symm)
    exact e' ▸ T.diagram.strand_mem_support r hs
  · exact Or.inl (Or.inl (mem_iUnion.2 ⟨_, _, ⟨haxis hp, P.column_mem_openCube hz⟩, hchart⟩))

/-- **The push.**  A diffeomorphism of space with compact support in the slab carries a part of
the segment onto the scaled arch, with the direction across it, and nothing else of the windows
below the height `ε`. -/
theorem exists_fingerMove :
    ∃ (ε : ℝ) (hε : 0 < ε), ε < P.clear ∧ ∃ (Φ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (K : Set E3)
      (s : ℝ → ℝ), IsCompact K ∧ K ⊆ slab ∧ (∀ p ∉ K, Φ p = p) ∧ ContDiff ℝ ∞ s ∧
      (∀ b, 0 < deriv s b) ∧
      (∀ b : ℝ, b ^ 2 ≤ 1 → |s b| < P.radius ∧
        Φ !₂[0, s b, P.level] = vertical (archScale ε hε) (arch b) ∧
        fderiv ℝ Φ !₂[0, s b, P.level] acrossDir = acrossDir) ∧
      ∀ p : E3, (0 ≤ p 2 ∧ σ.outWindow W p ∈ T.support) ∨ P.column p ∈ T.diagram.support →
        Φ p 2 ≤ ε → ∃ b : ℝ, b ^ 2 ≤ 1 ∧ p = !₂[0, s b, P.level] := by
  set η := P.radius / 2
  have hη : 0 < η := half_pos P.radius_pos
  have hη' : η < P.radius := half_lt_self P.radius_pos
  -- what the windows hold
  set X : Set E3 := {p | (0 ≤ p 2 ∧ σ.outWindow W p ∈ T.support) ∨
    P.column p ∈ T.diagram.support}
  have hX : ∀ p ∈ X, P.clear ≤ p 2 := by
    intro p hp
    by_contra! hlt
    rcases hp with ⟨h0, hp⟩ | hp | hp
    · exact P.outWindow_notMem h0 hlt hp
    · obtain ⟨r, s, hs, e⟩ := mem_iUnion.1 hp
      exact P.strand_ne_low r s hs p hlt e
    · obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 hp
      exact P.plaque_ne c q hq p e
  set Z : Set E3 := {p | p 2 ∈ Icc P.clear (P.level + η)}
  set G : Set E3 := Z ∩ (σ.outWindow W ⁻¹' T.support ∪ P.column ⁻¹' T.diagram.support)
  have hG : IsClosed G := by
    refine (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).inter
      ((T.isClosed_support.preimage (σ.continuous_outWindow W)).union (IsClosed.preimage
        (contDiff_windowMap P.contDiff_height).continuous ?_))
    exact ((isCompact_iUnion fun r => isCompact_Icc.image
      (T.diagram.strand_contDiff r).continuous).union (isCompact_iUnion fun c =>
        (isCompact_Icc.prod isCompact_Icc).image (T.diagram.plaque_contDiff c).continuous)).isClosed
  have hslab : ∀ p ∈ Z, p ∈ slab := fun p hp =>
    ⟨P.clear_pos.trans_le hp.1, hp.2.trans_lt (by linarith [P.level_add_lt, hη'])⟩
  -- the curves
  set γ : Fin T.diagram.graph.ribbons ⊕ Fin T.diagram.graph.ribbons → ℝ → E3 :=
    Sum.elim (fun r => invFunOn P.column univ ∘ T.diagram.strand r)
      (fun r => invFunOn (σ.outWindow W) slab ∘ (T.chart P.nonempty_nhd ∘ T.diagram.strand r))
  set Sγ : Fin T.diagram.graph.ribbons ⊕ Fin T.diagram.graph.ribbons → Set ℝ :=
    Sum.elim (fun r => {s | T.diagram.strand r s ∈ range P.column})
      (fun r => {s | T.diagram.strand r s ∈ T.nhd ∧
        T.chart P.nonempty_nhd (T.diagram.strand r s) ∈ σ.outWindow W '' slab})
  have hγ : ∀ i, ∀ t ∈ Sγ i, ContDiffAt ℝ 1 (γ i) t := by
    have hone : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    rintro (r | r) t ht
    · obtain ⟨p, hp⟩ := ht
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (invFunOn P.column univ)
          (T.diagram.strand r t) := hp ▸ contMDiffAt_invFunOn isOpen_univ P.injective_column.injOn
        (mem_univ p) (P.isLocalDiffeomorph_column p)
      exact (contMDiffAt_iff_contDiffAt.1 (h1.comp t
        (T.diagram.strand_contDiff r).contMDiff.contMDiffAt)).of_le hone
    · obtain ⟨hN, p, hp, e⟩ := ht
      have h1 : ContMDiffAt (𝓡∂ (2 + 1)) (𝓡 3) ∞ (invFunOn (σ.outWindow W) slab)
          (T.chart P.nonempty_nhd (T.diagram.strand r t)) := e ▸ contMDiffAt_invFunOn isOpen_slab
        ((σ.injOn_outWindow W).mono fun q hq => hq.1.le) hp
        (σ.isLocalDiffeomorphAt_and_preservesAt_outWindow W hp).1
      exact (contMDiffAt_iff_contDiffAt.1 (h1.comp t
        (((T.contMDiffOn_chart _).contMDiffAt (T.isOpen_nhd.mem_nhds hN)).comp t
          (T.diagram.strand_contDiff r).contMDiff.contMDiffAt))).of_le hone
  have hGγ : G ⊆ ⋃ i, γ i '' Sγ i := by
    rintro p ⟨hZ, hp | hp | hp⟩
    · obtain ⟨h, r, s, hs, hc, e⟩ := P.exists_strand_of_outWindow_mem (hslab p hZ).1
        (by linarith [hZ.2, hη']) hp
      refine mem_iUnion.2 ⟨Sum.inr r, s, ⟨T.support_subset_nhd
        ⟨T.diagram.strand_mem_support r hs, hc⟩, p, hslab p hZ, e.symm⟩, ?_⟩
      show invFunOn (σ.outWindow W) slab (T.chart _ (T.diagram.strand r s)) = p
      rw [e]
      exact ((σ.injOn_outWindow W).mono fun q (hq : q ∈ slab) => hq.1.le)
        (invFunOn_mem ⟨p, hslab p hZ, rfl⟩) (hslab p hZ) (invFunOn_eq ⟨p, hslab p hZ, rfl⟩)
    · obtain ⟨r, s, hs, e⟩ := mem_iUnion.1 hp
      refine mem_iUnion.2 ⟨Sum.inl r, s, ⟨p, e.symm⟩, ?_⟩
      show invFunOn P.column univ (T.diagram.strand r s) = p
      rw [e]
      exact P.injective_column (invFunOn_eq ⟨p, mem_univ p, rfl⟩)
    · obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 hp
      exact absurd e (P.plaque_ne c q hq p)
  have hbox : ∀ p : E3, |p 0| < η → |p 1| < η → |p 2 - P.level| < η →
      (p ∈ G ↔ p 0 = 0 ∧ p 2 = P.level) := by
    intro p h0 h1 h2
    obtain ⟨hC, hW⟩ := P.window_mem_iff (p := p) (h0.trans (half_lt_self P.radius_pos))
      (h1.trans (half_lt_self P.radius_pos)) (h2.trans (half_lt_self P.radius_pos))
    constructor
    · rintro ⟨-, hp | hp⟩
      exacts [hW.1 hp, hC.1 hp]
    · intro hp
      refine ⟨⟨?_, ?_⟩, Or.inr (hC.2 hp)⟩ <;>
        linarith [hp.2, P.clear_lt, P.radius_pos, hη']
  obtain ⟨ε₀, hε₀, hpush⟩ := Canon.Arch.exists_fingerDiffeomorph hG hγ hGγ P.clear_pos
    (show P.clear < P.level by linarith [P.clear_lt, P.radius_pos]) hη
    (fun p hp _ => hp.1.1) hbox
  set ε := min ε₀ P.clear / 2
  have hε : 0 < ε := half_pos (lt_min hε₀ P.clear_pos)
  have hεlt : ε < ε₀ ∧ ε < P.clear :=
    lt_min_iff.1 (half_lt_self (lt_min hε₀ P.clear_pos))
  obtain ⟨Φ₀, K₀, s, hK₀, hK₀s, hΦ₀, -, hs, hs', hseg, himg⟩ := hpush ε ⟨hε, hεlt.1⟩
  -- the straightening in the scale of `ε`
  set Sε := vertical (scaleLine ε hε)
  set Pε := (Sε.symm.trans straighten).trans Sε
  obtain ⟨Ks, hKs, hKsh, hKsfix⟩ := exists_support_straighten
  have hPfix : ∀ p ∉ Sε '' Ks, Pε p = p := fun p hp => by
    have hn : Sε.symm p ∉ Ks := fun h => hp ⟨_, h, Sε.apply_symm_apply p⟩
    show Sε (straighten (Sε.symm p)) = p
    rw [hKsfix _ hn, Sε.apply_symm_apply]
  have hP2 : ∀ p, Pε p 2 = p 2 := fun p => by
    show Sε (straighten (Sε.symm p)) 2 = p 2
    simp [Sε, vertical_apply, straighten_apply_two, vertical_symm_apply,
      show (scaleLine ε hε).symm (p 2) = p 2 / ε from rfl, mul_div_cancel₀ _ hε.ne']
  have hround : ∀ b : ℝ, (!₂[0, b, ε * (1 - Canon.Arch.height b)] : E3) = Sε (roundArch b) :=
    fun b => by ext i; fin_cases i <;> simp [Sε, vertical_apply, roundArch]
  have hHε : ∀ b, vertical (archScale ε hε) (arch b) = Sε (straighten (roundArch b)) := fun b => by
    ext i
    fin_cases i <;> simp [Sε, vertical_apply, arch, shape, archScale_apply]
  refine ⟨ε, hε, hεlt.2, Φ₀.trans Pε, K₀ ∪ Sε '' Ks, s, hK₀.union (hKs.image Sε.continuous), ?_,
    fun p hp => ?_, hs, hs', fun b hb => ?_, fun p hp hle => ?_⟩
  · rintro p (hp | ⟨q, hq, rfl⟩)
    · exact ⟨(hK₀s p hp).1, (hK₀s p hp).2.trans (by linarith [P.level_add_lt, hη'])⟩
    · obtain ⟨h1, h2⟩ := hKsh q hq
      have h3 : ε * q 2 < 1 := by nlinarith [P.level_add_lt, P.clear_lt, P.radius_pos]
      simpa [slab, Sε, vertical_apply] using
        (⟨by positivity, h3⟩ : 0 < ε * q 2 ∧ ε * q 2 < 1)
  · simp only [mem_union, not_or] at hp
    show Pε (Φ₀ p) = p
    rw [hΦ₀ p hp.1, hPfix p hp.2]
  · have hb' : b ∈ Icc (-1 : ℝ) 1 := abs_le.1 ((sq_le_one_iff_abs_le_one b).1 hb)
    obtain ⟨h1, h2, h3⟩ := hseg b hb'
    refine ⟨h1.trans (half_lt_self P.radius_pos), ?_, ?_⟩
    · show Sε (straighten (Sε.symm (Φ₀ _))) = _
      rw [h2, hround, Sε.symm_apply_apply, hHε]
    · have hd : ∀ (f : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (x : E3), DifferentiableAt ℝ f x := fun f x =>
        f.contDiff.differentiable (by simp) x
      rw [Diffeomorph.coe_trans, fderiv_comp _ (hd _ _) (hd _ _), ContinuousLinearMap.comp_apply,
        show fderiv ℝ Φ₀ !₂[0, s b, P.level] acrossDir = acrossDir from h3, h2, hround,
        show (⇑Pε : E3 → E3) = Sε ∘ (straighten ∘ Sε.symm) from rfl,
        fderiv_comp _ (hd _ _) ((hd _ _).comp _ (hd _ _)), fderiv_comp _ (hd _ _) (hd _ _)]
      simp only [ContinuousLinearMap.comp_apply]
      have e1 : fderiv ℝ Sε.symm (Sε (roundArch b)) acrossDir = acrossDir :=
        fderiv_vertical_acrossDir (scaleLine ε hε).symm _
      rw [e1, Sε.symm_apply_apply]
      rw [show fderiv ℝ straighten (roundArch b) acrossDir = acrossDir from
        fderiv_straighten_single (by simp [roundArch])]
      exact fderiv_vertical_acrossDir _ _
  · have hge := hX p hp
    have hle' : Φ₀ p 2 ≤ ε := (hP2 (Φ₀ p)).symm.trans_le hle
    have hK : p ∈ K₀ := by
      by_contra hK
      rw [hΦ₀ p hK] at hle'
      linarith
    have hZ : p ∈ Z := ⟨hge, (hK₀s p hK).2.le⟩
    have hpG : p ∈ G := ⟨hZ, hp.imp (fun h => h.2) id⟩
    obtain ⟨h0, h1, h2⟩ := himg.subset ⟨mem_image_of_mem Φ₀ hpG, hle'⟩
    refine ⟨Φ₀ p 1, (sq_le_one_iff_abs_le_one _).2 h1, Φ₀.injective ?_⟩
    show Φ₀ p = Φ₀ !₂[0, s (Φ₀ p 1), P.level]
    rw [(hseg _ (abs_le.1 h1)).2.1]
    ext i
    fin_cases i <;> simp [h0, h2]

end Placement

end DGGPR.Finger

end
