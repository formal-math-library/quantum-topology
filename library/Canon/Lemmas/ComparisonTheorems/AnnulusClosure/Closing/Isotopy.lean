/-
Isotopies of oriented tangles of the square as isotopies of framed tangles in a box.
-/
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Closing.Boxes
import Canon.Lemmas.Homfly.Annulus.LoopTangle
import Canon.Lemmas.Tangle.DiagramChain
import Canon.Lemmas.Tangle.FramedJunction

/-!
# Isotopies over the square and in a box

## Main results

* `ComparisonTheorems.AnnulusClosure.mk_curvesOf_eq`: isotopic framed tangles in a box give isotopic
  tangles over the square.
* `ComparisonTheorems.AnnulusClosure.eventually_boxIsotopic_of_mk_eq`: isotopic tangles over the square
  come from isotopic framed tangles in a box.
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Set Homfly Filter
open scoped ContDiff

variable {M : ℝ} {m c m' c' n : ℕ}

/-- A reparametrisation of a framed tangle over the square is over the square. -/
theorem IsOverSquare.of_isReparam {X X' : FramedTangleB m c} (hX : IsOverSquare n X)
    (h : X.IsReparam X') : IsOverSquare n X' := by
  obtain ⟨σ, τ, φ, ψ, ⟨hw, hh, ha, -⟩, -, -⟩ := h
  refine ⟨hw ▸ hX.width, hh ▸ hX.height, ?_, ?_⟩
  · rw [← hX.zero, ← σ.surjective.range_comp]
    refine congrArg range (funext fun i => ?_)
    obtain ⟨-, h0, -, h⟩ := ha i
    exact (h 0 ⟨le_rfl, zero_le_one⟩).trans (by rw [h0])
  · rw [← hX.one, ← σ.surjective.range_comp]
    refine congrArg range (funext fun i => ?_)
    obtain ⟨-, -, h1, h⟩ := ha i
    exact (h 1 ⟨zero_le_one, le_rfl⟩).trans (by rw [h1])

/-- If one member of a smooth family with fixed ends is over the square, then all are. -/
theorem IsOverSquare.of_family {F : ℝ → FramedTangleB m c} (hX : IsOverSquare n (F 0))
    (hF : FramedTangleB.IsSmoothFamily F) (hE : TangleB.HasFixedEnds fun s => (F s).toTangleB)
    (u : ℝ) : IsOverSquare n (F u) := by
  refine ⟨(hF.1.1 u).trans hX.width, (hF.1.2.1 u).trans hX.height, ?_, ?_⟩
  · rw [← hX.zero]
    exact congrArg range (funext fun i => (hE u i).1)
  · rw [← hX.one]
    exact congrArg range (funext fun i => (hE u i).2)

/-- A framed tangle that is isotopic, with fixed ends, to one over the square is over the square. -/
theorem IsOverSquare.of_fixedEndIsotopic {X X' : FramedTangleB m c} (hX : IsOverSquare n X)
    (h : X.FixedEndIsotopic X') : IsOverSquare n X' := by
  obtain ⟨F, hF, hE, h0, h1⟩ := h
  exact ((hX.of_isReparam h0).of_family hF hE 1).of_isReparam h1

/-- A reparametrisation does not change the framed points. -/
theorem points_curvesOf_of_isReparam (hM : 0 < M) {X X' : FramedTangleB m c} (h : X.IsReparam X') :
    (curvesOf M X').points = (curvesOf M X).points := by
  rw [points_curvesOf hM, points_curvesOf hM, h.toTangleB.orientedCarrier_eq, h.framing_eq]

/-- **Isotopic framed tangles in a box give isotopic tangles over the square.** -/
theorem mk_curvesOf_eq (hM : 0 < M) {X X' : FramedTangleB m c} (h : X.FixedEndIsotopic X')
    (hX : IsOverSquare n X) (hX' : IsOverSquare n X') :
    Quot.mk (FramedCurves.Isotopic _)
        (⟨curvesOf M X, isSurfaceTangle_curvesOf hM.ne' hX⟩ : NTangle n) =
      Quot.mk _ ⟨curvesOf M X', isSurfaceTangle_curvesOf hM.ne' hX'⟩ := by
  obtain ⟨F, hF, hE, h0, h1⟩ := h
  have hO := (hX.of_isReparam h0).of_family hF hE
  have hs : ∀ {f : ℝ × ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun t => M⁻¹ • fromBox M (f t) :=
    fun hf => ((fromBox M).contDiff.comp hf).const_smul M⁻¹
  exact Quot.sound ⟨m, c, fun u i t => fromBox M ((F u).arc i t),
    fun u i t => M⁻¹ • fromBox M ((F u).arcFrame i t), fun u j t => fromBox M ((F u).circle j t),
    fun u j t => M⁻¹ • fromBox M ((F u).circleFrame j t),
    fun i => ⟨(fromBox M).contDiff.comp (hF.1.2.2.1 i), hs (hF.2.1 i)⟩,
    fun j => ⟨(fromBox M).contDiff.comp (hF.1.2.2.2 j), hs (hF.2.2 j)⟩,
    fun u _ => isSurfaceTangle_curvesOf hM.ne' (hO u), points_curvesOf_of_isReparam hM h0,
    (points_curvesOf_of_isReparam hM h1).symm⟩

/-! ### Framed tangles with the same framed points -/

/-- A framed tangle over the square with `n` inputs has `n` arcs. -/
theorem IsOverSquare.eq_card {X : FramedTangleB m c} (hX : IsOverSquare n X) : m = n := by
  have h1 : Function.Injective fun i => X.arc i 0 := fun i i' e =>
    (X.arc_injective i i' 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩ e).1
  have h2 : Function.Injective fun j : Fin n => ((j : ℝ) + 1, (0 : ℝ), (1 : ℝ)) := fun j j' e => by
    simpa [Fin.ext_iff] using (Prod.mk.inj e).1
  simpa using Fintype.card_congr ((Equiv.ofInjective _ h1).trans
    ((Equiv.setCongr hX.zero).trans (Equiv.ofInjective _ h2).symm))

/-- The oriented image can be read off the framed points. -/
theorem mem_orientedCarrier_iff_points (hM : 0 < M) (X : FramedTangleB m c) {p v : ℝ × ℝ × ℝ} :
    (p, v) ∈ X.orientedCarrier ↔
      ∃ f, (fromBox M p, fromBox M v, f) ∈ (curvesOf M X).points := by
  rw [points_curvesOf hM]
  constructor
  · intro h
    obtain ⟨f, hf⟩ : ∃ f, (p, f) ∈ X.framing := by
      rcases h with ⟨i, t, ht, k, -, e⟩ | ⟨j, t, k, -, e⟩ <;> obtain ⟨rfl, -⟩ := Prod.mk.inj e
      exacts [⟨_, X.mem_framing_arc i ht⟩, ⟨_, X.mem_framing_circle j t⟩]
    exact ⟨_, p, v, f, 1, 0, h, hf, one_pos, rfl⟩
  · rintro ⟨f, p', v', f', e, b, hO, -, -, h⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rwa [fromBox_injective hM.ne' h1, fromBox_injective hM.ne' (Prod.mk.inj h2).1]

/-- **Framed tangles in a box with the same framed points are isotopic.** -/
theorem fixedEndIsotopic_of_points_eq (hM : 0 < M) {X Y : FramedTangleB m c}
    (hX : IsOverSquare n X) (hY : IsOverSquare n Y)
    (h : (curvesOf M X).points = (curvesOf M Y).points) : X.FixedEndIsotopic Y := by
  have hO : X.orientedCarrier = Y.orientedCarrier := by
    ext ⟨p, v⟩
    rw [mem_orientedCarrier_iff_points hM, mem_orientedCarrier_iff_points hM, h]
  obtain ⟨Z, hZ, hXZ⟩ := X.exists_isReparam_toTangle_eq (TangleB.isReparam_of_orientedCarrier_eq
    (hX.width.trans hY.width.symm) (hX.height.trans hY.height.symm) hO)
  have hp : raysOf M Z.orientedCarrier Z.framing = raysOf M Y.orientedCarrier Y.framing := by
    rw [← points_curvesOf hM, ← points_curvesOf hM, points_curvesOf_of_isReparam hM hXZ, h]
  have key : ∀ {p v f : ℝ × ℝ × ℝ}, (p, v) ∈ Y.orientedCarrier → (p, f) ∈ Y.framing →
      ∃ f', (p, f') ∈ Z.framing ∧ ∃ l r : ℝ, 0 < l ∧ f = l • f' + r • v := by
    intro p v f hv hf
    have h1 : (fromBox M p, fromBox M v, fromBox M f) ∈ raysOf M Z.orientedCarrier Z.framing := by
      rw [hp]
      exact ⟨p, v, f, 1, 0, hv, hf, one_pos, by simp⟩
    obtain ⟨p', v', f', e, b, -, hN, he, e1⟩ := h1
    obtain ⟨e2, e3⟩ := Prod.mk.inj e1
    obtain ⟨e3, e4⟩ := Prod.mk.inj e3
    rw [← map_smul, ← map_smul, ← map_add] at e4
    rw [fromBox_injective hM.ne' e2, fromBox_injective hM.ne' e3, fromBox_injective hM.ne' e4]
    exact ⟨f', hN, e, b, he, rfl⟩
  refine hXZ.fixedEndIsotopic.trans (FramedTangleB.fixedEndIsotopic_of_eq_smul_add hZ
    (fun i t ht => ?_) fun j t => ?_)
  · have e : Z.arc i = Y.arc i := by
      show Z.toTangleB.arc i = _
      rw [hZ]
    obtain ⟨f', hN, l, r, hl, h1⟩ := key (v := deriv (Y.arc i) t)
      (by simpa using Y.toTangleB.mem_orientedCarrier_arc i ht one_pos) (Y.mem_framing_arc i ht)
    rw [← e] at hN
    rw [Z.eq_arcFrame_of_mem_framing ht hN, ← e] at h1
    exact ⟨l, r, hl, h1⟩
  · have e : Z.circle j = Y.circle j := by
      show Z.toTangleB.circle j = _
      rw [hZ]
    obtain ⟨f', hN, l, r, hl, h1⟩ := key (v := deriv (Y.circle j) t)
      (by simpa using Y.toTangleB.mem_orientedCarrier_circle j t one_pos) (Y.mem_framing_circle j t)
    rw [← e] at hN
    have h2 : f' = Z.circleFrame j t := Z.eq_circleFrame_of_mem_framing hN rfl
    rw [h2, ← e] at h1
    exact ⟨l, r, hl, h1⟩

/-- Framed tangles in boxes with the same framed points have the same numbers of components. -/
theorem eq_and_eq_of_points_eq (hM : 0 < M) {X : FramedTangleB m c} {Y : FramedTangleB m' c'}
    (hX : IsOverSquare n X) (hY : IsOverSquare n Y)
    (h : (curvesOf M X).points = (curvesOf M Y).points) : m = m' ∧ c = c' := by
  obtain rfl := hX.eq_card
  obtain rfl := hY.eq_card
  refine ⟨rfl, TangleB.eq_of_carrier_eq (T := X.toTangleB) (T' := Y.toTangleB) ?_⟩
  rw [← TangleB.image_fst_orientedCarrier, ← TangleB.image_fst_orientedCarrier]
  congr 1
  ext ⟨p, v⟩
  rw [mem_orientedCarrier_iff_points hM, mem_orientedCarrier_iff_points hM, h]

/-! ### From isotopies over the square to isotopies in a box -/

/-- The tangles `T` and `T'` over the square come from isotopic framed tangles in a box whose
heights are scaled by `M`. -/
def BoxIsotopic (M : ℝ) (T T' : NTangle n) : Prop :=
  ∃ (m c : ℕ) (X X' : FramedTangleB m c), IsOverSquare n X ∧ (curvesOf M X).points = T.1.points ∧
    (curvesOf M X').points = T'.1.points ∧ X.FixedEndIsotopic X'

/-- Isotopy of framed tangles in a box is a symmetric relation on the tangles over the square. -/
theorem BoxIsotopic.symm {T T' : NTangle n} (h : BoxIsotopic M T T') : BoxIsotopic M T' T := by
  obtain ⟨m, c, X, X', hX, h1, h2, h3⟩ := h
  exact ⟨m, c, X', X, hX.of_fixedEndIsotopic h3, h2, h1, h3.symm⟩

/-- Isotopy of framed tangles in a box is a transitive relation on the tangles over the square. -/
theorem BoxIsotopic.trans (hM : 0 < M) {T T' T'' : NTangle n} (h : BoxIsotopic M T T')
    (h' : BoxIsotopic M T' T'') : BoxIsotopic M T T'' := by
  obtain ⟨m, c, X, X', hX, h1, h2, h3⟩ := h
  obtain ⟨m', c', Y, Y', hY, h1', h2', h3'⟩ := h'
  have hX' := hX.of_fixedEndIsotopic h3
  have e := h2.trans h1'.symm
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_points_eq hM hX' hY e
  exact ⟨_, _, X, Y', hX, h1, h2', h3.trans ((fixedEndIsotopic_of_points_eq hM hX' hY e).trans h3')⟩

/-- A continuous path in a finite set is constant. -/
theorem eq_of_continuous_of_finite {E : Type*} [TopologicalSpace E] [T1Space E] {f : ℝ → E}
    (hf : Continuous f) {S : Set E} (hS : S.Finite) (h : ∀ s, f s ∈ S) (s s' : ℝ) : f s = f s' :=
  isPreconnected_univ.constant_of_mapsTo hS.isDiscrete hf.continuousOn (fun s _ => h s)
    (mem_univ s) (mem_univ s')

/-- An isotopy of tangles over the square is an isotopy in every box that is deep enough. -/
theorem eventually_boxIsotopic {T T' : NTangle n} (h : FramedCurves.Isotopic _ T T') :
    ∀ᶠ M in atTop, BoxIsotopic M T T' := by
  obtain ⟨m, k, a, af, c, cf, ha, hc, hadm, h0, h1⟩ := h
  have hcpt : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hbd : ∀ {g : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2) →
      ∀ᶠ M in atTop, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |g u t 2| < M := fun {g} hg => by
    obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hg.continuous).continuousOn
    filter_upwards [eventually_gt_atTop B] with M hM u hu t ht
    exact (hB (u, t) ⟨hu, ht⟩).trans_lt hM
  have hσ : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hσc : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  filter_upwards [eventually_gt_atTop 0,
    eventually_all.2 fun i => hbd (g := fun u => a u i) (ha i).1,
    eventually_all.2 fun j => hbd (g := fun u => c u j) (hc j).1] with M hM hA hC
  have hC' : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, |c u j t 2| < M := fun j u hu t => by
    have h2 : c u j t = c u j (Int.fract t) := by
      rw [← Int.self_sub_floor]
      simpa using (((hadm u hu).2.1 j).2.2.1.sub_int_mul_eq ⌊t⌋ (x := t)).symm
    rw [h2]
    exact hC j u hu _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  let F : ℝ → FramedTangleB m k := fun s => tangleOf hM (hadm _ (hσ s)) (fun i => hA i _ (hσ s))
    fun j => hC' j _ (hσ s)
  have hF : ∀ s, (curvesOf M (F s)).points = FramedCurves.points ⟨m, k,
      fun i => (a (Real.smoothTransition s) i, af (Real.smoothTransition s) i),
      fun j => (c (Real.smoothTransition s) j, cf (Real.smoothTransition s) j)⟩ := fun s =>
    congrArg FramedCurves.points (curvesOf_tangleOf _ _ _ _)
  refine ⟨m, k, F 0, F 1, isOverSquare_tangleOf _ _ _ _, ?_, ?_, F, ⟨⟨fun _ => rfl, fun _ => rfl,
    fun i => (toBox M).contDiff.comp ((ha i).1.comp hσc),
    fun j => (toBox M).contDiff.comp ((hc j).1.comp hσc)⟩,
    fun i => ((toBox M).contDiff.comp ((ha i).2.comp hσc)).const_smul M,
    fun j => ((toBox M).contDiff.comp ((hc j).2.comp hσc)).const_smul M⟩, fun s i => ?_,
    FramedTangleB.IsReparam.refl _, FramedTangleB.IsReparam.refl _⟩
  · rw [hF, Real.smoothTransition.zero, h0]
  · rw [hF, Real.smoothTransition.one, h1]
  · have hcont : ∀ t, Continuous fun s => a (Real.smoothTransition s) i t := fun t =>
      (ha i).1.continuous.comp (Real.smoothTransition.continuous.prodMk continuous_const)
    have hfin : ∀ Q : Fin n → ℂ, (onPlane '' range Q).Finite := fun Q => (finite_range Q).image _
    exact ⟨congrArg (toBox M) (eq_of_continuous_of_finite (hcont 0) (hfin _) (fun s =>
        (hadm _ (hσ s)).2.2.2.2.2.2.2.1 ▸ mem_range_self
          (f := fun i => a (Real.smoothTransition s) i 0) i) _ _),
      congrArg (toBox M) (eq_of_continuous_of_finite (hcont 1) (hfin _) (fun s =>
        (hadm _ (hσ s)).2.2.2.2.2.2.2.2.1 ▸ mem_range_self
          (f := fun i => a (Real.smoothTransition s) i 1) i) _ _)⟩

/-- **Isotopic tangles over the square come from isotopic framed tangles in a box.** -/
theorem eventually_boxIsotopic_of_mk_eq {T T' : NTangle n}
    (h : Quot.mk (FramedCurves.Isotopic _) T = Quot.mk _ T') :
    ∀ᶠ M in atTop, BoxIsotopic M T T' := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel T T' h => exact eventually_boxIsotopic h
  | refl T => exact eventually_boxIsotopic (AnnulusLoop.isotopic_of_points_eq T T rfl)
  | symm T T' _ ih => exact ih.mono fun M h => h.symm
  | trans T T' T'' _ _ ih ih' =>
    filter_upwards [ih, ih', eventually_gt_atTop 0] with M h h' hM
    exact h.trans hM h'

end ComparisonTheorems.AnnulusClosure
