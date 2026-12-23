/-
The reading of the vectors along a face at a rim, and the height across it.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.RimMove

/-!
# Along and across a face at a rim

In the chart at a rim a point of the face over the rim has first coordinate zero, and the other
two are the shifted weights of the point.  So the two straight readings send a vector along the
face to these weights.  Near the origin the height over the plane changes across the first
coordinate as little as is wanted against its change along it.

## Main results

* `FurtherProofs.Orbifold.exists_shearRimReading`: the reading along and across the face.
* `FurtherProofs.Orbifold.eventually_height_across`: the height across.
-/

open Set Filter Function Topology DefectTQFT
open DefectTQFT.TetraSystem (faceDiffeo faceWeights inward)
open FieldTheoryResults.Orbifold
open scoped Manifold ContDiff
open Canon.StandardSurface (lift)
open Canon.RegularFunction (incl)

noncomputable section

namespace FurtherProofs.Orbifold

variable {g : ℕ}

/-- The height over the plane in coordinates at a rim. -/
def rimHeight (g : ℕ) (Δ : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : ℝ :=
  incl (lift g (decide (0 ≤ z.1)) (Δ (z.1 ^ 2, z.2))) 2

/-- **The height changes little across.**  If near the origin every curve that moves at most `C`
times as fast across as along raises the height, for every `C`, then near the origin it also
raises it more than `4 * (κ + 1)` times as fast as the height changes across. -/
theorem eventually_height_across {Δ : ℝ × ℝ → ℝ × ℝ}
    (hc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (rimPlace (g := g) Δ) 0)
    (hroot : ∀ C : ℝ, ∀ᶠ z : ℝ × ℝ in 𝓝 0, ∀ (γ : ℝ → ℝ × ℝ) (s d v : ℝ), γ s = z → 0 < d →
      |v| ≤ C * d → HasDerivAt γ (d, v) s → ∃ h > 0, HasDerivAt (fun s =>
        incl (lift g (decide (0 ≤ (γ s).1)) (Δ ((γ s).1 ^ 2, (γ s).2))) 2) h s)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 0, ∀ (γ : ℝ → ℝ × ℝ) (s d v : ℝ), γ s = z → 0 < d →
      |v| ≤ κ * d → HasDerivAt γ (d, v) s → ∃ h > 0, HasDerivAt (rimHeight g Δ ∘ γ) h s ∧
        ∃ h₂, HasDerivAt (fun u => rimHeight g Δ (z.1, z.2 + u)) h₂ 0 ∧
          4 * (κ + 1) * |h₂| * d ≤ h := by
  have hdiff : ∀ᶠ z : ℝ × ℝ in 𝓝 0, DifferentiableAt ℝ (rimHeight g Δ) z := by
    obtain ⟨Φ, h0, hΦ⟩ := hc
    have hι : ContDiff ℝ ∞ fun z : ℝ × ℝ => ((z.1, z.2, 0) : ℝ × ℝ × ℝ) := by fun_prop
    filter_upwards [(hι.continuous.tendsto' 0 0 rfl).eventually (Φ.open_source.mem_nhds h0)]
      with z hz
    have hsm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (rimPlace (g := g) Δ) (z.1, z.2, 0) :=
      (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hz)).congr_of_eventuallyEq
        (hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hz))
    have hF := (Canon.RegularFunction.contMDiff_incl.contMDiffAt.comp _
      (contMDiff_snd.contMDiffAt.comp _
        ((BordismB.cylinderDiffeomorph (atomSurface g).surface).contMDiff.contMDiffAt.comp _
          hsm))).comp z hι.contMDiff.contMDiffAt
    have hF' := contMDiffAt_iff_contDiffAt.1 hF
    have hp : DifferentiableAt ℝ (fun z : ℝ × ℝ => incl
        (BordismB.cylinderDiffeomorph (atomSurface g).surface
          (rimPlace Δ (z.1, z.2, 0))).2 2) z :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt).comp z
        (hF'.differentiableAt (by simp))
    refine hp.congr_of_eventuallyEq (.of_forall fun y => ?_)
    simp only [rimHeight, rimPlace]
    rw [SurfacePattern.cylinderDiffeomorph_level]
  filter_upwards [hdiff, hroot (5 * κ + 5)] with z hz hC γ s d v hγ hd hv hder
  set F := fderiv ℝ (rimHeight g Δ) z
  have hsign : ∀ σ : ℝ, |σ| ≤ 5 * κ + 5 → 0 < F (1, σ) := fun σ hσ => by
    have hl : HasDerivAt (fun u : ℝ => z + u • ((1, σ) : ℝ × ℝ)) (1, σ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((1, σ) : ℝ × ℝ)).const_add z
    obtain ⟨h, hh, hroot'⟩ := hC _ 0 1 σ (by simp) one_pos (by simpa using hσ) hl
    have := hz.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    exact (this.unique hroot').symm ▸ hh
  have hsplit : ∀ p q : ℝ, F (p, q) = p * F (1, 0) + q * F (0, 1) := fun p q => by
    rw [show ((p, q) : ℝ × ℝ) = p • (1, 0) + q • (0, 1) by ext <;> simp, map_add, map_smul,
      map_smul, smul_eq_mul, smul_eq_mul]
  have hbig : (5 * κ + 5) * |F (0, 1)| < F (1, 0) := by
    have h₁ := hsign (5 * κ + 5) (abs_of_pos (by linarith)).le
    have h₂ := hsign (-(5 * κ + 5)) (by rw [abs_neg, abs_of_pos (by linarith)])
    rw [hsplit] at h₁ h₂
    rcases abs_cases (F (0, 1)) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> nlinarith
  have hb := abs_nonneg (F (0, 1))
  have h1 : |v * F (0, 1)| ≤ d * (κ * |F (0, 1)|) := by
    rw [abs_mul, ← mul_assoc, mul_comm d]
    exact mul_le_mul_of_nonneg_right hv hb
  have h2 : d * ((4 * κ + 4) * |F (0, 1)|) < F (d, v) := by
    rw [hsplit d v]
    nlinarith [neg_abs_le (v * F (0, 1)), mul_lt_mul_of_pos_left hbig hd, mul_nonneg hd.le hb]
  refine ⟨F (d, v), (mul_nonneg hd.le (by positivity)).trans_lt h2,
    hz.hasFDerivAt.comp_hasDerivAt_of_eq s hder hγ.symm, F (0, 1), ?_, ?_⟩
  · have hl : HasDerivAt (fun u : ℝ => ((z.1, z.2 + u) : ℝ × ℝ)) (0, 1) 0 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).const_add z.2)
    exact hz.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  · linarith

variable {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h : 1 + g ≤ g + 2}
  {K : ℝ × ℝ × ℝ → ℂ}
variable (hδ : IsRegionPattern g δ) (hK : IsRegionChart h δ K) {N : ℕ}
  (hN : ∀ x q, δ x q = referenceTriangle g N x q) {x : RegionIndex g} {l : Fin 3}
  (hx : regionAcross x l = none) (hl : l ≠ poleIdx (regionAbove x))
  {T : TetraSystem (BordismB.cylinder (atomSurface g).surface).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier)}
  {a b : Fin T.card × Fin 4} {after c : Bool}
  (ha : a.2 = liftPosition (poleIdx (regionAbove x)) l) (hb : b.2 = a.2)
  (haT : ∀ᶠ y in 𝓝 (stdSimplex.map a.2.succAbove stdSimplex.barycenter), T.cell a.1 y =
    (doublePattern hδ hK).layerPoint after (doubleIndex g (x, c), poleIdx (regionAbove x)) y)
  (hbT : ∀ᶠ y in 𝓝 (stdSimplex.map a.2.succAbove stdSimplex.barycenter), T.cell b.1 y =
    (doublePattern hδ hK).layerPoint after (doubleIndex g (x, !c), poleIdx (regionAbove x)) y)
include hN hx hl ha hb haT hbT

/-- **The two tetrahedra at a rim in the chart there, along and across the face.**  The reading
of `exists_rimReading`; moreover it sends a vector along the face to the shifted weights at the
third corner and at the fresh one, and these are its values across the face on either side. -/
theorem exists_shearRimReading :
    ∃ (Δ : ℝ × ℝ → ℝ × ℝ) (φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (A B : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ)
      (m : ℝ × ℝ × ℝ →L[ℝ] ℝ),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (rimPlace (g := g) Δ) 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), planeProfile g (Δ (0, s)) = 0) ∧
      m (0, 0, if c then -1 else 1) = 1 ∧ (∀ w, 0 < m w → 0 < (A w).1) ∧
      (∀ w, m w < 0 → (B w).1 < 0) ∧
      (∀ w, m w = 0 → A w = B w) ∧ Tendsto φ (𝓝 0) (𝓝 0) ∧
      (∀ᶠ w in 𝓝 0, 0 ≤ m w → ((φ w).1 * |(φ w).1|, (φ w).2) = A w) ∧
      (∀ᶠ w in 𝓝 0, m w ≤ 0 → ((φ w).1 * |(φ w).1|, (φ w).2) = B w) ∧
      T.sew a b =ᶠ[𝓝 0] rimPlace (g := g) Δ ∘ φ ∧
      (∀ C : ℝ, ∀ᶠ z : ℝ × ℝ in 𝓝 0, ∀ (γ : ℝ → ℝ × ℝ) (s d v : ℝ), γ s = z → 0 < d →
        |v| ≤ C * d → HasDerivAt γ (d, v) s → ∃ h > 0, HasDerivAt (fun s =>
          incl (lift g (decide (0 ≤ (γ s).1)) (Δ ((γ s).1 ^ 2, (γ s).2))) 2) h s) ∧
      (∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 0, ∃ q : stdSimplex ℝ (Fin 3),
        Δ (z.1 ^ 2, z.2.1) = referenceTriangle g N x q ∧ q l = z.1 ^ 2 ∧
          ∀ i, i ≠ l → i ≠ poleIdx (regionAbove x) → q i = 1 / 3 + z.2.1) ∧
      (∀ w : ℝ × ℝ × ℝ, w.2.2 = 0 → m w = 0 ∧ (A w).1 = 0 ∧ ∀ i, i ≠ l →
        i ≠ poleIdx (regionAbove x) →
          (A w).2.1 = DualModel.bary (faceDiffeo a.2 w)
              (liftPosition (poleIdx (regionAbove x)) i) - 1 / 3 ∧
            (A w).2.2 = 1 / 6 - DualModel.bary (faceDiffeo a.2 w)
              (freshPosition after (poleIdx (regionAbove x))) / 2) ∧
      A (0, 0, if c then -1 else 1) = (1 / 4, -(1 / 12), 1 / 24) ∧
      B (0, 0, if c then -1 else 1) = (1 / 4, 1 / 12, -(1 / 24)) := by
  set k := poleIdx (regionAbove x) with hk
  obtain ⟨m, hmk, hml⟩ : ∃ m : Fin 3, m ≠ k ∧ m ≠ l :=
    (by decide : ∀ k l : Fin 3, ∃ m, m ≠ k ∧ m ≠ l) k l
  set j := a.2
  set y₀ := stdSimplex.map j.succAbove (stdSimplex.barycenter : stdSimplex ℝ (Fin 3))
  set z₀ := stdSimplex.map k.predAbove y₀
  obtain ⟨hjf, -, hjp, -⟩ := liftPosition_spec after k l hl
  rw [← ha] at hjf hjp
  obtain ⟨hmf, -, hmp, -⟩ := liftPosition_spec after k m hmk
  obtain ⟨im, him⟩ := Fin.exists_succAbove_eq (x := liftPosition k m) (y := j)
    (fun e => hml (hmp.symm.trans ((congrArg k.predAbove e).trans hjp)))
  obtain ⟨i₁, hi₁⟩ := Fin.exists_succAbove_eq (x := freshPosition after k) (y := j) hjf.symm
  have hne : im ≠ i₁ := fun e => hmf (by rw [← him, e, hi₁])
  have hy₀ : ∀ i, y₀ (j.succAbove i) = 1 / 3 := fun i =>
    (coord_face _ _ _).trans (by show ((Fintype.card (Fin 3) : ℕ) : ℝ)⁻¹ = _; simp)
  have hz₀l : z₀ l = 0 := by
    rw [collapse_apply_other k l hl, ← ha]
    exact coord_face_self _ _
  have hz₀m : z₀ m = 1 / 3 := by rw [collapse_apply_other k m hmk, ← him]; exact hy₀ _
  have hz₀ : ∀ i, i ≠ l → 0 < z₀ i := fun i hi => by
    rcases (by decide : ∀ k l m i : Fin 3, l ≠ k → m ≠ k → m ≠ l → i ≠ l → i = m ∨ i = k)
      k l m i hl hmk hml hi with e | e <;> rw [e]
    · rw [hz₀m]; norm_num
    · rw [collapse_apply_corner after, ← hi₁, hy₀]
      linarith [stdSimplex.zero_le y₀ (oldPosition after k)]
  obtain ⟨Δ, hΔ, hreg, hzero, hpos, htri⟩ := exists_rimReference N hx hl hml hz₀l hz₀
  rw [hz₀m] at htri
  have hstraight : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 0, ∃ q : stdSimplex ℝ (Fin 3),
      Δ (z.1 ^ 2, z.2.1) = referenceTriangle g N x q ∧ q l = z.1 ^ 2 ∧
        ∀ i, i ≠ l → i ≠ k → q i = 1 / 3 + z.2.1 := by
    have huniv : ∀ i, i = l ∨ i = m ∨ i = k := fun i =>
      (by decide : ∀ k l m i : Fin 3, l ≠ k → m ≠ k → m ≠ l → i = l ∨ i = m ∨ i = k)
        k l m i hl hmk hml
    have hsum : ∀ f : Fin 3 → ℝ, ∑ i, f i = f l + f m + f k := fun f => by
      rw [show (Finset.univ : Finset (Fin 3)) = {l, m, k} from
        Finset.eq_univ_of_forall (fun i => by simpa using huniv i) |>.symm,
        Finset.sum_insert (by simp [hml.symm, hl]), Finset.sum_pair hmk, add_assoc]
    have hz₀k : z₀ k = 2 / 3 := by
      have := stdSimplex.sum_eq_one z₀
      rw [hsum, hz₀l, hz₀m] at this
      linarith
    let v : ℝ × ℝ × ℝ → Fin 3 → ℝ := fun z i =>
      if i = l then z.1 ^ 2 else if i = m then 1 / 3 + z.2.1 else 2 / 3 - z.1 ^ 2 - z.2.1
    have hv : Continuous v := continuous_pi fun i => by
      simp only [v]; split_ifs <;> fun_prop
    have hv0 : v 0 = z₀.1 := funext fun i => by
      rcases huniv i with rfl | rfl | rfl <;> simp [v, hml, hl.symm, hmk.symm]
      exacts [hz₀l.symm, (hz₀m.trans (by norm_num)).symm, hz₀k.symm]
    obtain ⟨O, hO, hOp⟩ := (mem_nhds_induced Subtype.val _ _).1 htri
    filter_upwards [(hv.tendsto' 0 _ hv0).eventually hO,
      ((continuous_fst.comp continuous_snd).tendsto' (0 : ℝ × ℝ × ℝ) 0 rfl).eventually
        (Icc_mem_nhds (show -(1 / 6 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 / 6 by norm_num)),
      (continuous_fst.pow 2).tendsto' (0 : ℝ × ℝ × ℝ) 0 (by simp) |>.eventually
        (Iic_mem_nhds (show (0 : ℝ) < 1 / 6 by norm_num))] with z hz hs hb
    have hs₁ : -(1 / 6 : ℝ) ≤ z.2.1 := hs.1
    have hs₂ : z.2.1 ≤ (1 / 6 : ℝ) := hs.2
    have hb' : z.1 ^ 2 ≤ (1 / 6 : ℝ) := hb
    have hmem : v z ∈ stdSimplex ℝ (Fin 3) := by
      refine ⟨fun i => ?_, ?_⟩
      · have := sq_nonneg z.1
        simp only [v]; split_ifs <;> linarith
      · rw [hsum]; simp [v, hml, hl.symm, hmk.symm]; ring
    refine ⟨⟨v z, hmem⟩, ?_, if_pos rfl, fun i hil hik => ?_⟩
    · have e := hOp (show (⟨v z, hmem⟩ : stdSimplex ℝ (Fin 3)).1 ∈ O from hz)
      refine Eq.trans (congrArg Δ ?_) e.symm
      show (z.1 ^ 2, z.2.1) = (v z l, v z m - 1 / 3)
      simp [v, hml]
    · rcases huniv i with rfl | rfl | rfl
      · exact absurd rfl hil
      · show v z i = _; simp [v, hil]
      · exact absurd rfl hik
  -- the side and the coordinates
  set ε : ℝ := if c then -1 else 1 with hε
  have hε0 : ε ≠ 0 := by cases c <;> simp [hε]
  let proj : Fin 3 → ℝ × ℝ × ℝ →L[ℝ] ℝ := ![ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ),
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)),
    -ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))]
  have hproj : ∀ i w, proj i w = ![w.1, w.2.1, -w.1 - w.2.1] i := fun i w => by
    fin_cases i <;> simp [proj]
  let third : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let side : ℝ → ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := fun κ =>
    ((ε / 4) • third).prod
      ((proj im - (κ / 12) • third).prod ((1 / 2 : ℝ) • ((κ / 12) • third - proj i₁)))
  have hside : ∀ κ w, side κ w = (ε / 4 * w.2.2,
      proj im w - κ / 12 * w.2.2, 1 / 2 * (κ / 12 * w.2.2 - proj i₁ w)) := fun κ w => rfl
  have hinj : ∀ κ, Injective (side κ) := fun κ => (injective_iff_map_eq_zero _).2 fun w hw => by
    rw [hside, Prod.mk_eq_zero, Prod.mk_eq_zero] at hw
    obtain ⟨h₁, h₂, h₃⟩ := hw
    have h0 : w.2.2 = 0 := (mul_eq_zero.1 h₁).resolve_left (by simpa using hε0)
    rw [hproj, h0] at h₂ h₃
    fin_cases im <;> fin_cases i₁ <;> simp at hne h₂ h₃ <;>
      exact Prod.ext (by simp; linarith) (Prod.ext (by simp; linarith) h0)
  let side' : ℝ → (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ := fun κ =>
    (LinearEquiv.ofInjectiveEndo (side κ).toLinearMap (hinj κ)).toContinuousLinearEquiv
  have hside' : ∀ κ w, side' κ w = side κ w := fun κ w => rfl
  let φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun w =>
    (if 0 ≤ ε * w.2.2 then √(|w.2.2| / 4) else -√(|w.2.2| / 4),
      proj im w - |w.2.2| / 12, 1 / 2 * (|w.2.2| / 12 - proj i₁ w))
  have hφ : Tendsto φ (𝓝 0) (𝓝 0) := by
    have hc : Continuous φ := by
      refine (Continuous.if_le (by fun_prop) (by fun_prop) continuous_const (by fun_prop)
        fun w hw => ?_).prodMk (by fun_prop)
      have : w.2.2 = 0 := (mul_eq_zero.1 hw.symm).resolve_left hε0
      simp [this]
    exact hc.tendsto' _ _ (by simp [φ])
  have habs : ∀ w : ℝ × ℝ × ℝ, (0 ≤ ε * w.2.2 → |w.2.2| = ε * w.2.2) ∧
      (ε * w.2.2 ≤ 0 → |w.2.2| = -ε * w.2.2) := fun w => by
    cases c <;> simp [hε]
  refine ⟨Δ, φ, side' ε, side' (-ε), ε • third,
    isLocalDiffeomorphAt_rimPlace hΔ hreg hzero hpos, hzero, by cases c <;> simp [third, hε],
    fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, hφ, .of_forall fun w hw => ?_,
    .of_forall fun w hw => ?_, ?_, (isLocalDiffeomorphAt_rimChart hΔ hreg hzero hpos).2.2,
    hstraight, fun w hw => ⟨by simp [third, hw], by simp [hside', hside, hw], fun i hi hik => ?_⟩,
    ?_, ?_⟩
  · simp only [FunLike.coe_smul, Pi.smul_apply, third, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul] at hw
    simp only [hside', hside]
    linarith
  · simp only [FunLike.coe_smul, Pi.smul_apply, third, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul] at hw
    simp only [hside', hside]
    linarith
  · have h0 : w.2.2 = 0 := by simpa [third, hε0] using hw
    simp [hside', hside, h0]
  · have hw' : 0 ≤ ε * w.2.2 := by simpa [third] using hw
    simp only [φ, hside', hside, if_pos hw', abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [Real.mul_self_sqrt (by positivity), (habs w).1 hw']
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  · have hw' : ε * w.2.2 ≤ 0 := by simpa [third] using hw
    simp only [φ, hside', hside]
    split_ifs with h
    · have h0 : w.2.2 = 0 := by
        simpa [hε0] using le_antisymm hw' h
      simp [h0]
    · simp only [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), neg_mul]
      rw [Real.mul_self_sqrt (by positivity), (habs w).2 hw']
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  · -- the reading
    set Y : ℝ × ℝ × ℝ → Fin 4 → ℝ := fun w => DualModel.bary (inward j w.1 w.2.1 |w.2.2|)
    have hY : Continuous Y := DualModel.continuous_bary.comp (by unfold inward; fun_prop)
    have hY0 : Y 0 = y₀.1 := funext fun i => by
      rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨n, rfl⟩
      · exact ((bary_inward_abs j 0).1.trans (by simp)).trans (coord_face_self j _).symm
      · refine ((bary_inward_abs j 0).2 n).trans ?_
        refine Eq.trans ?_ (hy₀ n).symm
        fin_cases n <;> simp
    have near : ∀ {p : stdSimplex ℝ (Fin 4) → Prop}, (∀ᶠ y in 𝓝 y₀, p y) →
        ∀ᶠ w in 𝓝 (0 : ℝ × ℝ × ℝ), ∀ hw : Y w ∈ stdSimplex ℝ (Fin 4), p ⟨Y w, hw⟩ := by
      intro p hp
      obtain ⟨V, hV, hVp⟩ := (mem_nhds_induced Subtype.val _ _).1 hp
      filter_upwards [(hY.tendsto' 0 _ hY0).eventually hV] with w hw h
      exact hVp (show (⟨Y w, h⟩ : stdSimplex ℝ (Fin 4)).1 ∈ V from hw)
    have htri' : ∀ᶠ y in 𝓝 y₀, referenceTriangle g N x (stdSimplex.map k.predAbove y) =
        Δ (stdSimplex.map k.predAbove y l, stdSimplex.map k.predAbove y m - 1 / 3) :=
      (stdSimplex.continuous_map _).continuousAt.eventually htri
    have hz : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0,
        planeProfile g (Δ (0, (φ w).2.1)) = 0 ∧ (φ w).2.2 ∈ Icc (-(5 / 6) : ℝ) (1 / 6) :=
      ((((continuous_fst.comp continuous_snd).tendsto' (0 : ℝ × ℝ × ℝ) 0 rfl).comp hφ).eventually
        hzero).and ((((continuous_snd.comp continuous_snd).tendsto' (0 : ℝ × ℝ × ℝ) 0 rfl).comp
          hφ).eventually (Icc_mem_nhds (by norm_num) (by norm_num)))
    filter_upwards [eventually_inward_mem j, near haT, near hbT, near htri', hz]
      with w hmem hca hcb ht ⟨hzw, hh⟩
    have hca := hca hmem
    have hcb := hcb hmem
    have ht := ht hmem
    obtain ⟨hYj, hYs⟩ := bary_inward_abs j w
    set y : stdSimplex ℝ (Fin 4) := ⟨Y w, hmem⟩
    have ezl : stdSimplex.map k.predAbove y l = (φ w).1 ^ 2 := by
      rw [collapse_apply_other k l hl, ← ha]
      refine Eq.trans hYj ?_
      simp only [φ]
      split_ifs <;> simp only [neg_sq, Real.sq_sqrt (show 0 ≤ |w.2.2| / 4 by positivity)]
    have ezm : stdSimplex.map k.predAbove y m - 1 / 3 = (φ w).2.1 := by
      rw [collapse_apply_other k m hmk, ← him]
      show Y w (j.succAbove im) - 1 / 3 = _
      rw [show Y w (j.succAbove im) = _ from hYs im]
      simp only [φ, hproj]
      ring
    have ef : 1 - y (freshPosition after k) / 2 = 5 / 6 + (φ w).2.2 := by
      rw [← hi₁]
      show 1 - Y w (j.succAbove i₁) / 2 = _
      rw [show Y w (j.succAbove i₁) = _ from hYs i₁]
      simp only [φ, hproj]
      ring
    rw [ezl, ezm] at ht
    have hpt : ∀ d : Bool, (d = decide (0 ≤ (φ w).1) ∨ (φ w).1 = 0) →
        (doublePattern hδ hK).layerPoint after (doubleIndex g (x, d), k) y =
          rimPlace (g := g) Δ (φ w) := fun d hd => by
      refine congrArg (cylinderLevel _) (Prod.ext (Subtype.ext ?_) ?_)
      · show 1 - y (freshPosition after k) / 2 = _
        rw [projIcc_of_mem zero_le_one ⟨by linarith [hh.1], by linarith [hh.2]⟩]
        exact ef
      · show (doublePattern hδ hK).tri (doubleIndex g (x, d)) (stdSimplex.map k.predAbove y) = _
        rw [doublePattern_tri, hN, ht]
        rcases hd with rfl | h0
        · rfl
        · have hp : planeProfile g (Δ ((φ w).1 ^ 2, (φ w).2.1)) = 0 := by
            simpa [h0] using hzw
          exact (lift_eq_lift_iff hp.ge hp.ge).2 ⟨rfl, .inr hp⟩
    have hsheet : w.2.2 ≠ 0 →
        decide (0 ≤ (φ w).1) = decide (0 ≤ ε * w.2.2) := fun h0 => by
      have : 0 < √(|w.2.2| / 4) := Real.sqrt_pos.2 (by positivity)
      simp only [φ]
      split_ifs with hs
      · rw [decide_eq_true hs, decide_eq_true this.le]
      · rw [decide_eq_false hs, decide_eq_false (by linarith)]
    show (if w.2.2 ≤ 0 then _ else _) = _
    split_ifs with hw
    · rw [show -w.2.2 = |w.2.2| from (abs_of_nonpos hw).symm]
      refine ((T.chart_of_mem hmem).trans hca).trans (hpt c ?_)
      rcases hw.lt_or_eq with hlt | h0
      · refine .inl ?_
        rw [hsheet hlt.ne]
        cases c <;> simp [hε, hlt.le, hlt]
      · exact .inr (by simp [φ, h0])
    · rw [show w.2.2 = |w.2.2| from (abs_of_pos (not_le.1 hw)).symm, hb]
      refine ((T.chart_of_mem hmem).trans hcb).trans (hpt (!c) (.inl ?_))
      rw [hsheet (not_le.1 hw).ne']
      cases c <;> simp [hε, not_le.1 hw, (not_le.1 hw).le]
  · have hweight : ∀ n, DualModel.bary (faceDiffeo j w) (j.succAbove n) = 1 / 3 + proj n w :=
      fun n => by
        rw [TetraSystem.bary_faceDiffeo_succAbove, hproj, hw]
        fin_cases n <;> simp [faceWeights]
        ring
    obtain rfl : i = m := (by decide : ∀ k l n i : Fin 3, l ≠ k → n ≠ k → n ≠ l → i ≠ l →
      i ≠ k → i = n) k l m i hl hmk hml hi hik
    simp only [hside', hside, hw]
    rw [← him, ← hi₁, hweight, hweight]
    constructor <;> ring
  · cases c <;> fin_cases im <;> fin_cases i₁ <;> norm_num [hside', hside, hproj, hε]
  · cases c <;> fin_cases im <;> fin_cases i₁ <;> norm_num [hside', hside, hproj, hε]

end FurtherProofs.Orbifold

end
