/-
The move of the cylinder at a rim of a layer.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Face
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.LayerTetrahedron
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.ChartMove
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.RimChart
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.RimReference
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.RimTurn
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.DoublePattern
import Canon.Other.Proofs.Lemmas.Manifold.InverseOn

/-!
# The move at a rim

The tetrahedra of a layer under the two copies of a triangle at an outer edge through a pole meet
in the face over that edge.  In the chart at the rim times the height each is linear but for the
square of the first coordinate, so a homeomorphism of the cylinder supported near the centre of
the face, regular off the wall over the rims, makes the two one chart there.

## Main results

* `FieldTheoryResults.Orbifold.exists_rimReading`: the two tetrahedra in the chart.
* `FieldTheoryResults.Orbifold.exists_rimMove`: the homeomorphism, with the speed along the loop.
-/

open Set Filter Function Topology DefectTQFT
open DefectTQFT.TetraSystem (inward faceWeights sew chart_of_mem)
open scoped Manifold ContDiff unitInterval
open Canon.HandlebodyProfile (Surface)
open Canon.StandardSurface (lift plane)
open Canon.RegularFunction (incl)
open Port (IsRegularAt)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {g : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h : 1 + g ≤ g + 2}
  {K : ℝ × ℝ × ℝ → ℂ}

/-- Inside the segment the projection onto it is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_projIcc {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one) s :=
  InvOn.isLocalDiffeomorphAt (g := Subtype.val) (U := Ioo (0 : ℝ) 1)
    (V := Subtype.val ⁻¹' Ioo (0 : ℝ) 1)
    ⟨fun z hz => congrArg Subtype.val (projIcc_of_mem _ (Ioo_subset_Icc_self hz)),
      fun z _ => projIcc_val _ z⟩ isOpen_Ioo (isOpen_Ioo.preimage continuous_subtype_val)
    (fun z hz => by
      simp only [mem_preimage]
      rw [projIcc_of_mem _ (Ioo_subset_Icc_self hz)]
      exact hz)
    (fun z hz => hz) ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1)).mono Ioo_subset_Icc_self)
    contMDiff_subtypeVal_Icc.contMDiffOn hs

/-- The point of the cylinder with coordinates `(t, s)` at a rim and height `5 / 6 + r`. -/
def rimPlace (Δ : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ × ℝ) :
    (BordismB.cylinder (atomSurface g).surface).carrier :=
  cylinderLevel (atomSurface g).surface (projIcc (0 : ℝ) 1 zero_le_one (5 / 6 + z.2.2),
    lift g (decide (0 ≤ z.1)) (Δ (z.1 ^ 2, z.2.1)))

/-- The coordinates at a rim and the height are a chart of the cylinder. -/
theorem isLocalDiffeomorphAt_rimPlace {Δ : ℝ × ℝ → ℝ × ℝ} (hΔ : ContDiff ℝ ∞ Δ)
    (hreg : IsRegularAt Δ 0) (hzero : ∀ᶠ s in 𝓝 (0 : ℝ), planeProfile g (Δ (0, s)) = 0)
    (hpos : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < planeProfile g (Δ (b, 0))) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (rimPlace (g := g) Δ) 0 := by
  let L : (ℝ × ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) :=
    { toFun := fun z => (5 / 6 + z.2.2, z.1, z.2.1)
      invFun := fun z => (z.2.1, z.2.2, z.1 - 5 / 6)
      left_inv := fun z => by ext <;> simp
      right_inv := fun z => by ext <;> simp
      contMDiff_toFun := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact ContDiff.contMDiff
          (show ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => (5 / 6 + z.2.2, z.1, z.2.1) by fun_prop)
      contMDiff_invFun := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact ContDiff.contMDiff
          (show ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => (z.2.1, z.2.2, z.1 - 5 / 6) by fun_prop) }
  have h₂ := (isLocalDiffeomorphAt_projIcc (s := 5 / 6) (by norm_num)).prodMap
    (isLocalDiffeomorphAt_rimChart hΔ hreg hzero hpos).2.1
  refine ((L.isLocalDiffeomorph 0).comp _ _ (?_ : IsLocalDiffeomorphAt _
    ((𝓡∂ 1).prod (𝓡 2)) ∞ (Prod.map (projIcc (0 : ℝ) 1 zero_le_one)
      fun z : ℝ × ℝ => lift g (decide (0 ≤ z.1)) (Δ (z.1 ^ 2, z.2))) (L 0))).comp _ _
    ((BordismB.cylinderDiffeomorph (atomSurface g).surface).symm.isLocalDiffeomorph _)
  have e : L 0 = ((5 / 6 : ℝ), (0 : ℝ × ℝ)) := by
    show ((5 : ℝ) / 6 + (0 : ℝ × ℝ × ℝ).2.2, _, _) = _
    simp [Prod.ext_iff]
  rw [e]
  exact h₂

/-- The weights at depth `|w.2.2|` under a face, at the position `w`. -/
theorem bary_inward_abs (j : Fin 4) (w : ℝ × ℝ × ℝ) :
    DualModel.bary (inward j w.1 w.2.1 |w.2.2|) j = |w.2.2| / 4 ∧
      ∀ i, DualModel.bary (inward j w.1 w.2.1 |w.2.2|) (j.succAbove i) =
        1 / 3 + ![w.1, w.2.1, -w.1 - w.2.1] i - |w.2.2| / 12 := by
  have e := TetraSystem.bary_inward j (w.1, w.2.1, |w.2.2|)
  refine ⟨by rw [e, Fin.insertNth_apply_same], fun i => ?_⟩
  rw [e, Fin.insertNth_apply_succAbove]
  fin_cases i <;> simp [faceWeights]
  ring

/-- Near the centre of a face the points at depth are in the tetrahedron. -/
theorem eventually_inward_mem (j : Fin 4) :
    ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0,
      DualModel.bary (inward j w.1 w.2.1 |w.2.2|) ∈ stdSimplex ℝ (Fin 4) := by
  have h : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, ∀ i,
      0 ≤ 1 / 3 + ![w.1, w.2.1, -w.1 - w.2.1] i - |w.2.2| / 12 := by
    refine eventually_all.2 fun i => ?_
    have hc : Continuous fun w : ℝ × ℝ × ℝ =>
        1 / 3 + ![w.1, w.2.1, -w.1 - w.2.1] i - |w.2.2| / 12 := by
      fin_cases i <;> simp <;> fun_prop
    exact (hc.continuousAt.eventually (eventually_gt_nhds (show (0 : ℝ) < _ by
      fin_cases i <;> simp))).mono fun _ h => h.le
  filter_upwards [h] with w hw
  obtain ⟨e₁, e₂⟩ := bary_inward_abs j w
  refine ⟨fun i => ?_, DualModel.sum_bary _⟩
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨m, rfl⟩
  · rw [e₁]; positivity
  · rw [e₂]; exact hw m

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

/-- **The two tetrahedra at a rim in the chart there**: linear, but for the square of the first
coordinate. -/
theorem exists_rimReading :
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
      ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 0, ∃ q : stdSimplex ℝ (Fin 3),
        Δ (z.1 ^ 2, z.2.1) = referenceTriangle g N x q ∧ q l = z.1 ^ 2 ∧
          ∀ i, i ≠ l → i ≠ poleIdx (regionAbove x) → q i = 1 / 3 + z.2.1 := by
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
    hstraight⟩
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
  -- the reading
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

/-- **The move at a rim.**  A homeomorphism of the cylinder supported in a compact part of a given
neighbourhood of the centre of the face, homotopic to the identity by maps fixed outside it,
regular off the wall over the rims, after which the two tetrahedra are one chart at the centre.
On a segment across the face that does not depend on the neighbourhood, the first coordinate at
the rim increases with positive speed after the move, the others at most `κ` times as fast, and so
the height over the plane increases with positive speed. -/
theorem exists_rimMove :
    ∃ (Δ : ℝ × ℝ → ℝ × ℝ) (ρ κ : ℝ), 0 < ρ ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (rimPlace (g := g) Δ) 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), planeProfile g (Δ (0, s)) = 0) ∧
      (∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 0, ∃ q : stdSimplex ℝ (Fin 3),
        Δ (z.1 ^ 2, z.2.1) = referenceTriangle g N x q ∧ q l = z.1 ^ 2 ∧
          ∀ i, i ≠ l → i ≠ poleIdx (regionAbove x) → q i = 1 / 3 + z.2.1) ∧
      ∀ U ∈ 𝓝 (T.sew a b 0),
        ∃ (Θ : (BordismB.cylinder (atomSurface g).surface).carrier ≃ₜ
            (BordismB.cylinder (atomSurface g).surface).carrier)
          (C : Set (BordismB.cylinder (atomSurface g).surface).carrier)
          (G : (ContinuousMap.id _).Homotopy
            (Θ : C((BordismB.cylinder (atomSurface g).surface).carrier,
              (BordismB.cylinder (atomSurface g).surface).carrier)))
          (γ : ℝ → ℝ × ℝ × ℝ),
          IsCompact C ∧ C ⊆ U ∧ (∀ t y, y ∉ C → G (t, y) = y) ∧
          (∀ y, (y ∉ C ∨ planeProfile g (plane (g := g)
              (BordismB.cylinderDiffeomorph (atomSurface g).surface y).2) ≠ 0) →
            IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ Θ y) ∧
          IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (Θ ∘ T.sew a b) 0 ∧
          ∀ s ∈ Ioo (-ρ) ρ,
            Θ (T.sew a b (s • (0, 0, if c then -1 else 1))) = rimPlace Δ (γ s) ∧
              (|(γ s).2.2| < 1 / 6 ∧ ∃ q : stdSimplex ℝ (Fin 3),
                Δ ((γ s).1 ^ 2, (γ s).2.1) = referenceTriangle g N x q ∧ q l = (γ s).1 ^ 2 ∧
                  ∀ i, i ≠ l → i ≠ poleIdx (regionAbove x) → q i = 1 / 3 + (γ s).2.1) ∧
              ∃ d v, 0 < d ∧ HasDerivAt γ (d, v) s ∧ ‖v‖ ≤ κ * d ∧ ∃ h > 0, HasDerivAt (fun s =>
                incl (BordismB.cylinderDiffeomorph (atomSurface g).surface
                  (rimPlace Δ (γ s))).2 2) h s := by
  obtain ⟨Δ, φ, A, B, m, hc, hzero, hw₀, hA, hB, hAB, hφ, hp, hn, hsew, hroot, hstraight⟩ :=
    exists_rimReading hδ hK hN hx hl ha hb haT hbT
  obtain ⟨W, hW, hchart⟩ := exists_chartMove hc
  obtain ⟨C, hC0, hsmooth⟩ := exists_rimSmoothing A B m hw₀ hA hB hAB
  have hgood : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 0, (|z.2.2| < 1 / 6 ∧ ∃ q : stdSimplex ℝ (Fin 3),
      Δ (z.1 ^ 2, z.2.1) = referenceTriangle g N x q ∧ q l = z.1 ^ 2 ∧
        ∀ i, i ≠ l → i ≠ poleIdx (regionAbove x) → q i = 1 / 3 + z.2.1) ∧
      ∀ (γ : ℝ → ℝ × ℝ) (s d v : ℝ), γ s = (z.1, z.2.1) → 0 < d → |v| ≤ C * d →
        HasDerivAt γ (d, v) s → ∃ h > 0, HasDerivAt (fun s =>
          incl (lift g (decide (0 ≤ (γ s).1)) (Δ ((γ s).1 ^ 2, (γ s).2))) 2) h s :=
    ((((continuous_abs.comp (continuous_snd.comp continuous_snd)).tendsto' (0 : ℝ × ℝ × ℝ) 0
      (by simp)).eventually (eventually_lt_nhds (by norm_num))).and hstraight).and
      (((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto' (0 : ℝ × ℝ × ℝ)
        (0 : ℝ × ℝ) rfl).eventually (hroot C))
  set w₀ : ℝ × ℝ × ℝ := (0, 0, if c then -1 else 1)
  have hline : Tendsto (fun s : ℝ => s • w₀) (𝓝 0) (𝓝 0) :=
    (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ w₀)
  obtain ⟨ρ, hρ, hnear⟩ := Metric.eventually_nhds_iff.1
    ((((hline.eventually hsew).and (hline.eventually (hφ.eventually hW))).and
      ((hline.eventually hp).and (hline.eventually hn))).and
      ((hline.eventually (hφ.eventually hgood)).and (((continuous_abs.comp continuous_fst).tendsto'
        (0 : ℝ × ℝ × ℝ) 0 (by simp)).comp (hφ.comp hline) |>.eventually
          (eventually_le_nhds one_pos))))
  refine ⟨Δ, ρ, C, hρ, hc, hzero, hstraight, fun U hU => ?_⟩
  have hφ0 : φ 0 = 0 :=
    tendsto_nhds_unique (tendsto_pure_nhds φ 0) (hφ.mono_left (pure_le_nhds 0))
  rw [hsew.self_of_nhds, comp_apply, hφ0] at hU
  obtain ⟨r, hr, hCp, hCU, hmove⟩ := hchart U hU
  have hNbd : Metric.ball (0 : ℝ × ℝ × ℝ) r ∩
      {z | planeProfile g (Δ (0, z.2.1)) = 0} ∈ 𝓝 0 :=
    inter_mem (Metric.ball_mem_nhds 0 hr)
      (((continuous_fst.comp continuous_snd).tendsto' (0 : ℝ × ℝ × ℝ) 0 rfl).eventually hzero)
  obtain ⟨e, K₀, hK₀, hK₀U, hoff, -, hreg, hspeed, hlin⟩ :=
    hsmooth _ (inter_mem hNbd hgood)
  have hsub : K₀ ⊆ Metric.closedBall 0 r := fun z hz =>
    Metric.ball_subset_closedBall (hK₀U hz).1.1
  obtain ⟨Θ, G, hfix, hΘ, hout, hin⟩ := hmove e fun z hz => hoff z fun h => hz (hsub h)
  obtain ⟨L, hL⟩ := hlin φ hφ hp hn
  refine ⟨Θ, _, G, fun s => e (φ (s • w₀)), hCp, hCU, hfix, fun y hy => ?_, ?_, ?_⟩
  · by_cases hyC : y ∈ rimPlace (g := g) Δ '' Metric.closedBall 0 r
    · obtain ⟨z, hz, rfl⟩ := hyC
      refine hin z hz ?_
      by_cases hzK : z ∈ K₀
      · have hwall := hy.resolve_left (fun h => h ⟨z, hz, rfl⟩)
        have hne : z.1 ≠ 0 := fun h0 => hwall (by
          have hp : planeProfile g (Δ (z.1 ^ 2, z.2.1)) = 0 := by
            simpa [h0] using (hK₀U hzK).1.2
          simp only [rimPlace]
          rw [SurfacePattern.cylinderDiffeomorph_level]
          exact (congrArg (planeProfile g) (plane_sheet hp.ge)).trans hp)
        have hO : IsOpen {z : ℝ × ℝ × ℝ | z.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
        exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
          BoundarylessManifold.isInteriorPoint
          ((hO.eventually_mem hne).mono fun v hv => (hreg v hv).contDiffAt.contMDiffAt)
          (by rw [mfderiv_eq_fderiv]; exact (hreg z hne).bijective)
      · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          ((Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ∞).isLocalDiffeomorph z) ?_
        filter_upwards [hK₀.isClosed.isOpen_compl.mem_nhds hzK] with v hv
        exact (hoff v hv).symm
    · exact hout y hyC
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((L.toDiffeomorph.isLocalDiffeomorph 0).comp _ _
        (show IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (rimPlace (g := g) Δ) (L 0) by
          rw [map_zero]; exact hc)) ?_
    filter_upwards [hsew, hL, hφ.eventually hW] with w hw hw' hb
    show rimPlace Δ (L w) = Θ (T.sew a b w)
    rw [hw, comp_apply, hΘ _ hb, ← hw', comp_apply]
  -- the segment across the face
  set p := A w₀
  set q := B w₀
  have hp0 : 0 < p.1 := hA w₀ (hw₀ ▸ one_pos)
  have hq0 : 0 < q.1 := by simpa [q] using hB (-w₀) (by simp [hw₀])
  let Γ : ℝ → ℝ × ℝ := fun t =>
    if 0 ≤ t then (t * |t| / p.1) • p.2 else (t * |t| / q.1) • q.2
  have hspeed := hspeed Γ (fun t ht => if_pos ht) fun t ht => by
    rcases ht.lt_or_eq with h | rfl
    · exact if_neg h.not_ge
    · simp [Γ]
  have hread : ∀ s ∈ Ioo (-ρ) ρ,
      Θ (T.sew a b (s • w₀)) = rimPlace Δ (e (φ (s • w₀))) ∧
        (φ (s • w₀)).2 = Γ (φ (s • w₀)).1 ∧
        (0 < s → (φ (s • w₀)).1 = √(s * p.1)) ∧
        (s < 0 → (φ (s • w₀)).1 = -√(-(s * q.1))) := fun s hs => by
    obtain ⟨⟨⟨hsw, hsW⟩, hsp, hsn⟩, -⟩ := hnear (y := s) (by simpa [abs_lt] using hs)
    refine ⟨by rw [hsw, comp_apply, hΘ _ hsW], ?_⟩
    set z := φ (s • w₀)
    rcases le_total 0 s with h | h
    · have e := hsp (by simpa [hw₀] using h)
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      simp only [map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e₁ e₂
      have hz0 : 0 ≤ z.1 := by
        by_contra h'
        rw [abs_of_neg (not_le.1 h')] at e₁
        nlinarith [mul_nonneg h hp0.le]
      refine ⟨?_, fun _ => ?_, fun h' => absurd h h'.not_ge⟩
      · show z.2 = if 0 ≤ z.1 then _ else _
        rw [if_pos hz0, e₁, mul_div_assoc, div_self hp0.ne', mul_one]
        exact e₂
      · rw [← e₁, abs_of_nonneg hz0, Real.sqrt_mul_self hz0]
    · have e := hsn (by simpa [hw₀] using h)
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      simp only [map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e₁ e₂
      have hz0 : z.1 ≤ 0 := by
        by_contra h'
        rw [abs_of_pos (not_le.1 h')] at e₁
        nlinarith [mul_nonpos_of_nonpos_of_nonneg h hq0.le]
      refine ⟨?_, fun h' => absurd h h'.not_ge, fun _ => ?_⟩
      · show z.2 = if 0 ≤ z.1 then _ else _
        rcases hz0.lt_or_eq with h' | h'
        · rw [if_neg h'.not_ge, e₁, mul_div_assoc, div_self hq0.ne', mul_one]
          exact e₂
        · have hs0 : s = 0 := by
            rw [h', zero_mul] at e₁
            exact (mul_eq_zero.1 e₁.symm).resolve_right hq0.ne'
          rw [e₂, hs0, h']
          simp
      · rw [← e₁, abs_of_nonpos hz0, show -(z.1 * -z.1) = (-z.1) * -z.1 by ring,
          Real.sqrt_mul_self (neg_nonneg.2 hz0), neg_neg]
  have hpos : ∀ s ∈ Ioo (-ρ) ρ, s ≠ 0 →
      ∃ d v, 0 < d ∧ HasDerivAt (fun s => e (φ (s • w₀))) (d, v) s ∧ ‖v‖ ≤ C * d :=
      fun s hs hs0 => by
    obtain ⟨τ, τ', hτpos, hτd, hτ0, hτ⟩ : ∃ (τ : ℝ → ℝ) (τ' : ℝ), 0 < τ' ∧ HasDerivAt τ τ' s ∧
        τ s ≠ 0 ∧ ∀ᶠ u in 𝓝 s, (φ (u • w₀)).1 = τ u := by
      rcases hs0.lt_or_gt with h | h
      · have hm : 0 < -(s * q.1) := by nlinarith
        refine ⟨fun u => -√(-(u * q.1)), _, ?_,
          (((hasDerivAt_id s).mul_const q.1).neg.sqrt hm.ne').neg,
          (neg_lt_zero.2 (Real.sqrt_pos.2 hm)).ne, ?_⟩
        · simp only [id_eq]
          rw [neg_pos]
          exact div_neg_of_neg_of_pos (by simpa using hq0) (by positivity)
        · filter_upwards [isOpen_Ioo.eventually_mem hs, eventually_lt_nhds h] with u hu hu0
          exact (hread u hu).2.2.2 hu0
      · have hm : 0 < s * p.1 := mul_pos h hp0
        refine ⟨fun u => √(u * p.1), _, ?_,
          ((hasDerivAt_id s).mul_const p.1).sqrt hm.ne', (Real.sqrt_pos.2 hm).ne', ?_⟩
        · simp only [id_eq, one_mul]
          positivity
        · filter_upwards [isOpen_Ioo.eventually_mem hs, eventually_gt_nhds h] with u hu hu0
          exact (hread u hu).2.2.1 hu0
    obtain ⟨d, v, hd, hder, hv⟩ := hspeed (τ s) hτ0
    refine ⟨d * τ', τ' • v, mul_pos hd hτpos,
      ((hder.scomp s hτd).congr_deriv
        (Prod.ext (mul_comm τ' d) rfl : τ' • (d, v) = (d * τ', τ' • v))).congr_of_eventuallyEq ?_,
      ?_⟩
    · filter_upwards [isOpen_Ioo.eventually_mem hs, hτ] with u hu hu'
      have hz : φ (u • w₀) = (τ u, Γ (τ u)) := Prod.ext hu' (hu' ▸ (hread u hu).2.1)
      simp [hz]
    · have h1 : |τ s| ≤ 1 := by
        rw [← hτ.self_of_nhds]
        exact (hnear (y := s) (by simpa [abs_lt] using hs)).2.2
      rw [max_eq_left h1, mul_one] at hv
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτpos]
      calc τ' * ‖v‖ ≤ τ' * (C * d) := mul_le_mul_of_nonneg_left hv hτpos.le
        _ = _ := by ring
  have hkeep : ∀ s ∈ Ioo (-ρ) ρ, (e (φ (s • w₀)) : ℝ × ℝ × ℝ) ∈ _ := fun s hs => by
    show e (φ (s • w₀)) ∈ {z : ℝ × ℝ × ℝ | (|z.2.2| < 1 / 6 ∧ ∃ q : stdSimplex ℝ (Fin 3),
        Δ (z.1 ^ 2, z.2.1) = referenceTriangle g N x q ∧ q l = z.1 ^ 2 ∧
          ∀ i, i ≠ l → i ≠ poleIdx (regionAbove x) → q i = 1 / 3 + z.2.1) ∧
        ∀ (γ : ℝ → ℝ × ℝ) (s d v : ℝ), γ s = (z.1, z.2.1) → 0 < d → |v| ≤ C * d →
          HasDerivAt γ (d, v) s → ∃ h > 0, HasDerivAt (fun s =>
            incl (lift g (decide (0 ≤ (γ s).1)) (Δ ((γ s).1 ^ 2, (γ s).2))) 2) h s}
    -- the support is kept, so the segment stays where the foot is straight
    by_cases hz : φ (s • w₀) ∈ K₀
    · refine (hK₀U (?_ : e (φ (s • w₀)) ∈ K₀)).2
      exact of_not_not fun h => h ((e.injective (hoff _ h)).symm ▸ hz)
    · simp only [hoff _ hz]
      exact (hnear (y := s) (by simpa [abs_lt] using hs)).2.1
  suffices hspeed : ∀ s ∈ Ioo (-ρ) ρ,
      ∃ d v, 0 < d ∧ HasDerivAt (fun s => e (φ (s • w₀))) (d, v) s ∧ ‖v‖ ≤ C * d by
    intro s hs
    obtain ⟨d, v, hd, hder, hv⟩ := hspeed s hs
    refine ⟨(hread s hs).1, (hkeep s hs).1, d, v, hd, hder, hv, ?_⟩
    obtain ⟨h, hh, hroot⟩ := (hkeep s hs).2
      (fun s => ((e (φ (s • w₀))).1, (e (φ (s • w₀))).2.1)) s d v.1 rfl hd
      ((norm_fst_le v).trans hv)
      (hder.fst.prodMk hder.snd.fst)
    refine ⟨h, hh, hroot.congr_of_eventuallyEq (.of_forall fun u => ?_)⟩
    simp only [rimPlace]
    rw [SurfacePattern.cylinderDiffeomorph_level]
  intro s hs
  rcases ne_or_eq s 0 with hs0 | rfl
  · exact hpos s hs hs0
  -- at the face the move is linear
  have hev : (fun s : ℝ => e (φ (s • w₀))) =ᶠ[𝓝 0] fun s => s • L w₀ := by
    filter_upwards [hline.eventually hL] with u hu
    simp only [comp_apply] at hu
    simp [hu]
  obtain ⟨u, hu, hu0⟩ : ∃ u, (u ∈ Ioo (-ρ) ρ ∧ (fun s : ℝ => e (φ (s • w₀))) =ᶠ[𝓝 u]
      fun s => s • L w₀) ∧ u ≠ 0 :=
    (((eventually_nhdsWithin_of_eventually_nhds
      ((isOpen_Ioo.eventually_mem hs).and hev.eventuallyEq_nhds)).and
      self_mem_nhdsWithin : ∀ᶠ u in 𝓝[≠] (0 : ℝ), _)).exists
  obtain ⟨d, v, hd, hder, hv⟩ := hpos u hu.1 hu0
  have hd' : (d, v) = L w₀ := (hder.congr_of_eventuallyEq hu.2.symm).unique (by
    simpa using (hasDerivAt_id u).smul_const (L w₀))
  exact ⟨d, v, hd, ((by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (L w₀) :
    HasDerivAt (fun s : ℝ => s • L w₀) (L w₀) 0).congr_deriv hd'.symm).congr_of_eventuallyEq
      hev, hv⟩

end FieldTheoryResults.Orbifold
