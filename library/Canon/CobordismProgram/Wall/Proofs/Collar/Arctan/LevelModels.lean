import Canon.CobordismProgram.Host.Proofs.Basic
import Canon.CobordismProgram.Wall.Proofs.Collar.Arctan.Band
import Canon.CobordismProgram.Wall.Proofs.Collar.Germ

/-!
# Level models pulled back along the arctangent have a standard collar

The positions of a profile model are arctangents of its coordinates, so its families are in the
band.  When the rows and labels are level along the simplex, the last time rises by the square of
the last coordinate and nothing else depends on it, so the pullback along the arctangent, whose
first position is that coordinate, has a standard collar with the same data on the wall.

## Main results

* `CobordismProgram.Collar.isInBand_family`: the models are in the band.
* `CobordismProgram.Collar.hasCollar_arctanStructured_family`: the collar of level models.
* `CobordismProgram.Collar.isCriticalIn_arctanStructured`: pullbacks keep the critical data.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat CobordismLow
open CobordismGeneral (labelType CriticalData IsCriticalIn HasCriticalPointsIn IsFrameChart
  criticalData)
open CobordismGeneral.Generation (Coord FramingSpace IsProfileModel timedRows modelForm
  standardFrame profileTimes profileTimes_last profileTimes_castSucc profileDeriv profilePatches)
open CobordismLow.Opens (value)
open scoped Topology ContDiff

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Collar

section Critical

variable {n m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k a} {h : IsInBand σ.family}

/-- A critical point of a pullback has the data of the point under it. -/
theorem isCriticalIn_arctanStructured {Q : CriticalData (n + 1) → Prop}
    (hσ : HasCriticalPointsIn Q σ) (p : (arctanStructured σ h).family.total) :
    IsCriticalIn Q (arctanStructured σ h) p := by
  intro c hc hcrit
  have hp : arctanPoint n p.1 ∈ σ.family.total :=
    (Set.ext_iff.1 (total_arctanFamily σ.family h) p.1).1 p.2
  let q : σ.family.total := ⟨arctanPoint n p.1, hp⟩
  have hv : ∀ i, (value (arctanStructured σ h) p).1 i =
      tanRate n (p.1.1.1 0) ((value σ q).1 i) := fun _ ↦ rfl
  have hpos : ∀ j, (fun ξ ↦ (arctanPlace n (c ξ)).1 j) = fun ξ ↦
      if Equiv.swap 0 (n + 1) j = 0 then Real.arctan ((c ξ).1 0)
        else (c ξ).1 (Equiv.swap 0 (n + 1) j) := fun j ↦ funext fun ξ ↦ by
    by_cases hj : Equiv.swap 0 (n + 1) j = 0 <;> simp [arctanPlace, hj]
  refine hσ q (fun ξ ↦ arctanPlace n (c ξ))
    { apply_zero := congrArg (arctanPlace n) hc.apply_zero
      eventually_mem := hc.eventually_mem.mono fun ξ hξ ↦
        (Set.ext_iff.1 (total_arctanFamily σ.family h) (c ξ, p.1.2)).1 hξ
      contDiffAt_fst := fun j ↦ ?_
      contDiffAt_snd := hc.contDiffAt_snd
      fderiv_fst := fun j w ↦ ?_
      fderiv_snd := fun w ↦ (hc.fderiv_snd w).trans
        (Finset.sum_congr rfl fun i _ ↦ congrArg (w i • ·)
          ((congrArg Prod.snd (hv i)).trans rfl)) } hcrit
  · rw [hpos]
    by_cases hj : Equiv.swap 0 (n + 1) j = 0
    · simp only [hj, if_true]
      exact Real.contDiff_arctan.contDiffAt.comp 0 (hc.contDiffAt_fst 0)
    · simp only [hj, if_false]
      exact hc.contDiffAt_fst _
  · have hd := fun i ↦ (hc.contDiffAt_fst i).differentiableAt (by simp)
    have hrate : ∀ i, (arctanRate n (p.1.1.1 0) ((value (arctanStructured σ h) p).1 i)).1 j =
        ((value σ q).1 i).1 j := fun i ↦ by
      rw [hv, arctanRate_tanRate]
    simp only [← hrate]
    rw [hpos]
    by_cases hj : Equiv.swap 0 (n + 1) j = 0
    · simp only [hj, if_true, arctanRate, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        swapSpace_fst, Fold.positionLinear_apply, Function.update_self, ← mul_assoc]
      rw [fderiv_arctan (hd 0), hc.apply_zero]
      simp only [_root_.smul_apply, smul_eq_mul, hc.fderiv_fst, Finset.mul_sum, one_div]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · simp only [hj, if_false, arctanRate, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        swapSpace_fst, Fold.positionLinear_apply, ne_eq, not_false_eq_true,
        Function.update_of_ne]
      exact hc.fderiv_fst _ w

end Critical

variable {d m : ℕ} {P : Type} [TopologicalSpace P] [T2Space P] {r c : ℕ} {k : Fin (d + 1) → ℕ}
  {D : MovingGrid P k} {μ : (Fin d → ℝ) × P → ℝ}
  {o : Option (Fin m)} {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))

/-- The positions of a vector of finitely many coordinates. -/
theorem inclLinear_fst_apply {n N : ℕ} (e : (Fin N → ℝ) × (Fin n → ℝ)) (j : ℕ) :
    (inclLinear n N e).1 j = if h : j < N then e.1 ⟨j, h⟩ else 0 := by
  by_cases h : j < N <;> simp [inclLinear, h]

variable {B : C(P, FramingSpace r (d + 1))}

omit [T2Space P] in
/-- The positions of the point of a model. -/
theorem point_profilePatches_fst
    (i : Fin (profilePatches (timedRows B) μ (modelForm B c) D (standardFrame d P) o).num)
    (q : Coord (d + 1) × P) (j : ℕ) :
    ((profilePatches (timedRows B) μ (modelForm B c) D (standardFrame d P) o).point i q).1 j =
      if hj : 0 < j ∧ j ≤ d + 1 then Real.arctan (q.1 ⟨j - 1, by omega⟩) else 0 := by
  refine (inclLinear_fst_apply (N := d + 1 + 1) ((profilePatches (timedRows B) μ (modelForm B c) D
    (standardFrame d P) o).param i q) j).trans ?_
  rcases j with _ | j
  · simp [Patches.markPoint]
  · by_cases hj : j < d + 1
    · rw [dif_pos (by omega), dif_pos ⟨Nat.succ_pos j, by omega⟩]
      rfl
    · rw [dif_neg (by omega), dif_neg (by omega)]

variable {tag : C(Coord (d + 1) × P, Fin (d + 1) → Coord (d + 1))}
  (h : IsProfileModel D (timedRows B) μ (modelForm B c) (standardFrame d P) o)

/-- **The families of profile models are in the band.** -/
theorem isInBand_family :
    IsInBand (h.family tag.continuous.continuousOn g (a := a)).family := by
  obtain ⟨R₀, hR₀⟩ := (isCompact_range (f := fun s : Canon.TopologicalSimplex a.len ↦
    ‖((fun r ↦ D.lo r 0 (g s)), fun r ↦ D.hi r (Fin.last _) (g s))‖) (by fun_prop)).bddAbove
  obtain ⟨R, hR⟩ := h.exists_norm_le
    ((isCompact_closedBall (0 : Coord (d + 1)) R₀).prod (isCompact_range g.continuous))
  refine ⟨Real.arctan R, Real.arctan_lt_pi_div_two R, fun p hp ↦ ?_⟩
  obtain ⟨i, u, hu, he⟩ := (h.isPlaced.mem_total_family_iff g p).1 hp
  have hR₀' := hR₀ ⟨p.2, rfl⟩
  have hu' : ‖u‖ ≤ R := hR (u, g p.2) ⟨mem_closedBall_zero_iff.2 <| by
    refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hR₀')).2 fun r ↦ ?_
    obtain ⟨hlo, hhi⟩ : _ ∧ _ := hu r
    obtain ⟨h₁, h₂⟩ := norm_prod_le_iff.1 hR₀'
    refine abs_le.2 ⟨le_trans ?_ hlo.le, hhi.le.trans ?_⟩
    · exact neg_le.1 (((neg_le_abs _).trans (norm_le_pi_norm
        (fun r ↦ D.lo r 0 (g p.2)) r)).trans h₁)
    · exact ((le_abs_self _).trans (norm_le_pi_norm
        (fun r ↦ D.hi r (Fin.last _) (g p.2)) r)).trans h₂, p.2, rfl⟩
  have hlast : |u (Fin.last d)| ≤ R := (norm_le_pi_norm u (Fin.last d)).trans hu'
  rw [← he, point_profilePatches_fst, dif_pos (by omega)]
  obtain ⟨hl, hr⟩ := abs_le.1 hlast
  refine abs_le.2 ⟨?_, Real.arctan_mono hr⟩
  rw [← Real.arctan_neg]
  exact Real.arctan_mono hl

omit [T2Space P] in
/-- The rows of a framing without last component do not see the last coordinate. -/
theorem timedRows_single_last {p : P} (hB : ∀ i, (B p).1 i (Fin.last d) = 0) (s : ℝ) :
    timedRows B p (Pi.single (Fin.last d) s) = 0 := by
  funext j
  simp only [CobordismGeneral.Generation.timedRows_apply,
    CobordismGeneral.Generation.timedRow_apply]
  split_ifs <;> simp [dotProduct_single, hB]

omit [T2Space P] in
/-- Its form is the square of the last coordinate there. -/
theorem modelForm_single_last {p : P} (hB : ∀ i, (B p).1 i (Fin.last d) = 0) (s : ℝ)
    (v : Coord (d + 1)) :
    modelForm B c p (Pi.single (Fin.last d) s) v = s * v (Fin.last d) := by
  have h0 : CobordismGeneral.Generation.frameProjection (B p).1 (Pi.single (Fin.last d) s) = 0 :=
    CobordismGeneral.Generation.frameProjection_eq_zero_of_rows <| funext fun i ↦ by
      simp [CobordismGeneral.Generation.framingRows, Matrix.mulVec, dotProduct_single, hB]
  simp only [CobordismGeneral.Generation.modelForm_apply,
    CobordismGeneral.Generation.modelBilin_apply, h0, sub_zero]
  simp [single_dotProduct, dotProduct_single, hB]

omit [T2Space P] in
/-- The times of a level model rise by the square of the last coordinate. -/
theorem profileTimes_level {p : P} (hB : ∀ i, (B p).1 i (Fin.last d) = 0) (u : Coord (d + 1)) :
    profileTimes (timedRows B) μ (modelForm B c) (Function.update u (Fin.last d) 0, p) =
      Function.update (profileTimes (timedRows B) μ (modelForm B c) (u, p)) (Fin.last d)
        (profileTimes (timedRows B) μ (modelForm B c) (u, p) (Fin.last d) -
          u (Fin.last d) ^ 2) := by
  set w := Function.update u (Fin.last d) 0 with hw
  have hu : u = w + Pi.single (Fin.last d) (u (Fin.last d)) := by
    funext j
    rcases eq_or_ne j (Fin.last d) with rfl | hj <;> simp [w, *]
  have hrow : timedRows B p u = timedRows B p w := by
    conv_lhs => rw [hu, map_add, timedRows_single_last hB, add_zero]
  have hform : modelForm B c p u u = modelForm B c p w w + u (Fin.last d) ^ 2 := by
    conv_lhs => rw [hu]
    have hcomm : modelForm B c p w (Pi.single (Fin.last d) (u (Fin.last d))) = 0 := by
      rw [CobordismGeneral.Generation.modelForm_apply,
        CobordismGeneral.Generation.modelBilin_comm,
        ← CobordismGeneral.Generation.modelForm_apply, modelForm_single_last hB]
      simp [w]
    simp only [map_add, _root_.add_apply, hcomm, modelForm_single_last hB]
    simp [w, sq]
  funext j
  cases j using Fin.lastCases with
  | last =>
    simp only [Function.update_self, profileTimes_last, hrow, hform]
    ring
  | cast j =>
    rw [Function.update_of_ne (Fin.castSucc_lt_last j).ne, profileTimes_castSucc,
      profileTimes_castSucc]
    exact (congrFun hrow j).symm

omit [T2Space P] in
/-- **A point under the change and the one on the wall below it.** -/
theorem point_eq_arctanPlace_iff {p : P} (hB : ∀ i, (B p).1 i (Fin.last d) = 0)
    (i : Fin (profilePatches (timedRows B) μ (modelForm B c) D (standardFrame d P) o).num)
    (u : Coord (d + 1)) (z : Bordism.Ambient (d + 1)) :
    (profilePatches (timedRows B) μ (modelForm B c) D (standardFrame d P) o).point i (u, p) =
        arctanPlace d z ↔
      u (Fin.last d) = z.1 0 ∧
        (profilePatches (timedRows B) μ (modelForm B c) D (standardFrame d P) o).point i
          (Function.update u (Fin.last d) 0, p) = arctanPlace d (collarShear d z) := by
  have hlast : (⟨d + 1 - 1, by omega⟩ : Fin (d + 1)) = Fin.last d := Fin.ext (by simp)
  have hother : ∀ j, j ≠ d + 1 →
      ((profilePatches (timedRows B) μ (modelForm B c) D (standardFrame d P) o).point i
        (Function.update u (Fin.last d) 0, p)).1 j =
      ((profilePatches (timedRows B) μ (modelForm B c) D (standardFrame d P) o).point i
        (u, p)).1 j ∧ (arctanPlace d (collarShear d z)).1 j = (arctanPlace d z).1 j := fun j hj ↦ by
    constructor
    · rw [point_profilePatches_fst, point_profilePatches_fst]
      refine dite_congr rfl (fun h' ↦ congrArg Real.arctan (Function.update_of_ne (fun e ↦ hj ?_)
        _ _)) fun _ ↦ rfl
      have := congrArg Fin.val e
      simp at this
      omega
    · rcases eq_or_ne j 0 with rfl | h₀
      · simp [arctanPlace_zero, collarShear, Function.update_of_ne]
      · simp [arctanPlace_of_ne d _ h₀ hj, collarShear, h₀]
  have hwall : ((profilePatches (timedRows B) μ (modelForm B c) D (standardFrame d P) o).point i
      (Function.update u (Fin.last d) 0, p)).1 (d + 1) =
        (arctanPlace d (collarShear d z)).1 (d + 1) := by
    rw [point_profilePatches_fst, dif_pos (by omega), hlast, arctanPlace_last]
    simp [collarShear]
  have htime : ∀ v, ((profilePatches (timedRows B) μ (modelForm B c) D (standardFrame d P)
      o).point i (v, p)).2 = profileTimes (timedRows B) μ (modelForm B c) (v, p) := fun _ ↦ rfl
  constructor
  · intro he
    have hu : u (Fin.last d) = z.1 0 := Real.arctan_injective <| by
      have := congrArg (fun e : Bordism.Ambient (d + 1) ↦ e.1 (d + 1)) he
      simp only [point_profilePatches_fst, arctanPlace_last] at this
      rw [dif_pos (by omega), hlast] at this
      exact this
    refine ⟨hu, Prod.ext (funext fun j ↦ ?_) ?_⟩
    · rcases eq_or_ne j (d + 1) with rfl | hj
      · exact hwall
      · rw [(hother j hj).1, (hother j hj).2, he]
    · rw [htime, profileTimes_level hB, ← htime, he, hu]
      rfl
  · rintro ⟨hu, he⟩
    refine Prod.ext (funext fun j ↦ ?_) ?_
    · rcases eq_or_ne j (d + 1) with rfl | hj
      · rw [point_profilePatches_fst, dif_pos (by omega), hlast, arctanPlace_last]
        exact congrArg Real.arctan hu
      · rw [← (hother j hj).1, ← (hother j hj).2, he]
    · have := congrArg Prod.snd he
      rw [htime, profileTimes_level hB] at this
      rw [htime]
      funext j
      have hj := congrFun this j
      rcases eq_or_ne j (Fin.last d) with rfl | hne
      · simpa [collarShear, hu] using hj
      · simpa [collarShear, hne] using hj

omit [T2Space P] in
/-- The positions of the derivative of a point of a model along a coordinate. -/
theorem inclLinear_fderiv_markPoint (u : Coord (d + 1)) (j : Fin (d + 1)) (T : Coord (d + 1)) :
    (inclLinear (d + 1) (d + 1 + 1)
      (fderiv ℝ (Patches.markPoint 0) u (Pi.single j 1), T)).1 =
        Pi.single ((j : ℕ) + 1) (1 / (1 + u j ^ 2)) := by
  have hd : HasFDerivAt (Patches.markPoint (n := d + 1) 0) (ContinuousLinearMap.pi
      (Fin.cons (0 : Coord (d + 1) →L[ℝ] ℝ) fun j ↦
        (1 / (1 + u j ^ 2)) • ContinuousLinearMap.proj j)) u :=
    hasFDerivAt_pi.2 fun j ↦ by
      cases j using Fin.cases with
      | zero => simpa [Patches.markPoint] using hasFDerivAt_const (0 : ℝ) u
      | succ j =>
        simpa [Patches.markPoint] using
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) j).hasFDerivAt.arctan
  funext i
  rw [inclLinear_fst_apply, hd.fderiv]
  rcases i with _ | i
  · simp
  · by_cases hi : i < d + 1
    · rw [dif_pos (by omega)]
      simp only [ContinuousLinearMap.coe_pi', show (⟨i + 1, by omega⟩ : Fin (d + 1 + 1)) =
        Fin.succ ⟨i, hi⟩ from rfl, Fin.cons_succ]
      rcases eq_or_ne (⟨i, hi⟩ : Fin (d + 1)) j with rfl | hne
      · simp
      · simp [hne, show i ≠ j from fun e ↦ hne (Fin.ext e), Pi.single_eq_of_ne]
    · rw [dif_neg (by omega), Pi.single_eq_of_ne (by omega)]

/-- The frame of a pullback of a model. -/
theorem value_arctanStructured_family {hb} (p : (arctanStructured
    (h.family tag.continuous.continuousOn g (a := a)) hb).family.total) {i} {u : Coord (d + 1)}
    (hu : (u, g p.1.2) ∈ (profilePatches (timedRows B) μ (modelForm B c) D (standardFrame d P)
      o).dom i)
    (he : (profilePatches (timedRows B) μ (modelForm B c) D (standardFrame d P) o).point i
      (u, g p.1.2) = arctanPlace d p.1.1) (j : Fin (d + 1)) :
    (value (arctanStructured (h.family tag.continuous.continuousOn g (a := a)) hb) p).1 j =
      tanRate d (p.1.1.1 0) (inclLinear (d + 1) (d + 1 + 1)
        (fderiv ℝ (Patches.markPoint 0) u (Pi.single j 1),
          profileDeriv (timedRows B) μ (modelForm B c) (u, g p.1.2) (Pi.single j 1))) := by
  show tanRate d _ ((value (h.family tag.continuous.continuousOn g (a := a))
    ⟨arctanPoint d p.1, _⟩).1 j) = _
  unfold IsProfileModel.family
  rw [CobordismGeneral.Sites.value_labelled h.isPlaced _ g ⟨arctanPoint d p.1, _⟩ hu he]
  simp only [Patches.deriv]
  rw [show fibreDeriv (fun q ↦ (Patches.markPoint 0 q.1,
      profileTimes (timedRows B) μ (modelForm B c) q)) (u, g (arctanPoint d p.1).2) = _ from
    (CobordismGeneral.Generation.hasFDerivAt_profileParam h.smooth
      (u, g (arctanPoint d p.1).2)).fderiv]
  rfl

include h in
/-- **Level models have a standard collar after the pullback.** -/
theorem hasCollar_arctanStructured_family {hb} (hB : ∀ s i, (B (g s)).1 i (Fin.last d) = 0) :
    HasCollar (arctanStructured (h.family tag.continuous.continuousOn g (a := a)) hb) := by
  set A := profilePatches (timedRows B) μ (modelForm B c) D (standardFrame d P) o
  have hmem : ∀ z : Point (d + 1) a.len, z ∈ (arctanStructured
      (h.family tag.continuous.continuousOn g (a := a)) hb).family.total ↔
        ∃ i u, (u, g z.2) ∈ A.dom i ∧ A.point i (u, g z.2) = arctanPlace d z.1 := fun z ↦
    (Set.ext_iff.1 (total_arctanFamily _ hb) z).trans (h.isPlaced.mem_total_family_iff g _)
  refine { frame_tangent := fun p hp j ↦ ?_, frame_normal := fun p hp ↦ ?_,
           product := fun p hp ↦ ?_ }
  all_goals
    obtain ⟨i, u, hu, he⟩ := (hmem p.1).1 p.2
    have hu0 : u (Fin.last d) = 0 :=
      ((point_eq_arctanPlace_iff (hB _) i u _).1 he).1.trans hp
  · rw [value_arctanStructured_family g h p hu he, hp]
    have hj : d + 1 ≠ ((j.castSucc : Fin (d + 1)) : ℕ) + 1 := by
      simp only [Fin.val_castSucc]
      omega
    simp only [tanRate, LinearMap.comp_apply, Fold.positionLinear_apply, Function.update_self,
      ContinuousLinearMap.coe_coe, swapSpace_fst, Equiv.swap_apply_left,
      inclLinear_fderiv_markPoint, Pi.single_eq_of_ne hj, mul_zero]
  · refine ⟨1, one_pos, ?_⟩
    rw [value_arctanStructured_family g h p hu he, hp]
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · rcases eq_or_ne j 0 with rfl | hj
      · simp [tanRate, Fold.positionLinear_apply, inclLinear_fderiv_markPoint, hu0]
      · simp [tanRate, Fold.positionLinear_apply, inclLinear_fderiv_markPoint, hj,
          Pi.single_eq_of_ne, Equiv.swap_apply_eq_iff]
    · show profileDeriv (timedRows B) μ (modelForm B c) (u, g p.1.2) (Pi.single (Fin.last d) 1)
        j = 0
      cases j using Fin.lastCases with
      | last =>
        rw [CobordismGeneral.Generation.profileDeriv_last, timedRows_single_last (hB _), map_zero,
          modelForm_single_last (hB _)]
        have : modelForm B c (g p.1.2) u (Pi.single (Fin.last d) 1) =
            modelForm B c (g p.1.2) (Pi.single (Fin.last d) 1) u := by
          simp only [CobordismGeneral.Generation.modelForm_apply]
          exact CobordismGeneral.Generation.modelBilin_comm _ _ _ _
        rw [this, modelForm_single_last (hB _), hu0]
        simp [hu0]
      | cast j =>
        rw [CobordismGeneral.Generation.profileDeriv_castSucc, timedRows_single_last (hB _)]
        rfl
  · have hbox : IsOpen (timeParam ⁻¹' (D.grid g).box : Set (Point (d + 1) a.len)) :=
      (D.grid g).isOpen_box.preimage continuous_timeParam
    have hpbox : (p : Point (d + 1) a.len) ∈
        (timeParam ⁻¹' (D.grid g).box : Set (Point (d + 1) a.len)) :=
      (h.family tag.continuous.continuousOn g (a := a)).family.isBordismFamily_total.mem_box
        (arctanPoint d p.1) ((Set.ext_iff.1 (total_arctanFamily _ hb) _).1 p.2)
    filter_upwards [hbox.eventually_mem hpbox,
      (tendsto_collarShear d hp).eventually (hbox.eventually_mem hpbox)] with z hz hz'
    rw [hmem, hmem]
    constructor
    · rintro ⟨i, v, -, hv⟩
      have hw := ((point_eq_arctanPlace_iff (hB _) i v z.1).1 hv).2
      refine ⟨i, _, ?_, hw⟩
      show profileTimes _ _ _ _ ∈ D.span _
      rw [show profileTimes (timedRows B) μ (modelForm B c)
        (Function.update v (Fin.last d) 0, g z.2) = (collarShear d z.1).2 from
          congrArg Prod.snd hw]
      exact hz'
    · rintro ⟨i, w, -, hw⟩
      have hw0 : w (Fin.last d) = 0 := ((point_eq_arctanPlace_iff (hB _) i w _).1 hw).1.trans
        (by simp [collarShear])
      have hv : A.point i (Function.update w (Fin.last d) (z.1.1 0), g z.2) =
          arctanPlace d z.1 :=
        (point_eq_arctanPlace_iff (hB _) i _ z.1).2 ⟨Function.update_self .., by
          rwa [Function.update_idem, ← hw0, Function.update_eq_self]⟩
      refine ⟨i, _, ?_, hv⟩
      show profileTimes _ _ _ _ ∈ D.span _
      rw [show profileTimes (timedRows B) μ (modelForm B c)
        (Function.update w (Fin.last d) (z.1.1 0), g z.2) = z.1.2 from congrArg Prod.snd hv]
      exact hz

end CobordismProgram.Collar
