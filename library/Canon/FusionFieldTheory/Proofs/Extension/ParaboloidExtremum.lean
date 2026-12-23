/-
Sheared paraboloids among the families with one extremum.
-/
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.ShearedMembers
import Canon.CobordismGeneral.Values.Proofs.Reverse.Family
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Part
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Standard
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Model

/-!
# Sheared paraboloids are extrema

A family whose points are those of a paraboloid over the plane, its first time half of the first
position, has one critical point of the last time: a minimum or a maximum by the sign of the
height. The sheared moving cap at its first stage is such a family, and so is its reflection in
the last time.

## Main definitions

* `FusionFieldTheory.Extension.paraboloidPoint`: the points of the sheared paraboloid.

## Main results

* `FusionFieldTheory.Extension.isExtremumAt_of_paraboloid`: such families are extrema.
* `FusionFieldTheory.Extension.mem_total_shearBox_capMember_zero`: the sheared moving cap.
* `FusionFieldTheory.Extension.mem_total_reverseFamily_shearBox_capMember_zero`: its reflection.
-/

open CategoryTheory Set Function Canon Canon.Bordism
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismGeneral.Values
open scoped ContDiff Matrix unitInterval

noncomputable section

namespace FusionFieldTheory.Extension

variable {k : Fin 2 → ℕ} {a : SimplexCategory} {ε : ℝ}

/-- The point of the sheared paraboloid of height `ε` over a point of the plane. -/
def paraboloidPoint (ε : ℝ) (y : Fin 2 → ℝ) : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (y, ![y 0 / 2, ε * (y ⬝ᵥ y - 1)])

/-- **A sheared paraboloid is a family with an extremum of its sign.** -/
theorem isExtremumAt_of_paraboloid (hε : ε = 1 ∨ ε = -1)
    (τ : StructuredFamily (fieldStructure labelType) 1 k a)
    (ht : ∀ p, p ∈ τ.family.total ↔
      ∃ y, y ⬝ᵥ y < 3 / 2 ∧ inclLinear 2 2 (paraboloidPoint ε y) = p.1)
    {θ : ∀ i, Fin (k i + 1) →o Fin 2}
    (hθ : ∀ s i, CobordismLow.Sites.slot (τ.family.intervals i) (![0, -ε] i) s = θ i) :
    CobordismLow.Sites.IsExtremumAt ε univ (0 : Fin 1) θ τ := by
  let F : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → ℝ :=
    fun q ↦ -ε + (ε • CobordismLow.Sites.dotForm) q.1 q.1
  have hdot : ∀ y : Fin 2 → ℝ, y ⬝ᵥ y = CobordismLow.Sites.dotForm y y := fun y ↦ by
    simp [CobordismLow.Sites.dotForm_apply, dotProduct, Fin.sum_univ_two]
  have hsm : ContDiff ℝ ∞ (paraboloidPoint ε) := by
    refine contDiff_id.prodMk (contDiff_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
    · simpa using (contDiff_apply ℝ ℝ (0 : Fin 2)).div_const 2
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, dotProduct]
      fun_prop
  have hφ : CobordismLow.Sites.IsPatchOf τ.family.total univ
      {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len | q.1 ⬝ᵥ q.1 < 3 / 2}
      (fun q ↦ paraboloidPoint ε q.1) := by
    refine ⟨isOpen_lt (by unfold dotProduct; fun_prop) continuous_const,
      (IsSmoothAlongFibres.of_contDiff hsm).mono fun _ _ ↦ trivial,
      fun q _ q' _ e ↦ Prod.ext (congrArg (fun z ↦ z.1.1) e) ((congrArg Prod.snd e :)),
      fun q _ ↦ ?_, Set.ext fun p ↦ ?_⟩
    · refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
      have h1 : fderiv ℝ (fun y ↦ (paraboloidPoint ε y).1) q.1 v = 0 := by
        rw [fderiv.fst (hsm.differentiable (by simp) _)]
        exact congrArg Prod.fst hv
      rwa [show (fun y ↦ (paraboloidPoint ε y).1) = id from rfl, fderiv_id] at h1
    · rw [univ_inter, ht]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q.1, hq, (congrArg Prod.fst (inclPoint_eq (paraboloidPoint ε q.1, q.2))).symm⟩
      · rintro ⟨y, hy, he⟩
        exact ⟨(y, p.2), hy, (inclPoint_eq _).trans (Prod.ext he rfl)⟩
  have hF : IsSmoothAlongFibres F univ :=
    (IsSmoothAlongFibres.of_contDiff
      (contDiff_const.add ((ε • CobordismLow.Sites.dotForm).contDiff.clm_apply contDiff_id))).mono
        fun _ _ ↦ trivial
  have hval : ∀ q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len,
      (paraboloidPoint ε q.1).2 1 = F q := fun q ↦ by
    simp [paraboloidPoint, F, ← hdot]
    ring
  have hform : CobordismLow.Sites.IsExtremumForm ε τ.family.total univ :=
    ⟨2, _, _, F, hφ, hF, fun q v hv ↦ by
      show 0 < ε * fderiv ℝ (fderiv ℝ fun w ↦ -ε + (ε • CobordismLow.Sites.dotForm) w w) q.1 v v
      rw [CobordismLow.Sites.QuadraticData.fderiv_fderiv_form, add_apply, add_apply,
        ContinuousLinearMap.flip_apply, smul_apply, smul_apply, smul_eq_mul, mul_add]
      have := CobordismLow.Sites.dotForm_self_pos hv
      rcases hε with rfl | rfl <;> nlinarith, fun q _ ↦ hval q⟩
  let e₀ : Ambient 2 := inclLinear 2 2 (paraboloidPoint ε 0)
  have hcentre : ∀ s, CobordismLow.Sites.IsCentre τ e₀ s := fun s ↦ by
    refine (CobordismLow.Sites.isCentre_iff (q := ((0 : Fin 2 → ℝ), s)) hφ hF (fun q _ ↦ hval q)
      (by norm_num : (0 : Fin 2 → ℝ) ⬝ᵥ 0 < 3 / 2)).2 ?_
    show fderiv ℝ (fun w ↦ -ε + (ε • CobordismLow.Sites.dotForm) w w) 0 = 0
    rw [(CobordismLow.Sites.QuadraticData.hasFDerivAt_form _ _ _).fderiv]
    simp
  have hτ : CobordismLow.Sites.IsExtremum τ ε := ⟨hform, fun s ↦ ⟨_, hcentre s⟩⟩
  refine ⟨hτ, fun _ _ _ _ ↦ mem_univ _, fun s ↦ ?_, fun s i ↦ ?_⟩
  · rw [← hτ.eq_centre (hcentre s)]
    obtain ⟨β, hβ⟩ := mem_iUnion.1 (hcentre s).1
    rwa [Subsingleton.elim β 0] at hβ
  · rw [← hτ.eq_centre (hcentre s), ← hθ s i]
    congr 1
    fin_cases i <;> simp [e₀, paraboloidPoint, inclLinear]

/-- The points of the first moving cap, sheared: the sheared paraboloid of height one. -/
theorem mem_total_shearBox_capMember_zero
    (p : Point 2 a.len) :
    p ∈ (shearBox (capMember (n := 1) (a := a) (ContinuousMap.const _ 0))
        (isCapLike_capMember _)).family.total ↔
      ∃ y, y ⬝ᵥ y < 3 / 2 ∧ inclLinear 2 2 (paraboloidPoint 1 y) = p.1 := by
  let c := ContinuousMap.const (Canon.TopologicalSimplex a.len) (0 : I)
  have hh : ∀ x, capHeight (0 : ℝ) x = x - 1 := fun x ↦ by simp [capHeight]
  have hd : ∀ y, capHeight ((0 : I) : ℝ) (squareSum y) < 1 / 2 ↔ y ⬝ᵥ (y : Fin 2 → ℝ) < 3 / 2 :=
    fun y ↦ by
      rw [Icc.coe_zero, hh, show squareSum y = y ⬝ᵥ y from rfl]
      constructor <;> intro h <;> linarith
  have hpt : ∀ y : Fin 2 → ℝ, liftTime (cutDir 0) (1 / 2)
      (inclLinear 2 2 (capPosition (y, (0 : I)), capTimes (y, (0 : I)))) =
        inclLinear 2 2 (paraboloidPoint 1 y) := fun y ↦ by
    refine Prod.ext ?_ (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
    · funext i
      by_cases h : i ≤ 1 <;>
        simp [paraboloidPoint, inclLinear, capPosition, capScale, squareSum, h]
    all_goals simp [paraboloidPoint, liftTime_snd, inclLinear, capPosition, capScale, capTimes, hh,
        cutDir, squareSum, -one_div] <;> ring
  refine (mem_total_liftFamily (isCapLike_capMember c).isLiftable).trans ?_
  rw [show liftPoint (cutDir 0) (-halfShear a.len) p =
    (liftTime (cutDir 0) (-(1 / 2)) p.1, p.2) from rfl]
  constructor
  · rintro ⟨hp, -⟩
    obtain ⟨i, y, hy, he⟩ := ((isPlaced_cap 1).mem_total_family_iff c _).1 hp
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine ⟨y, (hd y).1 hy, (hpt y).symm.trans ?_⟩
    rw [show inclLinear 2 2 (capPosition (y, (0 : I)), capTimes (y, (0 : I))) =
      liftTime (cutDir 0) (-(1 / 2)) p.1 from he, liftTime_neg']
  · rintro ⟨y, hy, he⟩
    refine ⟨((isPlaced_cap 1).mem_total_family_iff c _).2 ⟨(0 : Fin 1), y, (hd y).2 hy, ?_⟩,
      fun i ↦ ?_⟩
    · change inclLinear 2 2 (capPosition (y, (0 : I)), capTimes (y, (0 : I))) =
        liftTime (cutDir 0) (-(1 / 2)) p.1
      rw [← he, ← hpt, liftTime_neg]
    · change p.1.2 i ∈ Ioo (capLo i 0) (capLo i 1 + 1)
      rw [← he]
      have h0 : y 0 * y 0 ≤ y ⬝ᵥ y :=
        Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (y j)) (Finset.mem_univ 0)
      have h1 := squareSum_nonneg y
      rw [squareSum] at h1
      rw [show y ⬝ᵥ y = y 0 * y 0 + y 1 * y 1 by simp [dotProduct, Fin.sum_univ_two]] at hy h0 h1
      fin_cases i
      · change (paraboloidPoint 1 y).2 0 ∈
          Ioo (capLo (Fin.last 0).castSucc 0) (capLo (Fin.last 0).castSucc 1 + 1)
        simp only [capLo, Fin.lastCases_castSucc]
        simp [paraboloidPoint]
        constructor <;> nlinarith
      · change (paraboloidPoint 1 y).2 1 ∈ Ioo (capLo (Fin.last 1) 0) (capLo (Fin.last 1) 1 + 1)
        simp only [capLo, Fin.lastCases_last]
        simp [paraboloidPoint]
        constructor <;> linarith

/-- The reflected sheared cap: the sheared paraboloid of height minus one. -/
theorem mem_total_reverseFamily_shearBox_capMember_zero (p : Point 2 a.len) :
    p ∈ (reverseFamily (Fin.last 1) (shearBox (capMember (n := 1) (a := a)
        (ContinuousMap.const _ 0))
        (isCapLike_capMember _)).family).total ↔
      ∃ y, y ⬝ᵥ y < 3 / 2 ∧ inclLinear 2 2 (paraboloidPoint (-1) y) = p.1 := by
  have h : ∀ y, reflectTimes (Fin.last 1) (inclLinear 2 2 (paraboloidPoint 1 y)) =
      inclLinear 2 2 (paraboloidPoint (-1) y) := fun y ↦ by
    refine Prod.ext ?_ (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
    · funext i
      by_cases hi : i ≤ 1 <;> simp [paraboloidPoint, inclLinear, hi]
    all_goals simp [paraboloidPoint, inclLinear, timeSign]
  rw [mem_total_reverseFamily, mem_total_shearBox_capMember_zero]
  refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
  rw [← h]
  exact ⟨fun e ↦ (congrArg (reflectTimes (Fin.last 1)) e).trans (reflectTimes_reflectTimes _ _),
    fun e ↦ (reflectTimes_reflectTimes _ _).symm.trans (congrArg (reflectTimes (Fin.last 1)) e)⟩

end FusionFieldTheory.Extension
