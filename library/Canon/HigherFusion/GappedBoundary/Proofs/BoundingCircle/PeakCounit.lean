import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.TentUnit
import Canon.Bridge.Proofs.HigherCat.InvertibleEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.StraightSteps

/-!
# The peak is the counit of the planar steps

The counit of the planar steps has the type of the planar grid of the peak `1/2 - x²`, and the
planar map of the standard point, read along the first coordinate, sends that grid to the peak,
which is joined to the arm opening to the left with product ends. The object of the standard
point is joined to the point.

## Main definitions

* `HigherFusion.Arm.endPoint`: the origin with a frame of the turning point.

## Main results

* `Canon.Bordism.IsSketch.one_sub`: sketches seen upside down.
* `HigherFusion.Arm.exists_planarCounit_grid`: the counit goes to the arm opening to the left.
* `HigherFusion.Arm.π₀_mk_shearObject_endPoint`: the standard point goes to the point.
-/

open CategoryTheory Bundle Simplicial Opposite Set
open scoped ContDiff Topology

noncomputable section

namespace Canon.Bordism

/-- A sketch over levels symmetric about one half is a sketch upside down. -/
theorem IsSketch.one_sub {r : ℕ} {k : Fin (r + 2 + 0) → ℕ} {q : ℝ → ℝ}
    {C : ∀ i, Fin (k i + 1) → ℝ} (h : IsSketch q C)
    (hC : ∀ j, C (planarSnd 0 r) (Fin.rev j) = 1 - C (planarSnd 0 r) j) :
    IsSketch (fun t ↦ 1 - q t) C where
  monotone := h.monotone
  regular t ht j hj := by
    rw [deriv_const_sub, neg_ne_zero]
    refine h.regular t ht (Fin.rev j) ?_
    rw [hC, ← abs_neg]
    convert hj using 2
    ring
  side i := (h.side i).symm.imp
    (fun h' t ht j ↦ by have := h' t ht (Fin.rev j); rw [hC] at this; linarith)
    (fun h' t ht j ↦ by have := h' t ht (Fin.rev j); rw [hC] at this; linarith)

end Canon.Bordism

namespace HigherFusion.Arm

open HigherCat HigherBord CobordismProgram CobordismProgram.Fold Canon Canon.Bordism BdryChart
open Real (smoothTransition)
open HigherCat.Bridge (π₀_mk_app_eq)

/-- The origin with the frame of the turning point at a time. -/
def endPoint (τ : ℝ) : FramedPoints 2 where
  points := {0}
  eventually_zero x hx := ⟨0, fun j _ ↦ by rw [Finset.mem_singleton.1 hx]; rfl⟩
  frame _ := turnChart.basis (τ, 0)
  linearIndependent _ _ := turnChart.linearIndependent_basis _

/-- The standard frame. -/
theorem frame_endPoint_one (x : ℕ → ℝ) :
    (endPoint 1).frame x = ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] := by
  simp [endPoint, turnChart, turnBasis]

/-- The peak with its ends among the parameters. -/
theorem isBordism_peakChart :
    ((chart (-1) (show (-1 : ℝ) * -1 = 1 by norm_num)).at_ 0).IsBordism tentInts tentInts :=
  isBordism_at _ 0 ⟨le_rfl, zero_le_one⟩ fun j => by
    fin_cases j
    · exact Or.inr (show (1 : ℝ) / 4 < 1 / 2 by norm_num)
    · exact Or.inl (show (1 : ℝ) / 2 < 3 / 4 by norm_num)

/-- The points of the peak. -/
theorem peakChart_pos (τ : ℝ) (q : Fin 3 → ℝ) :
    ((chart (-1) (show (-1 : ℝ) * -1 = 1 by norm_num)).at_ 0).pos (τ, q) =
      (fun _ => q 0, ![1 / 2 - q 0 ^ 2, q 1, q 2]) := by
  simp [BdryChart.at_, chart, pos, denomAt, sub_eq_add_neg]

/-- The bases of the peak. -/
theorem peakChart_basis (τ : ℝ) (q : Fin 3 → ℝ) (i : Fin 3) :
    ((chart (-1) (show (-1 : ℝ) * -1 = 1 by norm_num)).at_ 0).basis (τ, q) i =
      Pi.single i 1 := by
  fin_cases i <;> simp [BdryChart.at_, chart, basis]

/-- The peak over the topological simplex. -/
def peakFamily : StructuredFamily (framingStructure 3) 1 (fun i ↦ (arrowLevel i).len) ⦋0⦌ :=
  BdryChart.restrict isBordism_peakChart

/-- **The peak is joined to the arm opening to the left.** -/
theorem π₀_mk_peakFamily :
    SSet.π₀.mk (X := (Canon.PBordFr 3).obj (⟨1⟩, op arrowLevel)) peakFamily =
      SSet.π₀.mk mirrorArcFamily := by
  have h : (BdryChart.bordism isBordism_peakChart fun _ : Fin 1 => (0 : ℝ)) =
      BdryChart.bordism (isBordism_arm (show (-1 : ℝ) * -1 = 1 by norm_num)) fun _ => 0 := by
    refine BdryChart.bordism_eq_bordism _ _ _ _ (by rw [moving_zero, moving_zero]) (Equiv.refl _)
      fun s p _ => ?_
    simp only [ExtSimplex.stepTime_zero, Equiv.refl_apply]
    refine ⟨rfl, fun i => congrArg _ ?_⟩
    simp only [BdryChart.frame, deriv_at]
    rfl
  exact π₀_mk_app_eq ((framedRestrict 3 1 (op arrowLevel))) ((congrArg SSet.π₀.mk h).trans
    ((π₀_mk_bordism_eq (isBordism_arm _)).trans (congrArg SSet.π₀.mk (bordism_arm_one _))))

/-- The centres of the grid of the parabola. -/
def parabolaCentres : ∀ i : Fin (2 + 2 + 0), Fin ((squareIndex 2 1 1 i).len + 1) → ℝ := fun i p ↦
  if (i : ℕ) = 0 then (if (p : ℕ) = 0 then -2 else 2)
  else if (i : ℕ) = 1 then (if (p : ℕ) = 0 then 1 / 8 else 7 / 8) else 1 / 2

/-- A moving parabola is a sketch. -/
theorem isSketch_parabola {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsSketch (fun t ↦ 1 / 2 + (t - (1 - τ)) ^ 2) fun i p ↦
      (1 - τ) * walkCentres (squareIndex 2 1 1) (Bordism.seq [0, 2]) i p + τ *
          parabolaCentres i p := by
  obtain ⟨h0, h1⟩ := hτ
  refine ⟨fun i ↦ ?_, fun t _ j hj ↦ ?_, fun i ↦ Or.inl fun t ht j ↦ ?_⟩
  · refine ((monotone_walkCentres (squareIndex 2 1 1)
      (by decide : IsWalk 1 1 (Bordism.seq [2, 1, 2]) (Bordism.seq [0, 2])) i).const_mul
          (by linarith)).add
      (Monotone.const_mul ?_ h0)
    intro p q hpq
    have hpq' : (p : ℕ) ≤ (q : ℕ) := hpq
    unfold parabolaCentres
    split_ifs <;> first | (exfalso; omega) | norm_num
  · have hd : HasDerivAt (fun t : ℝ ↦ 1 / 2 + (t - (1 - τ)) ^ 2) (2 * (t - (1 - τ))) t :=
      ((((hasDerivAt_id' t).sub_const _).pow 2).const_add _).congr_deriv (by simp)
    rw [hd.deriv]
    intro he
    have ht : t - (1 - τ) = 0 := by linarith
    rw [ht] at hj
    fin_cases j <;> simp [walkCentres, parabolaCentres, planarSnd] at hj <;>
      rw [abs_lt] at hj <;> linarith [hj.1, hj.2]
  · fin_cases i <;> fin_cases j <;>
      simp [walkCentres, parabolaCentres, planarFst, planarSnd, Bordism.seq] at ht ⊢ <;>
      nlinarith [ht.1, ht.2]

/-- The moving centres are symmetric about one half. -/
theorem centres_rev (τ : ℝ) (j : Fin ((squareIndex 2 1 1 (planarSnd 0 2)).len + 1)) :
    (1 - τ) * walkCentres (squareIndex 2 1 1) (Bordism.seq [0, 2]) (planarSnd 0 2) (Fin.rev j) +
        τ * parabolaCentres (planarSnd 0 2) (Fin.rev j) =
      1 - ((1 - τ) * walkCentres (squareIndex 2 1 1) (Bordism.seq [0, 2]) (planarSnd 0 2) j +
        τ * parabolaCentres (planarSnd 0 2) j) := by
  have hl : (squareIndex 2 1 1 1).len = 1 := rfl
  fin_cases j <;> simp [walkCentres, parabolaCentres, planarSnd, Fin.rev, hl] <;> ring

/-- The grid of the peak. -/
def peakGrid : PlanarGrid 0 2 (fun i ↦ (squareIndex 2 1 1 i).len) 0 :=
  sketchGrid (fun i p ↦ ContinuousMap.const _ (parabolaCentres i p))
    (fun x ↦ 1 - (1 / 2 + x.1 ^ 2)) (by fun_prop) (ContinuousMap.const _ 0) fun _ ↦ by
      simpa using (isSketch_parabola (τ := 1) ⟨zero_le_one, le_rfl⟩).one_sub (centres_rev 1)

/-- The function of the walk of the counit is that of the unit upside down. -/
theorem walkFn_counit (t : ℝ) :
    walkFn (Bordism.seq [0, 1, 0]) 2 t = 1 - walkFn (Bordism.seq [2, 1, 2]) 2 t := by
  rw [walkFn_unit]
  simp [walkFn, heightFn, Finset.sum_range_succ, walkHeight, Bordism.seq]
  ring

/-- The grid of the peak has the type of the counit. -/
theorem π₀_mk_peakGrid :
    SSet.π₀.mk (X := (planarGrids 0 2).obj (op (squareIndex 2 1 1))) peakGrid =
      squareWalk 2 1 1 (Bordism.seq [0, 1, 0]) (Bordism.seq [0, 2]) (by decide) := by
  have hw := isSketch_walk (r := 2) (squareIndex 2 1 1)
    (by decide : IsWalk 1 1 (Bordism.seq [2, 1, 2]) (Bordism.seq [0, 2]))
  have hv := isSketch_walk (r := 2) (squareIndex 2 1 1)
    (by decide : IsWalk 1 1 (Bordism.seq [0, 1, 0]) (Bordism.seq [0, 2]))
  have hq : IsSketch (fun t : ℝ ↦ 1 - (1 / 2 + (t - 1) ^ 2))
      (walkCentres (squareIndex 2 1 1) (Bordism.seq [0, 2])) := by
    simpa using (isSketch_parabola (τ := 0) ⟨le_rfl, zero_le_one⟩).one_sub (centres_rev 0)
  have hp : IsSketch (fun t : ℝ ↦ 1 - (1 / 2 + t ^ 2)) parabolaCentres := by
    simpa using (isSketch_parabola (τ := 1) ⟨zero_le_one, le_rfl⟩).one_sub (centres_rev 1)
  refine Eq.symm ?_
  show sketchType (squareIndex 2 1 1) (walkFn (Bordism.seq [0, 1, 0]) 2) (contDiff_heightFn _ _)
    (walkCentres (squareIndex 2 1 1) (Bordism.seq [0, 2])) hv =
      sketchType (squareIndex 2 1 1) (fun t ↦ 1 - (1 / 2 + t ^ 2)) (by fun_prop) parabolaCentres hp
  refine (sketchType_eq_of_path (hq' := (by fun_prop : ContDiff ℝ ∞ fun t : ℝ ↦
      1 - (1 / 2 + (t - 1) ^ 2))) (h' := hq)
    (fun x ↦ 1 - ((1 - x.2) * walkFn (Bordism.seq [2, 1, 2]) 2 x.1 +
      x.2 * (1 / 2 + (x.1 - 1) ^ 2)))
    (contDiff_const.sub (((contDiff_const.sub contDiff_snd).mul
      ((contDiff_heightFn _ _).comp contDiff_fst)).add (by fun_prop)))
    (fun τ hτ ↦ IsSketch.one_sub ?_ fun j ↦ ?_) (fun t ↦ by simp [walkFn_counit])
    (fun t ↦ by simp)).trans
    (sketchType_eq_of_path (fun x ↦ 1 - (1 / 2 + (x.1 - (1 - x.2)) ^ 2)) (by fun_prop)
      (fun τ hτ ↦ (isSketch_parabola hτ).one_sub (centres_rev τ)) (fun t ↦ by simp)
      fun t ↦ by simp)
  swap
  · simp only [← add_mul, sub_add_cancel, one_mul]
    have hl : (squareIndex 2 1 1 1).len = 1 := rfl
    fin_cases j <;> simp [walkCentres, planarSnd, Fin.rev, hl]
  obtain ⟨h0, h1⟩ := hτ
  refine ⟨fun i ↦ ?_, fun t ht j hj ↦ ?_, fun i ↦ Or.inl fun t ht j ↦ ?_⟩
  · simpa [← add_mul] using hw.monotone i
  · have hj' : abs ((1 - τ) * walkFn (Bordism.seq [2, 1, 2]) 2 t + τ * (1 / 2 + (t - 1) ^ 2) -
        walkCentres (squareIndex 2 1 1) (Bordism.seq [0, 2]) (planarSnd 0 2) j) < 1 / 4 := by
      convert hj using 3
      ring
    have ht' : t ∈ Icc (walkCentres (squareIndex 2 1 1) (Bordism.seq [0, 2])
        (planarFst 0 2) 0 - 1 / 8)
        (walkCentres (squareIndex 2 1 1) (Bordism.seq [0, 2]) (planarFst 0 2) (Fin.last _) +
            1 / 8) := by
      convert ht using 2 <;> ring
    rcases h0.eq_or_lt with rfl | hτ'
    · simp only [sub_zero, one_mul, zero_mul, add_zero] at hj' ⊢
      exact hw.regular t ht' j hj'
    have hd : HasDerivAt
        (fun t ↦ (1 - τ) * walkFn (Bordism.seq [2, 1, 2]) 2 t + τ * (1 / 2 + (t - 1) ^ 2))
        ((1 - τ) * deriv (walkFn (Bordism.seq [2, 1, 2]) 2) t + τ * (2 * (t - 1))) t :=
      (((contDiff_heightFn _ _).differentiable (by simp) t).hasDerivAt.const_mul _).add
        ((((((hasDerivAt_id' t).sub_const 1).pow 2).const_add _).congr_deriv
          (by simp)).const_mul τ)
    rw [hd.deriv]
    rcases lt_trichotomy t 1 with h | h | h
    · exact (show _ < (0 : ℝ) by nlinarith [(deriv_walkFn_unit t).1 h.le]).ne
    · subst h
      exfalso
      rw [show walkFn (Bordism.seq [2, 1, 2]) 2 1 = 1 / 2 by
        rw [walkFn_unit, smoothTransition.one_of_one_le (by norm_num),
          smoothTransition.zero_of_nonpos (by norm_num)]; norm_num] at hj'
      fin_cases j <;> simp [walkCentres, planarSnd] at hj' <;> rw [abs_lt] at hj' <;>
        linarith [hj'.1, hj'.2]
    · exact (show (0 : ℝ) < _ by nlinarith [(deriv_walkFn_unit t).2 h.le]).ne'
  · simp only [← add_mul, sub_add_cancel, one_mul] at ht ⊢
    fin_cases i <;> simp [walkCentres, planarFst, Bordism.seq] at ht <;>
      [rw [walkFn_unit, smoothTransition.zero_of_nonpos (by linarith [ht.2]),
        smoothTransition.zero_of_nonpos (by linarith [ht.2])];
      rw [walkFn_unit, smoothTransition.one_of_one_le (by linarith [ht.1]),
        smoothTransition.one_of_one_le (by linarith [ht.1])]] <;>
      fin_cases j <;> simp [walkCentres, planarSnd] <;>
      nlinarith [mul_le_mul_of_nonneg_left
        (show (49 / 64 : ℝ) ≤ (t - 1) ^ 2 by nlinarith [ht.1, ht.2]) h0]

/-- The level of the peak is the tail of the level of the counit. -/
def counitLevelHom : arrowLevel ⟶ fun i : Fin 3 ↦ squareIndex 2 1 1 i.succ := fun i ↦
  match i with
  | ⟨0, _⟩ => 𝟙 _
  | ⟨1, _⟩ => 𝟙 _
  | ⟨2, _⟩ => 𝟙 _

/-- **The grid of the peak goes to the peak.** -/
theorem planarFamily_peakGrid :
    ((endPoint 1).planarFamily one_ne_zero (A := ⦋0⦌) peakGrid).reindex some
      (fun i ↦ (counitLevelHom i).toOrderHom) (𝟙 ⦋0⦌) = peakFamily := by
  set Y := (endPoint 1).planarFamily one_ne_zero (A := ⦋0⦌) peakGrid
  let g : ∀ i : Fin 3, Fin ((arrowLevel i).len + 1) →o Fin ((squareIndex 2 1 1 i.succ).len + 1) :=
    fun i ↦ (counitLevelHom i).toOrderHom
  have hI : ∀ (i : Fin 3) (j : Fin ((arrowLevel i).len + 1)) (s : TopologicalSimplex 0),
      parabolaCentres i.succ (g i j) - 1 / 8 = (peakFamily.family.intervals i).lo j s ∧
        parabolaCentres i.succ (g i j) + 1 / 8 = (peakFamily.family.intervals i).hi j s := by
    intro i j s
    rw [show peakFamily = BdryChart.restrict isBordism_peakChart from rfl, restrict_lo,
      restrict_hi]
    fin_cases i <;> fin_cases j <;>
      refine ⟨?_, ?_⟩
    · show (1 / 8 : ℝ) - 1 / 8 = 0
      norm_num
    · show (1 / 8 : ℝ) + 1 / 8 = 1 / 4
      norm_num
    · show (7 / 8 : ℝ) - 1 / 8 = 3 / 4
      norm_num
    · show (7 / 8 : ℝ) + 1 / 8 = 1
      norm_num
    all_goals first
      | (show (1 / 2 : ℝ) - 1 / 8 = 3 / 8; norm_num)
      | (show (1 / 2 : ℝ) + 1 / 8 = 5 / 8; norm_num)
  have hg : ∀ (t : Fin 3 → ℝ) (s : TopologicalSimplex 0),
      (t, s) ∈ IntervalGrid.box (IntervalGrid.reindex (fun i : Fin 3 ↦ peakGrid.grid i.succ) g
        (𝟙 ⦋0⦌)) ↔ t ∈ box tentInts tentInts 0 := by
    intro t s
    simp only [IntervalGrid.box, mem_ofPred_eq, box, intA_self, intB_self]
    refine forall_congr' fun i ↦ ?_
    rw [← restrict_lo isBordism_peakChart i 0 s,
      ← restrict_hi isBordism_peakChart i (Fin.last _) s]
    exact iff_of_eq (congrArg₂ (fun a b ↦ a < t i ∧ t i < b) (hI i 0 s).1
      (hI i (Fin.last _) s).2)
  have hg' : ∀ (t : Fin 3 → ℝ) (s : TopologicalSimplex 0), t ∈ box tentInts tentInts 0 →
      (t, s) ∈ IntervalGrid.box (fun i : Fin 3 ↦ peakGrid.grid i.succ) := fun t s h ↦ by
    have := IntervalGrid.mapsTo_box_reindex (fun i : Fin 3 ↦ peakGrid.grid i.succ) g
      (𝟙 ⦋0⦌) (x := (t, s)) ((hg t s).2 h)
    simpa using this
  have hmem : ∀ p : Point 3 0,
      p ∈ (Y.reindex some g (𝟙 ⦋0⦌)).family.total ↔ p ∈ peakFamily.family.total := by
    intro p
    refine Iff.trans ?_ (BdryChart.mem_total_restrict_iff isBordism_peakChart p).symm
    constructor
    · intro hp
      obtain ⟨β', hb, β, -, hp'⟩ := mem_iUnion.1 hp
      obtain ⟨-, -, hfn, htail⟩ := hp'
      refine ⟨(hg _ _).1 hb, ![p.1.1 0, p.1.2 1, p.1.2 2], ?_⟩
      rw [peakChart_pos]
      refine Prod.ext (funext fun m ↦ ?_) (funext fun i ↦ ?_)
      · cases m with
        | zero => simp [extendZeroProd, extendZero]
        | succ m =>
          have h := congrFun (Finset.mem_singleton.1 htail) m
          simp [tailCoord] at h
          simp [extendZeroProd, extendZero, h]
      · fin_cases i
        · simp [extendZeroProd, peakGrid, sketchGrid] at hfn ⊢
          linarith
        · simp [extendZeroProd]
        · simp [extendZeroProd]
    · rintro ⟨hb, q, hq⟩
      rw [peakChart_pos] at hq
      have h0 : 0 < p.1.2 0 := by
        have h := (hb 0).1
        rw [intA_self] at h
        exact h
      have hx : p.1.1 0 = q 0 := by rw [hq]; simp [extendZeroProd, extendZero]
      have ht : p.1.2 0 = 1 / 2 - q 0 ^ 2 := by rw [hq]; rfl
      refine mem_iUnion.2 ⟨⟨0, Nat.zero_lt_one⟩, (hg _ _).2 hb, ⟨0, Nat.zero_lt_one⟩, rfl, hg' _ _
          hb, ?_, ?_, ?_⟩
      · show (-2 : ℝ) + 1 / 8 < p.1.1 0 ∧ p.1.1 0 < 2 - 1 / 8
        rw [hx]
        constructor <;> nlinarith [h0]
      · simp [peakGrid, sketchGrid, hx]
        linarith
      · refine Finset.mem_singleton.2 (funext fun m ↦ ?_)
        show p.1.1 (m + 1) = 0
        rw [hq]
        simp [extendZeroProd, extendZero]
  refine framedFamily_ext ?_ fun p hp hp' ↦ funext fun i ↦ ?_
  · refine bordismFamily_toOfDim_injective (BordismFamilyOfDim.ext ?_ (funext fun β ↦ ?_))
    · exact funext fun i ↦ IntervalFamily.ext (funext fun j ↦ funext fun s ↦ (hI i j s).1)
        (funext fun j ↦ funext fun s ↦ (hI i j s).2)
    · ext q
      constructor
      · intro h
        obtain ⟨β', h'⟩ := mem_iUnion.1 ((hmem q).1 (mem_iUnion.2 ⟨β, h⟩))
        exact (Fin.ext ((Nat.lt_one_iff.1 β.2).trans (Nat.lt_one_iff.1 β'.2).symm) :
          β = β') ▸ h'
      · intro h
        obtain ⟨β', h'⟩ := mem_iUnion.1 ((hmem q).2 (mem_iUnion.2 ⟨β, h⟩))
        exact (Fin.ext ((Nat.lt_one_iff.1 β.2).trans (Nat.lt_one_iff.1 β'.2).symm) :
          β = β') ▸ h'
  · obtain ⟨-, q, hq⟩ := (BdryChart.mem_total_restrict_iff isBordism_peakChart p).1 hp'
    refine Eq.trans ?_ (BdryChart.vec_restrict isBordism_peakChart ⟨p, hp'⟩ q hq i).symm
    have hq' := hq
    rw [peakChart_pos] at hq'
    have hx : p.1.1 0 = q 0 := by rw [hq']; simp [extendZeroProd, extendZero]
    have hdc : ∀ v, ((chart (-1) (show (-1 : ℝ) * -1 = 1 by norm_num)).at_ 0).deriv (0, q) v =
        (fun _ => v 0, ![-(2 * q 0 * v 0), v 1, v 2]) := by
      intro v
      refine deriv_apply_eq _ ?_
      simp only [peakChart_pos]
      have e : ∀ i, HasDerivAt (fun η : ℝ => (q + η • v) i) (v i) 0 := fun i =>
        (hasDerivAt_mul_const (v i)).const_add (q i)
      refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun _ => e 0) (hasDerivAt_pi.2 fun i => ?_)
      fin_cases i
      · refine (((e 0).pow 2).const_sub (1 / 2)).congr_deriv ?_
        simp
      · exact e 1
      · exact e 2
    show graphTangent _ _ (scaleFirst 1 ((endPoint 1).frame _ i)) = _
    rw [BdryChart.frame, hdc, peakChart_basis, frame_endPoint_one]
    refine Prod.ext (funext fun m ↦ ?_) (funext fun j ↦ ?_)
    · cases m with
      | zero =>
        fin_cases i <;>
          simp [graphTangent, scaleFirst, extendZeroProd, extendZero]
      | succ m =>
        fin_cases i <;>
          simp [graphTangent, scaleFirst, extendZeroProd, extendZero]
    · fin_cases i <;> fin_cases j <;>
        simp [graphTangent, scaleFirst, extendZeroProd, peakGrid, sketchGrid,
          IsOpenPullback.toBase, hx]

/-- **The planar map of the standard point takes the counit to the arm opening to the left.** -/
theorem exists_planarCounit_grid :
    ∃ P : ((planarGrids 0 2).obj (op (squareIndex 2 1 1))) _⦋0⦌,
      SSet.π₀.mk P = squareWalk 2 1 1 (Bordism.seq [0, 1, 0]) (Bordism.seq [0, 2]) (by decide) ∧
        SSet.π₀.mk (X := (Canon.PBordFr 3).obj (⟨1⟩, op arrowLevel))
            (((endPoint 1).planarFamily one_ne_zero (A := ⦋0⦌) P).reindex some
              (fun i ↦ (counitLevelHom i).toOrderHom) (𝟙 ⦋0⦌)) = SSet.π₀.mk mirrorArcFamily :=
  ⟨peakGrid, π₀_mk_peakGrid, (congrArg SSet.π₀.mk planarFamily_peakGrid).trans π₀_mk_peakFamily⟩

/-- The turning point stopped at a time is a bordism over the unit intervals. -/
theorem isBordism_endChart (τ : ℝ) : (turnChart.at_ τ).IsBordism
    (fun _ : Fin 3 => IntSimplex.unitFamily 0 0) (fun _ : Fin 3 => IntSimplex.unitFamily 0 0) where
  isBounded := ⟨0, fun _ _ _ _ => le_of_eq norm_zero⟩
  cut _ _ _ _ _ _ _ _ t := ⟨t, fun _ _ => by rw [deriv_at, deriv_turnChart]⟩

/-- The object of the origin with a frame is the restriction of a chart with that frame. -/
theorem shearObject_eq_restrict {χ : BdryChart 2 0}
    (h : χ.IsBordism (fun _ : Fin 3 => IntSimplex.unitFamily 0 0)
      fun _ : Fin 3 => IntSimplex.unitFamily 0 0)
    {X : FramedPoints 2} (hX : X.points = {0}) (hpos : ∀ q, χ.pos (0, q) = (0, q))
    (hframe : ∀ q i, χ.frame (0, q) i = (0, X.frame 0 i)) :
    X.shearObject 0 0 = BdryChart.restrict h := by
  have hmem : ∀ p : Point 3 0, p ∈ (X.shearObject 0 0).family.total ↔
      p ∈ (BdryChart.restrict h).family.total := by
    intro p
    refine Iff.trans ?_ (BdryChart.mem_total_restrict_iff _ p).symm
    have hb : timeParam p ∈ (unitGrid (fun _ : Fin (2 + 1) ↦ 0) 0).box ↔
        p.1.2 ∈ box (fun _ : Fin 3 => IntSimplex.unitFamily 0 0)
          (fun _ : Fin 3 => IntSimplex.unitFamily 0 0) 0 := by
      simp [IntervalGrid.box, box, intA_self, intB_self, unitGrid, timeParam,
        IntSimplex.unitFamily]
    constructor
    · intro hp
      obtain ⟨-, hbox, x, hx, he⟩ := mem_iUnion.1 hp
      obtain rfl := Finset.mem_singleton.1 (hX ▸ hx)
      refine ⟨hb.1 hbox, p.1.2, ?_⟩
      rw [hpos]
      refine Prod.ext (funext fun m ↦ ?_) rfl
      rw [he]
      cases m <;>
        simp [shearHeight, shiftMix, extendZeroProd, extendZero]
    · rintro ⟨hbox, q, hq⟩
      refine mem_iUnion.2 ⟨0, hb.2 hbox, 0, hX ▸ Finset.mem_singleton_self _, ?_⟩
      rw [hq, hpos]
      funext m
      cases m <;>
        simp [shearHeight, shiftMix, extendZeroProd, extendZero]
  refine framedFamily_ext ?_ fun p hp hp' ↦ funext fun i ↦ ?_
  · refine bordismFamily_toOfDim_injective (BordismFamilyOfDim.ext ?_ (funext fun β ↦ ?_))
    · exact funext fun i ↦ IntervalFamily.ext
        (funext fun j ↦ funext fun s ↦ (restrict_lo h i j s).symm)
        (funext fun j ↦ funext fun s ↦ (restrict_hi h i j s).symm)
    · ext q
      have hq := hmem q
      obtain rfl : β = (0 : Fin 1) := Subsingleton.elim _ _
      simpa [BordismFamily.total, iUnion_const] using hq
  · obtain ⟨-, q, hq⟩ := (BdryChart.mem_total_restrict_iff _ p).1 hp'
    refine Eq.trans ?_ (BdryChart.vec_restrict _ ⟨p, hp'⟩ q hq i).symm
    show shearTangent 0 (X.frame (FramedPoints.shearPoint _ _ p) i) = _
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 hp
    obtain ⟨-, x, hx, he⟩ := (hγ : p ∈ shearSet 2 X.points _ _)
    rw [hX, Finset.mem_singleton] at hx
    rw [hframe, FramedPoints.shearPoint_eq he, hx]
    refine Prod.ext (funext fun m ↦ ?_) rfl
    cases m <;> simp [shearTangent, extendZeroProd, extendZero]

/-- **The object of a turned point is the restriction of its chart.** -/
theorem shearObject_endPoint (τ : ℝ) :
    (endPoint τ).shearObject 0 0 = BdryChart.restrict (isBordism_endChart τ) :=
  shearObject_eq_restrict _ rfl (fun _ => rfl) fun q i => by
    rw [BdryChart.frame, deriv_at, deriv_turnChart]
    rfl

/-- **The object of the standard point is joined to the point.** -/
theorem π₀_mk_shearObject_endPoint :
    SSet.π₀.mk (X := (Canon.PBordFr 3).obj (⟨1⟩, op (zeroIndex 3)))
        ((endPoint 1).shearObject 0 0) =
      SSet.π₀.mk ((framedRestrict 3 1 (op (zeroIndex 3))).app (op ⦋0⦌) (PBordFrGamma.point 3)) := by
  have h := isBordism_turnChart (J := fun _ : Fin 3 => IntSimplex.unitFamily 0 0)
    (J' := fun _ : Fin 3 => IntSimplex.unitFamily 0 0)
  have e₁ : (BdryChart.bordism (isBordism_endChart 1) fun _ : Fin 1 => (0 : ℝ)) =
      BdryChart.bordism h fun _ : Fin 1 => (1 : ℝ) := by
    refine BdryChart.bordism_eq_bordism _ h _ _ (by rw [moving_zero, moving_one]) (Equiv.refl _)
      fun s p _ => ?_
    simp only [ExtSimplex.stepTime_zero, ExtSimplex.stepTime_one, Equiv.refl_apply]
    refine ⟨rfl, fun i => congrArg _ ?_⟩
    simp only [BdryChart.frame, deriv_at]
    rfl
  have e₀ : pointCell = BdryChart.bordism h fun _ : Fin 1 => (0 : ℝ) := by
    refine BdryChart.bordism_eq_bordism _ h _ _ rfl (Equiv.refl _) fun s p _ => ?_
    simp only [ExtSimplex.stepTime_zero, Equiv.refl_apply, pointChart]
    refine ⟨rfl, fun i => congrArg _ ?_⟩
    simp only [BdryChart.frame, deriv_at]
    rfl
  refine (congrArg SSet.π₀.mk (shearObject_endPoint 1)).trans ?_
  exact π₀_mk_app_eq (framedRestrict 3 1 (op (zeroIndex 3))) ((congrArg SSet.π₀.mk e₁).trans
    ((π₀_mk_bordism_eq (K := zeroIndex 3) h).symm.trans
      ((congrArg SSet.π₀.mk e₀).symm.trans π₀_mk_pointCell)))

end HigherFusion.Arm

end
