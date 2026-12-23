/-
The saddle relation in cables that are alternating cables with sorted directions.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.Saddle
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.SaddleLocal.ParallelDots
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.SaddleLocal.Planar
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.CupNaturality
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.Targets

/-!
# The saddle relation among alternating parallels

Let the parallels of an alternating cable go to the strands of a sorted cable.  The births of a
pair right of a parallel and below it then both become the bare annulus, and the two motions to
the strands differ by the exchange of the parallel with the like new one.  So the saddle relation
of three parallels is that of the sorted cable.

## Main results

* `FoamCat.KirbyColour.saddleRelation_of_alternating`: the relation at such a cable.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace FoamCat.KirbyColour

open Lasagna (copyRadius Strand bornArc CableBraid Diagram)

variable {n : ℕ} {m : Fin n → ℕ} {i : Fin n} {a : ℕ} {k : (Fin n → ℕ) × (Fin n → ℕ)}
  {H : ℝ} {f : Parallel m ≃ Strand k}

/-- The parallels of a component with a further pair and the paths to the strands. -/
def pairMotion (hj : a ≤ m i) (H : ℝ) (f : Parallel m ≃ Strand k)
    (c : Parallel (addPair m i)) (s : ℝ) : ℂ :=
  Lasagna.Shape.pairPath (cupPath i a H f) (cupArcAt k i a H) ((pairEquiv hj).symm c)
    (1 / 2 + (1 - 1 / 2) * s)

/-- It starts at the parallels. -/
theorem pairMotion_zero (hj : a ≤ m i) (c : Parallel (addPair m i)) :
    pairMotion hj H f c 0 = (copyRadius c.2 : ℂ) := by
  obtain ⟨d, rfl⟩ := (pairEquiv hj).surjective c
  simp only [pairMotion, Equiv.symm_apply_apply, mul_zero, add_zero]
  rcases d with d | b
  · exact (cupPath_ends d).2.1
  · simp only [Lasagna.Shape.pairPath, Sum.elim_inr, (cupArcAt_ends _).1]
    cases b <;> simp [cupSegment] <;> rfl

/-- It ends at the strands. -/
theorem pairMotion_one (hj : a ≤ m i) (c : Parallel (addPair m i)) :
    pairMotion hj H f c 1 = (((pairEquiv hj).symm.trans (pairTarget f i)) c).point := by
  obtain ⟨d, rfl⟩ := (pairEquiv hj).surjective c
  simp only [pairMotion, Equiv.symm_apply_apply, Equiv.trans_apply]
  norm_num
  rcases d with d | b
  · exact (cupPath_ends d).2.2.trans (Strand.point_old _).symm
  · simp only [Lasagna.Shape.pairPath, Sum.elim_inr, (cupArcAt_ends _).2]
    exact (Strand.point_born b).symm

/-- Component and direction of the parallels after a birth. -/
theorem pairEquiv_spec (hj : a ≤ m i) (c : Parallel (addPair m i)) :
    Lasagna.Shape.pairComp (fun q : Parallel m => q.1) i ((pairEquiv hj).symm c) = c.1 ∧
      Lasagna.Shape.pairDir (fun q : Parallel m => parallelSign q.2) ((pairEquiv hj).symm c) =
        parallelSign c.2 := by
  obtain ⟨d, rfl⟩ := (pairEquiv hj).surjective c
  rw [Equiv.symm_apply_apply]
  rcases d with d | b
  · exact ⟨rfl, (parallelSign_newNumber i a d).symm⟩
  · refine ⟨rfl, ?_⟩
    cases b
    · exact (parallelSign_posNumber a).2.symm
    · exact (parallelSign_posNumber a).1.symm

/-- The strands to which they go have their components and directions. -/
theorem pairTarget_spec (hf : ∀ q, (f q).1 = q.1 ∧ (f q).direction = parallelSign q.2)
    (hj : a ≤ m i) (c : Parallel (addPair m i)) :
    (((pairEquiv hj).symm.trans (pairTarget f i)) c).1 = c.1 ∧
      (((pairEquiv hj).symm.trans (pairTarget f i)) c).direction = parallelSign c.2 := by
  obtain ⟨d, rfl⟩ := (pairEquiv hj).surjective c
  obtain ⟨h₁, h₂⟩ := pairEquiv_spec hj (pairEquiv hj d)
  rw [Equiv.symm_apply_apply] at h₁ h₂
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  rcases d with d | b
  · exact ⟨(hf d).1.trans h₁, (Strand.direction_old _).trans ((hf d).2.trans h₂)⟩
  · exact ⟨(Strand.fst_born b).trans h₁, (Strand.direction_born b).trans h₂⟩

/-- A bound on the numbers of the copies that are moved. -/
def numberBound (m : Fin n → ℕ) (k : (Fin n → ℕ) × (Fin n → ℕ)) : ℕ :=
  ∑ l, (m l + k.1 l + k.2 l) + 2

/-- With a low lift the parallels stay in the open disc. -/
theorem norm_lt_one_of_lift (hH : 0 < H) (hH' : 2 * H < 1 - copyRadius (numberBound m k))
    (hj : a ≤ m i) (s : ℝ) :
    (∀ q, ‖cupPath i a H f q s‖ < 1) ∧
      ∀ c : Parallel (addPair m i), s ∈ Icc (0 : ℝ) 1 → ‖pairMotion hj H f c s‖ < 1 := by
  set C := copyRadius (numberBound m k)
  have hsum : ∀ l, m l + k.1 l + k.2 l + 2 ≤ numberBound m k := fun l =>
    Nat.add_le_add_right (Finset.single_le_sum (f := fun l => m l + k.1 l + k.2 l)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)) 2
  have hcr : ∀ q : ℕ, q ≤ numberBound m k → |copyRadius q| ≤ C := fun q hq => by
    rw [abs_of_pos (Lasagna.Strand.copyRadius_pos q)]
    exact copyRadius_strictMono.monotone hq
  have hpt : ∀ q : Strand k, |q.point.re| ≤ C := fun ⟨l, q⟩ => by
    have := hsum l
    rcases q with ⟨q, hq⟩ | ⟨q, hq⟩
    · simpa [Strand.point] using hcr q (by omega)
    · simpa [Strand.point] using hcr q (by omega)
  have conv : ∀ {u v μ : ℝ}, μ ∈ Icc (0 : ℝ) 1 → |u| ≤ C → |v| ≤ C →
      |(1 - μ) * u + μ * v| ≤ C := fun {u v μ} hμ hu hv => by
    rw [abs_le] at hu hv ⊢
    constructor <;> nlinarith [hμ.1, hμ.2]
  have hμ : ∀ s, moveStage s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hroom : ∀ (q : Parallel m) (s : ℝ), |copyRadius q.2 +
      (copyRadius (newNumber i a q) - copyRadius q.2) * roomStage s| ≤ C := fun q s => by
    have := hsum q.1
    have hq := q.2.isLt
    have hq' : newNumber i a q ≤ numberBound m k := by
      unfold newNumber skipPair; split_ifs <;> omega
    rw [show copyRadius q.2 + (copyRadius (newNumber i a q) - copyRadius q.2) * roomStage s =
      (1 - roomStage s) * copyRadius q.2 + roomStage s * copyRadius (newNumber i a q) by ring]
    exact conv ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      (hcr _ (by omega)) (hcr _ hq')
  have small : ∀ z : ℂ, |z.re| ≤ C → |z.im| ≤ 2 * H → ‖z‖ < 1 := fun z h₁ h₂ =>
    (Complex.norm_le_abs_re_add_abs_im z).trans_lt (by linarith)
  have path : ∀ (q : Parallel m) (s : ℝ), ‖cupPath i a H f q s‖ < 1 := fun q s => by
    refine small _ (by rw [re_cupPath]; exact conv (hμ s) (hroom q s) (hpt _)) ?_
    rw [im_cupPath, abs_of_nonneg (mul_nonneg (cupLift_mem hH q).1.le
      (mul_nonneg (hμ s).1 (sub_nonneg.2 (hμ s).2)))]
    nlinarith [(cupLift_mem hH q).1, (cupLift_mem hH q).2, (hμ s).1, (hμ s).2,
      mul_le_mul (cupLift_mem hH q).2 (show moveStage s * (1 - moveStage s) ≤ 1 by
        nlinarith [(hμ s).1, (hμ s).2]) (mul_nonneg (hμ s).1 (sub_nonneg.2 (hμ s).2)) hH.le]
  refine ⟨fun q => path q s, fun c _ => ?_⟩
  obtain ⟨d, rfl⟩ := (pairEquiv hj).surjective c
  simp only [pairMotion, Equiv.symm_apply_apply]
  set u := 1 / 2 + (1 - 1 / 2) * s
  rcases d with d | b
  · exact path d u
  simp only [Lasagna.Shape.pairPath, Sum.elim_inr]
  have hb : (bornArc k i (if b then 0 else 1)).im = 0 := by
    rw [← Strand.point_born b]; exact Lasagna.Shape.point_im _ _
  have hl : |liftStage u| ≤ 1 := by
    rw [liftStage, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  refine small _ ?_ ?_
  · rw [re_cupArcAt]
    refine conv (hμ u) ?_ ?_
    · have := hsum i
      rcases posNumber_cases a with ⟨e, e'⟩ | ⟨e, e'⟩ <;> cases b <;>
        first
          | simpa [cupSegment, e, e'] using hcr a (by omega)
          | simpa [cupSegment, e, e'] using hcr (a + 1) (by omega)
    · have := hsum i
      rw [← Strand.point_born b]
      cases b
      · simpa [Strand.born, Strand.point] using hcr (k.2 i) (by omega)
      · simpa [Strand.born, Strand.point] using hcr (k.1 i) (by omega)
  · rw [im_cupArcAt, hb, mul_zero, zero_add, abs_mul, abs_mul, abs_of_pos hH]
    calc H * |liftStage u| * |1 + if b then (0 : ℝ) else 1| ≤ H * 1 * 2 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hl hH.le) ?_ (abs_nonneg _) (by positivity)
          cases b <;> norm_num
      _ = 2 * H := by ring

/-- Where the parallels after a birth go: old ones to old strands, the pair to the new ones. -/
def pairImage (hj : a ≤ m i) (f : Parallel m ≃ Strand k) :
    Parallel (addPair m i) ≃ Strand (Lasagna.addPair k i) :=
  (pairEquiv hj).symm.trans (pairTarget f i)

theorem pairImage_new (hj : a ≤ m i) (q : Parallel m) :
    pairImage hj f (newParallel i a q) = Strand.old i (f q) := by
  show pairTarget f i ((pairEquiv hj).symm (pairEquiv hj (.inl q))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem pairImage_pair (hj : a ≤ m i) (t : Bool) :
    pairImage hj f (signedParallel hj t) = Strand.born k i t := by
  show pairTarget f i ((pairEquiv hj).symm (pairEquiv hj (.inr t))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Left and right of the parallel `a` the pair has at `a` and `a + 2` the member directed like
it. -/
theorem signedParallel_like (hj : a ≤ m i) (hj' : a + 1 ≤ m i) {s : Bool}
    (hs : (Strand.born k i s).direction = parallelSign a) :
    signedParallel hj s = pairParallel hj false ∧ signedParallel hj' s = pairParallel hj' true ∧
      signedParallel hj (!s) = signedParallel hj' (!s) := by
  rw [Strand.direction_born] at hs
  cases s <;> rcases Nat.even_or_odd a with he | he <;>
    rw [parallelSign, he.neg_one_pow] at hs <;> norm_num at hs <;>
    (first | rw [Nat.odd_iff] at he | rw [Nat.even_iff] at he) <;>
    refine ⟨parallel_ext rfl ?_, parallel_ext rfl ?_, parallel_ext rfl ?_⟩ <;>
    simp [pairParallel, signedParallel, posNumber, negNumber] <;> omega

/-- **The two ways to the strands differ by the exchange.** -/
theorem pairImage_swap (hj : a ≤ m i) (hj' : a + 1 ≤ m i) {s : Bool}
    (hs : (Strand.born k i s).direction = parallelSign a) (c : Parallel (addPair m i)) :
    Equiv.swap (Strand.old i (f ⟨i, ⟨a, hj'⟩⟩)) (Strand.born k i s) (pairImage hj f c) =
      pairImage hj' f c := by
  obtain ⟨low, high, mid⟩ := signedParallel_like hj hj' hs
  have low' : newParallel i (a + 1) (⟨i, ⟨a, hj'⟩⟩ : Parallel m) = pairParallel hj false :=
    parallel_ext rfl (by simp [pairParallel, newParallel, newNumber, skipPair])
  have high' : newParallel i a (⟨i, ⟨a, hj'⟩⟩ : Parallel m) = pairParallel hj' true :=
    parallel_ext rfl (by simp [pairParallel, newParallel, newNumber, skipPair])
  obtain ⟨d | t, rfl⟩ := (pairEquiv hj).surjective c
  · rw [show pairEquiv hj (.inl d) = newParallel i a d from rfl, pairImage_new]
    by_cases hdb : d = ⟨i, ⟨a, hj'⟩⟩
    · subst hdb
      rw [Equiv.swap_apply_left, high', ← high, pairImage_pair]
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hdb (f.injective (Strand.old_injective h)))
        (Strand.old_ne_born _ _)]
      have : newParallel i a d = newParallel i (a + 1) d := by
        refine parallel_ext rfl ?_
        have hne : d.1 = i → (d.2 : ℕ) ≠ a := fun h h' => hdb (parallel_ext h h')
        simp only [newParallel, newNumber, skipPair]
        split_ifs with h1 h2 h3 <;> first | rfl | (have := hne h1; omega)
      rw [this, pairImage_new]
  · rw [show pairEquiv hj (.inr t) = signedParallel hj t from rfl, pairImage_pair]
    rcases eq_or_ne t s with rfl | hts
    · rw [Equiv.swap_apply_right, low, ← low', pairImage_new]
    · obtain rfl : t = !s := by cases t <;> cases s <;> simp_all
      rw [Equiv.swap_apply_of_ne_of_ne (Strand.old_ne_born _ _).symm (fun h => by
        have := congrArg Strand.direction h
        simp only [Strand.direction_born] at this
        cases s <;> norm_num at this), mid, pairImage_pair]

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L} {F : Type} [Field F]
  {A : Lasagna.Theory.{0} F 2}
  {x : A.space Lasagna.roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}

/-- **A birth among the parallels and the two motions to the strands.** -/
theorem exists_birth_motions (hF : A.IgnoresSweptFields T.toSphere)
    (hU : HasUniqueGeneratorShells A T) (hH : 0 < H)
    (hf : ∀ q, (f q).1 = q.1 ∧ (f q).direction = parallelSign q.2) (hj : a ≤ m i) :
    ∃ (e : (⨁ d, A.space (framedCable T (addPair m i)) d) →ₗ[F]
        ⨁ d, A.space (Lasagna.cable T.toSphere (Lasagna.addPair k i)) d)
      (e₁ : (⨁ d, A.space (framedCable T m) d) ≃ₗ[F]
        ⨁ d, A.space (Lasagna.cable T.toSphere k) d),
      A.IsMotionMap (fun q : Parallel m => q.1) (fun q => parallelSign q.2)
        (cupPath i a H f) T.toSphere 0 1 e₁.toLinearMap ∧
      Lasagna.Shape.IsMotion (fun q : Parallel (addPair m i) => q.1)
        (fun q => parallelSign q.2) (pairMotion hj H f) ∧
      A.IsMotionMap (fun q : Parallel (addPair m i) => q.1) (fun q => parallelSign q.2)
        (pairMotion hj H f) T.toSphere 0 1 e ∧
      e ∘ₗ birthMap A T hj rfl = A.bareMap T.toSphere k i ∘ₗ e₁.toLinearMap ∧
      ∀ q, e ∘ₗ parallelDot T A q x = A.strandDot T.toSphere (pairImage hj f q) x ∘ₗ e := by
  have h2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hb := isBornMotion_cup (i := i) (j := a) (k := k) hH hf
  have hK : Lasagna.Shape.IsPlaced T.toSphere (framedCable T m) (fun q : Parallel m => q.1)
      (fun q => cupPath i a H f q 0) fun q => parallelSign q.2 := by
    simpa only [(cupPath_ends _).1] using isPlaced_framedCable T m
  obtain ⟨e₁, he₁, -⟩ := A.exists_motionEquiv hb.motion hK (isPlaced_cupOld T hf)
  have hKm := isPlaced_cupMiddle (H := H) (f := f) T hj
  have hup := hb.isMotion_pairPath h2
  obtain ⟨e, he, -⟩ := A.exists_motionEquiv hup
    (K := framedCable T (addPair m i))
    (K' := Lasagna.cable T.toSphere (Lasagna.addPair k i)) (T := T.toSphere)
    (by simpa only [mul_zero, add_zero] using hKm)
    (by norm_num; exact isPlaced_cupEnd T hf)
  have hc : (fun q => Lasagna.Shape.pairComp (fun p : Parallel m => p.1) i
      ((pairEquiv hj).symm q)) = fun q : Parallel (addPair m i) => q.1 :=
    funext fun q => (pairEquiv_spec hj q).1
  have hd : (fun q => Lasagna.Shape.pairDir (fun p : Parallel m => parallelSign p.2)
      ((pairEquiv hj).symm q)) = fun q : Parallel (addPair m i) => parallelSign q.2 :=
    funext fun q => (pairEquiv_spec hj q).2
  have hmot : Lasagna.Shape.IsMotion (fun q : Parallel (addPair m i) => q.1)
      (fun q => parallelSign q.2) (pairMotion hj H f) := by
    have h := hup.reindex (pairEquiv hj).symm
    simp only [Function.comp_def, hc, hd] at h
    exact h
  have hmap : A.IsMotionMap (fun q : Parallel (addPair m i) => q.1) (fun q => parallelSign q.2)
      (pairMotion hj H f) T.toSphere 0 1 e.toLinearMap := by
    have h := Lasagna.Theory.IsMotionMap.reindex (pairEquiv hj).symm he
    simp only [Function.comp_def, hc, hd] at h
    exact h
  refine ⟨e.toLinearMap, e₁, he₁, hmot, hmap, ?_,
    fun q => comp_parallelDot_of_isMotionMap hmot (pairMotion_zero hj) (pairImage hj f)
      (fun q => ⟨(pairTarget_spec hf hj q).1, (pairTarget_spec hf hj q).2, pairMotion_one hj q⟩)
      hmap q Even.zero x⟩
  obtain ⟨p, l, z, hl, S, E₀, hS, hE₀, hmapE⟩ := exists_birth_shell (A := A) (T := T) hj
  rw [← hl.map_eq_birthMap A T rfl, ← hmapE]
  exact totalMap_birth_eq_bareMap hF hU hH hf hS hE₀ he₁ he

/-- **The old parallels go one way**: the motions of the two births have one map. -/
theorem motionMap_eq_of_cupPath (hfac : ∀ l, A.FactorsThroughSymmetricGroups T.toSphere l)
    (hf : ∀ q, (f q).1 = q.1 ∧ (f q).direction = parallelSign q.2) (hH : 0 < H)
    (hH' : 2 * H < 1 - copyRadius (numberBound m k)) (hj : a ≤ m i) (hj' : a + 1 ≤ m i)
    {e₁ e₁' : (⨁ d, A.space (framedCable T m) d) →ₗ[F]
      ⨁ d, A.space (Lasagna.cable T.toSphere k) d}
    (he₁ : A.IsMotionMap (fun q : Parallel m => q.1) (fun q => parallelSign q.2)
      (cupPath i a H f) T.toSphere 0 1 e₁)
    (he₁' : A.IsMotionMap (fun q : Parallel m => q.1) (fun q => parallelSign q.2)
      (cupPath i (a + 1) H f) T.toSphere 0 1 e₁') : e₁' = e₁ := by
  have hK : Lasagna.Shape.IsPlaced T.toSphere (framedCable T m) (fun q : Parallel m => q.1)
      (fun q => cupPath i a H f q 0) fun q => parallelSign q.2 := by
    simpa only [(cupPath_ends _).1] using isPlaced_framedCable T m
  obtain ⟨β₀, E₀, hE₀, hp₀, hm₀⟩ := A.exists_braid_motionMap (isMotion_cupPath (i := i) (j := a)
      hH hf) (isMotion_cupPath (i := i) (j := a + 1) hH hf)
    (fun q => (cupPath_ends q).1.trans (cupPath_ends q).1.symm)
    (fun q t _ => ⟨(norm_lt_one_of_lift hH hH' hj t).1 q, (norm_lt_one_of_lift hH hH' hj' t).1 q⟩)
    hK f f (fun q => ⟨⟨(hf q).1, (hf q).2, (cupPath_ends q).2.2⟩,
      ⟨(hf q).1, (hf q).2, (cupPath_ends q).2.2⟩⟩) he₁ he₁'
  have h1 : β₀.perm = 1 := Lasagna.CablePerm.ext_onStrands fun q => by
    obtain ⟨q, rfl⟩ := f.surjective q
    rw [hp₀]
    simp [Lasagna.CablePerm.onStrands]
  rw [A.totalMap_eq_permMap (fun l => hfac l) hE₀, h1, A.permMap_one] at hm₀
  exact hm₀

/-- **The saddle relation among alternating parallels.** At a sorted cable `k` to which the
alternating cable `m` goes by `f`, for the strand `f b` of the parallel `b = (i, a)`, given the neck
of the parallels `a`, `a + 1`. -/
theorem saddleRelation_of_alternating (hF : A.IgnoresSweptFields T.toSphere)
    (hU : HasUniqueGeneratorShells A T) (hfac : ∀ l, A.FactorsThroughSymmetricGroups T.toSphere l)
    (hf : ∀ q, (f q).1 = q.1 ∧ (f q).direction = parallelSign q.2)
    (ha : a < m i)
    (hneck : parallelDot T A (pairParallel ha.le false) x +
        parallelDot T A (pairParallel ha.le true) x =
      (birthMap A T ha.le rfl ∘ₗ deathMap A T ha.le rfl) ∘ₗ
          parallelDot T A (pairParallel ha.le false) x +
        parallelDot T A (pairParallel ha.le false) x ∘ₗ
          (birthMap A T ha.le rfl ∘ₗ deathMap A T ha.le rfl))
    (s : Bool) (hs : (Strand.born k i s).direction = parallelSign a)
    (β : CableBraid (Lasagna.addPair k i))
    (E : Diagram (fun _ : Unit => Lasagna.cable T.toSphere (Lasagna.addPair k i))
      (Lasagna.cable T.toSphere (Lasagna.addPair k i)))
    (hE : E.IsBraid T.toSphere β)
    (hβ : β.perm.onStrands =
      Equiv.swap (Strand.old i (f ⟨i, ⟨a, ha⟩⟩)) (Strand.born k i s)) :
    let y := (A.strandDot T.toSphere (Strand.born k i s) x +
      A.strandDot T.toSphere (Strand.old i (f ⟨i, ⟨a, ha⟩⟩)) x) ∘ₗ A.bareMap T.toSphere k i
    A.totalMap E ∘ₗ y = y := by
  intro y
  set C := copyRadius (numberBound m k) with hC
  have hC1 : C < 1 := copyRadius_lt_one _
  set H := (1 - C) / 4 with hHdef
  have hH : 0 < H := by linarith
  have hH' : 2 * H < 1 - C := by linarith
  have hj : a ≤ m i := ha.le
  have hj' : a + 1 ≤ m i := ha
  obtain ⟨e, e₁, he₁, hm, he, hcomp, hd⟩ := exists_birth_motions (x := x) hF hU hH hf hj
  obtain ⟨e', e₁', he₁', hm', he', hcomp', hd'⟩ := exists_birth_motions (x := x) hF hU hH hf hj'
  obtain ⟨low, high, -⟩ := signedParallel_like hj hj' hs
  set b : Parallel m := ⟨i, ⟨a, ha⟩⟩
  have low' : pairParallel hj false = newParallel i (a + 1) b := parallel_ext rfl (by
    simp [pairParallel, newParallel, newNumber, skipPair, b])
  have high' : pairParallel hj' true = newParallel i a b := parallel_ext rfl (by
    simp [pairParallel, newParallel, newNumber, skipPair, b])
  -- both births followed by the dots are `y` after the motion of the old parallels
  set Y := (parallelDot T A (pairParallel hj false) x + parallelDot T A (pairParallel hj' true) x)
    ∘ₗ birthMap A T hj' rfl with hY
  have hY' : Y = (parallelDot T A (pairParallel hj false) x +
      parallelDot T A (pairParallel hj' true) x) ∘ₗ birthMap A T hj rfl :=
    parallelDot_add_comp_birthMap_eq A hj hj' ⟨0, rfl⟩ x hneck
  have side : e ∘ₗ Y = y ∘ₗ e₁.toLinearMap := by
    rw [hY', ← LinearMap.comp_assoc, LinearMap.comp_add, hd, hd, ← LinearMap.add_comp,
      LinearMap.comp_assoc, hcomp, ← low, pairImage_pair, high', pairImage_new]
    rfl
  have side' : e' ∘ₗ Y = y ∘ₗ e₁'.toLinearMap := by
    rw [hY, ← LinearMap.comp_assoc, LinearMap.comp_add, hd', hd', ← LinearMap.add_comp,
      LinearMap.comp_assoc, hcomp', low', pairImage_new, ← high, pairImage_pair,
      add_comm (A.strandDot T.toSphere (Strand.old i (f b)) x)]
    rfl
  have same := motionMap_eq_of_cupPath hfac hf hH hH' hj hj' he₁ he₁'
  -- the motions of all parallels differ by the exchange
  have hKm : Lasagna.Shape.IsPlaced T.toSphere (framedCable T (addPair m i))
      (fun q : Parallel (addPair m i) => q.1) (fun q => pairMotion hj' H f q 0)
      fun q => parallelSign q.2 := by
    simpa only [pairMotion_zero] using isPlaced_framedCable T (addPair m i)
  obtain ⟨β₁, E₁, hE₁, hp₁, hm₁⟩ := A.exists_braid_motionMap hm' hm
    (fun q => (pairMotion_zero hj' q).trans (pairMotion_zero hj q).symm)
    (fun q t ht => ⟨(norm_lt_one_of_lift hH hH' hj' t).2 q ht,
      (norm_lt_one_of_lift hH hH' hj t).2 q ht⟩)
    hKm (pairImage hj' f) (pairImage hj f) (fun q => ⟨⟨(pairTarget_spec hf hj' q).1,
      (pairTarget_spec hf hj' q).2, pairMotion_one hj' q⟩, ⟨(pairTarget_spec hf hj q).1,
      (pairTarget_spec hf hj q).2, pairMotion_one hj q⟩⟩) he' he
  have hperm : β.perm = β₁.perm := Lasagna.CablePerm.ext_onStrands fun q => by
    obtain ⟨c, rfl⟩ := (pairImage hj f).surjective q
    rw [hp₁, hβ]
    exact pairImage_swap hj hj' hs c
  rw [Lasagna.Theory.totalMap_eq_of_perm (hfac _) hE hE₁ hperm]
  refine LinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := e₁.surjective v
  have h₁ := LinearMap.congr_fun side w
  have h₂ := LinearMap.congr_fun side' w
  rw [same] at h₂
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h₁ h₂ ⊢
  rw [← h₁, ← LinearMap.comp_apply, hm₁, h₂, h₁]

end FoamCat.KirbyColour

end
