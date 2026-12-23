import Canon.CobordismSingularities.Reduction.Proofs.Move
import Canon.Lemmas.Bordism.Higher.ShiftPath

/-!
# The straight path to the position with all radial coordinates one

The straight path from the identity of `ℝ^∞` to the shift that puts `k` coordinates one in front
consists of affine maps that are injective on finitely supported sequences. It keeps the first
`k` coordinates of a sequence positive when they are. So it moves a tuple of structured bordisms,
through such tuples, to one in the position of the inclusion of framed bordisms.

## Main definitions

* `CobordismSingularities.Constancy.radialShift`: the point on the path at a time.
* `CobordismSingularities.Constancy.radialGraph`: the map of graph spaces.

## Main results

* `CobordismSingularities.Constancy.radialShift_pos`: positivity.
* `CobordismSingularities.Constancy.exists_radialMove`: moved tuples are tuples.
-/

open scoped ContDiff
open Bundle HigherBord

noncomputable section

namespace CobordismSingularities.Constancy

variable {r n d l l' m : ℕ}

/-- The sequence with `k` copies of `a` put in front. -/
def frontShift (k : ℕ) (a : ℝ) (v : ℕ → ℝ) (i : ℕ) : ℝ := if i < k then a else v (i - k)

/-- The point at time `t` of the straight path to the shift by `k` copies of `a`. -/
def radialShift (k : ℕ) (t a : ℝ) (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  (1 - t) * v i + t * frontShift k a v i

/-- The path starts at the identity. -/
theorem radialShift_zero (k : ℕ) (a : ℝ) (v : ℕ → ℝ) : radialShift k 0 a v = v := by
  funext i
  simp [radialShift]

/-- The path ends at the shift. -/
theorem radialShift_one (k : ℕ) (a : ℝ) (v : ℕ → ℝ) : radialShift k 1 a v = frontShift k a v := by
  funext i
  simp [radialShift]

/-- Along the path to ones a positive one of the first `k` coordinates stays positive. -/
theorem radialShift_pos {k : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {v : ℕ → ℝ} {i : ℕ}
    (hi : i < k) {ε : ℝ} (hε : ε ≤ v i) : min ε 1 ≤ radialShift k t 1 v i := by
  simp only [radialShift, frontShift, if_pos hi]
  obtain ⟨h0, h1⟩ := ht
  have e1 := mul_le_mul_of_nonneg_left ((min_le_left ε 1).trans hε) (sub_nonneg.2 h1)
  have e2 := mul_le_mul_of_nonneg_left (min_le_right ε 1) h0
  linarith

/-- The path is injective on finitely supported sequences. -/
theorem radialShift_injective (k : ℕ) (t a : ℝ) {v v' : Fin r → ℝ}
    (h : radialShift k t a (extendZero r v) = radialShift k t a (extendZero r v')) : v = v' := by
  have e : ∀ i, (1 - t) * (extendZero r v i - extendZero r v' i) +
      t * (if i < k then 0 else extendZero r v (i - k) - extendZero r v' (i - k)) = 0 := fun i => by
    have := congrFun h i
    simp only [radialShift, frontShift] at this
    split_ifs at this ⊢ <;> linear_combination this
  by_cases ht : t = 0
  · exact extendZero_injective r (funext fun i => sub_eq_zero.1 (by simpa [ht] using e i))
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact extendZero_injective r (funext fun i => sub_eq_zero.1 (by
      have := e i
      simp only [Nat.not_lt_zero, if_false, Nat.sub_zero] at this
      linear_combination this))
  have hu : ∀ j i, r ≤ i + j → extendZero r v i - extendZero r v' i = 0 := by
    intro j
    induction j with
    | zero => intro i hi; simp [extendZero, Nat.not_lt.2 (show r ≤ i by omega)]
    | succ j ih =>
      intro i hi
      have h' := e (i + k)
      rw [ih (i + k) (by omega), mul_zero, zero_add, if_neg (by omega), Nat.add_sub_cancel] at h'
      exact (mul_eq_zero.1 h').resolve_left ht
  exact extendZero_injective r (funext fun i => sub_eq_zero.1 (hu r i (Nat.le_add_left r i)))

/-- The map of graph spaces of the path at the time given over the parameter by the weights `w`;
the vectors move by the linear part. -/
def radialGraph {F : Type} {X : Type} {E : X → Type} (k : ℕ) (w : Fin (l + 1) → ℝ)
    (z : GraphInf F E d l) : GraphInf F E d l :=
  (((radialShift k (ExtSimplex.stepTime w z.1.1.2.2) 1 z.1.1.1, z.1.1.2),
    (radialShift k (ExtSimplex.stepTime w z.1.1.2.2) 0 z.1.2.1, z.1.2.2)), z.2)

/-- Moving commutes with pulling back along a map of extended simplices. -/
theorem preimage_map_radialGraph {F : Type} {X : Type} {E : X → Type} (k : ℕ)
    (f : Fin (l' + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ) (G : Set (GraphInf F E d l)) :
    GraphInf.map f ⁻¹' (radialGraph k w '' G) =
      radialGraph k (w ∘ f) '' (GraphInf.map f ⁻¹' G) := by
  ext z
  obtain ⟨⟨⟨v, t, s⟩, u⟩, e⟩ := z
  constructor
  · rintro ⟨⟨⟨⟨v', t', s'⟩, u'⟩, e'⟩, hy, hyz⟩
    simp only [radialGraph, GraphInf.map, TotalInf.map, Prod.mk.injEq] at hyz
    obtain ⟨⟨⟨h1, rfl, rfl⟩, rfl⟩, rfl⟩ := hyz
    refine ⟨(((v', t', s), u'), e'), hy, ?_⟩
    rw [ExtSimplex.stepTime_map] at h1
    simp [radialGraph, ← h1, ExtSimplex.stepTime_map]
  · rintro ⟨y, hy, hyz⟩
    refine ⟨GraphInf.map f y, hy, ?_⟩
    rw [← hyz]
    simp [radialGraph, GraphInf.map, TotalInf.map, ExtSimplex.stepTime_map]

/-- At the weight zero nothing moves. -/
theorem radialGraph_zero {F : Type} {X : Type} {E : X → Type} (k : ℕ) (z : GraphInf F E d l) :
    radialGraph k (fun _ => 0) z = z := by
  simp [radialGraph, ExtSimplex.stepTime_zero, radialShift_zero]

/-- The linear part of the path on `ℝ^r`, into `ℝ^(r+k)`. -/
def radialLinear (r k : ℕ) (t : ℝ) : (Fin r → ℝ) →L[ℝ] Fin (r + k) → ℝ :=
  (1 - t) • Reduction.pad r (r + k) + t • ContinuousLinearMap.pi fun i : Fin (r + k) =>
    if h : (i : ℕ) < k then 0 else
      ContinuousLinearMap.proj (⟨(i : ℕ) - k, by have := i.2; omega⟩ : Fin r)

/-- The linear part on `ℝ^r` is the path. -/
theorem extendZero_radialLinear (k : ℕ) (t a : ℝ) (v : Fin r → ℝ) :
    extendZero (r + k)
        (radialLinear r k t v + fun i : Fin (r + k) => if (i : ℕ) < k then t * a else 0) =
      radialShift k t a (extendZero r v) := by
  funext i
  by_cases hi : i < r + k
  · by_cases hk : i < k <;> by_cases hr : i < r <;>
      simp [radialLinear, extendZero, radialShift, frontShift, Reduction.pad, hi, hk, hr]
    all_goals
      intro h
      omega
  · have h1 : ¬ i < r := by omega
    have h2 : ¬ i < k := by omega
    have h3 : ¬ i - k < r := by omega
    simp [extendZero, radialShift, frontShift, hi, h1, h2, h3]

/-- The linear part is injective. -/
theorem radialLinear_injective (r k : ℕ) (t : ℝ) : Function.Injective (radialLinear r k t) :=
  fun v v' h => radialShift_injective k t 0 (by
    rw [← extendZero_radialLinear, ← extendZero_radialLinear, h])

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {κ : Fin d → ℕ}

/-- **Moved tuples are tuples.** -/
theorem exists_radialMove (k : ℕ) (w : Fin (l + 1) → ℝ) (p : StableStrTuple F E n d m κ l) :
    ∃ q : StableStrTuple F E n d m κ l,
      q.1.1 = p.1.1 ∧ ∀ β, q.1.2 β = radialGraph k w '' p.1.2 β := by
  refine Reduction.exists_stableStrTuple_map p (Φ := radialGraph k w)
    (fun x => (radialShift k (ExtSimplex.stepTime w x.2.2) 1 x.1, x.2)) (fun z => rfl) ?_
    fun r => ⟨r + (r + k), fun σ _ _ => ?_⟩
  · intro x hx y hy h
    obtain ⟨β, z, hz, rfl⟩ := Set.mem_iUnion.1 hx
    obtain ⟨β', z', hz', rfl⟩ := Set.mem_iUnion.1 hy
    obtain ⟨⟨r, hr⟩, -⟩ := p.2
    obtain ⟨σ, -, hG⟩ := hr β
    obtain ⟨σ', -, hG'⟩ := hr β'
    obtain ⟨q, rfl⟩ := (hG ▸ hz : z ∈ σ.graphInf)
    obtain ⟨q', rfl⟩ := (hG' ▸ hz' : z' ∈ σ'.graphInf)
    have h2 : q.1.1.2 = q'.1.1.2 := (congrArg Prod.snd h :)
    have h1 : radialShift k (ExtSimplex.stepTime w q.1.1.2.2) 1 (extendZero r q.1.1.1) =
        radialShift k (ExtSimplex.stepTime w q'.1.1.2.2) 1 (extendZero r q'.1.1.1) :=
      (congrArg Prod.fst h :)
    rw [h2] at h1
    exact Prod.ext (congrArg (extendZero r) (radialShift_injective k _ _ h1)) h2
  let T : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ :=
    fun q => Real.smoothTransition (∑ i, q.2 i * w i)
  have hT : ContDiff ℝ ∞ T := Real.smoothTransition.contDiff.comp
    (ContDiff.sum fun i _ => ((contDiff_apply ℝ ℝ i).comp contDiff_snd).mul contDiff_const)
  let A := fun q : (Fin d → ℝ) × (Fin (l + 1) → ℝ) => radialLinear r k (T q)
  let b := fun q : (Fin d → ℝ) × (Fin (l + 1) → ℝ) =>
    fun i : Fin (r + k) => if (i : ℕ) < k then T q * 1 else 0
  have hA : ContDiff ℝ ∞ A := ((contDiff_const.sub hT).smul contDiff_const).add
    (hT.smul contDiff_const)
  have hb : ContDiff ℝ ∞ b := contDiff_pi.2 fun i => by
    by_cases h : (i : ℕ) < k
    · simpa [b, h] using hT
    · simpa [b, h] using contDiff_const
  refine Reduction.exists_strSimplex_affine σ hA (fun q => radialLinear_injective r k _) hb ?_ ?_
  · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
    refine isBounded_iff_forall_norm_le.2 ⟨(max C 0 + max C 0) + 1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have hy : ∀ j, |extendZero r x.1 j| ≤ max C 0 := fun j => by
      unfold extendZero
      split_ifs
      · exact ((norm_le_pi_norm _ _).trans (hC _ ⟨_, hx, rfl⟩)).trans (le_max_left _ _)
      · simp
    have hi : (A (x.2.1, x.2.2.1) x.1 + b (x.2.1, x.2.2.1)) i =
        radialShift k (T (x.2.1, x.2.2.1)) 1 (extendZero r x.1) i := by
      rw [← extendZero_radialLinear]
      simp [extendZero, i.2, A, b]
    rw [Real.norm_eq_abs]
    show |(A (x.2.1, x.2.2.1) x.1 + b (x.2.1, x.2.2.1)) i| ≤ _
    rw [hi]
    have ht0 : 0 ≤ T (x.2.1, x.2.2.1) := Real.smoothTransition.nonneg _
    have ht1 : T (x.2.1, x.2.2.1) ≤ 1 := Real.smoothTransition.le_one _
    simp only [radialShift, frontShift]
    have hu : ∀ u : ℝ, |u| ≤ max C 0 + 1 →
        |(1 - T (x.2.1, x.2.2.1)) * extendZero r x.1 i + T (x.2.1, x.2.2.1) * u| ≤
          max C 0 + max C 0 + 1 := fun u hu => by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 ht1), abs_of_nonneg ht0]
      have e1 := mul_le_mul (show 1 - T (x.2.1, x.2.2.1) ≤ 1 by linarith) (hy i) (abs_nonneg _)
        zero_le_one
      have e2 := mul_le_mul ht1 hu (abs_nonneg _) zero_le_one
      linarith
    refine hu _ ?_
    split_ifs
    · simp
    · exact (hy _).trans (le_add_of_nonneg_right zero_le_one)
  · intro x _ u _ v
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) rfl
    · exact (extendZero_radialLinear k _ 1 x.1).symm
    · show radialShift k (T (x.2.1, x.2.2.1)) 0 (extendZero r u.1) = _
      rw [← extendZero_radialLinear]
      refine congrArg _ ?_
      simp only [Reduction.moveVec, mul_zero, ite_self]
      have hd : DifferentiableAt ℝ (fun e : Ambient r d l => A e.2 e.1 + b e.2) x.toAmbient :=
        (((hA.comp contDiff_snd).clm_apply contDiff_fst).add (hb.comp contDiff_snd)).differentiable
          (by simp) _
      rw [← hd.lineDeriv_eq_fderiv, lineDeriv]
      have hline : (fun s : ℝ => A ((x.toAmbient + s • (u.1, u.2, 0)).2)
          ((x.toAmbient + s • (u.1, u.2, 0)).1) + b ((x.toAmbient + s • (u.1, u.2, 0)).2)) =
          fun s : ℝ => A (x.toAmbient.2) (x.toAmbient.1 + s • u.1) + b x.toAmbient.2 :=
        funext fun s => by simp [A, b, T]
      refine Eq.trans ?_ (congrArg (deriv · 0) hline).symm
      simp only [map_add, map_smul]
      rw [deriv_add_const, deriv_const_add, deriv_smul_const differentiableAt_id]
      simp [A]
      funext i
      simp
      rfl

end CobordismSingularities.Constancy
