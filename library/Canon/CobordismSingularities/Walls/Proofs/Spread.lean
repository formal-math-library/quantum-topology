import Canon.CobordismSingularities.Test.Proofs.LinearMove
import Canon.CobordismSingularities.Walls.Proofs.Defs

/-!
# Spreading bordisms with a domain wall

Spreading to the even positions fixes the first one, so it moves bordisms with a domain wall and
commutes with the positive part and with the reflection.  When the translations `e` and `e'` agree
at the even positions and differ at some odd one, spreading keeps the translated sides
apart and brings them apart at its end: the difference of two positions which spreads to that of
`e'` and `e` would not have finite support.

## Main definitions

* `CobordismSingularities.Walls.IsOffset e e'`: the hypothesis on the translations.
* `CobordismSingularities.Walls.spreadWall w p`, `spreadWallPairing n d M K`: spread tuples.

## Main results

* `CobordismSingularities.Walls.IsSeparated.spreadWall`: separation is kept.
* `CobordismSingularities.Walls.isSeparated_spreadWall_one`: it holds at the end.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Bundle Set
  Function HigherBord
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Walls

open Test CobordismProgram CobordismProgram.Fold
open CobordismProgram.Retract (weightTime contDiff_weightTime weightTime_mem_Icc
  weightTime_eq_stepTime interWeight)

variable {n d l l' m r : ℕ} {k : Fin d → ℕ}

/-- Spreading is a motion. -/
theorem isSeqMotion_spreadPath (w : Fin (l + 1) → ℝ) :
    IsSeqMotion (l := l) fun s => spreadPath (weightTime w s.1) := fun r => by
  let A₀ : ℝ → (Fin r → ℝ) →L[ℝ] Fin (r + r) → ℝ := fun t => LinearMap.toContinuousLinearMap
    { toFun := fun v i => spreadPath t (extendZero r v) i
      map_add' := fun v v' => by
        funext i
        by_cases h : (i : ℕ) % 2 = 0 <;> by_cases h₁ : (i : ℕ) < r <;>
          by_cases h₂ : (i : ℕ) / 2 < r <;>
          simp [spreadPath, spreadVec, extendZero, h, h₁, h₂] <;> ring
      map_smul' := fun c v => by
        funext i
        by_cases h : (i : ℕ) % 2 = 0 <;> by_cases h₁ : (i : ℕ) < r <;>
          by_cases h₂ : (i : ℕ) / 2 < r <;>
          simp [spreadPath, spreadVec, extendZero, h, h₁, h₂] <;> ring }
  have hA₀ : ContDiff ℝ ∞ A₀ := contDiff_clm_apply_iff.2 fun v => contDiff_pi.2 fun i =>
    ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hA₀.continuous.continuousOn
  refine ⟨r + r, fun s => A₀ (weightTime w s), B, hA₀.comp (contDiff_weightTime w),
    fun s v v' h => ?_, fun s => hB _ (weightTime_mem_Icc w s),
    fun s v => spreadPath_extendZero r _ v⟩
  refine spreadPath_injective (t := weightTime w s) ?_
  rw [spreadPath_extendZero, spreadPath_extendZero r (weightTime w s) v']
  exact congrArg (extendZero (r + r)) h

/-- A tuple with a domain wall spread at the time of the weights. -/
def spreadWall (w : Fin (l + 1) → ℝ) (p : StableWallTuple n d m k l) :
    StableWallTuple n d m k l :=
  motionWall (isSeqMotion_spreadPath w) (fun _ _ => spreadPath_apply_zero _ _) p

/-- **The positive part of a spread tuple is the spread positive part.** -/
theorem plus_spreadWall (w : Fin (l + 1) → ℝ) (p : StableWallTuple n d m k l) :
    (spreadWall w p).plus = spreadTuple w p.plus :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β =>
    (image_spreadGraph_inter_halfSpace w (p.1.1.2 β)).symm)))

/-- The spread commutes with the reflection of sequences. -/
theorem reflSeq_spreadPath (t : ℝ) (v : ℕ → ℝ) :
    reflSeq (spreadPath t v) = spreadPath t (reflSeq v) := by
  have h : ∀ u : ℕ → ℝ, reflSeq u = update u 0 (-(u 0)) := fun u => funext fun i => by
    by_cases hi : i = 0 <;> simp [reflSeq, hi]
  rw [h, h, spreadPath_apply_zero, spreadPath_update]

/-- **Spreading commutes with the reflection.** -/
theorem spreadWall_reflTuple (w : Fin (l + 1) → ℝ) (p : StableWallTuple n d m k l) :
    spreadWall w (reflTuple p) = reflTuple (spreadWall w p) := by
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
  show spreadGraph w '' (reflTriple '' p.1.1.2 β) = reflTriple '' (spreadGraph w '' p.1.1.2 β)
  simp only [Set.image_image]
  refine Set.image_congr fun z _ => ?_
  simp [reflTriple, spreadGraph, seqMove, reflSeq_spreadPath, frameCoord]

/-- With the weight zero at all vertices nothing is spread. -/
theorem spreadWall_zero (p : StableWallTuple n d m k l) : spreadWall (fun _ => 0) p = p :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun _ =>
    (Set.image_congr fun z _ => spreadGraph_zero z).trans (Set.image_id _))))

/-- The homotopy from the identity to the spread, as a pairing with the interval. -/
def spreadWallPairing (n d : ℕ) (M : HigherCat.SegalGamma)
    (K : (Fin d → SimplexCategory)ᵒᵖ) :
    ((PBordFrWallGamma n d).obj M).obj K ⊗ (Δ[1] : SSet.{0}) ⟶
      ((PBordFrWallGamma n d).obj M).obj K where
  app L := TypeCat.ofHom fun p => spreadWall (interWeight p.2) p.1
  naturality L L' f := by
    ext p : 3
    refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β => ?_)))
    exact (preimage_map_spreadGraph f.unop.toOrderHom (interWeight p.2) (p.1.1.1.2 β)).symm

/-- The homotopy begins at the identity. -/
theorem spreadWallPairing_zero (M : HigherCat.SegalGamma)
    (K : (Fin d → SimplexCategory)ᵒᵖ) : SSet.ι₀ ≫ spreadWallPairing n d M K = 𝟙 _ := by
  ext L p
  have hw : interWeight (SSet.ι₀.app L p).2 = fun _ => 0 := funext fun _ => Nat.cast_zero
  exact (congrArg (fun w => spreadWall w p) hw).trans (spreadWall_zero p)

/-! ### Separation -/

/-- The translations agree at the even positions and differ at some odd one. -/
structure IsOffset (e e' : ℕ → ℝ) : Prop where
  /-- They agree at the even positions. -/
  even : ∀ i, i % 2 = 0 → e i = e' i
  /-- They differ. -/
  ne : e ≠ e'


/-- The spread is additive. -/
theorem spreadPath_sub (t : ℝ) (v v' : ℕ → ℝ) :
    spreadPath t (v - v') = spreadPath t v - spreadPath t v' := by
  funext i
  by_cases h : i % 2 = 0 <;> simp [spreadPath, spreadVec, h] <;> ring

/-- **A sequence with finite support spreads to one that vanishes at the even positions and
nowhere else only at the time zero.** -/
theorem eq_zero_of_spreadPath_eq {t : ℝ} {D c : ℕ → ℝ} {N : ℕ} (hD : ∀ i, N ≤ i → D i = 0)
    (hc : ∀ i, i % 2 = 0 → c i = 0) (hne : c ≠ 0) (h : spreadPath t D = c) : t = 0 := by
  by_contra ht
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  have hodd : j % 2 = 1 := by
    by_contra h2
    exact hj (hc j (by omega))
  have hDj : D j ≠ 0 := fun h0 => hj (by rw [← h, spreadPath_of_odd _ _ hodd, h0, mul_zero]; rfl)
  have key : ∀ a, D (2 ^ a * j) ≠ 0 := by
    intro a
    induction a with
    | zero => simpa using hDj
    | succ a ih =>
      intro h0
      have h2 := congrFun h (2 * (2 ^ a * j))
      rw [hc _ (by omega), spreadPath, spreadVec, if_pos (by omega),
        Nat.mul_div_cancel_left _ two_pos, show 2 * (2 ^ a * j) = 2 ^ (a + 1) * j by ring, h0,
        mul_zero, zero_add] at h2
      exact ih ((mul_eq_zero.1 h2).resolve_left ht)
  refine key N (hD _ ?_)
  calc N ≤ 2 ^ N := N.lt_two_pow_self.le
    _ ≤ 2 ^ N * j := Nat.le_mul_of_pos_right _ (by omega)

/-- The positions of the triples of a tuple with a wall have bounded support. -/
theorem exists_supportBound (p : StableWallTuple n d m k l) :
    ∃ N, ∀ β, ∀ z ∈ p.1.1.2 β, ∀ i, N ≤ i → z.1.1.1 i = 0 := by
  obtain ⟨⟨r, hσ⟩, -⟩ := p.1.2
  refine ⟨r, fun β z hz i hi => ?_⟩
  obtain ⟨σ, -, hG⟩ := hσ β
  obtain ⟨x, -, hx⟩ : z.1.1 ∈ Total.toInf '' σ.M := by
    rw [← σ.image_graphInf]
    exact ⟨z, hG.symm ▸ hz, rfl⟩
  rw [← hx]
  exact dif_neg (not_lt.2 hi)

variable {e e' : ℕ → ℝ}

/-- Two spread points whose translations agree have the time zero and agreed before. -/
theorem spread_translate_eq (he : IsOffset e e') {t : ℝ} {v v' : ℕ → ℝ} {N : ℕ}
    (hv : ∀ i, N ≤ i → v i = 0) (hv' : ∀ i, N ≤ i → v' i = 0)
    (h : spreadPath t v + e = reflSeq (spreadPath t v') + e') :
    t = 0 ∧ v + e = reflSeq v' + e' := by
  rw [reflSeq_spreadPath] at h
  have h2 : spreadPath t (v - reflSeq v') = e' - e := by
    rw [spreadPath_sub]
    exact sub_eq_sub_iff_add_eq_add.2 (h.trans (add_comm _ _))
  have ht : t = 0 := by
    refine eq_zero_of_spreadPath_eq (N := N + 1) (fun i hi => ?_) (fun i hi => ?_) ?_ h2
    · rw [Pi.sub_apply, hv i (by omega), reflSeq_of_ne (by omega), hv' i (by omega), sub_zero]
    · rw [Pi.sub_apply, he.even i hi, sub_self]
    · exact sub_ne_zero.2 fun hh => he.ne hh.symm
  refine ⟨ht, ?_⟩
  rwa [ht, spreadPath_zero_time, spreadPath_zero_time] at h

/-- **Spreading keeps the translated sides apart.** -/
theorem IsSeparated.spreadWall (he : IsOffset e e') {p : StableWallTuple n d m k l}
    (h : IsSeparated n d e e' p.1.1.2) (w : Fin (l + 1) → ℝ) :
    IsSeparated n d e e' (Walls.spreadWall w p).1.1.2 := by
  obtain ⟨N, hN⟩ := exists_supportBound p
  rintro β β' _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩ hq h0 h0' heq
  replace hq : u'.1.1.2 = u.1.1.2 := hq
  replace h0 : 0 ≤ u.1.1.1 0 := (spreadGraph_fst_zero w u).1 ▸ h0
  replace h0' : u'.1.1.1 0 ≤ 0 := (spreadGraph_fst_zero w u').1 ▸ h0'
  have heq' : spreadPath (weightTime w u.1.1.2.2.1) u.1.1.1 + e =
      reflSeq (spreadPath (weightTime w u'.1.1.2.2.1) u'.1.1.1) + e' := heq
  rw [show u'.1.1.2 = u.1.1.2 from hq] at heq'
  exact h β β' u hu u' hu' hq h0 h0'
    (spread_translate_eq he (hN β u hu) (hN β' u' hu') heq').2

/-- **With the weight one at all vertices the translated sides come apart.** -/
theorem isSeparated_spreadWall_one (he : IsOffset e e') (p : StableWallTuple n d m k l) :
    IsSeparated n d e e' (Walls.spreadWall (fun _ => 1) p).1.1.2 := by
  obtain ⟨N, hN⟩ := exists_supportBound p
  rintro β β' _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩ hq - - heq
  replace hq : u'.1.1.2 = u.1.1.2 := hq
  have heq' : spreadPath (weightTime (fun _ => 1) u.1.1.2.2.1) u.1.1.1 + e =
      reflSeq (spreadPath (weightTime (fun _ => 1) u'.1.1.2.2.1) u'.1.1.1) + e' := heq
  have hw : ∀ s : ExtSimplex l, weightTime (fun _ => 1) s.1 = 1 := fun s => by
    rw [weightTime_eq_stepTime, ExtSimplex.stepTime_one]
  rw [hw, hw] at heq'
  exact one_ne_zero (spread_translate_eq he (hN β u hu) (hN β' u' hu') heq').1

end CobordismSingularities.Walls
