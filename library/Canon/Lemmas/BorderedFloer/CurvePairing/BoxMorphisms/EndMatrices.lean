/-
Structures of an arc system as matrices on the ends of its arcs.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Parts
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Turns

/-!
# Matrices on ends

The corners of the structure of an arc system are the ends of its arcs with the strands, so the
structure is the matrix of the arcs there, and the composites of three short arcs are the runs of
three steps from the side two.  A matrix on ends comes from one over the torus algebra when it
does not lead to a lower side and does not see the passage to the opposite end within a side.

## Main definitions

* `BorderedFloer.CurvePairing.ArcSystem.cornerEnd`: the end of a corner.
* `BorderedFloer.CurvePairing.ArcSystem.IsSideValued`: a matrix over the torus algebra.

## Main statements

* `BorderedFloer.CurvePairing.ArcSystem.cornerMatrix_δ`: the structure on ends.
* `BorderedFloer.CurvePairing.ArcSystem.cornerMatrix_shortcut`: with the composites added.
-/

noncomputable section

namespace BorderedFloer.CurvePairing

open CurveClassification CurveTwist Matrix

namespace ArcSystem

variable {n : ℕ} (B : ArcSystem n)

/-- Ends are their crossings and sides. -/
theorem end_eq_iff {e f : B.Arc × Bool} :
    (B.endpoint e).1 = (B.endpoint f).1 ∧ B.endSideAt e = B.endSideAt f ↔ e = f := by
  refine ⟨fun ⟨h₁, h₂⟩ => B.endpoint.injective ?_, fun h => ⟨by rw [h], by rw [h]⟩⟩
  rw [← B.endWith_side (B.endpoint e), ← B.endWith_side (B.endpoint f), h₁]
  exact congrArg (B.endWith _) h₂

variable {N : TypeD (B.Pos × Fin n)} (hN : B.IsDefined N)

section

include hN

/-- An entry of the structure between two ends. -/
theorem δ_apply_ends (e f : B.Arc × Bool) (c c' : Fin n) :
    (N.δ ((B.endpoint e).1, c) ((B.endpoint f).1, c')).1 (B.endSideAt e) (B.endSideAt f) =
      B.arcMatrix (e, c) (f, c') := by
  rw [hN.2]
  show _ = (B.arcStep e).row c (f, c')
  obtain ⟨p, b⟩ := e
  cases b
  · rw [show B.arcStep (p, false) = some ((p, true), (B.link p).1) from rfl, Edge.row_some]
    rw [Finset.sum_eq_single p ?_ (by simp)]
    · by_cases h : f = (p, true)
      · subst h; simp [endSideAt]
      · rw [if_neg h, if_neg fun h' => h (B.end_eq_iff.1 ⟨h'.2.2.1, h'.2.2.2⟩)]
    · intro q _ hq
      exact if_neg fun h => hq (congrArg Prod.fst (B.end_eq_iff.1 ⟨h.1, h.2.1⟩)).symm
  · rw [show B.arcStep (p, true) = none from rfl, Edge.row_none]
    exact Finset.sum_eq_zero fun q _ =>
      if_neg fun h => Bool.noConfusion (congrArg Prod.snd (B.end_eq_iff.1 ⟨h.1, h.2.1⟩))

omit hN in
/-- An arc to the neighbouring side is a step. -/
theorem partEdge_eq_step {e : B.Arc × Bool} {s t : Fin 4} (he : B.endSideAt e = s)
    (hs : s ≠ 3) (ht : t = s + 1) :
    B.partEdge s t (B.endpoint e).1 =
      (B.strandStep e).map fun fM => ((B.endpoint fM.1).1, fM.2) := by
  have hi : B.idem (B.endpoint e).1 = sideIdem s := by
    rw [← he]; exact (B.sideIdem_side _ _).symm
  have hend : B.endpoint.symm (B.endWith (B.endpoint e).1 s) = e := by
    rw [← he, endSideAt, B.endWith_side, Equiv.symm_apply_apply]
  obtain ⟨p, b⟩ := e
  have hlt := B.endSideAt_lt p
  rw [partEdge, if_pos hi, hend, strandStep, he]
  cases b
  · by_cases h : B.endSideAt (p, true) = t
    · simp [h, ← ht, transport, oppEnd]
    · simp [h, ← ht]
  · rw [if_neg (fun h => Bool.noConfusion h.1), if_neg]
    · rfl
    · intro h
      simp only [Bool.not_true] at h
      rw [he, h] at hlt
      exact (show ∀ a : Fin 4, a ≠ 3 → ¬ (a + 1 < a) by decide) s hs hlt

/-- The composite of three short coefficients between two ends. -/
theorem shortBlocks_apply (e f : B.Arc × Bool) (he : B.endSideAt e = 0) (hf : B.endSideAt f = 3)
    (c c' : Fin n) :
    (CurveTwist.block N.δ 2 3 * (CurveTwist.block N.δ 1 2 * CurveTwist.block N.δ 0 1)) ((B.endpoint e).1, c) ((B.endpoint f).1, c') =
      B.tripleStep (e, c) (f, c') := by
  rw [B.block_δ hN, B.block_δ hN, B.block_δ hN, edgeMatrix_mul, edgeMatrix_mul, tripleStep]
  have hW : ∀ g : B.Arc × Bool → Edge (B.Arc × Bool) n,
      (B.weightMatrix fun _ s => if s = 2 then 1 else 0) * edgeMatrix g =
        edgeMatrix fun u => if B.endSideAt u = 2 then g u else none := fun g => by
    ext x y
    rw [weightMatrix, Matrix.diagonal_mul, edgeMatrix_apply, edgeMatrix_apply]
    split_ifs <;> simp
  simp only [pow_succ, pow_zero, Matrix.one_mul, edgeMatrix_mul, Matrix.mul_assoc, hW]
  rw [edgeMatrix_apply, edgeMatrix_apply, Edge.comp_some, Edge.scale_one]
  have h2 : B.endSideAt (B.oppEnd e) = 2 := by rw [endSideAt_oppEnd, he]; rfl
  rw [if_pos h2]
  have hi : (B.endpoint (B.oppEnd e)).1 = (B.endpoint e).1 := by simp [oppEnd]
  rw [← hi, B.partEdge_eq_step h2 (by decide) (by decide)]
  rcases hu : B.strandStep (B.oppEnd e) with - | ⟨u, M⟩
  · simp
  have hu1 : B.endSideAt u = 1 := by rw [(B.strandStep_eq_some hu).2.2, h2]; rfl
  simp only [Option.map_some, Edge.comp_some]
  rw [B.partEdge_eq_step hu1 (by decide) (by decide)]
  rcases hv : B.strandStep u with - | ⟨v, M'⟩
  · simp
  have hv0 : B.endSideAt v = 0 := by rw [(B.strandStep_eq_some hv).2.2, hu1]; rfl
  simp only [Option.map_some, Edge.comp_some]
  rw [B.partEdge_eq_step hv0 (by decide) (by decide)]
  simp only [Edge.scale_some, Edge.comp_some]
  rcases hw : B.strandStep v with - | ⟨w, M''⟩
  · simp
  have hw3 : B.endSideAt w = 3 := by rw [(B.strandStep_eq_some hw).2.2, hv0]; rfl
  simp only [Option.map_some, Edge.scale_some, Edge.row_some, Matrix.mul_assoc]
  by_cases h : f = w
  · simp [h]
  · have h' : (B.endpoint f).1 ≠ (B.endpoint w).1 := fun h' =>
      h (B.end_eq_iff.1 ⟨h', hf.trans hw3.symm⟩)
    simp [h, h']

omit hN in
/-- Each step lowers the side by one. -/
theorem endSideAt_of_pow_ne_zero {k : ℕ} {a b : (B.Arc × Bool) × Fin n}
    (h : (B.strandMatrix ^ k) a b ≠ 0) : B.endSideAt b.1 + Fin.ofNat 4 k = B.endSideAt a.1 := by
  induction k generalizing b with
  | zero =>
    rw [pow_zero] at h
    obtain rfl : a = b := by_contra fun hne => h (Matrix.one_apply_ne hne)
    simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨M', hM'⟩ := exists_eq_some_of_edgeMatrix_ne_zero (right_ne_zero_of_mul hu)
    rw [← ih (left_ne_zero_of_mul hu), (B.strandStep_eq_some hM').2.2,
      show Fin.ofNat 4 (k + 1) = Fin.ofNat 4 k + 1 from Fin.ext (by simp [Fin.val_add])]
    abel

omit hN in
/-- The runs of three steps lead from the lowest to the highest side. -/
theorem tripleStep_ne_zero {x y : (B.Arc × Bool) × Fin n} (h : B.tripleStep x y ≠ 0) :
    B.endSideAt x.1 = 0 ∧ B.endSideAt y.1 = 3 := by
  rw [tripleStep, Matrix.mul_assoc, Matrix.mul_apply] at h
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨M, hM⟩ := exists_eq_some_of_edgeMatrix_ne_zero (left_ne_zero_of_mul hz)
  have hzx : z.1 = B.oppEnd x.1 := (Prod.ext_iff.1 (Option.some.inj hM)).1.symm
  have hz' := right_ne_zero_of_mul hz
  rw [weightMatrix, Matrix.diagonal_mul] at hz'
  have h2 : B.endSideAt z.1 = 2 := by
    by_contra hne
    exact left_ne_zero_of_mul hz' (if_neg hne)
  have hG := right_ne_zero_of_mul hz'
  constructor
  · rw [hzx, endSideAt_oppEnd] at h2
    revert h2
    generalize B.endSideAt x.1 = a
    revert a; decide
  · have := B.endSideAt_of_pow_ne_zero hG
    rw [h2] at this
    revert this
    generalize B.endSideAt y.1 = a
    revert a; decide

end

/-- A matrix on ends comes from one over the torus algebra. -/
structure IsSideValued (A : Matrix ((B.Arc × Bool) × Fin n) ((B.Arc × Bool) × Fin n) (ZMod 2)) :
    Prop where
  /-- Nothing leads to a lower side. -/
  eq_zero_of_lt : ∀ x y, B.endSideAt y.1 < B.endSideAt x.1 → A x y = 0
  /-- Within a side the opposite ends see the same. -/
  opp_apply : ∀ x y, B.endSideAt x.1 = B.endSideAt y.1 →
    A (B.oppEnd x.1, x.2) (B.oppEnd y.1, y.2) = A x y

namespace IsSideValued

variable {B} {A A' : Matrix ((B.Arc × Bool) × Fin n) ((B.Arc × Bool) × Fin n) (ZMod 2)}

/-- The identity. -/
theorem one : B.IsSideValued 1 where
  eq_zero_of_lt x y h := Matrix.one_apply_ne fun e => h.ne (by rw [e])
  opp_apply x y _ := by
    have h : ((B.oppEnd x.1, x.2) : (B.Arc × Bool) × Fin n) = (B.oppEnd y.1, y.2) ↔ x = y :=
      ⟨fun h => Prod.ext (by simpa [oppEnd_oppEnd] using congrArg (fun z => B.oppEnd z.1) h)
        (congrArg Prod.snd h :), fun h => by rw [h]⟩
    simp only [Matrix.one_apply, h]

/-- A sum. -/
theorem add (hA : B.IsSideValued A) (hA' : B.IsSideValued A') : B.IsSideValued (A + A') where
  eq_zero_of_lt x y h := by simp [hA.eq_zero_of_lt x y h, hA'.eq_zero_of_lt x y h]
  opp_apply x y h := by simp [hA.opp_apply x y h, hA'.opp_apply x y h]

/-- A product. -/
theorem mul (hA : B.IsSideValued A) (hA' : B.IsSideValued A') : B.IsSideValued (A * A') where
  eq_zero_of_lt x y h := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    rcases lt_or_ge (B.endSideAt z.1) (B.endSideAt x.1) with hz | hz
    · rw [hA.eq_zero_of_lt x z hz, zero_mul]
    · rw [hA'.eq_zero_of_lt z y (h.trans_le hz), mul_zero]
  opp_apply x y h := by
    simp only [Matrix.mul_apply]
    have hflip : ∀ a b : Fin 4, a + 2 = b + 2 ↔ a = b := by decide
    let σ : (B.Arc × Bool) × Fin n ≃ (B.Arc × Bool) × Fin n :=
      Function.Involutive.toPerm (fun z => (B.oppEnd z.1, z.2)) fun z => by simp [oppEnd_oppEnd]
    refine (Equiv.sum_comp σ _).symm.trans (Finset.sum_congr rfl fun z _ => ?_)
    show A _ (B.oppEnd z.1, z.2) * A' (B.oppEnd z.1, z.2) _ = _
    by_cases hz : B.endSideAt x.1 = B.endSideAt z.1
    · rw [hA.opp_apply x z hz, hA'.opp_apply z y (hz.symm.trans h)]
    · have key : ∀ {M M' : Matrix ((B.Arc × Bool) × Fin n) ((B.Arc × Bool) × Fin n) (ZMod 2)}
          {u v w : (B.Arc × Bool) × Fin n}, B.IsSideValued M → B.IsSideValued M' →
          B.endSideAt u.1 = B.endSideAt w.1 → B.endSideAt u.1 ≠ B.endSideAt v.1 →
          M u v * M' v w = 0 := fun {M M' u v w} hM hM' huw huv => by
        rcases lt_or_gt_of_ne huv with hlt | hlt
        · rw [hM'.eq_zero_of_lt v w (huw ▸ hlt), mul_zero]
        · rw [hM.eq_zero_of_lt u v hlt, zero_mul]
      rw [key hA hA' h hz, key hA hA' (by simp [endSideAt_oppEnd, h])
        (by simpa [endSideAt_oppEnd, hflip] using hz)]

/-- A power. -/
theorem pow (hA : B.IsSideValued A) : ∀ k, B.IsSideValued (A ^ k)
  | 0 => by rw [pow_zero]; exact one
  | k + 1 => by rw [pow_succ]; exact (pow hA k).mul hA

/-- A finite sum. -/
theorem sum {ι : Type*} (s : Finset ι)
    {F : ι → Matrix ((B.Arc × Bool) × Fin n) ((B.Arc × Bool) × Fin n) (ZMod 2)}
    (h : ∀ i ∈ s, B.IsSideValued (F i)) : B.IsSideValued (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => add) ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩ h

end IsSideValued

/-- The end of a corner. -/
def cornerEnd : Corner N ≃ (B.Arc × Bool) × Fin n where
  toFun p := (B.endpoint.symm (B.endWith p.1.1.1 p.1.2), p.1.1.2)
  invFun x := ⟨(((B.endpoint x.1).1, x.2), B.endSideAt x.1),
    (hN.1 _).trans (B.sideIdem_side _ _).symm⟩
  left_inv p := by
    refine Subtype.ext (Prod.ext (Prod.ext ?_ rfl) ?_)
    · simp [endWith]
    · show B.endSideAt _ = _
      rw [endSideAt, Equiv.apply_symm_apply, B.side_endWith ((hN.1 p.1.1).symm.trans p.2)]
  right_inv x := Prod.ext (by
    show B.endpoint.symm (B.endWith _ (B.endSideAt x.1)) = x.1
    rw [endSideAt, B.endWith_side, Equiv.symm_apply_apply]) rfl

/-- The side of the end of a corner. -/
theorem endSideAt_cornerEnd (p : Corner N) : B.endSideAt (B.cornerEnd hN p).1 = p.side := by
  conv_rhs => rw [← (B.cornerEnd hN).symm_apply_apply p]
  rfl

/-- The crossing of the end of a corner. -/
theorem endpoint_cornerEnd (p : Corner N) :
    ((B.endpoint (B.cornerEnd hN p).1).1, (B.cornerEnd hN p).2) = p.1.1 := by
  conv_rhs => rw [← (B.cornerEnd hN).symm_apply_apply p]
  rfl

/-- The end of the opposite corner. -/
theorem cornerEnd_opp (p : Corner N) :
    B.cornerEnd hN p.opp = (B.oppEnd (B.cornerEnd hN p).1, (B.cornerEnd hN p).2) := by
  rw [← Equiv.eq_symm_apply]
  refine Subtype.ext (Prod.ext ?_ ?_)
  · show p.1.1 = ((B.endpoint (B.oppEnd _)).1, _)
    rw [← B.endpoint_cornerEnd hN p]
    simp [oppEnd]
  · show p.1.2 + 2 = B.endSideAt (B.oppEnd _)
    rw [endSideAt_oppEnd, B.endSideAt_cornerEnd hN]
    rfl

/-- The matrices that come from the torus algebra are algebra valued on corners. -/
theorem isAlgebraValued_submatrix
    {A : Matrix ((B.Arc × Bool) × Fin n) ((B.Arc × Bool) × Fin n) (ZMod 2)}
    (hA : B.IsSideValued A) {N' : TypeD (B.Pos × Fin n)} (hN' : B.IsDefined N') :
    IsAlgebraValued (A.submatrix (B.cornerEnd hN) (B.cornerEnd hN')) where
  eq_zero_of_lt p q h := hA.eq_zero_of_lt _ _
    (by rwa [B.endSideAt_cornerEnd hN, B.endSideAt_cornerEnd hN'])
  opp_apply p q h := by
    simp only [Matrix.submatrix_apply, cornerEnd_opp]
    exact hA.opp_apply _ _ (by rwa [B.endSideAt_cornerEnd hN, B.endSideAt_cornerEnd hN'])

include hN

/-- **The structure on ends.** -/
theorem cornerMatrix_δ :
    cornerMatrix N N N.δ = B.arcMatrix.submatrix (B.cornerEnd hN) (B.cornerEnd hN) := by
  ext p q
  obtain ⟨x, rfl⟩ := (B.cornerEnd hN).symm.surjective p
  obtain ⟨y, rfl⟩ := (B.cornerEnd hN).symm.surjective q
  rw [Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact B.δ_apply_ends hN x.1 y.1 x.2 y.2

/-- **The structure with the composites, on ends.** -/
theorem cornerMatrix_shortcut (h₀ : CurveTwist.block N.δ 0 0 = 0) (h₁ : CurveTwist.block N.δ 1 1 = 0) :
    cornerMatrix (shortcut N h₀ h₁) (shortcut N h₀ h₁) (shortcut N h₀ h₁).δ =
      (B.arcMatrix + B.tripleStep).submatrix (B.cornerEnd hN) (B.cornerEnd hN) := by
  ext p q
  obtain ⟨x, rfl⟩ := (B.cornerEnd hN).symm.surjective p
  obtain ⟨y, rfl⟩ := (B.cornerEnd hN).symm.surjective q
  rw [Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Matrix.add_apply]
  show (N.δ _ _ + shortcutPart N _ _).1 (B.endSideAt x.1) (B.endSideAt y.1) = _
  rw [AddMemClass.coe_add, Matrix.add_apply]
  refine congrArg₂ (· + ·) (B.δ_apply_ends hN x.1 y.1 x.2 y.2) ?_
  have key : ∀ (a : ZMod 2) (s t : Fin 4),
      (TorusAlgebra.ofCoeffs 0 0 0 0 0 0 0 a).1 s t = if s = 0 ∧ t = 3 then a else 0 := by
    intro a s t
    fin_cases s <;> fin_cases t <;> rfl
  show (TorusAlgebra.ofCoeffs 0 0 0 0 0 0 0
    ((CurveTwist.block N.δ 2 3 * (CurveTwist.block N.δ 1 2 * CurveTwist.block N.δ 0 1)) _ _)).1 _ _ = _
  rw [key]
  by_cases h : B.endSideAt x.1 = 0 ∧ B.endSideAt y.1 = 3
  · rw [if_pos h]
    exact B.shortBlocks_apply hN x.1 y.1 h.1 h.2 x.2 y.2
  · rw [if_neg h]
    exact (by_contra fun hne => h (B.tripleStep_ne_zero (Ne.symm hne)))

end ArcSystem

end BorderedFloer.CurvePairing
