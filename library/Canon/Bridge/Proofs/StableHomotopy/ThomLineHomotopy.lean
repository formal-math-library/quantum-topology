import Canon.Bridge.Proofs.StableHomotopy.ShiftBijective
import Canon.Bridge.Proofs.StableHomotopy.SpanEquivalence
import Canon.Bridge.Proofs.StableHomotopy.ThomModel
import Canon.Lemmas.StableHomotopy.LevelHomotopy
import Canon.Lemmas.StableHomotopy.LoopShift
import Canon.Lemmas.StableHomotopy.ThomLoop
import Canon.Other.Proofs.StableHomotopy.ThomContraction

/-!
# The line of the last vector in the two models

The map that makes the line of the last vector of the frame a loop coordinate, followed by the
comparison of the smaller Thom spectrum, is homotopic on every level to the comparison of the
larger one followed by the contraction of the other construction: at a time the two give the point of
the raised ball by two proper fields, and proper fields form a convex set. So the first is a weak
equivalence when the contraction is.

## Main definitions

* `StiefelThom.Comparison.lineClass`: the homotopy between the two maps on one level.

## Main statements

* `StiefelThom.Comparison.weakEquivalences_splitLine`: the map is a weak equivalence.
-/

noncomputable section

open CategoryTheory OnePoint Matrix Topology
open scoped unitInterval

open Canon.StableHomotopy (Ambient Frame ThomDatum UniversalSpace ballClass gain frameProj
  intervalChart)
open Canon.StableHomotopy.ThomDatum.Contraction (chart source turn)

namespace Canon.StableHomotopy.ThomDatum

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : ThomDatum ι)

/-- The identification of equal levels on a class. -/
theorem levelCast_mk {a b : ℕ} (h : a = b) (u : D.Point a) (v : D.Point b)
    (h1 : v.1.1 = u.1.1)
    (h2 : ∀ i k, v.1.2.1.1 i k = u.1.2.1.1 i (k.map id (Fin.cast h.symm)))
    (h3 : v.1.2.2 = OnePoint.map (fun w k => w (k.map id (Fin.cast h.symm))) u.1.2.2) :
    D.madsenTillmann.levelCast h (Quotient.mk _ u) = Quotient.mk _ v := by
  subst h
  refine congrArg (Quotient.mk _) (Subtype.ext (Prod.ext h1.symm (Prod.ext ?_ ?_)))
  · exact Subtype.ext (funext fun i => funext fun k => by
      rw [h2]; rcases k with k | k <;> rfl)
  · rw [h3]
    induction u.1.2.2 using OnePoint.rec with
    | infty => rfl
    | coe w =>
      rw [OnePoint.map_some]
      exact congrArg _ (funext fun k => by rcases k with k | k <;> rfl)

end Canon.StableHomotopy.ThomDatum

namespace StiefelThom

namespace Comparison

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {N n q : ℕ}
  {Γ Γ' P P' : Type} [Group Γ] [Group Γ'] [TopologicalSpace P] [TopologicalSpace P']
  [MulAction Γ P] [MulAction Γ' P'] {ρ : Γ →* orthogonalGroup (Fin N) ℝ}
  {ρ' : Γ' →* orthogonalGroup (Fin n) ℝ} {D : ThomDatum ι} {D' : ThomDatum ι'}

/-- The coordinates one level up of the smaller model among those of the larger: the last added
one is the contracted coordinate. -/
def lineIndex (X : D.Contraction D') (q : ℕ) : ι' ⊕ Fin (q + 1) → ι ⊕ Fin q :=
  fun k => X.ambientFun q (k.map id (Fin.cast (Nat.add_comm q 1)))

theorem lineIndex_bijective (X : D.Contraction D') (q : ℕ) :
    Function.Bijective (lineIndex X q) :=
  (X.ambientFun_bijective q).comp
    ((Equiv.refl ι').sumCongr (finCongr (Nat.add_comm q 1))).bijective

/-- Reading a vector in the coordinates one level up keeps dot products. -/
theorem dotProduct_lineIndex (X : D.Contraction D') (u v : Ambient ι q) :
    (fun k => u (lineIndex X q k)) ⬝ᵥ (fun k => v (lineIndex X q k)) = u ⬝ᵥ v :=
  Fintype.sum_bijective _ (lineIndex_bijective X q) _ _ fun _ => rfl

variable (C : Comparison ρ P D) (C' : Comparison ρ' P' D') (X : D.Contraction D')
  (h : N = n + 1) {φ : Γ →* Γ'} {ε : Γ →* ℤˣ} (hρ : IsSplitBlock h ρ ρ' φ ε) (f : C(P, P'))
  (hf : ∀ γ p, f (γ • p) = φ γ • f p) (hsgn : ∀ γ p, C.sgn (γ • p) = ε γ * C.sgn p)
  (hcoord : ∀ i, C.e (X.coord i) = Fin.castLE (by omega) (C'.e i))
  (hspecial : C.e X.special = ⟨n, by omega⟩)
  (hspace : ∀ p, C'.toSpace (f p) = UniversalSpace.map X.hom (C.toSpace p))
  (hshift : ∀ p, C'.shift (C'.sgn p) = 1)
  (hscale : ∀ p, X.Scales (C.shift (C.sgn p)) (C.sgn p))
  (hone : ∀ p, X.hom (C.shift (C.sgn p)) = 1)

/-- The point one level up at a time. -/
abbrev lineDisc (x : Disc P true q N N) (t : I) : Disc P' true (q + 1) n n :=
  Disc.splitLine h f C.sgn t x

include hcoord hspecial in
/-- The two models read the point one level up in the same coordinates. -/
theorem reindex_splitLast (u : Fin q ⊕ Fin N → ℝ) :
    reindex C'.e (splitLast h u) = fun k => reindex C.e u (lineIndex X q k) := by
  funext k
  rcases k with i | a
  · show splitLast h u (coordEquiv C'.e (q + 1) (Sum.inl i)) = _
    rw [coordEquiv_inl, splitLast_apply]
    simp [lineIndex, Canon.StableHomotopy.ThomDatum.Contraction.ambientFun, reindex, hcoord,
      splitIndex]
    rfl
  · induction a using Fin.lastCases with
    | last =>
      simp [lineIndex, Canon.StableHomotopy.ThomDatum.Contraction.ambientFun, reindex, hspecial,
        splitLast, Fin.rev_last]
    | cast b =>
      simp [lineIndex, Canon.StableHomotopy.ThomDatum.Contraction.ambientFun, reindex,
        splitLast, Fin.rev_castSucc]

include hcoord hspecial in
theorem reindexFrame_lineDisc (x : Disc P true q N N) (t : I) (i : ι') :
    (reindexFrame C'.e (C.lineDisc h f x t)).1 i =
      fun k => (reindexFrame C.e x).1 (X.coord i) (lineIndex X q k) := by
  show reindex C'.e ((splitFrame h x.1.2.1)ᵀ (C'.e i)) = _
  rw [transpose_splitFrame, C.reindex_splitLast C' X h hcoord hspecial]
  funext k
  show reindex C.e (x.1.2.1ᵀ (Fin.castLE _ (C'.e i))) _ = reindex C.e (x.1.2.1ᵀ (C.e (X.coord i))) _
  rw [hcoord]

/-- The signed height of a time on the line. -/
def signedHeight (x : Disc P true q N N) (t : I) : ℝ :=
  ((C.sgn x.1.1 : ℤ) : ℝ) * (2 * (t : ℝ) - 1)

/-- The vector in the larger model at a time. -/
def lineVector (x : Disc P true q N N) (t : I) : Ambient ι q :=
  reindex C.e x.1.2.2 + (((C.sgn x.1.1 : ℤ) : ℝ) * lineHeight t x.1.2.2) •
    (reindexFrame C.e x).1 X.special

/-- The field of the contraction. -/
def lineVectorField (x : Disc P true q N N) (t : I) : Ambient ι q :=
  frameProj (reindexFrame C.e x) (gain (reindex C.e x.1.2.2)) +
    (C.signedHeight x t / (1 - |2 * (t : ℝ) - 1|)) • (reindexFrame C.e x).1 X.special

theorem reindexFrame_orthonormal (x : Disc P true q N N) (i j : ι) :
    (reindexFrame C.e x).1 i ⬝ᵥ (reindexFrame C.e x).1 j = if i = j then 1 else 0 :=
  (reindexFrame C.e x).2 i j

include hcoord hspecial in
theorem reindex_lineDisc (x : Disc P true q N N) (t : I) :
    reindex C'.e (C.lineDisc h f x t).1.2.2 = fun k => C.lineVector X x t (lineIndex X q k) := by
  show reindex C'.e (splitLast h _) = _
  rw [C.reindex_splitLast C' X h hcoord hspecial]
  funext k
  simp only [lineVector, reindex, reindexFrame, Function.comp_apply, Pi.add_apply, Pi.smul_apply,
    hspecial]

theorem lineVector_dotProduct (x : Disc P true q N N) (t : I) :
    C.lineVector X x t ⬝ᵥ C.lineVector X x t =
      x.1.2.2 ⬝ᵥ x.1.2.2 + (2 * (t : ℝ) - 1) ^ 2 * (1 - x.1.2.2 ⬝ᵥ x.1.2.2) := by
  have hv := reindexFrame_dotProduct (e := C.e) x X.special
  rw [← lineHeight_mul_self t x.2.2.2]
  simp only [lineVector, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hv,
    (dotProduct_comm _ _).trans hv, C.reindexFrame_orthonormal, reindex_dotProduct, if_pos,
    smul_eq_mul]
  rcases Int.units_eq_one_or (C.sgn x.1.1) with e | e <;> simp [e]

theorem lineVector_lt_one {x : Disc P true q N N} {t : I}
    (hU : C.lineVector X x t ⬝ᵥ C.lineVector X x t < 1) :
    x.1.2.2 ⬝ᵥ x.1.2.2 < 1 ∧ |2 * (t : ℝ) - 1| < 1 := by
  rw [C.lineVector_dotProduct] at hU
  have hr : (2 * (t : ℝ) - 1) ^ 2 ≤ 1 := by nlinarith [t.2.1, t.2.2]
  have hS : x.1.2.2 ⬝ᵥ x.1.2.2 < 1 := lt_of_le_of_ne x.2.2.2 fun e => by
    rw [e] at hU; linarith
  refine ⟨hS, ?_⟩
  rw [← sq_lt_one_iff_abs_lt_one]
  exact lt_of_le_of_ne hr fun e => by rw [e] at hU; linarith

theorem lineVectorField_orthogonal (x : Disc P true q N N) (t : I) (i : ι') :
    (reindexFrame C.e x).1 (X.coord i) ⬝ᵥ C.lineVectorField X x t = 0 := by
  rw [lineVectorField, dotProduct_add, dotProduct_smul,
    Canon.StableHomotopy.dotProduct_frameProj, C.reindexFrame_orthonormal,
    if_neg (X.coord_ne i), smul_zero, add_zero]

theorem lineVector_dotProduct_field (x : Disc P true q N N) (t : I) :
    C.lineVector X x t ⬝ᵥ C.lineVectorField X x t =
      reindex C.e x.1.2.2 ⬝ᵥ gain (reindex C.e x.1.2.2) + √(1 - x.1.2.2 ⬝ᵥ x.1.2.2) *
        ((2 * (t : ℝ) - 1) * ((2 * (t : ℝ) - 1) / (1 - |2 * (t : ℝ) - 1|))) := by
  have hv := reindexFrame_dotProduct (e := C.e) x X.special
  simp only [lineVector, lineVectorField, signedHeight, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, Canon.StableHomotopy.dotProduct_frameProj,
    Canon.StableHomotopy.dotProduct_frameProj_of_orthogonal _ (reindexFrame_dotProduct x),
    (dotProduct_comm _ _).trans hv, C.reindexFrame_orthonormal, if_pos, smul_eq_mul, lineHeight]
  rcases Int.units_eq_one_or (C.sgn x.1.1) with e | e <;> simp [e] <;> ring

/-- The fields between the two models. -/
def lineField (τ : I) (x : Disc P true q N N) (t : I) : Ambient ι' (q + 1) :=
  (1 - (τ : ℝ)) • (fun k => C.lineVectorField X x t (lineIndex X q k)) +
    (τ : ℝ) • frameProj (reindexFrame C'.e (C.lineDisc h f x t))
      (gain (reindex C'.e (C.lineDisc h f x t).1.2.2))

include hcoord hspecial in
theorem lineField_orthogonal (τ : I) (x : Disc P true q N N) (t : I) (i : ι') :
    (reindexFrame C'.e (C.lineDisc h f x t)).1 i ⬝ᵥ C.lineField C' X h f τ x t = 0 := by
  rw [lineField, dotProduct_add, dotProduct_smul, dotProduct_smul,
    Canon.StableHomotopy.dotProduct_frameProj, smul_zero, add_zero,
    C.reindexFrame_lineDisc C' X h f hcoord hspecial, dotProduct_lineIndex,
    C.lineVectorField_orthogonal, smul_zero]

/-- The point of the smaller model at a time, at a stage of the homotopy. -/
def linePoint (τ : I) (x : Disc P true q N N) (t : I) : D'.Point (q + 1) :=
  ⟨(C'.toSpace (f x.1.1), reindexFrame C'.e (C.lineDisc h f x t),
    ballClass (reindex C'.e (C.lineDisc h f x t).1.2.2) (C.lineField C' X h f τ x t)),
    fun w hw i => by
      obtain ⟨-, rfl⟩ := Canon.StableHomotopy.ballClass_eq_coe hw
      exact C.lineField_orthogonal C' X h f hcoord hspecial τ x t i⟩

include hcoord hspecial in
theorem continuous_linePoint :
    Continuous fun z : (I × I) × Disc P true q N N =>
      C.linePoint C' X h f hcoord hspecial z.1.1 z.2 z.1.2 := by
  have hy : Continuous fun z : (I × I) × Disc P true q N N => C.lineDisc h f z.2 z.1.2 :=
    (Disc.continuous_splitLine h f.continuous C.sgn.continuous).comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hF' : Continuous fun z : (I × I) × Disc P true q N N =>
      reindexFrame C'.e (C.lineDisc h f z.2 z.1.2) := continuous_reindexFrame.comp hy
  have hW' : Continuous fun z : (I × I) × Disc P true q N N =>
      reindex C'.e (C.lineDisc h f z.2 z.1.2).1.2.2 := continuous_reindex.comp hy
  have hF : Continuous fun z : (I × I) × Disc P true q N N => reindexFrame C.e z.2 :=
    continuous_reindexFrame.comp continuous_snd
  have hW : Continuous fun z : (I × I) × Disc P true q N N => reindex C.e z.2.1.2.2 :=
    continuous_reindex.comp continuous_snd
  have hr : Continuous fun z : (I × I) × Disc P true q N N => 2 * (z.1.2 : ℝ) - 1 :=
    (continuous_const.mul (continuous_subtype_val.comp
      (continuous_snd.comp continuous_fst))).sub continuous_const
  have hs : Continuous fun z : (I × I) × Disc P true q N N => C.signedHeight z.2 z.1.2 :=
    ((continuous_of_discreteTopology (f := fun s : ℤˣ => ((s : ℤ) : ℝ))).comp
      (C.sgn.continuous.comp ((continuous_fst.comp continuous_subtype_val).comp
        continuous_snd))).mul hr
  have hdom : ∀ z : (I × I) × Disc P true q N N,
      reindex C'.e (C.lineDisc h f z.2 z.1.2).1.2.2 ⬝ᵥ
        reindex C'.e (C.lineDisc h f z.2 z.1.2).1.2.2 < 1 →
      C.lineVector X z.2 z.1.2 ⬝ᵥ C.lineVector X z.2 z.1.2 < 1 := fun z hz => by
    rwa [C.reindex_lineDisc C' X h f hcoord hspecial, dotProduct_lineIndex] at hz
  refine Continuous.subtype_mk ((C'.toSpace.continuous.comp (f.continuous.comp
    ((continuous_fst.comp continuous_subtype_val).comp continuous_snd))).prodMk (hF'.prodMk
      (Canon.StableHomotopy.continuous_ballClass hW' ?_
        (Canon.StableHomotopy.exists_bound_convex (fun z => z.1.1.2) ?_ ?_)))) _
  · have hτ : Continuous fun z : (I × I) × Disc P true q N N => (z.1.1 : ℝ) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    refine ((continuousOn_const.sub hτ.continuousOn).smul (continuousOn_pi.2 fun k =>
      (continuous_apply (A := fun _ => ℝ) (lineIndex X q k)).comp_continuousOn ?_)).add
        (hτ.continuousOn.smul ?_)
    · refine (Canon.StableHomotopy.continuous_frameProj.comp_continuousOn (hF.continuousOn.prodMk
        (Canon.StableHomotopy.continuousOn_gain.comp hW.continuousOn fun z hz => ?_))).add
          ((hs.continuousOn.div (continuous_const.sub hr.abs).continuousOn fun z hz => ?_).smul
            (continuous_pi fun k => (Frame.continuous_coord X.special k).comp hF).continuousOn)
      · show reindex C.e z.2.1.2.2 ⬝ᵥ reindex C.e z.2.1.2.2 < 1
        rw [reindex_dotProduct]
        exact (C.lineVector_lt_one X (hdom z hz)).1
      · exact (sub_pos.2 (C.lineVector_lt_one X (hdom z hz)).2).ne'
    · exact Canon.StableHomotopy.continuous_frameProj.comp_continuousOn (hF'.continuousOn.prodMk
        (Canon.StableHomotopy.continuousOn_gain.comp hW'.continuousOn fun z hz => hz))
  · intro M
    obtain ⟨b₁, hb₁, h₁⟩ := Canon.StableHomotopy.exists_bound_gain (ι := ι) q M
    obtain ⟨b₂, hb₂, h₂⟩ := Canon.StableHomotopy.exists_bound_height
      (max M 0 / √(1 - max b₁ 0))
    have hc : max b₁ 0 < 1 := max_lt hb₁ zero_lt_one
    have hc' : max b₂ 0 < 1 := max_lt hb₂ zero_lt_one
    refine ⟨max b₁ 0 + (1 - max b₁ 0) * max b₂ 0, ?_, fun z hz hM => ?_⟩
    · nlinarith [mul_pos (sub_pos.2 hc) (sub_pos.2 hc')]
    obtain ⟨hS, hr1⟩ := C.lineVector_lt_one X (hdom z hz)
    rw [C.reindex_lineDisc C' X h f hcoord hspecial, dotProduct_lineIndex] at hM ⊢
    rw [C.lineVector_dotProduct_field] at hM
    rw [C.lineVector_dotProduct]
    set r := 2 * (z.1.2 : ℝ) - 1 with hr_def
    set S := z.2.1.2.2 ⬝ᵥ z.2.1.2.2 with hS_def
    have hW1 : reindex C.e z.2.1.2.2 ⬝ᵥ reindex C.e z.2.1.2.2 < 1 := by rwa [reindex_dotProduct]
    have hg := Canon.StableHomotopy.dotProduct_gain_nonneg hW1
    have hp : 0 ≤ r * (r / (1 - |r|)) := by
      rw [← mul_div_assoc]
      exact div_nonneg (mul_self_nonneg r) (sub_pos.2 hr1).le
    have hb : S ≤ max b₁ 0 := by
      rw [hS_def, ← reindex_dotProduct C.e]
      exact (h₁ _ hW1 (by nlinarith [Real.sqrt_nonneg (1 - S)])).trans (le_max_left _ _)
    have hr2 : r ^ 2 ≤ max b₂ 0 := by
      refine (h₂ r ((sq_lt_one_iff_abs_lt_one r).2 hr1)
        ((le_div_iff₀ (Real.sqrt_pos.2 (sub_pos.2 hc))).2 ?_)).trans (le_max_left _ _)
      calc r * (r / (1 - |r|)) * √(1 - max b₁ 0) ≤ r * (r / (1 - |r|)) * √(1 - S) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hp
        _ ≤ max M 0 := le_trans (by linarith [mul_comm (√(1 - S)) (r * (r / (1 - |r|)))])
            (le_max_left _ _)
    nlinarith [le_max_right b₂ 0, mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hc'.le)]
  · intro M
    obtain ⟨b, hb, hbd⟩ := Canon.StableHomotopy.exists_bound_gain (ι := ι') (q + 1) M
    refine ⟨b, hb, fun z hz hM => hbd _ hz ?_⟩
    rwa [Canon.StableHomotopy.dotProduct_frameProj_of_orthogonal _
      (reindexFrame_dotProduct (C.lineDisc h f z.2 z.1.2))] at hM

include hρ hf hsgn in
theorem linePoint_smul (τ : I) (γ : Γ) (x : Disc P true q N N) (t : I) :
    C.linePoint C' X h f hcoord hspecial τ (Disc.smul ρ γ x) t =
      C'.hom (φ γ) • C.linePoint C' X h f hcoord hspecial τ x t := by
  have hy : C.lineDisc h f (Disc.smul ρ γ x) t = Disc.smul ρ' (φ γ) (C.lineDisc h f x t) :=
    Disc.splitLine_smul h hρ hf hsgn t γ x
  have hF := C'.reindexFrame_smul (φ γ) (C.lineDisc h f x t)
  have hsp : (reindexFrame C.e (Disc.smul ρ γ x)).1 X.special =
      ((ε γ : ℤ) : ℝ) • (reindexFrame C.e x).1 X.special := by
    funext k
    show (x.1.2.1 * (ρ γ⁻¹).1) (coordEquiv C.e q k) (C.e X.special) =
      ((ε γ : ℤ) : ℝ) * x.1.2.1 (coordEquiv C.e q k) (C.e X.special)
    rw [hspecial, Matrix.mul_apply, Finset.sum_eq_single (⟨n, by omega⟩ : Fin N) (fun c _ hc => ?_)
      (by simp), (hρ γ⁻¹).2.2, map_inv, Int.units_inv_eq_self, mul_comm]
    have hlt : (c : ℕ) < n := lt_of_le_of_ne (by omega) fun e => hc (Fin.ext e)
    rw [show c = Fin.castLE (by omega) (⟨c, hlt⟩ : Fin n) from rfl, ((hρ γ⁻¹).2.1 _).2, mul_zero]
  have hfield : C.lineVectorField X (Disc.smul ρ γ x) t = C.lineVectorField X x t := by
    rw [lineVectorField, lineVectorField, hsp, C.reindexFrame_smul,
      Canon.StableHomotopy.frameProj_smul, smul_smul, signedHeight, signedHeight,
      show (Disc.smul ρ γ x).1.1 = γ • x.1.1 from rfl, hsgn]
    refine congrArg (fun r : ℝ => _ + r • _) ?_
    rcases Int.units_eq_one_or (ε γ) with e | e <;> simp [e, neg_div]
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
  · show C'.toSpace (f (γ • x.1.1)) = C'.hom (φ γ) • C'.toSpace (f x.1.1)
    rw [hf, C'.toSpace_smul]
  · show reindexFrame C'.e (C.lineDisc h f (Disc.smul ρ γ x) t) = _
    rw [hy]
    exact hF
  · show ballClass (reindex C'.e (C.lineDisc h f (Disc.smul ρ γ x) t).1.2.2)
      (C.lineField C' X h f τ (Disc.smul ρ γ x) t) = _
    rw [lineField, hfield, hy, hF, Canon.StableHomotopy.frameProj_smul]
    rfl

include hρ hf hsgn hshift in
theorem rel_linePoint (τ t : I) (a b : Disc P true q N N ⊕ Unit) (hab : Rel ρ a b) :
    (D'.thomSetoid (q + 1))
      (Sum.elim (fun x => C.linePoint C' X h f hcoord hspecial τ x t)
        (fun _ => ⟨(UniversalSpace.point, Frame.standard ι' (q + 1), ∞),
          fun w hw => absurd hw.symm (coe_ne_infty w)⟩) a)
      (Sum.elim (fun x => C.linePoint C' X h f hcoord hspecial τ x t)
        (fun _ => ⟨(UniversalSpace.point, Frame.standard ι' (q + 1), ∞),
          fun w hw => absurd hw.symm (coe_ne_infty w)⟩) b) := by
  have hinf : ∀ x : Disc P true q N N, x.1.2.2 ⬝ᵥ x.1.2.2 = 1 →
      (C.linePoint C' X h f hcoord hspecial τ x t).1.2.2 = ∞ := fun x hx =>
    Canon.StableHomotopy.ballClass_of_not_lt (by
      rw [reindex_dotProduct, Disc.splitLine_isCollapsed h f C.sgn t x (Or.inr (Or.inr hx))]
      exact lt_irrefl 1) _
  rcases hab with hab | ⟨γ, rfl⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rcases a with x | u
      exacts [hinf x hab.1, rfl]
    · rcases b with x | u
      exacts [hinf x hab.2, rfl]
  · rcases a with x | u
    · refine Or.inr ⟨_, C'.shift_mem (φ γ) (f x.1.1), ?_⟩
      show _ • C.linePoint C' X h f hcoord hspecial τ x t =
        C.linePoint C' X h f hcoord hspecial τ (Disc.smul ρ γ x) t
      rw [hshift, hshift, C.linePoint_smul C' X h hρ f hf hsgn hcoord hspecial, one_mul, inv_one,
        mul_one]
    · exact Or.inl ⟨rfl, rfl⟩

/-- The map of Thom spaces at a time, at a stage of the homotopy. -/
def lineClass (z : Space ρ P true N q × (I × I)) : D'.ThomSpace (q + 1) :=
  Quotient.map' (Sum.elim (fun x => C.linePoint C' X h f hcoord hspecial z.2.1 x z.2.2)
    fun _ => ⟨(UniversalSpace.point, Frame.standard ι' (q + 1), ∞),
      fun w hw => absurd hw.symm (coe_ne_infty w)⟩)
    (C.rel_linePoint C' X h hρ f hf hsgn hcoord hspecial hshift z.2.1 z.2.2) z.1

theorem continuous_lineClass :
    Continuous (C.lineClass (q := q) C' X h hρ f hf hsgn hcoord hspecial hshift) := by
  refine isQuotientMap_quotient_mk'.continuous_lift_prod_left ?_
  have h' : Continuous (Sum.elim
      (fun p : Disc P true q N N × (I × I) =>
        C.linePoint C' X h f hcoord hspecial p.2.1 p.1 p.2.2)
      (fun _ : Unit × (I × I) => (⟨(UniversalSpace.point, Frame.standard ι' (q + 1), ∞),
        fun w hw => absurd hw.symm (coe_ne_infty w)⟩ : D'.Point (q + 1))) ∘
        (Homeomorph.sumProdDistrib : (Disc P true q N N ⊕ Unit) × (I × I) ≃ₜ _)) :=
    (((C.continuous_linePoint C' X h f hcoord hspecial).comp continuous_swap).sumElim
      continuous_const).comp (Homeomorph.continuous _)
  refine (continuous_quotient_mk'.comp h').congr ?_
  rintro ⟨x | u, t⟩ <;> rfl

theorem lineClass_eq_base (z : Space ρ P true N q) (τ t : I)
    (ht : z = Space.base ρ ∨ t = 0 ∨ t = 1) :
    C.lineClass C' X h hρ f hf hsgn hcoord hspecial hshift (z, (τ, t)) =
      D'.basePoint (q + 1) := by
  rcases ht with rfl | ht
  · rfl
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · refine Quotient.sound (Or.inl ⟨Canon.StableHomotopy.ballClass_of_not_lt (by
        rw [reindex_dotProduct, Disc.splitLine_isCollapsed h f C.sgn t x
          (ht.imp id Or.inl)]
        exact lt_irrefl 1) _, rfl⟩)
    · rfl

/-- At the end of the homotopy it is the line followed by the comparison. -/
theorem lineClass_one (z : Space ρ P true N q) (t : I) :
    C.lineClass C' X h hρ f hf hsgn hcoord hspecial hshift (z, (1, t)) =
      C'.classFun 0 (Space.splitLine h hρ hf hsgn (z, t)) := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · refine congrArg (Quotient.mk _) ?_
      show C.linePoint C' X h f hcoord hspecial 1 x t =
        C'.shift (C'.sgn (f x.1.1)) • C'.plainPoint 0 (C.lineDisc h f x t)
      rw [hshift, one_smul]
      refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
      show ballClass _ _ = ballClass _ _
      rw [Canon.StableHomotopy.fieldAt_zero, lineField, Set.Icc.coe_one, sub_self, zero_smul,
        zero_add, one_smul]
    · exact (C'.classFun_base 0).symm

include hspace hscale hone in
/-- At the start of the homotopy it is the comparison followed by the contraction. -/
theorem lineClass_zero (z : Space ρ P true N q) (t : I) :
    C.lineClass C' X h hρ f hf hsgn hcoord hspecial hshift (z, (0, t)) =
      D'.madsenTillmann.levelCast (Nat.add_comm 1 q) (X.pointClass (C.classFun 0 z, t)) := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · refine (D'.levelCast_mk (Nat.add_comm 1 q) (X.point (C.point 0 x, t)) _ ?_ (fun i k => ?_)
        ?_).symm.trans rfl
      · show C'.toSpace (f x.1.1) = UniversalSpace.map X.hom (C.point 0 x).1.1
        rw [hspace]
        refine Eq.symm ((UniversalSpace.map_smul X.hom _ _).trans ?_)
        rw [hone, one_smul]
        rfl
      · show (reindexFrame C'.e (C.lineDisc h f x t)).1 i k =
          (X.frame (D.ρ (C.shift (C.sgn x.1.1)) • reindexFrame C.e x)).1 i _
        rw [X.frame_smul (hscale x.1.1), hone, map_one, one_smul,
          C.reindexFrame_lineDisc C' X h f hcoord hspecial]
        rfl
      · have hlv : X.loopVector (source (C.point 0 x, t)) =
            X.loopVector (source (C.plainPoint 0 x, turn (C.sgn x.1.1) t)) :=
          X.loopVector_smul (hscale x.1.1) _ t
        show ballClass _ _ = OnePoint.map _ (X.loopVector (source (C.point 0 x, t)))
        rw [hlv]
        by_cases hU : C.lineVector X x t ⬝ᵥ C.lineVector X x t < 1
        · obtain ⟨hS, hr⟩ := C.lineVector_lt_one X hU
          rw [Canon.StableHomotopy.ballClass_of_lt (by
            rwa [C.reindex_lineDisc C' X h f hcoord hspecial, dotProduct_lineIndex])]
          have ht : intervalChart (C.signedHeight x t / (1 - |2 * (t : ℝ) - 1|)) =
              turn (C.sgn x.1.1) t := by
            have hend : t ≠ 0 ∧ t ≠ 1 :=
              ⟨fun e => by subst e; simp at hr, fun e => by subst e; norm_num at hr⟩
            rcases Int.units_eq_one_or (C.sgn x.1.1) with e | e
            · simpa [signedHeight, turn, e] using
                Canon.StableHomotopy.intervalChart_stretch hend.1 hend.2
            · have hn : ((-1 : ℤˣ) = 1) = False := by decide
              simp only [signedHeight, turn, e, hn, if_false]
              rw [show ((((-1 : ℤˣ) : ℤ) : ℝ) * (2 * (t : ℝ) - 1)) / (1 - |2 * (t : ℝ) - 1|) =
                -((2 * (t : ℝ) - 1) / (1 - |2 * (t : ℝ) - 1|)) by
                  rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
                    neg_div],
                Canon.StableHomotopy.intervalChart_neg,
                Canon.StableHomotopy.intervalChart_stretch hend.1 hend.2]
          let c : Canon.StableHomotopy.ThomDatum.Contraction.Chart ι q :=
            ⟨(C.signedHeight x t / (1 - |2 * (t : ℝ) - 1|), reindexFrame C.e x,
              frameProj (reindexFrame C.e x) (gain (reindex C.e x.1.2.2))),
              fun i => Canon.StableHomotopy.dotProduct_frameProj _ _ i⟩
          have hc : chart c = source (C.plainPoint 0 x, turn (C.sgn x.1.1) t) := by
            refine Subtype.ext (Prod.ext ht (Prod.ext rfl ?_))
            refine Eq.symm ((Canon.StableHomotopy.ballClass_of_lt (by
              rwa [reindex_dotProduct]) _).trans ?_)
            rw [Canon.StableHomotopy.fieldAt_zero]
            rfl
          rw [← hc, X.loopVector_chart, OnePoint.map_some, OnePoint.coe_eq_coe, lineField,
            Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
          rfl
        · rw [Canon.StableHomotopy.ballClass_of_not_lt (by
            rwa [C.reindex_lineDisc C' X h f hcoord hspecial, dotProduct_lineIndex])]
          rw [X.loopVector_collapse _ ?_, OnePoint.map_infty]
          by_cases hS : x.1.2.2 ⬝ᵥ x.1.2.2 < 1
          · have hr : |2 * (t : ℝ) - 1| = 1 := by
              rcases (abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩ :
                |2 * (t : ℝ) - 1| ≤ 1).lt_or_eq with hlt | heq
              · refine absurd ?_ hU
                rw [C.lineVector_dotProduct]
                nlinarith [(sq_lt_one_iff_abs_lt_one _).2 hlt]
              · exact heq
            have ht : t = 0 ∨ t = 1 := by
              rcases abs_eq (zero_le_one' ℝ) |>.1 hr with e | e
              · exact Or.inr (Subtype.ext (by rw [Set.Icc.coe_one]; linarith))
              · exact Or.inl (Subtype.ext (by rw [Set.Icc.coe_zero]; linarith))
            rcases Int.units_eq_one_or (C.sgn x.1.1) with e | e <;>
              rcases ht with rfl | rfl <;>
                simp [source, turn, e, show (-1 : ℤˣ) ≠ 1 by decide]
          · exact Or.inr (Or.inr (Canon.StableHomotopy.ballClass_of_not_lt (by
              rwa [reindex_dotProduct]) _))
    · refine Eq.trans ?_ (congrArg (fun y => D'.madsenTillmann.levelCast (Nat.add_comm 1 q)
        (X.pointClass (y, t))) (C.classFun_base 0).symm)
      refine Eq.trans (D'.madsenTillmann.levelCast_base (Nat.add_comm 1 q)).symm ?_
      exact congrArg _
        (Quotient.sound (Or.inl ⟨rfl, X.loopVector_collapse _ (Or.inr (Or.inr rfl))⟩))

include hspace hscale hone hcoord hspecial hshift in
/-- The line of the last vector is a weak equivalence when the two comparisons and the contraction
are. -/
theorem weakEquivalences_splitLine
    (L : spectrum ρ P true N ⟶ (spectrum ρ' P' true n).shiftOne.loop)
    (hL : ∀ q (z : Space ρ P true N q) (t : I),
      (SequentialSpectrum.Hom.app L q z : Path _ _) t = Space.splitLine h hρ hf hsgn (z, t))
    (hC : SequentialSpectrum.weakEquivalences C.spectrumMap)
    (hC' : SequentialSpectrum.weakEquivalences C'.spectrumMap)
    (hX : Canon.StableHomotopy.stableEquivalences X.spectrumMap) :
    SequentialSpectrum.weakEquivalences L := by
  let E := D'.madsenTillmann
  let right : spectrum ρ P true N ⟶ (SequentialSpectrum.ofOther.obj E).shiftOne.loop :=
    C.spectrumMap ≫ (show SequentialSpectrum.ofOther.obj D.madsenTillmann ⟶
        (SequentialSpectrum.ofOther.obj (E.shift 1)).loop from
      SequentialSpectrum.ofOther.map X.spectrumMap) ≫
      SequentialSpectrum.loopMap (SequentialSpectrum.shiftOfOtherIso E).hom
  let left : spectrum ρ P true N ⟶ (SequentialSpectrum.ofOther.obj E).shiftOne.loop :=
    L ≫ SequentialSpectrum.loopMap (SequentialSpectrum.shiftOneMap C'.spectrumMap)
  let H : ∀ k, C((spectrum ρ P true N).space k × I,
      (SequentialSpectrum.ofOther.obj E).shiftOne.loop.space k) := fun k =>
    ⟨fun p =>
      ({ toFun := fun t => C.lineClass C' X h hρ f hf hsgn hcoord hspecial hshift (p.1, (p.2, t))
         continuous_toFun :=
          (C.continuous_lineClass C' X h hρ f hf hsgn hcoord hspecial hshift).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))
         source' := C.lineClass_eq_base C' X h hρ f hf hsgn hcoord hspecial hshift _ _ _
          (Or.inr (Or.inl rfl))
         target' := C.lineClass_eq_base C' X h hρ f hf hsgn hcoord hspecial hshift _ _ _
          (Or.inr (Or.inr rfl)) } : Path (D'.basePoint (k + 1)) (D'.basePoint (k + 1))),
      Path.continuous_uncurry_iff.1
        ((C.continuous_lineClass C' X h hρ f hf hsgn hcoord hspecial hshift).comp
          ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))⟩
  have heq : ∀ p, right.homotopyGroupMap p = left.homotopyGroupMap p := fun p =>
    SequentialSpectrum.homotopyGroupMap_eq_of_levelHomotopy H
      (fun k z => Path.ext (funext fun t =>
        C.lineClass_zero C' X h hρ f hf hsgn hcoord hspecial hspace hshift hscale hone z t))
      (fun k z => Path.ext (funext fun t =>
        (C.lineClass_one C' X h hρ f hf hsgn hcoord hspecial hshift z t).trans
          (congrArg (C'.classFun 0) (hL k z t).symm)))
      (fun k τ => Path.ext (funext fun t =>
        C.lineClass_eq_base C' X h hρ f hf hsgn hcoord hspecial hshift _ _ _ (Or.inl rfl))) p
  have hX' : SequentialSpectrum.weakEquivalences (SequentialSpectrum.ofOther.map X.spectrumMap) :=
    (SequentialSpectrum.stableEquivalences_toOther_iff _).1 hX
  have hiso : SequentialSpectrum.weakEquivalences
      (SequentialSpectrum.loopMap (SequentialSpectrum.shiftOfOtherIso E).hom) :=
    (SequentialSpectrum.weakEquivalences_loopMap_iff _).2
      (SequentialSpectrum.weakEquivalences.of_isIso _)
  have hright : SequentialSpectrum.weakEquivalences right :=
    MorphismProperty.comp_mem _ _ _ hC (MorphismProperty.comp_mem _ _ _ hX' hiso)
  have hleft : SequentialSpectrum.weakEquivalences left := fun p => by
    rw [← heq p]
    exact hright p
  refine MorphismProperty.of_postcomp (W' := SequentialSpectrum.weakEquivalences)
    SequentialSpectrum.weakEquivalences L _ ?_ hleft
  exact (SequentialSpectrum.weakEquivalences_loopMap_iff _).2
    fun p => by
      have := SequentialSpectrum.bijective_homotopyGroupMap_shiftOneMap C'.spectrumMap (hC' (p - 1))
      rwa [sub_add_cancel] at this

end Comparison

end StiefelThom
