import Canon.Geometry.Manifold.Bordism.FramedTwo
import Canon.Lemmas.Bordism.FramedCircleDisc
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

open Matrix unitInterval Real

noncomputable section

namespace Bordism

open OrthoFramedPoints OrthoFramedArcs

/-- `rotationPath n s` is the rotation by `2πns`. -/
theorem rotationPath_coe (n : ℤ) (s : I) :
    (rotationPath n s : Matrix (Fin 2) (Fin 2) ℝ) = rotationMatrix (2 * π * n * s) := rfl

/-- `rotationPath n` starts at the identity. -/
theorem rotationPath_zero (n : ℤ) : rotationPath n 0 = 1 := by
  apply Subtype.ext
  rw [rotationPath_coe]
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotationMatrix]

/-- `rotationPath n` ends at the identity (`n` full turns). -/
theorem rotationPath_one (n : ℤ) : rotationPath n 1 = 1 := by
  apply Subtype.ext
  have hc : cos (2 * π * n) = 1 := by
    rw [show 2 * π * (n : ℝ) = n * (2 * π) by ring]; exact cos_int_mul_two_pi n
  have hs : sin (2 * π * n) = 0 := by
    rw [show 2 * π * (n : ℝ) = ((2 * n : ℤ) : ℝ) * π by push_cast; ring]; exact sin_int_mul_pi _
  rw [rotationPath_coe, Set.Icc.coe_one, mul_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotationMatrix, hc, hs]

/-- Degenerate case `n = 0`: with no turns, `rotationPath 0` is the constant path at the identity
(the framing of `c`). Fails if `rotationPath` does not scale the angle by the number of turns.
Catalogue: qt-con-right-and-left-adjoints-of-the-evaluation-bordism-e. -/
theorem rotationPath_zero_turns (s : I) : rotationPath 0 s = 1 := by
  apply Subtype.ext
  rw [rotationPath_coe]
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotationMatrix]

/-- Turning backwards is turning forwards along the reversed parameter. -/
theorem rotationPath_neg (n : ℤ) (s : I) : rotationPath n s = rotationPath (-n) (σ s) := by
  apply Subtype.ext
  rw [rotationPath_coe, rotationPath_coe]
  have e : 2 * π * ((-n : ℤ) : ℝ) * ((σ s : I) : ℝ) = 2 * π * n * s - n * (2 * π) := by
    rw [coe_symm_eq]; push_cast; ring
  simp only [rotationMatrix, e, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]

/-- `ρ² = 1`. -/
theorem reflectLast_mul_self : reflectLast * reflectLast = 1 := by
  apply Subtype.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [reflectLast]

/-- `0 ≠ 1` in `[0,1]`. -/
theorem unitInterval_zero_ne_one : (0 : I) ≠ 1 := by
  intro h; have := congrArg Subtype.val h; norm_num at this

/-- `0 < 1` in `[0,1]`. -/
theorem unitInterval_zero_lt_one : (0 : I) < 1 := by
  rw [← Subtype.coe_lt_coe]; norm_num

/-- The two ends of a one-arc family whose ends all have kind `k`, end `t = 0` first. -/
def endsEquiv (k : ArcEnd) : {_x : Unit × Bool // k = k} ≃ Unit ⊕ Unit where
  toFun x := if x.1.2 then .inr () else .inl ()
  invFun y := y.elim (fun _ => ⟨((), false), rfl⟩) (fun _ => ⟨((), true), rfl⟩)
  left_inv := by rintro ⟨⟨⟨⟩, _ | _⟩, h⟩ <;> rfl
  right_inv := by rintro (⟨⟩ | ⟨⟩) <;> rfl

/-- `1/4 ∈ [0,1]`. -/
def quarter : I := ⟨1 / 4, by norm_num⟩

/-- `1/2 ∈ [0,1]`. -/
def half : I := ⟨1 / 2, by norm_num⟩

/-- The family with no arcs. -/
def emptyArcs : OrthoFramedArcs (Fin 2) := ⟨Empty, fun i => Empty.elim i, fun i => Empty.elim i⟩

/-- The empty family has no incoming end. -/
theorem emptyArcs_source_isEmpty : IsEmpty emptyArcs.sourcePoints.carrier :=
  ⟨fun x => Empty.elim x.1.1⟩

/-- The empty family has no outgoing end. -/
theorem emptyArcs_target_isEmpty : IsEmpty emptyArcs.targetPoints.carrier :=
  ⟨fun x => Empty.elim x.1.1⟩

/-- `e` has no outgoing end. -/
theorem evaluation_target_isEmpty : IsEmpty evaluation.targetPoints.carrier :=
  ⟨fun x => by simpa [evaluation] using x.2⟩

/-- The identification of the (no) outgoing ends of `∅` with the incoming ends of `∅`. -/
def emptyEndsIso : emptyArcs.targetPoints.Iso emptyArcs.sourcePoints :=
  ⟨@Equiv.equivOfIsEmpty _ _ emptyArcs_target_isEmpty emptyArcs_source_isEmpty,
    fun p => (emptyArcs_target_isEmpty.false p).elim⟩

/-- The identification of the (no) outgoing ends of `e` with the incoming ends of `∅`. -/
def evaluationEmptyIso : evaluation.targetPoints.Iso emptyArcs.sourcePoints :=
  ⟨@Equiv.equivOfIsEmpty _ _ evaluation_target_isEmpty emptyArcs_source_isEmpty,
    fun p => (evaluation_target_isEmpty.false p).elim⟩

/-- `e` drawn with its parameter reversed: constant framing `ρ`, both ends incoming. -/
def evaluationReversed : OrthoFramedArcs (Fin 2) :=
  ⟨Unit, fun _ => ContinuousMap.const I reflectLast, fun _ _ => .incoming⟩

/-- The identity 1-morphism `id_+`: one arc, standard framing, incoming at `0`, outgoing
at `1`. -/
def idPos : OrthoFramedArcs (Fin 2) :=
  ⟨Unit, fun _ => rotationPath 0, fun _ b => if b then .outgoing else .incoming⟩

/-- The affine embedding `t ↦ (t + k) / 4` of `[0,1]` onto its `k`-th quarter. -/
def quarterPiece (k : ℕ) (hk : k ≤ 3) : C(I, I) where
  toFun t := ⟨((t : ℝ) + k) / 4, div_nonneg (add_nonneg (nonneg t) (Nat.cast_nonneg k))
    (by norm_num), by
      have : (k : ℝ) ≤ 3 := by exact_mod_cast hk
      rw [div_le_one (by norm_num)]; linarith [le_one t]⟩
  continuous_toFun :=
    ((continuous_subtype_val.add continuous_const).div_const _).subtype_mk _

/-- The value of `quarterPiece`. -/
theorem quarterPiece_coe (k : ℕ) (hk : k ≤ 3) (t : I) :
    (quarterPiece k hk t : ℝ) = ((t : ℝ) + k) / 4 := rfl

/-- When two quarter pieces meet. -/
theorem quarterPiece_eq_iff {j k : ℕ} (hj : j ≤ 3) (hk : k ≤ 3) (t t' : I) :
    quarterPiece j hj t = quarterPiece k hk t' ↔ (t : ℝ) + j = t' + k := by
  rw [Subtype.ext_iff, quarterPiece_coe, quarterPiece_coe]
  constructor <;> intro h <;> linarith

/-- A quarter piece is injective. -/
theorem quarterPiece_injective (k : ℕ) (hk : k ≤ 3) : Function.Injective (quarterPiece k hk) :=
  fun t t' h => Subtype.ext (by rw [quarterPiece_eq_iff] at h; linarith)

/-- A quarter piece preserves the direction. -/
theorem quarterPiece_zero_lt_one (k : ℕ) (hk : k ≤ 3) :
    quarterPiece k hk 0 < quarterPiece k hk 1 := by
  rw [← Subtype.coe_lt_coe, quarterPiece_coe, quarterPiece_coe, Set.Icc.coe_zero, Set.Icc.coe_one]
  linarith

/-- The ends of the S-diagram's first column matched to those of its second. -/
def zigzagEndsMap : (Unit ⊕ Unit) × Bool → (Unit ⊕ Unit) × Bool
  | (.inl _, _) => (.inl (), false)
  | (.inr _, false) => (.inl (), true)
  | (.inr _, true) => (.inr (), false)

/-- The inverse of `zigzagEndsMap` on the matched ends. -/
def zigzagEndsInv : (Unit ⊕ Unit) × Bool → (Unit ⊕ Unit) × Bool
  | (.inl _, false) => (.inl (), true)
  | (.inl _, true) => (.inr (), false)
  | (.inr _, _) => (.inr (), true)

/-- The identification `t(id_+ ⊔ c) ≅ s(e ⊔ id_+)` of the S-diagram: `+ ↦ +`, `- ↦ -`,
`+ ↦ +`. -/
def zigzagEndsIso :
    (idPos.sum coevaluation).targetPoints.Iso (evaluation.sum idPos).sourcePoints where
  equiv :=
    { toFun := fun x => ⟨zigzagEndsMap x.1, by rcases x with ⟨⟨⟨⟩ | ⟨⟩, _ | _⟩, h⟩ <;> rfl⟩
      invFun := fun y => ⟨zigzagEndsInv y.1, by rcases y with ⟨⟨⟨⟩ | ⟨⟩, _ | _⟩, h⟩ <;> rfl⟩
      left_inv := by
        rintro ⟨⟨⟨⟩ | ⟨⟩, _ | _⟩, h⟩
        · cases h
        all_goals rfl
      right_inv := by
        rintro ⟨⟨⟨⟩ | ⟨⟩, _ | _⟩, h⟩
        · rfl
        · rfl
        · rfl
        · cases h }
  frame_equiv := by
    rintro ⟨⟨⟨⟩ | ⟨⟩, _ | _⟩, h⟩
    · cases h
    · show rotationPath 0 0 = rotationPath 0 1; rw [rotationPath_zero, rotationPath_one]
    · show rotationPath 0 1 * reflectLast = rotationPath 0 0 * reflectLast
      rw [rotationPath_zero, rotationPath_one]
    · show rotationPath 0 0 = rotationPath 0 1; rw [rotationPath_zero, rotationPath_one]

/-- Test (Figure 22): the source of `e` is `(+) ⊔ (-)`, `+` at `t = 0`. Fails if `e` has
outgoing ends, if the end framings omit `ρ`, or if the dual does not reflect the framing.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem evaluation_source : Nonempty (evaluation.sourcePoints.Iso (posPoint.sum negPoint)) :=
  ⟨⟨endsEquiv .incoming, by
    rintro ⟨⟨⟨⟩, _ | _⟩, h⟩
    · show (1 : orthogonalGroup (Fin 2) ℝ) = rotationPath 0 0; rw [rotationPath_zero]
    · show 1 * reflectLast = rotationPath 0 1 * reflectLast; rw [rotationPath_one]⟩⟩

/-- Test (Figure 22): the target of `c` is `(-) ⊔ (+)`, `-` at `t = 0`. Fails if `c` has
incoming ends, or if the reflected end is put at the wrong end.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem coevaluation_target : Nonempty (coevaluation.targetPoints.Iso (negPoint.sum posPoint)) :=
  ⟨⟨endsEquiv .outgoing, by
    rintro ⟨⟨⟨⟩, _ | _⟩, h⟩
    · show 1 * reflectLast = rotationPath 0 0 * reflectLast; rw [rotationPath_zero]
    · show (1 : orthogonalGroup (Fin 2) ℝ) = rotationPath 0 1; rw [rotationPath_one]⟩⟩

/-- Degenerate case: the source of `c` is empty, `c : ∅⁰ → (-) ⊔ (+)`. Fails if `c` has an
incoming end.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem coevaluation_source_isEmpty : IsEmpty coevaluation.sourcePoints.carrier :=
  ⟨by rintro ⟨x, h⟩; simp [OrthoFramedArcs.coevaluation] at h⟩

/-- Pieces that land in the intervals of `C`, cover them, meet only at identified ends and keep
framings and outer ends make `C`, without circles, a composite. -/
theorem isGluing_of_pieces {A B C : OrthoFramedArcs (Fin 2)}
    {φ : A.targetPoints.Iso B.sourcePoints}
    (a₁ : A.ι → C.ι) (p₁ : A.ι → C(I, I)) (a₂ : B.ι → C.ι) (p₂ : B.ι → C(I, I))
    (h1 : ∀ i, Function.Injective (p₁ i)) (h2 : ∀ i, Function.Injective (p₂ i))
    (h3 : ∀ i t, C.frame (a₁ i) (p₁ i t) =
      if p₁ i 0 < p₁ i 1 then A.frame i t else A.frame i t * reflectLast)
    (h4 : ∀ i t, C.frame (a₂ i) (p₂ i t) =
      if p₂ i 0 < p₂ i 1 then B.frame i t else B.frame i t * reflectLast)
    (hcov : ∀ k s, (∃ i t, a₁ i = k ∧ p₁ i t = s) ∨ ∃ i t, a₂ i = k ∧ p₂ i t = s)
    (hi1 : ∀ i i' t t', a₁ i = a₁ i' → p₁ i t = p₁ i' t' → i = i')
    (hi2 : ∀ i i' t t', a₂ i = a₂ i' → p₂ i t = p₂ i' t' → i = i')
    (hm : ∀ i i' t t', a₁ i = a₂ i' → p₁ i t = p₂ i' t' → ∃ x : A.targetPoints.carrier,
      x.1.1 = i ∧ t = (if x.1.2 then 1 else 0) ∧ (φ.equiv x).1.1 = i' ∧
        t' = (if (φ.equiv x).1.2 then 1 else 0))
    (hx : ∀ x : A.targetPoints.carrier, a₁ x.1.1 = a₂ (φ.equiv x).1.1 ∧
      p₁ x.1.1 (if x.1.2 then 1 else 0) =
        p₂ (φ.equiv x).1.1 (if (φ.equiv x).1.2 then 1 else 0))
    (hk1 : ∀ i b, A.kind i b ≠ .outgoing → ∃ b', p₁ i (if b then 1 else 0) = (if b' then 1 else 0) ∧
      C.kind (a₁ i) b' = A.kind i b)
    (hk2 : ∀ i b, B.kind i b ≠ .incoming → ∃ b', p₂ i (if b then 1 else 0) = (if b' then 1 else 0) ∧
      C.kind (a₂ i) b' = B.kind i b)
    (hb : ∀ k (b : Bool), (∃ i b', A.kind i b' ≠ .outgoing ∧ a₁ i = k ∧
      p₁ i (if b' then 1 else 0) = (if b then 1 else 0)) ∨
      ∃ i b', B.kind i b' ≠ .incoming ∧ a₂ i = k ∧
        p₂ i (if b' then 1 else 0) = (if b then 1 else 0)) :
    IsGluing A B φ C.toCurves := by
  refine OrthoFramedCurves.isGluing_of_unitInterval (fun i => .inl (a₁ i)) p₁ (fun i => .inl (a₂ i))
    p₂ (fun z => Empty.elim z) (fun z => Empty.elim z) h3 h4 (fun z => Empty.elim z)
    (fun z => Empty.elim z) (fun z => Empty.elim z) (fun z => Empty.elim z) (fun z => Empty.elim z)
    (fun _ k _ => Empty.elim k) (fun _ k _ => Empty.elim k) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (k | z) s
    · rcases hcov k s with ⟨i, t, h, ht⟩ | ⟨i, t, h, ht⟩
      exacts [Or.inl ⟨i, t, congrArg Sum.inl h, ht⟩,
        Or.inr (Or.inl ⟨i, t, congrArg Sum.inl h, ht⟩)]
    · exact Empty.elim z
  · intro i i' t t' h ht
    obtain rfl := hi1 i i' t t' (Sum.inl_injective h) ht
    exact ⟨rfl, h1 i ht⟩
  · intro i i' t t' h ht
    obtain rfl := hi2 i i' t t' (Sum.inl_injective h) ht
    exact ⟨rfl, h2 i ht⟩
  · exact fun i i' t t' h ht => hm i i' t t' (Sum.inl_injective h) ht
  · exact fun x => ⟨congrArg Sum.inl (hx x).1, (hx x).2⟩
  · intro i b h
    obtain ⟨b', hp, hkind⟩ := hk1 i b h
    exact ⟨a₁ i, b', rfl, hp, hkind⟩
  · intro i b h
    obtain ⟨b', hp, hkind⟩ := hk2 i b h
    exact ⟨a₂ i, b', rfl, hp, hkind⟩
  · intro k b
    rcases hb k b with ⟨i, b', h, hk, hp⟩ | ⟨i, b', h, hk, hp⟩
    exacts [Or.inl ⟨i, b', h, congrArg Sum.inl hk, hp⟩,
      Or.inr ⟨i, b', h, congrArg Sum.inl hk, hp⟩]

/-- Degenerate case: `e` glued to the empty 1-morphism along no ends is `e`, each arc embedded by
the identity. Fails if `IsGluing` is unsatisfiable for a trivial composite, or if it applies `ρ`
where the embedding preserves direction.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem isGluing_evaluation_empty :
    IsGluing evaluation emptyArcs evaluationEmptyIso evaluation.toCurves := by
  exact isGluing_of_pieces (fun _ => ()) (fun _ => ContinuousMap.id I) (fun i => Empty.elim i)
    (fun i => Empty.elim i) (fun _ => Function.injective_id) (fun i => Empty.elim i)
    (fun _ t => (if_pos unitInterval_zero_lt_one).symm) (fun i => Empty.elim i)
    (fun _ s => Or.inl ⟨(), s, rfl, rfl⟩) (fun _ _ _ _ _ _ => rfl)
    (fun i => Empty.elim i) (fun _ i' => Empty.elim i')
    (fun x => (evaluation_target_isEmpty.false x).elim)
    (fun _ b _ => ⟨b, rfl, rfl⟩) (fun i => Empty.elim i)
    (fun _ b => Or.inl ⟨(), b, nofun, rfl, rfl⟩)

/-- Non-instance: the empty family glued to the empty family is not `e`: the glued pieces must
cover every arc of the result. Fails if `IsGluing` drops the covering condition.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem not_isGluing_empty_evaluation :
    ¬ IsGluing emptyArcs emptyArcs emptyEndsIso evaluation.toCurves := by
  rintro ⟨_, _, _, _, _, _, hcov, _⟩
  rcases hcov (.inl ()) 0 ⟨le_rfl, zero_le_one⟩ with ⟨i | i, -⟩ | ⟨i | i, -⟩ <;> exact Empty.elim i

/-- Test (3.9), Figure 23: the S-diagram, `id_+ ⊔ c` followed by `e ⊔ id_+`, glues to an arc
family isomorphic to `id_+`. The four arcs, all traversed forward with the standard framing, fill
the quarters of one arc incoming at `0` and outgoing at `1`. Fails if `c` or `e` have the wrong ends
or end framings (no identification of the middle ends), or if `IsGluing` is unsatisfiable.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem zigzag_test :
    ∃ (φ : (idPos.sum coevaluation).targetPoints.Iso (evaluation.sum idPos).sourcePoints)
      (C : OrthoFramedArcs (Fin 2)),
      IsGluing (idPos.sum coevaluation) (evaluation.sum idPos) φ C.toCurves ∧
        Nonempty (C.Iso idPos) := by
  refine ⟨zigzagEndsIso, idPos, ?_, ⟨⟨Equiv.refl Unit, fun _ => false,
    fun _ b => by cases b <;> rfl, fun _ => ContinuousMap.HomotopicRel.refl _⟩⟩⟩
  refine isGluing_of_pieces (fun _ => ()) (Sum.elim (fun _ => quarterPiece 0 (by norm_num))
      (fun _ => quarterPiece 2 (by norm_num))) (fun _ => ())
    (Sum.elim (fun _ => quarterPiece 1 (by norm_num)) (fun _ => quarterPiece 3 le_rfl))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (⟨⟩ | ⟨⟩) <;> exact quarterPiece_injective _ (by norm_num)
  · rintro (⟨⟩ | ⟨⟩) <;> exact quarterPiece_injective _ (by norm_num)
  · rintro (⟨⟩ | ⟨⟩) t <;> exact (rotationPath_zero_turns _).trans
      ((if_pos (quarterPiece_zero_lt_one _ (by norm_num))).trans (rotationPath_zero_turns _)).symm
  · rintro (⟨⟩ | ⟨⟩) t <;> exact (rotationPath_zero_turns _).trans
      ((if_pos (quarterPiece_zero_lt_one _ (by norm_num))).trans (rotationPath_zero_turns _)).symm
  · rintro ⟨⟩ ⟨s, hs0, hs1⟩
    by_cases h1 : s ≤ 1 / 4
    · exact Or.inl ⟨.inl (), ⟨4 * s, by constructor <;> linarith⟩, rfl,
        Subtype.ext (show (4 * s + ((0 : ℕ) : ℝ)) / 4 = s by push_cast; ring)⟩
    by_cases h2 : s ≤ 1 / 2
    · exact Or.inr ⟨.inl (), ⟨4 * s - 1, by constructor <;> linarith⟩, rfl,
        Subtype.ext (show (4 * s - 1 + ((1 : ℕ) : ℝ)) / 4 = s by push_cast; ring)⟩
    by_cases h3 : s ≤ 3 / 4
    · exact Or.inl ⟨.inr (), ⟨4 * s - 2, by constructor <;> linarith⟩, rfl,
        Subtype.ext (show (4 * s - 2 + ((2 : ℕ) : ℝ)) / 4 = s by push_cast; ring)⟩
    · exact Or.inr ⟨.inr (), ⟨4 * s - 3, by constructor <;> linarith⟩, rfl,
        Subtype.ext (show (4 * s - 3 + ((3 : ℕ) : ℝ)) / 4 = s by push_cast; ring)⟩
  · rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) t t' - h
    · rfl
    · have h := (quarterPiece_eq_iff (by norm_num) (by norm_num) t t').1 h
      push_cast at h; linarith [le_one t, nonneg t']
    · have h := (quarterPiece_eq_iff (by norm_num) (by norm_num) t t').1 h
      push_cast at h; linarith [nonneg t, le_one t']
    · rfl
  · rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) t t' - h
    · rfl
    · have h := (quarterPiece_eq_iff (by norm_num) (by norm_num) t t').1 h
      push_cast at h; linarith [le_one t, nonneg t']
    · have h := (quarterPiece_eq_iff (by norm_num) (by norm_num) t t').1 h
      push_cast at h; linarith [nonneg t, le_one t']
    · rfl
  · rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) t t' - h <;>
      have h := (quarterPiece_eq_iff (by norm_num) (by norm_num) t t').1 h <;> push_cast at h
    · exact ⟨⟨(.inl (), true), rfl⟩, rfl,
        Subtype.ext (show (t : ℝ) = 1 by linarith [le_one t, nonneg t']), rfl,
        Subtype.ext (show (t' : ℝ) = 0 by linarith [le_one t, nonneg t'])⟩
    · exfalso; linarith [le_one t, nonneg t']
    · exact ⟨⟨(.inr (), false), rfl⟩, rfl,
        Subtype.ext (show (t : ℝ) = 0 by linarith [nonneg t, le_one t']), rfl,
        Subtype.ext (show (t' : ℝ) = 1 by linarith [nonneg t, le_one t'])⟩
    · exact ⟨⟨(.inr (), true), rfl⟩, rfl,
        Subtype.ext (show (t : ℝ) = 1 by linarith [le_one t, nonneg t']), rfl,
        Subtype.ext (show (t' : ℝ) = 0 by linarith [le_one t, nonneg t'])⟩
  · rintro ⟨⟨⟨⟩ | ⟨⟩, _ | _⟩, h⟩
    · cases h
    · exact ⟨rfl, (quarterPiece_eq_iff (by norm_num) (by norm_num) _ _).2
        (show ((1 : I) : ℝ) + ((0 : ℕ) : ℝ) = ((0 : I) : ℝ) + ((1 : ℕ) : ℝ) by norm_num)⟩
    · exact ⟨rfl, (quarterPiece_eq_iff (by norm_num) (by norm_num) _ _).2
        (show ((0 : I) : ℝ) + ((2 : ℕ) : ℝ) = ((1 : I) : ℝ) + ((1 : ℕ) : ℝ) by norm_num)⟩
    · exact ⟨rfl, (quarterPiece_eq_iff (by norm_num) (by norm_num) _ _).2
        (show ((1 : I) : ℝ) + ((2 : ℕ) : ℝ) = ((0 : I) : ℝ) + ((3 : ℕ) : ℝ) by norm_num)⟩
  · rintro (⟨⟩ | ⟨⟩) (_ | _) h
    · exact ⟨false, Subtype.ext (show ((0 : ℝ) + ((0 : ℕ) : ℝ)) / 4 = 0 by norm_num), rfl⟩
    all_goals exact absurd rfl h
  · rintro (⟨⟩ | ⟨⟩) (_ | _) h
    any_goals exact absurd rfl h
    exact ⟨true, Subtype.ext (show ((1 : ℝ) + ((3 : ℕ) : ℝ)) / 4 = 1 by norm_num), rfl⟩
  · rintro ⟨⟩ (_ | _)
    · exact Or.inl ⟨.inl (), false, by decide, rfl,
        Subtype.ext (show ((0 : ℝ) + ((0 : ℕ) : ℝ)) / 4 = 0 by norm_num)⟩
    · exact Or.inr ⟨.inr (), true, by decide, rfl,
        Subtype.ext (show ((1 : ℝ) + ((3 : ℕ) : ℝ)) / 4 = 1 by norm_num)⟩

/-- `S⁰` is self-dual: `(S⁰)^∨ = (-) ⊔ (+) ≅ S⁰`. Fails if `S⁰` is not `(+) ⊔ (-)` or the dual
does not reflect the framing.
Catalogue: qt-def-framed-0-sphere. -/
theorem framedZeroSphere_dual : Nonempty (framedZeroSphere.dual.Iso framedZeroSphere) :=
  ⟨⟨Equiv.sumComm Unit Unit, by
    rintro (p | p)
    · rfl
    · show (1 : orthogonalGroup (Fin 2) ℝ) = 1 * reflectLast * reflectLast
      rw [one_mul, reflectLast_mul_self]⟩⟩

/-- Non-instance: `S⁰` is not `(+) ⊔ (+)`. Fails if the `-` point is dropped or framed like `+`.
Catalogue: qt-def-framed-0-sphere. -/
theorem framedZeroSphere_not_iso : IsEmpty (framedZeroSphere.Iso (posPoint.sum posPoint)) := by
  refine ⟨fun E => ?_⟩
  have h := E.frame_equiv (Sum.inr ())
  have h1 : (posPoint.sum posPoint).frame (E.equiv (Sum.inr ())) = 1 := by
    generalize E.equiv (Sum.inr ()) = q
    rcases q with ⟨⟩ | ⟨⟩ <;> rfl
  have h3 : framedZeroSphere.frame (Sum.inr ()) = reflectLast := one_mul reflectLast
  rw [h1, h3] at h
  have h2 := congrArg (fun M : orthogonalGroup (Fin 2) ℝ => (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1) h
  norm_num [reflectLast] at h2

/-- The framing of `e^R`: one counterclockwise turn, reflected in the tangent line. -/
theorem evaluationRightAdjoint_frame (s : I) :
    evaluationRightAdjoint.frame () s = rotationPath 1 s * reflectLast := by
  show rotationPath 0 s * rotationPath 1 s * reflectLast = _
  rw [rotationPath_zero_turns, one_mul]

/-- The framing of `e^L`: one clockwise turn, reflected in the tangent line. -/
theorem evaluationLeftAdjoint_frame (s : I) :
    evaluationLeftAdjoint.frame () s = rotationPath (-1) s * reflectLast := by
  show rotationPath 0 s * rotationPath (-1) s * reflectLast = _
  rw [rotationPath_zero_turns, one_mul]

/-- `e^R` and `e^L` go from `∅` to `(+) ⊔ (-)`, the source of `e`, with `+` at `t = 0`. Fails if an
adjoint keeps the incoming ends of `e` or exchanges the two points. -/
theorem evaluationRightAdjoint_target :
    Nonempty (evaluationRightAdjoint.targetPoints.Iso (posPoint.sum negPoint)) ∧
      Nonempty (evaluationLeftAdjoint.targetPoints.Iso (posPoint.sum negPoint)) := by
  constructor <;> refine ⟨⟨endsEquiv .outgoing, ?_⟩⟩ <;> rintro ⟨⟨⟨⟩, _ | _⟩, h⟩
  · show (1 : orthogonalGroup (Fin 2) ℝ) = evaluationRightAdjoint.frame () 0 * reflectLast
    rw [evaluationRightAdjoint_frame, rotationPath_zero, one_mul, reflectLast_mul_self]
  · show 1 * reflectLast = evaluationRightAdjoint.frame () 1
    rw [evaluationRightAdjoint_frame, rotationPath_one]
  · show (1 : orthogonalGroup (Fin 2) ℝ) = evaluationLeftAdjoint.frame () 0 * reflectLast
    rw [evaluationLeftAdjoint_frame, rotationPath_zero, one_mul, reflectLast_mul_self]
  · show 1 * reflectLast = evaluationLeftAdjoint.frame () 1
    rw [evaluationLeftAdjoint_frame, rotationPath_one]

/-- `e^R` and `e^L` turn in opposite senses: their framings differ at `t = 1/4`. Fails if both
adjoints turn the same way.
Catalogue: qt-con-right-and-left-adjoints-of-the-evaluation-bordism-e. -/
theorem evaluationRightAdjoint_ne_leftAdjoint :
    evaluationRightAdjoint.frame () quarter ≠ evaluationLeftAdjoint.frame () quarter := by
  intro h
  have h' := congrArg (fun M : orthogonalGroup (Fin 2) ℝ => (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0) h
  have e1 : 2 * π * ((-1 : ℤ) : ℝ) * ((quarter : I) : ℝ) = -(π / 2) := by
    simp only [quarter]; push_cast; ring
  have e2 : 2 * π * ((1 : ℤ) : ℝ) * ((quarter : I) : ℝ) = π / 2 := by
    simp only [quarter]; push_cast; ring
  simp only [evaluationRightAdjoint_frame, evaluationLeftAdjoint_frame, Submonoid.coe_mul,
    rotationPath_coe, e1, e2] at h'
  norm_num [rotationMatrix, reflectLast, Matrix.mul_apply, Fin.sum_univ_two] at h'

/-- `e^R` is not the coevaluation: half way along, its framing is `-1`, that of `c` is `1`. Fails
if `e^R` does not turn (is `c`).
Catalogue: qt-con-right-and-left-adjoints-of-the-evaluation-bordism-e. -/
theorem evaluationRightAdjoint_ne_coevaluation :
    evaluationRightAdjoint.frame () half ≠ coevaluation.frame () half := by
  intro h
  have h' := congrArg (fun M : orthogonalGroup (Fin 2) ℝ => (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
  have e1 : 2 * π * ((1 : ℤ) : ℝ) * ((half : I) : ℝ) = π := by
    simp only [half]; push_cast; ring
  have e2 : 2 * π * ((0 : ℤ) : ℝ) * ((half : I) : ℝ) = 0 := by
    simp only [half]; push_cast; ring
  simp only [evaluationRightAdjoint_frame, OrthoFramedArcs.coevaluation, Submonoid.coe_mul,
    rotationPath_coe, e1, e2] at h'
  norm_num [rotationMatrix, reflectLast, Matrix.mul_apply, Fin.sum_univ_two] at h'

/-- Test (Figure 3(b)): two corners with different arrows of time carry no constancy data.
Fails if the arrows of time need not be constant along the embedded intervals.
Catalogue: qt-def-constancy-data-for-2-morphisms-in-bord2. -/
theorem constancyData_isEmpty_of_arrows_ne {Y A : Type} [TopologicalSpace Y] (edges : Set Y)
    (arrows : Y → A) (c₁ c₂ : Y) (h : arrows c₁ ≠ arrows c₂) :
    IsEmpty (ConstancyData ({c₁, c₂} : Set Y) edges arrows) := by
  refine ⟨fun D => ?_⟩
  let c : ({c₁, c₂} : Set Y) := ⟨c₁, by simp⟩
  have hs : arrows (D.swap c) = arrows c₁ := by
    have h1 := D.path_swap c 0
    rw [D.path_zero, symm_zero] at h1
    rw [h1, D.arrows_path]
  rcases Set.mem_insert_iff.1 (D.swap c).2 with h2 | h2
  · exact D.swap_ne c (Subtype.ext h2)
  · exact h (hs.symm.trans (congrArg arrows (Set.mem_singleton_iff.1 h2)))

/-- The involution is free: a single corner carries no constancy data. Fails if the involution
may fix a corner.
Catalogue: qt-def-constancy-data-for-2-morphisms-in-bord2. -/
theorem constancyData_isEmpty_of_singleton {Y A : Type} [TopologicalSpace Y] (edges : Set Y)
    (arrows : Y → A) (c : Y) : IsEmpty (ConstancyData ({c} : Set Y) edges arrows) :=
  ⟨fun D => D.swap_ne ⟨c, rfl⟩ (Subtype.ext (Set.mem_singleton_iff.1 (D.swap ⟨c, rfl⟩).2))⟩

/-- Degenerate case: without corners (a closed surface) there is constancy data.
Catalogue: qt-def-constancy-data-for-2-morphisms-in-bord2. -/
theorem constancyData_nonempty_of_empty {Y A : Type} [TopologicalSpace Y] (edges : Set Y)
    (arrows : Y → A) : Nonempty (ConstancyData (∅ : Set Y) edges arrows) :=
  ⟨{ swap := fun c => (Set.notMem_empty _ c.2).elim
     swap_swap := fun c => (Set.notMem_empty _ c.2).elim
     swap_ne := fun c => (Set.notMem_empty _ c.2).elim
     path := fun c => (Set.notMem_empty _ c.2).elim
     path_zero := fun c => (Set.notMem_empty _ c.2).elim
     path_swap := fun c => (Set.notMem_empty _ c.2).elim
     path_mem := fun c => (Set.notMem_empty _ c.2).elim
     path_injective := fun c => (Set.notMem_empty _ c.2).elim
     arrows_path := fun c => (Set.notMem_empty _ c.2).elim }⟩

/-- The ends `0` and `1` of the interval, named by a Boolean. -/
def intervalEnd (b : Bool) : I := cond b 1 0

/-- Reversing the interval exchanges its ends. -/
theorem symm_intervalEnd (b : Bool) : σ (intervalEnd b) = intervalEnd (!b) := by
  cases b <;> simp [intervalEnd]

/-- The ends of the interval are different. -/
theorem intervalEnd_injective : Function.Injective intervalEnd := by
  intro a b h
  cases a <;> cases b <;> simp_all [intervalEnd]

/-- The source's notion, for finitely many corners in a Hausdorff space (so for a compact
surface with corners): constancy data exist exactly when a finite set of intervals `[0,1] × P`
is embedded in the edges, its ends being all the corners and its interior missing them, with
the arrows of time constant on each interval. Fails if two segments may meet, if a segment may
pass through a corner, or if it may leave the edges. -/
theorem constancyData_nonempty_iff_isEmbedding {Y A : Type*} [TopologicalSpace Y] [T2Space Y]
    {corners edges : Set Y} (hc : corners.Finite) (arrows : Y → A) :
    Nonempty (ConstancyData corners edges arrows) ↔
      ∃ (n : ℕ) (F : I × Fin n → Y), Topology.IsEmbedding F ∧
        Set.range F ⊆ edges ∪ corners ∧
        (∀ t p, F (t, p) ∈ corners ↔ t = 0 ∨ t = 1) ∧
        (∀ c ∈ corners, ∃ t p, F (t, p) = c) ∧
        ∀ t p, arrows (F (t, p)) = arrows (F (0, p)) := by
  classical
  constructor
  · rintro ⟨D⟩
    have := hc.fintype
    let e := Fintype.equivFin corners
    let P := {c : corners // e c < e (D.swap c)}
    let g : Fin (Fintype.card P) → corners := fun i => ((Fintype.equivFin P).symm i).1
    have hg : Function.Injective g :=
      Subtype.val_injective.comp (Fintype.equivFin P).symm.injective
    have hne : ∀ i j, g j ≠ D.swap (g i) := fun i j h => by
      have hi : e (g i) < e (D.swap (g i)) := ((Fintype.equivFin P).symm i).2
      have hj : e (g j) < e (D.swap (g j)) := ((Fintype.equivFin P).symm j).2
      rw [h, D.swap_swap] at hj
      exact lt_asymm hi hj
    have hsurj : ∀ c, ∃ i, g i = c ∨ D.swap (g i) = c := by
      intro c
      rcases lt_trichotomy (e c) (e (D.swap c)) with h | h | h
      · exact ⟨Fintype.equivFin P ⟨c, h⟩, Or.inl (by simp [g])⟩
      · exact absurd (e.injective h).symm (D.swap_ne c)
      · exact ⟨Fintype.equivFin P ⟨D.swap c, by rwa [D.swap_swap]⟩,
          Or.inr (by simp [g, D.swap_swap])⟩
    have hone : ∀ c, D.path c 1 = (D.swap c : Y) := fun c => by
      rw [← D.path_zero (D.swap c), D.path_swap, symm_zero]
    refine ⟨_, fun x => D.path (g x.2) x.1, ?_, ?_, ?_, ?_, fun t p => ?_⟩
    · refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
      · exact continuous_prod_of_discrete_right.2 fun i => (D.path (g i)).continuous
      · rintro ⟨t, i⟩ ⟨t', j⟩ h
        rcases D.path_injective _ _ _ _ h with ⟨hj, ht⟩ | ⟨hj, -⟩
        · exact Prod.ext ht.symm (hg hj).symm
        · exact absurd hj (hne i j)
    · rintro _ ⟨x, rfl⟩
      exact D.path_mem _ _
    · intro t p
      refine ⟨fun h => ?_, ?_⟩
      · rcases D.path_injective (g p) ⟨_, h⟩ t 0 (D.path_zero ⟨_, h⟩).symm with
          ⟨-, h0⟩ | ⟨-, h0⟩
        · exact Or.inl h0.symm
        · exact Or.inr (by rw [← symm_symm t, ← h0, symm_zero])
      · rintro (rfl | rfl)
        · show D.path (g p) 0 ∈ corners
          rw [D.path_zero]; exact (g p).2
        · show D.path (g p) 1 ∈ corners
          rw [hone]; exact (D.swap (g p)).2
    · intro c h
      obtain ⟨i, hi | hi⟩ := hsurj ⟨c, h⟩
      · exact ⟨0, i, (D.path_zero _).trans (congrArg Subtype.val hi)⟩
      · exact ⟨1, i, (hone _).trans (congrArg Subtype.val hi)⟩
    · exact (D.arrows_path _ _).trans ((congrArg arrows (D.path_zero _)).trans rfl).symm
  · rintro ⟨n, F, hF, hmem, hcor, hall, harr⟩
    let v : Bool × Fin n → corners := fun x =>
      ⟨F (intervalEnd x.1, x.2), (hcor _ _).2 (by cases x.1 <;> simp [intervalEnd])⟩
    have hv : Function.Bijective v := by
      refine ⟨?_, fun c => ?_⟩
      · rintro ⟨a, p⟩ ⟨b, q⟩ h
        have h' := hF.injective (congrArg Subtype.val h)
        exact Prod.ext (intervalEnd_injective (congrArg Prod.fst h') :) (congrArg Prod.snd h' :)
      · obtain ⟨t, p, h⟩ := hall c.1 c.2
        rcases (hcor t p).1 (h ▸ c.2) with rfl | rfl
        · exact ⟨(false, p), Subtype.ext h⟩
        · exact ⟨(true, p), Subtype.ext h⟩
    let e := Equiv.ofBijective v hv
    let rev : Bool → C(I, I) := fun b =>
      cond b ⟨σ, continuous_symm⟩ (ContinuousMap.id I)
    have hrev : ∀ b t, rev (!b) t = rev b (σ t) := fun b t => by
      cases b <;> simp [rev]
    refine ⟨{
      swap := fun c => e (!(e.symm c).1, (e.symm c).2)
      swap_swap := fun c => by simp
      swap_ne := fun c h => by
        have h' := congrArg (fun x => (e.symm x).1) h
        simp at h'
      path := fun c => ⟨fun t => F (rev (e.symm c).1 t, (e.symm c).2),
        hF.continuous.comp (((rev _).continuous).prodMk continuous_const)⟩
      path_zero := fun c => by
        conv_rhs => rw [← e.apply_symm_apply c]
        show _ = F (intervalEnd (e.symm c).1, (e.symm c).2)
        show F (rev (e.symm c).1 0, (e.symm c).2) = _
        cases (e.symm c).1 <;> simp [rev, intervalEnd]
      path_swap := fun c t => by simp [hrev]
      path_mem := fun c t => hmem ⟨_, rfl⟩
      path_injective := fun c c' t t' h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj (hF.injective h)
        rcases hb : (e.symm c).1 <;> rcases hb' : (e.symm c').1 <;>
          simp only [hb, hb', rev, cond_true, cond_false, ContinuousMap.id_apply,
            ContinuousMap.coe_mk] at h1
        · exact Or.inl ⟨e.symm.injective (Prod.ext (hb'.trans hb.symm) h2.symm), h1.symm⟩
        · exact Or.inr ⟨e.symm.injective (by simp [Prod.ext_iff, hb', h2]),
            by rw [h1, symm_symm]⟩
        · exact Or.inr ⟨e.symm.injective (by simp [Prod.ext_iff, hb', h2]), h1.symm⟩
        · exact Or.inl ⟨e.symm.injective (Prod.ext (hb'.trans hb.symm) h2.symm),
            (symm_bijective.injective h1).symm⟩
      arrows_path := fun c t => by
        show arrows (F _) = _
        rw [harr]
        conv_rhs => rw [← e.apply_symm_apply c]
        exact (harr (intervalEnd (e.symm c).1) (e.symm c).2).symm }⟩

/-- Degenerate case: the standard 2-framing inflates to the standard 3-framing. Fails if inflation
does not prepend `f₀` as the standard basis vector or alters the 2-framing.
Catalogue: qt-con-embedding-of-bordfr-2-into-bordfr-3-by-inflating-2-framings. -/
theorem inflateFrame_one : inflateFrame 1 = 1 :=
  Subtype.ext (by simp [inflateFrame])

/-- Arc inflation commutes with reversing the double-headed arrow, up to the inflated `ρ`:
the inflation of `A^ρ` is framed by `inflateFrame (F s) · inflateFrame ρ`. Fails if arc inflation
is not the pointwise inflation of the framing paths.
Catalogue: qt-con-embedding-of-bordfr-2-into-bordfr-3-by-inflating-2-framings. -/
theorem inflate_reverseDoubleArrow_frame (A : OrthoFramedArcs (Fin 2)) (i : A.ι) (s : I) :
    A.reverseDoubleArrow.inflate.frame i s = A.inflate.frame i s * inflateFrame reflectLast :=
  Subtype.ext (show fromBlocks 1 0 0
        ((A.frame i s : Matrix (Fin 2) (Fin 2) ℝ) * (reflectLast : Matrix _ _ ℝ)) =
      fromBlocks 1 0 0 (A.frame i s : Matrix (Fin 2) (Fin 2) ℝ) *
        fromBlocks 1 0 0 (reflectLast : Matrix (Fin 2) (Fin 2) ℝ) by
    rw [fromBlocks_multiply]; simp)

/-- The inflated framing keeps `f₀` (prepended, pointing into the paper) fixed.
Catalogue: qt-con-embedding-of-bordfr-2-into-bordfr-3-by-inflating-2-framings. -/
theorem inflateFrame_f0 (F : orthogonalGroup (Fin 2) ℝ) :
    (inflateFrame F : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ) (.inl 0) (.inl 0) = 1 := by
  simp [inflateFrame]

/-- The inflated `+` point is positively 3-framed. Fails if inflation reflects the 2-framing.
Catalogue: qt-con-embedding-of-bordfr-2-into-bordfr-3-by-inflating-2-framings. -/
theorem det_inflate_posPoint :
    det (posPoint.inflate.frame () : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ) = 1 := by
  simp [OrthoFramedPoints.inflate, inflateFrame, posPoint]

/-- The inflated `-` point is negatively 3-framed (inflation commutes with duals).
Catalogue: qt-con-embedding-of-bordfr-2-into-bordfr-3-by-inflating-2-framings. -/
theorem det_inflate_negPoint :
    det (negPoint.inflate.frame () : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ) = -1 := by
  simp [OrthoFramedPoints.inflate, inflateFrame, negPoint, posPoint, dual, reflectLast,
    det_fromBlocks_zero₂₁, det_diagonal, Fin.prod_univ_two]

/-- Genuine object of `Bord^fr_2`: the 2-framed `0`-sphere `S⁰ = (+) ⊔ (-)`, two points with the
standard framing and its reflection.
Catalogue: qt-def-framed-0-sphere. -/
def zeroSphereObject : OrthoFramedPoints (Fin 2) := framedZeroSphere

/-- Genuine 1-morphism of `Bord^fr_2`: the evaluation `e : (+) ⊔ (-) → ∅⁰` of Figure 22, one arc
with the standard framing and both ends incoming (its source is checked in `evaluation_source`).
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
def evaluationArcs : OrthoFramedArcs (Fin 2) := evaluation

/-- Genuine 2-isomorphism of `Bord^fr_2`: the evaluation `e` is isomorphic to `e` drawn with its
parameter reversed, `t ↦ 1 - t`, framing `F(1 - t) · ρ = ρ`, both ends still incoming.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
def evaluation_iso_reversed : OrthoFramedArcs.Iso evaluation evaluationReversed where
  equiv := Equiv.refl Unit
  reverse _ := true
  kind_equiv _ _ := rfl
  frame_homotopic _ := by
    have h : (rotationPath 0).comp ⟨σ, continuous_symm⟩ * ContinuousMap.const I reflectLast =
        ContinuousMap.const I reflectLast := by
      ext s : 1
      simp [rotationPath_zero_turns]
    simp only [evaluation, evaluationReversed, if_true]
    rw [h]
    exact ContinuousMap.HomotopicRel.refl _

/-- `e` is isomorphic to the arc with reversed parameter and framing `F(1 - t) · ρ = ρ`. Fails if
`OrthoFramedArcs.Iso` reparametrises a reversed arc without `ρ`: then the reversed path is `1`,
not homotopic rel ends to `ρ`, and the unreversed one starts at `1`, not `ρ`.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem evaluation_nonempty_iso_reversed : Nonempty (evaluation.Iso evaluationReversed) := by
  refine ⟨⟨Equiv.refl Unit, fun _ => true, fun _ _ => rfl, fun _ => ?_⟩⟩
  have h : (rotationPath 0).comp ⟨σ, continuous_symm⟩ * ContinuousMap.const I reflectLast =
      ContinuousMap.const I reflectLast := by
    ext s : 1
    simp [rotationPath_zero_turns]
  simp only [evaluation, evaluationReversed, if_true]
  rw [h]
  exact ContinuousMap.HomotopicRel.refl _

/-- The four corners of the square `Y = [0,1]²`. -/
def squareCorners : Set (I × I) := {p | (p.1 = 0 ∨ p.1 = 1) ∧ (p.2 = 0 ∨ p.2 = 1)}

/-- The open edges `Y̊_{-1}` of the square `Y = [0,1]²`. -/
def squareEdges : Set (I × I) :=
  {p | p ∉ squareCorners ∧ (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1)}

open Classical in
/-- The arrows of time on the square, by height: the codimension-zero arrow `e₁`
everywhere, followed on the bottom and top edges by their outward normal. -/
def squareArrowsAt (h : I) : List (Fin 2 → ℝ) :=
  if h = 0 then [![1, 0], ![0, -1]] else if h = 1 then [![1, 0], ![0, 1]] else [![1, 0]]

/-- The arrows of time on the square `Y = [0,1]²`. -/
def squareArrows (p : I × I) : List (Fin 2 → ℝ) := squareArrowsAt p.2

open Classical in
/-- The horizontal path from a point `c` of a vertical side across the square. -/
def squarePath (c : I × I) : C(I, I × I) :=
  if c.1 = 0 then ⟨fun t => (t, c.2), by fun_prop⟩
  else ⟨fun t => (σ t, c.2), by fun_prop⟩

/-- The value of `squarePath`. -/
theorem squarePath_apply (c : I × I) (t : I) :
    squarePath c t = (if c.1 = 0 then t else σ t, c.2) := by
  unfold squarePath; split_ifs <;> rfl

/-- A corner's first coordinate is `0` or `1`. -/
theorem squareCorners_fst {c : I × I} (hc : c ∈ squareCorners) : c.1 = 0 ∨ c.1 = 1 := hc.1

/-- The swap of a corner, reflecting its first coordinate. -/
def squareSwap (c : squareCorners) : squareCorners :=
  ⟨(σ c.1.1, c.1.2), by
    rcases c.2 with ⟨h1 | h1, h2⟩
    · exact ⟨Or.inr (by simp [h1]), h2⟩
    · exact ⟨Or.inl (by simp [h1]), h2⟩⟩

/-- Genuine constancy data on the square `Y = [0,1]²` with its four corners (Figure 3(a)): the
involution pairs the two bottom corners and the two top corners, and the dashed bottom and top
edges are the embedded intervals `[0,1] × P` (`P` two points), along which the arrows of time are
constant. Collapsing them reads the square as a bigon 2-morphism between its vertical sides.
Catalogue: qt-def-constancy-data-for-2-morphisms-in-bord2. -/
def squareConstancyData : ConstancyData squareCorners squareEdges squareArrows where
  swap := squareSwap
  swap_swap c := Subtype.ext (by simp [squareSwap])
  swap_ne c h := by
    have h' := congrArg (fun x : squareCorners => x.1.1) h
    simp only [squareSwap] at h'
    rcases squareCorners_fst c.2 with h1 | h1 <;> rw [h1] at h'
    · exact unitInterval_zero_ne_one (by simpa using h'.symm)
    · exact unitInterval_zero_ne_one (by simp at h')
  path c := squarePath c.1
  path_zero c := by
    rw [squarePath_apply]
    rcases squareCorners_fst c.2 with h1 | h1
    · simp [h1]; exact Prod.ext h1.symm rfl
    · simp [h1, unitInterval_zero_ne_one.symm]; exact Prod.ext h1.symm rfl
  path_swap c t := by
    simp only [squarePath_apply, squareSwap]
    rcases squareCorners_fst c.2 with h1 | h1
    · simp [h1, unitInterval_zero_ne_one.symm]
    · simp [h1, unitInterval_zero_ne_one.symm]
  path_mem c t := by
    rw [squarePath_apply]
    have h2 := c.2.2
    set u : I := if c.1.1 = 0 then t else σ t
    by_cases hu : u = 0 ∨ u = 1
    · exact Or.inr ⟨hu, h2⟩
    · refine Or.inl ⟨fun h => hu h.1, ?_⟩
      rcases h2 with h2 | h2
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr h2))
  path_injective c c' t t' h := by
    simp only [squarePath_apply, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hsw : ∀ {x y : I}, (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) → c'.1.1 = y → c.1.1 = x →
        c' = squareSwap c := fun hxy hy hx =>
      Subtype.ext (Prod.ext (by
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [squareSwap, hx, hy]) h2.symm)
    rcases squareCorners_fst c.2 with a | a <;> rcases squareCorners_fst c'.2 with b | b <;>
      simp [a, b, unitInterval_zero_ne_one.symm] at h1
    · exact Or.inl ⟨Subtype.ext (Prod.ext (b.trans a.symm) h2.symm), h1.symm⟩
    · exact Or.inr ⟨hsw (Or.inl ⟨rfl, rfl⟩) b a, by rw [h1, symm_symm]⟩
    · exact Or.inr ⟨hsw (Or.inr ⟨rfl, rfl⟩) b a, h1.symm⟩
    · exact Or.inl ⟨Subtype.ext (Prod.ext (b.trans a.symm) h2.symm), h1.symm⟩
  arrows_path c t := by
    show squareArrowsAt (squarePath c.1 t).2 = squareArrowsAt c.1.2
    rw [squarePath_apply]

/-- The affine embedding `t ↦ (t + k) / 2` of `[0,1]` onto its `k`-th half. -/
def halfArcPiece (k : ℕ) (hk : k ≤ 1) : C(I, I) where
  toFun t := ⟨((t : ℝ) + k) / 2, div_nonneg (add_nonneg (nonneg t) (Nat.cast_nonneg k))
    (by norm_num), by
      have : (k : ℝ) ≤ 1 := by exact_mod_cast hk
      rw [div_le_one (by norm_num)]; linarith [le_one t]⟩
  continuous_toFun :=
    ((continuous_subtype_val.add continuous_const).div_const _).subtype_mk _

/-- The value of `halfArcPiece`. -/
theorem halfArcPiece_coe (k : ℕ) (hk : k ≤ 1) (t : I) :
    (halfArcPiece k hk t : ℝ) = ((t : ℝ) + k) / 2 := rfl

/-- A half piece is injective. -/
theorem halfArcPiece_injective (k : ℕ) (hk : k ≤ 1) : Function.Injective (halfArcPiece k hk) :=
  fun t t' h => Subtype.ext (by
    have h := congrArg Subtype.val h
    rw [halfArcPiece_coe, halfArcPiece_coe] at h
    linarith)

/-- A point of a half piece at an end of `[0,1]`. -/
theorem halfArcPiece_mem_ends {k : ℕ} (hk : k ≤ 1) {t : I}
    (h : halfArcPiece k hk t ∈ ({0, 1} : Set I)) :
    ((t : ℝ) + k) / 2 = 0 ∨ ((t : ℝ) + k) / 2 = 1 := by
  rcases h with h | h
  · exact Or.inl (congrArg Subtype.val h)
  · exact Or.inr (congrArg Subtype.val h)

/-- The first half piece preserves the direction. -/
theorem halfArcPiece_zero_lt_one (k : ℕ) (hk : k ≤ 1) :
    halfArcPiece k hk 0 < halfArcPiece k hk 1 := by
  rw [← Subtype.coe_lt_coe, halfArcPiece_coe, halfArcPiece_coe, Set.Icc.coe_zero, Set.Icc.coe_one]
  linarith

/-- The path `s ↦ min (2 s) 1` of `[0,1]`. -/
def doubleClamp : C(I, I) where
  toFun s := ⟨min (2 * (s : ℝ)) 1, le_min (by linarith [nonneg s]) zero_le_one, min_le_right _ _⟩
  continuous_toFun :=
    ((continuous_const.mul continuous_subtype_val).min continuous_const).subtype_mk _

/-- Genuine 1-morphism of `Bord^fr_2` with a closed component: the bounding circle
`S¹_b ≅ e ∘ e^L` of (3.10), no arc and one circle, framed by one full turn on the first half of its
parameter and constant on the second (the gluing is `isGluing_leftAdjoint_evaluation_circle`).
That the +1 turn is e^L rather than e^R is not proved here.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
def boundingCircle : OrthoFramedCurves (Fin 2) :=
  ⟨emptyArcs, Unit, fun _ => (rotationPath 1).comp doubleClamp, fun _ => by
    show rotationPath 1 (doubleClamp 0) = rotationPath 1 (doubleClamp 1)
    have h0 : doubleClamp 0 = 0 := Subtype.ext (show min (2 * (0 : ℝ)) 1 = 0 by norm_num)
    have h1 : doubleClamp 1 = 1 := Subtype.ext (show min (2 * (1 : ℝ)) 1 = 1 by norm_num)
    rw [h0, h1, rotationPath_zero, rotationPath_one]⟩

/-- The outgoing ends of `e^L` matched to the incoming ends of `e`: the end `t` of one to
the end `t` of the other. -/
def leftAdjointEndsIso : evaluationLeftAdjoint.targetPoints.Iso evaluation.sourcePoints where
  equiv :=
    { toFun := fun x => ⟨((), x.1.2), rfl⟩
      invFun := fun y => ⟨((), y.1.2), rfl⟩
      left_inv := by rintro ⟨⟨⟨⟩, _ | _⟩, h⟩ <;> rfl
      right_inv := by rintro ⟨⟨⟨⟩, _ | _⟩, h⟩ <;> rfl }
  frame_equiv := by
    rintro ⟨⟨⟨⟩, _ | _⟩, h⟩
    · show rotationPath 0 0 = evaluationLeftAdjoint.frame () 0 * reflectLast
      rw [evaluationLeftAdjoint_frame, rotationPath_zero, rotationPath_zero, one_mul,
        reflectLast_mul_self]
    · show rotationPath 0 1 * reflectLast = evaluationLeftAdjoint.frame () 1
      rw [evaluationLeftAdjoint_frame, rotationPath_one, rotationPath_one]

/-- `e^L` then `e`, glued along their two pairs of ends, fill the two halves of the bounding
circle. -/
theorem isGluing_boundingCircle :
    OrthoFramedCurves.IsGluing evaluationLeftAdjoint.toCurves evaluation.toCurves leftAdjointEndsIso
      boundingCircle := by
  refine OrthoFramedCurves.isGluing_of_unitInterval (fun _ => .inr ())
    (fun _ => (halfArcPiece 0 (by norm_num)).comp ⟨σ, continuous_symm⟩) (fun _ => .inr ())
    (fun _ => halfArcPiece 1 le_rfl) (fun j => Empty.elim j) (fun j => Empty.elim j)
    ?_ ?_ (fun j => Empty.elim j) (fun j => Empty.elim j) (fun j => Empty.elim j)
    (fun j => Empty.elim j) (fun j => Empty.elim j) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ t
    have hn : ¬ (halfArcPiece 0 (by norm_num) (σ 0) < halfArcPiece 0 (by norm_num) (σ 1)) := by
      rw [← Subtype.coe_lt_coe, halfArcPiece_coe, halfArcPiece_coe, symm_zero, symm_one]
      norm_num
    refine Eq.trans ?_ (if_neg hn).symm
    show rotationPath 1 (doubleClamp (halfArcPiece 0 (by norm_num) (σ t))) =
      evaluationLeftAdjoint.frame () t * reflectLast
    rw [evaluationLeftAdjoint_frame, mul_assoc, reflectLast_mul_self, mul_one,
      rotationPath_neg (-1) t, neg_neg]
    congr 1
    exact Subtype.ext (show min (2 * (((σ t : ℝ) + ((0 : ℕ) : ℝ)) / 2)) 1 = (σ t : ℝ) by
      push_cast; rw [min_eq_left (by linarith [le_one (σ t)])]; ring)
  · intro _ t
    rw [if_pos (halfArcPiece_zero_lt_one 1 le_rfl)]
    show rotationPath 1 (doubleClamp (halfArcPiece 1 _ t)) = rotationPath 0 t
    have h : doubleClamp (halfArcPiece 1 le_rfl t) = 1 :=
      Subtype.ext (show min (2 * (((t : ℝ) + ((1 : ℕ) : ℝ)) / 2)) 1 = 1 by
        push_cast; rw [min_eq_right (by linarith [nonneg t])])
    rw [h, rotationPath_one, rotationPath_zero_turns]
  · rintro _ k (⟨j, -⟩ | ⟨j, -⟩) <;> exact Empty.elim j
  · rintro _ k (⟨j, -⟩ | ⟨j, -⟩) <;> exact Empty.elim j
  · rintro (k | ⟨⟩) ⟨s, hs0, hs1⟩
    · exact Empty.elim k
    by_cases h1 : s ≤ 1 / 2
    · exact Or.inl ⟨(), σ ⟨2 * s, by constructor <;> linarith⟩, rfl, Subtype.ext (by
        show ((σ (σ ⟨2 * s, _⟩) : ℝ) + ((0 : ℕ) : ℝ)) / 2 = s
        rw [symm_symm]; push_cast; ring)⟩
    · exact Or.inr (Or.inl ⟨(), ⟨2 * s - 1, by constructor <;> linarith⟩, rfl,
        Subtype.ext (show (2 * s - 1 + ((1 : ℕ) : ℝ)) / 2 = s by push_cast; ring)⟩)
  · rintro ⟨⟩ ⟨⟩ t t' - (h | ⟨h, h'⟩)
    · exact ⟨rfl, symm_bijective.injective (halfArcPiece_injective 0 (by norm_num) h)⟩
    · refine ⟨rfl, symm_bijective.injective (Subtype.ext ?_)⟩
      rcases halfArcPiece_mem_ends (Nat.zero_le 1) h with h | h <;>
        rcases halfArcPiece_mem_ends (Nat.zero_le 1) h' with h' | h' <;>
        simp only [ContinuousMap.coe_mk, Nat.cast_zero, add_zero] at h h' <;>
        linarith [le_one (σ t), le_one (σ t')]
  · rintro ⟨⟩ ⟨⟩ t t' - (h | ⟨h, h'⟩)
    · exact ⟨rfl, halfArcPiece_injective 1 le_rfl h⟩
    · refine ⟨rfl, Subtype.ext ?_⟩
      rcases halfArcPiece_mem_ends _ h with h | h <;>
        rcases halfArcPiece_mem_ends _ h' with h' | h' <;>
        push_cast at h h' <;> linarith [nonneg t, nonneg t']
  · rintro ⟨⟩ ⟨⟩ t t' - (h | ⟨h, h'⟩)
    · have h := congrArg Subtype.val h
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, halfArcPiece_coe, coe_symm_eq] at h
      push_cast at h
      exact ⟨⟨((), false), rfl⟩, rfl,
        Subtype.ext (show (t : ℝ) = 0 by linarith [nonneg t, nonneg t']), rfl,
        Subtype.ext (show (t' : ℝ) = 0 by linarith [nonneg t, nonneg t'])⟩
    · have ht : (σ t : ℝ) = 0 := by
        rcases halfArcPiece_mem_ends (Nat.zero_le 1) h with h | h <;>
          simp only [ContinuousMap.coe_mk, Nat.cast_zero, add_zero] at h <;> linarith [le_one (σ t)]
      have ht' : (t' : ℝ) = 1 := by
        rcases halfArcPiece_mem_ends _ h' with h' | h' <;> push_cast at h' <;> linarith [nonneg t']
      rw [coe_symm_eq] at ht
      exact ⟨⟨((), true), rfl⟩, rfl, Subtype.ext (show (t : ℝ) = 1 by linarith), rfl,
        Subtype.ext ht'⟩
  · rintro ⟨⟨⟨⟩, _ | _⟩, h⟩
    · exact ⟨rfl, Or.inl (Subtype.ext (show ((σ (0 : I) : ℝ) + ((0 : ℕ) : ℝ)) / 2 =
        (((0 : I) : ℝ) + ((1 : ℕ) : ℝ)) / 2 by norm_num))⟩
    · refine ⟨rfl, Or.inr ⟨Or.inl ?_, Or.inr ?_⟩⟩
      · exact Subtype.ext (show ((σ (1 : I) : ℝ) + ((0 : ℕ) : ℝ)) / 2 = 0 by norm_num)
      · exact Subtype.ext (show (((1 : I) : ℝ) + ((1 : ℕ) : ℝ)) / 2 = 1 by norm_num)
  · exact fun _ _ h => absurd rfl h
  · exact fun _ _ h => absurd rfl h
  · exact fun k => Empty.elim k

/-- Test (3.10), Figure 25: `e ∘ e^L` is a closed circle. `e^L` then `e`, glued along their
two pairs of ends, fill the two halves of one circle with no arc, framed by one full turn. Fails if
the pieces of a gluing must land in arcs, or if the two ends of a circle's parameter are not one
point.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem isGluing_leftAdjoint_evaluation_circle :
    ∃ (φ : evaluationLeftAdjoint.targetPoints.Iso evaluation.sourcePoints)
      (C : OrthoFramedCurves (Fin 2)), Nonempty C.loops ∧ IsEmpty C.arcs.ι ∧
      OrthoFramedCurves.IsGluing evaluationLeftAdjoint.toCurves evaluation.toCurves φ C :=
  ⟨leftAdjointEndsIso, boundingCircle, ⟨()⟩, ⟨fun i => Empty.elim i⟩, isGluing_boundingCircle⟩

/-- The rotation `rotationPath 1` at `1/2` is the rotation by `π`, entry `(0,0)` is `-1`. -/
theorem rotationPath_one_half_entry :
    (rotationPath 1 half : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = -1 := by
  rw [rotationPath_coe]
  simp only [rotationMatrix, of_apply, cons_val', cons_val_zero, cons_val_fin_one]
  rw [show 2 * π * ((1 : ℤ) : ℝ) * ((half : I) : ℝ) = π by
    rw [show ((half : I) : ℝ) = 1 / 2 from rfl]; push_cast; ring]
  exact cos_pi

/-- `doubleClamp` sends `1/4` to `1/2`. -/
theorem doubleClamp_quarter : doubleClamp quarter = half :=
  Subtype.ext (show min (2 * (1 / 4 : ℝ)) 1 = 1 / 2 by norm_num)

/-- A circle framed by the constant loop at the identity (no turn). -/
def constantCircle : OrthoFramedCurves (Fin 2) :=
  ⟨emptyArcs, Unit, fun _ => ContinuousMap.const I 1, fun _ => rfl⟩

/-- Non-instance (near miss of (3.10)): `e^L` then `e` do not glue to the circle framed by the
constant loop: the piece of `e^L` carries its full turn, which reaches `-1` halfway. Fails if
`IsGluing` does not carry the framing of the pieces into a closed component.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem not_isGluing_leftAdjoint_evaluation_constantCircle
    (φ : evaluationLeftAdjoint.targetPoints.Iso evaluation.sourcePoints) :
    ¬ OrthoFramedCurves.IsGluing evaluationLeftAdjoint.toCurves evaluation.toCurves φ
      constantCircle := by
  rintro ⟨a, p, -, -, hp, -⟩
  have h := congrArg (fun M : orthogonalGroup (Fin 2) ℝ => (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
    ((hp (.inl ())).frameAt_eq half)
  rw [OrthoFramedCurves.frameAt_coe] at h
  rcases hk : a (.inl ()) with k | k
  · exact Empty.elim k
  rw [hk] at h
  have hρ : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      (M * (reflectLast : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 = M 0 0 := by
    intro M
    simp only [reflectLast, mul_diagonal, cons_val_zero, mul_one]
  have e : (rotationPath (-1) half : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = -1 := by
    rw [rotationPath_neg, neg_neg,
      show σ half = half from Subtype.ext (by rw [coe_symm_eq]; norm_num [half])]
    exact rotationPath_one_half_entry
  split_ifs at h
  · change (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
      (evaluationLeftAdjoint.frame () half : Matrix (Fin 2) (Fin 2) ℝ) 0 0 at h
    rw [evaluationLeftAdjoint_frame, Submonoid.coe_mul, hρ, e, one_apply_eq] at h
    norm_num at h
  · change (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
      ((evaluationLeftAdjoint.frame () half : Matrix (Fin 2) (Fin 2) ℝ) *
        (reflectLast : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 at h
    rw [evaluationLeftAdjoint_frame, Submonoid.coe_mul, hρ, hρ, e, one_apply_eq] at h
    norm_num at h

/-- A closed component of the first factor is kept: the bounding circle glued to the empty
1-morphism along no ends is the bounding circle. Fails if `IsGluing` has no room for the closed
components of its factors.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem isGluing_boundingCircle_empty :
    OrthoFramedCurves.IsGluing boundingCircle emptyArcs.toCurves emptyEndsIso boundingCircle :=
  OrthoFramedCurves.isGluing_of_unitInterval (fun i => Empty.elim i) (fun i => Empty.elim i)
    (fun i => Empty.elim i) (fun i => Empty.elim i) id (fun j => Empty.elim j)
    (fun i => Empty.elim i) (fun i => Empty.elim i) (fun _ => rfl) (fun j => Empty.elim j)
    Function.injective_id (fun j => Empty.elim j) (fun _ j => Empty.elim j)
    (fun i => Empty.elim i) (fun i => Empty.elim i)
    (fun k _ => match k with
      | .inl k => Empty.elim k
      | .inr () => Or.inr (Or.inr (Or.inl ⟨(), rfl⟩)))
    (fun i => Empty.elim i) (fun i => Empty.elim i) (fun i => Empty.elim i)
    (fun x => Empty.elim x.1.1) (fun i => Empty.elim i) (fun i => Empty.elim i)
    fun k => Empty.elim k

/-- Reversed piece: `e` drawn backwards (constant framing `ρ`) glued to the empty 1-morphism is
`e`: the piece runs against the parameter of the result, so its framing is multiplied by `ρ`.
Fails if a gluing does not reflect the framing of a reversed piece.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem isGluing_reversed_evaluation :
    ∃ φ : evaluationReversed.targetPoints.Iso emptyArcs.sourcePoints,
      OrthoFramedCurves.IsGluing evaluationReversed.toCurves emptyArcs.toCurves φ
        evaluation.toCurves := by
  have hT : IsEmpty evaluationReversed.targetPoints.carrier :=
    ⟨fun x => by simpa [evaluationReversed] using x.2⟩
  refine ⟨⟨@Equiv.equivOfIsEmpty _ _ hT emptyArcs_source_isEmpty, fun p => (hT.false p).elim⟩,
    OrthoFramedCurves.isGluing_of_unitInterval (fun _ => .inl ()) (fun _ => ⟨σ, continuous_symm⟩)
      (fun i => Empty.elim i) (fun i => Empty.elim i) (fun j => Empty.elim j)
      (fun j => Empty.elim j) ?_ (fun i => Empty.elim i) (fun j => Empty.elim j)
      (fun j => Empty.elim j) (fun j => Empty.elim j) (fun j => Empty.elim j)
      (fun j => Empty.elim j) (fun _ _ _ => Sum.inl_ne_inr) (fun i => Empty.elim i) ?_ ?_
      (fun i => Empty.elim i) (fun _ i => Empty.elim i) (fun x => (hT.false x).elim) ?_
      (fun i => Empty.elim i) ?_⟩
  · intro _ t
    have hn : ¬ ((σ 0 : I) < σ 1) := by simp [symm_zero, symm_one]
    refine Eq.trans ?_ (if_neg hn).symm
    show rotationPath 0 (σ t) = reflectLast * reflectLast
    rw [rotationPath_zero_turns, reflectLast_mul_self]
  · rintro (⟨⟩ | j) s
    · exact Or.inl ⟨(), σ s, rfl, symm_symm s⟩
    · exact Empty.elim j
  · exact fun _ _ t t' _ h => ⟨rfl, symm_bijective.injective h⟩
  · exact fun _ b _ => ⟨(), !b, rfl, by cases b <;> simp, rfl⟩
  · exact fun _ b => Or.inl ⟨(), !b, by simp [evaluationReversed, OrthoFramedArcs.toCurves], rfl,
      by cases b <;> simp⟩

/-- Non-instance: the bounding circle glued to the empty 1-morphism is not the circle framed by the
constant loop: a closed component keeps its framing. Fails if `IsGluing` lets a closed component of
a factor change its framing.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem not_isGluing_boundingCircle_empty_constantCircle :
    ¬ OrthoFramedCurves.IsGluing boundingCircle emptyArcs.toCurves emptyEndsIso constantCircle := by
  intro hC
  obtain ⟨a, p, -, -, hp, -⟩ := hC
  have h := congrArg (fun M : orthogonalGroup (Fin 2) ℝ => (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
    ((hp (.inr ())).frameAt_eq quarter)
  rw [OrthoFramedCurves.frameAt_coe] at h
  rcases hk : a (.inr ()) with k | k
  · exact Empty.elim k
  rw [hk] at h
  have e : (rotationPath 1 (doubleClamp quarter) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = -1 := by
    rw [doubleClamp_quarter, rotationPath_one_half_entry]
  split_ifs at h
  · change (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
      (rotationPath 1 (doubleClamp quarter) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 at h
    rw [e, one_apply_eq] at h
    norm_num at h
  · change (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
      ((rotationPath 1 (doubleClamp quarter) : Matrix (Fin 2) (Fin 2) ℝ) *
        (reflectLast : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 at h
    rw [show (reflectLast : Matrix (Fin 2) (Fin 2) ℝ) = diagonal ![1, -1] from rfl, mul_diagonal, e,
      one_apply_eq] at h
    norm_num at h

/-- Non-instance: no family of intervals alone is glued from `e^L` then `e`; every end of
`e^L` is outgoing and every end of `e` incoming, so an interval of the result has no end to take. -/
theorem not_isGluing_leftAdjoint_evaluation_arcs
    (φ : evaluationLeftAdjoint.targetPoints.Iso evaluation.sourcePoints)
    (C : OrthoFramedArcs (Fin 2)) : ¬ IsGluing evaluationLeftAdjoint evaluation φ C.toCurves := by
  intro hC
  obtain ⟨a, _, _, _, _, _, _, _, _, _, _, _, hend⟩ := hC
  rcases hk : a (.inl ()) with k | z
  · rcases hend k false with ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ <;> exact h rfl
  · exact Empty.elim z

/-- On a circle the two ends `0, 1` of the parameter are one point; on an arc they are two.
Fails if the ends of a circle's parameter are not identified, or if those of an arc are.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem samePoint_circle_ends :
    boundingCircle.SamePoint (.inr ()) 0 1 ∧ ¬ idPos.toCurves.SamePoint (.inl ()) 0 1 :=
  ⟨show Int.fract (0 : ℝ) = Int.fract 1 by simp, zero_ne_one (α := ℝ)⟩

/-- On every closed component the two ends `0, 1` of the parameter are one point. Fails if they
are not identified.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem samePoint_loop_ends (C : OrthoFramedCurves (Fin 2)) (j : C.loops) :
    C.SamePoint (.inr j) 0 1 :=
  show Int.fract (0 : ℝ) = Int.fract 1 by simp

/-- The translate of `[0, 1]` by `1` is no piece of an interval, though it keeps the constant frames: it
leaves the interval. -/
theorem not_isPiece_translate :
    ¬ OrthoFramedCurves.IsPiece idPos.toCurves idPos.toCurves (.inl ()) (.inl ())
      ⟨fun t => t + 1, by fun_prop⟩ := fun h => by
  have h1 : (((1 : I) : ℝ) + 1) ∈ I := h.isParameter 1
  norm_num at h1

/-- A piece keeps the vectors `f₁`, `f₂` of its framing. Let `e` be the trivial direction and `v` the
forward tangent of `C`; then the forward tangent of the piece is `v`, or `-v` if it runs against the
parameter of `C`, and the coordinates of `f_j` in the two bases `(e, v)` and `(e, ±v)` give one
vector. Fails if `reflectLast` acts on the left, which would replace `f₂` itself by `-f₂`. -/
theorem isPiece_keeps_vectors {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A C : OrthoFramedCurves (Fin 2)} {i : A.arcs.ι ⊕ A.loops} {k : C.arcs.ι ⊕ C.loops} {p : C(I, ℝ)}
    (h : OrthoFramedCurves.IsPiece A C i k p) (e v : V) (t : I) (j : Fin 2) :
    (C.frameAt k (p t) : Matrix (Fin 2) (Fin 2) ℝ) j 0 • e +
        (C.frameAt k (p t) : Matrix (Fin 2) (Fin 2) ℝ) j 1 • v =
      (A.frameAt i t : Matrix (Fin 2) (Fin 2) ℝ) j 0 • e +
        (A.frameAt i t : Matrix (Fin 2) (Fin 2) ℝ) j 1 • (if p 0 < p 1 then v else -v) := by
  rw [h.2.2 t]
  split_ifs
  · rfl
  · simp [reflectLast, Matrix.mul_diagonal]

/-- A gluing keeps every closed component of its first factor: on some closed component of the
composite there are the same frames, all reflected if it runs in the other direction. Fails if
`IsGluing` lets such a component change its framing.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem isGluing_keeps_loopFrame (A B C : OrthoFramedCurves (Fin 2))
    (φ : A.arcs.targetPoints.Iso B.arcs.sourcePoints) (h : OrthoFramedCurves.IsGluing A B φ C)
    (j : A.loops) : ∃ j', Set.range (C.loopFrame j') = Set.range (A.loopFrame j) ∨
      Set.range (C.loopFrame j') = Set.range fun t => A.loopFrame j t * reflectLast := by
  obtain ⟨a, p, -, -, hp, -⟩ := h
  obtain ⟨j', hj', hs⟩ := (hp (.inr j)).exists_loop
  have hf := (hp (.inr j)).frameAt_eq
  simp only [hj', A.frameAt_coe] at hf
  have hr : Set.range (C.loopFrame j') = Set.range fun t => C.frameAt (.inr j') (p (.inr j) t) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨s, rfl⟩
      obtain ⟨t, ht⟩ := hs s
      exact ⟨t, (congrArg (C.loopFrame j') (Subtype.ext ht)).trans (C.frameAt_coe (.inr j') s)⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨_, rfl⟩
  refine ⟨j', ?_⟩
  rw [hr]
  by_cases hlt : p (.inr j) 0 < p (.inr j) 1
  · exact Or.inl (congrArg Set.range (funext fun t => (hf t).trans (if_pos hlt)))
  · exact Or.inr (congrArg Set.range (funext fun t => (hf t).trans (if_neg hlt)))

/-- A composite is determined up to homeomorphism only: curves that are homeomorphic to a composite,
with their framings and ends, are a composite. Fails if an interval or circle must keep its
parameter. -/
theorem isGluing_of_homeo {A B C C' : OrthoFramedCurves (Fin 2)}
    {φ : A.arcs.targetPoints.Iso B.arcs.sourcePoints} (h : OrthoFramedCurves.IsGluing A B φ C)
    (ψ : OrthoFramedCurves.Homeo C C') : OrthoFramedCurves.IsGluing A B φ C' :=
  h.of_homeo ψ

/-- The frames of the bounding circle at parameters that differ by an integer. -/
theorem boundingCircle_frameAt_congr {x y : ℝ} (h : Int.fract x = Int.fract y) :
    boundingCircle.frameAt (.inr ()) x = boundingCircle.frameAt (.inr ()) y :=
  congrArg (boundingCircle.loopFrame ()) (Subtype.ext h)

/-- The bounding circle with its parameter starting at `c`, run backwards if `b`. -/
def movedCircle (c : ℝ) (b : Bool) : OrthoFramedCurves (Fin 2) :=
  ⟨emptyArcs, Unit, fun _ => ⟨fun s => if b then boundingCircle.frameAt (.inr ()) (c - s) * reflectLast
      else boundingCircle.frameAt (.inr ()) (c + s), by
    have h := boundingCircle.continuous_frameAt ()
    cases b
    · exact h.comp (by fun_prop)
    · exact (h.comp (by fun_prop)).mul continuous_const⟩, fun _ => by
    have h₁ : boundingCircle.frameAt (.inr ()) (c - ((0 : I) : ℝ)) =
        boundingCircle.frameAt (.inr ()) (c - ((1 : I) : ℝ)) :=
      boundingCircle_frameAt_congr (by simp)
    have h₂ : boundingCircle.frameAt (.inr ()) (c + ((0 : I) : ℝ)) =
        boundingCircle.frameAt (.inr ()) (c + ((1 : I) : ℝ)) :=
      boundingCircle_frameAt_congr (by simp)
    simp only [ContinuousMap.coe_mk, h₁, h₂]⟩

/-- `e ∘ e^L` is the bounding circle with any starting point and in any direction. Fails if a
circle must start where two intervals meet. -/
theorem isGluing_movedCircle (c : ℝ) (b : Bool) :
    OrthoFramedCurves.IsGluing evaluationLeftAdjoint.toCurves evaluation.toCurves leftAdjointEndsIso
      (movedCircle c b) := by
  refine isGluing_of_homeo isGluing_boundingCircle
    { arcs := Equiv.refl _
      loops := Equiv.refl _
      path := fun _ => ⟨fun t => if b then c - t else t - c, by
        cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop⟩
      injective := fun _ s t h => ?_
      isPiece := ?_
      kind_eq := fun i => Empty.elim i }
  · cases b <;> exact Subtype.ext (by simpa using h)
  · rintro (i | ⟨⟩)
    · exact Empty.elim i
    cases b
    · refine ⟨fun _ => trivial, fun s t => ?_, fun t => ?_⟩
      · change Int.fract ((s : ℝ) - c) = Int.fract ((t : ℝ) - c) ↔ Int.fract (s : ℝ) = Int.fract (t : ℝ)
        simp only [Int.fract_eq_fract, sub_sub_sub_cancel_right]
      · refine Eq.trans ?_ (if_pos (show ((0 : I) : ℝ) - c < ((1 : I) : ℝ) - c by simp)).symm
        exact boundingCircle_frameAt_congr (Int.fract_eq_fract.2 ⟨-⌊(t : ℝ) - c⌋, by
          change c + Int.fract ((t : ℝ) - c) - t = _
          push_cast
          linarith [Int.self_sub_floor ((t : ℝ) - c)]⟩)
    · refine ⟨fun _ => trivial, fun s t => ?_, fun t => ?_⟩
      · change Int.fract (c - (s : ℝ)) = Int.fract (c - (t : ℝ)) ↔ Int.fract (s : ℝ) = Int.fract (t : ℝ)
        simp only [Int.fract_eq_fract, sub_sub_sub_cancel_left]
        exact ⟨fun ⟨z, hz⟩ => ⟨-z, by push_cast; linarith⟩, fun ⟨z, hz⟩ => ⟨-z, by push_cast; linarith⟩⟩
      · refine Eq.trans ?_ (if_neg (show ¬ c - ((0 : I) : ℝ) < c - ((1 : I) : ℝ) by simp)).symm
        exact congrArg (· * reflectLast) (boundingCircle_frameAt_congr (Int.fract_eq_fract.2
          ⟨⌊c - (t : ℝ)⌋, by
            change c - Int.fract (c - (t : ℝ)) - t = _
            linarith [Int.self_sub_floor (c - (t : ℝ))]⟩))

/-- A closed component may be run backwards: the circle framed by the constant loop at `1`, glued to
the empty 1-morphism, is the circle framed by the constant loop at `ρ`. Fails if a closed component
must keep its direction. -/
theorem isGluing_constantCircle_reversed :
    OrthoFramedCurves.IsGluing constantCircle emptyArcs.toCurves emptyEndsIso
      ⟨emptyArcs, Unit, fun _ => ContinuousMap.const I reflectLast, fun _ => rfl⟩ := by
  have h : OrthoFramedCurves.IsGluing constantCircle emptyArcs.toCurves emptyEndsIso
      constantCircle :=
    OrthoFramedCurves.isGluing_of_unitInterval (fun i => Empty.elim i) (fun i => Empty.elim i)
      (fun i => Empty.elim i) (fun i => Empty.elim i) id (fun j => Empty.elim j)
      (fun i => Empty.elim i) (fun i => Empty.elim i) (fun _ => rfl) (fun j => Empty.elim j)
      Function.injective_id (fun j => Empty.elim j) (fun _ j => Empty.elim j)
      (fun i => Empty.elim i) (fun i => Empty.elim i)
      (fun k _ => match k with
        | .inl k => Empty.elim k
        | .inr () => Or.inr (Or.inr (Or.inl ⟨(), rfl⟩)))
      (fun i => Empty.elim i) (fun i => Empty.elim i) (fun i => Empty.elim i)
      (fun x => Empty.elim x.1.1) (fun i => Empty.elim i) (fun i => Empty.elim i)
      fun k => Empty.elim k
  refine isGluing_of_homeo h
    { arcs := Equiv.refl _
      loops := Equiv.refl _
      path := fun _ => ⟨fun t => -t, by fun_prop⟩
      injective := fun _ s t h => Subtype.ext (neg_injective h)
      isPiece := ?_
      kind_eq := fun i => Empty.elim i }
  rintro (i | ⟨⟩)
  · exact Empty.elim i
  refine ⟨fun _ => trivial, fun s t => ?_, fun t => ?_⟩
  · change Int.fract (-(s : ℝ)) = Int.fract (-(t : ℝ)) ↔ Int.fract (s : ℝ) = Int.fract (t : ℝ)
    simp only [Int.fract_eq_fract]
    exact ⟨fun ⟨z, hz⟩ => ⟨-z, by push_cast; linarith⟩, fun ⟨z, hz⟩ => ⟨-z, by push_cast; linarith⟩⟩
  · refine Eq.trans ?_ (if_neg (show ¬ -((0 : I) : ℝ) < -((1 : I) : ℝ) by simp)).symm
    exact (one_mul reflectLast).symm

/-- The inflated bounding circle still turns: its framing at `1/4` is `diag(1, R_π)`, not the
identity it starts at. Fails if `inflate` drops the framing loop of a closed component.
Catalogue: qt-con-embedding-of-bordfr-2-into-bordfr-3-by-inflating-2-framings. -/
theorem inflate_boundingCircle_turns :
    boundingCircle.inflate.loopFrame () quarter ≠ boundingCircle.inflate.loopFrame () 0 := by
  intro h
  have h := congrArg (fun M : orthogonalGroup (Fin 1 ⊕ Fin 2) ℝ =>
    (M : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ) (.inr 0) (.inr 0)) h
  change (fromBlocks 1 0 0 (rotationPath 1 (doubleClamp quarter) : Matrix (Fin 2) (Fin 2) ℝ))
      (.inr 0) (.inr 0) =
    (fromBlocks 1 0 0 (rotationPath 1 (doubleClamp 0) : Matrix (Fin 2) (Fin 2) ℝ))
      (.inr 0) (.inr 0) at h
  have h0 : doubleClamp 0 = 0 := Subtype.ext (show min (2 * (0 : ℝ)) 1 = 0 by norm_num)
  rw [fromBlocks_apply₂₂, fromBlocks_apply₂₂, doubleClamp_quarter, h0, rotationPath_one_half_entry,
    rotationPath_zero, OneMemClass.coe_one, one_apply_eq] at h
  norm_num at h

/-- Some inflated closed component turns: its framing is not constant. Fails if `inflate` drops the
framing loop of a closed component.
Catalogue: qt-con-embedding-of-bordfr-2-into-bordfr-3-by-inflating-2-framings. -/
theorem inflate_loop_turns :
    ∃ (C : OrthoFramedCurves (Fin 2)) (j : C.loops) (s : I),
      C.inflate.loopFrame j s ≠ C.inflate.loopFrame j 0 :=
  ⟨boundingCircle, (), quarter, inflate_boundingCircle_turns⟩

end Bordism

namespace Bordism

open OrthoFramedPoints

/-- The reflection `ρ` of the last summand is the matrix `diag(1, -1)`, the library's
reading (the double-headed arrow `ℝ_{-2}` reversed,
`ℝ_{-1}` kept). The identity, the zero matrix or `-1` all fail the entry at `(1, 1)` or at
`(0, 0)`.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem reflectLast_matrix :
    (reflectLast : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [reflectLast]

/-- The rotation by a quarter turn `π / 2` is `[[0, -1], [1, 0]]` (since
`cos (π / 2) = 0`, `sin (π / 2) = 1`); it sends `e₁` to `e₂`, counterclockwise. The zero or
identity matrix, or the clockwise rotation `[[0, 1], [-1, 0]]`, fail it.
Catalogue: qt-con-right-and-left-adjoints-of-the-evaluation-bordism-e. -/
theorem rotationMatrix_pi_div_two : rotationMatrix (π / 2) = !![0, -1; 1, 0] := by
  simp [rotationMatrix]

/-- A rotation has determinant `cos² θ + sin² θ = 1`. A reflection, of determinant `-1`,
fails it. -/
theorem rotationMatrix_det (θ : ℝ) : (rotationMatrix θ).det = 1 := by
  rw [rotationMatrix, Matrix.det_fin_two_of, neg_mul, sub_neg_eq_add, ← sq, ← sq,
    cos_sq_add_sin_sq]

/-- The rotation by `a + b` is the product of the rotations by `a` and by `b` (the
addition formulas of sine and cosine). -/
theorem rotationMatrix_add (a b : ℝ) :
    rotationMatrix (a + b) = rotationMatrix a * rotationMatrix b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationMatrix, Matrix.mul_apply, Fin.sum_univ_two, cos_add, sin_add] <;> ring

/-- The rotation by `θ` sends the first basis vector to `(cos θ, sin θ)`, turning it
counterclockwise towards the second. -/
theorem rotationMatrix_mulVec (θ : ℝ) : rotationMatrix θ *ᵥ ![1, 0] = ![cos θ, sin θ] := by
  ext i
  fin_cases i <;> simp [rotationMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The path of one full turn, a quarter of the way along (`s = 1/4`), is the rotation
by `2π · 1 · 1/4 = π / 2`, the matrix `[[0, -1], [1, 0]]`. A constant path at the identity, a
path that does not scale the angle by the number of turns, or one turning clockwise fails it.
Catalogue: qt-con-right-and-left-adjoints-of-the-evaluation-bordism-e. -/
theorem rotationPath_one_quarter :
    (rotationPath 1 quarter : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] := by
  have e : 2 * π * ((1 : ℤ) : ℝ) * ((quarter : I) : ℝ) = π / 2 := by
    simp only [quarter]; push_cast; ring
  rw [rotationPath_coe, e]
  simp [rotationMatrix]

/-- The disjoint union `(-) ⊔ (+)` (the target of the coevaluation) has two points, the
first framed by `diag(1, -1)` and the second by the identity, in that order. A union that drops a
summand has one point; one that swaps the summands frames the first point by the identity.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem negPoint_sum_posPoint_frames :
    Fintype.card (negPoint.sum posPoint).carrier = 2 ∧
      ((negPoint.sum posPoint).frame (Sum.inl ()) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, -1] ∧
      ((negPoint.sum posPoint).frame (Sum.inr ()) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, 1] := by
  refine ⟨rfl, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [OrthoFramedPoints.sum, negPoint, posPoint, dual, reflectLast]

/-- The dual of the two-point `S⁰ = (+) ⊔ (-)` pulls each framing back along `ρ`: the `+`
point becomes framed by `1 · ρ = diag(1, -1)` and the `-` point by `ρ · ρ = 1`. A dual that keeps
the framings (the identity) gives the identity on the first point and fails.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem framedZeroSphere_dual_frames :
    (framedZeroSphere.dual.frame (Sum.inl ()) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, -1] ∧
      (framedZeroSphere.dual.frame (Sum.inr ()) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, 1] := by
  refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [framedZeroSphere, OrthoFramedPoints.sum, negPoint, posPoint, dual, reflectLast]

/-- The `+` point is one point framed by the standard frame `[[1, 0], [0, 1]]`, and that
frame is not the frame `diag(1, -1)` of the `-` point. An empty or two-point `+`, or a `+` framed
like `-`, fails it.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem posPoint_frame_card :
    Fintype.card posPoint.carrier = 1 ∧
      (posPoint.frame () : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, 1] ∧
      posPoint.frame () ≠ negPoint.frame () := by
  refine ⟨rfl, ?_, fun h => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [posPoint]
  · have h' := congrArg (fun M : orthogonalGroup (Fin 2) ℝ => (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1) h
    change ((1 : orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      (((1 : orthogonalGroup (Fin 2) ℝ) * reflectLast : orthogonalGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) 1 1 at h'
    norm_num [reflectLast] at h'

/-- The `-` point is one point framed by `1 · ρ = diag(1, -1)`, the standard frame with
the double-headed arrow reversed. A `-` point framed like `+` (the identity) fails it.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem negPoint_frame_card :
    Fintype.card negPoint.carrier = 1 ∧
      (negPoint.frame () : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, -1] := by
  refine ⟨rfl, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [negPoint, posPoint, dual, reflectLast]

/-- The framed `0`-sphere `S⁰ = (+) ⊔ (-)` has two points, the first framed by the
identity and the second by `diag(1, -1)`. An `S⁰` that drops the `-` point, or frames it like `+`
(`(+) ⊔ (+)`), fails the second frame.
Catalogue: qt-def-framed-0-sphere. -/
theorem framedZeroSphere_frames_card :
    Fintype.card framedZeroSphere.carrier = 2 ∧
      (framedZeroSphere.frame (Sum.inl ()) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, 1] ∧
      (framedZeroSphere.frame (Sum.inr ()) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, -1] := by
  refine ⟨rfl, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [framedZeroSphere, OrthoFramedPoints.sum, negPoint, posPoint, dual, reflectLast]

end Bordism

namespace Bordism

open OrthoFramedPoints OrthoFramedArcs

/-- One arc framed by a half turn `s ↦ R(π s)` (from `1` to `R(π) = -1`), both ends
incoming. At `t = 0` an incoming end keeps the arc framing, `R(0) = 1`; at `t = 1` an
incoming end is composed with `ρ`, `R(π) · diag(1, -1) = diag(-1, 1)`. An end framing that never
applies `ρ` gives `-1` at `t = 1`; one that reads the wrong end of the arc gives `diag(1, -1)`; a
constant or identity fallback gives `1`.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem endFrame_halfTurn_values :
    ((OrthoFramedArcs.endFrame ⟨Unit, fun _ => (rotationPath 1).comp
        (halfArcPiece 0 (Nat.zero_le 1)), fun _ _ => ArcEnd.incoming⟩ () false :
          orthogonalGroup (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, 1] ∧
      ((OrthoFramedArcs.endFrame ⟨Unit, fun _ => (rotationPath 1).comp
        (halfArcPiece 0 (Nat.zero_le 1)), fun _ _ => ArcEnd.incoming⟩ () true :
          orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![-1, 0; 0, 1] := by
  have hπ : 2 * π * (2⁻¹ : ℝ) = π := by ring
  refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [OrthoFramedArcs.endFrame, rotationPath_coe, halfArcPiece_coe, rotationMatrix, hπ,
      reflectLast, Matrix.mul_apply, Fin.sum_univ_two]

/-- The source of the half-turn arc `s ↦ R(π s)` with both ends incoming (the arc of the
end-framing statement above) has two points, the end `t = 0` framed by `R(0) = 1` and the end
`t = 1` framed by `R(π) · ρ = diag(-1, 1)`. An empty source (the fallback), a source that
drops an incoming end, or one framed by the bare arc framing fails it.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem sourcePoints_halfTurn_values :
    Fintype.card (OrthoFramedArcs.sourcePoints ⟨Unit, fun _ => (rotationPath 1).comp
        (halfArcPiece 0 (Nat.zero_le 1)), fun _ _ => ArcEnd.incoming⟩).carrier = 2 ∧
      ((OrthoFramedArcs.sourcePoints ⟨Unit, fun _ => (rotationPath 1).comp
        (halfArcPiece 0 (Nat.zero_le 1)), fun _ _ => ArcEnd.incoming⟩).frame ⟨((), false), rfl⟩ :
          Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, 1] ∧
      ((OrthoFramedArcs.sourcePoints ⟨Unit, fun _ => (rotationPath 1).comp
        (halfArcPiece 0 (Nat.zero_le 1)), fun _ _ => ArcEnd.incoming⟩).frame ⟨((), true), rfl⟩ :
          Matrix (Fin 2) (Fin 2) ℝ) = !![-1, 0; 0, 1] := by
  have hπ : 2 * π * (2⁻¹ : ℝ) = π := by ring
  refine ⟨rfl, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [OrthoFramedArcs.sourcePoints, OrthoFramedArcs.endFrame, rotationPath_coe,
      halfArcPiece_coe, rotationMatrix, hπ, reflectLast, Matrix.mul_apply, Fin.sum_univ_two]

/-- The target of the half-turn arc `s ↦ R(π s)` with both ends outgoing has two points.
Here an outgoing end at `t = 0` is composed with `ρ`, `R(0) · ρ = diag(1, -1)`; an outgoing
end at `t = 1` keeps the arc framing, `R(π) = -1`. An empty target (the fallback), a target that
takes the incoming ends, or end framings read at the wrong end of the arc fail it.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem targetPoints_halfTurn_values :
    Fintype.card (OrthoFramedArcs.targetPoints ⟨Unit, fun _ => (rotationPath 1).comp
        (halfArcPiece 0 (Nat.zero_le 1)), fun _ _ => ArcEnd.outgoing⟩).carrier = 2 ∧
      ((OrthoFramedArcs.targetPoints ⟨Unit, fun _ => (rotationPath 1).comp
        (halfArcPiece 0 (Nat.zero_le 1)), fun _ _ => ArcEnd.outgoing⟩).frame ⟨((), false), rfl⟩ :
          Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, -1] ∧
      ((OrthoFramedArcs.targetPoints ⟨Unit, fun _ => (rotationPath 1).comp
        (halfArcPiece 0 (Nat.zero_le 1)), fun _ _ => ArcEnd.outgoing⟩).frame ⟨((), true), rfl⟩ :
          Matrix (Fin 2) (Fin 2) ℝ) = !![-1, 0; 0, -1] := by
  have hπ : 2 * π * (2⁻¹ : ℝ) = π := by ring
  refine ⟨rfl, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [OrthoFramedArcs.targetPoints, OrthoFramedArcs.endFrame, rotationPath_coe,
      halfArcPiece_coe, rotationMatrix, hπ, reflectLast, Matrix.mul_apply, Fin.sum_univ_two]

/-- The evaluation `e : (+) ⊔ (-) → ∅⁰` is one arc with two incoming ends and none
outgoing, and its framing does not turn: a quarter of the way along it is still `R(0) = 1`. The
empty family (the fallback) has no arc; the coevaluation has no incoming end; an adjoint `e^L`,
`e^R` is framed by a quarter turn `R(±π/2)` at `s = 1/4`.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem evaluation_shape_values :
    Fintype.card evaluation.ι = 1 ∧ Fintype.card evaluation.sourcePoints.carrier = 2 ∧
      Fintype.card evaluation.targetPoints.carrier = 0 ∧
      (evaluation.frame () quarter : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, 1] := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [OrthoFramedArcs.evaluation, rotationPath_coe, rotationMatrix]

/-- The coevaluation `c : ∅⁰ → (-) ⊔ (+)` is one arc with no incoming end and two outgoing
ends; its end at `t = 0` is the `-` point, framed `1 · ρ = diag(1, -1)`, and its end at
`t = 1` is the `+` point, framed `1` (not proved here). A coevaluation with incoming ends (a copy of `e`) has an empty
target and frames its end at `t = 0` by `1`; the empty family has no arc.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem coevaluation_shape_values :
    Fintype.card coevaluation.ι = 1 ∧ Fintype.card coevaluation.sourcePoints.carrier = 0 ∧
      Fintype.card coevaluation.targetPoints.carrier = 2 ∧
      (coevaluation.endFrame () false : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, -1] ∧
      (coevaluation.endFrame () true : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, 1] := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [OrthoFramedArcs.coevaluation, OrthoFramedArcs.endFrame, rotationPath_coe,
      rotationMatrix, reflectLast, Matrix.mul_apply, Fin.sum_univ_two]

/-- Test (A.19): the right adjoint `e^R` is one interval with two outgoing ends. Moving in
from the `+` end its framing turns counterclockwise in the drawn plane (clockwise against the
outward arrow): a quarter of the way along it is `R(π/2) · diag (1, -1) = [[0, 1], [1, 0]]`, half
way it is the reflection `diag (-1, 1)` of the trivial summand. A framing that does not turn, or
that turns like `e^L`, or that is not reflected, fails it. -/
theorem evaluationRightAdjoint_quarter_values :
    Fintype.card evaluationRightAdjoint.ι = 1 ∧
      Fintype.card evaluationRightAdjoint.targetPoints.carrier = 2 ∧
      (evaluationRightAdjoint.frame () quarter : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; 1, 0] ∧
      (evaluationRightAdjoint.frame () half : Matrix (Fin 2) (Fin 2) ℝ) = !![-1, 0; 0, 1] := by
  have e : 2 * π * ((1 : ℤ) : ℝ) * ((quarter : I) : ℝ) = π / 2 := by
    simp only [quarter]; push_cast; ring
  have e' : 2 * π * ((1 : ℤ) : ℝ) * ((half : I) : ℝ) = π := by
    simp only [half]; push_cast; ring
  refine ⟨rfl, rfl, ?_, ?_⟩ <;>
    simp only [evaluationRightAdjoint_frame, Submonoid.coe_mul, rotationPath_coe, e, e'] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [rotationMatrix, reflectLast, Matrix.mul_apply, Fin.sum_univ_two]

/-- Test (A.19): the left adjoint `e^L` turns the other way: a quarter of the way along it is
`R(-π/2) · diag (1, -1) = [[0, -1], [-1, 0]]`. -/
theorem evaluationLeftAdjoint_quarter_values :
    Fintype.card evaluationLeftAdjoint.ι = 1 ∧
      Fintype.card evaluationLeftAdjoint.targetPoints.carrier = 2 ∧
      (evaluationLeftAdjoint.frame () quarter : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; -1, 0] := by
  have e : 2 * π * ((-1 : ℤ) : ℝ) * ((quarter : I) : ℝ) = -(π / 2) := by
    simp only [quarter]; push_cast; ring
  refine ⟨rfl, rfl, ?_⟩
  simp only [evaluationLeftAdjoint_frame, Submonoid.coe_mul, rotationPath_coe, e]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotationMatrix, reflectLast, Matrix.mul_apply, Fin.sum_univ_two]

/-- Reversing the double-headed arrow of the arc framed by one counterclockwise turn,
incoming at `t = 0` and outgoing at `t = 1`. At `s = 1/4` the framing `R(π/2) =
[[0, -1], [1, 0]]` is multiplied on the right by `ρ = diag(1, -1)`, which negates its second
column: `[[0, 1], [1, 0]]`; the kinds of the ends are kept. The identity (no reversal) gives
`[[0, -1], [1, 0]]`; multiplying by `ρ` on the left gives `[[0, -1], [-1, 0]]`; a reversal that
swaps the kinds of the ends fails the kinds.
Catalogue: qt-def-the-bordisms-b-and-b. -/
theorem reverseDoubleArrow_quarter_values :
    ((OrthoFramedArcs.reverseDoubleArrow ⟨Unit, fun _ => rotationPath 1,
        fun _ b => if b then ArcEnd.outgoing else ArcEnd.incoming⟩).frame () quarter :
          Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; 1, 0] ∧
      (OrthoFramedArcs.reverseDoubleArrow ⟨Unit, fun _ => rotationPath 1,
        fun _ b => if b then ArcEnd.outgoing else ArcEnd.incoming⟩).kind () false =
          ArcEnd.incoming ∧
      (OrthoFramedArcs.reverseDoubleArrow ⟨Unit, fun _ => rotationPath 1,
        fun _ b => if b then ArcEnd.outgoing else ArcEnd.incoming⟩).kind () true =
          ArcEnd.outgoing := by
  have e : 2 * π * ((quarter : I) : ℝ) = π / 2 := by
    simp only [quarter]; ring
  refine ⟨?_, rfl, rfl⟩
  show ((rotationPath 1 quarter * reflectLast : orthogonalGroup (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ) = _
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotationPath_coe, e, rotationMatrix, reflectLast, Matrix.mul_apply, Fin.sum_univ_two]

end Bordism

namespace Bordism

open OrthoFramedPoints OrthoFramedArcs

/-- The rotation path of one turn at the parameter `1/4`, written as the projection of
`1/4` onto `[0,1]`, is the quarter turn `R(π/2) = [[0, -1], [1, 0]]`. -/
theorem rotationPath_one_projIcc_quarter :
    (rotationPath 1 (Set.projIcc 0 1 zero_le_one (1 / 4)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![0, -1; 1, 0] := by
  have hq : Set.projIcc (0 : ℝ) 1 zero_le_one (1 / 4) = quarter :=
    Set.projIcc_of_mem zero_le_one quarter.2
  rw [hq]
  exact rotationPath_one_quarter

/-- A 2-framed 0-manifold has finitely many points. Fails if the set of points may be infinite.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem orthoFramedPoints_finite_carrier (P : OrthoFramedPoints (Fin 2)) : Finite P.carrier :=
  inferInstance

/-- In dimension zero a framing carries no information: every `0`-framed `0`-manifold is, for a
natural number `n`, isomorphic to `n` points. -/
theorem exists_iso_fin_zero (P : OrthoFramedPoints (Fin 0)) :
    ∃ n : ℕ, Nonempty (P.Iso ⟨Fin n, fun _ => 1⟩) :=
  ⟨Fintype.card P.carrier, ⟨⟨Fintype.equivFin _, fun _ => Subsingleton.elim _ _⟩⟩⟩

/-- A framed point has an orientation: the determinant of its frame is `1` or `-1`. -/
theorem det_frame_eq_one_or_neg_one (P : OrthoFramedPoints (Fin 2)) (p : P.carrier) :
    det (P.frame p : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∨
      det (P.frame p : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
  have h := congrArg det ((mem_orthogonalGroup_iff _ _).1 (P.frame p).2)
  rw [det_mul, det_transpose, det_one] at h
  exact mul_self_eq_one_iff.1 h

/-- The dual has the opposite orientation at every point, so the signed numbers of points of `P`
and of its dual are opposite. -/
theorem sum_det_dual (P : OrthoFramedPoints (Fin 2)) :
    ∑ p : P.dual.carrier, det (P.dual.frame p : Matrix (Fin 2) (Fin 2) ℝ) =
      -∑ p : P.carrier, det (P.frame p : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [OrthoFramedPoints.dual, reflectLast, det_mul, det_diagonal, Fin.prod_univ_two]

/-- Disjoint union adds the numbers of points; `(+) ⊔ (-) ⊔ (+)`, the middle object of the zigzag,
has three. Fails if the points of a 0-manifold cannot be counted.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem card_sum_carrier (P Q : OrthoFramedPoints (Fin 2)) :
    Fintype.card (P.sum Q).carrier = Fintype.card P.carrier + Fintype.card Q.carrier ∧
      Fintype.card ((posPoint.sum negPoint).sum posPoint).carrier = 3 :=
  ⟨Fintype.card_sum, rfl⟩

/-- Isomorphic 2-framed 0-manifolds have equally many points. Fails if an isomorphism need not be
a bijection of the points.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem card_carrier_eq_of_iso {P Q : OrthoFramedPoints (Fin 2)} (φ : P.Iso Q) :
    Fintype.card P.carrier = Fintype.card Q.carrier :=
  Fintype.card_congr φ.equiv

/-- Non-instance: two `+` points are not one, `(+) ⊔ (+) ≇ (+)`, although all the frames agree.
Fails if an isomorphism may send two points to one.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem sum_posPoint_not_iso_posPoint : IsEmpty ((posPoint.sum posPoint).Iso posPoint) :=
  ⟨fun φ => absurd (card_carrier_eq_of_iso φ) (by decide)⟩

/-- A closed component is framed by a loop: none carries the half turn `s ↦ R(π s)`, which starts
at `1` and ends at `-1`. Fails if the framing of a closed component need not return to its start.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem loopFrame_ne_halfTurn (C : OrthoFramedCurves (Fin 2)) (j : C.loops) :
    C.loopFrame j ≠ (rotationPath 1).comp (halfArcPiece 0 (Nat.zero_le 1)) := by
  intro h
  have h0 := C.loopFrame_closed j
  rw [h] at h0
  have h1 := congrArg (fun M : orthogonalGroup (Fin 2) ℝ => (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h0
  have hπ : 2 * π * (2⁻¹ : ℝ) = π := by ring
  simp [rotationPath_coe, halfArcPiece_coe, rotationMatrix, hπ] at h1
  norm_num at h1

/-- Every frame is the constant framing of a circle: there is a curve with a closed component
framed by the constant path at `F`. Fails if the two ends of a closed component carry transposed
frames, since the quarter turn is not a symmetric matrix.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem exists_loopFrame_eq_const (F : orthogonalGroup (Fin 2) ℝ) :
    ∃ (C : OrthoFramedCurves (Fin 2)) (j : C.loops), C.loopFrame j = ContinuousMap.const I F :=
  ⟨⟨⟨Empty, fun i => i.elim, fun i => i.elim⟩, Unit, fun _ => ContinuousMap.const I F, fun _ => rfl⟩,
    (), rfl⟩

/-- An arc family, seen as curves, has no closed component. Fails if the inclusion of arcs into
curves adds a circle.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem toCurves_loops_isEmpty (A : OrthoFramedArcs (Fin 2)) : IsEmpty A.toCurves.loops :=
  ⟨fun j => Empty.elim j⟩

/-- The evaluation, seen as curves, still has its arc, and an arc family is recovered from its
curves. Fails if the inclusion of arcs into curves forgets the arcs.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem toCurves_arcs_nonempty :
    Nonempty evaluation.toCurves.arcs.ι ∧ ∀ A : OrthoFramedArcs (Fin 2), A.toCurves.arcs = A :=
  ⟨⟨()⟩, fun _ => rfl⟩

/-- The source's zigzag for curves: `id_+ ⊔ c` followed by `e ⊔ id_+` glues to curves with one arc,
isomorphic to `id_+`, and no closed component.  Fails if the gluing of curves does not concatenate
arcs into an arc.
Catalogue: qt-def-evaluation-and-coevaluation-bordisms-exhibiting-pt-as-dual-t. -/
theorem zigzag_test_curves :
    ∃ (φ : (idPos.sum coevaluation).targetPoints.Iso (evaluation.sum idPos).sourcePoints)
      (C : OrthoFramedCurves (Fin 2)), IsEmpty C.loops ∧ Nonempty (C.arcs.Iso idPos) ∧
      OrthoFramedCurves.IsGluing (idPos.sum coevaluation).toCurves (evaluation.sum idPos).toCurves
        φ C := by
  obtain ⟨φ, C, h, hC⟩ := zigzag_test
  exact ⟨φ, C.toCurves, ⟨fun z => Empty.elim z⟩, hC, h⟩

/-- An end of an arc is incoming or outgoing, and there is no further kind of end. -/
theorem arcEnd_cases (k : ArcEnd) :
    (k = .incoming ∨ k = .outgoing) ∧ ArcEnd.incoming ≠ .outgoing ∧
      k.swap ≠ k ∧ k.swap.swap = k := by
  cases k <;> simp [ArcEnd.swap]

/-- The identity of the empty framed 0-manifold: a family without arcs. -/
theorem exists_arcs_isEmpty : ∃ A : OrthoFramedArcs (Fin 2), IsEmpty A.ι :=
  ⟨emptyArcs, inferInstanceAs (IsEmpty Empty)⟩

/-- Isomorphic families of arcs have the same frames at the ends, a reversed arc turned by the
reflection of the tangent. -/
theorem frame_zero_of_arcs_iso {A B : OrthoFramedArcs (Fin 2)} (φ : A.Iso B) (i : A.ι) :
    B.frame (φ.equiv i) 0 =
      if φ.reverse i then A.frame i 1 * reflectLast else A.frame i 0 := by
  obtain ⟨F⟩ := φ.frame_homotopic i
  have h := (F.eq_fst 0 (show (0 : I) ∈ ({0, 1} : Set I) by simp)).symm.trans
    (F.eq_snd 0 (show (0 : I) ∈ ({0, 1} : Set I) by simp))
  refine h.symm.trans ?_
  cases φ.reverse i <;> simp

/-- The evaluation is not isomorphic to the coevaluation: the kinds of their ends differ. -/
theorem evaluation_not_iso_coevaluation :
    IsEmpty (evaluation.Iso OrthoFramedArcs.coevaluation) := by
  refine ⟨fun φ => ?_⟩
  have h := φ.kind_equiv () false
  simp [evaluation, OrthoFramedArcs.coevaluation] at h

/-- The first column of an orthogonal frame, a point of the unit circle. -/
def firstColumn : C(orthogonalGroup (Fin 2) ℝ, Circle) where
  toFun M := ⟨((M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) +
      ((M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * Complex.I, by
    have h := congrFun (congrFun (mem_orthogonalGroup_iff' _ _ |>.1 M.2) 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [Complex.norm_add_mul_I, Real.sqrt_eq_one]
    nlinarith [h]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have e (i : Fin 2) : Continuous fun M : orthogonalGroup (Fin 2) ℝ =>
        (M : Matrix (Fin 2) (Fin 2) ℝ) i 0 :=
      (continuous_apply_apply i 0).comp continuous_subtype_val
    exact (Complex.continuous_ofReal.comp (e 0)).add
      ((Complex.continuous_ofReal.comp (e 1)).mul continuous_const)

/-- The first column of `rotationPath n` runs `n` times round the circle. -/
theorem firstColumn_rotationPath (n : ℤ) (s : I) :
    firstColumn (rotationPath n s) = Circle.exp (2 * π * n * s) := by
  ext
  simp only [firstColumn, ContinuousMap.coe_mk, rotationPath, Circle.coe_exp, rotationMatrix]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rfl

/-- Loops of frames with different numbers of turns are not homotopic relative to the ends. -/
theorem eq_of_rotationPath_homotopicRel {m n : ℤ}
    (h : (rotationPath m).HomotopicRel (rotationPath n) {0, 1}) : m = n := by
  have key (k : ℤ) (h0 : firstColumn.comp (rotationPath k) 0 = Circle.exp (0 : ℝ)) :
      Circle.isCoveringMap_exp.liftPath (firstColumn.comp (rotationPath k)) 0 h0 1 = 2 * π * k := by
    have e : (⟨fun s : I => 2 * π * k * s, by fun_prop⟩ : C(I, ℝ)) =
        Circle.isCoveringMap_exp.liftPath (firstColumn.comp (rotationPath k)) 0 h0 :=
      (Circle.isCoveringMap_exp.eq_liftPath_iff' h0).2
        ⟨funext fun s => (firstColumn_rotationPath k s).symm, by simp⟩
    rw [← e]
    simp
  have h0 (k : ℤ) : firstColumn.comp (rotationPath k) 0 = Circle.exp (0 : ℝ) := by
    simp [firstColumn_rotationPath]
  have := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel
    (h.comp_continuousMap firstColumn) 0 (h0 m) (h0 n)
  rw [key, key] at this
  exact_mod_cast mul_left_cancel₀ two_pi_pos.ne' this

/-- Arcs with the same kinds and frames at the ends and different turns are not isomorphic:
`e^R` and `e^L` wind `1` and `-1` times. -/
theorem evaluationRightAdjoint_not_iso_leftAdjoint :
    IsEmpty (evaluationRightAdjoint.Iso evaluationLeftAdjoint) := by
  refine ⟨fun φ => ?_⟩
  have h0 : evaluationLeftAdjoint.frame () 0 = if φ.reverse () then
      evaluationRightAdjoint.frame () 1 * reflectLast else evaluationRightAdjoint.frame () 0 :=
    frame_zero_of_arcs_iso φ ()
  by_cases hr : φ.reverse () = true
  · rw [if_pos hr, evaluationLeftAdjoint_frame, evaluationRightAdjoint_frame, rotationPath_zero,
      rotationPath_one, one_mul, reflectLast_mul_self] at h0
    have h2 := congrArg (fun M : orthogonalGroup (Fin 2) ℝ => (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1) h0
    norm_num [reflectLast] at h2
  · have h := φ.frame_homotopic ()
    rw [if_neg hr] at h
    have h' : (rotationPath 1).HomotopicRel (rotationPath (-1)) {0, 1} := by
      have hc := h.comp_continuousMap
        (⟨fun M => M * reflectLast, continuous_mul_const _⟩ :
          C(orthogonalGroup (Fin 2) ℝ, orthogonalGroup (Fin 2) ℝ))
      convert hc using 1 <;> refine ContinuousMap.ext fun s => ?_
      · exact (by rw [evaluationRightAdjoint_frame, mul_assoc, reflectLast_mul_self, mul_one] :
          evaluationRightAdjoint.frame () s * reflectLast = rotationPath 1 s).symm
      · exact (by rw [evaluationLeftAdjoint_frame, mul_assoc, reflectLast_mul_self, mul_one] :
          evaluationLeftAdjoint.frame () s * reflectLast = rotationPath (-1) s).symm
    exact absurd (eq_of_rotationPath_homotopicRel h') (by decide)

/-- The adjoints of the evaluation are not the coevaluation: after the exchange of the two points
their framings still turn once, and that of `c` does not turn. -/
theorem evaluationAdjoints_not_iso_coevaluation :
    IsEmpty (evaluationRightAdjoint.Iso OrthoFramedArcs.coevaluation) ∧
      IsEmpty (evaluationLeftAdjoint.Iso OrthoFramedArcs.coevaluation) := by
  constructor <;> refine ⟨fun φ => ?_⟩ <;>
    (have h := φ.frame_homotopic ()
     have h0 := frame_zero_of_arcs_iso φ ()
     by_cases hr : φ.reverse () = true)
  all_goals first
    | (rw [if_neg hr] at h0
       have h1 : (1 : orthogonalGroup (Fin 2) ℝ) = reflectLast := by
         refine ((rotationPath_zero_turns 0).symm.trans h0).trans ?_
         first
           | rw [evaluationRightAdjoint_frame, rotationPath_zero, one_mul]
           | rw [evaluationLeftAdjoint_frame, rotationPath_zero, one_mul]
       have h2 := congrArg (fun M : orthogonalGroup (Fin 2) ℝ => (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1) h1
       norm_num [reflectLast] at h2)
    | (rw [if_pos hr] at h
       have key : ∀ n : ℤ, n ≠ 0 → ¬ (rotationPath n).HomotopicRel (rotationPath 0) {0, 1} :=
         fun n hn hh => hn (eq_of_rotationPath_homotopicRel hh)
       first
         | refine key (-1) (by decide) ?_; convert h using 1
           refine ContinuousMap.ext fun s => ?_
           exact (by rw [evaluationRightAdjoint_frame, mul_assoc, reflectLast_mul_self, mul_one,
             rotationPath_neg, symm_symm] :
               evaluationRightAdjoint.frame () (σ s) * reflectLast = rotationPath (-1) s).symm
           rfl
         | refine key 1 (by decide) ?_; convert h using 1
           refine ContinuousMap.ext fun s => ?_
           exact (by rw [evaluationLeftAdjoint_frame, mul_assoc, reflectLast_mul_self, mul_one,
             rotationPath_neg, symm_symm, neg_neg] :
               evaluationLeftAdjoint.frame () (σ s) * reflectLast = rotationPath 1 s).symm
           rfl)

/-- The general prescription keeps the boundary: every end of the right or left adjoint is the same
framed point as that end of the arcs, incoming where it was outgoing. So `A^R` and `A^L` run
from the target of `A` to its source. -/
theorem adjoint_endFrame (A : OrthoFramedArcs (Fin 2)) (i : A.ι) (b : Bool) :
    (A.rightAdjoint.kind i b = (A.kind i b).swap ∧
      A.rightAdjoint.endFrame i b = A.endFrame i b) ∧
    (A.leftAdjoint.kind i b = (A.kind i b).swap ∧
      A.leftAdjoint.endFrame i b = A.endFrame i b) := by
  have h : ∀ k, (A.adjointArcs k).endFrame i b = A.endFrame i b := by
    intro k
    cases hk : A.kind i b <;> cases b <;>
      simp [endFrame, adjointArcs, hk, ArcEnd.swap, rotationPath_zero, rotationPath_one, mul_assoc,
        reflectLast_mul_self]
  exact ⟨⟨rfl, h 1⟩, rfl, h (-1)⟩

/-- An interval from a point to a point has adjoints that do not turn. -/
theorem adjointTurns_idPos : idPos.adjointTurns () = 0 ∧ evaluation.adjointTurns () = 1 ∧
    OrthoFramedArcs.coevaluation.adjointTurns () = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

/-- Reflecting before a turn reverses it. -/
theorem reflectLast_mul_rotationPath (n : ℤ) (s : I) :
    reflectLast * rotationPath n s * reflectLast = rotationPath (-n) s := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, rotationPath_coe, rotationPath_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationMatrix, reflectLast, Matrix.mul_apply, Fin.sum_univ_two]

/-- Opposite turns cancel. -/
theorem rotationPath_mul_neg (n : ℤ) (s : I) : rotationPath n s * rotationPath (-n) s = 1 := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, rotationPath_coe, rotationPath_coe, ← rotationMatrix_add,
    show 2 * π * (n : ℝ) * (s : ℝ) + 2 * π * ((-n : ℤ) : ℝ) * (s : ℝ) = 0 by push_cast; ring]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationMatrix]

/-- The law of adjoints `(A^R)^L = A`, with equality of the framings. A right adjoint turning in the
same sense as the left one, or one that is not reflected, fails it. -/
theorem leftAdjoint_rightAdjoint (A : OrthoFramedArcs (Fin 2)) (i : A.ι) :
    (∀ b, A.rightAdjoint.leftAdjoint.kind i b = A.kind i b) ∧
      A.rightAdjoint.leftAdjoint.frame i = A.frame i := by
  refine ⟨fun b => (arcEnd_cases (A.kind i b)).2.2.2, ContinuousMap.ext fun s => ?_⟩
  have e : A.rightAdjoint.adjointTurns i = -A.adjointTurns i := by
    cases hf : A.kind i false <;> cases ht : A.kind i true <;>
      simp [rightAdjoint, adjointTurns, adjointArcs, hf, ht, ArcEnd.swap]
  show A.frame i s * rotationPath (1 * A.adjointTurns i) s * reflectLast *
    rotationPath (-1 * A.rightAdjoint.adjointTurns i) s * reflectLast = A.frame i s
  rw [e, one_mul, neg_one_mul, neg_neg]
  simp only [mul_assoc]
  rw [← mul_assoc reflectLast, reflectLast_mul_rotationPath, rotationPath_mul_neg, mul_one]

/-- The identity 1-morphism `id_-`: one arc, constant framing `ρ`, incoming at `0`,
outgoing at `1`. -/
def idNeg : OrthoFramedArcs (Fin 2) :=
  ⟨Unit, fun _ => ContinuousMap.const I reflectLast, fun _ b => if b then .outgoing else .incoming⟩

/-- `id_-` runs from `-` to `-`: incoming at `t = 0`, outgoing at `t = 1`, both ends framed as `-`.
Fails if `id_-` is not the identity arc on `-`.
-/
theorem idNeg_ends :
    idNeg.kind () false = .incoming ∧ idNeg.kind () true = .outgoing ∧
      idNeg.endFrame () false = negPoint.frame () ∧ idNeg.endFrame () true = negPoint.frame () :=
  ⟨rfl, rfl, (one_mul reflectLast).symm, (one_mul reflectLast).symm⟩

/-- The reversed embedding `t ↦ (1 - t + k) / 4` of `[0,1]` onto its `k`-th quarter. -/
def revQuarterPiece (k : ℕ) (hk : k ≤ 3) : C(I, I) :=
  (quarterPiece k hk).comp ⟨σ, continuous_symm⟩

/-- The value of `revQuarterPiece`. -/
theorem revQuarterPiece_coe (k : ℕ) (hk : k ≤ 3) (t : I) :
    (revQuarterPiece k hk t : ℝ) = (1 - (t : ℝ) + k) / 4 := by
  show ((σ t : ℝ) + k) / 4 = _
  rw [coe_symm_eq]

/-- A reversed quarter piece is injective. -/
theorem revQuarterPiece_injective (k : ℕ) (hk : k ≤ 3) :
    Function.Injective (revQuarterPiece k hk) := fun t t' h => by
  have h := congrArg Subtype.val h
  rw [revQuarterPiece_coe, revQuarterPiece_coe] at h
  exact Subtype.ext (by linarith)

/-- A reversed quarter piece reverses the direction. -/
theorem revQuarterPiece_not_lt (k : ℕ) (hk : k ≤ 3) :
    ¬ revQuarterPiece k hk 0 < revQuarterPiece k hk 1 := by
  rw [← Subtype.coe_lt_coe, revQuarterPiece_coe, revQuarterPiece_coe, Set.Icc.coe_zero,
    Set.Icc.coe_one]
  intro h; linarith

/-- The identification `t(c ⊔ id_-) ≅ s(id_- ⊔ e)` of the S-diagram for `-`: the `-` end of
`c` to `id_-`, the `+` end of `c` to the `+` end of `e`, the end of `id_-` to the `-` end of `e`. -/
def zigzagNegEndsIso :
    (coevaluation.sum idNeg).targetPoints.Iso (idNeg.sum evaluation).sourcePoints where
  equiv :=
    { toFun := fun x => ⟨match x.1 with
          | (.inl _, false) => (.inl (), false)
          | (.inl _, true) => (.inr (), false)
          | (.inr _, _) => (.inr (), true), by rcases x with ⟨⟨⟨⟩ | ⟨⟩, _ | _⟩, h⟩ <;> rfl⟩
      invFun := fun y => ⟨match y.1 with
          | (.inl _, _) => (.inl (), false)
          | (.inr _, false) => (.inl (), true)
          | (.inr _, true) => (.inr (), true), by rcases y with ⟨⟨⟨⟩ | ⟨⟩, _ | _⟩, h⟩ <;> rfl⟩
      left_inv := by
        rintro ⟨⟨⟨⟩ | ⟨⟩, _ | _⟩, h⟩
        · rfl
        · rfl
        · cases h
        · rfl
      right_inv := by
        rintro ⟨⟨⟨⟩ | ⟨⟩, _ | _⟩, h⟩
        · rfl
        · cases h
        · rfl
        · rfl }
  frame_equiv := by
    rintro ⟨⟨⟨⟩ | ⟨⟩, _ | _⟩, h⟩
    · show reflectLast = rotationPath 0 0 * reflectLast
      rw [rotationPath_zero, one_mul]
    · show rotationPath 0 0 = rotationPath 0 1
      rw [rotationPath_zero, rotationPath_one]
    · cases h
    · show rotationPath 0 1 * reflectLast = reflectLast
      rw [rotationPath_one, one_mul]

/-- The S-diagram (3.9) for `-`: `c ⊔ id_-` followed by `id_- ⊔ e` glues to an arc family
isomorphic to `id_-`. The arcs of `c` and `e` are traversed backwards (framing `1 · ρ`), those of
`id_-` forwards, filling the quarters of one arc. Fails if `c` or `e` have the wrong ends or end
framings, or if `IsGluing` does not compose `ρ` on reversed pieces.
-/
theorem zigzag_negPoint :
    ∃ (φ : (coevaluation.sum idNeg).targetPoints.Iso (idNeg.sum evaluation).sourcePoints)
      (C : OrthoFramedArcs (Fin 2)),
      IsGluing (coevaluation.sum idNeg) (idNeg.sum evaluation) φ C.toCurves ∧
        Nonempty (C.Iso idNeg) := by
  refine ⟨zigzagNegEndsIso, idNeg, ?_, ⟨⟨Equiv.refl Unit, fun _ => false,
    fun _ b => by cases b <;> rfl, fun _ => ContinuousMap.HomotopicRel.refl _⟩⟩⟩
  refine isGluing_of_pieces (fun _ => ()) (Sum.elim (fun _ => revQuarterPiece 2 (by norm_num))
      (fun _ => quarterPiece 0 (by norm_num))) (fun _ => ())
    (Sum.elim (fun _ => quarterPiece 3 le_rfl) (fun _ => revQuarterPiece 1 (by norm_num)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (⟨⟩ | ⟨⟩)
    · exact revQuarterPiece_injective 2 (by norm_num)
    · exact quarterPiece_injective 0 (by norm_num)
  · rintro (⟨⟩ | ⟨⟩)
    · exact quarterPiece_injective 3 le_rfl
    · exact revQuarterPiece_injective 1 (by norm_num)
  · rintro (⟨⟩ | ⟨⟩) t
    · show reflectLast = if revQuarterPiece 2 (by norm_num) 0 < revQuarterPiece 2 (by norm_num) 1
        then rotationPath 0 t else rotationPath 0 t * reflectLast
      rw [if_neg (revQuarterPiece_not_lt _ _), rotationPath_zero_turns, one_mul]
    · show reflectLast = if quarterPiece 0 (by norm_num) 0 < quarterPiece 0 (by norm_num) 1
        then reflectLast else reflectLast * reflectLast
      rw [if_pos (quarterPiece_zero_lt_one _ _)]
  · rintro (⟨⟩ | ⟨⟩) t
    · show reflectLast = if quarterPiece 3 le_rfl 0 < quarterPiece 3 le_rfl 1
        then reflectLast else reflectLast * reflectLast
      rw [if_pos (quarterPiece_zero_lt_one _ _)]
    · show reflectLast = if revQuarterPiece 1 (by norm_num) 0 < revQuarterPiece 1 (by norm_num) 1
        then rotationPath 0 t else rotationPath 0 t * reflectLast
      rw [if_neg (revQuarterPiece_not_lt _ _), rotationPath_zero_turns, one_mul]
  · rintro ⟨⟩ ⟨s, hs0, hs1⟩
    by_cases h1 : s ≤ 1 / 4
    · exact Or.inl ⟨.inr (), ⟨4 * s, by constructor <;> linarith⟩, rfl,
        Subtype.ext (show (4 * s + ((0 : ℕ) : ℝ)) / 4 = s by push_cast; ring)⟩
    by_cases h2 : s ≤ 1 / 2
    · exact Or.inr ⟨.inr (), ⟨2 - 4 * s, by constructor <;> linarith⟩, rfl,
        Subtype.ext (show (1 - (2 - 4 * s) + ((1 : ℕ) : ℝ)) / 4 = s by push_cast; ring)⟩
    by_cases h3 : s ≤ 3 / 4
    · exact Or.inl ⟨.inl (), ⟨3 - 4 * s, by constructor <;> linarith⟩, rfl,
        Subtype.ext (show (1 - (3 - 4 * s) + ((2 : ℕ) : ℝ)) / 4 = s by push_cast; ring)⟩
    · exact Or.inr ⟨.inl (), ⟨4 * s - 3, by constructor <;> linarith⟩, rfl,
        Subtype.ext (show (4 * s - 3 + ((3 : ℕ) : ℝ)) / 4 = s by push_cast; ring)⟩
  · rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) t t' - h <;> have h := congrArg Subtype.val h
    · rfl
    · change (1 - (t : ℝ) + ((2 : ℕ) : ℝ)) / 4 = ((t' : ℝ) + ((0 : ℕ) : ℝ)) / 4 at h
      push_cast at h; linarith [le_one t, nonneg t, le_one t', nonneg t']
    · change ((t : ℝ) + ((0 : ℕ) : ℝ)) / 4 = (1 - (t' : ℝ) + ((2 : ℕ) : ℝ)) / 4 at h
      push_cast at h; linarith [le_one t, nonneg t, le_one t', nonneg t']
    · rfl
  · rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) t t' - h <;> have h := congrArg Subtype.val h
    · rfl
    · change ((t : ℝ) + ((3 : ℕ) : ℝ)) / 4 = (1 - (t' : ℝ) + ((1 : ℕ) : ℝ)) / 4 at h
      push_cast at h; linarith [le_one t, nonneg t, le_one t', nonneg t']
    · change (1 - (t : ℝ) + ((1 : ℕ) : ℝ)) / 4 = ((t' : ℝ) + ((3 : ℕ) : ℝ)) / 4 at h
      push_cast at h; linarith [le_one t, nonneg t, le_one t', nonneg t']
    · rfl
  · rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) t t' - h <;> have h := congrArg Subtype.val h
    · change (1 - (t : ℝ) + ((2 : ℕ) : ℝ)) / 4 = ((t' : ℝ) + ((3 : ℕ) : ℝ)) / 4 at h
      push_cast at h
      exact ⟨⟨(.inl (), false), rfl⟩, rfl,
        Subtype.ext (show (t : ℝ) = 0 by linarith [nonneg t, nonneg t']), rfl,
        Subtype.ext (show (t' : ℝ) = 0 by linarith [nonneg t, nonneg t'])⟩
    · change (1 - (t : ℝ) + ((2 : ℕ) : ℝ)) / 4 = (1 - (t' : ℝ) + ((1 : ℕ) : ℝ)) / 4 at h
      push_cast at h
      exact ⟨⟨(.inl (), true), rfl⟩, rfl,
        Subtype.ext (show (t : ℝ) = 1 by linarith [le_one t, nonneg t']), rfl,
        Subtype.ext (show (t' : ℝ) = 0 by linarith [le_one t, nonneg t'])⟩
    · change ((t : ℝ) + ((0 : ℕ) : ℝ)) / 4 = ((t' : ℝ) + ((3 : ℕ) : ℝ)) / 4 at h
      push_cast at h; exfalso; linarith [le_one t, nonneg t']
    · change ((t : ℝ) + ((0 : ℕ) : ℝ)) / 4 = (1 - (t' : ℝ) + ((1 : ℕ) : ℝ)) / 4 at h
      push_cast at h
      exact ⟨⟨(.inr (), true), rfl⟩, rfl,
        Subtype.ext (show (t : ℝ) = 1 by linarith [le_one t, le_one t']), rfl,
        Subtype.ext (show (t' : ℝ) = 1 by linarith [le_one t, le_one t'])⟩
  · rintro ⟨⟨⟨⟩ | ⟨⟩, _ | _⟩, h⟩
    · refine ⟨rfl, Subtype.ext ?_⟩
      show (1 - ((0 : I) : ℝ) + ((2 : ℕ) : ℝ)) / 4 = (((0 : I) : ℝ) + ((3 : ℕ) : ℝ)) / 4
      norm_num
    · refine ⟨rfl, Subtype.ext ?_⟩
      show (1 - ((1 : I) : ℝ) + ((2 : ℕ) : ℝ)) / 4 = (1 - ((0 : I) : ℝ) + ((1 : ℕ) : ℝ)) / 4
      norm_num
    · cases h
    · refine ⟨rfl, Subtype.ext ?_⟩
      show (((1 : I) : ℝ) + ((0 : ℕ) : ℝ)) / 4 = (1 - ((1 : I) : ℝ) + ((1 : ℕ) : ℝ)) / 4
      norm_num
  · rintro (⟨⟩ | ⟨⟩) (_ | _) h
    any_goals exact absurd rfl h
    exact ⟨false, Subtype.ext (show ((0 : ℝ) + ((0 : ℕ) : ℝ)) / 4 = 0 by norm_num), rfl⟩
  · rintro (⟨⟩ | ⟨⟩) (_ | _) h
    any_goals exact absurd rfl h
    exact ⟨true, Subtype.ext (show ((1 : ℝ) + ((3 : ℕ) : ℝ)) / 4 = 1 by norm_num), rfl⟩
  · rintro ⟨⟩ (_ | _)
    · exact Or.inl ⟨.inr (), false, by decide, rfl,
        Subtype.ext (show ((0 : ℝ) + ((0 : ℕ) : ℝ)) / 4 = 0 by norm_num)⟩
    · exact Or.inr ⟨.inl (), true, by decide, rfl,
        Subtype.ext (show ((1 : ℝ) + ((3 : ℕ) : ℝ)) / 4 = 1 by norm_num)⟩

/-- The circle `e ∘ e^L` turns once: its framing is homotopic relative to the seam to `n` turns
only for `n = 1`, so it is not the circle with constant framing. -/
theorem boundingCircle_winding_one (n : ℤ)
    (h : (boundingCircle.loopFrame ()).HomotopicRel (rotationPath n) {0, 1}) : n = 1 := by
  have e0 : firstColumn.comp (rotationPath n) 0 = Circle.exp (0 : ℝ) := by
    simp [firstColumn_rotationPath]
  have h0 : doubleClamp 0 = 0 := Subtype.ext (show min (2 * (0 : ℝ)) 1 = 0 by norm_num)
  have h1 : doubleClamp 1 = 1 := Subtype.ext (show min (2 * (1 : ℝ)) 1 = 1 by norm_num)
  have e0' : firstColumn.comp (boundingCircle.loopFrame ()) 0 = Circle.exp (0 : ℝ) := by
    show firstColumn (rotationPath 1 (doubleClamp 0)) = _
    simp [h0, firstColumn_rotationPath]
  have hn : (⟨fun s : I => 2 * π * n * s, by fun_prop⟩ : C(I, ℝ)) =
      Circle.isCoveringMap_exp.liftPath (firstColumn.comp (rotationPath n)) 0 e0 :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff' e0).2
      ⟨funext fun s => (firstColumn_rotationPath n s).symm, by simp⟩
  have hb : (⟨fun s : I => 2 * π * (1 : ℤ) * (doubleClamp s : ℝ), by fun_prop⟩ : C(I, ℝ)) =
      Circle.isCoveringMap_exp.liftPath (firstColumn.comp (boundingCircle.loopFrame ())) 0 e0' :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff' e0').2
      ⟨funext fun s => (firstColumn_rotationPath 1 (doubleClamp s)).symm, by simp [h0]⟩
  have := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel
    (h.comp_continuousMap firstColumn) 0 e0' e0
  rw [← hn, ← hb] at this
  simp [h1] at this
  exact_mod_cast this

end Bordism

/-! ### The discs of the two adjunctions -/

namespace Bordism

open OrthoFramedArcs Metric

/-- What the unit and the counit below are made of: frames `F` along the unit circle extend over the
unit disc, with the circle as outgoing (`ε = 1`) or incoming (`ε = -1`) boundary.  At the point
`(cos a, sin a)` the trivial summand of the circle is `ε` times the outward normal, and its
tangent is `(-sin a, cos a)`. -/
def BoundsFramedDisc (F : C(I, orthogonalGroup (Fin 2) ℝ)) (ε : ℝ) : Prop :=
  ∃ G : C(closedBall (0 : ℂ) 1, orthogonalGroup (Fin 2) ℝ),
    ∀ (s : I) (z : closedBall (0 : ℂ) 1), (z : ℂ) = Circle.exp (2 * π * s) →
      (F s : Matrix (Fin 2) (Fin 2) ℝ) = G z *
        !![ε * cos (2 * π * s), -sin (2 * π * s); ε * sin (2 * π * s), cos (2 * π * s)]

/-- The evaluation can be glued to each of its two adjoints, and the composite is always one
circle. -/
theorem exists_isGluing_adjoints :
    (∃ φ C, evaluationLeftAdjoint.IsGluing evaluation φ C) ∧
      (∃ φ C, evaluationRightAdjoint.IsGluing evaluation φ C) ∧
      (∀ φ C, evaluationLeftAdjoint.IsGluing evaluation φ C →
        IsEmpty C.arcs.ι ∧ ∃ j : C.loops, ∀ j', j' = j) ∧
      ∀ φ C, evaluationRightAdjoint.IsGluing evaluation φ C →
        IsEmpty C.arcs.ι ∧ ∃ j : C.loops, ∀ j', j' = j :=
  ⟨FramedCircle.exists_isGluing (-1), FramedCircle.exists_isGluing 1,
    fun _ _ h => ⟨(FramedCircle.exists_turn_of_isGluing (k := -1) h).1,
      (FramedCircle.exists_turn_of_isGluing (k := -1) h).2.imp fun _ hj => hj.1⟩,
    fun _ _ h => ⟨(FramedCircle.exists_turn_of_isGluing (k := 1) h).1,
      (FramedCircle.exists_turn_of_isGluing (k := 1) h).2.imp fun _ hj => hj.1⟩⟩

/-- The unit of `e^L ⊣ e`: the circle `e ∘ e^L` bounds a framed disc as outgoing boundary, a
2-morphism `1 ⟶ e ∘ e^L`, and none as incoming boundary. -/
theorem boundsFramedDisc_leftAdjoint_iff
    {φ : evaluationLeftAdjoint.targetPoints.Iso evaluation.sourcePoints}
    {C : OrthoFramedCurves (Fin 2)} (h : evaluationLeftAdjoint.IsGluing evaluation φ C)
    (j : C.loops) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    BoundsFramedDisc (C.loopFrame j) ε ↔ ε = 1 :=
  FramedCircle.exists_disc_leftAdjoint_iff h j hε

/-- The counit of `e ⊣ e^R`: the circle `e ∘ e^R` bounds a framed disc as incoming boundary, a
2-morphism `e ∘ e^R ⟶ 1`, and none as outgoing boundary. -/
theorem boundsFramedDisc_rightAdjoint_iff
    {φ : evaluationRightAdjoint.targetPoints.Iso evaluation.sourcePoints}
    {C : OrthoFramedCurves (Fin 2)} (h : evaluationRightAdjoint.IsGluing evaluation φ C)
    (j : C.loops) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    BoundsFramedDisc (C.loopFrame j) ε ↔ ε = -1 :=
  FramedCircle.exists_disc_rightAdjoint_iff h j hε

/-- No two of the adjoints `e`, `e^R`, `e^RR`, … and `e^L`, `e^LL`, … are isomorphic: the frames
turn once more with every further right adjoint and once less with every further left one. -/
theorem iterated_adjoints_not_iso (m n : ℕ) :
    (Nonempty ((rightAdjoint^[m] evaluation).Iso (rightAdjoint^[n] evaluation)) → m = n) ∧
      (Nonempty ((leftAdjoint^[m] evaluation).Iso (leftAdjoint^[n] evaluation)) → m = n) ∧
      (Nonempty ((rightAdjoint^[m] evaluation).Iso (leftAdjoint^[n] evaluation)) →
        m = 0 ∧ n = 0) := by
  refine ⟨fun ⟨φ⟩ => ?_, fun ⟨φ⟩ => ?_, fun ⟨φ⟩ => ?_⟩
  · have h := FramedCircle.mul_eq_mul_of_iso (k := 1) (l := 1) φ
    omega
  · have h := FramedCircle.mul_eq_mul_of_iso (k := -1) (l := -1) φ
    omega
  · have h := FramedCircle.mul_eq_mul_of_iso (k := 1) (l := -1) φ
    omega

end Bordism
