/-
Tests for flags, generic triples and the vertex and edge functions.
-/
import Canon.FockGoncharov.HigherTeichmuller.Flag
import Canon.Lemmas.FockGoncharov.FlagMinor
import Canon.Lemmas.FockGoncharov.FlagSymmetry
import Canon.Lemmas.FockGoncharov.Atlas.TripleNormalForm
import Mathlib.LinearAlgebra.Basis.Flag
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic

/-!
# Tests for flags and their coordinates
-/

namespace FockGoncharov.FlagSanity

open HigherTeichmuller Matrix
open scoped MatrixGroups

variable {K : Type*} [Field K] {m : ℕ}

/-- The first column of a matrix spans the line of its flag: classes with lines apart differ. -/
theorem mk_ne_of_column {g h : GL (Fin 2) K}
    (hd : (g : Matrix (Fin 2) (Fin 2) K) 0 0 * (h : Matrix (Fin 2) (Fin 2) K) 1 0 -
      (g : Matrix (Fin 2) (Fin 2) K) 1 0 * (h : Matrix (Fin 2) (Fin 2) K) 0 0 ≠ 0) :
    (g : Flag K 2) ≠ h := by
  intro e
  have hb := QuotientGroup.eq.1 e
  set b : GL (Fin 2) K := g⁻¹ * h
  have hgb : h = g * b := by simp [b]
  refine hd ?_
  have h10 : (b : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := hb (by decide : id (0 : Fin 2) < id 1)
  rw [hgb]
  simp [Matrix.mul_apply, Fin.sum_univ_two, h10]
  ring

/-- The group moves any flag to any other: the flags form one orbit, as complete flags do. -/
theorem exists_smul_eq (F F' : Flag K m) : ∃ A : PGL(m, K), A • F = F' := by
  induction F using QuotientGroup.induction_on with
  | H g =>
    induction F' using QuotientGroup.induction_on with
    | H h =>
      exact ⟨ProjGenLinGroup.mk (h * g⁻¹), show ((h * g⁻¹ * g : GL (Fin m) K) : Flag K m) = _ by
        rw [inv_mul_cancel_right]⟩

/-- The stabiliser of the standard flag is the upper triangular group. -/
theorem smul_standard_iff (A : GL (Fin m) K) :
    (ProjGenLinGroup.mk A • ((1 : GL (Fin m) K) : Flag K m) = (1 : GL (Fin m) K)) ↔
      (A : Matrix (Fin m) (Fin m) K).BlockTriangular id := by
  show ((A * 1 : GL (Fin m) K) : Flag K m) = _ ↔ _
  rw [eq_comm, QuotientGroup.eq, inv_one, one_mul, mul_one]
  rfl

/-- The flags of the plane are its lines: two classes agree exactly when their first columns
are proportional. -/
theorem flag_two_eq_iff (g h : GL (Fin 2) K) :
    (g : Flag K 2) = h ↔ (g : Matrix (Fin 2) (Fin 2) K) 0 0 * (h : Matrix (Fin 2) (Fin 2) K) 1 0 =
      (g : Matrix (Fin 2) (Fin 2) K) 1 0 * (h : Matrix (Fin 2) (Fin 2) K) 0 0 := by
  refine ⟨fun e => by_contra fun hd => mk_ne_of_column (sub_ne_zero.2 hd) e, fun e => ?_⟩
  refine QuotientGroup.eq.2 fun i j hij => ?_
  obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 0 := by revert i j; decide
  rw [Units.val_mul, Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (det (g : Matrix (Fin 2) (Fin 2) K))⁻¹ * e

/-- Upper triangular changes of basis keep the flag. -/
theorem mk_mul_borel (g b : GL (Fin m) K) (hb : b ∈ borelUpper m K) :
    ((g * b : GL (Fin m) K) : Flag K m) = g :=
  (QuotientGroup.eq.2 (by simpa using hb)).symm

/-- The plane over the field with two elements has three complete flags, one for each line. -/
theorem card_flag_two_two : Nat.card (Flag (ZMod 2) 2) = 3 := by
  have hU : !![(1 : ZMod 2), 1; 0, 1].det ≠ 0 := by decide
  have hB : Nat.card (borelUpper 2 (ZMod 2)) = 2 := by
    refine (Nat.card_eq_two_iff' 1).2 ⟨⟨GeneralLinearGroup.mkOfDetNeZero _ hU, fun i j hij => ?_⟩,
      fun e => ?_, fun ⟨b, hb⟩ hne => ?_⟩
    · obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 0 := by revert i j; decide
      rfl
    · have := congrArg (fun x : borelUpper 2 (ZMod 2) =>
        ((x : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1) e
      simp [GeneralLinearGroup.mkOfDetNeZero] at this
    · refine Subtype.ext (Units.ext ?_)
      have key : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), M 1 0 = 0 → M.det ≠ 0 → M ≠ 1 →
          M = !![1, 1; 0, 1] := by decide
      exact key _ (hb (by decide : id (0 : Fin 2) < id 1))
        ((Matrix.isUnit_iff_isUnit_det _).1 b.isUnit).ne_zero
        fun e => hne (Subtype.ext (Units.ext e))
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (borelUpper 2 (ZMod 2))
  rw [hB, Matrix.card_GL_field] at h
  simp [Fin.prod_univ_two] at h
  show Nat.card (GL (Fin 2) (ZMod 2) ⧸ borelUpper 2 (ZMod 2)) = 3
  omega

/-- The basis formed by the columns of an invertible matrix. -/
noncomputable def columnBasis (g : GL (Fin m) K) : Module.Basis (Fin m) K (Fin m → K) :=
  (Pi.basisFun K (Fin m)).map (LinearMap.GeneralLinearGroup.toLinearEquiv
    (Matrix.GeneralLinearGroup.toLin g))

theorem columnBasis_apply (g : GL (Fin m) K) (i j : Fin m) :
    columnBasis g i j = (g : Matrix (Fin m) (Fin m) K) j i := by
  simp [columnBasis]

/-- Two classes agree exactly when the leading columns span the same subspaces. -/
theorem mk_eq_mk_iff_flag (g h : GL (Fin m) K) :
    (g : Flag K m) = h ↔ (columnBasis g).flag = (columnBasis h).flag := by
  have key (g h : GL (Fin m) K) : (g : Flag K m) = h ↔
      (columnBasis h).flag ≤ (columnBasis g).flag := by
    have repr (i j : Fin m) : (columnBasis g).repr (columnBasis h j) i =
        ((g⁻¹ * h : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i j := by
      rw [show columnBasis h j = fun i => (h : Matrix (Fin m) (Fin m) K) i j from
        funext (columnBasis_apply h j)]
      rfl
    rw [QuotientGroup.eq]
    refine ⟨fun hb k => (columnBasis h).flag_le_iff.2 fun i hi => ?_, fun hle i j hij => ?_⟩
    · rw [Module.Basis.flag, Module.Basis.mem_span_image]
      intro l hl
      by_contra hk
      refine (Finsupp.mem_support_iff.1 hl) ((repr l i).trans (hb ?_))
      exact Fin.castSucc_lt_castSucc_iff.1 (hi.trans_le (not_lt.1 hk))
    · rw [← repr]
      exact (columnBasis g).flag_le_ker_coord (Fin.succ_le_castSucc_iff.2 hij)
        (hle j.succ ((columnBasis h).self_mem_flag (Fin.castSucc_lt_succ)))
  exact ⟨fun e => le_antisymm ((key _ _).1 e.symm) ((key _ _).1 e), fun e => (key _ _).2 e.ge⟩

/-- A maximal chain of subspaces has a member of each dimension. -/
theorem exists_mem_finrank (F : _root_.Flag (Submodule K (Fin m → K))) {a : ℕ} (ha : a ≤ m) :
    ∃ W ∈ F, Module.finrank K W = a := by
  induction a with
  | zero => exact ⟨⊥, F.bot_mem, finrank_bot K _⟩
  | succ a ih =>
    obtain ⟨W, hW, rfl⟩ := ih (by lia)
    have hlt : W < ⊤ := lt_top_iff_ne_top.2 fun h => by
      rw [h, finrank_top, Module.finrank_fin_fun] at ha; lia
    obtain ⟨U, ⟨hU, hWU⟩, hmin⟩ := wellFounded_lt.has_min {U | U ∈ F ∧ W < U} ⟨⊤, F.top_mem, hlt⟩
    obtain ⟨v, hvU, hvW⟩ := SetLike.exists_of_lt hWU
    refine ⟨W ⊔ K ∙ v, _root_.Flag.mem_iff_forall_le_or_ge.2 fun T hT => ?_,
      Submodule.finrank_sup_span_singleton hvW⟩
    by_cases h : T ≤ W
    · exact .inr (h.trans le_sup_left)
    · have hWT : W < T := ((F.le_or_le hT hW).resolve_left h).lt_of_not_ge h
      refine .inl ((sup_le hWU.le ((Submodule.span_singleton_le_iff_mem _ _).2 hvU)).trans ?_)
      exact (F.le_or_le hU hT).elim id fun hTU =>
        hTU.eq_or_lt.elim Eq.ge fun hlt => absurd hlt (hmin T ⟨hT, hWT⟩)

/-- Every maximal chain of subspaces comes from the columns of an invertible matrix. -/
theorem exists_toFlag_eq (F : _root_.Flag (Submodule K (Fin m → K))) :
    ∃ g : GL (Fin m) K, (columnBasis g).toFlag = F := by
  choose! W hW hdim using fun a (ha : a ≤ m) => exists_mem_finrank F ha
  have hlt (i : Fin m) : W i < W (i + 1) := by
    have hne : ¬ W (i + 1) ≤ W i := fun h => by
      have := Submodule.finrank_mono h
      rw [hdim _ i.2.le, hdim _ i.2] at this
      lia
    exact ((F.le_or_le (hW _ i.2.le) (hW _ i.2)).resolve_right hne).lt_of_not_ge hne
  choose v hv hv' using fun i => SetLike.exists_of_lt (hlt i)
  have hspan (k : Fin (m + 1)) : Submodule.span K (v '' {i | i.castSucc < k}) = W k := by
    induction k using Fin.induction with
    | zero => simpa using (Submodule.finrank_eq_zero.1 (hdim 0 m.zero_le)).symm
    | succ k ih =>
      have hset : {i : Fin m | i.castSucc < k.succ} = insert k {i | i.castSucc < k.castSucc} := by
        ext i
        simp [Fin.castSucc_lt_succ_iff, le_iff_eq_or_lt]
      rw [hset, Set.image_insert_eq, Submodule.span_insert, ih, sup_comm]
      refine Submodule.eq_of_le_of_finrank_eq
        (sup_le (hlt k).le ((Submodule.span_singleton_le_iff_mem _ _).2 (hv k))) ?_
      exact (Submodule.finrank_sup_span_singleton (hv' k)).trans
        ((congrArg (· + 1) (hdim _ k.2.le)).trans (hdim _ k.2).symm)
  have htop : ⊤ ≤ Submodule.span K (Set.range v) := by
    have h := hspan (Fin.last m)
    rw [Submodule.eq_top_of_finrank_eq (S := W (Fin.last m))
      (by simp [hdim m le_rfl])] at h
    exact h.ge.trans (Submodule.span_mono (Set.image_subset_range _ _))
  let b := basisOfTopLeSpanOfCardEqFinrank v htop (by simp)
  let := (Pi.basisFun K (Fin m)).invertibleToMatrix b
  refine ⟨unitOfInvertible ((Pi.basisFun K (Fin m)).toMatrix b), ?_⟩
  have hb : columnBasis (unitOfInvertible ((Pi.basisFun K (Fin m)).toMatrix b)) = b := by
    ext i j
    rw [columnBasis_apply]
    rfl
  rw [hb]
  refine SetLike.coe_injective (b.isMaxChain_range_flag.2 F.chain_le ?_)
  rintro _ ⟨k, rfl⟩
  have : b.flag k = W k := by
    rw [← hspan, Module.Basis.flag, coe_basisOfTopLeSpanOfCardEqFinrank]
  exact this ▸ hW _ k.is_le

/-- **The flags are the maximal chains of subspaces.** The class of `g` corresponds to the chain
spanned successively by its columns, and each maximal chain comes from exactly one class. -/
theorem exists_equiv_maximalChain :
    ∃ e : Flag K m ≃ _root_.Flag (Submodule K (Fin m → K)),
      ∀ g : GL (Fin m) K, e g = (columnBasis g).toFlag := by
  have h (g h : GL (Fin m) K) :
      (g : Flag K m) = h ↔ (columnBasis g).toFlag = (columnBasis h).toFlag := by
    rw [mk_eq_mk_iff_flag, ← (columnBasis g).flag_strictMono.range_inj
      (columnBasis h).flag_strictMono]
    exact SetLike.coe_set_eq (p := (columnBasis g).toFlag) (q := (columnBasis h).toFlag)
  refine ⟨Equiv.ofBijective (Quotient.lift (fun g => (columnBasis g).toFlag) fun g g' hg =>
    (h _ _).1 (Quotient.sound hg)) ⟨?_, fun F => ?_⟩, fun g => rfl⟩
  · rintro ⟨g⟩ ⟨g'⟩ e
    exact (h _ _).2 e
  · obtain ⟨g, hg⟩ := exists_toFlag_eq F
    exact ⟨g, hg⟩

/-- A class of `PGL_m` moves a flag by any of its matrices. -/
theorem mk_smul_mk (A g : GL (Fin m) K) :
    ProjGenLinGroup.mk A • (g : Flag K m) = ((A * g : GL (Fin m) K) : Flag K m) :=
  rfl

/-- A matrix fixes a flag exactly when it sends each vector of the flag's frame into the span of
the vectors up to it: the stabiliser of a flag is that of the leading spans of a frame. -/
theorem smul_eq_self_iff (A : GL (Fin m) K) (F : Flag K m) :
    ProjGenLinGroup.mk A • F = F ↔
      ∀ i, (A : Matrix (Fin m) (Fin m) K) *ᵥ flagFrame F i ∈
        Submodule.span K (flagFrame F '' Set.Iic i) := by
  obtain ⟨g, hg, hF⟩ : ∃ g : GL (Fin m) K, (g : Flag K m) = F ∧ flagFrame F = columnBasis g :=
    ⟨Quotient.out F, Quotient.out_eq F, funext fun i => funext fun j => by
      rw [columnBasis_apply]; rfl⟩
  have repr (i j : Fin m) : (columnBasis g).repr
      ((A : Matrix (Fin m) (Fin m) K) *ᵥ columnBasis g j) i =
        ((g⁻¹ * (A * g) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i j := by
    rw [show (A : Matrix (Fin m) (Fin m) K) *ᵥ columnBasis g j =
        fun i => ((A * g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i j from
      funext fun i => by simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, columnBasis_apply]]
    rfl
  rw [hF, ← hg, mk_smul_mk, eq_comm, QuotientGroup.eq]
  refine ⟨fun h i => ?_, fun h i j hij => ?_⟩
  · rw [Module.Basis.mem_span_image]
    intro l hl
    by_contra hi
    exact Finsupp.mem_support_iff.1 hl ((repr l i).trans (h (not_le.1 hi)))
  · rw [← repr]
    by_contra hne
    exact (not_le.2 hij) ((Module.Basis.mem_span_image _).1 (h j) (Finsupp.mem_support_iff.2 hne))

/-- Genericity is invariant under the group. -/
theorem isGenericTriple_smul (A : GL (Fin m) K) (g : Fin 3 → GL (Fin m) K) :
    IsGenericTriple (fun i => ProjGenLinGroup.mk A • (g i : Flag K m)) ↔
      IsGenericTriple fun i => (g i : Flag K m) := by
  simp only [mk_smul_mk, isGenericTriple_mk_iff, wedgeMinor_mul_left, mul_ne_zero_iff]
  exact forall₂_congr fun a _ =>
    and_iff_right ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero

/-- The vertex function is invariant under the group. -/
theorem vertexCoordinate_smul (A : GL (Fin m) K) (g : Fin 3 → GL (Fin m) K) (a : Fin 3 → ℕ) :
    vertexCoordinate (fun i => ProjGenLinGroup.mk A • (g i : Flag K m)) a =
      vertexCoordinate (fun i => (g i : Flag K m)) a := by
  simp only [mk_smul_mk, vertexCoordinate_mk, vertexXRatio, wedgeMinor_mul_left]
  have := ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero
  field_simp

/-- The edge function is invariant under the group. -/
theorem edgeCoordinate_smul (A : GL (Fin m) K) (g : Fin 4 → GL (Fin m) K) (a : ℕ) :
    edgeCoordinate (fun i => ProjGenLinGroup.mk A • (g i : Flag K m)) a =
      edgeCoordinate (fun i => (g i : Flag K m)) a := by
  simp only [mk_smul_mk, edgeCoordinate_mk, edgeXRatio, wedgeMinor_mul_left]
  have := ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero
  field_simp

/-- An invertible `2 × 2` matrix with first column `(p, q)`. -/
noncomputable def line (p q r s : ℚ) (h : p * s - r * q ≠ 0) : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![p, r; q, s] (by rwa [det_fin_two_of])

/-- The edge function of the lines `∞, -1, 0, x` is `r⁺(T, X, Y, Z) = 1 / x`, the cross-ratio
`r⁺(∞, -1, 0, x) = x` read from the neighbouring vertex. -/
theorem edgeCoordinate_lines (x : ℚ) :
    edgeCoordinate (fun i => ((![line 1 0 0 1 (by norm_num), line (-1) 1 0 1 (by norm_num),
        line 0 1 1 0 (by norm_num), line x 1 1 0 (by norm_num)] i : GL (Fin 2) ℚ) : Flag ℚ 2)) 1 =
      x⁻¹ := by
  rw [edgeCoordinate_two]
  simp [line, GeneralLinearGroup.mkOfDetNeZero]

/-- An invertible `3 × 3` matrix from its columns. -/
noncomputable def cols (u v w : Fin 3 → ℚ) (h : Matrix.det (Matrix.of ![u, v, w])ᵀ ≠ 0) :
    GL (Fin 3) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![u, v, w])ᵀ h

/-- The standard triple of flags of the plane with triple ratio `t`. -/
noncomputable def tripleOf (t : ℚ) : Fin 3 → GL (Fin 3) ℚ :=
  ![cols ![0, 1, 1] ![0, 0, 1] ![1, 0, 0] (by simp [Matrix.det_fin_three]),
    cols ![1, 0, 1] ![0, 0, 1] ![0, 1, 0] (by simp [Matrix.det_fin_three]),
    cols ![1, t, 0] ![0, 1, 0] ![0, 0, 1] (by simp [Matrix.det_fin_three])]

/-- For `m = 3` the vertex function is the triple ratio: `t` on the standard triple. -/
theorem vertexCoordinate_tripleOf (t : ℚ) :
    vertexCoordinate (fun i => (tripleOf t i : Flag ℚ 3)) ![1, 1, 1] = t := by
  rw [vertexCoordinate_mk]
  have e : ∀ (a : Fin 3 → ℕ) (h : ∑ i, a i = 3) (u : Fin 3 → Fin 3 → ℚ),
      (∀ j c, (fun j : Fin 3 =>
        let p := finSigmaFinEquiv.symm (Fin.cast h.symm j)
        (tripleOf t p.1 : Matrix (Fin 3) (Fin 3) ℚ)ᵀ (Fin.castLE
          ((Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) (Finset.mem_univ p.1)).trans h.le)
          p.2)) j c = u j c) →
        wedgeMinor (colFrames (tripleOf t)) a = (Matrix.of u).det := fun a h u hu => by
    rw [wedgeMinor, dif_pos h]
    exact congrArg Matrix.det (Matrix.ext hu)
  have e0 := e ![0, 2, 1] (by decide)
    ![(tripleOf t 1 : Matrix (Fin 3) (Fin 3) ℚ)ᵀ 0,
      (tripleOf t 1 : Matrix (Fin 3) (Fin 3) ℚ)ᵀ 1,
      (tripleOf t 2 : Matrix (Fin 3) (Fin 3) ℚ)ᵀ 0]
    (fun j c => by fin_cases j <;> rfl)
  have e1 := e ![1, 0, 2] (by decide)
    ![(tripleOf t 0 : Matrix (Fin 3) (Fin 3) ℚ)ᵀ 0,
      (tripleOf t 2 : Matrix (Fin 3) (Fin 3) ℚ)ᵀ 0,
      (tripleOf t 2 : Matrix (Fin 3) (Fin 3) ℚ)ᵀ 1]
    (fun j c => by fin_cases j <;> rfl)
  have e2 := e ![2, 1, 0] (by decide)
    ![(tripleOf t 0 : Matrix (Fin 3) (Fin 3) ℚ)ᵀ 0,
      (tripleOf t 0 : Matrix (Fin 3) (Fin 3) ℚ)ᵀ 1,
      (tripleOf t 1 : Matrix (Fin 3) (Fin 3) ℚ)ᵀ 0]
    (fun j c => by fin_cases j <;> rfl)
  have e3 := e ![2, 0, 1] (by decide)
    ![(tripleOf t 0 : Matrix (Fin 3) (Fin 3) ℚ)ᵀ 0,
      (tripleOf t 0 : Matrix (Fin 3) (Fin 3) ℚ)ᵀ 1,
      (tripleOf t 2 : Matrix (Fin 3) (Fin 3) ℚ)ᵀ 0]
    (fun j c => by fin_cases j <;> rfl)
  have e4 := e ![1, 2, 0] (by decide)
    ![(tripleOf t 0 : Matrix (Fin 3) (Fin 3) ℚ)ᵀ 0,
      (tripleOf t 1 : Matrix (Fin 3) (Fin 3) ℚ)ᵀ 0,
      (tripleOf t 1 : Matrix (Fin 3) (Fin 3) ℚ)ᵀ 1]
    (fun j c => by fin_cases j <;> rfl)
  have e5 := e ![0, 1, 2] (by decide)
    ![(tripleOf t 1 : Matrix (Fin 3) (Fin 3) ℚ)ᵀ 0,
      (tripleOf t 2 : Matrix (Fin 3) (Fin 3) ℚ)ᵀ 0,
      (tripleOf t 2 : Matrix (Fin 3) (Fin 3) ℚ)ᵀ 1]
    (fun j c => by fin_cases j <;> rfl)
  have r0 : (![1, 1, 1] : Fin 3 → ℕ) - Pi.single 0 1 + Pi.single 1 1 = ![0, 2, 1] := by decide
  have r1 : (![1, 1, 1] : Fin 3 → ℕ) - Pi.single 1 1 + Pi.single 2 1 = ![1, 0, 2] := by decide
  have r2 : (![1, 1, 1] : Fin 3 → ℕ) - Pi.single 2 1 + Pi.single 0 1 = ![2, 1, 0] := by decide
  have r3 : (![1, 1, 1] : Fin 3 → ℕ) + Pi.single 0 1 - Pi.single 1 1 = ![2, 0, 1] := by decide
  have r4 : (![1, 1, 1] : Fin 3 → ℕ) + Pi.single 1 1 - Pi.single 2 1 = ![1, 2, 0] := by decide
  have r5 : (![1, 1, 1] : Fin 3 → ℕ) + Pi.single 2 1 - Pi.single 0 1 = ![0, 1, 2] := by decide
  simp only [vertexXRatio, r0, r1, r2, r3, r4, r5, e0, e1, e2, e3, e4, e5]
  simp [Matrix.det_fin_three, tripleOf, cols, GeneralLinearGroup.mkOfDetNeZero]

/-- A triple with two equal flags is not generic. -/
theorem not_isGenericTriple_of_eq (g : Fin 3 → GL (Fin 2) K) (h : g 0 = g 1) :
    ¬ IsGenericTriple fun i => (g i : Flag K 2) := by
  rw [isGenericTriple_mk_iff]
  intro hg
  refine hg ![1, 1, 0] (by simp [Fin.sum_univ_three]) ?_
  rw [wedgeMinor, dif_pos (by simp [Fin.sum_univ_three]), det_fin_two]
  show (g 0 : Matrix (Fin 2) (Fin 2) K) 0 0 * (g 1 : Matrix (Fin 2) (Fin 2) K) 1 0 -
    (g 0 : Matrix (Fin 2) (Fin 2) K) 1 0 * (g 1 : Matrix (Fin 2) (Fin 2) K) 0 0 = 0
  rw [h]
  ring

/-- Three different lines of the plane are generic. -/
theorem isGenericTriple_lines :
    IsGenericTriple fun i => ((![line 1 0 0 1 (by norm_num), line 0 1 1 0 (by norm_num),
      line 1 1 0 1 (by norm_num)] i : GL (Fin 2) ℚ) : Flag ℚ 2) := by
  rw [isGenericTriple_mk_iff]
  intro a ha
  rw [Fin.sum_univ_three] at ha
  have : a = ![2, 0, 0] ∨ a = ![0, 2, 0] ∨ a = ![0, 0, 2] ∨ a = ![1, 1, 0] ∨ a = ![1, 0, 1] ∨
      a = ![0, 1, 1] := by
    simp only [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_zero_pi, IsEmpty.forall_iff]
    simp
    omega
  let g : Fin 3 → GL (Fin 2) ℚ :=
    ![line 1 0 0 1 (by norm_num), line 0 1 1 0 (by norm_num), line 1 1 0 1 (by norm_num)]
  have e : ∀ (u : Fin 2 → Fin 2 → ℚ) (h : ∑ i, a i = 2),
      (∀ j c, (fun j : Fin 2 =>
        let p := finSigmaFinEquiv.symm (Fin.cast h.symm j)
        (g p.1 : Matrix (Fin 2) (Fin 2) ℚ)ᵀ (Fin.castLE
          ((Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) (Finset.mem_univ p.1)).trans h.le)
          p.2)) j c = u j c) →
        (Matrix.of u).det ≠ 0 → wedgeMinor (colFrames g) a ≠ 0 := fun u h hu hd => by
    rw [wedgeMinor, dif_pos h]
    exact (congrArg Matrix.det (Matrix.ext hu)).trans_ne hd
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact e ![(g 0 : Matrix (Fin 2) (Fin 2) ℚ)ᵀ 0, (g 0 : Matrix (Fin 2) (Fin 2) ℚ)ᵀ 1] (by decide)
      (fun j c => by fin_cases j <;> rfl) (by simp [g, line, GeneralLinearGroup.mkOfDetNeZero, det_fin_two])
  · exact e ![(g 1 : Matrix (Fin 2) (Fin 2) ℚ)ᵀ 0, (g 1 : Matrix (Fin 2) (Fin 2) ℚ)ᵀ 1] (by decide)
      (fun j c => by fin_cases j <;> rfl) (by simp [g, line, GeneralLinearGroup.mkOfDetNeZero, det_fin_two])
  · exact e ![(g 2 : Matrix (Fin 2) (Fin 2) ℚ)ᵀ 0, (g 2 : Matrix (Fin 2) (Fin 2) ℚ)ᵀ 1] (by decide)
      (fun j c => by fin_cases j <;> rfl) (by simp [g, line, GeneralLinearGroup.mkOfDetNeZero, det_fin_two])
  · exact e ![(g 0 : Matrix (Fin 2) (Fin 2) ℚ)ᵀ 0, (g 1 : Matrix (Fin 2) (Fin 2) ℚ)ᵀ 0] (by decide)
      (fun j c => by fin_cases j <;> rfl) (by simp [g, line, GeneralLinearGroup.mkOfDetNeZero, det_fin_two])
  · exact e ![(g 0 : Matrix (Fin 2) (Fin 2) ℚ)ᵀ 0, (g 2 : Matrix (Fin 2) (Fin 2) ℚ)ᵀ 0] (by decide)
      (fun j c => by fin_cases j <;> rfl) (by simp [g, line, GeneralLinearGroup.mkOfDetNeZero, det_fin_two])
  · exact e ![(g 1 : Matrix (Fin 2) (Fin 2) ℚ)ᵀ 0, (g 2 : Matrix (Fin 2) (Fin 2) ℚ)ᵀ 0] (by decide)
      (fun j c => by fin_cases j <;> rfl) (by simp [g, line, GeneralLinearGroup.mkOfDetNeZero, det_fin_two])

/-- Four flags of the plane at the corners of two triangles, with edge functions `2` and `3`. -/
noncomputable def quad : Fin 4 → GL (Fin 3) ℚ :=
  ![cols ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] (by simp [Matrix.det_fin_three]),
    cols ![1, -1, 1] ![0, 1, 0] ![0, 0, 1] (by simp [Matrix.det_fin_three]),
    cols ![0, 0, 1] ![0, 1, 0] ![1, 0, 0] (by simp [Matrix.det_fin_three]),
    cols ![1, 2, 6] ![0, 1, 0] ![0, 0, 1] (by simp [Matrix.det_fin_three])]

/-- A minor for `m = 3` is the determinant of the vectors it picks. -/
theorem wedgeMinor_three {k : ℕ} (g : Fin k → GL (Fin 3) ℚ) (a : Fin k → ℕ) (h : ∑ i, a i = 3)
    (u : Fin 3 → Fin 3 → ℚ)
    (hu : ∀ j c, (fun j : Fin 3 =>
      let p := finSigmaFinEquiv.symm (Fin.cast h.symm j)
      (g p.1 : Matrix (Fin 3) (Fin 3) ℚ)ᵀ (Fin.castLE
        ((Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) (Finset.mem_univ p.1)).trans h.le)
        p.2)) j c = u j c) :
    wedgeMinor (colFrames g) a = (Matrix.of u).det := by
  rw [wedgeMinor, dif_pos h]
  exact congrArg Matrix.det (Matrix.ext hu)

/-- For `m = 3` the two edge functions differ: `X_{1,2} = 2` and `X_{2,1} = 3` on `quad`. -/
theorem edgeCoordinate_quad :
    edgeCoordinate (fun i => (quad i : Flag ℚ 3)) 1 = 2 ∧
      edgeCoordinate (fun i => (quad i : Flag ℚ 3)) 2 = 3 := by
  let v : Fin 4 → Fin 3 → Fin 3 → ℚ := fun i => (quad i : Matrix (Fin 3) (Fin 3) ℚ)ᵀ
  have e1 := wedgeMinor_three quad ![1, 0, 1, 1] (by decide) ![v 0 0, v 2 0, v 3 0]
    (fun j c => by fin_cases j <;> rfl)
  have e2 := wedgeMinor_three quad ![0, 1, 2, 0] (by decide) ![v 1 0, v 2 0, v 2 1]
    (fun j c => by fin_cases j <;> rfl)
  have e3 := wedgeMinor_three quad ![0, 0, 2, 1] (by decide) ![v 2 0, v 2 1, v 3 0]
    (fun j c => by fin_cases j <;> rfl)
  have e4 := wedgeMinor_three quad ![1, 1, 1, 0] (by decide) ![v 0 0, v 1 0, v 2 0]
    (fun j c => by fin_cases j <;> rfl)
  have e5 := wedgeMinor_three quad ![2, 0, 0, 1] (by decide) ![v 0 0, v 0 1, v 3 0]
    (fun j c => by fin_cases j <;> rfl)
  have e6 := wedgeMinor_three quad ![2, 1, 0, 0] (by decide) ![v 0 0, v 0 1, v 1 0]
    (fun j c => by fin_cases j <;> rfl)
  rw [edgeCoordinate_mk, edgeCoordinate_mk]
  simp only [edgeXRatio, show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl,
    show 1 - 1 = 0 from rfl, e1, e2, e3, e4, e5, e6]
  constructor <;>
    simp [v, Matrix.det_fin_three, quad, cols, GeneralLinearGroup.mkOfDetNeZero] <;> norm_num

/-- Three flags that are pairwise opposite need not be generic: with triple ratio `-1` the three
lines lie in one plane. -/
theorem not_isGenericTriple_collinear :
    ¬ IsGenericTriple fun i => (tripleOf (-1) i : Flag ℚ 3) := by
  rw [isGenericTriple_mk_iff]
  intro h
  refine h ![1, 1, 1] (by decide) ?_
  rw [wedgeMinor_three (tripleOf (-1)) ![1, 1, 1] (by decide)
    ![(tripleOf (-1) 0 : Matrix (Fin 3) (Fin 3) ℚ)ᵀ 0,
      (tripleOf (-1) 1 : Matrix (Fin 3) (Fin 3) ℚ)ᵀ 0,
      (tripleOf (-1) 2 : Matrix (Fin 3) (Fin 3) ℚ)ᵀ 0]
    (fun j c => by fin_cases j <;> rfl)]
  simp [Matrix.det_fin_three, tripleOf, cols, GeneralLinearGroup.mkOfDetNeZero]

/-- An invertible `4 × 4` matrix from its entries. -/
noncomputable def square (A : Matrix (Fin 4) (Fin 4) ℚ) (h : A.det ≠ 0) : GL (Fin 4) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero A h

/-- Three flags of `ℚ⁴`: the standard flag, the opposite one, and a third. -/
noncomputable def tripleFour : Fin 3 → GL (Fin 4) ℚ :=
  ![square !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
      (by decide +kernel),
    square !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]
      (by decide +kernel),
    square !![1, 0, 1, 0; 1, 1, 0, 1; 2, 1, 0, 0; 3, 5, 0, 0]
      (by decide +kernel)]

/-- A value at an unsymmetric index for `m = 4`: `X_{2,1,1}` of `tripleFour` is `-7 / 3`, so the
index `a` goes with the first flag, `b` with the second and `c` with the third. -/
theorem vertexCoordinate_tripleFour :
    vertexCoordinate (fun i => (tripleFour i : Flag ℚ 4)) ![2, 1, 1] = -7 / 3 := by
  rw [vertexCoordinate_eq_frameVertexRatio _ _ (by decide) (by decide)]
  decide +kernel

/-- Shifting the flags and the indices together keeps the vertex function. -/
theorem vertexCoordinate_rotate (F : Fin 3 → Flag K m) (a : Fin 3 → ℕ) :
    vertexCoordinate (fun p => F (p + 1)) (fun p => a (p + 1)) = vertexCoordinate F a :=
  vertexCoordinate_cyclic F a

/-- The twisted cyclic shift: read from the other end of the edge, `X_{b,a}(Z, T, X, Y)` is
`X_{a,b}(X, Y, Z, T)`. -/
theorem edgeCoordinate_otherEnd (F : Fin 4 → Flag K m) {a : ℕ} (ha : 0 < a) (ham : a < m) :
    edgeCoordinate ![F 2, F 3, F 0, F 1] (m - a) = edgeCoordinate F a :=
  edgeCoordinate_shift F ha ham

/-- The vertex functions identify the configurations of generic triples of flags with the torus:
two generic triples differ by an element of `PGL_m` exactly when their functions agree, and all
non-zero values occur.  For `m = 3` it is the triple ratio of three flags of the plane. -/
theorem configurations_iff :
    (∀ G G' : Fin 3 → Flag K m, IsGenericTriple G → IsGenericTriple G' →
      ((∃ B : PGL(m, K), ∀ i, B • G i = G' i) ↔
        ∀ a : TripleIndex m, vertexCoordinate G a.1 = vertexCoordinate G' a.1)) ∧
    ∀ r : TripleIndex m → K, (∀ a, r a ≠ 0) →
      ∃ G : Fin 3 → Flag K m, IsGenericTriple G ∧ ∀ a, vertexCoordinate G a.1 = r a := by
  refine ⟨fun G G' hG hG' => ⟨fun ⟨B, hB⟩ a => ?_, exists_smul_eq_of_vertexCoordinate_eq hG hG'⟩,
    exists_vertexCoordinate_eq⟩
  obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective B
  choose g hg using fun i => QuotientGroup.mk_surjective (G i)
  obtain rfl : G = fun i => (g i : Flag K m) := funext fun i => (hg i).symm
  obtain rfl : G' = fun i => ProjGenLinGroup.mk A • (g i : Flag K m) :=
    funext fun i => (hB i).symm
  exact (vertexCoordinate_smul A g a.1).symm

/-- The two functions do not depend on the affine flags that dominate the flags: changes of
frames by upper triangular matrices leave them. -/
theorem coordinates_independent (g b : Fin 4 → GL (Fin m) K) (hb : ∀ i, b i ∈ borelUpper m K)
    (a : ℕ) (h b' : Fin 3 → GL (Fin m) K) (hb' : ∀ i, b' i ∈ borelUpper m K) (w : Fin 3 → ℕ) :
    edgeXRatio (colFrames fun i => g i * b i) a (m - a) = edgeXRatio (colFrames g) a (m - a) ∧
      vertexXRatio (colFrames fun i => h i * b' i) w = vertexXRatio (colFrames h) w := by
  rw [← edgeCoordinate_mk, ← edgeCoordinate_mk, ← vertexCoordinate_mk, ← vertexCoordinate_mk]
  simp only [mk_mul_borel _ _ (hb _), mk_mul_borel _ _ (hb' _), and_self]

/-- The determinant of three vectors of the space of dimension three. -/
def det3 (u v w : Fin 3 → K) : K :=
  (Matrix.of ![u, v, w]).det

/-- A minor for `m = 3` of three frames is the determinant of the vectors it picks. -/
theorem minor_three (g : Fin 3 → GL (Fin 3) K) (a : Fin 3 → ℕ) (h : ∑ i, a i = 3)
    (u : Fin 3 → Fin 3 → K)
    (hu : ∀ j c, (fun j : Fin 3 =>
      let p := finSigmaFinEquiv.symm (Fin.cast h.symm j)
      (g p.1 : Matrix (Fin 3) (Fin 3) K)ᵀ (Fin.castLE
        ((Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) (Finset.mem_univ p.1)).trans h.le)
        p.2)) j c = u j c) :
    wedgeMinor (colFrames g) a = det3 (u 0) (u 1) (u 2) := by
  rw [wedgeMinor, dif_pos h, det3]
  exact congrArg Matrix.det (Matrix.ext fun j c => (hu j c).trans (by fin_cases j <;> rfl))

/-- The vectors of a frame. -/
def vec (g : Fin 3 → GL (Fin 3) K) (i j : Fin 3) : Fin 3 → K :=
  (g i : Matrix (Fin 3) (Fin 3) K)ᵀ j

/-- **The triple ratio, formula (9.8).** For `m = 3` and affine flags `(x₁, x₁ ∧ x₂)`,
`(y₁, y₁ ∧ y₂)`, `(z₁, z₁ ∧ z₂)` the vertex function is
`Δ(x₁,x₂,y₁) Δ(y₁,y₂,z₁) Δ(z₁,z₂,x₁) / (Δ(x₁,x₂,z₁) Δ(y₁,y₂,x₁) Δ(z₁,z₂,y₁))`. -/
theorem vertexCoordinate_tripleRatio (g : Fin 3 → GL (Fin 3) K) :
    vertexCoordinate (fun i => (g i : Flag K 3)) ![1, 1, 1] =
      det3 (vec g 0 0) (vec g 0 1) (vec g 1 0) * det3 (vec g 1 0) (vec g 1 1) (vec g 2 0) *
          det3 (vec g 2 0) (vec g 2 1) (vec g 0 0) /
        (det3 (vec g 0 0) (vec g 0 1) (vec g 2 0) * det3 (vec g 1 0) (vec g 1 1) (vec g 0 0) *
          det3 (vec g 2 0) (vec g 2 1) (vec g 1 0)) := by
  have r0 : (![1, 1, 1] : Fin 3 → ℕ) - Pi.single 0 1 + Pi.single 1 1 = ![0, 2, 1] := by decide
  have r1 : (![1, 1, 1] : Fin 3 → ℕ) - Pi.single 1 1 + Pi.single 2 1 = ![1, 0, 2] := by decide
  have r2 : (![1, 1, 1] : Fin 3 → ℕ) - Pi.single 2 1 + Pi.single 0 1 = ![2, 1, 0] := by decide
  have r3 : (![1, 1, 1] : Fin 3 → ℕ) + Pi.single 0 1 - Pi.single 1 1 = ![2, 0, 1] := by decide
  have r4 : (![1, 1, 1] : Fin 3 → ℕ) + Pi.single 1 1 - Pi.single 2 1 = ![1, 2, 0] := by decide
  have r5 : (![1, 1, 1] : Fin 3 → ℕ) + Pi.single 2 1 - Pi.single 0 1 = ![0, 1, 2] := by decide
  rw [vertexCoordinate_mk]
  simp only [vertexXRatio, r0, r1, r2, r3, r4, r5]
  rw [minor_three g ![0, 2, 1] (by decide) ![vec g 1 0, vec g 1 1, vec g 2 0]
      (fun j c => by fin_cases j <;> rfl),
    minor_three g ![1, 0, 2] (by decide) ![vec g 0 0, vec g 2 0, vec g 2 1]
      (fun j c => by fin_cases j <;> rfl),
    minor_three g ![2, 1, 0] (by decide) ![vec g 0 0, vec g 0 1, vec g 1 0]
      (fun j c => by fin_cases j <;> rfl),
    minor_three g ![2, 0, 1] (by decide) ![vec g 0 0, vec g 0 1, vec g 2 0]
      (fun j c => by fin_cases j <;> rfl),
    minor_three g ![1, 2, 0] (by decide) ![vec g 0 0, vec g 1 0, vec g 1 1]
      (fun j c => by fin_cases j <;> rfl),
    minor_three g ![0, 1, 2] (by decide) ![vec g 1 0, vec g 2 0, vec g 2 1]
      (fun j c => by fin_cases j <;> rfl)]
  simp only [det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The lines of the three flags of the projective plane pass through one point: some non-zero
vector lies in the three two-dimensional members. -/
def AreConcurrent (g : Fin 3 → GL (Fin 3) K) : Prop :=
  ∃ v : Fin 3 → K, v ≠ 0 ∧ ∀ i, v ⬝ᵥ crossProduct (vec g i 0) (vec g i 1) = 0

/-- The minor `Δ_{1,1,1}` does not vanish on a generic triple. -/
theorem det3_firstPoints_ne_zero {g : Fin 3 → GL (Fin 3) K}
    (hg : IsGenericTriple fun i => (g i : Flag K 3)) :
    det3 (vec g 0 0) (vec g 1 0) (vec g 2 0) ≠ 0 := by
  have h := (isGenericTriple_mk_iff g).1 hg ![1, 1, 1] (by decide)
  rwa [minor_three g ![1, 1, 1] (by decide) ![vec g 0 0, vec g 1 0, vec g 2 0]
    (fun j c => by fin_cases j <;> rfl)] at h

/-- **The value `-1` of the triple ratio.** A generic triple, whose points are then not on a
line, has triple ratio `-1` exactly when its three lines pass through one point. -/
theorem vertexCoordinate_eq_neg_one_iff (g : Fin 3 → GL (Fin 3) K)
    (hg : IsGenericTriple fun i => (g i : Flag K 3)) :
    vertexCoordinate (fun i => (g i : Flag K 3)) ![1, 1, 1] = -1 ↔ AreConcurrent g := by
  have hd : ∀ a, ∑ i, a i = 3 → wedgeMinor (colFrames g) a ≠ 0 := (isGenericTriple_mk_iff g).1 hg
  have n3 := hd ![2, 0, 1] (by decide)
  have n4 := hd ![1, 2, 0] (by decide)
  have n5 := hd ![0, 1, 2] (by decide)
  rw [minor_three g ![2, 0, 1] (by decide) ![vec g 0 0, vec g 0 1, vec g 2 0]
      (fun j c => by fin_cases j <;> rfl)] at n3
  rw [minor_three g ![1, 2, 0] (by decide) ![vec g 0 0, vec g 1 0, vec g 1 1]
      (fun j c => by fin_cases j <;> rfl)] at n4
  rw [minor_three g ![0, 1, 2] (by decide) ![vec g 1 0, vec g 2 0, vec g 2 1]
      (fun j c => by fin_cases j <;> rfl)] at n5
  have hne : det3 (vec g 0 0) (vec g 0 1) (vec g 2 0) * det3 (vec g 1 0) (vec g 1 1) (vec g 0 0) *
      det3 (vec g 2 0) (vec g 2 1) (vec g 1 0) ≠ 0 := by
    simp only [det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at n3 n4 n5 ⊢
    refine mul_ne_zero (mul_ne_zero n3 ?_) ?_
    · intro h; exact n4 (by linear_combination h)
    · intro h; exact n5 (by linear_combination h)
  set C : Matrix (Fin 3) (Fin 3) K :=
    Matrix.of fun i => crossProduct (vec g i 0) (vec g i 1)
  have hid : det3 (vec g 0 0) (vec g 0 1) (vec g 1 0) * det3 (vec g 1 0) (vec g 1 1) (vec g 2 0) *
        det3 (vec g 2 0) (vec g 2 1) (vec g 0 0) +
      det3 (vec g 0 0) (vec g 0 1) (vec g 2 0) * det3 (vec g 1 0) (vec g 1 1) (vec g 0 0) *
        det3 (vec g 2 0) (vec g 2 1) (vec g 1 0) =
      det3 (vec g 0 0) (vec g 1 0) (vec g 2 0) * C.det := by
    simp only [C, det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, cross_apply]
    ring
  have hC : C.det = 0 ↔ AreConcurrent g := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine exists_congr fun v => and_congr_right fun _ => ?_
    simp only [funext_iff, Matrix.mulVec, C, Matrix.of_apply, Pi.zero_apply]
    exact forall_congr' fun i => by rw [dotProduct_comm]
  rw [vertexCoordinate_tripleRatio, div_eq_iff hne, ← hC]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · exact (mul_eq_zero.1 (hid.symm.trans (by linear_combination e))).resolve_left
      (det3_firstPoints_ne_zero hg)
  · linear_combination hid + det3 (vec g 0 0) (vec g 1 0) (vec g 2 0) * e

/-- **The triples of the isomorphism with `P¹ - {0, -1, ∞}`.** Among the generic triples of flags
of the plane those without concurrent lines are the ones with triple ratio other than `-1`, and
their ratios are all the values other than `0` and `-1`. -/
theorem tripleRatio_values (t : K) :
    (∃ g : Fin 3 → GL (Fin 3) K, (IsGenericTriple fun i => (g i : Flag K 3)) ∧ ¬ AreConcurrent g ∧
      vertexCoordinate (fun i => (g i : Flag K 3)) ![1, 1, 1] = t) ↔ t ≠ 0 ∧ t ≠ -1 := by
  constructor
  · rintro ⟨g, hg, hc, rfl⟩
    refine ⟨?_, fun e => hc ((vertexCoordinate_eq_neg_one_iff g hg).1 e)⟩
    rw [vertexCoordinate_mk]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero ((isGenericTriple_mk_iff g).1 hg _ (by decide))
      ((isGenericTriple_mk_iff g).1 hg _ (by decide))) ((isGenericTriple_mk_iff g).1 hg _
        (by decide))) (mul_ne_zero (mul_ne_zero ((isGenericTriple_mk_iff g).1 hg _ (by decide))
      ((isGenericTriple_mk_iff g).1 hg _ (by decide))) ((isGenericTriple_mk_iff g).1 hg _
        (by decide)))
  · rintro ⟨h0, h1⟩
    obtain ⟨G, hG, hv⟩ := exists_vertexCoordinate_eq (m := 3) (fun _ => t) fun _ => h0
    choose g hg using fun i => QuotientGroup.mk_surjective (G i)
    obtain rfl : G = fun i => (g i : Flag K 3) := funext fun i => (hg i).symm
    have e : vertexCoordinate (fun i => (g i : Flag K 3)) ![1, 1, 1] = t :=
      hv ⟨![1, 1, 1], by decide⟩
    exact ⟨g, hG, fun hc => h1 (e.symm.trans ((vertexCoordinate_eq_neg_one_iff g hG).2 hc)), e⟩

end FockGoncharov.FlagSanity
