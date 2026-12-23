/-
The null homotopy of the slope of a block on an edge of the resolution of a family.
-/
import Canon.Lemmas.Dowlin.Family.Crossing
import Canon.Lemmas.Dowlin.Family.Triangular
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The slope of a block is null-homotopic on its edge

Consider in the resolution of a family at all blocks the slots over the two states of an edge at
the block `j` whose later blocks have the bits of their crossings.  Up to the contraction of two
of the three slots at `j` they carry the matrix of the choice `crossing j` at a value of the
variable `X j`.  The derivative in `X j` of this matrix is a null homotopy of the slope of this
choice, and so the slope is null-homotopic on the slots of the edge.

## Main results

* `Dowlin.exists_slotHomotopy`: null homotopies pass to three slots.
* `Dowlin.Family.exists_nullHomotopy_edge`: the null homotopy of the slope.
-/

open MvPolynomial Function Matrix

namespace Dowlin

/-- A null homotopy of a central element on one of two elements intertwined by `F` gives one on
the three slots of a resolution. -/
theorem exists_slotHomotopy {A : Type*} [Ring A] {f t F h r : A} (hr : ∀ a, a * r = r * a)
    (hF : f * F = F * t) (s : Bool)
    (hh : if s then t * h + h * t = r else f * h + h * f = r) :
    ∃ H : Matrix (Fin 3) (Fin 3) A,
      (if s then !![-f, F, 1; 0, t, 0; 0, 0, f] else !![t, 1, 0; 0, -t, 0; 0, F, f]) * H +
          H * (if s then !![-f, F, 1; 0, t, 0; 0, 0, f] else !![t, 1, 0; 0, -t, 0; 0, F, f]) =
        Matrix.diagonal fun _ => r := by
  cases s
  · simp only [Bool.false_eq_true, if_false] at hh ⊢
    refine ⟨!![0, 0, 0; r, 0, 0; -(h * F), 0, h], Matrix.ext fun a b => ?_⟩
    have hfF : f * (h * F) + h * (F * t) = F * r := by
      rw [← hF, ← mul_assoc, ← mul_assoc h, ← add_mul, hh, hr]
    fin_cases a <;> fin_cases b <;>
      simp [hh, ← hfF, hr t, mul_assoc]
  · simp only [if_true] at hh ⊢
    refine ⟨!![0, 0, 0; 0, h, 0; r, -(F * h), 0], Matrix.ext fun a b => ?_⟩
    have hfF : f * (F * h) + F * (h * t) = r * F := by
      rw [← mul_assoc, hF, mul_assoc, ← mul_add, hh, hr]
    fin_cases a <;> fin_cases b <;>
      simp [hh, ← hfF, hr f, mul_assoc]

/-- On a set of indices that is convex for the height, matrices that never lower the height
multiply. -/
theorem submatrix_mul_convex {S σ V : Type*} [CommRing S] [Fintype σ] [Preorder V] {h : σ → V}
    (p : σ → Prop) [DecidablePred p]
    (hp : ∀ x y z, p x → p y → h x ≤ h z → h z ≤ h y → p z)
    {M N : Matrix σ σ S} (hM : ∀ x y, ¬h x ≤ h y → M x y = 0)
    (hN : ∀ x y, ¬h x ≤ h y → N x y = 0) :
    (M * N).submatrix (Subtype.val : Subtype p → σ) Subtype.val =
      (M.submatrix Subtype.val Subtype.val : Matrix (Subtype p) (Subtype p) S) *
        N.submatrix Subtype.val Subtype.val := by
  refine Matrix.ext fun x y => ?_
  rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine (Finset.sum_filter_of_ne fun z _ hz => ?_).symm.trans
    (Finset.sum_subtype (Finset.univ.filter p) (fun z => by simp) fun z => M x.1 z * N z y.1)
  exact hp x.1 y.1 z x.2 y.2 (not_not.1 fun h => left_ne_zero_of_mul hz (hM _ _ h))
    (not_not.1 fun h => right_ne_zero_of_mul hz (hN _ _ h))

/-- A null homotopy moves along a renaming of the indices. -/
theorem exists_nullHomotopy_of_equiv {S σ τ : Type*} [CommRing S] [Fintype σ] [DecidableEq σ]
    [Fintype τ] [DecidableEq τ] (e : τ ≃ σ) {M : Matrix σ σ S} {r : S}
    (h : ∃ H, M.submatrix e e * H + H * M.submatrix e e = r • (1 : Matrix τ τ S)) :
    ∃ H, M * H + H * M = r • (1 : Matrix σ σ S) := by
  obtain ⟨H, hH⟩ := h
  refine ⟨H.submatrix e.symm e.symm, ?_⟩
  have h' := congrArg (fun A : Matrix τ τ S => A.submatrix e.symm e.symm) hH
  simp only [submatrix_add, Pi.add_apply, submatrix_smul, Pi.smul_apply, submatrix_one_equiv,
    submatrix_mul _ _ _ e.symm _ e.symm.bijective] at h'
  simpa [submatrix_submatrix] using h'

namespace Family

variable {R : Type*} [CommRing R] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (F : Family R m ι) (κ : R) (crossing : Fin m → Bool) (j : Fin m) (s : Fin m → Bool)

/-- The slots of the first blocks lie over the bits of `s` away from the block `j`. -/
abbrev OnEdge {k : ℕ} (h : k ≤ m) (x : (Fin k → Fin 3) × ι) : Prop :=
  ∀ i : Fin k, Fin.castLE h i ≠ j → cubeVertex crossing k h x i = s (Fin.castLE h i)

/-- The value of the resolution of the first blocks on the slots of an edge. -/
noncomputable def edgePiece (c : Fin m → Bool) (k : ℕ) (h : k ≤ m) :
    Matrix {x : (Fin k → Fin 3) × ι // OnEdge crossing j s h x}
      {x : (Fin k → Fin 3) × ι // OnEdge crossing j s h x} R :=
  ((F.resUpTo κ crossing k h).value κ c).submatrix Subtype.val Subtype.val

omit [Fintype ι] [DecidableEq ι] in
/-- The slots of an edge are convex. -/
theorem onEdge_convex {k : ℕ} (h : k ≤ m) (x y z : (Fin k → Fin 3) × ι)
    (hx : OnEdge crossing j s h x) (hy : OnEdge crossing j s h y)
    (hxz : cubeVertex crossing k h x ≤ cubeVertex crossing k h z)
    (hzy : cubeVertex crossing k h z ≤ cubeVertex crossing k h y) : OnEdge crossing j s h z :=
  fun i hi => le_antisymm ((hzy i).trans (hy i hi).le) ((hx i hi).ge.trans (hxz i))

/-- Before the block `j` is resolved the derivative in its variable is the null homotopy. -/
theorem exists_nullHomotopy_edgePiece_self (c : Fin m → Bool) (hc : c j = crossing j) :
    ∃ H, F.edgePiece κ crossing j s c j (Nat.le_of_lt j.2) * H +
      H * F.edgePiece κ crossing j s c j (Nat.le_of_lt j.2) =
        F.slope j (crossing j) • (1 : Matrix _ _ R) := by
  set Φ := F.resUpTo κ crossing j (Nat.le_of_lt j.2)
  have hT := F.isTriangular_cubeVertex κ crossing j (Nat.le_of_lt j.2) c
  have hsub := submatrix_mul_convex (OnEdge (ι := ι) crossing j s (Nat.le_of_lt j.2))
    (onEdge_convex crossing j s (Nat.le_of_lt j.2)) hT hT
  rw [(F.resUpTo κ crossing j (Nat.le_of_lt j.2)).sq c, Matrix.submatrix_smul] at hsub
  obtain ⟨Q, hQdef⟩ : ∃ Q : Matrix {x // OnEdge (ι := ι) crossing j s (Nat.le_of_lt j.2) x}
      {x // OnEdge (ι := ι) crossing j s (Nat.le_of_lt j.2) x} (MvPolynomial (Fin m) R),
      Q = ((F.resUpTo κ crossing j (Nat.le_of_lt j.2)).mat c).submatrix Subtype.val Subtype.val :=
    ⟨_, rfl⟩
  simp only [← hQdef, Pi.smul_apply] at hsub
  rw [submatrix_one _ Subtype.val_injective] at hsub
  have hslope : Φ.slope j (c j) = F.slope j (crossing j) := by
    show (F.resUpTo κ crossing j _).slope j _ = _
    rw [slope_resUpTo, if_neg (lt_irrefl _), hc]
  have hD : Q * Q.map (pderiv j) + Q.map (pderiv j) * Q =
      (C (F.slope j (crossing j)) : MvPolynomial (Fin m) R) •
        (1 : Matrix _ _ (MvPolynomial (Fin m) R)) := by
    refine Matrix.ext fun x y => ?_
    have h := congrArg (pderiv j) (congrFun (congrFun hsub.symm x) y)
    rw [Matrix.mul_apply, map_sum] at h
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun z _ => show Q x z * pderiv j (Q z y) + pderiv j (Q x z) * Q z y =
      pderiv j (Q x z * Q z y) by rw [pderiv_mul]; ring, h, ← hslope]
    simp [Matrix.one_apply, apply_ite (pderiv j), pderiv_X, Pi.single_apply, Φ]
  rw [edgePiece, value, submatrix_map, ← hQdef]
  refine ⟨(Q.map (pderiv j)).map (MvPolynomial.eval (Φ.valuePoint κ c)), ?_⟩
  have h := congrArg (fun A : Matrix _ _ (MvPolynomial (Fin m) R) =>
    A.map (MvPolynomial.eval (Φ.valuePoint κ c))) hD
  rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul] at h
  refine h.trans (Matrix.ext fun x y => ?_)
  by_cases hxy : x = y <;> simp [hxy]

omit [Fintype ι] [DecidableEq ι] in
/-- The slots of an edge at one more block. -/
theorem onEdge_slotsEquiv {k : ℕ} (h : k < m) (a : Fin 3) (x : (Fin k → Fin 3) × ι) :
    OnEdge crossing j s h (slotsEquiv k ι (a, x)) ↔ OnEdge crossing j s h.le x ∧
      ((⟨k, h⟩ : Fin m) ≠ j → slotBit (crossing ⟨k, h⟩) a = s ⟨k, h⟩) := by
  show (∀ i, _ → slotBit _ ((Fin.snoc x.1 a : Fin (k + 1) → Fin 3) i) = _) ↔ _
  rw [Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rfl

/-- The contraction carries the null homotopy through the resolution at `j`. -/
theorem exists_nullHomotopy_edgePiece_succ (c : Fin m → Bool) :
    ∃ H, F.edgePiece κ crossing j s c (j + 1) j.2 * H +
      H * F.edgePiece κ crossing j s c (j + 1) j.2 =
        F.slope j (crossing j) • (1 : Matrix _ _ R) := by
  set Φ := F.resUpTo κ crossing j (Nat.le_of_lt j.2)
  set P := OnEdge (ι := ι) crossing j s (Nat.le_of_lt j.2)
  obtain ⟨h₀, hh₀⟩ := F.exists_nullHomotopy_edgePiece_self κ crossing j s
    (update c j (crossing j)) (update_self ..)
  set ε := (Φ.res κ j (crossing j)).valuePoint κ c with hε
  let ev : Matrix ((Fin j → Fin 3) × ι) ((Fin j → Fin 3) × ι) (MvPolynomial (Fin m) R) →
      Matrix (Subtype P) (Subtype P) R := fun A =>
    (A.map (MvPolynomial.eval ε)).submatrix Subtype.val Subtype.val
  have hcr : ev (Φ.evalMat κ j c (crossing j)) =
      F.edgePiece κ crossing j s (update c j (crossing j)) j (Nat.le_of_lt j.2) := by
    show ((Φ.evalMat κ j c (crossing j)).map _).submatrix _ _ = _
    rw [hε, map_eval_evalMat]
    rfl
  have hF : ev (Φ.evalMat κ j c false) * ev (Φ.edgeMap κ j c) =
      ev (Φ.edgeMap κ j c) * ev (Φ.evalMat κ j c true) := by
    have hT := F.isTriangular_cubeVertex κ crossing j (Nat.le_of_lt j.2)
    have hz : ∀ {A : Matrix _ _ (MvPolynomial (Fin m) R)},
        (∀ x y, ¬cubeVertex crossing j (Nat.le_of_lt j.2) x ≤
          cubeVertex crossing j (Nat.le_of_lt j.2) y → A x y = 0) →
        ∀ x y : (Fin j → Fin 3) × ι, ¬cubeVertex crossing j (Nat.le_of_lt j.2) x ≤
          cubeVertex crossing j (Nat.le_of_lt j.2) y → (A.map (MvPolynomial.eval ε)) x y = 0 :=
      fun hA x y hxy => by rw [Matrix.map_apply, hA x y hxy, map_zero]
    have h := congrArg ev (Φ.evalMat_mul_edgeMap κ j c)
    simp only [ev] at h ⊢
    rwa [Matrix.map_mul, Matrix.map_mul,
      submatrix_mul_convex _ (onEdge_convex crossing j s _)
        (hz (hT.evalMat κ j c false)) (hz (hT.edgeMap κ j c)),
      submatrix_mul_convex _ (onEdge_convex crossing j s _)
        (hz (hT.edgeMap κ j c)) (hz (hT.evalMat κ j c true))] at h
  have hh : if crossing j then
      ev (Φ.evalMat κ j c true) * h₀ + h₀ * ev (Φ.evalMat κ j c true) =
        F.slope j (crossing j) • (1 : Matrix (Subtype P) (Subtype P) R)
      else ev (Φ.evalMat κ j c false) * h₀ + h₀ * ev (Φ.evalMat κ j c false) =
        F.slope j (crossing j) • (1 : Matrix (Subtype P) (Subtype P) R) := by
    rw [← hcr] at hh₀
    cases hj : crossing j <;> rw [hj] at hh₀ <;> exact hh₀
  obtain ⟨H, hH⟩ := exists_slotHomotopy (fun a => by rw [mul_smul_comm, smul_mul_assoc, mul_one,
    one_mul]) hF (crossing j) hh
  let e : Fin 3 × Subtype P ≃ {x // OnEdge (ι := ι) crossing j s j.2 x} :=
    { toFun := fun z => ⟨slotsEquiv j ι (z.1, z.2.1),
        (onEdge_slotsEquiv crossing j s j.2 z.1 z.2.1).2 ⟨z.2.2, fun hne => absurd rfl hne⟩⟩
      invFun := fun w => (((slotsEquiv j ι).symm w.1).1, ⟨((slotsEquiv j ι).symm w.1).2,
        ((onEdge_slotsEquiv crossing j s j.2 _ _).1
          (((slotsEquiv j ι).apply_symm_apply w.1).symm ▸ w.2)).1⟩)
      left_inv := fun z => by simp
      right_inv := fun w => by simp }
  refine exists_nullHomotopy_of_equiv e ⟨compRingEquiv (Fin 3) (Subtype P) R H, ?_⟩
  have hpiece : (F.edgePiece κ crossing j s c (j + 1) j.2).submatrix e e =
      compRingEquiv (Fin 3) (Subtype P) R (if crossing j then
        !![-ev (Φ.evalMat κ j c false), ev (Φ.edgeMap κ j c), 1;
          0, ev (Φ.evalMat κ j c true), 0; 0, 0, ev (Φ.evalMat κ j c false)]
        else !![ev (Φ.evalMat κ j c true), 1, 0; 0, -ev (Φ.evalMat κ j c true), 0;
          0, ev (Φ.edgeMap κ j c), ev (Φ.evalMat κ j c false)]) := by
    refine Matrix.ext fun x y => ?_
    obtain ⟨a, x⟩ := x
    obtain ⟨a', y⟩ := y
    show MvPolynomial.eval ε ((Φ.res κ j (crossing j)).mat c
      ((slotsEquiv j ι).symm (slotsEquiv j ι (a, x.1)))
      ((slotsEquiv j ι).symm (slotsEquiv j ι (a', y.1)))) = _
    simp only [Equiv.symm_apply_apply]
    show ev (Φ.slotMatrix κ j c (crossing j) a a') x y = _
    have h0 : ev 0 = 0 := Matrix.ext fun _ _ => map_zero (MvPolynomial.eval ε)
    have hn : ∀ A, ev (-A) = -ev A := fun A =>
      Matrix.ext fun _ _ => map_neg (MvPolynomial.eval ε) _
    have h1 : ev 1 = 1 := Matrix.ext fun x y => by
      simp [ev, Matrix.one_apply, Subtype.ext_iff, apply_ite (MvPolynomial.eval ε)]
    refine congrFun (congrFun ?_ x) y
    rw [slotMatrix]
    cases crossing j <;> fin_cases a <;> fin_cases a' <;>
      first | rfl | exact h0 | exact h1 | exact hn _
  rw [hpiece, ← map_mul, ← map_mul, ← map_add, hH]
  refine Matrix.ext fun x y => ?_
  obtain ⟨a, x⟩ := x
  obtain ⟨a', y⟩ := y
  by_cases ha : a = a'
  · subst ha; simp [Matrix.one_apply]
  · simp [ha]

/-- At a later block only the slot over the bit of the crossing stays. -/
theorem exists_nullHomotopy_edgePiece (hs : ∀ i, j < i → s i = crossing i) :
    ∀ (k : ℕ) (h : k ≤ m), (j : ℕ) < k → ∀ c : Fin m → Bool,
      ∃ H, F.edgePiece κ crossing j s c k h * H + H * F.edgePiece κ crossing j s c k h =
        F.slope j (crossing j) • (1 : Matrix _ _ R)
  | 0, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, h, hk, c => by
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hk) with rfl | hjk
    · exact F.exists_nullHomotopy_edgePiece_succ κ crossing j s c
    set i : Fin m := ⟨k, h⟩
    obtain ⟨H, hH⟩ := exists_nullHomotopy_edgePiece hs k (Nat.le_of_succ_le h) hjk
      (update c i (!crossing i))
    have hij : i ≠ j := fun e => hjk.ne' (congrArg Fin.val e)
    have hsi : s i = crossing i := hs i hjk
    set a₀ : Fin 3 := if crossing i then 2 else 0
    have ha₀ : ∀ a, slotBit (crossing i) a = crossing i ↔ a = a₀ := by
      intro a
      simp only [a₀]
      cases crossing i <;> fin_cases a <;> simp [slotBit]
    let e : {x // OnEdge (ι := ι) crossing j s (Nat.le_of_succ_le h) x} ≃
        {x // OnEdge (ι := ι) crossing j s h x} :=
      { toFun := fun z => ⟨slotsEquiv k ι (a₀, z.1), (onEdge_slotsEquiv crossing j s h a₀ z.1).2
          ⟨z.2, fun _ => ((ha₀ a₀).2 rfl).trans hsi.symm⟩⟩
        invFun := fun w => ⟨((slotsEquiv k ι).symm w.1).2,
          ((onEdge_slotsEquiv crossing j s h _ _).1
            (((slotsEquiv k ι).apply_symm_apply w.1).symm ▸ w.2)).1⟩
        left_inv := fun z => by simp
        right_inv := fun w => by
          obtain ⟨w, hw⟩ := w
          obtain ⟨⟨a, x⟩, rfl⟩ := (slotsEquiv k ι).surjective w
          have ha : a = a₀ := (ha₀ a).1
            ((((onEdge_slotsEquiv crossing j s h a x).1 hw).2 hij).trans hsi)
          simp [ha] }
    refine exists_nullHomotopy_of_equiv e ⟨H, ?_⟩
    suffices hp : (F.edgePiece κ crossing j s c (k + 1) h).submatrix e e =
        F.edgePiece κ crossing j s (update c i (!crossing i)) k (Nat.le_of_succ_le h) by rwa [hp]
    refine Matrix.ext fun x y => ?_
    set Φ := F.resUpTo κ crossing k (Nat.le_of_succ_le h)
    show MvPolynomial.eval ((Φ.res κ i (crossing i)).valuePoint κ c)
      ((Φ.res κ i (crossing i)).mat c
      ((slotsEquiv k ι).symm (slotsEquiv k ι (a₀, x.1)))
      ((slotsEquiv k ι).symm (slotsEquiv k ι (a₀, y.1)))) = _
    simp only [Equiv.symm_apply_apply]
    have hentry : Φ.slotMatrix κ i c (crossing i) a₀ a₀ = Φ.evalMat κ i c (!crossing i) := by
      simp only [a₀]
      cases crossing i <;> rfl
    show MvPolynomial.eval _ (Φ.slotMatrix κ i c (crossing i) a₀ a₀ x.1 y.1) = _
    rw [hentry]
    exact congrFun (congrFun (Φ.map_eval_evalMat κ c i (crossing i) (!crossing i)) x.1) y.1

/-- The value after the resolution of all blocks is the total matrix. -/
theorem value_resUpTo_eq_total :
    (F.resUpTo κ crossing m le_rfl).value κ crossing = F.total κ crossing := by
  have h0 : (F.resUpTo κ crossing m le_rfl).valuePoint κ crossing = 0 := funext fun i => by
    simp [valuePoint, slope_resUpTo]
  rw [value, total, h0, eval_zero]

/-- **The slope of a block is null-homotopic on its edge** in the resolution at all blocks, when
the later blocks have the bits of their crossings. -/
theorem exists_nullHomotopy_edge (hs : ∀ i, j < i → s i = crossing i) :
    ∃ H, (F.total κ crossing).submatrix
          (Subtype.val : {x // OnEdge crossing j s le_rfl x} → _) Subtype.val * H +
        H * (F.total κ crossing).submatrix
          (Subtype.val : {x // OnEdge crossing j s le_rfl x} → _) Subtype.val =
      F.slope j (crossing j) • (1 : Matrix _ _ R) := by
  rw [← F.value_resUpTo_eq_total κ crossing]
  exact F.exists_nullHomotopy_edgePiece κ crossing j s hs m le_rfl j.2 crossing

end Family

end Dowlin
