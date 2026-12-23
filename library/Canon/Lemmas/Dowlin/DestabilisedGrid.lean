/-
Destabilisation of a weighted grid as a homotopy equivalence that keeps the degrees.
-/
import Canon.Lemmas.Dowlin.BlockDegree
import Canon.Lemmas.Dowlin.BlockDelete
import Canon.Lemmas.Dowlin.BlockFlip
import Canon.Lemmas.Dowlin.BlockShort
import Canon.Lemmas.Dowlin.CommuteRow
import Canon.Lemmas.Dowlin.DeletedWeight
import Canon.Lemmas.Dowlin.Destabilisation
import Canon.Lemmas.Dowlin.RelationIdeal
import Canon.Lemmas.Grid.Gauge
import Canon.Lemmas.Grid.SignRestrictionThree

/-!
# Destabilisation of a weighted grid

If the weights outside the block at `(c.succ, j.succ)` of one of its rows have product a unit, the
weighted grid is homotopy equivalent to the grid with the two lines through the point deleted,
extended by the pair of scalars that is split off (`Grid.exists_destabEquiv`).  The potential is
that of the small grid plus the product of the pair (`Grid.potential_eq_add_cutFirst_mul`).  For
homogeneous weights the inclusion keeps the degrees, the second summand being shifted by the
degree of the pair (`Grid.exists_destabEquiv_stateProj`).

## Main results

* `Grid.exists_destabEquiv`, `Grid.exists_destabEquiv_stateProj`.
* `Grid.potential_eq_add_cutFirst_mul`.
-/

open Finset MvPolynomial Dowlin

namespace Grid

variable {n : ℕ}

/-! ### Signs of the states -/

section Gauge

variable {A : Type*} [CommRing A]

/-- The states multiplied by signs. -/
noncomputable def gaugeStates (f : Equiv.Perm (Fin n) → ℤˣ) :
    (Equiv.Perm (Fin n) →₀ A) →ₗ[A] (Equiv.Perm (Fin n) →₀ A) :=
  Finsupp.linearCombination A fun x => (f x : ℤ) • Finsupp.single x (1 : A)

/-- The value of `gaugeStates` on a multiple of a state. -/
theorem gaugeStates_single (f : Equiv.Perm (Fin n) → ℤˣ) (x : Equiv.Perm (Fin n)) (a : A) :
    gaugeStates f (Finsupp.single x a) = (f x : ℤ) • Finsupp.single x a := by
  rw [gaugeStates, Finsupp.linearCombination_single, smul_comm, Finsupp.smul_single_one]

/-- Multiplying by signs twice is the identity. -/
theorem gaugeStates_gaugeStates (f : Equiv.Perm (Fin n) → ℤˣ) (v : Equiv.Perm (Fin n) →₀ A) :
    gaugeStates f (gaugeStates f v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | single x a =>
    rw [gaugeStates_single, map_zsmul, gaugeStates_single, smul_smul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul]

/-- Signs of the states carry the count for one sign assignment to that for another. -/
theorem gaugeStates_comp_rectCount {S₁ S₂ : SignAssignment n} {f : Equiv.Perm (Fin n) → ℤˣ}
    (h : ∀ r : EmptyRectB n, S₁.sign r = f r.src * f r.tgt * S₂.sign r)
    (c : EmptyRectB n → A) (v : Equiv.Perm (Fin n) →₀ A) :
    rectCount S₁ c (gaugeStates f v) = gaugeStates f (rectCount S₂ c v) := by
  refine LinearMap.congr_fun (f := rectCount S₁ c ∘ₗ gaugeStates f)
    (g := gaugeStates f ∘ₗ rectCount S₂ c) ?_ v
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, gaugeStates_single, map_zsmul,
    rectCount_single, map_sum, smul_sum, smul_smul]
  refine sum_congr rfl fun r hr => ?_
  congr 1
  rw [← Units.val_mul, ← Units.val_mul, h r, (mem_filter.1 hr).2, ← mul_assoc, ← mul_assoc,
    Int.units_mul_self, one_mul, mul_comm]

end Gauge

/-! ### The equivalence -/

section Equiv

variable {A : Type*} [CommRing A]

/-- The signs of the states anticommute with the weighted boundary. -/
theorem weightedBoundary_signStates (S : SignAssignment n) (w : Fin n × Fin n → A)
    (v : Equiv.Perm (Fin n) →₀ A) :
    weightedBoundary S w (signStates v) = -signStates (weightedBoundary S w v) := by
  have h := LinearMap.congr_fun
    (signStates_comp_rectCount S fun r => cellWeight w r.rect.chain) v
  simp only [LinearMap.comp_apply, LinearMap.neg_apply] at h
  exact neg_eq_iff_eq_neg.1 h.symm

/-- The states of the small grid, with their signs, as the states through the point. -/
noncomputable def throughSigned (c j : Fin n) :
    (Equiv.Perm (Fin n) →₀ A) ≃ₗ[A] (ThroughState (c.succ, j.succ) →₀ A) :=
  (LinearEquiv.ofInvolutive signStates signStates_signStates).trans (throughEquiv A c j)

/-- The value of `throughSigned`. -/
theorem throughSigned_apply (c j : Fin n) (v : Equiv.Perm (Fin n) →₀ A) :
    throughSigned c j v = throughEquiv A c j (signStates v) := rfl

/-- An equivalence for the block algebra gives one for the grid. -/
noncomputable def blockEquivGrid (c j : Fin n) (S : SignAssignment n)
    {T S' : SignAssignment (n + 1)} {F : Equiv.Perm (Fin (n + 1)) → ℤˣ}
    (hF : ∀ r : EmptyRectB (n + 1), S'.sign r = F r.src * F r.tgt * T.sign r)
    (hS : IsSignRestriction c.succ j.succ S.sign T.sign)
    (hS₁ : IsSignRestrictionThrough c.succ j.succ S.sign T.sign) (hn : 2 ≤ n + 1)
    {w : Fin (n + 1) × Fin (n + 1) → A} {t f g p q r s : A}
    (hp : p = w (c.succ, j.succ)) (hq : q = w (c.castSucc, j.castSucc))
    (hr : r = w (c.castSucc, j.succ)) (hs : s = w (c.succ, j.castSucc))
    (e : LinearMap.HomotopyEquivalence
      (LinearMap.pairExtend (-((blockAlgebra (c.succ, j.succ) T w hn).dX +
        t • (blockAlgebra (c.succ, j.succ) T w hn).centre)) f g)
      ((blockAlgebra (c.succ, j.succ) T w hn).boundary p q r s)) :
    LinearMap.HomotopyEquivalence
      ((weightedBoundary S (Function.update (mergeWeight c j w) (c, j) t)).pairExtend f g)
      (weightedBoundary S' w) :=
  let α := (throughSigned (A := A) c j).prodCongr (throughSigned c j)
  let β := (splitEquiv (A := A) (c.succ, j.succ)).symm.trans
    (LinearEquiv.ofInvolutive (gaugeStates F) (gaugeStates_gaugeStates F))
  have hα : ∀ v, (LinearMap.pairExtend (-((blockAlgebra (c.succ, j.succ) T w hn).dX +
      t • (blockAlgebra (c.succ, j.succ) T w hn).centre)) f g) (α v) =
      α ((weightedBoundary S (Function.update (mergeWeight c j w) (c, j) t)).pairExtend f g v) :=
    fun v => by
      have key : ∀ u, -(((blockAlgebra (c.succ, j.succ) T w hn).dX +
          t • (blockAlgebra (c.succ, j.succ) T w hn).centre) (throughSigned c j u)) =
          throughSigned c j
            (weightedBoundary S (Function.update (mergeWeight c j w) (c, j) t) u) := fun u => by
        change -(_ : ThroughState (c.succ, j.succ) →₀ A) =
          throughEquiv A c j (signStates (weightedBoundary S _ u))
        rw [show throughSigned c j u = throughEquiv A c j (signStates u) from rfl,
          blockAlgebra_deletePoint hS hS₁ hn w t, weightedBoundary_signStates, map_neg, neg_neg]
      simp only [LinearMap.pairExtend_apply, α, LinearEquiv.prodCongr_apply, LinearMap.neg_apply,
        map_add, map_sub, map_smul, ← key]
  have hβ : ∀ v, weightedBoundary S' w (β v) =
      β ((blockAlgebra (c.succ, j.succ) T w hn).boundary p q r s v) := fun v => by
    obtain ⟨u, rfl⟩ := (splitEquiv (A := A) (c.succ, j.succ)).surjective v
    have hsplit := splitEquiv_weightedBoundary (c := (c.succ, j.succ)) (S := T) (w := w) hn u
    simp only [predCircle_succ, ← hp, ← hq, ← hr, ← hs] at hsplit
    rw [← hsplit]
    simp only [β, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact gaugeStates_comp_rectCount hF _ _
  have hα' : ∀ v, α.symm (LinearMap.pairExtend (-((blockAlgebra (c.succ, j.succ) T w hn).dX +
      t • (blockAlgebra (c.succ, j.succ) T w hn).centre)) f g v) =
      (weightedBoundary S (Function.update (mergeWeight c j w) (c, j) t)).pairExtend f g
        (α.symm v) := fun v => α.injective (by
      rw [← hα, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])
  have hβ' : ∀ v, β.symm (weightedBoundary S' w v) =
      (blockAlgebra (c.succ, j.succ) T w hn).boundary p q r s (β.symm v) := fun v =>
    β.injective (by rw [← hβ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])
  { toMap := β.toLinearMap ∘ₗ e.toMap ∘ₗ α.toLinearMap
    invMap := α.symm.toLinearMap ∘ₗ e.invMap ∘ₗ β.symm.toLinearMap
    homotopy := α.symm.toLinearMap ∘ₗ e.homotopy ∘ₗ α.toLinearMap
    homotopy' := β.toLinearMap ∘ₗ e.homotopy' ∘ₗ β.symm.toLinearMap
    toMap_comm := fun v => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hβ, e.toMap_comm, hα]
    invMap_comm := fun v => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← hα', e.invMap_comm, hβ']
    invMap_toMap := fun v => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        e.invMap_toMap, map_add, ← hα, ← hα']
    toMap_invMap := fun v => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        e.toMap_invMap, map_add, ← hβ', hβ] }

/-- The equivalence for the block algebra, for either row. -/
theorem exists_blockDestabilisation (c j : Fin n) (T : SignAssignment (n + 1))
    (w : Fin (n + 1) × Fin (n + 1) → A) (hn : 2 ≤ n + 1) {up : Bool} {zi : A}
    (hz : zi * rowProd (c.succ, j.succ) w (blockRow j up) = 1) :
    let B := blockAlgebra (c.succ, j.succ) T w hn
    let B' := cond up B B.flip
    ∃ (N : ℕ) (e : LinearMap.HomotopyEquivalence
      (LinearMap.pairExtend (-(B.dX + cutCentre c j w up zi • B.centre)) (cutFirst c j w up)
        (cutSecond c j w up zi))
      (B.boundary (w (c.succ, j.succ)) (w (c.castSucc, j.castSucc)) (w (c.castSucc, j.succ))
        (w (c.succ, j.castSucc)))),
      e.toMap = B'.destabIncl N (w (blockCol c up, blockRow j (!up)) * zi)
        (w (blockCol c (!up), blockRow j (!up))) ∧
      ∀ v, e.invMap (e.toMap v) = v := by
  intro B B'
  cases up
  · have hz' : zi * B.flip.rN = 1 := by
      rw [show B.flip.rN = rowProd (c.succ, j.succ) w (predCircle j.succ) from rfl,
        predCircle_succ]
      exact hz
    have hB := (blockAlgebra_isShort (c := (c.succ, j.succ)) (S := T) (w := w) hn).flip
    have hd : LinearMap.pairExtend (-(B.dX + cutCentre c j w false zi • B.centre))
        (cutFirst c j w false) (cutSecond c j w false zi) =
        B.flip.destabilised (w (c.castSucc, j.castSucc)) (w (c.succ, j.succ) * zi)
          (w (c.succ, j.castSucc)) (w (c.castSucc, j.succ)) := by
      rw [BlockAlgebra.destabilised, BlockAlgebra.flip_centre]
      simp only [B, BlockAlgebra.flip, blockAlgebra, cutFirst, cutSecond, cutCentre, blockRow,
        blockCol, Bool.not_false, cond_false, cond_true, predCircle_succ]
    rw [hd, ← B.flip_boundary]
    exact ⟨_, hB.destabilisation hz', rfl, hB.destabProj_destabIncl hz'⟩
  · have hz' : zi * B.rN = 1 := hz
    have hB := blockAlgebra_isShort (c := (c.succ, j.succ)) (S := T) (w := w) hn
    have hd : LinearMap.pairExtend (-(B.dX + cutCentre c j w true zi • B.centre))
        (cutFirst c j w true) (cutSecond c j w true zi) =
        B.destabilised (w (c.succ, j.succ)) (w (c.castSucc, j.castSucc) * zi)
          (w (c.castSucc, j.succ)) (w (c.succ, j.castSucc)) := by
      rw [BlockAlgebra.destabilised]
      simp only [B, blockAlgebra, cutFirst, cutSecond, cutCentre, blockRow, blockCol,
        Bool.not_true, cond_false, cond_true, predCircle_succ]
    rw [hd]
    exact ⟨_, hB.destabilisation hz', rfl, hB.destabProj_destabIncl hz'⟩

/-- **Destabilisation of a weighted grid.** -/
theorem exists_destabEquiv (c j : Fin n) (S' : SignAssignment (n + 1))
    (w : Fin (n + 1) × Fin (n + 1) → A) {up : Bool} {zi : A}
    (hz : zi * rowProd (c.succ, j.succ) w (blockRow j up) = 1) :
    ∃ (S : SignAssignment n) (e : LinearMap.HomotopyEquivalence
      ((weightedBoundary S (deletedWeight c j w up zi)).pairExtend (cutFirst c j w up)
        (cutSecond c j w up zi)) (weightedBoundary S' w)),
      ∀ v, e.invMap (e.toMap v) = v := by
  have hn : 2 ≤ n + 1 := by have := c.isLt; omega
  obtain ⟨S, T, hS, hS₁, -⟩ := exists_signAssignment_isSignRestriction_three n c.succ j.succ
  obtain ⟨F, hF⟩ := S'.exists_gauge T
  obtain ⟨N, e, -, he⟩ := exists_blockDestabilisation c j T w hn hz
  refine ⟨S, blockEquivGrid c j S hF hS hS₁ hn rfl rfl rfl rfl e, fun v => ?_⟩
  simp only [blockEquivGrid, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, he]

/-- **The potential before a destabilisation** is that after it plus the product of the pair. -/
theorem potential_eq_add_cutFirst_mul {c j : Fin n} (w : Fin (n + 1) × Fin (n + 1) → A) {up : Bool}
    {zi : A} (hz : zi * rowProd (c.succ, j.succ) w (blockRow j up) = 1) :
    potential w = potential (deletedWeight c j w up zi) +
      cutFirst c j w up * cutSecond c j w up zi := by
  obtain ⟨S'⟩ := nonempty_signAssignment (n + 1)
  obtain ⟨S, e, he⟩ := exists_destabEquiv c j S' w hz
  have hD : ∀ u, weightedBoundary S (deletedWeight c j w up zi)
      (weightedBoundary S (deletedWeight c j w up zi) u) =
      potential (deletedWeight c j w up zi) • u := by
    intro u
    rcases Nat.lt_or_ge n 2 with hn | hn
    · obtain rfl : n = 1 := by have := c.isLt; omega
      have : IsEmpty (EmptyRectB 1) :=
        ⟨fun r => r.rect.left_ne_right (Subsingleton.elim _ _)⟩
      have h0 : weightedBoundary S (deletedWeight c j w up zi) = 0 :=
        Finsupp.lhom_ext' fun x => LinearMap.ext_ring (by
          simp [weightedBoundary, rectCount_single])
      simp [h0, potential]
    · exact LinearMap.congr_fun (weightedBoundary_comp_weightedBoundary S hn _) u
  let v : (Equiv.Perm (Fin n) →₀ A) × (Equiv.Perm (Fin n) →₀ A) := (Finsupp.single 1 1, 0)
  have hv := LinearMap.congr_fun
    (weightedBoundary_comp_weightedBoundary S' (by have := c.isLt; omega) w) (e.toMap v)
  rw [LinearMap.comp_apply, e.toMap_comm, e.toMap_comm, LinearMap.pairExtend_pairExtend] at hv
  have h := congrArg e.invMap hv
  rw [LinearMap.smul_apply, LinearMap.id_apply, map_smul, he, he] at h
  have h' := DFunLike.congr_fun (congrArg Prod.fst h) 1
  simpa [hD, v] using h'.symm

end Equiv

/-! ### Degrees -/

section Degree

variable {σ : Type} [Fintype σ]

/-- The signs of the states keep the degrees. -/
theorem isShifted_gaugeStates (f : Equiv.Perm (Fin n) → ℤˣ) (γ : Equiv.Perm (Fin n) → ℤ) :
    IsShifted γ γ 0 (gaugeStates (A := MvPolynomial σ ℚ) f) := fun d v => by
  rw [add_zero]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single x a => rw [gaugeStates_single, map_zsmul, stateProj_single, gaugeStates_single]

/-- The small grid's projection, read on the states through the point. -/
theorem stateProj_throughSigned (c j : Fin n) (γ : Equiv.Perm (Fin (n + 1)) → ℤ)
    {γ' : Equiv.Perm (Fin n) → ℤ} {a : ℤ}
    (h : ∀ x, γ' x = γ (insertPoint c.succ j.succ x) - a) (d : ℤ)
    (v : Equiv.Perm (Fin n) →₀ MvPolynomial σ ℚ) :
    stateProj (fun x : ThroughState (c.succ, j.succ) => γ x) (d + a) (throughSigned c j v) =
      throughSigned c j (stateProj γ' d v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single x b =>
    simp only [throughSigned_apply, signStates_single, map_zsmul, throughEquiv_single,
      stateProj_single, h]
    congr 3
    ring_nf

/-- The grading of the states through and off a point splits the projection. -/
theorem stateProj_splitEquiv (z : Fin n × Fin n) (γ : Equiv.Perm (Fin n) → ℤ) (d : ℤ)
    (u : Equiv.Perm (Fin n) →₀ MvPolynomial σ ℚ) :
    splitEquiv z (stateProj γ d u) =
      (stateProj (fun x : ThroughState z => γ x) d (splitEquiv z u).1,
        stateProj (fun x : OffState z => γ x) d (splitEquiv z u).2) := by
  refine Prod.ext (Finsupp.ext fun y => ?_) (Finsupp.ext fun y => ?_) <;>
    simp [splitEquiv_apply]

variable {d : Fin (n + 1) × Fin (n + 1) → ℕ} {c j : Fin n}
  {w : Fin (n + 1) × Fin (n + 1) → MvPolynomial σ ℚ} {γ : Equiv.Perm (Fin (n + 1)) → ℤ}

/-- The lift of the states through the point shifts the degrees as the pair does. -/
theorem isShifted_destabLift (hn : 2 ≤ n + 1) (T : SignAssignment (n + 1)) (up : Bool) (N : ℕ)
    (hw : ∀ p, (w p).IsHomogeneous (d p))
    (hr : d (c.castSucc, blockRow j up) + d (c.succ, blockRow j up) = 2)
    (hγ : ∀ r : EmptyRectB (n + 1),
      γ r.tgt = γ r.src - 2 + 2 * cellDegree (fun p => (d p : ℤ)) r.rect.chain)
    {b s : MvPolynomial σ ℚ} (hb : b.IsHomogeneous (d (blockCol c up, blockRow j (!up))))
    (hs : s.IsHomogeneous (d (blockCol c (!up), blockRow j (!up)))) :
    let B' := cond up (blockAlgebra (c.succ, j.succ) T w hn)
      (blockAlgebra (c.succ, j.succ) T w hn).flip
    ∀ (e : ℤ) u₁ u₂,
      stateProj (fun x : OffState (c.succ, j.succ) => γ x) e (B'.destabLift N b s (u₁, u₂)) =
        B'.destabLift N b s
          (stateProj (fun x : ThroughState (c.succ, j.succ) => γ x)
              (e + (2 * (d (blockCol c up, blockRow j up) : ℤ) - 2)) u₁,
            stateProj (fun x : ThroughState (c.succ, j.succ) => γ x) e u₂) := by
  intro B' e u₁ u₂
  have hop := fun m => (isShifted_blockOp hn T (c.succ, j.succ) hw hγ m).restrictStates
  have hbd : ∀ m : ℤ × ℤ × ℤ × ℤ, blockDegree d (c.succ, j.succ) m =
      d (c.succ, j.succ) * m.1 + d (c.castSucc, j.castSucc) * m.2.1 +
        d (c.castSucc, j.succ) * m.2.2.1 + d (c.succ, j.castSucc) * m.2.2.2 := fun m => by
    simp [blockDegree, predCircle_succ]
  have hlin : ∀ (δ₁ δ₂ : ℤ), δ₁ = 2 - 2 * (d (blockCol c up, blockRow j up) : ℤ) → δ₂ = 0 →
      IsShifted (fun x : ThroughState (c.succ, j.succ) => γ x)
          (fun x : OffState (c.succ, j.succ) => γ x) δ₁ (B'.turnInv N (b * s) ∘ₗ B'.psiP) →
      IsShifted (fun x : ThroughState (c.succ, j.succ) => γ x)
          (fun x : OffState (c.succ, j.succ) => γ x) δ₂
          (B'.turnInv N (b * s) ∘ₗ (b • (B'.west ∘ₗ B'.psiP))) →
      stateProj (fun x : OffState (c.succ, j.succ) => γ x) e (B'.destabLift N b s (u₁, u₂)) =
        B'.destabLift N b s
          (stateProj (fun x : ThroughState (c.succ, j.succ) => γ x)
              (e + (2 * (d (blockCol c up, blockRow j up) : ℤ) - 2)) u₁,
            stateProj (fun x : ThroughState (c.succ, j.succ) => γ x) e u₂) := by
    intro δ₁ δ₂ e₁ e₂ h₁ h₂
    subst e₁ e₂
    have g₁ := h₁ (e + (2 * (d (blockCol c up, blockRow j up) : ℤ) - 2)) u₁
    have g₂ := h₂ e u₂
    rw [show e + (2 * (d (blockCol c up, blockRow j up) : ℤ) - 2) +
      (2 - 2 * (d (blockCol c up, blockRow j up) : ℤ)) = e by ring] at g₁
    rw [add_zero] at g₂
    simp only [BlockAlgebra.destabLift, LinearMap.comp_apply, LinearMap.coprod_apply, map_add,
      LinearMap.smul_apply, map_smul] at g₁ g₂ ⊢
    rw [g₁, g₂]
  have hpair :
      (d (blockCol c up, blockRow j up) : ℤ) + d (blockCol c (!up), blockRow j up) = 2 := by
    cases up <;> simp only [blockCol, Bool.not_false, Bool.not_true, cond_false, cond_true] <;>
      exact_mod_cast (by omega)
  cases up
  · have hN := ((hop (0, 1, 0, 1) (fun x => ¬ x c.succ = j.succ)
      (fun x => ¬ x c.succ = j.succ)).comp (hop (1, 0, 1, 0) (fun x => ¬ x c.succ = j.succ)
      (fun x => ¬ x c.succ = j.succ))).smul (hb.mul hs)
    have ht : IsShifted (fun x : OffState (c.succ, j.succ) => γ x)
        (fun x : OffState (c.succ, j.succ) => γ x) 0 (B'.turnInv N (b * s)) :=
      isShifted_sum fun i _ => ((hN.neg).of_eq (by
        simp only [hbd, blockCol, blockRow, Bool.not_false, cond_false, cond_true, Nat.cast_add]
          at hr hpair ⊢
        linarith)).pow i
    have hP := hop (0, 1, 0, 0) (fun x => x c.succ = j.succ) (fun x => ¬ x c.succ = j.succ)
    have hW := hop (1, 0, 0, 1) (fun x => ¬ x c.succ = j.succ) (fun x => ¬ x c.succ = j.succ)
    refine hlin _ _ ?_ ?_ (ht.comp hP) (ht.comp ((hW.comp hP).smul hb))
    all_goals
      simp only [hbd, blockCol, blockRow, Bool.not_false, cond_false, cond_true] at hpair ⊢
      linarith
  · have hN := ((hop (1, 0, 1, 0) (fun x => ¬ x c.succ = j.succ)
      (fun x => ¬ x c.succ = j.succ)).comp (hop (0, 1, 0, 1) (fun x => ¬ x c.succ = j.succ)
      (fun x => ¬ x c.succ = j.succ))).smul (hb.mul hs)
    have ht : IsShifted (fun x : OffState (c.succ, j.succ) => γ x)
        (fun x : OffState (c.succ, j.succ) => γ x) 0 (B'.turnInv N (b * s)) :=
      isShifted_sum fun i _ => ((hN.neg).of_eq (by
        simp only [hbd, blockCol, blockRow, Bool.not_true, cond_false, cond_true, Nat.cast_add]
          at hr hpair ⊢
        linarith)).pow i
    have hP := hop (1, 0, 0, 0) (fun x => x c.succ = j.succ) (fun x => ¬ x c.succ = j.succ)
    have hW := hop (0, 1, 1, 0) (fun x => ¬ x c.succ = j.succ) (fun x => ¬ x c.succ = j.succ)
    refine hlin _ _ ?_ ?_ (ht.comp hP) (ht.comp ((hW.comp hP).smul hb))
    all_goals
      simp only [hbd, blockCol, blockRow, Bool.not_true, cond_false, cond_true] at hpair ⊢
      linarith

/-- **Destabilisation keeps the degrees**, the second summand of the pair being shifted. -/
theorem exists_destabEquiv_stateProj (S' : SignAssignment (n + 1)) {up : Bool}
    (hw : ∀ p, (w p).IsHomogeneous (d p))
    (hr : d (c.castSucc, blockRow j up) + d (c.succ, blockRow j up) = 2)
    (hγ : ∀ r : EmptyRectB (n + 1),
      γ r.tgt = γ r.src - 2 + 2 * cellDegree (fun p => (d p : ℤ)) r.rect.chain)
    {zi : MvPolynomial σ ℚ} (hz : zi * rowProd (c.succ, j.succ) w (blockRow j up) = 1) :
    ∃ (S : SignAssignment n) (e : LinearMap.HomotopyEquivalence
      ((weightedBoundary S (deletedWeight c j w up zi)).pairExtend (cutFirst c j w up)
        (cutSecond c j w up zi)) (weightedBoundary S' w)),
      ∀ k v, e.toMap (pairProj (d (blockCol c up, blockRow j up) : ℤ)
        (stateProj fun x => γ (insertPoint c.succ j.succ x) -
          (2 * (d (blockCol c up, blockRow j up) : ℤ) - 2)) k v) =
        stateProj γ k (e.toMap v) := by
  have hn : 2 ≤ n + 1 := by have := c.isLt; omega
  obtain ⟨S, T, hS, hS₁, -⟩ := exists_signAssignment_isSignRestriction_three n c.succ j.succ
  obtain ⟨F, hF⟩ := S'.exists_gauge T
  obtain ⟨N, e, hto, -⟩ := exists_blockDestabilisation c j T w hn hz
  refine ⟨S, blockEquivGrid c j S hF hS hS₁ hn rfl rfl rfl rfl e, fun k v => ?_⟩
  obtain ⟨v₁, v₂⟩ := v
  have hzi := isHomogeneous_of_isUnit (IsUnit.of_mul_eq_one _ hz)
  have hb : (w (blockCol c up, blockRow j (!up)) * zi).IsHomogeneous
      (d (blockCol c up, blockRow j (!up))) := by simpa using (hw _).mul hzi
  have hlift := isShifted_destabLift (c := c) (j := j) hn T up N hw hr hγ hb
    (hw (blockCol c (!up), blockRow j (!up)))
  simp only [blockEquivGrid, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    hto]
  set a := (2 * (d (blockCol c up, blockRow j up) : ℤ) - 2) with ha
  have h₀ := isShifted_gaugeStates (σ := σ) F γ k
  simp only [add_zero] at h₀
  refine Eq.trans (congrArg (gaugeStates F) ?_) (h₀ _).symm
  apply (splitEquiv (A := MvPolynomial σ ℚ) (c.succ, j.succ)).injective
  rw [stateProj_splitEquiv, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  simp only [pairProj_apply, ← ha, LinearEquiv.prodCongr_apply, BlockAlgebra.destabIncl,
    LinearMap.prod_apply, Function.prod_apply, LinearMap.snd_apply]
  have t₁ := stateProj_throughSigned (c := c) (j := j) γ (a := a) (fun x => rfl) k v₁
  have t₂ := stateProj_throughSigned (c := c) (j := j) γ (a := a) (fun x => rfl) (k - a) v₂
  rw [sub_add_cancel] at t₂
  rw [hlift, t₁, t₂]

end Degree

end Grid
