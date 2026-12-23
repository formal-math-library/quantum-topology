import Canon.Bridge.Proofs.Manifold3.TorusBundle.Necklace
import Canon.Bridge.Proofs.WRT.StarSurgery.LinkingForm
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.Inertia.ToQuadraticForm
import Canon.Lemmas.TorusBundle.Exponent
import Canon.Other.Proofs.Manifold.Surgery.Presentation

/-!
# The linking matrix of a necklace

The strand at `0` of a necklace links no ring and is framed zero, and the rings link as the
matrix of the necklace says, so the numbers of positive and negative directions of the linking
matrix differ by the signature of that matrix.

## Main results

* `Canon.SpatialFramedLink.IsNecklaceModel.linkingMatrix_apply`
* `Canon.SpatialFramedLink.IsNecklaceModel.sigma_eq`
-/

noncomputable section

open Finset

namespace Canon

namespace BraidGroup

variable {n : ℕ} {κ : Type*}

/-- A power of a squared band is pure and counts twice the power at its pair of labels. -/
theorem exists_pure_natBand_zpow {s t : ℕ} (hst : s < t) (ht : t < n) (e : ℤ) (f : Fin n → κ)
    (z : Sym2 κ) :
    ∃ g : pureBraidGroup n, (g : BraidGroup n) = natBand n s t ^ (2 * e) ∧
      (pureCrossingCount f z g).toAdd =
        2 * e * pairIndicator z (f ⟨s, hst.trans ht⟩) (f ⟨t, ht⟩) := by
  obtain ⟨g, hg, hb⟩ := WRT.exists_isBand_natBand_sq hst ht
  refine ⟨g ^ e, ?_, ?_⟩
  · rw [SubgroupClass.coe_zpow, hg, ← zpow_natCast, ← zpow_mul]
    rfl
  · rw [map_zpow, toAdd_zpow]
    show e * crossingCount (g : BraidGroup n) f z = _
    rw [crossingCount_band_labels hb]
    ring

/-- A product of powers of squared bands is pure and counts their sum. -/
theorem exists_pure_prod_natBand_zpow {α : Type*} (e : ℤ) (f : Fin n → κ) (z : Sym2 κ)
    (p q : α → Fin n) :
    ∀ l : List α, (∀ x ∈ l, p x < q x) →
      ∃ g : pureBraidGroup n,
        (g : BraidGroup n) = (l.map fun x => natBand n (p x) (q x) ^ (2 * e)).prod ∧
        (pureCrossingCount f z g).toAdd =
          (l.map fun x => 2 * e * pairIndicator z (f (p x)) (f (q x))).sum
  | [], _ => ⟨1, rfl, by rw [map_one]; rfl⟩
  | x :: l, h => by
    obtain ⟨g, hg, hg'⟩ := exists_pure_prod_natBand_zpow e f z p q l fun y hy =>
      h y (List.mem_cons_of_mem _ hy)
    obtain ⟨c, hc, hc'⟩ := exists_pure_natBand_zpow (h x List.mem_cons_self) (q x).2 e f z
    refine ⟨c * g, ?_, ?_⟩
    · rw [Subgroup.coe_mul, hc, hg, List.map_cons, List.prod_cons]
    · rw [map_mul, toAdd_mul, hc', hg', List.map_cons, List.sum_cons]

/-- The crossings of the braid of a necklace, counted by the labels: the clasps round the
necklace, their signs alternating. -/
theorem crossingCount_necklaceBraid {m : ℕ} (ε δ : ℤ) (f : Fin (2 * (m + 1) + 1) → κ)
    (z : Sym2 κ) :
    crossingCount (necklaceBraid (m + 1) ε δ) f z =
      2 * ∑ i : Fin (2 * m + 1 + 1),
        (-1) ^ (i : ℕ) * ε * pairIndicator z (f i.succ) (f (i + 1).succ) := by
  let fi : ℕ → Fin (2 * (m + 1) + 1) := fun i => if h : i < 2 * (m + 1) + 1 then ⟨i, h⟩ else 0
  have hfi : ∀ i, (h : i < 2 * (m + 1) + 1) → fi i = ⟨i, h⟩ := fun i h => dif_pos h
  obtain ⟨A, hA, hA'⟩ := exists_pure_prod_natBand_zpow ε f z
    (fun j => fi (2 * j + 1)) (fun j => fi (2 * j + 2)) (List.range (m + 1)) fun j hj => by
      have := List.mem_range.1 hj
      rw [hfi _ (by omega), hfi _ (by omega)]
      simp [Fin.lt_def]
  obtain ⟨B, hB, hB'⟩ := exists_pure_prod_natBand_zpow (-ε) f z
    (fun j => fi (2 * j + 2)) (fun j => fi (2 * j + 3)) (List.range m) fun j hj => by
      have := List.mem_range.1 hj
      rw [hfi _ (by omega), hfi _ (by omega)]
      simp [Fin.lt_def]
  obtain ⟨X, hX, hX'⟩ :=
    exists_pure_natBand_zpow (n := 2 * (m + 1) + 1) (Nat.zero_lt_one) (by omega) δ f z
  obtain ⟨Y, hY, hY'⟩ :=
    exists_pure_natBand_zpow (n := 2 * (m + 1) + 1) (s := 1) (t := 2 * (m + 1)) (by omega)
      (by omega) (-ε) f z
  have hcoe : necklaceBraid (m + 1) ε δ =
      ((A * B * (X * Y * X⁻¹) : pureBraidGroup (2 * (m + 1) + 1)) :
        BraidGroup (2 * (m + 1) + 1)) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, hA, hB, hX, hY, necklaceBraid,
      Nat.add_sub_cancel, mul_neg, zpow_neg]
    congr 1
    congr 1 <;> refine congrArg List.prod (List.map_congr_left fun j hj => ?_) <;>
      rw [List.mem_range] at hj <;> rw [hfi _ (by omega), hfi _ (by omega)]
  rw [hcoe]
  show (pureCrossingCount f z (A * B * (X * Y * X⁻¹))).toAdd = _
  simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, hA', hB', hX', hY']
  simp only [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  let h : ℕ → ℤ := fun i =>
    (-1) ^ i * ε * pairIndicator z (f (fi (i + 1))) (f (fi ((i + 1) % (2 * m + 1 + 1) + 1)))
  have hsum : ∑ i : Fin (2 * m + 1 + 1),
      (-1) ^ (i : ℕ) * ε * pairIndicator z (f i.succ) (f (i + 1).succ) =
        ∑ i ∈ range (2 * m + 1 + 1), h i := by
    rw [← Fin.sum_univ_eq_sum_range h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (i + 1).isLt
    simp only [h]
    have hmod := Nat.mod_lt ((i : ℕ) + 1) (by omega : 0 < 2 * m + 1 + 1)
    rw [hfi _ (by omega), hfi _ (by omega)]
    have e : ((i + 1 : Fin (2 * m + 1 + 1)) : ℕ) = ((i : ℕ) + 1) % (2 * m + 1 + 1) := by
      rw [Fin.val_add, Fin.val_one]
    exact congrArg₂ (fun u v => (-1) ^ (i : ℕ) * ε * pairIndicator z (f u) (f v)) (Fin.ext rfl)
      (Fin.ext (congrArg (· + 1) e))
  have hsplit : ∀ M : ℕ, ∑ i ∈ range (2 * M), h i =
      ∑ j ∈ range M, h (2 * j) + ∑ j ∈ range M, h (2 * j + 1) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
        Finset.sum_range_succ]
      ring
  have hlast : h (2 * m + 1) =
      -ε * pairIndicator z (f ⟨1, by omega⟩) (f ⟨2 * (m + 1), by omega⟩) := by
    simp only [h]
    rw [Nat.mod_self, hfi _ (by omega), hfi _ (by omega), pairIndicator_comm,
      Odd.neg_one_pow ⟨m, rfl⟩, neg_one_mul]
    rfl
  rw [hsum, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, hsplit,
    Finset.sum_range_succ (fun j => h (2 * j + 1)), hlast]
  have he : ∀ j ∈ range (m + 1),
      2 * ε * pairIndicator z (f (fi (2 * j + 1))) (f (fi (2 * j + 2))) = 2 * h (2 * j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [h]
    rw [Nat.mod_eq_of_lt (by omega : 2 * j + 1 < 2 * m + 1 + 1), pow_mul, neg_one_sq, one_pow]
    ring
  have ho : ∀ j ∈ range m,
      2 * -ε * pairIndicator z (f (fi (2 * j + 2))) (f (fi (2 * j + 3))) = 2 * h (2 * j + 1) := by
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [h]
    rw [Nat.mod_eq_of_lt (by omega : 2 * j + 1 + 1 < 2 * m + 1 + 1), Odd.neg_one_pow ⟨j, rfl⟩]
    ring
  rw [Finset.sum_congr rfl he, Finset.sum_congr rfl ho, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

end BraidGroup

namespace SpatialFramedLink.IsNecklaceModel

open BraidGroup

variable {L : SpatialFramedLink} {m : ℕ} {a : Fin (2 * (m + 1)) → ℤ} {ε δ : ℤ}
  {e : Fin (2 * (m + 1) + 1) ≃ Fin L.numComponents}

/-- **The linking matrix of a necklace:** the strand at `0` links nothing and the rings link by
the matrix of the necklace. -/
theorem linkingMatrix_apply (hL : L.IsNecklaceModel a ε δ e) :
    (∀ p, L.linkingMatrix (e 0) (e p) = 0) ∧
      ∀ i j : Fin (2 * m + 1 + 1), L.linkingMatrix (e i.succ) (e j.succ) =
        necklaceLinking (a : Fin (2 * m + 1 + 1) → ℤ) ε i j := by
  classical
  obtain ⟨φ, hφ, hcl⟩ := hL.1
  set F : SpatialFramedLink := ⟨L.toLink, φ, hφ⟩
  have key : ∀ x y, x ≠ y → L.linkingMatrix (e x) (e y) =
      ∑ i : Fin (2 * m + 1 + 1), (-1) ^ (i : ℕ) * ε *
        pairIndicator s(e x, e y) (e i.succ) (e (i + 1).succ) := by
    intro x y hxy
    have hne : e x ≠ e y := e.injective.ne hxy
    have hF : F.linkingMatrix (e x) (e y) = L.linkingMatrix (e x) (e y) := by
      simp only [SpatialFramedLink.linkingMatrix, dif_neg hne]
      rfl
    set z : Sym2 (Fin L.numComponents) := s(e x, e y)
    obtain ⟨w, hw⟩ := ofWord_surjective (necklaceBraid (m + 1) ε δ)
    have hcl' := hcl
    rw [← hw] at hcl'
    have hsum := hcl'.crossingLabelSum_eq (G := pairIndicator z) (pairIndicator_comm z) id
    rw [Function.id_comp, ← crossingCount_ofWord, hw, crossingCount_necklaceBraid] at hsum
    have hpick : ∑ j, ∑ l, F.linkingMatrix j l • pairIndicator z j l =
        2 * L.linkingMatrix (e x) (e y) := by
      rw [Finset.sum_eq_add (e x) (e y) hne
        (fun j _ hj => Finset.sum_eq_zero fun l _ => ?_)
        (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
      · rw [Finset.sum_eq_single (e y) (fun l _ hl => ?_) (fun h => absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single (e x) (fun l _ hl => ?_) (fun h => absurd (Finset.mem_univ _) h),
          two_mul (L.linkingMatrix (e x) (e y)), ← hF]
        · simp [pairIndicator, z, (F.isSymm_linkingMatrix.apply (e x) (e y))]
        · simp [pairIndicator, z, hl, hne.symm]
        · simp [pairIndicator, z, hl, hne]
      · simp [pairIndicator, z, hj.1, hj.2]
    simp only [id] at hsum
    exact mul_left_cancel₀ two_ne_zero (hsum.trans hpick).symm
  refine ⟨fun p => ?_, fun i j => ?_⟩
  · rcases eq_or_ne 0 p with rfl | hp
    · rw [SpatialFramedLink.linkingMatrix, dif_pos rfl, hL.2]
      rfl
    rw [key 0 p hp]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [pairIndicator, Fin.succ_ne_zero]
  · rw [necklaceLinking, Matrix.of_apply]
    split_ifs with hij
    · subst hij
      rw [SpatialFramedLink.linkingMatrix, dif_pos rfl, hL.2]
      rfl
    rw [key _ _ (mt (Fin.succ_injective _ ·) hij)]
    have hpair : ∀ u : Fin (2 * m + 1 + 1),
        pairIndicator s(e i.succ, e j.succ) (e u.succ) (e (u + 1).succ) =
          (if u = i then (if u + 1 = j then 1 else 0) else 0) +
            if u = j then (if u + 1 = i then 1 else 0) else 0 := by
      intro u
      simp only [pairIndicator, Sym2.eq_iff, e.injective.eq_iff, Fin.succ_inj]
      by_cases hu : u = i <;> by_cases hu' : u = j
      · exact absurd (hu.symm.trans hu') hij
      all_goals simp [hu, hu', hij, Ne.symm hij]
    have hedge : ∀ u v : Fin (2 * m + 1 + 1),
        necklaceEdge (2 * m + 1) ε u v = if u + 1 = v then (-1) ^ (u : ℕ) * ε else 0 := by
      intro u v
      simp only [necklaceEdge, Matrix.of_apply, Fin.ext_iff, Fin.val_add, Fin.val_one]
    simp only [hpair, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact (congrArg₂ (· + ·) (hedge i j) (hedge j i)).symm

/-- **The positive directions less the negative ones** of the linking matrix of a necklace are
the signature of the matrix of its rings. -/
theorem sigma_eq (hL : L.IsNecklaceModel a ε δ e) :
    (L.sigmaPos : ℤ) - L.sigmaNeg =
      ((necklaceLinking (a : Fin (2 * m + 1 + 1) → ℤ) ε).map (Int.cast : ℤ → ℝ)).signature := by
  classical
  have hs : (L.linkingMatrix.map (Int.cast : ℤ → ℝ)).IsSymm := L.isSymm_linkingMatrix.map _
  obtain ⟨hp, hn⟩ := Matrix.posInertia_eq_sigPos_toQuadraticForm _ hs
  rw [SpatialFramedLink.sigmaPos, SpatialFramedLink.sigmaNeg, IntegralForm.realForm, ← hp, ← hn,
    ← Matrix.signature]
  let g : Fin 1 ⊕ Fin (2 * m + 1 + 1) ≃ Fin (2 * (m + 1) + 1) :=
    { toFun := Sum.elim (fun _ => 0) Fin.succ
      invFun := Fin.cases (Sum.inl 0) Sum.inr
      left_inv := by
        rintro (x | x)
        · simp [Subsingleton.elim x 0]
        · simp
      right_inv := by intro x; refine Fin.cases ?_ (fun y => ?_) x <;> simp }
  rw [← Matrix.signature_submatrix_equiv (g.trans e)]
  obtain ⟨h0, hrings⟩ := hL.linkingMatrix_apply
  have hblock : (L.linkingMatrix.map (Int.cast : ℤ → ℝ)).submatrix (g.trans e) (g.trans e) =
      Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
        ((necklaceLinking (a : Fin (2 * m + 1 + 1) → ℤ) ε).map Int.cast) := by
    ext (x | x) (y | y)
    · simp [g, h0]
    · simp [g, h0]
    · simp [g, L.isSymm_linkingMatrix.apply (e 0) (e x.succ), h0]
    · simp [g, hrings]
  rw [hblock, Matrix.signature, Matrix.posInertia_fromBlocks_zero,
    Matrix.negInertia_fromBlocks_zero, ← Matrix.diagonal_zero, Matrix.posInertia_diagonal,
    Matrix.negInertia_diagonal, Matrix.signature]
  simp

end SpatialFramedLink.IsNecklaceModel

end Canon

end
