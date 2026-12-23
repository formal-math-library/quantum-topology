import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianIteration
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingQuad
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Gaussian integration commutes with the pairing

The pairing with a series substantial in the glued colours is a Gaussian integral along two
copies of them. Integrating in the two orders shows that integration along other colours of the
second series commutes with the pairing.

## Main definitions and results

* `gaussianIntegralAlong_recolour`: renaming the colours.
* `gaussianIntegralAlong_recolour_inl_mul`: a factor without integrated colours.
* `pairMatrix Q`, `pairGaussian x y`, `pairing_eq_gaussianIntegralAlong`: the pairing as an integral.
* `gaussianIntegralAlong_pairing`: integration passes through the pairing.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.GaussianParts Matrix

variable {C C' S S' T U : Type}

namespace JacobiSeries

universe u

variable {k : Type u} [CommRing k] [Algebra ℚ k] [Fintype S] [Fintype S']

/-- A change of colours passes through the gluing. -/
theorem wick_recolour (w : Sym2 S' → k) (f : C → C') (g : S → S') {P : JacobiSeries k (C ⊕ S)}
    (hP : P ∈ substantial k (Set.range Sum.inr)) :
    wick w (recolour k (Sum.map f g) P) = recolour k f (wick (fun z => w (z.map g)) P) := by
  have hP' : recolour k (Sum.map f g) P ∈ substantial k (Set.range Sum.inr) :=
    recolour_mem_substantial _ (by rintro (c | s) ⟨a, ha⟩ <;> simp at ha ⊢) hP
  refine GradedCompletion.ext fun n => ?_
  rw [component_wick w hP' (Nat.lt_succ_self (4 * n)), truncation_recolour,
    show (Sum.map f g : C ⊕ S → C' ⊕ S') = Sum.map id g ∘ Sum.map f id from
      (funext fun z => by rcases z with z | z <;> rfl),
    ← DiagramSpace.recolour_recolour_apply, DiagramSpace.wick_recolour_right,
    DiagramSpace.wick_recolour_left, DiagramSpace.degreeProj_recolour,
    ← component_wick _ hP (Nat.lt_succ_self (4 * n))]
  exact (GradedCompletion.component_map _ _ _ _).symm

/-- A change of colours of an exponential of struts by a bijection. -/
theorem recolour_expStruts (e : S ≃ S') (A : Matrix S S k) :
    recolour k e (expStruts k A) = expStruts k (A.submatrix e.symm e.symm) := by
  rw [expStruts, recolour_exp_ofHomogeneous, expStruts]
  refine congrArg _ (congrArg _ (Subtype.ext ?_))
  simp only [DiagramSpace.strutsOfMatrix, map_sum, map_smul, DiagramSpace.recolour_strut]
  exact Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => by simp

end JacobiSeries

variable [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']

omit [DecidableEq S] [DecidableEq S'] in
/-- The remainder after renaming the colours. -/
theorem gaussianRemainder_recolour (L : Matrix S' S' ℚ) (f : C → C') (e : S ≃ S')
    (G : JacobiSeries ℚ (C ⊕ S)) :
    gaussianRemainder L (JacobiSeries.recolour ℚ (Sum.map f e) G) =
      JacobiSeries.recolour ℚ (Sum.map f e) (gaussianRemainder (L.submatrix e e) G) := by
  have h : JacobiSeries.recolour ℚ e (JacobiSeries.expStruts ℚ ((-1 / 2 : ℚ) • L.submatrix e e)) =
      JacobiSeries.expStruts ℚ ((-1 / 2 : ℚ) • L) := by
    rw [JacobiSeries.recolour_expStruts]
    congr 1
    ext i j
    simp
  rw [gaussianRemainder, gaussianRemainder, map_mul, ← h, JacobiSeries.recolour_recolour_apply,
    JacobiSeries.recolour_recolour_apply]
  rfl

omit [DecidableEq S] [DecidableEq S'] in
/-- Renaming keeps Gaussians. -/
theorem IsGaussianAlong.recolour {L : Matrix S' S' ℚ} (f : C → C') (e : S ≃ S')
    {G : JacobiSeries ℚ (C ⊕ S)} (h : IsGaussianAlong (L.submatrix e e) G) :
    IsGaussianAlong L (JacobiSeries.recolour ℚ (Sum.map f e) G) := by
  refine ⟨Matrix.IsSymm.ext fun i j => by simpa using h.1.apply (e.symm i) (e.symm j), ?_⟩
  rw [gaussianRemainder_recolour]
  exact JacobiSeries.recolour_mem_substantial _
    (by rintro (c | s) ⟨a, ha⟩ <;> simp at ha ⊢) h.2

/-- **The integral after renaming the colours.** -/
theorem gaussianIntegralAlong_recolour {L : Matrix S' S' ℚ} (f : C → C') (e : S ≃ S')
    {G : JacobiSeries ℚ (C ⊕ S)} (h : IsGaussianAlong (L.submatrix e e) G) :
    gaussianIntegralAlong L (JacobiSeries.recolour ℚ (Sum.map f e) G) =
      JacobiSeries.recolour ℚ f (gaussianIntegralAlong (L.submatrix e e) G) := by
  rw [gaussianIntegralAlong_eq_wick (h.recolour f e).1, gaussianIntegralAlong_eq_wick h.1,
    gaussianRemainder_recolour, JacobiSeries.wick_recolour _ _ _ h.2]
  refine congrArg (fun w => JacobiSeries.recolour ℚ f (JacobiSeries.wick w _)) (funext fun z => ?_)
  induction z using Sym2.ind with
  | _ a b =>
    rw [Sym2.map_mk, gaussianWeight_mk (h.recolour f e).1, gaussianWeight_mk h.1,
      Matrix.inv_submatrix_equiv]
    rfl

omit [DecidableEq S] in
/-- A factor without integrated colours keeps a Gaussian. -/
theorem IsGaussianAlong.recolour_inl_mul {L : Matrix S S ℚ} (z : JacobiSeries ℚ C)
    {G : JacobiSeries ℚ (C ⊕ S)} (h : IsGaussianAlong L G) :
    IsGaussianAlong L (JacobiSeries.recolour ℚ Sum.inl z * G) := by
  refine ⟨h.1, ?_⟩
  rw [gaussianRemainder, mul_left_comm]
  refine JacobiSeries.mul_mem_substantial ?_ h.2
  exact JacobiSeries.recolour_mem_substantial (T := ∅) Sum.inl
    (by rintro c ⟨s, hs⟩; simp at hs)
    (JacobiSeries.mem_substantial.mpr fun _ => DiagramSpace.mem_substantialPart_empty _)

/-- **A factor without integrated colours** passes through the integral. -/
theorem gaussianIntegralAlong_recolour_inl_mul {L : Matrix S S ℚ} (z : JacobiSeries ℚ C)
    {G : JacobiSeries ℚ (C ⊕ S)} (h : IsGaussianAlong L G) :
    gaussianIntegralAlong L (JacobiSeries.recolour ℚ Sum.inl z * G) =
      z * gaussianIntegralAlong L G := by
  rw [gaussianIntegralAlong_eq_wick h.1, gaussianIntegralAlong_eq_wick h.1, gaussianRemainder,
    mul_left_comm]
  exact JacobiSeries.wick_recolour_inl_mul _ _ h.2

variable [Fintype U] [DecidableEq U]

/-- The matrix on two copies of `U` along which a pairing is an integral. -/
def pairMatrix (Q : Matrix U U ℚ) : Matrix (U ⊕ U) (U ⊕ U) ℚ :=
  fromBlocks 0 (-1) (-1) Q

/-- The matrix of a pairing has its inverse. -/
theorem pairMatrix_mul (Q : Matrix U U ℚ) :
    pairMatrix Q * fromBlocks (-Q) (-1) (-1) 0 = 1 := by
  rw [pairMatrix, fromBlocks_multiply, ← fromBlocks_one]
  simp

/-- The integrand of a pairing as an integral. -/
def pairGaussian (x : JacobiSeries ℚ (C ⊕ U)) (y : JacobiSeries ℚ (C' ⊕ U)) :
    JacobiSeries ℚ ((C ⊕ C') ⊕ (U ⊕ U)) :=
  JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • pairMatrix 0)) *
    (JacobiSeries.recolour ℚ DiagramSpace.pairingInl x *
      JacobiSeries.recolour ℚ DiagramSpace.pairingInr y)

variable {Q : Matrix U U ℚ} {x : JacobiSeries ℚ (C ⊕ U)} {y : JacobiSeries ℚ (C' ⊕ U)}

/-- The remainder of the integrand of a pairing. -/
theorem gaussianRemainder_pairGaussian :
    gaussianRemainder (pairMatrix Q) (pairGaussian x y) =
      JacobiSeries.recolour ℚ DiagramSpace.pairingInl x *
        JacobiSeries.recolour ℚ DiagramSpace.pairingInr (gaussianRemainder Q y) := by
  have hQ : ∀ c : ℚ, c • pairMatrix Q = c • fromBlocks (0 : Matrix U U ℚ) 0 0 Q +
      c • pairMatrix 0 := fun c => by
    rw [← smul_add, pairMatrix, pairMatrix, fromBlocks_add]
    simp
  have hinr : JacobiSeries.expStruts ℚ ((-1 / 2 : ℚ) • fromBlocks (0 : Matrix U U ℚ) 0 0 Q) =
      JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ ((-1 / 2 : ℚ) • Q)) := by
    rw [JacobiSeries.expStruts, JacobiSeries.expStruts, JacobiSeries.recolour_exp_ofHomogeneous]
    refine congrArg _ (congrArg _ (Subtype.ext ?_))
    simp [DiagramSpace.strutsOfMatrix, Fintype.sum_sum_type, DiagramSpace.recolour_strut,
      fromBlocks]
  rw [gaussianRemainder, gaussianRemainder, pairGaussian, hQ, JacobiSeries.expStruts_add, map_mul,
    map_mul (JacobiSeries.recolour ℚ DiagramSpace.pairingInr), hinr,
    JacobiSeries.recolour_recolour_apply, JacobiSeries.recolour_recolour_apply]
  rw [mul_assoc, ← mul_assoc (JacobiSeries.recolour ℚ _ (JacobiSeries.expStruts ℚ _))
    (JacobiSeries.recolour ℚ _ (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • pairMatrix 0))),
    recolour_expStruts_half_mul, one_mul, mul_left_comm]
  rfl

variable (hx : x ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr)) (hy : IsGaussianAlong Q y)
include hx hy

/-- The integrand of a pairing is Gaussian. -/
theorem isGaussianAlong_pairGaussian : IsGaussianAlong (pairMatrix Q) (pairGaussian x y) := by
  refine ⟨?_, ?_⟩
  · rw [pairMatrix]
    exact Matrix.IsSymm.fromBlocks Matrix.isSymm_zero (by simp) hy.1
  · rw [gaussianRemainder_pairGaussian]
    refine JacobiSeries.mul_mem_substantial (JacobiSeries.recolour_mem_substantial _ ?_ hx)
      (JacobiSeries.recolour_mem_substantial _ ?_ hy.2) <;>
    · rintro (c | s) ⟨a, ha⟩ <;> simp [DiagramSpace.pairingInl, DiagramSpace.pairingInr] at ha ⊢

variable [Fintype C] [Fintype C']

/-- **The pairing is a Gaussian integral** along two copies of the glued colours. -/
theorem pairing_eq_gaussianIntegralAlong :
    JacobiSeries.pairing ℚ C C' U x y =
      gaussianIntegralAlong (pairMatrix Q) (pairGaussian x y) := by
  have hG := isGaussianAlong_pairGaussian hx hy
  have hw : gaussianWeight (pairMatrix Q) = DiagramSpace.quadWeight (symEntry Q id) := by
    funext z
    induction z using Sym2.ind with
    | _ a b =>
      rw [gaussianWeight_mk hG.1, inv_eq_right_inv (pairMatrix_mul Q)]
      rcases a with a | a <;> rcases b with b | b <;>
        simp [DiagramSpace.quadWeight, DiagramSpace.crossWeight_mk, symEntry_mk hy.1,
          Matrix.one_apply, eq_comm]
  have hh : JacobiSeries.halfWeight (symEntry Q id) = (1 / 2 : ℚ) • Q := by
    ext i j
    simp [JacobiSeries.halfWeight, symEntry_mk hy.1]
  rw [gaussianIntegralAlong_eq_wick hG.1, gaussianRemainder_pairGaussian, hw,
    ← JacobiSeries.pairing_expQuad_mul _ hx hy.2, hh, expStruts_mul_gaussianRemainder]

omit hx hy

variable [Fintype T] [DecidableEq T] {L : Matrix T T ℚ} {B : Matrix T U ℚ}

/-- The integrand of a pairing whose second series has the further colours `T`. -/
def pairParamGaussian (x : JacobiSeries ℚ (C ⊕ U)) (y : JacobiSeries ℚ (C' ⊕ (T ⊕ U))) :
    JacobiSeries ℚ ((C ⊕ C') ⊕ (T ⊕ (U ⊕ U))) :=
  JacobiSeries.recolour ℚ (Sum.inr ∘ Sum.inr)
      (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • pairMatrix 0)) *
    (JacobiSeries.recolour ℚ (Sum.map Sum.inl (Sum.inr ∘ Sum.inl)) x *
      JacobiSeries.recolour ℚ (Sum.map Sum.inr (Sum.map id Sum.inr)) y)

variable {y : JacobiSeries ℚ (C' ⊕ (T ⊕ U))}

omit [Fintype C] [Fintype C'] [DecidableEq T] in
/-- The integrand with further colours is Gaussian along all of them. -/
theorem isGaussianAlong_pairParamGaussian
    (hx : x ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr))
    (hy : IsGaussianAlong (fromBlocks L B Bᵀ Q) y) :
    IsGaussianAlong (fromBlocks L (fromCols (0 : Matrix T U ℚ) B)
      (fromCols (0 : Matrix T U ℚ) B)ᵀ (pairMatrix Q)) (pairParamGaussian x y) := by
  obtain ⟨hLs, hQs⟩ := isSymm_blocks hy
  refine ⟨Matrix.IsSymm.fromBlocks hLs rfl ?_, ?_⟩
  · rw [pairMatrix]
    exact Matrix.IsSymm.fromBlocks Matrix.isSymm_zero (by simp) hQs
  let ι : T ⊕ U → T ⊕ (U ⊕ U) := Sum.map id Sum.inr
  have hsplit : ∀ c : ℚ, JacobiSeries.expStruts ℚ (c • fromBlocks L (fromCols (0 : Matrix T U ℚ) B)
        (fromCols (0 : Matrix T U ℚ) B)ᵀ (pairMatrix Q)) =
      JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ (c • pairMatrix 0)) *
        JacobiSeries.recolour ℚ ι (JacobiSeries.expStruts ℚ (c • fromBlocks L B Bᵀ Q)) := by
    intro c
    rw [JacobiSeries.expStruts, JacobiSeries.expStruts, JacobiSeries.expStruts,
      JacobiSeries.recolour_exp_ofHomogeneous, JacobiSeries.recolour_exp_ofHomogeneous]
    refine JacobiSeries.exp_ofHomogeneous_add _ _ _ ?_
    simp [DiagramSpace.strutsOfMatrix, Fintype.sum_sum_type, DiagramSpace.recolour_strut, ι,
      pairMatrix, fromBlocks, fromCols, Finset.sum_add_distrib, mul_neg]
    abel
  rw [show gaussianRemainder _ (pairParamGaussian x y) =
      JacobiSeries.recolour ℚ (Sum.map Sum.inl (Sum.inr ∘ Sum.inl)) x *
        JacobiSeries.recolour ℚ (Sum.map Sum.inr ι)
          (gaussianRemainder (fromBlocks L B Bᵀ Q) y) by
    rw [gaussianRemainder, hsplit, map_mul, JacobiSeries.recolour_recolour_apply,
      JacobiSeries.recolour_recolour_apply, pairParamGaussian, gaussianRemainder, map_mul,
      JacobiSeries.recolour_recolour_apply, mul_mul_mul_comm, recolour_expStruts_half_mul,
      one_mul, mul_left_comm]
    rfl]
  refine JacobiSeries.mul_mem_substantial (JacobiSeries.recolour_mem_substantial _ ?_ hx)
    (JacobiSeries.recolour_mem_substantial _ ?_ hy.2) <;>
  · rintro (c | s) ⟨a, ha⟩ <;> simp at ha ⊢

omit [DecidableEq T] in
/-- Integrating the glued colours first gives the pairing with the further colours kept. -/
theorem gaussianIntegralAlong_pairParamGaussian
    (hx : x ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr))
    (hy : IsGaussianAlong Q (JacobiSeries.recolour ℚ (Equiv.sumAssoc C' T U).symm y)) :
    gaussianIntegralAlong (pairMatrix Q)
        (JacobiSeries.recolour ℚ (Equiv.sumAssoc (C ⊕ C') T (U ⊕ U)).symm
          (pairParamGaussian x y)) =
      JacobiSeries.recolour ℚ (Equiv.sumAssoc C C' T).symm
        (JacobiSeries.pairing ℚ C (C' ⊕ T) U x
          (JacobiSeries.recolour ℚ (Equiv.sumAssoc C' T U).symm y)) := by
  let eC : C ⊕ (C' ⊕ T) → (C ⊕ C') ⊕ T := (Equiv.sumAssoc C C' T).symm
  have hFU : JacobiSeries.recolour ℚ (Equiv.sumAssoc (C ⊕ C') T (U ⊕ U)).symm
      (pairParamGaussian x y) = JacobiSeries.recolour ℚ (Sum.map eC (Equiv.refl (U ⊕ U)))
        (pairGaussian x (JacobiSeries.recolour ℚ (Equiv.sumAssoc C' T U).symm y)) := by
    rw [pairParamGaussian, pairGaussian]
    simp only [map_mul, JacobiSeries.recolour_recolour_apply]
    congr 2 <;> first
      | (refine congrArg (fun f => JacobiSeries.recolour ℚ f _) (funext fun z => ?_)
         rcases z with z | z <;> rfl)
      | (refine congrArg (fun f => JacobiSeries.recolour ℚ f _) (funext fun z => ?_)
         rcases z with z | z | z <;> rfl)
  have hg : IsGaussianAlong ((pairMatrix Q).submatrix (Equiv.refl _) (Equiv.refl _))
      (pairGaussian x (JacobiSeries.recolour ℚ (Equiv.sumAssoc C' T U).symm y)) :=
    isGaussianAlong_pairGaussian hx hy
  rw [hFU, gaussianIntegralAlong_recolour eC (Equiv.refl _) hg]
  exact congrArg _ (pairing_eq_gaussianIntegralAlong hx hy).symm

omit [Fintype U] [DecidableEq U] [Fintype C] [Fintype C'] [Fintype T] [DecidableEq T] in
/-- The series with its two sets of colours exchanged. -/
theorem recolour_sumAssoc_sumComm (y : JacobiSeries ℚ (C' ⊕ (T ⊕ U))) :
    JacobiSeries.recolour ℚ (Equiv.sumAssoc C' U T).symm
        (JacobiSeries.recolour ℚ (Sum.map id (Equiv.sumComm U T).symm) y) =
      JacobiSeries.recolour ℚ (Sum.elim (Sum.inl ∘ Sum.inl)
        (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))) y := by
  rw [JacobiSeries.recolour_recolour_apply]
  exact congrArg (fun f => JacobiSeries.recolour ℚ f y)
    (funext fun z => by rcases z with z | z | z <;> rfl)

omit [DecidableEq U] [Fintype C] [Fintype C'] [DecidableEq T] in
/-- A Gaussian along two sets of colours is one with the sets exchanged. -/
theorem IsGaussianAlong.swap (hy : IsGaussianAlong (fromBlocks L B Bᵀ Q) y) :
    IsGaussianAlong (fromBlocks Q Bᵀ Bᵀᵀ L)
      (JacobiSeries.recolour ℚ (Sum.map id (Equiv.sumComm U T).symm) y) := by
  refine IsGaussianAlong.recolour id (Equiv.sumComm U T).symm ?_
  have h : (fromBlocks Q Bᵀ Bᵀᵀ L).submatrix (Equiv.sumComm U T).symm (Equiv.sumComm U T).symm =
      fromBlocks L B Bᵀ Q := by
    simp
  rwa [h]

/-- Integrating the further colours first gives the pairing with the integral. -/
theorem gaussianIntegralAlong_pairParamGaussian_swap (hL : L.det ≠ 0)
    (hx : x ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr))
    (hy : IsGaussianAlong (fromBlocks L B Bᵀ Q) y) :
    gaussianIntegralAlong (fromBlocks L (fromCols (0 : Matrix T U ℚ) B)
        (fromCols (0 : Matrix T U ℚ) B)ᵀ (pairMatrix Q)) (pairParamGaussian x y) =
      JacobiSeries.pairing ℚ C C' U x (gaussianIntegralAlong L
        (JacobiSeries.recolour ℚ (Sum.elim (Sum.inl ∘ Sum.inl)
          (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))) y)) := by
  rw [← recolour_sumAssoc_sumComm]
  set B₂ := fromCols (0 : Matrix T U ℚ) B with hB₂
  set y₁ := JacobiSeries.recolour ℚ (Sum.map id (Equiv.sumComm U T).symm) y with hy₁
  let sw : (U ⊕ U) ⊕ T ≃ T ⊕ (U ⊕ U) := Equiv.sumComm _ T
  set F₁ := JacobiSeries.recolour ℚ (Sum.map id sw.symm) (pairParamGaussian x y) with hF₁
  have hN := (isGaussianAlong_pairParamGaussian hx hy).swap
  change IsGaussianAlong (fromBlocks (pairMatrix Q) B₂ᵀ B₂ᵀᵀ L) F₁ at hN
  have hsw : (fromBlocks (pairMatrix Q) B₂ᵀ B₂ᵀᵀ L).submatrix sw.symm sw.symm =
      fromBlocks L B₂ B₂ᵀ (pairMatrix Q) := by
    simp [sw]
  have hσ : pairMatrix Q - B₂ᵀ * L⁻¹ * B₂ᵀᵀ = pairMatrix (Q - Bᵀ * L⁻¹ * Bᵀᵀ) := by
    rw [transpose_transpose, hB₂, transpose_fromCols, fromRows_mul, fromRows_mul_fromCols,
      transpose_transpose, pairMatrix, pairMatrix, sub_eq_add_neg, fromBlocks_neg,
      fromBlocks_add]
    simp [sub_eq_add_neg]
  have hdN : (fromBlocks (pairMatrix Q) B₂ᵀ B₂ᵀᵀ L).det ≠ 0 := by
    let := invertibleOfIsUnitDet L (isUnit_iff_ne_zero.mpr hL)
    rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv, hσ]
    exact mul_ne_zero hL (Matrix.isUnit_det_of_right_inverse (pairMatrix_mul _)).ne_zero
  let eT : (C' ⊕ U) ⊕ T → ((C ⊕ C') ⊕ (U ⊕ U)) ⊕ T :=
    Sum.map DiagramSpace.pairingInr (Equiv.refl T)
  have hF₁T : JacobiSeries.recolour ℚ (Equiv.sumAssoc (C ⊕ C') (U ⊕ U) T).symm F₁ =
      JacobiSeries.recolour ℚ Sum.inl
          (JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • pairMatrix 0)) *
            JacobiSeries.recolour ℚ DiagramSpace.pairingInl x) *
        JacobiSeries.recolour ℚ eT (JacobiSeries.recolour ℚ (Equiv.sumAssoc C' U T).symm y₁) := by
    rw [hF₁, pairParamGaussian, hy₁]
    simp only [map_mul, JacobiSeries.recolour_recolour_apply]
    rw [← mul_assoc]
    congr 2 <;> first
      | rfl
      | (refine congrArg (JacobiSeries.recolour ℚ) (funext fun z => ?_)
         rcases z with z | z <;> rfl)
      | (refine congrArg (JacobiSeries.recolour ℚ) (funext fun z => ?_)
         rcases z with z | z | z <;> rfl)
      | (refine congrArg (fun f => JacobiSeries.recolour ℚ f _) (funext fun z => ?_)
         rcases z with z | z <;> rfl)
  have hyT : IsGaussianAlong (L.submatrix (Equiv.refl T) (Equiv.refl T))
      (JacobiSeries.recolour ℚ (Equiv.sumAssoc C' U T).symm y₁) :=
    isGaussianAlong_block hy.swap
  have hint : gaussianIntegralAlong L
      (JacobiSeries.recolour ℚ (Equiv.sumAssoc (C ⊕ C') (U ⊕ U) T).symm F₁) =
      pairGaussian x (gaussianIntegralAlong L
        (JacobiSeries.recolour ℚ (Equiv.sumAssoc C' U T).symm y₁)) := by
    rw [hF₁T, gaussianIntegralAlong_recolour_inl_mul _ (hyT.recolour _ (Equiv.refl T)),
      gaussianIntegralAlong_recolour _ (Equiv.refl T) hyT,
      show L.submatrix (Equiv.refl T) (Equiv.refl T) = L from rfl, pairGaussian, mul_assoc]
  have h := gaussianIntegralAlong_iterate hN hdN hL
  rw [hσ, hint, ← pairing_eq_gaussianIntegralAlong hx (isGaussianAlong_schur hy.swap)] at h
  rw [h, hF₁, gaussianIntegralAlong_recolour id sw.symm (by
      rw [hsw]; exact isGaussianAlong_pairParamGaussian hx hy),
    hsw, JacobiSeries.recolour_id_apply]

/-- A series substantial in the glued colours paired with a Gaussian along `T ⊕ U` is Gaussian
along `T` with the same matrix. -/
theorem isGaussianAlong_pairing (hx : x ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr))
    (hy : IsGaussianAlong (fromBlocks L B Bᵀ Q) y) :
    IsGaussianAlong L (JacobiSeries.recolour ℚ (Equiv.sumAssoc C C' T).symm
        (JacobiSeries.pairing ℚ C (C' ⊕ T) U x
          (JacobiSeries.recolour ℚ (Equiv.sumAssoc C' T U).symm y))) := by
  have hσ : L - fromCols (0 : Matrix T U ℚ) B * (pairMatrix Q)⁻¹ *
      (fromCols (0 : Matrix T U ℚ) B)ᵀ = L := by
    rw [inv_eq_right_inv (pairMatrix_mul Q), transpose_fromCols, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows]
    simp
  have h := isGaussianAlong_schur (isGaussianAlong_pairParamGaussian hx hy)
  rwa [hσ, gaussianIntegralAlong_pairParamGaussian hx (isGaussianAlong_block hy)] at h

/-- **Integration passes through a pairing**: a series substantial in the glued colours paired
with a Gaussian along `T ⊕ U` is Gaussian along `T` with the same matrix, and its integral is the
pairing with the integral. -/
theorem gaussianIntegralAlong_pairing (hL : L.det ≠ 0)
    (hx : x ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr))
    (hy : IsGaussianAlong (fromBlocks L B Bᵀ Q) y) :
    IsGaussianAlong L (JacobiSeries.recolour ℚ (Equiv.sumAssoc C C' T).symm
        (JacobiSeries.pairing ℚ C (C' ⊕ T) U x
          (JacobiSeries.recolour ℚ (Equiv.sumAssoc C' T U).symm y))) ∧
      gaussianIntegralAlong L (JacobiSeries.recolour ℚ (Equiv.sumAssoc C C' T).symm
        (JacobiSeries.pairing ℚ C (C' ⊕ T) U x
          (JacobiSeries.recolour ℚ (Equiv.sumAssoc C' T U).symm y))) =
      JacobiSeries.pairing ℚ C C' U x (gaussianIntegralAlong L
        (JacobiSeries.recolour ℚ (Sum.elim (Sum.inl ∘ Sum.inl)
          (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))) y)) := by
  have hN := isGaussianAlong_pairParamGaussian hx hy
  have hA := gaussianIntegralAlong_pairParamGaussian hx (isGaussianAlong_block hy)
  have hσ : L - fromCols (0 : Matrix T U ℚ) B * (pairMatrix Q)⁻¹ *
      (fromCols (0 : Matrix T U ℚ) B)ᵀ = L := by
    rw [inv_eq_right_inv (pairMatrix_mul Q), transpose_fromCols, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows]
    simp
  have hdP : (pairMatrix Q).det ≠ 0 :=
    (Matrix.isUnit_det_of_right_inverse (pairMatrix_mul Q)).ne_zero
  have hdN : (fromBlocks L (fromCols (0 : Matrix T U ℚ) B) (fromCols (0 : Matrix T U ℚ) B)ᵀ
      (pairMatrix Q)).det ≠ 0 := by
    let := invertibleOfIsUnitDet (pairMatrix Q) (isUnit_iff_ne_zero.mpr hdP)
    rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv, hσ]
    exact mul_ne_zero hdP hL
  refine ⟨isGaussianAlong_pairing hx hy, ?_⟩
  have h₂ := gaussianIntegralAlong_iterate hN hdN hdP
  rw [hσ, hA] at h₂
  rw [h₂, gaussianIntegralAlong_pairParamGaussian_swap hL hx hy]

end FiniteTypeFoundations

end
