import Canon.FiniteTypeFoundations.LMOFunctor.Gaussian
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.SmallPairings
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.WickSubstantial
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Gaussian integration in two steps

A Gaussian along `T ⊕ S` whose block along `S` is invertible can be integrated along `S` first:
the result is Gaussian along `T` with the Schur complement, and its integral is the whole one.

## Main definitions and results

* `gaussianWeight L`: the weight `-L⁻¹`; `gaussianIntegralAlong_eq_wick`.
* `gaussianRemainder_block`, `gaussianIntegralAlong_block`: the first step.
* `isGaussianAlong_schur`, `gaussianIntegralAlong_iterate`: the result and the second step.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.GaussianParts Matrix

variable {C S T : Type}

namespace JacobiSeries

universe u

variable {k : Type u} [CommRing k] [Algebra ℚ k] {D : Type}

/-- A change of colours of an exponential of an element of degree one. -/
theorem recolour_exp_ofHomogeneous (f : C → D) (a : DiagramSpace.degreePart k C 1) :
    recolour k f (GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1 a)) =
      GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1
        ⟨DiagramSpace.recolour k f a.1, DiagramSpace.recolour_mem_degreePart f 1 a.1 a.2⟩) := by
  rw [recolour, GradedCompletion.map_exp]
  refine congrArg _ (GradedCompletion.ext fun d => ?_)
  rw [GradedCompletion.component_map, GradedCompletion.component_ofHomogeneous,
    GradedCompletion.component_ofHomogeneous]
  split_ifs <;> simp

/-- The exponential of a sum of elements of degree one. -/
theorem exp_ofHomogeneous_add (a b c : DiagramSpace.degreePart k C 1) (h : c.1 = a.1 + b.1) :
    GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1 c) =
      GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1 a) *
        GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1 b) := by
  rw [show c = a + b from Subtype.ext h, map_add, GradedCompletion.exp_add
    (by rw [GradedCompletion.component_ofHomogeneous, if_neg Nat.zero_ne_one])
    (by rw [GradedCompletion.component_ofHomogeneous, if_neg Nat.zero_ne_one]) (Commute.all _ _)]

/-- The struts of a symmetric block matrix: those of the two blocks and the links between. -/
theorem recolour_expStruts_fromBlocks [Fintype T] [Fintype S] (A : Matrix T T k)
    (B : Matrix T S k) (D : Matrix S S k) :
    recolour k (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr : T ⊕ S → (C ⊕ T) ⊕ S)
        (expStruts k (algebraMap ℚ k (1 / 2) • fromBlocks A B Bᵀ D)) =
      recolour k Sum.inr (expStruts k (algebraMap ℚ k (1 / 2) • D)) *
        (shiftExp (fun p : T × S => B p.1 p.2) Prod.snd (Sum.inr ∘ Prod.fst) *
          recolour k Sum.inl (recolour k Sum.inr (expStruts k (algebraMap ℚ k (1 / 2) • A)))) := by
  simp only [expStruts, shiftExp, recolour_exp_ofHomogeneous]
  rw [← exp_ofHomogeneous_add (c := ⟨_, add_mem (Subtype.prop _) (Subtype.prop _)⟩) (h := rfl),
    ← exp_ofHomogeneous_add (c := ⟨_, add_mem (Subtype.prop _) (Subtype.prop _)⟩) (h := rfl)]
  refine congrArg _ (congrArg _ (Subtype.ext ?_))
  have h2 : algebraMap ℚ k (1 / 2) + algebraMap ℚ k (1 / 2) = 1 := by
    rw [← map_add]; norm_num
  simp only [DiagramSpace.strutsOfMatrix, DiagramSpace.shiftStruts, map_sum, map_smul,
    DiagramSpace.recolour_strut, Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.smul_apply,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    transpose_apply, Function.comp_apply, Finset.sum_add_distrib, map_add, smul_eq_mul,
    Sum.elim_inl, Sum.elim_inr]
  have hBt : ∑ s, ∑ t, (algebraMap ℚ k (1 / 2) * B t s) •
        DiagramSpace.strut k (Sum.inr s : (C ⊕ T) ⊕ S) (Sum.inl (Sum.inr t)) =
      ∑ t, ∑ s, (algebraMap ℚ k (1 / 2) * B t s) •
        DiagramSpace.strut k (Sum.inl (Sum.inr t) : (C ⊕ T) ⊕ S) (Sum.inr s) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by
      rw [DiagramSpace.strut_comm]
  have hB : ∑ t, ∑ s, B t s •
        DiagramSpace.strut k (Sum.inr s : (C ⊕ T) ⊕ S) (Sum.inl (Sum.inr t)) =
      ∑ t, ∑ s, (algebraMap ℚ k (1 / 2) * B t s) •
          DiagramSpace.strut k (Sum.inl (Sum.inr t) : (C ⊕ T) ⊕ S) (Sum.inr s) +
        ∑ t, ∑ s, (algebraMap ℚ k (1 / 2) * B t s) •
          DiagramSpace.strut k (Sum.inl (Sum.inr t) : (C ⊕ T) ⊕ S) (Sum.inr s) := by
    simp only [← Finset.sum_add_distrib, ← add_smul, ← add_mul, h2, one_mul]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by
      rw [DiagramSpace.strut_comm]
  rw [hBt, hB]
  abel

end JacobiSeries

variable [Fintype S] [DecidableEq S]

/-- The weight `-L⁻¹` of a pair of integrated colours. -/
def gaussianWeight (L : Matrix S S ℚ) : Sym2 S → ℚ :=
  symEntry (-L⁻¹) id

/-- The weight at a pair of colours. -/
theorem gaussianWeight_mk {L : Matrix S S ℚ} (hL : L.IsSymm) (a b : S) :
    gaussianWeight L s(a, b) = -L⁻¹ a b := by
  have h : (-L⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_neg, Matrix.transpose_nonsing_inv, hL.eq]
  rw [gaussianWeight, symEntry_mk h]
  rfl

/-- **The integral is the gluing** of the remainder with the weight `-L⁻¹`. -/
theorem gaussianIntegralAlong_eq_wick {L : Matrix S S ℚ} (hL : L.IsSymm)
    (G : JacobiSeries ℚ (C ⊕ S)) :
    gaussianIntegralAlong L G = JacobiSeries.wick (gaussianWeight L) (gaussianRemainder L G) := by
  have h : JacobiSeries.halfWeight (gaussianWeight L) = (-1 / 2 : ℚ) • L⁻¹ := by
    ext a b
    simp [JacobiSeries.halfWeight, gaussianWeight_mk hL, neg_div]
  rw [gaussianIntegralAlong, JacobiSeries.wick, h]

omit [DecidableEq S] in
/-- Opposite exponentials of half the struts are inverse. -/
theorem recolour_expStruts_half_mul {D : Type} (f : S → D) (L : Matrix S S ℚ) :
    JacobiSeries.recolour ℚ f (JacobiSeries.expStruts ℚ ((-1 / 2 : ℚ) • L)) *
      JacobiSeries.recolour ℚ f (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L)) = 1 := by
  rw [← map_mul, SmallPairings.expStruts_mul_expStruts_neg _ _ (by rw [← add_smul]; norm_num),
    map_one]

omit [DecidableEq S] in
/-- A series is the Gaussian of its matrix times its remainder. -/
theorem expStruts_mul_gaussianRemainder (L : Matrix S S ℚ) (G : JacobiSeries ℚ (C ⊕ S)) :
    JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L)) *
      gaussianRemainder L G = G := by
  rw [gaussianRemainder, ← mul_assoc, mul_comm (JacobiSeries.recolour ℚ _ _),
    recolour_expStruts_half_mul, one_mul]

variable [Fintype T] [DecidableEq T] {A : Matrix T T ℚ} {B : Matrix T S ℚ} {D : Matrix S S ℚ}
  {G : JacobiSeries ℚ (C ⊕ (T ⊕ S))}

/-- The remainder along `T ⊕ S` with the colours in `T` counted among the kept ones. -/
def blockRemainder (A : Matrix T T ℚ) (B : Matrix T S ℚ) (D : Matrix S S ℚ)
    (G : JacobiSeries ℚ (C ⊕ (T ⊕ S))) : JacobiSeries ℚ ((C ⊕ T) ⊕ S) :=
  JacobiSeries.recolour ℚ (Equiv.sumAssoc C T S).symm
    (gaussianRemainder (fromBlocks A B Bᵀ D) G)

omit [DecidableEq S] [DecidableEq T] in
/-- **The remainder of the first step.** -/
theorem gaussianRemainder_block :
    gaussianRemainder D (JacobiSeries.recolour ℚ (Equiv.sumAssoc C T S).symm G) =
      JacobiSeries.shiftExp (fun p : T × S => B p.1 p.2) Prod.snd (Sum.inr ∘ Prod.fst) *
        (JacobiSeries.recolour ℚ Sum.inl
          (JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • A))) *
          blockRemainder A B D G) := by
  conv_lhs => rw [gaussianRemainder, ← expStruts_mul_gaussianRemainder (fromBlocks A B Bᵀ D) G,
    map_mul, JacobiSeries.recolour_recolour_apply]
  have hf : ⇑(Equiv.sumAssoc C T S).symm ∘ Sum.inr =
      (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr : T ⊕ S → (C ⊕ T) ⊕ S) := by
    funext z; rcases z with t | s <;> rfl
  have h := JacobiSeries.recolour_expStruts_fromBlocks (C := C) A B D
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
  rw [hf, h, ← mul_assoc, ← mul_assoc, recolour_expStruts_half_mul, one_mul, mul_assoc]
  rfl

variable (hG : IsGaussianAlong (fromBlocks A B Bᵀ D) G)
include hG

omit [DecidableEq S] [DecidableEq T] in
/-- The symmetry of the blocks. -/
theorem isSymm_blocks : A.IsSymm ∧ D.IsSymm :=
  let h := fun i j => hG.1.apply i j
  ⟨Matrix.IsSymm.ext fun i j => h (Sum.inl i) (Sum.inl j),
    Matrix.IsSymm.ext fun i j => h (Sum.inr i) (Sum.inr j)⟩

omit [DecidableEq S] [DecidableEq T] in
/-- The remainder has no strut inside the integrated colours. -/
theorem blockRemainder_mem :
    blockRemainder A B D G ∈ JacobiSeries.substantial ℚ
      (Sum.inl '' Set.range Sum.inr ∪ Set.range Sum.inr) := by
  refine JacobiSeries.recolour_mem_substantial _ ?_ hG.2
  rintro (c | t | s) <;> simp

omit [DecidableEq S] [DecidableEq T] in
/-- The Gaussian is Gaussian along the second set alone. -/
theorem isGaussianAlong_block :
    IsGaussianAlong D (JacobiSeries.recolour ℚ (Equiv.sumAssoc C T S).symm G) := by
  refine ⟨(isSymm_blocks hG).2, ?_⟩
  rw [gaussianRemainder_block (A := A) (B := B)]
  refine JacobiSeries.mul_mem_substantial (JacobiSeries.shiftExp_mem_substantial _ _ _)
    (JacobiSeries.mul_mem_substantial ?_
      (JacobiSeries.substantial_anti Set.subset_union_right (blockRemainder_mem hG)))
  refine JacobiSeries.recolour_mem_substantial (T := ∅) Sum.inl ?_
    (JacobiSeries.mem_substantial.mpr fun _ => DiagramSpace.mem_substantialPart_empty _)
  rintro z ⟨s, hs⟩
  simp at hs

variable [Fintype C]

/-- The linear change of colours of the first step. -/
def schurColours (B : Matrix T S ℚ) (D : Matrix S S ℚ) :
    (C ⊕ T) ⊕ S → (C ⊕ T) ⊕ S → ℚ :=
  DiagramSpace.shiftColours (gaussianWeight D) (fun p : T × S => B p.1 p.2) Prod.snd
    (Sum.inr ∘ Prod.fst)

omit [DecidableEq T] in
/-- **The first step**: the Gaussian of the Schur complement times a gluing. -/
theorem gaussianIntegralAlong_block :
    gaussianIntegralAlong D (JacobiSeries.recolour ℚ (Equiv.sumAssoc C T S).symm G) =
      JacobiSeries.recolour ℚ Sum.inr
          (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • (A - B * D⁻¹ * Bᵀ))) *
        JacobiSeries.wick (gaussianWeight D)
          (JacobiSeries.mix (schurColours B D) (blockRemainder A B D G)) := by
  have hP := JacobiSeries.substantial_anti Set.subset_union_right (blockRemainder_mem hG)
  rw [gaussianIntegralAlong_eq_wick (isSymm_blocks hG).2, gaussianRemainder_block (A := A) (B := B),
    mul_left_comm, JacobiSeries.wick_recolour_inl_mul _ _
      (JacobiSeries.mul_mem_substantial (JacobiSeries.shiftExp_mem_substantial _ _ _) hP),
    JacobiSeries.wick_shiftExp_mul _ _ _ _ hP, ← mul_assoc]
  refine congrArg (· * _) ?_
  rw [sub_eq_add_neg, smul_add, JacobiSeries.expStruts_add, map_mul]
  refine congrArg (JacobiSeries.recolour ℚ Sum.inr _ * ·) ?_
  rw [JacobiSeries.expStruts, JacobiSeries.recolour_exp_ofHomogeneous, JacobiSeries.shiftQuadExp]
  refine congrArg _ (congrArg _ (Subtype.ext ?_))
  simp only [DiagramSpace.strutsOfMatrix, DiagramSpace.shiftQuad, map_sum, map_smul,
    DiagramSpace.recolour_strut, Finset.smul_sum, smul_smul, Fintype.sum_prod_type,
    Function.comp_apply]
  refine Finset.sum_congr rfl fun t _ => Eq.trans Finset.sum_comm (Finset.sum_congr rfl fun t' _ => ?_)
  simp only [← Finset.sum_smul, gaussianWeight_mk (isSymm_blocks hG).2, Matrix.smul_apply,
    Matrix.neg_apply, Matrix.mul_apply, transpose_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_neg_distrib, Algebra.algebraMap_self, RingHom.id_apply]
  refine congrArg₂ (· • ·) ?_ rfl
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by ring

/-- The shifted remainder has no strut inside the integrated colours. -/
theorem mix_blockRemainder_mem :
    JacobiSeries.mix (schurColours B D) (blockRemainder A B D G) ∈ JacobiSeries.substantial ℚ
      (Sum.inl '' Set.range Sum.inr ∪ Set.range Sum.inr) := by
  refine JacobiSeries.mix_mem_substantial _ ?_ (blockRemainder_mem hG)
  rintro ((c | t) | s) hc d hd <;> simp at hc
  rcases d with (c' | t) | s <;> simp at hd <;>
    simp [schurColours, DiagramSpace.shiftColours, DiagramSpace.shiftMatrix]

omit [DecidableEq T] in
/-- The remainder of the result. -/
theorem gaussianRemainder_schur :
    gaussianRemainder (A - B * D⁻¹ * Bᵀ)
        (gaussianIntegralAlong D (JacobiSeries.recolour ℚ (Equiv.sumAssoc C T S).symm G)) =
      JacobiSeries.wick (gaussianWeight D)
        (JacobiSeries.mix (schurColours B D) (blockRemainder A B D G)) := by
  rw [gaussianIntegralAlong_block hG, gaussianRemainder, ← mul_assoc,
    recolour_expStruts_half_mul, one_mul]

/-- **The integral along one block is Gaussian** with the Schur complement. -/
theorem isGaussianAlong_schur :
    IsGaussianAlong (A - B * D⁻¹ * Bᵀ)
      (gaussianIntegralAlong D (JacobiSeries.recolour ℚ (Equiv.sumAssoc C T S).symm G)) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsSymm, transpose_sub, transpose_mul, transpose_mul, transpose_transpose,
      transpose_nonsing_inv, (isSymm_blocks hG).1.eq, (isSymm_blocks hG).2.eq, Matrix.mul_assoc]
  · rw [gaussianRemainder_schur hG]
    exact JacobiSeries.wick_mem_substantial _ (mix_blockRemainder_mem hG)

/-- **Integrating in two steps** gives the whole integral. -/
theorem gaussianIntegralAlong_iterate (hL : (fromBlocks A B Bᵀ D).det ≠ 0) (hD : D.det ≠ 0) :
    gaussianIntegralAlong (A - B * D⁻¹ * Bᵀ)
        (gaussianIntegralAlong D (JacobiSeries.recolour ℚ (Equiv.sumAssoc C T S).symm G)) =
      gaussianIntegralAlong (fromBlocks A B Bᵀ D) G := by
  set σ := A - B * D⁻¹ * Bᵀ with hσ
  set U : Matrix (T ⊕ S) (T ⊕ S) ℚ := fromBlocks 1 0 (-(D⁻¹ * Bᵀ)) 1 with hU
  have hσs : σ.IsSymm := (isGaussianAlong_schur hG).1
  have hDs := (isSymm_blocks hG).2
  have hDu : IsUnit D.det := isUnit_iff_ne_zero.mpr hD
  have hσu : IsUnit σ.det := by
    let := invertibleOfIsUnitDet D hDu
    rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv] at hL
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hL)
  have hR : JacobiSeries.recolour ℚ (Equiv.sumAssoc C T S)
      (JacobiSeries.mix (schurColours B D) (blockRemainder A B D G)) =
      JacobiSeries.mix (DiagramSpace.blockColours U)
        (gaussianRemainder (fromBlocks A B Bᵀ D) G) := by
    rw [JacobiSeries.recolour_mix, blockRemainder, JacobiSeries.mix_recolour]
    refine congrArg (fun M => JacobiSeries.mix M _) (funext fun z => funext fun z' => ?_)
    rcases z with c | t | s <;> rcases z' with c' | t' | s' <;>
      simp [schurColours, DiagramSpace.shiftColours, DiagramSpace.shiftMatrix, hU,
        DiagramSpace.blockColours, Pi.single_apply, Matrix.one_apply,
        Fintype.sum_prod_type, Matrix.mul_apply, gaussianWeight_mk hDs] <;>
      first
      | exact if_congr ⟨fun h => by simpa using h.symm, fun h => by simpa using h.symm⟩ rfl rfl
      | exact Finset.sum_congr rfl fun x _ => by
          rw [show D⁻¹ x _ = _ from hDs.inv.apply _ _, mul_comm]
      | (split_ifs <;> simp_all)
  have hRmem : JacobiSeries.recolour ℚ (Equiv.sumAssoc C T S)
      (JacobiSeries.mix (schurColours B D) (blockRemainder A B D G)) ∈
      JacobiSeries.substantial ℚ (Set.range Sum.inr) := by
    refine JacobiSeries.recolour_mem_substantial _ ?_ (mix_blockRemainder_mem hG)
    rintro ((c | t) | s) <;> simp
  rw [gaussianIntegralAlong_eq_wick hσs, gaussianRemainder_schur hG,
    JacobiSeries.wick_wick _ _ hRmem, hR, JacobiSeries.wick_mix_blockColours (U := (U : T ⊕ S → T ⊕ S → ℚ)) _ hG.2,
    gaussianIntegralAlong_eq_wick hG.1]
  refine congrArg (JacobiSeries.wick · _) ?_
  set W : Matrix (T ⊕ S) (T ⊕ S) ℚ := fromBlocks (-σ⁻¹) 0 0 (-D⁻¹) with hW
  have hblock : ∀ p q : T ⊕ S,
      DiagramSpace.blockWeight (gaussianWeight σ) (gaussianWeight D) s(p, q) = W p q := by
    intro p q
    rcases p with p | p <;> rcases q with q | q <;>
      simp [DiagramSpace.blockWeight, hW, gaussianWeight_mk hσs, gaussianWeight_mk hDs]
  have hinv : (fromBlocks A B Bᵀ D)⁻¹ = -(U * W * Uᵀ) := by
    refine inv_eq_right_inv ?_
    have hUt : Uᵀ = fromBlocks 1 (-(B * D⁻¹)) 0 1 := by
      rw [hU, fromBlocks_transpose]
      simp [transpose_nonsing_inv, hDs.eq]
    rw [mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, hW, hUt, fromBlocks_multiply,
      fromBlocks_multiply, fromBlocks_multiply, fromBlocks_neg, ← fromBlocks_one]
    simp [← Matrix.mul_assoc, mul_nonsing_inv _ hσu, mul_nonsing_inv _ hDu, ← sub_eq_add_neg,
      ← hσ]
  funext z
  induction z using Sym2.ind with
  | _ a b =>
    change ∑ p : (T ⊕ S) × (T ⊕ S), U a p.1 * U b p.2 *
      DiagramSpace.blockWeight (gaussianWeight σ) (gaussianWeight D) s(p.1, p.2) = _
    rw [gaussianWeight_mk hG.1, hinv, Matrix.neg_apply, neg_neg, Fintype.sum_prod_type,
      Matrix.mul_apply]
    simp only [hblock, Matrix.mul_apply, Finset.sum_mul, transpose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring

end FiniteTypeFoundations

end
