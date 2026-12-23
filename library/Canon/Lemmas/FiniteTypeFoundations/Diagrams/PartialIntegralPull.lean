import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianChange
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PartialIntegral
import Canon.Lemmas.FiniteTypeFoundations.Join.Cabling

/-!
# Cabling commutes with integrating

On lifts a cabling replaces every colour by the sum of its copies. A kept colour only gets kept
copies; an integrated colour `s` that is its own copy may get kept copies as well, and then the
translation rule removes them from the remainder, so the integral is the cabled one.

## Main definitions and results

* `FiniteTypeFoundations.ofOpenSeries_canonicalLift_pull`: the lift of a cabled series.
* `FiniteTypeFoundations.JacobiSeries.wick_mix_leftColours`: a change of the kept colours passes
  the gluing.
* `FiniteTypeFoundations.IntegratesTo.pull`: cabling commutes with integrating.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Matrix StrandChord

universe u

variable {C C' D E S : Type}

namespace DiagramSpace

variable {k : Type u} [CommRing k] [Fintype D] [Fintype E]

/-- Two linear changes of colours make the change by the product of their matrices. -/
theorem mix_mix (M : C → D → k) (N : D → E → k) (x : DiagramSpace k C) :
    mix N (mix M x) = mix (fun c e => ∑ d, M c d * N d e) x := by
  classical
  refine LinearMap.congr_fun (f := (mix N).toLinearMap.comp (mix M).toLinearMap)
    (g := (mix fun c e => ∑ d, M c d * N d e).toLinearMap)
    (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [show mix M (of k G col) = mixHom M (of k G col) from rfl, mixHom_of, map_sum,
    show mix (fun c e => ∑ d, M c d * N d e) (of k G col) =
      mixHom (fun c e => ∑ d, M c d * N d e) (of k G col) from rfl, mixHom_of]
  simp only [map_smul]
  rw [Finset.sum_congr rfl fun f _ => congrArg (_ • ·)
    ((show mix N (of k G f) = mixHom N (of k G f) from rfl).trans (mixHom_of N G f))]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_smul, Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

open Classical in
/-- A linear change of the kept colours; the glued ones stay. -/
def leftColours (M : C → D → k) : C ⊕ S → D ⊕ S → k :=
  Sum.elim (fun c => Sum.elim (M c) 0) fun s => Pi.single (Sum.inr s) 1

variable [Fintype S]

/-- The weight of the glued colours does not see such a change. -/
theorem mixWeight_leftColours (M : C → D → k) (w : Sym2 S → k) :
    mixWeight (leftColours M) (rightWeight w) = rightWeight w := by
  funext z
  induction z using Sym2.ind with
  | _ a b =>
    rw [mixWeight_mk]
    rcases a with a | a <;> rcases b with b | b <;>
      simp [leftColours, Pi.single_apply, Fintype.sum_prod_type, Fintype.sum_sum_type]

/-- Forgetting the glued colours commutes with such a change. -/
theorem keepLeft_mix_leftColours (M : C → D → k) (x : DiagramSpace k (C ⊕ S)) :
    keepLeft k (mix (leftColours M) x) = mix M (keepLeft k x) := by
  classical
  refine LinearMap.congr_fun
    (f := (keepLeft k).toLinearMap.comp (mix (leftColours (S := S) M)).toLinearMap)
    (g := (mix M).toLinearMap.comp (keepLeft k).toLinearMap)
    (hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rcases colours_left_or_right col with ⟨c, rfl⟩ | ⟨l, s, hl⟩
  · have h : leftColours (S := S) M ∘ Sum.inl =
        fun c e => ∑ d, M c d * (Pi.single (Sum.inl d) (1 : k) : D ⊕ S → k) e := by
      funext c e
      rcases e with d | s <;> simp [leftColours, Pi.single_apply]
    rw [show of k G (fun l => (Sum.inl (c l) : C ⊕ S)) = recolour k Sum.inl (of k G c) from
      (recolour_of _ G c).symm, mix_recolour, h, ← mix_mix,
      show mix (fun d => Pi.single (Sum.inl d : D ⊕ S) (1 : k)) (mix M (of k G c)) =
        recolour k Sum.inl (mix M (of k G c)) by convert mix_single (Sum.inl : D → D ⊕ S) _,
      keepLeft_recolour_inl, keepLeft_recolour_inl]
  · rw [keepLeft_of_inr G col hl, map_zero, show mix (leftColours M) (of k G col) =
      mixHom (leftColours M) (of k G col) from rfl, mixHom_of, map_sum]
    refine Finset.sum_eq_zero fun f _ => ?_
    rcases hf : f l with c | t
    · rw [Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl, hf, leftColours]), zero_smul,
        map_zero]
    · rw [map_smul, keepLeft_of_inr G f hf, smul_zero]

omit [Fintype S] [Fintype E] in
/-- A change of colours commutes with the terms of each degree. -/
theorem degreeProj_mix (M : C → D → k) (n : ℕ) (x : DiagramSpace k C) :
    degreeProj n (mix M x) = mix M (degreeProj n x) := by
  classical
  refine LinearMap.congr_fun (f := (degreeProj n).comp (mix M).toLinearMap)
    (g := (mix M).toLinearMap.comp (degreeProj n)) (hom_ext fun m L _ _ G col => ?_) x
  change degreeProj n (mixHom M (of k G col)) = mixHom M (degreeProj n (of k G col))
  simp only [mixHom_of, degreeProj_of, map_sum, map_smul]
  split_ifs
  · exact (mixHom_of M G col).symm
  · simp

end DiagramSpace

namespace JacobiSeries

variable {k : Type u} [CommRing k] [Fintype D] [Fintype E]

/-- Two linear changes of the colours of a series. -/
theorem mix_mix (M : C → D → k) (N : D → E → k) (x : JacobiSeries k C) :
    mix N (mix M x) = mix (fun c e => ∑ d, M c d * N d e) x :=
  GradedCompletion.ext fun n => by
    simp only [mix, GradedCompletion.component_map, DiagramSpace.mix_mix]

variable [Algebra ℚ k] [Fintype S]

/-- **A linear change of the kept colours passes the gluing.** -/
theorem wick_mix_leftColours (M : C → D → k) (w : Sym2 S → k) {P : JacobiSeries k (C ⊕ S)}
    (hP : P ∈ substantial k (Set.range Sum.inr)) :
    wick w (mix (DiagramSpace.leftColours M) P) = mix M (wick w P) := by
  have hmix : mix (DiagramSpace.leftColours (S := S) M) P ∈ substantial k (Set.range Sum.inr) := by
    refine mix_mem_substantial _ ?_ hP
    rintro (c | s) hc d ⟨t, rfl⟩
    · simp [DiagramSpace.leftColours]
    · exact absurd ⟨s, rfl⟩ hc
  refine GradedCompletion.ext fun n => ?_
  rw [component_wick w hmix (Nat.lt_succ_self (4 * n)), truncation_mix, DiagramSpace.wick_apply,
    DiagramSpace.glueExp_mix, DiagramSpace.mixWeight_leftColours,
    DiagramSpace.keepLeft_mix_leftColours, DiagramSpace.degreeProj_mix, ← DiagramSpace.wick_apply,
    ← component_wick w hP (Nat.lt_succ_self (4 * n))]
  exact (GradedCompletion.component_map _ _ _ _).symm

end JacobiSeries

section lift

variable {X X' : Type} [DecidableEq X] [DecidableEq X'] [Fintype X']

/-- The matrix that replaces a colour by the sum of its copies. -/
def copyColours (f : X' → Option X) (x : X) (y : X') : ℚ :=
  if f y = some x then 1 else 0

/-- **On lifts a cabling replaces every colour by the sum of its copies.** -/
theorem ofOpenSeries_canonicalLift_pull [Fintype X] (f : X' → Option X)
    (a : CompletedChordAlgebra ℚ X) :
    ofOpenSeries X' (canonicalLift (CompletedChordAlgebra.pull ℚ f a)) =
      JacobiSeries.mix (copyColours f) (ofOpenSeries X (canonicalLift a)) := by
  refine GradedCompletion.ext fun d => ?_
  rw [JacobiSeries.mix, GradedCompletion.component_map, component_ofOpenSeries,
    component_ofOpenSeries]
  refine Eq.trans (congrArg (ofOpenSpace X') (intervalEquiv.injective ?_))
    (ofOpenSpace_cableSpace f _)
  change intervalEquiv (intervalEquiv.symm _) =
    intervalEquiv (openCabling f (intervalEquiv.symm _))
  rw [intervalEquiv_cableSpace, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    completedChordsToJacobi_apply, completedChordsToJacobi_apply,
    CompletedChordAlgebra.component_pull, chordsToJacobi_pull]

end lift

variable [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C'] [Fintype S] [DecidableEq S]
  {L : Matrix S S ℚ} {Y : CompletedChordAlgebra ℚ (C ⊕ S)} {u : JacobiSeries ℚ Empty}
  {y : CompletedChordAlgebra ℚ C}

/-- **Cabling commutes with integrating**: the integrated strands keep themselves as copies and
may get kept strands as further copies. -/
theorem IntegratesTo.pull (h : IntegratesTo L Y u y) (hL : L.det ≠ 0)
    (f : C' ⊕ S → Option (C ⊕ S)) (hs : ∀ s, f (.inr s) = some (.inr s)) :
    IntegratesTo L (CompletedChordAlgebra.pull ℚ f Y) u
      (CompletedChordAlgebra.pull ℚ (fun c => (f (.inl c)).bind Sum.getLeft?) y) := by
  let K : Matrix S C' ℚ := Matrix.of fun s c => copyColours f (.inr s) (.inl c)
  let Mc : C → C' → ℚ := copyColours fun c => (f (.inl c)).bind Sum.getLeft?
  let U : Matrix S (C' ⊕ S) ℚ := Matrix.fromCols K 1
  let N : C ⊕ S → C' ⊕ (C' ⊕ S) → ℚ :=
    Sum.elim (fun c => Sum.elim (Mc c) 0) fun s => Sum.elim 0 (U s)
  let φ : C' ⊕ C' → C' := Sum.elim id id
  have hLs : Lᵀ = L := h.gaussian.1
  have hB : Uᵀ * L * U = fromBlocks (Kᵀ * L * K) (Kᵀ * L) (Kᵀ * L)ᵀ L := by
    simp [U, transpose_fromCols, fromRows_mul, hLs]
  -- the two colours that an integrated strand gets are kept apart
  have hF : ofOpenSeries (C' ⊕ S) (canonicalLift (CompletedChordAlgebra.pull ℚ f Y)) =
      JacobiSeries.recolour ℚ (Sum.map φ (Equiv.refl S)) (JacobiSeries.recolour ℚ
        (Equiv.sumAssoc C' C' S).symm
        (JacobiSeries.mix N (ofOpenSeries (C ⊕ S) (canonicalLift Y)))) := by
    classical
    rw [ofOpenSeries_canonicalLift_pull, JacobiSeries.recolour_recolour_apply,
      ← JacobiSeries.mix_single, JacobiSeries.mix_mix]
    refine congrArg (JacobiSeries.mix · _) (funext fun x => funext fun e => ?_)
    rcases e with c' | s' <;> rcases x with c | s <;>
      simp [N, U, Mc, K, φ, copyColours, Pi.single_apply, Fintype.sum_sum_type, Matrix.one_apply,
        hs, eq_comm]
    rcases f (Sum.inl c') with _ | _ | _ <;> simp
  have hN : gaussianRemainder (fromBlocks (Kᵀ * L * K) (Kᵀ * L) (Kᵀ * L)ᵀ L)
        (JacobiSeries.mix N (ofOpenSeries (C ⊕ S) (canonicalLift Y))) =
      JacobiSeries.mix N (gaussianRemainder L (ofOpenSeries (C ⊕ S) (canonicalLift Y))) := by
    rw [gaussianRemainder, gaussianRemainder, map_mul, JacobiSeries.mix_recolour,
      show N ∘ Sum.inr = DiagramSpace.blockColours (C := C') U ∘ Sum.inr from rfl,
      ← JacobiSeries.mix_recolour, JacobiSeries.mix_blockColours_recolour_expStruts,
      Matrix.mul_smul, Matrix.smul_mul, hB]
  have hG : IsGaussianAlong (fromBlocks (Kᵀ * L * K) (Kᵀ * L) (Kᵀ * L)ᵀ L)
      (JacobiSeries.mix N (ofOpenSeries (C ⊕ S) (canonicalLift Y))) := by
    refine ⟨?_, ?_⟩
    · rw [← hB, Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hLs,
        Matrix.mul_assoc]
    · rw [hN]
      refine JacobiSeries.mix_mem_substantial _ ?_ h.gaussian.2
      rintro (c | s) hc d ⟨t, rfl⟩
      · rfl
      · exact absurd ⟨s, rfl⟩ hc
  have hg : IsGaussianAlong (L.submatrix (Equiv.refl S) (Equiv.refl S)) _ :=
    isGaussianAlong_block hG
  refine ⟨hF ▸ IsGaussianAlong.recolour (L := L) φ (Equiv.refl S) hg, ?_⟩
  have hKL : Kᵀ * L * L⁻¹ = Kᵀ :=
    Matrix.mul_nonsing_inv_cancel_right L Kᵀ (isUnit_iff_ne_zero.mpr hL)
  have hσ : Kᵀ * L * K - Kᵀ * L * L⁻¹ * (Kᵀ * L)ᵀ = 0 := by
    rw [hKL, transpose_mul, transpose_transpose, hLs, ← Matrix.mul_assoc, sub_self]
  -- the translation takes the kept copies of the integrated colours away again
  have hmix : JacobiSeries.mix (schurColours (Kᵀ * L) L) (blockRemainder (Kᵀ * L * K) (Kᵀ * L) L
        (JacobiSeries.mix N (ofOpenSeries (C ⊕ S) (canonicalLift Y)))) =
      JacobiSeries.mix (DiagramSpace.leftColours fun c => Sum.elim (Mc c) 0)
        (gaussianRemainder L (ofOpenSeries (C ⊕ S) (canonicalLift Y))) := by
    classical
    rw [blockRemainder, hN, JacobiSeries.mix_recolour, JacobiSeries.mix_mix]
    have hw : ∀ s t, ∑ s', (Kᵀ * L) t s' * L⁻¹ s' s = K s t := fun s t =>
      congrFun (congrFun hKL t) s
    refine congrArg (JacobiSeries.mix · _) (funext fun x => funext fun e => ?_)
    rcases e with (c' | t) | s' <;> rcases x with c | s <;>
      simp [N, U, schurColours, DiagramSpace.shiftColours, DiagramSpace.shiftMatrix,
        DiagramSpace.leftColours, Pi.single_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Matrix.one_apply, gaussianWeight_mk h.gaussian.1, hw, eq_comm]
  have h0 : JacobiSeries.expStruts ℚ (0 : Matrix C' C' ℚ) = 1 :=
    (congrArg _ (add_zero _).symm).trans ((JacobiSeries.expStruts_add 0 0).trans
      (SmallPairings.expStruts_mul_expStruts_neg 0 0 (add_zero 0)))
  have hφ : ∀ x, JacobiSeries.recolour ℚ φ (JacobiSeries.mix (fun c => Sum.elim (Mc c) 0) x) =
      JacobiSeries.mix Mc x := fun x => by
    classical
    rw [← JacobiSeries.mix_single, JacobiSeries.mix_mix]
    refine congrArg (JacobiSeries.mix · x) (funext fun c => funext fun e => ?_)
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single e]
    · simp [φ]
    · intro b _ hb
      simp [φ, Ne.symm hb]
    · simp
  have hu : JacobiSeries.mix Mc (JacobiSeries.recolour ℚ Empty.elim u) =
      JacobiSeries.recolour ℚ Empty.elim u := by
    rw [JacobiSeries.mix_recolour, ← JacobiSeries.mix_single]
    exact congrArg (JacobiSeries.mix · u) (funext fun e => e.elim)
  rw [hF, gaussianIntegralAlong_recolour φ (Equiv.refl S) hg,
    show L.submatrix (Equiv.refl S) (Equiv.refl S) = L from rfl, gaussianIntegralAlong_block hG,
    hmix, JacobiSeries.wick_mix_leftColours _ _ h.gaussian.2,
    ← gaussianIntegralAlong_eq_wick h.gaussian.1, hσ, smul_zero, h.integral, h0, map_one, one_mul,
    hφ, map_mul, hu, ofOpenSeries_canonicalLift_pull]

end FiniteTypeFoundations

end
