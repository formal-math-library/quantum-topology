/-
Relative signs of borders changed linearly, stabilised or joined with a second border.
-/
import Canon.InstantonFloer.Orientation
import Canon.Lemmas.InstantonFloer.TransportCompose
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The algebra of relative signs

A border changed by invertible matrices on its unknowns and on its equations has the product of
the signs of their determinants as relative sign.  Two borders of one level followed by the same
third one are compared by a minor, built on the first block alone.  Stabilisation, which adds
unknowns and equations with an identity matrix, keeps the orientation, and commutes with a border
that follows with the sign of moving one past the other.

## Main results

* `FloerAnalysis.Orientation.relSign_eq_one_of_eqOn`: borders that agree on the good unknowns.
* `FloerAnalysis.Orientation.relSign_changeRows`, `relSign_changeColumns`: a change by matrices.
* `FloerAnalysis.Orientation.relSign_reindex`: a change of the order.
* `FloerAnalysis.Orientation.relSign_append_eq_minor`: two borders followed by the same one.
* `FloerAnalysis.Orientation.relSign_append_left_eq_minor`: two borders after the same one.
* `FloerAnalysis.Orientation.relSign_append_comm`: two borders exchanged.
* `FloerAnalysis.Orientation.relSign_stabilise`: stabilisation.
-/

open Set SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : U → T}

/-- At a common level the relative sign is read from the comparison matrix of the borders. -/
theorem relSign_eq_sign_compMatrix (hD : IsLinearMap ℝ fun u : U0 => D u) {μ ν : ℕ}
    {ψ ψ' : Fin μ → T} {Q Q' : U → Fin ν → ℝ} {M M' : Matrix (Fin ν) (Fin μ) ℝ}
    (hf : Border.IsFraming (⟨μ, ν, ψ, Q, M⟩ : Border U T) D U0 T0 Q0)
    (hg : Border.IsFraming (⟨μ, ν, ψ', Q', M'⟩ : Border U T) D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 Q0 (⟨μ, ν, ψ, Q, M⟩ : Border U T) ⟨μ, ν, ψ', Q', M'⟩ =
      (SignType.sign (Border.compMatrix D (U0 : Set U) ψ ψ' Q Q' M M').det : ℤ) := by
  rw [relSign_eq hD hf hg (μ := μ) (ν := ν) (a := 0) (b := 0) rfl rfl rfl rfl]
  have hψ : ∀ (v : Fin μ → T) (q : U → Fin ν → ℝ) (A : Matrix (Fin ν) (Fin μ) ℝ),
      Border.padψ (⟨μ, ν, v, q, A⟩ : Border U T) μ = v ∧
        Border.padQ (⟨μ, ν, v, q, A⟩ : Border U T) ν = q ∧
        Border.padM (⟨μ, ν, v, q, A⟩ : Border U T) μ ν = A := fun v q A =>
    ⟨funext fun j => dif_pos j.isLt, funext fun u => funext fun i => dif_pos i.isLt,
      Matrix.ext fun i j => (dif_pos i.isLt).trans (dif_pos j.isLt)⟩
  rw [(hψ ψ Q M).1, (hψ ψ Q M).2.1, (hψ ψ Q M).2.2, (hψ ψ' Q' M').1, (hψ ψ' Q' M').2.1,
    (hψ ψ' Q' M').2.2]

/-- Borders that agree on the good unknowns give one orientation. -/
theorem relSign_eq_one_of_eqOn (hD : IsLinearMap ℝ fun u : U0 => D u) {μ ν : ℕ}
    {ψ : Fin μ → T} {Q Q' : U → Fin ν → ℝ} {M : Matrix (Fin ν) (Fin μ) ℝ}
    (hQ : ∀ u ∈ U0, Q u = Q' u)
    (hf : Border.IsFraming (⟨μ, ν, ψ, Q, M⟩ : Border U T) D U0 T0 Q0)
    (hg : Border.IsFraming (⟨μ, ν, ψ, Q', M⟩ : Border U T) D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 Q0 (⟨μ, ν, ψ, Q, M⟩ : Border U T) ⟨μ, ν, ψ, Q', M⟩ = 1 := by
  rw [relSign_eq_sign_compMatrix hD hf hg]
  have key : ∀ w y, w ∈ T0 →
      (Border.solve D (U0 : Set U) ψ Q' M (w, y)).1 ∈ U0 := fun w y hw =>
    (Border.solve_spec (hg.2.2.2.2 w hw y).exists).1
  have h0 : Border.solve D (U0 : Set U) ψ Q' M (0, 0) = 0 := by
    refine Border.solve_eq (hg.2.2.2.2 0 T0.zero_mem 0) ⟨U0.zero_mem, ?_⟩
    have hq : Q' 0 = 0 := hg.Q_zero U0.zero_mem
    have hD0 : D 0 = 0 := hD.map_zero
    exact Prod.ext (by simp [Border.extend, hD0]) (by simp [Border.extend]; exact hq)
  have he : Border.compMatrix D (U0 : Set U) ψ ψ Q Q' M M =
      Border.compMatrix D (U0 : Set U) ψ ψ Q' Q' M M := by
    ext l k
    rcases k with j | i
    · simp [Border.compMatrix, h0, hQ 0 U0.zero_mem]
    · rcases l with j' | i' <;>
        simp [Border.compMatrix, hQ _ (key 0 (Pi.single i 1) T0.zero_mem)]
  rw [he, Border.compMatrix_self _ _ _ h0, Matrix.det_fromBlocks_zero₂₁]
  simp

/-- A change of the equations by a matrix multiplies the orientation by the sign of its
determinant. -/
theorem relSign_changeRows (hD : IsLinearMap ℝ fun u : U0 => D u) {μ ν : ℕ}
    {ψ : Fin μ → T} {Q : U → Fin ν → ℝ} {M : Matrix (Fin ν) (Fin μ) ℝ}
    {S : Matrix (Fin ν) (Fin ν) ℝ}
    (hf : Border.IsFraming (⟨μ, ν, ψ, fun u => S.mulVec (Q u), S * M⟩ : Border U T) D U0 T0 Q0)
    (hg : Border.IsFraming (⟨μ, ν, ψ, Q, M⟩ : Border U T) D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 Q0 (⟨μ, ν, ψ, fun u => S.mulVec (Q u), S * M⟩ : Border U T)
        ⟨μ, ν, ψ, Q, M⟩ = (SignType.sign S.det : ℤ) := by
  rw [relSign_eq_sign_compMatrix hD hf hg]
  refine congrArg (fun a : ℝ => (SignType.sign a : ℤ)) ?_
  let X : Matrix (Fin μ) (Fin ν) ℝ := Matrix.of fun l i =>
    (Border.solve D (U0 : Set U) ψ Q M (0, Pi.single i 1)).2 l
  have hY : ∀ i, Q (Border.solve D (U0 : Set U) ψ Q M (0, Pi.single i 1)).1 +
      M.mulVec (Border.solve D (U0 : Set U) ψ Q M (0, Pi.single i 1)).2 = Pi.single i 1 := fun i =>
    congrArg Prod.snd (Border.solve_spec (hg.2.2.2.2 0 T0.zero_mem (Pi.single i 1)).exists).2
  have h0 : Border.solve D (U0 : Set U) ψ Q M (0, 0) = 0 := by
    refine Border.solve_eq (hg.2.2.2.2 0 T0.zero_mem 0) ⟨U0.zero_mem, ?_⟩
    have hq : Q 0 = 0 := hg.Q_zero U0.zero_mem
    have hD0 : D 0 = 0 := hD.map_zero
    exact Prod.ext (by simp [Border.extend, hD0]) (by simp [Border.extend]; exact hq)
  have hblock : Border.compMatrix D (U0 : Set U) ψ ψ (fun u => S.mulVec (Q u)) Q (S * M) M =
      Matrix.fromBlocks 1 X 0 S := by
    ext l k
    rcases k with j | i
    · have hq : Q 0 = 0 := hg.Q_zero U0.zero_mem
      rcases l with j' | i' <;> simp [Border.compMatrix, h0, hq, Matrix.one_apply]
    · rcases l with j' | i'
      · simp [Border.compMatrix, X]
      · set x := Border.solve D (U0 : Set U) ψ Q M (0, Pi.single i 1)
        have e : S.mulVec (Q x.1) - Q x.1 + (S * M - M).mulVec x.2 = (S - 1).mulVec (Pi.single i 1)
            := by
          rw [← hY i]
          simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
            ← Matrix.mulVec_mulVec, x]
        have e' := congrFun e i'
        simp only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.sub_apply, Pi.add_apply] at e'
        simp only [Border.compMatrix, Matrix.of_apply, Sum.elim_inr, Matrix.fromBlocks_apply₂₂,
          Pi.add_apply, Matrix.one_apply, Sum.inr.injEq, x] at e' ⊢
        linarith
  rw [hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

/-- A change of the unknowns by a matrix multiplies the orientation by the sign of its
determinant. -/
theorem relSign_changeColumns (hD : IsLinearMap ℝ fun u : U0 => D u) {μ ν : ℕ}
    {ψ : Fin μ → T} {Q : U → Fin ν → ℝ} {M : Matrix (Fin ν) (Fin μ) ℝ}
    {P : Matrix (Fin μ) (Fin μ) ℝ}
    (hf : Border.IsFraming (⟨μ, ν, fun j => ∑ i, P i j • ψ i, Q, M * P⟩ : Border U T) D U0 T0 Q0)
    (hg : Border.IsFraming (⟨μ, ν, ψ, Q, M⟩ : Border U T) D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 Q0 (⟨μ, ν, fun j => ∑ i, P i j • ψ i, Q, M * P⟩ : Border U T)
        ⟨μ, ν, ψ, Q, M⟩ = (SignType.sign P.det : ℤ) := by
  rw [relSign_eq_sign_compMatrix hD hf hg]
  refine congrArg (fun a : ℝ => (SignType.sign a : ℤ)) ?_
  -- the solutions for the two kinds of right-hand side
  let N : Matrix (Fin ν) (Fin μ) ℝ := M * P - M
  let X : Matrix (Fin μ) (Fin ν) ℝ := Matrix.of fun l i =>
    (Border.solve D (U0 : Set U) ψ Q M (0, Pi.single i 1)).2 l
  let Y : Fin ν → U0 := fun i => ⟨(Border.solve D (U0 : Set U) ψ Q M (0, Pi.single i 1)).1,
    (Border.solve_spec (hg.2.2.2.2 0 T0.zero_mem (Pi.single i 1)).exists).1⟩
  let E : U0 × (Fin μ → ℝ) →ₗ[ℝ] T × (Fin ν → ℝ) :=
    { toFun := fun x => Border.extend D ψ Q M ((x.1 : U), x.2)
      map_add' := fun x y => by
        refine Prod.ext ?_ ?_
        · have h := hD.map_add x.1 y.1
          simp only [Border.extend, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul,
            Finset.sum_add_distrib, Submodule.coe_add] at h ⊢
          rw [h]
          abel
        · have h := hg.2.2.1 _ x.1.2 _ y.1.2
          simp only [Border.extend, Prod.fst_add, Prod.snd_add, Matrix.mulVec_add,
            Submodule.coe_add]
          change Q _ + _ = _
          rw [show Q ((x.1 : U) + (y.1 : U)) = Q x.1 + Q y.1 from h]
          abel
      map_smul' := fun c x => by
        refine Prod.ext ?_ ?_
        · have h := hD.map_smul c x.1
          simp only [Border.extend, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
            SetLike.val_smul] at h ⊢
          rw [h]
          simp [smul_add, Finset.smul_sum, smul_smul]
        · have h := hg.2.2.2.1 c _ x.1.2
          simp only [Border.extend, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
            SetLike.val_smul, Matrix.mulVec_smul]
          change Q _ + _ = _
          rw [show Q (c • (x.1 : U)) = c • Q x.1 from h, smul_add] }
  have hEY : ∀ i, E (Y i, fun l => X l i) = (0, Pi.single i 1) := fun i =>
    (Border.solve_spec (hg.2.2.2.2 0 T0.zero_mem (Pi.single i 1)).exists).2
  have hsol : ∀ j, Border.solve D (U0 : Set U) ψ Q M
      ((∑ i, P i j • ψ i) - ψ j, (0 : Fin ν → ℝ)) =
      (((-∑ i, N i j • Y i : U0) : U),
        fun l : Fin μ => (P - 1 - X * N : Matrix (Fin μ) (Fin μ) ℝ) l j) := by
    intro j
    have hmem : (∑ i, P i j • ψ i) - ψ j ∈ T0 :=
      T0.sub_mem (T0.sum_mem fun i _ => T0.smul_mem _ (hg.1 i)) (hg.1 j)
    refine Border.solve_eq (hg.2.2.2.2 _ hmem 0) ⟨(-∑ i, N i j • Y i : U0).2, ?_⟩
    change E (-∑ i, N i j • Y i, fun l : Fin μ => (P - 1 - X * N : Matrix (Fin μ) (Fin μ) ℝ) l j) = _
    have e : ((-∑ i, N i j • Y i, fun l : Fin μ => (P - 1 - X * N : Matrix (Fin μ) (Fin μ) ℝ) l j) : U0 × (Fin μ → ℝ)) =
        ((0 : U0), fun l : Fin μ => (P - 1 : Matrix (Fin μ) (Fin μ) ℝ) l j) -
          ∑ i, N i j • (Y i, fun l : Fin μ => X l i) := by
      refine Prod.ext ?_ (funext fun l => ?_)
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum, Matrix.mul_apply, mul_comm]
    rw [e, map_sub, map_sum]
    simp only [map_smul, hEY]
    refine Prod.ext ?_ (funext fun l => ?_)
    · have hD0 : D 0 = 0 := hD.map_zero
      change Prod.fst ((Border.extend D ψ Q M ((0 : U), fun l : Fin μ => (P - 1 : Matrix (Fin μ) (Fin μ) ℝ) l j)) - _) = _
      simp [Border.extend, hD0, Prod.fst_sum, Matrix.one_apply, sub_smul, Finset.sum_sub_distrib,
        ite_smul]
    · have hq : Q 0 = 0 := hg.Q_zero U0.zero_mem
      simp only [E, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_sub, Pi.sub_apply]
      simp [Border.extend, hq, Prod.snd_sum, N, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.one_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply]
  have hblock : Border.compMatrix D (U0 : Set U) (fun j => ∑ i, P i j • ψ i) ψ Q Q (M * P) M =
      Matrix.fromBlocks 1 0 N 1 * Matrix.fromBlocks (P - X * N) X (-N) 1 := by
    rw [Matrix.fromBlocks_multiply]
    ext l k
    rcases k with j | i <;> rcases l with j' | i' <;>
      simp [Border.compMatrix, hsol, Matrix.one_apply, X, N, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib]
    all_goals ring
  rw [hblock, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_one₂₂]
  simp

/-- The matrix that compares two borders of one level, both followed by the border `c`, on the
rows and columns of the first block. -/
def appendMinor (D : U → T) (U0 : Set U) {μ ν : ℕ} (ψ ψ' : Fin μ → T) (Q Q' : U → Fin ν → ℝ)
    (M M' : Matrix (Fin ν) (Fin μ) ℝ) (c : Border U T) :
    Matrix (Fin μ ⊕ Fin ν) (Fin μ ⊕ Fin ν) ℝ :=
  Matrix.of fun l k =>
    let g : Border U T := Border.append ⟨μ, ν, ψ', Q', M'⟩ c
    let x := Border.solve D U0 g.ψ g.Q g.M
      (Sum.elim (fun j => (ψ j - ψ' j, (0 : Fin (ν + c.n) → ℝ)))
        (fun i => ((0 : T), Fin.append (Pi.single i (1 : ℝ)) 0)) k)
    let p : Fin μ → ℝ := fun j => x.2 (Fin.castAdd c.m j)
    (1 : Matrix (Fin μ ⊕ Fin ν) (Fin μ ⊕ Fin ν) ℝ) l k +
      Sum.elim p (Q x.1 - Q' x.1 + (M - M').mulVec p) l

/-- Two borders of one level followed by one border are compared by the minor of the first
block. -/
theorem relSign_append_right (hD : IsLinearMap ℝ fun u : U0 => D u) {μ ν : ℕ}
    {ψ ψ' : Fin μ → T} {Q Q' : U → Fin ν → ℝ} {M M' : Matrix (Fin ν) (Fin μ) ℝ} {c : Border U T}
    (hf : (Border.append (⟨μ, ν, ψ, Q, M⟩ : Border U T) c).IsFraming D U0 T0 Q0)
    (hg : (Border.append (⟨μ, ν, ψ', Q', M'⟩ : Border U T) c).IsFraming D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 Q0 (Border.append (⟨μ, ν, ψ, Q, M⟩ : Border U T) c)
        (Border.append ⟨μ, ν, ψ', Q', M'⟩ c) =
      (SignType.sign (appendMinor D (U0 : Set U) ψ ψ' Q Q' M M' c).det : ℤ) := by
  obtain ⟨m', n', φ, R, N⟩ := c
  set A := appendMinor D (U0 : Set U) ψ ψ' Q Q' M M' (⟨m', n', φ, R, N⟩ : Border U T) with hA
  simp only [Border.append] at hf hg ⊢
  rw [relSign_eq_sign_compMatrix hD hf hg]
  refine congrArg (fun a : ℝ => (SignType.sign a : ℤ)) ?_
  set Ψ : Fin (μ + m') → T := Fin.append ψ' φ with hΨ
  set G : U → Fin (ν + n') → ℝ := fun u => Fin.append (Q' u) (R u) with hG
  set K : Matrix (Fin (ν + n')) (Fin (μ + m')) ℝ := Matrix.of fun i j =>
    Fin.addCases (fun i₁ => Fin.addCases (M' i₁) 0 j) (fun i₂ => Fin.addCases 0 (N i₂) j) i
    with hK
  have h0 : Border.solve D (U0 : Set U) Ψ G K (0, 0) = 0 := by
    refine Border.solve_eq (hg.2.2.2.2 0 T0.zero_mem 0) ⟨U0.zero_mem, ?_⟩
    have hq : G 0 = 0 := hg.Q_zero U0.zero_mem
    have hD0 : D 0 = 0 := hD.map_zero
    exact Prod.ext (by simp [Border.extend, hD0]) (by simp [Border.extend]; exact hq)
  have hsingle : ∀ i : Fin ν, (Pi.single (Fin.castAdd n' i) 1 : Fin (ν + n') → ℝ) =
      Fin.append (Pi.single i 1) 0 := fun i => by
    funext k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp [Pi.single_apply, Fin.ext_iff]
    omega
  let e : ((Fin μ ⊕ Fin ν) ⊕ Fin m') ⊕ Fin n' ≃ Fin (μ + m') ⊕ Fin (ν + n') :=
    ((Equiv.sumAssoc _ _ _).trans (Equiv.sumSumSumComm _ _ _ _)).trans
      (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)
  rw [← Matrix.det_submatrix_equiv_self e]
  have h00 : Border.solve D (U0 : Set U) (Fin.append ψ' φ) (fun u => Fin.append (Q' u) (R u))
      (Matrix.of fun i j =>
        Fin.addCases (fun i₁ => Fin.addCases (M' i₁) 0 j) (fun i₂ => Fin.addCases 0 (N i₂) j) i)
      0 = 0 := h0
  have hQ0 : Q 0 = 0 := funext fun i => by
    have h := congrFun (hf.Q_zero U0.zero_mem) (Fin.castAdd n' i)
    simpa [Border.Q] using h
  have hQ0' : Q' 0 = 0 := funext fun i => by
    have h := congrFun (hg.Q_zero U0.zero_mem) (Fin.castAdd n' i)
    simpa [Border.Q, hG] using h
  obtain ⟨B, C, hblock⟩ : ∃ (B : Matrix (Fin m') (Fin μ ⊕ Fin ν) ℝ)
      (C : Matrix ((Fin μ ⊕ Fin ν) ⊕ Fin m') (Fin n') ℝ),
      ∀ l k, ((Border.compMatrix D (U0 : Set U) (Fin.append ψ φ) Ψ
        (fun u => Fin.append (Q u) (R u)) G (Matrix.of fun i j =>
          Fin.addCases (fun i₁ => Fin.addCases (M i₁) 0 j) (fun i₂ => Fin.addCases 0 (N i₂) j) i)
            K).submatrix e e) l k =
        Matrix.fromBlocks (Matrix.fromBlocks A 0 B 1) C 0 1 l k := by
    refine ⟨Matrix.of fun l k => ((Border.compMatrix D (U0 : Set U) (Fin.append ψ φ) Ψ
        (fun u => Fin.append (Q u) (R u)) G (Matrix.of fun i j =>
          Fin.addCases (fun i₁ => Fin.addCases (M i₁) 0 j) (fun i₂ => Fin.addCases 0 (N i₂) j) i)
            K).submatrix e e) (Sum.inl (Sum.inr l)) (Sum.inl (Sum.inl k)),
      Matrix.of fun l k => ((Border.compMatrix D (U0 : Set U) (Fin.append ψ φ) Ψ
        (fun u => Fin.append (Q u) (R u)) G (Matrix.of fun i j =>
          Fin.addCases (fun i₁ => Fin.addCases (M i₁) 0 j) (fun i₂ => Fin.addCases 0 (N i₂) j) i)
            K).submatrix e e) (Sum.inl l) (Sum.inr k), ?_⟩
    rintro (((lj | li) | lm) | ln) (((kj | ki) | km) | kn)
    all_goals first
      | rfl
      | (simp [e, Border.compMatrix, hA, appendMinor, hsingle, hΨ, hG, hK, Border.append,
          Border.ψ, Border.Q, Border.M, Matrix.mulVec, dotProduct, Fin.sum_univ_add,
          Matrix.one_apply, Fin.ext_iff, Prod.mk_zero_zero, h00, hQ0, hQ0']
         try omega)
  rw [show (Border.compMatrix D (U0 : Set U) (Fin.append ψ φ) Ψ
        (fun u => Fin.append (Q u) (R u)) G (Matrix.of fun i j =>
          Fin.addCases (fun i₁ => Fin.addCases (M i₁) 0 j) (fun i₂ => Fin.addCases 0 (N i₂) j) i)
            K).submatrix e e = Matrix.fromBlocks (Matrix.fromBlocks A 0 B 1) C 0 1 from
      Matrix.ext hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂]
  simp

/-- The border `b` with `a` further unknowns and equations, joined by an identity matrix. -/
def stabilise (b : Border U T) (a : ℕ) : Border U T :=
  b.append ⟨a, a, 0, fun _ => 0, 1⟩

omit [AddCommGroup U] [Module ℝ U] [Module ℝ T] in
/-- The level of a stabilised border. -/
theorem stabilise_level (b : Border U T) (a : ℕ) :
    (stabilise b a).m = b.m + a ∧ (stabilise b a).n = b.n + a := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  exact ⟨rfl, rfl⟩

omit [AddCommGroup U] [Module ℝ U] [Module ℝ T] in
/-- A stabilised border is the border brought to the larger level. -/
theorem stabilise_eq_pad (b : Border U T) (a : ℕ) :
    stabilise b a = ⟨b.m + a, b.n + a, b.padψ (b.m + a), b.padQ (b.n + a),
      b.padM (b.m + a) (b.n + a)⟩ := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  set b : Border U T := ⟨m, n, ψ, Q, M⟩ with hb
  have h1 : Fin.append ψ (0 : Fin a → T) = b.padψ (m + a) := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · exact (Fin.append_left _ _ j).trans (Border.padψ_castAdd b a j).symm
    · exact (Fin.append_right _ _ j).trans (Border.padψ_natAdd b a j).symm
  have h2 : (fun u => Fin.append (Q u) (0 : Fin a → ℝ)) = b.padQ (n + a) := by
    funext u i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact (Fin.append_left _ _ i).trans (Border.padQ_castAdd b a u i).symm
    · exact (Fin.append_right _ _ i).trans (Border.padQ_natAdd b a u i).symm
  have h3 : (Matrix.of fun i j => Fin.addCases (fun i₁ : Fin n => Fin.addCases (M i₁) 0 j)
      (fun i₂ : Fin a => Fin.addCases 0 ((1 : Matrix (Fin a) (Fin a) ℝ) i₂) j) i) =
      b.padM (m + a) (n + a) := by
    refine Matrix.ext fun i j => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, Pi.zero_apply]
    · exact (Border.padM_castAdd_castAdd b a i j).symm
    · exact (Border.padM_castAdd_natAdd b a i j).symm
    · exact (Border.padM_natAdd_castAdd b a i j).symm
    · exact ((Border.padM_natAdd_natAdd b a i j).trans (Matrix.one_apply).symm).symm
  show (⟨m + a, n + a, _, _, _⟩ : Border U T) = ⟨m + a, n + a, _, _, _⟩
  rw [h1, h2, h3]

/-- A stabilised framing is a framing. -/
theorem isFraming_stabilise {b : Border U T} (h0 : (fun _ => (0 : ℝ)) ∈ Q0)
    (hb : b.IsFraming D U0 T0 Q0) (a : ℕ) : (stabilise b a).IsFraming D U0 T0 Q0 := by
  rw [stabilise_eq_pad]
  have H := hb.isUniquelySolvable_pad a rfl rfl
  refine ⟨H.mem, fun i => ?_, fun u hu v hv => ?_, fun c u hu => ?_, H.existsUnique⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · show (fun u => b.padQ (b.n + a) u (Fin.castAdd a i)) ∈ Q0
      simpa only [Border.padQ_castAdd] using hb.2.1 i
    · show (fun u => b.padQ (b.n + a) u (Fin.natAdd b.n i)) ∈ Q0
      simpa only [Border.padQ_natAdd] using h0
  · exact H.isLinearMap.map_add ⟨u, hu⟩ ⟨v, hv⟩
  · exact H.isLinearMap.map_smul c ⟨u, hu⟩

/-- Stabilisation keeps the orientation. -/
theorem relSign_stabilise (hD : IsLinearMap ℝ fun u : U0 => D u) {b : Border U T}
    (h0 : (fun _ => (0 : ℝ)) ∈ Q0) (hb : b.IsFraming D U0 T0 Q0) (a : ℕ) :
    relSign D (U0 : Set U) T0 Q0 (stabilise b a) b = 1 := by
  have hs := isFraming_stabilise h0 hb a
  rw [relSign_eq hD hs hb (μ := b.m + a) (ν := b.n + a) (a := 0) (b := a)
    (stabilise_level b a).1.symm (stabilise_level b a).2.symm rfl rfl]
  have h1 : (stabilise b a).padψ (b.m + a) = b.padψ (b.m + a) ∧
      (stabilise b a).padQ (b.n + a) = b.padQ (b.n + a) ∧
      (stabilise b a).padM (b.m + a) (b.n + a) = b.padM (b.m + a) (b.n + a) := by
    rw [stabilise_eq_pad]
    exact ⟨funext fun j => dif_pos j.isLt, funext fun u => funext fun i => dif_pos i.isLt,
      Matrix.ext fun i j => (dif_pos i.isLt).trans (dif_pos j.isLt)⟩
  rw [h1.1, h1.2.1, h1.2.2, (hb.isUniquelySolvable_pad a rfl rfl).det_compMatrix_self hD]
  simp

/-- A border with the unknowns and the equations renamed is again a framing. -/
theorem isFraming_submatrix {μ ν μ' ν' : ℕ} {ψ : Fin μ → T} {Q : U → Fin ν → ℝ}
    {M : Matrix (Fin ν) (Fin μ) ℝ} (σ : Fin μ' ≃ Fin μ) (π : Fin ν' ≃ Fin ν)
    (hg : Border.IsFraming (⟨μ, ν, ψ, Q, M⟩ : Border U T) D U0 T0 Q0) :
    Border.IsFraming (⟨μ', ν', fun j => ψ (σ j), fun u i => Q u (π i), M.submatrix π σ⟩ :
      Border U T) D U0 T0 Q0 := by
  refine ⟨fun j => hg.1 (σ j), fun i => hg.2.1 (π i),
    fun u hu v hv => funext fun i => congrFun (hg.2.2.1 u hu v hv) (π i),
    fun c u hu => funext fun i => congrFun (hg.2.2.2.1 c u hu) (π i), fun f hf y => ?_⟩
  have he : ∀ (u : U) (p : Fin μ' → ℝ),
      Border.extend D (fun j => ψ (σ j)) (fun u i => Q u (π i)) (M.submatrix π σ) (u, p) =
        ((Border.extend D ψ Q M (u, fun i => p (σ.symm i))).1,
          fun i => (Border.extend D ψ Q M (u, fun i => p (σ.symm i))).2 (π i)) := fun u p => by
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp only [Border.extend]
      rw [← Equiv.sum_comp σ fun i => p (σ.symm i) • ψ i]
      simp
    · simp only [Border.extend, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      rw [← Equiv.sum_comp σ fun j => M (π i) j * p (σ.symm j)]
      simp
  obtain ⟨⟨u, p⟩, ⟨hu, hx⟩, hun⟩ := hg.2.2.2.2 f hf fun i => y (π.symm i)
  refine ⟨(u, fun j => p (σ j)), ⟨hu, ?_⟩, ?_⟩
  · show Border.extend D (fun j => ψ (σ j)) (fun u i => Q u (π i)) (M.submatrix π σ)
      (u, fun j => p (σ j)) = _
    rw [he, show (fun i => (fun j => p (σ j)) (σ.symm i)) = p from funext fun i => by simp]
    exact Prod.ext (congrArg Prod.fst hx :) (funext fun i =>
      (congrFun (congrArg Prod.snd hx :) (π i)).trans (by simp))
  · rintro ⟨v, q⟩ ⟨hv, hq⟩
    have hq' : Border.extend D (fun j => ψ (σ j)) (fun u i => Q u (π i)) (M.submatrix π σ) (v, q) =
      (f, y) := hq
    rw [he] at hq'
    obtain ⟨e1, e2⟩ := Prod.mk.inj (hun (v, fun i => q (σ.symm i)) ⟨hv,
      Prod.ext (congrArg Prod.fst hq' :) (funext fun i => by
        have := congrFun (congrArg Prod.snd hq' :) (π.symm i)
        simp only [Equiv.apply_symm_apply] at this
        exact this)⟩)
    exact Prod.ext e1 (funext fun j => by simpa using congrFun e2 (σ j))

/-- A permutation of the unknowns and of the equations multiplies the orientation by their
signs. -/
theorem relSign_permute (hD : IsLinearMap ℝ fun u : U0 => D u) {μ ν : ℕ}
    {ψ : Fin μ → T} {Q : U → Fin ν → ℝ} {M : Matrix (Fin ν) (Fin μ) ℝ}
    (σ : Equiv.Perm (Fin μ)) (π : Equiv.Perm (Fin ν))
    (hf : Border.IsFraming (⟨μ, ν, fun j => ψ (σ j), fun u i => Q u (π i), M.submatrix π σ⟩ :
      Border U T) D U0 T0 Q0)
    (hg : Border.IsFraming (⟨μ, ν, ψ, Q, M⟩ : Border U T) D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 Q0
        (⟨μ, ν, fun j => ψ (σ j), fun u i => Q u (π i), M.submatrix π σ⟩ : Border U T)
        ⟨μ, ν, ψ, Q, M⟩ = (Equiv.Perm.sign π : ℤ) * Equiv.Perm.sign σ := by
  classical
  let P : Matrix (Fin μ) (Fin μ) ℝ := Matrix.of fun i j => if i = σ j then 1 else 0
  let S : Matrix (Fin ν) (Fin ν) ℝ := Matrix.of fun i j => if π i = j then 1 else 0
  have hP : P.det = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
    have : P = σ⁻¹.permMatrix ℝ := by
      ext i j
      suffices (if i = σ j then (1 : ℝ) else 0) = if j = σ.symm i then 1 else 0 by
        simpa [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm] using this
      exact if_congr ((Equiv.eq_symm_apply σ).trans eq_comm).symm rfl rfl
    rw [this, Matrix.det_permutation, Equiv.Perm.sign_inv]
  have hS : S.det = ((Equiv.Perm.sign π : ℤ) : ℝ) := by
    have : S = π.permMatrix ℝ := by
      ext i j
      simp [S, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]
    rw [this, Matrix.det_permutation]
  have eψ : (fun j => ∑ i, P i j • ψ i) = fun j => ψ (σ j) := by
    funext j
    simp [P, ite_smul]
  have eM : M * P = M.submatrix id σ := by
    ext i j
    simp [P, Matrix.mul_apply]
  have eQ : (fun u => S.mulVec (Q u)) = fun u i => Q u (π i) := by
    funext u i
    simp [S, Matrix.mulVec, dotProduct]
  have eSM : S * (M * P) = M.submatrix π σ := by
    ext i j
    rw [eM]
    simp [S, Matrix.mul_apply]
  -- the border with the unknowns alone permuted
  have hmid : Border.IsFraming (⟨μ, ν, fun j => ψ (σ j), Q, M.submatrix id σ⟩ : Border U T) D
      U0 T0 Q0 :=
    isFraming_submatrix σ (Equiv.refl (Fin ν)) hg
  rw [← relSign_mul hD hf hmid hg rfl rfl]
  have h1 : relSign D (U0 : Set U) T0 Q0
      (⟨μ, ν, fun j => ψ (σ j), fun u i => Q u (π i), M.submatrix π σ⟩ : Border U T)
      ⟨μ, ν, fun j => ψ (σ j), Q, M.submatrix id σ⟩ = (Equiv.Perm.sign π : ℤ) := by
    have := relSign_changeRows hD (S := S) (ψ := fun j => ψ (σ j)) (Q := Q)
      (M := M.submatrix id σ) (by rw [eQ, ← eM, eSM]; exact hf) hmid
    rw [eQ, ← eM, eSM, eM, hS] at this
    rw [this]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  have h2 : relSign D (U0 : Set U) T0 Q0
      (⟨μ, ν, fun j => ψ (σ j), Q, M.submatrix id σ⟩ : Border U T)
      ⟨μ, ν, ψ, Q, M⟩ = (Equiv.Perm.sign σ : ℤ) := by
    have := relSign_changeColumns hD (P := P) (ψ := ψ) (Q := Q) (M := M)
      (by rw [eψ, eM]; exact hmid) hg
    rw [eψ, eM, hP] at this
    rw [this]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [h1, h2]

/-- The permutation of `Fin (c + a)` that moves the last `a` places to the front has the sign
`(-1) ^ (c * a)`. -/
theorem sign_finRotate_pow (c a : ℕ) :
    (Equiv.Perm.sign ((finRotate (c + a)) ^ a) : ℤ) = (-1) ^ (c * a) := by
  rw [map_pow]
  rcases Nat.eq_zero_or_pos (c + a) with h | h
  · obtain ⟨rfl, rfl⟩ : c = 0 ∧ a = 0 := ⟨by omega, by omega⟩
    simp
  obtain ⟨N, hN⟩ : ∃ N, c + a = N + 1 := ⟨c + a - 1, by omega⟩
  have : Equiv.Perm.sign (finRotate (c + a)) = (-1) ^ N := by
    rw [hN]
    exact (sign_finRotate _).trans (by simp)
  rw [this, ← pow_mul]
  push_cast
  have hp : N * a % 2 = c * a % 2 := by
    rcases Nat.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
    · subst hk
      rw [Nat.mul_mod, Nat.mul_mod c]
      have : (k + k) % 2 = 0 := by omega
      simp [this]
    · rw [Nat.mul_mod, Nat.mul_mod c]
      have : N % 2 = c % 2 := by omega
      rw [this]
  rw [← Nat.mod_add_div (N * a) 2, ← Nat.mod_add_div (c * a) 2, pow_add, pow_add, pow_mul, pow_mul,
    hp]
  simp

/-- The powers of the rotation add the exponent to the place. -/
theorem val_finRotate_pow (n k : ℕ) (i : Fin n) : (((finRotate n) ^ k) i : ℕ) = (i + k) % n := by
  have : NeZero n := ⟨(i.pos).ne'⟩
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih]
    simp [Nat.add_mod, ← add_assoc]

/-- The permutation of `Fin (m + c + a)` that keeps the first `m` places and moves the last `a`
to follow them. -/
def blockRotation (m c a : ℕ) : Equiv.Perm (Fin (m + c + a)) :=
  (finSumFinEquiv.trans (finCongr (Nat.add_assoc m c a).symm)).permCongr
    (Equiv.Perm.sumCongr 1 ((finRotate (c + a)) ^ c))

/-- The sign of that permutation. -/
theorem sign_blockRotation (m c a : ℕ) :
    (Equiv.Perm.sign (blockRotation m c a) : ℤ) = (-1) ^ (a * c) := by
  rw [blockRotation, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, map_one, one_mul]
  rw [show c + a = a + c from add_comm c a]
  exact sign_finRotate_pow a c

/-- The places after the rotation. -/
theorem val_blockRotation {m c a : ℕ} (h : m + a + c = m + c + a) (k : Fin (m + a + c)) :
    (blockRotation m c a (Fin.cast h k) : ℕ) =
      if (k : ℕ) < m then (k : ℕ) else m + ((k - m) + c) % (c + a) := by
  set k' : Fin (m + (c + a)) := finCongr (h.trans (Nat.add_assoc m c a)) k with hk'
  have e : blockRotation m c a (Fin.cast h k) = finCongr (Nat.add_assoc m c a).symm
      (finSumFinEquiv (Equiv.Perm.sumCongr 1 ((finRotate (c + a)) ^ c)
        (finSumFinEquiv.symm k'))) := rfl
  rw [e]
  have hk : (k' : ℕ) = k := rfl
  rw [← hk]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k'
  · simp
  · simp [val_finRotate_pow]

/-- The first places are kept. -/
theorem blockRotation_left {m c a : ℕ} (h : m + a + c = m + c + a) (i : Fin m) :
    blockRotation m c a (Fin.cast h (Fin.castAdd c (Fin.castAdd a i))) =
      Fin.castAdd a (Fin.castAdd c i) :=
  Fin.ext (by rw [val_blockRotation]; simp)

/-- The middle places go to the end. -/
theorem blockRotation_middle {m c a : ℕ} (h : m + a + c = m + c + a) (i : Fin a) :
    blockRotation m c a (Fin.cast h (Fin.castAdd c (Fin.natAdd m i))) = Fin.natAdd (m + c) i :=
  Fin.ext (by
    rw [val_blockRotation]
    simp only [Fin.val_castAdd, Fin.val_natAdd]
    rw [if_neg (by omega), show m + (i : ℕ) - m + c = c + i by omega,
      Nat.mod_eq_of_lt (by omega)]
    omega)

/-- The last places go to the middle. -/
theorem blockRotation_right {m c a : ℕ} (h : m + a + c = m + c + a) (i : Fin c) :
    blockRotation m c a (Fin.cast h (Fin.natAdd (m + a) i)) =
      Fin.castAdd a (Fin.natAdd m i) :=
  Fin.ext (by
    rw [val_blockRotation]
    simp only [Fin.val_castAdd, Fin.val_natAdd]
    rw [if_neg (by omega), show m + a + (i : ℕ) - m + c = (c + a) + i by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)])

/-- A border that is another with the unknowns and equations in another order. -/
theorem isFraming_reindex {f g : Border U T} (σ : Fin f.m ≃ Fin g.m) (π : Fin f.n ≃ Fin g.n)
    (hψ : ∀ j, f.ψ j = g.ψ (σ j)) (hQ : ∀ u i, f.Q u i = g.Q u (π i))
    (hM : ∀ i j, f.M i j = g.M (π i) (σ j)) (hg : g.IsFraming D U0 T0 Q0) :
    f.IsFraming D U0 T0 Q0 := by
  obtain ⟨μ', ν', P', G', K'⟩ := f
  obtain ⟨μ, ν, P, G, K⟩ := g
  have e : (⟨μ', ν', P', G', K'⟩ : Border U T) =
      ⟨μ', ν', fun j => P (σ j), fun u i => G u (π i), K.submatrix π σ⟩ := by
    rw [show P' = fun j => P (σ j) from funext hψ,
      show G' = fun u i => G u (π i) from funext fun u => funext (hQ u),
      show K' = K.submatrix π σ from Matrix.ext hM]
  rw [e]
  exact isFraming_submatrix σ π hg

/-- Two borders that differ by the order have the product of the signs of the two orders as
relative sign. -/
theorem relSign_reindex (hD : IsLinearMap ℝ fun u : U0 => D u) {f g : Border U T}
    (hm : f.m = g.m) (hn : f.n = g.n) (σ : Equiv.Perm (Fin g.m)) (π : Equiv.Perm (Fin g.n))
    (hψ : ∀ j, f.ψ j = g.ψ (σ (Fin.cast hm j)))
    (hQ : ∀ u i, f.Q u i = g.Q u (π (Fin.cast hn i)))
    (hM : ∀ i j, f.M i j = g.M (π (Fin.cast hn i)) (σ (Fin.cast hm j)))
    (hg : g.IsFraming D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 Q0 f g = (Equiv.Perm.sign π : ℤ) * Equiv.Perm.sign σ := by
  obtain ⟨μ', ν', P', G', K'⟩ := f
  obtain ⟨μ, ν, P, G, K⟩ := g
  change μ' = μ at hm
  change ν' = ν at hn
  subst hm hn
  rw [show P' = fun j => P (σ j) from funext hψ,
    show G' = fun u i => G u (π i) from funext fun u => funext (hQ u),
    show K' = K.submatrix π σ from Matrix.ext hM]
  exact relSign_permute hD σ π (isFraming_submatrix σ π hg) hg

omit [AddCommGroup U] [Module ℝ U] [Module ℝ T] in
/-- Stabilising the first of two borders stabilises their sum, up to the order of the places. -/
theorem stabilise_append_apply {b c : Border U T} {a : ℕ}
    (hm : ((stabilise b a).append c).m = (stabilise (b.append c) a).m)
    (hn : ((stabilise b a).append c).n = (stabilise (b.append c) a).n) :
    ∃ (σ : Equiv.Perm (Fin (stabilise (b.append c) a).m))
      (π : Equiv.Perm (Fin (stabilise (b.append c) a).n)),
      (∀ j, ((stabilise b a).append c).ψ j = (stabilise (b.append c) a).ψ (σ (Fin.cast hm j))) ∧
      (∀ u i, ((stabilise b a).append c).Q u i =
        (stabilise (b.append c) a).Q u (π (Fin.cast hn i))) ∧
      (∀ i j, ((stabilise b a).append c).M i j =
        (stabilise (b.append c) a).M (π (Fin.cast hn i)) (σ (Fin.cast hm j))) ∧
      (Equiv.Perm.sign π : ℤ) * Equiv.Perm.sign σ = (-1) ^ (a * (c.m + c.n)) := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨m', n', φ, R, N⟩ := c
  have hμ : m + a + m' = m + m' + a := by omega
  have hν : n + a + n' = n + n' + a := by omega
  refine ⟨blockRotation m m' a, blockRotation n n' a, fun j => ?_, fun u i => ?_, fun i j => ?_, ?_⟩
  · show Fin.append (Fin.append ψ (0 : Fin a → T)) φ j =
      Fin.append (Fin.append ψ φ) (0 : Fin a → T) (blockRotation m m' a (Fin.cast hμ j))
    change Fin (m + a + m') at j
    induction j using Fin.addCases with
    | left k =>
      induction k using Fin.addCases with
      | left i => simp [blockRotation_left]
      | right i => simp [blockRotation_middle]
    | right i => simp [blockRotation_right]
  · show Fin.append (Fin.append (Q u) (0 : Fin a → ℝ)) (R u) i =
      Fin.append (Fin.append (Q u) (R u)) (0 : Fin a → ℝ) (blockRotation n n' a (Fin.cast hν i))
    change Fin (n + a + n') at i
    induction i using Fin.addCases with
    | left k =>
      induction k using Fin.addCases with
      | left i => simp [blockRotation_left]
      | right i => simp [blockRotation_middle]
    | right i => simp [blockRotation_right]
  · change Fin (n + a + n') at i
    change Fin (m + a + m') at j
    show Fin.addCases (motive := fun _ => ℝ) (fun i₁ : Fin (n + a) => Fin.addCases (motive := fun _ => ℝ)
        (fun j₁ : Fin (m + a) => Fin.addCases (motive := fun _ => ℝ)
          (fun i' => Fin.addCases (motive := fun _ => ℝ) (M i') (0 : Fin a → ℝ) j₁)
          (fun i' => Fin.addCases (motive := fun _ => ℝ) (0 : Fin m → ℝ)
            ((1 : Matrix (Fin a) (Fin a) ℝ) i') j₁) i₁)
        (0 : Fin m' → ℝ) j)
        (fun i₂ => Fin.addCases (motive := fun _ => ℝ) (0 : Fin (m + a) → ℝ) (N i₂) j) i =
      Fin.addCases (motive := fun _ => ℝ) (fun i₁ : Fin (n + n') => Fin.addCases (motive := fun _ => ℝ)
        (fun j₁ : Fin (m + m') => Fin.addCases (motive := fun _ => ℝ)
          (fun i' => Fin.addCases (motive := fun _ => ℝ) (M i') (0 : Fin m' → ℝ) j₁)
          (fun i' => Fin.addCases (motive := fun _ => ℝ) (0 : Fin m → ℝ) (N i') j₁) i₁)
        (0 : Fin a → ℝ) (blockRotation m m' a (Fin.cast hμ j)))
        (fun i₂ => Fin.addCases (motive := fun _ => ℝ) (0 : Fin (m + m') → ℝ)
          ((1 : Matrix (Fin a) (Fin a) ℝ) i₂) (blockRotation m m' a (Fin.cast hμ j)))
        (blockRotation n n' a (Fin.cast hν i))
    induction i using Fin.addCases with
    | left k =>
      induction k using Fin.addCases with
      | left i =>
        induction j using Fin.addCases with
        | left l =>
          induction l using Fin.addCases with
          | left j => simp [blockRotation_left]
          | right j => simp [blockRotation_left, blockRotation_middle]
        | right j => simp [blockRotation_left, blockRotation_right]
      | right i =>
        induction j using Fin.addCases with
        | left l =>
          induction l using Fin.addCases with
          | left j => simp [blockRotation_left, blockRotation_middle]
          | right j => simp [blockRotation_middle]
        | right j => simp [blockRotation_middle, blockRotation_right]
    | right i =>
      induction j using Fin.addCases with
      | left l =>
        induction l using Fin.addCases with
        | left j => simp [blockRotation_left, blockRotation_right]
        | right j => simp [blockRotation_middle, blockRotation_right]
      | right j => simp [blockRotation_right]
  · change (Equiv.Perm.sign (blockRotation n n' a) : ℤ) * Equiv.Perm.sign (blockRotation m m' a) =
      (-1) ^ (a * (m' + n'))
    rw [sign_blockRotation, sign_blockRotation, ← pow_add]
    ring_nf

omit [AddCommGroup U] [Module ℝ U] [Module ℝ T] in
/-- The levels of a stabilised sum in the two orders. -/
theorem stabilise_append_level (b c : Border U T) (a : ℕ) :
    ((stabilise b a).append c).m = (stabilise (b.append c) a).m ∧
      ((stabilise b a).append c).n = (stabilise (b.append c) a).n := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨m', n', φ, R, N⟩ := c
  show m + a + m' = m + m' + a ∧ n + a + n' = n + n' + a
  omega

/-- The relative signs of three framings multiply. -/
theorem relSign_trans (hD : IsLinearMap ℝ fun u : U0 => D u) {f g k : Border U T}
    (hf : f.IsFraming D U0 T0 Q0) (hg : g.IsFraming D U0 T0 Q0) (hk : k.IsFraming D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 Q0 f g * relSign D (U0 : Set U) T0 Q0 g k =
      relSign D (U0 : Set U) T0 Q0 f k :=
  relSign_mul hD hf hg hk (hf.index_eq hD hg) (hg.index_eq hD hk)

/-- With a framing, the sum with the first border stabilised is a framing. -/
theorem isFraming_stabilise_append {b c : Border U T} (h0 : (fun _ => (0 : ℝ)) ∈ Q0)
    (hb : (b.append c).IsFraming D U0 T0 Q0) (a : ℕ) :
    ((stabilise b a).append c).IsFraming D U0 T0 Q0 := by
  obtain ⟨hm, hn⟩ := stabilise_append_level b c a
  obtain ⟨σ, π, h1, h2, h3, -⟩ := stabilise_append_apply hm hn
  exact isFraming_reindex ((finCongr hm).trans σ) ((finCongr hn).trans π) h1 h2 h3
    (isFraming_stabilise h0 hb a)

/-- A stabilisation moved past the border `c` multiplies the orientation by the sign of moving
`a` places past the unknowns and past the equations of `c`. -/
theorem relSign_stabilise_append (hD : IsLinearMap ℝ fun u : U0 => D u) {b c : Border U T}
    (h0 : (fun _ => (0 : ℝ)) ∈ Q0) (hb : (b.append c).IsFraming D U0 T0 Q0) (a : ℕ) :
    relSign D (U0 : Set U) T0 Q0 ((stabilise b a).append c) (b.append c) =
      (-1) ^ (a * (c.m + c.n)) := by
  obtain ⟨hm, hn⟩ := stabilise_append_level b c a
  obtain ⟨σ, π, h1, h2, h3, h4⟩ := stabilise_append_apply hm hn
  have hs := isFraming_stabilise h0 hb a
  rw [← relSign_trans hD (isFraming_stabilise_append h0 hb a) hs hb,
    relSign_reindex hD hm hn σ π h1 h2 h3 hs, h4, relSign_stabilise hD h0 hb a, mul_one]

omit [AddCommGroup U] [Module ℝ U] [Module ℝ T] in
/-- The border brought to a larger level, as a stabilisation. -/
theorem stabilise_eq_pad' (b : Border U T) {μ ν a : ℕ} (hμ : μ = b.m + a) (hν : ν = b.n + a) :
    stabilise b a = ⟨μ, ν, b.padψ μ, b.padQ ν, b.padM μ ν⟩ := by
  subst hμ hν
  exact stabilise_eq_pad b a

/-- Two framings followed by one border are compared by the minor of their common level, with
the sign of moving the added places past that border. -/
theorem relSign_append_eq_minor (hD : IsLinearMap ℝ fun u : U0 => D u) {f g c : Border U T}
    (h0 : (fun _ => (0 : ℝ)) ∈ Q0) (hf : (f.append c).IsFraming D U0 T0 Q0)
    (hg : (g.append c).IsFraming D U0 T0 Q0) {μ ν a b : ℕ} (hμ : μ = f.m + a)
    (hν : ν = f.n + a) (hμ' : μ = g.m + b) (hν' : ν = g.n + b) :
    relSign D (U0 : Set U) T0 Q0 (f.append c) (g.append c) = (-1) ^ ((a + b) * (c.m + c.n)) *
      (SignType.sign (appendMinor D (U0 : Set U) (f.padψ μ) (g.padψ μ) (f.padQ ν) (g.padQ ν)
        (f.padM μ ν) (g.padM μ ν) c).det : ℤ) := by
  have hsf := isFraming_stabilise_append h0 hf a
  have hsg := isFraming_stabilise_append h0 hg b
  have key := relSign_append_right hD (stabilise_eq_pad' f hμ hν ▸ hsf)
    (stabilise_eq_pad' g hμ' hν' ▸ hsg)
  rw [← stabilise_eq_pad' f hμ hν, ← stabilise_eq_pad' g hμ' hν',
    ← relSign_trans hD hsf hf hsg, ← relSign_trans hD hf hg hsg,
    relSign_comm hD (f := g.append c),
    relSign_stabilise_append hD h0 hf a, relSign_stabilise_append hD h0 hg b] at key
  rw [← key, add_mul, pow_add]
  rcases neg_one_pow_eq_or ℤ (a * (c.m + c.n)) with h | h <;>
    rcases neg_one_pow_eq_or ℤ (b * (c.m + c.n)) with h' | h' <;> rw [h, h'] <;> ring

/-- Exchanging two borders multiplies the orientation by the signs of exchanging their unknowns
and their equations. -/
theorem relSign_append_comm (hD : IsLinearMap ℝ fun u : U0 => D u) {f c : Border U T}
    (hg : (c.append f).IsFraming D U0 T0 Q0) :
    (f.append c).IsFraming D U0 T0 Q0 ∧
      relSign D (U0 : Set U) T0 Q0 (f.append c) (c.append f) =
        (-1) ^ (f.m * c.m + f.n * c.n) := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  obtain ⟨m', n', φ, R, N⟩ := c
  let σ : Equiv.Perm (Fin (m' + m)) := (finRotate (m' + m)) ^ m'
  let π : Equiv.Perm (Fin (n' + n)) := (finRotate (n' + n)) ^ n'
  have hl : ∀ {k k' : ℕ} (h : k + k' = k' + k) (i : Fin k),
      ((finRotate (k' + k)) ^ k') (Fin.cast h (Fin.castAdd k' i)) = Fin.natAdd k' i := fun h i =>
    Fin.ext (by
      rw [val_finRotate_pow]
      simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
      rw [Nat.mod_eq_of_lt (by omega), add_comm])
  have hr : ∀ {k k' : ℕ} (h : k + k' = k' + k) (i : Fin k'),
      ((finRotate (k' + k)) ^ k') (Fin.cast h (Fin.natAdd k i)) = Fin.castAdd k i := fun h i =>
    Fin.ext (by
      rw [val_finRotate_pow]
      simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
      rw [show ∀ k k' j : ℕ, k + j + k' = (k' + k) + j from fun k k' j => by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)])
  have hm : m + m' = m' + m := add_comm _ _
  have hn : n + n' = n' + n := add_comm _ _
  have h1 : ∀ j, Fin.append ψ φ j = Fin.append φ ψ (σ (Fin.cast hm j)) := fun j => by
    induction j using Fin.addCases <;> simp only [σ, hl, hr, Fin.append_left, Fin.append_right]
  have h2 : ∀ u i, Fin.append (Q u) (R u) i = Fin.append (R u) (Q u) (π (Fin.cast hn i)) :=
    fun u i => by
      induction i using Fin.addCases <;> simp only [π, hl, hr, Fin.append_left, Fin.append_right]
  have h3 : ∀ i j, (Border.append (⟨m, n, ψ, Q, M⟩ : Border U T) ⟨m', n', φ, R, N⟩).M i j =
      (Border.append (⟨m', n', φ, R, N⟩ : Border U T) ⟨m, n, ψ, Q, M⟩).M (π (Fin.cast hn i))
        (σ (Fin.cast hm j)) := by
    intro i j
    change Fin (n + n') at i
    change Fin (m + m') at j
    show Fin.addCases (motive := fun _ => ℝ)
        (fun i₁ : Fin n => Fin.addCases (motive := fun _ => ℝ) (M i₁) (0 : Fin m' → ℝ) j)
        (fun i₂ => Fin.addCases (motive := fun _ => ℝ) (0 : Fin m → ℝ) (N i₂) j) i =
      Fin.addCases (motive := fun _ => ℝ)
        (fun i₁ : Fin n' => Fin.addCases (motive := fun _ => ℝ) (N i₁) (0 : Fin m → ℝ)
          (σ (Fin.cast hm j)))
        (fun i₂ => Fin.addCases (motive := fun _ => ℝ) (0 : Fin m' → ℝ) (M i₂)
          (σ (Fin.cast hm j))) (π (Fin.cast hn i))
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [σ, π, hl, hr, Fin.addCases_left, Fin.addCases_right, Pi.zero_apply]
  refine ⟨isFraming_reindex (f := Border.append (⟨m, n, ψ, Q, M⟩ : Border U T) ⟨m', n', φ, R, N⟩)
      (g := Border.append (⟨m', n', φ, R, N⟩ : Border U T) ⟨m, n, ψ, Q, M⟩)
      ((finCongr hm).trans σ) ((finCongr hn).trans π) h1 h2 h3 hg,
    (relSign_reindex (f := Border.append (⟨m, n, ψ, Q, M⟩ : Border U T) ⟨m', n', φ, R, N⟩)
      (g := Border.append (⟨m', n', φ, R, N⟩ : Border U T) ⟨m, n, ψ, Q, M⟩)
      hD hm hn σ π h1 h2 h3 hg).trans ?_⟩
  show (Equiv.Perm.sign π : ℤ) * Equiv.Perm.sign σ = (-1) ^ (m * m' + n * n')
  simp only [σ, π]
  rw [add_comm m' m, add_comm n' n, sign_finRotate_pow, sign_finRotate_pow, ← pow_add,
    add_comm]

/-- Two framings preceded by one border are compared by the minor alone. -/
theorem relSign_append_left_eq_minor (hD : IsLinearMap ℝ fun u : U0 => D u) {f g c : Border U T}
    (h0 : (fun _ => (0 : ℝ)) ∈ Q0) (hf : (c.append f).IsFraming D U0 T0 Q0)
    (hg : (c.append g).IsFraming D U0 T0 Q0) {μ ν a b : ℕ} (hμ : μ = f.m + a)
    (hν : ν = f.n + a) (hμ' : μ = g.m + b) (hν' : ν = g.n + b) :
    relSign D (U0 : Set U) T0 Q0 (c.append f) (c.append g) =
      (SignType.sign (appendMinor D (U0 : Set U) (f.padψ μ) (g.padψ μ) (f.padQ ν) (g.padQ ν)
        (f.padM μ ν) (g.padM μ ν) c).det : ℤ) := by
  obtain ⟨hf', ef⟩ := relSign_append_comm hD hf
  obtain ⟨hg', eg⟩ := relSign_append_comm hD hg
  rw [← relSign_trans hD hf hg' hg, ← relSign_trans hD hf hf' hg', eg,
    relSign_append_eq_minor hD h0 hf' hg' hμ hν hμ' hν', relSign_comm hD (f := c.append f), ef]
  set z := (SignType.sign (appendMinor D (U0 : Set U) (f.padψ μ) (g.padψ μ) (f.padQ ν) (g.padQ ν)
        (f.padM μ ν) (g.padM μ ν) c).det : ℤ)
  rw [← mul_assoc, ← pow_add, mul_right_comm, ← pow_add]
  have hpar : Even (f.m * c.m + f.n * c.n + (a + b) * (c.m + c.n) +
      (g.m * c.m + g.n * c.n)) := by
    have e1 : f.m + g.m + (a + b) = 2 * μ := by omega
    have e2 : f.n + g.n + (a + b) = 2 * ν := by omega
    refine ⟨μ * c.m + ν * c.n, ?_⟩
    calc _ = (f.m + g.m + (a + b)) * c.m + (f.n + g.n + (a + b)) * c.n := by ring
      _ = _ := by rw [e1, e2]; ring
  rw [hpar.neg_one_pow, one_mul]

end FloerAnalysis.Orientation
