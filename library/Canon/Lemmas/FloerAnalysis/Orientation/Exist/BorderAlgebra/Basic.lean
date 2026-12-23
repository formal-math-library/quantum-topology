/-
Relative signs of changed borders.
-/
import Canon.InstantonFloer.Orientation
import Canon.Lemmas.InstantonFloer.TransportCompose.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Relative signs of changed borders

* `FloerAnalysis.Orientation.relSign_changeRows`, `relSign_changeColumns`: a change by matrices.
* `FloerAnalysis.Orientation.relSign_reindex`: a change of the order.
* `FloerAnalysis.Orientation.relSign_stabilise`: stabilisation.
* `FloerAnalysis.Orientation.relSign_eq_sign_compMatrix`: at a common level the relative sign is
  read from the comparison matrix of the borders.
* `FloerAnalysis.Orientation.stabilise`: the border `b` with `a` further unknowns and equations,
  joined by an identity matrix.
* `FloerAnalysis.Orientation.stabilise_level`: the level of a stabilised border.
* `FloerAnalysis.Orientation.stabilise_eq_pad`: a stabilised border is the border brought to the
  larger level.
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
        exact le_antisymm (le_sub_iff_add_le'.1 e'.le) (sub_le_iff_le_add'.1 e'.ge)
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

end FloerAnalysis.Orientation
