/-
Signs of borders with one unknown and one equation.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra

/-!
# Borders by one column

An operator of index zero that moves with a time is bordered by the column of the time and by one
equation in the time and the unknown.  Two such borders with the same column differ by the sign of
the quotient of their equations on a solution of the equation with the time.  The time itself as
the equation gives the orientation of the border with no unknown and no equation.

## Main definitions

* `FarFloer.Signs.columnBorder`: the borders.

## Main results

* `FarFloer.Signs.relSign_columnBorder`: the comparison of two equations.
* `FarFloer.Signs.relSign_empty_columnBorder`: the time as the equation.
-/

open Set SingularInstanton

noncomputable section

namespace FarFloer.Signs

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : U → T} {e : T} {q q' : U → ℝ}
  {α α' : ℝ}

/-- The border by the column `e` and the equation `q u + α c`. -/
def columnBorder (e : T) (q : U → ℝ) (α : ℝ) : Border U T :=
  ⟨1, 1, fun _ => e, fun u _ => q u, fun _ _ => α⟩

/-- The border with no unknown and no equation. -/
def emptyBorder : Border U T :=
  ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩

omit [AddCommGroup U] [Module ℝ U] in
/-- The value of the extension by a column and an equation. -/
theorem extend_columnBorder (x : U × (Fin 1 → ℝ)) :
    Border.extend D (fun _ : Fin 1 => e) (fun u (_ : Fin 1) => q u) (fun (_ _ : Fin 1) => α) x =
      (D x.1 + x.2 0 • e, fun _ => q x.1 + α * x.2 0) := by
  refine Prod.ext (by simp [Border.extend]) (funext fun i => ?_)
  simp [Border.extend, Matrix.mulVec, dotProduct]

/-- **Two equations with one column** differ by the sign of the quotient of their values on a
solution of the equation with the time. -/
theorem relSign_columnBorder (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hf : (columnBorder e q α).IsFraming D U0 T0 Q0)
    (hg : (columnBorder e q' α').IsFraming D U0 T0 Q0) {u : U} (hu : u ∈ U0) {c : ℝ}
    (hk : D u + c • e = 0) (hne : q' u + α' * c ≠ 0) :
    relSign D (U0 : Set U) T0 Q0 (columnBorder e q α) (columnBorder e q' α') =
      (SignType.sign ((q' u + α' * c)⁻¹ * (q u + α * c)) : ℤ) := by
  refine (FloerAnalysis.Orientation.relSign_eq_sign_compMatrix hD hf hg).trans ?_
  set v := (q' u + α' * c)⁻¹
  have hv : v * (q' u + α' * c) = 1 := inv_mul_cancel₀ hne
  have hsm : ∀ {k : U → ℝ} {β : ℝ}, (columnBorder e k β).IsFraming D U0 T0 Q0 →
      k (v • u) = v * k u := fun h => congrFun (h.2.2.2.1 v u hu) (0 : Fin 1)
  have hz : ∀ {k : U → ℝ} {β : ℝ}, (columnBorder e k β).IsFraming D U0 T0 Q0 → k 0 = 0 :=
    fun {k β} h => by
      have h1 : k ((0 : ℝ) • (0 : U)) = 0 * k 0 :=
        congrFun (h.2.2.2.1 0 0 U0.zero_mem) (0 : Fin 1)
      simpa using h1
  have hD0 : D 0 = 0 := hD.map_zero
  have hDv : D (v • u) = v • D u := hD.map_smul v ⟨u, hu⟩
  have h0 : Border.solve D (U0 : Set U) (fun _ : Fin 1 => e) (fun w (_ : Fin 1) => q' w)
      (fun (_ _ : Fin 1) => α') (0, 0) = 0 := by
    refine Border.solve_eq (hg.2.2.2.2 0 T0.zero_mem (0 : Fin 1 → ℝ)) ⟨U0.zero_mem,
      (extend_columnBorder _).trans ?_⟩
    exact Prod.ext (by simp [hD0]) (funext fun i => by simp [hz hg])
  have h1 : Border.solve D (U0 : Set U) (fun _ : Fin 1 => e) (fun w (_ : Fin 1) => q' w)
      (fun (_ _ : Fin 1) => α') (0, Pi.single 0 1) = (v • u, fun _ => v * c) := by
    refine Border.solve_eq (hg.2.2.2.2 0 T0.zero_mem _) ⟨U0.smul_mem v hu,
      (extend_columnBorder _).trans (Prod.ext ?_ (funext fun i => ?_))⟩
    · show D (v • u) + (v * c) • e = 0
      rw [hDv, mul_smul, ← smul_add, hk, smul_zero]
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      show q' (v • u) + α' * (v * c) = (Pi.single 0 1 : Fin 1 → ℝ) 0
      rw [hsm hg, Pi.single_eq_same, mul_left_comm, ← mul_add]
      exact hv
  have hM : Border.compMatrix D (U0 : Set U) (fun _ : Fin 1 => e) (fun _ : Fin 1 => e)
      (fun w (_ : Fin 1) => q w) (fun w (_ : Fin 1) => q' w) (fun (_ _ : Fin 1) => α)
      (fun (_ _ : Fin 1) => α') =
      Matrix.fromBlocks 1 (Matrix.of fun _ _ => v * c) 0
        (Matrix.of fun _ _ => v * (q u + α * c)) := by
    ext l k
    rcases k with j | i
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      rcases l with j' | i' <;>
        simp [Border.compMatrix, h0, Matrix.one_apply, hz hf, hz hg, Subsingleton.elim _ (0 : Fin 1)]
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      rcases l with j' | i'
      · simp [Border.compMatrix, h1]
      · obtain rfl : i' = 0 := Subsingleton.elim i' 0
        simp [Border.compMatrix, h1, Matrix.mulVec, dotProduct, hsm hf, hsm hg]
        erw [Pi.sub_apply, Pi.sub_apply]
        linear_combination -hv
  rw [show (SignType.sign (Border.compMatrix D (U0 : Set U) (fun _ : Fin 1 => e)
      (fun _ : Fin 1 => e) (fun w (_ : Fin 1) => q w) (fun w (_ : Fin 1) => q' w)
      (fun (_ _ : Fin 1) => α) (fun (_ _ : Fin 1) => α')).det : ℤ) = _ from by
    rw [hM, Matrix.det_fromBlocks_zero₂₁]]
  simp

/-- **The time as the equation** gives the orientation of the border with no unknown and no
equation. -/
theorem relSign_empty_columnBorder (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hf : (emptyBorder : Border U T).IsFraming D U0 T0 Q0)
    (hg : (columnBorder e (fun _ => 0) 1).IsFraming D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 Q0 emptyBorder (columnBorder e (fun _ => 0) 1) = 1 := by
  rw [relSign_eq hD hf hg (μ := 1) (ν := 1) (a := 1) (b := 0) rfl rfl rfl rfl]
  have hψ : (emptyBorder : Border U T).padψ 1 = 0 := rfl
  have hQ : (emptyBorder : Border U T).padQ 1 = 0 := rfl
  have hMp : (emptyBorder : Border U T).padM 1 1 = fun _ _ => 1 :=
    Matrix.ext fun i j => by simp [Border.padM, emptyBorder]
  have hψ' : (columnBorder e (fun _ : U => 0) 1).padψ 1 = fun _ => e :=
    funext fun j => dif_pos j.isLt
  have hQ' : (columnBorder e (fun _ : U => 0) 1).padQ 1 = fun _ _ => (0 : ℝ) :=
    funext fun w => funext fun i => dif_pos i.isLt
  have hM' : (columnBorder e (fun _ : U => 0) 1).padM 1 1 = fun _ _ => 1 :=
    Matrix.ext fun i j => (dif_pos i.isLt).trans (dif_pos j.isLt)
  rw [hψ, hQ, hMp, hψ', hQ', hM']
  have hp : ∀ f ∈ T0, ∀ y : Fin 1 → ℝ, (Border.solve D (U0 : Set U) (fun _ : Fin 1 => e)
      (fun (_ : U) (_ : Fin 1) => (0 : ℝ)) (fun (_ _ : Fin 1) => (1 : ℝ)) (f, y)).2 = y := by
    intro f hf y
    have hu : ∃! x : U × (Fin 1 → ℝ), x.1 ∈ (U0 : Set U) ∧ Border.extend D (fun _ : Fin 1 => e)
        (fun (_ : U) (_ : Fin 1) => (0 : ℝ)) (fun (_ _ : Fin 1) => (1 : ℝ)) x = (f, y) :=
      hg.2.2.2.2 f hf y
    obtain ⟨-, h⟩ := Border.solve_spec hu.exists
    funext i
    have := congrFun (congrArg Prod.snd h) i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simpa [Border.extend, Matrix.mulVec, dotProduct] using this
  have he : e ∈ T0 := hg.1 (0 : Fin 1)
  have hM : Border.compMatrix D (U0 : Set U) (0 : Fin 1 → T) (fun _ => e) 0
      (fun (_ : U) (_ : Fin 1) => (0 : ℝ)) (fun _ _ => 1) (fun (_ _ : Fin 1) => (1 : ℝ)) =
      Matrix.fromBlocks 1 (Matrix.of fun _ _ => 1) 0 1 := by
    have h1 := hp (-e) (T0.neg_mem he) 0
    have h2 := fun i : Fin 1 => hp 0 T0.zero_mem (Pi.single i 1)
    ext l k
    rcases k with j | i <;> rcases l with j' | i' <;>
      simp [Border.compMatrix, h1, h2, Subsingleton.elim _ (0 : Fin 1)]
    exact sub_self (1 : ℝ)
  rw [hM, Matrix.det_fromBlocks_zero₂₁]
  simp

end FarFloer.Signs

end
