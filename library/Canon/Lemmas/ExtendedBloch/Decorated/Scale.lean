/-
Scaling the vectors of decorated simplices.
-/
import Canon.Lemmas.ExtendedBloch.Decorated.Values

/-!
# Scaled decorated simplices

The vectors at the vertices of a decorated simplex can be multiplied by exponentials `exp (s i)`,
when the number of each pair of vertices grows by `s i + s j`. The flattened tetrahedron does not
change.

## Main definitions and results

* `DecoratedSimplex.SignedVec.scale`, `DecoratedSimplex.Simplex.scale`.
* `DecoratedSimplex.Simplex.shape_scale`, `DecoratedSimplex.Simplex.flatP_scale`,
  `DecoratedSimplex.Simplex.flatQ_scale`.
-/

noncomputable section

open Complex CrossRatioCocycle
open scoped MatrixGroups

namespace DecoratedSimplex

namespace SignedVec

/-- A vector up to sign multiplied by `exp s`. -/
def scale (s : ℂ) (u : SignedVec) : SignedVec :=
  .mk (exp s • u.rep) (smul_ne_zero (exp_ne_zero s) u.rep_ne_zero)

/-- The multiple of the class of a vector. -/
theorem scale_mk (s : ℂ) (v : ℂ × ℂ) (hv : v ≠ 0) :
    scale s (mk v hv) = mk (exp s • v) (smul_ne_zero (exp_ne_zero s) hv) := by
  obtain ⟨r, hr, e⟩ := rep_mk v hv
  rw [scale, mk_eq_mk, e]
  rcases hr with rfl | rfl <;> simp

/-- Multiplication by `exp 0`. -/
@[simp]
theorem scale_zero (u : SignedVec) : scale 0 u = u := by
  conv_rhs => rw [← u.mk_rep]
  simp only [scale, exp_zero, one_smul]

/-- Multiplication by two exponentials. -/
theorem scale_scale (s t : ℂ) (u : SignedVec) : scale t (scale s u) = scale (s + t) u := by
  rw [← u.mk_rep, scale_mk, scale_mk, scale_mk]
  simp only [smul_smul, ← exp_add, add_comm t s]

/-- The action is linear. -/
theorem smul_scale (g : SL(2, ℂ)) (s : ℂ) (u : SignedVec) : g • scale s u = scale s (g • u) := by
  rw [← u.mk_rep, scale_mk, smul_mk, smul_mk, scale_mk]
  simp only [act_smul]

end SignedVec

/-- The squared determinant of two multiples. -/
theorem areaSq_scale (s t : ℂ) (u v : SignedVec) :
    areaSq (u.scale s) (v.scale t) = exp (2 * (s + t)) * areaSq u v := by
  rw [← u.mk_rep, ← v.mk_rep, SignedVec.scale_mk, SignedVec.scale_mk, areaSq_mk, areaSq_mk,
    area_smul_smul, mul_pow, ← exp_add, ← exp_nat_mul]
  norm_num

namespace Simplex

variable {k : ℕ}

/-- A decorated simplex with its vectors multiplied by exponentials. -/
def scale (s : Fin k → ℂ) (σ : Simplex k) : Simplex k where
  vertex i := (σ.vertex i).scale (s i)
  len i j := if i = j then 0 else σ.len i j + (s i + s j)
  len_comm i j := by
    rcases eq_or_ne i j with rfl | h
    · rfl
    · rw [if_neg h, if_neg h.symm, σ.len_comm, add_comm (s i)]
  len_self i := if_pos rfl
  exp_len i j h := by rw [if_neg h, areaSq_scale, mul_add, exp_add, σ.exp_len i j h, mul_comm]

/-- The vectors of a scaled simplex. -/
@[simp]
theorem scale_vertex (s : Fin k → ℂ) (σ : Simplex k) (i : Fin k) :
    (σ.scale s).vertex i = (σ.vertex i).scale (s i) :=
  rfl

/-- The numbers of a scaled simplex. -/
theorem scale_len (s : Fin k → ℂ) (σ : Simplex k) {i j : Fin k} (h : i ≠ j) :
    (σ.scale s).len i j = σ.len i j + (s i + s j) :=
  if_neg h

/-- Scaling by the exponentials of zero. -/
@[simp]
theorem scale_zero (σ : Simplex k) : σ.scale 0 = σ :=
  ext (funext fun _ => SignedVec.scale_zero _) fun _ _ h => by simp [scale_len _ _ h]

/-- Scaling twice. -/
theorem scale_scale (s t : Fin k → ℂ) (σ : Simplex k) :
    (σ.scale s).scale t = σ.scale (s + t) :=
  ext (funext fun _ => SignedVec.scale_scale _ _ _) fun _ _ h => by
    simp only [scale_len _ _ h, Pi.add_apply]
    ring

/-- Faces of scaled simplices. -/
theorem scale_face (s : Fin (k + 1) → ℂ) (σ : Simplex (k + 1)) (i : Fin (k + 1)) :
    (σ.scale s).face i = (σ.face i).scale (s ∘ i.succAbove) :=
  ext rfl fun j j' h => by
    rw [scale_len _ _ h, face_len, scale_len _ _ (Fin.succAbove_right_injective.ne h)]
    rfl

/-- Scaling commutes with the action. -/
theorem smul_scale (g : SL(2, ℂ)) (s : Fin k → ℂ) (σ : Simplex k) :
    g • σ.scale s = (g • σ).scale s :=
  ext (funext fun _ => SignedVec.smul_scale _ _ _) fun _ _ _ => rfl

variable (s : Fin 4 → ℂ) (σ : Simplex 4)

/-- Scaling keeps the shape. -/
@[simp]
theorem shape_scale : (σ.scale s).shape = σ.shape :=
  (σ.scale s).shape_eq_ratio (fun i => (σ.vertex i).rep) fun i => by
    obtain ⟨r, hr, e⟩ := SignedVec.rep_mk (exp (s i) • (σ.vertex i).rep)
      (smul_ne_zero (exp_ne_zero _) (σ.vertex i).rep_ne_zero)
    exact ⟨r * exp (s i), mul_ne_zero (by rcases hr with rfl | rfl <;> norm_num) (exp_ne_zero _),
      e.trans (smul_smul _ _ _)⟩

/-- Scaling keeps the first integer of the flattening. -/
@[simp]
theorem flatP_scale : (σ.scale s).flatP = σ.flatP :=
  flatFst_injective σ.shape <| by
    rw [flatFst_flatP]
    conv_lhs => rw [← shape_scale s σ, flatFst_flatP]
    simp only [w0, scale_len s σ (show (0 : Fin 4) ≠ 3 by decide),
      scale_len s σ (show (1 : Fin 4) ≠ 2 by decide),
      scale_len s σ (show (0 : Fin 4) ≠ 2 by decide),
      scale_len s σ (show (1 : Fin 4) ≠ 3 by decide)]
    ring

/-- Scaling keeps the second integer of the flattening. -/
@[simp]
theorem flatQ_scale : (σ.scale s).flatQ = σ.flatQ :=
  flatSnd_injective σ.shape <| by
    rw [flatSnd_flatQ]
    conv_lhs => rw [← shape_scale s σ, flatSnd_flatQ]
    simp only [w1, scale_len s σ (show (0 : Fin 4) ≠ 2 by decide),
      scale_len s σ (show (1 : Fin 4) ≠ 3 by decide),
      scale_len s σ (show (0 : Fin 4) ≠ 1 by decide),
      scale_len s σ (show (2 : Fin 4) ≠ 3 by decide)]
    ring

end Simplex

end DecoratedSimplex

end
