import Canon.AlgebraicTopology.Spectrum.Equivariant.Shift.Kit
import Mathlib.Topology.CompactOpen

universe u

namespace OrthogonalSpectrum.ShiftBuild

open CategoryTheory OnePoint

variable (X : OrthogonalSpectrum.{u}) (m : ℕ)

/-- The unit of `O(n)` acts trivially on `(sh_m X)ₙ`. -/
theorem shift_act_one (n : ℕ) (x : X.X (n + m)) : shiftAct X m n 1 x = x := by
  rw [shiftAct, blockOrth_one, X.act_one]

/-- The action of `O(n)` on `(sh_m X)ₙ` is multiplicative. -/
theorem shift_act_mul (n : ℕ) (A B : Matrix.orthogonalGroup (Fin n) ℝ) (x : X.X (n + m)) :
    shiftAct X m n (A * B) x = shiftAct X m n A (shiftAct X m n B x) := by
  rw [shiftAct, shiftAct, shiftAct, ← X.act_mul, ← blockOrth_mul, mul_one]

/-- The action of `O(n)` on `(sh_m X)ₙ` fixes the base point. -/
theorem shift_act_base (n : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    shiftAct X m n A (X.base (n + m)) = X.base (n + m) :=
  X.act_base _ _

/-- The action of `O(n)` on `(sh_m X)ₙ` is jointly continuous. -/
theorem shift_continuous_act (n : ℕ) :
    Continuous fun p : Matrix.orthogonalGroup (Fin n) ℝ × X.X (n + m) =>
      shiftAct X m n p.1 p.2 :=
  (X.continuous_act (n + m)).comp
    (((continuous_blockOrth_left rfl 1).comp continuous_fst).prodMk continuous_snd)

/-- The structure map of `sh_m X` is jointly continuous. -/
theorem shift_continuous_σ (n p k : ℕ) (h : n + p = k) :
    Continuous fun q : X.X (n + m) × OnePoint (Fin p → ℝ) => shiftσ X m n p k h q.1 q.2 :=
  (X.continuous_act (k + m)).comp
    (continuous_const.prodMk (X.continuous_σ (n + m) p (k + m) (by omega)))

/-- The structure map of `sh_m X` sends the base point to the base point. -/
theorem shift_σ_base (n p k : ℕ) (h : n + p = k) (v : OnePoint (Fin p → ℝ)) :
    shiftσ X m n p k h (X.base (n + m)) v = X.base (k + m) := by
  rw [shiftσ, X.σ_base, X.act_base]

/-- The structure map of `sh_m X` sends the point at infinity to the base point. -/
theorem shift_σ_infty (n p k : ℕ) (h : n + p = k) (x : X.X (n + m)) :
    shiftσ X m n p k h x ∞ = X.base (k + m) := by
  rw [shiftσ, X.σ_infty, X.act_base]

/-- The structure map of `sh_m X` with `ℝ⁰` is the identity. -/
theorem shift_σ_zero (n : ℕ) (x : X.X (n + m)) :
    shiftσ X m n 0 n rfl x ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) = x := by
  rw [shiftσ, shiftPerm_zero, permOrth_one, X.act_one]
  exact X.σ_zero (n + m) x

/-- The unit of `O(p)` acts trivially on `Sᵖ`. -/
theorem map_one_mulVec (p : ℕ) (v : OnePoint (Fin p → ℝ)) :
    OnePoint.map ((1 : Matrix.orthogonalGroup (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ).mulVec v
      = v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe w => exact congrArg _ (Matrix.one_mulVec w)

/-- `X.σ` takes `A ⊕ 1` out of its first argument: `σ(A x, v) = (A ⊕ 1_p) σ(x, v)`. -/
theorem σ_act_left {a p c : ℕ} (h : a + p = c) (A : Matrix.orthogonalGroup (Fin a) ℝ)
    (x : X.X a) (v : OnePoint (Fin p → ℝ)) :
    X.σ a p c h (X.act a A x) v = X.act c (blockOrth h A 1) (X.σ a p c h x v) := by
  have e := X.σ_equivariant a p c h A 1 (blockOrth h A 1) rfl x v
  rwa [map_one_mulVec] at e

/-- The structure maps of `sh_m X` are associative. -/
theorem shift_σ_assoc (n q p k l : ℕ) (h₁ : n + q = k) (h₂ : k + p = l) (x : X.X (n + m))
    (a : Fin q → ℝ) (b : Fin p → ℝ) :
    shiftσ X m k p l h₂ (shiftσ X m n q k h₁ x a) b =
      shiftσ X m n (q + p) l (by omega) x (Fin.append a b : Fin (q + p) → ℝ) := by
  simp only [shiftσ]
  rw [σ_act_left, X.σ_assoc, ← X.act_mul, permOrth_shiftPerm_assoc h₁ h₂ m]

/-- The structure maps of `sh_m X` are `O(n) × O(q)`-equivariant. -/
theorem shift_σ_equivariant (n q k : ℕ) (h : n + q = k) (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (B : Matrix.orthogonalGroup (Fin q) ℝ) (C : Matrix.orthogonalGroup (Fin k) ℝ)
    (hC : (C : Matrix (Fin k) (Fin k) ℝ) = blockSum h A.1 B.1) (x : X.X (n + m))
    (v : OnePoint (Fin q → ℝ)) :
    shiftσ X m n q k h (shiftAct X m n A x) (OnePoint.map (B : Matrix (Fin q) (Fin q) ℝ).mulVec v)
      = shiftAct X m k C (shiftσ X m n q k h x v) := by
  simp only [shiftσ, shiftAct]
  rw [X.σ_equivariant (n + m) q (k + m) (by omega) (blockOrth rfl A 1) B
      (blockOrth (by omega) (blockOrth rfl A 1) B) rfl, ← X.act_mul, ← X.act_mul,
    permOrth_shiftPerm_conj h m A B C hC]

/-- The axioms of `sh_m X` hold for every orthogonal spectrum `X` and every `m`. -/
theorem shiftAxioms : ShiftAxioms X m where
  act_one := shift_act_one X m
  act_mul := shift_act_mul X m
  act_base := shift_act_base X m
  continuous_act := shift_continuous_act X m
  continuous_σ := shift_continuous_σ X m
  σ_base := shift_σ_base X m
  σ_infty := shift_σ_infty X m
  σ_zero := shift_σ_zero X m
  σ_assoc := shift_σ_assoc X m
  σ_equivariant := shift_σ_equivariant X m

/-- Every orthogonal spectrum has a shift `sh_m X` (`ShiftStatement`).
See more: Schwede, Global homotopy theory, Construction 3.1.21, (3.1.22).
Catalogue: ht-con-shift-of-a-spectrum. -/
theorem shiftStatement : ShiftStatement.{u} := fun X m => shiftAxioms X m

end OrthogonalSpectrum.ShiftBuild

namespace OrthogonalSpectrum.ShiftBuild

open OnePoint OrthogonalSpectrum.ShiftBuild

variable (X : OrthogonalSpectrum.{u}) (m : ℕ)

/-- The class map `Xₙ × Sᵐ → Xₙ ∧ Sᵐ` is a quotient map. -/
theorem isQuotientMap_smashLevel (n : ℕ) :
    Topology.IsQuotientMap (fun q : X.X n × OnePoint (Fin m → ℝ) =>
      (Quot.mk _ q : SmashLevel X m n)) :=
  isQuotientMap_quot_mk

/-- The `O(n)`-action on `Xₙ ∧ Sᵐ` is jointly continuous. -/
theorem smash_continuous_act (n : ℕ) :
    Continuous fun p : Matrix.orthogonalGroup (Fin n) ℝ × SmashLevel X m n =>
      smashAct X m n p.1 p.2 := by
  have := locallyCompactSpace_orthogonalGroup n
  refine (isQuotientMap_smashLevel X m n).continuous_lift_prod_right
    (g := fun p : Matrix.orthogonalGroup (Fin n) ℝ × SmashLevel X m n =>
      smashAct X m n p.1 p.2) ?_
  exact continuous_quot_mk.comp
    (((X.continuous_act n).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))

/-- The structure map `(Xₙ ∧ Sᵐ) × Sᵖ → X_k ∧ Sᵐ` is jointly continuous. -/
theorem smash_continuous_σ (n p k : ℕ) (h : n + p = k) :
    Continuous fun q : SmashLevel X m n × OnePoint (Fin p → ℝ) => smashσ X m n p k h q.1 q.2 := by
  have := locallyCompactSpace_sphere p
  refine (isQuotientMap_smashLevel X m n).continuous_lift_prod_left
    (g := fun q : SmashLevel X m n × OnePoint (Fin p → ℝ) => smashσ X m n p k h q.1 q.2) ?_
  exact continuous_quot_mk.comp
    (((X.continuous_σ n p k h).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_snd.comp continuous_fst))

/-- The `O(n)`-action on `Xₙ ∧ Sᵐ` is unital. -/
theorem smash_act_one (n : ℕ) (z : SmashLevel X m n) : smashAct X m n 1 z = z := by
  induction z using Quot.ind with
  | mk q => exact congrArg (Quot.mk _) (Prod.ext (X.act_one n q.1) rfl)

/-- The `O(n)`-action on `Xₙ ∧ Sᵐ` is multiplicative. -/
theorem smash_act_mul (n : ℕ) (A B : Matrix.orthogonalGroup (Fin n) ℝ) (z : SmashLevel X m n) :
    smashAct X m n (A * B) z = smashAct X m n A (smashAct X m n B z) := by
  induction z using Quot.ind with
  | mk q => exact congrArg (Quot.mk _) (Prod.ext (X.act_mul n A B q.1) rfl)

/-- The `O(n)`-action on `Xₙ ∧ Sᵐ` fixes the basepoint. -/
theorem smash_act_base (n : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    smashAct X m n A (SmashProduct.base _ _) = SmashProduct.base _ _ :=
  congrArg (Quot.mk _) (Prod.ext (X.act_base n A) rfl)

/-- The structure map of `X ∧ Sᵐ` sends the basepoint to the basepoint. -/
theorem smash_σ_base (n p k : ℕ) (h : n + p = k) (v : OnePoint (Fin p → ℝ)) :
    smashσ X m n p k h (SmashProduct.base _ _) v = SmashProduct.base _ _ :=
  congrArg (Quot.mk _) (Prod.ext (X.σ_base n p k h v) rfl)

/-- The structure map of `X ∧ Sᵐ` sends `z ∧ ∞` to the basepoint. -/
theorem smash_σ_infty (n p k : ℕ) (h : n + p = k) (z : SmashLevel X m n) :
    smashσ X m n p k h z ∞ = SmashProduct.base _ _ := by
  induction z using Quot.ind with
  | mk q =>
    show Quot.mk _ (X.σ n p k h q.1 ∞, q.2) = Quot.mk _ (X.base k, ∞)
    rw [X.σ_infty]
    exact Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩

/-- The structure map of `X ∧ Sᵐ` at `p = 0` and the point `0 ∈ S⁰` is the identity. -/
theorem smash_σ_zero (n : ℕ) (z : SmashLevel X m n) :
    smashσ X m n 0 n rfl z ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) = z := by
  induction z using Quot.ind with
  | mk q => exact congrArg (Quot.mk _) (Prod.ext (X.σ_zero n q.1) rfl)

/-- The structure maps of `X ∧ Sᵐ` are associative. -/
theorem smash_σ_assoc (n q p k l : ℕ) (h₁ : n + q = k) (h₂ : k + p = l) (z : SmashLevel X m n)
    (a : Fin q → ℝ) (b : Fin p → ℝ) :
    smashσ X m k p l h₂ (smashσ X m n q k h₁ z a) b =
      smashσ X m n (q + p) l (by omega) z (Fin.append a b : Fin (q + p) → ℝ) := by
  induction z using Quot.ind with
  | mk r => exact congrArg (Quot.mk _) (Prod.ext (X.σ_assoc n q p k l h₁ h₂ r.1 a b) rfl)

/-- The structure maps of `X ∧ Sᵐ` are `O(n) × O(q)`-equivariant. -/
theorem smash_σ_equivariant (n q k : ℕ) (h : n + q = k) (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (B : Matrix.orthogonalGroup (Fin q) ℝ) (C : Matrix.orthogonalGroup (Fin k) ℝ)
    (hC : (C : Matrix (Fin k) (Fin k) ℝ) = blockSum h A.1 B.1) (z : SmashLevel X m n)
    (v : OnePoint (Fin q → ℝ)) :
    smashσ X m n q k h (smashAct X m n A z) (OnePoint.map (B : Matrix (Fin q) (Fin q) ℝ).mulVec v)
      = smashAct X m k C (smashσ X m n q k h z v) := by
  induction z using Quot.ind with
  | mk r =>
    exact congrArg (Quot.mk _) (Prod.ext (X.σ_equivariant n q k h A B C hC r.1 v) rfl)

/-- The axioms of an orthogonal spectrum hold for `(Xₙ ∧ Sᵐ, smashAct, smashσ)`. -/
theorem smashAxioms : SmashAxioms X m where
  act_one := smash_act_one X m
  act_mul := smash_act_mul X m
  act_base := smash_act_base X m
  continuous_act := smash_continuous_act X m
  continuous_σ := smash_continuous_σ X m
  σ_base := smash_σ_base X m
  σ_infty := smash_σ_infty X m
  σ_zero := smash_σ_zero X m
  σ_assoc := smash_σ_assoc X m
  σ_equivariant := smash_σ_equivariant X m

/-- Every orthogonal spectrum has a suspension `X ∧ Sᵐ` (`SmashStatement`).
See more: Schwede, Global homotopy theory, p. 238, prose before Construction 3.1.21 (case A = S^W
of Construction 3.1.19).
Catalogue: ht-con-suspension-and-loop-functor-by-a-representation-sphere. -/
theorem smashStatement : SmashStatement.{u} := smashAxioms

end OrthogonalSpectrum.ShiftBuild

namespace OrthogonalSpectrum.ShiftBuild

open CategoryTheory OnePoint

variable {G : Type} [Group G] (X : GSpectrum.{u} G) {m : ℕ}
  (ρ : G →* Matrix.orthogonalGroup (Fin m) ℝ)

/-- On representatives: `σ(g x, ρ(g) v) = (1 ⊕ ρ g) (g σ(x, v))`. -/
theorem σ_gAct (g : G) (n : ℕ) (x : X.V.X n) (v : OnePoint (Fin m → ℝ)) :
    X.V.σ n m (n + m) rfl ((X.ρ g).f n x)
        (OnePoint.map (ρ g : Matrix (Fin m) (Fin m) ℝ).mulVec v) =
      X.V.act (n + m) (blockOrth rfl 1 (ρ g)) ((X.ρ g).f (n + m) (X.V.σ n m (n + m) rfl x v)) := by
  rw [(X.ρ g).f_σ]
  have e := X.V.σ_equivariant n m (n + m) rfl 1 (ρ g) (blockOrth rfl 1 (ρ g)) rfl
    ((X.ρ g).f n x) v
  rwa [X.V.act_one] at e

/-- `λ^V_X : X ∧ S^V → sh_V X` commutes with the actions of `G` (`LambdaGStatement`).
See more: Schwede, Global homotopy theory, (3.1.23).
Catalogue: ht-con-comparison-morphism-v-x-x-s-v-sh-v-x. -/
theorem lambdaGStatement : LambdaGStatement X ρ := fun g n z => by
  induction z using Quot.ind with
  | mk q => exact σ_gAct X ρ g n q.1 q.2

end OrthogonalSpectrum.ShiftBuild
