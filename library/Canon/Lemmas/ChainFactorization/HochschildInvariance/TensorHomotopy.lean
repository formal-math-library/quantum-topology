/-
Homotopies on tensor algebras.
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.TensorAlgebra.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Homotopies on tensor algebras

A linear map `h` between modules and two further maps `a`, `b` give a map of tensor algebras that
applies `h` to one letter, `a` to those before it and `b` to those after it.  Differentials and
homotopies of tensor algebras are of this kind.

* `ChainFactorization.letterMap`: this map.
* `ChainFactorization.letterMap_homotopy`: a homotopy between the identity and a map `φ` of modules
  gives one between the identity and the map `φ` of tensor algebras.
-/

universe w v v'

namespace ChainFactorization

noncomputable section

open TensorAlgebra

variable {K : Type w} [CommRing K] {V : Type v} [AddCommGroup V] [Module K V] {W : Type v'}
  [AddCommGroup W] [Module K W]

/-- A linear map applied to all letters. -/
def lettersMap (a : V →ₗ[K] W) : TensorAlgebra K V →ₐ[K] TensorAlgebra K W := lift K (ι K ∘ₗ a)

theorem lettersMap_ι (a : V →ₗ[K] W) (v : V) : lettersMap a (ι K v) = ι K (a v) :=
  lift_ι_apply _ _

/-- The triangular matrices with diagonal `a`, `b` and `h` in the corner. -/
def triangular (a b h : V →ₗ[K] W) :
    TensorAlgebra K V →ₐ[K] Matrix (Fin 2) (Fin 2) (TensorAlgebra K W) :=
  lift K
    { toFun v := !![ι K (a v), ι K (h v); 0, ι K (b v)]
      map_add' v w := by ext i j; fin_cases i <;> fin_cases j <;> simp
      map_smul' c v := by ext i j; fin_cases i <;> fin_cases j <;> simp }

/-- The sum over the letters of a word, with `h` applied to the letter, `a` to the letters before
it and `b` to those after it. -/
def letterMap (a b h : V →ₗ[K] W) : TensorAlgebra K V →ₗ[K] TensorAlgebra K W where
  toFun x := triangular a b h x 0 1
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl

theorem triangular_apply (a b h : V →ₗ[K] W) (x : TensorAlgebra K V) :
    triangular a b h x 0 0 = lettersMap a x ∧ triangular a b h x 1 0 = 0 ∧
      triangular a b h x 1 1 = lettersMap b x := by
  induction x using TensorAlgebra.induction with
  | algebraMap r => simp [Matrix.algebraMap_matrix_apply]
  | ι v => simp [triangular, lettersMap]
  | mul x y hx hy => simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hy]
  | add x y hx hy => simp [hx, hy]

theorem letterMap_algebraMap (a b h : V →ₗ[K] W) (r : K) :
    letterMap a b h (algebraMap K _ r) = 0 := by
  simp [letterMap, Matrix.algebraMap_matrix_apply]

theorem letterMap_one (a b h : V →ₗ[K] W) : letterMap a b h 1 = 0 := by
  simpa using letterMap_algebraMap a b h (1 : K)

theorem letterMap_ι (a b h : V →ₗ[K] W) (v : V) : letterMap a b h (ι K v) = ι K (h v) := by
  simp [letterMap, triangular]

theorem letterMap_mul (a b h : V →ₗ[K] W) (x y : TensorAlgebra K V) :
    letterMap a b h (x * y) =
      lettersMap a x * letterMap a b h y + letterMap a b h x * lettersMap b y := by
  simp [letterMap, Matrix.mul_apply, Fin.sum_univ_two, triangular_apply]

theorem letterMap_neg (a b h : V →ₗ[K] W) (x : TensorAlgebra K V) :
    letterMap a b (-h) x = -letterMap a b h x := by
  induction x using TensorAlgebra.induction with
  | algebraMap r => simp [letterMap_algebraMap]
  | ι v => simp [letterMap_ι]
  | mul x y hx hy => rw [letterMap_mul, letterMap_mul, hx, hy, mul_neg, neg_mul, neg_add]
  | add x y hx hy => rw [map_add, map_add, hx, hy, neg_add]

theorem lettersMap_id (x : TensorAlgebra K V) : lettersMap LinearMap.id x = x := by
  have h : lettersMap (LinearMap.id : V →ₗ[K] V) = AlgHom.id K _ :=
    hom_ext (LinearMap.ext fun v => lettersMap_ι _ v)
  rw [h, AlgHom.id_apply]

variable {V' W' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']

theorem lettersMap_lettersMap (a : V →ₗ[K] W) (b : W →ₗ[K] W') (x : TensorAlgebra K V) :
    lettersMap b (lettersMap a x) = lettersMap (b ∘ₗ a) x := by
  have h : (lettersMap b).comp (lettersMap a) = lettersMap (b ∘ₗ a) :=
    hom_ext (LinearMap.ext fun v => by simp [lettersMap_ι])
  exact congrArg (fun g : TensorAlgebra K V →ₐ[K] TensorAlgebra K W' => g x) h

/-- Maps of modules that commute with the three given ones give commuting maps of tensor
algebras. -/
theorem lettersMap_letterMap {a b h : V →ₗ[K] W} {a' b' h' : V' →ₗ[K] W'} {c : V →ₗ[K] V'}
    {c' : W →ₗ[K] W'} (ha : c' ∘ₗ a = a' ∘ₗ c) (hb : c' ∘ₗ b = b' ∘ₗ c) (hh : c' ∘ₗ h = h' ∘ₗ c)
    (x : TensorAlgebra K V) :
    lettersMap c' (letterMap a b h x) = letterMap a' b' h' (lettersMap c x) := by
  induction x using TensorAlgebra.induction with
  | algebraMap r => simp [letterMap_algebraMap]
  | ι v =>
    rw [letterMap_ι, lettersMap_ι, lettersMap_ι, letterMap_ι]
    exact congrArg (ι K) (LinearMap.congr_fun hh v)
  | mul x y hx hy =>
    simp only [letterMap_mul, map_add, map_mul, hx, hy, lettersMap_lettersMap, ha, hb]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **A homotopy of modules gives one of tensor algebras.** -/
theorem letterMap_homotopy {ε d φ h : V →ₗ[K] V} (hε : ε ∘ₗ ε = LinearMap.id)
    (hd : ε ∘ₗ d = -d ∘ₗ ε) (hh : ε ∘ₗ h = -h ∘ₗ ε) (hφ : φ ∘ₗ ε = ε ∘ₗ φ) (hφd : φ ∘ₗ d = d ∘ₗ φ)
    (hdh : d ∘ₗ h + h ∘ₗ d = φ - LinearMap.id) (x : TensorAlgebra K V) :
    letterMap ε LinearMap.id d (letterMap ε φ h x) +
      letterMap ε φ h (letterMap ε LinearMap.id d x) = lettersMap φ x - x := by
  have h₁ : ∀ x, letterMap ε LinearMap.id d (lettersMap ε x) =
      -lettersMap ε (letterMap ε LinearMap.id d x) := fun x => by
    rw [lettersMap_letterMap (a' := ε) (b' := LinearMap.id) (h' := -d) (c := ε) rfl rfl hd,
      letterMap_neg, neg_neg]
  have h₂ : ∀ x, letterMap ε φ h (lettersMap ε x) = -lettersMap ε (letterMap ε φ h x) :=
    fun x => by
      rw [lettersMap_letterMap (a' := ε) (b' := φ) (h' := -h) (c := ε) rfl hφ.symm hh,
        letterMap_neg, neg_neg]
  have h₃ : ∀ x, letterMap ε LinearMap.id d (lettersMap φ x) =
      lettersMap φ (letterMap ε LinearMap.id d x) := fun x =>
    (lettersMap_letterMap hφ (b := LinearMap.id) (b' := LinearMap.id) rfl hφd x).symm
  induction x using TensorAlgebra.induction with
  | algebraMap r => simp [letterMap_algebraMap]
  | ι v =>
    simp only [letterMap_ι, lettersMap_ι, ← map_add, ← map_sub]
    exact congrArg (ι K) (LinearMap.congr_fun hdh v)
  | mul x y hx hy =>
    simp only [letterMap_mul, map_add, map_mul, lettersMap_id, h₁, h₂, h₃, lettersMap_lettersMap,
      hε, LinearMap.id_comp]
    refine Eq.trans ?_ (congrArg₂ (· + ·) (congrArg (x * ·) hy)
      (congrArg (· * lettersMap φ y) hx) |>.trans ?_)
    · noncomm_ring
    · noncomm_ring
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, map_add, add_sub_add_comm, ← hx, ← hy]
    abel

variable (K V) in
/-- The span of the words of less than `n` letters. -/
def shortWords : ℕ → Submodule K (TensorAlgebra K V)
  | 0 => ⊥
  | n + 1 => 1 ⊔ shortWords n * LinearMap.range (ι K)

theorem mul_ι_mem {n : ℕ} {x : TensorAlgebra K V} (hx : x ∈ shortWords K V n) (v : V) :
    x * ι K v ∈ shortWords K V (n + 1) :=
  Submodule.mem_sup_right (Submodule.mul_mem_mul hx ⟨v, rfl⟩)

theorem one_mem_shortWords (n : ℕ) : (1 : TensorAlgebra K V) ∈ shortWords K V (n + 1) :=
  Submodule.mem_sup_left (Submodule.one_le.1 le_rfl)

/-- What holds for the unit and, with a word, for the word followed by a letter, holds for all
short words. -/
theorem shortWords_le {n : ℕ} {S : Submodule K (TensorAlgebra K V)}
    (h₁ : (1 : TensorAlgebra K V) ∈ S) (h : ∀ x ∈ shortWords K V n, ∀ v, x * ι K v ∈ S) :
    shortWords K V (n + 1) ≤ S :=
  sup_le (Submodule.one_le.2 h₁) (Submodule.mul_le.2 fun x hx _ ⟨v, hv⟩ => hv ▸ h x hx v)

theorem shortWords_succ (n : ℕ) : shortWords K V n ≤ shortWords K V (n + 1) := by
  induction n with
  | zero => exact bot_le
  | succ n ih => exact shortWords_le (one_mem_shortWords _) fun x hx v => mul_ι_mem (ih hx) v

theorem shortWords_mono : Monotone (shortWords K V) := monotone_nat_of_le_succ shortWords_succ

theorem ι_mul_mem {n : ℕ} (v : V) :
    ∀ {x : TensorAlgebra K V}, x ∈ shortWords K V n → ι K v * x ∈ shortWords K V (n + 1) := by
  induction n with
  | zero => rintro x (rfl : x = 0); rw [mul_zero]; exact zero_mem _
  | succ n ih =>
    intro x hx
    refine (shortWords_le (S := (shortWords K V (n + 2)).comap (LinearMap.mulLeft K (ι K v)))
      ?_ fun y hy u => ?_) hx
    · rw [Submodule.mem_comap, LinearMap.mulLeft_apply, mul_one, ← one_mul (ι K v)]
      exact mul_ι_mem (one_mem_shortWords n) v
    · rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc]
      exact mul_ι_mem (ih hy) u

theorem lettersMap_mem (a : V →ₗ[K] W) {n : ℕ} :
    ∀ {x : TensorAlgebra K V}, x ∈ shortWords K V n → lettersMap a x ∈ shortWords K W n := by
  induction n with
  | zero => rintro x (rfl : x = 0); rw [map_zero]; exact zero_mem _
  | succ n ih =>
    intro x hx
    refine (shortWords_le (S := (shortWords K W (n + 1)).comap (lettersMap a).toLinearMap)
      ?_ fun y hy u => ?_) hx
    · rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_one]
      exact one_mem_shortWords n
    · rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul, lettersMap_ι]
      exact mul_ι_mem (ih hy) _

theorem letterMap_mem (a b h : V →ₗ[K] W) {n : ℕ} :
    ∀ {x : TensorAlgebra K V}, x ∈ shortWords K V n → letterMap a b h x ∈ shortWords K W n := by
  induction n with
  | zero => rintro x (rfl : x = 0); rw [map_zero]; exact zero_mem _
  | succ n ih =>
    intro x hx
    refine (shortWords_le (S := (shortWords K W (n + 1)).comap (letterMap a b h))
      ?_ fun y hy u => ?_) hx
    · rw [Submodule.mem_comap, letterMap_one]
      exact zero_mem _
    · rw [Submodule.mem_comap, letterMap_mul, letterMap_ι, lettersMap_ι]
      exact add_mem (mul_ι_mem (lettersMap_mem a hy) _) (mul_ι_mem (ih hy) _)

end

end ChainFactorization
