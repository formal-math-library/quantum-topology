import Canon.AlgebraicTopology.Spectrum.Equivariant.OrthogonalGSpectrum
import Canon.AlgebraicTopology.Spectrum.Global.PowerFunctor
import Canon.AlgebraicTopology.Spectrum.Orthogonal.SmashProduct

/-!
# Subspectra given by closed families of subsets

An exhaustive filtration of an orthogonal spectrum by subspectra, the ring spectrum on a family of
subsets closed under the operations of an ultra-commutative ring spectrum, and the pairing that
the multiplication induces between three such families.
-/

open CategoryTheory
open scoped OnePoint Matrix

universe u

namespace OrthogonalSpectrum

/-- A nested sequence of subspectra of `X` that exhausts `X`: at each level, an increasing
sequence of subsets closed under the basepoint, the action and the structure maps, whose union is
the level and whose traces detect the open sets. So each level is, as a space, the colimit of
the sequence of its subspaces. -/
structure ExhaustiveFiltration (X : OrthogonalSpectrum.{u}) where
  /-- The subset of the `m`-th subspectrum at level `n`. -/
  level : ℕ → ∀ n, Set (X.X n)
  base_mem : ∀ m n, X.base n ∈ level m n
  act_mem : ∀ m n A x, x ∈ level m n → X.act n A x ∈ level m n
  σ_mem : ∀ m n p k h x v, x ∈ level m n → X.σ n p k h x v ∈ level m k
  monotone : ∀ n, Monotone fun m => level m n
  exhaustive : ∀ n x, ∃ m, x ∈ level m n
  /-- A set is open as soon as its trace on each subspectrum is open. -/
  isOpen_of : ∀ n (s : Set (X.X n)),
    (∀ m, IsOpen ((Subtype.val : level m n → X.X n) ⁻¹' s)) → IsOpen s

namespace ExhaustiveFiltration

variable {X : OrthogonalSpectrum.{u}} (F : ExhaustiveFiltration X)

/-- The `m`-th subspectrum, with the subspace topologies. -/
def stage (m : ℕ) : OrthogonalSpectrum.{u} where
  X n := F.level m n
  base n := ⟨X.base n, F.base_mem m n⟩
  act n A x := ⟨X.act n A x.1, F.act_mem m n A x.1 x.2⟩
  σ n p k h x v := ⟨X.σ n p k h x.1 v, F.σ_mem m n p k h x.1 v x.2⟩
  act_one n x := Subtype.ext (X.act_one n x.1)
  act_mul n A B x := Subtype.ext (X.act_mul n A B x.1)
  act_base n A := Subtype.ext (X.act_base n A)
  continuous_act n := Continuous.subtype_mk
    ((X.continuous_act n).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
  continuous_σ n p k h := Continuous.subtype_mk
    ((X.continuous_σ n p k h).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)) _
  σ_base n p k h v := Subtype.ext (X.σ_base n p k h v)
  σ_infty n p k h x := Subtype.ext (X.σ_infty n p k h x.1)
  σ_zero n x := Subtype.ext (X.σ_zero n x.1)
  σ_assoc n p q k l h₁ h₂ x a b := Subtype.ext (X.σ_assoc n p q k l h₁ h₂ x.1 a b)
  σ_equivariant n p k h A B C hC x v := Subtype.ext (X.σ_equivariant n p k h A B C hC x.1 v)

/-- The inclusion of the `m`-th subspectrum. -/
def inclusion (m : ℕ) : F.stage m ⟶ X where
  f _ := Subtype.val
  continuous_f _ := continuous_subtype_val
  f_base _ := rfl
  f_act _ _ _ := rfl
  f_σ _ _ _ _ _ _ := rfl

/-- The inclusion of one subspectrum of the sequence into a later one. -/
def step {m m' : ℕ} (h : m ≤ m') : F.stage m ⟶ F.stage m' where
  f n x := ⟨x.1, F.monotone n h x.2⟩
  continuous_f _ := continuous_subtype_val.subtype_mk _
  f_base _ := rfl
  f_act _ _ _ := rfl
  f_σ _ _ _ _ _ _ := rfl

end ExhaustiveFiltration

end OrthogonalSpectrum

namespace UltraCommutativeRingSpectrum

variable (R : UltraCommutativeRingSpectrum.{u})

/-- The underlying orthogonal spectrum. -/
abbrev toSpectrum : OrthogonalSpectrum.{u} := R.obj.toMatrixGroupSpectrum

/-- A structure map is the product with the image of a point of the sphere under the unit. -/
theorem σ_eq (n m k : ℕ) (h : n + m = k) (x : R.obj.X n) (v : OnePoint (Fin m → ℝ)) :
    R.obj.σ n m k h x v = R.obj.μ n m k h x (R.obj.σ 0 m m (Nat.zero_add m) R.obj.ι v) :=
  R.obj.σ_eq_μ n m k h x v

/-- The ultra-commutative ring spectrum on a family of subsets containing the image of the unit
and closed under the action and the multiplication. -/
def sub (S : ∀ n, Set (R.obj.X n)) (hbase : ∀ n, R.obj.base n ∈ S n)
    (hunit : ∀ m v, R.obj.σ 0 m m (Nat.zero_add m) R.obj.ι v ∈ S m) (hι : R.obj.ι ∈ S 0)
    (hact : ∀ n A x, x ∈ S n → R.obj.act n A x ∈ S n)
    (hμ : ∀ n m k h x y, x ∈ S n → y ∈ S m → R.obj.μ n m k h x y ∈ S k) :
    UltraCommutativeRingSpectrum.{u} where
  obj :=
    { X := fun n => S n
      base := fun n => ⟨R.obj.base n, hbase n⟩
      act := fun n A x => ⟨R.obj.act n A x.1, hact n A x.1 x.2⟩
      σ := fun n m k h x v => ⟨R.obj.σ n m k h x.1 v, by
        rw [σ_eq]; exact hμ n m k h _ _ x.2 (hunit m v)⟩
      μ := fun n m k h x y => ⟨R.obj.μ n m k h x.1 y.1, hμ n m k h _ _ x.2 y.2⟩
      ι := ⟨R.obj.ι, hι⟩
      act_one := fun n x => Subtype.ext (R.obj.act_one n x.1)
      act_mul := fun n A B x => Subtype.ext (R.obj.act_mul n A B x.1)
      act_base := fun n A => Subtype.ext (R.obj.act_base n A)
      continuous_act := fun n => Continuous.subtype_mk
        ((R.obj.continuous_act n).comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
      continuous_σ := fun n p k h => Continuous.subtype_mk
        ((R.obj.continuous_σ n p k h).comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)) _
      σ_base := fun n p k h v => Subtype.ext (R.obj.σ_base n p k h v)
      σ_infty := fun n p k h x => Subtype.ext (R.obj.σ_infty n p k h x.1)
      σ_zero := fun n x => Subtype.ext (R.obj.σ_zero n x.1)
      σ_assoc := fun n p q k l h₁ h₂ x a b =>
        Subtype.ext (R.obj.σ_assoc n p q k l h₁ h₂ x.1 a b)
      σ_equivariant := fun n p k h A B C hC x v =>
        Subtype.ext (R.obj.σ_equivariant n p k h A B C hC x.1 v)
      continuous_μ := fun n p k h => Continuous.subtype_mk
        ((R.obj.continuous_μ n p k h).comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))) _
      μ_base := fun n m k h x y => ⟨Subtype.ext (R.obj.μ_base n m k h x.1 y.1).1,
        Subtype.ext (R.obj.μ_base n m k h x.1 y.1).2⟩
      μ_equivariant := fun n p k h A B C hC x y =>
        Subtype.ext (R.obj.μ_equivariant n p k h A B C hC x.1 y.1)
      μ_assoc := fun n m p k l h₁ h₂ x y z =>
        Subtype.ext (R.obj.μ_assoc n m p k l h₁ h₂ x.1 y.1 z.1)
      μ_unit := fun n x => ⟨Subtype.ext (R.obj.μ_unit n x.1).1,
        Subtype.ext (R.obj.μ_unit n x.1).2⟩
      σ_eq_μ := fun n m k h x v => Subtype.ext (R.obj.σ_eq_μ n m k h x.1 v)
      central := fun n C hC x t => Subtype.ext (R.obj.central n C hC x.1 t) }
  property n m k h h' x y := Subtype.ext (R.property n m k h h' x.1 y.1)

/-- Concatenation of three vectors is associative, up to the identification of the lengths. -/
theorem append_comm_assoc {n m p q k l : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ)
    (h₁ : n + m = k) (h₂ : k + p = l) (h₃ : m + p = q) (h₄ : n + q = l) :
    Fin.append (Fin.append a b ∘ Fin.cast h₁.symm) c ∘ Fin.cast h₂.symm =
      Fin.append a (Fin.append b c ∘ Fin.cast h₃.symm) ∘ Fin.cast h₄.symm := by
  subst h₁ h₃ h₂
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · have hi : Fin.cast h₄.symm (Fin.castAdd p (Fin.castAdd m i)) = Fin.castAdd (m + p) i :=
        Fin.ext (by simp)
      simp [hi]
    · have hi : Fin.cast h₄.symm (Fin.castAdd p (Fin.natAdd n i)) =
          Fin.natAdd n (Fin.castAdd p i) := Fin.ext (by simp)
      simp [hi]
  · have hi : Fin.cast h₄.symm (Fin.natAdd (n + m) i) = Fin.natAdd n (Fin.natAdd m i) :=
      Fin.ext (by simp; omega)
    simp [hi]

/-- The structure maps move past the first factor of a product at the cost of the permutation
that moves their block to the end. -/
theorem μ_σ_left (n m p q k l : ℕ) (h₁ : n + p = q) (h₂ : q + m = l) (h₃ : n + m = k)
    (h₄ : k + p = l) (C : Matrix.orthogonalGroup (Fin l) ℝ)
    (hC : ∀ (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ),
      (C : Matrix (Fin l) (Fin l) ℝ) *ᵥ (Fin.append (Fin.append a b ∘ Fin.cast h₃.symm) c ∘
        Fin.cast h₄.symm) = Fin.append (Fin.append a c ∘ Fin.cast h₁.symm) b ∘ Fin.cast h₂.symm)
    (x : R.obj.X n) (y : R.obj.X m) (v : OnePoint (Fin p → ℝ)) :
    R.obj.μ q m l h₂ (R.obj.σ n p q h₁ x v) y =
      R.obj.act l C (R.obj.σ k p l h₄ (R.obj.μ n m k h₃ x y) v) := by
  have hnl : n + (p + m) = l := by omega
  have hpm : m + p = p + m := Nat.add_comm m p
  rw [σ_eq, σ_eq R k p l h₄, R.obj.μ_assoc n p m q l h₁ h₂, R.property p m (p + m) rfl hpm]
  set s := R.obj.σ 0 p p (Nat.zero_add p) R.obj.ι v
  set D := OrthogonalSpectrum.blockSwap p m (p + m) rfl
  have hD : ∀ (b : Fin m → ℝ) (c : Fin p → ℝ),
      D.1 *ᵥ (Fin.append b c ∘ Fin.cast hpm.symm) = Fin.append c b := by
    intro b c
    show Equiv.Perm.permMatrix ℝ _ *ᵥ _ = _
    rw [Matrix.permMatrix_mulVec]
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [finAddFlip_apply_castAdd]
    · simp [finAddFlip_apply_natAdd]
  have hCD : (C : Matrix (Fin l) (Fin l) ℝ) = Matrix.reindex
      (finSumFinEquiv.trans (finCongr hnl)) (finSumFinEquiv.trans (finCongr hnl))
      (Matrix.fromBlocks (1 : Matrix.orthogonalGroup (Fin n) ℝ).1 0 0 D.1) := by
    refine Matrix.toLin'.injective (LinearMap.ext fun w => ?_)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    obtain ⟨a, b, c, rfl⟩ : ∃ (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ),
        w = Fin.append (Fin.append a b ∘ Fin.cast h₃.symm) c ∘ Fin.cast h₄.symm := by
      subst h₃ h₄
      refine ⟨(w ∘ Fin.castAdd p) ∘ Fin.castAdd m, (w ∘ Fin.castAdd p) ∘ Fin.natAdd n,
        w ∘ Fin.natAdd (n + m), ?_⟩
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
      · simp
    have e : Fin.append (Fin.append a b ∘ Fin.cast h₃.symm) c ∘ Fin.cast h₄.symm =
        Fin.append a (Fin.append b c ∘ Fin.cast hpm.symm) ∘ Fin.cast hnl.symm :=
      append_comm_assoc a b c h₃ h₄ hpm hnl
    have e' : Fin.append (Fin.append a c ∘ Fin.cast h₁.symm) b ∘ Fin.cast h₂.symm =
        Fin.append a (Fin.append c b) ∘ Fin.cast hnl.symm :=
      append_comm_assoc a c b h₁ h₂ rfl hnl
    rw [hC, e, e', ← hD b c]
    subst hnl
    generalize Fin.append b c ∘ Fin.cast hpm.symm = z
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, Matrix.one_apply]
  have key := R.obj.μ_equivariant n (p + m) l hnl 1 D C hCD x (R.obj.μ m p (p + m) hpm y s)
  rw [R.obj.act_one] at key
  rw [key, R.obj.μ_assoc n m p k l h₃ h₄]
  congr 1
  have hcast : ∀ {j j' : ℕ} (_ : j = j') (e₁ : m + p = j) (e₂ : m + p = j') (f₁ : n + j = l)
      (f₂ : n + j' = l), R.obj.μ n j l f₁ x (R.obj.μ m p j e₁ y s) =
        R.obj.μ n j' l f₂ x (R.obj.μ m p j' e₂ y s) := by
    intro j j' e e₁ e₂ f₁ f₂
    subst e
    rfl
  exact hcast hpm.symm _ _ _ _

/-- The pairing that the multiplication induces between three families of subsets. -/
def pairing {F F' F'' : OrthogonalSpectrum.ExhaustiveFiltration R.toSpectrum} {a b c : ℕ}
    (hμ : ∀ n m k h x y, x ∈ F.level a n → y ∈ F'.level b m → R.obj.μ n m k h x y ∈ F''.level c k) :
    OrthogonalSpectrum.Bimorphism (F.stage a) (F'.stage b) (F''.stage c) where
  map n m k h x y := ⟨R.obj.μ n m k h x.1 y.1, hμ n m k h _ _ x.2 y.2⟩
  continuous_map n m k h := (Continuous.subtype_mk
    ((R.obj.continuous_μ n m k h).comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))) _).continuousGeneratedBy
  map_base n m k h x y :=
    ⟨Subtype.ext (R.obj.μ_base n m k h x.1 y.1).1, Subtype.ext (R.obj.μ_base n m k h x.1 y.1).2⟩
  map_equivariant n m k h A B C hC x y :=
    Subtype.ext (R.obj.μ_equivariant n m k h A B C hC x.1 y.1)
  map_σ_right n m p q k l h₁ h₂ h₃ h₄ x y v := Subtype.ext (by
    show R.obj.μ n q l h₂ x.1 (R.obj.σ m p q h₁ y.1 v) =
      R.obj.σ k p l h₄ (R.obj.μ n m k h₃ x.1 y.1) v
    rw [σ_eq R m p q h₁, σ_eq R k p l h₄, R.obj.μ_assoc n m p k l h₃ h₄]
    subst h₁
    rfl)
  map_σ_left n m p q k l h₁ h₂ h₃ h₄ C hC x y v :=
    Subtype.ext (μ_σ_left R n m p q k l h₁ h₂ h₃ h₄ C hC x.1 y.1 v)

end UltraCommutativeRingSpectrum
