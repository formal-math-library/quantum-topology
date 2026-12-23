import Canon.AlgebraicTopology.Spectrum.Symmetric.Multimorphism
import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.InducedTopology

/-!
# Smash products of symmetric spectra of spaces

For symmetric spectra of spaces `X¹, …, Xʳ` there is a universal multimorphism
`(X¹, …, Xʳ) → X¹ ∧ ⋯ ∧ Xʳ`. The points of its target at level `n` are the words in the basepoints,
the values `x₁ ∧ ⋯ ∧ xᵣ`, the permutations and the structure maps, two words being equal when they
have the same value under every multimorphism; a map from a compact Hausdorff space is continuous
when its values under every multimorphism are.

## Main results

* `ComplementaryLemmas.Multimorphism.smash`: the smash product.
* `ComplementaryLemmas.Multimorphism.universal`: the universal multimorphism.
* `ComplementaryLemmas.Multimorphism.existsUnique_universal`: every multimorphism factors uniquely.
-/

open CategoryTheory OnePoint Topology

noncomputable section

universe u

namespace ComplementaryLemmas

/-- Maps of levels that respect the basepoints and the structure maps respect the iterated structure
maps. -/
theorem map_iterStructureMap {A B : ℕ → Type u} {a : ∀ n, A n} {b : ∀ n, B n}
    {σ : ∀ n, A n → sphere 1 → A (n + 1)} {τ : ∀ n, B n → sphere 1 → B (n + 1)}
    (e : ∀ n, A n → B n) (ha : ∀ n, e n (a n) = b n)
    (hσ : ∀ n x t, e (n + 1) (σ n x t) = τ n (e n x) t) (n m : ℕ) (x : A n) (p : sphere m) :
    e (n + m) (SymmetricSpectrum.iterStructureMap a σ n m x p) =
      SymmetricSpectrum.iterStructureMap b τ n m (e n x) p := by
  induction m with
  | zero =>
    induction p using OnePoint.rec with
    | infty => exact ha n
    | coe v => rfl
  | succ m ih =>
    induction p using OnePoint.rec with
    | infty => exact ha _
    | coe v => exact (hσ _ _ _).trans (congrArg (τ _ · _) (ih _))

namespace Multimorphism

variable {r : ℕ} (X : Fin r → SymmetricSpectrum.{u})

/-- The words at a level: basepoints, values `x₁ ∧ ⋯ ∧ xᵣ`, permuted words and values of the
structure maps on words. -/
inductive Word : ℕ → Type u
  /-- The basepoint. -/
  | base (n : ℕ) : Word n
  /-- The value `x₁ ∧ ⋯ ∧ xᵣ`. -/
  | val (d : Fin r → ℕ) (n : ℕ) (h : ∑ i, d i = n) (x : ∀ i, (X i).X (d i)) : Word n
  /-- A permuted word. -/
  | act {n : ℕ} (γ : Equiv.Perm (Fin n)) (w : Word n) : Word n
  /-- A value of the structure map. -/
  | str {n : ℕ} (w : Word n) (t : sphere 1) : Word (n + 1)

variable {X}

/-- The value of a word under a multimorphism. -/
def Word.eval {Z : SymmetricSpectrum.{u}} (b : Multimorphism X Z) : ∀ {n : ℕ}, Word X n → Z.X n
  | _, .base n => Z.base n
  | _, .val d n h x => b.map d n h x
  | _, .act γ w => Z.act _ γ (w.eval b)
  | _, .str w t => Z.σ _ (w.eval b) t

variable (X)

/-- Two words are equal when they have the same value under every multimorphism. -/
def wordSetoid (n : ℕ) : Setoid (Word X n) where
  r v w := ∀ (Z : SymmetricSpectrum.{u}) (b : Multimorphism X Z), v.eval b = w.eval b
  iseqv := ⟨fun _ _ _ => rfl, fun h Z b => (h Z b).symm, fun h h' Z b => (h Z b).trans (h' Z b)⟩

/-- The points of the smash product at level `n`. -/
def Level (n : ℕ) : Type u := Quotient (wordSetoid X n)

variable {X}

/-- The value of a point of the smash product under a multimorphism. -/
def Level.eval {Z : SymmetricSpectrum.{u}} (b : Multimorphism X Z) {n : ℕ} :
    Level X n → Z.X n :=
  Quotient.lift (Word.eval b) fun _ _ h => h Z b

/-- Points of the smash product are equal when their values under every multimorphism are. -/
theorem Level.ext {n : ℕ} {x y : Level X n}
    (h : ∀ (Z : SymmetricSpectrum.{u}) (b : Multimorphism X Z), x.eval b = y.eval b) : x = y := by
  induction x using Quotient.ind
  induction y using Quotient.ind
  exact Quotient.sound h

/-- The k-topology induced by the values under all multimorphisms. -/
instance (n : ℕ) : TopologicalSpace (Level X n) :=
  kInduced fun b : Σ Z : SymmetricSpectrum.{u}, Multimorphism X Z => Level.eval b.2

/-- The point of a word. -/
def Word.point {n : ℕ} (w : Word X n) : Level X n := Quotient.mk _ w

/-- A permuted point. -/
def Level.act {n : ℕ} (γ : Equiv.Perm (Fin n)) : Level X n → Level X n :=
  Quotient.lift (fun w => (w.act γ).point) fun _ _ h =>
    Quotient.sound fun Z b => congrArg (Z.act n γ) (h Z b)

/-- The structure map. -/
def Level.str {n : ℕ} (t : sphere 1) : Level X n → Level X (n + 1) :=
  Quotient.lift (fun w => (w.str t).point) fun _ _ h =>
    Quotient.sound fun Z b => congrArg (Z.σ n · t) (h Z b)

/-- The value of a permuted point. -/
theorem Level.eval_act {Z : SymmetricSpectrum.{u}} (b : Multimorphism X Z) {n : ℕ}
    (γ : Equiv.Perm (Fin n)) (x : Level X n) : (x.act γ).eval b = Z.act n γ (x.eval b) := by
  induction x using Quotient.ind
  rfl

/-- The value of a point in the image of the structure map. -/
theorem Level.eval_str {Z : SymmetricSpectrum.{u}} (b : Multimorphism X Z) {n : ℕ}
    (x : Level X n) (t : sphere 1) : (x.str t).eval b = Z.σ n (x.eval b) t := by
  induction x using Quotient.ind
  rfl

/-- The value of a point in the image of an iterated structure map. -/
theorem Level.eval_iterStructureMap {Z : SymmetricSpectrum.{u}} (b : Multimorphism X Z)
    (n m : ℕ) (x : Level X n) (p : sphere m) :
    (SymmetricSpectrum.iterStructureMap (fun n => (Word.base n).point) (fun _ x t => x.str t)
      n m x p).eval b =
        SymmetricSpectrum.iterStructureMap Z.base Z.σ n m (x.eval b) p :=
  map_iterStructureMap (A := Level X) (σ := fun _ x t => x.str t) (fun _ => Level.eval b)
    (fun _ => rfl) (fun _ => Level.eval_str b) n m x p

/-- A map from a compact Hausdorff space to a level is continuous when its values under every
multimorphism are. -/
theorem Level.continuous_iff {n : ℕ} {K : CompHaus.{u}} {f : K → Level X n} :
    Continuous f ↔ ∀ (Z : SymmetricSpectrum.{u}) (b : Multimorphism X Z),
      Continuous fun k => (f k).eval b :=
  (continuous_kInduced_iff _).trans ⟨fun h Z b => h ⟨Z, b⟩, fun h b => h b.1 b.2⟩

/-- The value under a multimorphism is continuous. -/
theorem Level.continuous_eval {Z : SymmetricSpectrum.{u}} (b : Multimorphism X Z) (n : ℕ) :
    Continuous (Level.eval b (n := n)) :=
  continuous_kInduced (fun b : Σ Z : SymmetricSpectrum.{u}, Multimorphism X Z => Level.eval b.2)
    ⟨Z, b⟩

instance (n : ℕ) : CompactlyGeneratedSpace (Level X n) :=
  compactlyGeneratedSpace_kInduced _

/-- The permutations act by continuous maps. -/
theorem Level.continuous_act {n : ℕ} (γ : Equiv.Perm (Fin n)) :
    Continuous (Level.act γ : Level X n → Level X n) :=
  continuous_from_uCompactlyGeneratedSpace _ fun K f => Level.continuous_iff.2 fun Z b => by
    simp only [Function.comp_apply, Level.eval_act]
    exact (Z.act n γ).continuous.comp ((Level.continuous_eval b n).comp f.continuous)

variable (X)

/-- **The smash product** `X¹ ∧ ⋯ ∧ Xʳ` of symmetric spectra of spaces. -/
def smash : SymmetricSpectrum.{u} where
  X := Level X
  cg _ := inferInstance
  wh n K f := by
    have (b : Σ Z : SymmetricSpectrum.{u}, Multimorphism X Z) : WeakHausdorffSpace.{u} (b.1.X n) :=
      ⟨b.1.wh n⟩
    exact isClosed_range_kInduced (fun _ _ h => Level.ext fun Z b => h ⟨Z, b⟩) f.continuous
  base n := (Word.base n).point
  act n :=
    { toFun γ :=
        { toFun := Level.act γ
          invFun := Level.act γ⁻¹
          left_inv x := Level.ext fun Z b => by
            rw [Level.eval_act, Level.eval_act, map_inv]
            exact (Z.act n γ).symm_apply_apply _
          right_inv x := Level.ext fun Z b => by
            rw [Level.eval_act, Level.eval_act, map_inv]
            exact (Z.act n γ).apply_symm_apply _
          continuous_toFun := Level.continuous_act γ
          continuous_invFun := Level.continuous_act γ⁻¹ }
      map_one' := Homeomorph.ext fun x => Level.ext fun Z b => by
        refine (Level.eval_act b 1 x).trans ?_
        rw [map_one]
        rfl
      map_mul' γ τ := Homeomorph.ext fun x => Level.ext fun Z b => by
        refine (Level.eval_act b (γ * τ) x).trans ?_
        rw [map_mul]
        exact ((Level.eval_act b γ _).trans (congrArg (Z.act n γ) (Level.eval_act b τ x))).symm }
  act_base n γ := Level.ext fun Z b => Z.act_base n γ
  σ _ x t := x.str t
  kcont_σ n K f := Level.continuous_iff.2 fun Z b => by
    simp only [Function.comp_apply, Level.eval_str]
    exact Z.kcont_σ n ⟨fun k => ((f k).1.eval b, (f k).2),
      ((Level.continuous_eval b n).comp (continuous_fst.comp f.continuous)).prodMk
        (continuous_snd.comp f.continuous)⟩
  σ_base n t := Level.ext fun Z b => Z.σ_base n t
  σ_infty n x := Level.ext fun Z b => (Level.eval_str b x ∞).trans (Z.σ_infty n _)
  equivariant n m γ τ x p := Level.ext fun Z b => by
    refine (Level.eval_iterStructureMap b n m _ _).trans (Eq.trans ?_ ((Level.eval_act b _ _).trans
      (congrArg (Z.act _ _) (Level.eval_iterStructureMap b n m x p))).symm)
    exact (congrArg (SymmetricSpectrum.iterStructureMap Z.base Z.σ n m · _)
      (Level.eval_act b γ x)).trans (Z.equivariant n m γ τ _ p)

/-- **The universal multimorphism** `(X¹, …, Xʳ) → X¹ ∧ ⋯ ∧ Xʳ`. -/
def universal : Multimorphism X (smash X) where
  map d n h x := (Word.val d n h x).point
  kcont_map d n h _ f := Level.continuous_iff.2 fun _ b => b.kcont_map d n h f
  map_base d n h x i hx := Level.ext fun _ b => b.map_base d n h x i hx
  map_act d n h x γ := Level.ext fun _ b => b.map_act d n h x γ
  map_σ d m n k h h' x v := Level.ext fun Z b => (b.map_σ d m n k h h' x v).trans
    ((Level.eval_act b _ _).trans (congrArg (Z.act _ _)
      (Level.eval_iterStructureMap b n k (Word.val d n h x).point v))).symm

variable {X}

/-- The composite of a multimorphism and a map of symmetric spectra. -/
def comp {Z Z' : SymmetricSpectrum.{u}} (b : Multimorphism X Z) (f : Z ⟶ Z') :
    Multimorphism X Z' where
  map d n h x := f.app n (b.map d n h x)
  kcont_map d n h _ g := (f.app n).continuous.comp (b.kcont_map d n h g)
  map_base d n h x i hx := (congrArg (f.app n) (b.map_base d n h x i hx)).trans (f.base n)
  map_act d n h x γ := (congrArg (f.app n) (b.map_act d n h x γ)).trans (f.act n _ _)
  map_σ d m n k h h' x v := (congrArg (f.app _) (b.map_σ d m n k h h' x v)).trans
    ((f.act _ _ _).trans (congrArg (Z'.act _ _)
      (map_iterStructureMap (f.app ·) f.base f.σ n k (b.map d n h x) v)))

/-- Composition is associative. -/
theorem comp_comp {Z Z' Z'' : SymmetricSpectrum.{u}} (b : Multimorphism X Z) (f : Z ⟶ Z')
    (g : Z' ⟶ Z'') : (b.comp f).comp g = b.comp (f ≫ g) :=
  rfl

/-- Multimorphisms with the same values are equal. -/
theorem ext_map {Z : SymmetricSpectrum.{u}} {b b' : Multimorphism X Z}
    (h : ∀ d n h x, b.map d n h x = b'.map d n h x) : b = b' := by
  cases b
  cases b'
  congr
  funext d n hd x
  exact h d n hd x

/-- The map out of the smash product that a multimorphism gives. -/
def desc {Z : SymmetricSpectrum.{u}} (b : Multimorphism X Z) : smash X ⟶ Z where
  app n := ⟨Level.eval b, Level.continuous_eval b n⟩
  base _ := rfl
  act _ := Level.eval_act b
  σ _ x t := Level.eval_str b x t

/-- The map out of the smash product gives the multimorphism back. -/
theorem universal_comp_desc {Z : SymmetricSpectrum.{u}} (b : Multimorphism X Z) :
    (universal X).comp b.desc = b :=
  rfl

/-- A map out of the smash product is determined by its multimorphism. -/
theorem hom_ext {Z : SymmetricSpectrum.{u}} {f g : smash X ⟶ Z}
    (h : (universal X).comp f = (universal X).comp g) : f = g := by
  refine SymmetricSpectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x => ?_)
  induction x using Quotient.ind with | _ w
  induction w with
  | base n => exact (f.base n).trans (g.base n).symm
  | val d n hd x => exact congrArg (fun b : Multimorphism X Z => b.map d n hd x) h
  | act γ w ih => exact (f.act _ γ _).trans ((congrArg (Z.act _ γ) ih).trans (g.act _ γ _).symm)
  | str w t ih => exact (f.σ _ _ t).trans ((congrArg (Z.σ _ · t) ih).trans (g.σ _ _ t).symm)

/-- **The smash product exists**: every multimorphism factors uniquely through the universal one. -/
theorem existsUnique_universal {Z : SymmetricSpectrum.{u}} (b : Multimorphism X Z) :
    ∃! f : smash X ⟶ Z, (universal X).comp f = b :=
  ⟨b.desc, universal_comp_desc b, fun _ h => hom_ext h⟩

end Multimorphism

end ComplementaryLemmas
