import Canon.AlgebraicTopology.Spectrum.Orthogonal.Basic
import Canon.Lemmas.ComplementaryLemmas.GlobalBorel.Restriction

/-!
# The global Borel theory of an orthogonal spectrum

For an orthogonal spectrum `E` the maps from the space `L(ℝⁿ, ℝ^∞)` of linear isometric embeddings
to `E(ℝⁿ)` are the levels of the orthogonal spectrum `bE`, the global Borel theory of `E`.  It
receives a map from `E` that sends a point to the constant map.  If `E` is a ring spectrum, then so
is `bE`.

An embedding of `ℝⁿ` is given by the frame of the images of the standard basis, so that
`L(ℝⁿ, ℝ^∞)` is the space `RealInfinity.OrthonormalFrames n` of the orthonormal frames of `ℝ^∞`.

## Main definitions

* `ComplementaryLemmas.borelSpectrum`, `ComplementaryLemmas.borelTheory`: the global Borel theory of an orthogonal
  spectrum and of an orthogonal ring spectrum.
* `ComplementaryLemmas.borelTheoryMap`: the map `bR → bS` of a homomorphism `R → S`.
* `ComplementaryLemmas.toBorelTheory`: the homomorphism `R → bR`.
-/

open Matrix RealInfinity
open scoped RealInfinity

noncomputable section

universe u

namespace ComplementaryLemmas

open GlobalBorel

variable {n m k : ℕ}

/-- The conjugation action of `O(n)` on the maps from `L(ℝⁿ, ℝ^∞)` to `E(ℝⁿ)`:
`(A · f)(φ) = A · f(φ ∘ A)`.  On frames, `φ ∘ A` is `A⁻¹ • φ`. -/
def GlobalBorel.conj (E : OrthogonalSpectrum.{u}) (A : orthogonalGroup (Fin n) ℝ)
    (f : C(OrthonormalFrames n, E.X n)) : C(OrthonormalFrames n, E.X n) :=
  ⟨fun v => E.act n A (f (A⁻¹ • v)),
    (E.continuous_act n).comp₂ continuous_const (f.continuous.comp (continuous_const_smul A⁻¹))⟩

theorem GlobalBorel.conj_apply (E : OrthogonalSpectrum.{u}) (A : orthogonalGroup (Fin n) ℝ)
    (f : C(OrthonormalFrames n, E.X n)) (v : OrthonormalFrames n) :
    conj E A f v = E.act n A (f (A⁻¹ • v)) := rfl

theorem GlobalBorel.conj_one (E : OrthogonalSpectrum.{u}) (f : C(OrthonormalFrames n, E.X n)) :
    conj E 1 f = f := by
  ext v
  simp [conj_apply, E.act_one]

theorem GlobalBorel.conj_mul (E : OrthogonalSpectrum.{u}) (A B : orthogonalGroup (Fin n) ℝ)
    (f : C(OrthonormalFrames n, E.X n)) : conj E (A * B) f = conj E A (conj E B f) := by
  ext v
  simp [conj_apply, E.act_mul, mul_smul]

/-- The conjugation action is continuous. -/
theorem GlobalBorel.continuous_conj (E : OrthogonalSpectrum.{u}) (n : ℕ) :
    Continuous fun p : orthogonalGroup (Fin n) ℝ × C(OrthonormalFrames n, E.X n) =>
      conj E p.1 p.2 := by
  refine continuous_of_compact fun K _ => ?_
  have := compactSpace_orthogonalGroup n
  obtain ⟨r, hr, hr'⟩ : ∃ r : orthogonalGroup (Fin n) ℝ × K → OrthonormalFrames n, Continuous r ∧
      ∀ A v, r (A, v) = A⁻¹ • (v : OrthonormalFrames n) :=
    ⟨_, continuous_fst.inv.smul (continuous_subtype_val.comp continuous_snd), fun _ _ => rfl⟩
  simp only [conj_apply, ← hr']
  exact (E.continuous_act n).comp₂ continuous_fst.fst
    ((continuous_apply_comp hr).comp₂ continuous_fst.snd (continuous_fst.fst.prodMk continuous_snd))

/-- The *global Borel theory* `bE` of an orthogonal spectrum `E`.  Its `n`-th level is the space of
continuous maps from the space `L(ℝⁿ, ℝ^∞)` of linear isometric embeddings to `E(ℝⁿ)`, on which
`O(n)` acts by conjugation.  The structure map takes `f` and `w ∈ Sᵐ` to the map that sends an
embedding `φ` of `ℝⁿ ⊕ ℝᵐ` to `σ(f(φ|ℝⁿ), w)`.

See more: schwede-global-homotopy-theory p.461
Convention: an embedding of `ℝⁿ` is given by the orthonormal frame of the images of the standard basis; the spaces of maps have the compact-open topology, without the passage to compactly generated spaces. -/
def borelSpectrum (E : OrthogonalSpectrum.{u}) : OrthogonalSpectrum.{u} where
  X n := C(OrthonormalFrames n, E.X n)
  base n := .const _ (E.base n)
  act n A f := conj E A f
  σ n m k h f w := ⟨fun v => E.σ n m k h (f (first h v)) w,
    (E.continuous_σ n m k h).comp₂ (f.continuous.comp (first h).continuous) continuous_const⟩
  act_one _ f := conj_one E f
  act_mul _ A B f := conj_mul E A B f
  act_base n A := ContinuousMap.ext fun _ => E.act_base n A
  continuous_act n := continuous_conj E n
  continuous_σ n m k h := continuous_of_compact fun K _ =>
    (E.continuous_σ n m k h).comp₂
      ((continuous_apply_comp ((first h).continuous.comp continuous_subtype_val)).comp₂
        continuous_fst.fst continuous_snd) continuous_fst.snd
  σ_base n m k h w := ContinuousMap.ext fun _ => E.σ_base n m k h w
  σ_infty n m k h _ := ContinuousMap.ext fun _ => E.σ_infty n m k h _
  σ_zero n _ := ContinuousMap.ext fun _ => E.σ_zero n _
  σ_assoc n m p k l h₁ h₂ _ a b := ContinuousMap.ext fun _ => E.σ_assoc n m p k l h₁ h₂ _ a b
  σ_equivariant n m k h A B C hC _ w := ContinuousMap.ext fun v => by
    refine (E.σ_equivariant n m k h A B C hC _ w).trans ?_
    rw [← (restrict_inv_smul h A B C hC v).1]
    rfl

/-- The product of maps `L(ℝⁿ, ℝ^∞) → R(ℝⁿ)` and `L(ℝᵐ, ℝ^∞) → R(ℝᵐ)`: it sends an embedding of
`ℝⁿ ⊕ ℝᵐ` to the product of their values at its two restrictions. -/
def GlobalBorel.mul (R : OrthogonalRingSpectrum.{u}) (h : n + m = k)
    (f : C(OrthonormalFrames n, R.X n)) (g : C(OrthonormalFrames m, R.X m)) :
    C(OrthonormalFrames k, R.X k) :=
  ⟨fun v => R.μ n m k h (f (first h v)) (g (last h v)),
    (R.continuous_μ n m k h).comp₂ (f.continuous.comp (first h).continuous)
      (g.continuous.comp (last h).continuous)⟩

theorem GlobalBorel.mul_apply (R : OrthogonalRingSpectrum.{u}) (h : n + m = k)
    (f : C(OrthonormalFrames n, R.X n)) (g : C(OrthonormalFrames m, R.X m))
    (v : OrthonormalFrames k) : mul R h f g v = R.μ n m k h (f (first h v)) (g (last h v)) := rfl

/-- The global Borel theory `bR` of an orthogonal ring spectrum `R` is a ring spectrum: the product
of `f` and `g` sends an embedding of `ℝⁿ ⊕ ℝᵐ` to the product of the values of `f` and `g` at its
restrictions to `ℝⁿ` and `ℝᵐ`, and the unit is the constant map at the unit of `R`.

See more: schwede-global-homotopy-theory p.463
See more: schwede-global-homotopy-theory p.464 -/
def borelTheory (R : OrthogonalRingSpectrum.{u}) : OrthogonalRingSpectrum.{u} where
  toMatrixGroupSpectrum := borelSpectrum R.toMatrixGroupSpectrum
  μ n m k h f g := mul R h f g
  ι := .const _ R.ι
  continuous_μ n m k h := continuous_of_compact fun K _ =>
    (R.continuous_μ n m k h).comp₂
      ((continuous_apply_comp ((first h).continuous.comp continuous_subtype_val)).comp₂
        continuous_fst.fst continuous_snd)
      ((continuous_apply_comp ((last h).continuous.comp continuous_subtype_val)).comp₂
        continuous_fst.snd continuous_snd)
  μ_base n m k h _ _ := ⟨ContinuousMap.ext fun _ => (R.μ_base n m k h (R.base n) _).1,
    ContinuousMap.ext fun _ => (R.μ_base n m k h _ (R.base m)).2⟩
  μ_equivariant n m k h A B C hC _ _ := ContinuousMap.ext fun v => by
    obtain ⟨h₁, h₂⟩ := restrict_inv_smul h A B C hC v
    refine (R.μ_equivariant n m k h A B C hC _ _).trans ?_
    rw [← h₁, ← h₂]
    rfl
  μ_assoc n m p k l h₁ h₂ _ _ _ := ContinuousMap.ext fun v => by
    refine (R.μ_assoc n m p k l h₁ h₂ _ _ _).trans ?_
    rw [← last_last h₁ h₂ (by omega) v]
    rfl
  μ_unit n _ := ⟨ContinuousMap.ext fun v => (R.μ_unit n _).1.trans (by rw [last_zero_add]),
    ContinuousMap.ext fun _ => (R.μ_unit n _).2⟩
  σ_eq_μ n m k h _ w := ContinuousMap.ext fun _ => R.σ_eq_μ n m k h _ w
  central n C hC _ t := ContinuousMap.ext fun v => by
    refine (R.central n C hC _ t).trans ?_
    rw [← last_inv_smul C hC v]
    rfl

/-- The map `bφ : bR → bS` of a homomorphism `φ : R → S`: composition with `φ`. -/
def borelTheoryMap {R S : OrthogonalRingSpectrum.{u}} (φ : MatrixGroupRingSpectrum.Hom R S) :
    MatrixGroupRingSpectrum.Hom (borelTheory R) (borelTheory S) where
  f n := ContinuousMap.comp ⟨φ.f n, φ.continuous_f n⟩
  continuous_f _ := ContinuousMap.continuous_postcomp _
  f_base n := ContinuousMap.ext fun _ => φ.f_base n
  f_act n A _ := ContinuousMap.ext fun _ => φ.f_act n A _
  f_σ n m k h _ w := ContinuousMap.ext fun _ => φ.f_σ n m k h _ w
  f_μ n m k h _ _ := ContinuousMap.ext fun _ => φ.f_μ n m k h _ _
  f_ι := ContinuousMap.ext fun _ => φ.f_ι

/-- The homomorphism `i : R → bR` that sends a point `x` of `R(ℝⁿ)` to the constant map at `x`. -/
def toBorelTheory (R : OrthogonalRingSpectrum.{u}) :
    MatrixGroupRingSpectrum.Hom R (borelTheory R) where
  f n := ContinuousMap.const (OrthonormalFrames n)
  continuous_f _ := ContinuousMap.continuous_const'
  f_base _ := rfl
  f_act _ _ _ := rfl
  f_σ _ _ _ _ _ _ := rfl
  f_μ _ _ _ _ _ _ := rfl
  f_ι := rfl

end ComplementaryLemmas

end
