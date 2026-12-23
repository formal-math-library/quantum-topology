import Canon.AlgebraicTopology.KTheory.Global.Spectrum.RingSpectra

/-!
# Homotopy pullbacks of orthogonal ring spectra

The homotopy pullbacks of the levels of two homomorphisms `R → T ← S` of orthogonal ring spectra are
the levels of an orthogonal ring spectrum, with the operations of the components.  So every
homomorphism `j : ku → KU` as in the definition of global connective K-theory gives one.

## Main definitions

* `ComplementaryLemmas.RingPullback.ringSpectrum`: the homotopy pullback.
* `ComplementaryLemmas.RingPullback.globalConnective`: the global connective K-theory of `j : ku → KU`.
-/

open scoped TensorProduct ZeroAtInfty

noncomputable section

universe u

namespace ComplementaryLemmas.RingPullback

variable {R S T : OrthogonalRingSpectrum.{u}} (f : MatrixGroupRingSpectrum.Hom R T)
  (g : MatrixGroupRingSpectrum.Hom S T)

/-- The homotopy pullback of the levels. -/
abbrev Level (n : ℕ) : Type u :=
  ContinuousMap.HomotopyPullback ⟨f.f n, f.continuous_f n⟩ ⟨g.f n, g.continuous_f n⟩

variable {f g}

/-- A point of the homotopy pullback: a path and its two ends. -/
def point {n : ℕ} (γ : C(unitInterval, T.X n)) (x : R.X n) (y : S.X n) (h₀ : γ 0 = f.f n x)
    (h₁ : γ 1 = g.f n y) : Level f g n :=
  ⟨(γ, x, y), h₀, h₁⟩

theorem ext {n : ℕ} {p q : Level f g n} (h : ∀ t, p.1.1 t = q.1.1 t) (h₁ : p.1.2.1 = q.1.2.1)
    (h₂ : p.1.2.2 = q.1.2.2) : p = q :=
  Subtype.ext (Prod.ext (ContinuousMap.ext h) (Prod.ext h₁ h₂))

/-- A family of points of the homotopy pullback is continuous if its components are. -/
theorem continuous_of_components {W : Type*} [TopologicalSpace W] {n : ℕ} {F : W → Level f g n}
    (h : Continuous fun p : W × unitInterval => (F p.1).1.1 p.2)
    (h₁ : Continuous fun w => (F w).1.2.1) (h₂ : Continuous fun w => (F w).1.2.2) :
    Continuous F :=
  continuous_induced_rng.2 ((ContinuousMap.continuous_of_continuous_uncurry _ h).prodMk
    (h₁.prodMk h₂))

/-- The value of the path of a point depends continuously on the point and the time. -/
theorem continuous_path (n : ℕ) :
    Continuous fun p : Level f g n × unitInterval => p.1.1.1 p.2 :=
  (continuous_subtype_val.comp continuous_fst).fst.eval continuous_snd

theorem continuous_left (n : ℕ) : Continuous fun p : Level f g n => p.1.2.1 :=
  continuous_subtype_val.snd.fst

theorem continuous_right (n : ℕ) : Continuous fun p : Level f g n => p.1.2.2 :=
  continuous_subtype_val.snd.snd

variable (f g) in
/-- The homotopy pullback `R ×_T T^{[0,1]} ×_T S` of two homomorphisms of orthogonal ring
spectra. -/
def ringSpectrum : OrthogonalRingSpectrum.{u} where
  X := Level f g
  base n := point (.const _ (T.base n)) (R.base n) (S.base n) (f.f_base n).symm (g.f_base n).symm
  act n A p := point ⟨fun t => T.act n A (p.1.1 t), (T.continuous_act n).comp₂ continuous_const
      p.1.1.continuous⟩ (R.act n A p.1.2.1) (S.act n A p.1.2.2)
    ((congrArg (T.act n A) p.2.1).trans (f.f_act n A _).symm)
    ((congrArg (T.act n A) p.2.2).trans (g.f_act n A _).symm)
  σ n m k h p v := point ⟨fun t => T.σ n m k h (p.1.1 t) v, (T.continuous_σ n m k h).comp₂
      p.1.1.continuous continuous_const⟩ (R.σ n m k h p.1.2.1 v) (S.σ n m k h p.1.2.2 v)
    ((congrArg (T.σ n m k h · v) p.2.1).trans (f.f_σ n m k h _ v).symm)
    ((congrArg (T.σ n m k h · v) p.2.2).trans (g.f_σ n m k h _ v).symm)
  act_one n _ := ext (fun _ => T.act_one n _) (R.act_one n _) (S.act_one n _)
  act_mul n A B _ := ext (fun _ => T.act_mul n A B _) (R.act_mul n A B _) (S.act_mul n A B _)
  act_base n A := ext (fun _ => T.act_base n A) (R.act_base n A) (S.act_base n A)
  continuous_act n := continuous_of_components
    ((T.continuous_act n).comp₂ continuous_fst.fst
      ((continuous_path n).comp₂ continuous_fst.snd continuous_snd))
    ((R.continuous_act n).comp₂ continuous_fst ((continuous_left n).comp continuous_snd))
    ((S.continuous_act n).comp₂ continuous_fst ((continuous_right n).comp continuous_snd))
  continuous_σ n m k h := continuous_of_components
    ((T.continuous_σ n m k h).comp₂ ((continuous_path n).comp₂ continuous_fst.fst continuous_snd)
      continuous_fst.snd)
    ((R.continuous_σ n m k h).comp₂ ((continuous_left n).comp continuous_fst) continuous_snd)
    ((S.continuous_σ n m k h).comp₂ ((continuous_right n).comp continuous_fst) continuous_snd)
  σ_base n m k h v := ext (fun _ => T.σ_base n m k h v) (R.σ_base n m k h v) (S.σ_base n m k h v)
  σ_infty n m k h _ := ext (fun _ => T.σ_infty n m k h _) (R.σ_infty n m k h _)
    (S.σ_infty n m k h _)
  σ_zero n _ := ext (fun _ => T.σ_zero n _) (R.σ_zero n _) (S.σ_zero n _)
  σ_assoc n m p k l h₁ h₂ _ a b := ext (fun _ => T.σ_assoc n m p k l h₁ h₂ _ a b)
    (R.σ_assoc n m p k l h₁ h₂ _ a b) (S.σ_assoc n m p k l h₁ h₂ _ a b)
  σ_equivariant n m k h A B C hC _ v := ext (fun _ => T.σ_equivariant n m k h A B C hC _ v)
    (R.σ_equivariant n m k h A B C hC _ v) (S.σ_equivariant n m k h A B C hC _ v)
  μ n m k h p q := point ⟨fun t => T.μ n m k h (p.1.1 t) (q.1.1 t), (T.continuous_μ n m k h).comp₂
      p.1.1.continuous q.1.1.continuous⟩ (R.μ n m k h p.1.2.1 q.1.2.1)
      (S.μ n m k h p.1.2.2 q.1.2.2)
    ((congrArg₂ (T.μ n m k h) p.2.1 q.2.1).trans (f.f_μ n m k h _ _).symm)
    ((congrArg₂ (T.μ n m k h) p.2.2 q.2.2).trans (g.f_μ n m k h _ _).symm)
  ι := point (.const _ T.ι) R.ι S.ι f.f_ι.symm g.f_ι.symm
  continuous_μ n m k h := continuous_of_components
    ((T.continuous_μ n m k h).comp₂ ((continuous_path n).comp₂ continuous_fst.fst continuous_snd)
      ((continuous_path m).comp₂ continuous_fst.snd continuous_snd))
    ((R.continuous_μ n m k h).comp₂ ((continuous_left n).comp continuous_fst)
      ((continuous_left m).comp continuous_snd))
    ((S.continuous_μ n m k h).comp₂ ((continuous_right n).comp continuous_fst)
      ((continuous_right m).comp continuous_snd))
  μ_base n m k h _ _ := ⟨ext (fun _ => (T.μ_base n m k h (T.base n) _).1)
      (R.μ_base n m k h (R.base n) _).1 (S.μ_base n m k h (S.base n) _).1,
    ext (fun _ => (T.μ_base n m k h _ (T.base m)).2)
      (R.μ_base n m k h _ (R.base m)).2 (S.μ_base n m k h _ (S.base m)).2⟩
  μ_equivariant n m k h A B C hC _ _ := ext (fun _ => T.μ_equivariant n m k h A B C hC _ _)
    (R.μ_equivariant n m k h A B C hC _ _) (S.μ_equivariant n m k h A B C hC _ _)
  μ_assoc n m p k l h₁ h₂ _ _ _ := ext (fun _ => T.μ_assoc n m p k l h₁ h₂ _ _ _)
    (R.μ_assoc n m p k l h₁ h₂ _ _ _) (S.μ_assoc n m p k l h₁ h₂ _ _ _)
  μ_unit n _ := ⟨ext (fun _ => (T.μ_unit n _).1) (R.μ_unit n _).1 (S.μ_unit n _).1,
    ext (fun _ => (T.μ_unit n _).2) (R.μ_unit n _).2 (S.μ_unit n _).2⟩
  σ_eq_μ n m k h _ v := ext (fun _ => T.σ_eq_μ n m k h _ v) (R.σ_eq_μ n m k h _ v)
    (S.σ_eq_μ n m k h _ v)
  central n C hC _ t := ext (fun _ => T.central n C hC _ t) (R.central n C hC _ t)
    (S.central n C hC _ t)

/-- The global connective K-theory of a homomorphism `j : ku → KU` from connective to periodic
global K-theory. -/
def globalConnective (ku : ConnectiveKTheory) (KU : PeriodicGlobalKTheory)
    (j : MatrixGroupRingSpectrum.Hom ku.toMatrixGroupRingSpectrum KU.toMatrixGroupRingSpectrum)
    (level_j : ∀ n x (f : C₀(ℝ, ℂ)), (KU.level n (j.f n x)).toStarHom f =
      ∑ᶠ v : Fin n → ℝ, ComplexCliffordAlgebra.functionalCalculus _ (WithLp.toLp 2 v) f ⊗ₜ
        haveI := ku.hasOrthogonalProjection_map_space n x (F := (KU.hilbert n).carrier)
        ((OrthogonalConfiguration.space (ku.level n x) (v : OnePoint (Fin n → ℝ))).map
          ((KU.hilbert n).emb ∘ₗ (SymmetricAlgebra.lift (SymmetricAlgebra.ι ℂ _ ∘ₗ
            (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.constr ℂ
              fun i => (1 : ℂ) ⊗ₜ[ℝ] EuclideanSpace.single i (1 : ℝ))).toLinearMap ∘ₗ
            (ku.symEquiv n).symm.toLinearMap)).starProjection) : GlobalConnectiveKTheory where
  toMatrixGroupRingSpectrum := ringSpectrum (toBorelTheory KU.toMatrixGroupRingSpectrum)
    (borelTheoryMap j)
  ku := ku
  KU := KU
  j := j
  level_j := level_j
  level _ := Homeomorph.refl _
  level_base _ := rfl
  level_unit _ _ := rfl
  level_μ _ _ _ _ := ⟨fun _ => rfl, rfl⟩
  level_act _ _ _ := ⟨fun _ => rfl, rfl⟩

end ComplementaryLemmas.RingPullback

end
