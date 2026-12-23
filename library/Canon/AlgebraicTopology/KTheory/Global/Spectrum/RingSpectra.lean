import Canon.AlgebraicTopology.KTheory.Global.Spectrum
import Canon.AlgebraicTopology.Spectrum.Orthogonal.Borel


open CategoryTheory OnePoint
open scoped TensorProduct ZeroAtInfty Matrix

open ComplementaryLemmas

noncomputable section

variable {V W U : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [NormedAddCommGroup U] [InnerProductSpace ℝ U]

structure PeriodicGlobalKTheory extends OrthogonalRingSpectrum.{0} where
  hilbert : ∀ n, SymmetricAlgebra.HilbertCompletion (EuclideanSpace ℝ (Fin n))
  level : ∀ n, X n ≃ₜ KULevel (hilbert n)
  level_base : ∀ n, level n (base n) = 0
  level_unit : ∀ n (v : Fin n → ℝ) f,
    (level n (σ 0 n n (Nat.zero_add n) ι (v : OnePoint _))).toStarHom f =
      ComplexCliffordAlgebra.functionalCalculus _ (WithLp.toLp 2 v) f ⊗ₜ
        (hilbert n).vacuumProjection
  level_act : ∀ n (A : Matrix.orthogonalGroup (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] _),
    (∀ v, g v = Matrix.toEuclideanLin A.1 v) → ∀ x f,
      (level n (act n A x)).toStarHom f = KULevel.conj (hilbert n) g ((level n x).toStarHom f)
  mulIso : ∀ n m, KUMultiplicationIso (hilbert n) (hilbert m) (hilbert (n + m))
  mulIso_inl : ∀ n m v, (mulIso n m).inl v = WithLp.toLp 2 (Fin.append (WithLp.ofLp v) 0)
  mulIso_inr : ∀ n m w, (mulIso n m).inr w = WithLp.toLp 2 (Fin.append 0 (WithLp.ofLp w))
  level_μ : ∀ n m x y (f g : C₀(ℝ, ℂ)), (∀ t, f t = Real.exp (-t ^ 2)) →
    (∀ t, g t = t * Real.exp (-t ^ 2)) →
    (level (n + m) (μ n m (n + m) rfl x y)).toStarHom f =
      (mulIso n m).mulMap ((level n x).toStarHom f ⊗ₜ (level m y).toStarHom f) ∧
    (level (n + m) (μ n m (n + m) rfl x y)).toStarHom g =
      (mulIso n m).mulMap ((level n x).toStarHom g ⊗ₜ (level m y).toStarHom f) +
      (mulIso n m).mulMap ((level n x).toStarHom f ⊗ₜ (level m y).toStarHom g)



local instance ConnectiveKTheory.hasOrthogonalProjection_map_space (ku : ConnectiveKTheory)
    (n : ℕ) (x : ku.X n) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (g : ku.Sym n →ₗ[ℂ] F) (v : OnePoint (Fin n → ℝ)) :
    ((OrthogonalConfiguration.space (ku.level n x) v).map g).HasOrthogonalProjection := by
  have := (ku.level n x).finiteDimensional_iSup
  have : FiniteDimensional ℂ (OrthogonalConfiguration.space (ku.level n x) v) :=
    Submodule.finiteDimensional_of_le (le_iSup _ v)
  have := FiniteDimensional.complete ℂ ((OrthogonalConfiguration.space (ku.level n x) v).map g)
  infer_instance


/-- *Global connective K-theory* `kuᶜ`: an orthogonal ring spectrum that is the homotopy pullback
`KU ×_{b(KU)} b(KU)^{[0,1]} ×_{b(KU)} b(ku)` of the homomorphisms `i : KU → b(KU)` and
`bj : b(ku) → b(KU)`.  Here `j : ku → KU` is the homomorphism from connective to periodic global
K-theory, `b` is the global Borel theory `ComplementaryLemmas.borelTheory`, and `i` sends a
point to the constant map.  The homeomorphisms `level` identify the levels of `kuᶜ` with the
homotopy pullbacks of the levels; under them the basepoints, the unit maps, the products and the
actions of the orthogonal groups are those of the components.

See more: schwede-global-homotopy-theory p.702
See more: schwede-global-homotopy-theory p.703 -/
structure GlobalConnectiveKTheory extends OrthogonalRingSpectrum.{0} where
  ku : ConnectiveKTheory
  KU : PeriodicGlobalKTheory
  j : MatrixGroupRingSpectrum.Hom ku.toMatrixGroupRingSpectrum KU.toMatrixGroupRingSpectrum
  level_j : ∀ n x (f : C₀(ℝ, ℂ)), (KU.level n (j.f n x)).toStarHom f =
    ∑ᶠ v : Fin n → ℝ, ComplexCliffordAlgebra.functionalCalculus _ (WithLp.toLp 2 v) f ⊗ₜ
      ((OrthogonalConfiguration.space (ku.level n x) (v : OnePoint (Fin n → ℝ))).map
        ((KU.hilbert n).emb ∘ₗ (SymmetricAlgebra.lift (SymmetricAlgebra.ι ℂ _ ∘ₗ
          (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.constr ℂ
            fun i => (1 : ℂ) ⊗ₜ[ℝ] EuclideanSpace.single i (1 : ℝ))).toLinearMap ∘ₗ
          (ku.symEquiv n).symm.toLinearMap)).starProjection
  level : ∀ n, X n ≃ₜ ContinuousMap.HomotopyPullback
    ⟨(toBorelTheory KU.toMatrixGroupRingSpectrum).f n, (toBorelTheory _).continuous_f n⟩
    ⟨(borelTheoryMap j).f n, (borelTheoryMap j).continuous_f n⟩
  level_base : ∀ n, (level n (base n)).1 =
    (.const _ ((borelTheory KU.toMatrixGroupRingSpectrum).base n), KU.base n,
      (borelTheory ku.toMatrixGroupRingSpectrum).base n)
  level_unit : ∀ n (v : OnePoint (Fin n → ℝ)), (level n (σ 0 n n (Nat.zero_add n) ι v)).1 =
    (.const _ ((borelTheory KU.toMatrixGroupRingSpectrum).σ 0 n n (Nat.zero_add n)
        (borelTheory KU.toMatrixGroupRingSpectrum).ι v), KU.σ 0 n n (Nat.zero_add n) KU.ι v,
      (borelTheory ku.toMatrixGroupRingSpectrum).σ 0 n n (Nat.zero_add n)
        (borelTheory ku.toMatrixGroupRingSpectrum).ι v)
  level_μ : ∀ n m x y, (∀ t, (level _ (μ n m (n + m) rfl x y)).1.1 t =
      (borelTheory KU.toMatrixGroupRingSpectrum).μ n m (n + m) rfl ((level n x).1.1 t)
        ((level m y).1.1 t)) ∧
    (level _ (μ n m (n + m) rfl x y)).1.2 =
      (KU.μ n m (n + m) rfl (level n x).1.2.1 (level m y).1.2.1,
        (borelTheory ku.toMatrixGroupRingSpectrum).μ n m (n + m) rfl (level n x).1.2.2
          (level m y).1.2.2)
  level_act : ∀ n A x, (∀ t, (level n (act n A x)).1.1 t =
      (borelTheory KU.toMatrixGroupRingSpectrum).act n A ((level n x).1.1 t)) ∧
    (level n (act n A x)).1.2 = (KU.act n A (level n x).1.2.1,
      (borelTheory ku.toMatrixGroupRingSpectrum).act n A (level n x).1.2.2)

namespace GlobalConnectiveKTheory

variable (K : GlobalConnectiveKTheory)

/-- The global Borel theory `b(ku)` of connective K-theory. -/
abbrev bku : OrthogonalRingSpectrum.{0} := borelTheory K.ku.toMatrixGroupRingSpectrum

/-- The global Borel theory `b(KU)` of periodic K-theory. -/
abbrev bKU : OrthogonalRingSpectrum.{0} := borelTheory K.KU.toMatrixGroupRingSpectrum

/-- The homomorphism `ku → b(ku)`. -/
abbrev iku : MatrixGroupRingSpectrum.Hom K.ku.toMatrixGroupRingSpectrum K.bku :=
  toBorelTheory K.ku.toMatrixGroupRingSpectrum

/-- The homomorphism `KU → b(KU)`. -/
abbrev iKU : MatrixGroupRingSpectrum.Hom K.KU.toMatrixGroupRingSpectrum K.bKU :=
  toBorelTheory K.KU.toMatrixGroupRingSpectrum

/-- The homomorphism `b(ku) → b(KU)`. -/
abbrev bj : MatrixGroupRingSpectrum.Hom K.bku K.bKU := borelTheoryMap K.j

theorem iKU_j (n : ℕ) (x : K.ku.X n) : K.iKU.f n (K.j.f n x) = K.bj.f n (K.iku.f n x) := rfl

theorem level_ι :
    (K.level 0 K.ι).1 = (ContinuousMap.const unitInterval K.bKU.ι, K.KU.ι, K.bku.ι) := by
  have h := K.level_unit 0 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))
  rwa [K.σ_zero, K.bKU.σ_zero, K.KU.σ_zero, K.bku.σ_zero] at h

private theorem level_σ {n m k : ℕ} (h : n + m = k) (x : K.X n) (v : OnePoint (Fin m → ℝ)) :
    (∀ t, (K.level k (K.σ n m k h x v)).1.1 t = K.bKU.σ n m k h ((K.level n x).1.1 t) v) ∧
    (K.level k (K.σ n m k h x v)).1.2 =
      (K.KU.σ n m k h (K.level n x).1.2.1 v, K.bku.σ n m k h (K.level n x).1.2.2 v) := by
  subst h
  obtain ⟨h1, h2⟩ := K.level_μ n m x (K.σ 0 m m (Nat.zero_add m) K.ι v)
  rw [K.σ_eq_μ]
  refine ⟨fun t => ?_, ?_⟩
  · rw [h1 t, K.bKU.σ_eq_μ, K.level_unit m v]
    rfl
  · rw [h2, K.KU.σ_eq_μ, K.bku.σ_eq_μ, K.level_unit m v]


def ofConnective :
    MatrixGroupRingSpectrum.Hom K.ku.toMatrixGroupRingSpectrum K.toMatrixGroupRingSpectrum where
  f n x := (K.level n).symm ⟨(ContinuousMap.const unitInterval (K.iKU.f n (K.j.f n x)), K.j.f n x,
    K.iku.f n x), rfl, K.iKU_j n x⟩
  continuous_f n := (K.level n).symm.continuous.comp (Continuous.subtype_mk
    ((ContinuousMap.continuous_const'.comp
      ((K.iKU.continuous_f n).comp (K.j.continuous_f n))).prodMk
        ((K.j.continuous_f n).prodMk (K.iku.continuous_f n))) _)
  f_base n := (K.level n).injective (Subtype.ext (by
    rw [Homeomorph.apply_symm_apply, K.level_base]
    simp only [K.j.f_base, K.iKU.f_base, K.iku.f_base]))
  f_act n A x := (K.level n).injective (Subtype.ext (Prod.ext (ContinuousMap.ext fun t => by
      rw [(K.level_act n A _).1 t]
      simp only [Homeomorph.apply_symm_apply, ContinuousMap.const_apply, K.j.f_act, K.iKU.f_act])
    (by
      rw [(K.level_act n A _).2]
      simp only [Homeomorph.apply_symm_apply, K.j.f_act, K.iku.f_act])))
  f_σ n m k h x v := (K.level k).injective (Subtype.ext (Prod.ext (ContinuousMap.ext fun t => by
      rw [(K.level_σ h _ v).1 t]
      simp only [Homeomorph.apply_symm_apply, ContinuousMap.const_apply, K.j.f_σ, K.iKU.f_σ])
    (by
      rw [(K.level_σ h _ v).2]
      simp only [Homeomorph.apply_symm_apply, K.j.f_σ, K.iku.f_σ])))
  f_μ n m k h x y := by
    subst h
    exact (K.level _).injective (Subtype.ext (Prod.ext (ContinuousMap.ext fun t => by
        rw [(K.level_μ n m _ _).1 t]
        simp only [Homeomorph.apply_symm_apply, ContinuousMap.const_apply, K.j.f_μ, K.iKU.f_μ])
      (by
        rw [(K.level_μ n m _ _).2]
        simp only [Homeomorph.apply_symm_apply, K.j.f_μ, K.iku.f_μ])))
  f_ι := (K.level 0).injective (Subtype.ext (by
    rw [Homeomorph.apply_symm_apply, K.level_ι]
    simp only [K.j.f_ι, K.iKU.f_ι, K.iku.f_ι]))

/-- The homomorphism `dim_c : kuᶜ → b(ku) → b(HZ)`, the projection to `b(ku)` followed by `b(dim)`,
of a homomorphism `dim : ku → HZ`.  In the source `HZ` is the Eilenberg–Mac Lane spectrum of the
integers and `dim` the dimension homomorphism. -/
def dimension {HZ : OrthogonalRingSpectrum.{0}}
    (dim : MatrixGroupRingSpectrum.Hom K.ku.toMatrixGroupRingSpectrum HZ) :
    MatrixGroupRingSpectrum.Hom K.toMatrixGroupRingSpectrum (borelTheory HZ) where
  f n x := (borelTheoryMap dim).f n (K.level n x).1.2.2
  continuous_f n := ((borelTheoryMap dim).continuous_f n).comp
    (continuous_subtype_val.comp (K.level n).continuous).snd.snd
  f_base n := by
    simp only [K.level_base]
    exact (borelTheoryMap dim).f_base n
  f_act n A x := by
    simp only [(K.level_act n A x).2]
    exact (borelTheoryMap dim).f_act n A _
  f_σ n m k h x v := by
    simp only [(K.level_σ h x v).2]
    exact (borelTheoryMap dim).f_σ n m k h _ v
  f_μ n m k h x y := by
    subst h
    simp only [(K.level_μ n m x y).2]
    exact (borelTheoryMap dim).f_μ n m _ rfl _ _
  f_ι := by
    simp only [K.level_ι]
    exact (borelTheoryMap dim).f_ι

end GlobalConnectiveKTheory

open scoped Classical in
structure RealEigenspaceMap (K : ConnectiveKTheory) {ko : OrthogonalRingSpectrum.{0}}
    (cx : K.Complexification ko) where
  c : ∀ n, Submodule ℝ (EuclideanSpace ℝ (Fin n)) → OnePoint (Fin n → ℝ) → ko.X n
  continuous_c : ∀ n L, Continuous (c n L)
  c_infty : ∀ n L, c n L ∞ = ko.base n
  c_bot : ∀ n v, c n ⊥ v = ko.base n
  c_act : ∀ n (A : Matrix.orthogonalGroup (Fin n) ℝ) L v,
    c n (L.map (Matrix.toEuclideanLin A.1)) (OnePoint.map (A.1 *ᵥ ·) v) = ko.act n A (c n L v)
  level_c : ∀ n L (v : Fin n → ℝ) k,
    OrthogonalConfiguration.space (K.level n (cx.toHom.f n (c n L v))) k =
      if k = v then (Submodule.span ℂ ((fun x : EuclideanSpace ℝ (Fin n) =>
        (WithLp.toLp 2 fun i => (WithLp.ofLp x i : ℂ) : EuclideanSpace ℂ (Fin n))) '' L)).map
          ((K.symEquiv n).toLinearMap ∘ₗ SymmetricAlgebra.ι ℂ _) else ⊥
