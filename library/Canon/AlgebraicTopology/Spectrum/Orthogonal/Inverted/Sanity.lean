import Canon.AlgebraicTopology.Spectrum.Orthogonal.Inverted
import Canon.Lemmas.ComplementaryLemmas.InvertedRing.ConstantRing
import Canon.Lemmas.ComplementaryLemmas.InvertedRing.Localization
import Canon.Lemmas.ComplementaryLemmas.InvertedRing.SphereRing
import Canon.Lemmas.ComplementaryLemmas.InvertedRing.TrivialRing

/-! Tests for orthogonal ring spectra with a central map inverted. -/

namespace ComplementaryLemmas.InvertedSanity

open KTop Topology

variable {A : OrthogonalRingSpectrum.{0}} {d b : ℕ} {x : GenLoop (Fin d) (A.X b) (A.base b)}

/-- Exactly the central maps can be inverted. -/
theorem nonempty_iff (hA : ∀ n, WeakHausdorffSpace.{0} (A.X n)) :
    Nonempty (InvertedRingSpectrum A x) ↔ IsCentralLoop A x :=
  ⟨fun ⟨R⟩ => R.central, fun hx => ⟨invertedRingSpectrum hx hA⟩⟩

/-- The base point of a level is the constant map. -/
theorem level_base (R : InvertedRingSpectrum A x) (p : ℕ) :
    R.level p (R.base p) = GenLoop.const := by
  refine GenLoop.ext _ _ fun s => ?_
  have h := R.level_μ p 0 (R.base p) ((R.level 0).symm GenLoop.const) s
  rw [R.μ_base_left, Equiv.apply_symm_apply] at h
  exact h.trans ((congrArg (A.act _ _) (A.μ_base _ _ _ _ _ (A.base _)).2).trans (A.act_base _ _))

/-- The ring spectrum `A[1/x]` is unique up to isomorphism. -/
theorem unique (R S : InvertedRingSpectrum A x) : ∃ e : ∀ p, R.R p ≃ₜ S.R p,
    (∀ p, e p (R.base p) = S.base p) ∧ (∀ p γ f, e p (R.act p γ f) = S.act p γ (e p f)) ∧
    (∀ p q f g, e (p + q) (R.μ p q _ rfl f g) = S.μ p q _ rfl (e p f) (e q g)) ∧
    (∀ t, e 0 (R.ι₀ t) = S.ι₀ t) ∧ ∀ t, e 1 (R.ι₁ t) = S.ι₁ t := by
  let e p : R.R p ≃ₜ S.R p :=
    (R.isHomeomorph_level p).homeomorph.trans (S.isHomeomorph_level p).homeomorph.symm
  have he p f : S.level p (e p f) = R.level p f :=
    congrArg fromK ((S.isHomeomorph_level p).homeomorph.apply_symm_apply _)
  have hμ p q f g : e (p + q) (R.μ p q _ rfl f g) = S.μ p q _ rfl (e p f) (e q g) :=
    (S.level _).injective (GenLoop.ext _ _ fun s => by
      rw [he, R.level_μ, S.level_μ, he, he])
  have hb p : e p (R.base p) = S.base p :=
    (S.level p).injective ((he _ _).trans ((level_base R p).trans (level_base S p).symm))
  refine ⟨e, hb, fun p γ f => (S.level p).injective (GenLoop.ext _ _ fun s => by
    rw [he, R.level_act, S.level_act, he]), hμ, fun t => ?_, fun t =>
      (S.level 1).injective (GenLoop.ext _ _ fun s => by rw [he, R.level_ι₁, S.level_ι₁])⟩
  induction t using OnePoint.rec with
  | infty => rw [R.ι₀_infty, S.ι₀_infty, hb]
  | coe v =>
    obtain rfl := Subsingleton.elim 0 v
    have h := hμ 0 0 (R.ι₀ ((0 : Fin 0 → ℝ) : OnePoint _)) ((e 0).symm (S.ι₀ ((0 : Fin 0 → ℝ) :
      OnePoint _)))
    rw [Homeomorph.apply_symm_apply] at h
    exact (S.μ_unit_right 0 _).symm.trans (h.symm.trans ((congrArg (e 0) (R.μ_unit_left 0 _)).trans
      ((e 0).apply_symm_apply _)))

/-- There is a map `A → A[1/x]` of symmetric ring spectra. On level one it multiplies with `x`. -/
theorem exists_localization (R : InvertedRingSpectrum A x) : ∃ j : ∀ p, A.X p → R.R p,
    (∀ p, KContinuous.{0} (j p)) ∧
    (∀ p γ y, j p (A.act p (permOrthogonal γ) y) = R.act p γ (j p y)) ∧
    (∀ p q y z, j (p + q) (A.μ p q _ rfl y z) = R.μ p q _ rfl (j p y) (j q z)) ∧
    j 0 A.ι = R.ι₀ ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) ∧
    (∀ t, j 1 (A.σ 0 1 1 rfl A.ι t) = R.ι₁ t) ∧
    ∀ y s, R.level 1 (j 1 y) s = A.μ b 1 (b * 1 + 1) (by ring)
      (x fun i => s (Fin.cast (Nat.mul_one d).symm i)) y := by
  have hx := R.central.isCentralPoint
  refine ⟨fun p y => (R.level p).symm (localize x y), fun p K g => ?_, fun p γ y => ?_,
    fun p q y z => ?_, ?_, fun t => ?_, fun y s => ?_⟩
  · refine (R.isHomeomorph_level p).homeomorph.isInducing.continuous_iff.2 ?_
    refine (continuous_toSpace ((continuous_localize x).comp g.continuous)).congr fun z => ?_
    exact congrArg toK ((R.level p).apply_symm_apply _).symm
  · rw [Equiv.symm_apply_eq, R.level_act_eq, Equiv.apply_symm_apply, act_localize hx]
    rfl
  · rw [Equiv.symm_apply_eq, R.level_μ_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      mul_localize hx]
    rfl
  · rw [Equiv.symm_apply_eq, R.level_unit, localize_one]
  · rw [Equiv.symm_apply_eq]
    exact GenLoop.ext _ _ fun s => (localize_apply_one _ s).trans (R.level_ι₁ t s).symm
  · rw [Equiv.apply_symm_apply, localize_apply_one]

/-- The identity of the circle can be inverted in the sphere spectrum. -/
theorem nonempty_sphereRing : Nonempty (InvertedRingSpectrum sphereRing circleLoop) := by
  refine (nonempty_iff fun n => ⟨fun K (g : C(K, OnePoint (Fin n → ℝ))) =>
    (isCompact_range g.continuous).isClosed⟩).2 (isCentralLoop_of_isCentralPoint fun s => ?_)
  refine Eq.subst (motive := IsCentralPoint) ?_ (isCentralPoint_unit (circleLoop s))
  exact FurtherTheory.SphereRing.sphereSmash_zero _

/-- Every based map to a level of a constant ring spectrum can be inverted. -/
theorem nonempty_constantRing (B : Type) [CommRing B] [Algebra ℝ B] [TopologicalSpace B] [T2Space B]
    [IsTopologicalRing B] [ContinuousSMul ℝ B] (x : GenLoop (Fin d) B 0) :
    Nonempty (InvertedRingSpectrum (constantRing B) (b := b) x) :=
  (nonempty_iff fun _ => ⟨fun _ (g : C(_, B)) => (isCompact_range g.continuous).isClosed⟩).2
    fun _ y s => mul_comm (show B from y) (x s)

/-- Based maps that are not central cannot be inverted. -/
theorem isEmpty_trivialRing (M : Type) [MonoidWithZero M] [TopologicalSpace M] [DiscreteTopology M]
    {u v : M} (h : v * u ≠ u * v) : ∃ x : GenLoop (Fin 0) M 0,
      IsEmpty (InvertedRingSpectrum (trivialRing M) (b := b) x) :=
  ⟨⟨.const _ u, fun _ ⟨i, _⟩ => i.elim0⟩, ⟨fun R => h (R.central 0 v 0)⟩⟩

end ComplementaryLemmas.InvertedSanity
