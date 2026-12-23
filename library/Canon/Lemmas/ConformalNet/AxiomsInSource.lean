/-
The axioms of a conformal net, with topologies and with every standard form.
-/
import Canon.Lemmas.Checks.ConformalNet.NetContinuity
import Canon.Lemmas.VonNeumann.StandardForm.Uniqueness

/-!
# The axioms of a conformal net in the form of the source

The continuity axiom is continuity for the smooth topology on the embeddings and the norms on the
preduals, and the vacuum sector axiom does not depend on the standard form.

## Main results

* `ConformalNet.Net.extendsToDouble_iff`: the vacuum sector axiom for every standard form.
* `ConformalNet.Net.satisfiesAxioms_iff`: the axioms.
-/

open Filter Topology VonNeumannAlgebra UniformConvergence
open scoped InnerProductSpace ContDiff

noncomputable section

namespace ConformalNet.Net

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- **The vacuum sector axiom does not depend on the standard form**: with one standard form the two
actions extend to the algebra of the double exactly when they do so with every standard form. -/
theorem extendsToDouble_iff {A : Net} {J D : Interval} {M : VonNeumannAlgCat.{0}}
    {j : (A.alg J).Elements → M.Elements} {σ τ : Interval.Emb J D} :
    A.ExtendsToDouble M j σ τ ↔ Nonempty (StandardForm M.alg) ∧ ∀ S : StandardForm M.alg,
      ∃ Φ : (A.alg D).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space), IsNormalMap (fun z => Φ z) ∧
        (∀ x, Φ (A.map σ x) = S.rep (j x)) ∧ ∀ x, Φ (A.map τ x) = (S.right (j x)).unop := by
  refine ⟨fun ⟨T, Φ, hΦ, hσ, hτ⟩ => ⟨⟨T⟩, fun S => ?_⟩, fun ⟨⟨S⟩, h⟩ => ⟨S, h S⟩⟩
  obtain ⟨U, hl, -, hr, -⟩ := T.exists_unitary S
  have hU (x : (A.alg D).Elements) (v : S.space) :
      (U.conjStarAlgEquiv (Φ x)) v = U (Φ x (U.symm v)) := rfl
  refine ⟨(U.conjStarAlgEquiv : _ →⋆ₐ[ℂ] _).comp Φ, ⟨fun x => ?_, fun x hx => ?_⟩,
    fun x => ContinuousLinearMap.ext fun v => ?_, fun x => ContinuousLinearMap.ext fun v => ?_⟩
  · refine le_trans (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (Φ x)) fun v => ?_) (hΦ.1 x)
    refine (congrArg norm (hU x v)).trans_le ?_
    rw [U.norm_map, ← U.symm.norm_map v]
    exact (Φ x).le_opNorm _
  · refine ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.2 fun v w => ?_
    have h := ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 (hΦ.2 x hx)
      (U.symm v) (U.symm w)
    have e (y : (A.alg D).Elements) : ⟪w, U (Φ y (U.symm v))⟫_ℂ = ⟪U.symm w, Φ y (U.symm v)⟫_ℂ := by
      rw [← U.inner_map_map (U.symm w), U.apply_symm_apply]
    exact (e x).symm ▸ h.congr fun y => (e y).symm
  · refine (hU _ v).trans ?_
    rw [hσ, hl, U.apply_symm_apply]
  · refine (hU _ v).trans ?_
    rw [hτ, hr, U.apply_symm_apply]

/-- **The axioms of a conformal net in the form of the source**: continuity of `f ↦ φ ∘ A(f)` for
every normal functional `φ`, from the smooth topology on the embeddings to the norm topology;
locality; strong additivity; the split property; inner covariance; and the vacuum sector axiom, with
every standard form of the algebra, at the left and at the right end. -/
theorem satisfiesAxioms_iff (A : Net) : A.SatisfiesAxioms ↔
    (∀ (I J : Interval) (φ : (A.alg J).Elements →ₗ[ℂ] ℂ), (∀ x : (A.alg J).Elements, ‖x.1‖ ≤ 1 →
        Tendsto φ (comap toWOT (𝓝 (toWOT x)) ⊓ 𝓟 {y | ‖y.1‖ ≤ 1}) (𝓝 (φ x))) →
      @Continuous (Interval.Emb I J) ({x : (A.alg I).Elements // ‖x.1‖ ≤ 1} →ᵤ ℂ)
        (.induced (fun f k => UniformFun.ofFun fun x : I.carrier =>
          iteratedDerivWithin k (Set.IccExtend I.lt.le fun x => (f x : ℝ)) I.carrier x)
            inferInstance) inferInstance fun f => UniformFun.ofFun fun x => φ (A.map f x)) ∧
    (∀ (I J K : Interval) (f : Interval.Emb I K) (g : Interval.Emb J K),
      Disjoint (interior f.range) (interior g.range) → ∀ x y, Commute (A.map f x) (A.map g y)) ∧
    (∀ (I J K : Interval) (f : Interval.Emb I K) (g : Interval.Emb J K),
      f.range ∪ g.range = K.carrier → (A.alg K).alg.IsGeneratedBy
        (Set.range (fun x => (A.map f x).1) ∪ Set.range fun y => (A.map g y).1)) ∧
    (∀ (I J K : Interval) (f : Interval.Emb I K) (g : Interval.Emb J K), f.IsPreserving →
      g.IsPreserving → Disjoint f.range g.range →
        ∃ Φ : NormalStarAlgHom (spatialTensor (A.alg I).alg (A.alg J).alg) (A.alg K).alg,
          (∀ x, Φ (leftFactor _ x) = A.map f x) ∧ ∀ y, Φ (rightFactor _ y) = A.map g y) ∧
    (∀ (I : Interval) (f : Interval.Emb I I), f.range = I.carrier →
      (∃ ε > (0 : ℝ), ∀ x : I.carrier, (x : ℝ) < I.lo + ε ∨ I.hi - ε < (x : ℝ) → f x = x) →
        ∃ u ∈ unitary (A.alg I).Elements, ∀ x, A.map f x = u * x * star u) ∧
    (∀ (I : Interval) (m : ℝ) (h : I.lo < m) (h' : m < I.hi),
      Nonempty (StandardForm (A.alg I).alg) ∧ ∀ S : StandardForm (A.alg I).alg,
        ∃ Φ : (A.alg (I.initial h).doubleLo).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space),
          IsNormalMap (fun z => Φ z) ∧
          (∀ x, Φ (A.map (@Interval.Emb.incl (I.initial h) (I.initial h).doubleLo
            (by simp only [Interval.doubleLo, Interval.initial]; linarith) (le_refl m)) x) =
              S.rep (A.map (@Interval.Emb.incl (I.initial h) I (le_refl I.lo) h'.le) x)) ∧
          ∀ x, Φ (A.map (I.initial h).reflectLo x) =
            (S.right (A.map (@Interval.Emb.incl (I.initial h) I (le_refl I.lo) h'.le) x)).unop) ∧
    ∀ (I : Interval) (m : ℝ) (h : m < I.hi) (h' : I.lo < m),
      Nonempty (StandardForm (A.alg I).alg) ∧ ∀ S : StandardForm (A.alg I).alg,
        ∃ Φ : (A.alg (I.final h).doubleHi).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space),
          IsNormalMap (fun z => Φ z) ∧
          (∀ x, Φ (A.map (@Interval.Emb.incl (I.final h) (I.final h).doubleHi (le_refl m)
            (by simp only [Interval.doubleHi, Interval.final]; linarith)) x) =
              S.rep (A.map (@Interval.Emb.incl (I.final h) I h'.le (le_refl I.hi)) x)) ∧
          ∀ x, Φ (A.map (I.final h).reflectHi x) =
            (S.right (A.map (@Interval.Emb.incl (I.final h) I h'.le (le_refl I.hi)) x)).unop :=
  ⟨fun h => ⟨fun I J => (Checks.NetContinuity.net_continuous_iff A I J).1 h.continuous,
      fun _ _ _ => h.locality, fun _ _ _ => h.strongAdditivity, fun _ _ _ => h.split,
      fun _ => h.innerCovariance, fun I _ h₁ h₂ => extendsToDouble_iff.1 (h.vacuumSectorLo I h₁ h₂),
      fun I _ h₁ h₂ => extendsToDouble_iff.1 (h.vacuumSectorHi I h₁ h₂)⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ =>
      ⟨fun {I J} => (Checks.NetContinuity.net_continuous_iff A I J).2 (h₁ I J), h₂ _ _ _, h₃ _ _ _,
        h₄ _ _ _, h₅ _, fun I m h h' => extendsToDouble_iff.2 (h₆ I m h h'),
        fun I m h h' => extendsToDouble_iff.2 (h₇ I m h h')⟩⟩

end ConformalNet.Net
