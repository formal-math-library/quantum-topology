/-
Topological theories whose observables are not locally constant.
-/
import Canon.FieldTheory.BV.QuantumObservables
import Canon.Lemmas.FieldTheory.BV.ObservableFactorization
import Canon.Lemmas.FieldTheory.InnerTranslations.GhostPair
import Canon.Lemmas.FieldTheory.InnerTranslations.PointValue
import Canon.Lemmas.FieldTheory.LocalConstancy.FadingRetract
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Plane.Compatible

/-!
# Topological theories whose observables are not locally constant

In the theory of `planeAlgebra` the constant ghosts generate the translations, so that contraction
with them trivialises the action of the translations on the observables up to homotopy.
Nevertheless the inclusions of discs are no quasi-isomorphisms: the product of the two ghosts with
the values of the matter at two points of a disc extends to a closed observable, which is not
cohomologous to one on a disc that is too small to contain the two points.  Further coordinates can
be added, so there is such a theory on `ℝⁿ` for every `n ≥ 2`.

## Main results

* `BVTheory.exists_not_isLocallyConstantOnBalls`: the theories.
* `BVTheory.not_forall_observables_isLocallyConstantOnBalls`: topological theories need not have
  locally constant observables.
-/

open scoped Manifold ContDiff
open FurtherTheory.BVExamples Metric TopologicalSpace

noncomputable section

namespace BVTheory

/-- The theory of the plane has fading cycles. -/
theorem InnerTranslations.nonempty_fadingCycles : Nonempty planeAlgebra.theory.FadingCycles := by
  obtain ⟨O, hO, hdO, hval⟩ := exists_closed_pointValue (r := 2)
    (p := ![0, 0, EuclideanSpace.single 0 1, -EuclideanSpace.single 0 1]) fun i => by
      fin_cases i <;> simp
  exact ⟨{
    degree := _
    arity := 4
    array := ghostPair (2 * (1 : ℝ))
    observable := O
    isSmoothKernel := isSmoothKernel_ghostPair _
    ceDifferential_array j B hB := ceDifferential_ghostPair _ j hB
    fades L hL hLc i ε hε := eventually_norm_iteratedFDeriv_ghostPair_le hL hLc i hε
    isClassicalObservable := hO
    ceDifferential_observable := hdO
    one_le j := by
      rw [hval _ (isSmoothKernel_ghostPair _ j)]
      exact one_le_sum_reindex_ghostPair 1 j }⟩

/-- For every dimension above one there is a weighted algebra with translation ghosts and
contractions that are compatible with them, whose theory has fading cycles. -/
theorem exists_weightedAlgebra (n : ℕ) :
    ∃ (A : WeightedAlgebra (n + 1 + 1)) (G : A.TranslationGhosts) (K : A.Contractions),
      G.IsCompatible K ∧ Nonempty A.theory.FadingCycles := by
  induction n with
  | zero => exact ⟨planeAlgebra, planeGhosts, planeContractions, isCompatible_planeGhosts,
      InnerTranslations.nonempty_fadingCycles⟩
  | succ n ih =>
    obtain ⟨A, G, K, h, ⟨c⟩⟩ := ih
    exact ⟨A.adjoin, G.adjoin, K.adjoin, h.adjoin, ⟨c.ofRetract A.isStrictMap_projection
      A.isStrictMap_inclusion norm_projection_le (fun x => (norm_inclusion x).le)
        projection_inclusion fun a => A.forgetLetter_apply a 0⟩⟩

/-- **Topological theories whose observables are not locally constant**, on `ℝⁿ` for every `n ≥ 2`:
on the algebra of observables the translations act smoothly and are trivialised up to homotopy, by
derivations that are invariant under translations, but there are balls whose inclusion is no
quasi-isomorphism. -/
theorem exists_not_isLocallyConstantOnBalls {n : ℕ} (hn : 2 ≤ n) :
    ∃ (T : LInfinityTheory n (Rn n)) (F : PrefactorizationAlgebra.{0} ℝ (Rn n))
      (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle) (_ : T.IsObservablesAlgebra F e)
      (τ : F.TranslationAction fun U p =>
        {φ | ∃ s, φ = fun a => observableValue (U : Set (Rn n)) s (e U p a)})
      (H : τ.TrivialisingHomotopy),
      (∀ i x U V (h : PrefactorizationAlgebra.translateOpens x U = V) p q (hp : p + -1 = q) a,
        (H.η i).app V hp ((τ.translate h).f p a) = (τ.translate h).f q ((H.η i).app U hp a)) ∧
      ¬F.IsLocallyConstantOnBalls := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨A, G, -, -, ⟨c⟩⟩ := exists_weightedAlgebra n
  obtain ⟨F, e, hF, -⟩ := A.theory.observables_convenientFactorization.2.1
  obtain ⟨τ, H, hH⟩ := G.exists_translationAction hF
  exact ⟨A.theory, F, e, hF, τ, H, hH, c.not_isLocallyConstantOnBalls hF⟩

/-- **Our reading of local constancy for observables of topological perturbative theories fails in Lean.**  Our formalisation fails in Lean when it states
that for every `n ≥ 1` the observables of a classical theory on `ℝⁿ`, and those of a BV
quantisation of one, are locally constant on balls as soon as the translations act smoothly on
them and derivations `η i` of degree `-1` trivialise this action up to homotopy.  This formalisation fails in Lean for every
`n ≥ 2`, by `exists_not_isLocallyConstantOnBalls`. -/
theorem not_forall_observables_isLocallyConstantOnBalls :
    ¬ ∀ n : ℕ, 0 < n →
      (∀ (T : LInfinityTheory n (EuclideanSpace ℝ (Fin n)))
        (F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n)))
        (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle)
        (_ : T.IsObservablesAlgebra F e)
        (τ : F.TranslationAction fun U p =>
          {φ | ∃ s, φ = fun a => observableValue (U : Set (EuclideanSpace ℝ (Fin n))) s (e U p a)})
        (_ : τ.TrivialisingHomotopy), F.IsLocallyConstantOnBalls) ∧
      ∀ (T : ClassicalTheory n (EuclideanSpace ℝ (Fin n))) (G : GaugeFixing T)
        (I : Quantisation G)
        (F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) (EuclideanSpace ℝ (Fin n)))
        (e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G)
        (mul : QuantumSeries G → QuantumSeries G → QuantumSeries G)
        (d : QuantumSeries G → QuantumSeries G)
        (_ : I.IsObservablesAlgebra F e mul d)
        (τ : F.TranslationAction fun U p =>
          {φ | ∃ ψ ∈ I.observablesDual (U : Set (EuclideanSpace ℝ (Fin n))) p,
            φ = fun a => ψ (e U p a)})
        (_ : τ.TrivialisingHomotopy), F.IsLocallyConstantOnBalls := fun h => by
  obtain ⟨T, F, e, hF, τ, H, -, hn⟩ := exists_not_isLocallyConstantOnBalls le_rfl
  exact hn ((h 2 two_pos).1 T F e hF τ H)

end BVTheory

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
