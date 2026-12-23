import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.MonoidRing

/-!
# Products of monoid ring spectra

Let `G` be a discrete monoid with homomorphisms `i : M → G` and `j : N → G` such that every element
of `G` is `i(a)j(b)` for exactly one pair `(a, b)`.  Then the products `i(x)j(y)` in the monoid ring
spectrum `S[G]` are universal among the bimorphisms from `(S[M], S[N])`.

## Main results

* `ComplementaryLemmas.existsUnique_monoidRing`
-/

open CategoryTheory KTop OrthogonalSpectrum FurtherNotions Topology
open ComplementaryLemmas.OrthogonalSmash

noncomputable section

namespace ComplementaryLemmas

theorem isGeneratedBy_discrete (M : Type) [TopologicalSpace M] [DiscreteTopology M] :
    IsGeneratedBy KTest.{0} M :=
  (KTop.isGeneratedBy_iff M).2 inferInstance

theorem weakHausdorffSpace_discrete (M : Type) [TopologicalSpace M] [DiscreteTopology M] :
    WeakHausdorffSpace.{0} M :=
  ⟨fun _ _ => isClosed_discrete _⟩

variable (M N G : Type) [Monoid M] [Monoid N] [Monoid G]
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace G]
  [DiscreteTopology M] [DiscreteTopology N] [DiscreteTopology G]

/-- The monoid ring spectrum `S[M]` of a discrete monoid `M`. -/
def discreteMonoidRing : OrthogonalRing :=
  have := isGeneratedBy_discrete M
  monoidRing (M := M) continuous_of_discreteTopology.continuousGeneratedBy

theorem hasConvenientLevels_discreteMonoidRing :
    HasConvenientLevels (discreteMonoidRing M).toMatrixGroupSpectrum :=
  have := isGeneratedBy_discrete M
  have := weakHausdorffSpace_discrete M
  hasConvenientLevels_suspension M

variable {M N G}

/-- The map of ring spectra `S[M] → S[N]` of a homomorphism `M → N`. -/
def monoidRingMap (φ : M →* N) : discreteMonoidRing M ⟶ discreteMonoidRing N where
  f n := Quot.map (Prod.map id (Sum.map φ id)) fun p q h =>
    ⟨h.1.imp id fun e => by rw [Prod.map_snd, e]; rfl,
      h.2.imp id fun e => by rw [Prod.map_snd, e]; rfl⟩
  continuous_f n := continuous_quot_lift _ (continuous_quot_mk.comp
    (continuous_id.prodMap (continuous_of_discreteTopology.sumMap continuous_id)))
  f_base n := rfl
  f_act n A := Quot.ind fun _ => rfl
  f_σ n m k h := Quot.ind fun _ _ => rfl
  f_μ n m k h := Quot.ind fun x => Quot.ind fun y => congrArg (Quot.mk _) (Prod.ext rfl (by
    obtain ⟨_, a | a⟩ := x <;> obtain ⟨_, b | b⟩ := y
    exacts [congrArg Sum.inl (map_mul φ a b), rfl, rfl, rfl]))
  f_ι := congrArg (Quot.mk _) (Prod.ext rfl (congrArg Sum.inl (map_one φ)))

/-- If every element of `G` is `i(a)j(b)` for exactly one pair `(a, b)`, then the products
`i(x)j(y)` in `S[G]` are universal among the bimorphisms from `(S[M], S[N])`. -/
theorem existsUnique_monoidRing (i : M →* G) (j : N →* G) (e : G ≃ M × N)
    (he : ∀ a b, e.symm (a, b) = i a * j b) (Z : OrthogonalSpectrum.{0})
    (b : Bimorphism (discreteMonoidRing M).toMatrixGroupSpectrum
      (discreteMonoidRing N).toMatrixGroupSpectrum Z) :
    ∃! φ : (discreteMonoidRing G).toMatrixGroupSpectrum ⟶ Z, ∀ n m k h x y,
      φ.f k ((discreteMonoidRing G).μ n m k h ((monoidRingMap i).f n x) ((monoidRingMap j).f m y)) =
        b.map n m k h x y := by
  have := isGeneratedBy_discrete M
  have := isGeneratedBy_discrete N
  have := isGeneratedBy_discrete G
  have hs : KContinuous.{0} e.symm := continuous_of_discreteTopology.continuousGeneratedBy
  have hμ : ∀ n m k h x y, (discreteMonoidRing G).μ n m k h ((monoidRingMap i).f n x)
      ((monoidRingMap j).f m y) =
        (suspensionBimorphism (f := fun a b => e.symm (a, b)) hs).map n m k h x y := by
    refine fun n m k h => Quot.ind fun x => Quot.ind fun y =>
      congrArg (Quot.mk _) (Prod.ext rfl ?_)
    obtain ⟨_, a | a⟩ := x <;> obtain ⟨_, b | b⟩ := y
    exacts [congrArg Sum.inl (he a b).symm, rfl, rfl, rfl]
  obtain ⟨h1, h2⟩ := suspensionBimorphism_universal (Z := Z) e continuous_of_discreteTopology hs
  obtain ⟨φ, hφ⟩ := h2 b
  refine ⟨φ, fun n m k h x y => ?_, fun ψ hψ => h1 ?_⟩
  · rw [hμ]
    exact congrArg (fun b => b.map n m k h x y) hφ
  · refine bimorphism_ext (funext fun n => funext fun m => funext fun k => funext fun h =>
      funext fun x => funext fun y => ?_)
    have := congrArg (fun b => b.map n m k h x y) hφ
    refine (congrArg (ψ.f k) (hμ n m k h x y).symm).trans ((hψ n m k h x y).trans this.symm)

end ComplementaryLemmas
