import Canon.Lemmas.DerivedGeometry.CotangentSpace.FirstHomology
import Canon.Lemmas.DerivedGeometry.SingularSupport.EquivalenceTransport
import Canon.Lemmas.LanglandsSpectral.LS.SingularityFibreDual

/-!
# The singularities of a quasi-smooth stack over a point, by the cotangent space

Let `σ` be a point of a prestack over a field `K` through a quasi-smooth affine smooth over the
prestack. The points of the singularities of the prestack over `σ` are the first homology, that is
the cohomology in degree `-1`, of the cotangent space at `σ`.

See more: Arinkin-Gaitsgory, 2.3.4 and 8.1.

## Main results

* `DerivedGeometry.Prestack.nonempty_linearEquiv_singularityFibre`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat EnrichedDGCategory
  LanglandsSpectral
open DerivedGeometry.DG DerivedGeometry.DGModule DerivedGeometry.FreeGenerators

noncomputable section

namespace DerivedGeometry

/-- A module spanned by a semilinear image of a finite module is finite. -/
theorem finite_of_span_semilinear {A D K N : Type*} [CommRing A] [AddCommGroup D] [Module A D]
    [Module.Finite A D] [CommRing K] [AddCommGroup N] [Module K N] {θ : A →+* K} (v : D →ₛₗ[θ] N)
    (hv : Submodule.span K (Set.range v) = ⊤) : Module.Finite K N := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := D)
  refine ⟨Submodule.fg_def.2 ⟨v '' s, s.finite_toSet.image v, top_le_iff.1 ?_⟩⟩
  rw [← hv, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ Submodule.span A (s : Set D) := hs ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hx

/-- When finitely many classes of degree two generate, vectors with semilinear pairings with them
that span all functionals form a finite-dimensional space. -/
theorem finite_of_pairing {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} [Fact (IsSemifree R)]
    {K : CommAlgCat.{u} k} (hK : IsField K) (θ : R.zeroHomology →ₐ[k] K)
    [Module.Finite R.zeroHomology (DegreeTwoClass R)] {M : Type u} [AddCommGroup M] [Module K M]
    (val : homCycles (differentials R) (DGModule.self R.obj) (-1) → M →ₗ[K] K)
    (hlin : ∀ e f g (a : R.zeroHomology), homClass e = a • homClass f + homClass g →
      ∀ s, val e s = θ a * val f s + val g s)
    (hspan : ∀ l : M →ₗ[K] K, ∃ (m : ℕ)
      (f : Fin m → homCycles (differentials R) (DGModule.self R.obj) (-1)) (b : Fin m → K),
      ∀ s, l s = ∑ r, b r * val (f r) s) : Module.Finite K M := by
  let := hK.toField
  choose rep hrep using fun ξ : DegreeTwoClass R => QuotientAddGroup.mk_surjective ξ
  have hrep' : ∀ ξ, homClass (rep ξ) = ξ := hrep
  have hzero : ∀ s, val (rep 0) s = 0 := fun s => by
    have e := hlin (rep 0) (rep 0) (rep 0) 1 (by rw [one_smul, hrep', add_zero]) s
    rw [map_one, one_mul] at e
    exact add_eq_left.1 e.symm
  let v : DegreeTwoClass R →ₛₗ[(θ : R.zeroHomology →+* K)] Module.Dual K M :=
    { toFun := fun ξ => val (rep ξ)
      map_add' := fun ξ η => LinearMap.ext fun s => by
        rw [hlin (rep (ξ + η)) (rep ξ) (rep η) 1 (by rw [one_smul, hrep', hrep', hrep']) s,
          map_one, one_mul]
        rfl
      map_smul' := fun r ξ => LinearMap.ext fun s => by
        rw [hlin (rep (r • ξ)) (rep ξ) (rep 0) r (by rw [hrep', hrep', hrep', add_zero]) s, hzero,
          add_zero]
        rfl }
  have : Module.Finite K (Module.Dual K M) := by
    refine finite_of_span_semilinear v (top_le_iff.1 fun l _ => ?_)
    obtain ⟨m, f, b, hl⟩ := hspan l
    rw [show l = ∑ r, b r • v (homClass (f r)) from LinearMap.ext fun s => by
      rw [hl, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun r _ => congrArg (b r * ·) ?_
      exact (hlin (f r) (rep (homClass (f r))) (rep 0) 1
        (by rw [one_smul, hrep', hrep', add_zero]) s).trans
          (by rw [map_one, one_mul, hzero, add_zero]; rfl)]
    exact sum_mem fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  exact (Module.finite_dual_iff K).1 this

/-- Finite-dimensional spaces are reflexive. -/
theorem isReflexive_of_isField {K M : Type*} [CommRing K] (hK : IsField K) [AddCommGroup M]
    [Module K M] [Module.Finite K M] : Module.IsReflexive K M := by
  let := hK.toField
  infer_instance

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {K : CommAlgCat.{u} k}
  {σ : Y.points _⦋0⦌} {w : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  {a : hoObj w.1.1 ⟶ hoObj σ}
  {θ : zeroHomology (algebraOf ((Prestack.dgPoints.algebra Y).app _ w)).1 →ₐ[k] K}

namespace Prestack

/-- Vectors that pair perfectly with the deformations of a point form a finite-dimensional space
when the point lies on a quasi-smooth affine of finite type smooth over the prestack. -/
theorem finite_of_isDeformationPairing (hK : IsField K) {S : Type u} [AddCommGroup S] [Module K S]
    {β : ∀ m : ℕ, ShiftDeformation K (Fin m → K) σ → S →ₗ[K] (Fin m → K)}
    (hβ : IsDeformationPairing β) (ha : dgPoints.IsEvaluationAlong a θ)
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (c : SmoothChartAt Y w)
    [Algebra.FiniteType k (zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ c.chart)).1)]
    (hqs : DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ c.chart))) :
    Module.Finite K S := by
  let A := algebraOf ((dgPoints.algebra Y).app _ c.chart.1)
  have : Algebra.FiniteType k (zeroHomology A.1) := ‹_›
  have := Algebra.FiniteType.isNoetherianRing k (zeroHomology A.1)
  have : Fact (IsSemifree A.1) := ⟨A.2⟩
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree A.2
  have := finite_degreeTwoClass G hqs
  have hθ := isEvaluationAlong_chartClass ha c
  obtain ⟨n, v, hv, hexact, hfin⟩ := exists_classMap_amplitude G hqs
  obtain ⟨val, hval⟩ := hβ.exists_val G hθ
  exact finite_of_pairing hK (θ.comp (zeroHomologyMap c.map)) val
    (fun _ _ _ r he s => hβ.apply_eq_of_homClass_eq G hθ hval r s he)
    (hβ.exists_sum_mul_eq G hθ hval hT (isSmoothPoint_of_mem_smoothPoints c.chart) hv hexact hfin)

/-- **The points of the singularities over a point are the first homology of the cotangent space
there.** -/
theorem nonempty_linearEquiv_singularityFibre (hK : IsField K)
    {L : ChainComplex (ModuleCat.{u} K) ℤ} (hL : IsCotangentSpace K Y σ L)
    (ha : dgPoints.IsEvaluationAlong a θ) (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
      (zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
    (hqs : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
      DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))
    (hw : Nonempty (SmoothChartAt Y w)) :
    Nonempty (L.homology 1 ≃ₗ[K] chartFunctionals Y w (θ : _ →+* K)) := by
  refine (exists_isDeformationPairing hK hL).elim fun β hβ => ?_
  have := hft hw.some.chart
  have := finite_of_isDeformationPairing hK hβ ha hT hw.some (hqs _)
  have := isReflexive_of_isField hK (M := (reindexUp _ L).homology (-1))
  exact (exists_linearEquiv_singularityFibre ha hT hft hqs hw hβ).elim fun Φ _ =>
    ⟨(homologyReindexIso L (-1) 1 rfl).symm.toLinearEquiv.trans Φ⟩

end Prestack

end DerivedGeometry

end
