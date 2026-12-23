/-
The Euler characteristic of instanton homology from a layer model of the critical points.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.Meetings
import Canon.InstantonFloer.Closed.Proofs.Casson.StabilisedMeetings
import Canon.InstantonFloer.Closed.Proofs.Compact.ClassContinuation
import Canon.InstantonFloer.Closed.Proofs.Generic.AdmissibleExists
import Canon.InstantonFloer.Closed.Proofs.Spectral.Shift
import Canon.InstantonFloer.Closed.Proofs.Spectral.Grade
import Canon.Lemmas.TopologicalTheories.InstantonClosed.SmallReducible
import Canon.Lemmas.InstantonFloer.PerturbationBanach
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingGroup

/-!
# The Euler characteristic from the layers

Small generic layer times on a Heegaard surface leave finitely many transverse meetings, whose
signs count Casson's invariant also after two stabilisations.  If the perturbations of the layers
have these meetings as classes, with the parity of one more than the grading read by the signs,
then an admissible perturbation nearby has the same count, and as the groups do not depend on the
admissible data the Euler characteristic is twice Casson's invariant.

The inputs from the other clauses are hypotheses: the admissible data have differentials of
degree `-1` and their groups agree.

## Main results

* `FarTopology.InstantonClosed.exists_isAdmissible_near`: admissible data near a small one.
* `FarTopology.InstantonClosed.exists_eulerChar_near`: the count near one layer perturbation.
* `FarTopology.InstantonClosed.eulerChar_of_layerModels`: twice Casson's invariant.
-/

open scoped Manifold ContDiff
open Set Module Filter Topology MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed Canon.CassonHeegaard FarTopology.InstantonClosed.Casson SU2Rep

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- **Admissible data near a small one**: they are residual among the small ones. -/
theorem exists_isAdmissible_near [ConnectedSpace M]
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (P : PerturbationSpace e)
    {π : P.Element} (hπ : IsSmall P.toPerturbationFamily π) {ε : ℝ} (hε : 0 < ε) :
    ∃ π' : P.Element, IsAdmissible P.toPerturbationFamily π' ∧ ‖π' - π‖ < ε := by
  have : CompleteSpace P.Element := P.toPerturbationFamily.completeSpace_element
  have hopen : IsOpen {π : P.Element | IsSmall P.toPerturbationFamily π} :=
    isOpen_iff_mem_nhds.2 fun π ⟨r, hr, h⟩ => Filter.mem_of_superset
      ((isOpen_lt continuous_norm continuous_const).mem_nhds (hr : ‖π‖ < r))
      fun π' hπ' => ⟨r, hπ', h⟩
  have : BaireSpace {π : P.Element // IsSmall P.toPerturbationFamily π} := hopen.baireSpace
  obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.1
    (dense_of_mem_residual (eventually_residual_isAdmissible hM P)
      (⟨π, hπ⟩ : {π : P.Element // IsSmall P.toPerturbationFamily π}))
    ε hε
  exact ⟨x.1, hx, by rwa [Subtype.dist_eq, dist_comm, dist_eq_norm] at hd⟩

section Near

variable {g : ℕ} {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)}
  {F : SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}
  {R : Finset (SUTwoTuple (Fin g) × SUTwoTuple (Fin g))}
  {s : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) → ℤ}

/-- **The count near a layer perturbation.**  If the irreducible classes of a small perturbation
are the meetings of a map of surface tuples, with the parity of one more than their degrees read
by the signs, then an admissible perturbation near it has the count of the meetings as Euler
characteristic. -/
theorem exists_eulerChar_near [ConnectedSpace M]
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (P : PerturbationSpace e)
    (hadm : ∀ π : P.Element, IsAdmissible P.toPerturbationFamily π →
      Finite (IrreducibleCriticalClass P.toPerturbationFamily π) ∧
        Nonempty (OrientationData P.toPerturbationFamily π) ∧
        ∀ d : OrientationData P.toPerturbationFamily π,
          (∀ j, (degreePart d (j + 1)).map (differential d) ≤ degreePart d j) ∧
            differential d ∘ₗ differential d = 0)
    {π : P.Element} (hπ : IsSmall P.toPerturbationFamily π)
    (hnd : ∀ A ∈ criticalSet P.toPerturbationFamily π, IsIrreducible e A →
      IsNondegenerate P.toPerturbationFamily π A)
    (hR : ∀ p ∈ R, IsIrreducibleTuple p.1 ∧ IsIrreducibleTuple p.2 ∧
      HasLocalSign (F ∘ restriction wU) (restriction wV) p.1 p.2 (s p))
    (hall : ∀ u v, IsIrreducibleTuple u → IsIrreducibleTuple v →
      F (restriction wU u) = restriction wV v →
        ∃! p, p ∈ R ∧ ∃ k, conjugate k p.1 = u ∧ conjugate k p.2 = v)
    (rep : IrreducibleCriticalClass P.toPerturbationFamily π →
      SUTwoTuple (Fin g) × SUTwoTuple (Fin g))
    (hmeet : ∀ a, IsIrreducibleTuple (rep a).1 ∧ IsIrreducibleTuple (rep a).2 ∧
      F (restriction wU (rep a).1) = restriction wV (rep a).2)
    (honly : ∀ u v, IsIrreducibleTuple u → IsIrreducibleTuple v →
      F (restriction wU u) = restriction wV v →
        ∃! a, ∃ k, conjugate k u = (rep a).1 ∧ conjugate k v = (rep a).2)
    (hsign : ∀ a i, HasDegree a i → ∀ u v k, conjugate k u = (rep a).1 →
      conjugate k v = (rep a).2 → ∀ t,
      HasLocalSign (F ∘ restriction wU) (restriction wV) u v t →
        (-1) ^ (i.val + 1) = (-1) ^ g * (homologyMatrix wU wV).det.sign * t) :
    ∃ (π₀ : P.Element) (d₀ : OrientationData P.toPerturbationFamily π₀),
      IsAdmissible P.toPerturbationFamily π₀ ∧
        (∀ j, Module.Finite ℤ (gradedHomology d₀ (j + 3))) ∧
        ∑ j : ZMod 8, (-1) ^ j.val * (finrank ℤ (gradedHomology d₀ (j + 3)) : ℤ) =
          (-1) ^ g * ((homologyMatrix wU wV).det.sign * ∑ p ∈ R, s p) := by
  obtain ⟨r, hr, hcont⟩ := exists_radius_classEquiv P.toPerturbationFamily hπ hnd
  obtain ⟨π₀, hπ₀, hnear⟩ := exists_isAdmissible_near hM P hπ hr
  obtain ⟨hfin, ⟨d₀⟩, hd⟩ := hadm π₀ hπ₀
  obtain ⟨-, -, Θ, hΘ⟩ := hcont π₀ hnear
  choose dg hdg using exists_hasDegree P.toPerturbationFamily π
  let := Fintype.ofFinite (IrreducibleCriticalClass P.toPerturbationFamily π₀)
  have h := eulerChar_of_meetings (F := F) hR hall d₀
    (dg := fun a => dg (Θ.symm a))
    (fun a => by simpa using hΘ _ _ (hdg (Θ.symm a)))
    (hd d₀).1 (hd d₀).2 (fun a => rep (Θ.symm a)) (fun a => hmeet _)
    (fun u v hu hv he => by
      obtain ⟨a, ha, huniq⟩ := honly u v hu hv he
      exact ⟨Θ a, by simpa using ha,
        fun b hb => Θ.symm_apply_eq.1 (huniq _ hb)⟩)
    (fun a u v k hu hv t ht => hsign _ _ (hdg _) u v k hu hv t ht) rfl
  exact ⟨π₀, d₀, hπ₀, h⟩

end Near

/-- **Twice Casson's invariant, from the models of small layer times.** -/
theorem eulerChar_of_layerModels
    {lam : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M],
      Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ}
    (hlam : _root_.Casson.IsCassonInvariant lam)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hadm : ∀ (e : OrientedFrame (-o)) (P : PerturbationSpace e) (π : P.Element),
      IsAdmissible P.toPerturbationFamily π →
      Finite (IrreducibleCriticalClass P.toPerturbationFamily π) ∧
        Nonempty (OrientationData P.toPerturbationFamily π) ∧
        ∀ d : OrientationData P.toPerturbationFamily π,
          (∀ j, (degreePart d (j + 1)).map (differential d) ≤ degreePart d j) ∧
            differential d ∘ₗ differential d = 0)
    (hiso : ∀ (e e' : OrientedFrame (-o)) (P : PerturbationSpace e) (π : P.Element)
      (P' : PerturbationSpace e') (π' : P'.Element)
      (d : OrientationData P.toPerturbationFamily π)
      (d' : OrientationData P'.toPerturbationFamily π'),
      IsAdmissible P.toPerturbationFamily π → IsAdmissible P'.toPerturbationFamily π' →
        ∀ j : ZMod 8, Nonempty (gradedHomology d j ≃+ gradedHomology d' j))
    {g : ℕ} {U V : Set (Canon.OrientedHomologySphere.ofData M o hM).carrier}
    (mk : Canon.HeegaardMarking (Canon.OrientedHomologySphere.ofData M o hM).orientation g U V)
    (hspan : ∃ (N : ℕ) (T : Fin N → TwistCurve g) (c : Fin N → ℝ),
      (∀ (r : ℝ) y, layerWord T (r • c) y = y) ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ∀ u v, IsIrreducibleTuple u → IsIrreducibleTuple v →
          restriction mk.leftWord u = restriction mk.rightWord v → ∀ ξ,
            freeCocycle (FreeGroup.lift (restriction mk.leftWord u)) (su2Family _ ξ)
              (WittenVolume.relator FreeGroup.of g) = 0 →
            ∃ σ : Fin N → ℝ, HasDerivAt (fun t : ℝ => tupleChart (restriction mk.leftWord u)
              (layerWord T (r • c + t • σ) (restriction mk.leftWord u))) ξ 0)
    (hmodel : ∀ (N : ℕ) (T : Fin N → TwistCurve g),
      let wU := stabiliseLeft (stabiliseLeft mk.leftWord)
      let wV := stabiliseRight (stabiliseRight mk.rightWord)
      let L := layerWord fun i => (T i).stabilise.stabilise
      ∃ (e : OrientedFrame (-o)) (P : PerturbationSpace e) (K : ℝ), ∃ ρ > (0 : ℝ),
        ∀ u : Fin N → ℝ, ‖u‖ < ρ →
        (∀ x y, IsIrreducibleTuple x → IsIrreducibleTuple y →
          L u (restriction wU x) = restriction wV y →
            ∃ t, HasLocalSign (L u ∘ restriction wU) (restriction wV) x y t) →
        ∃ π : P.Element, ‖π‖ ≤ K * ‖u‖ ∧
          (∀ A ∈ criticalSet P.toPerturbationFamily π, IsIrreducible e A →
            IsNondegenerate P.toPerturbationFamily π A) ∧
          ∃ rep : IrreducibleCriticalClass P.toPerturbationFamily π →
              SUTwoTuple (Fin (g + 1 + 1)) × SUTwoTuple (Fin (g + 1 + 1)),
            (∀ a, IsIrreducibleTuple (rep a).1 ∧ IsIrreducibleTuple (rep a).2 ∧
              L u (restriction wU (rep a).1) = restriction wV (rep a).2) ∧
            (∀ x y, IsIrreducibleTuple x → IsIrreducibleTuple y →
              L u (restriction wU x) = restriction wV y →
                ∃! a, ∃ k, conjugate k x = (rep a).1 ∧ conjugate k y = (rep a).2) ∧
            ∀ a i, HasDegree a i → ∀ x y k, conjugate k x = (rep a).1 →
              conjugate k y = (rep a).2 → ∀ t,
              HasLocalSign (L u ∘ restriction wU) (restriction wV) x y t →
                (-1) ^ (i.val + 1) = (-1) ^ (g + 1 + 1) * (homologyMatrix wU wV).det.sign * t)
    (e : OrientedFrame (-o)) (P : PerturbationSpace e) (π : P.Element)
    (d : OrientationData P.toPerturbationFamily π) (hπ : IsAdmissible P.toPerturbationFamily π) :
    (∀ j : ZMod 8, Module.Finite ℤ (gradedHomology d (j + 3))) ∧
      ∑ j : ZMod 8, (-1) ^ j.val * (finrank ℤ (gradedHomology d (j + 3)) : ℤ) =
        2 * lam M o hM := by
  have : ConnectedSpace M := hM.2.2.2.2.1
  have hp := mk.isSplittingPair
  obtain ⟨Φ, n, -, hn⟩ := hp.exists_isAmbientIsotopy_hasIntersectionNumber
  obtain ⟨N, T, c, hid, hspan⟩ := hspan
  obtain ⟨e₁, P₁, K, ρ, hρ, hmodel⟩ := hmodel N T
  obtain ⟨r₀, hr₀, hsmall⟩ := exists_pos_isSmall (P := P₁.toPerturbationFamily) hM
  -- small times of the base and a generic change of them
  set ε := min ρ (r₀ / (|K| + 1)) with hεdef
  have hε : 0 < ε := lt_min hρ (div_pos hr₀ (by positivity))
  have hbase : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖r • c‖ < ε / 2 :=
    nhdsWithin_le_nhds (((continuous_id.smul continuous_const).norm.tendsto' 0 0
      (by simp)).eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨r, hr, hrspan⟩ := (hbase.and hspan).exists
  obtain ⟨δ, hδ, -, B, hB, hgen⟩ :=
    exists_smallTransverse_layerWord hp T (r • c) (hid r) hrspan
  obtain ⟨p, hp', hpB⟩ : ∃ p ∈ Metric.ball (0 : Fin N → ℝ) (min δ (ε / 2)), p ∉ B := by
    by_contra hcon
    push Not at hcon
    exact (Metric.measure_ball_pos volume (0 : Fin N → ℝ) (lt_min hδ (half_pos hε))).ne'
      (measure_mono_null hcon hB)
  rw [mem_ball_zero_iff, lt_min_iff] at hp'
  obtain ⟨R, s, hR, hall, hcount⟩ := hgen p hp'.1 hpB
  obtain ⟨R', s', hR', hall', hsum⟩ := exists_stabilised_meetings_twice T (r • c + p) hp hR hall
  have hu : ‖r • c + p‖ < ε := (norm_add_le _ _).trans_lt (by linarith [hp'.2])
  obtain ⟨π₁, hπ₁, hnd, rep, hmeet, honly, hsign⟩ := hmodel _ (hu.trans_le (min_le_left _ _))
    fun x y hx hy he => by
      obtain ⟨q, ⟨hq, k, hkx, hky⟩, -⟩ := hall' x y hx hy he
      obtain ⟨h₁, h₂, hs⟩ := hR' q hq
      refine ⟨s' q, ?_⟩
      rw [← hkx, ← hky]
      exact hs.conj
        ((isSurfaceMap_layerWord _ _ (isSurfaceMap_restriction
          hp.stabilise.stabilise.closure_range_left
          hp.stabilise.stabilise.relator_left)).isSignDefinedAt h₁)
        ((isSurfaceMap_restriction hp.stabilise.stabilise.closure_range_right
          hp.stabilise.stabilise.relator_right).isSignDefinedAt h₂) k
  have hsm : IsSmall P₁.toPerturbationFamily π₁ := hsmall π₁ <| by
    have h1 : K * ‖r • c + p‖ ≤ (|K| + 1) * ‖r • c + p‖ :=
      mul_le_mul_of_nonneg_right ((le_abs_self K).trans (by linarith)) (norm_nonneg _)
    have h2 : (|K| + 1) * ‖r • c + p‖ < r₀ := by
      rw [mul_comm, ← lt_div_iff₀ (by positivity)]
      exact hu.trans_le (min_le_right _ _)
    exact (hπ₁.trans h1).trans_lt h2
  obtain ⟨π₀, d₀, hπ₀, hfin, hcalc⟩ := exists_eulerChar_near hM P₁ (hadm e₁ P₁) hsm hnd
    hR' hall' rep hmeet honly hsign
  obtain ⟨hfin', hcalc'⟩ :=
    sum_neg_one_pow_finrank_eq_of_equiv d₀ d (hiso e₁ e P₁ π₀ P π d₀ d hπ₀ hπ) hfin
  refine ⟨hfin', hcalc'.trans (hcalc.trans ?_)⟩
  rw [hsum, ← hcount Φ n hn, two_mul_cassonInvariant_eq hlam hM mk hn, pow_succ, pow_succ]
  ring

end FarTopology.InstantonClosed

end
