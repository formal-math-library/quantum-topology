/-
The pairing of the difference of two domains of one index.
-/
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.StronglyAdmissible
import Canon.Lemmas.FloerAnalysis.IND.PeriodicMeasures
import Canon.Lemmas.FloerAnalysis.SpinClass.BallIndependence
import Canon.Lemmas.FloerAnalysis.SpinClass.GeneratorClass
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.Proofs.PositiveFrame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.TuplePairing
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.FloerAnalysis.HS.SideDomains

/-!
# The index pairing

A periodic domain pairs with the first Chern class of a generator to its Euler measure plus twice
its point measure at the generator.  For two classes with the same ends and the same index the
index formula then says that the difference of the domains, made zero at the basepoint by adding
the difference `m` of the multiplicities there, pairs to `2 m`.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Lemma 4.14 and Proposition 7.5.

## Main results

* `FloerAnalysis.eulerMeasure_sub`: the Euler measure is additive on domains.
* `FloerAnalysis.AnalyticBridge.hasIndexPairing`: the pairing.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FloerAnalysis

/-- The point measure of a difference. -/
theorem pointMeasure_sub {S : Type*} [TopologicalSpace S] {d : ℕ} (a b : Fin d → Set S)
    (f f' : S → ℤ) (x : SymmetricProductSpace S d) :
    pointMeasure a b (f - f') x = pointMeasure a b f x - pointMeasure a b f' x := by
  have h := pointMeasure_add a b (f - f') f' x
  rw [sub_add_cancel] at h
  linarith

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {a b : Fin d → Circle → S}

/-- The Euler measure of a difference of functions that are constant on the regions. -/
theorem eulerMeasure_sub (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hsb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ)) {f f' : S → ℤ}
    (hf : ∀ R ∈ regions (range ∘ a) (range ∘ b), ∀ s ∈ R, f s = regionValue f R)
    (hf' : ∀ R ∈ regions (range ∘ a) (range ∘ b), ∀ s ∈ R, f' s = regionValue f' R) :
    eulerMeasure (range ∘ a) (range ∘ b) (f - f') =
      eulerMeasure (range ∘ a) (range ∘ b) f - eulerMeasure (range ∘ a) (range ∘ b) f' := by
  classical
  obtain ⟨σ, Z, sgn, ψ, -, hzero, -, hσa, -, hσb, -, hsum⟩ :=
    RegionIndex.exists_quarticSection ha hb hab hsa hsb
  have hZ := IND.zeros_subset_offCurves ha hb hzero hσa hσb
  have hd : ∀ R ∈ regions (range ∘ a) (range ∘ b), ∀ s ∈ R,
      (f - f') s = regionValue (f - f') R := fun R hR s hs => by
    have hne : R.Nonempty := ⟨s, hs⟩
    rw [regionValue, dif_pos hne, Pi.sub_apply, Pi.sub_apply, hf R hR s hs, hf' R hR s hs,
      hf R hR _ hne.some_mem, hf' R hR _ hne.some_mem]
  have e := IND.sum_mul_eq_four_mul_eulerMeasure hd hZ hsum
  have e1 := IND.sum_mul_eq_four_mul_eulerMeasure hf hZ hsum
  have e2 := IND.sum_mul_eq_four_mul_eulerMeasure hf' hZ hsum
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Int.cast_sub] at e
  linarith

/-- For two classes with the same ends and the same index, the difference `P` of the domains
raised by `n` has Euler measure plus the two point measures equal to `n` times
`χ + 2 d`. -/
theorem eulerMeasure_add_pointMeasures_eq [ConnectedSpace S] (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b)
    (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hsb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ))
    {x y : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {φ φ' : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y} {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ b) φ μ)
    (hμ' : IsMaslovIndex (range ∘ a) (range ∘ b) φ' μ) {f f' : S → ℤ}
    (hf : IsDomain (range ∘ a) (range ∘ b) φ f) (hf' : IsDomain (range ∘ a) (range ∘ b) φ' f')
    (n : ℤ) :
    eulerMeasure (range ∘ a) (range ∘ b) (fun p => f p - f' p + n) +
        pointMeasure (range ∘ a) (range ∘ b) (fun p => f p - f' p + n) x +
        pointMeasure (range ∘ a) (range ∘ b) (fun p => f p - f' p + n) y =
      n * (AlgebraicTopology.eulerCharacteristic S + 2 * d) := by
  obtain ⟨σ, Z, sgn, ψ, hσ, hzero, hsgn, hσa, hψ, hσb, hψX, hsum⟩ :=
    RegionIndex.exists_quarticSection ha hb hab hsa hsb
  have hψ' : ∀ k, Continuous fun t => ψ (b k t) := fun k => hψ.comp (hb.continuous k)
  have e := IND.index_formula_of_section ha hb hab hσ hzero hsgn hσa hψ' hσb hψX hsum hx hy hμ hf
  have e' := IND.index_formula_of_section ha hb hab hσ hzero hsgn hσa hψ' hσb hψX hsum hx hy hμ'
    hf'
  have hreg : ∀ {χ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y} {g : S → ℤ},
      IsDomain (range ∘ a) (range ∘ b) χ g → ∀ R ∈ regions (range ∘ a) (range ∘ b), ∀ s ∈ R,
        g s = regionValue g R := fun hg R hR s hs =>
    hg.eqOn_region ha.isClosed_range hb.isClosed_range hR hs
  have hd : ∀ R ∈ regions (range ∘ a) (range ∘ b), ∀ s ∈ R,
      (f - f') s = regionValue (f - f') R := fun R hR s hs => by
    have hne : R.Nonempty := ⟨s, hs⟩
    rw [regionValue, dif_pos hne, Pi.sub_apply, Pi.sub_apply, hreg hf R hR s hs,
      hreg hf' R hR s hs, hreg hf R hR _ hne.some_mem, hreg hf' R hR _ hne.some_mem]
  let C : Cells.CurvePair S d := ⟨fun c => if c then b else a, fun c => by cases c <;> assumption,
    hab⟩
  have hcross : ∀ z : SymmetricProductSpace S d, z ∈ torus (range ∘ a) ∩ torus (range ∘ b) →
      ∀ p ∈ SymmetricProductSpace.points z, IsCrossing (range ∘ a) (range ∘ b) p :=
    fun z hz p hp => (Cells.CurvePair.isCrossing_iff C).2
      (Cells.CurvePair.mem_crossings_of_mem_points (P := C) hz hp)
  rw [show (fun p => f p - f' p + n) = fun p => (f - f') p + n from rfl,
    eulerMeasure_add_const ha hb hab hsa hsb hd, eulerMeasure_sub ha hb hab hsa hsb (hreg hf)
      (hreg hf'), pointMeasure_add_const (f - f') n (hcross x hx),
    pointMeasure_add_const (f - f') n (hcross y hy), pointMeasure_sub, pointMeasure_sub]
  linear_combination e' - e

end Surface

namespace AnalyticBridge

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The index pairing.**  For two classes of one index between generators of the class `s` the
difference of the domains, zero at the basepoint, pairs to twice the difference of the
multiplicities there. -/
theorem hasIndexPairing (D : AnalyticDiagram o) {s : Manifold.VectorFieldClass (𝓡 3) M}
    {G : Set D.Generator} (hG : G ⊆ D.spinGenerators s) : HasIndexPairing D s G := by
  intro x hx y hy φ φ' f f' μ hμ hμ' hf hf'
  have hD := D.isDiagram.isPointed
  have hsp := hD.isHeegaardSplitting
  have : ConnectedSpace M := hsp.connectedSpace
  obtain ⟨e, he, ho⟩ := FurtherProofs.DInvariant.FloerAnalysis.SpinPairing.exists_positive_frame o
  obtain ⟨ha, hb, hab⟩ :=
    DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower) (b := D.upper)
      fun _ _ => ⟨rfl, rfl⟩
  have hι := D.isDiagram.complexStructure
  let j : D.Surface ≃ₜ ↥(D.lowerBody ∩ D.upperBody) :=
    hι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hι.range_eq)
  obtain ⟨eS⟩ := hsp.nonempty_homeomorph_inter_standard
  have hS : Surface.IsOfType D.Surface D.genus 0 0 :=
    Surface.isOfType_of_homeomorph_standard (j.trans eS)
  have : ConnectedSpace D.Surface := hS.connectedSpace
  have : CompactSpace D.Surface := hS.compactSpace
  have hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => D.lower i (Circle.exp θ) := fun i =>
    (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp hι.isEmbedding
      hι.contMDiff hι.injective_mfderiv (fun _ => rfl) (D.isDiagram.lower_isSmoothEmbedding i)).1
  have hsb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => D.upper i (Circle.exp θ) := fun i =>
    (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp hι.isEmbedding
      hι.contMDiff hι.injective_mfderiv (fun _ => rfl) (D.isDiagram.upper_isSmoothEmbedding i)).1
  set m := f' D.basepoint - f D.basepoint
  set P : D.Surface → ℤ := fun p => f p - f' p + m
  have hP : Manifold3.IsPeriodicDomain univ (⋃ k, range (D.lower k)) (⋃ k, range (D.upper k))
      {D.basepoint} P := by
    obtain ⟨h₁, h₂, h₃⟩ := IsDomain.isPeriodicDomain_sub ha.isClosed_range hb.isClosed_range hf' hf
      (B := ∅) (by simp)
    refine ⟨fun p hp q hq => ?_, fun q hq => ?_, fun p hp c hc q hq => ?_⟩
    · have := h₁ p hp q hq
      simp only [Pi.sub_apply] at this
      change f q - f' q + m = f p - f' p + m
      rw [this]
    · rw [mem_singleton_iff] at hq
      simp only [P, m, hq]
      ring
    · have h' := h₃ p hp c hc q hq
      rw [Manifold3.sum_neg_one_pow_mul_quarter fun k => (f - f') (q k)] at h'
      simp only [Pi.sub_apply] at h'
      rw [Manifold3.sum_neg_one_pow_mul_quarter fun k => P (q k)]
      simp only [P]
      linarith
  -- the pairing of `P` read at a generator
  have key : ∀ u ∈ G, ∃ K : ℤ, HasChernPairing o D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (extend D.inclusion P 0) s K ∧ (K : ℚ) = eulerMeasure (range ∘ D.lower) (range ∘ D.upper) P +
        2 * pointMeasure (range ∘ D.lower) (range ∘ D.upper) P u.1 := by
    intro u hu
    obtain ⟨p, hpu, hp⟩ := hG hu
    obtain ⟨⟨a, ha', hau⟩, b, hb', hbu⟩ := u.2
    obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff a p).1 (hau.trans hpu.symm)
    obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff b a).1 (hbu.trans hau.symm)
    have ha'' : a = p ∘ π.symm := funext fun k => by simp [hπ]
    have hp' : IsGeneratorSpinClass D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) (D.inclusion ∘ a) s := by
      rw [ha'']
      exact SpinClass.isGeneratorSpinClass_comp_perm π.symm hp
    obtain ⟨w, hw, v, hv, hball, hvs⟩ := SpinBalls.isGeneratorSpinClass_iff.1 hp'
    obtain ⟨K, hK, hKe⟩ :=
      FurtherProofs.DInvariant.FloerAnalysis.SpinPairing.exists_hasChernPairing_tuple
        (n := D.genus) hD he ho
      hι.contMDiff hι.isEmbedding hι.injective_mfderiv hι.range_eq ha hb hab hsa hsb hw τ ha'
      (fun k => by simpa [hτ] using hb' (τ k)) hv hball hP
    refine ⟨K, hvs ▸ hK, ?_⟩
    rw [hKe, ← hau, IND.pointMeasure_mk]
  obtain ⟨K, hK, hKx⟩ := key x hx
  obtain ⟨L, hL, hLy⟩ := key y hy
  have hKL := SpinAdmissible.hasChernPairing_unique hD hK hL
  have hsum := eulerMeasure_add_pointMeasures_eq ha hb hab hsa hsb x.2 y.2 hμ hμ' hf hf' m
  rw [hS.eulerCharacteristic_eq_of_punctured] at hsum
  have h2 : (K : ℚ) = ((2 * m : ℤ) : ℚ) := by
    subst hKL
    push_cast at hsum ⊢
    simp only [P] at hKx hLy
    linear_combination (hKx + hLy) / 2 + hsum
  rwa [Int.cast_inj.1 h2] at hK

end AnalyticBridge

end FloerAnalysis

end
