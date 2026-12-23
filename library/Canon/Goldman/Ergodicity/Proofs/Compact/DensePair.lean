/-
Almost every pair in a compact connected Lie group is dense modulo the centre.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.InvariantFunctions
import Canon.Lemmas.Lie.FaithfulRepresentation
import Canon.Lemmas.Lie.GeneratingPair
import Canon.Lemmas.WittenVolume.CentreFree
import Canon.Lemmas.WittenVolume.InvariantNullSet
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Topology

/-!
# Almost every pair is dense modulo the centre

Let `G` be a compact connected group of matrices.  The quotient by the centre has semisimple Lie
algebra, whose complexification has two generators; so in every representation of the quotient
the vectors fixed by both entries of a pair are those fixed by the group, outside the zero set
of an analytic test which is not identically zero.  A closed proper subgroup fixes a vector
not fixed by the group in one of countably many representations, so almost every pair lies in no
closed proper subgroup containing the centre.

## Main results

* `Goldman.CompactErgodicity.measure_fixed_pair_eq_zero`: the common fixed vectors of a pair.
* `Goldman.CompactErgodicity.ae_pair_dense_mod_center`: almost every pair is dense.
-/

open Matrix NormedSpace Filter Topology MeasureTheory Module Set
open scoped Matrix.Norms.L2Operator Manifold ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Goldman.CompactErgodicity

open WittenVolume

variable {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
  [PreconnectedSpace Q] {n : Type*} [Fintype n] [DecidableEq n] {ι : Q →* Matrix n n ℂ}
  (hι : Continuous ι) (hinj : Function.Injective ι)

omit [IsTopologicalGroup Q] [PreconnectedSpace Q] in
include hι in
/-- A vector killed by the differential on the Lie algebra is fixed by the group. -/
theorem mulVec_eq_self_of_forall_differential [IsTopologicalGroup Q] [PreconnectedSpace Q] {d : ℕ}
    {σ : Q →* Matrix (Fin d) (Fin d) ℂ}
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (hΦ : ∀ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι), ∀ g, ι g = exp X → σ g = exp (Φ X))
    {v : Fin d → ℂ} (hv : ∀ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι), Φ X *ᵥ v = 0) (g : Q) :
    σ g *ᵥ v = v := by
  refine forall_of_forall_exp hι (P := fun g => σ g *ᵥ v = v) (by simp)
    (fun a b ha hb => by rw [map_mul, ← mulVec_mulVec, hb, ha]) (fun a X hX ha => ?_) g
  let M : Matrix (Fin d) (Fin 1) ℂ := Matrix.of fun i _ => v i
  have h : Φ X * M = M * (0 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [Matrix.mul_zero]
    ext i j
    exact congrFun (hv X hX) i
  have he := exp_mul_eq_mul_exp h
  rw [NormedSpace.exp_zero, Matrix.mul_one] at he
  funext i
  rw [hΦ X hX a ha]
  exact congrFun (congrFun he i) 0

include hι hinj in
/-- An analytic test of pairs for having no common fixed vector outside those of the group, not
vanishing on all pairs, for a group with trivial centre. -/
theorem exists_fixed_test (hZ : Subgroup.center Q = ⊥) {d : ℕ}
    {σ : Q →* Matrix (Fin d) (Fin d) ℂ} (hσ : Continuous σ) :
    ∃ f : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ → ℂ, AnalyticOnNhd ℂ f univ ∧
      (∃ a b, f (σ a, σ b) ≠ 0) ∧ ∀ a b, f (σ a, σ b) ≠ 0 →
        ∀ v, σ a *ᵥ v = v → σ b *ᵥ v = v → ∀ g, σ g *ᵥ v = v := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℂ) := .restrictScalars ℚ ℂ _
  obtain ⟨P, Q', ι', hPQ, hQP, hι', hu, hconj⟩ := exists_conj_unitary hι
  have hinj' : Function.Injective ι' := injective_of_conj hinj hQP hconj
  obtain ⟨L, hL, hK⟩ := exists_isKilling_of_forall_commute hι' hu fun z hz hc =>
    eq_zero_of_forall_commute hι' hinj' hu hZ hz hc
  obtain ⟨Φ, hΦ, hbr⟩ := exists_differential hι' hinj' hu hσ
  obtain ⟨z, hz⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℂ L
  have : (LieSubalgebra.engel ℂ z).IsCartanSubalgebra := hz
  obtain ⟨x, y, hxy⟩ := LieAlgebra.IsKilling.exists_pair_forall_mem (LieSubalgebra.engel ℂ z)
  -- the vectors fixed by the group, and a complement
  let C : Submodule ℂ (Fin d → ℂ) :=
    { carrier := {v | ∀ g, σ g *ᵥ v = v}
      add_mem' := fun ha hb g => by rw [mulVec_add, ha g, hb g]
      zero_mem' := fun g => mulVec_zero _
      smul_mem' := fun c v hv g => by rw [mulVec_smul, hv g] }
  obtain ⟨V, hV⟩ := C.exists_isCompl
  let T : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ]
      V →ₗ[ℂ] (Fin d → ℂ) × (Fin d → ℂ) :=
    LinearMap.mk₂ ℂ (fun p v => (p.1 *ᵥ (v : Fin d → ℂ), p.2 *ᵥ (v : Fin d → ℂ)))
      (fun p q v => by simp [add_mulVec])
      (fun c p v => by simp [smul_mulVec])
      (fun p v w => by simp [mulVec_add])
      (fun c p v => by simp [mulVec_smul])
  have hker : (T (Φ x.1, Φ y.1)).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    let S : Submodule ℂ L :=
      { carrier := {a | Φ a.1 *ᵥ (v : Fin d → ℂ) = 0}
        add_mem' := fun {a b} ha hb => by
          show Φ (a.1 + b.1) *ᵥ (v : Fin d → ℂ) = 0
          rw [map_add, add_mulVec, ha, hb, add_zero]
        zero_mem' := by simp
        smul_mem' := fun c a ha => by
          show Φ (c • a.1) *ᵥ (v : Fin d → ℂ) = 0
          rw [map_smul, smul_mulVec, ha, smul_zero] }
    have hS := hxy S (congrArg Prod.fst hv) (congrArg Prod.snd hv) fun a ha b hb => by
      show Φ (a.1 * b.1 - b.1 * a.1) *ᵥ (v : Fin d → ℂ) = 0
      rw [hbr a.1 (hL ▸ a.2) b.1 (hL ▸ b.2), sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
        show Φ a.1 *ᵥ (v : Fin d → ℂ) = 0 from ha, show Φ b.1 *ᵥ (v : Fin d → ℂ) = 0 from hb]
      simp
    have hvC : (v : Fin d → ℂ) ∈ C := mulVec_eq_self_of_forall_differential hι' hΦ fun X hX =>
      hS ⟨X, show X ∈ L.toSubmodule from hL ▸ Submodule.subset_span hX⟩
    exact Subtype.ext (Submodule.disjoint_def.1 hV.disjoint _ hvC v.2)
  obtain ⟨l, hl⟩ := (T (Φ x.1, Φ y.1)).exists_leftInverse_of_injective hker
  let b := Module.finBasis ℂ V
  let Λ : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ]
      Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) ℂ :=
    (LinearMap.toMatrix b b).toLinearMap.comp ((LinearMap.llcomp ℂ V _ V l).comp T)
  have hΛ : ∀ p, Λ p = LinearMap.toMatrix b b (l.comp (T p)) := fun p => rfl
  have hcont : Continuous fun p => (Λ p).det := Λ.continuous_of_finiteDimensional.matrix_det
  refine ⟨fun p => (Λ (p - (1, 1))).det, ?_, ?_, fun a b' hf v ha hb => ?_⟩
  · let e : ∀ i j, Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ →L[ℂ] ℂ := fun i j =>
      LinearMap.toContinuousLinearMap ((entryLinearMap ℂ ℂ i j).comp Λ)
    have : (fun p => (Λ (p - (1, 1))).det) = fun p =>
        ∑ s : Equiv.Perm (Fin (finrank ℂ V)), (s.sign : ℂ) * ∏ i, e (s i) i (p - (1, 1)) := by
      funext p
      rw [Matrix.det_apply]
      exact Finset.sum_congr rfl fun s _ => by rw [Units.smul_def, zsmul_eq_mul]; rfl
    rw [this]
    intro p _
    exact Finset.analyticAt_fun_sum _ fun s _ => analyticAt_const.mul
      (Finset.analyticAt_fun_prod _ fun i _ => ((e (s i) i).analyticAt _).comp
        (analyticAt_id.sub analyticAt_const))
  · -- a pair of real directions at which the test does not vanish
    obtain ⟨𝔤, h𝔤⟩ := Gauge.exists_submodule_lieAlgebra (G := MonoidHom.mrange ι')
      (isCompact_range hι').isClosed
    have hdec : ∀ w ∈ Submodule.span ℂ (Gauge.lieAlgebra (MonoidHom.mrange ι')),
        ∃ X ∈ 𝔤, ∃ Y ∈ 𝔤, w = X + Complex.I • Y := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem X hX => exact ⟨X, (h𝔤 X).2 hX, 0, zero_mem _, by simp⟩
      | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
      | add u v _ _ hu hv =>
        obtain ⟨X, hX, Y, hY, rfl⟩ := hu
        obtain ⟨X', hX', Y', hY', rfl⟩ := hv
        exact ⟨X + X', add_mem hX hX', Y + Y', add_mem hY hY', by rw [smul_add]; abel⟩
      | smul c u _ hu =>
        obtain ⟨X, hX, Y, hY, rfl⟩ := hu
        refine ⟨c.re • X - c.im • Y, sub_mem (𝔤.smul_mem _ hX) (𝔤.smul_mem _ hY),
          c.im • X + c.re • Y, add_mem (𝔤.smul_mem _ hX) (𝔤.smul_mem _ hY), ?_⟩
        ext i j
        apply Complex.ext <;> simp <;> ring
    obtain ⟨X₁, hX₁, X₂, hX₂, hxe⟩ := hdec x.1 (hL ▸ x.2)
    obtain ⟨Y₁, hY₁, Y₂, hY₂, hye⟩ := hdec y.1 (hL ▸ y.2)
    set A₀ := Λ (Φ X₁, Φ Y₁)
    set A₁ := Λ (Φ X₂, Φ Y₂)
    let R : Polynomial ℂ :=
      (A₀.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • A₁.map Polynomial.C).det
    have hR : ∀ s : ℂ, R.eval s = (A₀ + s • A₁).det := fun s => by
      show Polynomial.evalRingHom s R = _
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp
      ring
    have hRI : R.eval Complex.I ≠ 0 := by
      have he : A₀ + Complex.I • A₁ = Λ (Φ x.1, Φ y.1) := by
        rw [hxe, hye, map_add, map_add, map_smul, map_smul, ← map_smul, ← map_add]
        rfl
      rw [hR, he, hΛ, hl]
      simp
    obtain ⟨t, ht⟩ : ∃ t : ℝ, R.eval (t : ℂ) ≠ 0 := by
      have hfin := (Polynomial.finite_setOfPred_isRoot (p := R) fun h => hRI (by simp [h])).preimage
        (Complex.ofReal_injective.injOn (s := (Complex.ofReal ⁻¹' {z | R.IsRoot z})))
      exact hfin.exists_notMem
    set X := X₁ + t • X₂
    set Y := Y₁ + t • Y₂
    have hX : X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι') :=
      (h𝔤 X).1 (add_mem hX₁ (𝔤.smul_mem t hX₂))
    have hY : Y ∈ Gauge.lieAlgebra (MonoidHom.mrange ι') :=
      (h𝔤 Y).1 (add_mem hY₁ (𝔤.smul_mem t hY₂))
    have hXY : (Λ (Φ X, Φ Y)).det ≠ 0 := by
      rw [hR] at ht
      rwa [show Λ (Φ X, Φ Y) = A₀ + (t : ℂ) • A₁ by
        simp only [A₀, A₁, ← map_smul, ← map_add, Prod.smul_mk, Prod.mk_add_mk]
        simp [X, Y, map_add, Complex.coe_smul]]
    have hlim : Tendsto (fun s : ℝ =>
        (s⁻¹ • (exp (s • Φ X) - 1), s⁻¹ • (exp (s • Φ Y) - 1))) (𝓝[≠] 0) (𝓝 (Φ X, Φ Y)) :=
      Tendsto.prodMk_nhds
        (by simpa [zero_add] using (JonesRep.hasDerivAt_exp_smul_zero (Φ X)).tendsto_slope_zero)
        (by simpa [zero_add] using (JonesRep.hasDerivAt_exp_smul_zero (Φ Y)).tendsto_slope_zero)
    obtain ⟨s, hs, hs0⟩ := ((hlim.eventually (hcont.continuousAt.eventually_ne hXY)).and
      self_mem_nhdsWithin).exists
    obtain ⟨a, ha⟩ := hX s
    obtain ⟨b', hb⟩ := hY s
    have hσa : ∀ {X} (_ : X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι')) {g}, ι' g = exp (s • X) →
        σ g = exp (s • Φ X) := fun {X} hX {g} hg => by
      rw [hΦ _ ((h𝔤 _).1 (𝔤.smul_mem s ((h𝔤 _).2 hX))) g hg, LinearMap.map_smul_of_tower]
    refine ⟨a, b', ?_⟩
    show (Λ ((σ a, σ b') - (1, 1))).det ≠ 0
    have h1 : (σ a, σ b') - (1, 1) =
        (s : ℂ) • (s⁻¹ • (exp (s • Φ X) - 1), s⁻¹ • (exp (s • Φ Y) - 1)) := by
      rw [hσa hX ha, hσa hY hb, Complex.coe_smul, Prod.smul_mk, smul_smul, smul_smul,
        mul_inv_cancel₀ hs0, one_smul, one_smul, Prod.mk_sub_mk]
    rw [h1, map_smul, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hs0)) hs
  · intro g
    obtain ⟨c, w, hcw, -⟩ := Submodule.existsUnique_add_of_isCompl hV v
    have hc : ∀ g, σ g *ᵥ (c : Fin d → ℂ) = c := c.2
    have hw : T ((σ a, σ b') - (1, 1)) w = 0 := by
      subst hcw
      rw [mulVec_add, hc, add_right_inj] at ha hb
      simp [T, sub_mulVec, ha, hb]
    have hw0 : w = 0 := by
      by_contra hne
      refine hf ?_
      show (Λ _).det = 0
      rw [hΛ, LinearMap.det_toMatrix]
      exact LinearMap.det_eq_zero_iff_ker_ne_bot.2 fun hbot =>
        hne (LinearMap.ker_eq_bot'.1 hbot w (by rw [LinearMap.comp_apply, hw, map_zero]))
    rw [← hcw, hw0]
    simpa using hc g

variable [SecondCountableTopology Q] [MeasurableSpace Q] [BorelSpace Q] (μ : Measure Q)
  [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]

include hι hinj in
/-- **Almost every pair has only the common fixed vectors of the group**, in each representation
of a compact connected group with trivial centre. -/
theorem measure_fixed_pair_eq_zero (hZ : Subgroup.center Q = ⊥) {d : ℕ}
    {σ : Q →* Matrix (Fin d) (Fin d) ℂ} (hσ : Continuous σ) :
    (μ.prod μ) {p : Q × Q | ∃ v, σ p.1 *ᵥ v = v ∧ σ p.2 *ᵥ v = v ∧ ∃ g, σ g *ᵥ v ≠ v} = 0 := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℂ) := .restrictScalars ℚ ℂ _
  obtain ⟨f, hf, ⟨a₀, b₀, h₀⟩, h⟩ := exists_fixed_test hι hinj hZ hσ
  refine measure_mono_null (t := {p : Q × Q | f (σ p.1, σ p.2) = 0}) ?_ ?_
  · rintro p ⟨v, h1, h2, g, hg⟩
    by_contra hp
    exact hg (h p.1 p.2 hp v h1 h2 g)
  obtain ⟨ψ, hψ, -⟩ := exists_real_differential hι hinj hσ
  choose e he using fun (X : Gauge.lieAlgebra (MonoidHom.mrange ι)) (t : ℝ) => X.2 t
  have hσe : ∀ X t, σ (e X t) = exp (t • ψ X.1) := fun X t => by
    obtain ⟨𝔤, h𝔤⟩ := Gauge.exists_submodule_lieAlgebra (G := MonoidHom.mrange ι)
      (isCompact_range hι).isClosed
    rw [hψ _ ((h𝔤 _).1 (𝔤.smul_mem t ((h𝔤 _).2 X.2))) _ (he X t), map_smul]
  have hec : ∀ X, Continuous (e X) := fun X => by
    rw [(hι.isClosedEmbedding hinj).isEmbedding.continuous_iff,
      show ι ∘ e X = fun t : ℝ => exp (t • (X : Matrix n n ℂ)) from funext (he X)]
    exact exp_continuous.comp (continuous_id.smul continuous_const)
  have hem : ∀ X s t, e X (s + t) = e X s * e X t := fun X s t => hinj <| by
    rw [map_mul, he, he, he, add_smul,
      NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left s).smul_right t)]
  refine measure_eq_zero_of_curves (μ.prod μ) (isClosed_eq ((continuousOn_univ.1
      hf.continuousOn).comp ((hσ.comp continuous_fst).prodMk (hσ.comp continuous_snd)))
      continuous_const) ((ne_univ_iff_exists_notMem _).2 ⟨(a₀, b₀), h₀⟩)
    (range (fun X t => (e X t, (1 : Q))) ∪ range (fun X t => ((1 : Q), e X t))) ?_ ?_ ?_ ?_
  · rintro γ (⟨X, rfl⟩ | ⟨X, rfl⟩)
    exacts [(hec X).prodMk continuous_const, continuous_const.prodMk (hec X)]
  · rintro γ (⟨X, rfl⟩ | ⟨X, rfl⟩) s t <;> simp [hem]
  · rintro R h1 hmul hT ⟨a, b⟩
    rw [show (a, b) = (a, 1) * (1, b) by simp]
    refine hmul _ _ ?_ ?_
    · refine forall_of_forall_exp hι (P := fun a => R (a, 1)) h1
        (fun u v hu' hv => by simpa using hmul _ _ hu' hv) (fun u X hX hu' => ?_) a
      have : u = e ⟨X, hX⟩ 1 := hinj (by rw [hu', he, one_smul])
      exact this ▸ hT _ (Or.inl ⟨⟨X, hX⟩, rfl⟩) 1
    · refine forall_of_forall_exp hι (P := fun b => R (1, b)) h1
        (fun u v hu' hv => by simpa using hmul _ _ hu' hv) (fun u X hX hu' => ?_) b
      have : u = e ⟨X, hX⟩ 1 := hinj (by rw [hu', he, one_smul])
      exact this ▸ hT _ (Or.inr ⟨⟨X, hX⟩, rfl⟩) 1
  · rintro γ hγ ⟨c, c'⟩
    have han : AnalyticOnNhd ℝ
        (fun t : ℝ => f (σ ((c, c') * γ t).1, σ ((c, c') * γ t).2)) univ := by
      have hexp : ∀ (u : Q) X (s : ℝ), AnalyticAt ℝ (fun t : ℝ => σ (u * e X t)) s :=
          fun u X s => by
        simp only [map_mul, hσe]
        exact analyticAt_const.mul ((exp_analytic _).comp (analyticAt_id.smul analyticAt_const))
      intro s _
      rcases hγ with ⟨X, rfl⟩ | ⟨X, rfl⟩
      · exact ((hf _ trivial).restrictScalars (𝕜 := ℝ)).comp (f := fun t => (σ (c * e X t),
          σ (c' * 1))) ((hexp c X s).prod analyticAt_const)
      · exact ((hf _ trivial).restrictScalars (𝕜 := ℝ)).comp (f := fun t => (σ (c * 1),
          σ (c' * e X t))) (analyticAt_const.prod (hexp c' X s))
    rcases han.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h0 | h0
    · exact Or.inl fun t => h0 (mem_univ t)
    · refine Or.inr ?_
      have := ae_iff.1 (h0.filter_mono (ae_restrict_le_codiscreteWithin (μ := volume)
        MeasurableSet.univ))
      rw [Measure.restrict_univ] at this
      simpa using this

include hι hinj in
/-- **Almost every pair is dense, for trivial centre.** -/
theorem ae_pair_dense (hZ : Subgroup.center Q = ⊥) :
    ∀ᵐ p ∂μ.prod μ, ∀ H : Subgroup Q, IsClosed (H : Set Q) → p.1 ∈ H → p.2 ∈ H → H = ⊤ := by
  have : T2Space Q := (hι.isClosedEmbedding hinj).isEmbedding.t2Space
  obtain ⟨d, σ, hσ, hdet⟩ := exists_detecting_representations hι hinj
  have h : ∀ᵐ p ∂μ.prod μ, ∀ k v, σ k p.1 *ᵥ v = v → σ k p.2 *ᵥ v = v →
      ∀ g, σ k g *ᵥ v = v :=
    ae_all_iff.2 fun k => by
      refine ae_iff.2 (measure_mono_null (fun p hp => ?_)
        (measure_fixed_pair_eq_zero hι hinj μ hZ (hσ k)))
      simp only [Set.mem_ofPred_eq, not_forall] at hp
      obtain ⟨v, h1, h2, g, hg⟩ := hp
      exact ⟨v, h1, h2, g, hg⟩
  filter_upwards [h] with p hp H hH h1 h2
  by_contra hne
  obtain ⟨k, v, hfix, g, hg⟩ := hdet H hH hne
  exact hg (hp k v (hfix _ h1) (hfix _ h2) g)

include hι hinj in
/-- **Almost every pair is dense modulo the centre.** -/
theorem ae_pair_dense_mod_center :
    ∀ᵐ p ∂μ.prod μ, ∀ H : Subgroup Q, IsClosed (H : Set Q) → Subgroup.center Q ≤ H →
      p.1 ∈ H → p.2 ∈ H → H = ⊤ := by
  have : IsClosed (Subgroup.center Q : Set Q) := by
    have : T2Space Q := (hι.isClosedEmbedding hinj).isEmbedding.t2Space
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  let Q₁ := Q ⧸ Subgroup.center Q
  let q : Q →* Q₁ := QuotientGroup.mk' (Subgroup.center Q)
  borelize Q₁
  have hq : Continuous q := continuous_quotient_mk'
  have hqs : Function.Surjective q := QuotientGroup.mk'_surjective _
  let ν : Measure Q₁ := μ.map q
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hq.aemeasurable
  have : ν.IsMulRightInvariant := by
    refine ⟨fun y => ?_⟩
    obtain ⟨a, rfl⟩ := hqs y
    rw [Measure.map_map (measurable_mul_const _) hq.measurable]
    conv_rhs => rw [show ν = (μ.map (· * a)).map q by rw [map_mul_right_eq_self],
      Measure.map_map hq.measurable (measurable_mul_const _)]
    exact congrArg (μ.map) (funext fun z => (map_mul q z a).symm)
  obtain ⟨k, ρ, hρ, hker⟩ := exists_monoidHom_ker_eq_center hι hinj
  let σ : Q₁ →* Matrix (Fin k) (Fin k) ℂ := QuotientGroup.lift _ ρ hker.ge
  have hσ : Continuous σ := hρ.quotient_liftOn' _
  have hσinj : Function.Injective σ := (MonoidHom.ker_eq_bot_iff σ).1 <| by
    rw [QuotientGroup.ker_lift, hker, QuotientGroup.map_mk'_self]
  have : PreconnectedSpace Q₁ := ⟨hqs.range_eq ▸ isPreconnected_range hq⟩
  have : SecondCountableTopology (Matrix (Fin k) (Fin k) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin k → Fin k → ℂ))
  have : SecondCountableTopology Q₁ :=
    (hσ.isClosedEmbedding hσinj).isEmbedding.secondCountableTopology
  have hmp := (hq.measurable.measurePreserving μ).prod (hq.measurable.measurePreserving μ)
  filter_upwards [hmp.quasiMeasurePreserving.ae (ae_pair_dense hσ hσinj ν
    (center_quotient_center_eq_bot hι hinj))] with p hp H hH hle h1 h2
  have hcl : IsClosed (H.map q : Set Q₁) := (hH.isCompact.image hq).isClosed
  have htop := hp (H.map q) hcl ⟨_, h1, rfl⟩ ⟨_, h2, rfl⟩
  rw [Subgroup.eq_top_iff']
  intro g
  obtain ⟨h, hh, hhg⟩ : q g ∈ H.map q := htop ▸ Subgroup.mem_top _
  have := H.mul_mem hh (hle (QuotientGroup.eq.1 hhg))
  rwa [mul_inv_cancel_left] at this

omit hι hinj in
/-- **A compact connected Lie group has almost every pair dense modulo the centre.** -/
theorem ae_pair_dense_mod_center_lieGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [T2Space G] [PreconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant] :
    ∀ᵐ p ∂μ.prod μ, ∀ H : Subgroup G, IsClosed (H : Set G) → Subgroup.center G ≤ H →
      p.1 ∈ H → p.2 ∈ H → H = ⊤ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨m, j, hj, hjinj, -⟩ := LieGroup.exists_injective_unitary_representation E G
  have : SecondCountableTopology (Matrix (Fin m) (Fin m) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin m → Fin m → ℂ))
  have : SecondCountableTopology G :=
    (hj.isClosedEmbedding hjinj).isEmbedding.secondCountableTopology
  exact ae_pair_dense_mod_center hj hjinj μ

end Goldman.CompactErgodicity
