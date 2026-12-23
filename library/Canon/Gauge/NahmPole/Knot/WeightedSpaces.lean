/-
Doubly weighted iterated-edge Sobolev spaces along a knot in the boundary.
-/
import Canon.Gauge.NahmPole.EdgeSobolev
import Canon.Gauge.NahmPole.Knot.Condition
import Canon.Lemmas.Gauge.NahmPole.Overlap

/-!
# Weighted spaces along a knot

Let `K` be a link in the boundary of the four-manifold, `ρ` a distance to it, written `R` in the
weights, and `s = y / R`.  The space `R^μ s^ν L²` is `y^ν R^{μ-ν} L²`, and near the link the
vector fields tangent to the iterated-edge structure are spanned by the `y ∂ᵤ`.  An element is
therefore recorded, in every chart of an atlas, by `R^{ν-μ}` times the weighted edge jets with
weight `y^ν`, square integrable for `dx dy`.

## Main definitions

* `KapustinWitten.IteratedEdgeSobolev 𝒰 hρ mu nu`: the space `R^μ s^ν H¹_ie`.
* `KapustinWitten.IteratedEdgeLebesgue 𝒰 hρ mu nu`: the space `R^μ s^ν L²` in the values of the
  equations.
* `KapustinWitten.IsIteratedLinearisationOn`: an operator between these is the linearisation.
-/

open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}

/-- A distance to a link in the boundary is positive on the interior. -/
theorem IsKnotDistance.pos_of_mem_interior {k : ℕ} {K : Fin k → Set W} {ρ : W → ℝ}
    (hρ : IsKnotDistance K ρ) {x : W} (hx : x ∈ interiorOpens W) : 0 < ρ x := by
  refine (hρ.2.1 x).lt_of_ne fun h => ?_
  have hK := (hρ.2.2.1 x).1 h.symm
  obtain ⟨φ, hφ, -, -, hxφ, hs, -⟩ := hρ.2.2.2 x hK
  exact ((param_mem_interior_iff hφ (coords_mem_domain hxφ)).1
    (by rw [param_coords hxφ]; exact hx)).ne' ((hs x hxφ).1 hK).2.2

namespace Atlas

variable (𝒰 : Atlas P o)

/-- The power `R^a` read in the coordinates of a chart. -/
def radialPower (R : W → ℝ) (a : ℝ) (c : Fin 𝒰.size) (z : Coord) : ℝ :=
  R (param (𝒰.chart c) z) ^ a

/-- The two sides of the weak derivative condition on a weighted jet are integrable against every
test function. -/
def IsPairable (lam : ℝ) (j : Fin 𝒰.size → Coord → OneJet 𝔸) : Prop :=
  ∀ c, ∀ χ : Coord → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ 𝒰.region c →
    ∀ κ l, IntegrableOn (fun z => fderiv ℝ χ z (Pi.single κ 1) • (unweight lam (z 3) (j c z)).1 l)
        (𝒰.region c) ∧
      IntegrableOn (fun z => χ z • (unweight lam (z 3) (j c z)).2 κ l) (𝒰.region c)

variable {𝒰} {lam : ℝ}

/-- Square integrable jets times a power of a distance to a link pair integrably with test
functions, as the power is continuous on the interior. -/
theorem isPairable_radialPower {k : ℕ} {K : Fin k → Set W} {ρ : W → ℝ} (hρ : IsKnotDistance K ρ)
    (a : ℝ) {j : Fin 𝒰.size → Coord → OneJet 𝔸}
    (hj : ∀ c, MemLp (j c) 2 (volume.restrict (𝒰.region c))) :
    𝒰.IsPairable lam fun c z => 𝒰.radialPower ρ a c z • j c z := by
  intro c χ h1 h2 h3 κ l
  have hφ := (𝒰.isOrientedChart c).1
  have hp : ContinuousOn (𝒰.radialPower ρ a c) (𝒰.region c) :=
    (hρ.1.comp_continuousOn ((contMDiffOn_param hφ).continuousOn.mono fun z hz => hz.1.1)).rpow_const
      fun z hz => Or.inl (hρ.pos_of_mem_interior
        ((param_mem_interior_iff hφ hz.1.1).2 hz.2)).ne'
  have hmul : ∀ f : Coord → ℝ, Continuous f → tsupport f ⊆ 𝒰.region c →
      Continuous fun z => f z * 𝒰.radialPower ρ a c z := fun f hf hs =>
    continuous_iff_continuousAt.2 fun z => by
      by_cases hz : z ∈ tsupport f
      · exact hf.continuousAt.mul (hp.continuousAt ((𝒰.isOpen_region c).mem_nhds (hs hz)))
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
        simp [hy]
  have hS : 𝒰.region c ⊆ {z | 0 < z 3} := fun z hz => hz.2
  let L : OneJet 𝔸 →L[ℝ] 𝔸 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => 𝔸) l).comp
    (ContinuousLinearMap.fst ℝ (Fin 4 → 𝔸) (Fin 4 → Fin 4 → 𝔸))
  let L' : OneJet 𝔸 →L[ℝ] 𝔸 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => 𝔸) l).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → 𝔸) κ).comp
      (ContinuousLinearMap.snd ℝ (Fin 4 → 𝔸) (Fin 4 → Fin 4 → 𝔸)))
  have hfd := (h1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := Pi.single κ (1 : ℝ)))
  have hfs := (tsupport_fderiv_apply_subset ℝ (Pi.single κ 1)).trans h3
  refine ⟨(integrable_smul_of_tsupport_subset hS (hmul _ hfd hfs) (h2.fderiv_apply ℝ _).mul_right
    (tsupport_mul_subset_left.trans hfs) (L.comp_memLp' (hj c)) lam).congr ?_,
    (integrable_smul_of_tsupport_subset hS (hmul _ h1.continuous h3) h2.mul_right
      (tsupport_mul_subset_left.trans h3) ((L'.comp_memLp' (hj c)).add
        ((L.comp_memLp' (hj c)).const_smul (if κ = 3 then lam else (0 : ℝ)))) (lam - 1)).congr ?_⟩
  all_goals
    refine Filter.Eventually.of_forall fun z => ?_
    by_cases hκ : κ = 3 <;>
      simp [L, L', hκ, unweight, smul_smul, smul_add, mul_assoc, mul_left_comm, mul_comm]

theorem IsWeightedForm.add_of_isPairable {j j' : Fin 𝒰.size → Coord → OneJet 𝔸}
    (h : 𝒰.IsWeightedForm lam j) (h' : 𝒰.IsWeightedForm lam j') (i : 𝒰.IsPairable lam j)
    (i' : 𝒰.IsPairable lam j') : 𝒰.IsWeightedForm lam fun c z => j c z + j' c z := by
  refine ⟨fun c => ?_, fun c χ h1 h2 h3 κ l => ?_, fun c d => ?_⟩
  · filter_upwards [h.1 c, h'.1 c] with z hz hz'
    exact ⟨fun ν => add_mem (hz.1 ν) (hz'.1 ν), fun μ ν => add_mem (hz.2 μ ν) (hz'.2 μ ν)⟩
  · obtain ⟨p, q⟩ := i c χ h1 h2 h3 κ l
    obtain ⟨p', q'⟩ := i' c χ h1 h2 h3 κ l
    simp only [unweight_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add]
    rw [integral_add p p', integral_add q q', h.2.1 c χ h1 h2 h3 κ l, h'.2.1 c χ h1 h2 h3 κ l,
      neg_add]
  · filter_upwards [h.2.2 c d, h'.2.2 c d] with z hz hz' hd μ
    simp only [Prod.fst_add, Pi.add_apply, smul_add, hz hd μ, hz' hd μ, Atlas.carry_add,
      Finset.sum_add_distrib]

end Atlas

/-- The space underlying `KapustinWitten.IteratedEdgeSobolev`, among the families of square
integrable classes of `R^{ν-μ}` times weighted jets. -/
def iteratedEdgeSobolevSubmodule (𝒰 : Atlas P o) {k : ℕ} {K : Fin k → Set W} {ρ : W → ℝ}
    (hρ : IsKnotDistance K ρ) (mu nu : ℝ) :
    Submodule ℝ ((c : Fin 𝒰.size) →
      Lp (OneJet 𝔸 × OneJet 𝔸) 2 (volume.restrict (𝒰.region c))) where
  carrier := {F | ∃ v : Fin 𝒰.size → Coord → OneJet 𝔸 × OneJet 𝔸,
    (∀ c, F c =ᵐ[volume.restrict (𝒰.region c)] v c) ∧
      𝒰.IsWeightedForm nu (fun c z => 𝒰.radialPower ρ (mu - nu) c z • (v c z).1) ∧
      𝒰.IsWeightedForm nu fun c z => 𝒰.radialPower ρ (mu - nu) c z • (v c z).2}
  add_mem' := by
    rintro F F' ⟨v, e, h1, h2⟩ ⟨v', e', h1', h2'⟩
    have m := fun c => (Lp.memLp (F c)).ae_eq (e c)
    have m' := fun c => (Lp.memLp (F' c)).ae_eq (e' c)
    have i := fun (L : OneJet 𝔸 × OneJet 𝔸 →L[ℝ] OneJet 𝔸) (w : Fin 𝒰.size → Coord → _)
        (hw : ∀ c, MemLp (w c) 2 (volume.restrict (𝒰.region c))) =>
      Atlas.isPairable_radialPower (lam := nu) hρ (mu - nu) fun c => L.comp_memLp' (hw c)
    refine ⟨fun c z => v c z + v' c z,
      fun c => (Lp.coeFn_add _ _).trans ((e c).add (e' c)), ?_, ?_⟩
    · simp only [Prod.fst_add, smul_add]
      exact h1.add_of_isPairable h1' (i (.fst ℝ _ _) v m) (i (.fst ℝ _ _) v' m')
    · simp only [Prod.snd_add, smul_add]
      exact h2.add_of_isPairable h2' (i (.snd ℝ _ _) v m) (i (.snd ℝ _ _) v' m')
  zero_mem' := ⟨fun _ _ => 0, fun _ => Lp.coeFn_zero _ _ _,
    by simpa using Atlas.IsWeightedForm.zero, by simpa using Atlas.IsWeightedForm.zero⟩
  smul_mem' r F := by
    rintro ⟨v, e, h1, h2⟩
    refine ⟨fun c z => r • v c z, fun c => (Lp.coeFn_smul r _).trans ((e c).const_smul r), ?_, ?_⟩
    · simp only [Prod.smul_fst, smul_comm _ r]
      exact h1.smul r
    · simp only [Prod.smul_snd, smul_comm _ r]
      exact h2.smul r

/-- The space underlying `KapustinWitten.IteratedEdgeLebesgue`, among the families of square
integrable classes of `R^{ν-μ}` times weighted values. -/
def iteratedEdgeLebesgueSubmodule (𝒰 : Atlas P o) (ρ : W → ℝ) (mu nu : ℝ) :
    Submodule ℝ ((c : Fin 𝒰.size) → Lp (Target 𝔸) 2 (volume.restrict (𝒰.region c))) where
  carrier := {F | ∃ v : Fin 𝒰.size → Coord → Target 𝔸,
    (∀ c, F c =ᵐ[volume.restrict (𝒰.region c)] v c) ∧
      𝒰.IsWeightedValue nu fun c z => 𝒰.radialPower ρ (mu - nu) c z • v c z}
  add_mem' := by
    rintro F F' ⟨v, e, h⟩ ⟨v', e', h'⟩
    refine ⟨fun c z => v c z + v' c z, fun c => (Lp.coeFn_add _ _).trans ((e c).add (e' c)),
      fun c => ?_, fun c d => ?_⟩
    · filter_upwards [h.1 c, h'.1 c] with z hz hz'
      simp only [smul_add]
      exact (equationValues G).add_mem hz hz'
    · filter_upwards [h.2 c d, h'.2 c d] with z hz hz' hd
      obtain ⟨a, b, b'⟩ := hz hd
      obtain ⟨a', c1, c2⟩ := hz' hd
      refine ⟨fun μ ν => ?_, ?_, ?_⟩
      · simp only [smul_add, Prod.fst_add, Pi.add_apply, a μ ν, a' μ ν, Atlas.carry_add,
          Finset.sum_add_distrib]
      · simp only [smul_add, Prod.fst_add, Prod.snd_add, b, c1, Atlas.carry_add]
      · simp only [smul_add, Prod.snd_add, b', c2, Atlas.carry_add]
  zero_mem' := ⟨fun _ _ => 0, fun _ => Lp.coeFn_zero _ _ _,
    fun c => Filter.Eventually.of_forall fun z => by
      simp only [smul_zero]
      exact (equationValues G).zero_mem,
    fun c d => Filter.Eventually.of_forall fun z _ => by simp [Atlas.carry_zero]⟩
  smul_mem' r F := by
    rintro ⟨v, e, h⟩
    refine ⟨fun c z => r • v c z, fun c => (Lp.coeFn_smul r _).trans ((e c).const_smul r),
      fun c => ?_, fun c d => ?_⟩
    · filter_upwards [h.1 c] with z hz
      rw [smul_comm]
      exact (equationValues G).smul_mem r hz
    · filter_upwards [h.2 c d] with z hz hd
      obtain ⟨a, b, b'⟩ := hz hd
      simp only [smul_comm _ r, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Atlas.carry_smul]
      refine ⟨fun μ ν => ?_, ?_, ?_⟩
      · simpa only [Finset.smul_sum, smul_comm _ r, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          Atlas.carry_smul] using congrArg (r • ·) (a μ ν)
      · simpa only [smul_comm _ r, Prod.smul_fst, Prod.smul_snd, Atlas.carry_smul] using
          congrArg (r • ·) b
      · simpa only [smul_comm _ r, Prod.smul_snd, Atlas.carry_smul] using congrArg (r • ·) b'

variable {k : ℕ} {K : Fin k → Set W} {ρ : W → ℝ}

/-- The **doubly weighted iterated-edge Sobolev space** `R^μ s^ν H¹_ie` of pairs `(a, ϕ)` of
adjoint one-forms along a link `K` in the boundary, for a distance `R = ρ` to the link and
`s = y / R`: in each chart of the atlas `R^{ν-μ}` times `y^{-ν} (a, ϕ)` and times its derivatives
along `y ∂ᵤ` are square integrable for `dx dy`, with values in the Lie algebra, related on
overlaps, and with the derivatives those of the fields in the weak sense.

See more: standard textbooks
Convention: `R^μ s^ν = y^ν R^{μ-ν}`; `R` any distance to the link up to bounded factors (same space); weak derivatives pair integrably, `R > 0` being continuous inside; the weight is outside derivatives, a bounded change as `y|dR|/R` is bounded; near the link edge fields are spanned by `y ∂ᵤ`. -/
def IteratedEdgeSobolev [CompleteSpace 𝔸] (𝒰 : Atlas P o) (hρ : IsKnotDistance K ρ)
    (mu nu : ℝ) : Type _ :=
  iteratedEdgeSobolevSubmodule 𝒰 hρ mu nu

variable {𝒰 : Atlas P o} {hρ : IsKnotDistance K ρ} {mu nu : ℝ}

set_option backward.inferInstanceAs.wrap false in
instance [CompleteSpace 𝔸] : NormedAddCommGroup (IteratedEdgeSobolev 𝒰 hρ mu nu) :=
  inferInstanceAs (NormedAddCommGroup (iteratedEdgeSobolevSubmodule 𝒰 hρ mu nu))

set_option backward.inferInstanceAs.wrap false in
instance [CompleteSpace 𝔸] : NormedSpace ℝ (IteratedEdgeSobolev 𝒰 hρ mu nu) :=
  inferInstanceAs (NormedSpace ℝ (iteratedEdgeSobolevSubmodule 𝒰 hρ mu nu))

/-- The **doubly weighted space** `R^μ s^ν L²` in the values of the linearised equations along a
link `K` in the boundary, for a distance `R = ρ` to the link and `s = y / R`: in each chart of the
atlas `R^{ν-μ}` times `y^{-ν}` times the two-form and two scalars is square integrable for
`dx dy`.

See more: standard textbooks
Convention: as for the Sobolev space, `R^μ s^ν = y^ν R^{μ-ν}`, and `R` is a distance to the link up to bounded factors, so positive on the interior; four-forms are given by their multiples of the volume form. -/
def IteratedEdgeLebesgue (𝒰 : Atlas P o) (_hρ : IsKnotDistance K ρ) (mu nu : ℝ) : Type _ :=
  iteratedEdgeLebesgueSubmodule 𝒰 ρ mu nu

set_option backward.inferInstanceAs.wrap false in
instance : NormedAddCommGroup (IteratedEdgeLebesgue 𝒰 hρ mu nu) :=
  inferInstanceAs (NormedAddCommGroup (iteratedEdgeLebesgueSubmodule 𝒰 ρ mu nu))

set_option backward.inferInstanceAs.wrap false in
instance : NormedSpace ℝ (IteratedEdgeLebesgue 𝒰 hρ mu nu) :=
  inferInstanceAs (NormedSpace ℝ (iteratedEdgeLebesgueSubmodule 𝒰 ρ mu nu))

/-- The edge jets `y^{-ν} (a, ϕ)` of an element in the chart `c`. -/
def IteratedEdgeSobolev.rep [CompleteSpace 𝔸] (f : IteratedEdgeSobolev 𝒰 hρ mu nu)
    (c : Fin 𝒰.size) (z : Coord) : OneJet 𝔸 × OneJet 𝔸 :=
  𝒰.radialPower ρ (mu - nu) c z • f.1 c z

/-- The values times `y^{-ν}` of an element in the chart `c`. -/
def IteratedEdgeLebesgue.rep (f : IteratedEdgeLebesgue 𝒰 hρ mu nu) (c : Fin 𝒰.size) (z : Coord) :
    Target 𝔸 :=
  𝒰.radialPower ρ (mu - nu) c z • f.1 c z

/-- The bounded operator `T : R^μ s^ν H¹_ie → R^{μ-1} s^{ν-1} L²` is the **linearisation of the
Kapustin–Witten equations at `(A, Φ)` between doubly weighted spaces** along a link: in every
chart of the atlas its value at `(a, ϕ)` is almost everywhere `KapustinWitten.linearization` of the jets of `(a, ϕ)`.

See more: standard textbooks
Convention: both weights drop by one, as the operator has terms `∂ᵤ` and `1/y`; both sides are read as `y^{-ν} (a, ϕ)` and `y^{1-ν}` times the value. -/
def IsIteratedLinearisationOn [CompleteSpace 𝔸]
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (F : Fields P)
    (T : IteratedEdgeSobolev 𝒰 hρ mu nu →L[ℝ] IteratedEdgeLebesgue 𝒰 hρ (mu - 1) (nu - 1)) : Prop :=
  ∀ f, ∀ c, ∀ᵐ z ∂volume.restrict (𝒰.region c),
    (T f).rep c z = z 3 ^ (1 - nu) •
      linearization g F (𝒰.chart c) (𝒰.triv c) z
        (unweight nu (z 3) (f.rep c z).1, unweight nu (z 3) (f.rep c z).2)

end KapustinWitten

end
