/-
Tests for the count of instantons over a family of translated metrics.
-/
import Canon.InstantonFloer.Cobordism.Sanity
import Canon.InstantonFloer.CobordismMap.Sanity
import Canon.InstantonFloer.CobordismSign.Sanity
import Canon.InstantonFloer.FamilyCount
import Canon.InstantonFloer.Natural.Sanity
import Canon.Lemmas.InstantonFloer.ClosedBalls
import Canon.Lemmas.InstantonFloer.ClosedCaps
import Canon.Lemmas.InstantonFloer.ConstantDimension
import Canon.Lemmas.InstantonFloer.SobolevSections.NonemptyOrientations
import Canon.Lemmas.InstantonFloer.SphereCaps
import Canon.Lemmas.FurtherProofs.SingularCobordism.MetricSurface
import Canon.Lemmas.FurtherProofs.SingularCobordism.TranslatedEquation
import Canon.Lemmas.FurtherProofs.SingularCube.FamilyBetween
import Canon.Lemmas.FurtherProofs.SingularCube.TimeCritical
import Canon.Lemmas.FurtherNotions.JoinedSigns.TamePaths
import Canon.Lemmas.GaugeAnalysis.FramingIndex
import Canon.Lemmas.InstantonFloer.CobordismEnds
import Canon.Lemmas.InstantonFloer.CobordismIndex
import Canon.Lemmas.InstantonFloer.CylinderFamily
import Canon.Lemmas.InstantonFloer.GaugeClass
import Canon.Lemmas.InstantonFloer.HopfModel.Exists
import Canon.Lemmas.InstantonFloer.ProductCobordism
import Canon.Lemmas.FurtherNotions.HopfInstanton.BaseSigns
import Canon.Lemmas.FurtherNotions.HopfInstanton.HopfData
import Canon.Lemmas.FurtherNotions.ProductSolutions.Linearised
import Canon.Lemmas.FurtherNotions.SingularFamilies.ConstantSign
import Canon.Lemmas.FurtherProofs.SingularCobordism.GenericEnds
import Canon.Lemmas.FurtherProofs.SingularDetection.Unknot
import Canon.Lemmas.FurtherProofs.SingularForms.KeptCriticalPoints
import Canon.Lemmas.FurtherProofs.SingularSigns.BaseFramings
import Canon.Lemmas.FurtherProofs.SingularSigns.FamilyMap
import Canon.Lemmas.FurtherProofs.SingularSigns.IndexZero
import Canon.Lemmas.FurtherProofs.SingularSigns.ProductMap
import Canon.Lemmas.FurtherProofs.SingularSigns.StaticSolutions
import Canon.Lemmas.InstantonFloer.OrthogonalStructure
import Canon.Lemmas.InstantonFloer.PieceBumps
import Canon.Lemmas.InstantonFloer.SolutionSurface
import Canon.Lemmas.Knot.SphereRotation
import Canon.Lemmas.Manifold.CurveCrossings
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Canon.Lemmas.GaugeAnalysis.HopfHessian.Metric
import Canon.Lemmas.GaugeAnalysis.InstantonChain.Sections
import Canon.Lemmas.InstantonFloer.SplitLink.Perturbation
import Canon.Lemmas.InstantonFloer.SplitLink.ScaledData
import Canon.Lemmas.FurtherProofs.SingularSigns.OnePiece
import Canon.Lemmas.FurtherProofs.SingularCube.Anticommute
import Canon.Lemmas.FurtherProofs.SingularSigns.ChainMap
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.CubeResolution
import Canon.Lemmas.FurtherNotions.HopfInstanton.UnperturbedData

/-!
# Tests for the moduli spaces over families of translated metrics

* Cobordisms with singular bundle data: with the ends `t ≤ 0` and `1 ≤ t` they are those of
  `SingularInstanton.CobordismData`.  A saddle from one circle to two beside the Hopf link is an
  example; the trivial connection and the round metric fail along the Hopf link.
* The parameters: their number and their orientation.
* Translating the pieces: connections are pushed forward, metrics are pulled back, and the
  derivative in a parameter comes from the region between the balls.
* Families of cobordisms: cylinders, metrics with two bumps that are translated, single cobordisms
  and the families between two vertices of a cube of resolutions; a metric that changes in time and
  is not translated gives none, nor does one that only moves as a whole.  Every vector of
  translations is normalised after exactly one simultaneous translation.
* Solutions: for one piece they are those on the cobordism, and so are the moduli spaces, which
  belong to the gauge classes of the critical points.  Critical points are solutions over the
  cylinder.
* Regular and isolated points: at a regular solution the dimension is at least the number of the
  parameters without effect, and a point is isolated when the derivatives along `Ğ` complete the
  linearised operator to a bijection.  The flat connection of the Hopf link is regular for any
  number of pieces that move without effect, and isolated for one piece only.
* Good perturbations: regular data on a cobordism are good for one piece; for functions `χ i` that
  are not smooth no perturbation is good.
* I-orientations of almost complex structures: for one piece they are those of the cobordism.
* Signs: they are unique units, change with the orientations, and are those of the cobordism for one
  piece.  The flat connection of the Hopf link carries each of its orientations to itself.  The three
  kinds of ends of a moduli space of dimension one have the signs of the source's Lemma 6.5.
* The count: it is the sum over the isolated points with their signs, and zero without such points.
  For one piece it is the chain map of the cobordism, and for the Hopf link it induces the identity
  of an infinite cyclic group or its negative.
-/

noncomputable section

namespace SingularInstanton

namespace FamilyCountSanity

open scoped Quaternion ContDiff Topology Manifold
open TranslationFamily CobordismSanity HomologySanity Filter MeasureTheory
open Supplements.CobordismGauge Supplements.InstantonFamilies
open FurtherProofs.SingularCube (movedTime_of_mem movedTime_of_notMem not_isTimeCritical_of_line)

/-- The links with an arc in the 3-sphere. -/
abbrev SphereLink (n : ℕ) := ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n

section Cylinder

variable {n : ℕ} {Γ : SphereLink n} {M : Form}

/-- The cylinder over a link with an arc, for every translation. -/
abbrev cylinderSurface (Γ : SphereLink n) (N : ℕ) : (Fin N → ℝ) → Set (ℝ × ℍ[ℝ]) := fun _ =>
  {p | ∃ i θ, p.2 = toQuaternion (Γ.link i θ)}

/-- The slices of its complement, for every translation. -/
abbrev cylinderSlices (Γ : SphereLink n) (N : ℕ) : (Fin N → ℝ) → ℝ → Set ℍ[ℝ] := fun _ _ =>
  Γ.complement

/-- The product metric over the cylinder, for every translation. -/
abbrev cylinderGram (a : AuxData Γ M) (N : ℕ) : (Fin N → ℝ) → Gram4 := fun _ _ x =>
  productGram (a.metric x)

/-- The perturbation term over the cylinder, for every translation. -/
abbrev cylinderTerm (a : AuxData Γ M) (N : ℕ) : (Fin N → ℝ) → ℝ → Form → Form := fun _ _ B =>
  starTwo a.metric (variation Γ.complement a.perturbation B)

end Cylinder

/-! ### Cobordisms with singular bundle data -/

/-- Near every unit quaternion there are others that do not lie on the arc. -/
theorem frequently_notMem_arc {n : ℕ}
    (Γ : SphereLink n) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    ∃ᶠ y in 𝓝 x, ∀ r, ‖y‖⁻¹ • y ≠ toQuaternion (Γ.arcCoe r) := by
  let f : ℝ × ℝ → ℍ[ℝ] := fun p => p.1 • toQuaternion (Γ.arcCoe p.2)
  have hf : ContDiff ℝ 1 f := by
    have h1 : ContDiff ℝ 1 fun r => toQuaternion (Γ.arcCoe r) := by
      simp only [toQuaternion_eq_symm]
      exact Quaternion.linearIsometryEquivTuple.symm.contDiff.comp
        (Γ.contDiff_arcCoe.of_le (by simp))
    exact contDiff_fst.smul (h1.comp contDiff_snd)
  have hd : Dense (Set.range f)ᶜ := hf.dense_compl_range_of_finrank_lt_finrank (by
    rw [Module.finrank_prod, Module.finrank_self, Quaternion.finrank_eq_four]
    norm_num)
  have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (hx.trans_ne one_ne_zero)
  refine ((mem_closure_iff_frequently.1 (hd x)).and_eventually (isOpen_ne.mem_nhds hx0)).mono
    fun y hy r h => hy.1 ⟨(‖y‖, r), ?_⟩
  simp only [f, ← h]
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy.2), one_smul]

/-- Off its surface an orbifold metric is continuous. -/
theorem continuousAt_metric {S : Set (ℝ × ℍ[ℝ])} {G : Gram4} (hS : IsClosed S)
    (h : IsOrbifoldMetricAlong S G) {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hxS : (t, x) ∉ S)
    (μ ν : Fin 4) : ContinuousAt (fun y : ℍ[ℝ] => G t (‖y‖⁻¹ • y) μ ν) x := by
  have h1 := FurtherProofs.SingularCobordism.eventually_mem_sliceComplement hS isClosed_empty
    (show x ∈ sliceComplement S ∅ t from ⟨hx, hxS, Set.notMem_empty _⟩)
  exact ((h.isSmoothOver (P := ∅) μ ν).contDiffAt h1).continuousAt.comp
    (f := fun y : ℍ[ℝ] => (t, y)) (continuousAt_const.prodMk continuousAt_id)

section Data

variable {n₁ n₀ : ℕ} {Γ₁ : SphereLink n₁} {Γ₀ : SphereLink n₀} {S : Set (ℝ × ℍ[ℝ])} {M₁ M₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀}

/-- A metric that is a product off the link and the arc is one on the arc too. -/
theorem metric_eq_productGram {G : Gram4} (hS : IsClosed S) (h : IsOrbifoldMetricAlong S G) {t : ℝ}
    (hs : Prod.mk t ⁻¹' S = {x | ∃ i θ, x = toQuaternion (Γ₁.link i θ)})
    (hG : ∀ x ∈ Γ₁.complement, G t x = productGram (a₁.metric x)) {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (hx' : ∀ i θ, x ≠ toQuaternion (Γ₁.link i θ)) : G t x = productGram (a₁.metric x) := by
  obtain ⟨ζ, hζ, -⟩ := id a₁.isAdmissible.2.2.1
  have h1 : (t, x) ∉ S := fun hm => by
    obtain ⟨i, θ, e⟩ := (Set.ext_iff.1 hs x).1 hm
    exact hx' i θ e
  have h2 : (t, x) ∉ Γ₁.linkCylinder := fun ⟨i, θ, e⟩ => hx' i θ e
  have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (hx.trans_ne one_ne_zero)
  have hr : ContinuousAt (fun y : ℍ[ℝ] => (t, ‖y‖⁻¹ • y)) x :=
    continuousAt_const.prodMk ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 hx0)).smul
      continuousAt_id)
  have hn : ∀ᶠ y in 𝓝 x, (t, ‖y‖⁻¹ • y) ∉ S :=
    hr.preimage_mem_nhds (hS.isOpen_compl.mem_nhds (by simpa [hx] using h1))
  ext μ ν
  by_contra hne
  have hc := (continuousAt_metric hS h hx h1 μ ν).sub
    (continuousAt_metric (ArcLink.isSurface_linkCylinder hζ).isClosed a₁.isAdmissible.2.2.1.cylinder
      hx h2 μ ν)
  have hn' := hc.eventually_ne (y := 0) (by simpa [hx, sub_eq_zero] using hne)
  obtain ⟨y, hy, hy', hy0, hy1⟩ := ((frequently_notMem_arc Γ₁ hx).and_eventually
    (hn'.and ((eventually_ne_nhds hx0).and hn))).exists
  refine hy' (sub_eq_zero.2 (congrFun (congrFun (hG (‖y‖⁻¹ • y) ⟨?_, ?_⟩) μ) ν))
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy0)]
  rintro (⟨i, θ, e⟩ | ⟨r, -, e⟩)
  · exact hy1 ((Set.ext_iff.1 hs _).2 ⟨i, θ, e⟩)
  · exact hy r e

/-- The slices of the complement of the surface and the sheet on an end. -/
theorem slice_eq {n : ℕ} {Γ : SphereLink n} {M : Form}
    {a : AuxData Γ M} {f : Form → ℝ} {s t : ℝ} {S R : Set (ℝ × ℍ[ℝ])}
    {g : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ} {A : Pair} {Q : Form → Form}
    (h : IsEndSlice a f s (Prod.mk t ⁻¹' S) (Prod.mk t ⁻¹' R) g A Q) :
    sliceComplement S R t = Γ.complement := by
  ext x
  have h1 := Set.ext_iff.1 h.1 x
  have h2 := Set.ext_iff.1 h.2.1 x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at h1 h2
  simp only [sliceComplement, ArcLink.complement, ArcLink.singularSet, Set.mem_ofPred_eq, h1, h2,
    not_or]

/-- **One cobordism.**  With the ends `t ≤ 0` and `1 ≤ t` singular cobordisms are the data of
`SingularInstanton.CobordismData`. -/
theorem isSingularCobordism_iff {W : ℝ → Set ℍ[ℝ]} {G : Gram4} {P : ℝ → Form → Form}
    {A₀ : PairPath} : IsSingularCobordism W G P A₀ S 0 1 a₁ a₀ ↔ ∃ c : CobordismData S a₁ a₀,
      W = c.complement ∧ G = c.metric ∧ A₀ = c.model ∧
        ∀ t B k, ∀ x ∈ W t, P t B k x = c.perturbation t B k x := by
  constructor
  · rintro ⟨R, f₁, f₀, ⟨-, rfl⟩, ⟨hS, hR, hA, hG⟩, ⟨hf₁, hf₀⟩, h⟩
    have hcl := hS.isClosed
    refine ⟨⟨R, G, A₀, f₁, f₀, hS, ⟨fun t ht => ((h t).1 ht).1, fun t ht => ((h t).2.1 ht).1⟩, hR,
      ⟨fun t ht => ((h t).1 ht).2.1, fun t ht => ((h t).2.1 ht).2.1⟩, hG,
      ⟨fun t ht x hx hx' => ?_, fun t ht x hx hx' => ?_⟩, hA,
      ⟨fun t ht x hx => (((h t).1 ht).2.2 x hx).1.2,
        fun t ht x hx => (((h t).2.1 ht).2.2 x hx).1.2⟩,
      hf₁, hf₀⟩, rfl, rfl, rfl, fun t B k x hx => ?_⟩
    · exact metric_eq_productGram hcl hG ((h t).1 ht).1
        (fun x hx => (((h t).1 ht).2.2 x hx).1.1) hx hx'
    · exact metric_eq_productGram hcl hG ((h t).2.1 ht).1
        (fun x hx => (((h t).2.1 ht).2.2 x hx).1.1) hx hx'
    · rw [CobordismData.perturbation, endPerturbation]
      split_ifs with h1 h2
      · have := (((h t).1 h1).2.2 x (slice_eq ((h t).1 h1) ▸ hx)).2 B k
        rwa [zero_sub] at this
      · exact (((h t).2.1 h2).2.2 x (slice_eq ((h t).2.1 h2) ▸ hx)).2 B k
      · exact (h t).2.2 (not_le.1 h1) (not_le.1 h2) B k x hx
  · rintro ⟨c, rfl, rfl, rfl, hP⟩
    have h1 : ∀ t ≤ 0, c.complement t = Γ₁.complement := fun t ht => c.complement_of_nonpos ht
    have h0 : ∀ t, 1 ≤ t → c.complement t = Γ₀.complement := fun t ht => c.complement_of_one_le ht
    refine ⟨c.sheet, c.secondary₁, c.secondary₀, ⟨one_pos, rfl⟩,
      ⟨c.isSurface, c.isSheet, c.isSingularModelAlong, c.isOrbifoldMetricAlong⟩,
      ⟨c.isHolonomyPerturbation₁, c.isHolonomyPerturbation₀⟩, fun t => ⟨fun ht =>
        ⟨c.surface_ends.1 t ht, c.sheet_ends.1 t ht, fun x hx => ⟨⟨c.metric_ends.1 t ht x hx.1
          fun i θ e => hx.2 (.inl ⟨i, θ, e⟩), c.model_ends.1 t ht x hx⟩, fun B k => ?_⟩⟩, fun ht =>
        ⟨c.surface_ends.2 t ht, c.sheet_ends.2 t ht, fun x hx => ⟨⟨c.metric_ends.2 t ht x hx.1
          fun i θ e => hx.2 (.inl ⟨i, θ, e⟩), c.model_ends.2 t ht x hx⟩, fun B k => ?_⟩⟩,
        fun ht ht' B k x hx => ?_⟩⟩
    · rw [hP t B k x (h1 t ht ▸ hx), CobordismData.perturbation, endPerturbation, if_pos ht,
        zero_sub]
    · rw [hP t B k x (h0 t ht ▸ hx), CobordismData.perturbation, endPerturbation,
        if_neg (not_le.2 (one_pos.trans_le ht)), if_pos ht]
    · rw [hP t B k x hx, CobordismData.perturbation, endPerturbation, if_neg (not_le.2 ht),
        if_neg (not_le.2 ht')]
      rfl

/-- So the data on a cobordism are a singular cobordism with these ends. -/
theorem isSingularCobordism_cobordismData (c : CobordismData S a₁ a₀) :
    IsSingularCobordism c.complement c.metric c.perturbation c.model S 0 1 a₁ a₀ :=
  isSingularCobordism_iff.2 ⟨c, rfl, rfl, rfl, fun _ _ _ _ _ => rfl⟩

variable {W : ℝ → Set ℍ[ℝ]} {G : Gram4} {P : ℝ → Form → Form} {A₀ : PairPath} {s₁ s₀ : ℝ}
  (h : IsSingularCobordism W G P A₀ S s₁ s₀ a₁ a₀)

include h

/-- **The cone angle.**  Near each point of the surface, also between the ends, the metric is
unbounded, since its cone angle there is `π` and not `2π`. -/
theorem frequently_lt_metric {t : ℝ} {x : ℍ[ℝ]} (hp : (t, x) ∈ S) (C : ℝ) :
    ∃ᶠ y in 𝓝 x, ‖y‖ = 1 ∧ (t, y) ∉ S ∧ ∃ μ, C < G t y μ μ := by
  obtain ⟨R, f₁, f₀, -, ⟨hS, -, -, hG⟩, -⟩ := h
  exact frequently_lt_of_isOrbifoldMetricAlong hG (hS.1 _ hp) hp C

/-- **The model connection** is smooth and has values in `𝔰𝔲(2)`, also between the ends. -/
theorem isSmoothSection_model : IsSmoothSection W fun t => restrict (W t) (A₀ t) := by
  obtain ⟨R, f₁, f₀, ⟨-, rfl⟩, ⟨-, -, hA, -⟩, -⟩ := h
  exact hA.1

/-- **The surface** is determined by the metric. -/
theorem surface_eq {P' : ℝ → Form → Form} {S' : Set (ℝ × ℍ[ℝ])} {s₁' s₀' : ℝ}
    (h' : IsSingularCobordism W G P' A₀ S' s₁' s₀' a₁ a₀) : S' = S := by
  obtain ⟨R, f₁, f₀, -, ⟨hS, -, -, hG⟩, -⟩ := h
  obtain ⟨R', f₁', f₀', -, ⟨hS', -, -, hG'⟩, -⟩ := h'
  exact (hG'.subset hG hS'.1).antisymm (hG.subset hG' hS.1)

/-- **The perturbation**: one unit of time into each end it is that of the auxiliary data, and
between the ends there is none. -/
theorem perturbation_eq {t : ℝ} (B : Form) (k : Fin 3) {x : ℍ[ℝ]} (hx : x ∈ W t) :
    (t + 1 ≤ s₁ → P t B k x = starTwo a₁.metric (variation Γ₁.complement a₁.perturbation B) k x) ∧
      (s₀ + 1 ≤ t → P t B k x = starTwo a₀.metric (variation Γ₀.complement a₀.perturbation B) k x) ∧
      (s₁ < t → t < s₀ → P t B k x = 0) := by
  obtain ⟨R, f₁, f₀, ⟨-, rfl⟩, -, -, h⟩ := h
  refine ⟨fun ht => ?_, fun ht => ?_, fun h1 h2 => (h t).2.2 h1 h2 B k x hx⟩
  · have h1 := (h t).1 (by linarith)
    rw [(h1.2.2 x (slice_eq h1 ▸ hx)).2, endCutoff, endBump,
      Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (x := 3 - 4 * (s₁ - t)) (by linarith), mul_zero,
      one_smul,
      zero_smul, add_zero]
  · have h1 := (h t).2.1 (by linarith)
    rw [(h1.2.2 x (slice_eq h1 ▸ hx)).2, endCutoff, endBump,
      Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (x := 3 - 4 * (t - s₀)) (by linarith), mul_zero,
      one_smul,
      zero_smul, add_zero]

end Data

open FurtherNotions.SaddleCobordism in
/-- **An example with a saddle.**  The zeros of an equation that depends on the time are two great
circles and beside them first one circle and then two, with a saddle in between.  For suitable
auxiliary data of the links at the ends this surface is a singular cobordism; in the opposite
direction, from two circles to one, it is none for any data. -/
theorem exists_isSingularCobordism_saddle :
    (∀ t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), ∀ x : ℍ[ℝ], (t, x) ∈ saddle ↔ ‖x‖ = 1 ∧
      ((x.re ^ 2 + x.imI ^ 2) * (x.imJ ^ 2 + x.imK ^ 2) = 0 ∨ 3 * x.imI + 4 * x.imK = 60 / 13 ∧
        (1 - t) * (13 / 5 * x.re) + t * (1 - (13 / 3 * x.imJ) ^ 2) = 0)) ∧
    (∃ (M₁ M₀ : Form) (a₁ : AuxData oneRing M₁) (a₀ : AuxData twoRings M₀) (W : ℝ → Set ℍ[ℝ])
      (G : Gram4) (P : ℝ → Form → Form) (A₀ : PairPath),
        IsSingularCobordism W G P A₀ saddle 0 1 a₁ a₀) ∧
      ∀ (M₁ M₀ : Form) (a₁ : AuxData twoRings M₁) (a₀ : AuxData oneRing M₀) (W : ℝ → Set ℍ[ℝ])
        (G : Gram4) (P : ℝ → Form → Form) (A₀ : PairPath),
          ¬IsSingularCobordism W G P A₀ saddle 0 1 a₁ a₀ := by
  obtain ⟨M₁, M₀, a₁, a₀, ⟨c⟩⟩ := exists_cobordismData_saddle
  refine ⟨fun t ht x => ?_, ⟨M₁, M₀, a₁, a₀, _, _, _, _, isSingularCobordism_cobordismData c⟩,
    fun M₁ M₀ a₁ a₀ W G P A₀ h => (isEmpty_cobordismData_saddle a₁ a₀).false
      (isSingularCobordism_iff.1 h).choose⟩
  have h1 : hopfFn x = 0 ↔ (x.re ^ 2 + x.imI ^ 2) * (x.imJ ^ 2 + x.imK ^ 2) = 0 := by
    rw [← Complex.normSq_eq_zero, hopfFn, map_mul, Complex.normSq_apply, Complex.normSq_apply]
    simp only [sq]
    rfl
  have h2 : height x = 12 / 13 ↔ 3 * x.imI + 4 * x.imK = 60 / 13 := by
    rw [height]
    constructor <;> intro h <;> linarith
  simp only [saddle, Set.mem_ofPred_eq, h1, h2, clock_eq ht.1 ht.2, level]

/-- A sheet matters only away from the surface. -/
theorem isSingularModelAlong_congr {S R R' : Set (ℝ × ℍ[ℝ])} {A : PairPath} (hS : IsClosed S)
    (h : S ∪ R = S ∪ R') (hA : IsSingularModelAlong S R A) : IsSingularModelAlong S R' A := by
  have hmem : ∀ p, p ∉ S → (p ∈ R ↔ p ∈ R') := fun p hp => by
    have := Set.ext_iff.1 h p
    simpa [hp] using this
  have hs : sliceComplement S R = sliceComplement S R' := by
    funext t
    ext x
    simp only [sliceComplement, Set.mem_ofPred_eq]
    exact and_congr_right fun _ => and_congr_right fun hp => not_congr (hmem _ hp)
  obtain ⟨h1, h2, h3⟩ := hA
  refine ⟨hs ▸ h1, ?_, fun δ hδ hd => ?_⟩
  · rw [← h, ← hs]
    exact h2
  · rw [← h] at hd
    refine ⟨(h3 δ hδ hd).1, fun hR hS' hφ => (h3 δ hδ hd).2 ((hmem _ hS').2 hR) hS'
      fun φ hφ1 hφ0 hφR hφi => hφ φ hφ1 hφ0 ?_ hφi⟩
    filter_upwards [hφR, hφ1.continuous.continuousAt.preimage_mem_nhds
      (hS.isOpen_compl.mem_nhds (hφ0 ▸ hS' : φ 0 ∉ S))] with v hv hv' using (hmem _ hv').1 hv

section GreatHopf

variable {M₁ M₀ : Form} {a₁ : AuxData greatHopf M₁} {a₀ : AuxData greatHopf M₀} {s₁ s₀ : ℝ}

/-- **The Hopf link.**  In the examples below the link consists of the great circles
`(cos θ, sin θ, 0, 0)` and `(0, 0, cos θ, sin θ)`, the arc is a quarter of a great circle between
them, and the model connection is flat.  The cylinder over this link is a singular cobordism. -/
theorem exists_isSingularCobordism_greatHopf :
    (∀ θ, (greatHopf.link 0 θ).1 = !₂[Real.cos θ, Real.sin θ, 0, 0] ∧
      (greatHopf.link 1 θ).1 = !₂[0, 0, Real.cos θ, Real.sin θ]) ∧
    (∀ s, greatHopf.arcCoe s = !₂[Real.cos (Real.pi / 2 * s), 0, Real.sin (Real.pi / 2 * s), 0]) ∧
    (∀ k, ∀ x ∈ greatHopf.complement, curvatureForm hopfModel k x = 0) ∧
    ∃ (a : AuxData greatHopf hopfModel) (P : ℝ → Form → Form),
      IsSingularCobordism (cylinderSlices greatHopf 0 0) (cylinderGram a 0 0) P
        (fun _ => (0, hopfModel)) (cylinderSurface greatHopf 0 0) 0 1 a a := by
  refine ⟨fun θ => ⟨rfl, rfl⟩, fun s => rfl, fun k x hx =>
    curvatureForm_hopfModel (mem_complement_greatHopf_iff.1 hx).2 k, ?_⟩
  obtain ⟨a, -⟩ := exists_auxData_greatHopf
  have h := isSingularCobordism_cobordismData a.productCobordism
  rw [a.complement_productCobordism] at h
  exact ⟨a, _, h⟩

/-- **What fails.**  The trivial connection is no model connection of the Hopf link with its arc,
since its holonomy around the sheet is `1` and not `-1`. -/
theorem not_isSingularCobordism_trivial (G : Gram4) (P : ℝ → Form → Form) :
    ¬IsSingularCobordism (cylinderSlices greatHopf 0 0) G P 0 (cylinderSurface greatHopf 0 0) s₁ s₀
      a₁ a₀ := by
  rintro ⟨R, f₁, f₀, ⟨-, hR⟩, ⟨hS, hR', hA, -⟩, -⟩
  change (fun _ => greatHopf.complement) = sliceComplement greatHopf.linkCylinder R at hR
  refine not_isSingularModelAlong_zero (isSingularModelAlong_congr hS.isClosed ?_ hA)
  have hcompl : ∀ p : ℝ × ℍ[ℝ], ‖p.2‖ = 1 → (p ∈ greatHopf.linkCylinder ∪ R ↔
      p ∈ greatHopf.linkCylinder ∪ greatHopf.arcCylinder) := fun p hp => by
    have h1 := Set.ext_iff.1 (congrFun hR p.1) p.2
    rw [← ArcLink.sliceComplement_cylinder greatHopf p.1] at h1
    simp only [sliceComplement, Set.mem_ofPred_eq, hp, true_and] at h1
    simp only [Set.mem_union]
    tauto
  ext p
  by_cases hp : ‖p.2‖ = 1
  · exact hcompl p hp
  · refine iff_of_false ?_ ?_ <;> rintro (h | h)
    · exact hp (hS.1 p h)
    · exact hp (hR'.2.1 p h)
    · exact hp (hS.1 p h)
    · exact hp (greatHopf.isSheet_arcCylinder.2.1 p h)

/-- **What fails.**  The round metric is no orbifold metric along the Hopf link. -/
theorem not_isSingularCobordism_round (W : ℝ → Set ℍ[ℝ]) (P : ℝ → Form → Form) (A₀ : PairPath) :
    ¬IsSingularCobordism W (fun _ _ => 1) P A₀ (cylinderSurface greatHopf 0 0) s₁ s₀ a₁
      a₀ := fun h => by
  obtain ⟨R, f₁, f₀, -, ⟨hS, -, -, hG⟩, -⟩ := h
  have hp : ((0 : ℝ), toQuaternion (greatHopf.link 0 0)) ∈ greatHopf.linkCylinder := ⟨0, 0, rfl⟩
  exact not_isOrbifoldMetricAlong_one (hS.1 _ hp) hp hG

end GreatHopf

/-! ### The parameters -/

section Parameters

variable {N : ℕ} (I : Finset (Fin N)) (hI : I.Nonempty)

/-- An edge has a point as its space of parameters. -/
theorem parameterSpace_singleton (i : Fin N) : parameterSpace {i} = ⊥ :=
  Submodule.finrank_eq_zero.1 (finrank_parameterSpace (Finset.singleton_nonempty i))

/-- The pieces of a normalised translation start before and end after the time of the pieces that
are not moved. -/
theorem lower_upper (τ : parameterSpace I) : lower I hI τ ≤ 0 ∧ 1 ≤ upper I hI τ := by
  have hs : ∑ i ∈ I, τ.1 i = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ I) fun i _ hi => τ.2.1 i hi, τ.2.2]
  constructor
  · by_contra! h
    have h1 : ∀ i ∈ I, 0 < τ.1 i := fun i hi => h.trans_le (Finset.inf'_le _ hi)
    exact (Finset.sum_pos h1 hI).ne' hs
  · by_contra! h
    have h1 : ∀ i ∈ I, τ.1 i < 0 := fun i hi => by
      have := Finset.le_sup' τ.1 hi
      unfold upper at h
      linarith
    exact (Finset.sum_neg h1 hI).ne hs

/-- The directions of the parameters move one piece against the first one. -/
theorem direction_apply (j : Fin (I.erase (I.min' hI)).card) (i : Fin N) :
    (direction I hI j).1 i =
      (if i = (I.erase (I.min' hI)).orderEmbOfFin rfl j then 1 else 0) -
        if i = I.min' hI then 1 else 0 := by
  simp [direction, Pi.single_apply]

end Parameters

/-- A simultaneous translation moves the two ends. -/
theorem lower_upper_translate {N : ℕ} {I : Finset (Fin N)} (hI : I.Nonempty) (c : ℝ)
    (τ : Fin N → ℝ) :
    lower I hI (TranslationFamily.translate I c τ) = lower I hI τ + c ∧
      upper I hI (TranslationFamily.translate I c τ) = upper I hI τ + c := by
  have h : ∀ i ∈ I, TranslationFamily.translate I c τ i = τ i + c := fun i hi => if_pos hi
  constructor
  · rw [lower, lower, Finset.inf'_congr hI rfl h]
    exact (Finset.apply_inf'_eq_inf'_comp hI (· + c) fun _ _ => (min_add_add_right _ _ _).symm).symm
  · rw [upper, upper, Finset.sup'_congr hI rfl h, add_right_comm]
    exact congrArg (· + 1) (Finset.apply_sup'_eq_sup'_comp hI (· + c)
      fun _ _ => (max_add_add_right _ _ _).symm).symm

/-- Every vector of translations is normalised after exactly one simultaneous translation. -/
theorem existsUnique_translate_mem {N : ℕ} {I : Finset (Fin N)} (hI : I.Nonempty)
    {τ : Fin N → ℝ} (hτ : ∀ i, i ∉ I → τ i = 0) :
    ∃! c : ℝ, TranslationFamily.translate I c τ ∈ parameterSpace I := by
  have hs (c : ℝ) : ∑ i, TranslationFamily.translate I c τ i = (∑ i, τ i) + c * I.card := by
    have h (i : Fin N) : TranslationFamily.translate I c τ i = τ i + if i ∈ I then c else 0 := by
      by_cases hi : i ∈ I <;> simp [TranslationFamily.translate, hi]
    simp only [h, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul]
    ring
  have h0 : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hI.card_pos.ne'
  have e : -(∑ i, τ i) / I.card * I.card = -(∑ i, τ i) := (eq_div_iff h0).1 rfl
  refine ⟨-(∑ i, τ i) / I.card, ⟨fun i hi => ?_, (hs _).trans (by rw [e, add_neg_cancel])⟩,
    fun c (hc : TranslationFamily.translate I c τ ∈ parameterSpace I) => ?_⟩
  · simp [TranslationFamily.translate, hi, hτ i hi]
  · have h1 := (hs c).symm.trans hc.2
    exact (eq_div_iff h0).2 (eq_neg_of_add_eq_zero_right h1)

/-- Before the first piece the joining connection is the model plus the difference at the
incoming end, after the last one plus that at the outgoing end. -/
theorem reference_ends {N : ℕ} (I : Finset (Fin N)) (hI : I.Nonempty) (A₀ : (Fin N → ℝ) → PairPath)
    (τ : Fin N → ℝ) (M₁ M₀ β₁ β₀ : Form) (t : ℝ) :
    (t + 1 ≤ lower I hI τ →
        TranslationFamily.reference I hI A₀ τ M₁ M₀ β₁ β₀ t = A₀ τ t + (0, β₁ - M₁)) ∧
      (upper I hI τ + 1 ≤ t →
        TranslationFamily.reference I hI A₀ τ M₁ M₀ β₁ β₀ t = A₀ τ t + (0, β₀ - M₀)) := by
  have hle : lower I hI τ ≤ upper I hI τ := by
    obtain ⟨i, hi⟩ := id hI
    have h1 := Finset.inf'_le τ hi
    have h2 := Finset.le_sup' τ hi
    unfold lower upper
    linarith
  constructor <;> intro h <;> unfold TranslationFamily.reference
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith)]
    simp

/-! ### Translating the pieces -/

/-- In the ball of a piece the displacement is the translation of this piece. -/
theorem displacement_eq {N : ℕ} {χ : Fin N → ℍ[ℝ] → ℝ} {i : Fin N} {x : ℍ[ℝ]} (h1 : χ i x = 1)
    (h0 : ∀ j, j ≠ i → χ j x = 0) (v : Fin N → ℝ) : displacement χ v x = v i := by
  rw [displacement, Finset.sum_eq_single i (fun j _ hj => by rw [h0 j hj, mul_zero])
    fun h => absurd (Finset.mem_univ i) h, h1, mul_one]

/-- **Pushing forward.**  The connection pushed forward by `(t, x) ↦ (t + h x, x)` has on the image
of a curve the value that the connection has on the curve. -/
theorem alongCurveCylinder_slide {h : ℍ[ℝ] → ℝ} {γ : ℝ → ℝ × ℍ[ℝ]} {τ : ℝ}
    (hh : DifferentiableAt ℝ h (γ τ).2) (hγ : DifferentiableAt ℝ γ τ) (h1 : ∀ s, ‖(γ s).2‖ = 1)
    (A : PairPath) :
    alongCurveCylinder (slide h A) (fun s => ((γ s).1 + h (γ s).2, (γ s).2)) τ =
      alongCurveCylinder A γ τ :=
  FurtherProofs.SingularCobordism.alongCurveCylinder_slide hh hγ h1 A

/-- Pushing forward is an action. -/
theorem slide_add {h h' : ℍ[ℝ] → ℝ} (hh : Differentiable ℝ h) (hh' : Differentiable ℝ h')
    (A : PairPath) : slide (h + h') A = slide h (slide h' A) := by
  funext t
  refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_)
  · simp only [slide, Pi.add_apply, sub_sub]
  · simp only [slide, Pi.add_apply, sub_sub]
    rw [show frameDeriv k (h + h') x = _ from frameDeriv_add k (hh x) (hh' x)]
    module

/-- A constant push moves the connection to later times. -/
theorem slide_const (r : ℝ) (A : PairPath) (t : ℝ) : slide (fun _ => r) A t = A (t - r) := by
  refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
    simp [slide, frameDeriv]

/-- Where the map moves all points by the same time, the metric is translated. -/
theorem pullback_of_eventually {h : ℍ[ℝ] → ℝ} {x : ℍ[ℝ]} {r : ℝ} (hh : ∀ᶠ y in 𝓝 x, h y = r)
    (g : Gram4) (t : ℝ) : pullback h g t x = g (t + r) x := by
  have h1 (k : Fin 3) : frameDeriv k h x = 0 := by
    rw [frameDeriv_congr_of_eventuallyEq k (f' := fun _ => r) hh, frameDeriv_const]
  have h2 : (1 : Matrix (Fin 4) (Fin 4) ℝ).updateRow 0 (Fin.cons 1 fun _ => 0) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  simp only [pullback, h1, h2, hh.self_of_nhds, Matrix.transpose_one, one_mul, mul_one]

/-- **The equations of the family.**  The equation of the parameter `τ + v`, read on the cobordism
at `τ`, is the equation at `τ + v` for the connection that is carried along with the pieces. -/
theorem familyEquation_eq {N : ℕ} {I : Finset (Fin N)} {G : (Fin N → ℝ) → Gram4}
    {P : (Fin N → ℝ) → ℝ → Form → Form} {χ : Fin N → ℍ[ℝ] → ℝ}
    (hχ : ∀ i, SmoothOn (χ i) (Metric.sphere 0 1)) (τ : Fin N → ℝ) {A : PairPath} {t : ℝ} {x : ℍ[ℝ]}
    (hx : ‖x‖ = 1)
    (hc : DifferentiableAt ℝ (fun q : ℝ × ℍ[ℝ] => (A q.1).1 (‖q.2‖⁻¹ • q.2)) (t, x))
    (hB : ∀ k, DifferentiableAt ℝ (fun q : ℝ × ℍ[ℝ] => (A q.1).2 k (‖q.2‖⁻¹ • q.2)) (t, x))
    (k : Fin 3) (v : parameterSpace I) :
    familyEquation I G P χ τ A t k x v =
      TranslationFamily.equation (G (τ + v)) (fun r => P (τ + v) r (slide (displacement χ v) A r).2)
        (slide (displacement χ v) A) (t + displacement χ v x) k x :=
  FurtherProofs.SingularCobordism.familyEquation_eq hχ τ hx hc hB k v

/-- **The derivative in a parameter comes from the region between the balls.**  In the ball of a
piece the metric is carried along with the piece, so that the metric read on one cobordism does not
change. -/
theorem variationField_eq_zero_of_ball {N : ℕ} {I : Finset (Fin N)}
    {W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ]} {G : (Fin N → ℝ) → Gram4}
    {P : (Fin N → ℝ) → ℝ → Form → Form} {χ : Fin N → ℍ[ℝ] → ℝ} {τ : Fin N → ℝ}
    {i : Fin N} {x : ℍ[ℝ]} {k : Fin 3} (hχ : ∀ᶠ y in 𝓝 x, χ i y = 1 ∧ ∀ j, j ≠ i → χ j y = 0)
    (hG : ∀ (v : parameterSpace I) t, G (τ + v) t x = G τ (t - v.1 i) x)
    (hP : ∀ (v : parameterSpace I) t B, P (τ + v) t B k x = 0) (A : PairPath)
    (v : parameterSpace I) (t : ℝ) : (variationField I W G P χ τ A v t).2 k x = 0 := by
  have h0 : familyEquation I G P χ τ A t k x = fun _ =>
      selfDualPart (G τ) (curvatureElectric A) (fun r => curvatureForm (A r).2) t k x :=
    funext fun v => by
      have hd : ∀ᶠ y in 𝓝 x, displacement χ v.1 y = v.1 i :=
        hχ.mono fun y hy => displacement_eq hy.1 hy.2 v.1
      simp only [familyEquation, TranslationFamily.equation, hP, add_zero, selfDualPart,
        pullback_of_eventually hd, hG, add_sub_cancel_right]
  by_cases hx : x ∈ W τ t
  · simp [variationField, restrict, hx, h0]
  · simp [variationField, restrict, hx]

/-! ### Families of cobordisms -/

/-- **Caps.**  The points of the sphere whose real part is at least one half, and those where it is
at most minus one half, form closed balls. -/
theorem isClosedBall_polar (i : Fin 2) :
    IsClosedBall {x : ℍ[ℝ] | ‖x‖ = 1 ∧ 1 / 2 ≤ (![1, -1] : Fin 2 → ℝ) i * x.re} :=
  exists_embedding_cap i

/-- Some point of a closed ball in the sphere is a limit of points of the sphere off the ball. -/
theorem exists_frequently_notMem {B : Set ℍ[ℝ]} (h : IsClosedBall B) :
    ∃ x ∈ B, ∃ᶠ y in 𝓝 x, ‖y‖ = 1 ∧ y ∉ B := by
  obtain ⟨φ, ⟨hφ, h1⟩, hd, hi, rfl⟩ := h
  obtain ⟨p, hp⟩ : ∃ p : EuclideanSpace ℝ (Fin 3), ‖p‖ = 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hpb : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by simp [hp]
  refine ⟨φ p, Set.mem_image_of_mem φ hpb, fun hev => ?_⟩
  -- the points `s p` with `s > 1`
  have hc : Tendsto (fun s : ℝ => s • p) (𝓝[>] 1) (𝓝 p) := by
    have : ContinuousAt (fun s : ℝ => s • p) 1 := by fun_prop
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨U, hU, hUi⟩ := (hφ.contDiffAt (x := p)).hasStrictFDerivAt (by simp)
    |>.exists_nhds_injOn (hd p hpb)
  have hV : (φ '' (Metric.closedBall 0 1 \ interior U))ᶜ ∈ 𝓝 (φ p) := by
    refine (((isCompact_closedBall _ _).diff isOpen_interior).image
      hφ.continuous).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨q, hq, hqp⟩
    exact hq.2 (hi hq.1 hpb hqp ▸ mem_interior_iff_mem_nhds.2 hU)
  have hφc : Tendsto (fun s : ℝ => φ (s • p)) (𝓝[>] 1) (𝓝 (φ p)) :=
    hφ.continuous.continuousAt.tendsto.comp hc
  obtain ⟨s, hs1, hsU, hsV, hs⟩ := (eventually_mem_nhdsWithin.and
    ((hc.eventually_mem hU).and ((hφc.eventually_mem hV).and (hφc.eventually hev)))).exists
  obtain ⟨q, hq, hqs⟩ := not_not.1 fun h' => hs ⟨h1 _, h'⟩
  have hqU : q ∈ U := interior_subset (not_not.1 fun h' => hsV ⟨q, ⟨hq, h'⟩, hqs⟩)
  have e : q = s • p := hUi hqU hsU hqs
  rw [e, mem_closedBall_zero_iff, norm_smul, hp, mul_one, Real.norm_eq_abs] at hq
  exact absurd ((le_abs_self s).trans hq) (not_le.2 hs1)

/-- Disjoint closed balls do not cover the sphere: near some point of each of them there are points
of the sphere off all of them. -/
theorem exists_frequently_notMem_balls {N : ℕ} {I : Finset (Fin N)} {B : Fin N → Set ℍ[ℝ]}
    (hB : ∀ i ∈ I, IsClosedBall (B i)) (hd : (I : Set (Fin N)).PairwiseDisjoint B) {i : Fin N}
    (hi : i ∈ I) : ∃ x ∈ B i, ∃ᶠ y in 𝓝 x, ‖y‖ = 1 ∧ ∀ j ∈ I, y ∉ B j := by
  obtain ⟨x, hx, h⟩ := exists_frequently_notMem (hB i hi)
  have h' : ∀ᶠ y in 𝓝 x, ∀ j ∈ I, j ≠ i → y ∉ B j := (I.eventually_all).2 fun j hj => by
    by_cases hji : j = i
    · exact .of_forall fun y h => absurd hji h
    · exact ((hB j hj).isCompact.isClosed.isOpen_compl.eventually_mem
        fun h => Set.disjoint_left.1 (hd hj hi hji) h hx).mono fun y hy _ => hy
  refine ⟨x, hx, (h.and_eventually h').mono fun y hy => ⟨hy.1.1, fun j hj => ?_⟩⟩
  by_cases hji : j = i
  · exact hji ▸ hy.1.2
  · exact hy.2 j hj hji

/-- The complement of a link and its arc is dense in the sphere. -/
theorem frequently_mem_complement {n : ℕ} (Γ : SphereLink n) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    ∃ᶠ y in 𝓝 x, y ∈ Γ.complement := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let f (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (p : ℝ × ℝ) : ℍ[ℝ] := p.1 • toQuaternion (γ p.2)
  have hf {γ : ℝ → EuclideanSpace ℝ (Fin 4)} (hγ : ContDiff ℝ ∞ γ) :
      dimH (Set.range (f γ)) ≤ 2 := by
    have h1 : ContDiff ℝ 1 (f γ) :=
      (contDiff_fst.smul ((contDiff_toQuaternion.comp hγ).comp contDiff_snd)).of_le (by simp)
    exact h1.dimH_range_le.trans (by simp)
  have hd : Dense (((⋃ i, Set.range (f fun t => Γ.link i t)) ∪ Set.range (f Γ.arcCoe))ᶜ) := by
    refine dense_compl_of_dimH_lt_finrank ?_
    rw [Quaternion.finrank_eq_four, dimH_union, dimH_iUnion]
    exact (max_le (iSup_le fun i => hf (Γ.link.contDiff_coe_sphere i))
      (hf Γ.contDiff_arcCoe)).trans_lt (by norm_num)
  have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (hx.trans_ne one_ne_zero)
  have hc : Tendsto (fun y : ℍ[ℝ] => ‖y‖⁻¹ • y) (𝓝 x) (𝓝 x) := by
    have h1 : ContinuousAt (fun y : ℍ[ℝ] => ‖y‖⁻¹ • y) x :=
      (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 hx0)).smul continuousAt_id
    simpa [ContinuousAt, hx] using h1
  refine hc.frequently (((mem_closure_iff_frequently.1 (hd x)).and_eventually
    (isOpen_ne.mem_nhds hx0)).mono fun y hy => ?_)
  have hy0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy.2
  have key {z : EuclideanSpace ℝ (Fin 4)} (h : ‖y‖⁻¹ • y = toQuaternion z) :
      ‖y‖ • toQuaternion z = y := by rw [← h, smul_smul, mul_inv_cancel₀ hy0, one_smul]
  refine ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0], ?_⟩
  rintro (⟨i, t, h⟩ | ⟨s, -, h⟩)
  · exact hy.1 (.inl (Set.mem_iUnion.2 ⟨i, (‖y‖, t), key h⟩))
  · exact hy.1 (.inr ⟨(‖y‖, s), key h⟩)

/-- Two surfaces that agree near a point up to a translation in time have the same critical points
of the time there. -/
theorem isTimeCritical_congr {S S' : Set (ℝ × ℍ[ℝ])} {c t : ℝ} {x : ℍ[ℝ]}
    (hS : ∀ᶠ q : ℝ × ℍ[ℝ] in 𝓝 (t, x), q ∈ S ↔ (q.1 - c, q.2) ∈ S') :
    IsTimeCritical S (t, x) ↔ IsTimeCritical S' (t - c, x) := by
  classical
  have key {S S' : Set (ℝ × ℍ[ℝ])} {c t : ℝ} {x : ℍ[ℝ]}
      (hS : ∀ᶠ q : ℝ × ℍ[ℝ] in 𝓝 (t, x), q ∈ S ↔ (q.1 - c, q.2) ∈ S')
      (h : IsTimeCritical S (t, x)) : IsTimeCritical S' (t - c, x) := by
    refine ⟨hS.self_of_nhds.1 h.1, fun γ w h0 hγ hd => ?_⟩
    have hd' : HasDerivAt (fun s => ((γ s).1 + c, (γ s).2)) w 0 := by
      have h1 := hd.add_const ((c, 0) : ℝ × ℍ[ℝ])
      have e : (fun s => γ s + ((c, 0) : ℝ × ℍ[ℝ])) = fun s => ((γ s).1 + c, (γ s).2) :=
        funext fun s => Prod.ext rfl (add_zero _)
      rwa [e] at h1
    have h0' : ((γ 0).1 + c, (γ 0).2) = (t, x) := by rw [h0]; simp
    have h1 : ∀ᶠ s in 𝓝 0, ((γ s).1 + c, (γ s).2) ∈ S := by
      have h2 := hd'.continuousAt
      rw [ContinuousAt, h0'] at h2
      exact (h2.eventually hS).mono fun s hs => hs.2 (by simpa using hγ s)
    refine h.2 (fun s => if ((γ s).1 + c, (γ s).2) ∈ S then ((γ s).1 + c, (γ s).2) else (t, x)) w
      (by simp only [h0', ite_self]) (fun s => ?_) (hd'.congr_of_eventuallyEq
        (h1.mono fun s hs => if_pos hs))
    split_ifs with h3
    exacts [h3, h.1]
  refine ⟨key hS, fun h => ?_⟩
  have h1 : Tendsto (fun q : ℝ × ℍ[ℝ] => (q.1 + c, q.2)) (𝓝 (t - c, x)) (𝓝 (t, x)) := by
    have : ContinuousAt (fun q : ℝ × ℍ[ℝ] => (q.1 + c, q.2)) (t - c, x) := by fun_prop
    simpa [ContinuousAt] using this
  have h2 := key (c := -c) ((h1.eventually hS).mono fun q hq => by simpa using hq.symm) h
  simpa using h2

section Pieces

variable {N : ℕ} {I : Finset (Fin N)} {hI : I.Nonempty} {W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ]}
  {G : (Fin N → ℝ) → Gram4} {P : (Fin N → ℝ) → ℝ → Form → Form} {A₀ : (Fin N → ℝ) → PairPath}
  {n₁ n₀ : ℕ} {Γ₁ : SphereLink n₁} {Γ₀ : SphereLink n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀}

/-- **Pieces in balls.**  Each point of the sphere either lies in one of some disjoint closed balls,
and then the slices and the metric at it move in time with the piece of this ball, or it lies in
none, and then they depend neither on the time nor on the parameter. -/
theorem exists_pieces (h : IsFamilyBetween I hI W G P A₀ a₁ a₀) :
    ∃ B : Fin N → Set ℍ[ℝ], (I : Set (Fin N)).PairwiseDisjoint B ∧ (∀ i ∈ I, IsClosedBall (B i)) ∧
      ∀ x τ t s, ((∃ i ∈ I, x ∈ B i ∧ s = t - τ i) ∨ ∀ i ∈ I, x ∉ B i) →
        (x ∈ W τ t ↔ x ∈ W 0 s) ∧ (x ∈ W τ t → G τ t x = G 0 s x) := by
  obtain ⟨B, S, ⟨hB, hd, g₁, g₀, hg⟩, -, hW, -⟩ := h
  refine ⟨B, hd, hB, fun x τ t s hx => ?_⟩
  have hm (t : ℝ) : movedTime B I 0 t x = t := by simp [movedTime]
  have hS : ‖x‖ = 1 → ((movedTime B I τ t x, x) ∈ S ↔ (movedTime B I 0 s x, x) ∈ S) ∧
      ((movedTime B I τ t x, x) ∉ S →
        G 0 (movedTime B I τ t x) x = G 0 (movedTime B I 0 s x) x) :=
    fun h1 => by
      rcases hx with ⟨i, hi, hx, rfl⟩ | hx
      · rw [movedTime_of_mem hd hi hx, hm]
        exact ⟨Iff.rfl, fun _ => rfl⟩
      · rw [movedTime_of_notMem hx, hm]
        have h2 (r : ℝ) := (hg r x h1).1 (.inr hx)
        have h3 : (t, x) ∈ S ↔ (s, x) ∈ S := (h2 t).1.trans (h2 s).1.symm
        exact ⟨h3, fun h => ((h2 t).2 h).trans ((h2 s).2 fun h' => h (h3.2 h')).symm⟩
  have h3 : x ∈ W τ t ↔ x ∈ W 0 s := by
    rw [(hW τ).1, (hW 0).1]
    exact and_congr_right fun h1 => and_congr_left' (not_congr (hS h1).1)
  refine ⟨h3, fun hx => ((hW τ).2 t x hx).trans ?_⟩
  rw [(hW τ).1] at hx
  exact ((hS hx.1).2 hx.2.1).trans (by rw [hm])

/-- **Points that rest.**  Some points of the complement stay there for all parameters and times,
and the metric at them does not change. -/
theorem exists_static (h : IsFamilyBetween I hI W G P A₀ a₁ a₀) :
    ∃ x, ∀ τ t, x ∈ W τ t ∧ G τ t x = G 0 0 x := by
  obtain ⟨i, hi⟩ := id hI
  have h0 : W 0 0 = Γ₁.complement := by
    obtain ⟨_, _, -, -, -, h, -⟩ := h
    obtain ⟨P', ⟨R, f₁, f₀, ⟨-, hW⟩, -, -, hE⟩, -⟩ := h 0
    change W 0 = _ at hW
    rw [hW]
    exact slice_eq ((hE 0).1 (Finset.le_inf' _ _ fun _ _ => le_rfl))
  obtain ⟨B, hd, hB, hG⟩ := exists_pieces h
  obtain ⟨_, -, hx⟩ := exists_frequently_notMem_balls hB hd hi
  obtain ⟨y, hy, hy'⟩ := hx.exists
  obtain ⟨z, hz, hz'⟩ := ((frequently_mem_complement Γ₁ hy).and_eventually (I.eventually_all.2
    fun j hj => (hB j hj).isCompact.isClosed.isOpen_compl.eventually_mem (hy' j hj))).exists
  have h1 (τ : Fin N → ℝ) (t : ℝ) := hG z τ t 0 (.inr hz')
  have h2 (τ : Fin N → ℝ) (t : ℝ) : z ∈ W τ t := (h1 τ t).1.2 (h0 ▸ hz)
  exact ⟨z, fun τ t => ⟨h2 τ t, (h1 τ t).2 (h2 τ t)⟩⟩

/-- **The perturbation of the ends.**  From one unit of time after the start of an end on, the
perturbation is that of the auxiliary data of the link. -/
theorem perturbation_ends (h : IsFamilyBetween I hI W G P A₀ a₁ a₀) (τ : parameterSpace I)
    (b : Form) (k : Fin 3) {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ W τ t) :
    (t + 1 ≤ lower I hI τ →
      P τ t b k x = starTwo a₁.metric (variation Γ₁.complement a₁.perturbation b) k x) ∧
    (upper I hI τ + 1 ≤ t →
      P τ t b k x = starTwo a₀.metric (variation Γ₀.complement a₀.perturbation b) k x) := by
  obtain ⟨_, _, -, -, -, h, -⟩ := h
  obtain ⟨P', hS, h⟩ := h τ
  obtain ⟨h1, h0, -⟩ := perturbation_eq hS b k hx
  exact ⟨fun ht => ((h t).resolve_right fun h' => by linarith [h'.1.1]) b k x hx |>.trans
      (h1 (by linarith)),
    fun ht => ((h t).resolve_right fun h' => by linarith [h'.1.2]) b k x hx |>.trans (h0 ht)⟩

/-- **The critical points.**  On the surface of the cobordism at each parameter the time has as many
critical points as there are pieces, or none. -/
theorem ncard_isTimeCritical (h : IsFamilyBetween I hI W G P A₀ a₁ a₀) (τ : parameterSpace I)
    {S : Set (ℝ × ℍ[ℝ])} {P' : ℝ → Form → Form} {s₁ s₀ : ℝ}
    (hS : IsSingularCobordism (W τ) (G τ) P' (A₀ τ) S s₁ s₀ a₁ a₀) :
    {p | IsTimeCritical S p} = ∅ ∨ {p | IsTimeCritical S p}.ncard = I.card := by
  obtain ⟨B, S', ⟨-, hd, -⟩, hc, -, h, -⟩ := h
  obtain ⟨P'', hS', -⟩ := h τ
  rw [surface_eq hS' hS]
  rcases hc with ⟨σ, b, hb, hc⟩ | hc
  · have hb' : Set.InjOn (fun i => (τ.1 i + σ i, b i)) I := fun i hi j hj e =>
      by_contra fun hij => Set.disjoint_left.1 (hd hi hj hij) (hb i hi) <| by
        rw [show b i = b j from congrArg Prod.snd e]
        exact hb j hj
    have e : {p | IsTimeCritical (movedSurface B I S' τ) p} =
        (fun i => (τ.1 i + σ i, b i)) '' I := by
      ext p
      exact (hc τ p).trans (exists_congr fun i => and_congr_right fun _ => eq_comm)
    rw [e, hb'.ncard_image, Set.ncard_coe_finset]
    exact .inr rfl
  · exact .inl (Set.eq_empty_of_forall_notMem (hc τ))

/-- **What fails.**  A bump of the metric of the cylinder that moves with a piece, but covers the
whole sphere and not only a ball, gives no family of cobordisms. -/
theorem not_isFamilyBetween_wholeBump {n : ℕ} {Γ : SphereLink n} {M : Form} (a : AuxData Γ M)
    (i : Fin N) : ¬IsFamilyBetween I hI (cylinderSlices Γ N)
      (fun τ t x => productGram ((1 + endBump (t - τ i)) • a.metric x)) P A₀ a a := by
  intro h
  obtain ⟨x, hx⟩ := exists_static h
  have h1 := (hx 0 (1 / 2)).2
  have h2 : endBump (1 / 2) = 1 := by
    norm_num [endBump, Real.smoothTransition.one_of_one_le]
  have h3 : endBump 0 = 0 := by
    norm_num [endBump, Real.smoothTransition.zero_of_nonpos]
  have h4 : (productGram (a.metric x)).PosDef := a.isAdmissible.2.2.1.cylinder.posDef (t := 0)
    (hx 0 0).1.1 fun h => (hx 0 0).1.2 (.inl h)
  have h5 := congrFun (congrFun h1 1) 1
  have h6 : 0 < a.metric x 0 0 := h4.diag_pos (i := 1)
  simp only [Pi.zero_apply, sub_zero, h2, h3] at h5
  have h7 : (1 + 1) * a.metric x 0 0 = (1 + 0) * a.metric x 0 0 := h5
  linarith

end Pieces

section Families

variable {N : ℕ} {I : Finset (Fin N)} (hI : I.Nonempty)

/-- **An example.**  The cylinder over a link with auxiliary data is a family of cobordisms, for any
pieces: their translations have no effect.  In the collars and between the pieces the equation may
be perturbed by any holonomy perturbations that vary smoothly and move with the pieces. -/
theorem isFamilyBetween_cylinder {n : ℕ}
    {Γ : SphereLink n} {M : Form} (a : AuxData Γ M)
    {f : (Fin N → ℝ) → ℝ → Form → ℝ}
    (hf : ∀ τ t, IsHolonomyPerturbation Γ.complement a.metric M (f τ t))
    (hs : ∀ B ∈ configurationSpace Γ.complement a.metric M, ∀ k, ∀ x ∈ Γ.complement,
      ContDiff ℝ ∞ fun q : (Fin N → ℝ) × ℝ =>
        starTwo a.metric (variation Γ.complement (f q.1 q.2) B) k x)
    (hm : ∀ τ c t, f (TranslationFamily.translate I c τ) (t + c) = f τ t)
    (he : ∀ τ t, t ∉ Set.Ioo (lower I hI τ - 1) (upper I hI τ + 1) → f τ t = a.perturbation) :
    IsFamilyBetween I hI (cylinderSlices Γ N) (cylinderGram a N)
      (fun τ t B => starTwo a.metric (variation Γ.complement (f τ t) B)) (fun _ _ => (0, M)) a
      a := by
  obtain ⟨B, hB, hd⟩ := exists_isClosedBall_pairwise_disjoint N
  exact AuxData.isFamilyBetween_cylinder a a hI (fun _ => a.isAdmissible.2.2.1.cylinder)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) ⟨B, fun i _ => hB i, hd.set_pairwise _,
      ⟨a.metric, a.metric, fun _ _ _ => ⟨fun _ => ⟨Iff.rfl, fun _ => rfl⟩,
        fun _ => ⟨Iff.rfl, fun _ => rfl⟩⟩⟩, fun _ _ _ _ => rfl⟩
    (fun τ t => .inr ⟨a, f τ t, rfl, hf τ t, fun h => he τ t fun h' => absurd h'.1 h.not_gt,
      fun h => he τ t fun h' => absurd h'.2 h.not_gt, fun _ _ _ _ => rfl⟩)
    (fun τ c t b k x _ => by rw [hm]) fun _ _ => .inr ⟨n, Γ, M, a, ⟨rfl, fun _ _ => rfl⟩,
      fun B hB k x hx => (hs B hB k x hx).contDiffAt⟩

/-- The perturbation term of a multiple of a function is the multiple of its term. -/
private theorem starTwo_variation_const_mul {n : ℕ} {Γ : SphereLink n} {p : Form → ℝ} {B : Form}
    (h : ∃ ν, IsVariation Γ.complement p B ν) (g : Gram) (c : ℝ) (k : Fin 3) (x : ℍ[ℝ]) :
    starTwo g (variation Γ.complement (fun B => c * p B) B) k x =
      c • starTwo g (variation Γ.complement p B) k x := by
  rw [variation_const_mul Γ.isClosed_singularSet.isOpen_compl Γ.complement_eq_inter h]
  simp [starTwo, Finset.smul_sum, smul_comm c]

/-- **Perturbations between the ends.**  There are a cylinder over a link with an arc and a holonomy
perturbation with which the equation of this cylinder, as a family of one piece, may be perturbed
exactly as follows: with a factor that is a smooth function of the time since the start of the
piece, from one unit of time before the piece to one unit after it. -/
theorem exists_isFamilyBetween_perturbed :
    ∃ (Γ : SphereLink 2) (M : Form) (a : AuxData Γ M) (p : Form → ℝ), ∀ ρ : ℝ → ℝ,
      IsFamilyBetween {(0 : Fin 1)} (Finset.singleton_nonempty 0) (fun _ _ => Γ.complement)
        (fun _ _ x => productGram (a.metric x))
        (fun τ t B => starTwo a.metric (variation Γ.complement (fun B => ρ (t - τ 0) * p B) B))
        (fun _ _ => (0, M)) a a ↔ ContDiff ℝ ∞ ρ ∧ ∀ s, ρ s ≠ 0 → s ∈ Set.Ioo (-1) 2 := by
  obtain ⟨a, -, ha, -⟩ :=
    exists_auxData_split_smul (r := fun _ => 1) contDiff_const (fun _ => one_pos) fun _ => le_rfl
  obtain ⟨p, hp⟩ := exists_isTame_of_complement_eq
  have hU := splitArcLink.isClosed_singularSet.isOpen_compl
  have hV := splitArcLink.complement_eq_inter
  obtain ⟨hpt, hph, -⟩ := hp rfl a.isAdmissible.2.2.1 a.isSingularModel
  -- the perturbation has a gradient that is not zero, whatever the model connection
  have key {n : ℕ} {Γ : SphereLink n} {M : Form} (b : AuxData Γ M)
      (hΓ : Γ.complement = splitArcLink.complement)
      (hb : ∀ x ∈ splitArcLink.complement, a.metric x = b.metric x) :
      ∃ B ∈ configurationSpace Γ.complement b.metric M, ∃ k, ∃ x ∈ splitArcLink.complement,
        starTwo a.metric (variation splitArcLink.complement p B) k x ≠ 0 ∧ ∀ c : ℝ,
          starTwo a.metric (variation splitArcLink.complement (fun B => c * p B) B) k x =
            c • starTwo a.metric (variation splitArcLink.complement p B) k x := by
    obtain ⟨ht, -, B, hB, k, x, hx, hne⟩ := hp hΓ b.isAdmissible.2.2.1 b.isSingularModel
    have hν := (ht.hasDifferentiableGradient B hB).1
    rw [hΓ] at hx hne hν
    obtain ⟨j, hj⟩ : ∃ j, starTwo a.metric (variation splitArcLink.complement p B) j x ≠ 0 := by
      by_contra! h
      exact hne ((GaugeAnalysis.HopfHessian.starOne_starTwo
        (GaugeAnalysis.InstantonChain.posDef_metric a hx) (b := 0) h k).symm.trans (by simp [starOne]))
    exact ⟨B, hB, j, x, hx, hj, fun c => starTwo_variation_const_mul hν _ c j x⟩
  have hl (τ : Fin 1 → ℝ) : lower {0} (Finset.singleton_nonempty 0) τ = τ 0 ∧
      upper {0} (Finset.singleton_nonempty 0) τ = τ 0 + 1 := by simp [lower, upper]
  refine ⟨_, _, a, p, fun ρ => ⟨fun h => ⟨contDiff_iff_contDiffAt.2 fun t => ?_, fun t ht => ?_⟩,
    fun ⟨h, h'⟩ => ?_⟩⟩
  · obtain ⟨_, _, -, -, -, -, -, h⟩ := h
    have h1 : Filter.Tendsto (fun s : ℝ => ((0 : Fin 1 → ℝ), s)) (𝓝 t) (𝓝 (0, t)) :=
      (Continuous.prodMk_right _).tendsto t
    rcases h 0 t with h | ⟨n, Γ, M, b, ⟨hΓ, hb⟩, h⟩
    · obtain ⟨B, -, k, x, hx, hne, hc⟩ := key a rfl fun _ _ => rfl
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [h1.eventually h] with s hs
      have h2 := hs B k x hx
      rw [hc, Pi.zero_apply, sub_zero] at h2
      exact (smul_eq_zero.1 h2).resolve_right hne
    · obtain ⟨B, hB, k, x, hx, hne, hc⟩ := key b hΓ.symm fun x hx => Matrix.ext fun i j =>
        congrFun (congrFun (hb x hx) i.succ) j.succ
      have h2 := (h B hB k x hx).comp t (contDiffAt_const.prodMk contDiffAt_id)
      have h3 : ContDiffAt ℝ ∞ (fun s => ρ s •
          starTwo a.metric (variation splitArcLink.complement p B) k x) t :=
        h2.congr_of_eventuallyEq (.of_forall fun s => by simp [hc])
      have h4 := (h3.inner ℝ (contDiffAt_const (c :=
        starTwo a.metric (variation splitArcLink.complement p B) k x))).div_const
          (‖starTwo a.metric (variation splitArcLink.complement p B) k x‖ ^ 2)
      refine h4.congr_of_eventuallyEq (.of_forall fun s => ?_)
      simp only [real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hne))]
  · obtain ⟨B, -, k, x, hx, hne, hc⟩ := key a rfl fun _ _ => rfl
    have h0 : starTwo a.metric (variation splitArcLink.complement a.perturbation B) k x = 0 := by
      rw [ha, variation_zero hU hV]
      simp [starTwo]
    have h1 := perturbation_ends h 0 B k (t := t) (x := x) hx
    rw [(hl _).1, (hl _).2, hc, h0] at h1
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, sub_zero, smul_eq_zero, ht, hne, or_self,
      imp_false, not_le] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · refine isFamilyBetween_cylinder (Finset.singleton_nonempty 0) a
      (f := fun τ t B => ρ (t - τ 0) * p B) (fun τ t => .const_mul hph _) (fun B hB k x _ => ?_)
      (fun τ c t => by simp [TranslationFamily.translate]) fun τ t ht => ?_
    · simp only [starTwo_variation_const_mul (hpt.hasDifferentiableGradient B hB).1]
      exact (h.comp (contDiff_snd.sub ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_fst))).smul
        contDiff_const
    · have h1 : ρ (t - τ 0) = 0 := by
        by_contra h1
        have h2 := h' _ h1
        rw [(hl τ).1, (hl τ).2] at ht
        exact ht ⟨by linarith [h2.1], by linarith [h2.2]⟩
      simp [h1, ha]

/-- A smooth function of the translations and the time that is `0` while one of the pieces of `I` is
in progress, and `1` at the distance one from all pieces. -/
def staticFactor {N : ℕ} (I : Finset (Fin N)) (τ : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∏ i ∈ I, (Real.smoothTransition (τ i - t) + Real.smoothTransition (t - τ i - 1))

/-- The properties of this function. -/
theorem staticFactor_spec {N : ℕ} (I : Finset (Fin N)) :
    (ContDiff ℝ ∞ fun q : (Fin N → ℝ) × ℝ => staticFactor I q.1 q.2) ∧ ∀ (τ : Fin N → ℝ) t,
      ((∃ i ∈ I, τ i ≤ t ∧ t ≤ τ i + 1) → staticFactor I τ t = 0) ∧
      (((∀ i ∈ I, t + 1 ≤ τ i) ∨ ∀ i ∈ I, τ i + 2 ≤ t) → staticFactor I τ t = 1) ∧
      ∀ τ' c, (∀ i ∈ I, τ' i = τ i + c) → staticFactor I τ' (t + c) = staticFactor I τ t := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  refine ⟨contDiff_prod fun i _ => ?_, fun τ t => ⟨fun ⟨i, hi, h1, h2⟩ =>
    Finset.prod_eq_zero hi ?_, fun h => Finset.prod_eq_one fun i hi => ?_, fun τ' c h =>
      Finset.prod_congr rfl fun i hi => ?_⟩⟩
  · have h1 : ContDiff ℝ ∞ fun q : (Fin N → ℝ) × ℝ => q.1 i :=
      (contDiff_apply ℝ ℝ i).comp contDiff_fst
    exact (hs.comp (h1.sub contDiff_snd)).add (hs.comp ((contDiff_snd.sub h1).sub contDiff_const))
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]
  · rcases h with h | h
    · rw [Real.smoothTransition.one_of_one_le (by linarith [h i hi]),
        Real.smoothTransition.zero_of_nonpos (by linarith [h i hi]), add_zero]
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith [h i hi]),
        Real.smoothTransition.one_of_one_le (by linarith [h i hi]), zero_add]
  · rw [h i hi, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

/-- A function on `ℝ × S³` that is `1` except for two bumps of length one half: one on the side
`re x > 1/2` of the sphere, which begins a quarter after the time `τ 0`, and one on the side
`re x < -1/2`, a quarter after the time `τ 1`. -/
def twoBumps (τ : Fin 2 → ℝ) (t : ℝ) (x : ℍ[ℝ]) : ℝ :=
  1 + ∑ i, endBump (t - τ i) * Real.smoothTransition (2 * (![1, -1] i * x.re) - 1)

/-- **Pieces that move.**  The cylinder over a link with auxiliary data, with a metric that is
stretched by two bumps in disjoint balls, is a family of cobordisms when the two bumps are
translated in time, and the perturbation of the link is switched off smoothly around them. -/
theorem isFamilyBetween_twoBumps {n : ℕ}
    {Γ : SphereLink n} {M : Form} (a : AuxData Γ M) :
    IsFamilyBetween Finset.univ Finset.univ_nonempty (cylinderSlices Γ 2)
      (fun τ t x => productGram (twoBumps τ t x • a.metric x))
      (fun τ t B => starTwo a.metric (variation Γ.complement
        (fun B => staticFactor Finset.univ τ t * a.perturbation B) B)) (fun _ _ => (0, M)) a a := by
  have hn (i j : Fin 2) (h : j ≠ i) (r : ℝ) :
      (![1, -1] : Fin 2 → ℝ) j * r = -((![1, -1] : Fin 2 → ℝ) i * r) := by
    fin_cases i <;> fin_cases j <;> simp_all
  set l := lower (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
  set u := upper (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
  have hl : ∀ τ i, l τ ≤ τ i := fun τ i => Finset.inf'_le τ (Finset.mem_univ i)
  have hu : ∀ τ i, τ i + 1 ≤ u τ := fun τ i =>
    add_le_add_left (Finset.le_sup' τ (Finset.mem_univ i)) 1
  have hb : ∀ s, s ≤ 0 ∨ 1 ≤ s → endBump s = 0 := by
    rintro s (hs | hs)
    · rw [endBump, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    · rw [endBump, Real.smoothTransition.zero_of_nonpos (x := 3 - 4 * s) (by linarith), mul_zero]
  obtain ⟨hfs, hf⟩ := staticFactor_spec (Finset.univ : Finset (Fin 2))
  have hb0 : ∀ s, 0 ≤ endBump s := fun s =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hre (i : Fin 2) : ContDiff ℝ ∞ fun x : ℍ[ℝ] => ![1, -1] i * x.re :=
    contDiff_const.mul (LinearMap.toContinuousLinearMap (IsLinearMap.mk' (fun q : ℍ[ℝ] => q.re)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩)).contDiff
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  -- while a piece is in progress the perturbation is zero, and otherwise the metric is that of `a`
  have hz {τ : Fin 2 → ℝ} {t : ℝ} (h : ∃ i, τ i < t ∧ t < τ i + 1) (B : Form) (k x) :
      starTwo a.metric (variation Γ.complement
        (fun B => staticFactor Finset.univ τ t * a.perturbation B) B) k x = 0 := by
    obtain ⟨i, h2, h3⟩ := h
    simp only [(hf τ t).1 ⟨i, Finset.mem_univ i, h2.le, h3.le⟩, zero_mul]
    rw [variation_zero Γ.isClosed_singularSet.isOpen_compl Γ.complement_eq_inter]
    simp [starTwo]
  have he {τ : Fin 2 → ℝ} {t : ℝ} (h : ¬∃ i, τ i < t ∧ t < τ i + 1) (x) : twoBumps τ t x = 1 := by
    push Not at h
    refine add_eq_left.2 (Finset.sum_eq_zero fun i _ => ?_)
    rw [hb _ ((le_or_gt t (τ i)).imp (fun h => by linarith) fun h' => by linarith [h i h']),
      zero_mul]
  -- the two balls
  let B (i : Fin 2) : Set ℍ[ℝ] := {x | ‖x‖ = 1 ∧ 1 / 2 ≤ (![1, -1] : Fin 2 → ℝ) i * x.re}
  have hd : ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)).PairwiseDisjoint B :=
    fun i _ j _ hij => Set.disjoint_left.2 fun x hi hj => by
      linarith [hi.2, hj.2, hn i j hij.symm x.re]
  -- off the ball of a piece its bump has no effect
  have h0 {i : Fin 2} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (h : x ∉ B i) :
      Real.smoothTransition (2 * (![1, -1] i * x.re) - 1) = 0 := by
    have h2 : (![1, -1] : Fin 2 → ℝ) i * x.re < 1 / 2 := not_le.1 fun h' => h ⟨hx, h'⟩
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have hm (τ : Fin 2 → ℝ) (t : ℝ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
      twoBumps τ t x = twoBumps 0 (movedTime B Finset.univ τ t x) x := by
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun i _ => ?_)
    by_cases hi : x ∈ B i
    · rw [movedTime_of_mem hd (Finset.mem_univ i) hi, Pi.zero_apply, sub_zero]
    · rw [h0 hx hi, mul_zero, mul_zero]
  have key {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (h : (t ≤ 0 ∨ 1 ≤ t) ∨ ∀ i ∈ Finset.univ, x ∉ B i) :
      productGram (twoBumps 0 t x • a.metric x) = productGram (a.metric x) := by
    have e : twoBumps 0 t x = 1 := add_eq_left.2 <| Finset.sum_eq_zero fun i hi => by
      rcases h with h | h
      · rw [Pi.zero_apply, sub_zero, hb t h, zero_mul]
      · rw [h0 hx (h i hi), mul_zero]
    rw [e, one_smul]
  have hp : IsProductOutsidePieces B Finset.univ Γ.linkCylinder
      fun t x => productGram (twoBumps 0 t x • a.metric x) :=
    ⟨a.metric, a.metric, fun _ _ hx => ⟨fun h => ⟨Iff.rfl, fun _ => key hx (h.imp_left .inl)⟩,
      fun h => ⟨Iff.rfl, fun _ => key hx (.inl (.inr h))⟩⟩⟩
  -- outside the times of the two bumps the metric is that of the link
  have h1 {τ : Fin 2 → ℝ} {t : ℝ} (ht : t ≤ l τ ∨ u τ ≤ t) (x : ℍ[ℝ]) :
      productGram (twoBumps τ t x • a.metric x) = productGram (a.metric x) := by
    have h : twoBumps τ t x = 1 := by
      refine add_eq_left.2 (Finset.sum_eq_zero fun i _ => ?_)
      rw [hb, zero_mul]
      exact ht.imp (fun h => by linarith [hl τ i]) fun h => by linarith [hu τ i]
    rw [h, one_smul]
  refine AuxData.isFamilyBetween_cylinder a a _ (fun τ => a.isAdmissible.2.2.1.warped ?_ fun t x =>
    ?_) (fun τ t ht => funext (h1 (.inl ht)))
    (fun τ t ht => funext (h1 (.inr ht)))
    ⟨B, fun i _ => isClosedBall_polar i, hd, hp, fun τ t x hx =>
      congrArg (fun r : ℝ => productGram (r • a.metric x)) (hm τ t hx.1)⟩ (fun τ t => ?_)
    (fun τ c t b k x _ => ?_) fun τ t => ?_
  · refine contDiff_const.add (ContDiff.sum fun i _ => ?_)
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => p.1 - τ i := contDiff_fst.sub contDiff_const
    exact ((hs.comp ((contDiff_const.mul h1).sub contDiff_const)).mul
      (hs.comp (contDiff_const.sub (contDiff_const.mul h1)))).mul
        (hs.comp ((contDiff_const.mul ((hre i).comp contDiff_snd)).sub contDiff_const))
  · exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hb0 _) (Real.smoothTransition.nonneg _))
  · by_cases ht : ∃ i, τ i < t ∧ t < τ i + 1
    · obtain ⟨i, h2, h3⟩ := id ht
      exact .inl ⟨⟨(hl τ i).trans_lt h2, h3.trans_le (hu τ i)⟩, fun B k x _ => hz ht B k x⟩
    · refine .inr ⟨a, _, funext fun x => ?_, .const_mul a.isAdmissible.2.2.2.1 _, fun h => ?_,
        fun h => ?_, fun _ _ _ _ => rfl⟩
      · rw [he ht, one_smul]
      · simp [(hf τ t).2.1 (.inl fun i _ => by linarith [hl τ i])]
      · simp [(hf τ t).2.1 (.inr fun i _ => by linarith [hu τ i])]
  · rw [(hf τ t).2.2 (TranslationFamily.translate Finset.univ c τ) c fun i hi => if_pos hi]
  · by_cases ht : ∃ i, τ i < t ∧ t < τ i + 1
    · obtain ⟨i, h2, h3⟩ := ht
      refine .inl ?_
      filter_upwards [(isOpen_lt (f := fun q : (Fin 2 → ℝ) × ℝ => q.1 i) (g := fun q => q.2)
        (by fun_prop) (by fun_prop)).mem_nhds h2, (isOpen_lt (f := fun q : (Fin 2 → ℝ) × ℝ => q.2)
          (g := fun q => q.1 i + 1) (by fun_prop) (by fun_prop)).mem_nhds h3] with q h4 h5 B k x _
      exact hz ⟨i, h4, h5⟩ B k x
    · refine .inr ⟨n, Γ, M, a, ⟨rfl, fun x _ => by simp only [he ht, one_smul]⟩,
        fun B hB k x _ => ?_⟩
      simp only [starTwo_variation_const_mul (a.isAdmissible.2.2.2.2.1 B hB).1]
      exact (hfs.smul contDiff_const).contDiffAt

/-- **The cube of resolutions.**  Between two vertices `u < v` of a cube of resolutions the
cobordism whose pieces, in the cylinders over the balls of the crossings at which `v` and `u`
differ, are cut out and glued back moved by the times `τ i` is a family of cobordisms.  The time has
exactly one critical point on each piece of its surfaces, which moves with the piece. -/
theorem isFamilyBetween_resolutionCube {D : Diagram.PD} {o : D.Orientation}
    (X : ResolutionCubeData D o) {v u : D.Crossing → Fin 2} (h : u < v) :
    let B := fun i => crossingBalls X.chart {i}
    let S := movedSurface B (differing v u) (hopfSurface (X.surface v u h.le).carrier (X.ball u))
    let W := fun τ => sliceComplement (S τ) (X.cobordism v u h.le).sheet
    let G := movedGram B (differing v u) (X.cobordism v u h.le).metric
    ∃ P A₀, ∃ x : D.Crossing → ℍ[ℝ],
      IsFamilyBetween (differing v u) (differing_nonempty h) W G P A₀ (X.aux v) (X.aux u) ∧
      ∀ τ, (∃ P' s₁ s₀, IsSingularCobordism (W τ) (G τ) P' (A₀ τ) (S τ) s₁ s₀ (X.aux v)
          (X.aux u)) ∧
        ∀ p, IsTimeCritical (S τ) p ↔ ∃ i ∈ differing v u, p = (τ i + 1 / 2, x i) := by
  obtain ⟨ψ, hψ⟩ := FurtherProofs.SingularCube.exists_isPartition (differing_nonempty h)
    (fun i _ => FurtherProofs.SingularCube.isClosed_crossingBall X i)
    (FurtherProofs.SingularCube.pairwiseDisjoint_pieceBall X _)
  obtain ⟨hfs, hf⟩ := staticFactor_spec (differing v u)
  refine ⟨_, _, _, FurtherProofs.SingularCube.isFamilyBetween_pair X h hψ
    (f := fun τ t B => staticFactor (differing v u) τ t *
      (X.aux (sliceVertex v u τ t)).perturbation B)
    ⟨fun τ t => Submodule.subset_span (.const_mul (X.aux _).isAdmissible.2.2.2.1 _), fun s => ?_,
      fun τ τ' c t hc => ?_, fun τ t ht => ?_, fun τ t ht => ?_⟩, fun τ =>
      ⟨⟨_, _, _, FurtherProofs.SingularCube.isSingularCobordism_pair X h hψ τ⟩,
        FurtherProofs.SingularCube.isTimeCritical_movedSurface_iff X h τ⟩⟩
  · obtain ⟨F, C, hF, -⟩ := (X.aux s).isAdmissible.2.2.2.1
    refine ⟨F, C, hF, fun q => staticFactor (differing v u) q.1 q.2, 0, ⟨hfs, contDiff_const⟩,
      fun τ t => ⟨fun hs => ⟨?_, rfl⟩, fun _ => rfl, fun _ hs B _ => ?_⟩⟩
    · simp only [IsStatic, not_forall, not_or, not_le] at hs
      obtain ⟨i, hi, h1, h2⟩ := hs
      exact (hf τ t).1 ⟨i, hi, h1.le, h2.le⟩
    · subst hs; simp
  · have e : sliceVertex v u τ' (t + c) = sliceVertex v u τ t := funext fun i => by
      by_cases hi : i ∈ differing v u
      · simp [sliceVertex, hc i hi]
      · have e : v i = u i := by simpa [differing] using hi
        rw [sliceVertex, sliceVertex, e, ite_self, ite_self]
    rw [e, (hf τ t).2.2 τ' c hc]
  · rw [FurtherProofs.SingularCube.sliceVertex_of_le fun i hi => by linarith [ht i hi]]
    simp [(hf τ t).2.1 (.inl ht)]
  · rw [FurtherProofs.SingularCube.sliceVertex_of_lt fun i hi => by linarith [ht i hi]]
    simp [(hf τ t).2.1 (.inr ht)]

/-- **The families of metrics of a cube.**  The families of metrics `G_vu` between two vertices,
with singular bundle data and perturbations of the ends over them, are families of cobordisms. -/
theorem isFamilyBetween_of_isFamilyStructure {v u : Fin N → Fin 2} (h : u < v)
    {B : Fin N → Set ℍ[ℝ]} {S : Set (ℝ × ℍ[ℝ])} {g : Gram4} (hS : IsFamilyStructure v u B S g)
    {n₁ n₀ : ℕ} {Γ₁ : SphereLink n₁} {Γ₀ : SphereLink n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
    {a₀ : AuxData Γ₀ M₀} {P : (Fin N → ℝ) → ℝ → Form → Form} {A₀ : (Fin N → ℝ) → PairPath} :
    let I := differing v u
    let W := fun τ => sliceComplement (movedSurface B I S τ) Γ₀.arcCylinder
    (∀ τ : parameterSpace I, IsSingularCobordism (W τ) (movedGram B I g τ) (P τ) (A₀ τ)
        (movedSurface B I S τ) (lower I (differing_nonempty h) τ)
        (upper I (differing_nonempty h) τ) a₁ a₀) →
      (∀ τ c t b k, ∀ x ∈ W τ t,
        P (TranslationFamily.translate I c τ) (t + c) b k x = P τ t b k x) →
      (∀ τ t, TranslationFamily.IsSmoothTermAt W (movedGram B I g) P τ t) →
      IsFamilyBetween I (differing_nonempty h) W (movedGram B I g) P A₀ a₁ a₀ := by
  intro I W hP hm hs
  have h0 : movedGram B I g 0 = g := funext₂ fun t x => by simp [movedGram, movedTime]
  obtain ⟨-, ⟨hB, hd⟩, hp, σ, b, hb, hσ⟩ := hS
  refine ⟨B, S, ⟨hB, hd, by rwa [h0]⟩, .inl ⟨σ, b, fun i hi => (hb i hi).1, fun τ p => ?_⟩,
    fun τ => ⟨rfl, fun _ _ _ => by rw [h0]⟩,
    fun τ => ⟨P τ, hP τ, fun t => .inl fun _ _ _ _ => rfl⟩, hm, hs⟩
  simpa using (hσ (τ + σ)).2 p

/-- **Saddles that move.**  There is a family of cobordisms of two pieces with one saddle each that
are translated against each other: that of the vertices `(1, 1)` and `(0, 0)` of the cube of
resolutions of a diagram with two crossings. -/
theorem exists_isFamilyBetween_saddles : ∃ (n₁ n₀ : ℕ) (Γ₁ : SphereLink n₁) (Γ₀ : SphereLink n₀)
    (M₁ M₀ : Form) (a₁ : AuxData Γ₁ M₁) (a₀ : AuxData Γ₀ M₀) (S : (Fin 2 → ℝ) → Set (ℝ × ℍ[ℝ]))
    (W : (Fin 2 → ℝ) → ℝ → Set ℍ[ℝ]) (G : (Fin 2 → ℝ) → Gram4)
    (P : (Fin 2 → ℝ) → ℝ → Form → Form) (A₀ : (Fin 2 → ℝ) → PairPath) (x : Fin 2 → ℍ[ℝ]),
      IsFamilyBetween Finset.univ Finset.univ_nonempty W G P A₀ a₁ a₀ ∧
        ∀ τ, (∃ P' s₁ s₀, IsSingularCobordism (W τ) (G τ) P' (A₀ τ) (S τ) s₁ s₀ a₁ a₀) ∧
          ∀ p, IsTimeCritical (S τ) p ↔ ∃ i, p = (τ i + 1 / 2, x i) := by
  obtain ⟨L, hL⟩ := Braid.ClosedBraid.exists_isClosedBraid (n := 2) [(0, true), (0, true)]
  obtain ⟨X⟩ := FurtherProofs.SingularCube.nonempty_resolutionCubeData hL.isDiagramOf.toSphere
  have h : (fun _ => 0 : Fin 2 → Fin 2) < fun _ => 1 :=
    Pi.lt_def.2 ⟨fun _ => zero_le_one, 0, zero_lt_one⟩
  obtain ⟨P, A₀, x, hF, hS⟩ := isFamilyBetween_resolutionCube X h
  have hu : differing (fun _ : Fin 2 => 1) (fun _ => 0) = Finset.univ := by decide
  have key {I : Finset (Fin 2)} (hI : I.Nonempty) (e : I = Finset.univ) {n₁ n₀ : ℕ}
      {Γ₁ : SphereLink n₁} {Γ₀ : SphereLink n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
      {a₀ : AuxData Γ₀ M₀} {W G P A₀} (h : IsFamilyBetween I hI W G P A₀ a₁ a₀) :
      IsFamilyBetween Finset.univ Finset.univ_nonempty W G P A₀ a₁ a₀ := by
    subst e
    exact h
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, P, A₀, x, key _ hu hF, fun τ => ⟨(hS τ).1,
    fun p => ((hS τ).2 p).trans ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩,
      fun ⟨i, h⟩ => ⟨i, (Finset.ext_iff.1 hu i).2 (Finset.mem_univ i), h⟩⟩⟩⟩

end Families

section Families

variable {N : ℕ} {I : Finset (Fin N)} (hI : I.Nonempty)

variable {hI} {W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ]} {G : (Fin N → ℝ) → Gram4}
  {P : (Fin N → ℝ) → ℝ → Form → Form} {A₀ : (Fin N → ℝ) → PairPath} {n₁ n₀ : ℕ} {Γ₁ : SphereLink n₁}
  {Γ₀ : SphereLink n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀}

/-- The slices and the metrics of a family move in time with pieces in disjoint balls, and do not
change elsewhere. -/
private theorem exists_moving_balls (h : IsFamilyBetween I hI W G P A₀ a₁ a₀) :
    ∃ B : Fin N → Set ℍ[ℝ], (I : Set (Fin N)).PairwiseDisjoint B ∧
      ∀ (τ τ' : Fin N → ℝ) (t t' : ℝ), ∀ x ∈ W τ t,
        (∀ i ∈ I, x ∈ B i → t' - τ' i = t - τ i) → x ∈ W τ' t' ∧ G τ' t' x = G τ t x := by
  obtain ⟨B, hd, -, hB⟩ := exists_pieces h
  refine ⟨B, hd, fun τ τ' t t' x hx hx' => ?_⟩
  obtain ⟨s, hs, hs'⟩ : ∃ s, ((∃ i ∈ I, x ∈ B i ∧ s = t - τ i) ∨ ∀ i ∈ I, x ∉ B i) ∧
      ((∃ i ∈ I, x ∈ B i ∧ s = t' - τ' i) ∨ ∀ i ∈ I, x ∉ B i) := by
    by_cases hxB : ∃ i ∈ I, x ∈ B i
    · obtain ⟨i, hi, hxi⟩ := hxB
      exact ⟨_, .inl ⟨i, hi, hxi, rfl⟩, .inl ⟨i, hi, hxi, (hx' i hi hxi).symm⟩⟩
    · have h1 : ∀ i ∈ I, x ∉ B i := fun i hi h => hxB ⟨i, hi, h⟩
      exact ⟨0, .inr h1, .inr h1⟩
  obtain ⟨h1, h2⟩ := hB x τ t s hs
  obtain ⟨h3, h4⟩ := hB x τ' t' s hs'
  have h5 := h3.2 (h1.1 hx)
  exact ⟨h5, (h4 h5).trans (h2 hx).symm⟩

/-- Simultaneous translations carry the metrics of a family along. -/
private theorem gram_translate (h : IsFamilyBetween I hI W G P A₀ a₁ a₀) (τ : Fin N → ℝ) (c t : ℝ)
    {x : ℍ[ℝ]} (hx : x ∈ W τ t) :
    G (TranslationFamily.translate I c τ) (t + c) x = G τ t x := by
  obtain ⟨B, -, hB⟩ := exists_moving_balls h
  refine (hB τ (TranslationFamily.translate I c τ) t (t + c) x hx fun i hi _ => ?_).2
  rw [show TranslationFamily.translate I c τ i = τ i + c from if_pos hi]
  ring

/-- **Perturbations live on cylinders.**  Where the metric is no product the equation is not
perturbed in the whole slice. -/
theorem perturbation_eq_zero (h : IsFamilyBetween I hI W G P A₀ a₁ a₀) (τ : parameterSpace I)
    {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ W τ t) (hG : ∀ g, G τ t x ≠ productGram g) (B : Form) (k : Fin 3)
    {y : ℍ[ℝ]} (hy : y ∈ W τ t) : P τ t B k y = 0 := by
  obtain ⟨_, _, -, -, -, h, -⟩ := h
  obtain ⟨P', hS, h⟩ := h τ
  rcases h t with h | ⟨-, n, Γ, M, a, -, f, -, h⟩
  · rw [h B k y hy]
    obtain ⟨R, f₁, f₀, ⟨-, hW⟩, -, -, hS⟩ := hS
    rw [hW] at hx hy
    refine (hS t).2.2 (not_le.1 fun ht => ?_) (not_le.1 fun ht => ?_) B k y (hW ▸ hy)
    · have h1 := (hS t).1 ht
      exact hG _ (h1.2.2 x (slice_eq h1 ▸ hx)).1.1
    · have h1 := (hS t).2.1 ht
      exact hG _ (h1.2.2 x (slice_eq h1 ▸ hx)).1.1
  · exact absurd (h x hx).1 (hG _)

/-- The derivative of a function with finitely many values is zero. -/
private theorem deriv_eq_zero_of_finite {f : ℝ → ℝ} (hf : (Set.range f).Finite) (s : ℝ) :
    deriv f s = 0 := by
  by_cases h : DifferentiableAt ℝ f s
  · have hc : IsClosed (Set.range f \ {f s}) := (hf.subset Set.sdiff_subset).isClosed
    have h1 : f =ᶠ[𝓝 s] fun _ => f s :=
      (h.continuousAt.eventually (hc.isOpen_compl.eventually_mem
        fun h => h.2 (Set.mem_singleton _))).mono fun r hr =>
          not_not.1 fun h => hr ⟨⟨r, rfl⟩, h⟩
    rw [h1.deriv_eq, deriv_const]
  · exact deriv_zero_of_not_differentiableAt h

/-- **A smooth family of metrics.**  The map `(t, x) ↦ (t + h x, x)` pulls a product metric
`dt² + g` back to `(dt + dh)² + g`.  The metrics of a family of cobordisms, pulled back to one
cobordism, depend smoothly on the parameter. -/
theorem exists_contDiff_pullback :
    (∀ (h : ℍ[ℝ] → ℝ) (g : Gram) (t : ℝ) (x : ℍ[ℝ]) (k l : Fin 3),
      pullback h (fun _ y => productGram (g y)) t x 0 0 = 1 ∧
        pullback h (fun _ y => productGram (g y)) t x 0 l.succ = frameDeriv l h x ∧
        pullback h (fun _ y => productGram (g y)) t x k.succ l.succ =
          frameDeriv k h x * frameDeriv l h x + g x k l) ∧
    ∀ {n₁ n₀ N : ℕ} {Γ₁ : SphereLink n₁} {Γ₀ : SphereLink n₀} {M₁ M₀} {a₁ : AuxData Γ₁ M₁}
      {a₀ : AuxData Γ₀ M₀} {I : Finset (Fin N)} {hI W G P A₀},
      IsFamilyBetween I hI W G P A₀ a₁ a₀ →
      ∃ χ : Fin N → ℍ[ℝ] → ℝ, ∀ (τ : parameterSpace I) t, ∀ x ∈ W τ t, ∀ μ ν, ContDiff ℝ ∞
        fun v : parameterSpace I => pullback (displacement χ v) (G (τ + v)) t x μ ν := by
  refine ⟨fun h g t x k l => ?_, fun {n₁ n₀ N Γ₁ Γ₀ M₁ M₀ a₁ a₀ I hI W G P A₀} h => ?_⟩
  · have e : productGram (g x) = !![1, 0, 0, 0; 0, g x 0 0, g x 0 1, g x 0 2;
        0, g x 1 0, g x 1 1, g x 1 2; 0, g x 2 0, g x 2 1, g x 2 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    simp only [pullback, FurtherProofs.SingularCobordism.updateRow_eq_shear, e]
    refine ⟨?_, ?_, ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_four]
    · fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
    · fin_cases k <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  obtain ⟨B, hd, hB⟩ := exists_moving_balls h
  obtain ⟨χ, h1, h0⟩ : ∃ χ : Fin N → ℍ[ℝ] → ℝ,
      (∀ i ∈ I, ∀ y ∈ B i, ∀ v : Fin N → ℝ, displacement χ v y = v i) ∧
        ∀ y : ℍ[ℝ], (∀ i ∈ I, y ∉ B i) → ∀ v : Fin N → ℝ, displacement χ v y = 0 := by
    classical
    refine ⟨fun i y => if i ∈ I ∧ y ∈ B i then 1 else 0, fun i hi y hy v =>
      displacement_eq (if_pos ⟨hi, hy⟩) (fun j hj => if_neg fun h =>
        Set.disjoint_left.1 (hd h.1 hi hj) h.2 hy) v, fun y hy v => ?_⟩
    have h' : ∀ i, ¬(i ∈ I ∧ y ∈ B i) := fun i h => hy i h.1 h.2
    simp [displacement, h']
  refine ⟨χ, fun τ t x hx μ ν => ?_⟩
  have hr (v : parameterSpace I) (y : ℍ[ℝ]) :
      displacement χ v y ∈ insert 0 (Set.range v.1) := by
    by_cases hy : ∃ i ∈ I, y ∈ B i
    · obtain ⟨i, hi, hy⟩ := hy
      exact Set.mem_insert_of_mem _ ⟨i, (h1 i hi y hy v.1).symm⟩
    · exact Set.mem_insert_iff.2 (.inl (h0 y (fun i hi h => hy ⟨i, hi, h⟩) v.1))
  have hf (v : parameterSpace I) (k : Fin 3) : frameDeriv k (displacement χ v) x = 0 := by
    refine deriv_eq_zero_of_finite (((Set.finite_range v.1).insert 0).subset ?_) 0
    rintro _ ⟨s, rfl⟩
    exact hr v _
  have h2 : (1 : Matrix (Fin 4) (Fin 4) ℝ).updateRow 0 (Fin.cons 1 fun _ => 0) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have e (v : parameterSpace I) : pullback (displacement χ v) (G (τ + v)) t x = G τ t x := by
    simp only [pullback, hf v, h2, Matrix.transpose_one, one_mul, mul_one]
    refine (hB τ.1 (τ.1 + v.1) t (t + displacement χ v x) x hx fun i hi hxi => ?_).2
    rw [h1 i hi x hxi, Pi.add_apply]
    ring
  simp only [e]
  exact contDiff_const

/-- **The quotient by translations.**  Every vector of translations is normalised after exactly one
simultaneous translation.  Over a family of cobordisms these act on the solutions: a connection
solves the equation at `τ` exactly where the translated one solves it at the translated
parameter. -/
theorem equation_translate :
    (∀ {N : ℕ} {I : Finset (Fin N)}, I.Nonempty → ∀ {τ : Fin N → ℝ}, (∀ i, i ∉ I → τ i = 0) →
      ∃! c : ℝ, TranslationFamily.translate I c τ ∈ parameterSpace I) ∧
    ∀ {n₁ n₀ N : ℕ} {Γ₁ : SphereLink n₁} {Γ₀ : SphereLink n₀} {M₁ M₀} {a₁ : AuxData Γ₁ M₁}
      {a₀ : AuxData Γ₀ M₀} {I : Finset (Fin N)} {hI W G P A₀},
      IsFamilyBetween I hI W G P A₀ a₁ a₀ →
      ∀ (c : ℝ) (τ : Fin N → ℝ) (A : PairPath) (t : ℝ) (k : Fin 3), ∀ x ∈ W τ t,
        TranslationFamily.equation (G (TranslationFamily.translate I c τ))
            (fun r => P (TranslationFamily.translate I c τ) r (A (r - c)).2) (fun s => A (s - c))
            (t + c) k x =
          TranslationFamily.equation (G τ) (fun r => P τ r (A r).2) A t k x := by
  refine ⟨fun hI _ => existsUnique_translate_mem hI,
    fun {n₁ n₀ N Γ₁ Γ₀ M₁ M₀ a₁ a₀ I hI W G P A₀} h c τ A t k x hx => ?_⟩
  have hE : ∀ j, curvatureElectric (fun s => A (s - c)) (t + c) j x = curvatureElectric A t j x :=
    fun j => by
      have hd : deriv (fun s => (A (s - c)).2 j x) (t + c) = deriv (fun s => (A s).2 j x) t := by
        rw [deriv_comp_sub_const (f := fun s => (A s).2 j x), add_sub_cancel_right]
      simp only [curvatureElectric, hd, add_sub_cancel_right]
  have hG := gram_translate h τ c t hx
  have hP : ∀ b j, P (TranslationFamily.translate I c τ) (t + c) b j x = P τ t b j x := by
    obtain ⟨_, _, -, -, -, -, hP, -⟩ := h
    exact fun b j => hP τ c t b j x hx
  simp only [TranslationFamily.equation, selfDualPart, starElectric, hG, hE, hP,
    add_sub_cancel_right]

/-- **What fails.**  Data with a metric that changes in time, but which no translation moves, are no
family of cobordisms. -/
theorem not_isFamilyBetween_of_ne {V : ℝ → Set ℍ[ℝ]} {g : Gram4} {t t' : ℝ} {x : ℍ[ℝ]}
    (hx : x ∈ V t) (hg : g t' x ≠ g t x) :
    ¬IsFamilyBetween I hI (fun _ => V) (fun _ => g) P A₀ a₁ a₀ := fun h => hg <| by
  have h2 := gram_translate h 0 (t' - t) t hx
  rwa [add_sub_cancel] at h2

/-- **What fails.**  When several pieces can be translated, a cobordism that only moves as a whole,
with their centre of mass, is no family unless it is constant in time. -/
theorem not_isFamilyBetween_of_rigid (h1 : 1 < I.card) {V : ℝ → Set ℍ[ℝ]} {g : Gram4} {t t' : ℝ}
    {x : ℍ[ℝ]} (hx : x ∈ V t) (hg : g t' x ≠ g t x) :
    ¬IsFamilyBetween I hI (fun τ t => V (t - (∑ i, τ i) / I.card))
      (fun τ t => g (t - (∑ i, τ i) / I.card)) P A₀ a₁ a₀ := by
  intro h
  obtain ⟨B, hd, hB⟩ := exists_moving_balls h
  obtain ⟨i, hi, hxi⟩ : ∃ i ∈ I, ∀ j ∈ I, x ∈ B j → j = i := by
    by_cases hxB : ∃ i ∈ I, x ∈ B i
    · obtain ⟨i, hi, hxi⟩ := hxB
      exact ⟨i, hi, fun j hj hxj => by_contra fun hji =>
        Set.disjoint_left.1 (hd hj hi hji) hxj hxi⟩
    · obtain ⟨i, hi⟩ := id hI
      exact ⟨i, hi, fun j hj hxj => (hxB ⟨j, hj, hxj⟩).elim⟩
  obtain ⟨j, hj, hij⟩ := Finset.exists_mem_ne h1 i
  let v : parameterSpace I := ⟨Pi.single i (t' - t) - Pi.single j (t' - t), fun k hk => by
    simp [Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi hk).symm,
      Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj hk).symm], by simp⟩
  have hv : v.1 i = t' - t := by simp [v, Pi.single_eq_of_ne hij.symm]
  have hs : ∑ k, v.1 k = 0 := v.2.2
  have h2 := (hB 0 v.1 t t' x (by simpa using hx) fun k hk hxk => by
    rw [hxi k hk hxk, hv, Pi.zero_apply]
    ring).2
  exact hg (by simpa [hs] using h2)

end Families

/-! ### Solutions -/

section Cobordism

variable {n₁ n₀ : ℕ} {Γ₁ : SphereLink n₁} {Γ₀ : SphereLink n₀} {T : Set (ℝ × ℍ[ℝ])} {M₁ M₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} (c : CobordismData T a₁ a₀)

/-- The connection that joins two connections of the configuration spaces is smooth. -/
theorem isSmoothSection_reference {β₁ β₀ : Form}
    (h₁ : β₁ ∈ configurationSpace Γ₁.complement a₁.metric M₁)
    (h₀ : β₀ ∈ configurationSpace Γ₀.complement a₀.metric M₀) :
    IsSmoothSection c.complement fun t =>
      restrict (c.complement t) (SingularInstanton.reference c.model M₁ M₀ β₁ β₀ t) := by
  obtain ⟨hm1, hm2, hm3⟩ := c.isSingularModelAlong.1
  have hcut : ∀ {n : ℕ} {Γ : SphereLink n}
      {f : ℍ[ℝ] → ℍ[ℝ]} {s : ℝ → ℝ} {p : ℝ × ℍ[ℝ]}, SmoothOn f Γ.complement → ContDiff ℝ ∞ s →
      (‖p.2‖⁻¹ • p.2 ∈ Γ.complement ∨ s =ᶠ[𝓝 p.1] 0) →
      ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => s q.1 • f (‖q.2‖⁻¹ • q.2)) p :=
    fun {n Γ f s p} hf hs hp => by
      rcases hp with hp | hp
      · exact (hs.comp contDiff_fst).contDiffAt.smul (hf.contDiffAt_cylinder
          Γ.isClosed_singularSet.isOpen_compl Γ.complement_eq_inter p hp)
      · refine (contDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
        filter_upwards [continuousAt_fst.eventually hp] with q hq
        simp [hq]
  have hcase : ∀ p : ℝ × ℍ[ℝ], ‖p.2‖⁻¹ • p.2 ∈ c.complement p.1 →
      (‖p.2‖⁻¹ • p.2 ∈ Γ₁.complement ∨ (fun t => Real.smoothTransition (-t)) =ᶠ[𝓝 p.1] 0) ∧
        (‖p.2‖⁻¹ • p.2 ∈ Γ₀.complement ∨ (fun t => Real.smoothTransition (t - 1)) =ᶠ[𝓝 p.1] 0) :=
    fun p hp => by
      constructor
      · rcases le_or_gt p.1 0 with h | h
        · exact Or.inl (c.complement_of_nonpos h ▸ hp)
        · exact Or.inr ((eventually_gt_nhds h).mono fun t ht =>
            Real.smoothTransition.zero_of_nonpos (by linarith))
      · rcases le_or_gt 1 p.1 with h | h
        · exact Or.inl (c.complement_of_one_le h ▸ hp)
        · exact Or.inr ((eventually_lt_nhds h).mono fun t ht =>
            Real.smoothTransition.zero_of_nonpos (by linarith))
  refine ⟨hm1.congr fun p hp => ?_, fun a => ?_, fun t x => ?_⟩
  · simp [restrict, SingularInstanton.reference]
  · have hs₁ : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (-t) :=
      Real.smoothTransition.contDiff.comp contDiff_neg
    have hs₀ : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (t - 1) :=
      Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
    refine ((hm2 a).add fun p hp => ((hcut (h₁.2.1 a) hs₁ (hcase p hp).1).add
      (hcut (h₀.2.1 a) hs₀ (hcase p hp).2)).contDiffWithinAt).congr fun p hp => ?_
    simp only [restrict, Set.indicator_of_mem (show ‖p.2‖⁻¹ • p.2 ∈ c.complement p.1 from hp)]
    simp [SingularInstanton.reference]
  · refine ⟨?_, fun hx => by simp [restrict, hx], fun a => ⟨?_, fun hx => by simp [restrict, hx]⟩⟩
    · have := (hm3 t x).1
      simpa [restrict, SingularInstanton.reference] using this
    · by_cases hx : x ∈ c.complement t
      · have e := ((hm3 t x).2.2 a).1
        have e₁ : (Real.smoothTransition (-t) • (β₁ - M₁) a x).re = 0 := by
          rcases le_or_gt t 0 with h | h
          · have := (h₁.2.2.1 x (c.complement_of_nonpos h ▸ hx)).2 a
            rw [Quaternion.re_smul, show ((β₁ - M₁) a x).re = 0 from this, smul_zero]
          · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
            rfl
        have e₀ : (Real.smoothTransition (t - 1) • (β₀ - M₀) a x).re = 0 := by
          rcases le_or_gt 1 t with h | h
          · have := (h₀.2.2.1 x (c.complement_of_one_le h ▸ hx)).2 a
            rw [Quaternion.re_smul, show ((β₀ - M₀) a x).re = 0 from this, smul_zero]
          · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
            rfl
        simp only [restrict, Set.indicator_of_mem hx] at e ⊢
        rw [show (SingularInstanton.reference c.model M₁ M₀ β₁ β₀ t).2 a x = (c.model t).2 a x +
          (Real.smoothTransition (-t) • (β₁ - M₁) a x +
            Real.smoothTransition (t - 1) • (β₀ - M₀) a x) from rfl,
          Quaternion.re_add, Quaternion.re_add, e, e₁, e₀, add_zero, add_zero]
      · simp [restrict, hx]

end Cobordism

/-! ### One cobordism as a family -/

/-- The only normalised translation of one piece is zero. -/
theorem subsingleton_parameterSpace {N : ℕ} (i : Fin N) : Subsingleton (parameterSpace {i}) := by
  rw [parameterSpace_singleton]
  infer_instance

section OnePiece

variable {n₁ n₀ : ℕ} {Γ₁ : SphereLink n₁} {Γ₀ : SphereLink n₀} {T : Set (ℝ × ℍ[ℝ])} {M₁ M₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} (c : CobordismData T a₁ a₀)

/-- The family of one piece `i` with the slices `W`, the metrics `G`, the perturbation terms `P` and
the model connections `A₀` is the cobordism with the data `c`, moved in time: at the only normalised
translation it has the data `c`. -/
structure IsPieceFamily {N : ℕ} (i : Fin N)
    (W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ]) (G : (Fin N → ℝ) → Gram4)
    (P : (Fin N → ℝ) → ℝ → Form → Form) (A₀ : (Fin N → ℝ) → PairPath) : Prop where
  isFamilyBetween : IsFamilyBetween {i} (Finset.singleton_nonempty i) W G P A₀ a₁ a₀
  slices : W 0 = c.complement
  gram : G 0 = c.metric
  term : P 0 = c.perturbation
  model : A₀ 0 = c.model

/-- The data `c` on a cobordism are those of one piece in the closed ball `B`: outside the part over
`B` the surface and the metric are products, the sheet is the cylinder over the arc, and the time
has one critical point on the surface, over `B`, or none. -/
def IsPieceOver (B : Set ℍ[ℝ]) : Prop :=
  IsClosedBall B ∧ IsProductOutsidePieces (fun _ : Fin 1 => B) Finset.univ T c.metric ∧
    c.complement = sliceComplement T Γ₀.arcCylinder ∧
      ((∃ p : ℝ × ℍ[ℝ], p.2 ∈ B ∧ ∀ q, IsTimeCritical T q ↔ q = p) ∨ ∀ q, ¬IsTimeCritical T q)

/-- What depends on the time, moved by the translation of the piece `i`. -/
def movedPiece {α : Type*} (F : ℝ → α) {N : ℕ} (i : Fin N) (τ : Fin N → ℝ) : ℝ → α := fun t =>
  F (t - τ i)

/-- For one piece the only normalised translation is zero. -/
theorem movedPiece_eq {α : Type*} (F : ℝ → α) {N : ℕ} (i : Fin N) (τ : parameterSpace {i}) :
    movedPiece F i τ = F := by
  have hτ : τ.1 = 0 := (Submodule.eq_bot_iff _).1 (parameterSpace_singleton i) τ.1 τ.2
  funext t
  simp [movedPiece, hτ]

/-- The times of one normalised piece. -/
theorem lower_upper_singleton {N : ℕ} (i : Fin N) (τ : parameterSpace {i}) :
    lower {i} (Finset.singleton_nonempty i) τ = 0 ∧
      upper {i} (Finset.singleton_nonempty i) τ = 1 := by
  have hτ : τ.1 = 0 := (Submodule.eq_bot_iff _).1 (parameterSpace_singleton i) τ.1 τ.2
  simp [lower, upper, hτ]

/-- Moved in time with the piece, the perturbation terms of a cobordism vary smoothly. -/
private theorem isSmoothTermAt_movedPiece {N : ℕ} (i : Fin N) (τ : Fin N → ℝ) (t : ℝ) :
    TranslationFamily.IsSmoothTermAt (movedPiece c.complement i) (movedPiece c.metric i)
      (movedPiece c.perturbation i) τ t := by
  have hr : ContDiff ℝ ∞ fun q : (Fin N → ℝ) × ℝ => q.2 - q.1 i :=
    contDiff_snd.sub ((contDiff_apply ℝ ℝ i).comp contDiff_fst)
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hn {U : Set ℝ} (hU : IsOpen U) (h : t - τ i ∈ U) : ∀ᶠ q in 𝓝 (τ, t), q.2 - q.1 i ∈ U :=
    hr.continuous.continuousAt.eventually (hU.mem_nhds h)
  have hc {s : (Fin N → ℝ) × ℝ → ℝ} (h : ContDiff ℝ ∞ s) (g : Gram) (ν ν' : Form) (k x) :
      ContDiffAt ℝ ∞ (fun q => starTwo g (endCutoff (s q) • ν + endBump (s q) • ν') k x)
        (τ, t) := by
    have h1 : ContDiff ℝ ∞ fun q => endCutoff (s q) :=
      hs.comp ((contDiff_const.mul h).sub contDiff_const)
    have h2 : ContDiff ℝ ∞ fun q => endBump (s q) :=
      (hs.comp ((contDiff_const.mul h).sub contDiff_const)).mul
        (hs.comp (contDiff_const.sub (contDiff_const.mul h)))
    simp only [starTwo, Pi.add_apply, Pi.smul_apply]
    fun_prop
  rcases lt_or_ge (t - τ i) 0 with h1 | h1
  · refine .inr ⟨n₁, Γ₁, M₁, a₁, ⟨c.complement_of_nonpos h1.le, fun x hx => ?_⟩,
      fun B _ k x _ => ?_⟩
    · exact c.metric_ends.1 _ h1.le x hx.1 fun j θ h =>
        hx.2.1 ((c.mem_iff_of_nonpos _ h1.le x).2 ⟨j, θ, h⟩)
    · refine (hc hr.neg a₁.metric (variation Γ₁.complement a₁.perturbation B)
        (variation Γ₁.complement c.secondary₁ B) k x).congr_of_eventuallyEq ?_
      filter_upwards [hn isOpen_Iio h1] with q hq
      exact congrFun (congrFun (if_pos (le_of_lt hq)) k) x
  rcases lt_or_ge 1 (t - τ i) with h2 | h2
  · refine .inr ⟨n₀, Γ₀, M₀, a₀, ⟨c.complement_of_one_le h2.le, fun x hx => ?_⟩,
      fun B _ k x _ => ?_⟩
    · exact c.metric_ends.2 _ h2.le x hx.1 fun j θ h =>
        hx.2.1 ((c.mem_iff_of_one_le _ h2.le x).2 ⟨j, θ, h⟩)
    · refine (hc (hr.sub (contDiff_const (c := (1 : ℝ)))) a₀.metric
        (variation Γ₀.complement a₀.perturbation B) (variation Γ₀.complement c.secondary₀ B)
          k x).congr_of_eventuallyEq ?_
      filter_upwards [hn isOpen_Ioi h2] with q hq
      exact congrFun (congrFun ((if_neg (not_le.2 (one_pos.trans hq))).trans
        (if_pos (le_of_lt hq))) k) x
  · refine .inl ?_
    have hb {s : ℝ} (h : s ≤ 1 / 4) : endCutoff s = 0 ∧ endBump s = 0 := by
      rw [endCutoff, endBump, Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.zero_of_nonpos (x := 4 * s - 1) (by linarith), zero_mul]
      exact ⟨rfl, rfl⟩
    filter_upwards [hn (isOpen_Ioo (a := -(1 / 4)) (b := 5 / 4)) ⟨by linarith, by linarith⟩]
      with q hq B k x _
    change endPerturbation _ _ _ _ _ _ _ _ (q.2 - q.1 i) B k x = 0
    have h3 := hb (s := -(q.2 - q.1 i)) (by linarith [hq.1])
    have h4 := hb (s := q.2 - q.1 i - 1) (by linarith [hq.2])
    rw [endPerturbation, h3.1, h3.2, h4.1, h4.2]
    split_ifs <;> simp [starTwo]

/-- **One cobordism as a family.**  The data on a cobordism with one piece in a closed ball, moved
in time as this piece, are a family of cobordisms between its ends. -/
theorem isFamilyBetween_cobordismData {N : ℕ} (i : Fin N) {B : Set ℍ[ℝ]} (hB : IsPieceOver c B) :
    IsFamilyBetween {i} (Finset.singleton_nonempty i) (movedPiece c.complement i)
      (movedPiece c.metric i) (movedPiece c.perturbation i) (movedPiece c.model i) a₁ a₀ := by
  obtain ⟨hB, ⟨g₁, g₀, hg⟩, hW, hc⟩ := hB
  have h0 : movedPiece c.metric i 0 = c.metric := movedPiece_eq c.metric i 0
  have hg' : IsProductOutsidePieces (fun _ : Fin N => B) {i} T c.metric :=
    ⟨g₁, g₀, fun t x hx => (hg t x hx).imp_left fun h h' =>
      h (h'.imp_right fun h _ _ => h i (Finset.mem_singleton_self i))⟩
  have hd : (({i} : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint fun _ => B := by
    rw [Finset.coe_singleton]
    exact Set.pairwiseDisjoint_singleton _ _
  have key (τ : Fin N → ℝ) (t : ℝ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
      ((movedTime (fun _ => B) {i} τ t x, x) ∈ T ↔ (t - τ i, x) ∈ T) ∧
        ((movedTime (fun _ => B) {i} τ t x, x) ∉ T →
          c.metric (movedTime (fun _ => B) {i} τ t x) x = c.metric (t - τ i) x) := by
    by_cases hxB : x ∈ B
    · rw [movedTime_of_mem hd (Finset.mem_singleton_self i) hxB]
      exact ⟨Iff.rfl, fun _ => rfl⟩
    · rw [movedTime_of_notMem fun _ _ => hxB]
      have h (r : ℝ) := (hg r x hx).1 (.inr fun _ _ => hxB)
      have h1 : (t, x) ∈ T ↔ (t - τ i, x) ∈ T := (h t).1.trans (h _).1.symm
      exact ⟨h1, fun h2 => ((h t).2 h2).trans ((h _).2 fun h3 => h2 (h1.2 h3)).symm⟩
  have hS (τ : Fin N → ℝ) (p : ℝ × ℍ[ℝ]) :
      p ∈ movedSurface (fun _ => B) {i} T τ ↔ (p.1 - τ i, p.2) ∈ T := by
    by_cases hp : ‖p.2‖ = 1
    · exact (key τ p.1 hp).1
    · exact iff_of_false (fun h => hp (c.isSurface.1 (movedTime _ _ τ p.1 p.2, p.2) h))
        fun h => hp (c.isSurface.1 (p.1 - τ i, p.2) h)
  have hS' (τ : Fin N → ℝ) (p : ℝ × ℍ[ℝ]) :
      IsTimeCritical (movedSurface (fun _ => B) {i} T τ) p ↔ IsTimeCritical T (p.1 - τ i, p.2) :=
    isTimeCritical_congr (t := p.1) (x := p.2) (.of_forall (hS τ))
  refine ⟨fun _ => B, T, ⟨fun _ _ => hB, hd, by rwa [h0]⟩, ?_, fun τ => ⟨?_, fun t x hx => ?_⟩,
    fun τ => ⟨c.perturbation, ?_, fun t => .inl fun b k x _ => ?_⟩, fun τ r t b k x _ => ?_,
    isSmoothTermAt_movedPiece c i⟩
  · refine hc.imp (fun ⟨p, hp, hc⟩ => ⟨fun _ => p.1, fun _ => p.2, fun _ _ => hp, fun τ q => ?_⟩)
      fun hc τ q => (hS' τ q).not.2 (hc _)
    rw [hS', hc]
    simp only [Finset.mem_singleton, exists_eq_left, Prod.ext_iff, sub_eq_iff_eq_add']
  · funext t
    ext x
    change x ∈ c.complement (t - τ i) ↔ _
    rw [hW]
    exact and_congr_right fun hx => and_congr_left' (not_congr (hS τ (t, x)).symm)
  · change x ∈ c.complement (t - τ i) at hx
    rw [hW] at hx
    rw [h0]
    exact ((key τ t hx.1).2 fun h => hx.2.1 ((key τ t hx.1).1.1 h)).symm
  · obtain ⟨hl, hu⟩ := lower_upper_singleton i τ
    have hT : movedSurface (fun _ => B) {i} T τ = T := by
      ext p
      rw [hS, show τ.1 i = 0 from congrFun ((Submodule.eq_bot_iff _).1 (parameterSpace_singleton i)
        τ.1 τ.2) i, sub_zero]
    simp only [movedPiece_eq, hl, hu, hT]
    exact isSingularCobordism_cobordismData c
  · rw [movedPiece_eq]
  · simp [movedPiece, TranslationFamily.translate, add_sub_add_right_eq_sub]

/-- The data on a cobordism with one piece in a closed ball, moved in time as this piece, are a
family of this piece. -/
theorem isPieceFamily_movedPiece {N : ℕ} (i : Fin N) {B : Set ℍ[ℝ]} (hB : IsPieceOver c B) :
    IsPieceFamily c i (movedPiece c.complement i) (movedPiece c.metric i)
      (movedPiece c.perturbation i) (movedPiece c.model i) :=
  ⟨isFamilyBetween_cobordismData c i hB, movedPiece_eq c.complement i 0,
    movedPiece_eq c.metric i 0, movedPiece_eq c.perturbation i 0, movedPiece_eq c.model i 0⟩

/-- Where the data of one piece are those of a cobordism, so are the solutions. -/
private theorem isSolution_iff_of_eq {N : ℕ} {i : Fin N} {W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ]}
    {G : (Fin N → ℝ) → Gram4} {P : (Fin N → ℝ) → ℝ → Form → Form} {A₀ : (Fin N → ℝ) → PairPath}
    {τ : parameterSpace {i}} (e₁ : W τ = c.complement) (e₂ : G τ = c.metric)
    (e₃ : P τ = c.perturbation) (e₄ : A₀ τ = c.model) {β₁ β₀ : Form}
    (h₁ : β₁ ∈ configurationSpace Γ₁.complement a₁.metric M₁)
    (h₀ : β₀ ∈ configurationSpace Γ₀.complement a₀.metric M₀) {A : PairPath} :
    IsSolution {i} (Finset.singleton_nonempty i) W G P A₀ a₁ a₀ τ β₁ β₀ A ↔
      c.IsInstanton β₁ β₀ A := by
  have er : TranslationFamily.reference {i} (Finset.singleton_nonempty i) A₀ τ M₁ M₀ β₁ β₀ =
      SingularInstanton.reference c.model M₁ M₀ β₁ β₀ := by
    obtain rfl : τ = 0 := (subsingleton_parameterSpace i).elim τ 0
    have e : A₀ 0 = c.model := e₄
    funext t
    simp [TranslationFamily.reference, SingularInstanton.reference, lower, upper, e]
  refine ⟨fun h' => h'.isInstanton e₁ e₂ e₃ e₄, fun h' => ?_⟩
  have h2 : IsSmoothSection c.complement fun t => restrict (c.complement t) (A t) := by
    have h2 := h'.2.1.1.smul_add (isSmoothSection_reference c h₁ h₀) 1
    convert h2 using 1
    funext t
    refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
      by_cases hx : x ∈ c.complement t <;> simp [restrict, hx]
  simp only [IsSolution, er, e₁, e₂, e₃, e₄, lower_upper_singleton i τ]
  exact ⟨⟨T, _, isSingularCobordism_cobordismData c, h'.1⟩, h2, h'.2⟩

end OnePiece

section OnePiece

variable {n₁ n₀ : ℕ} {Γ₁ : SphereLink n₁} {Γ₀ : SphereLink n₀} {T : Set (ℝ × ℍ[ℝ])} {M₁ M₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {c : CobordismData T a₁ a₀}
  {N : ℕ} {i : Fin N} {W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ]}
  {G : (Fin N → ℝ) → Gram4} {P : (Fin N → ℝ) → ℝ → Form → Form} {A₀ : (Fin N → ℝ) → PairPath}
  (h : IsPieceFamily c i W G P A₀) (τ : parameterSpace {i})
include h

/-- At every normalised translation the family has the data `c`. -/
theorem IsPieceFamily.data_eq : W τ = c.complement ∧ G τ = c.metric ∧
    P τ = c.perturbation ∧ A₀ τ = c.model := by
  obtain rfl : τ = 0 := (subsingleton_parameterSpace i).elim τ 0
  exact ⟨h.slices, h.gram, h.term, h.model⟩

/-- The connection that joins two connections of the ends over one normalised piece. -/
theorem IsPieceFamily.reference_eq (β₁ β₀ : Form) :
    TranslationFamily.reference {i} (Finset.singleton_nonempty i) A₀ τ M₁ M₀ β₁ β₀ =
      SingularInstanton.reference c.model M₁ M₀ β₁ β₀ := by
  obtain rfl : τ = 0 := (subsingleton_parameterSpace i).elim τ 0
  funext t
  simp [TranslationFamily.reference, SingularInstanton.reference, lower, upper, h.model]

/-- **The solutions on one cobordism.**  For one piece the solutions are those on the cobordism. -/
theorem IsPieceFamily.isSolution_iff {β₁ β₀ : Form}
    (h₁ : β₁ ∈ configurationSpace Γ₁.complement a₁.metric M₁)
    (h₀ : β₀ ∈ configurationSpace Γ₀.complement a₀.metric M₀) {A : PairPath} :
    IsSolution {i} (Finset.singleton_nonempty i) W G P A₀ a₁ a₀ τ β₁ β₀ A ↔
      c.IsInstanton β₁ β₀ A := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := h.data_eq τ
  exact isSolution_iff_of_eq c e₁ e₂ e₃ e₄ h₁ h₀

/-- **The moduli space on one cobordism.**  For one piece the points at the only normalised
translation are the classes of the solutions on the cobordism between gauge representatives of the
two critical points. -/
theorem IsPieceFamily.mem_moduliSpace_iff {β₁ β₀ : Form} {O : Set PairPath} :
    (τ, O) ∈ TranslationFamily.moduliSpace {i} (Finset.singleton_nonempty i) W G P A₀ a₁ a₀ β₁ β₀ ↔
      ∃ B₁ ∈ a₁.gaugeClass β₁, ∃ B₀ ∈ a₀.gaugeClass β₀, ∃ A, c.IsInstanton B₁ B₀ A ∧
        O = cobordismGaugeOrbit c.complement A := by
  refine (and_iff_right h.isFamilyBetween).trans
    (exists_congr fun _ => and_congr_right fun h₁ => exists_congr fun _ => and_congr_right fun h₀ =>
      exists_congr fun A => and_congr (h.isSolution_iff τ h₁.2.1.1 h₀.2.1.1) ?_)
  change O = cobordismGaugeOrbit (W τ) A ↔ _
  rw [(h.data_eq τ).1]

end OnePiece

section OnePiece

variable {n₁ n₀ : ℕ} {Γ₁ : SphereLink n₁} {Γ₀ : SphereLink n₀} {T : Set (ℝ × ℍ[ℝ])} {M₁ M₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} (c : CobordismData T a₁ a₀)

/-- For one piece over data on a cobordism the solutions are those on the cobordism. -/
theorem isSolution_cobordismData {N : ℕ} (i : Fin N) (τ : parameterSpace {i}) {β₁ β₀ : Form}
    (h₁ : β₁ ∈ configurationSpace Γ₁.complement a₁.metric M₁)
    (h₀ : β₀ ∈ configurationSpace Γ₀.complement a₀.metric M₀) {A : PairPath} :
    IsSolution {i} (Finset.singleton_nonempty i) (movedPiece c.complement i)
        (movedPiece c.metric i) (movedPiece c.perturbation i) (movedPiece c.model i) a₁ a₀ τ β₁ β₀
        A ↔ c.IsInstanton β₁ β₀ A :=
  isSolution_iff_of_eq c (movedPiece_eq c.complement i τ) (movedPiece_eq c.metric i τ)
    (movedPiece_eq c.perturbation i τ) (movedPiece_eq c.model i τ) h₁ h₀

/-- For one piece in a closed ball over data on a cobordism the points are the orbits of the
solutions on the cobordism. -/
theorem mem_moduliSpace_cobordismData {N : ℕ} (i : Fin N) {B : Set ℍ[ℝ]} (hB : IsPieceOver c B)
    (τ : parameterSpace {i}) {β₁ β₀ : Form} {O : Set PairPath} :
    (τ, O) ∈ TranslationFamily.moduliSpace {i} (Finset.singleton_nonempty i)
        (movedPiece c.complement i) (movedPiece c.metric i) (movedPiece c.perturbation i)
        (movedPiece c.model i) a₁ a₀ β₁ β₀ ↔
      ∃ B₁ ∈ a₁.gaugeClass β₁, ∃ B₀ ∈ a₀.gaugeClass β₀, ∃ A, c.IsInstanton B₁ B₀ A ∧
        O = cobordismGaugeOrbit c.complement A :=
  (isPieceFamily_movedPiece c i hB).mem_moduliSpace_iff τ

end OnePiece

/-! ### Dimension, regular and isolated points -/

section Points

variable {N : ℕ} {I : Finset (Fin N)} (hI : I.Nonempty) {W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ]}
  {G : (Fin N → ℝ) → Gram4} {P : (Fin N → ℝ) → ℝ → Form → Form} {τ : Fin N → ℝ} {A : PairPath}

/-- The linearised operator at the parameter `τ` between the spaces `L²₁` and `L²`. -/
abbrev linearisation (W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ]) (G : (Fin N → ℝ) → Gram4)
    (P : (Fin N → ℝ) → ℝ → Form → Form) (τ : Fin N → ℝ) (A : PairPath) :
    SectionClass → SectionClass :=
  (cobordismSpaces (W τ) (G τ)).extend (cobordismOperator (W τ) (G τ) (P τ) A) 0

/-- The space `L²₁` at the parameter `τ`. -/
abbrev unknowns (W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ]) (G : (Fin N → ℝ) → Gram4)
    (P : (Fin N → ℝ) → ℝ → Form → Form) (τ : Fin N → ℝ) (A : PairPath) : Set SectionClass :=
  (cobordismSpaces (W τ) (G τ)).domain (cobordismOperator (W τ) (G τ) (P τ) A) 0

/-- The space `L²` at the parameter `τ`. -/
abbrev squares (W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ]) (G : (Fin N → ℝ) → Gram4) (τ : Fin N → ℝ) :
    Set SectionClass :=
  (cobordismSpaces (W τ) (G τ)).values 0

/-- The dimension is well defined when the linearised operator is linear. -/
theorem hasDimension_unique
    (hD : IsLinearOn (linearisation W G P τ A) (unknowns W G P τ A) (squares W G τ)) {d d' : ℤ}
    (h : HasDimension I W G P τ A d) (h' : HasDimension I W G P τ A d') : d = d' := by
  obtain ⟨b, hb, h⟩ := h
  obtain ⟨b', hb', h'⟩ := h'
  have := GaugeAnalysis.index_eq_index hD hb hb'
  omega

include hI in
/-- Where the linearised operator is a bijection the moduli space has the dimension of `Ğ`. -/
theorem hasDimension_of_bijOn
    (hb : Set.BijOn (linearisation W G P τ A) (unknowns W G P τ A) (squares W G τ)) :
    HasDimension I W G P τ A (I.card - 1) := by
  have e : ((I.card : ℤ) - 1) - Module.finrank ℝ (parameterSpace I) = 0 := by
    rw [finrank_parameterSpace hI]
    have := hI.card_pos
    omega
  rw [HasDimension, e]
  exact .of_bijOn hb

end Points

section Criterion

variable {N : ℕ} {I : Finset (Fin N)} {hI : I.Nonempty}
  {W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ]} {G : (Fin N → ℝ) → Gram4}
  {P : (Fin N → ℝ) → ℝ → Form → Form} {A₀ : (Fin N → ℝ) → PairPath} {χ : Fin N → ℍ[ℝ] → ℝ}
  {τ : parameterSpace I} {M₁ M₀ β₁ β₀ : Form} {A : PairPath}

/-- The class of a sum of measurable paths. -/
theorem toClass_sum {ι : Type*} (s : Finset ι) {p : ι → ℝ} {ψ : ι → PairPath}
    (h : ∀ j, AEStronglyMeasurable (valueAt (ψ j)) cylinderMeasure) :
    AEStronglyMeasurable (valueAt (∑ j ∈ s, p j • ψ j)) cylinderMeasure ∧
      toClass (∑ j ∈ s, p j • ψ j) = ∑ j ∈ s, p j • toClass (ψ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨aestronglyMeasurable_zero, toClass_zero⟩
  | insert j s hj ih =>
    have h1 : AEStronglyMeasurable (valueAt (p j • ψ j)) cylinderMeasure := (h j).const_smul (p j)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, toClass_add h1 ih.1, toClass_smul (h j), ih.2]
    exact ⟨h1.add ih.1, rfl⟩

/-- The derivative of the equation is linear in the direction. -/
theorem variationField_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ) (v : ι → parameterSpace I)
    (τ : Fin N → ℝ) : variationField I W G P χ τ A (∑ j ∈ s, p j • v j) =
      ∑ j ∈ s, p j • variationField I W G P χ τ A (v j) := by
  funext t
  refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
    by_cases hx : x ∈ W τ t <;>
    simp [variationField, restrict, hx, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum]

section Ends

variable {n₁ n₀ : ℕ} {Γ₁ : SphereLink n₁} {Γ₀ : SphereLink n₀} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀}

/-- **Solutions are points.**  Over a family of cobordisms the orbit of every solution between
critical points is a point of the moduli space, for every normalised translation vector. -/
theorem exists_mem_moduliSpace (h : IsFamilyBetween I hI W G P A₀ a₁ a₀)
    (h₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (h₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (hA : IsSolution I hI W G P A₀ a₁ a₀ τ β₁ β₀ A) :
    (τ, cobordismGaugeOrbit (W τ) A) ∈
      TranslationFamily.moduliSpace I hI W G P A₀ a₁ a₀ β₁ β₀ :=
  ⟨h, β₁, AuxData.mem_gaugeClass_self h₁, β₀, AuxData.mem_gaugeClass_self h₀, A, hA, rfl⟩

/-- **The surface.**  The points over `τ` are classes of orbifold connections along the surface of
the family with its pieces moved by `τ`. -/
theorem exists_isOrbifoldForm_movedSurface (h : IsFamilyBetween I hI W G P A₀ a₁ a₀) :
    ∃ (B : Fin N → Set ℍ[ℝ]) (S : Set (ℝ × ℍ[ℝ])),
      (∀ τ, W τ = sliceComplement (movedSurface B I S τ) Γ₀.arcCylinder) ∧
        ∀ O ∈ TranslationFamily.moduliSpace I hI W G P A₀ a₁ a₀ β₁ β₀, ∃ A ∈ O.2,
          IsOrbifoldForm (movedSurface B I S O.1) (W O.1) (G O.1) (A₀ O.1) (A - A₀ O.1) := by
  obtain ⟨B, S, -, -, hW, hS, -⟩ := h
  refine ⟨B, S, fun τ => (hW τ).1, fun O hO => ?_⟩
  obtain ⟨P', h, -⟩ := hS O.1
  exact exists_isOrbifoldForm hO h

/-- **Points are classes.**  With a connection a point of the moduli space contains all connections
that agree with it off the singular set. -/
theorem mem_of_restrict_eq {O : Set PairPath}
    (hO : (τ, O) ∈ TranslationFamily.moduliSpace I hI W G P A₀ a₁ a₀ β₁ β₀) (hA : A ∈ O)
    {A' : PairPath} (h : ∀ t, restrict (W τ t) (A' t) = restrict (W τ t) (A t)) : A' ∈ O := by
  obtain ⟨-, _, -, _, -, B, -, hO⟩ := hO
  obtain ⟨g, hg, h3⟩ := hO.subset hA
  refine hO.superset ⟨g, hg, h3.1, fun t x hx => ?_⟩
  change x ∈ W τ t at hx
  have e1 : (A' t).1 x = (A t).1 x := by
    simpa [restrict, hx] using congrFun (congrArg Prod.fst (h t)) x
  have e2 (k : Fin 3) : (A' t).2 k x = (A t).2 k x := by
    simpa [restrict, hx] using congrFun (congrFun (congrArg Prod.snd (h t)) k) x
  exact ⟨e1.trans (h3.2 t x hx).1, fun k => (e2 k).trans ((h3.2 t x hx).2 k)⟩

/-- **A criterion.**  A solution in the moduli space is an isolated point when the derivatives of
the equation along the basis of `Ğ` complete the linearised operator to a bijection: for all
right-hand sides there is exactly one solution `(u, p)`, with a 1-form `u` and one number for each
vector of the basis. -/
theorem isIsolated_of_isFraming
    (hO : (τ, cobordismGaugeOrbit (W τ) A) ∈
      TranslationFamily.moduliSpace I hI W G P A₀ a₁ a₀ β₁ β₀)
    (hA : IsSolution I hI W G P A₀ a₁ a₀ τ β₁ β₀ A) (hW : IsTrivialisation I W χ τ)
    (hd : ∀ t k, ∀ x ∈ W τ t, DifferentiableAt ℝ (familyEquation I G P χ τ A t k x) 0)
    (hm : ∀ v, AEStronglyMeasurable (valueAt (variationField I W G P χ τ A v)) cylinderMeasure)
    (hb : (classBorder (TranslationFamily.border I hI W G P χ τ A)).IsFraming
      (linearisation W G P τ A) (unknowns W G P τ A) (squares W G τ)
      (cobordismSpaces (W τ) (G τ)).forms) :
    TranslationFamily.IsIsolated I hI W G P A₀ χ a₁ a₀ τ β₁ β₀ A := by
  refine ⟨⟨hO, hA, hW, hd, fun w hw => ?_⟩, _, hb, ?_⟩
  · obtain ⟨⟨u, p⟩, ⟨hu, hx⟩, -⟩ := hb.2.2.2.2 w hw fun i => i.elim0
    change Fin (I.erase (I.min' hI)).card → ℝ at p
    refine ⟨u, hu, ∑ j, p j • direction I hI j, ?_⟩
    have h1 := toClass_sum Finset.univ (p := p) fun j => hm (direction I hI j)
    rw [← variationField_sum] at h1
    have h2 : linearisation W G P τ A u +
        toClass (variationField I W G P χ τ A (∑ j, p j • direction I hI j)) = w := by
      rw [h1.2]
      exact congrArg Prod.fst hx
    filter_upwards [coeFn_toClass h1.1, MeasureTheory.AEEqFun.coeFn_add (linearisation W G P τ A u)
      (toClass (variationField I W G P χ τ A (∑ j, p j • direction I hI j)))] with q h3 h4
    rw [← h2, h4, Pi.add_apply, h3]
    rfl
  · show ((0 : ℕ) : ℤ) - (I.erase (I.min' hI)).card = 0 - _
    rw [finrank_parameterSpace hI, Finset.card_erase_of_mem (I.min'_mem hI)]
    simp

/-- **The quotient by translations.**  Every translation vector arises from exactly one normalised
vector by exactly one simultaneous translation.  For two pieces the normalised vectors are
`(s, -s)`. -/
theorem bijOn_translate :
    (∀ s r : ℝ, ![s, r] ∈ parameterSpace (Finset.univ : Finset (Fin 2)) ↔ r = -s) ∧
    ∀ {N : ℕ} {I : Finset (Fin N)}, I.Nonempty →
      Set.BijOn (fun p : ℝ × parameterSpace I => TranslationFamily.translate I p.1 p.2.1)
        Set.univ {τ | ∀ i, i ∉ I → τ i = 0} := by
  refine ⟨fun s r => ⟨fun h => ?_, fun h => ⟨fun i hi => absurd (Finset.mem_univ i) hi, ?_⟩⟩,
    fun {N I} hI => ?_⟩
  · have h1 := h.2
    rw [Fin.sum_univ_two] at h1
    exact eq_neg_of_add_eq_zero_right h1
  · simp [h]
  have h1 (c : ℝ) (v : Fin N → ℝ) :
      TranslationFamily.translate I (-c) (TranslationFamily.translate I c v) = v := by
    funext i
    by_cases hi : i ∈ I <;> simp [TranslationFamily.translate, hi]
  have h2 (c : ℝ) (v : parameterSpace I) (i : Fin N) (hi : i ∉ I) :
      TranslationFamily.translate I c v.1 i = 0 := by
    simp [TranslationFamily.translate, hi, v.2.1 i hi]
  refine ⟨fun p _ => h2 p.1 p.2, ?_, fun τ hτ => ?_⟩
  · rintro ⟨c, v⟩ - ⟨c', v'⟩ - e
    change TranslationFamily.translate I c v.1 = TranslationFamily.translate I c' v'.1 at e
    have h3 : -c = -c' := (existsUnique_translate_mem hI (h2 c v)).unique
      (by rw [h1]; exact v.2) (by rw [e, h1]; exact v'.2)
    obtain rfl : c = c' := neg_injective h3
    refine Prod.ext rfl (Subtype.ext ?_)
    change v.1 = v'.1
    rw [← h1 c v.1, e, h1]
  · obtain ⟨c, hc, -⟩ := existsUnique_translate_mem hI hτ
    refine ⟨(-c, ⟨_, hc⟩), Set.mem_univ _, h1 c τ⟩

/-- **The connection is carried along.**  A constant push moves a connection to later times, and
the push by the real part turns `i dt` into `i (dt - d re)`, which has the component `i` along `e₁`
at the point `i`.  At a regular solution the equation of the parameter `τ + v` for the connection
that is carried along with the pieces is differentiable in `v`. -/
theorem differentiableAt_of_isRegular :
    ((∀ (r : ℝ) (A : PairPath) (t : ℝ), slide (fun _ => r) A t = A (t - r)) ∧
      ∀ t : ℝ, (slide (fun x => x.re) (fun _ => (fun _ => imUnit 0, 0)) t).2 0 (imUnit 0) =
        imUnit 0) ∧
    ∀ {n₁ n₀ N : ℕ} {Γ₁ : SphereLink n₁} {Γ₀ : SphereLink n₀} {M₁ M₀} {a₁ : AuxData Γ₁ M₁}
      {a₀ : AuxData Γ₀ M₀} {I : Finset (Fin N)} {hI W G P A₀ χ τ β₁ β₀ A},
      IsRegular I hI W G P A₀ χ a₁ a₀ τ β₁ β₀ A → ∀ t k, ∀ x ∈ W τ t,
        DifferentiableAt ℝ (fun v : parameterSpace I => TranslationFamily.equation (G (τ + v))
          (fun r => P (τ + v) r (slide (displacement χ v) A r).2) (slide (displacement χ v) A)
          (t + displacement χ v x) k x) 0 := by
  refine ⟨⟨slide_const, fun t => ?_⟩,
    fun {n₁ n₀ N Γ₁ Γ₀ M₁ M₀ a₁ a₀ I hI W G P A₀ χ τ β₁ β₀ A} h t k x hx => ?_⟩
  · have h : frameDeriv 0 (fun x : ℍ[ℝ] => x.re) (imUnit 0) = -1 := by
      refine (hasDerivAt_re (hasDerivAt_frameCurve _ (imUnit 0))).deriv.trans ?_
      rw [Quaternion.re_mul]
      simp [imUnit]
    simp [slide, h]
  · obtain ⟨_, _, -, -, -, hF, -⟩ := h.1.1
    obtain ⟨P', ⟨R, f₁, f₀, ⟨-, hW⟩, ⟨hS, hR, -⟩, -⟩, -⟩ := hF τ
    have hx' := hx
    rw [hW] at hx'
    have hn := FurtherProofs.SingularCobordism.eventually_mem_sliceComplement hS.isClosed hR.1 hx'
    rw [← hW] at hn
    have hd := FurtherProofs.SingularCobordism.differentiableAt_of_isSmoothSection
      h.2.1.2.1 hn
    exact (h.2.2.2.1 t k x hx).congr_of_eventuallyEq (.of_forall fun v =>
      (familyEquation_eq h.2.2.1.1 τ hx'.1 hd.1 hd.2 k v).symm)

/-- **The derivative in a parameter.**  Over two pieces a perturbation that grows at the rate `c`
with the translation of the second one gives the field `c` for its direction.  For one piece, which
has no parameters, the linearised operator at a regular solution is onto by itself. -/
theorem exists_eq_of_isRegular_singleton :
    (∀ (c : Form) (t : ℝ) (k : Fin 3) (x : ℍ[ℝ])
      (v : parameterSpace (Finset.univ : Finset (Fin 2))),
      (variationField Finset.univ (fun _ _ => Set.univ) (fun _ _ _ => 1) (fun σ _ _ => σ 1 • c) 0 0
        0 v t).2 k x = v.1 1 • c k x) ∧
    ∀ {n₁ n₀ N : ℕ} {Γ₁ : SphereLink n₁} {Γ₀ : SphereLink n₀} {M₁ M₀} {a₁ : AuxData Γ₁ M₁}
      {a₀ : AuxData Γ₀ M₀} {i : Fin N} {hI W G P A₀ χ τ β₁ β₀ A},
      IsRegular {i} hI W G P A₀ χ a₁ a₀ τ β₁ β₀ A → ∀ w ∈ squares W G τ, ∃ u ∈ unknowns W G P τ A,
        ∀ᵐ p ∂cylinderMeasure, (linearisation W G P τ A u p).2 = (w p).2 := by
  refine ⟨fun c t k x v => ?_,
    fun {n₁ n₀ N Γ₁ Γ₀ M₁ M₀ a₁ a₀ i hI W G P A₀ χ τ β₁ β₀ A} h w hw => ?_⟩
  · let L : parameterSpace (Finset.univ : Finset (Fin 2)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj 1).comp (Submodule.subtypeL _)
    have hE : familyEquation Finset.univ (fun _ _ _ => 1) (fun σ _ _ => σ 1 • c) 0 0 0 t k x =
        fun v => selfDualPart (fun _ _ => 1) (curvatureElectric 0)
          (fun r => curvatureForm ((0 : PairPath) r).2) t k x + L v • c k x := funext fun v => by
      have hd : ∀ᶠ y in 𝓝 x, displacement (0 : Fin 2 → ℍ[ℝ] → ℝ) v.1 y = 0 :=
        .of_forall fun y => by simp [displacement]
      simp only [familyEquation, TranslationFamily.equation, selfDualPart,
        pullback_of_eventually hd, zero_add]
      rfl
    have h' := (((L.hasFDerivAt (x := 0)).smul_const (c k x)).const_add
      (selfDualPart (fun _ _ => 1) (curvatureElectric 0)
          (fun r => curvatureForm ((0 : PairPath) r).2) t k x)).fderiv
    simp only [variationField, restrict, Set.indicator_univ]
    rw [hE, h']
    rfl
  · obtain ⟨u, hu, v, h⟩ := h.2.2.2.2 w hw
    refine ⟨u, hu, h.mono fun p hp => hp ▸ ?_⟩
    have hv : v = 0 := Subtype.ext ((Submodule.eq_bot_iff _).1 (parameterSpace_singleton i) v.1 v.2)
    have hz : (valueAt (variationField {i} W G P χ τ A v) p).2 = 0 := funext fun k => by
      simp [hv, valueAt, variationField, restrict]
    rw [hz, add_zero]

/-- **The dimension.**  Where the linearised operator is linear and a bijection the moduli space has
the dimension of `Ğ`.  A regular solution is isolated there exactly for one piece. -/
theorem isIsolated_iff_of_bijOn
    (hD : IsLinearOn (linearisation W G P τ A) (unknowns W G P τ A) (squares W G τ))
    (hb : Set.BijOn (linearisation W G P τ A) (unknowns W G P τ A) (squares W G τ)) :
    HasDimension I W G P τ A (I.card - 1) ∧ (IsRegular I hI W G P A₀ χ a₁ a₀ τ β₁ β₀ A →
      (TranslationFamily.IsIsolated I hI W G P A₀ χ a₁ a₀ τ β₁ β₀ A ↔ I.card = 1)) := by
  have h1 := hasDimension_of_bijOn hI hb
  refine ⟨h1, fun h => ⟨fun h' => ?_, fun h' => ⟨h, ?_⟩⟩⟩
  · have := hasDimension_unique hD h1 h'.2
    omega
  · rwa [h', Nat.cast_one, sub_self] at h1

/-- When a linear map is onto with the help of parameters, the number of the parameters that have an
effect makes up for the unknowns of a framing. -/
theorem unknowns_le {U T V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {D : U → T} {U0 : Set U} {T0 : Set T}
    {Q0 : Set (U → ℝ)} {b : Border U T} (hD : IsLinearOn D U0 T0) (hb : b.IsFraming D U0 T0 Q0)
    (F : V →ₗ[ℝ] T) (hs : ∀ w ∈ T0, ∃ u ∈ U0, ∃ v, D u + F v = w) :
    b.m ≤ b.n + Module.finrank ℝ F.range := by
  obtain ⟨⟨E, rfl, hl⟩, T0, rfl⟩ := hD
  choose u hu v huv using fun j => hs _ (hb.1 j)
  let L : E →ₗ[ℝ] T := IsLinearMap.mk' _ hl
  let q : E →ₗ[ℝ] Fin b.n → ℝ :=
    { toFun := fun u => b.Q u
      map_add' := fun u w => hb.2.2.1 u u.2 w w.2
      map_smul' := fun c u => hb.2.2.2.1 c u u.2 }
  let X : (Fin b.m → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ fun j => (⟨u j, hu j⟩ : E)
  let Y : (Fin b.m → ℝ) →ₗ[ℝ] V := Fintype.linearCombination ℝ v
  have hXY (p) : L (X p) + F (Y p) = ∑ j, p j • b.ψ j := by
    rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply, map_sum, map_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul, ← smul_add, ← huv]; rfl
  have h := LinearMap.finrank_le_finrank_of_injective
    (f := (b.M.mulVecLin - q ∘ₗ X).prod (F.rangeRestrict ∘ₗ Y))
    ((injective_iff_map_eq_zero _).2 fun p hp => ?_)
  · simpa using h
  have h1 : b.M.mulVec p - q (X p) = 0 := congrArg Prod.fst hp
  have h2 : F (Y p) = 0 := congrArg (fun z => (z.2 : T)) hp
  refine congrArg Prod.snd ((hb.2.2.2.2 0 T0.zero_mem 0).unique (y₁ := (((-X p : E) : U), p))
    (y₂ := (((0 : E) : U), 0)) ⟨(-X p).2, Prod.ext ?_ ?_⟩ ⟨E.zero_mem, Prod.ext ?_ ?_⟩)
  · change L (-X p) + ∑ j, p j • b.ψ j = 0
    rw [← hXY, h2, add_zero, map_neg, neg_add_cancel]
  · change q (-X p) + b.M.mulVec p = 0
    rw [map_neg, neg_add_eq_sub, h1]
  · change L 0 + ∑ j, (0 : ℝ) • b.ψ j = 0
    simp
  · change q 0 + b.M.mulVec 0 = 0
    simp

/-- **Expected dimensions.**  At a regular solution the dimension of the moduli space is at least
the number of the parameters that do not change the equation, if the linearised operator is linear
and infinitesimal gauge transformations solve the equation of the gauge fixing.  So it is not
negative. -/
theorem finrank_le_of_isRegular (h : IsRegular I hI W G P A₀ χ a₁ a₀ τ β₁ β₀ A)
    (hD : IsLinearOn (linearisation W G P τ A) (unknowns W G P τ A) (squares W G τ))
    (hm : ∀ v, AEStronglyMeasurable (valueAt (variationField I W G P χ τ A v)) cylinderMeasure)
    (hg : ∀ w ∈ squares W G τ, ∃ u ∈ unknowns W G P τ A, ∀ᵐ p ∂cylinderMeasure,
      linearisation W G P τ A u p = ((w p).1, 0)) {d : ℤ} (hd : HasDimension I W G P τ A d)
    {K : Submodule ℝ (parameterSpace I)} (hK : ∀ v ∈ K, variationField I W G P χ τ A v = 0) :
    Module.finrank ℝ K ≤ d := by
  let F : parameterSpace I →ₗ[ℝ] SectionClass :=
    { toFun := fun v => toClass (variationField I W G P χ τ A v)
      map_add' := fun v w => by
        rw [← toClass_add (hm v) (hm w)]
        simpa [Fin.sum_univ_two] using congrArg toClass (variationField_sum (W := W) (G := G)
          (P := P) (χ := χ) (A := A) Finset.univ ![1, 1] ![v, w] τ)
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← toClass_smul (hm v)]
        simpa using congrArg toClass (variationField_sum (W := W) (G := G)
          (P := P) (χ := χ) (A := A) Finset.univ ![c] ![v] τ) }
  obtain ⟨b, hb, hd⟩ := hd
  have h0 : Module.finrank ℝ K ≤ Module.finrank ℝ F.ker := Submodule.finrank_mono fun v hv =>
    (congrArg toClass (hK v hv)).trans toClass_zero
  have h0' := F.finrank_range_add_finrank_ker
  have h1 := unknowns_le hD hb F fun w hw => ?_
  · omega
  obtain ⟨u, hu, v, h1⟩ := h.2.2.2.2 w hw
  obtain ⟨⟨E, hE, hl⟩, T0, hT⟩ := hD
  have hDu : linearisation W G P τ A u ∈ squares W G τ := by
    classical
    rw [linearisation, SobolevData.extend]
    split_ifs with hw
    · exact hw.choose_spec.1.2.1
    · exact hT ▸ T0.zero_mem
  obtain ⟨u', hu', h2⟩ := hg (w - linearisation W G P τ A u) (by
    rw [← hT] at hw hDu ⊢
    exact T0.sub_mem hw hDu)
  replace hu := hE.symm.subset hu
  replace hu' := hE.symm.subset hu'
  have h3 : linearisation W G P τ A (u + u') = linearisation W G P τ A u +
      linearisation W G P τ A u' := hl.map_add ⟨u, hu⟩ ⟨u', hu'⟩
  refine ⟨u + u', hE.subset (E.add_mem hu hu'), v, AEEqFun.ext ?_⟩
  rw [h3]
  filter_upwards [h1, h2, coeFn_toClass (hm v), AEEqFun.coeFn_sub w (linearisation W G P τ A u),
    AEEqFun.coeFn_add (linearisation W G P τ A u) (linearisation W G P τ A u'),
    AEEqFun.coeFn_add (linearisation W G P τ A u + linearisation W G P τ A u') (F v)]
    with p h1 h2 h4 h5 h6 h7
  rw [h7, Pi.add_apply, h6, Pi.add_apply, h2, h5, Pi.sub_apply]
  have h8 : F v p = valueAt (variationField I W G P χ τ A v) p := h4
  rw [h8]
  refine Prod.ext ?_ ?_
  · have h9 : (valueAt (variationField I W G P χ τ A v) p).1 = 0 := by
      simp [valueAt, variationField, restrict]
    simp [h9]
  · simpa using h1

/-- **What fails.**  A solution is no isolated point when a parameter does not change the
equation. -/
theorem not_isIsolated_of_variationField_eq_zero {v : parameterSpace I} (hv : v ≠ 0)
    (h0 : variationField I W G P χ τ A v = 0)
    (hD : IsLinearOn (linearisation W G P τ A) (unknowns W G P τ A) (squares W G τ))
    (hm : ∀ v, AEStronglyMeasurable (valueAt (variationField I W G P χ τ A v)) cylinderMeasure)
    (hg : ∀ w ∈ squares W G τ, ∃ u ∈ unknowns W G P τ A, ∀ᵐ p ∂cylinderMeasure,
      linearisation W G P τ A u p = ((w p).1, 0)) :
    ¬TranslationFamily.IsIsolated I hI W G P A₀ χ a₁ a₀ τ β₁ β₀ A := fun h => by
  have h1 := finrank_le_of_isRegular h.1 hD hm hg h.2 (K := ℝ ∙ v) fun w hw => by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hw
    simpa [h0] using variationField_sum (W := W) (G := G) (P := P) (χ := χ) (A := A) Finset.univ
      ![r] ![v] τ
  rw [finrank_span_singleton hv] at h1
  norm_num at h1

/-- **What fails.**  When the functions `χ i` do not carry the slices of the surfaces along with the
pieces, no solution is regular. -/
theorem not_isRegular_of_notMem {v : parameterSpace I} {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ W τ t)
    (hx' : x ∉ W (τ + v) (t + displacement χ v x)) :
    ¬IsRegular I hI W G P A₀ χ a₁ a₀ τ β₁ β₀ A :=
  fun h => hx' ((h.2.2.1.2 v t x).2 hx)

/-- **What fails.**  Over data that are no family of cobordisms the moduli space is empty, and no
perturbation is good. -/
theorem moduliSpace_eq_empty (h : ¬IsFamilyBetween I hI W G P A₀ a₁ a₀) (d : WithTop ℤ) :
    TranslationFamily.moduliSpace I hI W G P A₀ a₁ a₀ β₁ β₀ = ∅ ∧
      ¬IsRegularModuli I hI W G P A₀ χ a₁ a₀ d :=
  ⟨Set.eq_empty_of_forall_notMem fun _ hO => h hO.1, fun hd => h hd.1⟩

/-- **What fails.**  Over data that are no family of cobordisms between the two links, with their
auxiliary data, no connection is regular. -/
theorem not_isRegular_of_not_isFamilyBetween (h : ¬IsFamilyBetween I hI W G P A₀ a₁ a₀) :
    ¬IsRegular I hI W G P A₀ χ a₁ a₀ τ β₁ β₀ A :=
  fun h' => h h'.1.1

/-- **What fails.**  An isolated point lies in the moduli space over a family, which smooth
functions carry along.  So no connection is isolated over data that are no family of cobordisms, or
when one of the functions `χ i` is not smooth on the sphere. -/
theorem not_isIsolated (h : ¬IsFamilyBetween I hI W G P A₀ a₁ a₀ ∨
      ∃ i, ¬SmoothOn (χ i) (Metric.sphere 0 1)) :
    ¬TranslationFamily.IsIsolated I hI W G P A₀ χ a₁ a₀ τ β₁ β₀ A :=
  fun h' => h.elim (· h'.1.1.1) fun ⟨i, hi⟩ => hi (h'.1.2.2.1.1 i)

/-- The limits of the points of the moduli space are critical points. -/
theorem moduliSpace_eq_empty_of_notMem
    (h : β₁ ∉ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation ∨
      β₀ ∉ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation) :
    TranslationFamily.moduliSpace I hI W G P A₀ a₁ a₀ β₁ β₀ = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h₁, _, h₀, _⟩ =>
    h.elim (fun h => h h₁.1) fun h => h h₀.1

/-- **Gauge classes.**  The moduli space belongs to the gauge classes of the two critical points:
other representatives give the same points. -/
theorem moduliSpace_gaugeClass {B₁ B₀ : Form} (h₁ : B₁ ∈ a₁.gaugeClass β₁)
    (h₀ : B₀ ∈ a₀.gaugeClass β₀) :
    TranslationFamily.moduliSpace I hI W G P A₀ a₁ a₀ B₁ B₀ =
      TranslationFamily.moduliSpace I hI W G P A₀ a₁ a₀ β₁ β₀ := by
  rw [TranslationFamily.moduliSpace, CobordismSignSanity.gaugeClass_eq h₁,
    CobordismSignSanity.gaugeClass_eq h₀, TranslationFamily.moduliSpace]

/-- A perturbation that is good up to one dimension is good up to every smaller one. -/
theorem isRegularModuli_anti {d e : WithTop ℤ} (hde : d ≤ e)
    (h : IsRegularModuli I hI W G P A₀ χ a₁ a₀ e) : IsRegularModuli I hI W G P A₀ χ a₁ a₀ d :=
  ⟨h.1, fun β₁ β₀ τ A hO hA d' hd' => h.2 β₁ β₀ τ A hO hA d' (hd'.trans hde)⟩

/-- **Good perturbations.**  All solutions at which the moduli space has a dimension are regular
exactly when the perturbation is `d`-good for every integer `d`. -/
theorem isRegularModuli_top_iff : IsRegularModuli I hI W G P A₀ χ a₁ a₀ ⊤ ↔
    ∀ d : ℤ, IsRegularModuli I hI W G P A₀ χ a₁ a₀ d :=
  ⟨fun h _ => isRegularModuli_anti le_top h, fun h => ⟨(h 0).1, fun β₁ β₀ τ A hO hA d _ =>
    (h d).2 β₁ β₀ τ A hO hA d le_rfl⟩⟩

end Ends

end Criterion

/-! ### Regular points on one cobordism -/

/-- The critical points of auxiliary data. -/
abbrev criticalPoints {n : ℕ} {Γ : SphereLink n} {M : Form} (a : AuxData Γ M) : Set Form :=
  criticalSet Γ.complement a.metric M a.perturbation

section OnePiece

variable {n₁ n₀ : ℕ} {Γ₁ : SphereLink n₁} {Γ₀ : SphereLink n₀} {T : Set (ℝ × ℍ[ℝ])} {M₁ M₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀}

variable {c : CobordismData T a₁ a₀} {N : ℕ} {i : Fin N}
  {W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ]} {G : (Fin N → ℝ) → Gram4}
  {P : (Fin N → ℝ) → ℝ → Form → Form} {A₀ : (Fin N → ℝ) → PairPath} {χ : Fin N → ℍ[ℝ] → ℝ}
  (h : IsPieceFamily c i W G P A₀) (hχ : ∀ j, SmoothOn (χ j) (Metric.sphere 0 1))

include h hχ

/-- For one piece a solution between critical points is regular if the linearised operator is onto
there. -/
theorem IsPieceFamily.isRegular_of_surjOn (τ : parameterSpace {i}) {β₁ β₀ : Form}
    (h₁ : β₁ ∈ criticalPoints a₁) (h₀ : β₀ ∈ criticalPoints a₀) {A : PairPath}
    (hA : c.IsInstanton β₁ β₀ A)
    (hr : IsRegularAt c.complement c.metric c.perturbation A) :
    IsRegular {i} (Finset.singleton_nonempty i) W G P A₀ χ a₁ a₀ τ β₁ β₀ A := by
  have hsub := subsingleton_parameterSpace i
  obtain ⟨e₁, e₂, e₃, -⟩ := h.data_eq τ
  have hs := (h.isSolution_iff τ h₁.1 h₀.1).2 hA
  refine ⟨⟨h.isFamilyBetween, β₁, AuxData.mem_gaugeClass_self h₁, β₀,
    AuxData.mem_gaugeClass_self h₀, A, hs, rfl⟩, hs, ⟨hχ, fun v t x => ?_⟩,
    fun t k x _ => (hasFDerivAt_of_subsingleton _ _).differentiableAt, fun w hw => ?_⟩
  · rw [show v.1 = 0 from congrArg Subtype.val (Subsingleton.elim v 0)]
    simp [displacement]
  · rw [e₁, e₂] at hw
    rw [e₁, e₂, e₃]
    obtain ⟨u, hu, e⟩ := hr hw
    refine ⟨u, hu, 0, .of_forall fun p => ?_⟩
    have hz : (valueAt (variationField {i} W G P χ τ A 0) p).2 = 0 := funext fun k => by
      simp [valueAt, variationField, restrict]
    rw [hz, add_zero]
    exact congrArg (fun q : SectionClass => (q p).2) e

/-- **Good perturbations on one cobordism.**  Regular data on a cobordism are good for one piece. -/
theorem IsPieceFamily.isRegularModuli_of_isTransverse (hc : c.IsTransverse) (d : WithTop ℤ) :
    IsRegularModuli {i} (Finset.singleton_nonempty i) W G P A₀ χ a₁ a₀ d := by
  refine ⟨h.isFamilyBetween, fun β₁ β₀ τ A hO hA _ _ _ => ?_⟩
  obtain ⟨-, B₁, h₁, B₀, h₀, -⟩ := hO
  have hA' := (h.isSolution_iff τ h₁.1.1 h₀.1.1).1 hA
  exact h.isRegular_of_surjOn hχ τ h₁.1 h₀.1 hA' (hc _ h₁.1 _ h₀.1 A hA')

omit hχ in
/-- Conversely the data are regular at all solutions of a good family at which the linearised
operator has an index, when they are tame. -/
theorem IsPieceFamily.isRegularAt_of_isRegularModuli (hc : CobordismSignSanity.IsTameData c)
    (hd : IsRegularModuli {i} (Finset.singleton_nonempty i) W G P A₀ χ a₁ a₀ ⊤) {β₁ β₀ : Form}
    (h₁ : β₁ ∈ criticalPoints a₁) (h₀ : β₀ ∈ criticalPoints a₀) {A : PairPath}
    (hA : c.IsInstanton β₁ β₀ A) {d : ℤ} (hi : HasIndex c.complement c.metric c.perturbation A d) :
    IsRegularAt c.complement c.metric c.perturbation A := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := h.data_eq 0
  have hs := (h.isSolution_iff 0 h₁.1 h₀.1).2 hA
  have hr := hd.2 β₁ β₀ 0 A (exists_mem_moduliSpace h.isFamilyBetween h₁ h₀ hs) hs
    (d + Module.finrank ℝ (parameterSpace {i})) le_top (by
      simpa only [HasDimension, e₁, e₂, e₃, add_sub_cancel_right] using hi)
  exact (hr.surjOn e₁ e₂ e₃ e₄ hc.secondary₁ hc.secondary₀ hc.incoming hc.outgoing hc.equation
    hc.flat h₁ h₀).1

end OnePiece

/-! ### Signs on one cobordism -/

section OnePiece

variable {n₁ n₀ : ℕ} {Γ₁ : SphereLink n₁} {Γ₀ : SphereLink n₀} {T : Set (ℝ × ℍ[ℝ])} {M₁ M₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link}
  {c : CobordismData T a₁ a₀} {N : ℕ} {i : Fin N}
  {W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ]} {G : (Fin N → ℝ) → Gram4}
  {P : (Fin N → ℝ) → ℝ → Form → Form} {A₀ : (Fin N → ℝ) → PairPath} {χ : Fin N → ℍ[ℝ] → ℝ}
  (h : IsPieceFamily c i W G P A₀) (τ : parameterSpace {i})

include h

/-- The connection between the base points of the two ends. -/
theorem IsPieceFamily.baseConnection_eq :
    TranslationFamily.baseConnection {i} (Finset.singleton_nonempty i) A₀ a₁ a₀ τ =
      c.baseConnection :=
  h.reference_eq τ _ _

/-- **I-orientations on one cobordism.**  For one piece the I-orientations are those of the
cobordism. -/
theorem IsPieceFamily.orientations_eq :
    TranslationFamily.orientations {i} (Finset.singleton_nonempty i) W G P A₀ a₁ a₀ τ =
      c.orientations := by
  obtain ⟨e₁, e₂, e₃, -⟩ := h.data_eq τ
  rw [TranslationFamily.orientations, h.baseConnection_eq, e₁, e₂, e₃]
  rfl

omit h in
/-- **Structures that orient.**  The almost complex structures that orient a cobordism with the ends
`t ≤ 0` and `1 ≤ t` are those of `SingularInstanton.AlmostComplexStructure`. -/
theorem isOrientation_iff (c : CobordismData T a₁ a₀) {K : Gram4} :
    IsOrientation K T 0 1 J₁ J₀ ↔ ∃ j : AlmostComplexStructure T J₁ J₀, j.toFun = K := by
  constructor
  · rintro ⟨hK, h⟩
    refine ⟨⟨K, c.surface_ends, hK, ⟨fun t ht x hx => ?_, fun t ht x hx => ?_⟩, fun x hx => ?_,
      fun x hx => ?_⟩, rfl⟩
    · obtain ⟨⟨r, -, h⟩, -⟩ := h x hx
      exact (h t ht).1
    · obtain ⟨-, r, -, h⟩ := h x hx
      exact (h t ht).1
    · obtain ⟨⟨r, hr, h⟩, -⟩ := h x hx
      exact ⟨r, hr, (h 0 le_rfl).2⟩
    · obtain ⟨-, r, hr, h⟩ := h x hx
      exact ⟨r, hr, (h 1 le_rfl).2⟩
  · rintro ⟨j, rfl⟩
    refine ⟨j.isAlmostComplex, fun x hx => ⟨?_, ?_⟩⟩
    · exact (j.field₁ x hx).imp fun r h => ⟨h.1, fun t ht =>
        ⟨j.invariant.1 t ht x hx, fun k => by rw [j.invariant.1 t ht x hx, h.2]⟩⟩
    · exact (j.field₀ x hx).imp fun r h => ⟨h.1, fun t ht =>
        ⟨j.invariant.2 t ht x hx, fun k => by rw [j.invariant.2 t ht x hx, h.2]⟩⟩

/-- **The I-orientation of an almost complex structure.**  For one piece it is that of the
cobordism. -/
theorem IsPieceFamily.complexOrientation_eq (j : AlmostComplexStructure T J₁ J₀)
    {J : (Fin N → ℝ) → Gram4} (hJ : J 0 = j.toFun) (b₁ b₀ : Border PairPath PairPath) :
    TranslationFamily.complexOrientation {i} (Finset.singleton_nonempty i) W G P A₀ J a₁ J₁ a₀ J₀
      b₁ b₀ τ = c.complexOrientation j c.baseConnection b₁ b₀ := by
  obtain rfl : τ = 0 := (subsingleton_parameterSpace i).elim τ 0
  obtain ⟨e₁, e₂, e₃, e₄⟩ := h.data_eq 0
  obtain ⟨hl, hu⟩ := lower_upper_singleton i 0
  have hJ' : J (0 : parameterSpace {i}).1 = j.toFun := hJ
  simp only [TranslationFamily.complexOrientation, h.baseConnection_eq, e₁, e₂, e₃, e₄, hl, hu, hJ']
  exact Set.ext fun b => and_iff_right ⟨T, c.perturbation, isSingularCobordism_cobordismData c,
    (isOrientation_iff c).2 ⟨j, rfl⟩⟩

omit h in
/-- For one piece there are no parameters to border the linearised operator with. -/
theorem border_singleton (A : PairPath) :
    ({TranslationFamily.border {i} (Finset.singleton_nonempty i) W G P χ τ A} :
      Set (Border PairPath PairPath)) = {b | b.m = 0 ∧ b.n = 0} := by
  have h0 : (TranslationFamily.border {i} (Finset.singleton_nonempty i) W G P χ τ A).m = 0 ∧
      (TranslationFamily.border {i} (Finset.singleton_nonempty i) W G P χ τ A).n = 0 :=
    ⟨by simp [TranslationFamily.border, Border.m], rfl⟩
  exact Set.ext fun b => ⟨fun hb => hb ▸ h0, fun hb => Border.eq_of_level_zero hb h0⟩

/-- **The signs on one cobordism.**  For one piece the signs of isolated solutions on the cobordism
are those of the points of the family. -/
theorem IsPieceFamily.hasSign_of_isCobordismSign (hχ : ∀ j, SmoothOn (χ j) (Metric.sphere 0 1))
    {μ : Set (Border PairPath PairPath)} {β₁ β₀ : Form}
    {o₁ o₀ : Set (Border PairPath PairPath) × Set (Border PairPath PairPath)} {A : PairPath} {σ : ℤ}
    (hA : IsCobordismSign c (J₁, J₀) μ β₁ β₀ o₁ o₀ A σ) :
    HasSign {i} (Finset.singleton_nonempty i) W G P A₀ χ a₁ J₁ a₀ J₀ μ β₁ β₀ o₁ o₀ τ A σ := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := h.data_eq τ
  obtain ⟨hβ, hA, hμ, ho₁, ho₀, κ₁, κ₀, k₁, k₀, hs⟩ := hA
  have h0 : Module.finrank ℝ (parameterSpace {i}) = 0 :=
    Module.finrank_zero_iff.2 (subsingleton_parameterSpace i)
  refine ⟨⟨h.isRegular_of_surjOn hχ τ hβ.1 hβ.2 hA.1 hA.2.2.surjOn, ?_⟩,
    (h.orientations_eq τ).ge hμ, ⟨ho₁, ho₀⟩, κ₁, κ₀, k₁, k₀, ?_⟩
  · simpa [HasDimension, e₁, e₂, e₃, h0] using HasIndex.of_bijOn hA.2.2
  · rw [h.baseConnection_eq τ, e₁, e₂, e₃, border_singleton τ]
    simpa [pointWeight, quotientSign] using hs

/-- For tame data these are all signs of points of the family. -/
theorem IsPieceFamily.hasSign_iff (hc : CobordismSignSanity.IsTameData c)
    (hχ : ∀ j, SmoothOn (χ j) (Metric.sphere 0 1)) {μ : Set (Border PairPath PairPath)}
    {β₁ β₀ : Form} {o₁ o₀ : Set (Border PairPath PairPath) × Set (Border PairPath PairPath)}
    {A : PairPath} {σ : ℤ} :
    HasSign {i} (Finset.singleton_nonempty i) W G P A₀ χ a₁ J₁ a₀ J₀ μ β₁ β₀ o₁ o₀ τ A σ ↔
      IsCobordismSign c (J₁, J₀) μ β₁ β₀ o₁ o₀ A σ := by
  refine ⟨fun hA => ?_, h.hasSign_of_isCobordismSign τ hχ⟩
  obtain ⟨e₁, e₂, e₃, e₄⟩ := h.data_eq τ
  obtain ⟨hA, hμ, ho, κ₁, κ₀, k₁, k₀, hs⟩ := hA
  obtain ⟨-, B₁, hB₁, B₀, hB₀, -⟩ := hA.1.1
  refine ⟨⟨hB₁.1, hB₀.1⟩, ⟨hA.1.2.1.isInstanton e₁ e₂ e₃ e₄, ?_⟩, (h.orientations_eq τ).le hμ,
    ho.1, ho.2, κ₁, κ₀, k₁, k₀, ?_⟩
  · exact ((hA.1.surjOn e₁ e₂ e₃ e₄ hc.secondary₁ hc.secondary₀ hc.incoming hc.outgoing
      hc.equation hc.flat hB₁.1 hB₀.1).2 0 hA.2).2 rfl
  · rw [h.baseConnection_eq τ, e₁, e₂, e₃, border_singleton τ] at hs
    simpa [pointWeight, quotientSign] using hs

/-- **Each isolated solution has exactly one sign**, for an I-orientation and orientations of its
limits. -/
theorem IsPieceFamily.existsUnique_hasSign (hc : CobordismSignSanity.IsTameData c)
    (hχ : ∀ j, SmoothOn (χ j) (Metric.sphere 0 1)) {μ : Set (Border PairPath PairPath)}
    (hμ : μ ∈ c.orientations) {β₁ β₀ : Form} (h₁ : β₁ ∈ criticalPoints a₁)
    (h₀ : β₀ ∈ criticalPoints a₀)
    {o₁ o₀ : Set (Border PairPath PairPath) × Set (Border PairPath PairPath)}
    (ho₁ : o₁ ∈ endOrientations a₁ J₁ a₁.basepoint ×ˢ endOrientations a₁ J₁ β₁)
    (ho₀ : o₀ ∈ endOrientations a₀ J₀ a₀.basepoint ×ˢ endOrientations a₀ J₀ β₀) {A : PairPath}
    (hA : c.IsInstanton β₁ β₀ A)
    (hA' : IsIsolatedInstanton c.complement c.metric c.perturbation c.model M₁ M₀ β₁ β₀ A) :
    ∃! σ, HasSign {i} (Finset.singleton_nonempty i) W G P A₀ χ a₁ J₁ a₀ J₀ μ β₁ β₀ o₁ o₀ τ A σ := by
  obtain ⟨σ, hσ, hu⟩ := CobordismSignSanity.existsUnique_isCobordismSign (J := (J₁, J₀)) hc h₁ h₀ hA
    hA' hμ ho₁ ho₀
  exact ⟨σ, h.hasSign_of_isCobordismSign τ hχ hσ, fun σ' h' =>
    hu σ' ((h.hasSign_iff τ hc hχ).1 h')⟩

end OnePiece

/-! ### The count on one cobordism -/

/-- Counts of corresponding points are equal. -/
theorem signedSum_congr_equiv {P Q X Y : Type} {R₁ : AddSubgroup (P →₀ ℤ)}
    {R₀ : AddSubgroup (Q →₀ ℤ)} {N : P → Q → X → ℤ → Prop} {N' : P → Q → Y → ℤ → Prop} (e : X ≃ Y)
    (h : ∀ p q x σ, N p q x σ ↔ N' p q (e x) σ) (c : (P →₀ ℤ) ⧸ R₁) :
    (signedSum N c : (Q →₀ ℤ) ⧸ R₀) = signedSum N' c :=
  finsum_congr fun z => congrArg (· • z) (Nat.card_congr (e.subtypeEquiv fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr_left' (h ..)))

section OnePiece

variable {n₁ n₀ : ℕ} {Γ₁ : SphereLink n₁} {Γ₀ : SphereLink n₀} {T : Set (ℝ × ℍ[ℝ])} {M₁ M₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link}
  {c : CobordismData T a₁ a₀} {N : ℕ} {i : Fin N}
  {W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ]} {G : (Fin N → ℝ) → Gram4}
  {P : (Fin N → ℝ) → ℝ → Form → Form} {A₀ : (Fin N → ℝ) → PairPath} {χ : Fin N → ℍ[ℝ] → ℝ}
  {J : (Fin N → ℝ) → Gram4}

/-- **The count on one cobordism.**  For one piece over regular data on a cobordism the count is the
chain map of the cobordism. -/
theorem IsPieceFamily.chainMap_eq (h : IsPieceFamily c i W G P A₀)
    (hc : CobordismSignSanity.IsTameData c) (hχ : ∀ j, SmoothOn (χ j) (Metric.sphere 0 1))
    (j : AlmostComplexStructure T J₁ J₀) (hJ : J 0 = j.toFun) (hT : IsClosedPart T ∅)
    (hreg : ∀ c' ∈ c.bundles ∅, c'.IsTransverse) (τ₁ : baseFramings a₁ J₁)
    (τ₀ : baseFramings a₀ J₀) :
    TranslationFamily.chainMap {i} (Finset.singleton_nonempty i) W G P A₀ J χ (a₁ := a₁)
      (a₀ := a₀) τ₁ τ₀ = cobordismChainMap c j hT hreg τ₁ τ₀ := by
  have := subsingleton_parameterSpace i
  let e : parameterSpace {i} × Set PairPath ≃ Set PairPath :=
    ⟨Prod.snd, fun O => (0, O), fun _ => Prod.ext (Subsingleton.elim _ _) rfl, fun _ => rfl⟩
  refine CobordismMapSanity.chainHom_ext fun p =>
    ((countHom_single _ p 1).trans (one_zsmul _)).trans
      ((signedSum_congr_equiv e (fun p q O σ => ?_) _).trans
        ((countHom_single _ p 1).trans (one_zsmul _)).symm)
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  simp only [AuxData.tame_eq hc.incoming, AuxData.tame_eq hc.outgoing, c.bundles_empty,
    CobordismData.fullModuliSpace, Set.mem_singleton_iff, exists_eq_left,
    h.hasSign_iff _ hc hχ, h.complexOrientation_eq _ j hJ, (h.data_eq O.1).1]
  constructor
  · rintro ⟨-, A, o₁, o₀, hO, h₁, h₀, hs⟩
    have hm := CobordismSignSanity.isCobordismSign_mem_moduliSpace hs
    rw [← hO] at hm
    exact ⟨Set.mem_iUnion₂.2 ⟨c, rfl, hm⟩, A, o₁, o₀, hO, h₁, h₀, hs⟩
  · rintro ⟨-, A, o₁, o₀, hO, h₁, h₀, hs⟩
    refine ⟨?_, A, o₁, o₀, hO, h₁, h₀, hs⟩
    have := ((h.hasSign_iff O.1 hc hχ).2 hs).1.1.1
    rwa [(h.data_eq O.1).1, ← show O.2 = _ from hO] at this

end OnePiece

/-! ### The Hopf link -/

section Hopf

open FurtherNotions.HopfInstanton (roundData)

variable {N : ℕ} (I : Finset (Fin N)) (hI : I.Nonempty)

/-- The cylinder over the Hopf link of two great circles with its arc, with the round metric and
without perturbation, is a family of cobordisms for any pieces. -/
theorem isFamilyBetween_greatHopf :
    IsFamilyBetween I hI (cylinderSlices greatHopf N) (cylinderGram roundData N)
      (cylinderTerm roundData N) (fun _ _ => (0, hopfModel)) roundData roundData :=
  isFamilyBetween_cylinder hI roundData (fun _ _ => roundData.isAdmissible.2.2.2.1)
    (fun _ _ _ _ _ => contDiff_const) (fun _ _ _ => rfl) fun _ _ _ => rfl

/-- **The flat connection** of the Hopf link, constant in the time, is a solution for every
parameter.  Its point contains all connections that agree with it off the link and the arc. -/
theorem exists_mem_moduliSpace_greatHopf (τ : parameterSpace I) :
    ∃ O, (τ, O) ∈ TranslationFamily.moduliSpace I hI (cylinderSlices greatHopf N)
        (cylinderGram roundData N) (cylinderTerm roundData N) (fun _ _ => (0, hopfModel)) roundData
        roundData hopfModel hopfModel ∧
      ∀ A : PairPath, (∀ t, restrict greatHopf.complement (A t) =
        restrict greatHopf.complement (0, hopfModel)) → A ∈ O := by
  have hM := CobordismSignSanity.isIsolatedInstanton_roundData.1
  refine ⟨_, exists_mem_moduliSpace (isFamilyBetween_greatHopf I hI) hM hM
    (AuxData.isSolution_constant roundData hI hM τ), fun A hA => ⟨fun _ _ => 1, contDiffOn_const,
      fun _ _ _ => norm_one, fun t x hx => ⟨?_, fun k => ?_⟩⟩⟩
  · change x ∈ greatHopf.complement at hx
    simpa [restrict, hx] using congrFun (congrArg Prod.fst (hA t)) x
  · change x ∈ greatHopf.complement at hx
    simpa [restrict, hx, gaugeTransform, frameDeriv] using
      congrFun (congrFun (congrArg Prod.snd (hA t)) k) x

/-- **Regular and isolated points.**  The flat connection is regular for all smooth functions `χ i`,
and the moduli space has at it the dimension of `Ğ`, as the pieces move without effect.  So it is an
isolated point for one piece only. -/
theorem isIsolated_greatHopf {χ : Fin N → ℍ[ℝ] → ℝ} (hχ : ∀ i, SmoothOn (χ i) (Metric.sphere 0 1))
    (τ : parameterSpace I) :
    IsRegular I hI (cylinderSlices greatHopf N) (cylinderGram roundData N)
        (cylinderTerm roundData N) (fun _ _ => (0, hopfModel)) χ roundData roundData τ hopfModel
        hopfModel (fun _ => (0, hopfModel)) ∧
      HasDimension I (cylinderSlices greatHopf N) (cylinderGram roundData N)
        (cylinderTerm roundData N) τ (fun _ => (0, hopfModel)) (I.card - 1) ∧
      (TranslationFamily.IsIsolated I hI (cylinderSlices greatHopf N) (cylinderGram roundData N)
        (cylinderTerm roundData N) (fun _ _ => (0, hopfModel)) χ roundData roundData τ hopfModel
        hopfModel (fun _ => (0, hopfModel)) ↔ I.card = 1) := by
  have hM := CobordismSignSanity.isIsolatedInstanton_roundData.1
  have hT : IsTame greatHopf.complement roundData.metric hopfModel roundData.perturbation :=
    FurtherNotions.HopfInstanton.isTame_zero roundData.isAdmissible.2.2.1 roundData.isSingularModel
  have hb := FurtherProofs.Orbifold.bijOn_cobordismOperator_of_isTame hT
    roundData.isAdmissible.2.2.1 roundData.isSingularModel hM.1 (roundData.isAdmissible.1 _ hM).1
  have h0 (B : Form) : variation greatHopf.complement roundData.perturbation B = 0 :=
    variation_zero greatHopf.isClosed_singularSet.isOpen_compl greatHopf.complement_eq_inter B
  -- the equation holds for all metrics
  have he (t : ℝ) (k : Fin 3) {x : ℍ[ℝ]} (hx : x ∈ greatHopf.complement) :
      familyEquation I (cylinderGram roundData N) (cylinderTerm roundData N) χ τ
        (fun _ => (0, hopfModel)) t k x = fun _ => 0 := by
    have hF (l : Fin 3) : curvatureForm hopfModel l x = 0 :=
      curvatureForm_hopfModel (mem_complement_greatHopf_iff.1 hx).2 l
    have hE : curvatureElectric (fun _ => (0, hopfModel)) t = 0 := funext₂ fun l y => by
      simp [curvatureElectric, covDeriv, frameDeriv, Ring.lie_def]
    have hP (B : Form) : starTwo roundData.metric 0 k x = 0 := by simp [starTwo]
    funext v
    simp [familyEquation, TranslationFamily.equation, selfDualPart, hE, hF, h0, starTwo,
      starElectric]
  have hr : IsRegular I hI (cylinderSlices greatHopf N) (cylinderGram roundData N)
      (cylinderTerm roundData N) (fun _ _ => (0, hopfModel)) χ roundData roundData τ hopfModel
      hopfModel (fun _ => (0, hopfModel)) := by
    refine ⟨exists_mem_moduliSpace (isFamilyBetween_greatHopf I hI) hM hM
      (AuxData.isSolution_constant roundData hI hM τ),
      AuxData.isSolution_constant roundData hI hM τ, ⟨hχ, fun v t x => Iff.rfl⟩,
      fun t k x hx => ?_, fun w hw => ?_⟩
    · rw [he t k hx]
      exact differentiableAt_const _
    · obtain ⟨u, hu, e⟩ := hb.2.surjOn hw
      refine ⟨u, hu, 0, .of_forall fun p => ?_⟩
      have hz : (valueAt (variationField I (cylinderSlices greatHopf N) (cylinderGram roundData N)
          (cylinderTerm roundData N) χ τ (fun _ => (0, hopfModel)) 0) p).2 = 0 := funext fun k => by
        simp [valueAt, variationField, restrict]
      rw [hz, add_zero]
      exact congrArg (fun q : SectionClass => (q p).2) e
  have h1 := isIsolated_iff_of_bijOn (hI := hI) (W := cylinderSlices greatHopf N)
    (G := cylinderGram roundData N) (P := cylinderTerm roundData N)
    (A₀ := fun _ _ => (0, hopfModel)) (χ := χ) (a₁ := roundData) (a₀ := roundData)
    (β₁ := hopfModel) (β₀ := hopfModel) (τ := τ) (A := fun _ => (0, hopfModel)) hb.1 hb.2
  exact ⟨hr, h1.1, h1.2 hr⟩

/-- **What fails.**  For a function `χ i` that is not smooth no perturbation over the cylinder is
good in the dimension of `Ğ`. -/
theorem not_isRegularModuli_greatHopf {χ : Fin N → ℍ[ℝ] → ℝ} {i : Fin N}
    (hχ : ¬SmoothOn (χ i) (Metric.sphere 0 1)) {d : WithTop ℤ}
    (hd : ((I.card - 1 : ℤ) : WithTop ℤ) ≤ d) :
    ¬IsRegularModuli I hI (cylinderSlices greatHopf N) (cylinderGram roundData N)
      (cylinderTerm roundData N) (fun _ _ => (0, hopfModel)) χ roundData roundData d := fun h => by
  have hM := CobordismSignSanity.isIsolatedInstanton_roundData.1
  have hs := AuxData.isSolution_constant roundData hI hM (0 : parameterSpace I)
  exact hχ ((h.2 hopfModel hopfModel 0 _ (exists_mem_moduliSpace h.1 hM hM hs) hs _ hd
    (isIsolated_greatHopf I hI (χ := 0) (fun _ => contDiffOn_const) 0).2.1).2.2.1.1 i)

end Hopf

/-! ### Signs -/

/-- **The weight of a point** is the sign of moving the simultaneous translation past `d` parameters
and of reversing the order of these. -/
theorem pointWeight_eq (d : ℕ) : pointWeight d =
    (Equiv.Perm.sign (finRotate (d + 1)) : ℤ) * (Equiv.Perm.sign (Fin.revPerm (n := d)) : ℤ) := by
  have h : Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin d)) = (-1) ^ ∑ r : Fin d, (r : ℕ) := by
    rw [Equiv.Perm.sign_eq_prod_prod_Iio, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_eq_pow_card (b := -1) fun i hi => if_neg ?_, Fin.card_Iio]
    simpa [Fin.rev_lt_rev] using (Finset.mem_Iio.1 hi).le
  rw [pointWeight, quotientSign, sign_finRotate, h, Fin.sum_univ_eq_sum_range (fun r => r),
    Finset.sum_range_id]
  push_cast
  rfl

/-- It cancels the quadratic part of the exponent `s(v, u)` in Definition 6.6, where `v` and `u`
differ at `d + 1` places. -/
theorem pointWeight_eq_choose (d : ℕ) : pointWeight d = (-1) ^ (d + 1).choose 2 := by
  rw [pointWeight, quotientSign, ← pow_add, ← Nat.choose_two_right, Nat.choose_succ_succ' d 1,
    Nat.choose_one_right]

/-- For two sets of pieces the weights differ from that of all pieces by the sign of exchanging the
two sets. -/
theorem pointWeight_add (a b : ℕ) :
    pointWeight (a + b + 1) = (-1) ^ ((a + 1) * (b + 1)) * pointWeight a * pointWeight b := by
  have h : (a + b + 1 + 1).choose 2 =
      (a + 1) * (b + 1) + (a + 1).choose 2 + (b + 1).choose 2 := by
    refine Nat.cast_injective (R := ℚ) ?_
    push_cast [Nat.cast_choose_two]
    ring
  rw [pointWeight_eq_choose, pointWeight_eq_choose, pointWeight_eq_choose, h, pow_add, pow_add]

/-- **The orientation of the parameters.**  Simultaneous translation, followed by the directions of
the parameters, is a positive basis of `ℝ^I`. -/
theorem det_direction_pos (d : ℕ) (h : ((Finset.univ : Finset (Fin (d + 1))).erase
    (Finset.univ.min' Finset.univ_nonempty)).card = d) :
    0 < (Matrix.of (Fin.cons (fun _ => (1 : ℝ)) fun j : Fin d =>
      (direction Finset.univ Finset.univ_nonempty (Fin.cast h.symm j)).1)).det := by
  have h0 : (Finset.univ : Finset (Fin (d + 1))).min' Finset.univ_nonempty = 0 :=
    le_antisymm (Finset.min'_le _ _ (Finset.mem_univ _)) (Fin.zero_le _)
  have h1 (j : Fin d) : ((Finset.univ : Finset (Fin (d + 1))).erase
      (Finset.univ.min' Finset.univ_nonempty)).orderEmbOfFin rfl (Fin.cast h.symm j) = j.succ := by
    have := congrFun (Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin (d + 1))).erase
      (Finset.univ.min' Finset.univ_nonempty)) rfl (f := fun j => (Fin.cast h j).succ)
      (fun j => Finset.mem_erase.2 ⟨fun e => Fin.succ_ne_zero _ (e.trans h0), Finset.mem_univ _⟩)
      (fun i j hij => Fin.succ_lt_succ_iff.2 hij)) (Fin.cast h.symm j)
    exact this.symm
  have h3 (j : Fin d) (i : Fin (d + 1)) :
      (direction Finset.univ Finset.univ_nonempty (Fin.cast h.symm j)).1 i =
        (if i = j.succ then 1 else 0) - if i = 0 then 1 else 0 := by
    rw [FamilyCountSanity.direction_apply, h1, h0]
  let e := (finSuccEquiv d).trans (Equiv.optionEquivSumPUnit (Fin d))
  have h2 : (Matrix.of (Fin.cons (fun _ => (1 : ℝ)) fun j : Fin d =>
      (direction Finset.univ Finset.univ_nonempty (Fin.cast h.symm j)).1)) =
      (Matrix.fromBlocks 1 (Matrix.of fun _ (_ : Unit) => -1) (Matrix.of fun _ _ => 1) 1).submatrix
        e e := by
    ext i j
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp [h3, e, Matrix.one_apply, Fin.succ_inj, eq_comm]
  rw [h2, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_one₁₁]
  simp [Matrix.mul_apply]
  positivity

section Signs

variable {N : ℕ} {I : Finset (Fin N)} {hI : I.Nonempty} {W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ]}
  {G : (Fin N → ℝ) → Gram4} {P : (Fin N → ℝ) → ℝ → Form → Form} {A₀ : (Fin N → ℝ) → PairPath}
  {χ : Fin N → ℍ[ℝ] → ℝ} {n₁ n₀ : ℕ} {Γ₁ : SphereLink n₁} {Γ₀ : SphereLink n₀} {M₁ M₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link}
  {μ μ' : Set (Border PairPath PairPath)} {β₁ β₀ : Form}
  {o₁ o₁' o₀ o₀' : Set (Border PairPath PairPath) × Set (Border PairPath PairPath)}
  {τ : parameterSpace I} {A : PairPath} {σ σ' : ℤ}

/-- **Signs belong to isolated points** of the moduli space, where its dimension is zero, for smooth
functions `χ i`. -/
theorem mem_moduliSpace_of_hasSign
    (h : HasSign I hI W G P A₀ χ a₁ J₁ a₀ J₀ μ β₁ β₀ o₁ o₀ τ A σ) :
    (τ, cobordismGaugeOrbit (W τ) A) ∈
        TranslationFamily.moduliSpace I hI W G P A₀ a₁ a₀ β₁ β₀ ∧
      HasDimension I W G P τ A 0 ∧ ∀ i, SmoothOn (χ i) (Metric.sphere 0 1) :=
  ⟨h.1.1.1, h.1.2, h.1.1.2.2.1.1⟩

/-- A sign is `1` or `-1`. -/
theorem isUnit_of_hasSign (h : HasSign I hI W G P A₀ χ a₁ J₁ a₀ J₀ μ β₁ β₀ o₁ o₀ τ A σ) :
    IsUnit σ := by
  obtain ⟨-, -, -, κ₁, κ₀, -, -, h, -⟩ := h
  exact isUnit_of_mul_isUnit_right (Int.isUnit_iff.2 h)

/-- The limits of a point with a sign are critical points. -/
theorem mem_criticalPoints_of_hasSign
    (h : HasSign I hI W G P A₀ χ a₁ J₁ a₀ J₀ μ β₁ β₀ o₁ o₀ τ A σ) :
    β₁ ∈ criticalPoints a₁ ∧ β₀ ∈ criticalPoints a₀ := by
  obtain ⟨-, B₁, h₁, B₀, h₀, -⟩ := h.1.1.1
  exact ⟨h₁.1, h₀.1⟩

theorem pointWeight_ne_zero (d : ℕ) : pointWeight d ≠ 0 := by
  simp [pointWeight, quotientSign]

/-- The I-orientations of a cobordism of the family contain framings. -/
theorem orientation_nonempty (hμ : μ ∈ TranslationFamily.orientations I hI W G P A₀ a₁ a₀ τ) :
    μ.Nonempty :=
  SobolevData.nonempty_of_mem_orientations (cobordismOperator_map_zero ..) hμ

variable (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
  (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
include ha₁ ha₀

/-- **A point has at most one sign.** -/
theorem hasSign_unique (h : HasSign I hI W G P A₀ χ a₁ J₁ a₀ J₀ μ β₁ β₀ o₁ o₀ τ A σ)
    (h' : HasSign I hI W G P A₀ χ a₁ J₁ a₀ J₀ μ β₁ β₀ o₁ o₀ τ A σ') : σ = σ' := by
  obtain ⟨hβ₁, hβ₀⟩ := mem_criticalPoints_of_hasSign h
  obtain ⟨-, hμ, ⟨h₁, h₀⟩, κ₁, κ₀, k₁, k₀, h⟩ := h
  obtain ⟨-, -, -, _, _, k₁', k₀', h'⟩ := h'
  obtain rfl := (a₁.existsUnique_isPathOrientation ha₁ J₁ hβ₁ h₁).unique k₁ k₁'
  obtain rfl := (a₀.existsUnique_isPathOrientation ha₀ J₀ hβ₀ h₀).unique k₀ k₀'
  exact mul_left_cancel₀ (pointWeight_ne_zero _) (CobordismSignSanity.hasJoinedSign_unique
    (Set.singleton_nonempty _) (k₁.nonempty ha₁ hβ₁) (k₀.nonempty ha₀ hβ₀)
    (orientation_nonempty hμ) h h')

/-- **The opposite I-orientation** gives the opposite sign. -/
theorem hasSign_reverse
    (hs : (cobordismSpaces (W τ) (G τ)).HasSigns (cobordismOperator (W τ) (G τ) (P τ)
      (TranslationFamily.baseConnection I hI A₀ a₁ a₀ τ)))
    (h : HasSign I hI W G P A₀ χ a₁ J₁ a₀ J₀ μ β₁ β₀ o₁ o₀ τ A σ)
    (h' : HasSign I hI W G P A₀ χ a₁ J₁ a₀ J₀ μ' β₁ β₀ o₁ o₀ τ A σ') (hne : μ ≠ μ') : σ' = -σ := by
  obtain ⟨hβ₁, hβ₀⟩ := mem_criticalPoints_of_hasSign h
  obtain ⟨-, hμ, ⟨h₁, h₀⟩, κ₁, κ₀, k₁, k₀, h⟩ := h
  obtain ⟨-, hμ', -, _, _, k₁', k₀', h'⟩ := h'
  obtain rfl := (a₁.existsUnique_isPathOrientation ha₁ J₁ hβ₁ h₁).unique k₁ k₁'
  obtain rfl := (a₀.existsUnique_isPathOrientation ha₀ J₀ hβ₀ h₀).unique k₀ k₀'
  exact mul_left_cancel₀ (pointWeight_ne_zero _) ((CobordismSignSanity.hasJoinedSign_opposite
    (hs.exists_negRow_mem hμ hμ' hne) (Set.singleton_nonempty _) (k₁.nonempty ha₁ hβ₁)
    (k₀.nonempty ha₀ hβ₀) h h').trans (mul_neg _ _).symm)

/-- **Opposite orientations** of the incoming limit have opposite signs. -/
theorem hasSign_opposite_left (h : HasSign I hI W G P A₀ χ a₁ J₁ a₀ J₀ μ β₁ β₀ o₁ o₀ τ A σ)
    (h' : HasSign I hI W G P A₀ χ a₁ J₁ a₀ J₀ μ β₁ β₀ o₁' o₀ τ A σ')
    (hne : o₁.1 ≠ o₁'.1 ∧ o₁.2 = o₁'.2 ∨ o₁.1 = o₁'.1 ∧ o₁.2 ≠ o₁'.2) : σ' = -σ := by
  obtain ⟨hβ₁, hβ₀⟩ := mem_criticalPoints_of_hasSign h
  obtain ⟨-, hμ, ⟨h₁, h₀⟩, κ₁, κ₀, k₁, k₀, h⟩ := h
  obtain ⟨-, -, ⟨h₁', -⟩, _, _, k₁', k₀', h'⟩ := h'
  obtain rfl := (a₀.existsUnique_isPathOrientation ha₀ J₀ hβ₀ h₀).unique k₀ k₀'
  exact mul_left_cancel₀ (pointWeight_ne_zero _) ((CobordismSignSanity.hasJoinedSign_opposite_left
    (k₁.exists_negRow_mem ha₁ hβ₁ h₁ h₁' k₁' hne) (Set.singleton_nonempty _)
    (k₀.nonempty ha₀ hβ₀) (orientation_nonempty hμ) h h').trans (mul_neg _ _).symm)

/-- The same holds at the outgoing limit. -/
theorem hasSign_opposite_right (h : HasSign I hI W G P A₀ χ a₁ J₁ a₀ J₀ μ β₁ β₀ o₁ o₀ τ A σ)
    (h' : HasSign I hI W G P A₀ χ a₁ J₁ a₀ J₀ μ β₁ β₀ o₁ o₀' τ A σ')
    (hne : o₀.1 ≠ o₀'.1 ∧ o₀.2 = o₀'.2 ∨ o₀.1 = o₀'.1 ∧ o₀.2 ≠ o₀'.2) : σ' = -σ := by
  obtain ⟨hβ₁, hβ₀⟩ := mem_criticalPoints_of_hasSign h
  obtain ⟨-, hμ, ⟨h₁, h₀⟩, κ₁, κ₀, k₁, k₀, h⟩ := h
  obtain ⟨-, -, ⟨-, h₀'⟩, _, _, k₁', k₀', h'⟩ := h'
  obtain rfl := (a₁.existsUnique_isPathOrientation ha₁ J₁ hβ₁ h₁).unique k₁ k₁'
  exact mul_left_cancel₀ (pointWeight_ne_zero _) ((CobordismSignSanity.hasJoinedSign_opposite_right
    (k₀.exists_negRow_mem ha₀ hβ₀ h₀ h₀' k₀' hne) (Set.singleton_nonempty _)
    (k₁.nonempty ha₁ hβ₁) (orientation_nonempty hμ) h h').trans (mul_neg _ _).symm)

end Signs

/-! ### The ends of a moduli space of dimension one -/

section Ends

variable {N : ℕ} {I : Finset (Fin N)} {hI : I.Nonempty} {W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ]}
  {G : (Fin N → ℝ) → Gram4} {P : (Fin N → ℝ) → ℝ → Form → Form} {A₀ : (Fin N → ℝ) → PairPath}
  {χ : Fin N → ℍ[ℝ] → ℝ} {n₁ n₀ : ℕ} {Γ₁ : SphereLink n₁} {Γ₀ : SphereLink n₀} {M₁ M₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link}
  {μ : Set (Border PairPath PairPath)} {β₁ β₀ : Form}
  {o₁ o₀ : Set (Border PairPath PairPath) × Set (Border PairPath PairPath)}
  {τ : parameterSpace I} {A : PairPath} {σ σ' : ℤ}

variable (I hI W G P A₀ χ a₁ J₁ a₀ J₀ μ β₁ β₀ o₁ o₀ τ A) in
/-- The orientations that the derivatives along the parameters, the framings of the two limits and
the I-orientation `μ` give at the solution `A` differ by the sign `s`. -/
def IsBorderSign (s : ℤ) : Prop :=
  ∃ κ₁ κ₀, a₁.IsPathOrientation J₁ β₁ o₁ κ₁ ∧ a₀.IsPathOrientation J₀ β₀ o₀ κ₀ ∧
    HasJoinedSign (W τ) (G τ) (P τ) a₁.basepoint a₀.basepoint β₁ β₀ A
      (baseConnection I hI A₀ a₁ a₀ τ) {border I hI W G P χ τ A} κ₁ κ₀ μ s

/-- A weight and its product with itself. -/
theorem pointWeight_mul_self (d : ℕ) : pointWeight d * pointWeight d = 1 := by
  rw [pointWeight_eq_choose, ← mul_pow]
  simp

/-- The sign of a point in terms of the derivatives along the parameters. -/
theorem isBorderSign (h : HasSign I hI W G P A₀ χ a₁ J₁ a₀ J₀ μ β₁ β₀ o₁ o₀ τ A σ) :
    IsBorderSign I hI W G P A₀ χ a₁ a₀ J₁ J₀ μ β₁ β₀ o₁ o₀ τ A
      (pointWeight (I.erase (I.min' hI)).card * σ) :=
  h.2.2.2

/-- **The incoming end.**  A family of solutions of dimension one breaks into a trajectory `B` on
the incoming end, with the sign `σ'`, and a point with the sign `σ`.  The trajectory leaves
backwards in time, the direction that orients it, by a border `k`.  The product of the two borders
gives `σ' σ` with the sign `(-1)^(dim Ğ)` of the term `m̆_wu d_w` in the proof of Lemma 6.5. -/
theorem hasSign_incoming {b b' : Border PairPath PairPath} {B : ℝ → Form}
    (h' : IsTrajectorySign Γ₁.complement a₁.metric a₁.perturbation (unitField a₁.metric J₁.toFun)
      b b' B σ')
    (h : HasSign I hI W G P A₀ χ a₁ J₁ a₀ J₀ μ β₁ β₀ o₁ o₀ τ A σ) :
    ∃ k s, (cylinderData Γ₁.complement a₁.metric).IsFraming
        (linearizedOperator Γ₁.complement a₁.metric a₁.perturbation B) k ∧
      IsBorderSign I hI W G P A₀ χ a₁ a₀ J₁ J₀ μ β₁ β₀ o₁ o₀ τ A s ∧
      pointWeight (I.erase (I.min' hI)).card *
        ((border I hI W G P χ τ A).productSign k * (σ' * s)) =
          (-1) ^ (I.erase (I.min' hI)).card * (σ' * σ) := by
  obtain ⟨k, -, hm, hn, hk, -⟩ := h'
  refine ⟨k, _, hk, isBorderSign h, ?_⟩
  have h1 : (border I hI W G P χ τ A).productSign k = (-1) ^ (I.erase (I.min' hI)).card := by
    rw [Border.productSign, hm, hn]
    exact congrArg _ (mul_one _)
  rw [h1]
  linear_combination (-1) ^ (I.erase (I.min' hI)).card * (σ' * σ) *
    pointWeight_mul_self (I.erase (I.min' hI)).card

/-- **The outgoing end.**  Here the trajectory leaves forwards in time, against the direction that
orients it, which gives the sign of the term `d_u m̆_wu`. -/
theorem hasSign_outgoing {b b' : Border PairPath PairPath} {B : ℝ → Form}
    (h : HasSign I hI W G P A₀ χ a₁ J₁ a₀ J₀ μ β₁ β₀ o₁ o₀ τ A σ)
    (h' : IsTrajectorySign Γ₀.complement a₀.metric a₀.perturbation (unitField a₀.metric J₀.toFun)
      b b' B σ') :
    ∃ k s, (cylinderData Γ₀.complement a₀.metric).IsFraming
        (linearizedOperator Γ₀.complement a₀.metric a₀.perturbation B) k ∧
      IsBorderSign I hI W G P A₀ χ a₁ a₀ J₁ J₀ μ β₁ β₀ o₁ o₀ τ A s ∧
      pointWeight (I.erase (I.min' hI)).card *
        (k.productSign (border I hI W G P χ τ A) * (s * -σ')) = -(σ * σ') := by
  obtain ⟨k, -, hm, hn, hk, -⟩ := h'
  refine ⟨k, _, hk, isBorderSign h, ?_⟩
  rw [Border.productSign, hm, zero_mul, pow_zero]
  linear_combination -(σ * σ') * pointWeight_mul_self (I.erase (I.min' hI)).card

/-- **Between the pieces.**  Here the pieces separate: a point `A'` over the family of the earlier
pieces, with the sign `σ'`, is followed by a point `A` over that of the later ones, with the sign
`σ`.  The time by which they separate is one more parameter.  It stands between those of the earlier
and those of the later pieces, as `Ğ_wu = Ğ_wv × ℝ × Ğ_vu`, and the later ones are moved past the
others, as the border of the later point comes first.  The product of the two borders gives `σ σ'`
with the sign of the term `m̆_vu m̆_wv`. -/
theorem hasSign_between {n₂ : ℕ} {Γ₂ : SphereLink n₂} {M₂ : Form} {a₂ : AuxData Γ₂ M₂}
    {J₂ : TangentField Γ₂.link} {I' : Finset (Fin N)} {hI' : I'.Nonempty}
    {W' : (Fin N → ℝ) → ℝ → Set ℍ[ℝ]} {G' : (Fin N → ℝ) → Gram4}
    {P' : (Fin N → ℝ) → ℝ → Form → Form} {A₀' : (Fin N → ℝ) → PairPath}
    {μ' : Set (Border PairPath PairPath)} {β₂ : Form}
    {o₂ : Set (Border PairPath PairPath) × Set (Border PairPath PairPath)}
    {τ' : parameterSpace I'} {A' : PairPath} {d d' : ℕ}
    (hd' : (I'.erase (I'.min' hI')).card = d') (hd : (I.erase (I.min' hI)).card = d)
    (h' : HasSign I' hI' W' G' P' A₀' χ a₂ J₂ a₁ J₁ μ' β₂ β₁ o₂ o₁ τ' A' σ')
    (h : HasSign I hI W G P A₀ χ a₁ J₁ a₀ J₀ μ β₁ β₀ o₁ o₀ τ A σ) :
    ∃ s' s, IsBorderSign I' hI' W' G' P' A₀' χ a₂ a₁ J₂ J₁ μ' β₂ β₁ o₂ o₁ τ' A' s' ∧
      IsBorderSign I hI W G P A₀ χ a₁ a₀ J₁ J₀ μ β₁ β₀ o₁ o₀ τ A s ∧
      pointWeight (d' + d + 1) * ((-1) ^ (d * (d' + 1)) *
        ((border I hI W G P χ τ A).productSign (border I' hI' W' G' P' χ τ' A') * (s * s'))) =
          (-1) ^ ((d + 1) * d' + 1) * (σ * σ') := by
  subst hd hd'
  refine ⟨_, _, isBorderSign h', isBorderSign h, ?_⟩
  set d' := (I'.erase (I'.min' hI')).card
  set d := (I.erase (I.min' hI)).card
  have h1 : (border I hI W G P χ τ A).productSign (border I' hI' W' G' P' χ τ' A') =
      (-1) ^ (d * d') := rfl
  have h2 : (-1 : ℤ) ^ ((d' + 1) * (d + 1)) * (-1) ^ (d * (d' + 1)) * (-1) ^ (d * d') =
      (-1) ^ ((d + 1) * d' + 1) := by
    rw [← pow_add, ← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := _ + 1)]
    congr 1
    have : (d' + 1) * (d + 1) + d * (d' + 1) + d * d' = (d + 1) * d' + 1 + 2 * (d * d' + d) := by
      ring
    omega
  rw [h1, pointWeight_add, ← h2]
  linear_combination (-1) ^ ((d' + 1) * (d + 1)) * (-1) ^ (d * (d' + 1)) * (-1) ^ (d * d') *
    (σ * σ') * (pointWeight d * pointWeight d * pointWeight_mul_self d' + pointWeight_mul_self d)

end Ends

/-! ### Counts -/

section Count

open NaturalSanity (OrientedCritical chainOf)

variable {N : ℕ} (I : Finset (Fin N)) (hI : I.Nonempty) (W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ])
  (G : (Fin N → ℝ) → Gram4) (P : (Fin N → ℝ) → ℝ → Form → Form) (A₀ : (Fin N → ℝ) → PairPath)
  (J : (Fin N → ℝ) → Gram4) (χ : Fin N → ℍ[ℝ] → ℝ) {n₁ n₀ : ℕ} {Γ₁ : SphereLink n₁}
  {Γ₀ : SphereLink n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀}
  {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link} {τ₁ τ₀ : Border PairPath PairPath}

/-- The solution `A` at the parameter `τ` carries the oriented critical point `p` to `σ` times the
oriented critical point `q`, for the I-orientations of the almost complex structures and the
framings of the base points of `p` and `q`. -/
def IsCounted (p : OrientedCritical a₁ J₁) (q : OrientedCritical a₀ J₀) (τ : parameterSpace I)
    (A : PairPath) (σ : ℤ) : Prop :=
  ∃ o₁ o₀, HasSign I hI W G P A₀ χ a₁.tame J₁ a₀.tame J₀ (TranslationFamily.complexOrientation I hI
      W G P A₀ J a₁.tame J₁ a₀.tame J₀ p.1.2.1 q.1.2.1 τ) p.1.1 q.1.1 o₁ o₀ τ A σ ∧
    p.1.2 ∈ o₁.1 ×ˢ o₁.2 ∧ q.1.2 ∈ o₀.1 ×ˢ o₀.2

variable {I hI W G P A₀ J χ}

/-- **The formula for the count.**  If the solutions `A i` at the parameters `τ i` lie in different
points and are all that carry the chain of the oriented critical point `p`, each to `σ i` times that
of `q i`, the count carries `p` to `∑ᵢ σ i q i`. -/
theorem chainMap_eq_sum {p : OrientedCritical a₁ J₁} {k : ℕ} {τ : Fin k → parameterSpace I}
    {A : Fin k → PairPath} {q : Fin k → OrientedCritical a₀ J₀} {σ : Fin k → ℤ}
    (hp : p.1.2.1 = τ₁) (hA : ∀ i, (q i).1.2.1 = τ₀ ∧
      IsCounted I hI W G P A₀ J χ p (q i) (τ i) (A i) (σ i))
    (hi : Function.Injective fun i => (τ i, cobordismGaugeOrbit (W (τ i)) (A i)))
    (hall : ∀ (ε : ℤˣ) (p' : OrientedCritical a₁ J₁) (q' : OrientedCritical a₀ J₀) τ' A' σ',
      p'.1.2.1 = τ₁ → q'.1.2.1 = τ₀ → IsCounted I hI W G P A₀ J χ p' q' τ' A' σ' →
      chainOf a₁ J₁ p = (ε : ℤ) • chainOf a₁ J₁ p' → ∃ i, τ' = τ i ∧
        cobordismGaugeOrbit (W τ') A' = cobordismGaugeOrbit (W (τ i)) (A i) ∧
          ((ε : ℤ) * σ') • chainOf a₀ J₀ q' = σ i • chainOf a₀ J₀ (q i)) :
    TranslationFamily.chainMap I hI W G P A₀ J χ τ₁ τ₀ (chainOf a₁ J₁ p) =
      ∑ i, σ i • chainOf a₀ J₀ (q i) := by
  refine (countHom_single _ p 1).trans ((one_zsmul _).trans
    (CobordismMapSanity.signedSum_eq_sum _ _ _ hi fun O z => ⟨?_, ?_⟩))
  · rintro ⟨ε, p', q', σ', ⟨h1, h0, -, A', o₁, o₀, hO, h₁, h₀, h⟩, hc, rfl⟩
    obtain ⟨i, e, e', h⟩ := hall ε p' q' O.1 A' σ' h1 h0 ⟨o₁, o₀, by rwa [h1, h0], h₁, h₀⟩ hc
    exact ⟨i, Prod.ext e (hO.trans e'), h⟩
  · rintro ⟨i, rfl, rfl⟩
    obtain ⟨h0, o₁, o₀, h, h₁, h₀⟩ := hA i
    refine ⟨1, p, q i, σ i, ⟨hp, h0, h.1.1.1, A i, o₁, o₀, rfl, h₁, h₀, by rwa [← hp, ← h0]⟩,
      (one_zsmul _).symm, by rw [Units.val_one, one_mul]⟩

/-- **What fails.**  Without isolated points the count is zero, so also over data that are no family
of cobordisms. -/
theorem chainMap_eq_zero (h : ∀ β₁ β₀ τ A,
    ¬TranslationFamily.IsIsolated I hI W G P A₀ χ a₁.tame a₀.tame τ β₁ β₀ A) :
    (TranslationFamily.chainMap I hI W G P A₀ J χ τ₁ τ₀ : FloerChain a₁ J₁ →+ FloerChain a₀ J₀) =
      0 := by
  refine CobordismMapSanity.chainHom_ext fun p => (countHom_single _ p 1).trans ((one_zsmul _).trans
    (CobordismMapSanity.signedSum_eq_sum _ Fin.elim0 Fin.elim0 (fun i => i.elim0) fun O z =>
      ⟨fun ⟨_, p', q', σ', ⟨_, _, _, A', _, _, _, _, _, h'⟩, _⟩ => absurd h'.1 (h _ _ _ _),
        fun ⟨i, _⟩ => i.elim0⟩))

end Count

section Product

variable {n : ℕ} {Γ : SphereLink n} {M : Form} (a : AuxData Γ M)

/-- The product cobordism of a link with an arc is a product outside each ball. -/
theorem exists_isPieceOver_productCobordism : ∃ B, IsPieceOver a.productCobordism B := by
  obtain ⟨B, hB, -⟩ := exists_isClosedBall_pairwise_disjoint 1
  exact ⟨B 0, hB 0, ⟨a.metric, a.metric, fun _ _ _ => ⟨fun _ => ⟨Iff.rfl, fun _ => rfl⟩, fun _ =>
    ⟨Iff.rfl, fun _ => rfl⟩⟩⟩, rfl, .inr not_isTimeCritical_linkCylinder⟩

/-- The data of a product cobordism are tame when the perturbation is. -/
theorem isTameData_productCobordism (ha : IsTame Γ.complement a.metric M a.perturbation) :
    CobordismSignSanity.IsTameData a.productCobordism := by
  have h := FurtherNotions.HopfInstanton.isTame_zero a.isAdmissible.2.2.1 a.isSingularModel
  have hg := (CobordismMapSanity.isProduct_productCobordism a).isGeometry
  exact ⟨h, h, ha, ha, hg.exists_equation, hg.model_flat⟩

end Product

section Hopf

open FurtherProofs.Orbifold

/-- **Signs over the Hopf link.**  For one piece over the cylinder over the Hopf link with its arc
the flat connection carries each of its orientations to itself, for one of the two
I-orientations. -/
theorem exists_hasSign_greatHopf : ∃ (a : AuxData greatHopf hopfModel)
    (J : TangentField greatHopf.link) (W : (Fin 1 → ℝ) → ℝ → Set ℍ[ℝ]) (G : (Fin 1 → ℝ) → Gram4)
    (P : (Fin 1 → ℝ) → ℝ → Form → Form) (A₀ : (Fin 1 → ℝ) → PairPath)
    (μ : Set (Border PairPath PairPath)), (endOrientations a J hopfModel).Nonempty ∧
      ∀ o ∈ endOrientations a J hopfModel, HasSign {0} (Finset.singleton_nonempty 0) W G P A₀
        (fun _ _ => 0) a J a J μ hopfModel hopfModel (o, o) (o, o) 0 (fun _ => (0, hopfModel))
        1 := by
  obtain ⟨a, J, j, -, μ, -, -, hne, h⟩ := CobordismSignSanity.isCobordismSign_greatHopf
  obtain ⟨B, hB⟩ := exists_isPieceOver_productCobordism a
  let c := a.productCobordism
  exact ⟨a, J, movedPiece c.complement 0, movedPiece c.metric 0, movedPiece c.perturbation 0,
    movedPiece c.model 0, μ, hne, fun o ho =>
      (isPieceFamily_movedPiece c 0 hB).hasSign_of_isCobordismSign 0 (χ := fun _ _ => 0)
        (fun _ => contDiffOn_const) (h o ho).2.1⟩

/-- **Counts over the Hopf link.**  For one piece over the cylinder over the Hopf link with its arc,
with regular data, the count commutes with the differentials and induces the identity of an infinite
cyclic group or its negative. -/
theorem exists_chainMap_greatHopf : ∃ (a : AuxData greatHopf hopfModel)
    (J : TangentField greatHopf.link) (W : (Fin 1 → ℝ) → ℝ → Set ℍ[ℝ]) (G : (Fin 1 → ℝ) → Gram4)
    (P : (Fin 1 → ℝ) → ℝ → Form → Form) (A₀ : (Fin 1 → ℝ) → PairPath) (j : (Fin 1 → ℝ) → Gram4)
    (χ : Fin 1 → ℍ[ℝ] → ℝ), (baseFramings a J).Nonempty ∧
      Nonempty (homologyOfBoundary (floerDifferential a J) ≃+ ℤ) ∧
      ∀ τ₁ ∈ baseFramings a J, ∀ τ₀ ∈ baseFramings a J,
        let m : FloerChain a J →+ FloerChain a J :=
          TranslationFamily.chainMap {0} (Finset.singleton_nonempty 0) W G P A₀ j χ τ₁ τ₀
        IsChainHom (floerDifferential a J) (floerDifferential a J) m ∧ ∃ e : ℤˣ,
          inducedHom (floerDifferential a J) (floerDifferential a J) m = (e : ℤ) • .id _ := by
  obtain ⟨⟨G, f, θ, h⟩, rfl, h0, -⟩ := exists_auxData_greatHopf
  have hg := (CobordismMapSanity.isProduct_productCobordism ⟨_, f, θ, h⟩).isGeometry
  obtain ⟨f, hf, hT, h2, -⟩ := exists_isTransverse h.2.2.1 isSingularModel_hopfModel hg
    (fun _ : Empty => ⟨_, f, θ, h⟩) (fun _ => h0) fun _ => hg
  let a : AuxData greatHopf hopfModel := ⟨_, f, _, hf⟩
  have hc := isTameData_productCobordism a hT
  obtain ⟨B, hB⟩ := exists_isPieceOver_productCobordism a
  have hreg : ∀ c' ∈ a.productCobordism.bundles ∅, c'.IsTransverse := fun c' hc' => by
    obtain rfl := (CobordismData.bundles_empty _).le hc'
    exact h2 _ rfl rfl rfl rfl rfl
  let j := TangentFieldSanity.hopfField.cylinderStructure a.productCobordism.isSurface
  have hj := TangentField.isOrthogonalPart_hopfJ (a := a) rfl TangentFieldSanity.hopfField_toFun
  have hS := CobordismMapSanity.hasNoClosedComponent_linkCylinder greatHopf
  let c := a.productCobordism
  refine ⟨a, TangentFieldSanity.hopfField, movedPiece c.complement 0, movedPiece c.metric 0,
    movedPiece c.perturbation 0, movedPiece c.model 0, fun _ => j.toFun, fun _ _ => 0,
    a.nonempty_baseFramings hT _, nonempty_homologyOfBoundary_greatHopf_equiv_int a _,
    fun τ₁ h₁ τ₀ h₀ => ?_⟩
  intro m
  have e : m = cobordismChainMap c j hS hreg ⟨τ₁, h₁⟩ ⟨τ₀, h₀⟩ :=
    (isPieceFamily_movedPiece c 0 hB).chainMap_eq (χ := fun _ _ => 0) (J := fun _ => j.toFun) hc
      (fun _ => contDiffOn_const) j rfl hS hreg ⟨τ₁, h₁⟩ ⟨τ₀, h₀⟩
  rw [e]
  exact ⟨c.isChainHom_cobordismChainMap hc.secondary₁ hc.secondary₀ hT hT hc.equation hc.flat j hS
    hreg hj _ _, (CobordismMapSanity.isProduct_productCobordism a).exists_cobordismMap_eq hT j hS
      hreg hj _ _⟩

end Hopf

end FamilyCountSanity

end SingularInstanton

end
