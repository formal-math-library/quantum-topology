/-
Level circles on a disc along whose rays a function increases.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.RadialLevel
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.UpperDisc

/-!
# Level circles of a disc

A radial disc of `f` at `p` is an injective up disc along whose rays `f` increases strictly.  It
meets each level slightly above `f p` in one embedded circle, and any two circles of the disc
given by radii are the same inside any set containing the segments between them.

## Main definitions

* `BordismPresentation.Surgery.IsRadialDisc I f p U δ R`: a radial disc of radius `R` inside `U`.
* `BordismPresentation.Surgery.rimCircle δ ρ`: the circle at the radii `ρ`.

## Main results

* `BordismPresentation.Surgery.IsRadialDisc.exists_levelRadius`: the level circles.
* `BordismPresentation.Surgery.IsRadialDisc.sameCircleOn_rimCircle`: two circles given by radii.
* `BordismPresentation.Surgery.SameCircleOn.lift`: same circles through an embedding.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace BordismPresentation.Surgery

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Circles which are the same inside a set in the image of an embedding are the images of
circles which are the same inside its preimage. -/
theorem SameCircleOn.lift {S : Set X} {σ τ : C(Circle, Y)} {j : C(Y, X)}
    (h : SameCircleOn S (j.comp σ) (j.comp τ)) (hj : Topology.IsEmbedding j)
    (hS : S ⊆ range j) : SameCircleOn (j ⁻¹' S) σ τ := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  let g : C(S, Y) := ⟨fun x => hj.toHomeomorph.symm ⟨x, hS x.2⟩,
    hj.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hg : ∀ x : S, j (g x) = x := fun x =>
    congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply ⟨(x : X), hS x.2⟩)
  have hmem : ∀ x : S, g x ∈ j ⁻¹' S := fun x => by
    rw [mem_preimage, hg]
    exact x.2
  let G : C(S, j ⁻¹' S) := ⟨fun x => ⟨g x, hmem x⟩, g.continuous.subtype_mk _⟩
  exact ⟨G.comp a, G.comp b, fun u => hj.injective ((hg (a u)).trans (ha u)),
    fun u => hj.injective ((hg (b u)).trans (hb u)), hab.map G⟩

/-- The direction of a point of the circle, on the unit sphere of the plane. -/
def circleDirection : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨fun u => ⟨discBoundary u, mem_sphere_zero_iff_norm.2 (norm_discBoundary u)⟩,
    (continuous_subtype_val.comp continuous_discBoundary).subtype_mk _⟩

/-- The point of the plane at radius `ρ u` in the direction of `u`. -/
def radiusPoint (ρ : C(Circle, ℝ)) : C(Circle, EuclideanSpace ℝ (Fin 2)) :=
  ⟨fun u => ρ u • (circleDirection u : EuclideanSpace ℝ (Fin 2)),
    ρ.continuous.smul (continuous_subtype_val.comp circleDirection.continuous)⟩

theorem norm_radiusPoint {ρ : C(Circle, ℝ)} {u : Circle} (h : 0 ≤ ρ u) :
    ‖radiusPoint ρ u‖ = ρ u := by
  show ‖ρ u • (circleDirection u : EuclideanSpace ℝ (Fin 2))‖ = ρ u
  rw [norm_smul, Real.norm_of_nonneg h, show ‖(circleDirection u : EuclideanSpace ℝ (Fin 2))‖ = 1
    from norm_discBoundary u, mul_one]

theorem injective_radiusPoint {ρ : C(Circle, ℝ)} (h : ∀ u, 0 < ρ u) :
    Function.Injective (radiusPoint ρ) := by
  intro u u' e
  have hr : ρ u = ρ u' := by
    rw [← norm_radiusPoint (h u).le, ← norm_radiusPoint (h u').le, e]
  have e' : ρ u • (discBoundary u : EuclideanSpace ℝ (Fin 2)) = ρ u' • discBoundary u' := e
  rw [← hr] at e'
  exact Subtype.ext
    (Complex.orthonormalBasisOneI.repr.injective (smul_right_injective _ (h u).ne' e'))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- A radial disc of `f` at `p` of radius `R` inside `U`: an injective up disc on whose rays `f`
increases strictly up to the radius `R`. -/
structure IsRadialDisc (I : ModelWithCorners ℝ E H) (f : W → ℝ) (p : W) (U : Set W)
    (δ : EuclideanSpace ℝ (Fin 2) → W) (R : ℝ) : Prop where
  /-- It is an up disc. -/
  isUpDisc : IsUpDisc I f p δ
  /-- The radius is positive. -/
  pos : 0 < R
  /-- It is continuous up to the radius. -/
  continuousOn : ContinuousOn δ (closedBall 0 R)
  /-- It is injective up to the radius. -/
  injOn : InjOn δ (closedBall 0 R)
  /-- It lies in `U` up to the radius. -/
  mapsTo : MapsTo δ (closedBall 0 R) U
  /-- The function is continuous on `U`. -/
  continuousOn_fun : ContinuousOn f U
  /-- The function increases along the rays. -/
  strictMonoOn : ∀ θ : EuclideanSpace ℝ (Fin 2), ‖θ‖ = 1 →
    StrictMonoOn (fun t : ℝ => f (δ (t • θ))) (Icc 0 R)

namespace IsRadialDisc

variable {f g : W → ℝ} {p : W} {U : Set W} {δ : EuclideanSpace ℝ (Fin 2) → W} {R : ℝ}

/-- The centre lies in `U`. -/
theorem mem (D : IsRadialDisc I f p U δ R) : p ∈ U :=
  D.isUpDisc.apply_zero ▸ D.mapsTo (mem_closedBall_self D.pos.le)

/-- A function which differs from `f` by a constant on `U` has the same radial disc. -/
theorem congr_add_const (D : IsRadialDisc I f p U δ R) {s : ℝ}
    (hg : ∀ x ∈ U, g x = f x + s) : IsRadialDisc I g p U δ R := by
  obtain ⟨c, hc, hev⟩ := D.isUpDisc.exists_growth
  refine ⟨⟨D.isUpDisc.apply_zero, D.isUpDisc.eventually_continuousAt,
      D.isUpDisc.mdifferentiableAt, c, hc, ?_⟩, D.pos, D.continuousOn, D.injOn, D.mapsTo,
    (D.continuousOn_fun.add continuousOn_const).congr hg, fun θ hθ t ht t' ht' h => ?_⟩
  · filter_upwards [hev, closedBall_mem_nhds 0 D.pos] with v hv hv'
    rw [hg _ (D.mapsTo hv'), hg _ D.mem]
    linarith
  · have hm : ∀ t ∈ Icc 0 R, t • θ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := fun t ht => by
      rw [mem_closedBall_zero_iff, norm_smul, hθ, mul_one, Real.norm_of_nonneg ht.1]
      exact ht.2
    show g (δ (t • θ)) < g (δ (t' • θ))
    rw [hg _ (D.mapsTo (hm t ht)), hg _ (D.mapsTo (hm t' ht'))]
    linarith [D.strictMonoOn θ hθ ht ht' h]

theorem radiusPoint_mem {ρ : C(Circle, ℝ)} (h : ∀ u, ρ u ∈ Icc 0 R) (u : Circle) :
    radiusPoint ρ u ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := by
  rw [mem_closedBall_zero_iff, norm_radiusPoint (h u).1]
  exact (h u).2

/-- The circle of the disc at given radii. -/
def rimCircle (D : IsRadialDisc I f p U δ R) (ρ : C(Circle, ℝ))
    (h : ∀ u, ρ u ∈ Icc 0 R) : C(Circle, W) :=
  ⟨fun u => δ (radiusPoint ρ u),
    D.continuousOn.comp_continuous (radiusPoint ρ).continuous (radiusPoint_mem h)⟩

theorem rimCircle_mem (D : IsRadialDisc I f p U δ R) {ρ : C(Circle, ℝ)}
    (h : ∀ u, ρ u ∈ Icc 0 R) (u : Circle) : D.rimCircle ρ h u ∈ U :=
  D.mapsTo (radiusPoint_mem h u)

/-- A circle of the disc at positive radii is embedded. -/
theorem isEmbedding_rimCircle [T2Space W] (D : IsRadialDisc I f p U δ R) {ρ : C(Circle, ℝ)}
    (h : ∀ u, ρ u ∈ Icc 0 R) (hpos : ∀ u, 0 < ρ u) :
    Topology.IsEmbedding (D.rimCircle ρ h) :=
  ((D.rimCircle ρ h).continuous.isClosedEmbedding fun _ _ e =>
    injective_radiusPoint hpos (D.injOn (radiusPoint_mem h _) (radiusPoint_mem h _) e)).isEmbedding

/-- The values along the segment between two circles lie between those at its ends. -/
theorem apply_mem_uIcc (D : IsRadialDisc I f p U δ R) {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : ‖θ‖ = 1) {t₁ t₂ t : ℝ} (h₁ : t₁ ∈ Icc 0 R) (h₂ : t₂ ∈ Icc 0 R) (ht : t ∈ uIcc t₁ t₂) :
    f (δ (t • θ)) ∈ uIcc (f (δ (t₁ • θ))) (f (δ (t₂ • θ))) := by
  have hm := (D.strictMonoOn θ hθ).monotoneOn
  have ht' : t ∈ Icc 0 R := uIcc_subset_Icc h₁ h₂ ht
  rcases le_total t₁ t₂ with hle | hle
  · rw [uIcc_of_le hle] at ht
    exact Icc_subset_uIcc ⟨hm h₁ ht' ht.1, hm ht' h₂ ht.2⟩
  · rw [uIcc_of_ge hle] at ht
    exact Icc_subset_uIcc' ⟨hm h₂ ht' ht.1, hm ht' h₁ ht.2⟩

/-- Two circles of the disc are the same inside a set which contains the segments between
them. -/
theorem sameCircleOn_rimCircle (D : IsRadialDisc I f p U δ R) {ρ ρ' : C(Circle, ℝ)}
    (h : ∀ u, ρ u ∈ Icc 0 R) (h' : ∀ u, ρ' u ∈ Icc 0 R) {S : Set W}
    (hS : ∀ u, ∀ t ∈ uIcc (ρ u) (ρ' u),
      δ (t • (circleDirection u : EuclideanSpace ℝ (Fin 2))) ∈ S) :
    SameCircleOn S (D.rimCircle ρ h) (D.rimCircle ρ' h') := by
  let a : C(Circle, S) := ⟨fun u => ⟨D.rimCircle ρ h u, hS u _ left_mem_uIcc⟩,
    (D.rimCircle ρ h).continuous.subtype_mk _⟩
  let b : C(Circle, S) := ⟨fun u => ⟨D.rimCircle ρ' h' u, hS u _ right_mem_uIcc⟩,
    (D.rimCircle ρ' h').continuous.subtype_mk _⟩
  have hmem : ∀ q : unitInterval × Circle, (1 - (q.1 : ℝ)) * ρ q.2 + q.1 * ρ' q.2 ∈
      uIcc (ρ q.2) (ρ' q.2) := fun q => by
    rw [← segment_eq_uIcc]
    exact ⟨1 - q.1, q.1, by linarith [q.1.2.2], q.1.2.1, by ring, rfl⟩
  let r : unitInterval × Circle → EuclideanSpace ℝ (Fin 2) := fun q =>
    ((1 - (q.1 : ℝ)) * ρ q.2 + q.1 * ρ' q.2) • (circleDirection q.2 : EuclideanSpace ℝ (Fin 2))
  have hr : Continuous r := by fun_prop
  have hball : ∀ q, r q ∈ closedBall 0 R := fun q => by
    have := uIcc_subset_Icc (h q.2) (h' q.2) (hmem q)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg this.1,
      show ‖(circleDirection q.2 : EuclideanSpace ℝ (Fin 2))‖ = 1 from norm_discBoundary q.2,
      mul_one]
    exact this.2
  refine ⟨a, b, fun _ => rfl, fun _ => rfl, .inl ⟨⟨⟨fun q => ⟨δ (r q), hS q.2 _ (hmem q)⟩,
    (D.continuousOn.comp_continuous hr hball).subtype_mk _⟩, fun u => Subtype.ext ?_,
    fun u => Subtype.ext ?_⟩⟩⟩
  · show δ (r (0, u)) = δ (radiusPoint ρ u)
    simp [r, radiusPoint]
  · show δ (r (1, u)) = δ (radiusPoint ρ' u)
    simp [r, radiusPoint]

/-- Above the value at the centre and below the values on a circle of the disc, a small circle
is the same as that circle. -/
theorem eventually_sameCircleOn (D : IsRadialDisc I f p U δ R) {ρ : C(Circle, ℝ)}
    (h : ∀ u, ρ u ∈ Icc 0 R) (hpos : ∀ u, 0 < ρ u) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ a : C(Circle, W),
      (∀ u, a u = δ (r • (discBoundary u : EuclideanSpace ℝ (Fin 2)))) ∧
      SameCircleOn {x | x ∈ U ∧ ∃ u, f p < f x ∧ f x ≤ f (D.rimCircle ρ h u)} a
        (D.rimCircle ρ h) := by
  obtain ⟨u₀, -, hu₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty ρ.continuous.continuousOn
  filter_upwards [Ioo_mem_nhdsGT (hpos u₀)] with r hr
  have hr' : ∀ u, r ≤ ρ u := fun u => hr.2.le.trans (hu₀ (mem_univ u))
  have hR : ∀ u, (ContinuousMap.const Circle r) u ∈ Icc 0 R := fun u =>
    ⟨hr.1.le, (hr' u).trans (h u).2⟩
  refine ⟨D.rimCircle _ hR, fun u => rfl, D.sameCircleOn_rimCircle hR h fun u t ht => ?_⟩
  rw [ContinuousMap.const_apply, uIcc_of_le (hr' u)] at ht
  have ht' : t ∈ Icc 0 R := ⟨hr.1.le.trans ht.1, ht.2.trans (h u).2⟩
  have hn := norm_discBoundary u
  refine ⟨D.mapsTo ?_, u, ?_, (D.strictMonoOn _ hn).monotoneOn ht' (h u) ht.2⟩
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht'.1,
      show ‖(circleDirection u : EuclideanSpace ℝ (Fin 2))‖ = 1 from hn, mul_one]
    exact ht'.2
  · have := D.strictMonoOn _ hn (left_mem_Icc.2 D.pos.le) ht' (hr.1.trans_le ht.1)
    simpa [D.isUpDisc.apply_zero, circleDirection] using this

/-- Slightly above the value at the centre every level meets the disc in a circle at positive
radii. -/
theorem exists_levelRadius (D : IsRadialDisc I f p U δ R) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ (ρ : C(Circle, ℝ)) (h : ∀ u, ρ u ∈ Icc 0 R),
        (∀ u, 0 < ρ u) ∧ ∀ u, f (D.rimCircle ρ h u) = f p + ε := by
  have hcont : ContinuousOn (fun q : Unit × EuclideanSpace ℝ (Fin 2) => f (δ q.2))
      {q | ‖q.2‖ ≤ R} :=
    (D.continuousOn_fun.comp D.continuousOn D.mapsTo).comp continuous_snd.continuousOn
      fun q hq => mem_closedBall_zero_iff.2 hq
  obtain ⟨ε₀, hε₀, hlev⟩ := exists_radialLevel (K := Unit) D.pos hcont
    (fun _ => congrArg f D.isUpDisc.apply_zero) fun _ θ hθ => D.strictMonoOn θ hθ
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ => ?_⟩
  obtain ⟨ρ, hρc, hρ, -⟩ := hlev ε hε hεε₀
  exact ⟨⟨fun u => ρ ((), circleDirection u),
      hρc.comp (continuous_const.prodMk circleDirection.continuous)⟩,
    fun u => Ioo_subset_Icc_self (hρ _).1, fun u => (hρ _).1.1, fun u => (hρ _).2⟩

end IsRadialDisc

end BordismPresentation.Surgery
