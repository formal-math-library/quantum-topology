import Canon.Geometry.Manifold.RiemannSurface
import Canon.Geometry.Manifold.RiemannSurface.Bordered
import Canon.Lemmas.RiemannSurface.Bordered
import Canon.Lemmas.RiemannSurface.BorderedCharts
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv
import Canon.Models.Annulus.Manifold
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Canon.Lemmas.Topology.DoubledPointChart

/-!
# Tests for Riemann surfaces with boundary

The half-plane and the annulus `ℝ/ℤ × [0, 1]` are Riemann surfaces with boundary, and so are
disjoint unions; the half-plane with a mirrored second chart is a smooth surface with boundary and
no Riemann surface, and neither is the half-plane with a doubled point. The orientation convention
is pinned by boundary speeds, and doubling is a biholomorphism of the half-plane while the mirror
and the stretch in one direction are none.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace BorderedRiemannSurface

open EuclideanHalfSpace Canon.Models.Annulus

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]

/-! ### Examples -/

/-- A change of charts of the annulus is, near each interior point, `z ↦ ± z + c`. -/
theorem achart_trans_eventuallyEq (a a' : ℝ) (b b' : Bool) {z : ℂ} (hz : 0 < z.im)
    (hz1 : z.im < 1) (h : ((fl b z.re - 1 + a : ℝ) : Circ) ≠ a') :
    ∃ C : ℂ, ∀ᶠ u in 𝓝 z, toComplex (achart a' b' ((achart a b).symm (ofComplex u))) =
      (if b = b' then 1 else -1) * u + C := by
  obtain ⟨k, hk⟩ := L_eventually h
  have hang : Continuous fun u : ℂ => fl b u.re - 1 + a :=
    (((continuous_fl b).comp Complex.continuous_re).sub continuous_const).add continuous_const
  refine ⟨⟨fl b' (a - k - a'), fs b' (fs b 0)⟩, ?_⟩
  filter_upwards [hang.continuousAt.eventually hk,
    Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz),
    Complex.continuous_im.continuousAt.eventually (gt_mem_nhds hz1)] with u hu h0 h1
  obtain ⟨v0, v1⟩ := ofComplex_val h0.le
  show toComplex ⟨vec (fs b' (projIcc 0 1 zero_le_one (fs b ((ofComplex u).val 0)) : ℝ))
    (fl b' (L a' ((fl b ((ofComplex u).val 1) - 1 + a : ℝ) : Circ) + 1 - a')), _⟩ = _
  apply Complex.ext <;>
    simp only [toComplex, vec_zero, vec_one, v0, v1, hu,
      projIcc_of_mem _ (fs_mem (b := b) ⟨h0.le, h1.le⟩)] <;>
    cases b <;> cases b' <;> simp <;> ring

/-- The annulus `ℝ/ℤ × [0, 1]` with the coordinate `θ + i s`, on either side, is a Riemann surface
with boundary. -/
instance : BorderedRiemannSurface Ann where
  toIsManifold := inferInstance
  toT2Space := inferInstance
  isHolomorphicInside := by
    rintro _ ⟨⟨a, b⟩, rfl⟩ _ ⟨⟨a', b'⟩, rfl⟩
    refine isHolomorphicInside_of_eventuallyEq fun z hz hs => ?_
    rw [OpenPartialHomeomorph.trans_source] at hs
    obtain ⟨v0, v1⟩ := ofComplex_val hz.le
    have h1 : z.im < 1 := by rw [← v0]; exact hs.1.1
    have h2 : ((fl b z.re - 1 + a : ℝ) : Circ) ≠ a' := by rw [← v1]; exact hs.2.1
    obtain ⟨C, hC⟩ := achart_trans_eventuallyEq a a' b b' hz h1 h2
    exact ⟨_, ((differentiable_id.const_mul _).add_const C).differentiableAt, hC⟩

/-- The point `i` of the upper half-plane is the point at height `1` over `0`. -/
theorem toComplex_I : toComplex ⟨vec 1 0, by simp⟩ = Complex.I ∧
    toComplex ⟨vec 0 1, by simp⟩ = 1 := by
  constructor <;> apply Complex.ext <;> simp [toComplex]

/-! ### Scalings of the two coordinates -/

/-- The map `(v 0, v 1) ↦ (a v 0, b v 1)` of the half-plane, `a > 0`, `b ≠ 0`. -/
def scale (a b : ℝ) (ha : 0 < a) : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun v =>
  ⟨vec (a * v.val 0) (b * v.val 1), by simpa using mul_nonneg ha.le v.2⟩

theorem scale_scale {a b a' b' : ℝ} (ha : 0 < a) (ha' : 0 < a') (h0 : a' * a = 1)
    (h1 : b' * b = 1) (v : EuclideanHalfSpace 2) : scale a' b' ha' (scale a b ha v) = v := by
  refine Subtype.ext (PiLp.ext <| Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp [scale, ← mul_assoc, h0]
  · simp [scale, ← mul_assoc, h1]

theorem contMDiff_scale (a b : ℝ) (ha : 0 < a) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (scale a b ha) := fun v => by
  have hc : Continuous (scale a b ha) := by
    have hv (i : Fin 2) : Continuous fun v : EuclideanHalfSpace 2 => v.val i :=
      (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp <| continuous_pi <|
      Fin.forall_fin_two.2 ⟨?_, ?_⟩) _
    · simpa [Pi.mul_def] using (continuous_const (y := a)).mul (hv 0)
    · simpa [Pi.mul_def] using (continuous_const (y := b)).mul (hv 1)
  refine contMDiffAt_of_written hc.continuousAt
    (g := fun w => vec (a * w 0) (b * w 1)) ?_ ?_
  · refine (contDiff_piLp 2).2 <| Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simpa using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.const_smul a
    · simpa using (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.const_smul b
  · filter_upwards [self_mem_nhdsWithin] with w hw
    have h := (𝓡∂ 2).right_inv hw
    simp only [modelWithCornersEuclideanHalfSpace_toFun] at h
    simp [writtenInExtChartAt, scale, chartAt_self_eq, h]

/-- Scaling of the two coordinates as a diffeomorphism of the half-plane. -/
def scaleDiffeo (a b : ℝ) (ha : 0 < a) (hb : b ≠ 0) :
    EuclideanHalfSpace 2 ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ EuclideanHalfSpace 2 where
  toFun := scale a b ha
  invFun := scale a⁻¹ b⁻¹ (inv_pos.2 ha)
  left_inv := scale_scale ha (inv_pos.2 ha) (inv_mul_cancel₀ ha.ne') (inv_mul_cancel₀ hb)
  right_inv := scale_scale (inv_pos.2 ha) ha (mul_inv_cancel₀ ha.ne') (mul_inv_cancel₀ hb)
  contMDiff_toFun := contMDiff_scale a b ha
  contMDiff_invFun := contMDiff_scale _ _ (inv_pos.2 ha)

theorem toComplex_scale (a b : ℝ) (ha : 0 < a) {u : ℂ} (hu : 0 ≤ u.im) :
    toComplex (scale a b ha (ofComplex u)) = ⟨b * u.re, a * u.im⟩ := by
  obtain ⟨v0, v1⟩ := ofComplex_val hu
  simp [toComplex, scale, v0, v1]

/-- In the complex coordinate the scaling is `x + i y ↦ b x + i a y`; it is holomorphic inside
exactly when `a = b`. -/
theorem isHolomorphicInside_scale_iff {a b : ℝ} (ha : 0 < a) :
    IsHolomorphicInside (scale a b ha) univ ↔ a = b := by
  constructor
  · intro h
    have hz : Complex.I ∈ {z : ℂ | 0 < z.im ∧ ofComplex z ∈ univ} := by simp
    have hd : DifferentiableAt ℂ (fun u : ℂ => (⟨b * u.re, a * u.im⟩ : ℂ)) Complex.I := by
      refine ((h Complex.I hz).differentiableAt ?_).congr_of_eventuallyEq ?_
      · exact mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
          (by simp : (0 : ℝ) < Complex.I.im)) fun u hu => ⟨hu, trivial⟩
      · filter_upwards [Complex.continuous_im.continuousAt.eventually
          (lt_mem_nhds (by simp : (0 : ℝ) < Complex.I.im))] with u hu
        exact (toComplex_scale a b ha hu.le).symm
    have hd' := hd.hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ => Complex.I + (t : ℂ)) 1 0 :=
      (HasDerivAt.ofReal_comp (hasDerivAt_id (0 : ℝ))).const_add Complex.I
    have h2 : HasDerivAt (fun t : ℝ => Complex.I + (t : ℂ) * Complex.I) (1 * Complex.I) 0 :=
      ((HasDerivAt.ofReal_comp (hasDerivAt_id (0 : ℝ))).mul_const Complex.I).const_add Complex.I
    have e1 := (hd'.comp_of_eq (0 : ℝ) h1 (by simp)).congr_of_eventuallyEq
      (f₁ := fun t : ℝ => (b * t : ℂ) + a * Complex.I)
      (Eventually.of_forall fun t => by apply Complex.ext <;> simp)
    have e2 := (hd'.comp_of_eq (0 : ℝ) h2 (by simp)).congr_of_eventuallyEq
      (f₁ := fun t : ℝ => (a * t : ℂ) * Complex.I + a * Complex.I)
      (Eventually.of_forall fun t => by apply Complex.ext <;> simp [add_comm, mul_add])
    have f1 : HasDerivAt (fun t : ℝ => (b * t : ℂ) + a * Complex.I) b 0 := by
      simpa using ((HasDerivAt.ofReal_comp (hasDerivAt_id (0 : ℝ))).const_mul (b : ℂ)).add_const
        ((a : ℂ) * Complex.I)
    have f2 : HasDerivAt (fun t : ℝ => (a * t : ℂ) * Complex.I + a * Complex.I)
        (a * Complex.I) 0 := by
      simpa using (((HasDerivAt.ofReal_comp (hasDerivAt_id (0 : ℝ))).const_mul (a : ℂ)).mul_const
        Complex.I).add_const ((a : ℂ) * Complex.I)
    have g1 := e1.unique f1
    have g2 := e2.unique f2
    rw [mul_one] at g1
    rw [g1, one_mul] at g2
    exact_mod_cast (mul_right_cancel₀ Complex.I_ne_zero g2).symm
  · rintro rfl
    exact isHolomorphicInside_of_coord (differentiable_id.const_mul (a : ℂ))
      (fun u hu => by rw [toComplex_scale a a ha hu]; apply Complex.ext <;> simp) _

/-- A map of the half-plane to itself is holomorphic when it is continuous and so in the one
chart. -/
theorem isHolomorphic_halfSpace_iff {f : EuclideanHalfSpace 2 → EuclideanHalfSpace 2} :
    IsHolomorphic f ↔ Continuous f ∧ IsHolomorphicInside f univ := by
  simp [IsHolomorphic, chartedSpaceSelf_atlas]

/-- The identity inside and the constant `0` on the boundary line. -/
def collapseBoundary (v : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  if v.val 0 = 0 then ⟨vec 0 0, by simp⟩ else v

/-- Being holomorphic at the interior points leaves the boundary values free: collapsing the
boundary line is holomorphic inside, but it is no holomorphic map, being discontinuous. -/
theorem not_isHolomorphic_collapseBoundary :
    IsHolomorphicInside collapseBoundary univ ∧ ¬ IsHolomorphic collapseBoundary := by
  constructor
  · refine isHolomorphicInside_of_eventuallyEq fun z hz _ =>
      ⟨id, differentiable_id.differentiableAt, ?_⟩
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz)] with u hu
    obtain ⟨v0, v1⟩ := ofComplex_val hu.le
    apply Complex.ext <;> simp [toComplex, collapseBoundary, v0, v1, hu.ne']
  · intro h
    let g : ℝ → EuclideanHalfSpace 2 := fun s => ⟨vec (max s 0) 1, by simp⟩
    have hg : Continuous g := by
      refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp <| continuous_pi <|
        Fin.forall_fin_two.2 ⟨?_, ?_⟩) _
      · simpa using continuous_id.max (continuous_const (y := (0 : ℝ)))
      · simpa using continuous_const (y := (1 : ℝ))
    have hc : Continuous fun s : ℝ => (collapseBoundary (g s)).val 1 :=
      (PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp (h.1.comp hg))
    have h0 : (collapseBoundary (g 0)).val 1 = 0 := by simp [collapseBoundary, g]
    obtain ⟨s, hs, hs'⟩ := (((hc.tendsto 0).eventually
      (gt_mem_nhds (show (collapseBoundary (g 0)).val 1 < 1 by rw [h0]; norm_num))).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin |>.exists
    have hs0 : (0 : ℝ) < s := hs'
    simp [collapseBoundary, g, hs0.ne', hs0.le] at hs

/-- Among the scalings exactly the real multiples of the identity are biholomorphisms; so doubling
is one, while the mirror `a = 1, b = -1` and the stretch `a = 1, b = 2` are none. -/
theorem isBiholomorphism_scaleDiffeo_iff {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) :
    IsBiholomorphism (scaleDiffeo a b ha hb) ↔ a = b := by
  show IsHolomorphic (scale a b ha) ∧ IsHolomorphic (scale a⁻¹ b⁻¹ (inv_pos.2 ha)) ↔ a = b
  rw [isHolomorphic_halfSpace_iff, isHolomorphic_halfSpace_iff, isHolomorphicInside_scale_iff,
    isHolomorphicInside_scale_iff, inv_inj,
    and_iff_right (contMDiff_scale a b ha).continuous,
    and_iff_right (contMDiff_scale a⁻¹ b⁻¹ (inv_pos.2 ha)).continuous, and_self]

/-! ### A non-example -/

/-- The half-plane with the identity and the mirror as its two charts. -/
@[instance_reducible]
def mirroredCharts : ChartedSpace (EuclideanHalfSpace 2) (EuclideanHalfSpace 2) where
  atlas := {OpenPartialHomeomorph.refl _,
    (scaleDiffeo 1 (-1) one_pos (by norm_num)).toHomeomorph.toOpenPartialHomeomorph}
  chartAt _ := OpenPartialHomeomorph.refl _
  mem_chart_source _ := trivial
  chart_mem_atlas _ := Set.mem_insert _ _

/-- The mirrored half-plane is no Riemann surface with boundary, as its change of charts is not
holomorphic. -/
theorem not_borderedRiemannSurface_mirrored :
    ¬ @BorderedRiemannSurface (EuclideanHalfSpace 2) _ mirroredCharts := by
  intro h
  have h' := @BorderedRiemannSurface.isHolomorphicInside _ _ mirroredCharts h
    (OpenPartialHomeomorph.refl _) (Set.mem_insert _ _)
    (scaleDiffeo 1 (-1) one_pos (by norm_num)).toHomeomorph.toOpenPartialHomeomorph
    (Set.mem_insert_of_mem _ rfl)
  have h'' : IsHolomorphicInside (scale 1 (-1) one_pos) univ := by
    simpa [OpenPartialHomeomorph.trans_source] using! h'
  rw [isHolomorphicInside_scale_iff] at h''
  norm_num at h''

/-- The closed upper half-plane, with its one chart, is a Riemann surface with boundary. -/
theorem borderedRiemannSurface_halfSpace : BorderedRiemannSurface (EuclideanHalfSpace 2) :=
  inferInstance

/-- A disjoint union of two surfaces is one, so that a surface need not be connected. -/
theorem borderedRiemannSurface_sum [BorderedRiemannSurface X] [BorderedRiemannSurface Y] :
    BorderedRiemannSurface (X ⊕ Y) :=
  inferInstance

/-- The mirrored half-plane is a smooth surface with boundary. -/
theorem isManifold_mirrored :
    @IsManifold ℝ _ _ _ _ _ _ (𝓡∂ 2) ∞ (EuclideanHalfSpace 2) _ mirroredCharts := by
  refine @isManifold_of_contDiffOn ℝ _ _ _ _ _ _ (𝓡∂ 2) ∞ (EuclideanHalfSpace 2) _
    mirroredCharts ?_
  have hc : ∀ σ : ℝ, ContDiff ℝ ∞
      fun w : EuclideanSpace ℝ (Fin 2) => vec (1 * w 0) (σ * w 1) := fun σ =>
    (contDiff_piLp 2).2 <| Fin.forall_fin_two.2
      ⟨by simpa using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff,
        by simpa using (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.const_smul σ⟩
  intro e e' he he'
  rcases he with he | he <;> rcases he' with he' | he' <;>
    (first | subst he) <;> (first | subst he')
  · exact (hc 1).contDiffOn.congr fun w hw => by
      have h := (𝓡∂ 2).right_inv hw.2
      simp only [modelWithCornersEuclideanHalfSpace_toFun] at h
      refine PiLp.ext <| Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [h]
  · exact (hc (-1)).contDiffOn.congr fun w hw => by
      have h := (𝓡∂ 2).right_inv hw.2
      simp only [modelWithCornersEuclideanHalfSpace_toFun] at h
      show (scale 1 (-1) one_pos ((𝓡∂ 2).symm w)).val = _
      simp [scale, h]
  · exact (hc (-1)).contDiffOn.congr fun w hw => by
      have h := (𝓡∂ 2).right_inv hw.2
      simp only [modelWithCornersEuclideanHalfSpace_toFun] at h
      show (scale 1⁻¹ (-1)⁻¹ (inv_pos.2 one_pos) ((𝓡∂ 2).symm w)).val = _
      simp [scale, h]
  · exact (hc 1).contDiffOn.congr fun w hw => by
      have h := (𝓡∂ 2).right_inv hw.2
      simp only [modelWithCornersEuclideanHalfSpace_toFun] at h
      refine PiLp.ext <| Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [scaleDiffeo, h]

/-- Not every smooth surface with boundary is a Riemann surface with boundary in the given
charts. -/
theorem not_forall_borderedRiemannSurface :
    ¬ ∀ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X),
      IsManifold (𝓡∂ 2) ∞ X → T2Space X → BorderedRiemannSurface X := fun h =>
  not_borderedRiemannSurface_mirrored (h _ _ mirroredCharts isManifold_mirrored
    (inferInstanceAs (T2Space {v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 0})))

/-- Smoothness up to the boundary is automatic: a Hausdorff space with charts in the closed
half-plane whose changes of charts are holomorphic inside is a Riemann surface with boundary. -/
theorem borderedRiemannSurface_iff (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] :
    BorderedRiemannSurface X ↔ T2Space X ∧ ∀ e ∈ atlas (EuclideanHalfSpace 2) X,
      ∀ e' ∈ atlas (EuclideanHalfSpace 2) X,
        IsHolomorphicInside (e' ∘ e.symm) (e.symm ≫ₕ e').source :=
  iff_isHolomorphicInside X

/-- The half-plane with an interior point doubled is a smooth surface whose changes of charts are
holomorphic inside, but no Riemann surface with boundary: it is not Hausdorff. -/
theorem exists_charts_not_borderedRiemannSurface : ∃ (X : Type) (_ : TopologicalSpace X)
    (_ : ChartedSpace (EuclideanHalfSpace 2) X), IsManifold (𝓡∂ 2) ∞ X ∧
      (∀ e ∈ atlas (EuclideanHalfSpace 2) X, ∀ e' ∈ atlas (EuclideanHalfSpace 2) X,
        IsHolomorphicInside (e' ∘ e.symm) (e.symm ≫ₕ e').source) ∧ ¬ BorderedRiemannSurface X := by
  obtain ⟨X, _, _, h1, h2, h3⟩ := exists_charts_not_t2Space
  exact ⟨X, _, _, h1, h2, fun h => h3 h.toT2Space⟩

/-! ### Speed along the boundary -/

/-- The two end circles of the annulus, both run by increasing angle: the bottom one follows the
boundary orientation and the top one runs against it. -/
theorem boundarySpeed_loopFun (b : Bool) (p : ℝ) {s : Set ℝ} {t : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t) :
    boundarySpeed (fun u => loopFun b (p * u)) s t = p * fl b 1 := by
  obtain ⟨k, hk⟩ := L_eventually (r₀ := p * t) (ne_base ((p * t : ℝ) : Circ))
  have hside : side (loopFun b (p * t)) = b := side_endpt b _
  have he : (fun u => (chartAt (EuclideanHalfSpace 2) (loopFun b (p * t))
      (loopFun b (p * u))).val 1) =ᶠ[𝓝 t]
      fun u => fl b 1 * (p * u) + fl b 1 * (1 - k - base ((p * t : ℝ) : Circ)) := by
    have hcont : Continuous fun u : ℝ => p * u := continuous_const.mul continuous_id
    filter_upwards [hcont.continuousAt.eventually hk] with u hu
    show vec _ (fl (side (loopFun b (p * t))) (L (base ((p * t : ℝ) : Circ)) _ + 1 - _)) 1 = _
    rw [hside, vec_one]
    show fl b (L (base ((p * t : ℝ) : Circ)) ((p * u : ℝ) : Circ) + 1 -
      base ((p * t : ℝ) : Circ)) = _
    rw [hu]
    cases b <;> simp <;> ring
  have hd := (((((hasDerivAt_id t).const_mul p).const_mul (fl b 1)).add_const
    (fl b 1 * (1 - k - base ((p * t : ℝ) : Circ)))).hasDerivWithinAt (s := s))
  rw [boundarySpeed, (he.filter_mono nhdsWithin_le_nhds).derivWithin_eq he.eq_of_nhds]
  simpa [mul_comm] using hd.derivWithin hs

/-! ### Interior, boundary and the countable basis -/

section Parts

/-- A point is on the boundary exactly if any chart around it puts it on the real line. -/
theorem mem_boundary_iff_of_mem_atlas [BorderedRiemannSurface X]
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)} (he : e ∈ atlas (EuclideanHalfSpace 2) X)
    {x : X} (hx : x ∈ e.source) :
    x ∈ (𝓡∂ 2).boundary X ↔ (e x).val 0 = 0 := by
  show (𝓡∂ 2).IsBoundaryPoint x ↔ _
  rw [(𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint,
    (𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) he hx,
    OpenPartialHomeomorph.extend_target, interior_inter,
    (e.open_target.preimage (𝓡∂ 2).continuous_symm).interior_eq,
    interior_range_modelWithCornersEuclideanHalfSpace]
  have h : (𝓡∂ 2).symm (e.extend (𝓡∂ 2) x) = e x := (𝓡∂ 2).left_inv (e x)
  simp only [mem_inter_iff, mem_preimage, h, e.map_source hx, true_and, mem_ofPred_eq]
  show ¬ 0 < (e x).val 0 ↔ _
  exact ⟨fun hn => le_antisymm (not_lt.1 hn) (e x).2, fun he' => by rw [he']; exact lt_irrefl 0⟩

/-- The open half-plane, as a chart in `ℂ`. -/
def interiorCoord : OpenPartialHomeomorph (EuclideanHalfSpace 2) ℂ where
  toFun := toComplex
  invFun := ofComplex
  source := {v | 0 < v.val 0}
  target := {z | 0 < z.im}
  map_source' _ h := h
  map_target' _ h := by simpa [(ofComplex_val (le_of_lt h)).1] using! h
  left_inv' v _ := ofComplex_toComplex v
  right_inv' _ h := toComplex_ofComplex (le_of_lt h)
  open_source := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
  open_target := isOpen_lt continuous_const Complex.continuous_im
  continuousOn_toFun := by
    have h : ∀ i, Continuous fun v : EuclideanHalfSpace 2 => v.val i := fun i =>
      (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    exact (Complex.equivRealProdCLM.symm.continuous.comp ((h 1).prodMk (h 0))).continuousOn
  continuousOn_invFun := continuous_ofComplex.continuousOn

/-- Property: the inverse of a holomorphic diffeomorphism is holomorphic, so of the two clauses of a
biholomorphism one is enough. -/
theorem isBiholomorphism_iff_isHolomorphic [BorderedRiemannSurface X] [BorderedRiemannSurface Y]
    (Φ : X ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y) : IsBiholomorphism Φ ↔ IsHolomorphic Φ := by
  refine ⟨fun h => h.1, fun h => ⟨h, Φ.symm.continuous, fun e he e' he' => ?_⟩⟩
  let F : ℂ → ℂ := toComplex ∘ (e ∘ Φ ∘ e'.symm) ∘ ofComplex
  let U : Set ℂ := {w | 0 < w.im ∧ ofComplex w ∈ e'.target ∩ e'.symm ⁻¹' (Φ ⁻¹' e.source)}
  have hF : DifferentiableOn ℂ F U := h.2 e' he' e he
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_im).inter
    ((e'.isOpen_inter_preimage_symm (e.open_source.preimage Φ.continuous)).preimage
      continuous_ofComplex)
  have hinj : InjOn F U := fun u hu v hv huv => by
    have h1 : e (Φ (e'.symm (ofComplex u))) = e (Φ (e'.symm (ofComplex v))) := by
      rw [← ofComplex_toComplex (e (Φ (e'.symm (ofComplex u)))),
        ← ofComplex_toComplex (e (Φ (e'.symm (ofComplex v))))]
      exact congrArg ofComplex huv
    have h2 := e'.symm.injOn hu.2.1 hv.2.1 (Φ.injective (e.injOn hu.2.2 hv.2.2 h1))
    rw [← toComplex_ofComplex hu.1.le, h2, toComplex_ofComplex hv.1.le]
  rintro z ⟨hz, hz1, hz2⟩
  set y := e.symm (ofComplex z) with hy
  have hys : y ∈ e.source := e.map_target hz1
  have hyi : (𝓡∂ 2).IsInteriorPoint y := by
    rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint]
    intro hb
    have := (mem_boundary_iff_of_mem_atlas he hys).1 hb
    rw [hy, e.right_inv hz1, (ofComplex_val hz.le).1] at this
    exact hz.ne' this
  have hxi : (𝓡∂ 2).IsInteriorPoint (Φ.symm y) :=
    ((Φ.symm.isLocalDiffeomorph y).isInteriorPoint_iff (by simp)).1 hyi
  have hpos : 0 < (e' (Φ.symm y)).val 0 := by
    refine lt_of_le_of_ne (e' (Φ.symm y)).2 fun h => ?_
    exact (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1 hxi
      ((mem_boundary_iff_of_mem_atlas he' hz2).2 h.symm)
  have hxs : Φ.symm y ∈ e'.source := hz2
  have hwU : toComplex (e' (Φ.symm y)) ∈ U := by
    refine ⟨hpos, ?_⟩
    rw [ofComplex_toComplex]
    refine ⟨e'.map_source hxs, ?_⟩
    rw [mem_preimage, e'.left_inv hxs, mem_preimage, Φ.apply_symm_apply]
    exact hys
  have hG : ContinuousAt (toComplex ∘ (e' ∘ Φ.symm ∘ e.symm) ∘ ofComplex) z := by
    have h1 : ContinuousAt (fun u => e.symm (ofComplex u)) z :=
      (e.continuousAt_symm hz1).comp continuous_ofComplex.continuousAt
    have h2 : ContinuousAt (fun u => Φ.symm (e.symm (ofComplex u))) z :=
      Φ.symm.continuous.continuousAt.comp h1
    have h3 : ContinuousAt (fun u => e' (Φ.symm (e.symm (ofComplex u)))) z :=
      (e'.continuousAt hxs).comp_of_eq h2 rfl
    exact (interiorCoord.continuousAt (x := e' (Φ.symm y)) hpos).comp_of_eq h3 rfl
  have hV : IsOpen {u : ℂ | 0 < u.im ∧
      ofComplex u ∈ e.target ∩ e.symm ⁻¹' (Φ.symm ⁻¹' e'.source)} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      ((e.isOpen_inter_preimage_symm (e'.open_source.preimage Φ.symm.continuous)).preimage
        continuous_ofComplex)
  refine (HasDerivAt.of_local_left_inverse hG (hF.differentiableAt (hU.mem_nhds hwU)).hasDerivAt
    (StableMappingClass.Moduli.deriv_ne_zero_of_injOn hU hF hinj hwU)
    ?_).differentiableAt.differentiableWithinAt
  filter_upwards [hV.mem_nhds ⟨hz, hz1, hz2⟩] with u hu
  change toComplex (e (Φ (e'.symm
    (ofComplex (toComplex (e' (Φ.symm (e.symm (ofComplex u))))))))) = u
  rw [ofComplex_toComplex, e'.left_inv hu.2.2, Φ.apply_symm_apply, e.right_inv hu.2.1,
    toComplex_ofComplex hu.1.le]

/-- The interior of a Riemann surface with boundary, as an open subset. -/
def interiorOpens (X : Type*) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    [BorderedRiemannSurface X] : TopologicalSpace.Opens X :=
  ⟨(𝓡∂ 2).interior X, (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)⟩

theorem pos_of_mem_interior [BorderedRiemannSurface X]
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)} (he : e ∈ atlas (EuclideanHalfSpace 2) X)
    (x : interiorOpens X) (hx : x.1 ∈ e.source) : 0 < (e x.1).val 0 := by
  refine lt_of_le_of_ne (e x.1).2 fun h => ?_
  have hb : (𝓡∂ 2).IsBoundaryPoint x.1 := (mem_boundary_iff_of_mem_atlas he hx).2 h.symm
  exact (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1 x.2 hb

/-- The charts of the interior in `ℂ`: those of the surface, cut down to the open half-plane. -/
@[instance_reducible]
def interiorCharts [BorderedRiemannSurface X] : ChartedSpace ℂ (interiorOpens X) where
  atlas := {f | ∃ e ∈ atlas (EuclideanHalfSpace 2) X, ∃ h : Nonempty (interiorOpens X),
    f = (e.trans interiorCoord).subtypeRestr h}
  chartAt x := ((chartAt (EuclideanHalfSpace 2) x.1).trans interiorCoord).subtypeRestr ⟨x⟩
  mem_chart_source x := by
    rw [OpenPartialHomeomorph.subtypeRestr_source, mem_preimage,
      OpenPartialHomeomorph.trans_source]
    exact ⟨mem_chart_source _ _, pos_of_mem_interior (chart_mem_atlas _ _) x (mem_chart_source _ _)⟩
  chart_mem_atlas x := ⟨_, chart_mem_atlas _ _, ⟨x⟩, rfl⟩

/-- The interior of a Riemann surface with boundary, with its charts read in `ℂ`, is a Riemann
surface. -/
theorem riemannSurface_interior [BorderedRiemannSurface X] :
    @RiemannSurface (interiorOpens X) _ interiorCharts := by
  let _ := interiorCharts (X := X)
  have : T2Space X := BorderedRiemannSurface.toT2Space
  refine { toIsManifold := isManifold_of_contDiffOn _ _ _ ?_, toT2Space := inferInstance }
  rintro _ _ ⟨e, he, hn, rfl⟩ ⟨e', he', hn', rfl⟩
  set A := (e.trans interiorCoord).subtypeRestr hn
  set A' := (e'.trans interiorCoord).subtypeRestr hn'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id, range_id, inter_univ]
  have key : ∀ z ∈ (A.symm ≫ₕ A').source,
      (0 < z.im ∧ ofComplex z ∈ (e.symm ≫ₕ e').source) ∧
        (A.symm ≫ₕ A') z = (toComplex ∘ (e' ∘ e.symm) ∘ ofComplex) z := by
    intro z hz
    rw [OpenPartialHomeomorph.trans_source] at hz
    obtain ⟨h1, h2⟩ := hz
    have hs : (A.symm z).1 = (e.trans interiorCoord).symm z :=
      (e.trans interiorCoord).subtypeRestr_symm_apply hn h1
    have hA := A.map_target h1
    rw [OpenPartialHomeomorph.subtypeRestr_source, mem_preimage,
      OpenPartialHomeomorph.trans_source] at hA
    have h2' : (A.symm z).1 ∈ (e'.trans interiorCoord).source := by
      have := h2
      rw [mem_preimage, OpenPartialHomeomorph.subtypeRestr_source] at this
      exact this
    rw [OpenPartialHomeomorph.trans_source] at h2'
    have hpos : (e (A.symm z).1).val 0 = z.im ∧ 0 < (e (A.symm z).1).val 0 := by
      refine ⟨?_, hA.2⟩
      have h := A.right_inv h1
      exact congrArg Complex.im (show toComplex (e (A.symm z).1) = z from h)
    have hz0 : 0 < z.im := hpos.1 ▸ hpos.2
    have he0 : e (A.symm z).1 = ofComplex z := by
      rw [← ofComplex_toComplex (e (A.symm z).1)]
      exact congrArg ofComplex (show toComplex (e (A.symm z).1) = z from A.right_inv h1)
    refine ⟨⟨hz0, ?_⟩, congrArg (fun y => toComplex (e' y)) hs⟩
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨he0 ▸ e.map_source hA.1, ?_⟩
    show e.symm (ofComplex z) ∈ e'.source
    rw [← he0, e.left_inv hA.1]
    exact h2'.1
  have hopen : IsOpen {z : ℂ | 0 < z.im ∧ ofComplex z ∈ (e.symm ≫ₕ e').source} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      ((e.symm ≫ₕ e').open_source.preimage continuous_ofComplex)
  have hd : DifferentiableOn ℂ (toComplex ∘ (e' ∘ e.symm) ∘ ofComplex)
      {z : ℂ | 0 < z.im ∧ ofComplex z ∈ (e.symm ≫ₕ e').source} :=
    BorderedRiemannSurface.isHolomorphicInside e he e' he'
  exact ((hd.contDiffOn hopen).mono
    fun z hz => (key z hz).1).congr fun z hz => (key z hz).2

/-- The boundary of a Riemann surface with boundary is a manifold of dimension one: each of its
points has a neighbourhood in it that is an open set of the line. -/
theorem exists_boundary_chart [BorderedRiemannSurface X] (x : (𝓡∂ 2).boundary X) :
    ∃ f : OpenPartialHomeomorph ((𝓡∂ 2).boundary X) ℝ, x ∈ f.source := by
  classical
  set e := chartAt (EuclideanHalfSpace 2) x.1
  have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ _
  have hmem : ∀ r : ℝ, ofComplex (r : ℂ) ∈ e.target →
      e.symm (ofComplex (r : ℂ)) ∈ (𝓡∂ 2).boundary X := fun r hr => by
    rw [mem_boundary_iff_of_mem_atlas he (e.map_target hr), e.right_inv hr,
      (ofComplex_val (z := (r : ℂ)) (by simp)).1, Complex.ofReal_im]
  have hline : ∀ y : (𝓡∂ 2).boundary X, y.1 ∈ e.source →
      ofComplex (((e y.1).val 1 : ℝ) : ℂ) = e y.1 := fun y hy => by
    have h0 := (mem_boundary_iff_of_mem_atlas he hy).1 y.2
    conv_rhs => rw [← ofComplex_toComplex (e y.1)]
    exact congrArg ofComplex (Complex.ext (by simp [toComplex]) (by simp [toComplex, h0]))
  let g : ℝ → (𝓡∂ 2).boundary X := fun r =>
    if h : ofComplex (r : ℂ) ∈ e.target then ⟨_, hmem r h⟩ else x
  have hg : ∀ r : ℝ, ofComplex (r : ℂ) ∈ e.target → (g r).1 = e.symm (ofComplex (r : ℂ)) :=
    fun r h => by simp only [g, dif_pos h]
  refine ⟨{ toFun := fun y => (e y.1).val 1
            invFun := g
            source := Subtype.val ⁻¹' e.source
            target := {r : ℝ | ofComplex (r : ℂ) ∈ e.target}
            map_source' := fun y hy => by
              show ofComplex _ ∈ e.target
              rw [hline y hy]
              exact e.map_source hy
            map_target' := fun r hr => by
              show (g r).1 ∈ e.source
              rw [hg r hr]
              exact e.map_target hr
            left_inv' := fun y hy => Subtype.ext <| by
              rw [hg _ (by rw [hline y hy]; exact e.map_source hy), hline y hy, e.left_inv hy]
            right_inv' := fun r hr => by
              rw [hg r hr, e.right_inv hr, (ofComplex_val (z := (r : ℂ)) (by simp)).2,
                Complex.ofReal_re]
            open_source := e.open_source.preimage continuous_subtype_val
            open_target := e.open_target.preimage
              (continuous_ofComplex.comp Complex.continuous_ofReal)
            continuousOn_toFun :=
              ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).comp_continuousOn
                (e.continuousOn.comp continuous_subtype_val.continuousOn fun _ h => h)
            continuousOn_invFun := by
              refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
              exact (e.continuousOn_symm.comp
                (continuous_ofComplex.comp Complex.continuous_ofReal).continuousOn
                  fun _ h => h).congr fun r hr => hg r hr },
    mem_chart_source _ _⟩

/-- The source's surfaces have a countable basis: a compact one has it automatically. -/
theorem secondCountableTopology_of_compactSpace [BorderedRiemannSurface X] [CompactSpace X] :
    SecondCountableTopology X :=
  haveI : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 0})
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) X

end Parts

end BorderedRiemannSurface

end
