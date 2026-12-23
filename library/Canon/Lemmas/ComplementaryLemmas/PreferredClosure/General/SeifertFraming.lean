/-
Tubes framed by a Seifert surface.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.PrimitiveWinding
import Canon.Lemmas.GaugeAnalysis.SeifertMap.Capping
import Canon.Lemmas.Supplements.SeifertMap.Closed
import Canon.Lemmas.Knot.ComplementInclusion
import Canon.Lemmas.Knot.SeifertNullHomologous
import Canon.Lemmas.Knot.TubeAmbientFraming
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ExteriorClass

/-!
# Tubes framed by a Seifert surface

A Seifert surface of a knot leaves a tube in a longitude.  In a closed oriented 3-manifold this
longitude does not depend on the surface: it is null-homologous in the complement of the knot, and
the meridian has infinite order there.

## Main results

* `PreferredClosure.isZeroFramed_of_isSeifertSurface`: the longitude is null-homologous.
* `PreferredClosure.zpow_meridianHomology_injective`: the meridian has infinite order.
* `PreferredClosure.exists_diffeomorph_of_isSeifertSurface`: the tubes framed by Seifert surfaces
  correspond under diffeomorphisms.
-/

open Set Topology Function
open scoped Manifold ContDiff unitInterval

namespace ComplementaryLemmas.PreferredClosure

open Knot FundamentalGroup

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [T2Space Z]
  {K : Link (𝓡 3) Z 1} {T : Tube K} {F : Set Z}

/-- **A tube is zero-framed** if one of its longitudes misses a Seifert surface. -/
theorem isZeroFramed_of_isSeifertSurface (hF : IsSeifertSurface K F)
    (hT : ∀ t, T 0 (t, -1) ∉ F) : T.IsZeroFramed := by
  intro i
  obtain rfl := Fin.eq_zero i
  let φ (w : ℂ) : ℂ := w + (min 1 (max 0 (2 - ‖w‖)) : ℝ)
  have hφ : Continuous φ := by fun_prop
  have hφ2 (w : ℂ) (hw : 2 < ‖w‖) : φ w = w := by
    simp [φ, max_eq_left (sub_nonpos.2 hw.le)]
  have hφ0 (w : ℂ) (hw : φ w = 0) : w = -1 := by
    have h1 : w = ((-(min 1 (max 0 (2 - ‖w‖))) : ℝ) : ℂ) := by
      rw [Complex.ofReal_neg]
      exact eq_neg_of_add_eq_zero_left hw
    have h2 : ‖w‖ = min 1 (max 0 (2 - ‖w‖)) := by
      conv_lhs => rw [h1]
      rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]
    have h3 : ‖w‖ = 1 := by
      rcases le_total ‖w‖ 1 with h | h
      · rw [h2, min_eq_left (le_max_of_le_right (by linarith))]
      · exact le_antisymm (h2.le.trans (min_le_left _ _)) h
    rw [h1, ← h2, h3]
    norm_num
  have hc : Continuous (T.push φ) := continuous_iff_continuousAt.2 fun x => by
    by_cases h : ∃ t w, T 0 (t, w) = x
    · obtain ⟨t, w, rfl⟩ := h
      exact T.continuousAt_push_apply 0 t hφ.continuousAt
    · exact T.continuousAt_push_of_forall_ne hφ2 fun i t w _ e =>
        h ⟨t, w, by rwa [Fin.eq_zero i] at e⟩
  let A : Set Z := range fun t => T 0 (t, -1)
  have hm (x : ↥Aᶜ) : T.push φ x ∈ (range (K 0))ᶜ := by
    rintro ⟨s, hs⟩
    by_cases h : ∃ t w, T 0 (t, w) = x
    · obtain ⟨t, w, e⟩ := h
      rw [← e, T.push_apply, ← T.core] at hs
      obtain rfl := hφ0 w (T.injective hs).2.1.symm
      exact x.2 ⟨t, e⟩
    · rw [T.push_of_forall_ne φ fun i p e => h ⟨p.1, p.2, by rwa [Fin.eq_zero i] at e⟩,
        ← T.core] at hs
      exact h ⟨s, 0, hs⟩
  have hK (t : ℝ) : K 0 t ∈ Aᶜ := by
    rintro ⟨s, hs⟩
    rw [← T.core] at hs
    have := (T.injective hs).2.1
    norm_num at this
  let ℓ : Path (⟨K 0 0, hK 0⟩ : ↥Aᶜ) ⟨K 0 0, hK 0⟩ :=
    { toFun := fun s => ⟨K 0 (2 * Real.pi * s), hK _⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (K.contMDiff 0).continuous.comp (by fun_prop)
      source' := by simp
      target' := Subtype.ext (by simpa using K.periodic 0 0) }
  have h1 := hF.abelianization_knot_eq_one (A := A)
    (disjoint_right.2 fun x ⟨t, ht⟩ => ht ▸ hT t) ℓ fun _ => rfl
  refine abelianization_fromPath_eq_one_of_map
    ⟨fun x : ↥Aᶜ => (⟨T.push φ x, hm x⟩ : ↥(range (K 0))ᶜ),
      (hc.comp continuous_subtype_val).subtype_mk _⟩ (fun s => Subtype.ext ?_) h1
  change T 0 (2 * Real.pi * s, 1) = T.push φ (K 0 (2 * Real.pi * s))
  rw [← T.core, T.push_apply]
  simp [φ]

/-- **The meridian of a knot that bounds a surface** has infinite order in the first homology of the
complement. -/
theorem zpow_meridianHomology_injective {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [CompactSpace Z] [T2Space Z]
    {o : Manifold.Orientation (𝓡 3) Z} {K : Link (𝓡 3) Z 1} {F : Set Z}
    (hF : IsSeifertSurface K F) {T : Tube K} (hT : T.PreservesOrientation o) :
    Injective fun k : ℤ => T.meridianHomology 0 ^ k := by
  obtain ⟨T', δ, θ, hT', hδ, hδ1, hθ, hθ1, -, -, hθT⟩ :=
    Supplements.SeifertMap.exists_seifertMap o hF
  have hr : K.carrier = range (K 0) := GaugeAnalysis.carrier_eq_range K
  rw [hr] at hθ hθ1
  let f : C(↥(range (K 0))ᶜ, Circle) := ⟨fun x => ⟨θ x, mem_sphere_zero_iff_norm.2 (hθ1 x x.2)⟩,
    (continuousOn_iff_continuous_domRestrict.1 hθ.continuousOn).subtype_mk _⟩
  let c (T : Tube K) : C(Circle, K.complement) :=
    ⟨fun z => ⟨T 0 (0, z), T.mem_complement 0 _ z.coe_ne_zero⟩,
      ((T.continuous 0).comp (by fun_prop)).subtype_mk _⟩
  have h1 : Circle.degree (f.comp ((K.complementInclusion 0).comp (c T))) = 1 :=
    (FurtherProofs.InstantonKnot.degree_meridian_eq hT hT' (c := c T) (c' := c T')
      (fun _ => rfl) (fun _ => rfl) (f.comp (K.complementInclusion 0))).trans
      (FurtherProofs.InstantonKnot.degree_eq_one_of_turnsPositively
        (j := (Subtype.val : T'.exterior → Z)) (g := fun x => θ x) Subtype.range_val
        (fun x y hxy => congrArg θ hxy)
        (GaugeAnalysis.turnsPositively_of_seifertMap Subtype.val hδ hδ1 hθT) fun _ => rfl)
  have h2 := FloerLinks.Greene.loopDegree_mk_eq_degree f ((K.complementInclusion 0).comp (c T))
    (T.meridianLoop 0) fun s => Subtype.ext (congrArg (fun w : ℂ => T 0 (0, w)) (by
      rw [Circle.coe_exp]
      push_cast
      rfl))
  rw [h1] at h2
  intro k k' h
  have h3 := congrArg (Abelianization.lift (Bruschlinsky.loopDegree (T.framingBase 0) f)) h
  simp only [Tube.meridianHomology, map_zpow, Abelianization.lift_apply_of, h2] at h3
  simpa using congrArg Multiplicative.toAdd h3

/-- **Uniqueness of the tubes framed by a surface.**  In a closed oriented 3-manifold two tubes of a
knot whose longitudes miss Seifert surfaces correspond under an orientation-preserving
diffeomorphism on their solid tori, as parametrized. -/
theorem exists_diffeomorph_of_isSeifertSurface {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [CompactSpace Z] [T2Space Z]
    {o : Manifold.Orientation (𝓡 3) Z} {K : Link (𝓡 3) Z 1} {F F' : Set Z} {A B : Tube K}
    (hA : A.PreservesOrientation o) (hB : B.PreservesOrientation o)
    (hF : IsSeifertSurface K F) (hAF : ∀ t, A 0 (t, -1) ∉ F)
    (hF' : IsSeifertSurface K F') (hBF : ∀ t, B 0 (t, -1) ∉ F') :
    ∃ Ξ : Z ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Z, o.Preserves o Ξ ∧
      ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (A i (t, w)) = B i (t, w) :=
  Tube.exists_diffeomorph_of_hasFraming hA hB
    (fun i => Fin.eq_zero i ▸ zpow_meridianHomology_injective hF hB) (f := fun _ => 0)
    (A.isZeroFramed_iff_forall_hasFraming_zero.1 (isZeroFramed_of_isSeifertSurface hF hAF))
    (B.isZeroFramed_iff_forall_hasFraming_zero.1 (isZeroFramed_of_isSeifertSurface hF' hBF))

end ComplementaryLemmas.PreferredClosure
