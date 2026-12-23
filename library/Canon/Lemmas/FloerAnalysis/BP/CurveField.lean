/-
Vector fields on a surface transverse to a curve, with given values on given sets.
-/
import Canon.Lemmas.FloerAnalysis.HS.CircleBand
import Canon.Lemmas.Manifold.CircleVelocity
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# Fields transverse to a curve

Along a curve on a Riemann surface there is a field pointing to its left which takes given values
on given compact sets, if the given values point to the left as well.  The push-forward of a
constant field by a local diffeomorphism of the plane is such a datum, and the flow of the field
then follows the images of the lines in its direction.

## Main results

* `FloerAnalysis.BP.exists_curveField`: the field.
* `FloerAnalysis.BP.eventually_flow_eq_pushField`: the flow along the push-forward.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold Bundle

noncomputable section

namespace FloerAnalysis.BP

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The tangent bundle coordinates at `q` read velocities and fields by one factor at each
point, so they keep the sign of the area that they span. -/
theorem exists_mul_trivializationAt (q : S) {p : S} (hp : p ∈ (chartAt ℂ q).source) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ v : ℂ,
      (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) q ⟨p, v⟩).2 = v * a := by
  have h : ∀ v : ℂ, (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) q ⟨p, v⟩).2 =
      v * tangentCoordChange 𝓘(ℂ) p q p 1 := fun v =>
    Eq.trans rfl (tangentCoordChange_eq_mul (x := p) (y := q) (z := p)
      ⟨mem_extChartAt_source p, by simpa using hp⟩ v)
  refine ⟨tangentCoordChange 𝓘(ℂ) p q p 1, fun h0 => one_ne_zero (α := ℂ) ?_, h⟩
  set e := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) q
  have hb : p ∈ e.baseSet := by rwa [TangentBundle.trivializationAt_baseSet]
  obtain ⟨v, hv⟩ : ∃ v : ℂ, v = e.symm p (1 : ℂ) := ⟨_, rfl⟩
  have hv' : (e ⟨p, v⟩).2 = 1 := by subst hv; simp [hb]
  rw [← hv', h, h0, mul_zero]

/-- The velocity of a smooth curve, read in the trivialisation at a point, is continuous. -/
theorem continuousOn_velocityCoord {γ : ℝ → S} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ) (q : S) :
    ContinuousOn (fun s => (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) q
      ⟨γ s, curveVelocity γ s⟩).2) (γ ⁻¹' (chartAt ℂ q).source) := by
  set e := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) q with he
  have h1 : Continuous fun s : ℝ => (⟨γ s, curveVelocity γ s⟩ : TangentBundle 𝓘(ℝ, ℂ) S) :=
    (hγ.continuous_tangentMap (by simp)).comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
        (continuous_id.prodMk (continuous_const (y := (1 : ℝ)))))
  refine (continuous_snd.comp_continuousOn e.continuousOn).comp h1.continuousOn fun s hs => ?_
  rw [e.source_eq]
  show γ s ∈ e.baseSet
  rwa [he, TangentBundle.trivializationAt_baseSet]

/-- A field which is to the left of a curve at one parameter is so nearby. -/
theorem eventually_signedArea_pos {γ : ℝ → S} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ) {O : Set S}
    (hO : IsOpen O) {Y : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p}
    (hY : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
      (fun p => (⟨p, Y p⟩ : TangentBundle 𝓘(ℝ, ℂ) S)) O)
    {s₀ : ℝ} (hs₀ : γ s₀ ∈ O) (hpos : 0 < signedArea (curveVelocity γ s₀) (Y (γ s₀))) :
    ∀ᶠ s in 𝓝 s₀, 0 < signedArea (curveVelocity γ s) (Y (γ s)) := by
  set e := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) (γ s₀) with he
  have hbase : e.baseSet = (chartAt ℂ (γ s₀)).source :=
    TangentBundle.trivializationAt_baseSet _
  set N : Set ℝ := γ ⁻¹' (O ∩ (chartAt ℂ (γ s₀)).source)
  have hNo : IsOpen N := (hO.inter (chartAt ℂ (γ s₀)).open_source).preimage hγ.continuous
  have hy : ContinuousOn (fun s => (e ⟨γ s, Y (γ s)⟩).2) N := by
    refine (continuous_snd.comp_continuousOn e.continuousOn).comp
      (hY.continuousOn.comp hγ.continuous.continuousOn fun s hs => hs.1) fun s hs => ?_
    rw [e.source_eq]
    show γ s ∈ e.baseSet
    rw [hbase]; exact hs.2
  have hτ := (continuousOn_velocityCoord hγ (γ s₀)).mono
    (show N ⊆ γ ⁻¹' (chartAt ℂ (γ s₀)).source from fun s hs => hs.2)
  have hN : N ∈ 𝓝 s₀ := hNo.mem_nhds ⟨hs₀, mem_chart_source ℂ _⟩
  have hcont : ContinuousAt (fun s => signedArea (e ⟨γ s, curveVelocity γ s⟩).2
      (e ⟨γ s, Y (γ s)⟩).2) s₀ :=
    ContinuousOn.continuousAt (((Complex.continuous_re.comp_continuousOn hτ).mul
      (Complex.continuous_im.comp_continuousOn hy)).sub
        ((Complex.continuous_im.comp_continuousOn hτ).mul
          (Complex.continuous_re.comp_continuousOn hy))) hN
  have key : ∀ s ∈ N, (0 < signedArea (e ⟨γ s, curveVelocity γ s⟩).2 (e ⟨γ s, Y (γ s)⟩).2 ↔
      0 < signedArea (curveVelocity γ s) (Y (γ s))) := fun s hs => by
    obtain ⟨a, ha0, ha⟩ := exists_mul_trivializationAt (γ s₀) hs.2
    have e1 : (e ⟨γ s, curveVelocity γ s⟩).2 = curveVelocity γ s * a := ha _
    obtain ⟨y, hy'⟩ : ∃ y : ℂ, y = Y (γ s) := ⟨_, rfl⟩
    rw [← hy']
    have e2 : (e ⟨γ s, y⟩).2 = y * a := ha _
    show 0 < signedArea _ (e ⟨γ s, y⟩).2 ↔ _
    rw [e1, e2, signedArea_mul_mul]
    exact mul_pos_iff_of_pos_left (Complex.normSq_pos.2 ha0)
  filter_upwards [hN, hcont.eventually_const_lt ((key s₀ (mem_of_mem_nhds hN)).2 hpos)]
    with s hs hs' using (key s hs).1 hs'

/-- **A field to the left of a curve with given values.**  Along a smooth curve with non-zero
velocity, one velocity at each point of the surface for the parameters in a compact set `P`,
there is a smooth field to the left of the curve which equals given fields on given disjoint
compact sets, if these are to the left wherever the curve meets the sets. -/
theorem exists_curveField [CompactSpace S] {γ : ℝ → S} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ)
    {P : Set ℝ} (hP : IsCompact P) (hne : ∀ s ∈ P, curveVelocity γ s ≠ 0)
    (hinj : ∀ s ∈ P, ∀ t ∈ P, γ s = γ t → curveVelocity γ s = curveVelocity γ t)
    {κ : Type*} [Finite κ] {K O : κ → Set S} (hK : ∀ i, IsClosed (K i))
    (hdis : Pairwise fun i j => Disjoint (K i) (K j)) (hO : ∀ i, IsOpen (O i))
    (hKO : ∀ i, K i ⊆ O i) {Y : κ → (p : S) → TangentSpace 𝓘(ℝ, ℂ) p}
    (hY : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
      (fun p => (⟨p, Y i p⟩ : TangentBundle 𝓘(ℝ, ℂ) S)) (O i))
    (hpos : ∀ i, ∀ s ∈ P, γ s ∈ K i → 0 < signedArea (curveVelocity γ s) (Y i (γ s))) :
    ∃ X : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p,
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle 𝓘(ℝ, ℂ) S)) ∧
      (∀ s ∈ P, 0 < signedArea (curveVelocity γ s) (X (γ s))) ∧
      ∀ i, ∀ p ∈ K i, X p = Y i p := by
  let C : (p : S) → Set (TangentSpace 𝓘(ℝ, ℂ) p) := fun p =>
    {v | (∀ s ∈ P, γ s = p → 0 < signedArea (curveVelocity γ s) v) ∧ ∀ i, p ∈ K i → v = Y i p}
  have hconv : ∀ p, Convex ℝ (C p) := by
    intro p v₁ hv₁ v₂ hv₂ c₁ c₂ hc₁ hc₂ hc
    refine ⟨fun s hs hsp => ?_, fun i hi => ?_⟩
    · have h1 := hv₁.1 s hs hsp
      have h2 := hv₂.1 s hs hsp
      have e : signedArea (curveVelocity γ s) (c₁ • v₁ + c₂ • v₂) =
          c₁ * signedArea (curveVelocity γ s) v₁ + c₂ * signedArea (curveVelocity γ s) v₂ :=
        signedArea_add_smul _ _ _ _ _
      show 0 < signedArea (curveVelocity γ s) (c₁ • v₁ + c₂ • v₂)
      rw [e]
      rcases lt_or_eq_of_le hc₁ with h | h
      · linarith [mul_pos h h1, mul_nonneg hc₂ h2.le]
      · subst h
        simp only [zero_add] at hc
        subst hc
        simpa using h2
    · rw [hv₁.2 i hi, hv₂.2 i hi, ← add_smul, hc, one_smul]
  have hloc : ∀ p₀ : S, ∃ U ∈ 𝓝 p₀, ∃ Z : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
        (fun p => (⟨p, Z p⟩ : TangentBundle 𝓘(ℝ, ℂ) S)) U ∧ ∀ p ∈ U, Z p ∈ C p := by
    intro p₀
    -- the sets not through the point are left out
    set A : Set S := ⋂ i : {i // p₀ ∉ K i}, (K i)ᶜ
    have hA : A ∈ 𝓝 p₀ :=
      (isOpen_iInter_of_finite fun i : {i // p₀ ∉ K i} => (hK i).isOpen_compl).mem_nhds
        (mem_iInter.2 fun i => i.2)
    have hAK : ∀ p ∈ A, ∀ i, p ∈ K i → p₀ ∈ K i := fun p hp i hi =>
      by_contra fun h => (mem_iInter.1 hp ⟨i, h⟩) hi
    -- a field good near the parameters over the point is good over a neighbourhood
    have hgood : ∀ {U : Set S} {Z : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p}, U ∈ 𝓝 p₀ →
        (∀ s ∈ P, γ s = p₀ → ∀ᶠ r in 𝓝 s, 0 < signedArea (curveVelocity γ r) (Z (γ r))) →
        ∃ V ∈ 𝓝 p₀, V ⊆ U ∧ ∀ p ∈ V, ∀ s ∈ P, γ s = p →
          0 < signedArea (curveVelocity γ s) (Z p) := by
      intro U Z hU hev
      set B : Set ℝ := P \ interior {r | 0 < signedArea (curveVelocity γ r) (Z (γ r))}
      refine ⟨U ∩ (γ '' B)ᶜ, inter_mem hU
        (((hP.diff isOpen_interior).image hγ.continuous).isClosed.isOpen_compl.mem_nhds ?_),
        inter_subset_left, ?_⟩
      · rintro ⟨s, ⟨hs, hsi⟩, e⟩
        exact hsi (mem_interior_iff_mem_nhds.2 (hev s hs e))
      · rintro p ⟨-, hpB⟩ s hs rfl
        by_contra h
        exact hpB ⟨s, ⟨hs, fun h' => h (interior_subset h' : _)⟩, rfl⟩
    by_cases hpK : ∃ i, p₀ ∈ K i
    · obtain ⟨i, hi⟩ := hpK
      obtain ⟨V, hV, hVU, hVpos⟩ := hgood (Z := Y i)
        (inter_mem hA ((hO i).mem_nhds (hKO i hi))) fun s hs e =>
          eventually_signedArea_pos hγ (hO i) (hY i) (e ▸ hKO i hi) (hpos i s hs (e ▸ hi))
      refine ⟨V, hV, Y i, (hY i).mono fun p hp => (hVU hp).2, fun p hp => ⟨hVpos p hp, ?_⟩⟩
      intro j hj
      rcases eq_or_ne i j with rfl | hij
      · rfl
      · exact absurd (hAK p (hVU hp).1 j hj) (disjoint_left.1 (hdis hij) hi)
    set e := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) p₀ with he
    have hbase : e.baseSet = (chartAt ℂ p₀).source := TangentBundle.trivializationAt_baseSet _
    obtain ⟨w₀, hw₀⟩ : ∃ w : ℂ, ∀ s ∈ P, γ s = p₀ →
        w = Complex.I * (e ⟨γ s, curveVelocity γ s⟩).2 := by
      by_cases h : ∃ s ∈ P, γ s = p₀
      · obtain ⟨r, hr, hrp⟩ := h
        exact ⟨_, fun s hs hsp => by rw [hinj s hs r hr (hsp.trans hrp.symm), hsp.trans hrp.symm]⟩
      · exact ⟨0, fun s hs hsp => absurd ⟨s, hs, hsp⟩ h⟩
    set Z : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p := fun p => e.symm p w₀
    have hexp : ∀ p ∈ e.baseSet, (e ⟨p, Z p⟩).2 = w₀ := fun p hp => by simp [Z, hp]
    have hZ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
        (fun p => (⟨p, Z p⟩ : TangentBundle 𝓘(ℝ, ℂ) S)) e.baseSet := by
      rw [e.contMDiffOn_section_baseSet_iff]
      exact (contMDiffOn_const (c := w₀)).congr fun p hp => hexp p hp
    have hb₀ : p₀ ∈ e.baseSet := by rw [hbase]; exact mem_chart_source ℂ _
    obtain ⟨V, hV, hVU, hVpos⟩ := hgood (Z := Z)
      (inter_mem hA (e.open_baseSet.mem_nhds hb₀)) fun s hs hsp => by
        have hb : γ s ∈ e.baseSet := hsp ▸ hb₀
        refine eventually_signedArea_pos hγ e.open_baseSet hZ hb ?_
        obtain ⟨a, ha0, ha⟩ := exists_mul_trivializationAt p₀ (hbase ▸ hb)
        have e1 : (e ⟨γ s, curveVelocity γ s⟩).2 = curveVelocity γ s * a := ha _
        obtain ⟨y, hy'⟩ : ∃ y : ℂ, y = Z (γ s) := ⟨_, rfl⟩
        rw [← hy']
        have e2 : w₀ = y * a := by subst hy'; exact (hexp _ hb).symm.trans (ha _)
        have hp : 0 < Complex.normSq a * signedArea (curveVelocity γ s) y := by
          rw [← signedArea_mul_mul, ← e1, ← e2, hw₀ s hs hsp, e1]
          have : signedArea (curveVelocity γ s * a) (Complex.I * (curveVelocity γ s * a)) =
              Complex.normSq (curveVelocity γ s * a) := by
            simp [signedArea, Complex.normSq_apply]
            ring
          rw [this]
          exact Complex.normSq_pos.2 (mul_ne_zero (hne s hs) ha0)
        exact pos_of_mul_pos_right hp (Complex.normSq_nonneg a)
    exact ⟨V, hV, Z, hZ.mono fun p hp => (hVU hp).2,
      fun p hp => ⟨hVpos p hp, fun j hj => absurd ⟨j, hAK p (hVU hp).1 j hj⟩ hpK⟩⟩
  obtain ⟨X, hX⟩ := exists_contMDiffSection_forall_mem_convex_of_local 𝓘(ℝ, ℂ)
    (TangentSpace 𝓘(ℝ, ℂ)) (n := ⊤) C hconv hloc
  exact ⟨fun p => X p, X.contMDiff, fun s hs => (hX (γ s)).1 s hs rfl,
    fun i p hp => (hX p).2 i hp⟩

/-- The push-forward of the constant field `v` of the plane. -/
def pushField (e : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ S ∞) (v : ℂ) (p : S) :
    TangentSpace 𝓘(ℝ, ℂ) p :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (e.symm p) v

/-- The push-forward of a constant field is smooth. -/
theorem contMDiffOn_pushField (e : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ S ∞) (v : ℂ) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
      (fun p => (⟨p, pushField e v p⟩ : TangentBundle 𝓘(ℝ, ℂ) S)) e.target := by
  have hu : UniqueMDiffOn 𝓘(ℝ, ℂ) e.source := e.open_source.uniqueMDiffOn
  have hT := e.contMDiffOn_toFun.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hu
  have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
      fun z : ℂ => (⟨z, v⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) := by
    have h1 : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
        fun z : ℂ => ((z, v) : ModelProd ℂ ℂ) := contMDiff_id.prodMk contMDiff_const
    rw [chartedSpaceSelf_prod] at h1
    exact contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp h1
  have hcomp := hT.comp (hc.comp_contMDiffOn e.contMDiffOn_invFun) fun p hp => e.map_target hp
  refine hcomp.congr fun p hp => ?_
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (e.symm p) :=
    (e.contMDiffOn_toFun.contMDiffAt
      (e.open_source.mem_nhds (e.map_target hp))).mdifferentiableAt (by simp)
  show _ = tangentMapWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e e.source ⟨e.symm p, v⟩
  rw [tangentMapWithin_eq_tangentMap (hu _ (e.map_target hp)) hd]
  exact tangentBundle_mk_eq 𝓘(ℝ, ℂ) (e.right_inv hp).symm rfl

omit [RiemannSurface S] in
/-- Where a field is the push-forward of a constant, its flow follows the images of the lines in
that direction. -/
theorem eventually_flow_eq_pushField {X : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p} {Θ : ℝ → S → S}
    (huniq : ∀ (γ : ℝ → S) (a b : ℝ), 0 ∈ Ioo a b → IsMIntegralCurveOn γ X (Ioo a b) →
      ∀ t ∈ Ioo a b, γ t = Θ t (γ 0))
    (e : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ S ∞) {v z₀ : ℂ} {U : Set ℂ}
    (hU : U ∈ 𝓝 z₀) (hUe : U ⊆ e.source) (hX : ∀ z ∈ U, X (e z) = pushField e v (e z)) :
    ∀ᶠ q : ℂ × ℝ in 𝓝 (z₀, 0), Θ q.2 (e q.1) = e (q.1 + q.2 • v) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hU
  set δ := ρ / (2 * (‖v‖ + 1))
  have hδ : 0 < δ := by positivity
  filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds z₀ (half_pos hρ))
    (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ)] with q ⟨hq1, hq2⟩
  have hline : ∀ t ∈ Ioo (-δ) δ, q.1 + t • v ∈ U := fun t ht => hball <| by
    rw [Metric.mem_ball, dist_eq_norm] at hq1 ⊢
    have h1 : |t| ≤ δ := abs_le.2 ⟨ht.1.le, ht.2.le⟩
    have h2 : ‖q.1 + t • v - z₀‖ ≤ ‖q.1 - z₀‖ + |t| * ‖v‖ := by
      rw [add_sub_right_comm, ← Real.norm_eq_abs, ← norm_smul]; exact norm_add_le _ _
    have h3 : δ * ‖v‖ ≤ ρ / 2 := by
      have : δ * (2 * (‖v‖ + 1)) = ρ := div_mul_cancel₀ ρ (by positivity)
      nlinarith [norm_nonneg v]
    nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg v)]
  have h := huniq (fun t => e (q.1 + t • v)) (-δ) δ ⟨neg_lt_zero.2 hδ, hδ⟩ (fun t ht => ?_)
    q.2 hq2
  · simpa using h.symm
  have hz := hline t ht
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (q.1 + t • v) :=
    (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds (hUe hz))).mdifferentiableAt (by simp)
  have hl : HasFDerivAt (fun t : ℝ => q.1 + t • v) ((1 : ℝ →L[ℝ] ℝ).smulRight v) t :=
    ((hasFDerivAt_id (𝕜 := ℝ) t).smul_const v).const_add q.1
  have hc := hd.hasMFDerivAt.comp t hl.hasMFDerivAt
  refine (hc.congr_mfderiv ?_).hasMFDerivWithinAt
  refine ContinuousLinearMap.ext fun (r : ℝ) => ?_
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℂ, L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (q.1 + t • v) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℂ, x = X (e (q.1 + t • v)) := ⟨_, rfl⟩
  have hxv : x = L v := by
    rw [hx, hX _ hz, hL]
    exact congrArg (fun w => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e w : ℂ →L[ℝ] ℂ) v) (e.left_inv (hUe hz))
  show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (q.1 + t • v) : ℂ →L[ℝ] ℂ) (r • v) =
    r • (X (e (q.1 + t • v)) : ℂ)
  rw [← hL, ← hx, hxv]
  exact L.map_smul r v

end FloerAnalysis.BP

end
