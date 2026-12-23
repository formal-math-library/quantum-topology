/-
Framings along holomorphic curves, with those of the ends carried far out, while the normal operator
becomes complex linear.
-/
import Canon.Lemmas.FloerApplications.Taubes.Gluing.CurveSigns

/-!
# Transport of framings along curves

A framing of the normal operator, followed by the framings of the negative ends, is transported to a
framing of its complex linear part, followed by those of the positive ends, if the framings of the
ends are carried far out.  The sign is the same for all parametrisations of the curves.

## Main result

* `FarFloer.Taubes.SectionModel.exists_transportSign`
-/

universe u

open Complex EmbeddedContact Filter Manifold3 Set Topology
open FurtherProofs.InstantonKnot
open SingularInstanton (Border TransportSign)
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ι : Type*} {u u' : ι → Parametrisation M} {n : ℕ}
  {d : OrientationData α J} {lab : EndLabels u} {lab' : EndLabels u'} {e : Fin n ≃ ι}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The switches depend linearly on the parameter. -/
theorem EndLabels.switchFunction_eq (T r : ℝ) (k : ι) (z : (u k).Domain) :
    lab.switchFunction T r k z =
      (1 - r) * lab.switchFunction T 0 k z + r * lab.switchFunction T 1 k z := by
  simp [switchFunction]

variable (e) in
/-- The ends of one sign in a list, on the union of the curves. -/
theorem EndLabels.IsListing.exists_enumeration {s : ℤˣ} {L : List (Σ k, (u k).Domain)}
    (h : lab.IsListing d s L) : ∃ q : Fin L.length → (sumCurve e u).Domain, Function.Injective q ∧
      (∀ p, p ∈ range q ↔ p ∈ (sumCurve e u).punctures ∧ onSum e lab.sign p = s) ∧
      ∀ k, (⟨e (q k).1, (q k).2⟩ : Σ k, (u k).Domain) = L.get k := by
  let E := Equiv.sigmaCongrLeft (β := fun k => (u k).Domain) e
  have hE (p : (sumCurve e u).Domain) : E p = ⟨e p.1, p.2⟩ := rfl
  refine ⟨fun k => E.symm (L.get k), fun i j hij => ?_, fun p => ?_, fun k => ?_⟩
  · exact List.nodup_iff_injective_get.1 h.1 (E.symm.injective hij)
  · obtain ⟨i, p⟩ := p
    exact (exists_congr fun k => E.symm_apply_eq).trans (List.mem_iff_get.symm.trans
      ((h.2.1 ⟨e i, p⟩).trans (and_congr_left' toSum_mem_punctures.symm)))
  · exact E.apply_symm_apply (L.get k)

/-- The framings of the ends in a list, as a chain. -/
theorem EndLabels.withEnds_map (b : Border (SectionAlong u') (FormAlong u'))
    (φ : (k : ι) → (u k).Domain ≃ₜ (u' k).Domain) {L : List (Σ k, (u k).Domain)}
    {q : Fin L.length → (sumCurve e u).Domain}
    (hq : ∀ k, (⟨e (q k).1, (q k).2⟩ : Σ k, (u k).Domain) = L.get k) (T : ℝ) :
    lab'.withEnds d b (L.map fun x => ⟨x.1, φ x.1 x.2⟩) T =
      chain b fun k => lab'.endBorder d ⟨e (q k).1, φ (e (q k).1) (q k).2⟩ T := by
  have h1 : L.map (fun x => (⟨x.1, φ x.1 x.2⟩ : Σ k, (u' k).Domain)) =
      (List.finRange L.length).map fun k => ⟨e (q k).1, φ (e (q k).1) (q k).2⟩ := by
    conv_lhs => rw [← List.map_get_finRange L, List.map_map]
    refine List.map_congr_left fun k _ => ?_
    rw [Function.comp_apply, ← hq]
  rw [withEnds, h1, List.foldl_map]
  rfl

/-- The values of normal sections far out in an end, in the frame of the data. -/
private theorem EndLabels.IsLabelling.eventually_mem_of_cylinderForms [T2Space M]
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (h : lab.IsLabelling d) {k : ι}
    {p : (u k).Domain} (hp : p ∈ (u k).punctures) {q : CylinderField → ℝ} (hq : q ∈ cylinderForms) :
    ∀ᶠ T : ℝ in atTop,
      (fun η => q (lab.readSection d ⟨k, p⟩ ((lab.sign k p : ℤ) * T) η)) ∈ normalForms u := by
  have : T1Space (u k).Domain := ChartedSpace.t1Space ℂ _
  have hψ := (d.isFrame _ (h k p hp).1.mem_reebOrbits).2.1
  obtain ⟨a, b, w, rfl⟩ := hq
  obtain ⟨R, hR⟩ := exists_endMap (lab.sign k p) (eventually_mem_interior p)
  let z (T : ℝ) : (u k).Domain := endMap (u k) p (lab.sign k p)
    ((a + (lab.sign k p : ℤ) * T : ℝ) + (b - lab.turn k p : ℝ) * I)
  have h1 (T : ℝ) : (u k).endPoint p (lab.sign k p) (Real.exp (-((lab.sign k p : ℤ) : ℝ) *
      (2 * Real.pi) * (a + (lab.sign k p : ℤ) * T)), b - lab.turn k p) = z T := by
    refine congrArg ((u k).endPoint p (lab.sign k p)) (Prod.ext (congrArg Real.exp ?_) ?_)
    · rw [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
      ring
    · simp
  filter_upwards [eventually_gt_atTop (R - (lab.sign k p : ℤ) * a)] with T hT
  refine ⟨k, z T, (hR _ ?_).2.2, w.comp (quotientMap α J ((u k).map (z T)).2
    (0, d.frame (lab.orbit k p) ((u k).map (z T)).2)), funext fun η => congrArg w ?_⟩
  · rw [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero, mul_add, ← mul_assoc,
      ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]
    linarith
  · refine Eq.trans ?_ (frameCoordinate_eq_quotientMap hα hJ (hψ _) _)
    simp only [readSection]
    rw [h1]

/-- Far out in an end the forms of its framing are values of normal sections at points. -/
theorem EndLabels.IsLabelling.eventually_mem_normalForms [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (h : lab.IsLabelling d) {k : ι}
    {p : (u k).Domain} (hp : p ∈ (u k).punctures)
    (hc : IsEndCover α (lab.orbit k p) (lab.cover k p)) : ∀ᶠ T : ℝ in atTop, ∀ i,
      (fun η => (lab.endBorder d ⟨k, p⟩ ((lab.sign k p : ℤ) * T)).Q η i) ∈ normalForms u := by
  have hO := (h k p hp).1.mem_reebOrbits
  obtain ⟨φ, hφ, -⟩ := id hn
  obtain ⟨γ, -, -, hγ⟩ := d.isReebOrbit _ hO
  have hQ := (d.isFraming _ hO _ hc φ hφ (γ 0) hγ).1.2.1
  filter_upwards [eventually_all.2 fun i => h.eventually_mem_of_cylinderForms hα hJ hp (hQ i)]
    with T hT
  exact hT

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The limits of a potential, less small constants, are nondegenerate. -/
theorem IsSurfacePotential.eventually_nondegenerate {v : Parametrisation M} {σ : v.Domain → ℤˣ}
    {l : v.Domain → ℤ} {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
    (hT : IsSurfacePotential v σ l T A) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p ∈ v.punctures, ∀ c ∈ Ioc 0 δ,
      IsNondegeneratePotential (fun t => A p t - c • .id ℝ ℂ) ∧
        IsNondegeneratePotential fun t => complexPart (A p t) - c • .id ℝ ℂ := by
  refine (eventually_all_finset v.punctures).2 fun p hp => ?_
  have h1 := hT.isSymmetricLoop p hp
  have h2 := isSymmetricLoop_complexPart h1
  obtain ⟨δ, hδ, h3⟩ := exists_nondegenerate_sub h1.contDiff h1.periodic h1.inner_apply
  obtain ⟨δ', hδ', h4⟩ := exists_nondegenerate_sub h2.contDiff h2.periodic h2.inner_apply
  filter_upwards [Ioc_mem_nhdsGT hδ, Ioc_mem_nhdsGT hδ'] with r hr hr' c hc
  exact ⟨h3 c hc.1.ne' ((abs_of_pos hc.1).trans_le (hc.2.trans hr.2)),
    h4 c hc.1.ne' ((abs_of_pos hc.1).trans_le (hc.2.trans hr'.2))⟩

variable [CompactSpace M] [T2Space M] (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  (hJ : IsCompatibleStructure α J) (hu : ∀ k, (u k).IsCurve α J) (h : lab.IsLabelling d)
  (hc : ∀ k, ∀ p ∈ (u k).punctures, IsEndCover α (lab.orbit k p) (lab.cover k p))
  (S : SectionModel d lab e)
include hα hn hJ hu h hc

/-- **Transport of framings** whose ends are carried far out, with one sign for all
parametrisations. -/
theorem SectionModel.exists_transportSign [CompactSpace (sumCurve e u).Domain]
    [T2Space (sumCurve e u).Domain] [IsManifold 𝓘(ℂ) ω (sumCurve e u).Domain] {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ p ∈ (sumCurve e u).punctures, ∀ c ∈ Ioc 0 δ,
      IsNondegeneratePotential (fun t => S.limit p t - c • .id ℝ ℂ) ∧
        IsNondegeneratePotential fun t => complexPart (S.limit p t) - c • .id ℝ ℂ)
    {neg pos : List (Σ k, (u k).Domain)} (hneg : lab.IsListing d (-1) neg)
    (hpos : lab.IsListing d 1 pos)
    {β γ : Border ((sumCurve e u).Domain → ℂ) ((sumCurve e u).Domain → ℂ)}
    (hβ : IsBaseFraming (sumCurve e u) (onSum e lab.sign) S.field S.potential δ 0 β)
    (hγ : IsBaseFraming (sumCurve e u) (onSum e lab.sign) S.field S.potential δ 1 γ) :
    ∃ a : ℤ, a * a = 1 ∧ ∀ {u' : ι → Parametrisation M}
      {φ : (k : ι) → (u k).Domain ≃ₜ (u' k).Domain} {lab' : EndLabels u'}
      {b' c' : Border (SectionAlong u') (FormAlong u')} (_ : ∀ k, (u' k).IsCurve α J)
      (hφ : ∀ k, IsReparametrisation (u k) (u' k) (φ k)), lab'.IsLabelling d →
      S.FramesLike hφ δ 0 β b' → S.FramesLike hφ δ 1 γ c' → ∀ᶠ T : ℝ in atTop,
        TransportSign (fun r => normalOperator α J u' (lab'.switchFunction T r))
          (normalSections α J u') (normalTargets α J u') (normalForms u')
          (lab'.withEnds d b' (neg.map fun x => ⟨x.1, φ x.1 x.2⟩) (-T))
          (lab'.withEnds d c' (pos.map fun x => ⟨x.1, φ x.1 x.2⟩) T) a := by
  have hr : 0 < δ / 2 := half_pos hδ
  have hrδ : δ / 2 < δ := half_lt_self hδ
  obtain ⟨G, hG⟩ := exists_isHeight (sumCurve e u) (onSum e lab.sign) fun _ => -(δ / 2)
  have hsv (s : ℤˣ) : switchValue s = 0 ∨ switchValue s = 1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num [switchValue]
  have h𝒟 := isOperatorClass_deformedOperators S.isSurfaceField hG S.isSurfacePotential
    (exists_isSwitch (sumCurve e u) (onSum e lab.sign)) fun p hp =>
      isNondegenerate_partlyComplex hA hp ⟨hr, hrδ.le⟩ (hsv _)
  obtain ⟨ν, hν⟩ : ∃ ν, Orients (deformedOperators S.potential
      (fun p => switchValue (onSum e lab.sign p)) S.isSurfaceField hG) ν := by
    obtain ⟨_, _, R, hR, hi⟩ := h𝒟.exists_isInvertible
    exact (h𝒟.exists_orients hR hi (s := 1) rfl).imp fun _ => And.left
  obtain ⟨q, hq, hq', hqL⟩ := hneg.exists_enumeration e
  obtain ⟨q₁, hq₁, hq₁', hqL₁⟩ := hpos.exists_enumeration e
  have h0 : switchValue (- -1) = 0 := by norm_num [switchValue]
  have h1 : switchValue (-1) = 1 := by norm_num [switchValue]
  obtain ⟨a, ha, ha'⟩ := S.exists_hasSign hα hn hJ h hc hu hG hr hrδ hA hν hq hq' (h0.symm ▸ hβ)
  obtain ⟨a₁, ha₁, ha₁'⟩ := S.exists_hasSign hα hn hJ h hc hu hG hr hrδ hA hν hq₁ hq₁'
    (h1.symm ▸ hγ)
  have haa : a * a₁ * (a * a₁) = 1 := by linear_combination a₁ * a₁ * ha + ha₁
  refine ⟨a * a₁, haa, fun {u' φ lab' b' c'} hu' hφ h' hb' hc' => ?_⟩
  have key {s : ℤˣ} {L : List (Σ k, (u k).Domain)} {q : Fin L.length → (sumCurve e u).Domain}
      (hq : ∀ p, p ∈ range q ↔ p ∈ (sumCurve e u).punctures ∧ onSum e lab.sign p = s)
      {b' : Border (SectionAlong u') (FormAlong u')} (hb' : ∀ i, (b'.Q · i) ∈ normalForms u') :
      ∀ᶠ T : ℝ in atTop, ∀ i, (fun η => (chain b' fun k => lab'.endBorder d
        ⟨e (q k).1, φ (e (q k).1) (q k).2⟩ ((s : ℤ) * T)).Q η i) ∈ normalForms u' := by
    have h3 (k : Fin L.length) : ∀ᶠ T : ℝ in atTop, ∀ i, (fun η => (lab'.endBorder d
        ⟨e (q k).1, φ (e (q k).1) (q k).2⟩ ((s : ℤ) * T)).Q η i) ∈ normalForms u' := by
      have hp := (hq _).1 ⟨k, rfl⟩
      have hp' : (q k).2 ∈ (u (e (q k).1)).punctures := toSum_mem_punctures.1 hp.1
      obtain ⟨h3, h4, h5, -⟩ := h.exists_tendsto hα hφ h' hp'
      have h6 := h'.eventually_mem_normalForms hα hn hJ (((hφ _).mem_punctures_iff _).2 hp')
        (by rw [h4, h5]; exact hc _ _ hp')
      rwa [h3, show lab.sign (e (q k).1) (q k).2 = s from hp.2] at h6
    filter_upwards [eventually_all.2 h3] with T hT
    exact forall_mem_chain hb' hT
  filter_upwards [ha' hu' hφ h' (h0.symm ▸ hb'), ha₁' hu' hφ h' (h1.symm ▸ hc'),
    key hq' hb'.1, key hq₁' hc'.1]
    with T ⟨f, hf, hfQ, hfs, hfa⟩ ⟨g, hg, hgQ, hgs, hga⟩ h₀ h₁
  have h2 := transportSign_deformed S.isSurfaceField hG hr hrδ S.isSurfacePotential hA
    (fun p _ => hsv _) hfs hgs hν hfQ hgQ hfa hga
  have h3 : (fun t => surfaceOperator (sumCurve e u) S.field fun z => partlyComplex
      ((1 - t) * onSum e (fun k z => lab'.switchFunction T (switchValue (- -1)) k (φ k z)) z +
        t * onSum e (fun k z => lab'.switchFunction T (switchValue (-1)) k (φ k z)) z)
          (S.potential z)) = fun t => S.operator fun k z => lab'.switchFunction T t k (φ k z) := by
    rw [h0, h1]
    funext t
    simp only [operator, onSum, lab'.switchFunction_eq T t]
  rw [h3] at h2
  have h4 := h2.isFraming fun h => by simp [h] at haa
  have h5 := IsReading.transportSign (S.isIdentification_reparametrisation hα hJ hu hu' hφ)
    (fun t _ f => S.normalOperator_reparametrisation hα hJ hu hu' hφ (lab'.switchFunction T t))
    hf hg h₀ h₁ h4.1 h4.2 h2
  rw [EndLabels.withEnds_map b' φ hqL, EndLabels.withEnds_map c' φ hqL₁]
  simpa using h5

end FarFloer.Taubes
