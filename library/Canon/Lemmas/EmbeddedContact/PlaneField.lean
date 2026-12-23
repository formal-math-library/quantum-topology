/-
Trivialisations of the contact planes over closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.ZeroCount.PlanePairing
import Canon.Lemmas.GaugeAnalysis.CompatibleStructure
import Canon.Lemmas.Manifold.VectorFieldThrough
import Canon.Lemmas.Manifold3.ReebClosed

/-!
# Fields in the contact planes without zeros along curves

Near each point two smooth fields in the contact planes of a closed three-manifold form a frame.
Along a smooth curve almost every combination of them differs from a given field.  With finitely
many such changes one gets a smooth field in the contact planes without zeros on given closed
orbits, which trivialises the planes over them.

## Main results

* `EmbeddedContact.exists_isPlaneField_ne_zero`: a field in the contact planes without zeros along
  given curves.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {s a b : (x : M) → TangentSpace (𝓡 3) x}

variable (α) in
/-- A smooth vector field in the contact planes. -/
def IsPlaneField (s : (x : M) → TangentSpace (𝓡 3) x) : Prop :=
  ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, s x⟩ : TangentBundle (𝓡 3) M)) ∧
    ∀ x, α x (fun _ => s x) = 0

/-- Fields in the contact planes form a vector space. -/
theorem IsPlaneField.add_smul (hs : IsPlaneField α s) (ha : IsPlaneField α a) (c : ℝ) :
    IsPlaneField α fun x => s x + c • a x := by
  refine ⟨hs.1.add_section (contMDiff_const.smul_section ha.1), fun x => ?_⟩
  refine (GaugeAnalysis.covector_apply _ _).symm.trans ?_
  have h : ∀ (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (v w : EuclideanSpace ℝ (Fin 3)),
      A v = 0 → A w = 0 → A (v + c • w) = 0 := fun A v w hv hw => by
    rw [map_add, map_smul, hv, hw, smul_zero, add_zero]
  exact h _ _ _ ((GaugeAnalysis.covector_apply _ _).trans (hs.2 x))
    ((GaugeAnalysis.covector_apply _ _).trans (ha.2 x))

/-- The form `dα` on two fields is smooth. -/
theorem IsPlaneField.contMDiff_curvatureAt (hα : Manifold3.IsContactForm o α)
    (hs : IsPlaneField α s) (ha : IsPlaneField α a) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => GaugeAnalysis.curvatureAt α x (s x) (a x) :=
  (hα.1.extDeriv.contMDiff_apply_vectorFields hs.1 ha.1).congr fun _ =>
    GaugeAnalysis.bilinear_apply _ _ _

/-- Each vector of a contact plane is the value of a field in the contact planes. -/
theorem exists_isPlaneField [T2Space M] [CompactSpace M] (hα : Manifold3.IsContactForm o α) (y : M)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : GaugeAnalysis.formAt α y v = 0) :
    ∃ s : (x : M) → TangentSpace (𝓡 3) x, IsPlaneField α s ∧ s y = v := by
  obtain ⟨X, hX, hXy⟩ := Manifold.exists_contMDiff_vectorField_apply_eq (I := 𝓡 3) y v
  have h0 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => -GaugeAnalysis.formAt α x (X x) := by
    refine (hα.1.contMDiff_apply_vectorField hX).neg.congr fun x => congrArg Neg.neg ?_
    refine (GaugeAnalysis.covector_apply _ _).trans (congrArg (α x) (funext fun i => ?_))
    fin_cases i
    rfl
  have hR : ∀ x, GaugeAnalysis.formAt α x (Manifold3.Reeb.field hα x) = 1 := fun x =>
    (GaugeAnalysis.covector_apply _ _).trans
      (Manifold3.Reeb.existsUnique_isReebVector hα x).choose_spec.1.1
  have h : ∀ (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (v w : EuclideanSpace ℝ (Fin 3)),
      A w = 1 → A (v + -A v • w) = 0 := fun A v w hw => by
    rw [map_add, map_smul, hw, smul_eq_mul, mul_one, add_neg_cancel]
  refine ⟨fun x => X x + -GaugeAnalysis.formAt α x (X x) • Manifold3.Reeb.field hα x,
    ⟨hX.add_section (h0.smul_section (Manifold3.Reeb.contMDiff_field_of_compactSpace hα)),
      fun x => (GaugeAnalysis.covector_apply _ _).symm.trans (h _ _ _ (hR x))⟩, ?_⟩
  have h1 : ∀ (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (v w : EuclideanSpace ℝ (Fin 3)),
      A v = 0 → v + -A v • w = v := fun A v w hv => by
    rw [hv, neg_zero, zero_smul, add_zero]
  simp only [hXy]
  exact h1 _ _ _ hv

/-- Near each point two fields are a positive frame of the contact planes. -/
theorem exists_isPlaneField_pair [T2Space M] [CompactSpace M] (hα : Manifold3.IsContactForm o α)
    (y : M) : ∃ a b : (x : M) → TangentSpace (𝓡 3) x, IsPlaneField α a ∧ IsPlaneField α b ∧
      0 < GaugeAnalysis.curvatureAt α y (a y) (b y) := by
  obtain ⟨c, hc, hc0⟩ : ∃ c, GaugeAnalysis.formAt α y c = 0 ∧ c ≠ 0 := by
    have h := LinearMap.ker_ne_bot_of_finrank_lt (f := (GaugeAnalysis.formAt α y).toLinearMap) (by simp)
    exact (Submodule.ne_bot_iff _).1 h
  obtain ⟨c', hc', hcc, -⟩ := (GaugeAnalysis.isContactPair hα y).exists_dual
    finrank_euclideanSpace_fin hc hc0
  obtain ⟨a, ha, hay⟩ := exists_isPlaneField hα y hc
  obtain ⟨b, hb, hby⟩ := exists_isPlaneField hα y hc'
  refine ⟨a, b, ha, hb, ?_⟩
  rw [hay, hby, hcc]
  exact one_pos

/-- A field in the contact planes without a zero at a point stays without zeros near the point
under small changes. -/
theorem IsPlaneField.eventually_ne_zero [T2Space M] [CompactSpace M]
    (hα : Manifold3.IsContactForm o α) (hs : IsPlaneField α s) (ha : IsPlaneField α a)
    (hb : IsPlaneField α b) {y : M} (hy : s y ≠ 0) :
    ∀ᶠ q : ℂ × M in 𝓝 (0, y), s q.2 + q.1.re • a q.2 + q.1.im • b q.2 ≠ 0 := by
  obtain ⟨c, hc, hcc, -⟩ := (GaugeAnalysis.isContactPair hα y).exists_dual finrank_euclideanSpace_fin
    ((GaugeAnalysis.covector_apply _ _).trans (hs.2 y)) hy
  obtain ⟨X, hX, hXy⟩ := exists_isPlaneField hα y hc
  have h := fun {a} (ha : IsPlaneField α a) => (ha.contMDiff_curvatureAt hα hX).continuous
  have h1 : Continuous fun q : ℂ × M => GaugeAnalysis.curvatureAt α q.2 (s q.2) (X q.2) +
      q.1.re * GaugeAnalysis.curvatureAt α q.2 (a q.2) (X q.2) +
        q.1.im * GaugeAnalysis.curvatureAt α q.2 (b q.2) (X q.2) :=
    (((h hs).comp continuous_snd).add ((Complex.continuous_re.comp continuous_fst).mul
      ((h ha).comp continuous_snd))).add ((Complex.continuous_im.comp continuous_fst).mul
        ((h hb).comp continuous_snd))
  refine (h1.continuousAt.eventually_ne (y := 0) ?_).mono fun q hq h0 => hq ?_
  · simp [hXy, hcc]
  · have h2 : ∀ (B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (s a b x : EuclideanSpace ℝ (Fin 3)) (r t : ℝ), s + r • a + t • b = 0 →
        B s x + r * B a x + t * B b x = 0 := fun B s a b x r t h => by
      simpa using congrArg (fun v => B v x) h
    exact h2 _ _ _ _ _ _ _ h0

/-- Along a curve almost every combination of fields has no zero. -/
theorem volume_setOf_combination_eq_zero (hα : Manifold3.IsContactForm o α) (hs : IsPlaneField α s)
    (ha : IsPlaneField α a) (hb : IsPlaneField α b) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) : MeasureTheory.volume {c : ℂ | ∃ t : ℝ,
      0 < GaugeAnalysis.curvatureAt α (γ t) (a (γ t)) (b (γ t)) ∧
        s (γ t) + c.re • a (γ t) + c.im • b (γ t) = 0} = 0 := by
  let w : ℝ → ℝ := fun t => GaugeAnalysis.curvatureAt α (γ t) (a (γ t)) (b (γ t))
  let F : ℝ → ℂ := fun t => -(w t)⁻¹ •
    ((GaugeAnalysis.curvatureAt α (γ t) (s (γ t)) (b (γ t)) : ℂ) +
      (GaugeAnalysis.curvatureAt α (γ t) (a (γ t)) (s (γ t)) : ℂ) * Complex.I)
  have h : ∀ {a b}, IsPlaneField α a → IsPlaneField α b → ContDiff ℝ ∞ fun t =>
      GaugeAnalysis.curvatureAt α (γ t) (a (γ t)) (b (γ t)) := fun ha hb =>
    contMDiff_iff_contDiff.1 ((ha.contMDiff_curvatureAt hα hb).comp hγ)
  have hF : ∀ t, 0 < w t → DifferentiableAt ℝ F t := fun t ht => by
    have h1 := fun {a b} ha hb => (h (a := a) (b := b) ha hb).differentiable (by simp) t
    have h2 := fun {a b} ha hb =>
      Complex.ofRealCLM.differentiableAt.comp t (h1 (a := a) (b := b) ha hb)
    exact ((h1 ha hb).inv ht.ne').neg.smul ((h2 hs hb).add ((h2 ha hs).mul_const Complex.I))
  have h0 : MeasureTheory.volume ((fun z : ℂ => F z.re) '' {z | 0 < w z.re}) = 0 := by
    refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero MeasureTheory.volume
      (f' := fun z => (fderiv ℝ F z.re).comp Complex.reCLM) (fun z hz => ?_) fun z _ => ?_
    · have h1 := (hF z.re hz).hasFDerivAt.comp z Complex.reCLM.hasFDerivAt
      exact h1.hasFDerivWithinAt
    by_contra h1
    have h2 := (ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _ h1).injective
      (a₁ := Complex.I) (a₂ := 0) (by simp)
    exact Complex.I_ne_zero h2
  refine MeasureTheory.measure_mono_null ?_ h0
  rintro c ⟨t, ht, hc⟩
  refine ⟨(t : ℂ), by simpa using ht, ?_⟩
  have h2 : ∀ (B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (s a b : EuclideanSpace ℝ (Fin 3)), (∀ v, B v v = 0) → s + c.re • a + c.im • b = 0 →
      B s b = -(B a b * c.re) ∧ B a s = -(B a b * c.im) := fun B s a b hB h => by
    have h3 := congrArg (fun v => B v b) h
    have h4 := congrArg (fun v => B a v) h
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul, hB, mul_zero, add_zero, map_zero, _root_.zero_apply] at h3 h4
    exact ⟨by linarith, by linarith⟩
  obtain ⟨h3, h4⟩ := h2 _ _ _ _ (GaugeAnalysis.isContactPair hα (γ t)).self hc
  simp only [F, Complex.ofReal_re, h3, h4]
  apply Complex.ext <;> simp [w]
  all_goals field_simp

/-- **A trivialisation along curves**: some smooth field in the contact planes has no zero on a
given compact set that is covered by countably many smooth curves. -/
theorem exists_isPlaneField_ne_zero [T2Space M] [CompactSpace M]
    (hα : Manifold3.IsContactForm o α) {ι : Type*} [Countable ι] {γ : ι → ℝ → M}
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ i)) {K : Set M} (hK : IsCompact K)
    (hKγ : K ⊆ ⋃ i, range (γ i)) : ∃ s, IsPlaneField α s ∧ ∀ y ∈ K, s y ≠ 0 := by
  classical
  choose a b ha hb hab using exists_isPlaneField_pair hα
  have h0 := fun y => eventually_nhds_iff.1 (((ha y).contMDiff_curvatureAt hα
    (hb y)).continuous.continuousAt.eventually_const_lt (hab y))
  choose N hN hNo hyN using h0
  choose B hB hBN hBc using fun y => local_compact_nhds ((hNo y).mem_nhds (hyN y))
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover B fun y _ => hB y
  have key : ∀ t' : Finset M, ∃ s, IsPlaneField α s ∧ ∀ y ∈ K ∩ ⋃ x ∈ t', B x, s y ≠ 0 := by
    intro t'
    induction t' using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => 0, ⟨Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3)), fun x =>
        (GaugeAnalysis.covector_apply _ _).symm.trans (map_zero _)⟩, by simp⟩
    | insert x t' _ ih =>
      obtain ⟨s, hs, hs0⟩ := ih
      have h1 : IsCompact (K ∩ ⋃ x ∈ t', B x) := hK.inter (t'.isCompact_biUnion fun x _ => hBc x)
      have h2 := h1.eventually_forall_of_forall_eventually (x₀ := (0 : ℂ))
        (P := fun c y => s y + c.re • a x y + c.im • b x y ≠ 0)
        fun y hy => hs.eventually_ne_zero hα (ha x) (hb x) (hs0 y hy)
      have h3 : MeasureTheory.volume (⋃ i, {c : ℂ | ∃ t : ℝ,
          0 < GaugeAnalysis.curvatureAt α (γ i t) (a x (γ i t)) (b x (γ i t)) ∧
            s (γ i t) + c.re • a x (γ i t) + c.im • b x (γ i t) = 0}) = 0 :=
        MeasureTheory.measure_iUnion_null fun i =>
          volume_setOf_combination_eq_zero hα hs (ha x) (hb x) (hγ i)
      have h4 := (MeasureTheory.Measure.dense_of_ae
        (MeasureTheory.measure_eq_zero_iff_ae_notMem.1 h3) 0)
      obtain ⟨c, hc, hc'⟩ := ((mem_closure_iff_frequently.1 h4).and_eventually h2).exists
      refine ⟨_, (hs.add_smul (ha x) c.re).add_smul (hb x) c.im, fun y hy => ?_⟩
      rw [Finset.set_biUnion_insert] at hy
      rcases hy with ⟨hyK, hy | hy⟩
      · intro h5
        obtain ⟨i, t, rfl⟩ := mem_iUnion.1 (hKγ hyK)
        exact hc (mem_iUnion.2 ⟨i, t, hN x _ (hBN x hy), h5⟩)
      · exact hc' y ⟨hyK, hy⟩
  obtain ⟨s, hs, hs0⟩ := key t
  exact ⟨s, hs, fun y hy => hs0 y ⟨hy, ht hy⟩⟩

end EmbeddedContact
