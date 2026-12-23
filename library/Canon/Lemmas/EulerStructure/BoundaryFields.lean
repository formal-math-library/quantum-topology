/-
Fields along the circles of tori in the boundary.
-/
import Canon.Lemmas.EulerStructure.TorusTransition
import Canon.Lemmas.Manifold.TangentExtension
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Fields along the circles of boundary tori

Let `P` be a property of maps `c : ℝ × ℝ → M` which implies that `c` parametrises a torus, open
in the boundary of `M`, by a `C¹` immersion with the fibres `p + ℤ × ℤ`, and let every boundary
point lie on such a torus.  A field `w` is along the circles of `P` when near every boundary
point it is the coordinate field `dc (1, 0)` of one of these parametrisations.

* `SmoothEulerStructure.exists_circleField`: such a field exists, continuous on the whole of `M`.
* `SmoothEulerStructure.continuousOn_circleField`: such a field is continuous on the boundary.
* `SmoothEulerStructure.exists_circleField_homotopy`: two such fields are joined by a continuous
  family of fields on `M` which, on the boundary, stay transverse to every outward vector.
-/

open scoped Manifold Topology
open Set Filter

noncomputable section

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {P : (ℝ × ℝ → M) → Prop}

omit [IsManifold I 1 M] in
/-- Two tori, each open in the boundary, with a common point coincide. -/
theorem range_eq_of_mem_range [T2Space M]
    (hP : ∀ c, P c → ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 c ∧
      (∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I c p)) ∧
      (∀ p q, c p = c q ↔ ∃ k : ℤ × ℤ, q = p + ((k.1 : ℝ), (k.2 : ℝ))) ∧
      (∀ p, c p ∈ I.boundary M) ∧ ∀ p, range c ∈ 𝓝[I.boundary M] c p)
    {c c' : ℝ × ℝ → M} (hc : P c) (hc' : P c') {x : M} (hx : x ∈ range c) (hx' : x ∈ range c') :
    range c = range c' := by
  suffices key : ∀ {a b : ℝ × ℝ → M}, P a → P b → x ∈ range a → x ∈ range b →
      range b ⊆ range a from (key hc' hc hx' hx).antisymm (key hc hc' hx hx')
  rintro a b ha hb hxa ⟨p₀, hp₀⟩
  obtain ⟨ha1, -, ha3, -, ha5⟩ := hP a ha
  obtain ⟨hb1, -, -, hb4, -⟩ := hP b hb
  obtain ⟨h, hh⟩ := exists_homeomorph_range ha1.continuous ha3
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hcomp : IsCompact (range a) := by
    have h1 : range a = range fun t => (h t : M) := by
      rw [show (fun t => (h t : M)) = Subtype.val ∘ h from rfl, range_comp, h.range_coe,
        image_univ, Subtype.range_coe]
    exact h1 ▸ isCompact_range (continuous_subtype_val.comp h.continuous)
  have hopen : IsOpen (b ⁻¹' range a) := by
    refine isOpen_iff_mem_nhds.2 fun q hq => ?_
    obtain ⟨r, hr⟩ := hq
    have h1 : Tendsto b (𝓝 q) (𝓝[I.boundary M] b q) :=
      tendsto_nhdsWithin_iff.2 ⟨hb1.continuous.continuousAt, Eventually.of_forall hb4⟩
    exact h1 (hr ▸ ha5 r)
  have huniv : b ⁻¹' range a = univ :=
    IsClopen.eq_univ ⟨hcomp.isClosed.preimage hb1.continuous, hopen⟩ ⟨p₀, show b p₀ ∈ range a from
        hp₀.symm ▸ hxa⟩
  rintro _ ⟨q, rfl⟩
  exact (huniv.symm ▸ mem_univ q : q ∈ b ⁻¹' range a)

/-- A field which is, near every boundary point, the coordinate field of a torus of the boundary
is continuous on the boundary. -/
theorem continuousOn_circleField [T2Space M] [FiniteDimensional ℝ E]
    (hP : ∀ c, P c → ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 c ∧
      (∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I c p)) ∧
      (∀ p q, c p = c q ↔ ∃ k : ℤ × ℤ, q = p + ((k.1 : ℝ), (k.2 : ℝ))) ∧
      (∀ p, c p ∈ I.boundary M) ∧ ∀ p, range c ∈ 𝓝[I.boundary M] c p)
    {w : ∀ x : M, TangentSpace I x}
    (hw : ∀ x ∈ I.boundary M, ∃ c, P c ∧ x ∈ range c ∧
      ∀ p, w (c p) = mfderiv 𝓘(ℝ, ℝ × ℝ) I c p (1, 0)) :
    ContinuousOn (fun x => (⟨x, w x⟩ : TangentBundle I M)) (I.boundary M) := by
  intro x hx
  obtain ⟨c, hc, hxc, hwc⟩ := hw x hx
  obtain ⟨h1, h2, h3, -, h5⟩ := hP c hc
  obtain ⟨V, hV, -, hV0, -⟩ := exists_homotopy_torus_coordinateFields h1 h2 h3 h1 h2 h3 rfl
  have heq : ∀ y ∈ range c, w y = V 0 y := by
    rintro _ ⟨p, rfl⟩
    rw [hwc, hV0]
  have hcont : ContinuousWithinAt (fun y => (⟨y, w y⟩ : TangentBundle I M)) (range c) x := by
    refine ((hV (0, x) ⟨mem_univ _, hxc⟩).comp
      (continuous_const.prodMk continuous_id).continuousWithinAt
      (fun y hy => ⟨mem_univ _, hy⟩)).congr (fun y hy => ?_) ?_
    · simp [heq y hy]
    · simp [heq x hxc]
  obtain ⟨p, rfl⟩ := hxc
  exact hcont.mono_of_mem_nhdsWithin (h5 p)

/-- There is a continuous field on `M` which is, near every boundary point, the coordinate field
of a torus of the boundary. -/
theorem exists_circleField [TopologicalSpace.MetrizableSpace M] [FiniteDimensional ℝ E]
    (hP : ∀ c, P c → ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 c ∧
      (∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I c p)) ∧
      (∀ p q, c p = c q ↔ ∃ k : ℤ × ℤ, q = p + ((k.1 : ℝ), (k.2 : ℝ))) ∧
      (∀ p, c p ∈ I.boundary M) ∧ ∀ p, range c ∈ 𝓝[I.boundary M] c p)
    (hT : ∀ x ∈ I.boundary M, ∃ c, P c ∧ x ∈ range c) :
    ∃ w : ∀ x : M, TangentSpace I x, Continuous (fun x => (⟨x, w x⟩ : TangentBundle I M)) ∧
      ∀ x ∈ I.boundary M, ∃ c, P c ∧ x ∈ range c ∧
        ∀ p, w (c p) = mfderiv 𝓘(ℝ, ℝ × ℝ) I c p (1, 0) := by
  classical
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  -- one parametrisation for each torus, chosen as a function of the torus
  choose c₀ hc₀ hxc₀ using hT
  let R : ∀ x : M, x ∈ I.boundary M → Set M := fun x hx => range (c₀ x hx)
  rcases isEmpty_or_nonempty M with _ | _
  · exact ⟨fun x => (0 : E), continuous_of_discreteTopology, fun x => isEmptyElim x⟩
  let pick : Set M → (ℝ × ℝ → M) := fun S => Classical.epsilon fun c => P c ∧ range c = S
  have hpick : ∀ x hx, P (pick (R x hx)) ∧ range (pick (R x hx)) = R x hx := fun x hx => by
    have h : ∃ c, P c ∧ range c = R x hx := ⟨c₀ x hx, hc₀ x hx, rfl⟩
    exact Classical.epsilon_spec h
  have hval : ∀ x hx, ∀ y hy, y ∈ R x hx → R y hy = R x hx := fun x hx y hy h =>
    range_eq_of_mem_range hP (hc₀ y hy) (hc₀ x hx) (hxc₀ y hy) h
  let field : (ℝ × ℝ → M) → M → E := fun c y => Classical.epsilon fun v =>
    ∃ p, c p = y ∧ v = (mfderiv 𝓘(ℝ, ℝ × ℝ) I c p : ℝ × ℝ →L[ℝ] E) (1, 0)
  let w : ∀ x : M, TangentSpace I x := fun x =>
    if hx : x ∈ I.boundary M then field (pick (R x hx)) x else (0 : E)
  have hw : ∀ x ∈ I.boundary M, ∃ c, P c ∧ x ∈ range c ∧
      ∀ p, w (c p) = mfderiv 𝓘(ℝ, ℝ × ℝ) I c p (1, 0) := by
    intro x hx
    obtain ⟨hPc, hrc⟩ := hpick x hx
    obtain ⟨h1, -, h3, h4, -⟩ := hP _ hPc
    refine ⟨pick (R x hx), hPc, by rw [hrc]; exact hxc₀ x hx, fun p => ?_⟩
    set c := pick (R x hx) with hcdef
    have hR : pick (R (c p) (h4 p)) = c :=
      congrArg pick (hval x hx _ (h4 p) (hrc ▸ mem_range_self p))
    refine (dif_pos (h4 p)).trans ?_
    rw [hR]
    obtain ⟨q, hq, hv⟩ := Classical.epsilon_spec
      (p := fun v : E => ∃ q, c q = c p ∧ v = (mfderiv 𝓘(ℝ, ℝ × ℝ) I c q : ℝ × ℝ →L[ℝ] E) (1, 0))
      ⟨_, p, rfl, rfl⟩
    refine hv.trans ?_
    obtain ⟨k, rfl⟩ := (h3 q p).1 hq
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] E => L (1, 0))
      (mfderiv_add_eq_of_periodic h1 (fun z => ((h3 z _).2 ⟨k, rfl⟩).symm) q).symm
  obtain ⟨w', hw', hww'⟩ := Manifold.exists_continuous_tangent_extension (p := id) continuous_id
    (ModelWithCorners.isClosed_boundary (I := I) (n := 1) one_ne_zero) (σ := w)
    (continuousOn_circleField hP hw)
  refine ⟨w', hw', fun x hx => ?_⟩
  obtain ⟨c, hc, hxc, hwc⟩ := hw x hx
  exact ⟨c, hc, hxc, fun p => (hww' (c p) ((hP c hc).2.2.2.1 p)).trans (hwc p)⟩

/-- Two fields which are, near every boundary point, coordinate fields of tori of the boundary
are joined by a continuous family of fields on `M` which, at boundary points, have no nonzero
linear relation with an outward vector. -/
theorem exists_circleField_homotopy [TopologicalSpace.MetrizableSpace M] [FiniteDimensional ℝ E]
    (hP : ∀ c, P c → ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 c ∧
      (∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I c p)) ∧
      (∀ p q, c p = c q ↔ ∃ k : ℤ × ℤ, q = p + ((k.1 : ℝ), (k.2 : ℝ))) ∧
      (∀ p, c p ∈ I.boundary M) ∧ ∀ p, range c ∈ 𝓝[I.boundary M] c p)
    {w w' : ∀ x : M, TangentSpace I x}
    (hw : ∀ x ∈ I.boundary M, ∃ c, P c ∧ x ∈ range c ∧
      ∀ p, w (c p) = mfderiv 𝓘(ℝ, ℝ × ℝ) I c p (1, 0))
    (hw' : ∀ x ∈ I.boundary M, ∃ c, P c ∧ x ∈ range c ∧
      ∀ p, w' (c p) = mfderiv 𝓘(ℝ, ℝ × ℝ) I c p (1, 0)) :
    ∃ W : ℝ → ∀ x : M, TangentSpace I x,
      Continuous (fun z : ℝ × M => (⟨z.2, W z.1 z.2⟩ : TangentBundle I M)) ∧
      (∀ x ∈ I.boundary M, W 0 x = w x ∧ W 1 x = w' x) ∧
      ∀ t, ∀ x ∈ I.boundary M, ∀ Z : TangentSpace I x, IsOutward I x Z →
        ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → a • Z + b • W t x ≠ 0 := by
  classical
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  -- what is wanted on one torus
  let Q : Set M → (ℝ → ∀ x : M, TangentSpace I x) → Prop := fun S V =>
    ContinuousOn (fun z : ℝ × M => (⟨z.2, V z.1 z.2⟩ : TangentBundle I M)) (univ ×ˢ S) ∧
      ∀ x ∈ S, V 0 x = w x ∧ V 1 x = w' x ∧
        ∀ t, ∀ Z : TangentSpace I x, IsOutward I x Z →
          ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → a • Z + b • V t x ≠ 0
  choose c hc hxc hwc using hw
  choose c' hc' hxc' hwc' using hw'
  have hloc : ∀ x hx, ∃ V, Q (range (c x hx)) V := by
    intro x hx
    have hr : range (c x hx) = range (c' x hx) :=
      range_eq_of_mem_range hP (hc x hx) (hc' x hx) (hxc x hx) (hxc' x hx)
    obtain ⟨h1, h2, h3, -, -⟩ := hP _ (hc x hx)
    obtain ⟨h1', h2', h3', h4', -⟩ := hP _ (hc' x hx)
    obtain ⟨V, hV, hVt, hV0, hV1⟩ :=
      exists_homotopy_torus_coordinateFields h1 h2 h3 h1' h2' h3' hr
    refine ⟨V, hV, fun y hy => ?_⟩
    obtain ⟨p, hp⟩ := hy
    obtain ⟨q, hq⟩ : y ∈ range (c' x hx) := hr ▸ ⟨p, hp⟩
    refine ⟨?_, ?_, fun t Z hZ a b hab => ?_⟩
    · rw [← hp, hV0, hwc]
    · rw [← hq, hV1, hwc']
    · subst hq
      obtain ⟨v, hv, hVv⟩ := hVt t q
      rw [hVv]
      exact smul_outward_add_smul_mfderiv_ne_zero ((h1' q).mdifferentiableAt one_ne_zero) h4'
        (h2' q) hZ hv hab
  -- the choice of the family depends only on the torus
  have : Nonempty (ℝ → ∀ x : M, TangentSpace I x) := ⟨fun _ _ => (0 : E)⟩
  let W₀ : ℝ → ∀ x : M, TangentSpace I x := fun t x =>
    if hx : x ∈ I.boundary M then Classical.epsilon (Q (range (c x hx))) t x else (0 : E)
  have hW₀ : ∀ x hx, ∀ y ∈ range (c x hx), ∀ t,
      W₀ t y = Classical.epsilon (Q (range (c x hx))) t y := by
    intro x hx y hy t
    have hyb : y ∈ I.boundary M := by
      obtain ⟨p, rfl⟩ := hy
      exact (hP _ (hc x hx)).2.2.2.1 p
    refine (dif_pos hyb).trans ?_
    rw [range_eq_of_mem_range hP (hc y hyb) (hc x hx) (hxc y hyb) hy]
  have hcont : ContinuousOn (fun z : ℝ × M => (⟨z.2, W₀ z.1 z.2⟩ : TangentBundle I M))
      (univ ×ˢ I.boundary M) := by
    rintro ⟨t, x⟩ ⟨-, hx⟩
    have hmem : univ ×ˢ range (c x hx) ∈ 𝓝[univ ×ˢ I.boundary M] (t, x) := by
      obtain ⟨p, hp⟩ := hxc x hx
      have h5 := (hP _ (hc x hx)).2.2.2.2 p
      rw [hp] at h5
      rw [nhdsWithin_prod_eq]
      exact prod_mem_prod univ_mem h5
    refine (((Classical.epsilon_spec (hloc x hx)).1 (t, x) ⟨mem_univ _, hxc x hx⟩).congr
      (fun z hz => ?_) ?_).mono_of_mem_nhdsWithin hmem
    · simp [hW₀ x hx z.2 hz.2 z.1]
    · simp [hW₀ x hx x (hxc x hx) t]
  obtain ⟨W, hWc, hWe⟩ := Manifold.exists_continuous_tangent_extension
    (p := fun z : ℝ × M => z.2) continuous_snd
    (isClosed_univ.prod (ModelWithCorners.isClosed_boundary (I := I) (n := 1) one_ne_zero))
    (σ := fun z => W₀ z.1 z.2) hcont
  refine ⟨fun t x => W (t, x), hWc, fun x hx => ?_, fun t x hx Z hZ a b hab => ?_⟩
  · obtain ⟨h0, h1, -⟩ := (Classical.epsilon_spec (hloc x hx)).2 x (hxc x hx)
    exact ⟨(hWe (0, x) ⟨mem_univ _, hx⟩).trans ((hW₀ x hx x (hxc x hx) 0).trans h0),
      (hWe (1, x) ⟨mem_univ _, hx⟩).trans ((hW₀ x hx x (hxc x hx) 1).trans h1)⟩
  · show a • Z + b • W (t, x) ≠ 0
    rw [hWe (t, x) ⟨mem_univ _, hx⟩]
    show a • Z + b • W₀ t x ≠ 0
    rw [hW₀ x hx x (hxc x hx) t]
    exact ((Classical.epsilon_spec (hloc x hx)).2 x (hxc x hx)).2.2 t Z hZ a b hab

end SmoothEulerStructure
