/-
Two systems of circles crossing in charts are a transverse smooth curve system.
-/
import Canon.Bridge.Proofs.Kuperberg.SurfaceSmoothing
import Canon.Bridge.Proofs.Surface.OfType
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.AxisChart
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SmoothOrientation
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.Basin
import Canon.Other.Proofs.Lemmas.Manifold.LevelEmbedding
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local

/-!
# Smoothing the circles of a Heegaard diagram

Two families of disjoint topological circles on a closed surface, which cross as the axes of
topological charts, are smooth and transverse for a smooth structure and an orientation of the
surface.

Route: there are finitely many crossings; the smoothing of curves crossing in charts is applied
to the two families, and a reflection makes the smooth charts at the crossings positive.

## Main results

* `Bridge.exists_smooth_curveSystem`.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Bridge

open Canon.Floer.Heegaard

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A map to the plane, smooth near a point and regular there, agrees in its two axes near the
point with a positive chart. -/
theorem exists_isPositiveChart_axes {S : Type*} [TopologicalSpace S] [ChartedSpace E2 S]
    [IsManifold (𝓡 2) ∞ S] (o : Canon.ManifoldOrientation (𝓡 2) S) {f : S → E2} {p : S}
    (hf : ∀ᶠ y in 𝓝 p, ContMDiffAt (𝓡 2) (𝓡 2) ∞ f y)
    (hb : Bijective (mfderiv (𝓡 2) (𝓡 2) f p)) :
    ∃ c, IsPositiveChart o c ∧ p ∈ c.source ∧
      ∀ z ∈ c.source, ∀ l, c z l = 0 ↔ f z l = 0 := by
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 hf
  obtain ⟨Φ, hpΦ, hfΦ⟩ := Canon.isLocalDiffeomorphAt_of_bijective_mfderiv hUo
    (fun y hy => (hU y hy).contMDiffWithinAt) hpU hb
  have key : ∀ R : E2 ≃L[ℝ] E2, (∀ v l, R v l = 0 ↔ v l = 0) →
      Canon.PreservesOrientationAt o (Canon.standardOrientation 2) (R ∘ Φ) p →
      ∃ c, IsPositiveChart o c ∧ p ∈ c.source ∧
        ∀ z ∈ c.source, ∀ l, c z l = 0 ↔ f z l = 0 := by
    intro R hR h
    have hsm : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (R ∘ Φ) Φ.source :=
      R.contDiff.contMDiff.comp_contMDiffOn Φ.contMDiffOn_toFun
    have hat := hsm.contMDiffAt (Φ.open_source.mem_nhds hpΦ)
    obtain ⟨V, hV, hVo, hpV⟩ :=
      eventually_nhds_iff.1 (h.eventually (hat.of_le (by simp)))
    refine ⟨(Φ.toOpenPartialHomeomorph.transHomeomorph R.toHomeomorph).restrOpen V hVo,
      ⟨?_, fun z hz => ?_⟩, ⟨hpΦ, hpV⟩, fun z hz l => ?_⟩
    · refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
        (hsm.mono inter_subset_left) ?_
      exact Φ.contMDiffOn_invFun.comp R.symm.contDiff.contMDiff.contMDiffOn fun z hz => hz.1
    · exact hV z hz.2
    · show R (Φ z) l = 0 ↔ _
      rw [hR, hfΦ hz.1]
  have hdb : Bijective (Canon.differential (𝓡 2) (𝓡 2) Φ p) :=
    Canon.bijective_differential (n := ∞) ⟨Φ, hpΦ, fun _ _ => rfl⟩ (by simp)
  have hd : MDifferentiableAt (𝓡 2) (𝓡 2) Φ p := Φ.mdifferentiableAt (by simp) hpΦ
  rcases Canon.preservesOrientationAt_or_neg (o := o) (o' := Canon.standardOrientation 2) hdb
    with h | h
  · exact key (.refl ℝ E2) (fun v l => Iff.rfl) h
  let R : E2 ≃L[ℝ] E2 := Canon.reverseAxis 1
  refine key R (fun v l => ?_) ?_
  · rw [Canon.reverseAxis_apply]
    split_ifs <;> simp
  have hdR : Canon.differential (𝓡 2) (𝓡 2) R (Φ p) = (R : E2 →L[ℝ] E2) := by
    show mfderiv (𝓡 2) (𝓡 2) R (Φ p) = _
    rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
  have hRd : MDifferentiableAt (𝓡 2) (𝓡 2) R (Φ p) := R.differentiableAt.mdifferentiableAt
  have hbc : Bijective (Canon.differential (𝓡 2) (𝓡 2) (R ∘ Φ) p) := by
    rw [Canon.differential_comp hRd hd, hdR]
    exact R.bijective.comp hdb
  refine (Canon.preservesOrientationAt_or_neg hbc).resolve_right fun hn => ?_
  have h2 : Canon.PreservesOrientation (Canon.differential (𝓡 2) (𝓡 2) R (Φ p)).toLinearMap
      (Canon.euclideanOrientation 2) (Canon.euclideanOrientation 2) :=
    Canon.preservesOrientationAt_neg_neg_iff.1 (h.of_comp_right hn hRd hd)
  rw [hdR, Canon.preservesOrientation_self_iff_det_pos, Canon.det_reverseAxis] at h2
  linarith

/-- A function on the line without zeros right after zero has a sign there. -/
theorem exists_eventually_sign {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hf : ContinuousOn f (Ioo 0 δ))
    (h0 : ∀ u ∈ Ioo 0 δ, f u ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < σ * f u := by
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
  by_cases h : ∃ u ∈ Ioo 0 δ, 0 < f u
  · obtain ⟨a, ha, hfa⟩ := h
    refine ⟨1, .inl rfl, hev.mono fun u hu => ?_⟩
    rw [one_mul]
    by_contra! hfu
    obtain ⟨x, hx, hx0⟩ := isPreconnected_Ioo.intermediate_value hu ha hf ⟨hfu, hfa.le⟩
    exact h0 x hx hx0
  · push Not at h
    refine ⟨-1, .inr rfl, hev.mono fun u hu => ?_⟩
    rw [neg_one_mul, neg_pos]
    exact (h u hu).lt_of_ne (h0 u hu)

/-- The parametrisation of a circle with period one. -/
private def turn (u : ℝ) : Circle := Circle.exp (2 * π * u)

private theorem continuous_turn : Continuous turn :=
  Circle.exp.continuous.comp (continuous_const.mul continuous_id)

private theorem turn_add_one (u : ℝ) : turn (u + 1) = turn u := by
  simp [turn, mul_add, Circle.exp_add]

private theorem turn_eq_turn {u v : ℝ} (h : turn u = turn v) : ∃ m : ℤ, v = u + m := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  exact ⟨-m, by push_cast; nlinarith [Real.pi_pos]⟩

private theorem range_comp_turn {X : Type*} (a : Circle → X) :
    range (fun u => a (turn u)) = range a :=
  Surjective.range_comp (fun z => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    exact ⟨s / (2 * π), congrArg Circle.exp (mul_div_cancel₀ _ (by positivity))⟩) a

private theorem turn_add_ne {t u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : turn (t + u) ≠ turn t :=
  fun h => by
    obtain ⟨m, hm⟩ := turn_eq_turn h
    have h1 : (m : ℝ) = -u := by linarith
    have h2 : m < 0 := by exact_mod_cast show (m : ℝ) < 0 by linarith [hu.1]
    have h3 : (m : ℝ) ≤ -1 := by exact_mod_cast show m ≤ -1 by omega
    linarith [hu.2]

/-- Two families of disjoint circles on a closed surface, crossing as the axes of topological
charts, are smooth and transverse for a smooth structure and orientation of the surface. -/
theorem exists_smooth_curveSystem {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {g n k : ℕ} (hX : Canon.IsSurfaceOfType g 0 X) (a b : Fin n → Circle → X) (w : Fin k → X)
    (ha : ∀ i, IsEmbedding (a i)) (hb : ∀ i, IsEmbedding (b i))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hbd : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (hcross : ∀ p ∈ (⋃ i, range (a i)) ∩ ⋃ i, range (b i),
      ∃ c : OpenPartialHomeomorph X ℂ, p ∈ c.source ∧ c p = 0 ∧
        ∀ z ∈ c.source, (z ∈ ⋃ i, range (a i) ↔ (c z).im = 0) ∧
          (z ∈ ⋃ i, range (b i) ↔ (c z).re = 0)) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X) (_ : IsManifold (𝓡 2) ∞ X)
      (o : Canon.ManifoldOrientation (𝓡 2) X),
      (∀ i, ∃ f : Circle → X,
        Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = range (a i)) ∧
      (∀ i, ∃ f : Circle → X,
        Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = range (b i)) ∧
      CurveSystem.IsTransverse
        (⟨fun i => range (a i), fun i => range (b i), w⟩ : CurveSystem X n k) o := by
  classical
  have hplane : Canon.HasPlaneCharts X := by
    refine Canon.hasPlaneCharts_of_manifoldInterior_eq_univ (compl_empty_iff.1 ?_)
    have := hX.boundaryComponents.some.isEmpty
    exact eq_empty_of_forall_notMem fun x hx => isEmptyElim (ConnectedComponents.mk
      (⟨x, hx⟩ : Canon.manifoldBoundary 2 X))
  let P : Set X := (⋃ i, range (a i)) ∩ ⋃ i, range (b i)
  let K : Fin n ⊕ Fin n → Circle → X := Sum.elim a b
  have hK : ∀ l, IsEmbedding (K l) := fun l => by
    cases l with
    | inl i => exact ha i
    | inr i => exact hb i
  have hKcl : ∀ l, IsClosed (range (K l)) := fun l =>
    (isCompact_range (hK l).continuous).isClosed
  have hPc : IsCompact P :=
    ((isClosed_iUnion_of_finite fun i => hKcl (.inl i)).inter
      (isClosed_iUnion_of_finite fun i => hKcl (.inr i))).isCompact
  choose c₀ hc₀p hc₀0 hc₀ using fun p : P => hcross p p.2
  -- the crossings are isolated, hence finite
  have : Finite P := by
    have hiso : ∀ p : P, (c₀ p).source ∩ P ⊆ {(p : X)} := fun p z hz => by
      refine (c₀ p).injOn hz.1 (hc₀p p) ?_
      rw [hc₀0 p]
      exact Complex.ext (((hc₀ p z hz.1).2).1 hz.2.2) (((hc₀ p z hz.1).1).1 hz.2.1)
    obtain ⟨t, hcov⟩ := hPc.elim_finite_subcover (fun p : P => (c₀ p).source)
      (fun p => (c₀ p).open_source) fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, hc₀p ⟨p, hp⟩⟩
    refine ((t.finite_toSet.image Subtype.val).subset fun z hz => ?_).to_subtype
    obtain ⟨p, hpt, hzp⟩ := mem_iUnion₂.1 (hcov hz)
    exact ⟨p, hpt, (hiso p ⟨hzp, hz⟩).symm⟩
  let γ : Fin n ⊕ Fin n → ℝ → X := fun l u => K l (turn u)
  have hγr : ∀ l, range (γ l) = range (K l) := fun l => range_comp_turn (K l)
  have hγc : ∀ l, Continuous (γ l) := fun l => (hK l).continuous.comp continuous_turn
  -- a chart at a crossing, seeing one circle of each family, run rightwards along the first
  have hdata : ∀ p : P, ∃ (i j : Fin n) (s t η : ℝ) (c : OpenPartialHomeomorph X ℂ),
      γ (.inl i) s = p ∧ γ (.inr j) t = p ∧ (η = 1 ∨ η = -1) ∧ (p : X) ∈ c.source ∧ c p = 0 ∧
      (∀ z ∈ c.source, ((c z).im = 0 ↔ z ∈ range (γ (.inl i))) ∧
        ((c z).re = 0 ↔ z ∈ range (γ (.inr j))) ∧
        (z ∈ ⋃ i, range (a i) ↔ (c z).im = 0) ∧ (z ∈ ⋃ i, range (b i) ↔ (c z).re = 0)) ∧
      (∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < (c (γ (.inl i) (s + u))).re) ∧
      ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < η * (c (γ (.inr j) (t + u))).im := by
    intro q
    obtain ⟨p, hp⟩ := q
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp.1
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp.2
    obtain ⟨s, hs⟩ := (hγr (.inl i)).symm ▸ hi
    obtain ⟨t, ht⟩ := (hγr (.inr j)).symm ▸ hj
    let U : Set X := (⋃ l ∈ {l | l ≠ .inl i ∧ l ≠ .inr j}, range (K l))ᶜ
    have hU : IsOpen U := (Finite.isClosed_biUnion (toFinite _) fun l _ => hKcl l).isOpen_compl
    have hpU : p ∈ U := by
      simp only [U, mem_compl_iff, mem_iUnion, not_exists]
      rintro (l | l) hl hmem
      · exact disjoint_left.1 (had fun e => hl.1 (congrArg Sum.inl e)) hmem hi
      · exact disjoint_left.1 (hbd fun e => hl.2 (congrArg Sum.inr e)) hmem hj
    let e := (c₀ ⟨p, hp⟩).restrOpen U hU
    have hA : ∀ z ∈ U, z ∈ (⋃ i, range (a i)) ↔ z ∈ range (γ (.inl i)) := fun z hz => by
      rw [hγr]
      refine ⟨fun hmem => ?_, fun hmem => mem_iUnion.2 ⟨i, hmem⟩⟩
      obtain ⟨l, hl⟩ := mem_iUnion.1 hmem
      by_contra hne
      exact hz (mem_biUnion (x := .inl l)
        ⟨fun e => hne (Sum.inl.inj e ▸ hl), by simp⟩ hl)
    have hB : ∀ z ∈ U, z ∈ (⋃ i, range (b i)) ↔ z ∈ range (γ (.inr j)) := fun z hz => by
      rw [hγr]
      refine ⟨fun hmem => ?_, fun hmem => mem_iUnion.2 ⟨j, hmem⟩⟩
      obtain ⟨l, hl⟩ := mem_iUnion.1 hmem
      by_contra hne
      exact hz (mem_biUnion (x := .inr l)
        ⟨by simp, fun e => hne (Sum.inr.inj e ▸ hl)⟩ hl)
    -- a sign along a branch
    have hside : ∀ (l : Fin n ⊕ Fin n) (r : ℝ) (φ : ℂ →L[ℝ] ℝ), γ l r = p →
        (∀ z ∈ e.source, z ∈ range (γ l) → φ (e z) = 0 → e z = 0) →
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < σ * φ (e (γ l (r + u))) := by
      intro l r φ hr hφ
      have hpe : p ∈ e.source := ⟨hc₀p ⟨p, hp⟩, hpU⟩
      have htend : Tendsto (fun u => γ l (r + u)) (𝓝 0) (𝓝 p) :=
        ((hγc l).comp (continuous_const_add r)).tendsto' 0 p (by simp [hr])
      obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1
        (htend.eventually (e.open_source.mem_nhds hpe))
      have hin : ∀ u ∈ Ioo 0 (min δ 1), γ l (r + u) ∈ e.source := fun u hu => hδs (by
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hu.1]
        exact hu.2.trans_le (min_le_left _ _))
      refine exists_eventually_sign (lt_min hδ one_pos) ?_ fun u hu h0 => ?_
      · exact φ.continuous.comp_continuousOn (e.continuousOn.comp
          ((hγc l).comp (continuous_const_add r)).continuousOn hin)
      · refine turn_add_ne (t := r) ⟨hu.1, hu.2.trans_le (min_le_right _ _)⟩
          ((hK l).injective (Eq.trans ?_ hr.symm))
        refine e.injOn (hin u hu) hpe ((hφ _ (hin u hu) (mem_range_self _) h0).trans ?_)
        exact (hc₀0 ⟨p, hp⟩).symm
    obtain ⟨σ, hσ, hσe⟩ := hside (.inl i) s Complex.reCLM hs fun z hz hmem h0 =>
      Complex.ext h0 (((hc₀ ⟨p, hp⟩ z hz.1).1).1 ((hA z hz.2).2 hmem))
    obtain ⟨η, hη, hηe⟩ := hside (.inr j) t Complex.imCLM ht fun z hz hmem h0 =>
      Complex.ext (((hc₀ ⟨p, hp⟩ z hz.1).2).1 ((hB z hz.2).2 hmem)) h0
    have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> simp [h]
    let L := Canon.AxisCrossings.planeScale σ 1 hσ0 one_ne_zero
    let c := e.transHomeomorph L.toHomeomorph
    have hre : ∀ z, (c z).re = σ * (e z).re := fun z => rfl
    have him : ∀ z, (c z).im = (e z).im := fun z => one_mul _
    refine ⟨i, j, s, t, η, c, hs, ht, hη, ⟨hc₀p ⟨p, hp⟩, hpU⟩, ?_, fun z hz => ?_, ?_, ?_⟩
    · show L (c₀ ⟨p, hp⟩ p) = 0
      rw [hc₀0 ⟨p, hp⟩, map_zero]
    · obtain ⟨h1, h2⟩ := hc₀ ⟨p, hp⟩ z hz.1
      have h2' : z ∈ (⋃ i, range (b i)) ↔ (c z).re = 0 := by
        rw [hre, mul_eq_zero, or_iff_right hσ0]; exact h2
      exact ⟨by rw [him, ← hA z hz.2]; exact h1.symm, by rw [← hB z hz.2, h2'],
        by rw [him]; exact h1, h2'⟩
    · exact hσe.mono fun u hu => by rw [hre]; exact hu
    · exact hηe.mono fun u hu => by rw [him]; exact hu
  choose i j s t η c hs ht hη hcp hc0 hcax hcre hcim using hdata
  let D : Canon.AxisCrossings X (Fin n ⊕ Fin n) P :=
    { curve := γ
      continuous_curve := hγc
      periodic_curve := fun l u => congrArg (K l) (turn_add_one u)
      curve_injective_mod := fun l u v h => turn_eq_turn ((hK l).injective h)
      fst := fun p => .inl (i p)
      snd := fun p => .inr (j p)
      fstTime := s
      sndTime := t
      sign := η
      sign_eq := hη
      fst_ne_snd := fun p => by simp
      chart := c
      mem_source := fun p => by rw [hs]; exact hcp p
      map_point := fun p => by rw [hs]; exact hc0 p
      eq_point := fun p => (ht p).trans (hs p).symm
      im_eq_zero_iff := fun p z hz => (hcax p z hz).1
      re_eq_zero_iff := fun p z hz => (hcax p z hz).2.1
      eventually_re_pos := hcre
      eventually_im_pos := hcim
      point_injective := fun p q h => Subtype.ext ((hs p).symm.trans (h.trans (hs q)))
      exists_crossing := fun l l' hne u v h => by
        rcases l with l | l <;> rcases l' with l' | l'
        · exact absurd h (Set.disjoint_iff_forall_ne.1 (had fun e => hne (congrArg Sum.inl e))
            (mem_range_self _) (mem_range_self _))
        · have hp : γ (.inl l) u ∈ P :=
            ⟨mem_iUnion.2 ⟨l, mem_range_self _⟩, mem_iUnion.2 ⟨l', h ▸ mem_range_self _⟩⟩
          refine ⟨⟨_, hp⟩, hs ⟨_, hp⟩, .inl ⟨congrArg Sum.inl (by_contra fun e => ?_),
            congrArg Sum.inr (by_contra fun e => ?_)⟩⟩
          · exact Set.disjoint_iff_forall_ne.1 (had e) (mem_range_self _) (mem_range_self _)
              (hs ⟨_, hp⟩)
          · exact Set.disjoint_iff_forall_ne.1 (hbd e) (mem_range_self _) (mem_range_self _)
              ((ht ⟨_, hp⟩).trans h)
        · have hp : γ (.inr l) u ∈ P :=
            ⟨mem_iUnion.2 ⟨l', h ▸ mem_range_self _⟩, mem_iUnion.2 ⟨l, mem_range_self _⟩⟩
          refine ⟨⟨_, hp⟩, hs ⟨_, hp⟩, .inr ⟨congrArg Sum.inl (by_contra fun e => ?_),
            congrArg Sum.inr (by_contra fun e => ?_)⟩⟩
          · exact Set.disjoint_iff_forall_ne.1 (had e) (mem_range_self _) (mem_range_self _)
              ((hs ⟨_, hp⟩).trans h)
          · exact Set.disjoint_iff_forall_ne.1 (hbd e) (mem_range_self _) (mem_range_self _)
              (ht ⟨_, hp⟩)
        · exact absurd h (Set.disjoint_iff_forall_ne.1 (hbd fun e => hne (congrArg Sum.inr e))
            (mem_range_self _) (mem_range_self _)) }
  obtain ⟨cs, hman, δ, hrange, hloc⟩ := D.exists_smoothing hplane
  obtain ⟨o⟩ := hX.orientable.isSmoothlyOrientable (n := 2) (M := X)
  have hcircle : ∀ l, ∃ f : Circle → X,
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = range (K l) := fun l => by
    obtain ⟨f, hf, hfd⟩ := (δ l).exists_isSmoothEmbedding_circle o
    refine ⟨f, hf, ?_⟩
    rw [← range_comp_turn f, ← hγr l, show (fun u => f (turn u)) = (δ l).toFun from funext hfd]
    exact hrange l
  refine ⟨cs, hman, o, fun i => hcircle (.inl i), fun i => hcircle (.inr i), fun p hp => ?_⟩
  obtain ⟨-, -, hsm, hbij, -, -⟩ := hloc ⟨p, hp⟩
  rw [show D.curve (D.fst ⟨p, hp⟩) (D.fstTime ⟨p, hp⟩) = p from hs ⟨p, hp⟩] at hsm hbij
  let r : ℂ ≃L[ℝ] E2 := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  obtain ⟨d, hd, hpd, hax⟩ := exists_isPositiveChart_axes o (f := r ∘ c ⟨p, hp⟩) (p := p)
    (hsm.mono fun y hy => r.contDiff.contMDiff.contMDiffAt.comp y hy) (by
      rw [mfderiv_comp p r.differentiableAt.mdifferentiableAt
        (hsm.self_of_nhds.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, r.fderiv]
      exact r.bijective.comp hbij)
  have hev : ∀ᶠ z in 𝓝 p, z ∈ d.source ∧ z ∈ (c ⟨p, hp⟩).source :=
    (d.open_source.eventually_mem hpd).and ((c ⟨p, hp⟩).open_source.eventually_mem (hcp ⟨p, hp⟩))
  have hr : ∀ z : ℂ, r z 0 = z.re ∧ r z 1 = z.im := fun z => by constructor <;> simp [r]
  refine CurveSystem.nonempty_crossingChart hd hpd ?_ (hev.mono fun z hz => ?_)
    (hev.mono fun z hz => ?_)
  · ext l
    refine (hax p hpd l).2 ?_
    show r (c ⟨p, hp⟩ p) l = 0
    rw [hc0 ⟨p, hp⟩, map_zero]
    rfl
  · exact (hcax _ z hz.2).2.2.1.trans ((hr _).2 ▸ (hax z hz.1 1).symm)
  · exact (hcax _ z hz.2).2.2.2.trans ((hr _).1 ▸ (hax z hz.1 0).symm)

end Bridge
