/-
The small zeros of the equation on sections form a piece over the admissible structures.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.SectionMap
import Canon.Lemmas.BorderedFloer.Strips.Transversality.GluedContinuity
import Canon.Lemmas.BorderedFloer.Strips.Transversality.LocalPieces
import Canon.Lemmas.FloerAnalysis.TR.FredholmPieces

/-!
# Pieces of zeros on sections

For coefficients that depend continuously on the admissible structure, the zeros of the equation on
parameters and sections near one of them, at which the derivative has finite-dimensional kernel and
closed range and is completed by finitely many directions, form a piece with the three inputs of
genericity.  Regularity is surjectivity of the derivative.

## Main results

* `BorderedFloer.Strips.regularSpace_structuresSplitOver`: the structures form a regular space.
* `BorderedFloer.Strips.exists_sectionPiece`: the piece.
-/

open scoped ENNReal ContDiff Topology Manifold
open MeasureTheory Set Filter Metric FloerAnalysis HeegaardFloer Function

noncomputable section

namespace BorderedFloer.Strips

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}

/-- The admissible structures form a regular space. -/
theorem regularSpace_structuresSplitOver : RegularSpace (H.structuresSplitOver V) := by
  obtain ⟨t, r, hr, hcov⟩ := PathSpace.exists_finite_cover (E := ℂ) (X := H.Surface)
  have := ((PathSpace.isInducing_coeffDeriv (E := ℂ) (A := structureValues H V) (t := (t : Set _))
    hr hcov).comp (Topology.IsEmbedding.inclusion fun J hJ =>
      (mem_structuresSplitOver_iff.1 hJ).1).toIsInducing).regularSpace
  exact this

/-- A piece of zeros about any centre, from the piece about the origin. -/
theorem exists_centredPiece {𝒥 W L Y : Type*} [TopologicalSpace 𝒥] [RegularSpace 𝒥]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
    {F : 𝒥 → W → L} {D : 𝒥 → W → W →L[ℝ] L} {J₀ : 𝒥} {N₀ : Set 𝒥} (hN₀ : IsOpen N₀)
    (hJ₀ : J₀ ∈ N₀) {w₀ : W} {O : Set W}
    (hd : ∀ J ∈ N₀, ∀ w ∈ O, HasFDerivAt (F J) (D J w) w)
    (hball : ∃ r₀ > (0 : ℝ), ball w₀ r₀ ⊆ O ∧
      (∀ J ∈ N₀, ∀ ε > (0 : ℝ), ∀ᶠ J' in 𝓝 J, ∀ w ∈ ball w₀ r₀, ‖F J' w - F J w‖ ≤ ε) ∧
      ∀ J ∈ N₀, ∀ w ∈ ball w₀ r₀, ContinuousAt (fun q : 𝒥 × W => D q.1 q.2) (J, w))
    [FiniteDimensional ℝ (D J₀ w₀).ker] (hrange : IsClosed (range (D J₀ w₀)))
    (family : 𝒥 → ∀ {m : ℕ}, (Fin m → Y) → EuclideanSpace ℝ (Fin m) → 𝒥)
    (hzero : ∀ J {m : ℕ} (y : Fin m → Y), family J y 0 = J)
    (hcont : ∀ J {m : ℕ} (y : Fin m → Y), ContinuousAt (family J y) 0)
    {B : Y → 𝒥 → W → L}
    (hBc : ∀ a, ∀ J ∈ N₀, ∀ w ∈ O,
      ContinuousAt (fun q : 𝒥 × W => B a q.1 q.2) (J, w))
    (hsmooth : ∀ J ∈ N₀, ∀ {m : ℕ} (y : Fin m → Y), ∀ w ∈ O,
      ∃ U : Set (EuclideanSpace ℝ (Fin m) × W), IsOpen U ∧ ((0 : EuclideanSpace ℝ (Fin m)), w) ∈ U ∧
        ContDiffOn ℝ ∞ (fun z => F (family J y z.1) z.2) U ∧
        ∀ (a : EuclideanSpace ℝ (Fin m)) (ξ : W),
          fderiv ℝ (fun z : EuclideanSpace ℝ (Fin m) × W => F (family J y z.1) z.2) (0, w) (a, ξ) =
            D J w ξ + ∑ i, a i • B (y i) J w)
    {m₀ : ℕ} (y₀ : Fin m₀ → Y)
    (hsurj : ∀ l, ∃ (a : Fin m₀ → ℝ) (ξ : W), D J₀ w₀ ξ + ∑ i, a i • B (y₀ i) J₀ w₀ = l) :
    ∃ N ∈ 𝓝 J₀, N ⊆ N₀ ∧ ∃ δ > 0, closedBall w₀ δ ⊆ O ∧ ∀ piece : 𝒥 → Set W,
      (piece = fun J => {w | J ∈ N ∧ w ∈ closedBall w₀ δ ∧ F J w = 0}) →
      (∀ J, IsCompact (piece J)) ∧ TR.IsSeqCompactFamily piece ∧
        TR.IsRegularityOpen piece (fun J w => Surjective (D J w)) ∧
        ∀ J, ∀ w ∈ piece J, ∃ Ys : Finset Y, ∃ N' ∈ 𝓝 w, ∀ {m : ℕ} (y : Fin m → Y),
          (↑Ys ⊆ range y) → ∀ w' ∈ piece J ∩ N',
            TR.IsNullSingularAt piece (fun J w => Surjective (D J w)) (family J y) w' := by
  obtain ⟨r₀, hr₀, hsubO, hFc, hDc⟩ := hball
  have hm : ∀ η ∈ ball (0 : W) r₀, w₀ + η ∈ ball w₀ r₀ := fun η hη => by
    simpa [mem_ball, dist_eq_norm] using hη
  have hτ : ∀ (J : 𝒥) (η : W),
      ContinuousAt (fun q : 𝒥 × W => (q.1, w₀ + q.2)) (J, η) := fun J η =>
    continuousAt_fst.prodMk (continuousAt_const.add continuousAt_snd)
  have : FiniteDimensional ℝ ((fun J η => D J (w₀ + η)) J₀ 0).ker := by
    show FiniteDimensional ℝ (D J₀ (w₀ + 0)).ker
    rw [add_zero]
    infer_instance
  obtain ⟨N, hN, δ, hδ, hδr, hpiece⟩ := TR.exists_fredholmPiece
    (F := fun J η => F J (w₀ + η)) (D := fun J η => D J (w₀ + η)) hN₀ hJ₀ hr₀
    (fun J hJ η hη => by
      have h := (hd J hJ _ (hsubO (hm η hη))).comp η ((hasFDerivAt_id η).const_add w₀)
      simpa [Function.comp_def] using h)
    (fun J hJ η hη => ContinuousAt.comp (g := fun q : 𝒥 × W => D q.1 q.2)
      (f := fun q : 𝒥 × W => (q.1, w₀ + q.2)) (x := (J, η)) (hDc J hJ _ (hm η hη))
      (hτ J η))
    (fun J hJ ε hε => (hFc J hJ ε hε).mono fun J' hJ' η hη => hJ' _ (hm η hη))
    (by simpa using hrange) family hzero hcont (B := fun a J η => B a J (w₀ + η))
    (fun a J hJ η hη => ContinuousAt.comp (g := fun q : 𝒥 × W => B a q.1 q.2)
      (f := fun q : 𝒥 × W => (q.1, w₀ + q.2)) (x := (J, η))
        (hBc a J hJ _ (hsubO (hm η hη))) (hτ J η))
    (fun J hJ {m} y η hη => by
      obtain ⟨O', hO, hO0, hsm, hder⟩ := hsmooth J hJ y _ (hsubO (hm η hη))
      refine ⟨(fun z => ((0 : EuclideanSpace ℝ (Fin m)), w₀) + z) ⁻¹' O',
        hO.preimage (continuous_const.add continuous_id), by simpa using hO0,
        (hsm.comp (contDiff_const.add contDiff_id).contDiffOn fun z hz => hz).congr
          fun z _ => by simp, fun c ξ => ?_⟩
      have hτ' : (fun z : EuclideanSpace ℝ (Fin m) × W => F (family J y z.1) (w₀ + z.2)) =
          fun z => (fun z' : EuclideanSpace ℝ (Fin m) × W => F (family J y z'.1) z'.2)
            (((0 : EuclideanSpace ℝ (Fin m)), w₀) + z) := funext fun z => by simp
      have h := fderiv_comp_add_left (𝕜 := ℝ)
        (f := fun z' : EuclideanSpace ℝ (Fin m) × W => F (family J y z'.1) z'.2)
        (x := ((0 : EuclideanSpace ℝ (Fin m)), η)) ((0 : EuclideanSpace ℝ (Fin m)), w₀)
      rw [hτ', h]
      simpa using hder c ξ)
    y₀ (by simpa using hsurj) (fun η => w₀ + η) (continuous_const.add continuous_id).continuousOn
    (fun J w => Surjective (D J w)) fun _ _ _ _ _ => Iff.rfl
  obtain ⟨N', hN', hN'c, hN'sub⟩ :=
    exists_mem_nhds_isClosed_subset (inter_mem hN (hN₀.mem_nhds hJ₀))
  refine ⟨N', hN', fun J hJ => (hN'sub hJ).2, δ, hδ,
    (closedBall_subset_ball hδr).trans hsubO, fun piece hpc => ?_⟩
  set big : 𝒥 → Set W := fun J =>
    {w | J ∈ N ∧ ∃ η ∈ closedBall (0 : W) δ, F J (w₀ + η) = 0 ∧ w₀ + η = w}
  obtain ⟨hc1, hc2, hc3⟩ := hpiece big rfl
  have hbig : ∀ J w, w ∈ piece J ↔ J ∈ N' ∧ w ∈ big J := fun J w => by
    rw [hpc]
    refine ⟨fun h => ⟨h.1, (hN'sub h.1).1, w - w₀, ?_, by simpa using h.2.2, by simp⟩,
      fun ⟨hJ, _, η, hη, h0, he⟩ => ⟨hJ, ?_, he ▸ h0⟩⟩
    · simpa [mem_closedBall, dist_eq_norm] using h.2.1
    · subst he
      simpa [mem_closedBall, dist_eq_norm] using hη
  have hseq : TR.IsSeqCompactFamily piece := fun J J' hJ u hu => by
    obtain ⟨φ, u₀, hφ, hu₀, ht⟩ := hc1 J J' hJ u fun n => ((hbig _ _).1 (hu n)).2
    exact ⟨φ, u₀, hφ, (hbig _ _).2 ⟨hN'c.mem_of_tendsto hJ
      (Eventually.of_forall fun n => ((hbig _ _).1 (hu n)).1), hu₀⟩, ht⟩
  refine ⟨fun J => IsSeqCompact.isCompact fun u hu => ?_, hseq,
    fun J J' hJ u u₀ hu hu₀ ht hr => hc2 J J' hJ u u₀ (fun n => ((hbig _ _).1 (hu n)).2)
      ((hbig _ _).1 hu₀).2 ht hr, fun J w hw => ?_⟩
  · obtain ⟨φ, u₀, hφ, hu₀, ht⟩ := hseq (fun _ => J) J tendsto_const_nhds u hu
    exact ⟨u₀, hu₀, φ, hφ, ht⟩
  · obtain ⟨Ys, N₂, hN₂, hY⟩ := hc3 J w ((hbig _ _).1 hw).2
    refine ⟨Ys, N₂, hN₂, fun y hsub w' hw' => ?_⟩
    obtain ⟨N₃, hN₃, ε, hε, hnull⟩ := hY y hsub w' ⟨((hbig _ _).1 hw'.1).2, hw'.2⟩
    refine ⟨N₃, hN₃, ε, hε, measure_mono_null ?_ hnull⟩
    rintro c ⟨hc, z, hz, hz'⟩
    exact ⟨hc, z, ⟨((hbig _ _).1 hz.1).2, hz.2⟩, hz'⟩

/-- Operators into a submodule are continuous in a parameter when they are so into the space. -/
theorem continuousAt_codRestrict {𝒥 W L : Type*} [TopologicalSpace 𝒥] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup L] [NormedSpace ℝ L] {P : Submodule ℝ L}
    {D : 𝒥 × W → W →L[ℝ] P} {E : 𝒥 × W → W →L[ℝ] L} {J : 𝒥} {w : W}
    (hE : ContinuousAt E (J, w)) {p : 𝒥 → Prop} {o : W → Prop} (hp : ∀ᶠ J' in 𝓝 J, p J')
    (ho : ∀ᶠ w' in 𝓝 w, o w') (he : ∀ J', p J' → ∀ w', o w' → ∀ ξ, (D (J', w') ξ : L) =
      E (J', w') ξ) :
    ContinuousAt D (J, w) := by
  have hev : ∀ᶠ a in 𝓝 (J, w), ‖D a - D (J, w)‖ ≤ ‖E a - E (J, w)‖ := by
    filter_upwards [hp.prod_inl_nhds w, ho.prod_inr_nhds J] with a ha ha'
    refine (D a - D (J, w)).opNorm_le_bound (norm_nonneg _) fun v => ?_
    have h0 := he J hp.self_of_nhds w ho.self_of_nhds v
    rw [sub_apply]
    show ‖((D a v - D (J, w) v : P) : L)‖ ≤ _
    rw [Submodule.coe_sub, he a.1 ha a.2 ha' v, h0, ← sub_apply]
    exact (E a - E (J, w)).le_opNorm v
  refine (Metric.tendsto_nhds (u := D)).2 fun ε hε => ?_
  filter_upwards [hev, (Metric.tendsto_nhds (u := E)).1 hE.tendsto ε hε] with a ha ha'
  rw [dist_eq_norm] at ha'
  exact (dist_eq_norm (D a) (D (J, w))).le.trans_lt (ha.trans_lt ha')

/-- Restricted along a continuous linear map and with values in a submodule, a family of maps
keeps on a small ball its continuity in the parameter, uniform, and that of its derivative. -/
theorem exists_ball_restrict {𝒥 W X L : Type*} [TopologicalSpace 𝒥] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup L]
    [NormedSpace ℝ L] {P : Submodule ℝ L} (Λ : W →L[ℝ] X) {N₀ : Set 𝒥} (hN₀ : IsOpen N₀)
    {F : 𝒥 → X → L} {D : 𝒥 × X → X →L[ℝ] L} {F' : 𝒥 → W → P} {D' : 𝒥 × W → W →L[ℝ] P} {O : Set X}
    {w₀ : W} {r₁ : ℝ} (hr₁ : 0 < r₁) (hO : ball (Λ w₀) r₁ ⊆ O)
    (hFc : ∀ J ∈ N₀, ∀ ε > (0 : ℝ), ∀ᶠ J' in 𝓝 J, ∀ z ∈ ball (Λ w₀) r₁, ‖F J' z - F J z‖ ≤ ε)
    (hDc : ∀ J ∈ N₀, ∀ z ∈ ball (Λ w₀) r₁, ContinuousAt D (J, z))
    (hF : ∀ J w, (F' J w : L) = F J (Λ w))
    (hD : ∀ J ∈ N₀, ∀ w, Λ w ∈ O → ∀ ξ, (D' (J, w) ξ : L) = D (J, Λ w) (Λ ξ)) :
    ∃ r₀ > (0 : ℝ), ball w₀ r₀ ⊆ Λ ⁻¹' O ∧
      (∀ J ∈ N₀, ∀ ε > (0 : ℝ), ∀ᶠ J' in 𝓝 J, ∀ w ∈ ball w₀ r₀, ‖F' J' w - F' J w‖ ≤ ε) ∧
      ∀ J ∈ N₀, ∀ w ∈ ball w₀ r₀, ContinuousAt D' (J, w) := by
  obtain ⟨r₀, hr₀, hball⟩ :=
    Metric.mem_nhds_iff.1 ((Λ.continuous.tendsto w₀).eventually (ball_mem_nhds _ hr₁))
  refine ⟨r₀, hr₀, fun w hw => hO (hball hw),
    fun J hJ ε hε => (hFc J hJ ε hε).mono fun J' hJ' w hw => ?_, fun J hJ w hw => ?_⟩
  · show ‖((F' J' w - F' J w : P) : L)‖ ≤ ε
    rw [Submodule.coe_sub, hF, hF]
    exact hJ' _ (hball hw)
  · have h1 : ContinuousAt (fun q : 𝒥 × W => D (q.1, Λ q.2)) (J, w) :=
      ContinuousAt.comp (g := D) (f := fun q : 𝒥 × W => (q.1, Λ q.2)) (hDc J hJ _ (hball hw))
        (continuousAt_fst.prodMk (Λ.continuous.continuousAt.comp continuousAt_snd))
    exact continuousAt_codRestrict (h1.clm_comp continuousAt_const)
      (hN₀.eventually_mem hJ) (isOpen_ball.eventually_mem hw) fun J' hJ' w' hw' ξ =>
        hD J' hJ' w' (hO (hball hw')) ξ

variable {ι : Type*} [Fintype ι] {d : ℕ} {Q Q' : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ Q] [NormedAddCommGroup Q'] [NormedSpace ℝ Q'] [FiniteDimensional ℝ Q']
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {S S' : GluingSystem ι d} {r G : ι → ι → Transfer d}
  {a : H.structuresSplitOver V → ι → TR.LeadCoeff d Q}
  {b : H.structuresSplitOver V → ι → TR.ZeroCoeff d Q}
  {U : Set Q} {ρ R : ι → ℝ} {T : ℝ} {N₀ : Set (H.structuresSplitOver V)}
  {J₀ : H.structuresSplitOver V} {ℓ : Q' →L[ℝ] Q}

omit [FiniteDimensional ℝ Q'] in
/-- On a small ball the equation on sections is continuous in the structure, uniformly, and so is
its derivative in the structure and the point. -/
theorem exists_ball_sectionMap (hp : 2 < p) (hp' : p ≠ ⊤) (hG : IsProduct S'.glue G G)
    (hN₀ : IsOpen N₀) (hU : IsOpen U) (h : IsContinuousStripFamily N₀ U ρ R T a b)
    {w₀ : Q' × S.sections p} (hw₀ : sectionIncl S p ℓ w₀ ∈ gluedDomain r U ρ) :
    ∃ r₀ > (0 : ℝ), ball w₀ r₀ ⊆ sectionIncl S p ℓ ⁻¹' gluedDomain r U ρ ∧
      (∀ J ∈ N₀, ∀ ε > (0 : ℝ), ∀ᶠ J' in 𝓝 J, ∀ w ∈ ball w₀ r₀,
        ‖sectionMap hp' S r hG (a J') (b J') ℓ w - sectionMap hp' S r hG (a J) (b J) ℓ w‖ ≤ ε) ∧
      ∀ J ∈ N₀, ∀ w ∈ ball w₀ r₀, ContinuousAt
        (fun q : H.structuresSplitOver V × (Q' × S.sections p) =>
          sectionDeriv hp' S r hG (a q.1) (b q.1) ℓ q.2) (J, w) := by
  let iG : NormedAddCommGroup (TR.StripSections d p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections d p) := inferInstance
  obtain ⟨r₁, hr₁, hdom, hFc, hDc⟩ :=
    exists_ball_gluedMap_continuous (G := G) (r := r) hp hp' hN₀ h hU hw₀
  exact exists_ball_restrict (sectionIncl S p ℓ) hN₀
    (F := fun J => gluedMap r G (a J) (b J))
    (D := fun q : H.structuresSplitOver V × (Q × (ι → TR.StripSections d p)) =>
      fderiv ℝ (gluedMap r G (a q.1) (b q.1)) q.2)
    hr₁ hdom hFc hDc (fun _ _ => rfl)
    fun J hJ w hw ξ => coe_sectionDeriv hp (h.smooth J hJ) hU hw ξ

/-- **The piece at a zero.**  Near a zero of the equation on sections at which the derivative has
finite-dimensional kernel and closed range and is completed by finitely many directions, the zeros
in a closed ball form compact families over the structures, in which surjectivity of the
derivative persists and near which finitely many directions make the singular parameters null. -/
theorem exists_sectionPiece (hp : 2 < p) (hp' : p ≠ ⊤) (hG : IsProduct S'.glue G G)
    (hN₀ : IsOpen N₀) (hJ₀ : J₀ ∈ N₀) (hU : IsOpen U)
    (h : IsContinuousStripFamily N₀ U ρ R T a b) {w₀ : Q' × S.sections p}
    (hw₀ : sectionIncl S p ℓ w₀ ∈ gluedDomain r U ρ)
    [FiniteDimensional ℝ (sectionDeriv hp' S r hG (a J₀) (b J₀) ℓ w₀).ker]
    (hrange : IsClosed (range (sectionDeriv hp' S r hG (a J₀) (b J₀) ℓ w₀)))
    {B : DirectionOf H V → H.structuresSplitOver V → Q' × S.sections p → S'.values p}
    (hBc : ∀ Y, ∀ J ∈ N₀, ∀ w, sectionIncl S p ℓ w ∈ gluedDomain r U ρ →
      ContinuousAt (fun q : H.structuresSplitOver V × (Q' × S.sections p) => B Y q.1 q.2) (J, w))
    (hsmooth : ∀ J ∈ N₀, ∀ {m : ℕ} (Y : Fin m → DirectionOf H V),
      ∀ w, sectionIncl S p ℓ w ∈ gluedDomain r U ρ →
      ∃ O : Set (EuclideanSpace ℝ (Fin m) × (Q' × S.sections p)), IsOpen O ∧
        ((0 : EuclideanSpace ℝ (Fin m)), w) ∈ O ∧
        ContDiffOn ℝ ∞ (fun z => sectionMap hp' S r hG (a (directionFamily J Y z.1))
          (b (directionFamily J Y z.1)) ℓ z.2) O ∧
        ∀ (c : EuclideanSpace ℝ (Fin m)) (ξ : Q' × S.sections p),
          fderiv ℝ (fun z : EuclideanSpace ℝ (Fin m) × (Q' × S.sections p) =>
              sectionMap hp' S r hG (a (directionFamily J Y z.1)) (b (directionFamily J Y z.1)) ℓ
                z.2) (0, w) (c, ξ) =
            sectionDeriv hp' S r hG (a J) (b J) ℓ w ξ + ∑ i, c i • B (Y i) J w)
    {m₀ : ℕ} (Y₀ : Fin m₀ → DirectionOf H V)
    (hsurj : ∀ l, ∃ (c : Fin m₀ → ℝ) (ξ : Q' × S.sections p),
      sectionDeriv hp' S r hG (a J₀) (b J₀) ℓ w₀ ξ + ∑ i, c i • B (Y₀ i) J₀ w₀ = l) :
    ∃ N ∈ 𝓝 J₀, N ⊆ N₀ ∧ ∃ δ > 0, closedBall w₀ δ ⊆ sectionIncl S p ℓ ⁻¹' gluedDomain r U ρ ∧
      ∀ piece : H.structuresSplitOver V → Set (Q' × S.sections p),
        (piece = fun J => {w | J ∈ N ∧ w ∈ closedBall w₀ δ ∧
          sectionMap hp' S r hG (a J) (b J) ℓ w = 0}) →
        let Reg := fun J w => Surjective (sectionDeriv hp' S r hG (a J) (b J) ℓ w)
        (∀ J, IsCompact (piece J)) ∧ TR.IsSeqCompactFamily piece ∧
          TR.IsRegularityOpen piece Reg ∧
          ∀ J, ∀ w ∈ piece J, ∃ Ys : Finset (DirectionOf H V), ∃ N' ∈ 𝓝 w,
            ∀ {m : ℕ} (Y : Fin m → DirectionOf H V), (↑Ys ⊆ range Y) → ∀ w' ∈ piece J ∩ N',
              TR.IsNullSingularAt piece Reg (directionFamily J Y) w' := by
  let iG : NormedAddCommGroup (TR.StripSections d p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections d p) := inferInstance
  have := S.completeSpace_sections hp hp'
  have := S'.completeSpace_values (p := p) hp'
  have : CompleteSpace Q' := FiniteDimensional.complete ℝ Q'
  have := regularSpace_structuresSplitOver (H := H) (V := V)
  exact exists_centredPiece
    (𝒥 := H.structuresSplitOver V) (W := Q' × S.sections p) (L := S'.values p)
    (Y := DirectionOf H V) (B := B) (O := sectionIncl S p ℓ ⁻¹' gluedDomain r U ρ)
    (F := fun J => sectionMap hp' S r hG (a J) (b J) ℓ)
    (D := fun J => sectionDeriv hp' S r hG (a J) (b J) ℓ) hN₀ hJ₀
    (fun J hJ w hw => hasFDerivAt_sectionMap hp (h.smooth J hJ) hU hw)
    (exists_ball_sectionMap hp hp' hG hN₀ hU h hw₀) hrange
    (fun J {_} Y => directionFamily J Y) (fun J {_} Y => (directionFamily_spec J Y).2.2.1)
    (fun J {_} Y => (directionFamily_spec J Y).2.2.2.1) hBc hsmooth Y₀ hsurj

end BorderedFloer.Strips
