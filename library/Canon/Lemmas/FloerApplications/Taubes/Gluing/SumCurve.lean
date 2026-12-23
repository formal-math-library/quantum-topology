/-
The disjoint union of finitely many punctured surfaces as one punctured surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.SurfaceOperator
import Canon.Lemmas.FieldTheoryResults.RTDefect.SheetUnion

/-!
# The union of curves as one curve

Finitely many parametrised punctured surfaces are one, on the disjoint union of their domains.  A
function on the union is a family of functions on the pieces, and the operators of Cauchy–Riemann
type, their vector fields, potentials and function spaces are those of the pieces.

## Main definitions

* `FarFloer.Taubes.sumCurve e u`: the union of the curves `u`, numbered by `e`.
* `FarFloer.Taubes.onSum e f`: functions on the pieces as a function on the union.

## Main results

* `FarFloer.Taubes.isManifold_sumCurve`: the union is a Riemann surface.
* `FarFloer.Taubes.IsSurfaceField.sum`, `FarFloer.Taubes.IsSurfacePotential.sum`,
  `FarFloer.Taubes.surfaceOperator_onSum`, `FarFloer.Taubes.onSum_mem_surfaceFields`,
  `FarFloer.Taubes.surfaceForms_sumCurve`: the operators on the union.
-/

universe u

open Complex EmbeddedContact Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {ι : Type*} {n : ℕ} (e : Fin n ≃ ι) {u : ι → Parametrisation M}

variable (u) in
/-- The *union of the curves* `u`, numbered by `e`. -/
def sumCurve : Parametrisation M where
  Domain := Σ k, (u (e k)).Domain
  chartedSpace := FieldTheoryResults.RTDefect.sigmaChartedSpace fun k => (u (e k)).Domain
  punctures := Finset.univ.sigma fun k => (u (e k)).punctures
  map z := (u (e z.1)).map z.2

/-- Functions on the curves as a function on their union. -/
def onSum {W : Type*} (f : (k : ι) → (u k).Domain → W) (z : (sumCurve e u).Domain) : W :=
  f (e z.1) z.2

variable (u) in
/-- The inclusion of a piece in the union. -/
def toSum (k : Fin n) (z : (u (e k)).Domain) : (sumCurve e u).Domain := ⟨k, z⟩

variable {e} {k : Fin n}

/-- A function on the union is a family of functions on the pieces. -/
theorem surjective_onSum {W : Type*} :
    Function.Surjective (onSum e (u := u) (W := W)) := fun f =>
  ⟨Equiv.piCongrLeft (fun k => (u k).Domain → W) e fun i z => f ⟨i, z⟩, funext fun z =>
    congrFun (Equiv.piCongrLeft_apply_apply (fun k => (u k).Domain → W) e _ z.1) z.2⟩

/-- Linear maps of functions on the pieces are one on the union. -/
theorem exists_linearMap_onSum {W : ι → Type*} [∀ k, AddCommGroup (W k)] [∀ k, Module ℝ (W k)]
    (F : (k : ι) → ((u k).Domain → ℂ) →ₗ[ℝ] W k) :
    ∃ G : ((sumCurve e u).Domain → ℂ) →ₗ[ℝ] (k : ι) → W k,
      ∀ f i, G f (e i) = F (e i) fun z => f ⟨i, z⟩ :=
  ⟨(LinearEquiv.piCongrLeft ℝ W e).toLinearMap ∘ₗ
    LinearMap.pi fun i => F (e i) ∘ₗ LinearMap.funLeft ℝ ℂ (toSum e u i), fun _ i =>
      Equiv.piCongrLeft_apply_apply W e _ i⟩

/-- Bijective maps of functions on the pieces are one on the union. -/
theorem bijOn_onSum {W : ι → Type*} {F : (k : ι) → ((u k).Domain → ℂ) → W k}
    {S : (k : ι) → Set ((u k).Domain → ℂ)} {T : (k : ι) → Set (W k)}
    (h : ∀ k, BijOn (F k) (S k) (T k)) {G : ((sumCurve e u).Domain → ℂ) → (k : ι) → W k}
    (hG : ∀ f i, G f (e i) = F (e i) fun z => f ⟨i, z⟩) {S' : Set ((sumCurve e u).Domain → ℂ)}
    (hS : ∀ g, onSum e g ∈ S' ↔ ∀ k, g k ∈ S k) : BijOn G S' {w | ∀ k, w k ∈ T k} := by
  have hg (g : (k : ι) → (u k).Domain → ℂ) : G (onSum e g) = fun k => F k (g k) :=
    funext fun k => by
      obtain ⟨i, rfl⟩ := e.surjective k
      exact hG _ i
  refine ⟨fun f hf' => ?_, fun f hf' f' hf'' hff => ?_, fun w hw => ?_⟩
  · obtain ⟨g, rfl⟩ := surjective_onSum f
    rw [hg]
    exact fun k => (h k).mapsTo ((hS g).1 hf' k)
  · obtain ⟨g, rfl⟩ := surjective_onSum f
    obtain ⟨g', rfl⟩ := surjective_onSum f'
    rw [hg, hg] at hff
    exact congrArg (onSum e) (funext fun k =>
      (h k).injOn ((hS g).1 hf' k) ((hS g').1 hf'' k) (congrFun hff k))
  · choose g hg' hgw using fun k => (h k).surjOn (hw k)
    exact ⟨onSum e g, (hS g).2 hg', (hg g).trans (funext hgw)⟩

/-- A piece is open in the union. -/
theorem isOpenEmbedding_toSum : IsOpenEmbedding (toSum e u k) :=
  IsOpenEmbedding.sigmaMk (σ := fun k => (u (e k)).Domain)

/-- The punctures of the union are those of the pieces. -/
theorem toSum_mem_punctures {z : (u (e k)).Domain} :
    toSum e u k z ∈ (sumCurve e u).punctures ↔ z ∈ (u (e k)).punctures :=
  Finset.mem_sigma.trans (and_iff_right (Finset.mem_univ k))

/-- The other points of the union are those of the pieces. -/
theorem toSum_mem_interior {z : (u (e k)).Domain} :
    toSum e u k z ∈ (sumCurve e u).interior ↔ z ∈ (u (e k)).interior :=
  toSum_mem_punctures.not

/-- The charts of the union on a piece. -/
theorem chartAt_toSum (z w : (u (e k)).Domain) :
    chartAt ℂ (toSum e u k z) (toSum e u k w) = chartAt ℂ z w :=
  have : Nonempty ℂ := ⟨0⟩
  (chartAt ℂ z).lift_openEmbedding_apply
    (IsOpenEmbedding.sigmaMk (σ := fun k => (u (e k)).Domain) (i := k))

/-- The punctured neighbourhoods of a point of a piece. -/
theorem nhdsNE_toSum (p : (u (e k)).Domain) :
    𝓝[≠] toSum e u k p = map (toSum e u k) (𝓝[≠] p) := by
  rw [← isOpenEmbedding_toSum.map_nhdsWithin_preimage_eq]
  congr 2
  ext z
  exact isOpenEmbedding_toSum.injective.ne_iff

section Functions

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : (sumCurve e u).Domain → W}

/-- A function on the union is differentiable where its restriction is. -/
theorem mdifferentiableAt_toSum {z : (u (e k)).Domain} :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, W) F (toSum e u k z) ↔
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, W) (fun z => F (toSum e u k z)) z := by
  rw [mdifferentiableAt_iff, mdifferentiableAt_iff]
  refine and_congr isOpenEmbedding_toSum.continuousAt_iff.symm (iff_of_eq ?_)
  exact congrArg (DifferentiableWithinAt ℝ _ _) (chartAt_toSum z z)

/-- The derivative of a function on the union is that of its restriction. -/
theorem mfderiv_toSum (z : (u (e k)).Domain) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, W) F (toSum e u k z) : ℂ →L[ℝ] W) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, W) (fun z => F (toSum e u k z)) z := by
  by_cases h : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, W) F (toSum e u k z)
  · have h1 := h.hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, W) (fun z => F (toSum e u k z)) z
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, W) F (toSum e u k z) : ℂ →L[ℝ] W) :=
      ⟨isOpenEmbedding_toSum.continuousAt_iff.2 h1.1, (chartAt_toSum z z).subst
        (motive := fun c => HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, W) z
          fun z => F (toSum e u k z)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, W) F (toSum e u k z) : ℂ →L[ℝ] W)
          (range 𝓘(ℝ, ℂ)) c) h1.2⟩
    exact h2.mfderiv.symm
  · exact (mfderiv_zero_of_not_mdifferentiableAt h).trans
      (mfderiv_zero_of_not_mdifferentiableAt (mdifferentiableAt_toSum.not.1 h)).symm

/-- A function is smooth off the punctures of the union if its restrictions are. -/
theorem contMDiffOn_sumCurve :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, W) ∞ F (sumCurve e u).interior ↔
      ∀ k, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, W) ∞ (fun z => F (toSum e u k z)) (u (e k)).interior := by
  have key (k : Fin n) (z : (u (e k)).Domain) :
      ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, W) ∞ F (sumCurve e u).interior (toSum e u k z) ↔
        ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, W) ∞ (fun z => F (toSum e u k z)) (u (e k)).interior z := by
    have hint : toSum e u k ⁻¹' (sumCurve e u).interior = (u (e k)).interior :=
      Set.ext fun _ => toSum_mem_interior
    rw [contMDiffWithinAt_iff, contMDiffWithinAt_iff, ← hint]
    refine and_congr ?_ (iff_of_eq ?_)
    · rw [ContinuousWithinAt, ContinuousWithinAt,
        ← isOpenEmbedding_toSum.map_nhdsWithin_preimage_eq, tendsto_map'_iff]
      rfl
    · exact congrArg (ContDiffWithinAt ℝ _ _ _) (chartAt_toSum z z)
  exact ⟨fun h k z hz => (key k z).1 (h _ (toSum_mem_interior.2 hz)),
    fun h ⟨k, z⟩ hz => (key k z).2 (h k z (toSum_mem_interior.1 hz))⟩

end Functions

/-- The union is a Riemann surface. -/
theorem isManifold_sumCurve (h : ∀ k, IsManifold 𝓘(ℂ) ω (u k).Domain) :
    IsManifold 𝓘(ℂ) ω (sumCurve e u).Domain := by
  have key {κ : Type} {N : κ → Type} [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace ℂ (N i)]
      [∀ i, IsManifold 𝓘(ℂ) ω (N i)] :
      @IsManifold ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) ω (Σ i, N i) _ (FieldTheoryResults.RTDefect.sigmaChartedSpace N) := by
    let _ := FieldTheoryResults.RTDefect.sigmaChartedSpace (H := ℂ) N
    refine { compatible := ?_ }
    intro c c' hc hc'
    obtain ⟨i, hH, f, hf, rfl⟩ := mem_iUnion.1 hc
    obtain ⟨j, -, f', hf', rfl⟩ := mem_iUnion.1 hc'
    rcases eq_or_ne i j with rfl | hij
    · rw [f.lift_openEmbedding_trans f' IsOpenEmbedding.sigmaMk]
      exact HasGroupoid.compatible hf hf'
    · refine ContDiffGroupoid.mem_of_source_eq_empty _ (eq_empty_of_forall_notMem fun x hx => ?_)
      obtain ⟨y, -, hy⟩ := hx.2
      exact hij (congrArg Sigma.fst hy).symm
  exact key

/-- The points of an end of a piece. -/
theorem endPoint_sumCurve (k : Fin n) (p : (u (e k)).Domain) (s : ℤˣ) (q : ℝ × ℝ) :
    (sumCurve e u).endPoint ⟨k, p⟩ s q = ⟨k, (u (e k)).endPoint p s q⟩ :=
  congrArg (fun c : ℂ => toSum e u k ((chartAt ℂ p).symm
    (c + q.1 * exp (-((s : ℤ) : ℂ) * (2 * Real.pi * q.2 : ℝ) * I)))) (chartAt_toSum p p)

/-- The coordinate of an end of a piece. -/
theorem endCoordinate_sumCurve (k : Fin n) (p z : (u (e k)).Domain) (s : ℤˣ) :
    endCoordinate (sumCurve e u) ⟨k, p⟩ s ⟨k, z⟩ = endCoordinate (u (e k)) p s z :=
  congrArg₂ (fun a b => -(((s : ℤ) : ℂ) / (2 * Real.pi)) * log (a - b)) (chartAt_toSum p z)
    (chartAt_toSum p p)

variable {σ : (k : ι) → (u k).Domain → ℤˣ} {l : (k : ι) → (u k).Domain → ℤ}
  {X f : (k : ι) → (u k).Domain → ℂ} {T : (k : ι) → (u k).Domain → ℂ →L[ℝ] ℂ}
  {A : (k : ι) → (u k).Domain → ℝ → ℂ →L[ℝ] ℂ}

/-- The turns at an end of a piece. -/
theorem endTurn_sumCurve (k : Fin n) (p z : (u (e k)).Domain) (s : ℤˣ) (m : ℤ) :
    endTurn (sumCurve e u) ⟨k, p⟩ s m ⟨k, z⟩ = endTurn (u (e k)) p s m z :=
  congrArg (fun c : ℂ => exp (2 * Real.pi * m * c.im * I)) (endCoordinate_sumCurve k p z s)

/-- The derivative of a chart of a piece. -/
theorem mfderiv_chartAt_toSum (p z : (u (e k)).Domain) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (toSum e u k p)) (toSum e u k z) : ℂ →L[ℝ] ℂ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p) z := by
  have h := mfderiv_toSum (F := chartAt ℂ (toSum e u k p)) z
  rwa [show (fun z => chartAt ℂ (toSum e u k p) (toSum e u k z)) = chartAt ℂ p from
    funext (chartAt_toSum p)] at h

/-- The derivative of the coordinate of an end of a piece. -/
theorem endCoordinateDeriv_sumCurve (k : Fin n) (p z : (u (e k)).Domain) (s : ℤˣ) :
    endCoordinateDeriv (sumCurve e u) ⟨k, p⟩ s ⟨k, z⟩ = endCoordinateDeriv (u (e k)) p s z :=
  congrArg₂ (fun (c : ℂ) (L : ℂ →L[ℝ] ℂ) => (-(((s : ℤ) : ℂ) / (2 * Real.pi)) * c⁻¹) • L)
    (congrArg₂ (fun a b => a - b) (chartAt_toSum p z) (chartAt_toSum p p))
    (mfderiv_chartAt_toSum p z)

/-- The field of a piece in a chart. -/
theorem fieldInChart_sumCurve (k : Fin n) (z₀ : (u (e k)).Domain) :
    fieldInChart (sumCurve e u) (onSum e X) ⟨k, z₀⟩ = fieldInChart (u (e k)) (X (e k)) z₀ :=
  funext fun w => congrArg (fun L : ℂ →L[ℝ] ℂ => L (X (e k) ((chartAt ℂ z₀).symm w)))
    (mfderiv_chartAt_toSum z₀ ((chartAt ℂ z₀).symm w))

/-- Vector fields on the pieces are one on the union. -/
theorem IsSurfaceField.sum (h : ∀ k, IsSurfaceField (u k) (σ k) (l k) (X k)) :
    IsSurfaceField (sumCurve e u) (onSum e σ) (onSum e l) (onSum e X) where
  contDiffOn := fun ⟨k, z₀⟩ => by
    rw [fieldInChart_sumCurve]
    exact ((h (e k)).contDiffOn z₀).mono fun w hw => ⟨hw.1, toSum_mem_interior.1 hw.2⟩
  ne_zero := fun ⟨k, z⟩ hz => (h (e k)).ne_zero z (toSum_mem_interior.1 hz)
  eventually_eq := fun ⟨k, p⟩ hp => by
    change ∀ᶠ z in 𝓝[≠] toSum e u k p, _
    rw [nhdsNE_toSum, eventually_map]
    filter_upwards [(h (e k)).eventually_eq p (toSum_mem_punctures.1 hp)] with z hz
    have h1 := endCoordinateDeriv_sumCurve (e := e) k p z (σ (e k) p)
    exact (congrArg (fun L : ℂ →L[ℝ] ℂ => L (X (e k) z)) h1).trans
      (hz.trans (endTurn_sumCurve k p z _ _).symm)

/-- Potentials on the pieces are one on the union. -/
theorem IsSurfacePotential.sum (h : ∀ k, IsSurfacePotential (u k) (σ k) (l k) (T k) (A k)) :
    IsSurfacePotential (sumCurve e u) (onSum e σ) (onSum e l) (onSum e T) (onSum e A) where
  contMDiffOn := contMDiffOn_sumCurve.2 fun k => (h (e k)).contMDiffOn
  isSymmetricLoop := fun ⟨k, p⟩ hp => (h (e k)).isSymmetricLoop p (toSum_mem_punctures.1 hp)
  tendsto := fun ⟨k, p⟩ hp => by
    change Tendsto _ (𝓝[≠] toSum e u k p) _
    rw [nhdsNE_toSum, tendsto_map'_iff]
    refine ((h (e k)).tendsto p (toSum_mem_punctures.1 hp)).congr fun z => ?_
    have h1 := endTurn_sumCurve (e := e) k p z (σ (e k) p) (l (e k) p)
    have h2 := endCoordinate_sumCurve (e := e) k p z (σ (e k) p)
    rw [← h1, ← h2]
    rfl

/-- The operator on the union is that of the pieces. -/
theorem surfaceOperator_onSum : surfaceOperator (sumCurve e u) (onSum e X) (onSum e T) (onSum e f) =
    onSum e fun k => surfaceOperator (u k) (X k) (T k) (f k) := by
  funext ⟨k, z⟩
  have h1 (w : ℂ) := congrArg (fun L : ℂ →L[ℝ] ℂ => L w) (mfderiv_toSum (F := onSum e f) z)
  by_cases hz : z ∈ (u (e k)).punctures
  · exact (if_pos (toSum_mem_punctures.2 hz)).trans (if_pos hz).symm
  · refine (if_neg (toSum_mem_punctures.not.2 hz)).trans (Eq.trans ?_ (if_neg hz).symm)
    exact congrArg₂ (fun a b => a + I * b + T (e k) z (f (e k) z)) (h1 (X (e k) z))
      (h1 (I * X (e k) z))

/-- The functions on which the operators act are those of the pieces. -/
theorem onSum_mem_surfaceFields :
    onSum e f ∈ surfaceFields (sumCurve e u) (onSum e σ) ↔
      ∀ k, f k ∈ surfaceFields (u k) (σ k) := by
  have key (k : Fin n) (p : (u (e k)).Domain) (c : ℝ) :
      (onSum e f =O[𝓝[≠] toSum e u k p] fun z =>
          Real.exp (c * (endCoordinate (sumCurve e u) (toSum e u k p) (σ (e k) p) z).re)) ↔
        f (e k) =O[𝓝[≠] p] fun z =>
          Real.exp (c * (endCoordinate (u (e k)) p (σ (e k) p) z).re) := by
    rw [nhdsNE_toSum, Asymptotics.isBigO_map]
    refine iff_of_eq (congrArg (Asymptotics.IsBigO _ _) (funext fun z => ?_))
    exact congrArg (fun w : ℂ => Real.exp (c * w.re)) (endCoordinate_sumCurve k p z _)
  constructor
  · intro h k
    obtain ⟨k, rfl⟩ := e.surjective k
    refine ⟨fun p hp => h.1 (toSum e u k p) (toSum_mem_punctures.2 hp),
      contMDiffOn_sumCurve.1 h.2.1 k, fun p hp => ?_⟩
    obtain ⟨h1, h2⟩ := h.2.2 (toSum e u k p) (toSum_mem_punctures.2 hp)
    exact ⟨fun hs => (h1 hs).imp fun δ hδ => ⟨hδ.1, (key k p _).1 hδ.2⟩,
      fun hs ε hε => (key k p _).1 (h2 hs ε hε)⟩
  · intro h
    refine ⟨fun ⟨k, p⟩ hp => (h (e k)).1 p (toSum_mem_punctures.1 hp),
      contMDiffOn_sumCurve.2 fun k => (h (e k)).2.1, fun ⟨k, p⟩ hp => ?_⟩
    obtain ⟨h1, h2⟩ := (h (e k)).2.2 p (toSum_mem_punctures.1 hp)
    exact ⟨fun hs => (h1 hs).imp fun δ hδ => ⟨hδ.1, (key k p _).2 hδ.2⟩,
      fun hs ε hε => (key k p _).2 (h2 hs ε hε)⟩

/-- The values at points are those of the pieces. -/
theorem surfaceForms_sumCurve :
    (fun q (f : (k : ι) → (u k).Domain → ℂ) => q (onSum e f)) '' surfaceForms (sumCurve e u) =
      {q | ∃ k, ∃ q' ∈ surfaceForms (u k), q = fun f => q' (f k)} := by
  ext q
  constructor
  · rintro ⟨_, ⟨⟨k, z⟩, hz, w, rfl⟩, rfl⟩
    exact ⟨e k, _, ⟨z, toSum_mem_interior.1 hz, w, rfl⟩, rfl⟩
  · rintro ⟨k, _, ⟨z, hz, w, rfl⟩, rfl⟩
    obtain ⟨k, rfl⟩ := e.surjective k
    exact ⟨_, ⟨⟨k, z⟩, toSum_mem_interior.2 hz, w, rfl⟩, rfl⟩

end FarFloer.Taubes
