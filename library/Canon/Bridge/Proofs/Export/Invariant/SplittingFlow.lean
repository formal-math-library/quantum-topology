/-
The gradient-like flow of a Heegaard diagram of two cut systems.
-/
import Canon.Bridge.Proofs.Export.Invariant.CutVertex
import Canon.Bridge.Proofs.Heegaard.NodeHandlebodies
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Bridge.Proofs.Manifold.MappingTorus
import Canon.Bridge.Proofs.Surface.ModelOther
import Canon.Export.Invariant.FlowDiagram
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SelfIndexing
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
# The flow of a Heegaard diagram

The middle surface of a flow, moved along the flow onto the level `3 / 2` of a self-indexing
function, is a level surface of that function. So the flow that realises two cut systems is the
compatible field of its splitting and of the images of the two systems.

## Main results

* `Canon.HeegaardFlow.MiddleSurface.exists_shift`: the middle surface moved by a smooth time.
* `Canon.HeegaardFlow.MiddleSurface.isDiagramOfFlow`: a level middle surface gives a diagram of
  the flow.
* `Surface.ClosedOriented.exists_flowDiagram`: two systems of circles as such a diagram.
-/

noncomputable section

open Set Function Filter Module
open scoped Manifold ContDiff Topology

namespace Canon

/-- A plane before a line, sheared along the line by a linear form, keeps product orientations. -/
theorem preservesOrientation_shear_plane_line {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E = 2) (f : E →ₗ[ℝ] ℝ)
    (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    PreservesOrientation
      ((LinearMap.fst ℝ E ℝ).prod (LinearMap.snd ℝ E ℝ + f ∘ₗ LinearMap.fst ℝ E ℝ))
      (prodOrientation o realOrientation) (prodOrientation o realOrientation) := by
  have h := ((preservesOrientation_prodComm_line_plane (Module.finrank_self ℝ) hE realOrientation
    o).symm (B := (LinearEquiv.prodComm ℝ E ℝ).toLinearMap) fun _ => rfl).comp
    (preservesOrientation_shear_line_plane hE f o)
  convert h using 1
  exact LinearMap.ext fun _ => rfl

namespace HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

/-- A point comes from a zero for the reversed flow if its line of the collar tends to it
forwards. -/
theorem mem_reverse_comingFrom_collar_iff {p : M.carrier} {z : m.surface.carrier} :
    z ∈ m.reverse.comingFrom p ↔ Tendsto (fun t => m.collar (z, t)) atTop (𝓝 p) := by
  show Tendsto (fun t => m.reverse.collar (z, t)) atBot (𝓝 p) ↔ _
  simp only [m.reverse_collar]
  rw [← map_neg_atBot, tendsto_map'_iff]
  rfl

/-- The middle surface moved along the flow by a smooth time is a middle surface on which the
same points come from, and go to, each zero. -/
theorem exists_shift {τ : m.surface.carrier → ℝ} (hτ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ τ) :
    ∃ (m' : H.MiddleSurface) (φ : m.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m'.surface.carrier),
      IsOrientationPreserving m.surface.orientation m'.surface.orientation φ ∧
      (∀ p, m'.collar (φ p, 0) = m.collar (p, τ p)) ∧
      ∀ q, m'.comingFrom q = φ '' m.comingFrom q ∧
        m'.reverse.comingFrom q = φ '' m.reverse.comingFrom q := by
  let T : (m.surface.carrier × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), (𝓡 2).prod 𝓘(ℝ)⟯
      (m.surface.carrier × ℝ) :=
    { toFun := fun z => (z.1, z.2 + τ z.1)
      invFun := fun z => (z.1, z.2 - τ z.1)
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_snd.add (hτ.comp contMDiff_fst))
      contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_snd.sub (hτ.comp contMDiff_fst)) }
  let m' : H.MiddleSurface :=
    { surface := m.surface
      collar := fun z => m.collar (z.1, z.2 + τ z.1)
      connectedSpace := m.connectedSpace
      isLocalDiffeomorph := m.isLocalDiffeomorph.comp T.isLocalDiffeomorph
      injective := m.injective.comp T.injective
      range_eq := (T.surjective.range_comp m.collar).trans m.range_eq
      flow_collar := fun p s t => by rw [m.flow_collar, add_assoc]
      preservesOrientation := fun z => by
        have hT : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ))
            (fun z : m.surface.carrier × ℝ => (z.1, z.2 + τ z.1)) z
            ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).prod
              (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ +
                (differential (𝓡 2) 𝓘(ℝ, ℝ) τ z.1).comp
                  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ))) :=
          (hasMFDerivAt_fst z).prodMk ((hasMFDerivAt_snd z).add
            ((hτ.mdifferentiable (by simp) z.1).hasMFDerivAt.comp z (hasMFDerivAt_fst z)))
        have hc := ((m.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp)
          (z.1, z.2 + τ z.1)).hasMFDerivAt).comp z hT
        rw [differential, show mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3)
          (fun z : m.surface.carrier × ℝ => m.collar (z.1, z.2 + τ z.1)) z = _ from hc.mfderiv]
        exact (preservesOrientation_shear_plane_line finrank_euclideanSpace_fin
          (differential (𝓡 2) 𝓘(ℝ, ℝ) τ z.1).toLinearMap _).comp
          (m.preservesOrientation (z.1, z.2 + τ z.1)) }
  refine ⟨m', Diffeomorph.refl (𝓡 2) m.surface.carrier ∞, isOrientationPreserving_id _,
    fun p => congrArg (fun t => m.collar (p, t)) (zero_add (τ p)), fun q => ⟨?_, ?_⟩⟩
  · refine Eq.trans ?_ (image_id _).symm
    ext (z : m.surface.carrier)
    show Tendsto ((fun t => m.collar (z, t)) ∘ OrderIso.addRight (τ z)) atBot (𝓝 q) ↔ _
    rw [← tendsto_map'_iff, (OrderIso.addRight (τ z)).map_atBot]
    rfl
  · refine Eq.trans ?_ (image_id _).symm
    ext (z : m.surface.carrier)
    refine (m'.mem_reverse_comingFrom_collar_iff.trans ?_).trans m.mem_reverse_comingFrom_collar_iff.symm
    show Tendsto ((fun t => m.collar (z, t)) ∘ OrderIso.addRight (τ z)) atTop (𝓝 q) ↔ _
    rw [← tendsto_map'_iff, (OrderIso.addRight (τ z)).map_atTop]

open HeegaardFloer.IsGeneratorSpinClass in
/-- If the middle surface is the level `3 / 2` of a self-indexing function for which the flow is
gradient-like, its two closed sides, the circles of points coming from the saddles of index one and
those of points going to the saddles of index two are the diagram of a gradient-like flow. -/
theorem isDiagramOfFlow {g : ℕ} {f : M.carrier → ℝ} (hf : IsSelfIndexing 3 f)
    (hg : IsGradientLike f H.field)
    (hval : ∀ i, ∀ p ∈ H.zeros i, IsCriticalPoint (𝓡 3) f p ∧ f p = i)
    (hcrit : ∀ p, IsCriticalPoint (𝓡 3) f p → ∃ i, p ∈ H.zeros i)
    (hlevel : f ⁻¹' {3 / 2} = range fun p => m.collar (p, 0))
    (e : Fin g ≃ H.zeros 1) (e' : Fin g ≃ H.reverse.zeros 1) {α β : Fin g → Circle → M.carrier}
    (hα : ∀ i, range (α i) = (fun p => m.collar (p, 0)) '' m.comingFrom (e i).1)
    (hβ : ∀ i, range (β i) = (fun p => m.collar (p, 0)) '' m.reverse.comingFrom (e' i).1) :
    Export.IsDiagramOfFlow (closure m.lowSide) m.lowSideᶜ α β := by
  have hfs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := hf.1.1
  have h0 : ∀ p, f (m.collar (p, 0)) = 3 / 2 := fun p => by
    simpa using hlevel.ge (mem_range_self p)
  have hmono : ∀ x, Monotone fun t => f (H.flow t x) :=
    fun x => hg.monotone_height H.isFlow hfs x
  have hlim : ∀ {l : Filter ℝ} {x q : M.carrier} {i : ℕ}, q ∈ H.zeros i →
      Tendsto (fun t => H.flow t x) l (𝓝 q) →
        Tendsto (fun t => f (H.flow t x)) l (𝓝 (i : ℝ)) := fun hq h => by
    have := (hfs.continuous.tendsto _).comp h
    rwa [(hval _ _ hq).2] at this
  -- the function on the lines of the collar
  have hline : ∀ p t, m.collar (p, t) = H.flow t (m.collar (p, 0)) := fun p t => by
    rw [m.flow_collar, add_zero]
  have hne : ∀ p t, t ≠ 0 → f (m.collar (p, t)) ≠ 3 / 2 := fun p t ht h => by
    obtain ⟨q, hq⟩ := hlevel.le (show m.collar (p, t) ∈ f ⁻¹' {3 / 2} from h)
    exact ht (congrArg Prod.snd (m.injective hq)).symm
  have hlo : ∀ x ∈ m.lowSide, f x < 3 / 2 := by
    rintro x ((hx | ⟨q, hq, hx⟩) | ⟨⟨p, t⟩, ⟨-, ht : t < 0⟩, rfl⟩)
    · rw [(hval 0 x hx).2]
      norm_num
    · have := (hmono x).ge_of_tendsto (hlim hq hx) 0
      simp only [H.isFlow.map_zero] at this
      norm_num at this
      linarith
    · refine lt_of_le_of_ne ?_ (hne p t ht.ne)
      have h := hmono (m.collar (p, 0)) ht.le
      simpa only [m.flow_collar, add_zero, h0] using h
  have hhi : ∀ x ∈ m.highSide, 3 / 2 < f x := by
    rintro x ((hx | ⟨q, hq, hx⟩) | ⟨⟨p, t⟩, ⟨-, ht : 0 < t⟩, rfl⟩)
    · rw [(hval 3 x hx).2]
      norm_num
    · have := (hmono x).le_of_tendsto (hlim hq hx) 0
      simp only [H.isFlow.map_zero] at this
      norm_num at this
      linarith
    · refine lt_of_le_of_ne ?_ (hne p t ht.ne').symm
      have h := hmono (m.collar (p, 0)) ht.le
      simpa only [m.flow_collar, add_zero, h0] using h
  -- the two sides and the surface
  have hmid : closure m.lowSide ∩ m.lowSideᶜ = range fun p => m.collar (p, 0) := by
    rw [Bridge.closure_lowSide_inter_compl, m.closure_lowSide.1, prod_singleton, image_image,
      image_univ]
  have hcompl : ∀ x, x ∈ m.lowSideᶜ \ closure m.lowSide ↔ x ∈ m.highSide := fun x => by
    rw [← m.closure_lowSide.2, Set.mem_sdiff, mem_compl_iff, mem_compl_iff]
    exact and_iff_right_of_imp fun h h' => h (subset_closure h')
  have hz2 : H.reverse.zeros 1 = H.zeros 2 :=
    H.toLinearZeroFlow.reverse_zeros (by norm_num)
  obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.1 H.card_zeros_zero
  obtain ⟨b₀, hb₀⟩ := Finset.card_eq_one.1 H.card_zeros_three
  have ha₀' : a₀ ∈ H.zeros 0 := ha₀ ▸ Finset.mem_singleton_self _
  have hb₀' : b₀ ∈ H.zeros 3 := hb₀ ▸ Finset.mem_singleton_self _
  have ha : ∀ i, (e i).1 ∈ H.zeros 1 := fun i => (e i).2
  have hb : ∀ j, (e' j).1 ∈ H.zeros 2 := fun j =>
    (Finset.ext_iff.1 hz2 _).1 (e' j).2
  have hfix : ∀ {i : ℕ} {q : M.carrier}, q ∈ H.zeros i → ∀ (l : Filter ℝ),
      Tendsto (fun t => H.flow t q) l (𝓝 q) := fun hq l => by
    simp only [H.flow_zero_eq hq]
    exact tendsto_const_nhds
  have hstd : ∀ {i : ℕ} {q : M.carrier}, q ∈ H.zeros i →
      HasStandardZero (fun x => (H.field x : TangentSpace (𝓡 3) x)) q i := fun hq => by
    obtain ⟨-, χ, hχ, hp, h, hX⟩ := H.isLinearZero _ _ hq
    exact ⟨χ, hχ, hp, h, fun x hx => PiLp.ext fun l => hX x hx l⟩
  have hdist : ∀ {i j : ℕ} {p q : M.carrier}, p ∈ H.zeros i → q ∈ H.zeros j → i ≠ j → p ≠ q := by
    rintro i j p q hi hj hij rfl
    exact hij (Nat.cast_injective (R := ℝ) ((hval i p hi).2.symm.trans (hval j p hj).2))
  have hcurve : ∀ (z : m.surface.carrier) (γ : ℝ → M.carrier),
      IsMIntegralCurve γ (fun x => (H.field x : TangentSpace (𝓡 3) x)) →
      γ 0 = m.collar (z, 0) → γ = fun t => m.collar (z, t) := fun z γ hγ hγ0 => by
    refine (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
      (H.contMDiff_field.of_le (by simp)) hγ (H.isFlow.isIntegralCurve (m.collar (z, 0)))
      (t₀ := 0) (by rw [hγ0, H.isFlow.map_zero])).trans (funext fun t => (hline z t).symm)
  have horb : ∀ z : m.surface.carrier, IsMIntegralCurve (fun t => m.collar (z, t))
      (fun x => (H.field x : TangentSpace (𝓡 3) x)) := fun z => by
    rw [funext (hline z)]
    exact H.isFlow.isIntegralCurve _
  have hle : ∀ x, f x ≤ 3 / 2 ↔ x ∈ closure m.lowSide := fun x => by
    refine ⟨fun hx => not_not.1 fun h => ?_, fun h => ?_⟩
    · exact absurd hx (not_le.2 (hhi x ((hcompl x).1 ⟨fun h' => h (subset_closure h'), h⟩)))
    · by_cases h' : x ∈ m.lowSide
      · exact (hlo x h').le
      · obtain ⟨p, rfl⟩ := hmid.le ⟨h, h'⟩
        exact (h0 p).le
  have hge : ∀ x, 3 / 2 ≤ f x ↔ x ∈ m.lowSideᶜ := fun x => by
    refine ⟨fun hx h => absurd hx (not_le.2 (hlo x h)), fun h => ?_⟩
    by_cases h' : x ∈ closure m.lowSide
    · obtain ⟨p, rfl⟩ := hmid.le ⟨h', h⟩
      exact (h0 p).ge
    · exact (hhi x ((hcompl x).1 ⟨h, h'⟩)).le
  have hlev : ∀ x, f x = 3 / 2 ↔ x ∈ range fun p => m.collar (p, 0) := fun x => by
    rw [← hlevel]
    rfl
  have hnormal : ∀ {i : ℕ} {q : M.carrier}, q ∈ H.zeros i →
      Export.IsDiagramOfFlow.HasMorseZero f (fun x => (H.field x : TangentSpace (𝓡 3) x)) q i := by
    intro i q hq
    obtain ⟨hc, hv⟩ := hval i q hq
    obtain ⟨j, χ, ⟨hχ, hp, h, hfχ⟩, hX⟩ := hg.2.2 q hc
    obtain ⟨i', hi', hv'⟩ := hf.2 q hc
    obtain rfl : i' = i := Nat.cast_injective (R := ℝ) (hv'.symm.trans hv)
    obtain rfl : i' = min j 3 := hi'.unique ⟨min_le_right _ _, χ, hχ, hp, h, fun x hx => by
      simpa only [morseSign_min] using hfχ x hx⟩
    refine ⟨χ, hχ, hp, h, fun x hx => ⟨?_, PiLp.ext fun l => ?_⟩⟩
    · rw [hfχ x hx, hv]
      simp only [← morseSign_min (n := 3) (i := j)]
      rfl
    · refine (hX x hx l).trans ?_
      simp only [← morseSign_min (n := 3) (i := j)]
      rfl
  refine ⟨inferInstance, inferInstance, f, fun x => H.field x, a₀, b₀, fun i => (e i).1,
    fun j => (e' j).1, ⟨hfs, H.contMDiff_field, Subtype.val_injective.comp e.injective,
      Subtype.val_injective.comp e'.injective, hnormal ha₀', fun i => hnormal (ha i),
      fun j => hnormal (hb j), hnormal hb₀', fun x hx => hg.2.1 x fun hc => hx ?_⟩,
    (Set.ext hle).symm, (Set.ext hge).symm, fun i => ?_, fun j => ?_⟩
  · obtain ⟨i, hi⟩ := hcrit x hc
    have := H.le_three_of_mem_zeros hi
    interval_cases i
    · exact .inl (.inl (Finset.mem_singleton.1 (ha₀ ▸ hi)))
    · exact .inl (.inr ⟨e.symm ⟨x, hi⟩, by simp⟩)
    · exact .inr (.inr ⟨e'.symm ⟨x, (Finset.ext_iff.1 hz2 _).2 hi⟩, by simp⟩)
    · exact .inr (.inl (Finset.mem_singleton.1 (hb₀ ▸ hi)))
  · rw [hα]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨h0 z, _, horb z, rfl, hz⟩
    · rintro x ⟨hx, γ, hγ, hγ0, hl⟩
      obtain ⟨z, rfl⟩ := (hlev x).1 hx
      obtain rfl := hcurve z γ hγ hγ0
      exact ⟨z, hl, rfl⟩
  · rw [hβ]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨h0 z, _, horb z, rfl, m.mem_reverse_comingFrom_collar_iff.1 hz⟩
    · rintro x ⟨hx, γ, hγ, hγ0, hl⟩
      obtain ⟨z, rfl⟩ := (hlev x).1 hx
      obtain rfl := hcurve z γ hγ hγ0
      exact ⟨z, m.mem_reverse_comingFrom_collar_iff.2 hl, rfl⟩

end HeegaardFlow.MiddleSurface

/-- Two maximal cut systems of a surface are the diagram of a gradient-like flow: on a smooth
splitting of a closed oriented manifold, along a positive collar of the surface. -/
theorem CutVertex.exists_flowDiagram {g : ℕ} {F : ClosedOrientedManifold 2}
    [ConnectedSpace F.carrier] (a b : CutVertex g F.carrier) :
    ∃ (M : ClosedOrientedManifold 3) (H₁ H₂ : Set M.carrier) (C : F.carrier × ℝ → M.carrier),
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C ∧ Injective C ∧
      IsOrientationPreserving (F.orientation.prod ManifoldOrientation.real) M.orientation C ∧
      (∀ p t, C (p, t) ∈ H₁ ↔ t ≤ 0) ∧ (∀ p t, C (p, t) ∈ H₂ ↔ 0 ≤ t) ∧
      (range fun p => C (p, 0)) = H₁ ∩ H₂ ∧
      Manifold3.IsSmoothHeegaardSplitting g H₁ H₂ ∧
      ∀ α β : Fin g → Circle → F.carrier, (∀ i, range (α i) = (a.curve i).range) →
        (∀ i, range (β i) = (b.curve i).range) →
        Export.IsDiagramOfFlow H₁ H₂ (fun i z => C (α i z, 0)) (fun i z => C (β i z, 0)) := by
  obtain ⟨M, N, φ₀, hφ₀, rfl, ⟨e, he⟩, ⟨e', he'⟩⟩ := a.exists_splittingNode b
  obtain ⟨f, hf, hg, hval, hcrit⟩ := N.middle.exists_isSelfIndexing
  obtain ⟨τ, hτ, hlevel⟩ := N.middle.exists_levelTime hf hg hval
  obtain ⟨m, ψ, hψ, hm, hcoming⟩ := N.middle.exists_shift hτ
  let φ := φ₀.trans ψ
  have hφ : IsOrientationPreserving F.orientation m.surface.orientation φ :=
    hψ.comp hφ₀ (ψ.mdifferentiable (by simp)) (φ₀.mdifferentiable (by simp))
  let C : F.carrier × ℝ → M.carrier := m.collar ∘ Prod.map φ id
  have hP : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (Prod.map φ (id : ℝ → ℝ)) :=
    (φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph
  have hlev : f ⁻¹' {3 / 2} = range fun p => m.collar (p, 0) := by
    rw [hlevel, ← ψ.surjective.range_comp fun p => m.collar (p, 0)]
    exact congrArg range (funext fun p => (hm p).symm)
  refine ⟨M, closure m.lowSide, m.lowSideᶜ, C, m.isLocalDiffeomorph.comp hP,
    m.injective.comp (φ.injective.prodMap injective_id),
    IsOrientationPreserving.comp (o' := m.surface.orientation.prod ManifoldOrientation.real)
      m.preservesOrientation
      (hφ.prodMap (isOrientationPreserving_id _) (φ.mdifferentiable (by simp)) mdifferentiable_id)
      (m.isLocalDiffeomorph.mdifferentiable (by simp)) (hP.mdifferentiable (by simp)),
    fun p t => Bridge.collar_mem_closure_lowSide_iff m (φ p) t, fun p t => ?_, ?_,
    Bridge.isSmoothHeegaardSplitting_node ⟨N.flow, m⟩, fun α β hα hβ => ?_⟩
  · show m.collar (φ p, t) ∈ _ ↔ _
    rw [mem_compl_iff, Bridge.collar_mem_lowSide_iff, not_lt]
  · rw [Bridge.closure_lowSide_inter_compl, m.closure_lowSide.1, prod_singleton, image_image,
      image_univ, ← φ.surjective.range_comp]
    rfl
  refine m.isDiagramOfFlow hf hg hval hcrit hlev e e' (fun i => ?_) fun i => ?_
  · rw [(hcoming _).1, he, ← hα, ← range_comp, ← range_comp, ← range_comp]
    rfl
  · rw [(hcoming _).2, he', ← hβ, ← range_comp, ← range_comp, ← range_comp]
    rfl

end Canon

namespace Surface

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ}

/-- Two systems of `g` disjoint smooth circles with connected complements on a closed oriented
surface of genus `g` are the diagram of a gradient-like flow on a smooth splitting of a closed
oriented connected manifold, along a positive collar of the surface. -/
theorem ClosedOriented.exists_flowDiagram (Sg : ClosedOriented S g)
    {α β : Fin g → Circle → S}
    (hα : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (α i))
    (hαd : Pairwise fun i j => Disjoint (range (α i)) (range (α j)))
    (hαc : IsConnected (⋃ i, range (α i))ᶜ)
    (hβ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (β i))
    (hβd : Pairwise fun i j => Disjoint (range (β i)) (range (β j)))
    (hβc : IsConnected (⋃ i, range (β i))ᶜ) :
    ∃ (M : Canon.ClosedOrientedManifold 3) (H₁ H₂ : Set M.carrier) (C : S × ℝ → M.carrier),
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C ∧ Injective C ∧
      (Sg.orientation.prod Manifold3.realLineOrientation).Preserves
        (Manifold.Orientation.ofOther M.orientation) C ∧
      (∀ p t, C (p, t) ∈ H₁ ↔ t ≤ 0) ∧ (∀ p t, C (p, t) ∈ H₂ ↔ 0 ≤ t) ∧
      (range fun p => C (p, 0)) = H₁ ∩ H₂ ∧
      Manifold3.IsSmoothHeegaardSplitting g H₁ H₂ ∧ ConnectedSpace M.carrier ∧
      Export.IsDiagramOfFlow H₁ H₂ (fun i z => C (α i z, 0)) (fun i z => C (β i z, 0)) := by
  obtain ⟨T, Φ, hΦ, hT⟩ := Sg.exists_model_other
  have : ConnectedSpace S := Sg.isOfType.connectedSpace
  have : ConnectedSpace T.carrier := Φ.surjective.connectedSpace Φ.continuous
  obtain ⟨x, hx⟩ := exists_cutVertex_of_circles hT Φ hα hαd hαc
  obtain ⟨y, hy⟩ := exists_cutVertex_of_circles hT Φ hβ hβd hβc
  obtain ⟨M, H₁, H₂, C, hC, hinj, hor, h₁, h₂, hr, hs, hflow⟩ := x.exists_flowDiagram y
  let Q : (S × ℝ) ≃ₘ^∞⟮(𝓡 2).prod 𝓘(ℝ), (𝓡 2).prod 𝓘(ℝ)⟯ (T.carrier × ℝ) :=
    Φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)
  have hQ : (Sg.orientation.prod Manifold3.realLineOrientation).Preserves
      ((Manifold.Orientation.ofOther T.orientation).prod Manifold3.realLineOrientation) Q :=
    Manifold.Orientation.Preserves.prodMap hΦ
      (fun x => Manifold.Orientation.preservesAt_id _ x) (Φ.mdifferentiable (by simp))
      mdifferentiable_id
  have hor' : ((Manifold.Orientation.ofOther T.orientation).prod
      Manifold3.realLineOrientation).Preserves (Manifold.Orientation.ofOther M.orientation) C := by
    rw [← Manifold.Orientation.preserves_toOther_iff, Manifold.Orientation.toOther_prod,
      Manifold.Orientation.toOther_realLine, Manifold.Orientation.toOther_ofOther,
      Manifold.Orientation.toOther_ofOther]
    exact hor
  refine ⟨M, H₁, H₂, C ∘ Q, (Diffeomorph.isLocalDiffeomorph_comp_diffeomorph_iff Q).2 hC,
    hinj.comp Q.injective, fun q => ?_, fun p t => h₁ (Φ p) t, fun p t => h₂ (Φ p) t, ?_, hs,
    Manifold3.IsHeegaardSplitting.connectedSpace (Bridge.isHeegaardSplitting_of_smooth hs),
    hflow (fun i => Φ ∘ α i) (fun i => Φ ∘ β i) (fun i => ?_) fun i => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (hor' _) (hQ q)
      (hC.mdifferentiable (by simp) _) (Q.mdifferentiable (by simp) _)
  · exact ((Φ.surjective.range_comp fun p => C (p, 0))).trans hr
  · rw [range_comp, hx]
  · rw [range_comp, hy]

end Surface

end
