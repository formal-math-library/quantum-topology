/-
Lemmas only: tests of loops of frames on the zero section and the shifted conormal of a knot.
-/
import Canon.Lemmas.BareCurves.IncludeSurface
import Canon.Lemmas.BareCurves.Linear.SpinTest
import Canon.Lemmas.BareCurves.PhaseBrane
import Canon.Lemmas.BareCurves.Value.Brane
import Canon.Lemmas.Manifold.FramePush
import Canon.Lemmas.Manifold.SpinTransport
import Canon.Lemmas.FurtherProofs.SkeinCount.UpwardField
import Canon.Lemmas.Skein.CoreTube

/-!
# Tests of loops of frames on parts of a threefold

A test of loops of frames can be pulled back along a map that preserves the orientation.  The
thickened disc and the thickened ring have a map to the thickened ring, which moves the disc into
the ring.  So a spin structure on the ring gives a test on both parts.  On the disc, where loops are
contractible, all spin structures give the same test.

## Main results

* `BareCurves.IsSpinTest.comp_pushMap`: tests of loops of frames can be pulled back.
* `BareCurves.exists_isSpinTest_phaseRegion`: a spin structure on the ring as a test on both parts.
-/

open Homfly (shadow Annulus.region)
open Homfly.Annulus (mem_interior_region)
open Manifold Set SkeinCount
open scoped ContDiff Topology

noncomputable section

namespace BareCurves

section Tests

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] {o' : Orientation (𝓡 3) M'}
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop} {ψ : M' → M}

/-- Tests of loops of frames can be pulled back. -/
theorem IsSpinTest.comp_pushMap (h : IsSpinTest closes) {n : WithTop ℕ∞}
    (hψ : ContMDiff (𝓡 3) (𝓡 3) n ψ) (ho : o'.Preserves o ψ) (hn : 1 ≤ n := by simp) :
    IsSpinTest fun c : C(Circle, OrientedFrameBundle o') =>
      closes ((OrientedFrameBundle.pushMap ho (hψ.of_le hn) rfl).comp c) := by
  set P := OrientedFrameBundle.pushMap ho (hψ.of_le hn) rfl
  obtain ⟨s, h1, h2, h3⟩ := h.exists_pathSign
  refine ⟨⟨fun x y γ => s _ _ (γ.map P.continuous), fun x y γ γ' H => h1 _ _ _ _ (H.map P),
    fun x y z γ γ' => ?_, fun c => h3 _⟩, fun c c' H => h.of_homotopic _ _ (.comp (.refl P) H),
    fun c k => h.pow _ k, fun c c' k hc => h.turn _ _ k fun z => ?_⟩
  · exact (congrArg _ (Path.map_trans γ γ' P.continuous)).trans (h2 _ _ _ _ _)
  · have h12 : finCongr finrank_euclideanSpace_fin.symm (1 : Fin 3) ≠
        finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm (2 : Fin 3) := by
      simp
    have hz : c' z = OrientedFrameBundle.rotationLoop (c z) _ _ h12 (z ^ k) := Subtype.ext (hc z)
    change (P (c' z)).1 = _
    rw [hz]
    exact congrArg Subtype.val (DFunLike.congr_fun (OrientedFrameBundle.pushMap_comp_rotationLoop
      (hf := ho) (hc := hψ.of_le hn) (h := rfl) (c z) h12) (z ^ k))

variable [ConnectedSpace M] {p₀ p₁ : OrientedFrameBundle o}

/-- A loop of frames passes the test of a spin structure if its class has the value one. -/
theorem spinTest_iff (𝔰 : SpinStructureB o p₀) {c : C(Circle, OrientedFrameBundle o)}
    {g : FundamentalGroup (OrientedFrameBundle o) p₀} (hg : FundamentalGroup.RepresentsLoop g c) :
    spinTest 𝔰 c ↔ 𝔰.1 g = 1 :=
  ⟨fun h => h _ hg, fun h _ hg' => (hg'.map_eq 𝔰.1 hg).trans h⟩

/-- Over a contractible loop all spin structures give the same test. -/
theorem spinTest_iff_of_nullhomotopic (𝔰 : SpinStructureB o p₀) (𝔰' : SpinStructureB o p₁)
    {c : C(Circle, OrientedFrameBundle o)}
    (hc : (OrientedFrameBundle.proj.comp c).Nullhomotopic) : spinTest 𝔰 c ↔ spinTest 𝔰' c := by
  have : PathConnectedSpace (OrientedFrameBundle o) :=
    { nonempty := ⟨p₀⟩, joined := OrientedFrameBundle.joined }
  obtain ⟨γ⟩ := OrientedFrameBundle.joined p₁ p₀
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop p₀ c
  obtain ⟨x, hx⟩ := hc
  rw [spinTest_iff 𝔰 hg, spinTest_iff 𝔰'
    ((FundamentalGroup.representsLoop_mulEquivOfPath_iff γ.symm).2 hg),
    𝔰.apply_eq_of_map_proj_eq_one (𝔰'.transport γ) ((FundamentalGroup.representsLoop_const_iff x).1
      ((hg.map _).of_homotopic hx)).2]
  rfl

end Tests

/-- Three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The thickened disc is moved into the thickened ring, and the thickened ring stays. -/
private theorem exists_retraction (h : thickening Annulus.region ≤ thickening phaseRegion) :
    ∃ ρ : thickening phaseRegion → thickening Annulus.region, ContMDiff (𝓡 3) (𝓡 3) ∞ ρ ∧
      (thickeningOrientation phaseRegion).Preserves (thickeningOrientation Annulus.region) ρ ∧
      ∀ m, ρ (includeSurface h m) = m := by
  let φ : E3 → E3 := fun p => p + (3 / 2 * Real.smoothTransition (4 / 3 * (1 - ‖shadow p‖ ^ 2))) •
    EuclideanSpace.single 0 1
  have hsq : ∀ p, ‖shadow p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := fun p => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [shadow]
    ring
  have hφ : ContDiff ℝ ∞ φ := by
    simp only [φ, hsq]
    exact contDiff_id.add ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (by fun_prop))).smul contDiff_const)
  have hdisc : ∀ p, ‖shadow p‖ < 1 / 2 → φ p = p + (3 / 2 : ℝ) • EuclideanSpace.single 0 1 := by
    intro p hp
    have h1 : (1 : ℝ) ≤ 4 / 3 * (1 - ‖shadow p‖ ^ 2) := by nlinarith [norm_nonneg (shadow p)]
    simp [φ, Real.smoothTransition.one_of_one_le h1]
  have hring : ∀ p, 1 < ‖shadow p‖ → φ p = p := fun p hp => by
    have h1 : 4 / 3 * (1 - ‖shadow p‖ ^ 2) ≤ 0 := by nlinarith
    simp [φ, Real.smoothTransition.zero_of_nonpos h1]
  have hcases : ∀ m : thickening phaseRegion, ‖shadow m.1‖ < 1 / 2 ∨ ‖shadow m.1‖ ∈ Ioo 1 2 :=
    fun m => (interior_subset m.2 : shadow m.1 ∈ phaseRegion)
  have hmem : ∀ m : thickening phaseRegion, φ m.1 ∈ thickening Annulus.region := fun m => by
    refine mem_interior_region.2 ?_
    obtain hm | hm := hcases m
    · have h1 : shadow (φ m.1) = shadow m.1 + (3 / 2 : ℝ) := by
        rw [hdisc _ hm]
        apply Complex.ext <;> simp [shadow]
      have h2 : ‖((3 / 2 : ℝ) : ℂ)‖ = 3 / 2 := by simp
      rw [h1]
      have h3 := norm_add_le (shadow m.1) (3 / 2 : ℝ)
      have h4 := norm_sub_le (shadow m.1 + (3 / 2 : ℝ)) (shadow m.1)
      rw [add_sub_cancel_left] at h4
      constructor <;> linarith
    · rwa [hring _ hm.1]
  have hcont : Continuous fun p : E3 => ‖shadow p‖ := by
    have h1 : (fun p : E3 => ‖shadow p‖) = fun p => √(p 0 ^ 2 + p 1 ^ 2) := funext fun p => by
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [h1]
    fun_prop
  refine ⟨fun m => ⟨φ m.1, hmem m⟩, contMDiff_opens_iff.2 (hφ.contMDiff.comp contMDiff_subtype_val),
    Orientation.preserves_restrictOpens_of_eq (hφ.contMDiff.of_le (by simp)) (fun m => ?_)
    fun _ => rfl, fun m => Subtype.ext (hring _ (mem_interior_region.1 m.2).1)⟩
  obtain hm | hm := hcases m
  · refine (Skein.CoreTube.preservesAt_add_const ((3 / 2 : ℝ) • EuclideanSpace.single 0 1)
      m.1).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hm] with p hp
    exact (hdisc p hp).symm
  · refine (Orientation.preservesAt_id _ _).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hm.1] with p hp
    exact (hring p hp).symm

/-- A spin structure on the thickened ring gives a test of loops of frames for the thickened disc
and the thickened ring, and over the disc the test does not depend on the spin structure. -/
theorem exists_isSpinTest_phaseRegion (h : thickening Annulus.region ≤ thickening phaseRegion) :
    ∃ closes₀ : C(Circle, OrientedFrameBundle (thickeningOrientation phaseRegion)) → Prop,
      ∀ {p₀ : OrientedFrameBundle (thickeningOrientation Annulus.region)}
        (𝔰 : SpinStructureB _ p₀),
        ∃ closes : C(Circle, OrientedFrameBundle (thickeningOrientation phaseRegion)) → Prop,
          IsSpinTest closes ∧
          (∀ c, (∀ z, phasePart (c z).1.1 = 0) → (closes c ↔ closes₀ c)) ∧
          ∀ c, closes ((OrientedFrameBundle.pushMap (preserves_includeSurface h).2
            ((preserves_includeSurface h).1.of_le (by simp)) rfl).comp c) ↔ spinTest 𝔰 c := by
  obtain ⟨ρ, hρ, hρo, hring⟩ := exists_retraction h
  obtain ⟨p₁, ⟨𝔰₁⟩⟩ := exists_spinStructure_thickening Annulus.region
  let P := OrientedFrameBundle.pushMap hρo (hρ.of_le (by simp)) rfl
  refine ⟨fun c => spinTest 𝔰₁ (P.comp c), fun {p₀} 𝔰 => ⟨fun c => spinTest 𝔰 (P.comp c),
    (isSpinTest_spinStructure 𝔰).comp_pushMap hρ hρo, fun c hc =>
    spinTest_iff_of_nullhomotopic 𝔰 𝔰₁ ?_, fun c => ?_⟩⟩
  · let D : Set E3 := shadow ⁻¹' Metric.ball 0 (1 / 2)
    have hD : Convex ℝ D := (convex_ball 0 _).is_linear_preimage
      ⟨fun _ _ => Complex.ext (by simp [shadow]) (by simp [shadow]),
        fun _ _ => Complex.ext (by simp [shadow]) (by simp [shadow])⟩
    have hz : ∀ z, (c z).1.1.1 ∈ D := fun z => by
      have h1 : ‖shadow (c z).1.1.1‖ < 3 / 4 := by
        by_contra h1
        simpa [phasePart, h1] using hc z
      have h2 : shadow (c z).1.1.1 ∈ phaseRegion := interior_subset (c z).1.1.2
      exact mem_ball_zero_iff.2 (h2.resolve_right fun h3 => by linarith [h3.1])
    have hsub : Metric.ball (0 : ℂ) (1 / 2) ⊆ phaseRegion := fun w hw =>
      Or.inl (mem_ball_zero_iff.1 hw)
    have := hD.contractibleSpace ⟨_, hz 1⟩
    exact ((id_nullhomotopic D).comp_right ⟨fun p => ρ ⟨p, interior_maximal hsub
      Metric.isOpen_ball p.2⟩, hρ.continuous.comp (by fun_prop)⟩).comp_left
        ⟨fun z => ⟨_, hz z⟩, by fun_prop⟩
  · refine iff_of_eq (congrArg (spinTest 𝔰) (ContinuousMap.ext fun z =>
      OrientedFrameBundle.eq_of_forall_vec_eq _ _ (hring _) fun i => ?_))
    have key : ∀ g : thickening Annulus.region → thickening Annulus.region, g = id →
        ∀ D : E3 →L[ℝ] E3, HasMFDerivAt (𝓡 3) (𝓡 3) g (c z).1.1 D → D = .id ℝ E3 := by
      rintro _ rfl D hD
      exact hasMFDerivAt_unique hD (hasMFDerivAt_id _)
    obtain ⟨hj, hjo⟩ := preserves_includeSurface h
    have h1 := (hρ.mdifferentiable (by simp) (includeSurface h (c z).1.1)).hasMFDerivAt.comp _
      (hj.mdifferentiable (by simp) (c z).1.1).hasMFDerivAt
    refine (OrientedFrameBundle.vec_pushMap (hf := hρo) (hc := hρ.of_le (by simp)) (h := rfl) _
      i).trans (Eq.trans (congrArg (mfderiv (𝓡 3) (𝓡 3) ρ (includeSurface h (c z).1.1))
        (OrientedFrameBundle.vec_pushMap (hf := hjo) (hc := hj.of_le (by simp)) (h := rfl) (c z) i))
      (DFunLike.congr_fun (key _ (funext hring) _ h1) (OrientedFrameBundle.vec (c z) i)))

end BareCurves
