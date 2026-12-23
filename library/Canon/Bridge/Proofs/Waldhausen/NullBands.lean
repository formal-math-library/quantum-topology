/-
Null bands carried along maps and homotopies, rims of disc systems and layers turned over.
-/
import Canon.Bridge.Proofs.Waldhausen.BandOfCurve
import Canon.Bridge.Proofs.Waldhausen.DiscSystem
import Canon.Bridge.Proofs.Waldhausen.Layer
import Canon.Bridge.Proofs.Waldhausen.LayerMoves
import Canon.Bridge.Proofs.Waldhausen.LevelDiscs
import Canon.Lemmas.Manifold3.Sweep.SpansIn

/-!
# Null bands

A band is essential exactly when it is not null in its surface.  Null bands are carried along maps
and along homotopies in the target set, and being null depends on the core alone.  The rim of a
disc of a system is the core of a band null in the disc.  In a layer, compressing discs of the
first boundary in the lower part give essential bands.

## Main results

* `WaldhausenSphere.Band.isEssential_iff`, `WaldhausenSphere.Band.IsNullIn.of_map`,
  `WaldhausenSphere.Band.IsNullIn.of_core_eq`.
* `WaldhausenSphere.DiscSystem.exists_rimBand`.
* `WaldhausenSphere.HasPair.of_neg`, `WaldhausenSphere.IsLayer.injectsIn_lower_of_bands`.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise Manifold3.Sweep
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

namespace Band

variable {h h' : N → ℝ} {A B : Set N}

/-- The core is carried by the parametrisation. -/
theorem continuousOn_sphere (a : Band h) : ContinuousOn a.toFun (sphere 0 1) :=
  a.contMDiffOn.continuousOn.mono fun _ hz => norm_mem (mem_sphere_zero_iff_norm.1 hz)

/-- A band is essential exactly when it is not null in the surface. -/
theorem isEssential_iff (a : Band h) : a.IsEssential ↔ ¬ a.IsNullIn {x | h x = 0} :=
  not_congr (a.isNullIn_iff_nullhomotopic Subset.rfl).symm

/-- A map carries a null band to a null band. -/
theorem IsNullIn.of_map {a : Band h} {b : Band h'} {φ : N → N} (ha : a.IsNullIn A)
    (hφ : ContinuousOn φ A) (hAB : MapsTo φ A B)
    (hab : ∀ z ∈ sphere (0 : ℂ) 1, φ (a.toFun z) = b.toFun z) : b.IsNullIn B :=
  (SpansIn.map ha hφ hAB).congr hab

/-- Being null depends on the core alone. -/
theorem IsNullIn.of_core_eq [T2Space N] {a : Band h} {b : Band h'} (ha : a.IsNullIn A)
    (hab : b.core = a.core) : b.IsNullIn A :=
  SpansIn.of_image_subset ha a.continuousOn_sphere
    (a.injOn.mono fun _ hz => norm_mem (mem_sphere_zero_iff_norm.1 hz)) b.continuousOn_sphere
    hab.subset

/-- Bands joined by a homotopy in a set are null there together. -/
theorem isNullIn_iff_of_homotopy {a : Band h} {b : Band h'} {H : ℝ × N → N} (hH : Continuous H)
    (h0 : ∀ x, H (0, x) = x) (h1 : ∀ z ∈ sphere (0 : ℂ) 1, H (1, a.toFun z) = b.toFun z)
    (hB : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ sphere (0 : ℂ) 1, H (s, a.toFun z) ∈ B) :
    a.IsNullIn B ↔ b.IsNullIn B := by
  have hc : ∀ φ : ℝ → ℝ, Continuous φ → ContinuousOn (fun p : ℝ × ℂ => H (φ p.1, a.toFun p.2))
      (Icc (0 : ℝ) 1 ×ˢ sphere 0 1) := fun φ hφ =>
    hH.comp_continuousOn ((hφ.comp continuous_fst).continuousOn.prodMk
      (a.continuousOn_sphere.comp continuousOn_snd fun _ hp => hp.2))
  refine ⟨fun ha => SpansIn.of_homotopy ha (hc id continuous_id)
    (fun p hp => hB _ hp.1 _ hp.2) (fun z _ => h0 _) h1,
    fun hb => SpansIn.of_homotopy hb (hc (fun s => 1 - s) (continuous_const.sub continuous_id))
      (fun p hp => hB _ ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩ _ hp.2)
      (fun z hz => by simp [h1 z hz]) fun z _ => by simp [h0]⟩

/-- A band with the curve of an essential one and a surface with fewer points is essential. -/
theorem IsEssential.of_eqOn {a : Band h} {b : Band h'} (ha : a.IsEssential)
    (hsub : ∀ x, h' x = 0 → h x = 0) (hab : EqOn a.toFun b.toFun (sphere 0 1)) :
    b.IsEssential :=
  b.isEssential_iff.2 fun hb =>
    a.isEssential_iff.1 ha ((IsNullIn.congr hb hab.symm).mono hsub)

end Band

namespace DiscSystem

variable {h : N → ℝ} (D : DiscSystem h)

/-- The rim of a disc is the core of a band null in the disc. -/
theorem exists_rimBand (i : Fin D.card) :
    ∃ a : Band h, (∀ z ∈ sphere (0 : ℂ) 1, a.toFun z = D.chart i (z, 0)) ∧
      a.core = D.rim i ∧ a.IsNullIn (D.disc i) := by
  set e := D.chart i
  set τ := D.height i
  set u : ℂ → ℂ × ℝ := fun z => (‖z‖⁻¹ • z, ‖z‖ - 1)
  set W : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ - 1 ∈ Ioo (-τ) τ}
  have hu1 : ∀ z ∈ W, ‖(u z).1‖ = 1 := fun z hz => norm_smul_inv_norm (𝕜 := ℝ) hz.1
  have hsl : ∀ z ∈ W, u z ∈ slab τ := fun z hz =>
    ⟨mem_closedBall_zero_iff.2 (by linarith [hu1 z hz, D.height_pos i]), hz.2.1.le, hz.2.2.le⟩
  have hsrc : ∀ z ∈ W, u z ∈ e.source := fun z hz => D.slab_subset i (hsl z hz)
  have hus : ∀ z ∈ W, ContDiffAt ℝ ∞ u z := fun z hz =>
    ((((contDiffAt_norm ℝ hz.1).inv (norm_ne_zero_iff.2 hz.1)).smul contDiffAt_id).prodMk
      ((contDiffAt_norm ℝ hz.1).sub contDiffAt_const))
  have hret : ∀ z ∈ W, (1 + (u z).2) • (u z).1 = z := fun z hz => by
    simp only [u, add_sub_cancel, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz.1), one_smul]
  have hW : IsOpen W :=
    isOpen_ne.inter (isOpen_Ioo.preimage (continuous_norm.sub continuous_const))
  have hsph : ∀ z ∈ sphere (0 : ℂ) 1, z ∈ W ∧ u z = (z, 0) := fun z hz => by
    have h1 := mem_sphere_zero_iff_norm.1 hz
    refine ⟨⟨fun h0 => by simp [h0] at h1, by simpa [h1] using D.height_pos i⟩, by simp [u, h1]⟩
  obtain ⟨a, ha, -⟩ := Band.exists_of_nhds (h := h) (f := fun z => e (u z)) hW
    (fun z hz => (hsph z hz).1)
    (fun z hz => ((D.isMeridianChart i).contMDiffOn.contMDiffAt
      (e.open_source.mem_nhds (hsrc z hz))).comp z (hus z hz).contMDiffAt |>.contMDiffWithinAt)
    (fun z hz w hw hzw => by
      rw [← hret z hz, ← hret w hw, e.injOn (hsrc z hz) (hsrc w hw) hzw])
    (fun z hz => by
      refine ⟨fun x => (1 + (e.symm x).2) • (e.symm x).1, ?_, ?_⟩
      · have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm (e (u z)) :=
          (D.isMeridianChart i).contMDiffOn_symm.contMDiffAt
            (e.open_target.mem_nhds (e.map_source (hsrc z hz)))
        exact (((contDiff_const.add contDiff_snd).smul contDiff_fst :
          ContDiff ℝ ∞ fun p : ℂ × ℝ => (1 + p.2) • p.1).contMDiff.contMDiffAt).comp _ h1
      · filter_upwards [hW.mem_nhds hz] with v hv
        simp only [e.left_inv (hsrc v hv), hret v hv])
    fun z hz => ((D.isMeridianChart i).eq_zero_iff _ (hsrc z hz)).2 (hu1 z hz)
  have ha' : ∀ z ∈ sphere (0 : ℂ) 1, a.toFun z = e (z, 0) := fun z hz =>
    (ha hz).trans (congrArg e (hsph z hz).2)
  refine ⟨a, ha', image_congr ha', fun z => e (z, 0), ?_, fun z hz => mem_image_of_mem _ hz,
    fun z hz => (ha' z hz).symm⟩
  exact e.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
    fun z hz => D.disc_subset_source (mem_closedBall_zero_iff.1 hz)

end DiscSystem

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Injectivity passes to smaller sets. -/
theorem InjectsIn.mono {f : N → ℝ} {A B : Set N} (hf : InjectsIn f B) (hAB : A ⊆ B) :
    InjectsIn f A := fun F γ hF hFA hγF => hf F γ hF (hFA.mono_right hAB) hγF

variable {f₀ h f₂ : N → ℝ}

/-- A pair of the layer turned over is a pair of the layer. -/
theorem HasPair.of_neg (hp : HasPair (fun x => -f₂ x) (fun x => -h x) fun x => -f₀ x) :
    HasPair f₀ h f₂ := by
  obtain ⟨a, b, ha, hb, ha', hb', hab⟩ := hp
  rw [lower_neg] at ha'
  rw [upper_neg] at hb'
  obtain ⟨a₁, ha₁, -⟩ := a.exists_of_isOpen (h' := h) isOpen_univ (subset_univ _)
    fun x _ hx => neg_eq_zero.1 hx
  obtain ⟨b₁, hb₁, -⟩ := b.exists_of_isOpen (h' := h) isOpen_univ (subset_univ _)
    fun x _ hx => neg_eq_zero.1 hx
  refine ⟨b₁, a₁, hb.of_eqOn (fun x hx => neg_eq_zero.2 hx) hb₁.symm,
    ha.of_eqOn (fun x hx => neg_eq_zero.2 hx) ha₁.symm, hb'.congr hb₁.symm, ha'.congr ha₁.symm, ?_⟩
  rwa [← Band.core_congr b b₁ hb₁.symm, ← Band.core_congr a a₁ ha₁.symm, disjoint_comm]

/-- The first boundary of a layer injects in the lower part when each band of it that is null
there is inessential. -/
theorem IsLayer.injectsIn_lower_of_bands [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N]
    (hl : IsLayer f₀ h f₂)
    (hb : ∀ a : Band f₀, a.IsNullIn (lower f₀ h) → ¬ a.IsEssential) :
    InjectsIn f₀ (lower f₀ h) := by
  intro F γ hF hFA hγF
  by_contra hγ
  set H : N → ℝ := fun x => -(f₀ x * h x)
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H := (hl.contMDiff₀.mul hl.contMDiff).neg
  have hreg := mfderiv_neg_mul_ne_zero hl.contMDiff₀ hl.contMDiff hl.regular₀ hl.regular
    hl.pos_of_nonneg₀
  have hsub : ∀ x, f₀ x = 0 → H x = 0 := fun x hx => by simp [H, hx]
  have hclosed : IsClosed {x | H x = 0 ∧ f₀ x ≠ 0} := by
    rw [show {x | H x = 0 ∧ f₀ x ≠ 0} = {x | h x = 0} from ?_]
    · exact isClosed_eq hl.contMDiff.continuous continuous_const
    ext x
    exact ⟨fun hx => (mul_eq_zero.1 (neg_eq_zero.1 hx.1)).resolve_left hx.2,
      fun (hx : h x = 0) => ⟨by simp [H, hx], fun h' => (hl.pos_of_nonneg₀ x h'.ge).ne' hx⟩⟩
  obtain ⟨D⟩ := exists_levelDisc (H := H) (h := f₀) hH hreg hl.contMDiff₀.continuous hsub hclosed
    isOpen_univ hF (fun z hz => (nonneg_neg_mul_iff hl.pos_of_nonneg₀ _).2 (hFA hz))
    (fun z hz => ⟨by rw [← hγF ⟨z, hz⟩]; exact (γ ⟨z, hz⟩).2, mem_univ _⟩)
    fun ⟨G, hG, hGS, hGF⟩ => hγ ((nullhomotopic_iff_exists_disc (Z := {x | f₀ x = 0}) γ).2
      ⟨G, hG, hGS, fun u => (hGF u.2).trans (hγF u).symm⟩)
  obtain ⟨a, ha, haA, -⟩ := D.exists_band hH hreg hsub hclosed isOpen_univ
  exact hb a (haA.mono fun x hx => (nonneg_neg_mul_iff hl.pos_of_nonneg₀ x).1 hx) ha

end WaldhausenSphere
