/-
Cylinders glued into the holes of annuli in a manifold.
-/
import Canon.Bridge.Proofs.Clasper.Model.ForthMaps
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Clasper.HopfClasp.Calculus
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Manifold.Orientation.Euclidean
import Canon.Other.Proofs.Lemmas.Manifold.Open.Gluing

/-!
# Filling the holes of annuli

An open part of a three-manifold which contains embedded thickened annuli gets a cylinder glued
into the hole of each of them, by a Hausdorff gluing of open sets.

## Main results

* `FiniteTypeFoundations.Slots.exists_leafGluing`: the filled manifold with its two kinds of
  inclusions.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Slots

open Clasper (SmoothPosAt)
open Clasper.ModelBridge (planeChart preservesAt_planeChart_comp)

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The orientation of the model `ℝ × ℂ` of the star charts. -/
private abbrev oStd : Manifold.Orientation 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex

variable {M : Type} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The retraction to a nonempty open subset which is smooth and positive on it. -/
theorem exists_pieceLift (U : TopologicalSpace.Opens M) [Nonempty U] :
    ∃ ι : M → U, (∀ x : U, ι x = x) ∧ ∀ x ∈ U, ContMDiffAt (𝓡 3) (𝓡 3) ∞ ι x ∧
      o.PreservesAt (o.restrictOpens U) ι x := by
  classical
  let ι : M → U := fun x => if h : x ∈ U then ⟨x, h⟩ else Classical.arbitrary U
  have hι : ∀ x : U, ι x = x := fun x => by simp [ι]
  refine ⟨ι, hι, fun x hx => ?_⟩
  have hd : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ι x := by
    have h : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (ι ∘ Subtype.val) (⟨x, hx⟩ : U) := by
      rw [show ι ∘ Subtype.val = (id : U → U) from funext hι]
      exact contMDiffAt_id
    exact contMDiffAt_subtype_iff.1 h
  refine ⟨hd, Manifold.Orientation.PreservesAt.of_comp_right (w := (⟨x, hx⟩ : U))
    (Manifold.Orientation.restrictOpens_preserves o U _) ?_ (hd.mdifferentiableAt (by simp))
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))⟩
  rw [show ι ∘ Subtype.val = (id : U → U) from funext hι]
  exact Manifold.Orientation.preservesAt_id _ _

/-- The inverse of the coordinates of space keeps the orientation. -/
theorem preservesAt_planeChart_symm (p : ℝ × ℂ) :
    oStd.PreservesAt (Manifold.Orientation.euclidean 3) planeChart.symm p := by
  have h := Manifold.Orientation.PreservesAt.of_comp_right (j := planeChart)
    (ψ := planeChart.symm) (w := planeChart.symm p)
    (preservesAt_planeChart_comp (g := id)
      ⟨ContinuousLinearMap.id ℝ V, hasFDerivAt_id _, by simp⟩)
    (o'' := Manifold.Orientation.euclidean 3) ?_
    (planeChart.symm.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    (planeChart.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
  · rwa [planeChart.apply_symm_apply] at h
  · rw [show planeChart.symm ∘ planeChart = (id : V → V) from
      funext planeChart.symm_apply_apply]
    exact Manifold.Orientation.preservesAt_id _ _

/-- **Cylinders glued into holes.**  Let `U` be open and let the maps `χ l` embed the open
thickened annuli `2/5 < ‖ζ‖ < 1` disjointly and positively into `U`, so that the parts
`‖ζ‖ < 19/20` stay away from each point of `U` outside all images.  Then a Hausdorff manifold is
made of a copy of `U` and of cylinders `R l`, which meet it in these annuli. -/
theorem exists_leafGluing [T2Space M] {nl : ℕ} [Nonempty (Fin nl)] (χ : Fin nl → ℝ × ℂ → M)
    (U : TopologicalSpace.Opens M)
    (hχ : ∀ l p, |p.1| < 1 → 2 / 5 < ‖p.2‖ → ‖p.2‖ < 1 → χ l p ∈ U ∧
      ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (χ l) p ∧ oStd.PreservesAt o (χ l) p)
    (hinj : ∀ l l' p p', |p.1| < 1 → 2 / 5 < ‖p.2‖ → ‖p.2‖ < 1 →
      |p'.1| < 1 → 2 / 5 < ‖p'.2‖ → ‖p'.2‖ < 1 → χ l p = χ l' p' → l = l' ∧ p = p')
    (hsep : ∀ a ∈ U, (∀ l p, |p.1| < 1 → 2 / 5 < ‖p.2‖ → ‖p.2‖ < 1 → χ l p ≠ a) →
      ∃ O ∈ 𝓝 a, ∀ l p, |p.1| < 1 → 2 / 5 < ‖p.2‖ → ‖p.2‖ < 19 / 20 → χ l p ∉ O) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : ChartedSpace V W)
      (_ : IsManifold (𝓡 3) ∞ W) (oW : Manifold.Orientation (𝓡 3) W) (ι : M → W)
      (R : Fin nl → ℝ × ℂ → W),
      (∀ a ∈ U, ContMDiffAt (𝓡 3) (𝓡 3) ∞ ι a ∧ o.PreservesAt oW ι a) ∧ InjOn ι U ∧
      (∀ l p, |p.1| < 1 → ‖p.2‖ < 1 →
        ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (R l) p ∧ oStd.PreservesAt oW (R l) p) ∧
      (∀ l l' p p', |p.1| < 1 → ‖p.2‖ < 1 → |p'.1| < 1 → ‖p'.2‖ < 1 →
        R l p = R l' p' → l = l' ∧ p = p') ∧
      (∀ a ∈ U, ∀ l p, |p.1| < 1 → ‖p.2‖ < 1 →
        (ι a = R l p ↔ 2 / 5 < ‖p.2‖ ∧ χ l p = a)) ∧
      ∀ x, (∃ a ∈ U, ι a = x) ∨
        ∃ l p, |p.1| < 1 ∧ ‖p.2‖ ≤ 2 / 5 ∧ R l p = x := by
  classical
  have hball : ∀ (l l' : Fin nl) (z : ℂ), ‖z - ((4 * (l : ℕ) : ℕ) : ℂ)‖ < 1 →
      ‖z - ((4 * (l' : ℕ) : ℕ) : ℂ)‖ < 1 → l = l' := fun l l' z h h' => by
    have e : ‖((((4 * l' : ℕ) : ℤ) - (4 * l : ℕ) : ℤ) : ℂ)‖ < 2 := by
      refine lt_of_le_of_lt (le_of_eq_of_le (congrArg norm (?_ : _ = (z - ((4 * (l : ℕ) : ℕ) : ℂ))
        - (z - ((4 * (l' : ℕ) : ℕ) : ℂ)))) (norm_sub_le _ _)) (by linarith)
      push_cast
      ring
    rw [Complex.norm_intCast] at e
    have e' : |((4 * l' : ℕ) : ℤ) - (4 * l : ℕ)| < 2 := by exact_mod_cast e
    rw [abs_lt] at e'
    exact Fin.ext (by omega)
  let sh : Fin nl → ℂ := fun l => ((4 * (l : ℕ) : ℕ) : ℂ)
  let B : TopologicalSpace.Opens V :=
    ⟨{x | ∃ l, |(planeChart x).1| < 1 ∧ ‖(planeChart x).2 - sh l‖ < 1}, by
      simp only [ofPred_exists]
      exact isOpen_iUnion fun l =>
        (isOpen_lt (continuous_abs.comp (continuous_fst.comp planeChart.continuous))
          continuous_const).inter (isOpen_lt ((continuous_snd.comp planeChart.continuous).sub
            continuous_const).norm continuous_const)⟩
  let emb : Fin nl → ℝ × ℂ → V := fun l p => planeChart.symm (p + (0, sh l))
  have hemb : ∀ l p, |p.1| < 1 → ‖p.2‖ < 1 → emb l p ∈ B := fun l p h h' => by
    refine ⟨l, ?_⟩
    simp only [emb, ContinuousLinearEquiv.apply_symm_apply]
    simpa using And.intro h h'
  have : Nonempty B := ⟨⟨_, hemb (Classical.arbitrary _) 0 (by simp) (by simp)⟩⟩
  choose lb hlb using fun b : B => b.2
  let loc : B → ℝ × ℂ := fun b => planeChart (b : V) - (0, sh (lb b))
  have hloc : ∀ b, |(loc b).1| < 1 ∧ ‖(loc b).2‖ < 1 := fun b => by
    simpa [loc] using hlb b
  have hlb' : ∀ l p (h : |p.1| < 1) (h' : ‖p.2‖ < 1),
      lb ⟨emb l p, hemb l p h h'⟩ = l ∧ loc ⟨emb l p, hemb l p h h'⟩ = p := fun l p h h' => by
    have h1 : lb ⟨emb l p, hemb l p h h'⟩ = l := by
      refine hball _ _ (planeChart (emb l p)).2 (hlb ⟨_, _⟩).2 ?_
      simp only [emb, sh, ContinuousLinearEquiv.apply_symm_apply, Prod.snd_add,
        add_sub_cancel_right]
      exact h'
    refine ⟨h1, ?_⟩
    simp only [loc, h1, emb, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel_right]
  have hbeq : ∀ b, emb (lb b) (loc b) = (b : V) := fun b => by
    simp only [emb, loc, sub_add_cancel, ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨ιB, hιB, hιBd⟩ :=
    exists_pieceLift (o := Manifold.Orientation.euclidean 3) B
  let R₀ : Fin nl → ℝ × ℂ → B := fun l p => ιB (emb l p)
  have hR₀ : ∀ l p, |p.1| < 1 → ‖p.2‖ < 1 →
      ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (R₀ l) p ∧
        oStd.PreservesAt ((Manifold.Orientation.euclidean 3).restrictOpens B) (R₀ l) p := by
    intro l p h h'
    have hS : SmoothPosAt (fun q : ℝ × ℂ => q + (0, sh l)) p :=
      ⟨contDiffAt_id.add contDiffAt_const, by
        rw [fderiv_add_const, fderiv_fun_id, ContinuousLinearMap.det, ContinuousLinearMap.coe_id,
          LinearMap.det_id]
        exact one_pos⟩
    have hc : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (emb l) p :=
      planeChart.symm.contDiff.contMDiff.contMDiffAt.comp p hS.contMDiffAt
    obtain ⟨hd, ho⟩ := hιBd _ (hemb l p h h')
    exact ⟨hd.comp p hc, Manifold.Orientation.PreservesAt.comp ho
      (Manifold.Orientation.PreservesAt.comp (preservesAt_planeChart_symm _) hS.preservesAt
        (planeChart.symm.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
        (hS.contMDiffAt.mdifferentiableAt (by simp)))
      (hd.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))⟩
  have hR₀eq : ∀ l p, |p.1| < 1 → ‖p.2‖ < 1 → (R₀ l p : V) = emb l p := fun l p h h' =>
    congrArg Subtype.val (hιB ⟨emb l p, hemb l p h h'⟩)
  have hR₀b : ∀ b, R₀ (lb b) (loc b) = b := fun b => by simp only [R₀, hbeq, hιB]
  have hR₀l : ∀ l p, |p.1| < 1 → ‖p.2‖ < 1 → lb (R₀ l p) = l ∧ loc (R₀ l p) = p := by
    intro l p h h'
    have : R₀ l p = ⟨emb l p, hemb l p h h'⟩ := Subtype.ext (hR₀eq l p h h')
    rw [this]
    exact hlb' l p h h'
  have : Nonempty U := ⟨⟨_, (hχ (Classical.arbitrary _) (0, 1 / 2) (by simp) (by norm_num)
    (by norm_num)).1⟩⟩
  obtain ⟨ιA, hιA, hιAd⟩ := exists_pieceLift (o := o) U
  -- the identification of the annuli
  let f : B → U := fun b => ιA (χ (lb b) (loc b))
  let s : Set B := {b | 2 / 5 < ‖(loc b).2‖}
  have hlocal : ∀ b, lb =ᶠ[𝓝 b] fun _ => lb b := fun b => by
    refine eventually_of_mem (((isOpen_lt ((continuous_snd.comp planeChart.continuous).sub
      continuous_const).norm continuous_const).preimage continuous_subtype_val).mem_nhds
        (hlb b).2) fun b' hb' => ?_
    exact hball _ _ _ (hlb b').2 hb'
  have hlocd : ∀ b, loc =ᶠ[𝓝 b] fun b' => planeChart (b' : V) - (0, sh (lb b)) := fun b =>
    (hlocal b).mono fun b' h => by simp only [loc, h]
  have hloccont : Continuous loc := continuous_iff_continuousAt.2 fun b =>
    ((planeChart.continuous.comp continuous_subtype_val).sub
      continuous_const).continuousAt.congr (hlocd b).symm
  have hs : IsOpen s := isOpen_lt continuous_const (continuous_snd.comp hloccont).norm
  have hglue : ∀ b ∈ s, χ (lb b) (loc b) ∈ U ∧ ContMDiffAt (𝓡 3) (𝓡 3) ∞ f b ∧
      ((Manifold.Orientation.euclidean 3).restrictOpens B).PreservesAt (o.restrictOpens U) f b := by
    intro b hb
    obtain ⟨h1, h2⟩ := hloc b
    obtain ⟨hU, hd, hor⟩ := hχ (lb b) _ h1 hb h2
    obtain ⟨hd', hor'⟩ := hιAd _ hU
    obtain ⟨hd₀, hor₀⟩ := hR₀ (lb b) (loc b) h1 h2
    have hfR : ∀ᶠ p in 𝓝 (loc b), f (R₀ (lb b) p) = (ιA ∘ χ (lb b)) p := by
      filter_upwards [(isOpen_lt (continuous_abs.comp continuous_fst)
        continuous_const).mem_nhds h1, (isOpen_lt continuous_snd.norm continuous_const).mem_nhds
        h2] with p hp hp'
      obtain ⟨e1, e2⟩ := hR₀l (lb b) p hp hp'
      simp only [f, e1, e2, comp_apply]
    have hfd : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f b := by
      have h := Manifold.contMDiffAt_of_comp_eventuallyEq_of_corners (φ := f) (by simp) hd₀
        (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt hor₀) (hd'.comp _ hd) hfR
      rwa [hR₀b] at h
    refine ⟨hU, hfd, ?_⟩
    have h := Manifold.Orientation.PreservesAt.of_comp_right (ψ := f) hor₀
      ((Manifold.Orientation.PreservesAt.comp hor' hor (hd'.mdifferentiableAt (by simp))
        (hd.mdifferentiableAt (by simp))).congr_of_eventuallyEq
          (hfR.mono fun _ e => e.symm))
      (by rw [hR₀b]; exact hfd.mdifferentiableAt (by simp)) (hd₀.mdifferentiableAt (by simp))
    rwa [hR₀b] at h
  have hfval : ∀ b ∈ s, (f b : M) = χ (lb b) (loc b) := fun b hb =>
    congrArg Subtype.val (hιA ⟨_, (hglue b hb).1⟩)
  have hfi : InjOn f s := fun b hb b' hb' e => by
    obtain ⟨e1, e2⟩ := hinj _ _ _ _ (hloc b).1 hb (hloc b).2 (hloc b').1 hb' (hloc b').2
      ((hfval b hb).symm.trans ((congrArg Subtype.val e).trans (hfval b' hb')))
    rw [← hR₀b b, ← hR₀b b', e1, e2]
  have hfl : ∀ b ∈ s, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f b := fun b hb => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hglue b hb).2.2)
    filter_upwards [hs.mem_nhds hb] with b' hb' using (hglue b' hb').2.1
  let Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) B U ∞ :=
    { toFun := f
      invFun := invFunOn f s
      source := s
      target := f '' s
      map_source' := fun x hx => mem_image_of_mem _ hx
      map_target' := fun _ hy => invFunOn_mem hy
      left_inv' := fun _ hx => hfi.leftInvOn_invFunOn hx
      right_inv' := fun _ hy => invFunOn_eq hy
      open_source := hs
      open_target := isOpen_iff_mem_nhds.2 <| by
        rintro _ ⟨b, hb, rfl⟩
        obtain ⟨Ψ, hbΨ, hΨ⟩ := hfl b hb
        have := Ψ.toOpenPartialHomeomorph.map_nhds_eq hbΨ
        rw [show f b = Ψ.toOpenPartialHomeomorph b from hΨ hbΨ, ← this]
        refine mem_map.2 ?_
        filter_upwards [hs.mem_nhds hb, Ψ.open_source.mem_nhds hbΨ] with b' h1 h2
        exact ⟨b', h1, hΨ h2⟩
      contMDiffOn_toFun := fun b hb => (hglue b hb).2.1.contMDiffWithinAt
      contMDiffOn_invFun := by
        rintro _ ⟨b, hb, rfl⟩
        obtain ⟨Ψ, hbΨ, hΨ⟩ := hfl b hb
        have hmem : f b ∈ Ψ.target := hΨ hbΨ ▸ Ψ.map_source hbΨ
        have hinv : Ψ.symm (f b) = b := by rw [hΨ hbΨ]; exact Ψ.left_inv hbΨ
        refine ((Ψ.symm.contMDiffOn.contMDiffAt
          (Ψ.open_target.mem_nhds hmem)).congr_of_eventuallyEq ?_).contMDiffWithinAt
        have hc := (Ψ.symm.toOpenPartialHomeomorph.continuousAt hmem).preimage_mem_nhds
          (show s ∈ 𝓝 (Ψ.symm (f b)) by
            rw [hinv]
            exact hs.mem_nhds hb)
        filter_upwards [hc, Ψ.open_target.mem_nhds hmem] with y hy hyt
        have hy' : f (Ψ.symm y) = y := (hΨ (Ψ.map_target hyt)).trans (Ψ.right_inv hyt)
        have hex : ∃ x ∈ s, f x = y := ⟨Ψ.symm y, hy, hy'⟩
        exact hfi (invFunOn_mem hex) hy ((invFunOn_eq hex).trans hy'.symm) }
  have hT2 : T2Space (Canon.OpenGluing Φ) := Canon.OpenGluing.t2Space fun a ha b hb => by
    obtain ⟨O, hO, hOsep⟩ := hsep a a.2 fun l p h h' h'' e => ha ⟨R₀ l p, by
      show 2 / 5 < ‖(loc (R₀ l p)).2‖
      rwa [(hR₀l l p h h'').2], Subtype.ext (by
      show (f (R₀ l p) : M) = a
      obtain ⟨e1, e2⟩ := hR₀l l p h h''
      rw [hfval _ (by show 2 / 5 < ‖(loc (R₀ l p)).2‖; rwa [e2]), e1, e2, e])⟩
    have hb' : ‖(loc b).2‖ < 19 / 20 :=
      lt_of_le_of_lt (not_lt.1 (show ¬ 2 / 5 < ‖(loc b).2‖ from hb)) (by norm_num)
    refine ⟨Subtype.val ⁻¹' O, continuous_subtype_val.continuousAt.preimage_mem_nhds hO,
      {b' | ‖(loc b').2‖ < 19 / 20},
      (isOpen_lt (continuous_snd.comp hloccont).norm continuous_const).mem_nhds hb',
      fun x hx hxs hmem => ?_⟩
    exact hOsep (lb x) (loc x) (hloc x).1 hxs hx (hfval x hxs ▸ hmem)
  have hΦ : ∀ b ∈ Φ.source, Canon.PreservesOrientation
      (Canon.differential (𝓡 3) (𝓡 3) Φ b).toLinearMap
      (((Manifold.Orientation.euclidean 3).restrictOpens B).toOther.orient b)
      ((o.restrictOpens U).toOther.orient (Φ b)) := fun b hb =>
    (Manifold.Orientation.preservesAt_iff_other _ _ _ _).1 (hglue b hb).2.2
  let oW := Manifold.Orientation.ofOther (Canon.OpenGluing.orientation (Φ := Φ) hΦ)
  refine ⟨Canon.OpenGluing Φ, inferInstance, hT2, inferInstance, inferInstance, oW,
    fun a => Canon.OpenGluing.left Φ (ιA a), fun l p => Canon.OpenGluing.right Φ (R₀ l p),
    fun a ha => ?_, fun a ha a' ha' e => ?_, fun l p h h' => ?_,
    fun l l' p p' h h' k k' e => ?_, fun a ha l p h h' => ?_, fun x => ?_⟩
  · obtain ⟨hd, ho⟩ := hιAd a ha
    have hl : (o.restrictOpens U).Preserves oW (Canon.OpenGluing.left Φ) :=
      (Manifold.Orientation.preserves_toOther_iff _ _ _).1
        (Canon.OpenGluing.isOrientationPreserving_left hΦ)
    have hC := Manifold.Orientation.PreservesAt.comp (hl (ιA a)) ho
      (Canon.OpenGluing.isLocalDiffeomorph_left.contMDiff.mdifferentiableAt (by simp))
      (hd.mdifferentiableAt (by simp))
    exact ⟨(Canon.OpenGluing.isLocalDiffeomorph_left.contMDiff).contMDiffAt.comp a hd, hC⟩
  · have := congrArg Subtype.val (Canon.OpenGluing.left_injective e)
    rwa [hιA ⟨a, ha⟩, hιA ⟨a', ha'⟩] at this
  · obtain ⟨hd, ho⟩ := hR₀ l p h h'
    have hr : ((Manifold.Orientation.euclidean 3).restrictOpens B).Preserves oW
        (Canon.OpenGluing.right Φ) :=
      (Manifold.Orientation.preserves_toOther_iff _ _ _).1
        (Canon.OpenGluing.isOrientationPreserving_right hΦ)
    have hC := Manifold.Orientation.PreservesAt.comp (hr ((R₀ l) p)) ho
      (Canon.OpenGluing.isLocalDiffeomorph_right.contMDiff.mdifferentiableAt (by simp))
      (hd.mdifferentiableAt (by simp))
    exact ⟨(Canon.OpenGluing.isLocalDiffeomorph_right.contMDiff).contMDiffAt.comp p hd, hC⟩
  · have e' := Canon.OpenGluing.right_injective e
    obtain ⟨e1, e2⟩ := hR₀l l p h h'
    obtain ⟨e3, e4⟩ := hR₀l l' p' k k'
    exact ⟨e1 ▸ e3 ▸ congrArg lb e', e2 ▸ e4 ▸ congrArg loc e'⟩
  · obtain ⟨e1, e2⟩ := hR₀l l p h h'
    refine Canon.OpenGluing.left_eq_right_iff.trans ⟨fun ⟨hb, e⟩ => ?_, fun ⟨hb, e⟩ => ?_⟩
    · have e' : (f (R₀ l p) : M) = a := (congrArg Subtype.val e).trans
        (congrArg Subtype.val (hιA ⟨a, ha⟩))
      rw [hfval _ hb, e1, e2] at e'
      exact ⟨e2 ▸ hb, e'⟩
    · have hb' : R₀ l p ∈ s := show 2 / 5 < ‖(loc (R₀ l p)).2‖ from e2.symm ▸ hb
      refine ⟨hb', Subtype.ext ?_⟩
      show (f (R₀ l p) : M) = _
      rw [hfval _ hb', e1, e2, e, hιA ⟨a, ha⟩]
  · rcases Canon.OpenGluing.exists_left_or_right x with ⟨a, rfl⟩ | ⟨b, hb, rfl⟩
    · exact Or.inl ⟨a, a.2, congrArg (Canon.OpenGluing.left Φ) (hιA a)⟩
    · exact Or.inr ⟨lb b, loc b, (hloc b).1,
        not_lt.1 (show ¬ 2 / 5 < ‖(loc b).2‖ from hb),
        congrArg (Canon.OpenGluing.right Φ) (hR₀b b)⟩

end FiniteTypeFoundations.Slots

end
