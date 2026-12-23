/-
Isotopies of closed surfaces that keep a point, and smooth isotopies from continuous ones.
-/
import Canon.Bridge.Proofs.Surface.HomeoComparison
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.FamilyIsotopy
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Surface.PointPush.Basic
import Canon.Lemmas.Surface.PuncturedClassification
import Canon.Lemmas.Surface.PuncturedPlaneSphere
import Canon.Lemmas.Surface.PuncturedType
import Canon.Surface.NielsenThurstonTypes.Proofs.Baer.GenusZero
import Canon.Surface.Torus

/-!
# Isotopies of closed surfaces

On a closed surface, an orientation-preserving diffeomorphism isotopic to the identity is smoothly
so; and an isotopy whose end fixes a point can be chosen to keep the point if translations bring
every point to it, as they do on the torus and the annulus.

## Main results

* `Surface.smoothIsotopicThrough_fixing_of_translations`: bringing a point back by translations.
* `Surface.IsOfType.exists_translations`: translations of the torus and the annulus.
* `Surface.ClosedOriented.smoothIsotopicThrough_one_of_pos`,
  `Surface.ClosedOriented.smoothIsotopicThrough_one`: smoothing an isotopy to the identity.
-/

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Homeomorph (IsotopicThrough)

noncomputable section

namespace Surface

/-- An isotopy from the identity whose end fixes a point can be chosen to keep the point if
translations bring every point to it. -/
theorem smoothIsotopicThrough_fixing_of_translations {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [J.Boundaryless] {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold J ∞ X] {o : Manifold.Orientation J X} {x : X}
    (T : X → X ≃ₜ X) (hT : ∀ a, T a a = x) (hTx : T x = 1)
    (hTs : ContMDiff (J.prod J) J ∞ fun q : X × X => T q.1 q.2)
    (hTi : ContMDiff (J.prod J) J ∞ fun q : X × X => (T q.1).symm q.2) {F : ℝ → X ≃ₜ X}
    (hF : ∀ t, F t ∈ diffeoGroup o (∅ : Set X))
    (hFs : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ fun q : ℝ × X => F q.1 q.2) (hF0 : F 0 = 1)
    (h1 : F 1 x = x) :
    SmoothIsotopicThrough J (diffeoGroup o ({x} : Set X)) (F 1) 1 := by
  let K : ℝ → X ≃ₜ X := fun t => T (F t x) * F t
  have hKapp : ∀ t y, K t y = T (F t x) (F t y) := fun t y => rfl
  have hK0 : K 0 = 1 := by
    show T (F 0 x) * F 0 = 1
    rw [hF0, Homeomorph.one_apply, hTx, one_mul]
  have hKs : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ fun q : ℝ × X => K q.1 q.2 :=
    hTs.comp ((hFs.comp (contMDiff_fst.prodMk contMDiff_const)).prodMk hFs)
  have hKc : ∀ t, ContMDiff J J ∞ (K t) := fun t =>
    hKs.comp (contMDiff_const.prodMk contMDiff_id)
  have hKi : ∀ t, ContMDiff J J ∞ (K t).symm := fun t =>
    (hF t).1.1.2.1.comp (hTi.comp (contMDiff_const.prodMk contMDiff_id))
  have hKo : ∀ t, o.Preserves o (K t) := fun t =>
    Manifold.Orientation.preserves_of_family o (F := fun t y => K t y) hKs
      (fun s p => ((⟨(K s).toEquiv, hKc s, hKi s⟩ : Diffeomorph J J X X ∞).isLocalDiffeomorph
        p).mfderivToContinuousLinearEquiv (by simp) |>.bijective)
      (by rw [hK0]; exact Manifold.Orientation.Preserves.id o) t
  refine SmoothIsotopicThrough.symm ⟨K, fun t => ?_, hKs, hK0, ?_⟩
  · rw [mem_diffeoGroup_singleton_iff]
    refine ⟨⟨⟨⟨hKc t, hKi t, hKo t⟩, fun y hy => ?_⟩, image_empty (K t)⟩, hT _⟩
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
    exact absurd hy (notMem_empty y)
  · show T (F 1 x) * F 1 = F 1
    rw [h1, hTx, one_mul]

/-- The torus and the annulus have translations which bring every point to a given one. -/
theorem IsOfType.exists_translations {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    (o : Manifold.Orientation (𝓡 2) X) {g k : ℕ} (hX : IsOfType X g 0 k)
    (h : g = 1 ∧ k = 0 ∨ g = 0 ∧ k = 2) (x : X) :
    ∃ T : X → X ≃ₜ X, (∀ a, T a a = x) ∧ T x = 1 ∧
      ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡 2) ∞ (fun q : X × X => T q.1 q.2) ∧
      ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡 2) ∞ (fun q : X × X => (T q.1).symm q.2) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨Φ, -⟩ := exists_diffeomorph_of_isOfType_punctured o torusOrientation hX isOfType_torus
    refine ⟨fun a => (Φ.toHomeomorph.trans (Homeomorph.mulLeft (Φ x * (Φ a)⁻¹))).trans
      Φ.toHomeomorph.symm, fun a => by simp, Homeomorph.ext fun y => by simp, ?_, ?_⟩
    · exact Φ.symm.contMDiff.comp ((contMDiff_const.mul (Φ.contMDiff.comp contMDiff_fst).inv).mul
        (Φ.contMDiff.comp contMDiff_snd))
    · exact Φ.symm.contMDiff.comp
        (((contMDiff_const.mul (Φ.contMDiff.comp contMDiff_fst).inv).inv).mul
          (Φ.contMDiff.comp contMDiff_snd))
  · let V : Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩
    have hV : IsOfType V 0 0 2 :=
      PuncturedPlane.isPuncturedSurface_toSphere.isOfType.of_homeomorph
        (Homeomorph.setCongr rfl)
    obtain ⟨Φ, -⟩ := exists_diffeomorph_of_isOfType_punctured o
      ((Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (_root_.Orientation.reindex ℝ ℂ
        (finCongr Complex.finrank_real_complex.symm) Complex.orientation)).restrictOpens V) hX hV
    have hne : ∀ v : V, (v : ℂ) ≠ 0 := fun v => v.2
    let L : V → V ≃ₜ V := fun c => (Homeomorph.mulLeft₀ (c : ℂ) (hne c)).subtype fun z => by
      show z ∈ ({0}ᶜ : Set ℂ) ↔ (c : ℂ) * z ∈ ({0}ᶜ : Set ℂ)
      simp [hne c]
    let c : X → V := fun a => ⟨Φ x * (Φ a : ℂ)⁻¹, mul_ne_zero (hne _) (inv_ne_zero (hne _))⟩
    have hsm : ∀ f : X × X → V,
        ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (fun q => (f q : ℂ)) →
          ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡 2) ∞ (fun q => Φ.symm (f q)) := fun f hf =>
      Φ.symm.contMDiff.comp fun q =>
        ((Manifold.isLocalDiffeomorph_subtype_val V (f q)).contMDiffAt_comp_iff_left
          (IsInducing.subtypeVal.continuous_iff.2 hf.continuous).continuousAt).1 (hf q)
    have hval : ∀ {f : X × X → X}, ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡 2) ∞ f →
        ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (fun q => (Φ (f q) : ℂ)) := fun hf =>
      contMDiff_subtype_val.comp (Φ.contMDiff.comp hf)
    have hinv : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ fun q : X × X => (Φ q.1 : ℂ)⁻¹ :=
      fun q => ((contDiffAt_inv ℝ (hne _)).contMDiffAt).comp q
        (hval (f := Prod.fst) contMDiff_fst q)
    have hmul : ∀ {u v : X × X → ℂ}, ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ u →
        ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ v →
          ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ fun q => u q * v q := fun hu hv =>
      (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp (hu.prodMk_space hv)
    refine ⟨fun a => (Φ.toHomeomorph.trans (L (c a))).trans Φ.toHomeomorph.symm, fun a => ?_,
      Homeomorph.ext fun y => ?_, ?_, ?_⟩
    · apply Φ.injective
      show Φ (Φ.symm (L (c a) (Φ a))) = Φ x
      rw [Φ.apply_symm_apply]
      exact Subtype.ext (by
        show (Φ x : ℂ) * (Φ a : ℂ)⁻¹ * Φ a = Φ x
        field_simp [hne])
    · show Φ.symm (L (c x) (Φ y)) = y
      rw [show L (c x) (Φ y) = Φ y from Subtype.ext (by
        show (Φ x : ℂ) * (Φ x : ℂ)⁻¹ * Φ y = Φ y
        rw [mul_inv_cancel₀ (hne _), one_mul]), Φ.symm_apply_apply]
    · exact hsm (fun q => L (c q.1) (Φ q.2))
        (hmul (hmul (contMDiff_const (c := (Φ x : ℂ))) hinv) (hval contMDiff_snd))
    · refine hsm (fun q => (L (c q.1)).symm (Φ q.2)) ?_
      show ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
        fun q : X × X => ((Φ x : ℂ) * (Φ q.1 : ℂ)⁻¹)⁻¹ * (Φ q.2 : ℂ)
      simp only [mul_inv, inv_inv]
      exact hmul (hmul (contMDiff_const (c := ((Φ x : ℂ))⁻¹)) (hval contMDiff_fst))
        (hval contMDiff_snd)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [T2Space M] {g : ℕ}

/-- An orientation-preserving diffeomorphism of a closed surface of positive genus isotopic to the
identity is smoothly isotopic to it. -/
theorem ClosedOriented.smoothIsotopicThrough_one_of_pos (Sg : ClosedOriented M g) (hg : 1 ≤ g)
    {f : M ≃ₜ M} (hf : f ∈ diffeoGroup Sg.orientation (∅ : Set M)) (h : IsotopicThrough ⊤ f 1) :
    SmoothIsotopicThrough (𝓡 2) (diffeoGroup Sg.orientation (∅ : Set M)) f 1 := by
  have := Sg.isOfType.connectedSpace
  have key : (QuotientGroup.mk ⟨f, hf⟩ : Mod Sg.orientation (∅ : Set M)) = 1 := by
    refine (Sg.bijective_toHomeoMod hg).1 ?_
    rw [map_one, toHomeoMod_mk]
    refine (QuotientGroup.eq_one_iff _).2 (Homeomorph.mem_isotopicToOne.2 ?_)
    exact isotopicThrough_homeoGroup_of_top h
  exact (Mod.mk_eq_mk_iff (g := 1)).1 key

/-- An orientation-preserving diffeomorphism of a closed surface isotopic to the identity is
smoothly isotopic to it. -/
theorem ClosedOriented.smoothIsotopicThrough_one (Sg : ClosedOriented M g) {f : M ≃ₜ M}
    (hf : f ∈ diffeoGroup Sg.orientation (∅ : Set M)) (h : 1 ≤ g → IsotopicThrough ⊤ f 1) :
    SmoothIsotopicThrough (𝓡 2) (diffeoGroup Sg.orientation (∅ : Set M)) f 1 := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · obtain ⟨T, Φ, hΦ, hT⟩ := Sg.exists_model_other
    have := Canon.MappingClassGroup.subsingleton_of_genus_zero T.orientation hT
    exact (Mod.mk_eq_mk_iff (f := ⟨f, hf⟩) (g := 1)).1
      ((modEquivOtherOfDiffeomorph Φ hΦ).injective (Subsingleton.elim _ _))
  · exact Sg.smoothIsotopicThrough_one_of_pos hg hf (h hg)

end Surface
