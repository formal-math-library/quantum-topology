import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.CurveClasses
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.CurveWords
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.HomotopicTwists
import Canon.Surface.Wajnryb.Proofs.Relations.FreeHomotopy
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.ModelCurves
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.ModelDiffeo
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.Realisation
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.LiftUnique
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.GraphMarking
import Canon.Bridge.Proofs.Surface.HomeoComparison
import Canon.Surface.Wajnryb.Proofs.Twists.Inverse

/-!
# The Dehn twist about a curve with a word

A curve of a closed surface with a fat graph has a word, and each is, up to inversion and an
automorphism of the twist group, a standard one; some diffeomorphism in the class of the
right-handed twist about the curve lifts to the correspondingly conjugated inverse
twist of the standard word.

## Main results

* `DefectTQFT.AGS.exists_standardTwist`
* `DefectTQFT.AGS.exists_isLift_of_isCurveWord`
* `DefectTQFT.AGS.isCurveWord_dehnTwist`
-/

namespace DefectTQFT.AGS

open Set Function
open FactorizationHomology hiding Surface
open scoped Manifold ContDiff
open Canon.HandlebodyProfile Canon.StandardSurface
open Canon (LoopRepresents)
open FundamentalGroup (fundamentalGroupMulEquivOfPath)

noncomputable section

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S} {g : ℕ}

/-- **The standard twists on the surface.** -/
theorem exists_standardTwist (hg : 0 < g) (hS : _root_.Surface.IsOfType S g 0 0)
    (e : FatGraph (standardPattern g) o) {w₀ : FreeGroup (Fin (2 * g))}
    {T : MulAut (FreeGroup (Fin (2 * g)))}
    (h : (∃ i : Fin g, (i : ℕ) = 0 ∧ w₀ = handleA i ∧ T = twistA i) ∨
      ∃ (m : ℕ) (h : m ≤ g), w₀ = initialBoundary h ∧ T = twistSeparating h) :
    ∃ (δ : ℝ → S) (F : _root_.Surface.homeoGroup o (∅ : Set S)),
      Continuous δ ∧ Periodic δ 1 ∧ (∀ s t, δ s = δ t → ∃ n : ℤ, t = s + n) ∧
      _root_.Surface.IsLeftDehnTwist o (range δ) (QuotientGroup.mk F) ∧
      (F : S ≃ₜ S).Induces (graphMarking e.toMap) T ∧
      (LoopRepresents δ (graphMarking e.toMap w₀) ∨
        LoopRepresents δ (graphMarking e.toMap w₀)⁻¹) := by
  obtain ⟨D, q, hD⟩ := exists_diffeomorph_marking hg hS e
  obtain ⟨δ₀, F₀, h₁, h₂, hrep⟩ := exists_modelTwist hg h
  have hDh : (leftOrientation g).HomeomorphPreserves o D.toHomeomorph :=
    Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
      (fun x _ => D.mdifferentiable (by simp) x) fun x _ => preserves_of_marking hg hS e hD x
  refine ⟨D ∘ δ₀.toFun, _root_.Surface.homeoGroupEquiv hDh F₀,
    D.continuous.comp δ₀.contMDiff_toFun.continuous, δ₀.periodic.comp _,
    fun s t h => δ₀.injective_mod s t (D.injective h), ?_, ?_, ?_⟩
  · have h := h₁.transport (Sg := closedOriented g)
      (Sg' := { orientation := o, isOfType := hS }) hDh
    rw [range_comp]
    exact h
  · refine Induces.marking hD (fun y => ?_) h₂
    show D ((F₀ : Surface g ≃ₜ Surface g) (D.symm (D y))) = _
    rw [D.symm_apply_apply]
  · have hpush : ∀ u, LoopRepresents δ₀.toFun u → LoopRepresents (D ∘ δ₀.toFun)
        (fundamentalGroupMulEquivOfPath q
          (FundamentalGroup.map ⟨D, D.continuous⟩ (base g) u)) := fun u hu => by
      rw [← FundamentalGroup.mapOfEq_rfl_apply (⟨D, D.continuous⟩ : C(Surface g, S))]
      exact (hu.mapOfEq (⟨D, D.continuous⟩ : C(Surface g, S)) rfl).mulEquivOfPath q
    have hq : ∀ a, graphMarking e.toMap a = fundamentalGroupMulEquivOfPath q
        (FundamentalGroup.map ⟨D, D.continuous⟩ (base g) (modelMarking g a)) := fun a =>
      DFunLike.congr_fun hD a
    rcases hrep with h | h
    · exact .inl (hq w₀ ▸ hpush _ h)
    · refine .inr ?_
      have h' := hpush _ h
      rwa [map_inv, map_inv, ← hq] at h'

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
  [T2Space S] in
/-- A curve with a word has a parameter representing the inverse of the word in the marking. -/
theorem exists_parameter_of_isCurveWord {e : C(GluingPattern.Carrier.{0} (standardPattern g), S)}
    {c : Set S} {w : FreeGroup (Fin (2 * g))} (h : IsCurveWordAlong e c w) :
    ∃ δ : ℝ → S, Continuous δ ∧ Periodic δ 1 ∧ (∀ s t, δ s = δ t → ∃ n : ℤ, t = s + n) ∧
      range δ = c ∧ LoopRepresents δ (graphMarking e w)⁻¹ := by
  obtain ⟨γ, x, δ, β, hγ, hinj, hr, hhom⟩ := h
  have hf : ∀ s : ℝ, Int.fract s ∈ unitInterval := fun s =>
    ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have hval : ∀ u : unitInterval, δ.extend (Int.fract (u : ℝ)) = δ u := fun u => by
    rcases u.2.2.eq_or_lt with h | h
    · rw [h, Int.fract_one, δ.extend_zero, show u = 1 from Subtype.ext h, δ.target]
    · rw [Int.fract_eq_self.2 ⟨u.2.1, h⟩, δ.extend_apply u.2]
  have e0 : δ.extend (Int.fract (0 : ℝ)) = x := by simp
  refine ⟨fun s => δ.extend (Int.fract s),
    ContinuousOn.comp_fract'' δ.continuous_extend.continuousOn (by simp),
    fun s => by simp [Int.fract_add_one], fun s t h => ?_, ?_, δ.cast e0 e0, β.cast rfl e0,
    fun u => (hval u).symm, ?_⟩
  · simp only [δ.extend_apply (hf _)] at h
    have := hinj (x₁ := ⟨_, hf s⟩) (x₂ := ⟨_, hf t⟩)
      ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ h
    have h' : Int.fract s = Int.fract t := congrArg Subtype.val this
    exact ⟨⌊t⌋ - ⌊s⌋, by rw [Int.fract, Int.fract] at h'; push_cast; linarith⟩
  · refine Subset.antisymm (range_subset_iff.2 fun s => ?_) ?_
    · rw [← hr, δ.extend_apply (hf s)]
      exact mem_range_self _
    · rw [← hr]
      exact range_subset_iff.2 fun u => ⟨(u : ℝ), hval u⟩
  · rw [graphMarking_apply, inv_inv, ← hγ]
    have hh : (((β.cast rfl e0).trans (δ.cast e0 e0)).trans (β.cast rfl e0).symm) =
        ((β.trans δ).trans β.symm) := by
      ext t
      simp only [Path.trans_apply, Path.cast_coe, Path.symm_apply, Function.comp]
    rw [hh]
    show FundamentalGroup.mapOfEq e rfl (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
      = _
    rw [FundamentalGroup.mapOfEq_rfl_apply]
    exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 hhom)

/-- **The Dehn twist about a curve with a word.**  The word is standard up to inversion and the
twist group, and the twist lifts to the inverse of the twist about it. -/
theorem exists_isLift_of_isCurveWord (hS : _root_.Surface.IsOfType S g 0 0)
    (e : FatGraph (standardPattern g) o) {c : Set S}
    {t : _root_.Surface.Mod o (∅ : Set S)} (ht : _root_.Surface.IsDehnTwist o (∅ : Set S) c t)
    {w : FreeGroup (Fin (2 * g))} (hs : IsSimpleLoopWord (standardPattern g) w)
    (hw : IsCurveWord e c w) :
    ∃ σ ∈ twistGroup g, ∃ (τ : MulAut (FreeGroup (Fin (2 * g))))
      (w₀ : FreeGroup (Fin (2 * g))),
      ((∃ i : Fin g, (i : ℕ) = 0 ∧ w₀ = handleA i ∧ τ = (twistA i)⁻¹) ∨
        ∃ (m : ℕ) (h : m ≤ g), w₀ = initialBoundary h ∧ τ = (twistSeparating h)⁻¹) ∧
      (w = σ w₀ ∨ w = (σ w₀)⁻¹) ∧
      ∃ f : _root_.Surface.diffeoGroup o (∅ : Set S),
        (QuotientGroup.mk f : _root_.Surface.Mod o (∅ : Set S)) = t ∧
        IsLiftAlong g e.toMap (f : S ≃ₜ S) (σ * τ * σ⁻¹) := by
  obtain ⟨f₁, rfl⟩ := QuotientGroup.mk_surjective t
  rcases g.eq_zero_or_pos with rfl | hg
  · have hsub : ∀ a : FreeGroup (Fin (2 * 0)), a = 1 := fun a =>
      DFunLike.congr_fun (FreeGroup.ext_hom (MonoidHom.id _) 1 fun i => i.elim0) a
    have : ConnectedSpace S := hS.connectedSpace
    have : LocallyPathConnectedSpace S :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
    have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    refine ⟨1, one_mem _, (twistSeparating (le_refl 0))⁻¹, initialBoundary (le_refl 0),
      .inr ⟨0, le_refl 0, rfl, rfl⟩, .inl ((hsub w).trans (hsub _).symm), f₁, rfl,
      by rw [hsub (boundaryWord 0), map_one], PathConnectedSpace.somePath _ _, fun a => ?_⟩
    rw [hsub a, hsub ((1 * (twistSeparating (le_refl 0))⁻¹ * 1⁻¹) 1)]
    simp only [map_one]
  let Sg : _root_.Surface.ClosedOriented S g := { orientation := o, isOfType := hS }
  obtain ⟨γ, hγ, hinj, hcil⟩ := hs
  obtain ⟨σ, hσ, w₀, hstd, hww⟩ := exists_standard_of_simpleLoop hg γ hγ hinj hcil
  obtain ⟨T, hT⟩ : ∃ T, (∃ i : Fin g, (i : ℕ) = 0 ∧ w₀ = handleA i ∧ T = twistA i) ∨
      ∃ (m : ℕ) (h : m ≤ g), w₀ = initialBoundary h ∧ T = twistSeparating h := by
    rcases hstd with ⟨i, hi, h⟩ | ⟨m, hm, h⟩
    exacts [⟨_, .inl ⟨i, hi, h, rfl⟩⟩, ⟨_, .inr ⟨m, hm, h, rfl⟩⟩]
  obtain ⟨δ, F, hδ, hδp, hδi, hF, hFT, hδrep⟩ := exists_standardTwist hg hS e hT
  refine ⟨σ, hσ, T⁻¹, w₀, ?_, hww, ?_⟩
  · rcases hT with ⟨i, hi, hw0, rfl⟩ | ⟨m, hm, hw0, rfl⟩
    exacts [.inl ⟨i, hi, hw0, rfl⟩, .inr ⟨m, hm, hw0, rfl⟩]
  -- realise `σ` and its inverse
  obtain ⟨h, hh⟩ := exists_diffeoGroup_isLift hg hS e (twistGroup_boundaryWord hσ)
  obtain ⟨h', hh'⟩ := exists_diffeoGroup_isLift hg hS e (twistGroup_boundaryWord (inv_mem hσ))
  have hinv : (QuotientGroup.mk (h * h') : _root_.Surface.Mod o (∅ : Set S)) = 1 := by
    refine (mk_eq_of_isLift hg hS e (ρ := 1) ?_ ?_).trans (QuotientGroup.mk_one _)
    · simpa only [mul_inv_cancel] using hh.diffeoGroup_mul hh'
    · exact (isLift_iff_induces _).2 ⟨rfl, Homeomorph.induces_one⟩
  let hH : _root_.Surface.homeoGroup o (∅ : Set S) :=
    ⟨_, _root_.Surface.diffeoGroup_le_homeoGroup ∅ h.2⟩
  let hH' : _root_.Surface.homeoGroup o (∅ : Set S) :=
    ⟨_, _root_.Surface.diffeoGroup_le_homeoGroup ∅ h'.2⟩
  have hH'eq : (QuotientGroup.mk hH' : _root_.Surface.HomeoMod o (∅ : Set S)) =
      (QuotientGroup.mk hH)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    have := congrArg (_root_.Surface.toHomeoMod o) hinv
    rwa [map_one, _root_.Surface.toHomeoMod_mk] at this
  have hKind : ((hH * F * hH' : _root_.Surface.homeoGroup o (∅ : Set S)) : S ≃ₜ S).Induces
      (graphMarking e.toMap) (σ * T * σ⁻¹) :=
    (((isLift_iff_induces _).1 hh).2.mul hFT).mul ((isLift_iff_induces _).1 hh').2
  -- the two curves have one class
  obtain ⟨δ', hδ', hδ'p, hδ'i, hδ'r, hδ'rep⟩ := exists_parameter_of_isCurveWord hw
  have hleft := ht.isLeftDehnTwist
  rw [← hδ'r] at hleft
  have hconj := hF.conj hH
  rw [← hH'eq, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← range_comp] at hconj
  have hcls : _root_.Surface.toHomeoMod o (QuotientGroup.mk f₁)⁻¹ =
      (QuotientGroup.mk (hH * F * hH') : _root_.Surface.HomeoMod o (∅ : Set S)) := by
    obtain ⟨-, p, hp⟩ := (isLift_iff_induces _).1 hh
    have hpush : ∀ u, LoopRepresents δ u → LoopRepresents ((h : S ≃ₜ S) ∘ δ)
        (fundamentalGroupMulEquivOfPath p
          (FundamentalGroup.map ((h : S ≃ₜ S) : C(S, S))
            (e.toMap (basePoint (standardPattern g))) u)) := fun u hu => by
      rw [← FundamentalGroup.mapOfEq_rfl_apply ((h : S ≃ₜ S) : C(S, S))]
      exact (hu.mapOfEq ((h : S ≃ₜ S) : C(S, S)) rfl).mulEquivOfPath p
    obtain ⟨v, hv, hv'⟩ : ∃ v, LoopRepresents ((h : S ≃ₜ S) ∘ δ) v ∧
        (v = graphMarking e.toMap (σ w₀) ∨ v = (graphMarking e.toMap (σ w₀))⁻¹) := by
      rcases hδrep with h | h
      · exact ⟨_, hpush _ h, .inl (hp w₀).symm⟩
      · exact ⟨_, hpush _ h, .inr (by rw [map_inv, map_inv, ← hp])⟩
    refine _root_.Surface.IsLeftDehnTwist.eq_of_loopRepresents (Sg := Sg) hδ' hδ'p hδ'i
      ((h : S ≃ₜ S).continuous.comp hδ) (hδp.comp _)
      (fun s t hst => hδi s t ((h : S ≃ₜ S).injective hst)) hleft hconj hδ'rep hv ?_
    rcases hv' with rfl | rfl <;> rcases hww with rfl | rfl <;>
      (try simp only [map_inv, inv_inv]) <;>
      first
        | exact .inl (IsConj.refl _)
        | exact .inr (IsConj.refl _)
  -- some diffeomorphism of the class lifts the twist
  have hfix : (σ * T * σ⁻¹) (boundaryWord g) = boundaryWord g := by
    have hTb : T (boundaryWord g) = boundaryWord g := by
      rcases hT with ⟨i, -, -, rfl⟩ | ⟨m, hm, -, rfl⟩
      exacts [twistA_boundaryWord i, twistSeparating_boundaryWord hm]
    rw [MulAut.mul_apply, MulAut.mul_apply, twistGroup_boundaryWord (inv_mem hσ), hTb,
      twistGroup_boundaryWord hσ]
  obtain ⟨f, hf⟩ := exists_diffeoGroup_isLift hg hS e (ρ := σ * T⁻¹ * σ⁻¹)
    (by
      rw [show σ * T⁻¹ * σ⁻¹ = (σ * T * σ⁻¹)⁻¹ by group]
      exact (MulEquiv.symm_apply_eq _).2 hfix.symm)
  refine ⟨f, ?_, hf⟩
  let K₁ : _root_.Surface.homeoGroup o (∅ : Set S) :=
    ⟨_, _root_.Surface.diffeoGroup_le_homeoGroup ∅ (f₁⁻¹).2⟩
  have hK₁ : IsLiftAlong g e.toMap ((f₁⁻¹ : _root_.Surface.diffeoGroup o (∅ : Set S)) : S ≃ₜ S)
      (σ * T * σ⁻¹) := by
    refine (isLift_iff_induces _).2 ⟨hfix, hKind.of_homotopic ?_⟩
    rw [← QuotientGroup.mk_inv, _root_.Surface.toHomeoMod_mk] at hcls
    exact (_root_.Surface.HomeoMod.mk_eq_mk_iff.1 hcls).elim fun J => ⟨J.toHomotopy⟩
  have h1 : (QuotientGroup.mk (f * f₁⁻¹) : _root_.Surface.Mod o (∅ : Set S)) = 1 := by
    refine (mk_eq_of_isLift hg hS e (ρ := 1) ?_ ?_).trans (QuotientGroup.mk_one _)
    · have := hf.diffeoGroup_mul hK₁
      rwa [show σ * T⁻¹ * σ⁻¹ * (σ * T * σ⁻¹) = 1 by group] at this
    · exact (isLift_iff_induces _).2 ⟨rfl, Homeomorph.induces_one⟩
  rwa [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one] at h1

/-- **The Dehn twist about a curve.**  The curve has a simple word, and for each of these the twist
lifts to the inverse of the twist about a standard word carried to it by the twist group. -/
theorem isCurveWord_dehnTwist (hS : _root_.Surface.IsOfType S g 0 0)
    (e : FatGraph (standardPattern g) o) {c : Set S}
    {t : _root_.Surface.Mod o (∅ : Set S)} (ht : _root_.Surface.IsDehnTwist o (∅ : Set S) c t) :
    (∃ w, IsSimpleLoopWord (standardPattern g) w ∧ IsCurveWord e c w) ∧
      ∀ w, IsSimpleLoopWord (standardPattern g) w → IsCurveWord e c w →
      ∃ σ ∈ twistGroup g, ∃ (τ : MulAut (FreeGroup (Fin (2 * g))))
        (w₀ : FreeGroup (Fin (2 * g))),
        ((∃ i : Fin g, (i : ℕ) = 0 ∧ w₀ = handleA i ∧ τ = (twistA i)⁻¹) ∨
          ∃ (m : ℕ) (h : m ≤ g), w₀ = initialBoundary h ∧ τ = (twistSeparating h)⁻¹) ∧
        (w = σ w₀ ∨ w = (σ w₀)⁻¹) ∧
        ∃ f : _root_.Surface.diffeoGroup o (∅ : Set S),
          (QuotientGroup.mk f : _root_.Surface.Mod o (∅ : Set S)) = t ∧
          IsLiftAlong g e.toMap (f : S ≃ₜ S) (σ * τ * σ⁻¹) := by
  refine ⟨exists_isCurveWord hS e ?_, fun w hs hw => exists_isLift_of_isCurveWord hS e ht hs hw⟩
  obtain ⟨b, hb, -, -, -, hbc, -⟩ :=
    _root_.Surface.exists_band_of_isDehnTwist ht isOpen_univ (subset_univ _)
  exact hbc ▸ _root_.Surface.isSimpleClosedCurve_range_of_periodic
    (hb.parallel 0).contMDiff_toFun.continuous (hb.parallel 0).periodic
    (hb.parallel 0).injective_mod

end

end DefectTQFT.AGS
