/-
Prefactorization algebras with trivial dilations are locally constant on balls.
-/
import Canon.FieldTheory.BV.LocalConstancy.DilationAction
import Canon.Lemmas.ClassicalLanglands.PerfectComplex.QuasiIso
import Canon.Lemmas.FurtherNotions.ConvenientIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Dilations and local constancy

A smooth action of the dilations that is trivial up to homotopy acts trivially on cohomology, by the
integral of the homotopy.  So the maps of inclusions of concentric balls are inverse to dilations on
cohomology; with translations the same holds for all balls.

## Main results

* `PrefactorizationAlgebra.DilationAction.exists_d_eq_dilate_sub`: closed elements.
* `PrefactorizationAlgebra.DilationAction.isLocallyConstantOnBalls`: local constancy.
-/

open CategoryTheory TopologicalSpace Set Metric
open scoped ContDiff

universe v u

namespace PrefactorizationAlgebra

variable {R : Type u} [CommRing R] {n : ℕ} [Algebra ℝ R]
  {F : PrefactorizationAlgebra.{v} R (EuclideanSpace ℝ (Fin n))}
  {probe : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}

namespace DilationAction

variable (δ : F.DilationAction probe) {U V : Opens (EuclideanSpace ℝ (Fin n))}

/-- **Dilations act trivially on cohomology** when they are trivial up to homotopy: along the way
from `1` to `s` a closed element changes by the boundary of an integral. -/
theorem exists_d_eq_dilate_sub (H : δ.TrivialisingHomotopy) (hU : Ioc 0 1 ⊆ dilationDomain U U)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {p q r : ℤ} (hq : p + -1 = q) (hr : r + -1 = p)
    (a : (F.obj U).X p) (ha : (F.obj U).d p r a = 0) :
    ∃ b, (F.obj U).d q p b = (δ.dilate (hU hs)).f p a - a := by
  let _ := Module.compHom ((F.obj U).X p) (algebraMap ℝ R)
  let _ := Module.compHom ((F.obj U).X q) (algebraMap ℝ R)
  -- the factors, from `1` to `s`
  let σ (t : ℝ) : ℝ := Real.exp (Real.log s * t ^ 2)
  have hσ (t : ℝ) : σ t ∈ Ioc (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_le_one_iff.2
    (mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hs.1.le hs.2) (sq_nonneg t))⟩
  have hσ' (t : ℝ) : HasDerivAt σ (σ t * (Real.log s * (2 * t))) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul (Real.log s)).exp
  have hσs : ContDiff ℝ ∞ σ := by fun_prop
  let ρ (t : ℝ) : F.obj U ⟶ F.obj U := δ.dilate (hU (hσ t))
  have hP := δ.isConvenientOn U p
  obtain ⟨b, hb⟩ := FurtherNotions.ConvenientIntegral.exists_integral (δ.isConvenientOn U q)
    (c := fun t => (Real.log s * (2 * t)) • (ρ t).f q (H.η.app U hq a)) fun φ => by
      obtain ⟨g, hg, h⟩ := δ.smooth U U q (H.η.app U hq a) φ φ.2
      have h1 : ContDiff ℝ ∞ fun t => g (σ t) :=
        contDiffOn_univ.1 (hg.comp hσs.contDiffOn fun t _ => hU (hσ t))
      have h2 : (fun t => φ.1 ((Real.log s * (2 * t)) • (ρ t).f q (H.η.app U hq a))) =
          fun t => Real.log s * (2 * t) * g (σ t) := funext fun t => by
        rw [(δ.isConvenientOn U q).map_smul φ _ _ trivial, (h _ (hU (hσ t))).1]
      rw [h2]
      exact ((contDiff_const.mul (contDiff_const.mul contDiff_id)).mul h1).of_le (by simp)
  refine ⟨b, sub_eq_zero.1 (hP.eq_zero _ trivial fun φ => ?_)⟩
  let f : (F.obj U).X p →ₗ[ℝ] ℝ :=
    { toFun := φ.1
      map_add' := fun x y => hP.map_add φ x trivial y trivial
      map_smul' := fun c x => hP.map_smul φ c x trivial }
  let d : (F.obj U).X q →ₗ[ℝ] (F.obj U).X p :=
    { toFun := (F.obj U).d q p
      map_add' := map_add _
      map_smul' := fun c x => map_smul ((F.obj U).d q p).hom (algebraMap ℝ R c) x }
  obtain ⟨g, hg, h⟩ := δ.smooth U U p a φ φ.2
  have h1 : f (d b) = g (σ 1) - g (σ 0) := hb (f.comp d)
    (fun B hB => (δ.isScalarlyBoundedMap_d U q p B (subset_univ _) hB φ).imp
      fun C hC b hb => hC _ ⟨b, hb, rfl⟩) (fun t => g (σ t)) fun t => by
    refine ((h _ (hU (hσ t))).2.comp_hasDerivAt t (hσ' t)
      (.of_forall fun t => hU (hσ t))).congr_deriv ?_
    have h2 : d ((ρ t).f q (H.η.app U hq a)) = (ρ t).f p (δ.deriv.app U (add_zero p) a) := by
      rw [← H.η_d U hq hr a, ha, map_zero, add_zero]
      exact congr($((ρ t).comm q p) (H.η.app U hq a))
    have h3 (A : ℝ) : (σ t)⁻¹ * A * (σ t * (Real.log s * (2 * t))) = Real.log s * (2 * t) * A := by
      field_simp [(hσ t).1.ne']
    rw [LinearMap.comp_apply, map_smul, map_smul, h2]
    exact h3 _
  have h3 : σ 1 = s := by simp [σ, Real.exp_log hs.1]
  have h4 : σ 0 = 1 := by simp [σ]
  have h5 : (1 : ℝ) ∈ dilationDomain U U := hU ⟨one_pos, le_rfl⟩
  rw [h3, h4, (h _ (hU hs)).1, (h _ h5).1, δ.dilate_one h5 le_rfl, F.extend_refl] at h1
  change f (d b - ((δ.dilate (hU hs)).f p a - a)) = 0
  rw [map_sub, map_sub, h1]
  exact sub_self _

/-- The dilation by one is the extension. -/
theorem dilate_eq_extend {t : ℝ} (ht : t = 1) (h : t ∈ dilationDomain U V) (hUV : U ≤ V) :
    δ.dilate h = F.extend hUV := by
  subst ht
  exact δ.dilate_one h hUV

/-- **The extension from a dilate** `sU` to an open `U` that the dilations shrink is a
quasi-isomorphism: it is inverse to the dilation by `s` on cohomology. -/
theorem quasiIso_extend (H : δ.TrivialisingHomotopy) (hU : Ioc 0 1 ⊆ dilationDomain U U) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (h : s ∈ dilationDomain U V) (h' : s⁻¹ ∈ dilationDomain V U)
    (hVU : V ≤ U) : QuasiIso (F.extend hVU) := by
  have h1 {W W' : Opens (EuclideanSpace ℝ (Fin n))} (hW : W ≤ W') {t : ℝ} (ht : t = 1) :
      t ∈ dilationDomain W W' := ⟨ht ▸ one_pos, fun y hy => by
    rw [ht, one_smul]
    exact hW hy⟩
  have hr : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.1.ne'
  have hl : s⁻¹ * s = 1 := inv_mul_cancel₀ hs.1.ne'
  have : IsIso (δ.dilate h') := ⟨δ.dilate h, by
    rw [δ.dilate_comp h' h (h1 le_rfl hr), δ.dilate_eq_extend hr _ le_rfl, F.extend_refl], by
    rw [δ.dilate_comp h h' (h1 le_rfl hl), δ.dilate_eq_extend hl _ le_rfl, F.extend_refl]⟩
  have : QuasiIso (δ.dilate (hU hs)) := (quasiIso_iff _).2 fun p => by
    rw [HomologicalComplex.moduleCat_quasiIsoAt_iff _ (p - 1) p (p + 1)
      ((ComplexShape.up ℤ).prev_eq' (by simp)) ((ComplexShape.up ℤ).next_eq' rfl)]
    refine ⟨fun z hz => ?_, fun x w hx hw => ?_⟩
    · obtain ⟨b, hb⟩ := δ.exists_d_eq_dilate_sub H hU hs (sub_eq_add_neg p 1).symm (by simp) z hz
      exact ⟨z, -b, hz, by rw [map_neg, hb]; abel⟩
    · obtain ⟨b, hb⟩ := δ.exists_d_eq_dilate_sub H hU hs (sub_eq_add_neg p 1).symm (by simp) x hx
      exact ⟨w - b, by rw [map_sub, hb, hw]; abel⟩
  rw [← δ.dilate_eq_extend hr (h1 hVU hr) hVU, ← δ.dilate_comp h' (hU hs)]
  infer_instance

end DilationAction

/-- Translations are isomorphisms. -/
theorem TranslationAction.isIso_translate (τ : F.TranslationAction probe)
    {x : EuclideanSpace ℝ (Fin n)} {U V : Opens (EuclideanSpace ℝ (Fin n))}
    (h : translateOpens x U = V) : IsIso (τ.translate h) := by
  have h0 {y : EuclideanSpace ℝ (Fin n)} (hy : y = 0) (W : Opens (EuclideanSpace ℝ (Fin n))) :
      ∃ hW : translateOpens y W = W, τ.translate hW = 𝟙 (F.obj W) := by
    subst hy
    have hW : translateOpens 0 W = W := by ext z; simp [translateOpens]
    exact ⟨hW, τ.translate_zero hW⟩
  have h' : translateOpens (-x) V = U := by subst h; ext z; simp [translateOpens]
  obtain ⟨h₁, e₁⟩ := h0 (add_neg_cancel x) U
  obtain ⟨h₂, e₂⟩ := h0 (neg_add_cancel x) V
  exact ⟨τ.translate h', (τ.translate_add h h' h₁).trans e₁, (τ.translate_add h' h h₂).trans e₂⟩

/-- The open balls as open subsets. -/
abbrev openBall (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) : Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨ball c r, isOpen_ball⟩

namespace DilationAction

variable (δ : F.DilationAction probe)

/-- **The extension between concentric balls** is a quasi-isomorphism. -/
theorem quasiIso_extend_ball (H : δ.TrivialisingHomotopy) (τ : F.TranslationAction probe)
    (c : EuclideanSpace ℝ (Fin n)) {r r' : ℝ} (hr : 0 < r) (h : r ≤ r')
    (hc : openBall c r ≤ openBall c r') : QuasiIso (F.extend hc) := by
  have hr' := hr.trans_le h
  have hs : 0 < r / r' := div_pos hr hr'
  have h0 : openBall (0 : EuclideanSpace ℝ (Fin n)) r ≤ openBall 0 r' := ball_subset_ball h
  have : QuasiIso (F.extend h0) := by
    refine δ.quasiIso_extend H (fun t ht => ⟨ht.1, fun y hy => ?_⟩) (s := r / r')
      ⟨hs, div_le_one_of_le₀ h hr'.le⟩ ⟨hs, fun y hy => ?_⟩ ⟨inv_pos.2 hs, fun y hy => ?_⟩ _
    all_goals
      have hy' := mem_ball_zero_iff.1 hy
      refine mem_ball_zero_iff.2 ?_
      rw [norm_smul, Real.norm_of_nonneg (by first | exact ht.1.le | positivity)]
    · nlinarith [ht.2, norm_nonneg y]
    · rw [div_mul_eq_mul_div, div_lt_iff₀ hr']
      exact mul_lt_mul_of_pos_left hy' hr
    · rw [inv_div, div_mul_eq_mul_div, div_lt_iff₀ hr]
      exact mul_lt_mul_of_pos_left hy' hr'
  have ht (s : ℝ) : translateOpens c (openBall 0 s) = openBall c s := by
    ext y
    simp [translateOpens, dist_eq_norm]
  have := τ.isIso_translate (ht r)
  have := τ.isIso_translate (ht r')
  have : QuasiIso (τ.translate (ht r) ≫ F.extend hc) := by
    rw [τ.translate_extend (ht r) (ht r') h0 hc]
    infer_instance
  exact quasiIso_of_comp_left (τ.translate (ht r)) _

/-- **Local constancy.**  An algebra on which translations and dilations act is locally constant on
balls if the dilations are trivial up to homotopy. -/
theorem isLocallyConstantOnBalls (H : δ.TrivialisingHomotopy) (τ : F.TranslationAction probe) :
    F.IsLocallyConstantOnBalls := fun c c' r r' hr hr' h => by
  let R := max r (r' + dist c' c)
  have h₁ : openBall c' r' ≤ openBall c R := ball_subset_ball' (le_max_right _ _)
  have h₂ : openBall c R ≤ openBall c' (R + dist c c') := ball_subset_ball' le_rfl
  have hR : r' ≤ R + dist c c' := (le_add_of_nonneg_right dist_nonneg).trans
    ((le_max_right r _).trans (le_add_of_nonneg_right dist_nonneg))
  have i₁ := δ.quasiIso_extend_ball H τ c hr (le_max_left _ _) (le_trans h h₁)
  have i₂ := δ.quasiIso_extend_ball H τ c' hr' hR (h₁.trans h₂)
  rw [← F.extend_trans h h₁] at i₁
  rw [← F.extend_trans h₁ h₂] at i₂
  have : QuasiIso (F.extend h₁) := (quasiIso_iff _).2 fun p =>
      (quasiIsoAt_iff_isIso_homologyMap _ p).2 <| by
    have j₁ : IsIso (HomologicalComplex.homologyMap (F.extend h ≫ F.extend h₁) p) := inferInstance
    have j₂ : IsIso (HomologicalComplex.homologyMap (F.extend h₁ ≫ F.extend h₂) p) := inferInstance
    rw [HomologicalComplex.homologyMap_comp] at j₁ j₂
    have := mono_of_mono (HomologicalComplex.homologyMap (F.extend h₁) p)
      (HomologicalComplex.homologyMap (F.extend h₂) p)
    have := epi_of_epi (HomologicalComplex.homologyMap (F.extend h) p)
      (HomologicalComplex.homologyMap (F.extend h₁) p)
    exact isIso_of_mono_of_epi _
  exact quasiIso_of_comp_right (F.extend h) (F.extend h₁)

end DilationAction

/-- In dimension zero all balls are equal. -/
theorem isLocallyConstantOnBalls_of_eq_zero (F : PrefactorizationAlgebra.{v} R
    (EuclideanSpace ℝ (Fin n))) (hn : n = 0) : F.IsLocallyConstantOnBalls := by
  subst hn
  have key {U V : Opens (EuclideanSpace ℝ (Fin 0))} (h : U ≤ V) (h' : U = V) :
      QuasiIso (F.extend h) := by
    subst h'
    rw [F.extend_refl]
    infer_instance
  refine fun c c' r r' hr hr' h => key h (Opens.ext ?_)
  exact (Subsingleton.eq_univ_of_nonempty ⟨c, mem_ball_self hr⟩).trans
    (Subsingleton.eq_univ_of_nonempty ⟨c', mem_ball_self hr'⟩).symm

end PrefactorizationAlgebra
