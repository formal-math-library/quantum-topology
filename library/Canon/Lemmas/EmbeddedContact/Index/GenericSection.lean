/-
Sections of a contact structure without zeros on countably many orbits.
-/
import Canon.Lemmas.Manifold.DifferentialForm.ApplyFields
import Canon.Lemmas.Manifold.IntegralCurve.Compact
import Canon.Lemmas.Manifold3.ReebField
import Canon.Lemmas.FurtherProofs.LightFloer.Manifold3.SeifertIsotopy.Thin.GeneralPosition.Family
import Canon.Lemmas.Skein.Homotopy.MeetingGeneric

/-!
# Generic sections of a contact structure

Finitely many sections span the planes of a contact form on a closed manifold.  Almost every
combination of them has no zero on a given curve, as the planes have dimension two.

## Main results

* `EmbeddedContact.exists_sections_area_ne_zero`: finitely many sections span the contact planes.
* `EmbeddedContact.exists_section_ne_zero`: a section without zeros on countably many Reeb orbits.
-/

open Manifold3 Manifold3.Reeb MeasureTheory Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- For a family of antisymmetric matrices `b` and almost all `c` the two entries `j`, `k` of `c b`
do not vanish together where the entry `j`, `k` of `b` does not vanish. -/
theorem ae_forall_sum_ne_zero {ι : Type*} [Fintype ι] {b : ι → ι → ℝ → ℝ}
    (hb : ∀ i j, ContDiff ℝ 1 (b i j)) (hs : ∀ i j t, b j i t = -b i j t) (j k : ι) :
    ∀ᵐ c : ι → ℝ, ∀ t, b j k t ≠ 0 → ∑ i, c i * b i j t = 0 → ∑ i, c i * b i k t ≠ 0 := by
  classical
  let g : (ι → ℝ) × ℝ × ℝ → ℝ × ℝ := fun p =>
    (∑ i, p.1 i * b i j p.2.1, ∑ i, p.1 i * b i k p.2.1)
  have hg : ContDiff ℝ 1 g := by
    have h (i l : ι) : ContDiff ℝ 1 fun p : (ι → ℝ) × ℝ × ℝ => p.1 i * b i l p.2.1 :=
      ((contDiff_apply ℝ ℝ i).comp contDiff_fst).mul
        ((hb i l).comp (contDiff_fst.comp contDiff_snd))
    exact (ContDiff.sum fun i _ => h i j).prodMk (ContDiff.sum fun i _ => h i k)
  have hd (z v : (ι → ℝ) × ℝ × ℝ) (hv : v.2.1 = 0) :
      fderiv ℝ g z v = (∑ i, v.1 i * b i j z.2.1, ∑ i, v.1 i * b i k z.2.1) := by
    obtain ⟨w, hw⟩ : ∃ w : ℝ × ℝ, w = (∑ i, v.1 i * b i j z.2.1, ∑ i, v.1 i * b i k z.2.1) :=
      ⟨_, rfl⟩
    have e (ε : ℝ) : g (z + ε • v) = g z + ε • w := by
      simp only [hw, g, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, hv, mul_zero,
        add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        Prod.smul_mk, Prod.mk_add_mk, Finset.mul_sum, mul_assoc]
    rw [← hw]
    refine Skein.Homotopy.fderiv_apply_eq_of_hasDerivAt_line (hg.differentiable one_ne_zero z) ?_
    rw [funext e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (g z)
  have h := ParamTransversality.ae_injective_fderiv_inr_of_surjective (volume : Measure (ι → ℝ))
    (g := g) (Ω := {p | b j k p.2.1 ≠ 0}) ?_ hg.contDiffOn rfl ?_
  · filter_upwards [h] with c hc t ht h₁ h₂
    have hi := hc (t, 0) ht (Prod.ext h₁ h₂)
    have h₃ : fderiv ℝ g (c, t, 0) (0, 0, 1) = 0 := by
      rw [hd _ _ rfl]
      simp
    have h₄ := hi (h₃.trans (map_zero _).symm : _ = _)
    simp at h₄
  · exact isOpen_ne_fun ((hb j k).continuous.comp (continuous_fst.comp continuous_snd))
      continuous_const
  · rintro ⟨c, t, s⟩ ht - ⟨x, y⟩
    have hjj (i : ι) : b i i t = 0 := by linarith [hs i i t]
    have hjk : j ≠ k := fun e => ht (e ▸ hjj _)
    refine ⟨(Pi.single j (y / b j k t) - Pi.single k (x / b j k t), 0, 0), ?_⟩
    rw [hd _ _ rfl]
    have hkj : b k j t = -b j k t := hs j k t
    have ht' : b j k t ≠ 0 := ht
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hjj, hkj]
    refine Prod.ext ?_ ?_ <;> field_simp <;> ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- Of the vectors that span a contact plane some two have an area that is not zero. -/
theorem exists_area_ne_zero (hα : IsContactForm o α) {ι : Type*} [Fintype ι] {y : M} {X : ι → E3}
    (hX : ∀ v : E3, linearForm (α y) v = 0 → ∃ w : ι → ℝ, ∑ i, w i • X i = v) :
    ∃ j k, bilinearForm (Manifold.extDeriv (𝓡 3) α y) (X j) (X k) ≠ 0 := by
  by_contra! h
  let A := linearForm (α y)
  let B := bilinearForm (Manifold.extDeriv (𝓡 3) α y)
  have h₁ (u v) (hu : A u = 0) (hv : A v = 0) : B u v = 0 := by
    obtain ⟨a, rfl⟩ := hX u hu
    obtain ⟨b, rfl⟩ := hX v hv
    simp [B, h]
  obtain ⟨R, hR, -⟩ := existsUnique_isReebVector hα y
  obtain ⟨Ω, b, hb, hΩ⟩ := exists_wedge hα y
  obtain ⟨u, hu, hu₀⟩ : ∃ u, A u = 0 ∧ u ≠ 0 :=
    (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := A.toLinearMap) (by simp))
  refine hu₀ (eq_zero_of_wedge_ne_zero _ _ Ω hΩ b hb.ne' u hu fun w => ?_)
  have h₂ : B u R = 0 := (bilinearForm_swap _ R u).trans
    (neg_eq_zero.2 ((bilinearForm_apply _ _ _).trans (hR.2 u)))
  have h₃ : A R = 1 := hR.1
  have h₄ : B u (w - A w • R) = 0 := h₁ u _ hu (by simp [h₃])
  rw [map_sub, map_smul, h₂, smul_zero, sub_zero] at h₄
  exact (bilinearForm_apply _ _ _).symm.trans h₄

/-- The part of the vector `v` in the kernel of `A`, along `R`. -/
def planePart (A : E3 →L[ℝ] ℝ) (R v : E3) : E3 :=
  v - A v • R

theorem apply_planePart {A : E3 →L[ℝ] ℝ} {R : E3} (h : A R = 1) (v : E3) :
    A (planePart A R v) = 0 := by
  rw [planePart, map_sub, map_smul, h, smul_eq_mul, mul_one, sub_self]

theorem exists_sum_planePart {ι : Type*} [Fintype ι] {A : E3 →L[ℝ] ℝ} {R : E3} {Z : ι → E3}
    (hZ : ∀ v, ∃ w : ι → ℝ, ∑ i, w i • Z i = v) {v : E3} (hv : A v = 0) :
    ∃ w : ι → ℝ, ∑ i, w i • planePart A R (Z i) = v := by
  obtain ⟨w, hw⟩ := hZ v
  have h : ∑ i, w i * A (Z i) = 0 := by
    rw [← hv, ← hw]
    simp
  refine ⟨w, ?_⟩
  simp only [planePart, smul_sub, Finset.sum_sub_distrib, hw, smul_smul, ← Finset.sum_smul, h,
    zero_smul, sub_zero]

/-- The planes of a contact form on a closed manifold are spanned by finitely many sections. -/
theorem exists_sections_area_ne_zero [CompactSpace M] [T2Space M] (hα : IsContactForm o α) :
    ∃ (ι : Type) (_ : Fintype ι) (X : ι → M → E3),
      (∀ i, ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ i x, linearForm (α x) (X i x) = 0) ∧
      ∀ x, ∃ j k, bilinearForm (Manifold.extDeriv (𝓡 3) α x) (X j x) (X k x) ≠ 0 := by
  obtain ⟨ι, _, Z, hZ, hspan⟩ := Manifold3.SeifertIsotopy.Thin.exists_spanning_fields' (M := M)
  refine ⟨ι, inferInstance, fun i x => planePart (linearForm (α x)) (field hα x) (Z i x),
    fun i => ?_, fun i x => apply_planePart (existsUnique_isReebVector hα x).choose_spec.1.1 _,
    fun x => exists_area_ne_zero hα fun v hv => exists_sum_planePart (hspan x) hv⟩
  have h : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => linearForm (α x) (Z i x) :=
    (hα.1.contMDiff_apply_vectorField (hZ i)).congr fun x =>
      congrArg (α x) (funext fun i => by fin_cases i; rfl)
  exact (hZ i).sub_section (h.smul_section (contMDiff_reebField hα))

/-- **Countably many Reeb orbits.**  On a closed manifold the planes of a contact form have a
section without zeros on them. -/
theorem exists_section_ne_zero [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    {S : Set (Set M)} (hS : S.Countable) (hSα : S ⊆ reebOrbits α) :
    ∃ ψ : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x, α x (fun _ => ψ x) = 0) ∧ ∀ C ∈ S, ∀ y ∈ C, ψ y ≠ 0 := by
  obtain ⟨ι, _, X, hX, hXα, hX0⟩ := exists_sections_area_ne_zero hα
  let D (i j : ι) (x : M) : ℝ := bilinearForm (Manifold.extDeriv (𝓡 3) α x) (X i x) (X j x)
  have hD (i j : ι) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (D i j) :=
    (hα.1.extDeriv.contMDiff_apply_vectorFields (hX i) (hX j)).congr fun x =>
      bilinearForm_apply _ _ _
  have hae : ∀ᵐ c : ι → ℝ, ∀ C ∈ S, ∀ y ∈ C, ∑ i, c i • X i y ≠ 0 := by
    refine (ae_ball_iff hS).2 fun C hC => ?_
    obtain ⟨γ, T, hγ, rfl⟩ := hSα hC
    have hγ' : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ := Manifold.contMDiff_of_isMIntegralCurve
      (isMIntegralCurve_field hα hγ.2.1) (contMDiff_reebField hα)
    have h := ae_all_iff.2 fun j => ae_all_iff.2 fun k =>
      ae_forall_sum_ne_zero (b := fun i j t => D i j (γ t))
        (fun i j => (((hD i j).comp hγ').contDiff).of_le (by simp))
        (fun i j t => bilinearForm_swap _ _ _) j k
    filter_upwards [h] with c hc
    rintro _ ⟨t, rfl⟩ h₀
    obtain ⟨j, k, hjk⟩ := hX0 (γ t)
    have h₁ (l : ι) : ∑ i, c i * D i l (γ t) = 0 := by
      have h₂ := congrArg (fun v => bilinearForm (Manifold.extDeriv (𝓡 3) α (γ t)) v (X l (γ t))) h₀
      simpa using h₂
    exact hc j k t hjk (h₁ j) (h₁ k)
  obtain ⟨c, hc⟩ := hae.exists
  refine ⟨fun x => ∑ i, c i • X i x,
    ContMDiff.sum_section fun i _ => contMDiff_const.smul_section (hX i), fun x => ?_, hc⟩
  have h : linearForm (α x) (∑ i, c i • X i x) = 0 := by
    simp [hXα]
  exact h

end EmbeddedContact
