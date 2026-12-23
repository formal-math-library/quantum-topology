/-
Signs of strips in complex frames: constant strips and spheres along which the frame extends.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.ConstantOperator

/-!
# Constant strips and spliced spheres

If a sphere is spliced into a strip and a complex linear frame extends along it, the operator stays
literally the same, and a system of orientations gives both strips one sign.  A constant strip is
glued with itself, so where its operator is invertible its sign is one.

## Main results

* `FloerAnalysis.Orientation.sign_eq_of_isSpliced`: **spliced spheres.**
* `FloerAnalysis.Orientation.sign_eq_one_of_static`: **constant strips.**
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation

/-- A strip that does not depend on the time is glued with itself to itself. -/
theorem glue_self_of_static {d : ℕ} {X : Type*} {r : StripRep d X}
    (hst : ∀ s t, r.map (s, t) = r.map (s, 0) ∧ r.frame (s, t) = r.frame (s, 0) ∧
      r.coframe (s, t) = r.coframe (s, 0) ∧ r.potential (s, t) = r.potential (s, 0)) (T : ℝ) :
    r.glue r T = r := by
  have hg : ∀ p : ℝ × ℝ, (if p.2 ≤ 0 then (p.1, p.2 + T) else (p.1, p.2 - T) : ℝ × ℝ) =
      (p.1, if p.2 ≤ 0 then p.2 + T else p.2 - T) := fun p => by split_ifs <;> rfl
  refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_)
    (Prod.ext (funext fun p => ?_) (funext fun p => ?_)))
  · exact (apply_ite r.map _ _ _).symm.trans (by rw [hg, (hst _ _).1, ← (hst p.1 p.2).1]; rfl)
  · exact (apply_ite r.frame _ _ _).symm.trans
      (by rw [hg, (hst _ _).2.1, ← (hst p.1 p.2).2.1]; rfl)
  · exact (apply_ite r.coframe _ _ _).symm.trans
      (by rw [hg, (hst _ _).2.2.1, ← (hst p.1 p.2).2.2.1]; rfl)
  · exact (apply_ite r.potential _ _ _).symm.trans
      (by rw [hg, (hst _ _).2.2.2, ← (hst p.1 p.2).2.2.2]; rfl)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r r' : StripRep d X}

/-- **Spliced spheres** along which a complex linear frame extends do not change the signs. -/
theorem sign_eq_of_isSpliced (o : CoherentOrientation 𝒥 Tα Tβ) (hJ : J ∈ 𝒥)
    (hac : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {x y : ↥(Tα ∩ Tβ)}
    {φ φ' : WhitneyClass Tα Tβ (x : X) y} (hr : r.IsOver φ) (hr' : r'.IsOver φ')
    (hc : ∀ q ∈ strip, lead r J q = Gauge.mulI d) (hc' : ∀ q ∈ strip, lead r' J q = Gauge.mulI d)
    (hS : ∀ q ∈ strip, r'.potential q = r.potential q) {S : C(OnePoint ℂ, X)} {c : ℝ × ℝ} {ρ : ℝ}
    (hs : StripRep.IsSpliced r.map r'.map S c ρ)
    (hout : ∀ q ∈ strip, ρ ≤ StripRep.distFrom c q → r'.map q = r.map q ∧ r'.frame q = r.frame q)
    {b : StripBorder d}
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    o.sign φ' J r' b = o.sign φ J r b := by
  have hop : r'.operator J = r.operator J := by
    rw [operator_eq_modelOperator_of_lead hc, operator_eq_modelOperator_of_lead hc']
    funext ξ p
    simp only [modelOperator, fieldOperator]
    split_ifs with hp
    · rw [hS p hp]
    · rfl
  refine sign_eq_of_isSphereSum o hJ hr hr' (p := Fin.elim0) (v := Fin.elim0)
    ⟨fun s hs z v => hac.1 s hs z v, ⟨⟨hr.2.1, hr.2.2.1⟩, hr'.2.1, hr'.2.2.1⟩,
      ⟨S, c, ρ, hs, fun i => i.elim0, fun q hq hqc => ?_⟩, fun i => i.elim0, contDiffOn_const,
      fun q hq w => ?_, fun _ _ _ => Function.bijective_id, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun ξ _ => by rw [hop]; rfl⟩ hop hb
  · obtain ⟨e1, e2⟩ := hout q hq hqc
    exact ⟨e1, e2 ▸ (hr'.2.1 q hq).2.symm⟩
  · exact (DFunLike.congr_fun (hc q hq) w).trans (DFunLike.congr_fun (hc' q hq) w).symm

/-- **Constant strips** with an invertible operator have the sign one. -/
theorem sign_eq_one_of_static (o : CoherentOrientation 𝒥 Tα Tβ) (hJ : J ∈ 𝒥) {x : ↥(Tα ∩ Tβ)}
    {φ : WhitneyClass Tα Tβ (x : X) x} (hr : r.IsOver φ)
    (hst : ∀ s t, r.map (s, t) = r.map (s, 0) ∧ r.frame (s, t) = r.frame (s, 0) ∧
      r.coframe (s, t) = r.coframe (s, 0) ∧ r.potential (s, t) = r.potential (s, 0))
    {b : StripBorder d} (hm : b.m = 0) (hn : b.n = 0)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    o.sign φ J r b = 1 := by
  have hR : r.IsStaticBeyond 0 := fun s t t' _ _ _ =>
    ⟨(hst s t).1.trans (hst s t').1.symm, (hst s t).2.1.trans (hst s t').2.1.symm,
      (hst s t).2.2.2.trans (hst s t').2.2.2.symm⟩
  obtain ⟨T, hT⟩ := o.sign_glue φ φ J r r b b 0 hJ hr hr hR hR
    (fun s _ => (hst s _).2.1.trans (hst s _).2.1.symm) hb hb
  have hg : r.glue r T = r := glue_self_of_static hst T
  have h := hT T le_rfl φ (by rw [hg]; exact hr)
  have he : (b.transport (stripShift (-T)) (stripShift T)).append
      (b.transport (stripShift T) (stripShift (-T))) = b := by
    refine (Border.append_of_level_zero_left ⟨?_, ?_⟩ _).trans
      ((Border.append_of_level_zero _ ⟨hm, hn⟩).symm.trans
        (Border.append_of_level_zero_left ⟨?_, ?_⟩ b)) <;> assumption
  rw [hg, he] at h
  rcases o.sign_eq_one_or φ J r b hJ hr hb with e | e
  · exact e
  · simp [StripRep.gluingSign, hm, e] at h

end FloerAnalysis.Orientation
