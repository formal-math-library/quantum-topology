/-
Families of radial extensions of maps of the boundary of a convex body.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.UnitInterval

/-!
# Radial extensions in families

A family of maps of the unit sphere, over a space `F` and a radius in `[0, 1]`, injective below
radius one, extends radially to a family of maps of the closed unit ball which is injective off the
boundary and pinches the ball exactly as the family at radius one pinches the sphere.

## Main results

* `BordismPresentation.Generation.exists_radialExtension`: the extension.
-/

open Set Metric
open scoped unitInterval

noncomputable section

namespace BordismPresentation.Generation

/-- **Radial extension in a family.**  A continuous family of surjections of the unit sphere,
depending on a point of `F` and a radius in `[0, 1]` and injective below radius one, extends to a
continuous surjection of the closed unit balls over `F` whose identifications are those of the
family at radius one on the sphere. -/
theorem exists_radialExtension {F E : Type*} [TopologicalSpace F] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (B : C((F × I) × sphere (0 : E) 1, sphere (0 : E) 1))
    (hB : ∀ x t w, ∃ v, B ((x, t), v) = w)
    (hinj : ∀ x (t : I), t ≠ 1 → ∀ v v', B ((x, t), v) = B ((x, t), v') → v = v') :
    ∃ Ψ : C(F × closedBall (0 : E) 1, F × closedBall (0 : E) 1),
      Function.Surjective Ψ ∧ (∀ p, (Ψ p).1 = p.1) ∧
      (∀ x (v : sphere (0 : E) 1),
        Ψ (x, ⟨v, sphere_subset_closedBall v.2⟩) =
          (x, ⟨B ((x, 1), v), sphere_subset_closedBall (B ((x, 1), v)).2⟩)) ∧
      ∀ p p', Ψ p = Ψ p' ↔ p = p' ∨ ∃ (x : F) (v v' : sphere (0 : E) 1),
        p = (x, ⟨v, sphere_subset_closedBall v.2⟩) ∧
          p' = (x, ⟨v', sphere_subset_closedBall v'.2⟩) ∧ B ((x, 1), v) = B ((x, 1), v') := by
  classical
  let dir : ∀ v : E, v ≠ 0 → sphere (0 : E) 1 := fun v hv =>
    ⟨‖v‖⁻¹ • v, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]⟩
  let rad : closedBall (0 : E) 1 → I := fun v =>
    ⟨‖(v : E)‖, norm_nonneg _, mem_closedBall_zero_iff.1 v.2⟩
  let G : F × closedBall (0 : E) 1 → E := fun p =>
    if h : (p.2 : E) = 0 then 0 else ‖(p.2 : E)‖ • (B ((p.1, rad p.2), dir p.2 h) : E)
  have hG : ∀ (p : F × closedBall (0 : E) 1) (h : (p.2 : E) ≠ 0),
      G p = ‖(p.2 : E)‖ • (B ((p.1, rad p.2), dir p.2 h) : E) := fun p h => dif_neg h
  have hGn : ∀ p, ‖G p‖ = ‖(p.2 : E)‖ := fun p => by
    by_cases h : (p.2 : E) = 0
    · simp [G, h]
    · rw [hG p h, norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 (B _).2, mul_one]
  have hGc : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases h : (p.2 : E) = 0
    · have h0 : G p = 0 := by simp [G, h]
      rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
      simp only [hGn]
      have hc : Continuous fun q : F × closedBall (0 : E) 1 => ‖(q.2 : E)‖ :=
        (continuous_subtype_val.comp continuous_snd).norm
      simpa [h] using hc.tendsto p
    · have hopen : IsOpen {q : F × closedBall (0 : E) 1 | (q.2 : E) ≠ 0} :=
        isOpen_ne_fun (continuous_subtype_val.comp continuous_snd) continuous_const
      refine (ContinuousOn.continuousAt ?_ (hopen.mem_nhds h))
      rw [continuousOn_iff_continuous_domRestrict]
      have hv : Continuous fun q : {q : F × closedBall (0 : E) 1 | (q.2 : E) ≠ 0} =>
          ((q : F × closedBall (0 : E) 1).2 : E) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
      have hd : Continuous fun q : {q : F × closedBall (0 : E) 1 | (q.2 : E) ≠ 0} =>
          dir ((q : F × closedBall (0 : E) 1).2 : E) q.2 :=
        ((hv.norm.inv₀ fun q => norm_ne_zero_iff.2 q.2).smul hv).subtype_mk _
      refine (hv.norm.smul (continuous_subtype_val.comp (B.continuous.comp
        (((continuous_fst.comp continuous_subtype_val).prodMk (hv.norm.subtype_mk
          fun q => (rad (q : F × closedBall (0 : E) 1).2).2)).prodMk
          hd)))).congr fun q => ?_
      exact (hG _ q.2).symm
  have hmem : ∀ p, G p ∈ closedBall (0 : E) 1 := fun p => by
    rw [mem_closedBall_zero_iff, hGn]
    exact mem_closedBall_zero_iff.1 p.2.2
  have hsph : ∀ x (v : sphere (0 : E) 1),
      G (x, ⟨v, sphere_subset_closedBall v.2⟩) = B ((x, 1), v) := fun x v => by
    have hn : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
    have hv0 : (v : E) ≠ 0 := by rw [← norm_ne_zero_iff, hn]; exact one_ne_zero
    have hdv : dir (v : E) hv0 = v := Subtype.ext (by simp [dir, hn])
    rw [hG _ hv0]
    show ‖(v : E)‖ • (B ((x, rad ⟨v, _⟩), dir (v : E) hv0) : E) = B ((x, 1), v)
    rw [hdv, hn, one_smul, show rad ⟨v, sphere_subset_closedBall v.2⟩ = 1 from Subtype.ext hn]
  refine ⟨⟨fun p => (p.1, ⟨G p, hmem p⟩), continuous_fst.prodMk (hGc.subtype_mk _)⟩, ?_,
    fun _ => rfl, fun x v => Prod.ext rfl (Subtype.ext (hsph x v)), fun p p' => ?_⟩
  · rintro ⟨x, w⟩
    by_cases hw : (w : E) = 0
    · exact ⟨(x, w), Prod.ext rfl (Subtype.ext (by simp [G, hw]))⟩
    · obtain ⟨v, hv⟩ := hB x (rad w) (dir w hw)
      have hn : ‖(‖(w : E)‖ • (v : E))‖ = ‖(w : E)‖ := by
        rw [norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 v.2, mul_one]
      have hwn : ‖(w : E)‖ ≠ 0 := norm_ne_zero_iff.2 hw
      refine ⟨(x, ⟨‖(w : E)‖ • (v : E), by
        rw [mem_closedBall_zero_iff, hn]; exact mem_closedBall_zero_iff.1 w.2⟩), ?_⟩
      have hne : ‖(w : E)‖ • (v : E) ≠ 0 := by rw [← norm_ne_zero_iff, hn]; exact hwn
      have hd : dir (‖(w : E)‖ • (v : E)) hne = v := Subtype.ext (by
        show ‖(‖(w : E)‖ • (v : E))‖⁻¹ • (‖(w : E)‖ • (v : E)) = v
        rw [hn, smul_smul, inv_mul_cancel₀ hwn, one_smul])
      refine Prod.ext rfl (Subtype.ext ?_)
      show G _ = (w : E)
      rw [hG _ hne]
      show ‖(‖(w : E)‖ • (v : E))‖ •
        (B ((x, rad ⟨‖(w : E)‖ • (v : E), _⟩), dir (‖(w : E)‖ • (v : E)) hne) : E) = w
      rw [hd, show rad ⟨‖(w : E)‖ • (v : E), _⟩ = rad w from Subtype.ext hn, hv, hn]
      show ‖(w : E)‖ • (‖(w : E)‖⁻¹ • (w : E)) = w
      rw [smul_smul, mul_inv_cancel₀ hwn, one_smul]
  · constructor
    · intro h
      obtain ⟨hx, hG'⟩ := Prod.ext_iff.1 h
      have hG'' : G p = G p' := congrArg Subtype.val hG'
      replace hx : p.1 = p'.1 := hx
      have hn : ‖(p.2 : E)‖ = ‖(p'.2 : E)‖ := by rw [← hGn, hG'', hGn]
      by_cases h0 : (p.2 : E) = 0
      · have h0' : (p'.2 : E) = 0 := by rw [← norm_eq_zero, ← hn, h0, norm_zero]
        exact Or.inl (Prod.ext hx (Subtype.ext (h0.trans h0'.symm)))
      have h0' : (p'.2 : E) ≠ 0 := by
        rw [← norm_ne_zero_iff, ← hn, norm_ne_zero_iff]; exact h0
      have hr : rad p'.2 = rad p.2 := Subtype.ext hn.symm
      have hdir : B ((p.1, rad p.2), dir p.2 h0) = B ((p.1, rad p.2), dir p'.2 h0') := by
        rw [hG p h0, hG p' h0', ← hn, ← hx, hr] at hG''
        exact Subtype.ext (smul_right_injective E (norm_ne_zero_iff.2 h0) hG'')
      by_cases h1 : ‖(p.2 : E)‖ = 1
      · rw [show rad p.2 = 1 from Subtype.ext h1] at hdir
        exact Or.inr ⟨p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 h1⟩,
          ⟨p'.2, mem_sphere_zero_iff_norm.2 (hn ▸ h1)⟩, rfl, Prod.ext hx.symm rfl, by
            have e : ∀ (v : E) (hv : v ≠ 0) (hv1 : ‖v‖ = 1),
                dir v hv = ⟨v, mem_sphere_zero_iff_norm.2 hv1⟩ := fun v hv hv1 =>
              Subtype.ext (by simp [dir, hv1])
            rwa [e _ h0 h1, e _ h0' (hn ▸ h1)] at hdir⟩
      · have hv := congrArg Subtype.val
          (hinj p.1 (rad p.2) (fun h => h1 (congrArg Subtype.val h)) _ _ hdir)
        change ‖(p.2 : E)‖⁻¹ • (p.2 : E) = ‖(p'.2 : E)‖⁻¹ • (p'.2 : E) at hv
        rw [← hn] at hv
        exact Or.inl (Prod.ext hx (Subtype.ext
          (smul_right_injective E (inv_ne_zero (norm_ne_zero_iff.2 h0)) hv)))
    · rintro (rfl | ⟨x, v, v', rfl, rfl, hv⟩)
      · rfl
      · refine Prod.ext rfl (Subtype.ext ?_)
        show G _ = G _
        rw [hsph, hsph, hv]

end BordismPresentation.Generation
