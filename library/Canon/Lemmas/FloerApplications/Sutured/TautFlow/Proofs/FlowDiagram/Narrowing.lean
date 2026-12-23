/-
The annuli of a copy of a side narrowed.
-/
import Canon.Bridge.Proofs.Sutured.PieceBridge.Copy
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Manifold.ImplantDiffeotopy
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Port.Manifold.Surface.Twists.Displacement
import Canon.Lemmas.Sutured.BoundaryCoordinate

/-!
# Narrowing the annuli

An increasing change of the coordinate across the annuli which is linear on `[-1, 1]` and rests
far out is switched off into the manifold along a collar of the boundary.  Composed with the
resulting diffeomorphism, a copy of a side is one whose annuli are as narrow as wanted.

## Main results

* `FarFloer.Sutured.TautFlow.exists_narrowing`: the diffeomorphism.
* `FarFloer.Sutured.TautFlow.isSideCopy_comp_narrowing`: the narrowed copy.
-/

noncomputable section

open Set Filter Function Topology
open Manifold (halfLineMk halfLineCoord halfLineCoord_nonneg halfLineMk_coord
  continuous_halfLineMk contMDiff_halfLineCoord halfLineCoord_mk_of_nonneg)
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow

open _root_.Sutured (boundaryCharts isManifold_boundaryCharts)

attribute [local instance] boundaryCharts isManifold_boundaryCharts

/-- An increasing smooth function that is `lam` times the identity on `[-1, 1]` and the identity
from `2` on in absolute value. -/
theorem exists_narrowingProfile {lam : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) 1) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ (∀ t, |t| ≤ 1 → φ t = lam * t) ∧
      ∀ t, 2 ≤ |t| → φ t = t := by
  refine ⟨fun t => lam * t + (1 - lam) * (t * Real.smoothTransition (t ^ 2 - 1)),
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul (contDiff_id.mul
      (Real.smoothTransition.contDiff.comp ((contDiff_id.pow 2).sub contDiff_const)))),
    fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have hS : HasDerivAt (fun u : ℝ => Real.smoothTransition (u ^ 2 - 1))
        (deriv Real.smoothTransition (t ^ 2 - 1) * (2 * t)) t := by
      have h1 : HasDerivAt (fun u : ℝ => u ^ 2 - 1) (2 * t) t := by
        simpa using ((hasDerivAt_id t).pow 2).sub_const 1
      exact (Real.smoothTransition.contDiff.differentiable
        (show (∞ : WithTop ℕ∞) ≠ 0 by simp) _).hasDerivAt.comp t h1
    have hsum : HasDerivAt
        (fun u => lam * u + (1 - lam) * (u * Real.smoothTransition (u ^ 2 - 1))) _ t :=
      ((hasDerivAt_id t).const_mul lam).add (((hasDerivAt_id t).fun_mul hS).const_mul (1 - lam))
    rw [hsum.deriv]
    have hd : 0 ≤ deriv Real.smoothTransition (t ^ 2 - 1) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have h1 := Real.smoothTransition.nonneg (t ^ 2 - 1)
    have : 0 ≤ t * (deriv Real.smoothTransition (t ^ 2 - 1) * (2 * t)) := by
      nlinarith [mul_nonneg hd (sq_nonneg t)]
    simp only [id_eq]
    nlinarith [hlam.1, mul_nonneg (sub_nonneg.2 hlam.2) (add_nonneg h1 this)]
  · have h : t ^ 2 - 1 ≤ 0 := by nlinarith [sq_abs t, abs_nonneg t]
    simp only [Real.smoothTransition.zero_of_nonpos h]
    ring
  · have h : 1 ≤ t ^ 2 - 1 := by nlinarith [sq_abs t, abs_nonneg t]
    simp only [Real.smoothTransition.one_of_one_le h]
    ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : _root_.Sutured.SuturedManifold o)

/-- A change of the coordinate across one annulus is carried out by a diffeomorphism that keeps
the orientation and moves no other point of the boundary. -/
theorem exists_annulusShift (i : Fin γ.numAnnuli) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hd : ∀ t, 0 < deriv φ t) {R : ℝ} (hfar : ∀ t, R ≤ |t| → φ t = t) :
    ∃ Φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M, o.Preserves o Φ ∧
      (∀ z t, Φ (γ.collar i (z, t)) = γ.collar i (z, φ t)) ∧
      ∀ x ∈ (𝓡∂ 3).boundary M, x ∉ range (γ.collar i) → Φ x = x := by
  obtain ⟨c, hc, hco, hc0, hcpos⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := M)
  let stage : ℝ → ℝ → ℝ := fun s t => t + Real.smoothTransition s * (φ t - t)
  have hst : ContDiff ℝ ∞ fun p : ℝ × ℝ => stage p.1 p.2 :=
    contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hφ.comp contDiff_snd).sub contDiff_snd))
  have hD : ∀ s t, HasDerivAt (stage s)
      (1 + Real.smoothTransition s * (deriv φ t - 1)) t := fun s t =>
    (hasDerivAt_id t).add (((hφ.differentiable (by simp) t).hasDerivAt.sub
      (hasDerivAt_id t)).const_mul _)
  have hpos : ∀ s t, 0 < 1 + Real.smoothTransition s * (deriv φ t - 1) := fun s t => by
    have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    nlinarith [hd t, mul_nonneg h0 (hd t).le]
  have hmono : ∀ s, StrictMono (stage s) := fun s => strictMono_of_deriv_pos fun t => by
    rw [(hD s t).deriv]
    exact hpos s t
  have hrest : ∀ s t, R ≤ |t| → stage s t = t := fun s t ht => by
    simp only [stage, hfar t ht, sub_self, mul_zero, add_zero]
  have hsurj : ∀ s, Surjective (stage s) := fun s => by
    refine (hst.comp (contDiff_const.prodMk contDiff_id)).continuous.surjective
      (tendsto_id.congr' ?_) (tendsto_id.congr' ?_)
    · filter_upwards [eventually_ge_atTop R] with t ht
      exact (hrest s t (ht.trans (le_abs_self t))).symm
    · filter_upwards [eventually_le_atBot (-R)] with t ht
      exact (hrest s t (by linarith [neg_le_abs t])).symm
  obtain ⟨inv, hinv, hl, hr⟩ := Port.exists_inverse_family (φ := stage) hst
    (fun s => ⟨(hmono s).injective, hsurj s⟩) fun s t u v huv => by
      rw [(hD s t).hasFDerivAt.fderiv] at huv
      exact mul_right_cancel₀ (hpos s t).ne' huv
  let q : EuclideanHalfSpace 1 × (Circle × ℝ) → M := fun a => c (a.1, γ.collarToBoundary i a.2)
  have hq : IsLocalDiffeomorph ((𝓡∂ 1).prod ((𝓡 1).prod 𝓘(ℝ, ℝ))) (𝓡∂ 3) ∞ q := fun a =>
    IsLocalDiffeomorphAt.comp _ _ (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞
      ).isLocalDiffeomorph.prodMap (γ.isLocalDiffeomorph_collarToBoundary i)) a) (hc _)
  have hqi : Injective q := fun a b h => by
    have h' := hco.injective h
    simp only [Prod.mk.injEq] at h'
    exact Prod.ext h'.1 (γ.injective_collarToBoundary i h'.2)
  have : Nonempty (EuclideanHalfSpace 1 × (Circle × ℝ)) := ⟨(halfLineMk 0, (1, 0))⟩
  set ρ : EuclideanHalfSpace 1 → ℝ := fun r => Real.smoothTransition (2 - halfLineCoord r) with hρ
  have hρs : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ ρ :=
    Real.smoothTransition.contDiff.contMDiff.comp
      ((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_halfLineCoord)
  have hsm : ∀ g : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod ((𝓡 1).prod 𝓘(ℝ, ℝ))))
        ((𝓡∂ 1).prod ((𝓡 1).prod 𝓘(ℝ, ℝ))) ∞
        fun p : ℝ × (EuclideanHalfSpace 1 × (Circle × ℝ)) =>
          (p.2.1, (p.2.2.1, g (ρ p.2.1 * p.1) p.2.2.2)) := fun g hg => by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod ((𝓡 1).prod 𝓘(ℝ, ℝ)))) 𝓘(ℝ, ℝ) ∞
        fun p : ℝ × (EuclideanHalfSpace 1 × (Circle × ℝ)) => ρ p.2.1 * p.1 :=
      (hρs.comp (contMDiff_fst.comp contMDiff_snd)).mul contMDiff_fst
    exact (contMDiff_fst.comp contMDiff_snd).prodMk
      ((contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd)).prodMk
        (hg.contMDiff.comp (h1.prodMk_space
          (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_snd)))))
  set C : Set (EuclideanHalfSpace 1 × (Circle × ℝ)) :=
    (halfLineMk '' Icc 0 2) ×ˢ (univ ×ˢ Icc (-|R|) |R|) with hC
  have hCc : IsCompact C :=
    (isCompact_Icc.image continuous_halfLineMk).prod (isCompact_univ.prod isCompact_Icc)
  obtain ⟨Ξ, hΞ, hΞ0, hΞq, hΞfix⟩ := Manifold.exists_diffeomorph_family_implant hqi hq hCc
    (k := fun s a => (a.1, (a.2.1, stage (ρ a.1 * s) a.2.2)))
    (l := fun s a => (a.1, (a.2.1, inv (ρ a.1 * s) a.2.2)))
    (hsm stage hst) (hsm inv hinv) (fun s a => by simp [hr]) (fun s a => by simp [hl])
    (fun a => by simp [stage, Real.smoothTransition.zero_of_nonpos])
    fun s a ha => by
      obtain ⟨r, z, t⟩ := a
      simp only [hC, mem_prod, mem_univ, true_and, not_and_or] at ha
      simp only [Prod.mk.injEq, true_and]
      rcases ha with h | h
      · have h2 : 2 < halfLineCoord r := not_le.1 fun h2 =>
          h ⟨halfLineCoord r, ⟨halfLineCoord_nonneg r, h2⟩, halfLineMk_coord r⟩
        rw [show ρ r = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
        simp [stage, Real.smoothTransition.zero_of_nonpos]
      · refine hrest _ t ((le_abs_self R).trans ?_)
        by_contra hlt
        exact h (abs_le.1 (not_le.1 hlt).le)
  have hρ0 : ρ (halfLineMk 0) = 1 := by
    rw [hρ]
    simp only [halfLineCoord_mk_of_nonneg le_rfl, sub_zero]
    exact Real.smoothTransition.one_of_one_le one_le_two
  refine ⟨Ξ 1, o.preserves_of_diffeomorph_family Ξ hΞ (Diffeomorph.ext hΞ0) 1, fun z t => ?_,
    fun x hx hxr => hΞfix 1 x fun ⟨⟨r, p⟩, _, hrx⟩ => ?_⟩
  · have hbot : ∀ p, q (halfLineMk 0, p) = γ.collar i p := fun p => hc0 _
    rw [← hbot, hΞq, ← hbot]
    simp [hρ0, stage, Real.smoothTransition.one_of_one_le]
  · rcases eq_or_lt_of_le (halfLineCoord_nonneg r) with h | h
    · refine hxr ⟨p, ?_⟩
      have hr' : r = halfLineMk 0 := by rw [← halfLineMk_coord r, ← h]
      rw [← hrx, hr']
      exact (hc0 (γ.collarToBoundary i p)).symm
    · exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hcpos r _ h) (hrx ▸ hx)

/-- **The narrowing.**  A diffeomorphism that keeps the orientation multiplies the coordinate
across the annuli by `lam` on them and moves the points of `R±` no further than there. -/
theorem exists_narrowing {lam : ℝ} (hlam : lam ∈ Ioc (0 : ℝ) 1) :
    ∃ Φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M, o.Preserves o Φ ∧
      (∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, Φ (γ.collar i (z, t)) = γ.collar i (z, lam * t)) ∧
      (∀ x ∈ γ.rPlus, Φ x ∈ γ.rPlus ∨ ∃ i z, ∃ t ∈ Icc lam 1, Φ x = γ.collar i (z, t)) ∧
      ∀ x ∈ γ.rMinus, Φ x ∈ γ.rMinus ∨ ∃ i z, ∃ t ∈ Icc (-1) (-lam), Φ x = γ.collar i (z, t) := by
  classical
  obtain ⟨φ, hφ, hd, hlin, hfar⟩ := exists_narrowingProfile hlam
  obtain ⟨Φ, hΦo, hon, -, hoff⟩ : ∃ Φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M, o.Preserves o Φ ∧
      (∀ i ∈ (Finset.univ : Finset (Fin γ.numAnnuli)), ∀ z t,
        Φ (γ.collar i (z, t)) = γ.collar i (z, φ t)) ∧
      (∀ i ∉ (Finset.univ : Finset (Fin γ.numAnnuli)), ∀ p, Φ (γ.collar i p) = γ.collar i p) ∧
      ∀ x ∈ (𝓡∂ 3).boundary M, (∀ i, x ∉ range (γ.collar i)) → Φ x = x := by
    induction (Finset.univ : Finset (Fin γ.numAnnuli)) using Finset.induction_on with
    | empty => exact ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _,
        by simp, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    | @insert j T hj ih =>
      obtain ⟨Φ, hΦo, hon, hother, hoff⟩ := ih
      obtain ⟨Θ, hΘo, gon, goff⟩ := exists_annulusShift γ j hφ hd hfar
      have hne : ∀ i ≠ j, ∀ p, Θ (γ.collar i p) = γ.collar i p := fun i hi p =>
        goff _ (γ.collar_subset i (mem_range_self p)) fun ⟨p', hp'⟩ =>
          (γ.collar_disjoint hi).ne_of_mem (mem_range_self _) (mem_range_self p') hp'.symm
      refine ⟨Φ.trans Θ, fun x => (hΘo _).comp (hΦo x) (Θ.mdifferentiable (by simp) _)
        (Φ.mdifferentiable (by simp) _), fun i hi z t => ?_, fun i hi p => ?_,
        fun x hx hxi => ?_⟩
      · show Θ (Φ _) = _
        rcases Finset.mem_insert.1 hi with rfl | hi'
        · rw [hother i hj, gon]
        · rw [hon i hi', hne i fun h => hj (h ▸ hi')]
      · simp only [Finset.mem_insert, not_or] at hi
        show Θ (Φ _) = _
        rw [hother i hi.2, hne i hi.1]
      · show Θ (Φ x) = x
        rw [hoff x hx hxi, goff x hx (hxi j)]
  have hmono : Monotone φ := (strictMono_of_deriv_pos hd).monotone
  refine ⟨Φ, hΦo, fun i z t ht => by rw [hon i (Finset.mem_univ i), hlin t (abs_le.2 ht)],
    fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hxi : ∃ i, x ∈ range (γ.collar i)
    · obtain ⟨i, ⟨z, t⟩, rfl⟩ := hxi
      rw [hon i (Finset.mem_univ i)]
      by_cases h1 : 1 ≤ φ t
      · exact Or.inl ((γ.mem_rPlus_iff i (z, φ t)).2 h1)
      · refine Or.inr ⟨i, z, φ t, ⟨?_, le_of_not_ge h1⟩, rfl⟩
        have := hmono ((γ.mem_rPlus_iff i (z, t)).1 hx)
        rwa [hlin 1 (by norm_num), mul_one] at this
    · rw [hoff x (γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl hx)))) (not_exists.1 hxi)]
      exact Or.inl hx
  · by_cases hxi : ∃ i, x ∈ range (γ.collar i)
    · obtain ⟨i, ⟨z, t⟩, rfl⟩ := hxi
      rw [hon i (Finset.mem_univ i)]
      by_cases h1 : φ t ≤ -1
      · exact Or.inl ((γ.mem_rMinus_iff i (z, φ t)).2 h1)
      · refine Or.inr ⟨i, z, φ t, ⟨le_of_not_ge h1, ?_⟩, rfl⟩
        have := hmono ((γ.mem_rMinus_iff i (z, t)).1 hx)
        rwa [hlin (-1) (by norm_num), mul_neg_one] at this
    · rw [hoff x (γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr hx)))) (not_exists.1 hxi)]
      exact Or.inl hx

variable {γ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o₀ : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} {e : M → N}

/-- A copy composed with a narrowing is a copy. -/
theorem isSideCopy_comp_narrowing (hc : γ.IsSideCopy o₀ h s e) {lam : ℝ}
    (hlam : lam ∈ Ioc (0 : ℝ) 1) {Φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M} (hΦo : o.Preserves o Φ)
    (hA : ∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, Φ (γ.collar i (z, t)) = γ.collar i (z, lam * t))
    (hP : ∀ x ∈ γ.rPlus, Φ x ∈ γ.rPlus ∨ ∃ i z, ∃ t ∈ Icc lam 1, Φ x = γ.collar i (z, t))
    (hm : ∀ x ∈ γ.rMinus,
      Φ x ∈ γ.rMinus ∨ ∃ i z, ∃ t ∈ Icc (-1) (-lam), Φ x = γ.collar i (z, t)) :
    γ.IsSideCopy o₀ h s (e ∘ Φ) := by
  have hint : ∀ x, (𝓡∂ 3).IsInteriorPoint (Φ x) ↔ (𝓡∂ 3).IsInteriorPoint x :=
    Brouwer.isInteriorPoint_iff_of_isOpenEmbedding (𝓡∂ 3) (𝓡∂ 3)
      Φ.toHomeomorph.isOpenEmbedding
  have hbd : ∀ x, x ∈ (𝓡∂ 3).boundary M ↔ Φ x ∈ (𝓡∂ 3).boundary M := fun x => by
    rw [← ModelWithCorners.compl_interior]
    exact not_congr (hint x).symm
  obtain ⟨δ, hδ, hδA, hδP, hδm⟩ := hc.exists_width
  refine
    { contMDiff := hc.contMDiff.comp Φ.contMDiff
      injective_mfderiv := fun x => ?_
      isEmbedding := hc.isEmbedding.comp Φ.toHomeomorph.isEmbedding
      range_eq := (Φ.surjective.range_comp e).trans hc.range_eq
      image_boundary := ?_
      preservesAt := fun x hx => (hc.preservesAt _ ((hint x).2 hx)).comp (hΦo x)
        ((hc.contMDiff _).mdifferentiableAt (by simp)) (Φ.mdifferentiable (by simp) _)
      tori_eq := hc.tori_eq
      exists_width := ?_ }
  · rw [mfderiv_comp x ((hc.contMDiff _).mdifferentiableAt (by simp))
      (Φ.mdifferentiable (by simp) x)]
    exact (hc.injective_mfderiv _).comp
      ((Φ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
  · rw [image_comp, ← hc.image_boundary]
    refine congrArg (e '' ·) (Set.ext fun y => ⟨?_, fun hy => ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩⟩)
    · rintro ⟨x, hx, rfl⟩
      exact (hbd x).1 hx
    · rwa [hbd, Φ.apply_symm_apply]
  refine ⟨δ * lam, ⟨mul_pos hδ.1 hlam.1, ?_⟩, fun i z t ht => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · calc δ * lam ≤ 1 * 1 := mul_le_mul hδ.2 hlam.2 hlam.1.le zero_le_one
      _ = 1 := one_mul 1
  · simp only [comp_apply, hA i z t ht]
    rw [hδA i z _ ⟨by nlinarith [ht.1, hlam.1, hlam.2], by nlinarith [ht.2, hlam.1, hlam.2]⟩]
    ring
  · rcases hP x hx with h' | ⟨i, z, t, ht, h'⟩
    · exact le_trans (mul_le_of_le_one_right hδ.1.le hlam.2) (hδP _ h')
    · simp only [comp_apply, h']
      rw [hδA i z t ⟨by linarith [ht.1, hlam.1], ht.2⟩]
      exact mul_le_mul_of_nonneg_left ht.1 hδ.1.le
  · rcases hm x hx with h' | ⟨i, z, t, ht, h'⟩
    · exact (hδm _ h').trans (neg_le_neg (mul_le_of_le_one_right hδ.1.le hlam.2))
    · simp only [comp_apply, h']
      rw [hδA i z t ⟨ht.1, by linarith [ht.2, hlam.1]⟩]
      nlinarith [ht.2, hδ.1]

end FarFloer.Sutured.TautFlow

end
