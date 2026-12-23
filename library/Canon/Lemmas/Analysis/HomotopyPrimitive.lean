/-
Primitives of closed forms by contractions, up to the boundary of the domain.
-/
import Canon.Lemmas.Analysis.ConvexPrimitive
import Canon.Lemmas.Analysis.TranslationPrimitive
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Primitives by contractions, up to the boundary

Forms are smooth up to the boundary of their domains and closed at the interior points; the
primitives are smooth up to the boundary and the equations hold at the interior points.

## Main results

* `HomotopyPrimitive.exists_primitive_partial`: contraction of a convex first factor.
* `HomotopyPrimitive.contDiffOn_conePrimitive_of_pieces`,
  `HomotopyPrimitive.extDeriv_conePrimitive_of_pieces`: cones over sets made of convex pieces
  through the vertex.
-/

open Set Filter
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace HomotopyPrimitive

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- A closed form at the interior points of a convex set is closed within the set. -/
theorem extDerivWithin_eq_zero_of_interior {C : Set E} (hC : Convex ℝ C)
    (hne : (interior C).Nonempty) {β : E → E [⋀^Fin k]→L[ℝ] ℝ} (hβ : ContDiffOn ℝ ∞ β C)
    (hd : ∀ x ∈ interior C, extDeriv β x = 0) {x : E} (hx : x ∈ C) :
    extDerivWithin β C x = 0 := by
  have hu := uniqueDiffOn_convex hC hne
  have hc : ContinuousOn (extDerivWithin β C) C :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).continuous.comp_continuousOn
      (hβ.continuousOn_fderivWithin hu (by simp))
  have heq : EqOn (extDerivWithin β C) 0 (interior C) := fun y hy => by
    rw [Pi.zero_apply, ← hd y hy, extDeriv, extDerivWithin,
      fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hy)]
  exact heq.of_subset_closure hc continuousOn_const interior_subset
    ((hC.closure_interior_eq_closure_of_nonempty_interior hne).symm ▸ subset_closure) hx

section Partial

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- The contraction of the first factor to `p`, run in the last variable. -/
def contraction (p : X) (z : (X × Y) × ℝ) : X × Y :=
  (p + Real.smoothTransition z.2 • (z.1.1 - p), z.1.2)

/-- The contraction is smooth. -/
theorem contDiff_contraction (p : X) : ContDiff ℝ ∞ (contraction (Y := Y) p) :=
  (contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_snd).smul
    (contDiff_fst.fst.sub contDiff_const))).prodMk contDiff_fst.snd

/-- The pull-back of a form by the contraction. -/
def contracted (p : X) (G : X × Y → (X × Y) [⋀^Fin k]→L[ℝ] ℝ) (z : (X × Y) × ℝ) :
    ((X × Y) × ℝ) [⋀^Fin k]→L[ℝ] ℝ :=
  (G (contraction p z)).compContinuousLinearMap (fderiv ℝ (contraction p) z)

/-- The primitive of the contraction. -/
def partialPrimitive (p : X) (G : X × Y → (X × Y) [⋀^Fin (k + 1)]→L[ℝ] ℝ) (x : X × Y) :
    (X × Y) [⋀^Fin k]→L[ℝ] ℝ :=
  (ConvexPrimitive.translationPrimitive ((0 : X × Y), (1 : ℝ)) (contracted p G)
    (x, 0)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ (X × Y) ℝ)

/-- At time `t` the contraction has the derivative of the slice. -/
theorem fderiv_contraction_comp_inl (p : X) (x : X × Y) (t : ℝ) :
    (fderiv ℝ (contraction p) (x, t)).comp (ContinuousLinearMap.inl ℝ (X × Y) ℝ) =
      (Real.smoothTransition t • ContinuousLinearMap.fst ℝ X Y).prod
        (ContinuousLinearMap.snd ℝ X Y) := by
  have h1 : HasFDerivAt (fun y : X × Y => contraction p (y, t))
      ((fderiv ℝ (contraction p) (x, t)).comp (ContinuousLinearMap.inl ℝ (X × Y) ℝ)) x :=
    HasFDerivAt.comp (g := contraction p) x
      ((contDiff_contraction (Y := Y) p).differentiable (by simp) (x, t)).hasFDerivAt
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
  have h2 : HasFDerivAt (fun y : X × Y => contraction p (y, t))
      ((Real.smoothTransition t • ContinuousLinearMap.fst ℝ X Y).prod
        (ContinuousLinearMap.snd ℝ X Y)) x :=
    ((((hasFDerivAt_fst (p := x)).sub_const p).const_smul (Real.smoothTransition t)).const_add
      p).prodMk hasFDerivAt_snd
  exact h1.unique h2

/-- **Contraction of a convex first factor.**  A form smooth on `S × W`, closed at the interior
points, minus its pull-back by `(x, y) ↦ (p, y)` is exact at the interior points, with a primitive
smooth on `S × W`. -/
theorem exists_primitive_partial {S : Set X} (hS : Convex ℝ S) (hne : (interior S).Nonempty)
    {p : X} (hp : p ∈ S) {W : Set Y} (hW : IsOpen W)
    {G : X × Y → (X × Y) [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hG : ContDiffOn ℝ ∞ G (S ×ˢ W))
    (hd : ∀ x ∈ interior S ×ˢ W, extDeriv G x = 0) :
    ∃ α : X × Y → (X × Y) [⋀^Fin k]→L[ℝ] ℝ, ContDiffOn ℝ ∞ α (S ×ˢ W) ∧
      ∀ x ∈ interior S ×ˢ W, extDeriv α x = G x - (G (p, x.2)).compContinuousLinearMap
        ((ContinuousLinearMap.inr ℝ X Y).comp (ContinuousLinearMap.snd ℝ X Y)) := by
  refine ⟨partialPrimitive p G, ?_⟩
  set w : (X × Y) × ℝ := (0, 1)
  have hloc : ∀ x ∈ S ×ˢ W, ∃ C : Set Y, x.2 ∈ C ∧ IsOpen C ∧ C ⊆ W ∧ Convex ℝ C := by
    rintro x ⟨-, hx⟩
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hW x.2 hx
    exact ⟨Metric.ball x.2 r, Metric.mem_ball_self hr, Metric.isOpen_ball, hsub, convex_ball _ _⟩
  have hpiece : ∀ x ∈ S ×ˢ W, ∀ C : Set Y, x.2 ∈ C → IsOpen C → C ⊆ W → Convex ℝ C →
      ContDiffOn ℝ ∞ (partialPrimitive p G) (S ×ˢ C) ∧
        ∀ y ∈ S ×ˢ C, extDerivWithin (partialPrimitive p G) (S ×ˢ C) y =
          G y - (G (p, y.2)).compContinuousLinearMap
            ((ContinuousLinearMap.inr ℝ X Y).comp (ContinuousLinearMap.snd ℝ X Y)) := by
    intro x _ C hxC hCo hCW hCc
    have hcv : Convex ℝ (S ×ˢ C) := hS.prod hCc
    have hne' : (interior (S ×ˢ C)).Nonempty := by
      rw [interior_prod_eq, hCo.interior_eq]
      exact hne.prod ⟨x.2, hxC⟩
    have hu := uniqueDiffOn_convex hcv hne'
    set S' : Set ((X × Y) × ℝ) := (S ×ˢ C) ×ˢ univ
    have hcv' : Convex ℝ S' := hcv.prod convex_univ
    have hne'' : (interior S').Nonempty := by
      rw [interior_prod_eq, interior_univ]
      exact hne'.prod univ_nonempty
    have hu' := uniqueDiffOn_convex hcv' hne''
    have hw : ∀ z ∈ S', z + w ∈ S' := fun z hz => ⟨by simpa [w] using hz.1, mem_univ _⟩
    have hmaps : MapsTo (contraction p) S' (S ×ˢ C) := fun z hz => by
      refine ⟨?_, hz.1.2⟩
      have := hS hp hz.1.1 (sub_nonneg.2 (Real.smoothTransition.le_one z.2))
        (Real.smoothTransition.nonneg z.2) (by ring)
      show p + Real.smoothTransition z.2 • (z.1.1 - p) ∈ S
      convert this using 1
      module
    have hGC : ContDiffOn ℝ ∞ G (S ×ˢ C) := hG.mono (prod_mono subset_rfl hCW)
    have hGd : ∀ y ∈ S ×ˢ C, extDerivWithin G (S ×ˢ C) y = 0 := fun y hy =>
      extDerivWithin_eq_zero_of_interior hcv hne' hGC (fun z hz => hd z <| by
        rw [interior_prod_eq, hCo.interior_eq] at hz
        exact ⟨hz.1, hCW hz.2⟩) hy
    have hγ : ContDiffOn ℝ ∞ (contracted p G) S' :=
      Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
        ((hGC.comp (contDiff_contraction p).contDiffOn hmaps).prodMk
          ((contDiff_contraction p).fderiv_right (by simp)).contDiffOn)
    have htop : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact ENat.LEInfty.out
    have hcl : ∀ z ∈ S', z ∈ closure (interior S') := fun z hz =>
      (hcv'.closure_interior_eq_closure_of_nonempty_interior hne'').symm ▸ subset_closure hz
    have hfd : ∀ z ∈ S', fderivWithin ℝ (contraction p) S' z = fderiv ℝ (contraction p) z :=
      fun z hz => ((contDiff_contraction p).differentiable (by simp) z).fderivWithin (hu' z hz)
    have hγd : ∀ z ∈ S', extDerivWithin (contracted p G) S' z = 0 := fun z hz => by
      rw [extDerivWithin_congr' (ω₂ := fun z => (G (contraction p z)).compContinuousLinearMap
          (fderivWithin ℝ (contraction p) S' z))
          (fun z' hz' => by simp only [contracted, hfd z' hz']) hz,
        extDerivWithin_pullback ((hGC.differentiableOn (by simp)) _ (hmaps hz))
          (contDiff_contraction p).contDiffAt.contDiffWithinAt htop hu' (hcl z hz) hz hmaps,
        hGd _ (hmaps hz)]
      ext v
      rfl
    have hT := ConvexPrimitive.contDiffOn_translationPrimitive hcv' hu' hw hγ
    have hinl : ContDiff ℝ ∞ fun y : X × Y => (y, (0 : ℝ)) := contDiff_id.prodMk contDiff_const
    have hmaps0 : MapsTo (fun y : X × Y => (y, (0 : ℝ))) (S ×ˢ C) S' := fun y hy =>
      ⟨hy, mem_univ _⟩
    have hpull : ContDiff ℝ ∞ fun a : ((X × Y) × ℝ) [⋀^Fin k]→L[ℝ] ℝ =>
        a.compContinuousLinearMap (ContinuousLinearMap.inl ℝ (X × Y) ℝ) :=
        (ContinuousAlternatingMap.compContinuousLinearMapCLM (F := ℝ) (ι := Fin k)
          (ContinuousLinearMap.inl ℝ (X × Y) ℝ)).contDiff
    refine ⟨hpull.comp_contDiffOn (hT.comp hinl.contDiffOn hmaps0), fun y hy => ?_⟩
    have hfd0 : ∀ y' ∈ S ×ˢ C, fderivWithin ℝ (fun y : X × Y => (y, (0 : ℝ))) (S ×ˢ C) y' =
        ContinuousLinearMap.inl ℝ (X × Y) ℝ := fun y' hy' =>
      (hasFDerivAt_prodMk_left y' (0 : ℝ)).hasFDerivWithinAt.fderivWithin (hu y' hy')
    rw [extDerivWithin_congr' (ω₂ := fun y => (ConvexPrimitive.translationPrimitive w
        (contracted p G) (y, 0)).compContinuousLinearMap
          (fderivWithin ℝ (fun y : X × Y => (y, (0 : ℝ))) (S ×ˢ C) y))
        (fun y' hy' => by simp only [partialPrimitive, hfd0 y' hy', w]) hy,
      extDerivWithin_pullback (f := fun y : X × Y => (y, (0 : ℝ))) (t := S')
        (show DifferentiableWithinAt ℝ (ConvexPrimitive.translationPrimitive w (contracted p G)) S'
          ((y, (0 : ℝ)) : (X × Y) × ℝ) from (hT.differentiableOn (by simp)) _ (hmaps0 hy))
        hinl.contDiffAt.contDiffWithinAt htop hu
        ((hcv.closure_interior_eq_closure_of_nonempty_interior hne').symm ▸ subset_closure hy) hy
        hmaps0, hfd0 y hy,
      ConvexPrimitive.extDerivWithin_translationPrimitive hcv' hu' hw hγ hγd (hmaps0 hy)]
    ext v
    show contracted p G ((y, 0) + w) _ - contracted p G (y, 0) _ = _
    rw [show ((y, (0 : ℝ)) + w) = (y, 1) by simp [w]]
    show G (contraction p (y, 1)) _ - G (contraction p (y, 0)) _ = G y v - G (p, y.2) _
    rw [show contraction p (y, (1 : ℝ)) = y by simp [contraction],
      show contraction p (y, (0 : ℝ)) = (p, y.2) by simp [contraction]]
    congr 1
    · refine congrArg (G y) (funext fun i => ?_)
      refine (DFunLike.congr_fun (fderiv_contraction_comp_inl p y 1) (v i)).trans ?_
      simp
    · refine congrArg (G (p, y.2)) (funext fun i => ?_)
      refine (DFunLike.congr_fun (fderiv_contraction_comp_inl p y 0) (v i)).trans ?_
      simp
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨C, hxC, hCo, hCW, hCc⟩ := hloc x hx
    exact ((hpiece x hx C hxC hCo hCW hCc).1 x ⟨hx.1, hxC⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨univ ×ˢ C, isOpen_univ.prod hCo, ⟨mem_univ _, hxC⟩,
        fun y hy => ⟨hy.2.1, hy.1.2⟩⟩)
  · have hxS : x ∈ S ×ˢ W := ⟨interior_subset hx.1, hx.2⟩
    obtain ⟨C, hxC, hCo, hCW, hCc⟩ := hloc x hxS
    rw [← (hpiece x hxS C hxC hCo hCW hCc).2 x ⟨interior_subset hx.1, hxC⟩, extDeriv,
      extDerivWithin, fderivWithin_of_mem_nhds
        (prod_mem_nhds (mem_interior_iff_mem_nhds.1 hx.1) (hCo.mem_nhds hxC))]

end Partial

section Pieces

variable {S : Set E} {p : E} {β : E → E [⋀^Fin (k + 1)]→L[ℝ] ℝ}
  (hpieces : ∀ x ∈ S, ∃ C, Convex ℝ C ∧ (interior C).Nonempty ∧ C ⊆ S ∧ p ∈ C ∧
    C ∈ 𝓝[S] x)
  (hβ : ContDiffOn ℝ ∞ β S)

include hpieces hβ

/-- The cone primitive is smooth. -/
theorem contDiffOn_conePrimitive_of_pieces :
    ContDiffOn ℝ ∞ (ConvexPrimitive.conePrimitive p β) S := fun x hx => by
  obtain ⟨C, hC, hne, hCS, hpC, hCx⟩ := hpieces x hx
  exact (ConvexPrimitive.contDiffOn_conePrimitive hC (uniqueDiffOn_convex hC hne) hpC
    (hβ.mono hCS) x (mem_of_mem_nhdsWithin hx hCx)).mono_of_mem_nhdsWithin hCx

/-- At the interior points the form is the derivative of the cone primitive. -/
theorem extDeriv_conePrimitive_of_pieces (hd : ∀ x ∈ interior S, extDeriv β x = 0) {x : E}
    (hx : x ∈ interior S) : extDeriv (ConvexPrimitive.conePrimitive p β) x = β x := by
  obtain ⟨C, hC, hne, hCS, hpC, hCx⟩ := hpieces x (interior_subset hx)
  have hu := uniqueDiffOn_convex hC hne
  have hCn : C ∈ 𝓝 x := nhds_of_nhdsWithin_of_nhds (mem_interior_iff_mem_nhds.1 hx) hCx
  rw [← ConvexPrimitive.extDerivWithin_conePrimitive hC hu hpC (hβ.mono hCS)
    (fun y hy => extDerivWithin_eq_zero_of_interior hC hne (hβ.mono hCS)
      (fun z hz => hd z (interior_mono hCS hz)) hy) (mem_of_mem_nhds hCn),
    extDeriv, extDerivWithin, fderivWithin_of_mem_nhds hCn]

/-- The cone primitive keeps a vanishing on the vectors tangent to a linear hyperplane through
the vertex. -/
theorem conePrimitive_eq_zero_of_pieces (ℓ : E →ₗ[ℝ] ℝ) (hpl : ℓ p = 0)
    (h0 : ∀ y ∈ S, ℓ y = 0 → ∀ w : Fin (k + 1) → E, (∀ i, ℓ (w i) = 0) → β y w = 0)
    {x : E} (hx : x ∈ S) (hxl : ℓ x = 0) {v : Fin k → E} (hv : ∀ i, ℓ (v i) = 0) :
    ConvexPrimitive.conePrimitive p β x v = 0 := by
  obtain ⟨C, hC, -, hCS, hpC, hCx⟩ := hpieces x hx
  exact ConvexPrimitive.conePrimitive_eq_zero hC hpC (hβ.mono hCS) ℓ hpl
    (fun y hy => h0 y (hCS hy)) (mem_of_mem_nhdsWithin hx hCx) hxl hv

end Pieces

end HomotopyPrimitive
