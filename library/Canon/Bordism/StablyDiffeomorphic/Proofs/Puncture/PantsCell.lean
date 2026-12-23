/-
The pair of pants as the cylinder with a round tube removed.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.Puncture.ShellDomain
import Canon.Bordism.StablyDiffeomorphic.Proofs.Puncture.Whisker
import Canon.Bordism.StablyDiffeomorphic.Proofs.RoundGluings
import Canon.HandleCalculus.ExtendedRestriction

/-!
# The pair of pants as a punctured cylinder

A pair of pants of a round model, moved so that one hole is about the origin, is the part of the
shell outside a round ball, which is the cylinder over a copy of `Y` with a round tube removed.

## Main results

* `BordismB.HandleCalculus.RoundAlgebra.RoundModel.isCellOfBordism_wholeLeft`,
  `isCellOfBordism_wholeRight`.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace HandleCalculus.RoundAlgebra

/-- Two injective smooth maps with one range which reflect smoothness differ by a
diffeomorphism. -/
theorem exists_diffeomorph_of_range_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X]
    [ChartedSpace H X] {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type}
    [TopologicalSpace H₁] {J₁ : ModelWithCorners ℝ E₁ H₁} {A₁ : Type} [TopologicalSpace A₁]
    [ChartedSpace H₁ A₁] {E₂ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type}
    [TopologicalSpace H₂] {J₂ : ModelWithCorners ℝ E₂ H₂} {A₂ : Type} [TopologicalSpace A₂]
    [ChartedSpace H₂ A₂] {f₁ : A₁ → X} {f₂ : A₂ → X} (h₁ : Injective f₁) (h₂ : Injective f₂)
    (hf₁ : ContMDiff J₁ I ∞ f₁) (hf₂ : ContMDiff J₂ I ∞ f₂)
    (hu₁ : ∀ (g : A₂ → A₁) x, ContMDiffAt J₂ I ∞ (f₁ ∘ g) x → ContMDiffAt J₂ J₁ ∞ g x)
    (hu₂ : ∀ (g : A₁ → A₂) x, ContMDiffAt J₁ I ∞ (f₂ ∘ g) x → ContMDiffAt J₁ J₂ ∞ g x)
    (hr : range f₁ = range f₂) :
    ∃ ψ : A₁ ≃ₘ^∞⟮J₁, J₂⟯ A₂, ∀ p, f₂ (ψ p) = f₁ p := by
  choose g hg using fun p : A₁ => (hr ▸ mem_range_self p : f₁ p ∈ range f₂)
  choose g' hg' using fun p : A₂ => (hr.symm ▸ mem_range_self p : f₂ p ∈ range f₁)
  exact ⟨{ toFun := g
           invFun := g'
           left_inv := fun p => h₁ ((hg' _).trans (hg p))
           right_inv := fun p => h₂ ((hg _).trans (hg' p))
           contMDiff_toFun := fun x => hu₂ g x (by
             rw [show f₂ ∘ g = f₁ from funext hg]
             exact hf₁ x)
           contMDiff_invFun := fun x => hu₁ g' x (by
             rw [show f₁ ∘ g' = f₂ from funext hg']
             exact hf₂ x) }, hg⟩

namespace RoundModel

variable {n : ℕ} [NeZero n] {Y : ClosedOrientedManifold 3} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] [T2Space X]
  {o : Manifold.Orientation I X}
  (M : RoundModel n Y o) {b : ClosedOrientedManifold 2}
  {f : BordismB (ClosedOrientedManifold.empty 2) b}
  {g : BordismB b (ClosedOrientedManifold.empty 2)}
  {y : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
  {eY : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ y.carrier}
  (e₀ : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ (glue f g).carrier)
  (he₀ : Y.orientation.Preserves (glue f g).orientation e₀)
  {c : EuclideanSpace ℝ (Fin n)} {s : ℝ} {D : TwoBordism.HandleCalculus.Tube (TwoBordism.cylinder
      (glue f g)) y}
  (hband : ∀ p, M.cylinderShell e₀.symm (D.band p) = M.sphereBand y eY c s p)
  (hinside : D.inside = M.cylinderShell e₀.symm ⁻¹' (M.proj ⁻¹' ball c s))

/-- The holed ball. -/
def holed (c : EuclideanSpace ℝ (Fin n)) (s : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  closedBall 0 1 \ (ball c s ∪ ball 0 (1 / 4))

include he₀ hinside in
/-- **A bordism realised over the holed ball is the cylinder less the tube.** -/
theorem exists_diffeomorph_holed {A B : ClosedOrientedManifold 3} {W : BordismB A B}
    {a : A.carrier → X} {b' : B.carrier → X} (h : M.Realises W (holed c s) a b') :
    ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡∂ 1).prod (𝓡∂ 3)⟯ D.Carrier,
      W.orientation.Preserves D.orientation ψ ∧
        (∀ p, M.cylinderShell e₀.symm (D.incl (ψ (W.inEnd p))) = a p) ∧
        ∀ q, M.cylinderShell e₀.symm (D.incl (ψ (W.outEnd q))) = b' q := by
  obtain ⟨ι, ⟨hi, hs, hu, ho⟩, hr, ha, hb⟩ := h
  set Θ : (TwoBordism.cylinder (glue f g)).carrier → X := M.cylinderShell e₀.symm with hΘ
  have hΘi : Injective Θ := M.injective_cylinderShell e₀.symm.injective
  have hκs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 3)) I ∞ (Θ ∘ D.incl) :=
    (M.contMDiff_cylinderShell e₀).comp D.contMDiff_incl
  have hκr : range (Θ ∘ D.incl) = range ι := by
    rw [hr]
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      have hw := D.incl_notMem w
      rw [hinside] at hw
      have hn := M.norm_proj_shell e₀.symm (D.incl w)
      have h1 := (D.incl w).1.2
      refine ⟨mem_closedBall_zero_iff.2 ?_, fun hm => hm.elim hw fun h0 => ?_⟩
      · show ‖M.proj (M.shell e₀.symm (D.incl w))‖ ≤ 1
        rw [hn, radius]
        linarith [h1.2]
      · have h2 : ‖M.proj (M.shell e₀.symm (D.incl w))‖ < 1 / 4 := mem_ball_zero_iff.1 h0
        rw [hn, radius] at h2
        linarith [h1.1]
    · rintro ⟨h1, h2⟩
      rw [mem_union, not_or, mem_ball_zero_iff, not_lt] at h2
      obtain ⟨w, rfl⟩ := (M.range_shell (a := e₀.symm) e₀.symm.surjective).symm.subset
        (show x ∈ M.proj ⁻¹' {v | 1 / 4 ≤ ‖v‖ ∧ ‖v‖ ≤ 1} from
          ⟨h2.2, mem_closedBall_zero_iff.1 h1⟩)
      exact ⟨D.point w (by rw [hinside]; exact h2.1), rfl⟩
  have hu₂ : ∀ (φ : W.carrier → D.Carrier) x, ContMDiffAt (𝓡∂ 4) I ∞ ((Θ ∘ D.incl) ∘ φ) x →
      ContMDiffAt (𝓡∂ 4) ((𝓡∂ 1).prod (𝓡∂ 3)) ∞ φ x := fun φ x hφ =>
    D.contMDiffAt_of_incl (M.contMDiffAt_of_cylinderShell e₀ (𝓡∂ 4) hφ)
  obtain ⟨ψ, hψ⟩ := exists_diffeomorph_of_range_eq hi (hΘi.comp D.injective_incl) hs hκs
    (fun φ x hφ => hu _ φ x hφ) hu₂ hκr.symm
  refine ⟨ψ, fun w => ?_, fun p => (hψ _).trans (ha p), fun q => (hψ _).trans (hb q)⟩
  have hκo : D.orientation.PreservesAt o (Θ ∘ D.incl) (ψ w) :=
    Manifold.Orientation.PreservesAt.comp (M.preserves_cylinderShell e₀ he₀ _)
      (D.preserves_incl _)
      ((M.contMDiff_cylinderShell e₀).mdifferentiableAt (by simp))
      (D.contMDiff_incl.mdifferentiableAt (by simp))
  exact Manifold.Orientation.PreservesAt.of_comp_left hκo
    (by rw [show (Θ ∘ D.incl) ∘ ψ = ι from funext hψ]; exact ho w)
    (hκs.mdifferentiableAt (by simp)) (ψ.contMDiff.mdifferentiableAt (by simp))

include hband in
omit [NeZero n] [T2Space X] in
/-- The start of the half band, in the model. -/
theorem shell_bandMap_zero (q : Y.carrier) :
    M.cylinderShell e₀.symm (D.incl (D.bandMap (Manifold.halfLineMk 0, eY q))) =
      M.boundary (hom c s) q := by
  show M.cylinderShell e₀.symm (D.band (Manifold.halfLineCoord (Manifold.halfLineMk 0), eY q)) = _
  rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, hband, sphereBand, eY.symm_apply_apply,
    show squash 0 = 0 by simp [squash]]
  rfl

omit [NeZero n] [T2Space X] in
/-- The start of the cylinder, in the model. -/
theorem shell_sourceCollar_zero (q : Y.carrier) :
    M.cylinderShell e₀.symm
        ((TwoBordism.cylinder (glue f g)).sourceCollar (Manifold.halfLineMk 0, e₀ q)) =
      M.boundary (hom 0 (1 / 4)) q := by
  show M.shell e₀.symm (cylinderInCollar (glue f g).carrier (Manifold.halfLineMk 0, e₀ q)) = _
  rw [shell, cylinderInCollar_fst, cylinderInCollar_snd,
    Manifold.halfLineCoord_mk_of_nonneg le_rfl, collarProfile_zero, e₀.symm_apply_apply,
    show radius 0 = 1 / 4 by simp [radius]]
  refine congrFun (congrArg M.boundary (funext fun v => ?_)) q
  simp [hom]

omit [NeZero n] [T2Space X] in
/-- The end of the cylinder, in the model. -/
theorem shell_targetCollar_zero (q : Y.carrier) :
    M.cylinderShell e₀.symm
        ((TwoBordism.cylinder (glue f g)).targetCollar (Manifold.halfLineMk 0, e₀ q)) =
      M.boundary id q := by
  show M.shell e₀.symm (cylinderOutCollar (glue f g).carrier (Manifold.halfLineMk 0, e₀ q)) = _
  rw [shell, cylinderOutCollar_fst, cylinderOutCollar_snd,
    Manifold.halfLineCoord_mk_of_nonneg le_rfl, collarProfile_zero, e₀.symm_apply_apply,
    show radius (1 - 0) = 1 by simp [radius]; norm_num]
  refine congrFun (congrArg M.boundary (funext fun v => ?_)) q
  simp

include he₀ hband hinside in
/-- **The pair of pants over the holed ball is the puncture bracketed to the left.** -/
theorem isCellOfBordism_wholeLeft {P : BordismB (Y.sum Y) Y}
    (hP : M.Realises P (holed c s)
      (Sum.elim (M.boundary (hom c s)) (M.boundary (hom 0 (1 / 4)))) (M.boundary id))
    (e : (Y.sum Y).carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ (glue y (glue f g)).carrier)
    (hl : ∀ q, e (Sum.inl q) = glueL y (glue f g) (eY q))
    (hr : ∀ q, e (Sum.inr q) = glueR y (glue f g) (e₀ q)) :
    HandleCalculus.IsCellOfBordism P D.wholeLeft e e₀ := by
  obtain ⟨ψ, hψo, hψa, hψb⟩ := M.exists_diffeomorph_holed e₀ he₀ hinside hP
  have hi : Injective (M.cylinderShell (S := glue f g) e₀.symm ∘ D.incl) :=
    (M.injective_cylinderShell (a := e₀.symm) e₀.symm.injective).comp D.injective_incl
  have key : ∀ u, D.wholeLeft.sourceCollar
      (Manifold.halfLineMk 0, Sum.elim (glueL y (glue f g)) (glueR y (glue f g)) u) =
        D.sourcePair (Manifold.halfLineMk 0, u) := fun u => by
    show D.sourcePair (Manifold.halfLineMk 0, (TwoBordism.HandleCalculus.Tube.leftSplit y f
        g).toDiffeomorph.symm
      ((assocDiffeo y f g).symm ((TwoBordism.HandleCalculus.SourceSplit.left y (glue f
          g)).toDiffeomorph u))) = _
    exact congrArg (fun v => D.sourcePair (Manifold.halfLineMk 0, v))
      ((TwoBordism.HandleCalculus.Tube.leftSplit y f g).toDiffeomorph.symm_apply_apply u)
  refine ⟨ψ, hψo, fun p => hi ((hψa p).trans ?_), fun q => hi ((hψb q).trans ?_)⟩
  · rcases p with q | q
    · rw [hl]
      refine Eq.trans ?_ (congrArg (M.cylinderShell e₀.symm ∘ D.incl) (key (Sum.inl _))).symm
      exact (M.shell_bandMap_zero e₀ hband q).symm
    · rw [hr]
      refine Eq.trans ?_ (congrArg (M.cylinderShell e₀.symm ∘ D.incl) (key (Sum.inr _))).symm
      exact ((congrArg (M.cylinderShell e₀.symm) (D.squeeze_zero _ _)).trans
        (M.shell_sourceCollar_zero e₀ q)).symm
  · exact ((congrArg (M.cylinderShell e₀.symm) (D.squeeze_zero _ _)).trans
      (M.shell_targetCollar_zero e₀ q)).symm

include he₀ hband hinside in
/-- **The pair of pants over the holed ball is the puncture bracketed to the right.** -/
theorem isCellOfBordism_wholeRight {P : BordismB (Y.sum Y) Y}
    (hP : M.Realises P (holed c s)
      (Sum.elim (M.boundary (hom 0 (1 / 4))) (M.boundary (hom c s))) (M.boundary id))
    (e : (Y.sum Y).carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ (glue (glue f g) y).carrier)
    (hl : ∀ q, e (Sum.inl q) = glueL (glue f g) y (e₀ q))
    (hr : ∀ q, e (Sum.inr q) = glueR (glue f g) y (eY q)) :
    HandleCalculus.IsCellOfBordism P D.wholeRight e e₀ := by
  obtain ⟨ψ, hψo, hψa, hψb⟩ := M.exists_diffeomorph_holed e₀ he₀ hinside hP
  have hi : Injective (M.cylinderShell (S := glue f g) e₀.symm ∘ D.incl) :=
    (M.injective_cylinderShell (a := e₀.symm) e₀.symm.injective).comp D.injective_incl
  have key : ∀ u, D.wholeRight.sourceCollar
      (Manifold.halfLineMk 0, (TwoBordism.HandleCalculus.SourceSplit.right y (glue f
          g)).toDiffeomorph u) =
        D.sourcePair (Manifold.halfLineMk 0, u) := fun u => by
    show D.sourcePair (Manifold.halfLineMk 0, (TwoBordism.HandleCalculus.Tube.rightSplit y f
        g).toDiffeomorph.symm
      ((assocDiffeo f g y) ((TwoBordism.HandleCalculus.SourceSplit.right y (glue f
          g)).toDiffeomorph u))) = _
    exact congrArg (fun v => D.sourcePair (Manifold.halfLineMk 0, v))
      ((TwoBordism.HandleCalculus.Tube.rightSplit y f g).toDiffeomorph.symm_apply_apply u)
  refine ⟨ψ, hψo, fun p => hi ((hψa p).trans ?_), fun q => hi ((hψb q).trans ?_)⟩
  · rcases p with q | q
    · rw [hl]
      refine Eq.trans ?_ (congrArg (M.cylinderShell e₀.symm ∘ D.incl) (key (Sum.inr _))).symm
      exact ((congrArg (M.cylinderShell e₀.symm) (D.squeeze_zero _ _)).trans
        (M.shell_sourceCollar_zero e₀ q)).symm
    · rw [hr]
      refine Eq.trans ?_ (congrArg (M.cylinderShell e₀.symm ∘ D.incl) (key (Sum.inl _))).symm
      exact (M.shell_bandMap_zero e₀ hband q).symm
  · exact ((congrArg (M.cylinderShell e₀.symm) (D.squeeze_zero _ _)).trans
      (M.shell_targetCollar_zero e₀ q)).symm

end RoundModel

end HandleCalculus.RoundAlgebra

end BordismB
