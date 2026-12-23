/-
Gradings and degrees in a rotated frame.
-/
import Canon.InstantonFloer.Closed.Proofs.Naturality.GraphEigenspace
import Canon.InstantonFloer.Closed.Complex
import Canon.Lemmas.SpectralFlow.Conjugation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.RotatedTrajectory

/-!
# The grading in a rotated frame

For two frames of one metric the components of forms carry the shifted Hessians of a perturbed
functional to those of the rotated one, so the spectral flows and the gradings are the same, and the
classes of critical points correspond degree by degree.

## Main definitions

* `FarTopology.InstantonClosed.IsRotation.pairEquiv`: rotation of pairs as a linear equivalence.
* `FarTopology.InstantonClosed.IsRotation.classEquiv`: rotation of irreducible critical classes.

## Main results

* `FarTopology.InstantonClosed.IsRotation.isGrade_rotated_iff`: gradings correspond.
* `FarTopology.InstantonClosed.IsRotation.hasDegree_rotated_iff`: degrees of classes correspond.
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

/-- A path of forms in another frame is smooth. -/
theorem contMDiff_pathForm_turn (e e' : OrientedFrame o) {B : ℝ → Form M}
    (hB : ∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => B p.1 a p.2)
    (a : Fin 3) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × M => matForm (e.transition e') (B p.1) a p.2 :=
  contMDiff_finsetSum fun k _ =>
    ((contMDiff_transition e e' a k).comp contMDiff_snd).smul (hB k)

namespace IsRotation

variable (h : IsRotation e e')
include h

/-- The rotation of pairs as a linear equivalence. -/
def pairEquiv : Pair M ≃ₗ[ℝ] Pair M where
  toFun := turnPair (e.transition e')
  invFun := turnPair (e'.transition e)
  map_add' := turnPair_add _
  map_smul' c u := turnPair_smul _ u c
  left_inv := h.turnPair_symm
  right_inv := h.symm.turnPair_symm

/-- The rotation of a pair is smooth exactly when the pair is. -/
theorem isSmoothPair_turnPair_iff (u : Pair M) :
    IsSmoothPair (turnPair (e.transition e') u) ↔ IsSmoothPair u :=
  ⟨fun hu => h.turnPair_symm u ▸ isSmoothPair_turnPair e' e hu, isSmoothPair_turnPair e e'⟩

/-- A rotated form vanishes exactly when the form does. -/
theorem matForm_eq_zero_iff {A : Form M} : matForm (e.transition e') A = 0 ↔ A = 0 :=
  ⟨fun hA => h.matForm_injective (hA.trans (matForm_zero_right _).symm),
    fun hA => by rw [hA, matForm_zero_right]⟩

/-- Every form is the rotation of one. -/
theorem exists_matForm_eq (B : Form M) : ∃ A, matForm (e.transition e') A = B :=
  ⟨_, h.symm.matForm_symm B⟩

/-- Paths of connections correspond. -/
theorem isPath_rotated_iff (α : Form M) (B : ℝ → Form M) :
    IsPath 0 (matForm (e.transition e') α) (fun t => matForm (e.transition e') (B t)) ↔
      IsPath 0 α B := by
  refine and_congr h.matForm_eq_zero_iff (and_congr h.matForm_injective.eq_iff
    (and_congr (forall_congr' fun t => h.isConnection_iff) ⟨fun hB a => ?_, fun hB => ?_⟩))
  · simpa only [h.matForm_symm] using
      contMDiff_pathForm_turn e' e (B := fun t => matForm (e.transition e') (B t)) hB a
  · exact contMDiff_pathForm_turn e e' hB

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] {P : PerturbationFamily e}
  (π : P.Element)

/-- **The eigenspaces of the shifted Hessians in the rotated frame.** -/
theorem eigenspace_shiftedHessian_rotated (δ : ℝ) {A : Form M} (hA : IsConnection A) (μ : ℝ) :
    SpectralFlow.eigenspace (shiftedHessian (h.rotatedFamily P) (h.rotatedElement π) δ
        (matForm (e.transition e') A)) μ =
      (SpectralFlow.eigenspace (shiftedHessian P π δ A) μ).map
        (h.pairEquiv : Pair M →ₗ[ℝ] Pair M) := by
  refine eigenspace_toLinearPMap_map h.pairEquiv _ _ (fun p => ?_) μ
  let U := h.pairEquiv.prodCongr h.pairEquiv
  have hs : {q : Pair M × Pair M | IsSmoothPair q.1 ∧ q.2 = hessian (h.rotatedFamily P)
      (h.rotatedElement π) (matForm (e.transition e') A) q.1 - δ • q.1} =
      U '' {p | IsSmoothPair p.1 ∧ p.2 = hessian P π A p.1 - δ • p.1} := by
    ext q
    obtain ⟨q, rfl⟩ := U.surjective q
    rw [U.injective.mem_set_image]
    refine (and_congr_left' (h.isSmoothPair_turnPair_iff q.1)).trans
      (and_congr_right fun hq => ?_)
    show h.pairEquiv q.2 = _ - δ • turnPair (e.transition e') q.1 ↔ _
    rw [show (U q).1 = turnPair (e.transition e') q.1 from rfl, h.hessian_rotated π hA hq,
      ← turnPair_smul, ← turnPair_sub]
    exact h.pairEquiv.injective.eq_iff (a := q.2) (b := hessian P π A q.1 - δ • q.1)
  rw [hs, show ((h.pairEquiv p.1, h.pairEquiv p.2) : Pair M × Pair M) = U.toLinearMap p from rfl,
    ← LinearEquiv.coe_coe, ← Submodule.map_span, Submodule.mem_map_equiv, LinearEquiv.coe_coe,
    U.symm_apply_apply]

/-- Eigenvalues of the Hessian at a connection correspond. -/
theorem exists_eigenpair_rotated_iff {A : Form M} (hA : IsConnection A) (μ : ℝ) :
    (∃ u, IsSmoothPair u ∧ u ≠ 0 ∧ hessian (h.rotatedFamily P) (h.rotatedElement π)
        (matForm (e.transition e') A) u = μ • u) ↔
      ∃ v, IsSmoothPair v ∧ v ≠ 0 ∧ hessian P π A v = μ • v := by
  refine (h.pairEquiv.surjective.exists).trans (exists_congr fun v => ?_)
  show IsSmoothPair (turnPair _ v) ∧ h.pairEquiv v ≠ 0 ∧
    hessian _ _ _ (turnPair _ v) = μ • turnPair _ v ↔ _
  rw [h.isSmoothPair_turnPair_iff, h.pairEquiv.map_ne_zero_iff]
  refine and_congr_right fun hv => and_congr_right fun _ => ?_
  rw [h.hessian_rotated π hA hv, ← turnPair_smul]
  exact h.pairEquiv.injective.eq_iff (a := hessian P π A v) (b := μ • v)

/-- **Gradings correspond.** -/
theorem isGrade_rotated_iff (α : Form M) (i : ZMod 8) :
    IsGrade (h.rotatedFamily P) (h.rotatedElement π) (matForm (e.transition e') α) i ↔
      IsGrade P π α i := by
  have key : ∀ δ (B : ℝ → Form M) n, (∀ t, IsConnection (B t)) →
      (SpectralFlow.IsSpectralFlow (fun t => shiftedHessian (h.rotatedFamily P)
          (h.rotatedElement π) δ (matForm (e.transition e') (B t))) 0 1 n ↔
        SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n) := fun δ B n hB =>
    SpectralFlow.isSpectralFlow_iff_of_eigenspace_eq_map h.pairEquiv
      fun t μ => h.eigenspace_shiftedHessian_rotated π δ (hB t) μ
  have hgap : ∀ {B : ℝ → Form M}, IsPath 0 α B → ∀ δ : ℝ,
      ((∀ (A : Form M) (μ : ℝ), A = 0 ∨ A = matForm (e.transition e') α → μ ≠ 0 →
        (∃ u, IsSmoothPair u ∧ u ≠ 0 ∧ hessian (h.rotatedFamily P) (h.rotatedElement π) A u =
          μ • u) → δ < |μ|) ↔ ∀ (A : Form M) (μ : ℝ), A = 0 ∨ A = α → μ ≠ 0 →
            (∃ u, IsSmoothPair u ∧ u ≠ 0 ∧ hessian P π A u = μ • u) → δ < |μ|) := fun hB δ => by
    refine (Function.Surjective.forall h.exists_matForm_eq).trans (forall₂_congr fun A μ => ?_)
    rw [h.matForm_eq_zero_iff, h.matForm_injective.eq_iff]
    refine forall_congr' fun hA => ?_
    rw [h.exists_eigenpair_rotated_iff π (hA.elim (fun h0 => h0 ▸ hB.1 ▸ hB.2.2.1 0)
      fun h1 => h1 ▸ hB.2.1 ▸ hB.2.2.1 1)]
  constructor
  · rintro ⟨δ, B, n, ⟨hδ, hδ'⟩, hB, hn, hni⟩
    obtain ⟨B, rfl⟩ : ∃ B' : ℝ → Form M, (fun t => matForm (e.transition e') (B' t)) = B :=
      ⟨_, funext fun t => h.symm.matForm_symm (B t)⟩
    have hB' := (h.isPath_rotated_iff α B).1 hB
    exact ⟨δ, B, n, ⟨hδ, (hgap hB' δ).1 hδ'⟩, hB', (key δ B n hB'.2.2.1).1 hn, hni⟩
  · rintro ⟨δ, B, n, ⟨hδ, hδ'⟩, hB, hn, hni⟩
    exact ⟨δ, _, n, ⟨hδ, (hgap hB δ).2 hδ'⟩, (h.isPath_rotated_iff α B).2 hB,
      (key δ B n hB.2.2.1).2 hn, hni⟩

/-- Rotation on critical points. -/
def criticalEquiv : {A // A ∈ criticalSet P π} ≃
    {A // A ∈ criticalSet (h.rotatedFamily P) (h.rotatedElement π)} :=
  (Equiv.ofBijective _ ⟨h.matForm_injective, h.exists_matForm_eq⟩).subtypeEquiv fun A =>
    (h.mem_criticalSet_rotated_iff π A).symm

/-- Rotation on gauge classes of critical points. -/
def criticalClassEquiv :
    CriticalClass P π ≃ CriticalClass (h.rotatedFamily P) (h.rotatedElement π) :=
  Quot.congr (h.criticalEquiv π) fun A B => exists_congr fun g => and_congr_right fun _ =>
    ((h.matForm_injective.eq_iff (a := B.1)).symm.trans
      (by rw [← gaugeTransform_matForm e e']; rfl))

/-- **Rotation on irreducible critical classes.** -/
def classEquiv : IrreducibleCriticalClass P π ≃
    IrreducibleCriticalClass (h.rotatedFamily P) (h.rotatedElement π) :=
  (h.criticalClassEquiv π).subtypeEquiv fun c => by
    constructor
    · rintro ⟨B, hB⟩
      exact ⟨⟨matForm (e.transition e') B.1, (h.mem_criticalSet_rotated_iff π _).2 B.2.1,
        (h.isIrreducible_matForm _).2 B.2.2⟩, (congrArg (h.criticalClassEquiv π) hB :)⟩
    · rintro ⟨⟨B, hBc, hBi⟩, hB⟩
      obtain ⟨B, rfl⟩ := h.exists_matForm_eq B
      exact ⟨⟨B, (h.mem_criticalSet_rotated_iff π _).1 hBc, (h.isIrreducible_matForm _).1 hBi⟩,
        (h.criticalClassEquiv π).injective hB⟩

/-- The class of a rotated irreducible critical point. -/
theorem classEquiv_mk (B : IrreducibleCriticalPoint P π) :
    h.classEquiv π (.mk B) = IrreducibleCriticalClass.mk ⟨matForm (e.transition e') B.1,
      (h.mem_criticalSet_rotated_iff π _).2 B.2.1, (h.isIrreducible_matForm _).2 B.2.2⟩ :=
  rfl

/-- **Degrees of classes correspond.** -/
theorem hasDegree_rotated_iff (a : IrreducibleCriticalClass P π) (j : ZMod 8) :
    HasDegree (h.classEquiv π a) j ↔ HasDegree a j := by
  let F : IrreducibleCriticalPoint P π →
      IrreducibleCriticalPoint (h.rotatedFamily P) (h.rotatedElement π) := fun B =>
    ⟨matForm (e.transition e') B.1, (h.mem_criticalSet_rotated_iff π _).2 B.2.1,
      (h.isIrreducible_matForm _).2 B.2.2⟩
  have hF : Function.Surjective F := by
    rintro ⟨B, hB, hBi⟩
    obtain ⟨B, rfl⟩ := h.exists_matForm_eq B
    exact ⟨⟨B, (h.mem_criticalSet_rotated_iff π _).1 hB, (h.isIrreducible_matForm _).1 hBi⟩, rfl⟩
  have hmk : ∀ B, IrreducibleCriticalClass.mk (F B) = h.classEquiv π a ↔
      IrreducibleCriticalClass.mk B = a := fun B =>
    (h.classEquiv π).injective.eq_iff (a := IrreducibleCriticalClass.mk B)
  have hG : ∀ B i, IsGrade (h.rotatedFamily P) (h.rotatedElement π) (F B).1 i ↔
      IsGrade P π B.1 i := fun B i => h.isGrade_rotated_iff π B.1 i
  simp only [HasDegree, hF.exists, hF.forall, hmk, hG]

end IsRotation

end FarTopology.InstantonClosed
