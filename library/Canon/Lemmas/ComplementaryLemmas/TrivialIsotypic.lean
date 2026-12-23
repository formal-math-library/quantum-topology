import Canon.NumberTheory.Automorphic.RelativeTraceFormula.Basic

/-!
# The trivial representation of an adelic group

The constant functions carry the trivial representation of `G(𝔸) = G(F_∞) × G(𝔸^∞)`. In the isotypic
subspace of any representation an element of `G(𝔸^∞)` that acts by a scalar multiplies every
function by it.
-/

open MeasureTheory TensorProduct AutomorphicRepresentation
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

/-- The trivial `(𝔤, K)`-module `ℂ`. -/
def trivialGK {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {K : Type*} [Group K] [TopologicalSpace K]
    (Ad : Representation ℝ K 𝔤) (𝔨 : LieSubalgebra ℝ 𝔤) (exp : 𝔨 → K) :
    GKModule 𝔤 K Ad 𝔨 exp ℂ where
  lie := 0
  map_lie _ _ := by simp
  rep := Representation.trivial ℂ K ℂ
  continuous_apply _ _ := by simpa using continuous_const
  exists_decomposition := by
    refine ⟨fun i => if i = 0 then ⊤ else ⊥, ?_, ?_, fun i => ⟨inferInstance, fun k v hv => by
      simpa using hv⟩⟩
    · intro i
      rcases eq_or_ne i 0 with rfl | hi
      · refine disjoint_bot_right.mono_right (iSup₂_le fun j hj => ?_)
        simp only [if_neg hj, le_refl]
      · simp [hi]
    · exact eq_top_iff.2 (le_iSup_of_le 0 (by simp))
  hasDerivAt _ _ _ := by simpa using hasDerivAt_const _ _
  conj_eq _ _ := by simp

section Isotypic

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {Ginf : Type*} [Group Ginf] [TopologicalSpace Ginf]
  [ChartedSpace H Ginf] [LieGroup 𝓜 ∞ Ginf] [CompleteSpace E] {Gfin : Type*} [Group Gfin]
  {Kinf : Subgroup Ginf} (D : LieGroup.LieAlgebraDatum 𝓜 Ginf)
  {Ad : Representation ℝ Kinf (GroupLieAlgebra 𝓜 Ginf)}
  {𝔨 : LieSubalgebra ℝ (GroupLieAlgebra 𝓜 Ginf)} {expK : 𝔨 → Kinf}

/-- The constant function `1` lies in the isotypic subspace of the trivial representation. -/
theorem one_mem_isotypicSubspace {L : Submodule ℂ (Ginf × Gfin → ℂ)} (h : (fun _ => 1) ∈ L) :
    (fun _ => 1) ∈ isotypicSubspace
      (gkTensorAction (trivialGK Ad 𝔨 expK) (Representation.trivial ℂ Gfin ℂ))
      (gkAction 𝓜 Ginf Kinf D) L := by
  let f : Ginf × Gfin → ℂ := fun _ => 1
  have hf : f ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  have hW : ∀ i, ∀ w ∈ ℂ ∙ f, gkAction 𝓜 Ginf Kinf D i w ∈ ℂ ∙ f := by
    intro i w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rcases i with X | k | y
    · have : gkAction 𝓜 Ginf Kinf D (.inl X) (c • f) = 0 := funext fun x => by
        simp [gkAction, f]
      rw [this]
      exact zero_mem _
    · exact hw
    · exact hw
  refine Submodule.mem_iSup_of_mem (ℂ ∙ f) (Submodule.mem_iSup_of_mem
    ⟨hW, (TensorProduct.lid ℂ ℂ).trans (LinearEquiv.toSpanNonzeroSingleton ℂ _ f hf),
      (Submodule.span_singleton_le_iff_mem _ _).2 h, fun i w => ?_⟩
    (Submodule.mem_span_singleton_self f))
  obtain ⟨w, hw⟩ := w
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  rcases i with X | k | y
  · have h0 : gkAction 𝓜 Ginf Kinf D (.inl X) (c • f) = 0 := funext fun x => by
      simp [gkAction, f]
    refine Eq.trans ?_ (Subtype.ext h0.symm : (0 : (ℂ ∙ f : Submodule ℂ _)) = _)
    simp [gkTensorAction, trivialGK]
  · have h1 : gkTensorAction (trivialGK Ad 𝔨 expK) (Representation.trivial ℂ Gfin ℂ)
        (.inr (.inl k)) = LinearMap.id := by
      simp [gkTensorAction, trivialGK]
    rw [h1, LinearMap.id_apply, LinearEquiv.apply_symm_apply]
    rfl
  · have h1 : gkTensorAction (trivialGK Ad 𝔨 expK) (Representation.trivial ℂ Gfin ℂ)
        (.inr (.inr y)) = LinearMap.id := by
      simp [gkTensorAction]
    rw [h1, LinearMap.id_apply, LinearEquiv.apply_symm_apply]
    rfl

/-- If `y ∈ G(𝔸^∞)` acts on `π^∞` by the scalar `c`, then right translation by `y` multiplies every
function of the `π`-isotypic subspace by `c`. -/
theorem apply_mul_of_mem_isotypicSubspace {Vi Vf : Type*} [AddCommGroup Vi] [Module ℂ Vi]
    [AddCommGroup Vf] [Module ℂ Vf] {Mi : GKModule (GroupLieAlgebra 𝓜 Ginf) Kinf Ad 𝔨 expK Vi}
    {ρf : Representation ℂ Gfin Vf} {L : Submodule ℂ (Ginf × Gfin → ℂ)} {y : Gfin} {c : ℂ}
    (hy : ρf y = c • LinearMap.id) {φ : Ginf × Gfin → ℂ}
    (hφ : φ ∈ isotypicSubspace (gkTensorAction Mi ρf) (gkAction 𝓜 Ginf Kinf D) L)
    (g : Ginf × Gfin) : φ (g * (1, y)) = c * φ g := by
  let S : Submodule ℂ (Ginf × Gfin → ℂ) :=
    { carrier := {φ | ∀ g, φ (g * (1, y)) = c * φ g}
      zero_mem' := fun g => by simp
      add_mem' := fun {φ ψ} hφ hψ g => by simp only [Pi.add_apply, hφ g, hψ g, mul_add]
      smul_mem' := fun a φ hφ g => by
        simp only [Pi.smul_apply, smul_eq_mul, hφ g, mul_left_comm] }
  have h : isotypicSubspace (gkTensorAction Mi ρf) (gkAction 𝓜 Ginf Kinf D) L ≤ S := by
    refine iSup₂_le fun W ⟨hW, e, _, he⟩ w hw g => ?_
    have h1 := he (.inr (.inr y)) ⟨w, hw⟩
    have h2 : gkTensorAction Mi ρf (.inr (.inr y)) = c • LinearMap.id := by
      simp only [gkTensorAction, hy, TensorProduct.map_smul_right, TensorProduct.map_id]
    rw [h2, LinearMap.smul_apply, LinearMap.id_apply, map_smul, LinearEquiv.apply_symm_apply] at h1
    exact (congrFun (congrArg Subtype.val h1) g).symm
  exact h hφ g

end Isotypic

end ComplementaryLemmas
