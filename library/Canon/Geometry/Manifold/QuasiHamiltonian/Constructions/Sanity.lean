/-
Tests for the fusion product of two spaces and the reduced space at a conjugacy class.
-/
import Canon.Geometry.Manifold.FlatConnection.BoundaryHolonomyModuli
import Canon.Geometry.Manifold.QuasiHamiltonian.Constructions
import Canon.Geometry.Manifold.QuasiHamiltonian.FusionProduct
import Canon.Geometry.Manifold.QuasiHamiltonian.Sanity
import Canon.Goldman.LiouvilleMeasure
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Braiding
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ClassPreimage
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.FusionProductSpace
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ModuliHomeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tests for the two constructions

On the two factors the fusion product has the two given forms, across them the fusion term; it is
quasi-Hamiltonian, associative, commutative up to the braiding, reversed for the opposite spaces,
and has the trivial space as unit; an example is the fusion product of two doubles of `SU(2)`.  The
reduced space at a class is the reduced space at any member for a compact group, the reduced space
at `1` of the fusion product with the opposite class, a point for a class reduced at itself, the
inverse class for the double reduced by one factor, and the moduli space with holonomies in given
classes for the framed flat connections on a surface with boundary; on a quasi-Hamiltonian space
the shifted form on the preimage of the class is the pullback of the reduced form.
-/

namespace LieGroup.ConstructionsSanity

open CharacterVariety QuasiHamiltonianSanity QuasiHamiltonian
open scoped Manifold ContDiff Quaternion commutatorElement

universe u v w

noncomputable section

section General

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] (m : OrthogonalStructure I G)
  {F₁ K₁ : Type w} {M₁ : Type v} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [TopologicalSpace K₁] (J₁ : ModelWithCorners ℝ F₁ K₁) [TopologicalSpace M₁]
  [ChartedSpace K₁ M₁] [IsManifold J₁ ∞ M₁]
  {F₂ K₂ : Type w} {M₂ : Type v} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [TopologicalSpace K₂] (J₂ : ModelWithCorners ℝ F₂ K₂) [TopologicalSpace M₂]
  [ChartedSpace K₂ M₂] [IsManifold J₂ ∞ M₂]

omit [IsManifold J₁ ∞ M₁] [IsManifold J₂ ∞ M₂] in
/-- The value of a sum of the two pullbacks along the projections. -/
theorem sum_pullback_apply (σ₁ : (x : M₁) → TangentSpace J₁ x [⋀^Fin 2]→L[ℝ] ℝ)
    (σ₂ : (x : M₂) → TangentSpace J₂ x [⋀^Fin 2]→L[ℝ] ℝ) (p : M₁ × M₂) (u w : F₁ × F₂) :
    ((Manifold.pullback (J₁.prod J₂) J₁ Prod.fst σ₁ +
        Manifold.pullback (J₁.prod J₂) J₂ Prod.snd σ₂ :
      (q : M₁ × M₂) → TangentSpace (J₁.prod J₂) q [⋀^Fin 2]→L[ℝ] ℝ) p).toBilin u w =
      (σ₁ p.1).toBilin u.1 w.1 + (σ₂ p.2).toBilin u.2 w.2 := by
  have f₁ : (fun i => (ContinuousLinearMap.fst ℝ F₁ F₂) (![u, w] i)) = ![u.1, w.1] :=
    funext fun i => by fin_cases i <;> rfl
  have f₂ : (fun i => (ContinuousLinearMap.snd ℝ F₁ F₂) (![u, w] i)) = ![u.2, w.2] :=
    funext fun i => by fin_cases i <;> rfl
  show Manifold.pullback (J₁.prod J₂) J₁ Prod.fst σ₁ p ![u, w] +
    Manifold.pullback (J₁.prod J₂) J₂ Prod.snd σ₂ p ![u, w] = _
  rw [Manifold.pullback_apply, Manifold.pullback_apply, mfderiv_fst, mfderiv_snd]
  exact congrArg₂ (fun a b : ℝ => a + b) (congrArg (σ₁ p.1) f₁) (congrArg (σ₂ p.2) f₂)

/-- Along the first factor the fusion product has the first form. -/
theorem pairFusionForm_first (σ₁ : (x : M₁) → TangentSpace J₁ x [⋀^Fin 2]→L[ℝ] ℝ) (Ψ₁ : M₁ → G)
    (σ₂ : (x : M₂) → TangentSpace J₂ x [⋀^Fin 2]→L[ℝ] ℝ) (Ψ₂ : M₂ → G) (p : M₁ × M₂)
    (h₂ : MDifferentiableAt J₂ I Ψ₂ p.2) (u w : F₁) :
    m.pairFusionForm J₁ J₂ σ₁ Ψ₁ σ₂ Ψ₂ p ![((u, 0) : F₁ × F₂), ((w, 0) : F₁ × F₂)] =
      σ₁ p.1 ![u, w] := by
  have z : ∀ x : F₁, momentDeriv I (J₁.prod J₂) (fun q : M₁ × M₂ => Ψ₂ q.2) p
      ((x, 0) : F₁ × F₂) = 0 := fun x => by
    have e := momentDeriv_comp (J := J₁.prod J₂) (f := Prod.snd) (x := p) h₂
      mdifferentiableAt_snd ((x, 0) : F₁ × F₂)
    rw [mfderiv_snd] at e
    exact e.trans (map_zero _)
  refine (ContinuousAlternatingMap.toBilin_apply _ _ _).symm.trans ?_
  erw [OrthogonalStructure.pairFusionForm, fusionForm_toBilin, sum_pullback_apply, z, z]
  erw [map_zero, map_zero, map_zero, map_zero, sub_zero, mul_zero, add_zero, add_zero]
  exact ContinuousAlternatingMap.toBilin_apply _ _ _

/-- Along the second factor the fusion product has the second form. -/
theorem pairFusionForm_second (σ₁ : (x : M₁) → TangentSpace J₁ x [⋀^Fin 2]→L[ℝ] ℝ) (Ψ₁ : M₁ → G)
    (σ₂ : (x : M₂) → TangentSpace J₂ x [⋀^Fin 2]→L[ℝ] ℝ) (Ψ₂ : M₂ → G) (p : M₁ × M₂)
    (h₁ : MDifferentiableAt J₁ I Ψ₁ p.1) (u w : F₂) :
    m.pairFusionForm J₁ J₂ σ₁ Ψ₁ σ₂ Ψ₂ p ![((0, u) : F₁ × F₂), ((0, w) : F₁ × F₂)] =
      σ₂ p.2 ![u, w] := by
  have z : ∀ x : F₂, momentDeriv I (J₁.prod J₂) (fun q : M₁ × M₂ => Ψ₁ q.1) p
      ((0, x) : F₁ × F₂) = 0 := fun x => by
    have e := momentDeriv_comp (J := J₁.prod J₂) (f := Prod.fst) (x := p) h₁
      mdifferentiableAt_fst ((0, x) : F₁ × F₂)
    rw [mfderiv_fst] at e
    exact e.trans (map_zero _)
  refine (ContinuousAlternatingMap.toBilin_apply _ _ _).symm.trans ?_
  erw [OrthogonalStructure.pairFusionForm, fusionForm_toBilin, sum_pullback_apply, z, z]
  erw [map_zero]
  have key : ∀ (B : LinearMap.BilinForm ℝ E) (a b : E) (s : ℝ),
      0 + s + 2⁻¹ * (B 0 a - B 0 b) = s := by simp
  exact (key m.bilin _ _ _).trans (ContinuousAlternatingMap.toBilin_apply _ _ _)

/-- The theorem of the source: for a positive definite form on the Lie algebra the fusion product of
two quasi-Hamiltonian spaces is quasi-Hamiltonian, with the product of the two moment maps. -/
theorem isQuasiHamiltonian_pairFusionForm_of_spaces [I.Boundaryless]
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) [MulAction G M₁] [MulAction G M₂]
    {σ₁ : (x : M₁) → TangentSpace J₁ x [⋀^Fin 2]→L[ℝ] ℝ} {Ψ₁ : M₁ → G}
    {σ₂ : (x : M₂) → TangentSpace J₂ x [⋀^Fin 2]→L[ℝ] ℝ} {Ψ₂ : M₂ → G}
    (h₁ : IsQuasiHamiltonian J₁ m σ₁ Ψ₁) (h₂ : IsQuasiHamiltonian J₂ m σ₂ Ψ₂) :
    IsQuasiHamiltonian (J₁.prod J₂) m (m.pairFusionForm J₁ J₂ σ₁ Ψ₁ σ₂ Ψ₂)
      fun p : M₁ × M₂ => Ψ₁ p.1 * Ψ₂ p.2 :=
  isQuasiHamiltonian_fusionProduct m hm J₁ J₂ σ₁ Ψ₁ σ₂ Ψ₂ h₁ h₂

/-- Fusion is commutative up to isomorphism: `(x, y) ↦ (Ψ₁ x • y, x)` carries the form and the
moment map of `M₂ ⊛ M₁` to those of `M₁ ⊛ M₂`. -/
theorem pairFusionForm_braiding [MulAction G M₁] [MulAction G M₂]
    {σ₁ : (x : M₁) → TangentSpace J₁ x [⋀^Fin 2]→L[ℝ] ℝ} {Ψ₁ : M₁ → G}
    {σ₂ : (x : M₂) → TangentSpace J₂ x [⋀^Fin 2]→L[ℝ] ℝ} {Ψ₂ : M₂ → G}
    (h₁ : IsQuasiHamiltonian J₁ m σ₁ Ψ₁) (h₂ : IsQuasiHamiltonian J₂ m σ₂ Ψ₂) :
    ∃ R : (M₁ × M₂) ≃ₘ⟮J₁.prod J₂, J₂.prod J₁⟯ (M₂ × M₁), (∀ p, R p = (Ψ₁ p.1 • p.2, p.1)) ∧
      Manifold.pullback (J₁.prod J₂) (J₂.prod J₁) R (m.pairFusionForm J₂ J₁ σ₂ Ψ₂ σ₁ Ψ₁) =
        m.pairFusionForm J₁ J₂ σ₁ Ψ₁ σ₂ Ψ₂ ∧ ∀ p, Ψ₂ (R p).1 * Ψ₁ (R p).2 = Ψ₁ p.1 * Ψ₂ p.2 := by
  obtain ⟨R, hR, -, hform, hval⟩ := h₁.exists_braiding h₂
  exact ⟨R, hR, hform, hval⟩

/-- The form of a fusion product on two vectors, by the velocities of the moment maps. -/
theorem pairFusionForm_apply
    (σ₁ : (x : M₁) → TangentSpace J₁ x [⋀^Fin 2]→L[ℝ] ℝ)
    {Ψ₁ : M₁ → G} (h₁ : ContMDiff J₁ I ∞ Ψ₁)
    (σ₂ : (x : M₂) → TangentSpace J₂ x [⋀^Fin 2]→L[ℝ] ℝ) {Ψ₂ : M₂ → G}
    (h₂ : ContMDiff J₂ I ∞ Ψ₂) (p : M₁ × M₂) (u w : F₁ × F₂) :
    m.pairFusionForm J₁ J₂ σ₁ Ψ₁ σ₂ Ψ₂ p ![u, w] = σ₁ p.1 ![u.1, w.1] + σ₂ p.2 ![u.2, w.2] +
      2⁻¹ * (m.bilin (momentDeriv I J₁ Ψ₁ p.1 u.1)
          (adjointEquiv I (Ψ₂ p.2) (momentDeriv I J₂ Ψ₂ p.2 w.2)) -
        m.bilin (momentDeriv I J₁ Ψ₁ p.1 w.1)
          (adjointEquiv I (Ψ₂ p.2) (momentDeriv I J₂ Ψ₂ p.2 u.2))) :=
  (ContinuousAlternatingMap.toBilin_apply _ _ _).symm.trans
    ((pairFusionForm_toBilin h₁ h₂ p u w).trans (congrArg (· + _)
      (congrArg₂ (· + ·) (ContinuousAlternatingMap.toBilin_apply _ _ _)
        (ContinuousAlternatingMap.toBilin_apply _ _ _))))

/-- A trivial space, with no form and constant moment map `1`, is neutral. -/
theorem pairFusionForm_trivial (σ₁ : (x : M₁) → TangentSpace J₁ x [⋀^Fin 2]→L[ℝ] ℝ)
    {Ψ₁ : M₁ → G} (h₁ : ContMDiff J₁ I ∞ Ψ₁) (p : M₁ × M₂) (u w : F₁ × F₂) :
    m.pairFusionForm J₁ J₂ σ₁ Ψ₁ 0 (fun _ => 1) p ![u, w] = σ₁ p.1 ![u.1, w.1] ∧
      m.pairFusionForm J₂ J₁ 0 (fun _ => 1) σ₁ Ψ₁ (p.2, p.1) ![(u.2, u.1), (w.2, w.1)] =
        σ₁ p.1 ![u.1, w.1] := by
  have z : ∀ t : F₂, momentDeriv I J₂ (fun _ : M₂ => (1 : G)) p.2 t = 0 :=
    momentDeriv_const 1 p.2
  have r : ∀ (B : LinearMap.BilinForm ℝ E) (A : E ≃ₗ[ℝ] E) (a b c d : E) (s : ℝ), c = 0 → d = 0 →
      s + 0 + 2⁻¹ * (B a (A c) - B b (A d)) = s ∧ 0 + s + 2⁻¹ * (B c (A a) - B d (A b)) = s := by
    rintro B A a b _ _ s rfl rfl
    simp
  exact ⟨(pairFusionForm_apply m J₁ J₂ σ₁ h₁ 0 contMDiff_const p u w).trans
      (r m.bilin _ _ _ _ _ _ (z _) (z _)).1,
    (pairFusionForm_apply m J₂ J₁ 0 contMDiff_const σ₁ h₁ (p.2, p.1) (u.2, u.1) (w.2, w.1)).trans
      (r m.bilin _ _ _ _ _ _ (z _) (z _)).2⟩

/-- Opposite spaces, with the negative forms and the inverse moment maps, are fused in the other
order: `M₁⁻ ⊛ M₂⁻ = (M₂ ⊛ M₁)⁻`. -/
theorem pairFusionForm_opposite
    (σ₁ : (x : M₁) → TangentSpace J₁ x [⋀^Fin 2]→L[ℝ] ℝ)
    {Ψ₁ : M₁ → G} (h₁ : ContMDiff J₁ I ∞ Ψ₁)
    (σ₂ : (x : M₂) → TangentSpace J₂ x [⋀^Fin 2]→L[ℝ] ℝ) {Ψ₂ : M₂ → G}
    (h₂ : ContMDiff J₂ I ∞ Ψ₂) (p : M₁ × M₂) (u w : F₁ × F₂) :
    m.pairFusionForm J₁ J₂ (-σ₁) (fun x => (Ψ₁ x)⁻¹) (-σ₂) (fun x => (Ψ₂ x)⁻¹) p ![u, w] =
      -m.pairFusionForm J₂ J₁ σ₂ Ψ₂ σ₁ Ψ₁ (p.2, p.1) ![(u.2, u.1), (w.2, w.1)] := by
  have d₁ := (h₁ p.1).mdifferentiableAt (by simp)
  have d₂ := (h₂ p.2).mdifferentiableAt (by simp)
  have r : ∀ (B : LinearMap.BilinForm ℝ E) (A A₁ A₂ : E ≃ₗ[ℝ] E) (a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' : E)
      (s₁ s₂ : ℝ), (∀ x y, B x y = B y x) → (∀ x, A (A₂ x) = x) → a₁' = -A₁ a₁ → b₁' = -A₁ b₁ →
      a₂' = -A₂ a₂ → b₂' = -A₂ b₂ → -s₁ + -s₂ + 2⁻¹ * (B a₁' (A b₂') - B b₁' (A a₂')) =
        -(s₂ + s₁ + 2⁻¹ * (B a₂ (A₁ b₁) - B b₂ (A₁ a₁))) := by
    rintro B A A₁ A₂ a₁ a₂ b₁ b₂ _ _ _ _ s₁ s₂ hB hA rfl rfl rfl rfl
    simp only [map_neg, LinearMap.neg_apply, neg_neg, hA, hB a₂, hB b₂]
    ring
  refine (pairFusionForm_apply m J₁ J₂ (-σ₁) h₁.inv (-σ₂) h₂.inv p u w).trans (Eq.trans ?_
    (congrArg Neg.neg (pairFusionForm_apply m J₂ J₁ σ₂ h₂ σ₁ h₁ (p.2, p.1) (u.2, u.1)
      (w.2, w.1))).symm)
  exact r m.bilin (adjointEquiv I (Ψ₂ p.2)⁻¹) (adjointEquiv I (Ψ₁ p.1)) (adjointEquiv I (Ψ₂ p.2))
    _ _ _ _ _ _ _ _ _ _ m.isSymm.eq (fun x => (adjointRep_mul _ _ x).symm.trans
      ((congrArg (adjointRep I · x) (inv_mul_cancel _)).trans (adjointRep_one x)))
    (momentDeriv_inv d₁ _) (momentDeriv_inv d₁ _) (momentDeriv_inv d₂ _) (momentDeriv_inv d₂ _)

omit [FiniteDimensional ℝ E] [IsManifold J₁ ∞ M₁] [IsManifold J₂ ∞ M₂] in
/-- The velocity of the product of the two moment maps. -/
theorem momentDeriv_mul_prod {Ψ₁ : M₁ → G} (h₁ : ContMDiff J₁ I ∞ Ψ₁) {Ψ₂ : M₂ → G}
    (h₂ : ContMDiff J₂ I ∞ Ψ₂) (p : M₁ × M₂) (t : F₁ × F₂) :
    momentDeriv I (J₁.prod J₂) (fun q : M₁ × M₂ => Ψ₁ q.1 * Ψ₂ q.2) p t =
      (adjointEquiv I (Ψ₂ p.2)).symm (momentDeriv I J₁ Ψ₁ p.1 t.1) +
        momentDeriv I J₂ Ψ₂ p.2 t.2 := by
  have d₁ := (h₁ p.1).mdifferentiableAt (by simp)
  have d₂ := (h₂ p.2).mdifferentiableAt (by simp)
  refine (momentDeriv_mul (J := J₁.prod J₂) (Φ := fun q : M₁ × M₂ => Ψ₁ q.1)
    (Ψ := fun q : M₁ × M₂ => Ψ₂ q.2) (d₁.comp p mdifferentiableAt_fst)
    (d₂.comp p mdifferentiableAt_snd) t).trans (congrArg₂ (fun a b : E =>
      (adjointEquiv I (Ψ₂ p.2)).symm a + b) ?_ ?_)
  · exact (momentDeriv_comp (f := Prod.fst) d₁ mdifferentiableAt_fst t).trans
      (by rw [mfderiv_fst]; rfl)
  · exact (momentDeriv_comp (f := Prod.snd) d₂ mdifferentiableAt_snd t).trans
      (by rw [mfderiv_snd]; rfl)

/-- The fields of 2-forms on a manifold. -/
abbrev TwoForm {F K : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    (J : ModelWithCorners ℝ F K) (M : Type v) [TopologicalSpace M] [ChartedSpace K M] : Type _ :=
  (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ

/-- The other bracketing of a triple. -/
abbrev reassoc {A B C : Type*} (u : (A × B) × C) : A × B × C := (u.1.1, u.1.2, u.2)

/-- Fusion is associative: the two bracketings of a triple product have the same form. -/
theorem pairFusionForm_assoc {F₃ K₃ : Type w} {M₃ : Type v} [NormedAddCommGroup F₃]
    [NormedSpace ℝ F₃] [TopologicalSpace K₃] (J₃ : ModelWithCorners ℝ F₃ K₃) [TopologicalSpace M₃]
    [ChartedSpace K₃ M₃] [IsManifold J₃ ∞ M₃] {σ₁ : TwoForm J₁ M₁} {Ψ₁ : M₁ → G}
    {σ₂ : TwoForm J₂ M₂} {Ψ₂ : M₂ → G} {σ₃ : TwoForm J₃ M₃} {Ψ₃ : M₃ → G}
    (h₁ : ContMDiff J₁ I ∞ Ψ₁) (h₂ : ContMDiff J₂ I ∞ Ψ₂) (h₃ : ContMDiff J₃ I ∞ Ψ₃)
    (x₁ : M₁) (x₂ : M₂) (x₃ : M₃) (u w : (F₁ × F₂) × F₃) :
    m.pairFusionForm (J₁.prod J₂) J₃ (m.pairFusionForm J₁ J₂ σ₁ Ψ₁ σ₂ Ψ₂)
        (Ψ₁ ∘ Prod.fst * Ψ₂ ∘ Prod.snd) σ₃ Ψ₃ ((x₁, x₂), x₃) ![u, w] =
      m.pairFusionForm J₁ (J₂.prod J₃) σ₁ Ψ₁ (m.pairFusionForm J₂ J₃ σ₂ Ψ₂ σ₃ Ψ₃)
        (Ψ₂ ∘ Prod.fst * Ψ₃ ∘ Prod.snd) (x₁, x₂, x₃) ![reassoc u, reassoc w] := by
  have h₁₂ : ContMDiff (J₁.prod J₂) I ∞ fun p : M₁ × M₂ => Ψ₁ p.1 * Ψ₂ p.2 :=
    (h₁.comp contMDiff_fst).mul (h₂.comp contMDiff_snd)
  have h₂₃ : ContMDiff (J₂.prod J₃) I ∞ fun p : M₂ × M₃ => Ψ₂ p.1 * Ψ₃ p.2 :=
    (h₂.comp contMDiff_fst).mul (h₃.comp contMDiff_snd)
  have r : ∀ (B : LinearMap.BilinForm ℝ E) (A A' A'' : E ≃ₗ[ℝ] E)
      (a₁ a₂ a₃ b₁ b₂ b₃ c₁₂ d₁₂ c₂₃ d₂₃ : E) (s₁ s₂ s₃ s₁₂ s₂₃ : ℝ),
      (∀ x y, B (A x) (A y) = B x y) → (∀ x, A'' x = A (A' x)) →
      c₁₂ = A.symm a₁ + a₂ → d₁₂ = A.symm b₁ + b₂ → c₂₃ = A'.symm a₂ + a₃ →
      d₂₃ = A'.symm b₂ + b₃ → s₁₂ = s₁ + s₂ + 2⁻¹ * (B a₁ (A b₂) - B b₁ (A a₂)) →
      s₂₃ = s₂ + s₃ + 2⁻¹ * (B a₂ (A' b₃) - B b₂ (A' a₃)) →
      s₁₂ + s₃ + 2⁻¹ * (B c₁₂ (A' b₃) - B d₁₂ (A' a₃)) =
        s₁ + s₂₃ + 2⁻¹ * (B a₁ (A'' d₂₃) - B b₁ (A'' c₂₃)) := by
    rintro B A A' A'' a₁ a₂ a₃ b₁ b₂ b₃ _ _ _ _ s₁ s₂ s₃ _ _ hB hA rfl rfl rfl rfl rfl rfl
    have h : ∀ x y, B (A.symm x) y = B x (A y) := fun x y => by
      rw [← hB, LinearEquiv.apply_symm_apply]
    simp only [hA, map_add, LinearMap.add_apply, LinearEquiv.apply_symm_apply, h]
    ring
  refine (pairFusionForm_apply m (J₁.prod J₂) J₃ _ h₁₂ σ₃ h₃ ((x₁, x₂), x₃) u w).trans
    (Eq.trans ?_ (pairFusionForm_apply m J₁ (J₂.prod J₃) σ₁ h₁ _ h₂₃ (x₁, x₂, x₃)
      (u.1.1, u.1.2, u.2) (w.1.1, w.1.2, w.2)).symm)
  exact r m.bilin (adjointEquiv I (Ψ₂ x₂)) (adjointEquiv I (Ψ₃ x₃)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (m.bilin_adjointEquiv _) (fun x => adjointRep_mul (Ψ₂ x₂) (Ψ₃ x₃) x)
    (momentDeriv_mul_prod J₁ J₂ h₁ h₂ (x₁, x₂) _) (momentDeriv_mul_prod J₁ J₂ h₁ h₂ (x₁, x₂) _)
    (momentDeriv_mul_prod J₂ J₃ h₂ h₃ (x₂, x₃) _) (momentDeriv_mul_prod J₂ J₃ h₂ h₃ (x₂, x₃) _)
    (pairFusionForm_apply m J₁ J₂ σ₁ h₁ σ₂ h₂ (x₁, x₂) u.1 w.1)
    (pairFusionForm_apply m J₂ J₃ σ₂ h₂ σ₃ h₃ (x₂, x₃) (u.1.2, u.2) (w.1.2, w.2))

/-- The fusion product of two spaces is the iterated one for the two pulled back spaces. -/
theorem pairFusionForm_eq_fusionProductForm
    (σ₁ : (x : M₁) → TangentSpace J₁ x [⋀^Fin 2]→L[ℝ] ℝ) (Ψ₁ : M₁ → G)
    (σ₂ : (x : M₂) → TangentSpace J₂ x [⋀^Fin 2]→L[ℝ] ℝ) (Ψ₂ : M₂ → G) :
    m.pairFusionForm J₁ J₂ σ₁ Ψ₁ σ₂ Ψ₂ = m.fusionProductForm (J₁.prod J₂)
      [(Manifold.pullback (J₁.prod J₂) J₁ Prod.fst σ₁, fun p => Ψ₁ p.1),
        (Manifold.pullback (J₁.prod J₂) J₂ Prod.snd σ₂, fun p => Ψ₂ p.2)] := by
  have h : ∀ (τ : (p : M₁ × M₂) → TangentSpace (J₁.prod J₂) p [⋀^Fin 2]→L[ℝ] ℝ) (Φ : M₁ × M₂ → G),
      m.fusionProductForm (J₁.prod J₂) [(τ, Φ)] = τ := fun τ Φ =>
    eq_of_toBilin_eq fun p u w => by
      show (m.fusionForm (J₁.prod J₂) (τ + 0) Φ (fun _ => (1 : G)) p).toBilin u w = _
      rw [fusionForm_toBilin, momentDeriv_const, momentDeriv_const, add_zero, map_zero, map_zero]
      simp
  rw [OrthogonalStructure.fusionProductForm, h]
  simp only [List.map_cons, List.map_nil, List.prod_singleton]
  rfl

end General

/-- Across the two factors the fusion term is added: for two copies of `ℍˣ` with the identity as
maps and no forms, at `(1, 1)` the value on `(i, 0)` and `(0, i)` is `(1/2) Re (i i) = -1/2`. -/
theorem pairFusionForm_cross (m : OrthogonalStructure 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ)
    (hm : ∀ X Y : ℍ[ℝ], m.form X Y = (X * Y).re) :
    m.pairFusionForm 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) 0 (fun x : ℍ[ℝ]ˣ => x) 0 (fun x : ℍ[ℝ]ˣ => x)
      ((1 : ℍ[ℝ]ˣ), (1 : ℍ[ℝ]ˣ))
      ![((Quaternion.ofFour 0 1 0 0, 0) : ℍ[ℝ] × ℍ[ℝ]),
        ((0, Quaternion.ofFour 0 1 0 0) : ℍ[ℝ] × ℍ[ℝ])] = -1 / 2 := by
  have h0 : Manifold.pullback (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ])
        (Prod.fst : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ → ℍ[ℝ]ˣ) (0 : (x : ℍ[ℝ]ˣ) →
          TangentSpace 𝓘(ℝ, ℍ[ℝ]) x [⋀^Fin 2]→L[ℝ] ℝ) +
      Manifold.pullback (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ])
        (Prod.snd : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ → ℍ[ℝ]ˣ) (0 : (x : ℍ[ℝ]ˣ) →
          TangentSpace 𝓘(ℝ, ℍ[ℝ]) x [⋀^Fin 2]→L[ℝ] ℝ) = 0 := by
    refine funext fun x => ?_
    ext v
    show (0 : ℝ) + 0 = 0
    simp
  rw [OrthogonalStructure.pairFusionForm, h0]
  refine (fusionForm_quaternion m hm 1 1 _ _).trans ?_
  norm_num

/-- The area form of a plane survives as the form of the second factor. -/
theorem pairFusionForm_plane (m : OrthogonalStructure 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ) :
    m.pairFusionForm 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 0 (fun _ : ℝ × ℝ => (1 : ℍ[ℝ]ˣ))
      (fun _ => planeArea) (fun _ : ℝ × ℝ => (1 : ℍ[ℝ]ˣ)) ((0, 0), (0, 0))
      ![((0, (1, 0)) : (ℝ × ℝ) × ℝ × ℝ), ((0, (0, 1)) : (ℝ × ℝ) × ℝ × ℝ)] = 1 := by
  refine (pairFusionForm_second m 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 0 _ (fun _ => planeArea) _ _
    mdifferentiableAt_const (((1 : ℝ), (0 : ℝ)) : ℝ × ℝ) (((0 : ℝ), (1 : ℝ)) : ℝ × ℝ)).trans ?_
  exact (planeArea_apply _ _).trans (by norm_num)

section Sphere

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024

attribute [local instance] lieGroup_sphere

local instance : Fact (Module.finrank ℝ ℍ[ℝ] = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩

/-- The source's kind of example: the fusion product of two doubles of `SU(2)` is
quasi-Hamiltonian with the product of the commutators as moment map. -/
theorem isQuasiHamiltonian_pairFusionForm :
    letI : MulAction UnitQuatGroup (UnitQuatGroup × UnitQuatGroup) :=
      MulAction.compHom _ (ConjAct.toConjAct (G := UnitQuatGroup)).toMonoidHom
    IsQuasiHamiltonian (((𝓡 3).prod (𝓡 3)).prod ((𝓡 3).prod (𝓡 3))) sphereInner
      (sphereInner.pairFusionForm ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3))
        sphereInner.doubleTwoForm (fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹)
        sphereInner.doubleTwoForm (fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹))
      (fun p : (UnitQuatGroup × UnitQuatGroup) × (UnitQuatGroup × UnitQuatGroup) =>
        p.1.1 * p.1.2 * p.1.1⁻¹ * p.1.2⁻¹ * (p.2.1 * p.2.2 * p.2.1⁻¹ * p.2.2⁻¹)) :=
  isQuasiHamiltonian_fusionForm_sphere

end Sphere

/-- The projection of the preimage of a conjugacy class to the reduced space at the class. -/
def classProj {G M : Type*} [Group G] [MulAction G M] [TopologicalSpace M] (Φ : M → G) (μ : G) :
    {x : M // IsConj μ (Φ x)} → classReducedSpace Φ μ :=
  Quotient.mk _

/-- A map from the reduced space at a class is continuous exactly when it is so on the preimage of
the class, with the topology of `M`. -/
theorem continuous_classReducedSpace_iff {G M X : Type*} [Group G] [MulAction G M]
    [TopologicalSpace M] [TopologicalSpace X] (Φ : M → G) (μ : G) (f : classReducedSpace Φ μ → X) :
    Continuous f ↔ Continuous fun z => f (classProj Φ μ z) :=
  isQuotientMap_quot_mk.continuous_iff

/-- Reduction by the first factor of a product. A second group that acts on `M` by homeomorphisms,
commutes with the first and keeps `Φ` acts on the reduced space at a class, and a moment map for it
that the first group keeps descends to one of the reduced space. -/
theorem classReducedSpace_residual {G G₂ M : Type*} [Group G] [Group G₂] [TopologicalSpace G₂]
    [TopologicalSpace M] [MulAction G M] [MulAction G₂ M] [SMulCommClass G G₂ M]
    [ContinuousConstSMul G₂ M] {Φ : M → G} {Φ₂ : M → G₂} (hΦ₂ : Continuous Φ₂)
    (h₁ : ∀ (h : G₂) (x : M), Φ (h • x) = Φ x) (h₂ : ∀ (g : G) (x : M), Φ₂ (g • x) = Φ₂ x)
    (heq : ∀ (h : G₂) (x : M), Φ₂ (h • x) = h * Φ₂ x * h⁻¹) (μ : G) :
    ∃ (_ : MulAction G₂ (classReducedSpace Φ μ)) (Ψ : classReducedSpace Φ μ → G₂),
      (∀ (h : G₂) (z w : {x : M // IsConj μ (Φ x)}), w.1 = h • z.1 →
        h • classProj Φ μ z = classProj Φ μ w) ∧
      (∀ z, Ψ (classProj Φ μ z) = Φ₂ z.1) ∧
      ContinuousConstSMul G₂ (classReducedSpace Φ μ) ∧ Continuous Ψ ∧
      ∀ (h : G₂) (q : classReducedSpace Φ μ), Ψ (h • q) = h * Ψ q * h⁻¹ := by
  let act (h : G₂) (z : {x : M // IsConj μ (Φ x)}) : {x : M // IsConj μ (Φ x)} :=
    ⟨h • z.1, (h₁ h z.1).symm ▸ z.2⟩
  let A : MulAction G₂ (classReducedSpace Φ μ) := {
    smul := fun h => Quotient.map (act h) fun x y ⟨g, hg⟩ => ⟨g, by
      show g • h • y.1 = h • x.1
      rw [smul_comm, show g • y.1 = x.1 from hg]⟩
    one_smul := fun q => Quotient.inductionOn q fun z =>
      congrArg (Quotient.mk _) (Subtype.ext (one_smul G₂ z.1))
    mul_smul := fun h k q => Quotient.inductionOn q fun z =>
      congrArg (Quotient.mk _) (Subtype.ext (mul_smul h k z.1)) }
  let Ψ : classReducedSpace Φ μ → G₂ := Quotient.lift (fun z => Φ₂ z.1) fun x y ⟨g, hg⟩ => by
    rw [← show g • y.1 = x.1 from hg, h₂]
  refine ⟨A, Ψ, fun h z w hw => congrArg (classProj Φ μ) (Subtype.ext hw.symm : act h z = w),
    fun _ => rfl, ⟨fun h => ?_⟩, ?_, fun h q => Quotient.inductionOn q fun z => heq h z.1⟩
  · exact (continuous_classReducedSpace_iff Φ μ _).2 (continuous_quot_mk.comp
      (((continuous_const_smul h).comp continuous_subtype_val).subtype_mk _))
  · exact (continuous_classReducedSpace_iff Φ μ Ψ).2 (hΦ₂.comp continuous_subtype_val)

/-- The plane with the rotations and a constant map has a half-line as its reduced space. -/
theorem classReducedSpace_plane :
    ∃ e : classReducedSpace (fun _ : ℂ => (1 : Circle)) 1 ≃ₜ Set.Ici (0 : ℝ),
      ∀ z : {_z : ℂ // IsConj (1 : Circle) 1}, (e (Quotient.mk _ z)).1 = ‖z.1‖ := by
  have hrot (z : ℂ) : ∃ g : Circle, g • ((‖z‖ : ℝ) : ℂ) = z :=
    ⟨Circle.exp z.arg, by
      rw [Circle.smul_def, Circle.coe_exp, smul_eq_mul, mul_comm]
      exact Complex.norm_mul_exp_arg_mul_I z⟩
  refine ⟨{
    toFun := Quotient.lift (fun z => ⟨‖z.1‖, norm_nonneg _⟩) fun x y ⟨g, hg⟩ => Subtype.ext ?_
    invFun := fun r => Quotient.mk _ ⟨r.1, IsConj.refl 1⟩
    left_inv := fun q => Quotient.inductionOn q fun z => (Quotient.sound ?_)
    right_inv := fun r => Subtype.ext ?_
    continuous_toFun := Continuous.quotient_lift
      ((continuous_norm.comp continuous_subtype_val).subtype_mk _) _
    continuous_invFun := continuous_quot_mk.comp
      ((Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _) }, fun _ => rfl⟩
  · show ‖x.1‖ = ‖y.1‖
    rw [← show g • y.1 = x.1 from hg, Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
  · exact (Complex.norm_real r.1).trans (abs_of_nonneg r.2)
  · obtain ⟨g, hg⟩ := hrot z.1
    refine ⟨g⁻¹, ?_⟩
    show g⁻¹ • z.1 = ((‖z.1‖ : ℝ) : ℂ)
    rw [inv_smul_eq_iff, hg]

/-- A conjugacy class with conjugation and the inclusion as map: its reduced space is a point at a
member of the class and empty at every other element. -/
theorem classReducedSpace_conjugacyClass {G : Type*} [Group G] [TopologicalSpace G] (c : G) :
    ∃ _ : MulAction G {x : G // IsConj c x},
      (∀ (g : G) (x : {x : G // IsConj c x}), (g • x : {x : G // IsConj c x}).1 = g * x.1 * g⁻¹) ∧
      ∀ f : G, (IsConj c f → Nonempty (Unique
        (classReducedSpace (Subtype.val : {x : G // IsConj c x} → G) f))) ∧
        (¬ IsConj c f →
          IsEmpty (classReducedSpace (Subtype.val : {x : G // IsConj c x} → G) f)) := by
  refine ⟨{
    smul := fun g x => ⟨g * x.1 * g⁻¹, x.2.trans (isConj_iff.2 ⟨g, rfl⟩)⟩
    one_smul := fun x => Subtype.ext (show 1 * x.1 * 1⁻¹ = x.1 by simp)
    mul_smul := fun g h x => Subtype.ext
      (show g * h * x.1 * (g * h)⁻¹ = g * (h * x.1 * h⁻¹) * g⁻¹ by group) },
    fun _ _ => rfl, fun f => ⟨fun hf => ⟨⟨⟨Quotient.mk _ ⟨⟨f, hf⟩, IsConj.refl f⟩⟩, fun q =>
      Quotient.inductionOn q fun x => ?_⟩⟩, fun hf => ⟨fun q => Quotient.inductionOn q fun x =>
      hf (x.1.2.trans x.2.symm)⟩⟩⟩
  obtain ⟨g, hg⟩ := isConj_iff.1 x.2
  exact Quotient.sound ⟨g, Subtype.ext hg⟩

/-- The class of `(0 1)` in `S₃`, with conjugation and the inclusion, has no two points in its
reduced space at `(0 1)`. -/
theorem classReducedSpace_perm [TopologicalSpace (Equiv.Perm (Fin 3))] :
    ∃ _ : MulAction (Equiv.Perm (Fin 3)) {x : Equiv.Perm (Fin 3) // IsConj (Equiv.swap 0 1) x},
      (∀ (g : Equiv.Perm (Fin 3)) (x : {x : Equiv.Perm (Fin 3) // IsConj (Equiv.swap 0 1) x}),
        (g • x : {x : Equiv.Perm (Fin 3) // IsConj (Equiv.swap 0 1) x}).1 = g * x.1 * g⁻¹) ∧
      Subsingleton (classReducedSpace (Subtype.val :
        {x : Equiv.Perm (Fin 3) // IsConj (Equiv.swap 0 1) x} → Equiv.Perm (Fin 3))
        (Equiv.swap 0 1)) := by
  obtain ⟨a, ha, h⟩ := classReducedSpace_conjugacyClass (Equiv.swap (0 : Fin 3) 1)
  exact ⟨a, ha, ((h _).1 (IsConj.refl _)).elim fun u => u.instSubsingleton⟩

/-- A point over each of the members `(0 1)` and `(0 2)` of one class of `S₃`, with the trivial
action: no point of the preimage of the class is left out and nothing is identified. -/
theorem classReducedSpace_perm_trivial :
    ∃ _ : MulAction (Equiv.Perm (Fin 3)) Bool, (∀ (g : Equiv.Perm (Fin 3)) (b : Bool), g • b = b) ∧
      Nontrivial (classReducedSpace
        (fun b : Bool => if b then Equiv.swap (0 : Fin 3) 1 else Equiv.swap 0 2)
        (Equiv.swap 0 1)) := by
  refine ⟨{ smul := fun _ b => b, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl },
    fun _ _ => rfl, Quotient.mk _ ⟨true, IsConj.refl _⟩,
    Quotient.mk _ ⟨false, isConj_iff.2 ⟨Equiv.swap 1 2, by decide⟩⟩, fun h => ?_⟩
  obtain ⟨_, hg⟩ := Quotient.exact h
  exact Bool.false_ne_true hg

/-- For a compact group and an equivariant map the reduced space at a class is the reduced space
at a member, by the inclusion of the level set. -/
theorem classReducedSpace_homeomorph {G M : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [TopologicalSpace M] [MulAction G M]
    [ContinuousSMul G M] {Φ : M → G} (hΦ : Continuous Φ)
    (heq : ∀ (g : G) (x : M), Φ (g • x) = g * Φ x * g⁻¹) (μ : G) :
    ∃ e : reducedSpace Φ μ ≃ₜ classReducedSpace Φ μ, ∀ z : {x : M // Φ x = μ},
      e (Quotient.mk _ z) = classProj Φ μ ⟨z.1, z.2.symm ▸ IsConj.refl μ⟩ :=
  exists_homeomorph_classPreimage hΦ heq μ

/-- The **shifting trick**: reduction at the class `C` of `μ` is reduction at `1` of the fusion
product with the opposite class `C⁻`, by the projection to `M`. -/
theorem classReducedSpace_shifting {G M : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace M] [MulAction G M] {Φ : M → G} (hΦ : Continuous Φ)
    (heq : ∀ (g : G) (x : M), Φ (g • x) = g * Φ x * g⁻¹) (μ : G) :
    ∃ _ : MulAction G {c : G // IsConj μ c},
      (∀ (g : G) (c : {c : G // IsConj μ c}), (g • c : {c : G // IsConj μ c}).1 = g * c.1 * g⁻¹) ∧
      ∃ e : classReducedSpace (fun p : M × {c : G // IsConj μ c} => Φ p.1 * p.2.1⁻¹) 1 ≃ₜ
          classReducedSpace Φ μ,
        ∀ z w, w.1 = z.1.1 → e (classProj _ 1 z) = classProj Φ μ w := by
  have h1 (p : M × {c : G // IsConj μ c}) : IsConj 1 (Φ p.1 * p.2.1⁻¹) ↔ Φ p.1 = p.2.1 := 
    isConj_one_right.trans mul_inv_eq_one
  refine ⟨{
    smul := fun g x => ⟨g * x.1 * g⁻¹, x.2.trans (isConj_iff.2 ⟨g, rfl⟩)⟩
    one_smul := fun x => Subtype.ext (show 1 * x.1 * 1⁻¹ = x.1 by simp)
    mul_smul := fun g h x => Subtype.ext
      (show g * h * x.1 * (g * h)⁻¹ = g * (h * x.1 * h⁻¹) * g⁻¹ by group) }, fun _ _ => rfl, {
    toFun := Quotient.map (fun z => ⟨z.1.1, ((h1 z.1).1 z.2).symm ▸ z.1.2.2⟩)
      fun x y ⟨g, hg⟩ => ⟨g, congrArg Prod.fst hg⟩
    invFun := Quotient.map (fun z => ⟨(z.1, ⟨Φ z.1, z.2⟩), (h1 _).2 rfl⟩)
      fun x y ⟨g, hg⟩ => ⟨g, Prod.ext hg (Subtype.ext ?_)⟩
    left_inv := fun q => Quotient.inductionOn q fun z => congrArg (Quotient.mk _)
      (Subtype.ext (Prod.ext rfl (Subtype.ext ((h1 z.1).1 z.2))))
    right_inv := fun q => Quotient.inductionOn q fun _ => rfl
    continuous_toFun := Continuous.quotient_map' (by fun_prop) _
    continuous_invFun := Continuous.quotient_map' (by fun_prop) _ }, fun z w h => ?_⟩
  · exact (heq g y.1).symm.trans (congrArg Φ hg)
  · exact congrArg (Quotient.mk _) (Subtype.ext h.symm)

/-- The reduced space depends on the class alone: two members give the same space. -/
theorem classReducedSpace_congr {G M : Type*} [Group G] [MulAction G M] [TopologicalSpace M]
    (Φ : M → G) {μ μ' : G} (h : IsConj μ μ') :
    ∃ e : classReducedSpace Φ μ ≃ₜ classReducedSpace Φ μ', ∀ z,
      e (classProj Φ μ z) = classProj Φ μ' ⟨z.1, h.symm.trans z.2⟩ := by
  refine ⟨{
    toFun := Quotient.map (fun z => ⟨z.1, h.symm.trans z.2⟩) fun _ _ hz => hz
    invFun := Quotient.map (fun z => ⟨z.1, h.trans z.2⟩) fun _ _ hz => hz
    left_inv := fun q => Quotient.inductionOn q fun _ => rfl
    right_inv := fun q => Quotient.inductionOn q fun _ => rfl
    continuous_toFun := Continuous.quotient_map' (continuous_subtype_val.subtype_mk _) _
    continuous_invFun := Continuous.quotient_map' (continuous_subtype_val.subtype_mk _) _ },
    fun _ => rfl⟩

/-- The double `G × G`, reduced by its second factor at the class of `f`, is the conjugacy class
of `f⁻¹`, by the moment map `a b` of the first factor. -/
theorem classReducedSpace_double {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (f : G) :
    ∃ A : MulAction G (G × G), (∀ g a b, A.smul g (a, b) = (a * g⁻¹, g * b)) ∧
      ∃ e : classReducedSpace (fun p : G × G => p.1⁻¹ * p.2⁻¹) f ≃ₜ {c : G // IsConj f⁻¹ c},
        ∀ z, (e (classProj _ f z)).1 = z.1.1 * z.1.2 := by
  have there : ∀ p : G × G, IsConj f (p.1⁻¹ * p.2⁻¹) → IsConj f⁻¹ (p.1 * p.2) := fun p h => by
    obtain ⟨g, hg⟩ := isConj_iff.1 h
    refine isConj_iff.2 ⟨p.1 * g, ?_⟩
    rw [show p.1 * g * f⁻¹ * (p.1 * g)⁻¹ = p.1 * (g * f * g⁻¹)⁻¹ * p.1⁻¹ by group, hg]
    group
  have back : ∀ c : {c : G // IsConj f⁻¹ c}, IsConj f ((1 : G)⁻¹ * c.1⁻¹) := fun c => by
    obtain ⟨g, hg⟩ := isConj_iff.1 c.2
    exact isConj_iff.2 ⟨g, by rw [← hg]; group⟩
  refine ⟨{
    smul := fun g p => (p.1 * g⁻¹, g * p.2)
    one_smul := fun p => Prod.ext (by show p.1 * 1⁻¹ = p.1; simp) (one_mul _)
    mul_smul := fun g h p => Prod.ext
      (by show p.1 * (g * h)⁻¹ = p.1 * h⁻¹ * g⁻¹; simp [mul_assoc]) (mul_assoc g h p.2) },
    fun _ _ _ => rfl, {
    toFun := Quotient.lift (fun z => ⟨z.1.1 * z.1.2, there z.1 z.2⟩) ?_
    invFun := fun c => Quotient.mk _ ⟨(1, c.1), back c⟩
    left_inv := fun q => Quotient.inductionOn q fun z => Quotient.sound ⟨z.1.1, ?_⟩
    right_inv := fun c => Subtype.ext (one_mul c.1)
    continuous_toFun := Continuous.quotient_lift (Continuous.subtype_mk (by fun_prop) _) _
    continuous_invFun := continuous_quotient_mk'.comp (Continuous.subtype_mk (by fun_prop) _) },
    fun _ => rfl⟩
  · rintro x y ⟨g, hg⟩
    refine Subtype.ext ?_
    show x.1.1 * x.1.2 = y.1.1 * y.1.2
    rw [← show (y.1.1 * g⁻¹, g * y.1.2) = x.1 from hg]
    group
  · exact Prod.ext (mul_inv_cancel z.1.1) rfl

section Surface

variable {G : Type*} [Group G] {k r : ℕ}

/-- The action of `G^(r+1)` on `G^(2(k+r))` with coordinates `aᵢ, bᵢ, uⱼ, vⱼ`, the space of flat
connections on a surface of genus `k` framed at a point of each of its `r + 1` boundary circles. -/
abbrev framedAction (G : Type*) [Group G] (k r : ℕ) :
    MulAction (Fin (r + 1) → G) ((Fin k → G × G) × (Fin r → G × G)) where
  smul g p := (fun i => (g 0 * (p.1 i).1 * (g 0)⁻¹, g 0 * (p.1 i).2 * (g 0)⁻¹),
    fun j => (g 0 * (p.2 j).1 * (g j.succ)⁻¹, g j.succ * (p.2 j).2 * (g j.succ)⁻¹))
  one_smul p := by
    have h : ∀ x : G, 1 * x * 1⁻¹ = x := by simp
    exact Prod.ext (funext fun i => Prod.ext (h _) (h _)) (funext fun j => Prod.ext (h _) (h _))
  mul_smul g g' p := by
    have h : ∀ a b x c d : G, a * b * x * (c * d)⁻¹ = a * (b * x * d⁻¹) * c⁻¹ := by
      simp [mul_assoc]
    exact Prod.ext (funext fun i => Prod.ext (h _ _ _ _ _) (h _ _ _ _ _))
      (funext fun j => Prod.ext (h _ _ _ _ _) (h _ _ _ _ _))

/-- The holonomies `∏ uⱼvⱼuⱼ⁻¹ ∏ ⁅aᵢ, bᵢ⁆` and `vⱼ⁻¹` round the boundary circles. -/
def framedHolonomy (p : (Fin k → G × G) × (Fin r → G × G)) : Fin (r + 1) → G :=
  Fin.cons ((List.ofFn fun j => (p.2 j).1 * (p.2 j).2 * (p.2 j).1⁻¹).prod *
    (List.ofFn fun i => ⁅(p.1 i).1, (p.1 i).2⁆).prod) fun j => (p.2 j).2⁻¹

/-- The boundary circles `∏ cⱼ ∏ ⁅aᵢ, bᵢ⁆` and `cⱼ⁻¹` in the fundamental group of the surface, the
free group on `aᵢ`, `bᵢ` and `cⱼ`. -/
def boundaryLoop (k r : ℕ) : Fin (r + 1) → FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin r) :=
  Fin.cons ((List.ofFn fun j => .of (.inr j)).prod * (List.ofFn fun i : Fin k =>
    ⁅(.of (.inl (.inl i)) : FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin r)), .of (.inl (.inr i))⁆).prod)
    fun j => (.of (.inr j))⁻¹

/-- The holonomy homomorphism of a framed flat connection: `cⱼ` is the circle `vⱼ` joined to the
first base point along `uⱼ`. -/
def framedHom (p : (Fin k → G × G) × (Fin r → G × G)) :
    FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin r) →* G :=
  FreeGroup.lift (Sum.elim (Sum.elim (fun i => (p.1 i).1) fun i => (p.1 i).2)
    fun j => (p.2 j).1 * (p.2 j).2 * (p.2 j).1⁻¹)

/-- Two framed flat connections are in one orbit exactly when their homomorphisms are
conjugate. -/
theorem orbitRel_framed_iff (p q : (Fin k → G × G) × (Fin r → G × G)) :
    letI := framedAction G k r
    MulAction.orbitRel (Fin (r + 1) → G) _ p q ↔
      HomConj.mk (framedHom p) = HomConj.mk (framedHom q) := by
  let _ := framedAction G k r
  constructor
  · rintro ⟨g, rfl⟩
    refine (Quotient.sound (?_ : IsHomConj _ G (framedHom q) (framedHom (g • q)))).symm
    refine ⟨g 0, FreeGroup.ext_hom _ _ ?_⟩
    rintro ((i | i) | j)
    · simp only [framedHom, FreeGroup.lift_apply_of, MonoidHom.comp_apply, Sum.elim_inl]
      rfl
    · simp only [framedHom, FreeGroup.lift_apply_of, MonoidHom.comp_apply, Sum.elim_inl,
        Sum.elim_inr]
      rfl
    · simp only [framedHom, FreeGroup.lift_apply_of, MonoidHom.comp_apply, Sum.elim_inr]
      show g 0 * (q.2 j).1 * (g j.succ)⁻¹ * (g j.succ * (q.2 j).2 * (g j.succ)⁻¹) *
        (g 0 * (q.2 j).1 * (g j.succ)⁻¹)⁻¹ = g 0 * ((q.2 j).1 * (q.2 j).2 * (q.2 j).1⁻¹) * (g 0)⁻¹
      group
  · intro h
    obtain ⟨γ, h⟩ := (Quotient.exact h.symm : IsHomConj _ G (framedHom q) (framedHom p))
    have ha : ∀ i, γ * (q.1 i).1 * γ⁻¹ = (p.1 i).1 := fun i => by
      simpa [framedHom] using (DFunLike.congr_fun h (.of (.inl (.inl i)))).symm
    have hb : ∀ i, γ * (q.1 i).2 * γ⁻¹ = (p.1 i).2 := fun i => by
      simpa [framedHom] using (DFunLike.congr_fun h (.of (.inl (.inr i)))).symm
    have hc : ∀ j, γ * ((q.2 j).1 * (q.2 j).2 * (q.2 j).1⁻¹) * γ⁻¹ =
        (p.2 j).1 * (p.2 j).2 * (p.2 j).1⁻¹ := fun j => by
      simpa only [framedHom, FreeGroup.lift_apply_of, MonoidHom.comp_apply, Sum.elim_inr,
        MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using
        (DFunLike.congr_fun h (.of (.inr j))).symm
    refine ⟨Fin.cons γ fun j => (p.2 j).1⁻¹ * γ * (q.2 j).1, Prod.ext
      (funext fun i => Prod.ext (ha i) (hb i)) (funext fun j => Prod.ext ?_ ?_)⟩
    · show γ * (q.2 j).1 * ((p.2 j).1⁻¹ * γ * (q.2 j).1)⁻¹ = (p.2 j).1
      group
    · show (p.2 j).1⁻¹ * γ * (q.2 j).1 * (q.2 j).2 * ((p.2 j).1⁻¹ * γ * (q.2 j).1)⁻¹ = (p.2 j).2
      rw [show (p.2 j).1⁻¹ * γ * (q.2 j).1 * (q.2 j).2 * ((p.2 j).1⁻¹ * γ * (q.2 j).1)⁻¹ =
        (p.2 j).1⁻¹ * (γ * ((q.2 j).1 * (q.2 j).2 * (q.2 j).1⁻¹) * γ⁻¹) * (p.2 j).1 by group, hc j]
      group

/-- The holonomy along a loop depends continuously on the framed connection. -/
theorem continuous_framedHom [TopologicalSpace G] [IsTopologicalGroup G]
    (γ : FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin r)) :
    Continuous fun p : (Fin k → G × G) × (Fin r → G × G) => framedHom p γ := by
  induction γ using FreeGroup.induction_on with
  | C1 => exact continuous_const.congr fun p => (map_one (framedHom p)).symm
  | of x =>
    rcases x with (i | i) | j <;> simp only [framedHom, FreeGroup.lift_apply_of, Sum.elim_inl,
      Sum.elim_inr] <;> fun_prop
  | inv_of x h => exact h.inv.congr fun p => (map_inv (framedHom p) _).symm
  | mul x y hx hy => exact (hx.mul hy).congr fun p => (map_mul (framedHom p) x y).symm

/-- The framed flat connections on a surface with boundary, reduced at the class of `(cⱼ)`, are
the moduli space of flat connections with holonomies in the classes of the `cⱼ` round the boundary
circles. -/
theorem classReducedSpace_surface [TopologicalSpace G] [IsTopologicalGroup G]
    (c : Fin (r + 1) → G) :
    letI := Goldman.homConjTopology (FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin r)) G
    ∃ A : MulAction (Fin (r + 1) → G) ((Fin k → G × G) × (Fin r → G × G)),
      (∀ g p, A.smul g p =
        (fun i => (g 0 * (p.1 i).1 * (g 0)⁻¹, g 0 * (p.1 i).2 * (g 0)⁻¹),
          fun j => (g 0 * (p.2 j).1 * (g j.succ)⁻¹, g j.succ * (p.2 j).2 * (g j.succ)⁻¹))) ∧
      ∃ e : classReducedSpace (framedHolonomy (G := G) (k := k)) c ≃ₜ
          FlatConnection.boundaryHolonomyModuli (boundaryLoop k r) fun j => ConjClasses.mk (c j),
        ∀ z, (e (classProj _ c z)).1 = HomConj.mk (framedHom z.1) := by
  let _ := Goldman.homTopology (FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin r)) G
  let _ := Goldman.homConjTopology (FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin r)) G
  refine ⟨framedAction G k r, fun _ _ => rfl, ?_⟩
  let _ := framedAction G k r
  have hmem : ∀ p : (Fin k → G × G) × (Fin r → G × G), IsConj c (framedHolonomy p) ↔
      ∀ j, ConjClasses.mk (framedHom p (boundaryLoop k r j)) = ConjClasses.mk (c j) := fun p => by
    have h : ∀ j, IsConj (framedHom p (boundaryLoop k r j)) (framedHolonomy p j) := fun j => by
      refine j.cases ?_ fun j => ?_
      · simp only [boundaryLoop, framedHolonomy, Fin.cons_zero, map_mul, map_list_prod,
          List.map_ofFn, Function.comp_def, map_commutatorElement, framedHom,
          FreeGroup.lift_apply_of, Sum.elim_inr, Sum.elim_inl]
        exact IsConj.refl _
      · exact (isConj_iff.2 ⟨(p.2 j).1, by
          simp [boundaryLoop, framedHolonomy, framedHom, mul_assoc]⟩).symm
    constructor
    · intro hc j
      obtain ⟨g, hg⟩ := isConj_iff.1 hc
      exact ConjClasses.mk_eq_mk_iff_isConj.2
        ((h j).trans (isConj_iff.2 ⟨g j, congrFun hg j⟩).symm)
    · intro hc
      choose g hg using fun j => isConj_iff.1
        ((ConjClasses.mk_eq_mk_iff_isConj.1 (hc j)).symm.trans (h j))
      exact isConj_iff.2 ⟨g, funext hg⟩
  -- the framed connection with given holonomies
  let frame (φ : FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin r) →* G) :
      (Fin k → G × G) × (Fin r → G × G) :=
    (fun i => (φ (.of (.inl (.inl i))), φ (.of (.inl (.inr i)))), fun j => (1, φ (.of (.inr j))))
  have hframe (φ) : framedHom (frame φ) = φ := FreeGroup.ext_hom _ _ (by
    rintro ((i | i) | j) <;> simp [framedHom, frame])
  have heval (γ) : Continuous fun φ : FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin r) →* G => φ γ :=
    (continuous_apply γ).comp continuous_induced_dom
  have hcframe : Continuous frame :=
    (continuous_pi fun i => (heval _).prodMk (heval _)).prodMk
      (continuous_pi fun j => continuous_const.prodMk (heval _))
  let S := FlatConnection.boundaryHolonomyModuli (boundaryLoop k r) fun j => ConjClasses.mk (c j)
  have hS (φ) (hφ : HomConj.mk φ ∈ S) : IsConj c (framedHolonomy (frame φ)) := by
    obtain ⟨ψ, hψ, h⟩ := hφ
    obtain ⟨γ, rfl⟩ : IsHomConj _ G ψ φ := Quotient.exact hψ
    refine (hmem _).2 fun j => Eq.trans ?_ (h j)
    rw [hframe]
    exact ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨γ, rfl⟩).symm
  let e : classReducedSpace (framedHolonomy (G := G) (k := k)) c ≃ S := Equiv.ofBijective
    (Quotient.lift (fun z => ⟨HomConj.mk (framedHom z.1), framedHom z.1, rfl, (hmem z.1).1 z.2⟩)
      fun x y h => Subtype.ext ((orbitRel_framed_iff x.1 y.1).1 h)) ⟨by
    intro a b
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective b
    exact fun h => Quotient.sound ((orbitRel_framed_iff x.1 y.1).2 (congrArg Subtype.val h)), by
    rintro ⟨q, φ, rfl, hφ⟩
    exact ⟨classProj _ c ⟨frame φ, (hmem _).2 (by rwa [hframe])⟩,
      Subtype.ext (congrArg HomConj.mk (hframe φ))⟩⟩
  have hq : Topology.IsQuotientMap (S.restrictPreimage HomConj.mk) :=
    (Goldman.isOpenMap_homConjMk.restrictPreimage S).isQuotientMap
      (continuous_coinduced_rng.restrictPreimage)
      ((Quotient.mk_surjective (s := homConjSetoid _ G)).restrictPreimage S)
  refine ⟨⟨e, ?_, hq.continuous_iff.2 ?_⟩, fun _ => rfl⟩
  · refine (isQuotientMap_quot_mk.continuous_iff).2 (Continuous.subtype_mk
      (continuous_coinduced_rng.comp (continuous_induced_rng.2 (continuous_pi fun γ => ?_))) _)
    exact (continuous_framedHom γ).comp continuous_subtype_val
  · have h (φ : HomConj.mk ⁻¹' S) : e.symm (S.restrictPreimage HomConj.mk φ) =
        classProj _ c ⟨frame φ.1, hS φ.1 φ.2⟩ :=
      e.symm_apply_eq.2 (Subtype.ext (congrArg HomConj.mk (hframe φ.1)).symm)
    exact (continuous_quot_mk.comp ((hcframe.comp continuous_subtype_val).subtype_mk _)).congr
      fun φ => (h φ).symm

end Surface

/-- Between a generating field and a vector that `Φ` carries into the conjugacy class the form of a
quasi-Hamiltonian space has the value of the class form. -/
theorem apply_generatingVectorField_class {E H G : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]
    [MulAction G M] {m : OrthogonalStructure I G}
    {σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ} {Φ : M → G}
    (h : IsQuasiHamiltonian J m σ Φ) (x : M)
    (ξ η : GroupLieAlgebra I G) (w : TangentSpace J x)
    (hw : mfderiv J I Φ x w = mfderiv I I (fun k : G => k * Φ x * k⁻¹) 1 η) :
    σ x ![generatingVectorField I J ξ x, w] =
      1 / 2 * (m.form (adjointRep I (Φ x) ξ) η - m.form (adjointRep I (Φ x) η) ξ) := by
  have := h.contMDiffSMul
  have hΦ : MDifferentiableAt J I Φ x :=
    (h.contMDiff_momentMap x).mdifferentiableAt (by simp)
  have hc := mfderiv_comp_apply_of_eq (I'' := I) (g := Φ) (f := fun k : G => k • x) 1 hΦ
    (mdifferentiableAt_orbitMap x 1) (one_smul G x) η
  have he : (Φ ∘ fun k : G => k • x) = fun k : G => k * Φ x * k⁻¹ :=
    funext fun k => h.momentMap_smul k x
  rw [he] at hc
  have hwη : mfderiv J I Φ x w = mfderiv J I Φ x (generatingVectorField I J η x) := hw.trans hc
  have hθ := leftMaurerCartan_mfderiv_generatingVectorField hΦ (fun g => h.momentMap_smul g x) η
  rw [h.apply_generatingVectorField ξ x w]
  have hp : ∀ u : TangentSpace J x,
      (show E from Manifold.pullback J I Φ (leftMaurerCartan I + rightMaurerCartan I) x ![u]) =
        leftMaurerCartan I (Φ x) ![mfderiv J I Φ x u] +
          rightMaurerCartan I (Φ x) ![mfderiv J I Φ x u] := fun u => by
    have hu : (fun i => mfderiv J I Φ x (![u] i)) = ![mfderiv J I Φ x u] := by
      funext i
      fin_cases i
      rfl
    show Manifold.pullback J I Φ (leftMaurerCartan I + rightMaurerCartan I) x ![u] = _
    rw [Manifold.pullback_apply, hu]
    rfl
  rw [hp w, hwη, rightMaurerCartan_eq_adjointRep]
  have hA : adjointRep I (Φ x) (adjointRep I (Φ x)⁻¹ η) = η := by
    rw [← adjointRep_mul, mul_inv_cancel, adjointRep_one]
  have hθ' : (leftMaurerCartan I (Φ x) ![mfderiv J I Φ x (generatingVectorField I J η x)] :
      GroupLieAlgebra I G) = adjointRep I (Φ x)⁻¹ η - η := hθ
  rw [hθ']
  show 1 / 2 * m.form ((adjointRep I (Φ x)⁻¹ η - η) +
    adjointRep I (Φ x) (adjointRep I (Φ x)⁻¹ η - η) : GroupLieAlgebra I G) ξ = _
  have hinv : m.form (adjointRep I (Φ x)⁻¹ η) ξ = m.form (adjointRep I (Φ x) ξ) η := by
    rw [← m.adjoint_invariant (Φ x) (adjointRep I (Φ x)⁻¹ η) ξ, hA]
    exact m.isSymm.eq _ _
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, hA, hinv]
  ring

/-- The remark on the shifting trick, over the projection to the reduced space.  The projection is
constant on orbits.  Take two vectors, each the sum of one killed by the derivative of `Φ` and one
generated by the group.  For the form `τ` of the class the value of `σ - Φ^*τ` on the two sums is
that of `σ` on the first summands: the shifted form does not see the generated vectors. -/
theorem classReducedSpace_shifted {E H G : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]
    [MulAction G M] {m : OrthogonalStructure I G}
    {σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ} {Φ : M → G}
    (h : IsQuasiHamiltonian J m σ Φ) (μ : G)
    (z : {x : M // IsConj μ (Φ x)}) :
    (∀ g : G, ∃ z', z'.1 = g • z.1 ∧ classProj Φ μ z' = classProj Φ μ z) ∧
    ∀ (ξ η : GroupLieAlgebra I G) (v w : TangentSpace J z.1),
      mfderiv J I Φ z.1 v = 0 → mfderiv J I Φ z.1 w = 0 →
      σ z.1 ![v + generatingVectorField I J ξ z.1, w + generatingVectorField I J η z.1] -
        1 / 2 * (m.form (adjointRep I (Φ z.1) ξ) η - m.form (adjointRep I (Φ z.1) η) ξ) =
          σ z.1 ![v, w] := by
  refine ⟨fun g => ⟨⟨g • z.1, z.2.trans ?_⟩, rfl, Quotient.sound ⟨g, rfl⟩⟩, fun ξ η => ?_⟩
  · rw [h.momentMap_smul g z.1]
    exact isConj_iff.2 ⟨g, rfl⟩
  generalize z.1 = x
  intro v w hv hw
  have := h.contMDiffSMul
  have hΦ : MDifferentiableAt J I Φ x :=
    (h.contMDiff_momentMap x).mdifferentiableAt (by simp)
  have hc := mfderiv_comp_apply_of_eq (I'' := I) (g := Φ) (f := fun k : G => k • x) 1 hΦ
    (mdifferentiableAt_orbitMap x 1) (one_smul G x) η
  rw [show (Φ ∘ fun k : G => k • x) = fun k : G => k * Φ x * k⁻¹ from
    funext fun k => h.momentMap_smul k x] at hc
  have h1 : (σ x).toBilin (generatingVectorField I J ξ x) (w + generatingVectorField I J η x) =
      1 / 2 * (m.form (adjointRep I (Φ x) ξ) η - m.form (adjointRep I (Φ x) η) ξ) :=
    apply_generatingVectorField_class h x ξ η _
      ((map_add _ _ _).trans ((congrArg (· + _) hw).trans ((zero_add _).trans hc.symm)))
  have h2 : (σ x).toBilin v (generatingVectorField I J η x) = 0 := by
    rw [← (σ x).isAlt_toBilin.neg, ContinuousAlternatingMap.toBilin_apply,
      apply_generatingVectorField_class h x η 0 v (hv.trans (map_zero _).symm)]
    simp
  rw [← h1, ← ContinuousAlternatingMap.toBilin_apply, ← ContinuousAlternatingMap.toBilin_apply,
    (σ x).toBilin.map_add, LinearMap.add_apply, add_sub_cancel_right, map_add, h2, add_zero]

end

end LieGroup.ConstructionsSanity
