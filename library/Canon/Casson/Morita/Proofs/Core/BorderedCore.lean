/-
The core of the bordered surface from the word model.
-/
import Canon.Casson.Morita.Proofs.Core.Bridge
import Canon.Casson.Morita.Proofs.Core.ClosedSignature
import Canon.Casson.Morita.Proofs.Core.Existence
import Canon.Casson.Morita.Proofs.Core.Homomorphisms
import Canon.Lemmas.Surface.HomologyActionForm
import Canon.Surface.CoreCocycle

/-!
# The core on a bordered surface

Let a boundary word frame identify the mapping classes with the stabiliser of the surface word.
The negative of the crossed homomorphism of the word model extends the contraction of Johnson's
homomorphism, every extension differs from it by half a principal one, as an element acts as `-1`
on the classes, and Meyer's signature in a symplectic basis is that of the word model up to the
sign of the form in the frame.  So every extension has a unique core function; on the mapping
classes that act trivially on the classes and are killed by the crossed homomorphism it is the
signed function of the word model.

## Main results

* `FiniteTypeFoundations.MoritaCore.IsCoreFun.unique`
* `FiniteTypeFoundations.MoritaCore.crossed_eq_zero_of_mem_ker`
* `FiniteTypeFoundations.MoritaCore.bordered_core`
-/

open CategoryTheory AlgebraicTopology Matrix Function
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

open Surface.Johnson (wordStabilizer genA genB)
open JohnsonKernel (alpha beta alpha_beta_gen)

variable {g : ℕ}

/-- Two functions of the core are equal in genus at least two. -/
theorem IsCoreFun.unique (hg : 2 ≤ g) {r : ℚ} {d d' : wordStabilizer g → ℚ} (hd : IsCoreFun r d)
    (hd' : IsCoreFun r d') : d' = d :=
  sub_eq_zero.1 (eq_zero_of_map_mul hg fun a b => by
    simp only [Pi.sub_apply]
    linarith [hd a b, hd' a b])

/-- The action of a square of a quarter turn of a handle. -/
theorem classMatrix_turn_sq (i : Fin g) (v : Vec g) (a : Fin g ⊕ Fin g) :
    (classMatrix (((beta i * (alpha i)⁻¹ * beta i) ^ 2 : wordStabilizer g) : Aut g) *ᵥ v) a =
      if a = .inl i ∨ a = .inr i then -v a else v a := by
  have hα : ∀ x, cl ((alpha i : Aut g).symm x) =
      cl x - cl x (.inr i) • Pi.single (.inl i) 1 := by
    intro x
    refine (eq_sum_of_additive (fun y => cl ((alpha i : Aut g).symm y)) (fun y z => by simp)
      x).trans ((Finset.sum_congr rfl fun c _ => congrArg _ ?_).trans (eq_sum_of_additive
        (fun y => cl y - cl y (.inr i) • Pi.single (M := fun _ => ℤ) (.inl i) 1)
          (fun y z => by simp [add_smul]; abel) x).symm)
    rw [(alpha_beta_inv_gen_of i c).1]
    by_cases hc : c = .inr i
    · simp [hc, genA, genB, sub_eq_add_neg]
    · simp [hc]
  have hβ : ∀ x, cl ((beta i : Aut g) x) = cl x + cl x (.inl i) • Pi.single (.inr i) 1 := by
    intro x
    refine (eq_sum_of_additive (fun y => cl ((beta i : Aut g) y)) (fun y z => by simp)
      x).trans ((Finset.sum_congr rfl fun c _ => congrArg _ ?_).trans (eq_sum_of_additive
        (fun y => cl y + cl y (.inl i) • Pi.single (M := fun _ => ℤ) (.inr i) 1)
          (fun y z => by simp [add_smul]; abel) x).symm)
    rcases c with c | c <;> by_cases hc : c = i
    · subst hc; rw [← genA, (alpha_beta_gen c c).2.2.1, if_pos rfl]; simp [genA, genB]
    · rw [← genA, (alpha_beta_gen i c).2.2.1, if_neg hc]; simp [genA, Ne.symm hc]
    · subst hc; rw [← genB, (alpha_beta_gen c c).2.2.2]; simp [genB]
    · rw [← genB, (alpha_beta_gen i c).2.2.2]; simp [genB]
  suffices h : ∀ x, (cl (((beta i * (alpha i)⁻¹ * beta i) ^ 2 : wordStabilizer g).1 x)) a =
      if a = .inl i ∨ a = .inr i then -cl x a else cl x a by
    have hsum : v = ∑ c, v c • cl (FreeGroup.of c) := by
      simpa [cl_of] using pi_eq_sum_univ' v
    conv_lhs => rw [hsum]
    conv_rhs => rw [hsum]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply,
      ← cl_apply, h]
    split_ifs <;> simp
  intro x
  simp only [pow_two, Subgroup.coe_mul, InvMemClass.coe_inv, MulAut.mul_apply, MulAut.inv_apply,
    hα, hβ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rcases a with a | a <;> by_cases ha : a = i <;> simp [ha]

/-- An element of the stabiliser acts as `-1` on the classes. -/
theorem exists_classMatrix_eq_neg_one : ∃ ι : wordStabilizer g, classMatrix (ι : Aut g) = -1 := by
  classical
  suffices h : ∀ s : Finset (Fin g), ∃ ι : wordStabilizer g, ∀ v a,
      (classMatrix (ι : Aut g) *ᵥ v) a = if a.elim id id ∈ s then -v a else v a by
    obtain ⟨ι, hι⟩ := h Finset.univ
    exact ⟨ι, Matrix.ext_of_mulVec_single fun c => funext fun a => by
      simp [hι, Matrix.one_apply, Pi.single_apply]⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun v a => by simp⟩
  | insert i s hi ih =>
    obtain ⟨ι, hι⟩ := ih
    refine ⟨(beta i * (alpha i)⁻¹ * beta i) ^ 2 * ι, fun v a => ?_⟩
    rw [Subgroup.coe_mul, classMatrix_mul, ← Matrix.mulVec_mulVec, classMatrix_turn_sq, hι]
    rcases a with a | a <;> by_cases ha : a = i <;> simp [ha, hi] <;> congr

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {x₀ : S}
  (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
  (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g)) (γ : Path x₀ x₀)
  (hγ : ∀ t, γ t ∈ (𝓡∂ 2).boundary S)
  (hE : E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = Surface.surfaceRelator g)
  [PathConnectedSpace S]
  {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))} {k₀ : ℤ} (hk₀ : k₀ * k₀ = 1)
  (hQv : ∀ u v, Q (frameVec E u) (frameVec E v) = k₀ * omega u v)

omit [PathConnectedSpace S] in
/-- The Torelli group is the kernel of the action of homeomorphisms on homology. -/
private theorem mem_torelliGroup_iff_homologyAction (φ : Surface.Mod o (∅ : Set S)) :
    φ ∈ Surface.torelliGroup o ↔
      Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ) = 1 := by
  have h : Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ) =
      (Surface.torelliGroup.action o φ).hom.hom := by
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    rfl
  rw [h]
  exact ⟨fun e => by rw [show Surface.torelliGroup.action o φ = 1 from e]; rfl,
    fun e => MonoidHom.mem_ker.2 (Iso.ext (ModuleCat.hom_ext e))⟩

include hk₀ hQv in
/-- The Torelli group consists of the classes whose matrix in the frame is the identity. -/
theorem mem_torelliGroup_iff_classMatrix (φ : Surface.Mod o (∅ : Set S)) :
    φ ∈ Surface.torelliGroup o ↔
      classMatrix (frameHom o hx₀ E γ hγ hE φ : Aut g) = 1 := by
  rw [mem_torelliGroup_iff_homologyAction]
  constructor
  · intro h
    refine Matrix.ext_of_mulVec_single fun a => frameVec_injective E hk₀ hQv ?_
    rw [Matrix.one_mulVec, ← homologyAction_frameVec, h]
    rfl
  · intro h
    refine LinearMap.ext fun c => ?_
    obtain ⟨v, rfl⟩ := frameVec_surjective E c
    rw [homologyAction_frameVec hx₀ E γ hγ hE, h, Matrix.one_mulVec]
    rfl

include hk₀ hQv in
/-- The kernel of Johnson's homomorphism is killed by the crossed homomorphism. -/
theorem crossed_eq_zero_of_mem_ker
    {τ : Surface.torelliGroup o →* Multiplicative (⋀[ℤ]^3
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))}
    (hτ : Surface.IsJohnsonHomomorphism o x₀ hx₀ τ)
    (huniq : ∀ Q', Manifold.IsHomologyIntersectionForm o (k := 1) Q' → Q' = Q)
    {φ : Surface.Mod o (∅ : Set S)} (hφ : φ ∈ τ.ker.map (Surface.torelliGroup o).subtype) :
    classMatrix (frameHom o hx₀ E γ hγ hE φ : Aut g) = 1 ∧
      crossed (frameHom o hx₀ E γ hγ hE φ : Aut g) = 0 := by
  obtain ⟨ψ, hψ, rfl⟩ := hφ
  refine ⟨(mem_torelliGroup_iff_classMatrix hx₀ E γ hγ hE hk₀ hQv _).1 ψ.2,
    frameVec_injective E hk₀ hQv ?_⟩
  have h := tripleContraction_eq_neg_crossed hx₀ E γ hγ hE hk₀ hQv hτ huniq ψ
  rw [MonoidHom.mem_ker.1 hψ, toAdd_one, map_zero] at h
  rw [map_zero]
  exact neg_eq_zero.1 h.symm

include hk₀ hQv in
/-- Meyer's signature in a symplectic basis is the signature of the word model, up to the sign of
the form in the frame. -/
theorem meyerSignature_frameHom
    (huniq : ∀ Q', Manifold.IsHomologyIntersectionForm o (k := 1) Q' → Q' = Q)
    {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))} (hb : Surface.IsSymplecticBasis o b)
    (φ ψ : Surface.Mod o (∅ : Set S)) :
    Surface.HomeoMod.homologySignature o b
        (Surface.Mod.toHomeoMod o ∅ φ, Surface.Mod.toHomeoMod o ∅ ψ) =
      k₀ * sigma (frameHom o hx₀ E γ hγ hE φ) (frameHom o hx₀ E γ hγ hE ψ) := by
  classical
  have hsymp := fun φ => Surface.HomeoMod.toMatrix_homologyAction_mem_symplecticGroup hb (P := (∅ : Set S)) φ
  obtain ⟨Q', hQ', hbJ⟩ := hb
  rw [huniq Q' hQ'] at hbJ
  let L : Vec g →ₗ[ℤ] Vec g := b.equivFun.toLinearMap.comp (frameVec E)
  let P : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := LinearMap.toMatrix' L
  have hP : ∀ v, P *ᵥ v = b.equivFun (frameVec E v) := fun v =>
    (LinearMap.toMatrix'_mulVec L v)
  obtain ⟨P', hP'⟩ : ∃ P', P * P' = 1 :=
    Matrix.mulVec_surjective_iff_exists_right_inverse.1 fun v => by
      obtain ⟨u, hu⟩ := frameVec_surjective E (b.equivFun.symm v)
      exact ⟨u, by rw [hP, hu, LinearEquiv.apply_symm_apply]⟩
  let N : Surface.HomeoMod o (∅ : Set S) → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := fun f =>
    LinearMap.toMatrix b b (Surface.HomeoMod.homologyAction o f)
  have hN : ∀ χ, N (Surface.Mod.toHomeoMod o ∅ χ) * P =
      P * classMatrix (frameHom o hx₀ E γ hγ hE χ : Aut g) := fun χ => by
    refine Matrix.ext_of_mulVec_single fun a => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP, hP, ← homologyAction_frameVec]
    exact LinearMap.toMatrix_mulVec_repr b b _ _
  have hform : Pᵀ * (-Matrix.J (Fin g) ℤ) * P = k₀ • omegaMatrix g := by
    have hM : LinearMap.BilinForm.toMatrix b Q = -Matrix.J (Fin g) ℤ := by
      ext i j
      simp [LinearMap.BilinForm.toMatrix_apply, hbJ]
    have hbil : ∀ u v, Q u v =
        b.equivFun u ⬝ᵥ (-Matrix.J (Fin g) ℤ) *ᵥ b.equivFun v := fun u v => by
      rw [← hM, LinearMap.BilinForm.dotProduct_toMatrix_mulVec, LinearEquiv.symm_apply_apply,
        LinearEquiv.symm_apply_apply]
    ext p q
    have h := hQv (Pi.single p 1) (Pi.single q 1)
    rw [hbil, ← hP, ← hP, omega_eq_dotProduct, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_mulVec] at h
    simpa [← Matrix.mul_assoc] using h
  obtain ⟨u, hu⟩ : IsUnit (P.map (Int.castRingHom ℝ)) :=
    (IsUnit.of_mul_eq_one _ hP').map (Int.castRingHom ℝ).mapMatrix
  have hc : k₀ = 1 ∨ k₀ = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hk₀ with h | h
    exacts [Or.inl h, Or.inr h]
  rw [Surface.meyerSignature_eq_meyerFormSig hsymp]
  refine meyerFormSig_transport (Matrix.linearEquivHom _ u) hc (fun v w => ?_)
    (fun v => ?_) fun v => ?_
  · have hJ : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℝ) = Matrix.J (Fin g) ℝ := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply]
    simp only [Matrix.linearEquivHom_apply, hu, Matrix.meyerSymplecticForm,
      Matrix.toBilin'_apply', dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.vecMul_mulVec]
    rw [← hJ, ← Matrix.transpose_map, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.map_mul,
      ← Matrix.map_mul, ← Matrix.mul_assoc,
      show Pᵀ * Matrix.J (Fin g) ℤ * P = k₀ • Matrix.J (Fin g) ℤ from neg_injective (by
        rw [← Matrix.neg_mul, ← Matrix.mul_neg, hform, omegaMatrix, smul_neg]),
      Matrix.map_smul' _ k₀ _ (map_mul (Int.castRingHom ℝ)), ← smul_neg, Matrix.vecMul_smul,
      smul_dotProduct]
    simp
  all_goals
    show ((N _).map (Int.castRingHom ℝ)) *ᵥ ((u : Matrix _ _ ℝ) *ᵥ v) =
      (u : Matrix _ _ ℝ) *ᵥ ((classMatrix _).map (Int.castRingHom ℝ) *ᵥ v)
    rw [hu, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, hN]
    rfl

include hk₀ hQv in
/-- **The core of a bordered surface.**  In a frame that identifies the mapping classes with the
stabiliser of the surface word, the contraction of Johnson's homomorphism extends to a crossed
homomorphism, and each extension has a cocycle and a unique core function, which is the signed
function of the word model where the action and the crossed homomorphism of the model vanish. -/
theorem bordered_core (hg : 2 ≤ g)
    (hbij : Bijective (frameHom o hx₀ E γ hγ hE))
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q)
    (huniq : ∀ Q', Manifold.IsHomologyIntersectionForm o (k := 1) Q' → Q' = Q)
    {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))} (hb : Surface.IsSymplecticBasis o b)
    {τ : Surface.torelliGroup o →* Multiplicative (⋀[ℤ]^3
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))}
    (hτ : Surface.IsJohnsonHomomorphism o x₀ hx₀ τ) :
    (∃ k : groupCohomology.cocycles₁
        (Rep.of ((Surface.HomeoMod.homologyAction o).comp (Surface.Mod.toHomeoMod o ∅))),
      ∀ φ : Surface.torelliGroup o, k (φ : Surface.Mod o (∅ : Set S)) =
        exteriorPower.tripleContraction Q (Multiplicative.toAdd (τ φ))) ∧
    ∀ k : groupCohomology.cocycles₁
        (Rep.of ((Surface.HomeoMod.homologyAction o).comp (Surface.Mod.toHomeoMod o ∅))),
      (∀ φ : Surface.torelliGroup o, k (φ : Surface.Mod o (∅ : Set S)) =
        exteriorPower.tripleContraction Q (Multiplicative.toAdd (τ φ))) →
      (fun p : Surface.Mod o (∅ : Set S) × Surface.Mod o (∅ : Set S) => Q (k p.1⁻¹) (k p.2)) ∈
        groupCohomology.cocycles₂ (Rep.trivial ℤ (Surface.Mod o (∅ : Set S)) ℤ) ∧
      ∃ d : Surface.Mod o (∅ : Set S) → ℚ,
        (∀ φ ψ, d φ + d ψ - d (φ * ψ) = Surface.coreCocycle o hQ hb k (φ, ψ)) ∧
        (∀ d' : Surface.Mod o (∅ : Set S) → ℚ,
          (∀ φ ψ, d' φ + d' ψ - d' (φ * ψ) = Surface.coreCocycle o hQ hb k (φ, ψ)) → d' = d) ∧
        ∀ dA : wordStabilizer g → ℚ, IsCoreFun 3 dA → ∀ φ,
          classMatrix (frameHom o hx₀ E γ hγ hE φ : Aut g) = 1 →
          crossed (frameHom o hx₀ E γ hγ hE φ : Aut g) = 0 →
          d φ = k₀ * dA (frameHom o hx₀ E γ hγ hE φ) := by
  classical
  set α := frameHom o hx₀ E γ hγ hE with hα
  have hact : ∀ φ v, Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ)
      (frameVec E v) = frameVec E (classMatrix (α φ : Aut g) *ᵥ v) :=
    homologyAction_frameVec hx₀ E γ hγ hE
  have hC := tripleContraction_eq_neg_crossed hx₀ E γ hγ hE hk₀ hQv hτ huniq
  refine ⟨⟨⟨fun φ => -frameVec E (crossed (α φ : Aut g)), ?_⟩, fun φ => (hC φ).symm⟩,
    fun k hk => ?_⟩
  · rw [groupCohomology.mem_cocycles₁_iff]
    intro φ ψ
    show -_ = (Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ)) (-_) + -_
    rw [map_mul, crossed_mul, map_add, map_neg, hact]
    abel
  -- the difference from the standard extension
  have hk' := (groupCohomology.mem_cocycles₁_iff (k : _ → _)).1 k.2
  let δ : Surface.Mod o (∅ : Set S) → (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)) :=
    fun φ => k φ + frameVec E (crossed (α φ : Aut g))
  have hδ : ∀ φ ψ, δ (φ * ψ) = δ φ +
      Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ) (δ ψ) := fun φ ψ => by
    simp only [δ, map_mul, crossed_mul, map_add, hact]
    rw [hk' φ ψ]
    show Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ) (k ψ) + k φ + _ = _
    abel
  have hδ0 : ∀ φ ∈ Surface.torelliGroup o, δ φ = 0 := fun φ hφ => by
    simp only [δ, hk ⟨φ, hφ⟩, hC]
    exact neg_add_cancel _
  obtain ⟨ι₀, hι₀⟩ := exists_classMatrix_eq_neg_one (g := g)
  obtain ⟨ι, hι⟩ := hbij.2 ι₀
  obtain ⟨u, hu⟩ := frameVec_surjective E (δ ι)
  -- twice an extension in the frame
  let c : wordStabilizer g → Vec g := fun z => (2 : ℤ) • crossed (z : Aut g)
  let c' : wordStabilizer g → Vec g := fun z => c z + (classMatrix (z : Aut g) *ᵥ u - u)
  have htwice : ∀ φ, (2 : ℤ) • k φ = -frameVec E (c' (α φ)) := fun φ => by
    have ht : φ * ι * φ⁻¹ * ι⁻¹ ∈ Surface.torelliGroup o := by
      rw [mem_torelliGroup_iff_classMatrix hx₀ E γ hγ hE hk₀ hQv, ← hα]
      simp only [map_mul, map_inv, Subgroup.coe_mul, classMatrix_mul, hι, hι₀]
      have h1 := classMatrix_mul (α φ : Aut g) (α φ : Aut g)⁻¹
      have h2 := classMatrix_mul (ι₀ : Aut g) (ι₀ : Aut g)⁻¹
      rw [mul_inv_cancel, classMatrix_one] at h1 h2
      rw [hι₀] at h2
      simp only [InvMemClass.coe_inv]
      rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, ← h1]
      simpa using h2.symm
    have e1 : δ (φ * ι) = δ (ι * φ) := by
      rw [show φ * ι = φ * ι * φ⁻¹ * ι⁻¹ * (ι * φ) by group, hδ, hδ0 _ ht, zero_add,
        (mem_torelliGroup_iff_homologyAction _).1 ht]
      rfl
    rw [hδ, hδ, ← hu, hact] at e1
    obtain ⟨w, hw⟩ := frameVec_surjective E (δ φ)
    rw [← hw, hact, hι, hι₀, Matrix.neg_mulVec, Matrix.one_mulVec, map_neg] at e1
    have ek : k φ = frameVec E w - frameVec E (crossed (α φ : Aut g)) := by
      rw [hw]
      simp [δ]
    refine (two_zsmul _).trans ?_
    rw [ek]
    simp only [c', c, map_add, map_sub, two_zsmul]
    linear_combination (norm := abel) e1
  -- four times the pairing
  let ρ : wordStabilizer g →* Module.End ℤ (Vec g) :=
    { toFun := fun z => Matrix.toLin' (classMatrix (z : Aut g))
      map_one' := by simp [Matrix.toLin'_one, Module.End.one_eq_id]
      map_mul' := fun y z => by simp [Matrix.toLin'_mul, classMatrix_mul, Module.End.mul_eq_comp] }
  let s : wordStabilizer g → ℤ := fun z => omega (c z) (classMatrix (z : Aut g) *ᵥ u - u) +
    omega (c z) u - omega u (c z) - omega u (classMatrix (z : Aut g) *ᵥ u)
  have hs : ∀ y z, omega (c' y⁻¹) (c' z) = 4 * pairCocycle y z + (s y + s z - s (y * z)) := by
    intro y z
    have h := shifted_pairing_eq ρ omega (fun x v w => omega_mulVec x v w) omega_self c
      (fun x w => by
        show (2 : ℤ) • _ = (2 : ℤ) • _ + classMatrix (x : Aut g) *ᵥ ((2 : ℤ) • _)
        rw [crossed_mul, smul_add, Matrix.mulVec_smul]) u y z
    simp only [ρ, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.toLin'_apply] at h
    rw [show omega (c' y⁻¹) (c' z) = _ from h]
    simp only [c, s, pairCocycle, InvMemClass.coe_inv, map_smul, LinearMap.smul_apply, smul_eq_mul,
      map_sub, sub_add_cancel]
    ring
  have hpair : ∀ φ ψ, 4 * Q (k φ⁻¹) (k ψ) = k₀ * (4 * pairCocycle (α φ) (α ψ) +
      (s (α φ) + s (α ψ) - s (α φ * α ψ))) := fun φ ψ => by
    have h1 : Q ((2 : ℤ) • k φ⁻¹) ((2 : ℤ) • k ψ) = k₀ * omega (c' (α φ)⁻¹) (c' (α ψ)) := by
      rw [htwice, htwice, map_neg, map_neg, LinearMap.neg_apply, neg_neg, hQv, map_inv]
    rw [← hs, ← h1]
    simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul]
    ring
  refine ⟨?_, ?_⟩
  · rw [groupCohomology.mem_cocycles₂_iff]
    intro φ ψ χ
    simp only [Representation.trivial_apply]
    have h1 := pairCocycle_cocycle (α φ) (α ψ) (α χ)
    have e1 := hpair (φ * ψ) χ
    have e2 := hpair φ ψ
    have e3 := hpair ψ χ
    have e4 := hpair φ (ψ * χ)
    simp only [map_mul, mul_assoc] at e1 e4 h1
    refine mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num) ?_
    linear_combination e1 + e2 - e3 - e4 - 4 * k₀ * h1
  obtain ⟨dA, hdA⟩ := exists_isCoreFun g
  refine ⟨fun φ => k₀ * (dA (α φ) + s (α φ) / 4), fun φ ψ => ?_, fun d' hd' => ?_,
    fun dA' hdA' φ h1 h2 => ?_⟩
  · have h := hdA (α φ) (α ψ)
    have e := congrArg (fun n : ℤ => (n : ℚ)) (hpair φ ψ)
    simp only [Surface.coreCocycle, meyerSignature_frameHom hx₀ E γ hγ hE hk₀ hQv huniq hb, ← hα,
      map_mul]
    push_cast at e h ⊢
    linear_combination (k₀ : ℚ) * h - e / 4
  · let e := MulEquiv.ofBijective α hbij
    have hzero := eq_zero_of_map_mul hg
      (f := fun z => d' (e.symm z) - k₀ * (dA z + s z / 4)) fun y z => by
        obtain ⟨φ, rfl⟩ := hbij.2 y
        obtain ⟨ψ, rfl⟩ := hbij.2 z
        have h := hdA (α φ) (α ψ)
        have h' := hd' φ ψ
        have e' := congrArg (fun n : ℤ => (n : ℚ)) (hpair φ ψ)
        rw [Surface.coreCocycle, meyerSignature_frameHom hx₀ E γ hγ hE hk₀ hQv huniq hb,
          ← hα] at h'
        simp only [← map_mul, show ∀ χ, e.symm (α χ) = χ from e.symm_apply_apply]
        rw [← map_mul] at h
        simp only [map_mul] at e' h ⊢
        push_cast at e' h' ⊢
        linear_combination (k₀ : ℚ) * h - e' / 4 - h'
    funext φ
    have h := congrFun hzero (α φ)
    simp only [show e.symm (α φ) = φ from e.symm_apply_apply φ, Pi.zero_apply, sub_eq_zero] at h
    exact h
  · have h0 : s (α φ) = 0 := by
      simp [s, c, h1, h2]
    simp [h0, IsCoreFun.unique hg hdA hdA']

end FiniteTypeFoundations.MoritaCore
