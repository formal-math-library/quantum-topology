import Canon.Casson.Morita.Proofs.Core.BorderedHalf
import Canon.Casson.Morita.Proofs.Core.ClosedCore
import Canon.Casson.Morita.Proofs.Core.Integrality
import Canon.FiniteTypeFoundations.MoritaCore.Proofs.Decomposition.SecondJohnson
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.TensorWedge

/-!
# The rational core on a bordered surface

The contraction of a crossed homomorphism that extends Johnson's homomorphism rationally differs
from the negative of the crossed homomorphism of the word model by a principal one, so its cocycle
is, up to the sign of the form in the frame, that of the word model plus a coboundary.  So for each
extension one function has the coboundary `c + 3 τ_g`; on the Johnson kernel it is the signed
function of the word model: additive and integral there, independent of the extension and known
on the separating twists.  Its restriction is the one core.

## Main results

* `FiniteTypeFoundations.MoritaCore.exists_contraction_eq_crossed_add`: the contraction;
* `FiniteTypeFoundations.MoritaCore.rational_core`: the core in a frame;
* `FiniteTypeFoundations.MoritaCore.core_eq_of_mem_johnsonFiltration`: on the Johnson kernel;
* `FiniteTypeFoundations.MoritaCore.core_eq_of_conj_handleTwist`: at a separating twist;
* `FiniteTypeFoundations.rationalCore_clauses`: the clauses of Morita's decomposition on the core;
* `FiniteTypeFoundations.existsUnique_isMoritaCore`: each extension has one Morita function.
-/

open CategoryTheory AlgebraicTopology Matrix Function
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

open Surface.Johnson (wordStabilizer)

section BaseChange

variable {M : Type*} [AddCommGroup M] [Module ℤ M] {Q : LinearMap.BilinForm ℤ M}

/-- The rational extension of an alternating form is alternating. -/
theorem baseChange_self (hQ : ∀ u, Q u u = 0) (x : ℚ ⊗[ℤ] M) : Q.baseChange ℚ x x = 0 := by
  have hs : ∀ u v, Q v u = -Q u v := fun u v => by
    have h := hQ (u + v)
    simp only [map_add, LinearMap.add_apply, hQ] at h
    linarith
  have h : ∀ x y : ℚ ⊗[ℤ] M, Q.baseChange ℚ y x = -Q.baseChange ℚ x y := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => intro y; simp [ha y, hb y]; ring
    | tmul a u =>
      intro y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add c d hc hd => simp [hc, hd]; ring
      | tmul c v => simp [hs u v, mul_comm a c]
  linarith [h x x]

/-- The rational extension of a map which preserves a form preserves its rational extension. -/
theorem baseChange_preserves {f : M →ₗ[ℤ] M} (hf : ∀ u v, Q (f u) (f v) = Q u v)
    (x y : ℚ ⊗[ℤ] M) :
    Q.baseChange ℚ (f.baseChange ℚ x) (f.baseChange ℚ y) = Q.baseChange ℚ x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul a u =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp only [map_add, hc, hd]
    | tmul c v => simp [hf]

end BaseChange

variable {g : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {x₀ : S}
  (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
  (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g)) (γ : Path x₀ x₀)
  (hγ : ∀ t, γ t ∈ (𝓡∂ 2).boundary S)
  (hE : E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = Surface.surfaceRelator g)
  [PathConnectedSpace S]
  {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))} {k₀ : ℤ} (hk₀ : k₀ * k₀ = 1)
  (hQv : ∀ u v, Q (frameVec E u) (frameVec E v) = k₀ * omega u v)

include hx₀ hγ hE hQv in
/-- The action on homology preserves the form. -/
theorem homologyAction_preserves (φ : Surface.Mod o (∅ : Set S))
    (u v : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))) :
    Q (Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ) u)
        (Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ) v) = Q u v := by
  obtain ⟨u, rfl⟩ := frameVec_surjective E u
  obtain ⟨v, rfl⟩ := frameVec_surjective E v
  rw [homologyAction_frameVec hx₀ E γ hγ hE, homologyAction_frameVec hx₀ E γ hγ hE, hQv, hQv,
    omega_mulVec]

include hk₀ hQv in
/-- **The contraction of an extension** is the negative of the crossed homomorphism of the word
model up to a principal one. -/
theorem exists_contraction_eq_crossed_add (hbij : Bijective (frameHom o hx₀ E γ hγ hE))
    (huniq : ∀ Q', Manifold.IsHomologyIntersectionForm o (k := 1) Q' → Q' = Q)
    {k : groupCohomology.cocycles₁ (rationalTripleModule o)}
    (hk : IsExtendedJohnsonHomomorphism o x₀ hx₀ k) :
    ∃ v : ℚ ⊗[ℤ] (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)), ∀ φ : Surface.Mod o (∅ : Set S),
      exteriorPower.tripleContraction (Q.baseChange ℚ) (k φ) =
        -((1 : ℚ) ⊗ₜ[ℤ] frameVec E (crossed (frameHom o hx₀ E γ hγ hE φ : Aut g))) +
          ((Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ)).baseChange ℚ v -
            v) := by
  obtain ⟨τ, hτ, hkτ⟩ := hk
  set α := frameHom o hx₀ E γ hγ hE with hα
  have hact : ∀ φ v, Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ)
      (frameVec E v) = frameVec E (classMatrix (α φ : Aut g) *ᵥ v) :=
    homologyAction_frameVec hx₀ E γ hγ hE
  let A := fun φ : Surface.Mod o (∅ : Set S) =>
    (Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ)).baseChange ℚ
  have hk' := (groupCohomology.mem_cocycles₁_iff (k : _ → _)).1 k.2
  have hC : ∀ φ ψ, exteriorPower.tripleContraction (Q.baseChange ℚ) (k (φ * ψ)) =
      A φ (exteriorPower.tripleContraction (Q.baseChange ℚ) (k ψ)) +
        exteriorPower.tripleContraction (Q.baseChange ℚ) (k φ) := fun φ ψ => by
    rw [← tripleContraction_map_of_preserves
      (baseChange_preserves (homologyAction_preserves hx₀ E γ hγ hE hQv φ)), ← map_add]
    exact congrArg _ (hk' φ ψ)
  let δ := fun φ => exteriorPower.tripleContraction (Q.baseChange ℚ) (k φ) +
    (1 : ℚ) ⊗ₜ[ℤ] frameVec E (crossed (α φ : Aut g))
  have hδ : ∀ φ ψ, δ (φ * ψ) = δ φ + A φ (δ ψ) := fun φ ψ => by
    simp only [δ, hC, map_mul, crossed_mul, map_add, TensorProduct.tmul_add, ← hact, A,
      LinearMap.baseChange_tmul]
    abel
  have hδ0 : ∀ φ ∈ Surface.torelliGroup o, δ φ = 0 := fun φ hφ => by
    simp only [δ, hkτ ⟨φ, hφ⟩, tripleContraction_toRationalExterior,
      tripleContraction_eq_neg_crossed hx₀ E γ hγ hE hk₀ hQv hτ huniq, ← hα,
      TensorProduct.tmul_neg]
    exact neg_add_cancel _
  obtain ⟨ι₀, hι₀⟩ := exists_classMatrix_eq_neg_one (g := g)
  obtain ⟨ι, hι⟩ := hbij.2 ι₀
  have hAι : ∀ x, A ι x = -x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, ha, hb, neg_add]
    | tmul a u =>
      obtain ⟨u, rfl⟩ := frameVec_surjective E u
      simp [A, hact, hι, hι₀, Matrix.neg_mulVec, TensorProduct.tmul_neg]
  refine ⟨(-(1 / 2) : ℚ) • δ ι, fun φ => ?_⟩
  have ht : φ * ι * φ⁻¹ * ι⁻¹ ∈ Surface.torelliGroup o := by
    rw [mem_torelliGroup_iff_classMatrix hx₀ E γ hγ hE hk₀ hQv, ← hα]
    simp only [map_mul, map_inv, Subgroup.coe_mul, classMatrix_mul, hι, hι₀, InvMemClass.coe_inv]
    have h1 := classMatrix_mul (α φ : Aut g) (α φ : Aut g)⁻¹
    have h2 := classMatrix_mul (ι₀ : Aut g) (ι₀ : Aut g)⁻¹
    rw [mul_inv_cancel, classMatrix_one] at h1 h2
    rw [hι₀] at h2
    rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, ← h1]
    simpa using h2.symm
  have hAt : ∀ x, A (φ * ι * φ⁻¹ * ι⁻¹) x = x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, ha, hb]
    | tmul a u =>
      obtain ⟨u, rfl⟩ := frameVec_surjective E u
      have hM : classMatrix (α (φ * ι * φ⁻¹ * ι⁻¹) : Aut g) = 1 :=
        (mem_torelliGroup_iff_classMatrix hx₀ E γ hγ hE hk₀ hQv _).1 ht
      simp only [A, LinearMap.baseChange_tmul, hact, hM, Matrix.one_mulVec]
  have e1 : δ (φ * ι) = δ (ι * φ) := by
    rw [show φ * ι = φ * ι * φ⁻¹ * ι⁻¹ * (ι * φ) by group, hδ, hδ0 _ ht, zero_add, hAt]
  rw [hδ, hδ, hAι] at e1
  have e2 : δ φ = (1 / 2 : ℚ) • δ ι - (1 / 2 : ℚ) • A φ (δ ι) := by
    linear_combination (norm := module) (1 / 2 : ℚ) • e1
  rw [map_smul]
  simp only [δ, A] at e2 ⊢
  linear_combination (norm := module) e2

include hk₀ hQv in
/-- **The rational core in a frame**: the contraction cocycle of an extension is a cocycle, one
function has the coboundary `c + 3 τ_g` in every symplectic basis, and where the action and the
crossed homomorphism of the word model vanish it is the signed function of the word model. -/
theorem rational_core (hg : 2 ≤ g) (hbij : Bijective (frameHom o hx₀ E γ hγ hE))
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q)
    (huniq : ∀ Q', Manifold.IsHomologyIntersectionForm o (k := 1) Q' → Q' = Q)
    {k : groupCohomology.cocycles₁ (rationalTripleModule o)}
    (hk : IsExtendedJohnsonHomomorphism o x₀ hx₀ k) :
    contractionCocycle o Q k ∈
        groupCohomology.cocycles₂ (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) ∧
      ∃ d : Surface.Mod o (∅ : Set S) → ℚ,
        (∀ b, ∀ hb : Surface.IsSymplecticBasis o (g := g) b, ∀ φ ψ,
          d φ + d ψ - d (φ * ψ) = FurtherTheory.rationalCoreCocycle o hQ hb k (φ, ψ)) ∧
        (∀ b, ∀ (hb : Surface.IsSymplecticBasis o (g := g) b)
          (d' : Surface.Mod o (∅ : Set S) → ℚ), (∀ φ ψ,
            d' φ + d' ψ - d' (φ * ψ) = FurtherTheory.rationalCoreCocycle o hQ hb k (φ, ψ)) →
          d' = d) ∧
        ∀ dA : wordStabilizer g → ℚ, IsCoreFun 3 dA → ∀ φ,
          classMatrix (frameHom o hx₀ E γ hγ hE φ : Aut g) = 1 →
          crossed (frameHom o hx₀ E γ hγ hE φ : Aut g) = 0 →
          d φ = k₀ * dA (frameHom o hx₀ E γ hγ hE φ) := by
  obtain ⟨v, hv⟩ := exists_contraction_eq_crossed_add hx₀ E γ hγ hE hk₀ hQv hbij huniq hk
  set α := frameHom o hx₀ E γ hγ hE with hα
  set B := Q.baseChange ℚ
  let ρ : Surface.Mod o (∅ : Set S) →* Module.End ℤ
      (ℚ ⊗[ℤ] (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))) :=
    { toFun := fun φ => ((Surface.HomeoMod.homologyAction o
        (Surface.Mod.toHomeoMod o ∅ φ)).baseChange ℚ).restrictScalars ℤ
      map_one' := LinearMap.ext fun x => by simp [Module.End.one_eq_id]
      map_mul' := fun φ ψ => LinearMap.ext fun x => by
        simp [Module.End.mul_eq_comp, LinearMap.baseChange_comp] }
  let k₁ := fun φ => -((1 : ℚ) ⊗ₜ[ℤ] frameVec E (crossed (α φ : Aut g)))
  let s := fun φ => B (k₁ φ) (ρ φ v) - B v (k₁ φ) - B v (ρ φ v)
  have hself : ∀ x, B x x = 0 := baseChange_self (form_self E hQv)
  have hcon : ∀ φ ψ, contractionCocycle o Q k (φ, ψ) =
      k₀ * (pairCocycle (α φ) (α ψ) : ℚ) + (s φ + s ψ - s (φ * ψ)) := fun φ ψ => by
    have h := shifted_pairing_eq ρ (B.restrictScalars₁₂ ℤ ℤ)
      (fun φ x y => baseChange_preserves (homologyAction_preserves hx₀ E γ hγ hE hQv φ) x y)
      hself k₁ (fun φ ψ => by
        change k₁ (φ * ψ) = k₁ φ + (Surface.HomeoMod.homologyAction o
          (Surface.Mod.toHomeoMod o ∅ φ)).baseChange ℚ (k₁ ψ)
        simp only [k₁, map_mul, crossed_mul, map_add, TensorProduct.tmul_add, map_neg,
          LinearMap.baseChange_tmul, homologyAction_frameVec hx₀ E γ hγ hE, ← hα]
        abel) v φ ψ
    rw [contractionCocycle, hv, hv]
    refine h.trans ?_
    simp only [k₁, s, map_neg, LinearMap.neg_apply, neg_neg, B, pairCocycle, map_inv]
    simp [hQv]
  obtain ⟨dA, hdA⟩ := exists_isCoreFun g
  refine ⟨?_, fun φ => k₀ * dA (α φ) + s φ, fun b hb φ ψ => ?_, fun b hb d' hd' => ?_,
    fun dA' hdA' φ h1 h2 => ?_⟩
  · rw [groupCohomology.mem_cocycles₂_iff]
    intro φ ψ χ
    simp only [Representation.trivial_apply, hcon, map_mul, mul_assoc]
    have e := congrArg (fun n : ℤ => (n : ℚ)) (pairCocycle_cocycle (α φ) (α ψ) (α χ))
    push_cast at e
    linear_combination -(k₀ : ℚ) * e
  · beta_reduce
    rw [FurtherTheory.rationalCoreCocycle, hcon,
      meyerSignature_frameHom hx₀ E γ hγ hE hk₀ hQv huniq hb, ← hα]
    have h := hdA (α φ) (α ψ)
    simp only [map_mul]
    push_cast
    linear_combination (k₀ : ℚ) * h
  · let e := MulEquiv.ofBijective α hbij
    have hzero := eq_zero_of_map_mul hg
      (f := fun z => d' (e.symm z) - (k₀ * dA z + s (e.symm z))) fun y z => by
        obtain ⟨φ, rfl⟩ := hbij.2 y
        obtain ⟨ψ, rfl⟩ := hbij.2 z
        have h := hdA (α φ) (α ψ)
        have h' := hd' φ ψ
        rw [FurtherTheory.rationalCoreCocycle, hcon,
          meyerSignature_frameHom hx₀ E γ hγ hE hk₀ hQv huniq hb, ← hα] at h'
        simp only [← map_mul, show ∀ χ, e.symm (α χ) = χ from e.symm_apply_apply] at h ⊢
        push_cast at h' ⊢
        linear_combination (k₀ : ℚ) * h - h'
    funext φ
    have h := congrFun hzero (α φ)
    simp only [show e.symm (α φ) = φ from e.symm_apply_apply φ, Pi.zero_apply, sub_eq_zero] at h
    exact h
  · have hA : ∀ x, ρ φ x = x := fun x => by
      show (Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ)).baseChange ℚ x = x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add a c ha hc => rw [map_add, ha, hc]
      | tmul a u =>
        obtain ⟨u, rfl⟩ := frameVec_surjective E u
        simp [homologyAction_frameVec hx₀ E γ hγ hE, ← hα, h1]
    have h0 : s φ = 0 := by simp [s, k₁, hA, h2, hself]
    simp [h0, IsCoreFun.unique hg hdA hdA']

include hk₀ hQv in
/-- **On the Johnson kernel the core is the signed function of the word model.** -/
theorem core_eq_of_mem_johnsonFiltration (hg : 2 ≤ g)
    (hbij : Bijective (frameHom o hx₀ E γ hγ hE))
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q)
    (huniq : ∀ Q', Manifold.IsHomologyIntersectionForm o (k := 1) Q' → Q' = Q)
    {k : groupCohomology.cocycles₁ (rationalTripleModule o)}
    (hk : IsExtendedJohnsonHomomorphism o x₀ hx₀ k) {d : Surface.Mod o (∅ : Set S) → ℚ}
    {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hb : Surface.IsSymplecticBasis o b)
    (hd : ∀ φ ψ, d φ + d ψ - d (φ * ψ) = FurtherTheory.rationalCoreCocycle o hQ hb k (φ, ψ))
    {dA : wordStabilizer g → ℚ} (hdA : IsCoreFun 3 dA)
    {φ : Surface.Mod o (∅ : Set S)} (hφ : φ ∈ Surface.johnsonFiltration o x₀ hx₀ 2) :
    d φ = k₀ * dA (frameHom o hx₀ E γ hγ hE φ) := by
  obtain ⟨-, d₁, -, huniq₁, hval⟩ := rational_core hx₀ E γ hγ hE hk₀ hQv hg hbij hQ huniq hk
  have h := crossed_of_mem_secondTrivial (α := frameHom o hx₀ E γ hγ hE φ)
    (frameHom_displacement_mem hx₀ E γ hγ hE hφ)
  rw [huniq₁ b hb d hd, hval dA hdA φ h.1 h.2]

include hk₀ hQv in
/-- **The core at a conjugate of the twist about the first handles.** -/
theorem core_eq_of_conj_handleTwist (hg : 2 ≤ g)
    (hbij : Bijective (frameHom o hx₀ E γ hγ hE))
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q)
    (huniq : ∀ Q', Manifold.IsHomologyIntersectionForm o (k := 1) Q' → Q' = Q)
    {k : groupCohomology.cocycles₁ (rationalTripleModule o)}
    (hk : IsExtendedJohnsonHomomorphism o x₀ hx₀ k) {d : Surface.Mod o (∅ : Set S) → ℚ}
    {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hb : Surface.IsSymplecticBasis o b)
    (hd : ∀ φ ψ, d φ + d ψ - d (φ * ψ) = FurtherTheory.rationalCoreCocycle o hQ hb k (φ, ψ))
    {φ : Surface.Mod o (∅ : Set S)} {n m : ℕ} (hnm : n + m = g)
    (G : wordStabilizer g)
    (hφ : frameHom o hx₀ E γ hγ hE φ = G * (hnm ▸ handleTwist n m) * G⁻¹) :
    d φ = k₀ * (-4 * n * ((n : ℚ) - 1)) := by
  obtain ⟨-, d₁, -, huniq₁, hval⟩ := rational_core hx₀ E γ hγ hE hk₀ hQv hg hbij hQ huniq hk
  obtain ⟨dA, hdA, hvalA⟩ := exists_isCoreFun_blockTwist g
  rw [cast_handleTwist] at hφ
  have hmem := blockTwist_mem_secondTrivial (g := g) (p := 0) (h := n) (by omega)
  have h := crossed_of_mem_secondTrivial hmem
  have h' := crossed_of_mem_secondTrivial (Subgroup.Normal.conj_mem inferInstance _ hmem G)
  rw [← hφ] at h'
  rw [huniq₁ b hb d hd, hval dA hdA φ h'.1 h'.2, hφ, hdA.apply_conj_of_trivial h.1 h.2, hvalA]

end FiniteTypeFoundations.MoritaCore

namespace FiniteTypeFoundations

open MoritaCore

/-- **The core of an extension of Johnson's homomorphism**: the contraction cocycle is a cocycle,
`c + 3 τ_g` is the coboundary of one function, the core; on the Johnson kernel it is additive and
integral and does not depend on the extension. -/
theorem rationalCore_clauses {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ} (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g)
    {x₀ : S} (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) :
    ((∃ Q, Manifold.IsHomologyIntersectionForm o (k := 1) Q) ∧
      ∃ b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)), Surface.IsSymplecticBasis o b) ∧
    ∀ k, IsExtendedJohnsonHomomorphism o x₀ hx₀ k →
      (∀ Q b, ∀ (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q)
        (hb : Surface.IsSymplecticBasis o (g := g) b),
        contractionCocycle o Q k ∈
          groupCohomology.cocycles₂ (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) ∧
        FurtherTheory.rationalCoreCocycle o hQ hb k ∈
          groupCohomology.coboundaries₂ (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ)) ∧
      (∃! d, IsMoritaCore o x₀ hx₀ k d) ∧
      ∀ d, IsMoritaCore o x₀ hx₀ k d →
        (∀ φ ∈ Surface.johnsonFiltration o x₀ hx₀ 2, ∀ ψ ∈ Surface.johnsonFiltration o x₀ hx₀ 2,
          d (φ * ψ) = d φ + d ψ) ∧
        (∃ f : Surface.johnsonFiltration o x₀ hx₀ 2 →* Multiplicative ℤ,
          ∀ φ, ((Multiplicative.toAdd (f φ) : ℤ) : ℚ) = d φ) ∧
        ∀ k' d', IsMoritaCore o x₀ hx₀ k' d' →
          ∀ φ ∈ Surface.johnsonFiltration o x₀ hx₀ 2, d' φ = d φ := by
  have := hS.pathConnectedSpace
  obtain ⟨E, γ, hγ, hE, Q₀, k₀, hbij, hQ₀, huniq, hk₀, hQv⟩ :=
    exists_frameData (o := o) hS hg hx₀
  obtain ⟨b₀, hb₀⟩ := exists_basis_form E hk₀ hQv
  obtain ⟨dA, hdA⟩ := exists_isCoreFun g
  have hval : ∀ k d, IsMoritaCore o x₀ hx₀ k d → ∀ φ ∈ Surface.johnsonFiltration o x₀ hx₀ 2,
      d φ = k₀ * dA (frameHom o hx₀ E γ hγ hE φ) := by
    rintro k d ⟨hk, g', -, Q, b, hQ, hb, hd⟩ φ hφ
    obtain rfl : g' = g := by
      have h := Fintype.card_congr (b.indexEquiv b₀)
      simp only [Fintype.card_sum, Fintype.card_fin] at h
      omega
    obtain rfl := huniq Q hQ
    exact core_eq_of_mem_johnsonFiltration hx₀ E γ hγ hE hk₀ hQv hg hbij hQ huniq hk hb hd hdA hφ
  have hadd : ∀ φ ψ, ψ ∈ Surface.johnsonFiltration o x₀ hx₀ 2 →
      k₀ * dA (frameHom o hx₀ E γ hγ hE (φ * ψ)) = k₀ * dA (frameHom o hx₀ E γ hγ hE φ) +
        k₀ * dA (frameHom o hx₀ E γ hγ hE ψ) := fun φ ψ hψ => by
    have h := crossed_of_mem_secondTrivial (α := frameHom o hx₀ E γ hγ hE ψ)
      (frameHom_displacement_mem hx₀ E γ hγ hE hψ)
    rw [map_mul, hdA.apply_mul_of_trivial_right h.1 h.2, mul_add]
  refine ⟨⟨⟨Q₀, hQ₀⟩, b₀, Q₀, hQ₀, hb₀⟩, fun k hk => ?_⟩
  obtain ⟨hc, D, hD, hDu, -⟩ := rational_core hx₀ E γ hγ hE hk₀ hQv hg hbij hQ₀ huniq hk
  refine ⟨fun Q b hQ hb => ?_, ⟨D, ⟨hk, g, hS, Q₀, b₀, hQ₀, ⟨Q₀, hQ₀, hb₀⟩, hD b₀ _⟩, ?_⟩,
    fun d hd => ⟨fun φ hφ ψ hψ => ?_, ?_, fun k' d' hd' φ hφ => ?_⟩⟩
  · obtain rfl := huniq Q hQ
    refine ⟨hc, D, funext fun p => ?_⟩
    have h := hD b hb p.1 p.2
    simp only [groupCohomology.d₁₂_hom_apply, Representation.trivial_apply]
    linear_combination h
  · rintro d ⟨-, g', -, Q, b, hQ, hb, hd⟩
    obtain rfl : g' = g := by
      have h := Fintype.card_congr (b.indexEquiv b₀)
      simp only [Fintype.card_sum, Fintype.card_fin] at h
      omega
    obtain rfl := huniq Q hQ
    exact hDu b hb d hd
  · rw [hval k d hd _ (mul_mem hφ hψ), hval k d hd φ hφ, hval k d hd ψ hψ, hadd φ ψ hψ]
  · choose n hn using fun φ => hdA.exists_int hg (frameHom o hx₀ E γ hγ hE φ)
    have hn' : ∀ φ : Surface.johnsonFiltration o x₀ hx₀ 2, d φ = ((k₀ * n φ : ℤ) : ℚ) :=
      fun φ => by rw [hval k d hd φ φ.2, hn, Int.cast_mul]
    refine ⟨MonoidHom.mk' (fun φ => Multiplicative.ofAdd (k₀ * n φ)) fun φ ψ => ?_,
      fun φ => (hn' φ).symm⟩
    rw [← ofAdd_add]
    refine congrArg Multiplicative.ofAdd ((Int.cast_inj (α := ℚ)).1 ?_)
    rw [Int.cast_add, ← hn', ← hn', ← hn', Subgroup.coe_mul, hval k d hd _ (mul_mem φ.2 ψ.2),
      hval k d hd φ φ.2, hval k d hd ψ ψ.2, hadd φ ψ ψ.2]
  · rw [hval k' d' hd' φ hφ, hval k d hd φ hφ]

/-- In genus at least two every crossed homomorphism that extends the Johnson homomorphism has
exactly one Morita function. -/
theorem existsUnique_isMoritaCore {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ} (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g)
    {x₀ : S} (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
    {k : groupCohomology.cocycles₁ (rationalTripleModule o)}
    (hk : IsExtendedJohnsonHomomorphism o x₀ hx₀ k) : ∃! d, IsMoritaCore o x₀ hx₀ k d :=
  ((rationalCore_clauses hS hg hx₀).2 k hk).2.1

end FiniteTypeFoundations
