/-
Crossed homomorphisms of a closed surface on the separating twists.
-/
import Canon.Casson.Morita.Proofs.Core.BorderedCore
import Canon.Casson.Morita.Proofs.Core.ClosedHalf
import Canon.FiniteTypeFoundations.MoritaCore

/-!
# Crossed homomorphisms on the separating twists

On a closed surface of genus at least two every crossed homomorphism of the mapping class group
with values in `Λ³H_ℚ` vanishes on the separating twists: each twist commutes with a mapping class
that acts on the homology as `-1`, the product of the half turns of the handles.  So a rational
function on the mapping class group whose coboundary is a bilinear form in the values of a crossed
homomorphism plus a multiple of Meyer's signature is an invariant homomorphism on the Johnson
kernel.

## Main results

* `FurtherTheorems.CassonCore.exists_neg_commute_blockTwist`: the half turns in the word model.
* `FurtherTheorems.CassonCore.exists_marking`: a closed surface in the word model.
* `FurtherTheorems.CassonCore.eq_zero_of_mem_separatingTwistSubgroup`: the vanishing.
* `FurtherTheorems.CassonCore.map_mul_of_coboundary`: the invariant homomorphism.
-/

open Matrix Function AlgebraicTopology
open CategoryTheory hiding Aut
open scoped commutatorElement Manifold ContDiff TensorProduct

noncomputable section

namespace FurtherTheorems.CassonCore

open Surface.Johnson (wordStabilizer genA genB)
open FiniteTypeFoundations.MoritaCore
open FiniteTypeFoundations.JohnsonKernel (alpha beta alpha_beta_gen)

variable {g : ℕ}

/-- The twists of a handle fix the commutators of the handles, so they fix the words of the
blocks. -/
theorem alpha_beta_blockWord (i : Fin g) (p h : ℕ) :
    (alpha i : Aut g) (blockWord g p h) = blockWord g p h ∧
      (beta i : Aut g) (blockWord g p h) = blockWord g p h := by
  have key : ∀ j, (alpha i : Aut g) (handleWord g j) = handleWord g j ∧
      (beta i : Aut g) (handleWord g j) = handleWord g j := fun j => by
    unfold handleWord
    split
    · rename_i hj
      by_cases hi : (⟨j, hj⟩ : Fin g) = i <;>
        simp [alpha_beta_gen, hi, commutatorElement_def, mul_assoc]
    · simp
  constructor <;>
    rw [blockWord, map_list_prod, List.map_map] <;>
    refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
  exacts [(key j).1, (key j).2]

/-- The twists of a handle commute with the twists of the blocks. -/
theorem commute_alpha_beta_blockTwist (i : Fin g) {p h : ℕ} (hph : p + h ≤ g) :
    Commute (alpha i) (blockTwist p h hph) ∧ Commute (beta i) (blockTwist p h hph) := by
  have hW := alpha_beta_blockWord i p h
  have hT : ∀ j, blockTwistAut g p h (genA j) =
        (if p ≤ (j : ℕ) ∧ (j : ℕ) < p + h then
          blockWord g p h * genA j * (blockWord g p h)⁻¹ else genA j) ∧
      blockTwistAut g p h (genB j) =
        (if p ≤ (j : ℕ) ∧ (j : ℕ) < p + h then
          blockWord g p h * genB j * (blockWord g p h)⁻¹ else genB j) := fun j =>
    ⟨blockTwistAut_of p h _, blockTwistAut_of p h _⟩
  constructor <;>
    refine FiniteTypeFoundations.JohnsonKernel.ext_gen (fun j => ?_) fun j => ?_ 
  all_goals
    simp only [Subgroup.coe_mul, MulAut.mul_apply, blockTwist]
    rcases eq_or_ne j i with rfl | hj <;> by_cases hc : p ≤ (j : ℕ) ∧ (j : ℕ) < p + h <;>
      simp [alpha_beta_gen, *, mul_assoc]

variable (g) in
/-- **An element that acts as `-1` on the classes commutes with the twists of the blocks**: the
product of the half turns of the handles. -/
theorem exists_neg_commute_blockTwist : ∃ ι : wordStabilizer g, classMatrix (ι : Aut g) = -1 ∧
    ∀ (p h : ℕ) (hph : p + h ≤ g), Commute ι (blockTwist p h hph) := by
  classical
  suffices h : ∀ s : Finset (Fin g), ∃ ι : wordStabilizer g,
      (∀ v a, (classMatrix (ι : Aut g) *ᵥ v) a = if a.elim id id ∈ s then -v a else v a) ∧
      ∀ (p h : ℕ) (hph : p + h ≤ g), Commute ι (blockTwist p h hph) by
    obtain ⟨ι, hι, hc⟩ := h Finset.univ
    exact ⟨ι, Matrix.ext_of_mulVec_single fun c => funext fun a => by
      simp [hι, Matrix.one_apply, Pi.single_apply], hc⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun v a => by simp, fun _ _ _ => Commute.one_left _⟩
  | insert i s hi ih =>
    obtain ⟨ι, hι, hc⟩ := ih
    refine ⟨(beta i * (alpha i)⁻¹ * beta i) ^ 2 * ι, fun v a => ?_, fun p h hph => ?_⟩
    · rw [Subgroup.coe_mul, classMatrix_mul, ← Matrix.mulVec_mulVec, classMatrix_turn_sq, hι]
      rcases a with a | a <;> by_cases ha : a = i <;> simp [ha, hi] <;> congr
    · obtain ⟨h1, h2⟩ := commute_alpha_beta_blockTwist i hph
      exact (((h2.mul_left h1.inv_left).mul_left h2).pow_left 2).mul_left (hc p h hph)

/-- The third exterior power of `-1` is `-1`. -/
theorem exteriorPower_map_three_neg {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    exteriorPower.map 3 (-LinearMap.id : M →ₗ[R] M) = -LinearMap.id := by
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun x => ?_)
  simp only [LinearMap.compAlternatingMap_apply, exteriorPower.map_apply_ιMulti,
    LinearMap.neg_apply, LinearMap.id_apply]
  have h := (exteriorPower.ιMulti R 3 (M := M)).toMultilinearMap.map_smul_univ (fun _ => -1) x
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    show ((-1 : R) ^ 3) = -1 by norm_num, neg_one_smul] at h
  exact (congrArg _ (funext fun i => (neg_one_smul R (x i)).symm)).trans h

section Closed

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S} {x₀ : S}
  {η : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup S x₀}
  {Φ : wordStabilizer g →* Surface.Mod o (∅ : Set S)}
  (hind : ∀ α : wordStabilizer g, ∃ f : Surface.diffeoGroup o (∅ : Set S),
    Φ α = QuotientGroup.mk f ∧ (f : S ≃ₜ S).Induces η (α : Aut g))

include hind in
/-- In a marking of a closed surface the action of a mapping class on the homology is that of its
automorphism on the words. -/
theorem homologyAction_loopClass (α : wordStabilizer g) (z : FreeGroup (Fin g ⊕ Fin g)) :
    Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ (Φ α))
        (Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ (Additive.ofMul (η z))) =
      Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀
        (Additive.ofMul (η ((α : Aut g) z))) := by
  obtain ⟨f, hf, p, hp⟩ := hind α
  rw [hf, hp]
  refine Eq.trans ?_ (Hurewicz.loopClass_fundamentalGroupMulEquivOfPath _ p
    (Additive.ofMul (FundamentalGroup.map ((f : S ≃ₜ S) : C(S, S)) x₀ (η z)))).symm
  exact Hurewicz.loopClass_map _ _ _ _

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- Words with the same class give loops with the same class in homology. -/
theorem loopClass_congr [PathConnectedSpace S] (ψ : ModuleCat.of ℤ (ULift.{0} ℤ) ≃ₗ[ℤ] ℤ)
    {y z : FreeGroup (Fin g ⊕ Fin g)} (h : cl y = cl z) :
    Hurewicz.loopClass ψ x₀ (Additive.ofMul (η y)) =
      Hurewicz.loopClass ψ x₀ (Additive.ofMul (η z)) := by
  rw [← sub_eq_zero, ← map_sub, ← ofMul_div, ← map_div, Hurewicz.loopClass_eq_zero_iff]
  have h' := Subgroup.mem_map_of_mem η
    (FiniteTypeFoundations.JohnsonKernel.mem_commutator_of_cl_eq_zero (w := y / z)
      (by rw [div_eq_mul_inv, cl_mul, cl_inv, h, add_neg_cancel]))
  rw [commutator_def, Subgroup.map_commutator] at h'
  exact Subgroup.commutator_mono le_top le_top h'

include hind in
/-- The homology action of an automorphism that acts on the classes as `1` or `-1`. -/
theorem homologyAction_eq [PathConnectedSpace S] (hsurj : Surjective η) {ι : wordStabilizer g} :
    (classMatrix (ι : Aut g) = 1 → Surface.HomeoMod.homologyAction o
      (Surface.Mod.toHomeoMod o ∅ (Φ ι)) = LinearMap.id) ∧
    (classMatrix (ι : Aut g) = -1 → Surface.HomeoMod.homologyAction o
      (Surface.Mod.toHomeoMod o ∅ (Φ ι)) = -LinearMap.id) := by
  constructor
  all_goals
    refine fun hι => LinearMap.ext fun c => ?_
    obtain ⟨y, rfl⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ c
    obtain ⟨z, hz⟩ := hsurj y.toMul
    obtain rfl : y = Additive.ofMul (η z) := (congrArg Additive.ofMul hz).symm
    refine (homologyAction_loopClass hind _ _).trans ?_
  · exact loopClass_congr _ (by rw [cl_apply, hι, Matrix.one_mulVec])
  · refine (loopClass_congr _ (z := z⁻¹) ?_).trans ?_
    · rw [cl_apply, hι, Matrix.neg_mulVec, Matrix.one_mulVec, cl_inv]
    · rw [map_inv, ofMul_inv, map_neg]
      rfl

end Closed

section Cocycle

variable {G : Type} [Group G] {A : Rep ℚ G} (k : groupCohomology.cocycles₁ A)

/-- The elements that act trivially and at which a crossed homomorphism vanishes. -/
def vanishing : Subgroup G where
  carrier := {a | A.ρ a = 1 ∧ k a = 0}
  one_mem' := ⟨map_one _, groupCohomology.cocycles₁_map_one k⟩
  mul_mem' := fun {a b} ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨by rw [map_mul, ha, hb, mul_one], by
    rw [(groupCohomology.mem_cocycles₁_iff k).1 k.2, ha', hb', map_zero, add_zero]⟩
  inv_mem' := fun {a} ⟨ha, ha'⟩ => by
    refine ⟨?_, ?_⟩
    · have h := map_mul A.ρ a⁻¹ a
      rwa [inv_mul_cancel, map_one, ha, mul_one, eq_comm] at h
    · have h := groupCohomology.cocycles₁_map_inv k a
      rwa [ha, ha', neg_zero] at h

/-- Those elements form a normal subgroup. -/
instance : (vanishing k).Normal where
  conj_mem a h q := by
    obtain ⟨ha, ha'⟩ : A.ρ a = 1 ∧ k a = 0 := h
    have hk := (groupCohomology.mem_cocycles₁_iff k).1 k.2
    refine ⟨by rw [map_mul, map_mul, ha, mul_one, ← map_mul, mul_inv_cancel, map_one], ?_⟩
    rw [hk, hk, ha', add_comm, map_zero, zero_add, map_mul, ha, mul_one,
      groupCohomology.cocycles₁_map_inv, add_neg_cancel]

/-- **A crossed homomorphism vanishes** at an element that acts trivially and commutes with an
element acting as `-1`. -/
theorem mem_vanishing_of_commute {a t : G} (hat : Commute t a) (ha : A.ρ a = 1)
    (ht : A.ρ t = -LinearMap.id) : a ∈ vanishing k := by
  have hk := (groupCohomology.mem_cocycles₁_iff k).1 k.2
  have h := hk t a
  rw [hat.eq, hk a t, ha, ht, add_comm, Module.End.one_apply] at h
  refine ⟨ha, ?_⟩
  have h2 : (2 : ℚ) • k a = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 (add_right_cancel h)
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

end Cocycle

section Surface

open FiniteTypeFoundations.JohnsonKernel (Realises wordClosure)
open FiniteTypeFoundations (rationalTripleModule)

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S)

/-- **A closed surface in the word model**: a marking of the fundamental group, the homomorphism
from the stabiliser of the surface word onto the mapping class group, and the twists of the blocks,
which generate the separating twists. -/
theorem exists_marking (hg : 2 ≤ g) (hS : Surface.IsOfType S g 0 0) (x₀ : S) :
    ∃ (η : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup S x₀)
      (Φ : wordStabilizer g →* Surface.Mod o (∅ : Set S)),
      Surjective η ∧ η.ker = wordClosure g ∧ Surjective Φ ∧
      (∀ α : wordStabilizer g, ∃ f : Surface.diffeoGroup o (∅ : Set S),
        Φ α = QuotientGroup.mk f ∧ (f : S ≃ₜ S).Induces η (α : Aut g)) ∧
      (∀ α, Φ α = 1 ↔ ∃ w, Realises α w) ∧
      Surface.separatingTwistSubgroup o = (Subgroup.normalClosure (blockTwists g)).map Φ := by
  obtain ⟨S', _, _, _, o', κ, hS', hκ⟩ := exists_capping_of_closed hS o
  have := hS'.t2Space
  obtain ⟨c, hx, hγ, E, hE, η, Φ, hci, hcr, hηs, hηk, hΦ, hind, hΦker, hcomp⟩ :=
    exists_markingClasses_of_capping (o := o) hg hS hS' hκ x₀
  exact ⟨η, Φ, hηs, hηk, hΦ, hind, hΦker,
    separatingTwistSubgroup_eq_map hg hS hS' hκ hci hcr hcomp⟩

variable {o}

/-- **Every crossed homomorphism of a closed surface with values in `Λ³H_ℚ` vanishes on the
separating twists**, which act trivially on the homology: for the twist of each block some mapping
class commutes with it and acts as `-1`. -/
theorem eq_zero_of_mem_separatingTwistSubgroup (hg : 2 ≤ g) (hS : Surface.IsOfType S g 0 0)
    {a : Surface.Mod o (∅ : Set S)} (ha : a ∈ Surface.separatingTwistSubgroup o) :
    Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ a) = 1 ∧
      ∀ k : groupCohomology.cocycles₁ (rationalTripleModule o), k a = 0 := by
  have := hS.connectedSpace
  have := hS.pathConnectedSpace
  obtain ⟨η, Φ, hηs, hηk, hΦ, hind, -, hK⟩ := exists_marking o hg hS (Classical.arbitrary S)
  obtain ⟨ι, hι, hcomm⟩ := exists_neg_commute_blockTwist g
  have h2 := (homologyAction_eq hind hηs (ι := ι)).2 hι
  let T := ((Surface.HomeoMod.homologyAction o).comp (Surface.Mod.toHomeoMod o ∅)).ker
  have h1 : ∀ (p h : ℕ) (hph : p + h ≤ g), Φ (blockTwist p h hph) ∈ T := fun p h hph =>
    MonoidHom.mem_ker.2 ((homologyAction_eq hind hηs).1 crossed_blockTwistAut.1)
  have hle : ∀ N : Subgroup (Surface.Mod o (∅ : Set S)), N.Normal →
      (∀ (p h : ℕ) (hph : p + h ≤ g), Φ (blockTwist p h hph) ∈ N) → a ∈ N := fun N _ hN => by
    have : (N.comap Φ).Normal := inferInstance
    refine (hK.trans_le (Subgroup.map_le_iff_le_comap.2 (Subgroup.normalClosure_le_normal ?_))) ha
    rintro _ ⟨p, h, hph, rfl⟩
    exact hN p h hph
  refine ⟨MonoidHom.mem_ker.1 (hle T inferInstance h1), fun k =>
    (hle (vanishing k) inferInstance fun p h hph =>
      mem_vanishing_of_commute k ((hcomm p h hph).map Φ) ?_ ?_).2⟩
  · change exteriorPower.map 3 (LinearMap.baseChange ℚ _) = _
    rw [show Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅
      (Φ (blockTwist p h hph))) = LinearMap.id from h1 p h hph, LinearMap.baseChange_id,
      exteriorPower.map_id]
    rfl
  · change exteriorPower.map 3 (LinearMap.baseChange ℚ _) = _
    rw [h2, LinearMap.baseChange_neg, LinearMap.baseChange_id, exteriorPower_map_three_neg]

omit [T2Space S] in
/-- Meyer's signature in a symplectic basis is zero when one of the two mapping classes acts
trivially on the homology. -/
theorem homologySignature_eq_zero
    {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))} (hb : Surface.IsSymplecticBasis o b)
    {a : Surface.HomeoMod o (∅ : Set S)} (ha : Surface.HomeoMod.homologyAction o a = 1)
    (φ : Surface.HomeoMod o (∅ : Set S)) :
    Surface.HomeoMod.homologySignature o b (a, φ) = 0 ∧
      Surface.HomeoMod.homologySignature o b (φ, a) = 0 := by
  have hsymp := fun φ => Surface.HomeoMod.toMatrix_homologyAction_mem_symplecticGroup hb
    (P := (∅ : Set S)) φ
  have h1 : Surface.realHomologyMatrix o b a = 1 := Units.ext (by
    change (LinearMap.toMatrix b b _).map Int.cast = 1
    rw [ha, LinearMap.toMatrix_one, Matrix.map_one _ Int.cast_zero Int.cast_one])
  rw [Surface.meyerSignature_eq_meyerFormSig hsymp, Surface.meyerSignature_eq_meyerFormSig hsymp,
    h1, map_one]
  exact ⟨LinearMap.BilinForm.meyerFormSig_one_left _ _,
    LinearMap.BilinForm.meyerFormSig_one_right Matrix.meyerSymplecticForm_isAlt
      Matrix.meyerSymplecticForm_nondegenerate (Matrix.meyerSymplecticForm_mulVec
        (SymplecticGroup.mem_iff'.1 (Surface.realHomologyMatrix_mem_symplecticGroup hsymp φ)))⟩

/-- **A function with the coboundary of the core is an invariant homomorphism on the Johnson
kernel** of a closed surface.  The coboundary is a bilinear form in the values of a crossed
homomorphism in `Λ³H_ℚ` plus a multiple of Meyer's signature. -/
theorem map_mul_of_coboundary (hg : 2 ≤ g) (hS : Surface.IsOfType S g 0 0)
    {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))} (hb : Surface.IsSymplecticBasis o b)
    (k : groupCohomology.cocycles₁ (rationalTripleModule o))
    (B : LinearMap.BilinForm ℚ (rationalTripleModule o)) {r : ℚ}
    {D : Surface.Mod o (∅ : Set S) → ℚ}
    (hD : ∀ φ ψ, D φ + D ψ - D (φ * ψ) = B (k φ⁻¹) (k ψ) +
      r * (Surface.HomeoMod.homologySignature o b
        (Surface.Mod.toHomeoMod o ∅ φ, Surface.Mod.toHomeoMod o ∅ ψ) : ℚ))
    {a : Surface.Mod o (∅ : Set S)} (ha : a ∈ Surface.separatingTwistSubgroup o)
    (φ : Surface.Mod o (∅ : Set S)) :
    D (a * φ) = D a + D φ ∧ D (φ * a) = D φ + D a ∧ D (φ * a * φ⁻¹) = D a := by
  have key : ∀ {a}, a ∈ Surface.separatingTwistSubgroup o → ∀ φ,
      D (a * φ) = D a + D φ ∧ D (φ * a) = D φ + D a := fun {a} ha φ => by
    obtain ⟨h1, h2⟩ := eq_zero_of_mem_separatingTwistSubgroup hg hS ha
    obtain ⟨s1, s2⟩ := homologySignature_eq_zero hb h1 (Surface.Mod.toHomeoMod o ∅ φ)
    have e1 := hD a φ
    have e2 := hD φ a
    rw [(eq_zero_of_mem_separatingTwistSubgroup hg hS (inv_mem ha)).2 k, s1] at e1
    rw [h2 k, s2] at e2
    simp only [map_zero, LinearMap.zero_apply, Int.cast_zero, mul_zero, add_zero] at e1 e2
    exact ⟨by linarith, by linarith⟩
  refine ⟨(key ha φ).1, (key ha φ).2, ?_⟩
  have hN := FiniteTypeFoundations.JohnsonKernel.normal_separatingTwistSubgroup o
  have h := (key (hN.conj_mem a ha φ) φ).1
  rw [inv_mul_cancel_right, (key ha φ).2] at h
  linarith

end Surface

end FurtherTheorems.CassonCore
