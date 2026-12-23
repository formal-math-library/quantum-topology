import Canon.Algebra.Vertex.Orbifold.Basic
import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.Lemmas.ComplementaryLemmas.CocyclePhase
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Topology.Instances.AddCircle.Defs


noncomputable section

open Module commutatorElement

namespace Representation
variable {k G R V : Type*} [Field k] [Group G] [AddCommGroup R] [Module k R]
  [AddCommGroup V] [Module k V]

def isotypicProjector [Fintype G] [FiniteDimensional k R] (σ : Representation k G R)
    (ρ : Representation k G V) : V →ₗ[k] V :=
  ((finrank k R : k) / Fintype.card G) • ∑ h : G, σ.character h⁻¹ • ρ h

def twistByChar (ε : G →* kˣ) (σ : Representation k G R) : Representation k G R where
  toFun h := (ε h : k) • σ h
  map_one' := by simp only [map_one, Units.val_one, one_smul]
  map_mul' a b := by rw [map_mul, map_mul, Units.val_mul, smul_mul_smul_comm]

end Representation

namespace Orbifold

structure GradedTwistedSectors (k G W : Type*) [Field k] [Group G] [DecidableEq G]
    [AddCommGroup W] [Module k W] extends TwistedSectors k G W where
  L₀ : Module.End k W
  c : k
  commute_L₀ : ∀ h, Commute (ρ h) L₀
  le_comap_L₀ : ∀ g, sector g ≤ (sector g).comap L₀
  finiteDimensional : ∀ g μ, FiniteDimensional k ↥(sector g ⊓ L₀.eigenspace μ)
  iSup_eigenspace : ∀ g, ⨆ μ, sector g ⊓ L₀.eigenspace μ = sector g

namespace GradedTwistedSectors
variable {k G W : Type*} [Field k] [Group G] [DecidableEq G] [AddCommGroup W] [Module k W]
  (S : GradedTwistedSectors k G W) (g : G)

def weightRep (μ : k) :
    Representation k (Subgroup.centralizer ({g} : Set G)) ↥(S.sector g ⊓ S.L₀.eigenspace μ) :=
  Representation.subrepresentation (S.ρ.comp (Subgroup.centralizer ({g} : Set G)).subtype) _
    fun n x hx => by
    obtain ⟨hs, he⟩ := Submodule.mem_inf.1 hx
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · have h := S.map_sector g n
      rw [Subgroup.mem_centralizer_singleton_iff.1 n.2, mul_inv_cancel_right] at h
      exact h ▸ Submodule.mem_map_of_mem hs
    · rw [Module.End.mem_eigenspace_iff] at he ⊢
      change S.L₀ (S.ρ n x) = μ • S.ρ n x
      rw [← Module.End.mul_apply, ← (S.commute_L₀ n).eq, Module.End.mul_apply, he, map_smul]

def holomorphicBlock (h : Subgroup.centralizer ({g} : Set G)) (e : k) : k :=
  LinearMap.trace k _ (S.weightRep g (e + S.c / 24) h)

def oneLoopCharacter {R : Type*} [AddCommGroup R] [Module k R]
    (σ : Representation k (Subgroup.centralizer ({g} : Set G)) R) (e : k) : ℕ :=
  finrank k (Representation.multiplicitySpace σ (S.weightRep g (e + S.c / 24)))
end GradedTwistedSectors

def fusionCoeff {k G R₁ R₂ R₃ : Type*} [Field k] [Group G] [Finite G] [AddCommGroup R₁]
    [Module k R₁] [AddCommGroup R₂] [Module k R₂] [AddCommGroup R₃] [Module k R₃]
    (A B C : ConjClasses G) (σ₁ : ∀ g : G, Representation k (Subgroup.centralizer ({g} : Set G)) R₁)
    (σ₂ : ∀ g : G, Representation k (Subgroup.centralizer ({g} : Set G)) R₂)
    (σ₃ : ∀ g : G, Representation k (Subgroup.centralizer ({g} : Set G)) R₃)
    (ε : ∀ g₁ g₂ : G,
      ↥(Subgroup.centralizer ({g₁} : Set G) ⊓ Subgroup.centralizer {g₂}) →* kˣ) : ℕ :=
  ∑ᶠ i : MulAction.orbitRel.Quotient (ConjAct G) (ConjClasses.interactionSet A B C),
    finrank k (Representation.multiplicitySpace
      (Representation.twistByChar (ε i.out.1.1 i.out.1.2.1)
        ((σ₃ (i.out.1.1 * i.out.1.2.1)).comp (Subgroup.inclusion fun n hn => by
          obtain ⟨h₁, h₂⟩ := Subgroup.mem_inf.1 hn
          rw [Subgroup.mem_centralizer_singleton_iff] at h₁ h₂ ⊢
          rw [← mul_assoc, h₁, mul_assoc, h₂, mul_assoc])))
      (Representation.tprod ((σ₁ i.out.1.1).comp (Subgroup.inclusion inf_le_left))
        ((σ₂ i.out.1.2.1).comp (Subgroup.inclusion inf_le_right))))

/-- Discrete torsion of a group `G` with values in a field `k`: the phases `ε(g, h) = t g h`, one
for each pair of commuting elements, by which the blocks `Z(g, h)` of an orbifold partition function
may be multiplied. They are the phases of a 2-cocycle `c` of `G` with values in `kˣ`, on which `G`
acts trivially: `ε(g, h) = c(g, h) / c(h, g)`. So `ε(g, ·)` is a character of the centralizer of `g`
(`map_mul`), `ε(h, g) = ε(g⁻¹, h)` (`symm`), `ε(g, g) = 1` (`diag`), and `ε` does not change when
both elements are conjugated by the same element. For a group that is not commutative the first
three laws do not imply the last one, nor that the phases come from a cocycle.

The cocycle is no part of the structure: cohomologous cocycles have the same phases, and so may two
cocycles that are not cohomologous. The values are units of any field; in the source they are
complex numbers of absolute value one, and they are so for every finite group and `k = ℂ`. A pair of
elements that do not commute has no phase, and its value is set to `1` (`eq_one`).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, eqs. (5.14)-(5.16).
Catalogue: qt-def-discrete-torsion. -/
structure DiscreteTorsion (G k : Type*) [Group G] [Field k] where
  /-- The phase `ε(g, h)` of a pair of commuting elements. -/
  t : G → G → kˣ
  /-- The phases are those of a 2-cocycle with values in `kˣ` and trivial action. -/
  exists_isMulCocycle₂ : ∃ c : G × G → kˣ,
    (letI : SMul G kˣ := ⟨fun _ u => u⟩; groupCohomology.IsMulCocycle₂ c) ∧
      ∀ g h, Commute g h → t g h = c (g, h) / c (h, g)
  /-- The value at a pair that does not commute is `1`. -/
  eq_one : ∀ g h, ¬ Commute g h → t g h = 1

namespace DiscreteTorsion

variable {G k : Type*} [Group G] [Field k] (ε : DiscreteTorsion G k)

/-- The phase `ε(g, h)` is multiplicative in `h`, for `h` in the centralizer of `g`. -/
theorem map_mul (g h₁ h₂ : G) (hg₁ : Commute g h₁) (hg₂ : Commute g h₂) :
    ε.t g (h₁ * h₂) = ε.t g h₁ * ε.t g h₂ := by
  obtain ⟨c, hc, ht⟩ := ε.exists_isMulCocycle₂
  rw [ht g _ (hg₁.mul_right hg₂), ht g h₁ hg₁, ht g h₂ hg₂]
  exact ComplementaryLemmas.div_swap_mul (c := fun a b => c (a, b)) hc hg₁ hg₂

/-- An element has trivial phase with itself. -/
theorem diag (g : G) : ε.t g g = 1 := by
  obtain ⟨c, -, ht⟩ := ε.exists_isMulCocycle₂
  rw [ht g g (.refl g), div_self']

/-- Exchanging the two elements has the effect of inverting the first one. -/
theorem symm (g h : G) (hgh : Commute g h) : ε.t h g = ε.t g⁻¹ h := by
  obtain ⟨c, -, ht⟩ := ε.exists_isMulCocycle₂
  have h1 : ε.t h 1 = 1 := by
    simpa only [mul_one, left_eq_mul] using ε.map_mul h 1 1 (.one_right h) (.one_right h)
  have h2 := ε.map_mul h g g⁻¹ hgh.symm hgh.symm.inv_right
  rw [mul_inv_cancel, h1] at h2
  rw [eq_inv_of_mul_eq_one_left h2.symm, ht h _ hgh.symm.inv_right, ht _ h hgh.inv_left, inv_div]

end DiscreteTorsion

def IsHolomorphicSquareRoot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (U : Set E)
    (Z : E → ℝ) (F : E → ℂ) : Prop :=
  IsOpen U ∧ DifferentiableOn ℂ F U ∧ ∀ x ∈ U, Z x = ‖F x‖ ^ 2

def monodromyData (G : Type*) [Group G] (n : ℕ) : SubMulAction (ConjAct G) (Fin n → G × G) where
  carrier := {t | (List.ofFn fun i => ⁅(t i).1, (t i).2⁆).prod = 1}
  smul_mem' c t ht := by
    change (List.ofFn fun i => ⁅c • (t i).1, c • (t i).2⁆).prod = 1
    have h := congrArg (MulDistribMulAction.toMonoidHom G c) ht
    rw [map_one, map_list_prod, List.map_ofFn, Function.comp_def] at h
    simpa only [map_commutatorElement, MulDistribMulAction.toMonoidHom_apply] using h

def monodromyRep {G : Type*} [Group G] {n : ℕ} (t : Fin n → G × G)
    (ht : (List.ofFn fun i => ⁅(t i).1, (t i).2⁆).prod = 1) : SurfaceGroup n →* G :=
  PresentedGroup.toGroup (f := Sum.elim (fun i => (t i).1) fun i => (t i).2) fun r hr => by
    rcases hr with rfl
    simpa only [SurfaceGroup.relator, map_list_prod, List.map_ofFn, Function.comp_def,
      map_commutatorElement, FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr] using ht

abbrev FlatBundle (G : Type*) [Group G] (n : ℕ) : Type _ :=
  MulAction.orbitRel.Quotient (ConjAct G) (monodromyData G n)

def shiftPhase {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Λ : Submodule ℤ E}
    (Λ' : Submodule ℤ E) (hΛ : ∀ p ∈ Λ, ∀ q ∈ Λ, ∃ n : ℤ, inner ℝ p q = n) :
    (Λ' ⧸ Λ.comap Λ'.subtype) →ₗ[ℤ] Λ → AddCircle (1 : ℝ) :=
  (Λ.comap Λ'.subtype).liftQ
    (AddMonoidHom.toIntLinearMap
      { toFun := fun α p => ((inner ℝ (α : E) (p : E) : ℝ) : AddCircle (1 : ℝ))
        map_zero' := by
          ext
          simp only [ZeroMemClass.coe_zero, inner_zero_left, QuotientAddGroup.mk_zero,
            Pi.zero_apply]
        map_add' := fun α β => by
          ext
          simp only [Submodule.coe_add, inner_add_left, QuotientAddGroup.mk_add,
            Pi.add_apply] })
    fun α hα => funext fun p => by
      obtain ⟨n, hn⟩ := hΛ _ hα _ p.2
      exact (AddCircle.coe_eq_zero_iff _).2 ⟨n, by rw [zsmul_one]; exact hn.symm⟩

end Orbifold

structure EvenSelfDualLattice (d : ℕ) where
  carrier : Submodule ℤ (EuclideanSpace ℝ (Fin d))
  [discrete : DiscreteTopology carrier]
  isZLattice : IsZLattice ℝ carrier
  even : ∀ p ∈ carrier, ∃ n : ℤ, ‖p‖ ^ 2 = 2 * n
  selfDual : LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin d))) carrier = carrier

namespace EvenSelfDualLattice
variable {d : ℕ} (Λ : EvenSelfDualLattice d)

abbrev StateSpace : Type := Λ.carrier →₀ MvPolynomial (Fin d × ℕ) ℂ

def conformalWeight (p : Λ.carrier) (m : Fin d × ℕ →₀ ℕ) : ℝ :=
  ‖(p : EuclideanSpace ℝ (Fin d))‖ ^ 2 / 2 + (m.sum fun x j => (x.2 + 1) * j : ℕ)

def L₀ : Module.End ℂ Λ.StateSpace :=
  (Finsupp.basis fun _ => MvPolynomial.basisMonomials _ ℂ).constr ℂ fun x =>
    (Λ.conformalWeight x.1 x.2 : ℂ) • Finsupp.single x.1 (MvPolynomial.monomial x.2 1)

end EvenSelfDualLattice
