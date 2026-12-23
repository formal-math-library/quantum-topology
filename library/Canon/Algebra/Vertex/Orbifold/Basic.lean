import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Group.ConjFinite
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RepresentationTheory.Invariants

noncomputable section

open TensorProduct DirectSum

/-- The states and the fusion rules of a rational conformal field theory: the part of the theory on
which §5.2 of the source lets a finite group act. The whole theory also has fields and correlation
functions, which on every Riemann surface are finite sums of products of conformal blocks; they are
not part of this structure. It consists of

* the space of states `H` and the vacuum `|0⟩`, up to factors the only state that the Virasoro modes
  `L_n` and `L̄_n` kill for all `n ≥ -1`;
* the left modes `virasoro false n = L_n` and the right modes `virasoro true n = L̄_n`, which
  commute with each other and obey the Virasoro relations, each side with its central charge;
* the finite set `ι` of labels of the irreducible representations `[φ_i]` of the chiral algebra,
  with the basic one `[φ_0]` (the chiral algebra itself) and the conjugate `i ↦ ī`;
* the fusion coefficients `N_{ijk}`, the numbers of couplings of three representations. They are
  symmetric, the basic representation is the unit (`N_{0ij}` is `1` for `j = ī` and `0` otherwise),
  and the fusion product `φ_i × φ_j = ∑_k N_{ij k̄} φ_k` is associative;
* the decomposition `H = ⊕_{i,j} H_{ij}` into the `[φ_i] ⊗ [φ̄_j]` sectors (eq. (4.20)). The modes
  keep every sector, the vacuum lies in `H_{00}`, and every label occurs on the left and on the
  right.

Of the chiral algebra only the Virasoro modes act here. The fusion coefficients are given as
numbers: they are not computed from the sectors. The inner product and modular invariance are left
out too. The scalars are any field, in the source `ℂ`; the Virasoro relations divide by `12`, so
they mean what they say if its characteristic is not `2` or `3`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.2, unnumbered (p. 65).
Catalogue: qt-def-orbifold-of-a-rational-conformal-field-theory. -/
structure RationalCFT (k ι H : Type*) [Field k] [Finite ι] [AddCommGroup H] [Module k H] where
  /-- The label `0` of the basic representation. -/
  vacuum : ι
  /-- The label `ī` of the conjugate representation. -/
  conj : ι → ι
  conj_vacuum : conj vacuum = vacuum
  /-- The fusion coefficients `N_{ijk}`. -/
  fusion : ι → ι → ι → ℕ
  fusion_comm : ∀ i j l, fusion i j l = fusion j i l
  fusion_rotate : ∀ i j l, fusion i j l = fusion j l i
  /-- The basic representation is the unit of the fusion rules. -/
  fusion_vacuum_conj : ∀ i, fusion vacuum i (conj i) = 1
  fusion_vacuum_of_ne : ∀ i j, j ≠ conj i → fusion vacuum i j = 0
  /-- The fusion product is associative. -/
  fusion_assoc : ∀ i j l m, ∑ᶠ n, fusion i j (conj n) * fusion n l m =
    ∑ᶠ n, fusion j l (conj n) * fusion i n m
  /-- The left (`false`) and right (`true`) central charge. -/
  centralCharge : Bool → k
  /-- The left (`false`) and right (`true`) Virasoro modes. -/
  virasoro : Bool → ℤ → Module.End k H
  virasoro_mul_sub : ∀ b m n, virasoro b m * virasoro b n - virasoro b n * virasoro b m =
    ((m - n : ℤ) : k) • virasoro b (m + n) +
      (if m + n = 0 then centralCharge b / 12 * (m ^ 3 - m : ℤ) else 0) • 1
  commute_virasoro : ∀ m n, Commute (virasoro false m) (virasoro true n)
  /-- The sector `H_{ij}` of `[φ_i] ⊗ [φ̄_j]`. -/
  sector : ι × ι → Submodule k H
  iSupIndep_sector : iSupIndep sector
  iSup_sector : ⨆ p, sector p = ⊤
  virasoro_mem : ∀ b n p, ∀ x ∈ sector p, virasoro b n x ∈ sector p
  /-- Every representation occurs on the left and on the right. -/
  exists_sector_ne_bot : ∀ i, (∃ j, sector (i, j) ≠ ⊥) ∧ ∃ j, sector (j, i) ≠ ⊥
  /-- The vacuum `|0⟩`. -/
  vacuumState : H
  vacuumState_ne_zero : vacuumState ≠ 0
  vacuumState_mem : vacuumState ∈ sector (vacuum, vacuum)
  virasoro_vacuumState : ∀ b n, -1 ≤ n → virasoro b n vacuumState = 0
  /-- There is no other vacuum. -/
  eq_smul_vacuumState : ∀ x, (∀ b n, -1 ≤ n → virasoro b n x = 0) → ∃ a : k, x = a • vacuumState

namespace RationalCFT

variable {k ι H : Type*} [Field k] [Finite ι] [AddCommGroup H] [Module k H]

/-- A holomorphic theory in the source's sense: the chiral algebra has no irreducible
representation besides itself, so every label is the basic one; then `H = A ⊗ Ā` and
`Z(τ, τ̄) = χ(τ) χ̄(τ̄)`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.2, eq. (5.21).
Catalogue: qt-def-holomorphic-conformal-field-theory-in-this-source-s-sense. -/
def IsHolomorphic (C : RationalCFT k ι H) : Prop :=
  ∀ i, i = C.vacuum

/-- A finite symmetry group `G` of an RCFT `C`, the datum of the orbifold `C/G`: `G` acts on states
commuting with both Virasoro algebras and permutes the labels, fixing the basic one, preserving the
fusion rules `N_{i'j'k'} = N_{ijk}` (eq. (5.20)) and mapping `H_{ij}` onto `H_{i'j'}`
(left-right symmetric action).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.2, unnumbered (p. 65).
Catalogue: qt-def-orbifold-of-a-rational-conformal-field-theory. -/
structure Symmetry (C : RationalCFT k ι H) (G : Type*) [Group G] [Finite G] where
  /-- The action on states. -/
  ρ : Representation k G H
  /-- The induced permutation `i ↦ i'` of labels. -/
  perm : G →* Equiv.Perm ι
  perm_vacuum : ∀ g, perm g C.vacuum = C.vacuum
  fusion_perm : ∀ g i j l, C.fusion (perm g i) (perm g j) (perm g l) = C.fusion i j l
  map_sector : ∀ g i j, (C.sector (i, j)).map (ρ g) = C.sector (perm g i, perm g j)
  commute_virasoro : ∀ g b n, Commute (ρ g) (C.virasoro b n)

variable {C : RationalCFT k ι H} {G : Type*} [Group G] [Finite G]

/-- The inner case: every element of `G` fixes every label of the fusion algebra.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.2, unnumbered (p. 66).
Catalogue: qt-def-inner-automorphism-action-on-a-chiral-algebra-fusion-algebra. -/
def Symmetry.IsInner (S : C.Symmetry G) : Prop :=
  ∀ g, S.perm g = 1

/-- An outer element of a symmetry: `g` permutes the chiral-algebra representations nontrivially.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.2, unnumbered (p. 66).
Catalogue: qt-def-outer-automorphism-of-a-chiral-algebra-fusion-algebra. -/
def Symmetry.IsOuter (S : C.Symmetry G) (g : G) : Prop :=
  S.perm g ≠ 1

end RationalCFT

namespace Representation

variable {k G R R₁ R₂ R₃ V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup R] [Module k R] [AddCommGroup R₁] [Module k R₁] [AddCommGroup R₂] [Module k R₂]
  [AddCommGroup R₃] [Module k R₃]

/-- The multiplicity space `[φ_r] = Hom_G(R_r, H)` of a representation `R_r` in `H`: the
`G`-equivariant linear maps, the invariants of `G` acting on `Hom(R_r, H)`. Evaluation
`[φ_r] ⊗ R_r → H` is the coset decomposition `H_r = [φ_r] ⊗ R_r`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.2.1, eq. (5.26).
Catalogue: qt-con-coset-decomposition-of-the-hilbert-space-sectors-h-r-r-r-r. -/
def multiplicitySpace (σ : Representation k G R) (ρ : Representation k G V) :
    Submodule k (R →ₗ[k] V) :=
  (linHom σ ρ).invariants

/-- The `R_r`-isotypic subsector `A_r ⊆ A`: the image of evaluation `[φ_r] ⊗ R_r → A`, the span of
the images of all `G`-equivariant maps `R_r → A`. With `A₀ = ρ.invariants`, `A = ⊕_r A_r`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.2.1, eq. (5.25).
Catalogue: qt-con-decomposition-of-the-chiral-algebra-into-g-isotypic-subsecto. -/
def isotypicComponent (σ : Representation k G R) (ρ : Representation k G V) : Submodule k V :=
  LinearMap.range (TensorProduct.lift (multiplicitySpace σ ρ).subtype)

/-- The induced `A₀` chiral vertices of type `(α, β, γ)`: `[φ_α] ⊗ [φ_β] ⊗ [φ_γ]` paired with the
invariant tensors `a ∈ (R_α ⊗ R_β ⊗ R_γ)^G` maps into `A ⊗ A ⊗ A` by evaluation in each leg;
`|V_A⟩ = Σ c^{αβγ}_a |V^{αβγ}_a⟩` is a sum of such images.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.2.1, eq. (5.27)-(5.28).
Catalogue: qt-con-decomposition-of-the-chiral-vertex-v-a-and-the-induced-a0-ch. -/
def chiralVertexMap (σ₁ : Representation k G R₁) (σ₂ : Representation k G R₂)
    (σ₃ : Representation k G R₃) (ρ : Representation k G V) :
    ((multiplicitySpace σ₁ ρ ⊗[k] multiplicitySpace σ₂ ρ) ⊗[k] multiplicitySpace σ₃ ρ) ⊗[k]
      (tprod (tprod σ₁ σ₂) σ₃).invariants →ₗ[k] (V ⊗[k] V) ⊗[k] V :=
  TensorProduct.map (TensorProduct.map (lift (multiplicitySpace σ₁ ρ).subtype)
      (lift (multiplicitySpace σ₂ ρ).subtype)) (lift (multiplicitySpace σ₃ ρ).subtype) ∘ₗ
    TensorProduct.map (tensorTensorTensorComm k _ _ _ _).toLinearMap LinearMap.id ∘ₗ
    (tensorTensorTensorComm k _ _ _ _).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (Submodule.subtype _)

end Representation

namespace Orbifold

/-- The twisted sectors of an orbifold by `G`: a total space `W = ⊕_g H_g` with an action of `G`,
graded by `G` (`sector g = H_g`, an internal direct sum), with `h · H_g = H_{hgh⁻¹}`. These are
the conjugation isomorphisms `H_g ≅ H_{hgh⁻¹}` by which twisted sectors are labelled by conjugacy
classes; the centralizer `N_g` acts on `H_g` (eq. (5.5)). This is `ConjEquivariantBundle`
(`Canon.RepresentationTheory.FiniteGroup.Character`) without finite-dimensionality.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, eq. (5.5)–(5.6).
Catalogue: qt-con-orbifold-hilbert-space-dhvw-construction. -/
structure TwistedSectors (k G W : Type*) [CommRing k] [Group G] [DecidableEq G] [AddCommGroup W]
    [Module k W] where
  /-- The action of `G` on the total space. -/
  ρ : Representation k G W
  /-- The `g`-twisted sector `H_g`. -/
  sector : G → Submodule k W
  isInternal : DirectSum.IsInternal sector
  map_sector : ∀ g h, (sector g).map (ρ h) = sector (h * g * h⁻¹)

namespace TwistedSectors

variable {k G W : Type*} [CommRing k] [Group G] [DecidableEq G] [AddCommGroup W] [Module k W]

/-- The action of the centralizer `N_g` on the `g`-twisted sector `H_g`, restricted from `W`:
`N_g` fixes `g` under conjugation, so it maps `H_g` to itself.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, eq. (5.5).
Catalogue: qt-con-orbifold-hilbert-space-dhvw-construction. -/
def sectorRep (S : TwistedSectors k G W) (g : G) :
    Representation k (Subgroup.centralizer ({g} : Set G)) (S.sector g) where
  toFun n := (S.ρ n).restrict fun x hx => by
    have h := S.map_sector g n
    rw [Subgroup.mem_centralizer_singleton_iff.1 n.2, mul_inv_cancel_right] at h
    exact h ▸ Submodule.mem_map_of_mem hx
  map_one' := by
    ext x
    simp only [LinearMap.coe_restrict_apply, OneMemClass.coe_one, map_one, Module.End.one_apply]
  map_mul' a b := by
    ext x
    simp only [LinearMap.coe_restrict_apply, Subgroup.coe_mul, map_mul, Module.End.mul_apply]

/-- The DHVW orbifold Hilbert space `H = ⊕_{g ∈ C} Inv_{N_g}(H_g)` for a finite group `G`,
realised without choosing the representatives `C` as the `G`-invariants `W^G` of the total space
`W = ⊕_g H_g`: taking the `H_g`-components at any set `C` of class representatives identifies
`W^G` with `⊕_{g ∈ C} Inv_{N_g}(H_g)`. The source allows any discrete `G`; finiteness is imposed
because for an infinite conjugacy class an invariant vector of the direct sum has no component
in that class, so `W^G` would drop its summand `Inv_{N_g}(H_g)`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, eq. (5.6).
Catalogue: qt-con-orbifold-hilbert-space-dhvw-construction. -/
def hilbertSpace [Finite G] (S : TwistedSectors k G W) : Submodule k W :=
  S.ρ.invariants

/-- The twisted `A₀`-module `[φ^a_g]`: the multiplicity space `Hom_{N_g}(R^a_g, H_g)` of an
`N_g`-representation `R^a_g` in the `g`-twisted sector, so that `H_g = ⊕_a [φ^a_g] ⊗ R^a_g`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (5.33).
Catalogue: qt-def-twisted-module-of-a-vertex-operator-algebra. -/
def twistedModule (S : TwistedSectors k G W) (g : G) {R : Type*} [AddCommGroup R] [Module k R]
    (σ : Representation k (Subgroup.centralizer ({g} : Set G)) R) :
    Submodule k (R →ₗ[k] S.sector g) :=
  Representation.multiplicitySpace σ (S.sectorRep g)

end TwistedSectors

end Orbifold

namespace ConjClasses

variable {G : Type*} [Group G]

/-- The selection rule of the three-point coupling: the classes `C_C` into which the twisted
sectors of `C_A` and `C_B` can fuse, the classes of `g₁ g₂` with `g₁ ∈ C_A`, `g₂ ∈ C_B`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §5.1.4, eq. (5.17).
Catalogue: qt-con-three-point-coupling-of-twisted-sectors-and-the-conjugacy-cl. -/
def fusionClasses (A B : ConjClasses G) : Set (ConjClasses G) :=
  {C | ∃ g₁ g₂, ConjClasses.mk g₁ = A ∧ ConjClasses.mk g₂ = B ∧ ConjClasses.mk (g₁ * g₂) = C}

/-- The set `I` of possible interactions: triples `(g₁, g₂, g₃) ∈ C_A × C_B × C_C` with
`g₁ g₂ = g₃`, with `G` acting by simultaneous conjugation; its orbits `I^(i)` are
`MulAction.orbitRel.Quotient (ConjAct G) (interactionSet A B C)`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, eq. (5.18).
Catalogue: qt-def-set-of-possible-three-point-interactions-i-and-its-g-orbits. -/
def interactionSet (A B C : ConjClasses G) : SubMulAction (ConjAct G) (G × G × G) where
  carrier := {x | ConjClasses.mk x.1 = A ∧ ConjClasses.mk x.2.1 = B ∧ ConjClasses.mk x.2.2 = C ∧
    x.1 * x.2.1 = x.2.2}
  smul_mem' c x hx := by
    have h (g : G) : ConjClasses.mk (c • g) = ConjClasses.mk g :=
      (mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨ConjAct.ofConjAct c, (ConjAct.smul_def c g).symm⟩)).symm
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hx
    exact ⟨(h x.1).trans h₁, (h x.2.1).trans h₂, (h x.2.2).trans h₃, by
      simpa only [Prod.smul_fst, Prod.smul_snd, smul_mul'] using congrArg (c • ·) h₄⟩

/-- The number of `G`-orbits (simultaneous conjugation) into which the set `I` of interactions
splits: the number of distinct three-point couplings, the count that eq. (5.19) prints as `N_ABC`.
It is kept as support for the selection rule only. It is not the structure constant of the class
algebra, which is the pair count `pairCount` (the class-sum constant of the centre of `k[G]`).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, eq. (5.19).
Catalogue: qt-def-class-algebra-of-a-finite-group. -/
def interactionCount [Finite G] (A B C : ConjClasses G) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (ConjAct G) (interactionSet A B C))

/-- `N_ABC`, the structure constant of the class algebra: the class-sum constant of the centre of
`k[G]`, `z_A z_B = Σ_C N_ABC z_C` with `z_A = Σ_{g ∈ C_A} g`. It is the number of pairs
`(g₁, g₂) ∈ C_A × C_B` with `g₁ g₂ = g₃` (the product convention of `interactionSet`) for a fixed
`g₃ ∈ C_C`, here the representative `Quotient.out C`. The count does not depend on the choice of
`g₃`: conjugation by `u` carries the pairs over `g₃` onto the pairs over `u g₃ u⁻¹`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, eq. (5.19).
Catalogue: qt-def-class-algebra-of-a-finite-group. -/
def pairCount [Finite G] (A B C : ConjClasses G) : ℕ :=
  Nat.card {p : G × G // ConjClasses.mk p.1 = A ∧ ConjClasses.mk p.2 = B ∧
    p.1 * p.2 = Quotient.out C}

variable (k : Type*) [CommSemiring k] [Fintype G] [DecidableEq G]

/-- The product of the class algebra, on the free module with basis `φ_A` (`Pi.single A 1`) over
the conjugacy classes: `φ_A × φ_B = Σ_C N_ABC φ_C`, extended bilinearly, with `N_ABC` the
class-sum structure constant `pairCount`. Under `φ_A ↦ z_A` this is the product of the class sums
in the centre of `k[G]`; it is associative and commutative.
Remark: the `N_ABC` that eq. (5.19) prints is the orbit count `interactionCount`, which differs
from the class-sum constant, and the product built on it is not associative. In `S₃`, with `T` the
class of the reflections and `R` that of the rotations, the class sums give
`z_T z_T = 3 z_1 + 3 z_R` where the orbit counts give `φ_1 + φ_R`, and the orbit counts give
`(φ_T φ_T) φ_R = φ_1 + 2 φ_R` but `φ_T (φ_T φ_R) = φ_1 + φ_R`
(`classAlgebraMul_dihedralGroup_three_not_assoc`, a statement about `interactionCount`).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, eq. (5.19).
Catalogue: qt-def-class-algebra-of-a-finite-group. -/
def classAlgebraMul :
    (ConjClasses G → k) →ₗ[k] (ConjClasses G → k) →ₗ[k] (ConjClasses G → k) :=
  ∑ A, ∑ B, ((LinearMap.mul k k).compl₁₂ (LinearMap.proj A) (LinearMap.proj B)).compr₂
    (LinearMap.toSpanSingleton k _ fun C => (pairCount A B C : k))

end ConjClasses
