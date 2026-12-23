import Canon.KLR.Grading
import Canon.KLR.Flip
import Canon.Lemmas.KLR.Flip
import Canon.GradedModule.Shift
import Canon.Lemmas.GradedModule.Examples
import Canon.Lemmas.GradedModule.Internal

/-!
# The duality of graded projective modules over the algebras `R(ν)`

For a graded left module `P` over the Khovanov–Lauda–Rouquier algebra `R(ν)`, the module
`HOM(P, R(ν))` of all sums of homogeneous `R(ν)`-linear maps `P → R(ν)` is a graded right
module; twisting the action by the antiinvolution `ψ` makes it a graded left module, the dual
`KLRAlgebra.projectiveDual c Q ν P` of `P`. A module is self-dual when it is isomorphic to its
dual by a degree-preserving isomorphism.

The construction is carried out for any graded ring with a degree-preserving antiautomorphism
in `GradedModuleCatB.dual`.

## Main definitions

* `KLRAlgebra.projectiveDual c Q ν P`: the dual `HOM(P, R(ν))^ψ` of a graded `R(ν)`-module.
* `KLRAlgebra.IsSelfDual c Q ν P`: `P` is isomorphic to its dual.
-/

universe u v w

open CategoryTheory MulOpposite

namespace GradedModuleCatB

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- The additive group of the `A`-linear maps `P → A` that raise degrees by `d`: they send the
component of degree `n` of `P` into the component of degree `n + d` of `A`. -/
def homDeg (P : GradedModuleCatB 𝒜) (d : ℤ) : AddSubgroup (P →ₗ[A] A) where
  carrier := {f | ∀ (n : ℤ) (x : P), x ∈ P.deg n → f x ∈ 𝒜 (n + d)}
  add_mem' hf hg n x hx := add_mem (hf n x hx) (hg n x hx)
  zero_mem' _ _ _ := zero_mem _
  neg_mem' hf n x hx := neg_mem (hf n x hx)

/-- The action of `a` on a linear map `f : P → A` twisted by an antiautomorphism `ψ` of `A`,
given as the ring homomorphism `φ = op ∘ ψ` to the opposite ring: the map `p ↦ f(p) * ψ(a)`. -/
def dualSMul (φ : A →+* Aᵐᵒᵖ) {P : GradedModuleCatB 𝒜} (a : A) (f : P →ₗ[A] A) : P →ₗ[A] A :=
  (LinearMap.toSpanSingleton A A (φ a).unop).comp f

theorem dualSMul_apply (φ : A →+* Aᵐᵒᵖ) {P : GradedModuleCatB 𝒜} (a : A) (f : P →ₗ[A] A)
    (p : P) : dualSMul φ a f p = f p * (φ a).unop := by
  simp [dualSMul, LinearMap.toSpanSingleton_apply]

theorem dualSMul_mem_homDeg (φ : A →+* Aᵐᵒᵖ)
    (hφ : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → (φ a).unop ∈ 𝒜 m) {P : GradedModuleCatB 𝒜} {i d : ℤ}
    {a : A} {f : P →ₗ[A] A} (ha : a ∈ 𝒜 i) (hf : f ∈ homDeg P d) :
    dualSMul φ a f ∈ homDeg P (i + d) := by
  intro n x hx
  rw [dualSMul_apply]
  have h := SetLike.mul_mem_graded (hf n x hx) (hφ i a ha)
  have e : n + d + i = n + (i + d) := by ring
  exact e ▸ h

theorem dualSMul_mem (φ : A →+* Aᵐᵒᵖ) (hφ : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → (φ a).unop ∈ 𝒜 m)
    {P : GradedModuleCatB 𝒜} (a : A) {f : P →ₗ[A] A} (hf : f ∈ ⨆ d, homDeg P d) :
    dualSMul φ a f ∈ ⨆ d, homDeg P d := by
  classical
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero =>
    have : dualSMul φ 0 f = 0 := LinearMap.ext fun p => by simp [dualSMul_apply]
    rw [this]
    exact zero_mem _
  | homogeneous a =>
    rename_i i
    refine AddSubgroup.iSup_induction (homDeg P)
      (C := fun g => dualSMul φ (a : A) g ∈ ⨆ d, homDeg P d) hf ?_ ?_ ?_
    · intro d g hg
      exact AddSubgroup.mem_iSup_of_mem (i + d) (dualSMul_mem_homDeg φ hφ a.2 hg)
    · have : dualSMul φ (a : A) (0 : P →ₗ[A] A) = 0 :=
        LinearMap.ext fun p => by simp [dualSMul_apply]
      rw [this]
      exact zero_mem _
    · intro g g' hg hg'
      have : dualSMul φ (a : A) (g + g') = dualSMul φ a g + dualSMul φ a g' :=
        LinearMap.ext fun p => by simp [dualSMul_apply, add_mul]
      rw [this]
      exact add_mem hg hg'
  | add a b ha hb =>
    have : dualSMul φ (a + b) f = dualSMul φ a f + dualSMul φ b f :=
      LinearMap.ext fun p => by simp [dualSMul_apply, mul_add]
    rw [this]
    exact add_mem ha hb

/-- The module structure of the dual on the sums of homogeneous linear maps `P → A`:
`(a • f)(p) = f(p) * ψ(a)`. -/
@[reducible]
def dualModule (φ : A →+* Aᵐᵒᵖ) (hφ : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → (φ a).unop ∈ 𝒜 m)
    (P : GradedModuleCatB 𝒜) : Module A ↥(⨆ d, homDeg P d) where
  smul a f := ⟨dualSMul φ a f.1, dualSMul_mem φ hφ a f.2⟩
  one_smul f := Subtype.ext (LinearMap.ext fun p => by
    change dualSMul φ 1 f.1 p = f.1 p
    simp [dualSMul_apply])
  mul_smul a b f := Subtype.ext (LinearMap.ext fun p => by
    change dualSMul φ (a * b) f.1 p = dualSMul φ a (dualSMul φ b f.1) p
    simp [dualSMul_apply, mul_assoc])
  smul_zero a := Subtype.ext (LinearMap.ext fun p => by
    change dualSMul φ a 0 p = 0
    simp [dualSMul_apply])
  smul_add a f g := Subtype.ext (LinearMap.ext fun p => by
    change dualSMul φ a (f.1 + g.1) p = dualSMul φ a f.1 p + dualSMul φ a g.1 p
    simp [dualSMul_apply, add_mul])
  add_smul a b f := Subtype.ext (LinearMap.ext fun p => by
    change dualSMul φ (a + b) f.1 p = dualSMul φ a f.1 p + dualSMul φ b f.1 p
    simp [dualSMul_apply, mul_add])
  zero_smul f := Subtype.ext (LinearMap.ext fun p => by
    change dualSMul φ 0 f.1 p = 0
    simp [dualSMul_apply])

/-- The sums of homogeneous linear maps `P → A` are the internal direct sum of the groups of
maps that raise degrees by `d`. -/
theorem dual_isInternal (P : GradedModuleCatB 𝒜) :
    DirectSum.IsInternal fun d => (homDeg P d).addSubgroupOf (⨆ d, homDeg P d) := by
  classical
  rw [GradedModule.isInternal_addSubgroup_iff]
  have hind : iSupIndep fun m => AddSubgroup.ofClass (𝒜 m) :=
    ((GradedModule.isInternal_addSubgroup_iff _).1 (GradedModule.isInternal_of_coe_eq
      (fun _ => rfl) (DirectSum.Decomposition.isInternal 𝒜))).1
  constructor
  · intro d
    rw [disjoint_iff_inf_le]
    rintro ⟨f, hfS⟩ ⟨hd, hsup⟩
    have hd' : f ∈ homDeg P d := hd
    let T : AddSubgroup ↥(⨆ d, homDeg P d) :=
      { carrier := {g | ∀ (n : ℤ) (x : P), x ∈ P.deg n →
          g.1 x ∈ ⨆ m, ⨆ (_ : m ≠ n + d), AddSubgroup.ofClass (𝒜 m)}
        add_mem' := fun hf hg n x hx => add_mem (hf n x hx) (hg n x hx)
        zero_mem' := fun _ _ _ => zero_mem _
        neg_mem' := fun hf n x hx => neg_mem (hf n x hx) }
    have hle : (⨆ j, ⨆ (_ : j ≠ d), (homDeg P j).addSubgroupOf (⨆ d, homDeg P d)) ≤ T := by
      refine iSup₂_le fun j hj g hg n x hx => ?_
      have h1 : g.1 x ∈ 𝒜 (n + j) := hg n x hx
      have hne : n + j ≠ n + d := fun h => hj (add_left_cancel h)
      exact (le_iSup₂ (f := fun m (_ : m ≠ n + d) => AddSubgroup.ofClass (𝒜 m)) (n + j) hne) h1
    have hT := hle hsup
    have hzero : ∀ (n : ℤ) (x : P), x ∈ P.deg n → f x = 0 := fun n x hx => by
      have h2 := (hind (n + d)).le_bot
        (show f x ∈ AddSubgroup.ofClass (𝒜 (n + d)) ⊓
          ⨆ m, ⨆ (_ : m ≠ n + d), AddSubgroup.ofClass (𝒜 m) from ⟨hd' n x hx, hT n x hx⟩)
      simpa using h2
    have hf0 : f = 0 := by
      refine LinearMap.ext fun p => ?_
      have hp : p ∈ ⨆ n, P.deg n := by rw [iSup_deg]; exact AddSubgroup.mem_top p
      refine AddSubgroup.iSup_induction P.deg (C := fun p => f p = 0) hp ?_ ?_ ?_
      · exact fun n x hx => hzero n x hx
      · exact map_zero f
      · intro x y hx hy
        rw [map_add, hx, hy, add_zero]
    exact (AddSubgroup.mem_bot).2 (Subtype.ext hf0)
  · rw [eq_top_iff]
    rintro ⟨f, hf⟩ -
    refine AddSubgroup.iSup_induction' (homDeg P)
      (C := fun g hg => (⟨g, hg⟩ : ↥(⨆ d, homDeg P d)) ∈
        ⨆ d, (homDeg P d).addSubgroupOf (⨆ d, homDeg P d)) ?_ ?_ ?_ hf
    · intro d g hg
      exact AddSubgroup.mem_iSup_of_mem d (show g ∈ homDeg P d from hg)
    · exact zero_mem _
    · intro x y hx hy hx' hy'
      exact add_mem hx' hy'

/-- The graded dual `HOM_A(P, A)^ψ` of a graded left module `P` over a graded ring `A` with an
antiautomorphism `ψ` that preserves degrees, given as the ring homomorphism `φ = op ∘ ψ` from
`A` to its opposite ring. Its elements are the sums of homogeneous `A`-linear maps `P → A`, its
component of degree `d` consists of the maps that raise degrees by `d`, and `a` acts on `f` by
`(a • f)(p) = f(p) * ψ(a)`. -/
def dual (φ : A →+* Aᵐᵒᵖ) (hφ : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → (φ a).unop ∈ 𝒜 m)
    (P : GradedModuleCatB 𝒜) : GradedModuleCatB 𝒜 where
  carrier := ↥(⨆ d, homDeg P d)
  isAddCommGroup := inferInstance
  isModule := dualModule φ hφ P
  deg d := (homDeg P d).addSubgroupOf (⨆ d, homDeg P d)
  isInternal := dual_isInternal P
  smul_mem ha hf := dualSMul_mem_homDeg φ hφ ha hf

end GradedModuleCatB

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]
  [hc : Fact (∀ i j, c i j = c j i)] (ν : Multiset I)

/-- The antiinvolution `ψ` of `R(ν)` as a ring homomorphism to the opposite ring. -/
noncomputable def psiOp : KLRAlgebra Q ν →+* (KLRAlgebra Q ν)ᵐᵒᵖ :=
  (lift Q (flipGen Q ν) (flipGen_rel Q ν)).toRingHom

omit [Fact (IsHomogeneous c Q)] in
theorem psiOp_mem_grading (m : ℤ) (a : KLRAlgebra Q ν) (ha : a ∈ grading c Q ν m) :
    (psiOp Q ν a).unop ∈ grading c Q ν m :=
  psi_mem_grading Q c hc.out ha

/-- The dual `P̄ = HOM(P, R(ν))^ψ` of a graded left `R(ν)`-module `P`, the duality of graded
projective modules: the graded module of the sums of homogeneous `R(ν)`-linear maps
`P → R(ν)`, made a left module through the antiinvolution `ψ` that flips diagrams,
`(a • f)(p) = f(p) * ψ(a)`. Its component of degree `d` consists of the maps that raise degrees
by `d`. On finitely generated graded projective modules this is the object map of the
contravariant self-equivalence of Khovanov and Lauda, which fixes each `P_i = R(ν) 1_i` and
inverts grading shifts. It is not the vector space dual of a finite-dimensional module.

See more: khovanov-lauda-i p.26
Convention: the component of degree `d` consists of the maps raising degrees by `d`, the grading of `HOM` for which the dual of `P_i{a}` is `P_i{-a}` as the source states; the form `c` is symmetric, so that `ψ` preserves degrees; `P` is any graded module, projective or not. -/
noncomputable def projectiveDual (P : GradedModuleCatB (grading c Q ν)) :
    GradedModuleCatB (grading c Q ν) :=
  GradedModuleCatB.dual (psiOp Q ν) (psiOp_mem_grading c Q ν) P

/-- A graded `R(ν)`-module is self-dual when it is isomorphic, by an isomorphism that preserves
degrees, to its dual `HOM(P, R(ν))^ψ`. -/
def IsSelfDual (P : GradedModuleCatB (grading c Q ν)) : Prop :=
  Nonempty (P ≅ projectiveDual c Q ν P)

end KLRAlgebra
