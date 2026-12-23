/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.KroneckerProduct
import Canon.KTheory.TwistedPullback
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Topology.LocalAtTarget

/-!
# Exterior products and open embeddings in twisted `K`-theory

A pairing of twistings `τ₁` of `X₁` and `τ₂` of `X₂` with a twisting `τ` of `X` over a map
`X₁ × X₂ → X` is a map of frames and an identification of the tensor product of the Hilbert
spaces with that of `τ`.  For the product map it gives the exterior product of twisted classes;
as the algebras of sections have no unit, the product is characterised in an algebra with unit
that contains all three.  An open embedding of spaces over `X` gives the extension of sections
by zero.

## Main definitions

* `KTheory.CompactOperatorBundle.Pairing`: pairings of twistings.
* `KTheory.CompactOperatorBundle.Pairing.IsProduct`: exterior products of classes.
* `KTheory.CompactOperatorBundle.extendByZero`: extension by zero along an open embedding.
* `KTheory.CompactOperatorBundle.pushOpen`: the induced map of `K`-groups.
-/

noncomputable section

open Topology

namespace KTheory.CompactOperatorBundle

section pairing

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]

/-- A **pairing** of twistings `τ₁` and `τ₂` with a twisting `τ` over an equivariant map
`f : X₁ × X₂ → X`: an isomorphism of the exterior product of the bundles of algebras with the
pull-back of that of `τ`.  These are exactly the isomorphisms of the exterior tensor product of the
bundles of algebras with the pull-back (`KTheory.CompactOperatorBundle.isTensorIso_iff`).  It is a
bilinear map `tensor` that identifies `H` with the Hilbert tensor product of `H₁` and `H₂` (it
multiplies inner products and has dense span), and a continuous equivariant map of frames over `f`
that takes `(p u, q v)` to `frame (p, q) (u ⊗ v)`.

See more: teleman-five-lectures-tft p.11
Convention: the maps `left T = T ⊗ 1` and `right T = 1 ⊗ T` of the operators are recorded with the tensor product, which determines them as its span is dense. -/
structure Pairing (τ₁ : CompactOperatorBundle G X₁ H₁ P₁) (τ₂ : CompactOperatorBundle G X₂ H₂ P₂)
    (τ : CompactOperatorBundle G X H P) (f : EquivariantMap G (X₁ × X₂) X) where
  /-- The tensor product of vectors. -/
  tensor : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H
  /-- It multiplies inner products. -/
  inner_tensor : ∀ v v' w w',
    inner ℂ (tensor v w) (tensor v' w') = inner ℂ v v' * inner ℂ w w'
  /-- The span of the tensors is dense. -/
  dense_tensor :
    (Submodule.span ℂ (Set.range fun q : H₁ × H₂ => tensor q.1 q.2)).topologicalClosure = ⊤
  /-- The operator `T ⊗ 1`. -/
  left : (H₁ →L[ℂ] H₁) →ₐ[ℂ] (H →L[ℂ] H)
  /-- `T ⊗ 1` takes `v ⊗ w` to `T v ⊗ w`. -/
  left_tensor : ∀ T v w, left T (tensor v w) = tensor (T v) w
  /-- The operator `1 ⊗ T`. -/
  right : (H₂ →L[ℂ] H₂) →ₐ[ℂ] (H →L[ℂ] H)
  /-- `1 ⊗ T` takes `v ⊗ w` to `v ⊗ T w`. -/
  right_tensor : ∀ T v w, right T (tensor v w) = tensor v (T w)
  /-- The product of two frames. -/
  frame : P₁ → P₂ → P
  /-- The product of frames is continuous. -/
  continuous_frame : Continuous fun q : P₁ × P₂ => frame q.1 q.2
  /-- It lies over `f`. -/
  proj_frame : ∀ p q, τ.proj (frame p q) = f.1 (τ₁.proj p, τ₂.proj q)
  /-- It is equivariant. -/
  frame_smul : ∀ (g : G) p q, frame (g • p) (g • q) = g • frame p q
  /-- Moving a frame by `u` moves the product by `u ⊗ 1`. -/
  frame_act_left : ∀ p q (u : unitary (H₁ →L[ℂ] H₁)), ∃ w : unitary (H →L[ℂ] H),
    (w : H →L[ℂ] H) = left (u : H₁ →L[ℂ] H₁) ∧ frame (τ₁.act p u) q = τ.act (frame p q) w
  /-- Moving a frame by `v` moves the product by `1 ⊗ v`. -/
  frame_act_right : ∀ p q (v : unitary (H₂ →L[ℂ] H₂)), ∃ w : unitary (H →L[ℂ] H),
    (w : H →L[ℂ] H) = right (v : H₂ →L[ℂ] H₂) ∧ frame p (τ₂.act q v) = τ.act (frame p q) w

namespace Pairing

variable {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}

/-- Two operators of the target that agree on the tensors are equal. -/
theorem ext_of_tensor (μ : Pairing τ₁ τ₂ τ f) {A B : H →L[ℂ] H}
    (h : ∀ v w, A (μ.tensor v w) = B (μ.tensor v w)) : A = B :=
  ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.2 μ.dense_tensor)
    (Set.forall_mem_range.2 fun q => h q.1 q.2)

/-- `T ⊗ 1` and `1 ⊗ T'` commute. -/
theorem commute_left_right (μ : Pairing τ₁ τ₂ τ f) (T : H₁ →L[ℂ] H₁) (T' : H₂ →L[ℂ] H₂) :
    Commute (μ.left T) (μ.right T') :=
  μ.ext_of_tensor fun v w => by
    simp only [mul_apply_eq_comp, μ.left_tensor, μ.right_tensor]

variable (H τ₁ τ₂) in
/-- Triples of a section with unit of each of two twistings and a family of operators on pairs of
frames: the algebra in which exterior products are compared. -/
abbrev Ambient : Type _ :=
  Unitization ℂ τ₁.sectionAlgebra × Unitization ℂ τ₂.sectionAlgebra × (P₁ → P₂ → H →L[ℂ] H)

variable (μ : Pairing τ₁ τ₂ τ f)

/-- A section of the first twisting in the ambient algebra, acting as `a ⊗ 1`. -/
def ofLeft : τ₁.sectionAlgebra →ₙₐ[ℂ] Ambient H τ₁ τ₂ where
  toFun a := ((a : Unitization ℂ τ₁.sectionAlgebra), 0, fun p _ => μ.left (a.1 p))
  map_smul' c a := Prod.ext (Unitization.inr_smul ℂ c a) (Prod.ext (smul_zero c).symm
    (funext fun p => funext fun _ => map_smul μ.left c (a.1 p)))
  map_zero' := Prod.ext (Unitization.inr_zero ℂ) (Prod.ext rfl
    (funext fun _ => funext fun _ => map_zero μ.left))
  map_add' a a' := Prod.ext (Unitization.inr_add ℂ a a') (Prod.ext (add_zero 0).symm
    (funext fun p => funext fun _ => map_add μ.left (a.1 p) (a'.1 p)))
  map_mul' a a' := Prod.ext (Unitization.inr_mul ℂ a a') (Prod.ext (zero_mul 0).symm
    (funext fun p => funext fun _ => map_mul μ.left (a.1 p) (a'.1 p)))

/-- A section of the second twisting in the ambient algebra, acting as `1 ⊗ b`. -/
def ofRight : τ₂.sectionAlgebra →ₙₐ[ℂ] Ambient H τ₁ τ₂ where
  toFun b := (0, (b : Unitization ℂ τ₂.sectionAlgebra), fun _ q => μ.right (b.1 q))
  map_smul' c b := Prod.ext (smul_zero c).symm (Prod.ext (Unitization.inr_smul ℂ c b)
    (funext fun _ => funext fun q => map_smul μ.right c (b.1 q)))
  map_zero' := Prod.ext rfl (Prod.ext (Unitization.inr_zero ℂ)
    (funext fun _ => funext fun _ => map_zero μ.right))
  map_add' b b' := Prod.ext (add_zero 0).symm (Prod.ext (Unitization.inr_add ℂ b b')
    (funext fun _ => funext fun q => map_add μ.right (b.1 q) (b'.1 q)))
  map_mul' b b' := Prod.ext (zero_mul 0).symm (Prod.ext (Unitization.inr_mul ℂ b b')
    (funext fun _ => funext fun q => map_mul μ.right (b.1 q) (b'.1 q)))

/-- A section of the target twisting in the ambient algebra, read on the products of frames. -/
def ofTarget : τ.sectionAlgebra →ₙₐ[ℂ] Ambient H τ₁ τ₂ where
  toFun c := (0, 0, fun p q => c.1 (μ.frame p q))
  map_smul' c _ := Prod.ext (smul_zero c).symm (Prod.ext (smul_zero c).symm rfl)
  map_zero' := rfl
  map_add' _ _ := Prod.ext (add_zero 0).symm (Prod.ext (add_zero 0).symm rfl)
  map_mul' _ _ := Prod.ext (zero_mul 0).symm (Prod.ext (zero_mul 0).symm rfl)

/-- The algebra generated by the unit and the sections of the three twistings. -/
def productAlgebra : Subalgebra ℂ (Ambient H τ₁ τ₂) :=
  (Unitization.lift μ.ofLeft).range ⊔ (Unitization.lift μ.ofRight).range ⊔
    (Unitization.lift μ.ofTarget).range

variable (H τ₁ τ₂) in
/-- The translation by `g` of the ambient algebra. -/
def ambientAction (g : G) : Ambient H τ₁ τ₂ →ₐ[ℂ] Ambient H τ₁ τ₂ where
  toFun x := (τ₁.action g x.1, τ₂.action g x.2.1, fun p q => x.2.2 (g⁻¹ • p) (g⁻¹ • q))
  map_one' := Prod.ext (map_one _) (Prod.ext (map_one _) rfl)
  map_mul' _ _ := Prod.ext (map_mul _ _ _) (Prod.ext (map_mul _ _ _) rfl)
  map_zero' := Prod.ext (map_zero _) (Prod.ext (map_zero _) rfl)
  map_add' _ _ := Prod.ext (map_add _ _ _) (Prod.ext (map_add _ _ _) rfl)
  commutes' c := Prod.ext ((τ₁.action g).commutes c) (Prod.ext ((τ₂.action g).commutes c) rfl)

/-- The translation commutes with the inclusion of the first sections. -/
theorem ambientAction_comp_left (g : G) :
    (ambientAction H τ₁ τ₂ g).comp (Unitization.lift μ.ofLeft) =
      (Unitization.lift μ.ofLeft).comp (τ₁.action g) := by
  refine Unitization.algHom_ext'' fun a => ?_
  simp only [AlgHom.comp_apply, action, MonoidHom.coe_mk, OneHom.coe_mk, Unitization.lift_apply,
    NonUnitalAlgHom.toAlgHom_apply, Unitization.fst_inr, map_zero, Unitization.snd_inr, zero_add,
    NonUnitalAlgHom.comp_apply, Unitization.inrNonUnitalAlgHom_toFun]
  refine Prod.ext ?_ (Prod.ext (map_zero (τ₂.action g)) rfl)
  simp [ambientAction, ofLeft, action]

/-- The translation commutes with the inclusion of the second sections. -/
theorem ambientAction_comp_right (g : G) :
    (ambientAction H τ₁ τ₂ g).comp (Unitization.lift μ.ofRight) =
      (Unitization.lift μ.ofRight).comp (τ₂.action g) := by
  refine Unitization.algHom_ext'' fun a => ?_
  simp only [AlgHom.comp_apply, action, MonoidHom.coe_mk, OneHom.coe_mk, Unitization.lift_apply,
    NonUnitalAlgHom.toAlgHom_apply, Unitization.fst_inr, map_zero, Unitization.snd_inr, zero_add,
    NonUnitalAlgHom.comp_apply, Unitization.inrNonUnitalAlgHom_toFun]
  refine Prod.ext (map_zero (τ₁.action g)) (Prod.ext ?_ rfl)
  simp [ambientAction, ofRight, action]

/-- The translation commutes with the inclusion of the sections of the target. -/
theorem ambientAction_comp_target (g : G) :
    (ambientAction H τ₁ τ₂ g).comp (Unitization.lift μ.ofTarget) =
      (Unitization.lift μ.ofTarget).comp (τ.action g) := by
  refine Unitization.algHom_ext'' fun a => ?_
  simp only [AlgHom.comp_apply, action, MonoidHom.coe_mk, OneHom.coe_mk, Unitization.lift_apply,
    NonUnitalAlgHom.toAlgHom_apply, Unitization.fst_inr, map_zero, Unitization.snd_inr, zero_add,
    NonUnitalAlgHom.comp_apply, Unitization.inrNonUnitalAlgHom_toFun]
  refine Prod.ext (map_zero (τ₁.action g)) (Prod.ext (map_zero (τ₂.action g))
    (funext fun p => funext fun q => ?_))
  change a.1 (μ.frame (g⁻¹ • p) (g⁻¹ • q)) = a.1 (g⁻¹ • μ.frame p q)
  rw [μ.frame_smul]

/-- The translations preserve the algebra of products. -/
theorem map_productAlgebra_le (g : G) :
    μ.productAlgebra.map (ambientAction H τ₁ τ₂ g) ≤ μ.productAlgebra := by
  simp only [productAlgebra, Algebra.map_sup, ← AlgHom.range_comp]
  rw [μ.ambientAction_comp_left, μ.ambientAction_comp_right, μ.ambientAction_comp_target]
  exact sup_le_sup (sup_le_sup (AlgHom.range_comp_le_range _ _) (AlgHom.range_comp_le_range _ _))
    (AlgHom.range_comp_le_range _ _)

/-- The action of the group on the algebra of products. -/
def productAction : G →* (μ.productAlgebra →ₐ[ℂ] μ.productAlgebra) where
  toFun g := ((ambientAction H τ₁ τ₂ g).comp μ.productAlgebra.val).codRestrict _ fun x =>
    μ.map_productAlgebra_le g ⟨x.1, x.2, rfl⟩
  map_one' := AlgHom.ext fun x => Subtype.ext <| Prod.ext
    (DFunLike.congr_fun τ₁.action.map_one x.1.1) (Prod.ext
      (DFunLike.congr_fun τ₂.action.map_one x.1.2.1)
      (funext fun p => funext fun q => by
        change x.1.2.2 ((1 : G)⁻¹ • p) ((1 : G)⁻¹ • q) = x.1.2.2 p q
        rw [inv_one, one_smul, one_smul]))
  map_mul' g h := AlgHom.ext fun x => Subtype.ext <| Prod.ext
    (DFunLike.congr_fun (τ₁.action.map_mul g h) x.1.1) (Prod.ext
      (DFunLike.congr_fun (τ₂.action.map_mul g h) x.1.2.1)
      (funext fun p => funext fun q => by
        change x.1.2.2 ((g * h)⁻¹ • p) ((g * h)⁻¹ • q) =
          x.1.2.2 (h⁻¹ • g⁻¹ • p) (h⁻¹ • g⁻¹ • q)
        rw [mul_inv_rev, mul_smul, mul_smul]))

/-- The sections of the target with a unit, in the algebra of products. -/
def targetMap : Unitization ℂ τ.sectionAlgebra →ₐ[ℂ] μ.productAlgebra :=
  (Unitization.lift μ.ofTarget).codRestrict _ fun x =>
    le_sup_right (a := (Unitization.lift μ.ofLeft).range ⊔ (Unitization.lift μ.ofRight).range)
      ⟨x, rfl⟩

/-- The sections of the target map equivariantly to the algebra of products. -/
theorem targetMap_action (g : G) (x : Unitization ℂ τ.sectionAlgebra) :
    μ.targetMap (τ.action g x) = μ.productAction g (μ.targetMap x) :=
  Subtype.ext (DFunLike.congr_fun (μ.ambientAction_comp_target g) x).symm

/-- The images of the two algebras of sections with a unit commute in the ambient algebra. -/
theorem commute_lift (x : Unitization ℂ τ₁.sectionAlgebra) (y : Unitization ℂ τ₂.sectionAlgebra) :
    Commute (Unitization.lift μ.ofLeft x) (Unitization.lift μ.ofRight y) := by
  have h : ∀ a b, Commute (μ.ofLeft a) (μ.ofRight b) := fun a b =>
    Prod.ext ((mul_zero _).trans (zero_mul _).symm) (Prod.ext ((zero_mul _).trans (mul_zero _).symm)
      (funext fun p => funext fun q => (μ.commute_left_right (a.1 p) (b.1 q)).eq))
  simp only [Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply]
  exact (Algebra.commute_algebraMap_left _ _).add_left
    ((Algebra.commute_algebraMap_right _ _).add_right (h _ _))

/-- `a ⊗ 1` and `1 ⊗ b` as commuting equivariant maps to the algebra of products. -/
def commutingMaps : CommutingMaps τ₁.action τ₂.action μ.productAction where
  left := (Unitization.lift μ.ofLeft).codRestrict _ fun x =>
    le_sup_left (b := (Unitization.lift μ.ofTarget).range)
      (le_sup_left (b := (Unitization.lift μ.ofRight).range) ⟨x, rfl⟩)
  right := (Unitization.lift μ.ofRight).codRestrict _ fun x =>
    le_sup_left (b := (Unitization.lift μ.ofTarget).range)
      (le_sup_right (a := (Unitization.lift μ.ofLeft).range) ⟨x, rfl⟩)
  left_comm g x := Subtype.ext (DFunLike.congr_fun (μ.ambientAction_comp_left g) x).symm
  right_comm g x := Subtype.ext (DFunLike.congr_fun (μ.ambientAction_comp_right g) x).symm
  commute x y := Subtype.ext (μ.commute_lift x y)

/-- The class `z` is the **exterior product** of the classes `x` and `y`, for a pairing over a
homeomorphism `f` of `X₁ × X₂` with `X`: all three have rank zero, that is lie in the twisted
groups of `τ₁`, `τ₂` and `τ`, and `z` is the product of `x` and `y` in `K_0` of the algebra that a
unit and the sections `a ⊗ 1`, `1 ⊗ b` and `c` of the three twistings generate.  This is the usual
product for algebras without a unit: the algebra is the tensor product of the algebras of sections
of `τ₁` and `τ₂` with units adjoined, the sections of `τ` are an ideal in it, and their `K_0` is
the kernel of the two maps from that of the algebra to those of the factors.  Two classes have
exactly one product: `KTheory.CompactOperatorBundle.Pairing.exteriorProduct_eq_iff`.

See more: standard textbooks
Convention: for a map `f` that is no homeomorphism nothing is a product; as frames of `τ` are products of frames moved by unitaries, its sections embed as an ideal in the algebra where the equation is read, which is `ℂ + Γ(τ₁) + Γ(τ₂) + Γ(τ)`, and `x`, `y` of rank zero have exactly one product `z`. -/
structure IsProduct (x : equivariantK0 τ₁.action) (y : equivariantK0 τ₂.action)
    (z : equivariantK0 τ.action) : Prop where
  /-- The pairing is over a homeomorphism of the product of the two spaces. -/
  isHomeomorph : IsHomeomorph f.1
  /-- The first factor has rank zero. -/
  augmentation_left : τ₁.augmentation x = 0
  /-- The second factor has rank zero. -/
  augmentation_right : τ₂.augmentation y = 0
  /-- The product has rank zero. -/
  augmentation_product : τ.augmentation z = 0
  /-- In the algebra of products the class is the product of the factors. -/
  map_eq_cross :
    equivariantK0.map μ.targetMap μ.targetMap_action z = equivariantK0.cross μ.commutingMaps x y

end Pairing

end pairing

section openEmbedding

variable {G X Y Z H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] [T2Space Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
  (a : EquivariantMap G Y X) (b : EquivariantMap G Z X) (j : EquivariantMap G Y Z)
  (hab : ∀ y, b.1 (j.1 y) = a.1 y) (hj : IsOpenEmbedding j.1)

/-- The map of frames over an equivariant map over `X`. -/
def frameMap : τ.PullbackFrames a → τ.PullbackFrames b :=
  fun q => ⟨(j.1 q.1.1, q.1.2), (hab q.1.1).trans q.2⟩

omit [ContinuousSMul G Y] [ContinuousSMul G Z] [T2Space Z] in
include hj in
/-- Over an open embedding the map of frames is an open embedding. -/
theorem isOpenEmbedding_frameMap : IsOpenEmbedding (τ.frameMap a b j hab) := by
  have h : IsOpenEmbedding (Prod.map j.1 (id : P → P)) := hj.prodMap IsOpenEmbedding.id
  have e : (Prod.map j.1 (id : P → P)) ⁻¹' (τ.pullbackSet b : Set (Z × P)) =
      (τ.pullbackSet a : Set (Y × P)) := Set.ext fun q => by
    exact ⟨fun hq => (hab q.1).symm.trans hq, fun hq => (hab q.1).trans hq⟩
  exact (Set.restrictPreimage_isOpenEmbedding (τ.pullbackSet b : Set (Z × P)) h).comp
    (Homeomorph.setCongr e.symm).isOpenEmbedding

include hj in
/-- A section extended by zero is a section. -/
theorem isSection_extend (s : (τ.pullback a).sectionAlgebra) :
    (τ.pullback b).IsSection (Function.extend (τ.frameMap a b j hab) s.1 0) := by
  have he := τ.isOpenEmbedding_frameMap a b j hab hj
  obtain ⟨hc, hk, hu, hv⟩ := s.2
  have out : ∀ r : τ.PullbackFrames b, (¬ ∃ q, τ.frameMap a b j hab q = r) →
      Function.extend (τ.frameMap a b j hab) s.1 0 r = 0 := fun r hr =>
    Function.extend_apply' _ _ _ hr
  refine ⟨continuous_iff_continuousAt.2 fun r => ?_, fun r => ?_, fun r u => ?_, fun ε hε => ?_⟩
  · by_cases hr : ∃ q, τ.frameMap a b j hab q = r
    · obtain ⟨q, rfl⟩ := hr
      refine he.continuousAt_iff.1 ?_
      rw [Function.extend_comp he.injective]
      exact hc.continuousAt
    · rw [Metric.continuousAt_iff']
      intro ε hε
      obtain ⟨K, hK, hKε⟩ := hv ε hε
      have hclosed : IsClosed (j.1 '' K) := (hK.image j.1.continuous).isClosed
      have hrK : r.1.1 ∉ j.1 '' K := by
        rintro ⟨y, -, hy⟩
        exact hr ⟨⟨(y, r.1.2), ((hab y).symm.trans (congrArg b.1 hy)).trans r.2⟩,
          Subtype.ext (Prod.ext hy rfl)⟩
      filter_upwards [(continuous_fst.comp continuous_subtype_val).continuousAt.preimage_mem_nhds
        (hclosed.isOpen_compl.mem_nhds hrK)] with r' hr'
      rw [out r hr, dist_zero_right]
      by_cases h' : ∃ q, τ.frameMap a b j hab q = r'
      · obtain ⟨q, rfl⟩ := h'
        rw [he.injective.extend_apply]
        exact hKε q fun hq => hr' ⟨_, hq, rfl⟩
      · rw [out r' h', norm_zero]
        exact hε
  · by_cases hr : ∃ q, τ.frameMap a b j hab q = r
    · obtain ⟨q, rfl⟩ := hr
      rw [he.injective.extend_apply]
      exact hk q
    · rw [out r hr]
      exact isCompactOperator_zero
  · by_cases hr : ∃ q, τ.frameMap a b j hab q = r
    · obtain ⟨q, rfl⟩ := hr
      have hact : (τ.pullback b).act (τ.frameMap a b j hab q) u =
          τ.frameMap a b j hab ((τ.pullback a).act q u) := rfl
      rw [hact, he.injective.extend_apply, he.injective.extend_apply]
      exact hu q u
    · rw [out r hr, out _ ?_, mul_zero, zero_mul]
      rintro ⟨q, hq⟩
      refine hr ⟨(τ.pullback a).act q (star u), ?_⟩
      change (τ.pullback b).act (τ.frameMap a b j hab q) (star u) = r
      rw [hq, (τ.pullback b).act_mul, Unitary.mul_star_self, (τ.pullback b).act_one]
  · obtain ⟨K, hK, hKε⟩ := hv ε hε
    refine ⟨j.1 '' K, hK.image j.1.continuous, fun r hr => ?_⟩
    by_cases h : ∃ q, τ.frameMap a b j hab q = r
    · obtain ⟨q, rfl⟩ := h
      rw [he.injective.extend_apply]
      exact hKε q fun hq => hr ⟨_, hq, rfl⟩
    · rw [out r h, norm_zero]
      exact hε

/-- **Extension by zero** of sections along an open equivariant embedding `j : Y → Z` of spaces
over `X`, for the pull-backs of a twisting of `X`. It is the only section with the same values over
the open set that vanishes elsewhere (`KTheory.CompactOperatorBundle.extendByZero_eq_iff`), and the
extensions are the sections that vanish elsewhere
(`KTheory.CompactOperatorBundle.range_extendByZero`).

See more: standard textbooks -/
def extendByZero : (τ.pullback a).sectionAlgebra →ₙₐ[ℂ] (τ.pullback b).sectionAlgebra where
  toFun s := ⟨Function.extend (τ.frameMap a b j hab) s.1 0, τ.isSection_extend a b j hab hj s⟩
  map_smul' c s := Subtype.ext <| funext fun r => by
    by_cases h : ∃ q, τ.frameMap a b j hab q = r
    · obtain ⟨q, rfl⟩ := h
      simp [(τ.isOpenEmbedding_frameMap a b j hab hj).injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ h]
  map_zero' := Subtype.ext <| funext fun r => by
    by_cases h : ∃ q, τ.frameMap a b j hab q = r
    · obtain ⟨q, rfl⟩ := h
      simp [(τ.isOpenEmbedding_frameMap a b j hab hj).injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ h]
  map_add' s t := Subtype.ext <| funext fun r => by
    by_cases h : ∃ q, τ.frameMap a b j hab q = r
    · obtain ⟨q, rfl⟩ := h
      simp [(τ.isOpenEmbedding_frameMap a b j hab hj).injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ h]
  map_mul' s t := Subtype.ext <| funext fun r => by
    by_cases h : ∃ q, τ.frameMap a b j hab q = r
    · obtain ⟨q, rfl⟩ := h
      simp [(τ.isOpenEmbedding_frameMap a b j hab hj).injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ h]

/-- Extension by zero, with a unit adjoined. -/
def extendUnit :
    Unitization ℂ (τ.pullback a).sectionAlgebra →ₐ[ℂ] Unitization ℂ (τ.pullback b).sectionAlgebra :=
  Unitization.lift ((Unitization.inrNonUnitalAlgHom ℂ (τ.pullback b).sectionAlgebra).comp
    (τ.extendByZero a b j hab hj))

/-- Extension by zero commutes with the translations. -/
theorem extendUnit_action (g : G) (x : Unitization ℂ (τ.pullback a).sectionAlgebra) :
    τ.extendUnit a b j hab hj ((τ.pullback a).action g x) =
      (τ.pullback b).action g (τ.extendUnit a b j hab hj x) := by
  have key : ∀ s, τ.extendByZero a b j hab hj ((τ.pullback a).translate g s) =
      (τ.pullback b).translate g (τ.extendByZero a b j hab hj s) := fun s => by
    have he := τ.isOpenEmbedding_frameMap a b j hab hj
    have hg : ∀ (g : G) q, g • τ.frameMap a b j hab q = τ.frameMap a b j hab (g • q) :=
      fun g q => Subtype.ext (Prod.ext (j.2 g q.1.1).symm rfl)
    refine Subtype.ext (funext fun r => ?_)
    change Function.extend (τ.frameMap a b j hab) (fun q => s.1 (g⁻¹ • q)) 0 r =
      Function.extend (τ.frameMap a b j hab) s.1 0 (g⁻¹ • r)
    by_cases h : ∃ q, τ.frameMap a b j hab q = r
    · obtain ⟨q, rfl⟩ := h
      rw [hg, he.injective.extend_apply, he.injective.extend_apply]
    · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ ?_]
      · rfl
      · rintro ⟨q, hq⟩
        exact h ⟨g • q, by rw [← hg, hq, smul_inv_smul]⟩
  ext
  · simp [extendUnit, action, Unitization.algebraMap_eq_inl]
  · simp [extendUnit, action, Unitization.algebraMap_eq_inl, key]

/-- The **push-forward along an open embedding** of spaces over `X`: the homomorphism of `K_0` of
the sections with a unit adjoined induced by extension by zero. It takes twisted groups to twisted
groups (`KTheory.CompactOperatorBundle.pushOpen_mem_twistedK`). The push-forward along a composite
is the composite of the push-forwards (`KTheory.CompactOperatorBundle.pushOpen_pushOpen`), and
isotopic open embeddings over `X` have equal push-forwards on twisted groups
(`KTheory.CompactOperatorBundle.pushOpen_eq_of_isotopy`).

See more: standard textbooks
Convention: the map is given on all of `K_0` of the sections with a unit adjoined, where it fixes the scalar part; so it takes classes of rank zero, which form the twisted group, to classes of rank zero, and this restriction is the push-forward of twisted groups. -/
def pushOpen :
    equivariantK0 (τ.pullback a).action →+ equivariantK0 (τ.pullback b).action :=
  equivariantK0.map (τ.extendUnit a b j hab hj) (τ.extendUnit_action a b j hab hj)

end openEmbedding

end KTheory.CompactOperatorBundle
