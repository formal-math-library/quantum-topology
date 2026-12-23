/-
The laws of the composition of morphisms of marked surfaces.
-/
import Canon.Bordism.MarkedMorphismComp
import Canon.Lemmas.Bordism.ComponentOrthogonal
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.Bordism.MarkedWallIndex
import Canon.Lemmas.LinearAlgebra.LagrangianBaseChange
import Canon.Lemmas.LinearAlgebra.WallTripleIndexCocycle
import Canon.Lemmas.LinearAlgebra.WallTripleIndexRepeated
import Canon.Lemmas.Manifold.CompactCohomologyFinite

/-!
# The laws of the composition of morphisms of marked surfaces

The composition of morphisms of marked surfaces, `BordismB.MarkedSurface.Morphism.comp`, composes
the isotopy classes and adds the integers up to Wall's triple index of three subgroups of the
first cohomology of the last surface.  This file proves that the composition is associative,
that the morphism `(id, 0)` is a unit on both sides and that `(f⁻¹, -s)` is a two-sided inverse
of `(f, s)`.

The unit and inverse laws hold because the triple index vanishes when two of the three
subgroups agree.  Associativity is the cocycle identity of the triple index,
`σ(B, C, D) - σ(A, C, D) + σ(A, B, D) - σ(A, B, C) = 0`, for the four subgroups
`A = (h ∘ g ∘ f)_* L₁`, `B = (h ∘ g)_* L₂`, `C = h_* L₃` and `D = L₄` of the first cohomology
of the last surface, with the invariance `σ(h_* X, h_* Y, h_* Z) = σ(X, Y, Z)`.  The cocycle
identity holds for Lagrangian subspaces of a real vector space of finite dimension with an
alternating form: here the first cohomology of a compact surface is finitely generated, and a
Lagrangian subgroup is its own orthogonal for the cup product pairing, so that its real span is
a Lagrangian subspace.

## Main definitions

* `BordismB.MarkedSurface.Morphism.oneClass S`: the class of the identity;
  `BordismB.MarkedSurface.Morphism.invClass c`: the inverse of an isotopy class.
* `BordismB.MarkedSurface.Morphism.id S`: the identity morphism `(id, 0)`;
  `BordismB.MarkedSurface.Morphism.inv f`: the inverse `(f⁻¹, -s)` of a morphism `(f, s)`.

## Main results

* `BordismB.MarkedSurface.Morphism.compClass_assoc`, `oneClass_compClass`, `compClass_oneClass`,
  `invClass_compClass`, `compClass_invClass`: the isotopy classes form a groupoid.
* `BordismB.MarkedSurface.Morphism.push_compClass`, `push_oneClass`: the subgroup `c_* L` is
  carried along composites.
* `BordismB.MarkedSurface.Morphism.id_comp`, `comp_id`, `inv_comp`, `comp_inv`, `comp_assoc`:
  the laws of the composition of morphisms of marked surfaces.
-/

open scoped Manifold ContDiff TensorProduct
open AlgebraicTopology

noncomputable section

namespace BordismB.MarkedSurface

variable {S₁ S₂ S₃ S₄ : MarkedSurface}

namespace Morphism

/-! ### Isotopy classes -/

/-- The composition of isotopy classes of diffeomorphisms of marked surfaces is associative. -/
theorem compClass_assoc (e : Quot (Isotopic (S₁ := S₃) (S₂ := S₄)))
    (d : Quot (Isotopic (S₁ := S₂) (S₂ := S₃))) (c : Quot (Isotopic (S₁ := S₁) (S₂ := S₂))) :
    compClass (compClass e d) c = compClass e (compClass d c) := by
  induction e using Quot.ind with | mk h => ?_
  induction d using Quot.ind with | mk g => ?_
  induction c using Quot.ind with | mk f => ?_
  rfl

/-- The isotopy class of the identity of a marked surface. -/
def oneClass (S : MarkedSurface) : Quot (Isotopic (S₁ := S) (S₂ := S)) :=
  Quot.mk _ ⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞, isMarkedDiffeo_refl S⟩

/-- The class of the identity is a left unit for the composition of isotopy classes. -/
theorem oneClass_compClass (c : Quot (Isotopic (S₁ := S₁) (S₂ := S₂))) :
    compClass (oneClass S₂) c = c := by
  induction c using Quot.ind with | mk f => ?_
  rfl

/-- The class of the identity is a right unit for the composition of isotopy classes. -/
theorem compClass_oneClass (c : Quot (Isotopic (S₁ := S₁) (S₂ := S₂))) :
    compClass c (oneClass S₁) = c := by
  induction c using Quot.ind with | mk f => ?_
  rfl

/-- The inverse of an isotopy class of diffeomorphisms of marked surfaces: the class of the
inverse of a diffeomorphism of the class. -/
def invClass (c : Quot (Isotopic (S₁ := S₁) (S₂ := S₂))) : Quot (Isotopic (S₁ := S₂) (S₂ := S₁)) :=
  Quot.map (fun f : MarkedDiffeo S₁ S₂ => (⟨f.1.symm, f.2.symm⟩ : MarkedDiffeo S₂ S₁))
    (fun _ _ h => h.inv) c

/-- The inverse of the class of a diffeomorphism of marked surfaces is the class of the inverse
diffeomorphism. -/
theorem invClass_mk (f : MarkedDiffeo S₁ S₂) :
    invClass (Quot.mk _ f) = Quot.mk _ (⟨f.1.symm, f.2.symm⟩ : MarkedDiffeo S₂ S₁) :=
  rfl

/-- The inverse class composed with a class is the class of the identity of the source. -/
theorem invClass_compClass (c : Quot (Isotopic (S₁ := S₁) (S₂ := S₂))) :
    compClass (invClass c) c = oneClass S₁ := by
  induction c using Quot.ind with | mk f => ?_
  exact congrArg (Quot.mk _) (Subtype.ext (Diffeomorph.ext fun x => f.1.symm_apply_apply x))

/-- A class composed with its inverse class is the class of the identity of the target. -/
theorem compClass_invClass (c : Quot (Isotopic (S₁ := S₁) (S₂ := S₂))) :
    compClass c (invClass c) = oneClass S₂ := by
  induction c using Quot.ind with | mk f => ?_
  exact congrArg (Quot.mk _) (Subtype.ext (Diffeomorph.ext fun x => f.1.apply_symm_apply x))

/-! ### The subgroups carried along classes -/

/-- The subgroup `(d ∘ c)_* L` is `d_* (c_* L)`. -/
theorem push_compClass (d : Quot (Isotopic (S₁ := S₂) (S₂ := S₃)))
    (c : Quot (Isotopic (S₁ := S₁) (S₂ := S₂)))
    (L : Submodule ℤ (singularCohomologyB ℤ S₁.surface.carrier ℤ 1)) :
    push (compClass d c) L = push d (push c L) := by
  induction d using Quot.ind with | mk g => ?_
  induction c using Quot.ind with | mk f => ?_
  change L.comap (singularCohomologyB.map ℤ ℤ 1
    ((⟨g.1, g.1.continuous⟩ : C(S₂.surface.carrier, S₃.surface.carrier)).comp
      (⟨f.1, f.1.continuous⟩ : C(S₁.surface.carrier, S₂.surface.carrier)))) = _
  rw [singularCohomologyB.map_comp, Submodule.comap_comp]
  rfl

/-- The class of the identity carries every subgroup to itself. -/
theorem push_oneClass (L : Submodule ℤ (singularCohomologyB ℤ S₁.surface.carrier ℤ 1)) :
    push (oneClass S₁) L = L := by
  change L.comap (singularCohomologyB.map ℤ ℤ 1 (ContinuousMap.id S₁.surface.carrier)) = L
  rw [singularCohomologyB.map_id]
  rfl

end Morphism

/-! ### Wall's triple index of a marked surface -/

/-- Wall's triple index of a marked surface depends only on the three subgroups. -/
theorem wallIndex_congr (S : MarkedSurface)
    {A A' B B' C C' : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (eA : A = A') (eB : B = B') (eC : C = C')
    (hA : ∀ a ∈ A, ∀ b ∈ A, S.cupForm a b = 0) (hB : ∀ a ∈ B, ∀ b ∈ B, S.cupForm a b = 0)
    (hC : ∀ a ∈ C, ∀ b ∈ C, S.cupForm a b = 0) (hA' : ∀ a ∈ A', ∀ b ∈ A', S.cupForm a b = 0)
    (hB' : ∀ a ∈ B', ∀ b ∈ B', S.cupForm a b = 0)
    (hC' : ∀ a ∈ C', ∀ b ∈ C', S.cupForm a b = 0) :
    S.wallIndex A B C hA hB hC = S.wallIndex A' B' C' hA' hB' hC' := by
  subst eA eB eC
  rfl

/-- Wall's triple index of a marked surface vanishes when the first two subgroups agree. -/
theorem wallIndex_self_left (S : MarkedSurface)
    {A C : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hA : ∀ a ∈ A, ∀ b ∈ A, S.cupForm a b = 0) (hC : ∀ a ∈ C, ∀ b ∈ C, S.cupForm a b = 0) :
    S.wallIndex A A C hA hA hC = 0 :=
  LinearMap.BilinForm.wallTripleIndex_self_left _ _

/-- Wall's triple index of a marked surface vanishes when the last two subgroups agree. -/
theorem wallIndex_self_right (S : MarkedSurface)
    {A B : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hA : ∀ a ∈ A, ∀ b ∈ A, S.cupForm a b = 0) (hB : ∀ a ∈ B, ∀ b ∈ B, S.cupForm a b = 0) :
    S.wallIndex A B B hA hB hB = 0 :=
  LinearMap.BilinForm.wallTripleIndex_self_right _ _

/-- Wall's triple index of a marked surface vanishes when the first and the last subgroup
agree. -/
theorem wallIndex_self_outer (S : MarkedSurface)
    {A B : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hA : ∀ a ∈ A, ∀ b ∈ A, S.cupForm a b = 0) (hB : ∀ a ∈ B, ∀ b ∈ B, S.cupForm a b = 0) :
    S.wallIndex A B A hA hB hA = 0 :=
  LinearMap.BilinForm.wallTripleIndex_self_outer _ _

/-- The first integral cohomology of the surface of a marked surface is finitely generated. -/
theorem finite_singularCohomologyB_one (S : MarkedSurface) :
    Module.Finite ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1) :=
  finite_singularCohomologyB_one_of_compactSpace (𝓡 2) S.surface.carrier

/-- The Lagrangian subgroup of a marked surface contains every class whose cup product pairing
with all its classes vanishes: it is its own orthogonal. -/
theorem mem_lagrangian_of_forall_cupForm_eq_zero (S : MarkedSurface)
    (x : singularCohomologyB ℤ S.surface.carrier ℤ 1)
    (h : ∀ y ∈ S.lagrangian, S.cupForm x y = 0) : x ∈ S.lagrangian :=
  S.isIntegralLagrangian.mem_of_forall_apply_eq_zero S.isCupPairing_cupForm h

/-- The real span of a subgroup of the first cohomology of a marked surface which is its own
orthogonal for the cup product pairing is a Lagrangian subspace for the real intersection
form. -/
theorem isLagrangianB_realForm_baseChange (S : MarkedSurface)
    {A : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hA : ∀ a ∈ A, ∀ b ∈ A, S.cupForm a b = 0)
    (mA : ∀ x, (∀ y ∈ A, S.cupForm x y = 0) → x ∈ A) :
    S.realForm.IsLagrangianB (A.baseChange ℝ) :=
  have := S.finite_singularCohomologyB_one
  LinearMap.BilinForm.isLagrangianB_baseChange_real S.cupForm hA mA

/-- **The cocycle identity of Wall's triple index of a marked surface**: for four subgroups
`A`, `B`, `C`, `D` of the first cohomology, each its own orthogonal for the cup product pairing,
`σ(B, C, D) - σ(A, C, D) + σ(A, B, D) - σ(A, B, C) = 0`. -/
theorem wallIndex_cocycle (S : MarkedSurface)
    {A B C D : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hA : ∀ a ∈ A, ∀ b ∈ A, S.cupForm a b = 0) (hB : ∀ a ∈ B, ∀ b ∈ B, S.cupForm a b = 0)
    (hC : ∀ a ∈ C, ∀ b ∈ C, S.cupForm a b = 0) (hD : ∀ a ∈ D, ∀ b ∈ D, S.cupForm a b = 0)
    (mA : ∀ x, (∀ y ∈ A, S.cupForm x y = 0) → x ∈ A)
    (mB : ∀ x, (∀ y ∈ B, S.cupForm x y = 0) → x ∈ B)
    (mC : ∀ x, (∀ y ∈ C, S.cupForm x y = 0) → x ∈ C)
    (mD : ∀ x, (∀ y ∈ D, S.cupForm x y = 0) → x ∈ D) :
    S.wallIndex B C D hB hC hD - S.wallIndex A C D hA hC hD + S.wallIndex A B D hA hB hD -
      S.wallIndex A B C hA hB hC = 0 :=
  have := S.finite_singularCohomologyB_one
  LinearMap.BilinForm.wallTripleIndex_cocycle
    (LinearMap.BilinForm.IsAlt.baseChange_real
      (ClosedOrientedManifold.IsCupPairing.isAlt S.isCupPairing_cupForm))
    (S.isLagrangianB_realForm_baseChange hA mA) (S.isLagrangianB_realForm_baseChange hB mB)
    (S.isLagrangianB_realForm_baseChange hC mC) (S.isLagrangianB_realForm_baseChange hD mD)
    _ _ _ _

namespace Morphism

/-! ### The unit and the inverses -/

/-- Two morphisms of marked surfaces with the same isotopy class and the same integer are
equal. -/
protected theorem ext {f g : Morphism S₁ S₂} (h₁ : f.isotopyClass = g.isotopyClass)
    (h₂ : f.weight = g.weight) : f = g := by
  obtain ⟨c, s⟩ := f
  obtain ⟨c', s'⟩ := g
  obtain rfl : c = c' := h₁
  obtain rfl : s = s' := h₂
  rfl

/-- The integer of a composite `(f₂, s₂) ∘ (f₁, s₁)` is `s₂ + s₁` when the second morphism
carries the Lagrangian subgroup of its source onto that of its target. -/
theorem comp_weight_of_push_eq (g : Morphism S₂ S₃) (f : Morphism S₁ S₂)
    (h : push g.isotopyClass S₂.lagrangian = S₃.lagrangian) :
    (g.comp f).weight = g.weight + f.weight := by
  change g.weight + f.weight - _ = _
  rw [wallIndex_congr S₃ rfl h rfl _ _ _ (S₃.cupForm_push_apply_eq_zero _)
    S₃.cupForm_apply_eq_zero S₃.cupForm_apply_eq_zero, wallIndex_self_right, sub_zero]

/-- The integer of a composite `(f₂, s₂) ∘ (f₁, s₁)` is `s₂ + s₁` when the first morphism
carries the Lagrangian subgroup of its source onto that of its target. -/
theorem comp_weight_of_push_eq_right (g : Morphism S₂ S₃) (f : Morphism S₁ S₂)
    (h : push f.isotopyClass S₁.lagrangian = S₂.lagrangian) :
    (g.comp f).weight = g.weight + f.weight := by
  have e : push (compClass g.isotopyClass f.isotopyClass) S₁.lagrangian =
      push g.isotopyClass S₂.lagrangian := by
    rw [push_compClass, h]
  change g.weight + f.weight - _ = _
  rw [wallIndex_congr S₃ e rfl rfl _ _ _ (S₃.cupForm_push_apply_eq_zero _)
    (S₃.cupForm_push_apply_eq_zero _) S₃.cupForm_apply_eq_zero, wallIndex_self_left, sub_zero]

/-- The integer of a composite `(f₂, s₂) ∘ (f₁, s₁)` is `s₂ + s₁` when the composed class
carries the Lagrangian subgroup of the first surface onto that of the last. -/
theorem comp_weight_of_push_compClass_eq (g : Morphism S₂ S₃) (f : Morphism S₁ S₂)
    (h : push (compClass g.isotopyClass f.isotopyClass) S₁.lagrangian = S₃.lagrangian) :
    (g.comp f).weight = g.weight + f.weight := by
  change g.weight + f.weight - _ = _
  rw [wallIndex_congr S₃ h rfl rfl _ _ _ S₃.cupForm_apply_eq_zero
    (S₃.cupForm_push_apply_eq_zero _) S₃.cupForm_apply_eq_zero, wallIndex_self_outer, sub_zero]

/-- The *identity morphism* `(id, 0)` of a marked surface: the isotopy class of the identity
with the integer `0`. -/
protected def id (S : MarkedSurface) : Morphism S S :=
  ⟨oneClass S, 0⟩

/-- The *inverse* `(f⁻¹, -s)` of a morphism `(f, s)` of marked surfaces: the inverse isotopy
class with the opposite integer. -/
protected def inv (f : Morphism S₁ S₂) : Morphism S₂ S₁ :=
  ⟨invClass f.isotopyClass, -f.weight⟩

/-- The identity morphism is a left unit: `(id, 0) ∘ (f, s) = (f, s)`. -/
theorem id_comp (f : Morphism S₁ S₂) : (Morphism.id S₂).comp f = f :=
  Morphism.ext (oneClass_compClass _)
    ((comp_weight_of_push_eq (Morphism.id S₂) f (push_oneClass _)).trans (zero_add _))

/-- The identity morphism is a right unit: `(f, s) ∘ (id, 0) = (f, s)`. -/
theorem comp_id (f : Morphism S₁ S₂) : f.comp (Morphism.id S₁) = f :=
  Morphism.ext (compClass_oneClass _)
    ((comp_weight_of_push_eq_right f (Morphism.id S₁) (push_oneClass _)).trans (add_zero _))

/-- The inverse is a left inverse: `(f⁻¹, -s) ∘ (f, s) = (id, 0)`. -/
theorem inv_comp (f : Morphism S₁ S₂) : f.inv.comp f = Morphism.id S₁ := by
  refine Morphism.ext (invClass_compClass _) ((comp_weight_of_push_compClass_eq f.inv f ?_).trans
    (neg_add_cancel _))
  change push (compClass (invClass f.isotopyClass) f.isotopyClass) S₁.lagrangian = S₁.lagrangian
  rw [invClass_compClass, push_oneClass]

/-- The inverse is a right inverse: `(f, s) ∘ (f⁻¹, -s) = (id, 0)`. -/
theorem comp_inv (f : Morphism S₁ S₂) : f.comp f.inv = Morphism.id S₂ := by
  refine Morphism.ext (compClass_invClass _) ((comp_weight_of_push_compClass_eq f f.inv ?_).trans
    (add_neg_cancel _))
  change push (compClass f.isotopyClass (invClass f.isotopyClass)) S₂.lagrangian = S₂.lagrangian
  rw [compClass_invClass, push_oneClass]

/-! ### Associativity -/

/-- **The composition of morphisms of marked surfaces is associative.**  The isotopy classes
compose associatively, and the integers of the two composites of `(f₁, s₁)`, `(f₂, s₂)` and
`(f₃, s₃)` differ by the alternating sum of Wall's triple indices of the four subgroups
`(f₃ ∘ f₂ ∘ f₁)_* L₁`, `(f₃ ∘ f₂)_* L₂`, `(f₃)_* L₃` and `L₄`, which vanishes by the cocycle
identity. -/
theorem comp_assoc (h : Morphism S₃ S₄) (g : Morphism S₂ S₃) (f : Morphism S₁ S₂) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  refine Morphism.ext (compClass_assoc _ _ _) ?_
  obtain ⟨ch, sh⟩ := h
  obtain ⟨cg, sg⟩ := g
  obtain ⟨cf, sf⟩ := f
  have eA : push (compClass ch (compClass cg cf)) S₁.lagrangian =
      push (compClass (compClass ch cg) cf) S₁.lagrangian := by
    rw [compClass_assoc]
  have eA' : push ch (push (compClass cg cf) S₁.lagrangian) =
      push (compClass (compClass ch cg) cf) S₁.lagrangian := by
    rw [← push_compClass, compClass_assoc]
  have eB' : push ch (push cg S₂.lagrangian) = push (compClass ch cg) S₂.lagrangian :=
    (push_compClass _ _ _).symm
  have hcoc := S₄.wallIndex_cocycle
    (S₄.cupForm_push_apply_eq_zero (compClass (compClass ch cg) cf))
    (S₄.cupForm_push_apply_eq_zero (compClass ch cg)) (S₄.cupForm_push_apply_eq_zero ch)
    S₄.cupForm_apply_eq_zero
    (mem_push_of_forall_cupForm_apply_eq_zero _ S₁.mem_lagrangian_of_forall_cupForm_eq_zero)
    (mem_push_of_forall_cupForm_apply_eq_zero _ S₂.mem_lagrangian_of_forall_cupForm_eq_zero)
    (mem_push_of_forall_cupForm_apply_eq_zero _ S₃.mem_lagrangian_of_forall_cupForm_eq_zero)
    S₄.mem_lagrangian_of_forall_cupForm_eq_zero
  have hC := (wallIndex_push ch (S₃.cupForm_push_apply_eq_zero (compClass cg cf))
    (S₃.cupForm_push_apply_eq_zero cg) S₃.cupForm_apply_eq_zero
    (cupForm_apply_eq_zero_of_mem_push ch (S₃.cupForm_push_apply_eq_zero (compClass cg cf)))
    (cupForm_apply_eq_zero_of_mem_push ch (S₃.cupForm_push_apply_eq_zero cg))
    (S₄.cupForm_push_apply_eq_zero ch)).symm.trans
    (wallIndex_congr S₄ eA' eB' rfl _ _ _
      (S₄.cupForm_push_apply_eq_zero (compClass (compClass ch cg) cf))
      (S₄.cupForm_push_apply_eq_zero (compClass ch cg)) (S₄.cupForm_push_apply_eq_zero ch))
  have hD := wallIndex_congr S₄ eA rfl rfl (S₄.cupForm_push_apply_eq_zero _)
    (S₄.cupForm_push_apply_eq_zero ch) S₄.cupForm_apply_eq_zero
    (S₄.cupForm_push_apply_eq_zero (compClass (compClass ch cg) cf))
    (S₄.cupForm_push_apply_eq_zero ch) S₄.cupForm_apply_eq_zero
  rw [← hC, ← hD] at hcoc
  have key : ∀ a b c d : ℤ, b - d + a - c = 0 → sh + sg - b + sf - a = sh + (sg + sf - c) - d :=
    fun a b c d h => by omega
  exact key _ _ _ _ hcoc

end Morphism

end BordismB.MarkedSurface
