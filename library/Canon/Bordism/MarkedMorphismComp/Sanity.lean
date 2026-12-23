/-
Tests for the composition of morphisms of marked surfaces.
-/
import Canon.Bordism.MarkedMorphismComp
import Canon.LinearAlgebra.WallTripleIndex.Sanity
import Canon.Lemmas.Bordism.MarkedTorusComp
import Canon.Lemmas.Bordism.MarkedTorusLines

/-!
# Tests for the composition of morphisms of marked surfaces

* The class of a composite is the class of the composed diffeomorphism, the second after the
  first; the composition of classes is associative and the class of the identity is a unit.
* The subgroup `c_* L` is the subgroup of the classes whose pull-back lies in `L`; it is carried
  along composites, `(d ∘ c)_* L = d_* (c_* L)`, and the class of the identity carries `L` to
  itself.
* The cup product pairing of a marked surface is a cup product pairing of its surface and
  agrees with every one of them, and the real intersection form extends it.
* The integer of a composite: it is `s₂ + s₁` minus Wall's triple index, which depends only on
  the real spans of the three subgroups and vanishes when two of them agree.  So the integers
  add up when one of the two morphisms respects the Lagrangian subgroups, the morphism `(id, 0)`
  is a unit on both sides and every morphism `(f, s)` has the two-sided inverse `(f⁻¹, -s)`.
* Values on the torus `ℝ² / ℤ²` marked at the origin, with the winding classes `a` and `b`:
  for three classes in general position Wall's triple index is the sign of
  `[x, y] [y, z] [z, x]`; the identity between the tori with the subgroups `ℤ a`, `ℤ b` and
  `ℤ (a + b)` composes to `(id, s₂ + s₁ - 1)`, and to `(id, s₂ + s₁ + 1)` with `ℤ a` and `ℤ b`
  exchanged; the Dehn twist `T` of the torus with the subgroup `ℤ a` has
  `(T, s₂) ∘ (T, s₁) = (T ∘ T, s₂ + s₁ + 1)`, with the subgroup `ℤ b` it has
  `(T, s₂) ∘ (T, s₁) = (T ∘ T, s₂ + s₁)`, and the three-fold composite of `(T, 0)` is
  `(T ∘ T ∘ T, 2)` in both bracketings.

Associativity in general is the cocycle identity of Wall's triple index for Lagrangian subspaces
of a symplectic space of finite dimension, `LinearMap.BilinForm.wallTripleIndex_cocycle`; it is
tested here on the torus.
-/

namespace BordismB.MarkedMorphismCompSanity

open scoped Manifold ContDiff TensorProduct
open AlgebraicTopology MarkedSurface LinearMap.BilinForm

variable {S₁ S₂ S₃ S₄ : MarkedSurface}

section Classes

/-- **The composite diffeomorphism** is the second after the first. -/
theorem trans_apply (f : Morphism.MarkedDiffeo S₁ S₂) (g : Morphism.MarkedDiffeo S₂ S₃)
    (x : S₁.surface.carrier) : (f.trans g).1 x = g.1 (f.1 x) :=
  rfl

/-- **The class of a composite**: the composite of the classes of two diffeomorphisms of marked
surfaces is the class of the composed diffeomorphism, the first followed by the second. -/
theorem compClass_mk (g : Morphism.MarkedDiffeo S₂ S₃) (f : Morphism.MarkedDiffeo S₁ S₂) :
    Morphism.compClass (Quot.mk _ g) (Quot.mk _ f) = Quot.mk _ (f.trans g) :=
  rfl

/-- The class of a composite of morphisms is the composite of their classes. -/
theorem comp_isotopyClass (g : Morphism S₂ S₃) (f : Morphism S₁ S₂) :
    (g.comp f).isotopyClass = Morphism.compClass g.isotopyClass f.isotopyClass :=
  rfl

/-- The composition of isotopy classes of diffeomorphisms of marked surfaces is associative. -/
theorem compClass_assoc (e : Quot (Morphism.Isotopic (S₁ := S₃) (S₂ := S₄)))
    (d : Quot (Morphism.Isotopic (S₁ := S₂) (S₂ := S₃)))
    (c : Quot (Morphism.Isotopic (S₁ := S₁) (S₂ := S₂))) :
    Morphism.compClass (Morphism.compClass e d) c =
      Morphism.compClass e (Morphism.compClass d c) := by
  induction e using Quot.ind with | mk h => ?_
  induction d using Quot.ind with | mk g => ?_
  induction c using Quot.ind with | mk f => ?_
  rfl

/-- The class of the identity of a marked surface. -/
noncomputable def oneClass (S : MarkedSurface) : Quot (Morphism.Isotopic (S₁ := S) (S₂ := S)) :=
  Quot.mk _ ⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞, Morphism.isMarkedDiffeo_refl S⟩

/-- The class of the identity is a unit for the composition of classes, on both sides. -/
theorem oneClass_compClass_and_compClass_oneClass
    (c : Quot (Morphism.Isotopic (S₁ := S₁) (S₂ := S₂))) :
    Morphism.compClass (oneClass S₂) c = c ∧ Morphism.compClass c (oneClass S₁) = c := by
  induction c using Quot.ind with | mk f => ?_
  exact ⟨rfl, rfl⟩

/-- The class of the inverse diffeomorphism is an inverse of the class of a diffeomorphism of
marked surfaces, on both sides. -/
theorem compClass_symm (f : Morphism.MarkedDiffeo S₁ S₂) :
    Morphism.compClass (Quot.mk _ ⟨f.1.symm, f.2.symm⟩) (Quot.mk _ f) = oneClass S₁ ∧
      Morphism.compClass (Quot.mk _ f) (Quot.mk _ ⟨f.1.symm, f.2.symm⟩) = oneClass S₂ :=
  ⟨congrArg (Quot.mk _) (Subtype.ext (Diffeomorph.ext fun x => f.1.symm_apply_apply x)),
    congrArg (Quot.mk _) (Subtype.ext (Diffeomorph.ext fun x => f.1.apply_symm_apply x))⟩

end Classes

section Push

variable (L : Submodule ℤ (singularCohomologyB ℤ S₁.surface.carrier ℤ 1))

/-- **The subgroup `f_* L`**: the class of a diffeomorphism `f` of marked surfaces carries a
subgroup `L` of the first cohomology of its source to the classes of its target whose pull-back
along `f` lies in `L`. -/
theorem mem_push_mk_iff (f : Morphism.MarkedDiffeo S₁ S₂)
    (a : singularCohomologyB ℤ S₂.surface.carrier ℤ 1) :
    a ∈ Morphism.push (Quot.mk _ f) L ↔
      singularCohomologyB.map ℤ ℤ 1
        (⟨f.1, f.1.continuous⟩ : C(S₁.surface.carrier, S₂.surface.carrier)) a ∈ L :=
  Iff.rfl

/-- **`(d ∘ c)_* L = d_* (c_* L)`.** -/
theorem push_compClass (d : Quot (Morphism.Isotopic (S₁ := S₂) (S₂ := S₃)))
    (c : Quot (Morphism.Isotopic (S₁ := S₁) (S₂ := S₂))) :
    Morphism.push (Morphism.compClass d c) L = Morphism.push d (Morphism.push c L) := by
  induction d using Quot.ind with | mk g => ?_
  induction c using Quot.ind with | mk f => ?_
  change L.comap (singularCohomologyB.map ℤ ℤ 1
    ((⟨g.1, g.1.continuous⟩ : C(S₂.surface.carrier, S₃.surface.carrier)).comp
      (⟨f.1, f.1.continuous⟩ : C(S₁.surface.carrier, S₂.surface.carrier)))) = _
  rw [singularCohomologyB.map_comp, Submodule.comap_comp]
  rfl

/-- The class of the identity carries every subgroup to itself. -/
theorem push_oneClass : Morphism.push (oneClass S₁) L = L := by
  change L.comap (singularCohomologyB.map ℤ ℤ 1 (ContinuousMap.id S₁.surface.carrier)) = L
  rw [singularCohomologyB.map_id]
  rfl

end Push

section Choice

/-- **The cup product pairing of a marked surface is a cup product pairing of its surface**:
its value on the classes of two cocycles is the value of their cup product on a fundamental
cycle, so it is the intersection pairing in terms of the Poincaré dual classes. -/
theorem cupForm_spec (S : MarkedSurface) :
    S.surface.IsCupPairing (p := 1) (q := 1) ℤ S.cupForm :=
  S.isCupPairing_cupForm

/-- **The choice of the cup product pairing is harmless**: the cup product pairing of a marked
surface is every cup product pairing of its surface. -/
theorem cupForm_eq (S : MarkedSurface)
    {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hβ : S.surface.IsCupPairing (p := 1) (q := 1) ℤ β) : S.cupForm = β :=
  S.cupForm_eq hβ

/-- **The real intersection form extends the cup product pairing**: on the vectors `r ⊗ u` and
`s ⊗ v` of `ℝ ⊗ H¹(Σ; ℤ)` it takes the value `r s ⟨u ∪ v, [Σ]⟩`. -/
theorem realForm_tmul (S : MarkedSurface) (r s : ℝ)
    (u v : singularCohomologyB ℤ S.surface.carrier ℤ 1) :
    S.realForm (r ⊗ₜ[ℤ] u) (s ⊗ₜ[ℤ] v) = r * s * (S.cupForm u v : ℝ) := by
  change S.cupForm.baseChange ℝ (r ⊗ₜ[ℤ] u) (s ⊗ₜ[ℤ] v) = _
  rw [LinearMap.BilinForm.baseChange_tmul, zsmul_eq_mul, mul_comm]

end Choice

section Laws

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

/-- **Wall's triple index depends only on the real spans** of the three subgroups. -/
theorem wallIndex_eq_of_baseChange_eq (S : MarkedSurface)
    {A A' B B' C C' : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (eA : A.baseChange ℝ = A'.baseChange ℝ) (eB : B.baseChange ℝ = B'.baseChange ℝ)
    (eC : C.baseChange ℝ = C'.baseChange ℝ)
    (hA : ∀ a ∈ A, ∀ b ∈ A, S.cupForm a b = 0) (hB : ∀ a ∈ B, ∀ b ∈ B, S.cupForm a b = 0)
    (hC : ∀ a ∈ C, ∀ b ∈ C, S.cupForm a b = 0) (hA' : ∀ a ∈ A', ∀ b ∈ A', S.cupForm a b = 0)
    (hB' : ∀ a ∈ B', ∀ b ∈ B', S.cupForm a b = 0)
    (hC' : ∀ a ∈ C', ∀ b ∈ C', S.cupForm a b = 0) :
    S.wallIndex A B C hA hB hC = S.wallIndex A' B' C' hA' hB' hC' := by
  have key : ∀ {X X' Y Y' Z Z' : Submodule ℝ (ℝ ⊗[ℤ] singularCohomologyB ℤ S.surface.carrier ℤ 1)}
      (hX : ∀ a ∈ X, ∀ b ∈ X, S.realForm a b = 0) (hY : ∀ a ∈ Y, ∀ b ∈ Y, S.realForm a b = 0)
      (hZ : ∀ a ∈ Z, ∀ b ∈ Z, S.realForm a b = 0) (hX' : ∀ a ∈ X', ∀ b ∈ X', S.realForm a b = 0)
      (hY' : ∀ a ∈ Y', ∀ b ∈ Y', S.realForm a b = 0)
      (hZ' : ∀ a ∈ Z', ∀ b ∈ Z', S.realForm a b = 0), X = X' → Y = Y' → Z = Z' →
      wallTripleIndex S.realForm hX hY hZ = wallTripleIndex S.realForm hX' hY' hZ' := by
    rintro X X' Y Y' Z Z' hX hY hZ hX' hY' hZ' rfl rfl rfl
    rfl
  exact key _ _ _ _ _ _ eA eB eC

/-- **Wall's triple index vanishes when two of the three subgroups agree**: `σ(A, A, C) = 0`,
`σ(A, B, B) = 0` and `σ(A, B, A) = 0`. -/
theorem wallIndex_eq_zero (S : MarkedSurface)
    {A B : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hA : ∀ a ∈ A, ∀ b ∈ A, S.cupForm a b = 0) (hB : ∀ a ∈ B, ∀ b ∈ B, S.cupForm a b = 0) :
    S.wallIndex A A B hA hA hB = 0 ∧ S.wallIndex A B B hA hB hB = 0 ∧
      S.wallIndex A B A hA hB hA = 0 :=
  ⟨(wallTripleIndex_rotate (S.realForm_apply_eq_zero hB) (S.realForm_apply_eq_zero hA)
      (S.realForm_apply_eq_zero hA)).trans (wallTripleIndex_right _ _),
    wallTripleIndex_right _ _, wallTripleIndex_left _ _⟩

/-- **The integer of a composite**: `s₂ + s₁ - σ((f₂ ∘ f₁)_* L₁, (f₂)_* L₂, L₃)`. -/
theorem comp_weight (g : Morphism S₂ S₃) (f : Morphism S₁ S₂) :
    (g.comp f).weight = g.weight + f.weight - S₃.wallIndex
      (Morphism.push (Morphism.compClass g.isotopyClass f.isotopyClass) S₁.lagrangian)
      (Morphism.push g.isotopyClass S₂.lagrangian) S₃.lagrangian
      (S₃.cupForm_push_apply_eq_zero _) (S₃.cupForm_push_apply_eq_zero _)
      S₃.cupForm_apply_eq_zero :=
  rfl

/-- Two morphisms of marked surfaces with the same class and the same integer are equal. -/
theorem morphism_ext {f g : Morphism S₁ S₂} (h₁ : f.isotopyClass = g.isotopyClass)
    (h₂ : f.weight = g.weight) : f = g := by
  obtain ⟨c, s⟩ := f
  obtain ⟨c', s'⟩ := g
  obtain rfl : c = c' := h₁
  obtain rfl : s = s' := h₂
  rfl

/-- **The integers add up when the second morphism respects the Lagrangian subgroups**: if
`(f₂)_* L₂ = L₃`, the integer of the composite is `s₂ + s₁`. -/
theorem comp_weight_of_push_eq (g : Morphism S₂ S₃) (f : Morphism S₁ S₂)
    (h : Morphism.push g.isotopyClass S₂.lagrangian = S₃.lagrangian) :
    (g.comp f).weight = g.weight + f.weight := by
  rw [comp_weight, wallIndex_congr S₃ rfl h rfl _ _ _ (S₃.cupForm_push_apply_eq_zero _)
    S₃.cupForm_apply_eq_zero S₃.cupForm_apply_eq_zero, (wallIndex_eq_zero S₃ _ _).2.1, sub_zero]

/-- **The integers add up when the first morphism respects the Lagrangian subgroups**: if
`(f₁)_* L₁ = L₂`, the integer of the composite is `s₂ + s₁`. -/
theorem comp_weight_of_push_eq_right (g : Morphism S₂ S₃) (f : Morphism S₁ S₂)
    (h : Morphism.push f.isotopyClass S₁.lagrangian = S₂.lagrangian) :
    (g.comp f).weight = g.weight + f.weight := by
  have e : Morphism.push (Morphism.compClass g.isotopyClass f.isotopyClass) S₁.lagrangian =
      Morphism.push g.isotopyClass S₂.lagrangian := by
    rw [push_compClass, h]
  rw [comp_weight, wallIndex_congr S₃ e rfl rfl _ _ _ (S₃.cupForm_push_apply_eq_zero _)
    (S₃.cupForm_push_apply_eq_zero _) S₃.cupForm_apply_eq_zero,
    (wallIndex_eq_zero S₃ _ _).1, sub_zero]

/-- The identity morphism `(id, 0)` of a marked surface: the class of the identity with the
integer `0`. -/
noncomputable def one (S : MarkedSurface) : Morphism S S :=
  ⟨oneClass S, 0⟩

/-- **The identity morphism is a unit on both sides**: `(f, s) ∘ (id, 0) = (f, s)` and
`(id, 0) ∘ (f, s) = (f, s)`, the correction being Wall's triple index of a triple with two
equal subgroups. -/
theorem comp_one_and_one_comp (f : Morphism S₁ S₂) :
    f.comp (one S₁) = f ∧ (one S₂).comp f = f := by
  refine ⟨morphism_ext (oneClass_compClass_and_compClass_oneClass _).2 ?_,
    morphism_ext (oneClass_compClass_and_compClass_oneClass _).1 ?_⟩
  · refine (comp_weight_of_push_eq_right f (one S₁) ?_).trans (add_zero _)
    exact push_oneClass _
  · refine (comp_weight_of_push_eq (one S₂) f ?_).trans (zero_add _)
    exact push_oneClass _

/-- **Every morphism of marked surfaces is invertible**: `(f, s)` has the two-sided inverse
`(f⁻¹, -s)`, with no correction, as the composite class is the class of the identity and the
first and the third subgroup of the triple agree. -/
theorem exists_comp_eq_one (f : Morphism S₁ S₂) :
    ∃ g : Morphism S₂ S₁, g.comp f = one S₁ ∧ f.comp g = one S₂ := by
  obtain ⟨c, s⟩ := f
  induction c using Quot.ind with | mk f₀ => ?_
  refine ⟨⟨Quot.mk _ ⟨f₀.1.symm, f₀.2.symm⟩, -s⟩, morphism_ext (compClass_symm f₀).1 ?_,
    morphism_ext (compClass_symm f₀).2 ?_⟩
  · have e : Morphism.push (Morphism.compClass (Quot.mk _ ⟨f₀.1.symm, f₀.2.symm⟩)
        (Quot.mk _ f₀)) S₁.lagrangian = S₁.lagrangian := by
      rw [(compClass_symm f₀).1, push_oneClass]
    rw [comp_weight, wallIndex_congr S₁ e rfl rfl _ _ _ S₁.cupForm_apply_eq_zero
      (S₁.cupForm_push_apply_eq_zero _) S₁.cupForm_apply_eq_zero,
      (wallIndex_eq_zero S₁ _ _).2.2]
    change -s + s - 0 = 0
    ring
  · have e : Morphism.push (Morphism.compClass (Quot.mk _ f₀)
        (Quot.mk _ ⟨f₀.1.symm, f₀.2.symm⟩)) S₂.lagrangian = S₂.lagrangian := by
      rw [(compClass_symm f₀).2, push_oneClass]
    rw [comp_weight, wallIndex_congr S₂ e rfl rfl _ _ _ S₂.cupForm_apply_eq_zero
      (S₂.cupForm_push_apply_eq_zero _) S₂.cupForm_apply_eq_zero,
      (wallIndex_eq_zero S₂ _ _).2.2]
    change s + -s - 0 = 0
    ring

/-- **Wall's triple index of three cyclic subgroups.**  For classes with `x + y + z = 0`,
Wall's triple index of the subgroups spanned by `x`, `y` and `z` is the sign of the cup product
pairing of `x` and `y`: the real spans are the lines of `1 ⊗ x`, `1 ⊗ y` and `1 ⊗ z`. -/
theorem wallIndex_span_singleton (S : MarkedSurface)
    {x y z : singularCohomologyB ℤ S.surface.carrier ℤ 1} (h : x + y + z = 0)
    (hA : ∀ a ∈ Submodule.span ℤ {x}, ∀ b ∈ Submodule.span ℤ {x}, S.cupForm a b = 0)
    (hB : ∀ a ∈ Submodule.span ℤ {y}, ∀ b ∈ Submodule.span ℤ {y}, S.cupForm a b = 0)
    (hC : ∀ a ∈ Submodule.span ℤ {z}, ∀ b ∈ Submodule.span ℤ {z}, S.cupForm a b = 0) :
    S.wallIndex (Submodule.span ℤ {x}) (Submodule.span ℤ {y}) (Submodule.span ℤ {z})
      hA hB hC = SignType.sign (S.cupForm x y) :=
  wallTripleIndex_baseChange_span_singleton S.cupForm h rfl rfl rfl _ _ _

/-- **No correction when the first cohomology vanishes**, as for the sphere: the integer of a
composite into a marked surface whose first cohomology is zero is `s₂ + s₁`. -/
theorem comp_weight_of_subsingleton
    [Subsingleton (singularCohomologyB ℤ S₃.surface.carrier ℤ 1)] (g : Morphism S₂ S₃)
    (f : Morphism S₁ S₂) : (g.comp f).weight = g.weight + f.weight :=
  comp_weight_of_push_eq g f (Subsingleton.elim _ _)

end Laws

section Torus

open Manifold.FlatTorus

variable {L L₁ L₂ L₃ : Submodule ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)}

/-- **The subgroup spanned by a class is carried to the subgroup spanned by the class which
pulls back to it**: if `f^* u = v`, then `f_* (ℤ v) = ℤ u`. -/
theorem push_mk_span_singleton (f : Morphism.MarkedDiffeo S₁ S₂)
    {u : singularCohomologyB ℤ S₂.surface.carrier ℤ 1}
    {v : singularCohomologyB ℤ S₁.surface.carrier ℤ 1}
    (h : singularCohomologyB.map ℤ ℤ 1
      (⟨f.1, f.1.continuous⟩ : C(S₁.surface.carrier, S₂.surface.carrier)) u = v) :
    Morphism.push (Quot.mk _ f) (Submodule.span ℤ {v}) = Submodule.span ℤ {u} :=
  Morphism.push_mk_span_singleton f h

/-- The cup product pairing of a marked torus is the period form
`(v, w) ↦ p₁(v) p₂(w) - p₂(v) p₁(w)`. -/
theorem cupForm_markedTorus (P : Finset (Manifold.FlatTorus 2)) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ≠ 0) (hL : flatTorus.IsCupLagrangian L) :
    (markedTorus P hv hL).cupForm = periodForm ℤ :=
  MarkedSurface.cupForm_markedTorus P hv hL

/-- On a marked torus the cup product pairing vanishes on every cyclic subgroup. -/
theorem cupForm_markedTorus_span_singleton (P : Finset (Manifold.FlatTorus 2))
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (hL : flatTorus.IsCupLagrangian L)
    (u : singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1) :
    ∀ a ∈ Submodule.span ℤ {u}, ∀ b ∈ Submodule.span ℤ {u},
      (markedTorus P hv hL).cupForm a b = 0 :=
  MarkedSurface.cupForm_markedTorus_span_singleton P hv hL u

/-- **Three lines of the torus, in general position.**  For three classes `x`, `y`, `z` of the
torus, write `[v, w] = p₁(v) p₂(w) - p₂(v) p₁(w)` for the cup product pairing.  If `[x, y]`,
`[y, z]` and `[z, x]` are not zero, Wall's triple index of the subgroups spanned by `x`, `y` and
`z` is the sign of `[x, y] [y, z] [z, x]`: the classes `[y, z] x`, `[z, x] y` and `[x, y] z` add
up to zero and span the same real lines. -/
theorem wallIndex_markedTorus_lines (P : Finset (Manifold.FlatTorus 2))
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (hL : flatTorus.IsCupLagrangian L)
    {x y z : singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1}
    (hxy : periodForm ℤ x y ≠ 0) (hyz : periodForm ℤ y z ≠ 0) (hzx : periodForm ℤ z x ≠ 0)
    (hA : ∀ a ∈ Submodule.span ℤ {x}, ∀ b ∈ Submodule.span ℤ {x},
      (markedTorus P hv hL).cupForm a b = 0)
    (hB : ∀ a ∈ Submodule.span ℤ {y}, ∀ b ∈ Submodule.span ℤ {y},
      (markedTorus P hv hL).cupForm a b = 0)
    (hC : ∀ a ∈ Submodule.span ℤ {z}, ∀ b ∈ Submodule.span ℤ {z},
      (markedTorus P hv hL).cupForm a b = 0) :
    (markedTorus P hv hL).wallIndex (Submodule.span ℤ {x}) (Submodule.span ℤ {y})
        (Submodule.span ℤ {z}) hA hB hC =
      SignType.sign (periodForm ℤ x y * periodForm ℤ y z * periodForm ℤ z x) :=
  MarkedSurface.wallIndex_markedTorus_lines P hv hL hxy hyz hzx hA hB hC

end Torus

section Values

open Manifold.FlatTorus

variable {v₁ v₂ v₃ : singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1}

/-- **Composites on marked tori.**  Let the marked tori `T₁`, `T₂`, `T₃` carry the Lagrangian
subgroups spanned by the classes `v₁`, `v₂`, `v₃`, and let `f : T₁ → T₂` and `g : T₂ → T₃` be
diffeomorphisms of marked surfaces.  If `u₁` pulls back to `v₁` along `g ∘ f` and `u₂` pulls
back to `v₂` along `g`, so that `(g ∘ f)_* L₁ = ℤ u₁` and `g_* L₂ = ℤ u₂`, and the three lines
are in general position, then

`(g, s₂) ∘ (f, s₁) = (g ∘ f, s₂ + s₁ - sign([u₁, u₂] [u₂, v₃] [v₃, u₁]))`. -/
theorem comp_mk_markedTorus {P₁ P₂ P₃ : Finset (Manifold.FlatTorus 2)}
    {e₁ e₂ e₃ : EuclideanSpace ℝ (Fin 2)} (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) (he₃ : e₃ ≠ 0)
    (hL₁ : flatTorus.IsCupLagrangian (Submodule.span ℤ {v₁}))
    (hL₂ : flatTorus.IsCupLagrangian (Submodule.span ℤ {v₂}))
    (hL₃ : flatTorus.IsCupLagrangian (Submodule.span ℤ {v₃}))
    (f : Morphism.MarkedDiffeo (markedTorus P₁ he₁ hL₁) (markedTorus P₂ he₂ hL₂))
    (g : Morphism.MarkedDiffeo (markedTorus P₂ he₂ hL₂) (markedTorus P₃ he₃ hL₃)) (s₁ s₂ : ℤ)
    {u₁ u₂ : singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1}
    (h₁ : singularCohomologyB.map ℤ ℤ 1
      (⟨f.1, f.1.continuous⟩ : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2))
      (singularCohomologyB.map ℤ ℤ 1
        (⟨g.1, g.1.continuous⟩ : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) u₁) = v₁)
    (h₂ : singularCohomologyB.map ℤ ℤ 1
      (⟨g.1, g.1.continuous⟩ : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) u₂ = v₂)
    (h12 : periodForm ℤ u₁ u₂ ≠ 0) (h23 : periodForm ℤ u₂ v₃ ≠ 0)
    (h31 : periodForm ℤ v₃ u₁ ≠ 0) :
    (⟨Quot.mk _ g, s₂⟩ : Morphism (markedTorus P₂ he₂ hL₂) (markedTorus P₃ he₃ hL₃)).comp
        (⟨Quot.mk _ f, s₁⟩ : Morphism (markedTorus P₁ he₁ hL₁) (markedTorus P₂ he₂ hL₂)) =
      ⟨Quot.mk _ (f.trans g), s₂ + s₁ -
        SignType.sign (periodForm ℤ u₁ u₂ * periodForm ℤ u₂ v₃ * periodForm ℤ v₃ u₁)⟩ :=
  Morphism.comp_mk_markedTorus he₁ he₂ he₃ hL₁ hL₂ hL₃ f g s₁ s₂ h₁ h₂ h12 h23 h31

/-- The cup product pairings of the classes used below. -/
theorem periodForm_values :
    periodForm ℤ (windingClassOne ℤ) (windingClassTwo ℤ) = 1 ∧
      periodForm ℤ (windingClassTwo ℤ) (windingClassOne ℤ + windingClassTwo ℤ) = -1 ∧
      periodForm ℤ (windingClassOne ℤ + windingClassTwo ℤ) (windingClassOne ℤ) = -1 ∧
      periodForm ℤ (windingClassTwo ℤ) (windingClassOne ℤ) = -1 ∧
      periodForm ℤ (windingClassOne ℤ) (windingClassOne ℤ + windingClassTwo ℤ) = 1 ∧
      periodForm ℤ (windingClassOne ℤ + windingClassTwo ℤ) (windingClassTwo ℤ) = 1 :=
  periodForm_windingClass_values

/-- **The integers do not add up.**  On the torus marked at the origin, let `a` and `b` be the
two winding classes.  The composite of the morphisms `(id, s₁)` from the torus with the subgroup
`ℤ a` to the torus with `ℤ b` and `(id, s₂)` from the torus with `ℤ b` to the torus with
`ℤ (a + b)` is `(id, s₂ + s₁ - 1)`: Wall's triple index of the lines of `a`, `b` and `a + b`
is `1`. -/
theorem comp_id_id (s₁ s₂ : ℤ) :
    (⟨Quot.mk _ (originTorusRefl _ _), s₂⟩ : Morphism originTorusTwo originTorusSum).comp
      (⟨Quot.mk _ (originTorusRefl _ _), s₁⟩ : Morphism originTorusOne originTorusTwo) =
    ⟨Quot.mk _ (originTorusRefl _ _), s₂ + s₁ - 1⟩ :=
  Morphism.comp_originTorusRefl s₁ s₂

/-- **The order of the subgroups matters.**  With the subgroups `ℤ a` and `ℤ b` of the first two
tori exchanged, the composite of `(id, s₁)` and `(id, s₂)` is `(id, s₂ + s₁ + 1)`: Wall's triple
index of the lines of `b`, `a` and `a + b` is `-1`. -/
theorem comp_id_id_swap (s₁ s₂ : ℤ) :
    (⟨Quot.mk _ (originTorusRefl _ _), s₂⟩ : Morphism originTorusOne originTorusSum).comp
      (⟨Quot.mk _ (originTorusRefl _ _), s₁⟩ : Morphism originTorusTwo originTorusOne) =
    ⟨Quot.mk _ (originTorusRefl _ _), s₂ + s₁ + 1⟩ :=
  Morphism.comp_originTorusRefl_swap s₁ s₂

/-- The first winding class is the class `1 a + 0 b`. -/
theorem windingClassOne_eq :
    windingClassOne ℤ = (1 : ℤ) • windingClassOne ℤ + (0 : ℤ) • windingClassTwo ℤ :=
  windingClassOne_eq_smul_add_smul

/-- The Dehn twist `T`, as a diffeomorphism of marked surfaces of the torus with the Lagrangian
subgroup `ℤ a`. -/
noncomputable def dehn : Morphism.MarkedDiffeo originTorusOne originTorusOne :=
  originTorusDehnTwist _ _

/-- The morphism `(T, s)` of the torus with the Lagrangian subgroup `ℤ a`. -/
noncomputable def twist (s : ℤ) : Morphism originTorusOne originTorusOne :=
  ⟨Quot.mk _ dehn, s⟩

/-- **The Dehn twist composed with itself picks up an integer.**  On the torus marked at the
origin with the Lagrangian subgroup `ℤ a`, let `T` be the Dehn twist `(x, y) ↦ (x + y, y)`.
Then `(T, s₂) ∘ (T, s₁) = (T ∘ T, s₂ + s₁ + 1)`: the twist carries `ℤ a` to `ℤ (a - b)` and its
square carries it to `ℤ (a - 2 b)`, and Wall's triple index of the lines of `a - 2 b`, `a - b`
and `a` is `-1`.  Here both morphisms move the Lagrangian subgroup, and the three subgroups
`(T ∘ T)_* L`, `T_* L` and `L` are all different. -/
theorem comp_twist_twist (s₁ s₂ : ℤ) :
    (⟨Quot.mk _ (originTorusDehnTwist _ _), s₂⟩ : Morphism originTorusOne originTorusOne).comp
      (⟨Quot.mk _ (originTorusDehnTwist _ _), s₁⟩ : Morphism originTorusOne originTorusOne) =
    ⟨Quot.mk _ (Morphism.MarkedDiffeo.trans (S₂ := originTorusOne) (originTorusDehnTwist _ _)
      (originTorusDehnTwist _ _)), s₂ + s₁ + 1⟩ :=
  Morphism.comp_originTorusDehnTwist s₁ s₂

/-- **A subgroup fixed by the twist gives no correction.**  On the torus with the Lagrangian
subgroup `ℤ b`, which the Dehn twist carries to itself, `(T, s₂) ∘ (T, s₁) = (T ∘ T, s₂ + s₁)`:
the same diffeomorphisms as in the preceding test, with another Lagrangian subgroup, compose
with another integer. -/
theorem comp_twist_twist_fixed (s₁ s₂ : ℤ) :
    (⟨Quot.mk _ (originTorusDehnTwist _ _), s₂⟩ : Morphism originTorusTwo originTorusTwo).comp
      (⟨Quot.mk _ (originTorusDehnTwist _ _), s₁⟩ : Morphism originTorusTwo originTorusTwo) =
    ⟨Quot.mk _ (Morphism.MarkedDiffeo.trans (S₂ := originTorusTwo) (originTorusDehnTwist _ _)
      (originTorusDehnTwist _ _)), s₂ + s₁⟩ :=
  Morphism.comp_originTorusDehnTwist_fixed s₁ s₂

/-- The pull-back along a composite of diffeomorphisms of marked surfaces is the composite of
the pull-backs, in the opposite order. -/
theorem map_trans (f : Morphism.MarkedDiffeo S₁ S₂) (g : Morphism.MarkedDiffeo S₂ S₃)
    (u : singularCohomologyB ℤ S₃.surface.carrier ℤ 1) :
    singularCohomologyB.map ℤ ℤ 1
        (⟨(f.trans g).1, (f.trans g).1.continuous⟩ : C(S₁.surface.carrier, S₃.surface.carrier))
        u =
      singularCohomologyB.map ℤ ℤ 1
        (⟨f.1, f.1.continuous⟩ : C(S₁.surface.carrier, S₂.surface.carrier))
        (singularCohomologyB.map ℤ ℤ 1
          (⟨g.1, g.1.continuous⟩ : C(S₂.surface.carrier, S₃.surface.carrier)) u) := by
  change singularCohomologyB.map ℤ ℤ 1
    ((⟨g.1, g.1.continuous⟩ : C(S₂.surface.carrier, S₃.surface.carrier)).comp
      (⟨f.1, f.1.continuous⟩ : C(S₁.surface.carrier, S₂.surface.carrier))) u = _
  rw [singularCohomologyB.map_comp]
  rfl

/-- **Associativity on an example with corrections.**  On the torus with the Lagrangian subgroup
`ℤ a`, the three-fold composite of the morphism `(T, 0)` of the Dehn twist is `(T ∘ T ∘ T, 2)`
in both bracketings: `(T, 0) ∘ (T, 0) = (T ∘ T, 1)`, and then `(T ∘ T, 1) ∘ (T, 0)` and
`(T, 0) ∘ (T ∘ T, 1)` both receive one more unit, from the triples of lines
`(a - 3 b, a - 2 b, a)` and `(a - 3 b, a - b, a)`. -/
theorem comp_twist_assoc :
    ((twist 0).comp (twist 0)).comp (twist 0) = (twist 0).comp ((twist 0).comp (twist 0)) ∧
      (twist 0).comp ((twist 0).comp (twist 0)) =
        ⟨Quot.mk _ ((dehn.trans dehn).trans dehn), 2⟩ := by
  have hD : ∀ {m n k : ℤ}, m + n = k → singularCohomologyB.map ℤ ℤ 1
      (⟨dehn.1, dehn.1.continuous⟩ : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2))
      (m • windingClassOne ℤ + n • windingClassTwo ℤ) =
      m • windingClassOne ℤ + k • windingClassTwo ℤ := by
    rintro m n k rfl
    exact map_dehnTwist_smul_add_smul m n
  have hD2 : ∀ {m n k : ℤ}, m + (m + n) = k → singularCohomologyB.map ℤ ℤ 1
      (⟨(dehn.trans dehn).1, (dehn.trans dehn).1.continuous⟩ :
        C(Manifold.FlatTorus 2, Manifold.FlatTorus 2))
      (m • windingClassOne ℤ + n • windingClassTwo ℤ) =
      m • windingClassOne ℤ + k • windingClassTwo ℤ := by
    rintro m n k rfl
    exact (map_trans _ _ _).trans ((congrArg _ (hD rfl)).trans (hD rfl))
  have e0 : ∀ m n : ℤ, periodForm ℤ (m • windingClassOne ℤ + n • windingClassTwo ℤ)
      (windingClassOne ℤ) = -n := fun m n =>
    (congrArg (periodForm ℤ _) windingClassOne_eq).trans
      ((periodForm_smul_add_smul m n 1 0).trans (by ring))
  have e0' : ∀ m n : ℤ, periodForm ℤ (windingClassOne ℤ)
      (m • windingClassOne ℤ + n • windingClassTwo ℤ) = n := fun m n =>
    (congrArg (fun u => periodForm ℤ u _) windingClassOne_eq).trans
      ((periodForm_smul_add_smul 1 0 m n).trans (by ring))
  have left := comp_mk_markedTorus single_zero_one_ne_zero single_zero_one_ne_zero
    single_zero_one_ne_zero isIntegralLagrangian_flatTorus_span_windingClassOne
    isIntegralLagrangian_flatTorus_span_windingClassOne
    isIntegralLagrangian_flatTorus_span_windingClassOne dehn (dehn.trans dehn) 0 1
    (u₁ := (1 : ℤ) • windingClassOne ℤ + (-3 : ℤ) • windingClassTwo ℤ)
    (u₂ := (1 : ℤ) • windingClassOne ℤ + (-2 : ℤ) • windingClassTwo ℤ)
    ((congrArg _ (hD2 (m := 1) (n := -3) (k := -1) rfl)).trans
      ((hD (m := 1) (n := -1) (k := 0) rfl).trans windingClassOne_eq.symm))
    ((hD2 (m := 1) (n := -2) (k := 0) rfl).trans windingClassOne_eq.symm)
    (by rw [periodForm_smul_add_smul]; decide) (by rw [e0]; decide) (by rw [e0']; decide)
  have right := comp_mk_markedTorus single_zero_one_ne_zero single_zero_one_ne_zero
    single_zero_one_ne_zero isIntegralLagrangian_flatTorus_span_windingClassOne
    isIntegralLagrangian_flatTorus_span_windingClassOne
    isIntegralLagrangian_flatTorus_span_windingClassOne (dehn.trans dehn) dehn 1 0
    (u₁ := (1 : ℤ) • windingClassOne ℤ + (-3 : ℤ) • windingClassTwo ℤ)
    (u₂ := (1 : ℤ) • windingClassOne ℤ + (-1 : ℤ) • windingClassTwo ℤ)
    ((congrArg _ (hD (m := 1) (n := -3) (k := -2) rfl)).trans
      ((hD2 (m := 1) (n := -2) (k := 0) rfl).trans windingClassOne_eq.symm))
    ((hD (m := 1) (n := -1) (k := 0) rfl).trans windingClassOne_eq.symm)
    (by rw [periodForm_smul_add_smul]; decide) (by rw [e0]; decide) (by rw [e0']; decide)
  rw [periodForm_smul_add_smul, e0, e0'] at left right
  have h2 : (twist 0).comp (twist 0) = ⟨Quot.mk _ (dehn.trans dehn), 1⟩ := comp_twist_twist 0 0
  have hl := (congrArg (fun m : Morphism originTorusOne originTorusOne => m.comp (twist 0))
    h2).trans left
  have hr := (congrArg (fun m : Morphism originTorusOne originTorusOne => (twist 0).comp m)
    h2).trans right
  exact ⟨hl.trans ((morphism_ext
    (congrArg (Quot.mk _) (Subtype.ext (Diffeomorph.ext fun _ => rfl))) rfl).trans hr.symm),
    hr.trans (morphism_ext rfl rfl)⟩

/-- **The integer of a composite is not the sum of the integers**, in general: there are
morphisms of marked surfaces `f` and `g` with composite integer different from `s₂ + s₁`. -/
theorem exists_comp_weight_ne :
    ∃ (S₁ S₂ S₃ : MarkedSurface) (g : Morphism S₂ S₃) (f : Morphism S₁ S₂),
      (g.comp f).weight ≠ g.weight + f.weight :=
  ⟨_, _, _, _, _, fun h => by
    rw [comp_id_id 0 0] at h
    exact absurd h (by decide)⟩

end Values

end BordismB.MarkedMorphismCompSanity
