import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

universe t u v w

namespace Subgroup

variable {G : Type*} [Group G] {M : Type*}

/-- The *conjugate cocycle*: for `H ≤ G`, `x : G` and a function `ψ : H × H → M` (a 2-cocycle in
the source), the function `ψˣ` on the conjugate subgroup `Hˣ = xHx⁻¹` given by
`ψˣ(x y₁ x⁻¹, x y₂ x⁻¹) = ψ(y₁, y₂)`.

See more: Etingof, Nikshych, Ostrik, Fusion categories and homotopy theory, §2.7, unnumbered
(prose, end of page 11).
Catalogue: rt-con-conjugate-subgroup-conjugate-cocycle. -/
def conjugateCocycle (H : Subgroup G) (x : G) (ψ : H × H → M) :
    H.map (MulAut.conj x : G →* G) × H.map (MulAut.conj x : G →* G) → M :=
  fun p => ψ ((MulEquiv.subgroupMap (MulAut.conj x) H).symm p.1,
    (MulEquiv.subgroupMap (MulAut.conj x) H).symm p.2)

end Subgroup

namespace CategoryTheory

/-- An object of the category `N` of `A`-graded vector spaces with an action of the group
`B`, acting through `φ : B →* A`, with 2-cocycle `ξ`: a finite-dimensional `k`-vector space
`V = ⊕_a V_a` with linear automorphisms `act b` (the right action `v ↦ v · b`) carrying `V_a` into
`V_{a φ(b)}`, such that `(v · b₁) · b₂ = ξ(b₁, b₂) (v · b₁b₂)`.

See more: Etingof, Nikshych, Ostrik, Fusion categories and homotopy theory, §2.7, unnumbered (prose
preceding Proposition 2.11, and statement of Proposition 2.11).
Catalogue: rt-con-category-graded-b-equivariant-vector-spaces-2-cocycle. -/
structure EquivariantGradedSpace (k : Type u) [Field k] {A : Type v} [Group A] [DecidableEq A]
    {B : Type w} [Group B] (φ : B →* A) (ξ : B × B → kˣ) where
  /-- The underlying vector space. -/
  carrier : Type t
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]
  /-- The underlying space is finite-dimensional (the source's fusion setting). -/
  [finiteDimensional : FiniteDimensional k carrier]
  /-- The homogeneous components `V_a`. -/
  grading : A → Submodule k carrier
  /-- `V` is the internal direct sum of its components. -/
  isInternal : DirectSum.IsInternal grading
  /-- The right action `v ↦ v · b`. -/
  act : B → carrier ≃ₗ[k] carrier
  /-- The action of `b` carries `V_a` into `V_{a φ(b)}`. -/
  act_mem : ∀ (b : B) (a : A) (v : carrier), v ∈ grading a → act b v ∈ grading (a * φ b)
  /-- The action is projective with cocycle `ξ`: `(v · b₁) · b₂ = ξ(b₁, b₂) (v · b₁b₂)`. -/
  act_mul : ∀ (b₁ b₂ : B) (v : carrier), act b₂ (act b₁ v) = (ξ (b₁, b₂) : k) • act (b₁ * b₂) v

namespace EquivariantGradedSpace

attribute [instance] addCommGroup module finiteDimensional

variable {k : Type u} [Field k] {A : Type v} [Group A] [DecidableEq A] {B : Type w} [Group B]
  {φ : B →* A} {ξ : B × B → kˣ}

/-- A morphism in the category `N`: a `k`-linear map preserving the grading and commuting with
the right `B`-action.

See more: Etingof, Nikshych, Ostrik, Fusion categories and homotopy theory, §2.7, unnumbered (prose
preceding Proposition 2.11, and statement of Proposition 2.11).
Catalogue: rt-con-category-graded-b-equivariant-vector-spaces-2-cocycle. -/
@[ext]
structure Hom (V W : EquivariantGradedSpace.{t} k φ ξ) where
  /-- The underlying linear map. -/
  toLinearMap : V.carrier →ₗ[k] W.carrier
  /-- The map preserves degrees. -/
  map_mem : ∀ (a : A) (v : V.carrier), v ∈ V.grading a → toLinearMap v ∈ W.grading a
  /-- The map is `B`-equivariant. -/
  comm : ∀ (b : B) (v : V.carrier), toLinearMap (V.act b v) = W.act b (toLinearMap v)

/-- The category `N` of `A`-graded, `B`-equivariant vector spaces with 2-cocycle `ξ`.

See more: Etingof, Nikshych, Ostrik, Fusion categories and homotopy theory, §2.7, unnumbered (prose
preceding Proposition 2.11, and statement of Proposition 2.11).
Catalogue: rt-con-category-graded-b-equivariant-vector-spaces-2-cocycle. -/
instance : Category (EquivariantGradedSpace.{t} k φ ξ) where
  Hom := Hom
  id V := ⟨LinearMap.id, fun _ _ h => h, fun _ _ => rfl⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap, fun a v h => g.map_mem a _ (f.map_mem a v h),
    fun b v => by
      change g.toLinearMap (f.toLinearMap _) = _
      rw [f.comm, g.comm]; rfl⟩
  id_comp _ := Hom.ext rfl
  comp_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

namespace Hom

variable {V W : EquivariantGradedSpace.{t} k φ ξ}

/-- The zero morphism of `N`.

See more: Etingof, Nikshych, Ostrik, Fusion categories and homotopy theory, §2.7, unnumbered (prose
preceding Proposition 2.11, and statement of Proposition 2.11).
Catalogue: rt-con-category-graded-b-equivariant-vector-spaces-2-cocycle. -/
instance : Zero (Hom V W) :=
  ⟨⟨0, fun _ _ _ => zero_mem _, fun _ _ => by simp only [LinearMap.zero_apply, map_zero]⟩⟩

/-- The sum of morphisms of `N`, computed on underlying linear maps.

See more: Etingof, Nikshych, Ostrik, Fusion categories and homotopy theory, §2.7, unnumbered (prose
preceding Proposition 2.11, and statement of Proposition 2.11).
Catalogue: rt-con-category-graded-b-equivariant-vector-spaces-2-cocycle. -/
instance : Add (Hom V W) :=
  ⟨fun f g => ⟨f.toLinearMap + g.toLinearMap,
    fun a v h => add_mem (f.map_mem a v h) (g.map_mem a v h),
    fun b v => by simp only [LinearMap.add_apply, f.comm, g.comm, map_add]⟩⟩

/-- The negative of a morphism of `N`.

See more: Etingof, Nikshych, Ostrik, Fusion categories and homotopy theory, §2.7, unnumbered (prose
preceding Proposition 2.11, and statement of Proposition 2.11).
Catalogue: rt-con-category-graded-b-equivariant-vector-spaces-2-cocycle. -/
instance : Neg (Hom V W) :=
  ⟨fun f => ⟨-f.toLinearMap, fun a v h => neg_mem (f.map_mem a v h),
    fun b v => by simp only [LinearMap.neg_apply, f.comm, map_neg]⟩⟩

/-- The difference of morphisms of `N`.

See more: Etingof, Nikshych, Ostrik, Fusion categories and homotopy theory, §2.7, unnumbered (prose
preceding Proposition 2.11, and statement of Proposition 2.11).
Catalogue: rt-con-category-graded-b-equivariant-vector-spaces-2-cocycle. -/
instance : Sub (Hom V W) :=
  ⟨fun f g => ⟨f.toLinearMap - g.toLinearMap,
    fun a v h => sub_mem (f.map_mem a v h) (g.map_mem a v h),
    fun b v => by simp only [LinearMap.sub_apply, f.comm, g.comm, map_sub]⟩⟩

/-- Scalar multiples of morphisms of `N` by elements of `k`.

See more: Etingof, Nikshych, Ostrik, Fusion categories and homotopy theory, §2.7, unnumbered (prose
preceding Proposition 2.11, and statement of Proposition 2.11).
Catalogue: rt-con-category-graded-b-equivariant-vector-spaces-2-cocycle. -/
instance : SMul k (Hom V W) :=
  ⟨fun c f => ⟨c • f.toLinearMap, fun a v h => Submodule.smul_mem _ c (f.map_mem a v h),
    fun b v => by simp only [LinearMap.smul_apply, f.comm, map_smul]⟩⟩

/-- Natural-number multiples of morphisms of `N`.

See more: Etingof, Nikshych, Ostrik, Fusion categories and homotopy theory, §2.7, unnumbered (prose
preceding Proposition 2.11, and statement of Proposition 2.11).
Catalogue: rt-con-category-graded-b-equivariant-vector-spaces-2-cocycle. -/
instance : SMul ℕ (Hom V W) :=
  ⟨fun n f => ⟨n • f.toLinearMap, fun a v h => Submodule.smul_of_tower_mem _ n (f.map_mem a v h),
    fun b v => by simp only [LinearMap.smul_apply, f.comm, map_nsmul]⟩⟩

/-- Integer multiples of morphisms of `N`.

See more: Etingof, Nikshych, Ostrik, Fusion categories and homotopy theory, §2.7, unnumbered (prose
preceding Proposition 2.11, and statement of Proposition 2.11).
Catalogue: rt-con-category-graded-b-equivariant-vector-spaces-2-cocycle. -/
instance : SMul ℤ (Hom V W) :=
  ⟨fun n f => ⟨n • f.toLinearMap, fun a v h => Submodule.smul_of_tower_mem _ n (f.map_mem a v h),
    fun b v => by simp only [LinearMap.smul_apply, f.comm, map_zsmul]⟩⟩

/-- Morphisms of `N` form an abelian group under pointwise addition.

See more: Etingof, Nikshych, Ostrik, Fusion categories and homotopy theory, §2.7, unnumbered (prose
preceding Proposition 2.11, and statement of Proposition 2.11).
Catalogue: rt-con-category-graded-b-equivariant-vector-spaces-2-cocycle. -/
instance : AddCommGroup (Hom V W) :=
  Function.Injective.addCommGroup Hom.toLinearMap (fun _ _ h => Hom.ext h) rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Morphisms of `N` form a `k`-vector space under pointwise operations.

See more: Etingof, Nikshych, Ostrik, Fusion categories and homotopy theory, §2.7, unnumbered (prose
preceding Proposition 2.11, and statement of Proposition 2.11).
Catalogue: rt-con-category-graded-b-equivariant-vector-spaces-2-cocycle. -/
instance : Module k (Hom V W) :=
  Function.Injective.module k ⟨⟨Hom.toLinearMap, rfl⟩, fun _ _ => rfl⟩
    (fun _ _ h => Hom.ext h) (fun _ _ => rfl)

end Hom

/-- The category `N` is preadditive: morphisms are added on underlying linear maps.

See more: Etingof, Nikshych, Ostrik, Fusion categories and homotopy theory, §2.7, unnumbered (prose
preceding Proposition 2.11, and statement of Proposition 2.11).
Catalogue: rt-con-category-graded-b-equivariant-vector-spaces-2-cocycle. -/
instance : Preadditive (EquivariantGradedSpace.{t} k φ ξ) where
  homGroup V W := inferInstanceAs (AddCommGroup (Hom V W))
  add_comp _ _ _ _ _ _ := Hom.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := Hom.ext (LinearMap.add_comp _ _ _)

/-- The category `N` is `k`-linear.

See more: Etingof, Nikshych, Ostrik, Fusion categories and homotopy theory, §2.7, unnumbered (prose
preceding Proposition 2.11, and statement of Proposition 2.11).
Catalogue: rt-con-category-graded-b-equivariant-vector-spaces-2-cocycle. -/
instance : Linear k (EquivariantGradedSpace.{t} k φ ξ) where
  homModule V W := inferInstanceAs (Module k (Hom V W))
  smul_comp _ _ _ c _ _ := Hom.ext (LinearMap.comp_smul _ c _)
  comp_smul _ _ _ _ c _ := Hom.ext (LinearMap.smul_comp c _ _)

/-- The left action `δ_g ⊗ -` of the simple object `δ_g` of `Vec_A`: the same space and right
action, with grading shifted to `(δ_g ⊗ V)_a = V_{g⁻¹ a}`.

See more: Etingof, Nikshych, Ostrik, Fusion categories and homotopy theory, §2.7, unnumbered (prose,
part of the 'Recall' paragraph).
Catalogue: rt-con-module-category-m-vec-g. -/
def shift (g : A) : EquivariantGradedSpace.{t} k φ ξ ⥤ EquivariantGradedSpace.{t} k φ ξ where
  obj V :=
    { V with
      grading := fun a => V.grading (g⁻¹ * a)
      isInternal := by
        have h := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 V.isInternal
        refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
          ⟨h.1.comp (mul_right_injective g⁻¹), ?_⟩
        rw [← h.2]
        exact Equiv.iSup_comp (g := V.grading) (Equiv.mulLeft g⁻¹)
      act_mem := fun b a v h => by simpa only [mul_assoc] using V.act_mem b _ v h }
  map f := ⟨f.toLinearMap, fun _ v h => f.map_mem _ v h, f.comm⟩

/-- The action `δ_g ⊗ -` is an additive functor.

See more: Etingof, Nikshych, Ostrik, Fusion categories and homotopy theory, §2.7, unnumbered (prose,
part of the 'Recall' paragraph).
Catalogue: rt-con-module-category-m-vec-g. -/
instance (g : A) : (shift.{t} (k := k) (φ := φ) (ξ := ξ) g).Additive where
  map_add := Hom.ext rfl

/-- The action `δ_g ⊗ -` is a `k`-linear functor.

See more: Etingof, Nikshych, Ostrik, Fusion categories and homotopy theory, §2.7, unnumbered (prose,
part of the 'Recall' paragraph).
Catalogue: rt-con-module-category-m-vec-g. -/
instance (g : A) : (shift.{t} (k := k) (φ := φ) (ξ := ξ) g).Linear k where
  map_smul _ _ := Hom.ext rfl

end EquivariantGradedSpace

/-- The `Vec_G`-module category `M(H, ψ)` attached to a subgroup `H ≤ G` and a 2-cocycle
`ψ : H × H → kˣ`, realised as the category of finite-dimensional right `k_ψ[H]`-modules in
`Vec_G`: `G`-graded spaces with a `ψ`-projective right `H`-action carrying `V_g` into `V_{gh}`. The
left `Vec_G`-action of `δ_g` is the `k`-linear functor `EquivariantGradedSpace.shift g`; simple
objects are indexed by `G ⧸ H`.

See more: Etingof, Nikshych, Ostrik, Fusion categories and homotopy theory, §2.7, unnumbered (prose,
part of the 'Recall' paragraph).
Catalogue: rt-con-module-category-m-vec-g. -/
abbrev VecGModule (k : Type u) [Field k] {G : Type v} [Group G] [DecidableEq G] (H : Subgroup G)
    (ψ : H × H → kˣ) : Type (max u v (t + 1)) :=
  EquivariantGradedSpace.{t} k H.subtype ψ

namespace VecGModule

open MonoidalCategory

variable {k : Type u} [Field k] {G : Type v} [Group G] [DecidableEq G] {H : Subgroup G}
  {ψ : H × H → kˣ}

/-- The `Vec_G`-module structure of `M(H, ψ)` on the simple objects: the monoidal category
`Discrete G` of the `δ_g` acts on the left by `δ_g ⊙ₗ V = EquivariantGradedSpace.shift g V`, and
the module associativity constraint `(δ_g ⊗ δ_{g'}) ⊙ₗ V ≅ δ_g ⊙ₗ (δ_{g'} ⊙ₗ V)` and the unit
constraint `δ_1 ⊙ₗ V ≅ V` are identity linear maps.

See more: Etingof, Nikshych, Ostrik, Fusion categories and homotopy theory, §2.7, unnumbered (prose,
part of the 'Recall' paragraph).
Catalogue: rt-con-module-category-m-vec-g. -/
instance instMonoidalLeftActionDiscrete :
    MonoidalLeftAction (Discrete G) (VecGModule.{t} k H ψ) where
  actionObj c V := (EquivariantGradedSpace.shift c.as).obj V
  actionHomLeft f V := ⟨LinearMap.id, fun a v h => by
      obtain ⟨⟨hc⟩⟩ := f
      obtain rfl := Discrete.ext hc
      exact h, fun _ _ => rfl⟩
  actionHomRight c _ _ f := (EquivariantGradedSpace.shift c.as).map f
  actionAssocIso c c' V :=
    { hom := ⟨LinearMap.id, fun a v h => by
        change v ∈ V.grading ((c.as * c'.as)⁻¹ * a) at h
        change v ∈ V.grading (c'.as⁻¹ * (c.as⁻¹ * a))
        rwa [mul_inv_rev, mul_assoc] at h, fun _ _ => rfl⟩
      inv := ⟨LinearMap.id, fun a v h => by
        change v ∈ V.grading (c'.as⁻¹ * (c.as⁻¹ * a)) at h
        change v ∈ V.grading ((c.as * c'.as)⁻¹ * a)
        rwa [mul_inv_rev, mul_assoc], fun _ _ => rfl⟩
      hom_inv_id := EquivariantGradedSpace.Hom.ext rfl
      inv_hom_id := EquivariantGradedSpace.Hom.ext rfl }
  actionUnitIso V :=
    { hom := ⟨LinearMap.id, fun a v h => by
        change v ∈ V.grading ((1 : G)⁻¹ * a) at h
        rwa [inv_one, one_mul] at h, fun _ _ => rfl⟩
      inv := ⟨LinearMap.id, fun a v h => by
        change v ∈ V.grading ((1 : G)⁻¹ * a)
        rwa [inv_one, one_mul], fun _ _ => rfl⟩
      hom_inv_id := EquivariantGradedSpace.Hom.ext rfl
      inv_hom_id := EquivariantGradedSpace.Hom.ext rfl }
  actionHom_def _ _ := EquivariantGradedSpace.Hom.ext rfl
  actionHomRight_id _ _ := EquivariantGradedSpace.Hom.ext rfl
  id_actionHomLeft _ _ := EquivariantGradedSpace.Hom.ext rfl
  actionHom_comp _ _ _ _ := EquivariantGradedSpace.Hom.ext rfl
  actionAssocIso_hom_naturality _ _ _ := EquivariantGradedSpace.Hom.ext rfl
  actionUnitIso_hom_naturality _ := EquivariantGradedSpace.Hom.ext rfl
  whiskerLeft_actionHomLeft _ _ _ _ _ := EquivariantGradedSpace.Hom.ext rfl
  whiskerRight_actionHomLeft _ _ _ := EquivariantGradedSpace.Hom.ext rfl
  associator_actionHom _ _ _ _ := EquivariantGradedSpace.Hom.ext rfl
  leftUnitor_actionHom _ _ := EquivariantGradedSpace.Hom.ext rfl
  rightUnitor_actionHom _ _ := EquivariantGradedSpace.Hom.ext rfl

end VecGModule

/-- The laws of the transport isomorphisms of a `G`-extension `C = ⊕_g C_g` of `D = C_e`, as an
abstract structure: for a family of groups `Z_g` (in the source `Z_g = Aut_D(C_g)`), isomorphisms
`i_{f,g} : Z_g ≃* Z_{gf}` and `j_{f,g} : Z_g ≃* Z_{fg}` with `i_{fh,g} = i_{h,gf} ∘ i_{f,g}`,
`j_{fh,g} = j_{f,hg} ∘ j_{h,g}` and `i_{f,hg} ∘ j_{h,g} = j_{h,gf} ∘ i_{f,g}` (equalities across
`g(fh) = (gf)h`, as `HEq`).

See more: Etingof, Nikshych, Ostrik, Fusion categories and homotopy theory, §8.2, unnumbered
Catalogue: rt-con-transport-isomorphisms-i-f-g-j-f-g-between-grading-component. -/
structure ExtensionTransport (G : Type*) [Group G] (Z : G → Type*) [∀ g, Group (Z g)] where
  /-- `i_{f,g} : Z_g ≃* Z_{gf}`. -/
  i : ∀ f g : G, Z g ≃* Z (g * f)
  /-- `j_{f,g} : Z_g ≃* Z_{fg}`. -/
  j : ∀ f g : G, Z g ≃* Z (f * g)
  /-- `i_{fh,g} = i_{h,gf} ∘ i_{f,g}`. -/
  i_mul : ∀ (f h g : G) (b : Z g), HEq (i (f * h) g b) (i h (g * f) (i f g b))
  /-- `j_{fh,g} = j_{f,hg} ∘ j_{h,g}`. -/
  j_mul : ∀ (f h g : G) (b : Z g), HEq (j (f * h) g b) (j f (h * g) (j h g b))
  /-- `i_{f,hg} ∘ j_{h,g} = j_{h,gf} ∘ i_{f,g}`. -/
  i_comm_j : ∀ (f h g : G) (b : Z g), HEq (i f (h * g) (j h g b)) (j h (g * f) (i f g b))

end CategoryTheory
