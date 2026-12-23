/-
Tests for the mapping class group of an extended surface.
-/
import Canon.Bordism.ExtendedMappingClassGroup
import Canon.Bordism.ExtendedSurfaceMappingClassGroup
import Canon.Bordism.ExtendedMorphism.Sanity
import Canon.Bordism.ParametrizedSurface.Sanity
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferential
import Canon.Lemmas.Bordism.ExtendedTorusTwists
import Canon.Lemmas.Bordism.MappingCylinderMap
import Canon.Lemmas.Checks.ExtendedMorphism
import Canon.Lemmas.FurtherTheory.Bordism.SphereDiscTrick

/-!
# Tests for the mapping class group of an extended surface

* The product is the composition of extended morphisms, the second factor first: the class of a
  product of the classes of two diffeomorphisms is the class of the composed diffeomorphism, and
  the integer is the sum of the two integers and of Wall's triple index, for every intersection
  form of the surface.  The unit is `(id, 0)` and the inverse of `(f, n)` is `(f⁻¹, -n)`.
  With the integers `-n` the index has the opposite sign, and the group is isomorphic.
* The central extension: forgetting the integer is onto the isotopy classes and carries products
  to composed classes; the elements `(id, n)` are the values of an injective homomorphism from
  the integers, they are central, and two elements lie over the same class exactly when they
  differ by one of them.  Forgetting the integer is a homomorphism onto the mapping class group
  `Surface.Mod` of the surface, whose kernel is the image of the integers.
* The cocycle `c(f₂, f₁)` with `(f₂, 0) * (f₁, 0) = (f₂ f₁, c(f₂, f₁))` is Wall's triple index
  `σ((f₂ f₁)_* L, (f₂)_* L, L)`; it satisfies the cocycle identity and vanishes when one class is
  the class of the identity.  The integers add up when a factor carries the Lagrangian subspace
  to itself, and on a surface whose first cohomology vanishes.
* Mapping cylinders: gluing the mapping cylinder of `f` with the weight `n` to that of `g` with
  the weight `k` gives the mapping cylinder of `g ∘ f` with the weight of `(g, k) * (f, n)`.
* The groupoid: the extended surfaces of a collection, with the extended morphisms between them
  and their composition, form a groupoid, in which the group of endomorphisms of an extended
  surface is its mapping class group.  Conjugation by an extended morphism is an isomorphism
  of the mapping class groups of its source and its target; there is no extended morphism from
  the empty extended surface to one which is not empty.
* The marked surfaces of Andersen and Ueno: without marked points `(f, s) ↦ (f, -s)` is an
  isomorphism of their extended mapping class group, whose product subtracts Wall's triple index,
  with that of the extended surface.
* The disc `D`, the annulus `A` and the pair of pants `P`: `M(D)` is isomorphic to the mapping
  class group of the empty extended surface; `M(A)` maps onto the permutations of its circles
  times the integers and contains the Dehn twist, so it is not infinite cyclic; `M(P)` is not
  commutative.  The closed surfaces are the case without circles, by a homomorphism; on the torus
  the square of a Dehn twist with the integer `0` has the integer `-1`.
* The closed case of surfaces with parametrised boundary: a closed extended surface is a
  parametrised one without circles, and sending `(f, n)` to the morphism of that surface given by
  `f` and `n` carries products to composites, so the two composition laws agree.
* Values.  The mapping class group of the empty extended surface is the group of integers; on
  the 2-sphere the integers add up.  On the torus `ℝ² / ℤ²` with the winding classes `a` and
  `b`, the Dehn twist `T : (x, y) ↦ (x + y, y)` and the line of `a` have
  `(T, n₂) * (T, n₁) = (T ∘ T, n₂ + n₁ - 1)`, so `(T, 0) ^ 2 = (T ∘ T, -1)` and the elements
  `(f, 0)` are not closed under the product; with the line of `b`, which `T` fixes,
  `(T, n₂) * (T, n₁) = (T ∘ T, n₂ + n₁)`, and the two groups are isomorphic.  The twist
  `U : (x, y) ↦ (x, x + y)` has `(U, n₂) * (T, n₁) = (U ∘ T, n₂ + n₁)`, whose class carries the
  line of `a` onto the line of `2 a - b`, and which is not `(T, n₁) * (U, n₂)`: the group is not
  commutative.
-/

namespace BordismB.ExtendedSurfaceMappingClassGroupSanity

open scoped Manifold ContDiff
open AlgebraicTopology BordismB.ClosedOrientedManifold

variable {Y : ExtendedSurface}

section Product

/-- The elements of the group as extended morphisms of the extended surface to itself: the same
pairs. -/
noncomputable def toMorphism (Y : ExtendedSurface) :
    Y.extendedMappingClassGroup ≃ ExtendedMorphism Y Y :=
  _root_.Equiv.refl _

/-- **The product is the composition of extended morphisms**: the bijection of the group with the
extended morphisms of `Y` to itself carries `g * f` to the composite `g ∘ f`, the extended morphism
`f` followed by `g`. -/
theorem toMorphism_mul (g f : Y.extendedMappingClassGroup) :
    toMorphism Y (g * f) = (toMorphism Y g).comp (toMorphism Y f) :=
  rfl

/-- **The product formula**:
`(f₂, n₂) * (f₁, n₁) = (f₂ f₁, n₂ + n₁ + σ((f₂ f₁)_* L, (f₂)_* L, L))`. -/
theorem mk_mul_mk (c₂ c₁ : IsotopyClass Y.surface Y.surface) (n₂ n₁ : ℤ) :
    (⟨c₂, n₂⟩ * ⟨c₁, n₁⟩ : Y.extendedMappingClassGroup) =
      ⟨c₂.comp c₁, n₂ + n₁ + Y.wallIndex ((c₂.comp c₁).push Y.lagrangian)
        (c₂.push Y.lagrangian) Y.lagrangian (Y.intersectionForm_push_apply_eq_zero _)
        (Y.intersectionForm_push_apply_eq_zero _) Y.intersectionForm_apply_eq_zero⟩ :=
  rfl

/-- **The class of a product** of the classes of two diffeomorphisms is the class of the
composed diffeomorphism, the diffeomorphism of the second factor first. -/
theorem fst_mk_mul_mk (g f : OrientedDiffeo Y.surface Y.surface) (n₂ n₁ : ℤ) :
    (⟨IsotopyClass.mk g, n₂⟩ * ⟨IsotopyClass.mk f, n₁⟩ : Y.extendedMappingClassGroup).1 =
      IsotopyClass.mk (f.trans g) ∧ ∀ x, (f.trans g).1 x = g.1 (f.1 x) :=
  ⟨rfl, fun _ => rfl⟩

/-- **The integer of a product**, for every intersection form `β` of the surface: the sum of
the two integers and of Wall's triple index for `β` of the subspaces onto which the class of the
product and the class of the first factor carry the Lagrangian subspace, and of the Lagrangian
subspace.  The choice of the intersection form in the definition does not matter. -/
theorem snd_mul (g f : Y.extendedMappingClassGroup)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ Y.surface.carrier ℝ 1)}
    (hβ : Y.surface.IsCupPairing (p := 1) (q := 1) ℝ β)
    (hA : ∀ a ∈ (g.1.comp f.1).push Y.lagrangian, ∀ b ∈ (g.1.comp f.1).push Y.lagrangian,
      β a b = 0)
    (hB : ∀ a ∈ g.1.push Y.lagrangian, ∀ b ∈ g.1.push Y.lagrangian, β a b = 0)
    (hC : ∀ a ∈ Y.lagrangian, ∀ b ∈ Y.lagrangian, β a b = 0) :
    (g * f).2 = g.2 + f.2 + β.wallTripleIndex hA hB hC :=
  (toMorphism Y g).comp_snd (toMorphism Y f) hβ rfl rfl rfl hA hB hC

/-- **The sign of the index is a convention**: there is a group of the same pairs in which the
integer of a product gets the index `σ((f₂ f₁)_* L, L, (f₂)_* L) = -σ((f₂ f₁)_* L, (f₂)_* L, L)`
instead, and `(f, n) ↦ (f, -n)` is an isomorphism onto it. -/
theorem exists_mulEquiv_of_neg (Y : ExtendedSurface) :
    ∃ _ : Group (IsotopyClass Y.surface Y.surface × ℤ),
      (∀ c₂ c₁ n₂ n₁, ((c₂, n₂) * (c₁, n₁) : IsotopyClass Y.surface Y.surface × ℤ) =
        (c₂.comp c₁, n₂ + n₁ + Y.wallIndex ((c₂.comp c₁).push Y.lagrangian) Y.lagrangian
          (c₂.push Y.lagrangian) (Y.intersectionForm_push_apply_eq_zero _)
          Y.intersectionForm_apply_eq_zero (Y.intersectionForm_push_apply_eq_zero _))) ∧
      ∃ e : Y.extendedMappingClassGroup ≃* IsotopyClass Y.surface Y.surface × ℤ,
        ∀ f, e f = (f.1, -f.2) := by
  let e : IsotopyClass Y.surface Y.surface × ℤ ≃ Y.extendedMappingClassGroup :=
    (_root_.Equiv.refl _).prodCongr (_root_.Equiv.neg ℤ)
  refine ⟨e.group, fun c₂ c₁ n₂ n₁ => ?_, ?_⟩
  · refine Prod.ext rfl ?_
    rw [ExtendedSurface.wallIndex, LinearMap.BilinForm.wallTripleIndex_swap]
    change -(-n₂ + -n₁ + _) = _
    rw [neg_add, neg_add, neg_neg, neg_neg]
    rfl
  · let _ := e.group
    exact ⟨e.mulEquiv.symm, fun f => rfl⟩

/-- **The unit** is `(id, 0)`: the class of the identity diffeomorphism with the integer `0`. -/
theorem one_eq :
    (1 : Y.extendedMappingClassGroup) = ⟨IsotopyClass.mk (OrientedDiffeo.refl Y.surface), 0⟩ :=
  rfl

/-- **The inverse** of `(f, n)` is `(f⁻¹, -n)`: the class of the inverse diffeomorphism with the
opposite integer. -/
theorem inv_mk (f : OrientedDiffeo Y.surface Y.surface) (n : ℤ) :
    (⟨IsotopyClass.mk f, n⟩⁻¹ : Y.extendedMappingClassGroup) = ⟨IsotopyClass.mk f.symm, -n⟩ :=
  rfl

/-- **The product is the gluing of weighted mapping cylinders**: every gluing of the mapping
cylinder of `f` with the weight `n` to that of `g` with the weight `k` is, up to equivalence, the
mapping cylinder of `f` followed by `g`, and its weight is the integer of `(g, k) * (f, n)`. -/
theorem mul_eq_of_isGluing_mappingCylinder {Y : ExtendedSurface}
    (f g : OrientedDiffeo Y.surface Y.surface) (n k : ℤ) (X : ExtendedBordismB Y Y)
    (j₁ j₂ : (cylinder Y.surface).carrier → X.toBordismB.carrier)
    (h : ExtendedBordismB.IsGluing { ExtendedBordismB.mappingCylinder f.1 f.2 with weight := n }
      { ExtendedBordismB.mappingCylinder g.1 g.2 with weight := k } X j₁ j₂) :
    Hom.mk X.toBordismB =
        Hom.mk (ExtendedBordismB.mappingCylinder (f.trans g).1 (f.trans g).2).toBordismB ∧
      X.weight =
        (⟨IsotopyClass.mk g, k⟩ * ⟨IsotopyClass.mk f, n⟩ : Y.extendedMappingClassGroup).2 := by
  obtain ⟨h, β, hβ, hX⟩ := h
  refine ⟨Eq.symm ?_, ?_⟩
  · refine (ExtendedTQFTB.mk_mappingCylinder_toBordismB (f.trans g).2).trans ?_
    refine Eq.trans ?_ (Hom.mk_comp_mk_eq_of_isGluing h)
    change _ = (Hom.mk ((cylinder Y.surface).relabelIn f.1 f.2)).comp
      (Hom.mk ((cylinder Y.surface).relabelIn g.1 g.2))
    rw [← Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder f.1 f.2),
      ← Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder g.1 g.2)]
    exact (Hom.ofDiffeo_comp_ofDiffeo f.1 f.2 g.1 g.2).symm
  · have hw := maslovIndexB_mappingCylinder Y f g
    rw [Y.isIntersectionForm_intersectionForm.eq hβ] at hw
    rw [hX]
    show n + k - _ = k + n + _
    erw [hw]
    rw [sub_neg_eq_add, add_comm n k]
    rfl

end Product

section Extension

/-- **Forgetting the integer is onto the isotopy classes and carries products to composed
classes**, the unit to the class of the identity and inverses to inverse classes. -/
theorem fst_surjective_and_mul :
    Function.Surjective (fun f : Y.extendedMappingClassGroup => f.1) ∧
      (∀ g f : Y.extendedMappingClassGroup, (g * f).1 = g.1.comp f.1) ∧
      (1 : Y.extendedMappingClassGroup).1 = IsotopyClass.id Y.surface ∧
      ∀ f : Y.extendedMappingClassGroup, f⁻¹.1 = f.1.inv :=
  ⟨fun c => ⟨⟨c, 0⟩, rfl⟩, fun _ _ => rfl, rfl, fun _ => rfl⟩

/-- **Multiplying by `(id, m)` on the left adds `m` to the integer**:
`(id, m) * (f, n) = (f, m + n)`. -/
theorem mk_id_mul (m : ℤ) (f : Y.extendedMappingClassGroup) :
    (⟨IsotopyClass.id Y.surface, m⟩ * f : Y.extendedMappingClassGroup) = ⟨f.1, m + f.2⟩ :=
  ((toMorphism Y f).comp_central m).1

/-- **Multiplying by `(id, m)` on the right adds `m` to the integer**:
`(f, n) * (id, m) = (f, n + m)`. -/
theorem mul_mk_id (m : ℤ) (f : Y.extendedMappingClassGroup) :
    (f * ⟨IsotopyClass.id Y.surface, m⟩ : Y.extendedMappingClassGroup) = ⟨f.1, f.2 + m⟩ :=
  ((toMorphism Y f).comp_central m).2

/-- The homomorphism `m ↦ (id, m)` from the integers to the mapping class group of an extended
surface. -/
noncomputable def central (Y : ExtendedSurface) :
    Multiplicative ℤ →* Y.extendedMappingClassGroup where
  toFun m := ⟨IsotopyClass.id Y.surface, Multiplicative.toAdd m⟩
  map_one' := rfl
  map_mul' m n := (ExtendedMorphism.comp_central (Y₁ := Y) (Y₂ := Y)
    ⟨IsotopyClass.id Y.surface, Multiplicative.toAdd n⟩ (Multiplicative.toAdd m)).1.symm

/-- The value of the homomorphism of the integers at `m` is `(id, m)`. -/
theorem central_ofAdd (m : ℤ) :
    central Y (Multiplicative.ofAdd m) = ⟨IsotopyClass.id Y.surface, m⟩ :=
  rfl

/-- **The integers embed**: the homomorphism `m ↦ (id, m)` is injective. -/
theorem central_injective : Function.Injective (central Y) :=
  fun _ _ h => congrArg Prod.snd h

/-- **The elements `(id, m)` are central.** -/
theorem central_mem_center (m : Multiplicative ℤ) :
    central Y m ∈ Subgroup.center (Y.extendedMappingClassGroup) :=
  Subgroup.mem_center_iff.2 fun f => by
    exact (mul_mk_id m.toAdd f).trans ((congrArg (Prod.mk f.1) (add_comm _ _)).trans
      (mk_id_mul m.toAdd f).symm)

/-- **The fibres of the map which forgets the integer are the cosets of the integers**: two
elements lie over the same isotopy class exactly when one is the other times some `(id, m)`. -/
theorem fst_eq_iff (f g : Y.extendedMappingClassGroup) :
    f.1 = g.1 ↔ ∃ m : Multiplicative ℤ, g = central Y m * f := by
  constructor
  · intro h
    refine ⟨Multiplicative.ofAdd (g.2 - f.2), ?_⟩
    have e : g = (f.1, g.2 - f.2 + f.2) := Prod.ext h.symm (sub_add_cancel _ _).symm
    exact e.trans (mk_id_mul (g.2 - f.2) f).symm
  · rintro ⟨m, rfl⟩
    exact (IsotopyClass.id_comp _).symm

/-- The mapping class, in the mapping class group `Surface.Mod` of the surface, of an element
`(f, n)` of the mapping class group of an extended surface: the class of a diffeomorphism of the
isotopy class `f`, the integer being forgotten.  It is a homomorphism of groups. -/
noncomputable def toMod (Y : ExtendedSurface) :
    Y.extendedMappingClassGroup →* Surface.Mod Y.surface.orientation ∅ where
  toFun f := Quot.liftOn f.1
    (fun d => (QuotientGroup.mk
      ⟨d.1.toHomeomorph, OrientedDiffeo.toHomeomorph_mem_diffeoGroup d⟩ :
        Surface.Mod Y.surface.orientation ∅))
    fun d e h => ((IsotopyClass.mk_eq_mk_iff_mod d e _ _ rfl rfl).1).1 (Quot.sound h)
  map_one' := rfl
  map_mul' g f := by
    obtain ⟨cg, ng⟩ := g
    obtain ⟨cf, nf⟩ := f
    induction cg using Quot.ind with | mk g₀ => ?_
    induction cf using Quot.ind with | mk f₀ => ?_
    rfl

/-- **The homomorphism to the mapping class group of the surface** sends `(f, n)` to the
mapping class of the diffeomorphism `f`. -/
theorem toMod_mk {Y : ExtendedSurface} (f : OrientedDiffeo Y.surface Y.surface) (n : ℤ) :
    toMod Y ⟨IsotopyClass.mk f, n⟩ =
      QuotientGroup.mk ⟨f.1.toHomeomorph, OrientedDiffeo.toHomeomorph_mem_diffeoGroup f⟩ :=
  rfl

/-- **Every mapping class of the surface is the class of an element**: the homomorphism to the
mapping class group of the surface is surjective. -/
theorem toMod_surjective (Y : ExtendedSurface) : Function.Surjective (toMod Y) := by
  intro a
  induction a using QuotientGroup.induction_on with | H φ => ?_
  obtain ⟨φ, hφ⟩ := φ
  exact ⟨⟨IsotopyClass.mk ⟨⟨φ.toEquiv, Surface.contMDiff_of_mem_diffeoGroup hφ,
    Surface.contMDiff_symm_of_mem_diffeoGroup hφ⟩, hφ.1.1.2.2⟩, 0⟩, rfl⟩

/-- **The kernel of the homomorphism to the mapping class group of the surface is the image of
the integers**: an element has the trivial mapping class exactly when it is some `(id, m)`.  So
the mapping class group of an extended surface is a central extension of the mapping class group of
its surface by the integers. -/
theorem ker_toMod (Y : ExtendedSurface) : (toMod Y).ker = (central Y).range := by
  ext f
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  obtain ⟨c, n⟩ := f
  induction c using Quot.ind with | mk f₀ => ?_
  constructor
  · intro h
    refine ⟨Multiplicative.ofAdd n, Prod.ext ?_ rfl⟩
    exact (((IsotopyClass.mk_eq_mk_iff_mod (OrientedDiffeo.refl Y.surface) f₀ _ _ rfl rfl).1).2
      h.symm)
  · rintro ⟨m, hm⟩
    rw [← hm]
    rfl

/-- The cocycle of the mapping class group of an extended surface on two isotopy classes, for
the section `f ↦ (f, 0)` of the map which forgets the integer: the integer `c(f₂, f₁)` with
`(f₂, 0) * (f₁, 0) = (f₂ f₁, c(f₂, f₁))`. -/
noncomputable def cocycle (Y : ExtendedSurface) (c₂ c₁ : IsotopyClass Y.surface Y.surface) : ℤ :=
  (⟨c₂, 0⟩ * ⟨c₁, 0⟩ : Y.extendedMappingClassGroup).2

/-- **The cocycle is Wall's triple index** `c(f₂, f₁) = σ((f₂ f₁)_* L, (f₂)_* L, L)` of the
subspaces onto which `f₂ f₁` and `f₂` carry the Lagrangian subspace `L`, and of `L`. -/
theorem cocycle_eq_wallIndex (c₂ c₁ : IsotopyClass Y.surface Y.surface) :
    cocycle Y c₂ c₁ = Y.wallIndex ((c₂.comp c₁).push Y.lagrangian) (c₂.push Y.lagrangian)
      Y.lagrangian (Y.intersectionForm_push_apply_eq_zero _)
      (Y.intersectionForm_push_apply_eq_zero _) Y.intersectionForm_apply_eq_zero := by
  change (0 : ℤ) + 0 + _ = _
  ring

/-- **The product in terms of the cocycle**:
`(f₂, n₂) * (f₁, n₁) = (f₂ f₁, n₂ + n₁ + c(f₂, f₁))`. -/
theorem mk_mul_mk_eq_cocycle (c₂ c₁ : IsotopyClass Y.surface Y.surface) (n₂ n₁ : ℤ) :
    (⟨c₂, n₂⟩ * ⟨c₁, n₁⟩ : Y.extendedMappingClassGroup) = ⟨c₂.comp c₁, n₂ + n₁ + cocycle Y c₂ c₁⟩ :=
  Prod.ext rfl (by
    rw [cocycle_eq_wallIndex]
    rfl)

/-- **The cocycle identity**: `c(f₂, f₁) - c(f₃ f₂, f₁) + c(f₃, f₂ f₁) - c(f₃, f₂) = 0`, which
is the associativity of the product of `(f₃, 0)`, `(f₂, 0)` and `(f₁, 0)`. -/
theorem cocycle_identity (c₃ c₂ c₁ : IsotopyClass Y.surface Y.surface) :
    cocycle Y c₂ c₁ - cocycle Y (c₃.comp c₂) c₁ + cocycle Y c₃ (c₂.comp c₁) -
      cocycle Y c₃ c₂ = 0 := by
  have h := congrArg Prod.snd (mul_assoc (G := Y.extendedMappingClassGroup) ⟨c₃, 0⟩ ⟨c₂, 0⟩ ⟨c₁, 0⟩)
  rw [mk_mul_mk_eq_cocycle c₃ c₂, mk_mul_mk_eq_cocycle _ c₁, mk_mul_mk_eq_cocycle c₂ c₁,
    mk_mul_mk_eq_cocycle c₃ _] at h
  have h' : (0 : ℤ) + 0 + cocycle Y c₃ c₂ + 0 + cocycle Y (c₃.comp c₂) c₁ =
      0 + (0 + 0 + cocycle Y c₂ c₁) + cocycle Y c₃ (c₂.comp c₁) := h
  linarith

/-- **The cocycle is normalised**: `c(id, f) = 0` and `c(f, id) = 0`. -/
theorem cocycle_id (c : IsotopyClass Y.surface Y.surface) :
    cocycle Y (IsotopyClass.id Y.surface) c = 0 ∧ cocycle Y c (IsotopyClass.id Y.surface) = 0 := by
  have h := ExtendedMorphism.comp_central (Y₁ := Y) (Y₂ := Y) ⟨c, 0⟩ 0
  exact ⟨(congrArg Prod.snd h.1).trans (add_zero 0), (congrArg Prod.snd h.2).trans (add_zero 0)⟩

/-- **The integers add up when the first factor carries the Lagrangian subspace to itself**:
if `(f₂)_* L = L`, the integer of `(f₂, n₂) * (f₁, n₁)` is `n₂ + n₁`. -/
theorem snd_mul_of_push_eq (g f : Y.extendedMappingClassGroup)
    (h : g.1.push Y.lagrangian = Y.lagrangian) : (g * f).2 = g.2 + f.2 :=
  ExtendedMorphism.snd_comp_of_push_eq g f h

/-- **The integers add up when the second factor carries the Lagrangian subspace to itself**:
if `(f₁)_* L = L`, the integer of `(f₂, n₂) * (f₁, n₁)` is `n₂ + n₁`. -/
theorem snd_mul_of_push_eq_right (g f : Y.extendedMappingClassGroup)
    (h : f.1.push Y.lagrangian = Y.lagrangian) : (g * f).2 = g.2 + f.2 :=
  ExtendedMorphism.snd_comp_of_push_eq_right g f h

/-- **No extension when the first cohomology vanishes**: the integers of a product add up, so
the group is the product of the group of isotopy classes and the integers. -/
theorem snd_mul_of_subsingleton [Subsingleton (singularCohomologyB ℝ Y.surface.carrier ℝ 1)]
    (g f : Y.extendedMappingClassGroup) : (g * f).2 = g.2 + f.2 :=
  ExtendedMorphism.snd_comp_of_push_eq g f (Subsingleton.elim _ _)

end Extension

section Groupoid

variable {Y₁ Y₂ : ExtendedSurface}

/-- **The mapping class groupoid** `M(𝒴)` of a collection `𝒴` of extended surfaces: its objects
are the extended surfaces of `𝒴`, the morphisms between two of them are the extended morphisms,
and they compose by the composition of extended morphisms.  The units of the mapping class groups
are its identities and the inverse of an extended morphism is its inverse. -/
noncomputable abbrev groupoid (𝒴 : Set ExtendedSurface) : CategoryTheory.Groupoid 𝒴 where
  Hom Y₁ Y₂ := ExtendedMorphism Y₁.1 Y₂.1
  id Y := (1 : Y.1.extendedMappingClassGroup)
  comp f g := g.comp f
  id_comp f := ExtendedMorphism.comp_id f
  comp_id f := ExtendedMorphism.id_comp f
  assoc f g h := (ExtendedMorphism.assoc h g f).symm
  inv f := f.inv
  inv_comp f := ExtendedMorphism.comp_inv f
  comp_inv f := ExtendedMorphism.inv_comp f

/-- **The mapping class group is the group of endomorphisms of an object of the mapping class
groupoid**: the identity on pairs is an isomorphism of the two groups. -/
theorem exists_mulEquiv_end (𝒴 : Set ExtendedSurface) (Y : 𝒴) :
    letI := groupoid 𝒴
    ∃ e : Y.1.extendedMappingClassGroup ≃* CategoryTheory.End Y, ∀ g, e g = toMorphism Y.1 g :=
  letI := groupoid 𝒴
  ⟨{ toMorphism Y.1 with map_mul' := fun _ _ => rfl }, fun _ => rfl⟩

/-- Conjugation by an extended morphism `f : (Y₁, L₁) → (Y₂, L₂)`: the isomorphism
`g ↦ f ∘ g ∘ f⁻¹` of the mapping class group of `(Y₁, L₁)` with that of `(Y₂, L₂)`. -/
noncomputable def conj (f : ExtendedMorphism Y₁ Y₂) :
    Y₁.extendedMappingClassGroup ≃* Y₂.extendedMappingClassGroup where
  toFun g := (toMorphism Y₂).symm (f.comp ((toMorphism Y₁ g).comp f.inv))
  invFun g := (toMorphism Y₁).symm (f.inv.comp ((toMorphism Y₂ g).comp f))
  left_inv g := (toMorphism Y₁).injective <| by
    change f.inv.comp ((f.comp ((toMorphism Y₁ g).comp f.inv)).comp f) = toMorphism Y₁ g
    rw [ExtendedMorphism.assoc f, ExtendedMorphism.assoc (toMorphism Y₁ g),
      ExtendedMorphism.inv_comp, ExtendedMorphism.comp_id, ← ExtendedMorphism.assoc,
      ExtendedMorphism.inv_comp, ExtendedMorphism.id_comp]
  right_inv g := (toMorphism Y₂).injective <| by
    change f.comp ((f.inv.comp ((toMorphism Y₂ g).comp f)).comp f.inv) = toMorphism Y₂ g
    rw [ExtendedMorphism.assoc f.inv, ExtendedMorphism.assoc (toMorphism Y₂ g),
      ExtendedMorphism.comp_inv, ExtendedMorphism.comp_id, ← ExtendedMorphism.assoc,
      ExtendedMorphism.comp_inv, ExtendedMorphism.id_comp]
  map_mul' g g' := (toMorphism Y₂).injective <| by
    change f.comp (((toMorphism Y₁ g).comp (toMorphism Y₁ g')).comp f.inv) =
      (f.comp ((toMorphism Y₁ g).comp f.inv)).comp (f.comp ((toMorphism Y₁ g').comp f.inv))
    rw [ExtendedMorphism.assoc f ((toMorphism Y₁ g).comp f.inv),
      ExtendedMorphism.assoc (toMorphism Y₁ g) f.inv, ← ExtendedMorphism.assoc f.inv f,
      ExtendedMorphism.inv_comp, ExtendedMorphism.id_comp,
      ExtendedMorphism.assoc (toMorphism Y₁ g) (toMorphism Y₁ g')]

/-- **The mapping class groups of two extended surfaces with an extended morphism between them
are isomorphic.**  In particular the mapping class group of an extended surface depends on its
Lagrangian subspace only up to isomorphism: the identity class with any integer is an extended
morphism between two extended surfaces on the same surface. -/
theorem nonempty_mulEquiv (f : ExtendedMorphism Y₁ Y₂) :
    Nonempty (Y₁.extendedMappingClassGroup ≃* Y₂.extendedMappingClassGroup) :=
  ⟨conj f⟩

/-- **There is no extended morphism from the empty extended surface to an extended surface which
is not empty**: not every two objects of a mapping class groupoid are joined. -/
theorem isEmpty_extendedMorphism_empty (Y : ExtendedSurface) [Nonempty Y.surface.carrier] :
    IsEmpty (ExtendedMorphism ExtendedSurface.empty Y) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨c, -⟩ := f
  induction c using Quot.ind with | mk d => ?_
  exact (isEmptyElim (α := ExtendedSurface.empty.surface.carrier)
    (d.1.symm (Classical.arbitrary Y.surface.carrier)) : False)

/-- **The group of a marked surface.**  Without marked points `(f, s) ↦ (f, -s)` is an isomorphism of
the extended mapping class group of a marked surface, whose product subtracts Wall's triple index
from the sum of the integers, with that of the extended surface with the real span of the Lagrangian
subgroup. -/
theorem exists_mulEquiv_markedSurface {S : MarkedSurface} (hS : S.points = ∅) :
    ∃ e : MarkedSurface.Morphism S S ≃*
        (Checks.ExtendedMorphism.extend S).extendedMappingClassGroup,
      ∀ (f : MarkedSurface.Morphism.MarkedDiffeo S S) (s : ℤ),
        e ⟨Quot.mk _ f, s⟩ = ⟨IsotopyClass.mk ⟨f.1, f.2.1⟩, -s⟩ :=
  ⟨{ Equiv.ofBijective _ (Checks.ExtendedMorphism.bijective_ofMarked hS hS) with
      map_mul' := Checks.ExtendedMorphism.ofMarked_comp }, fun _ _ => rfl⟩

end Groupoid

section Parametrized

open ParametrizedSurface

/-- The element `(f, n)` as a morphism of the surface with parametrised boundary, here empty:
the class of `f` up to isotopy through homeomorphisms, and `n`. -/
noncomputable def toParametrized (Y : ExtendedSurface) (f : Y.extendedMappingClassGroup) :
    Morphism (ParametrizedSurfaceSanity.ofClosed Y) (ParametrizedSurfaceSanity.ofClosed Y) where
  perm := _root_.Equiv.refl Empty
  isotopyClass := Quot.liftOn (r := OrientedDiffeo.Isotopic) f.1
    (fun d => Quot.mk _ ⟨d.1.toHomeomorph,
      Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
        (fun x _ => d.1.mdifferentiable (by simp) x) (fun x _ => d.2 x), fun i => i.elim⟩)
    fun d e ⟨F, hF, h0, h1⟩ => Quot.sound
      ⟨⟨fun p => (F (p.1 : ℝ)).toFun p.2, hF.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩,
        fun x => (show (F 0).toFun x = d.toFun x by rw [h0]),
        fun x => (show (F 1).toFun x = e.toFun x by rw [h1]),
        fun t => ⟨⟨(F t).1.toHomeomorph,
          Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
            (fun x _ => (F t).1.mdifferentiable (by simp) x) (fun x _ => (F t).2 x),
          fun i => i.elim⟩, fun _ => rfl⟩⟩
  weight := f.2

/-- **The composition laws agree with those of surfaces with boundary**: on a closed surface, as
on one with parametrised boundary, the classes compose and the integers add up to Wall's triple
index, so products go to composites and the unit to the identity. -/
theorem toParametrized_mul {Y : ExtendedSurface} (g f : Y.extendedMappingClassGroup) :
    toParametrized Y (g * f) = (toParametrized Y g).comp (toParametrized Y f) := by
  obtain ⟨cg, ng⟩ := g
  obtain ⟨cf, nf⟩ := f
  induction cg using Quot.ind with | mk g₀ => ?_
  induction cf using Quot.ind with | mk f₀ => ?_
  refine Morphism.ext rfl HEq.rfl ?_
  have hA := Y.intersectionForm_push_apply_eq_zero
    ((IsotopyClass.mk g₀).comp (IsotopyClass.mk f₀))
  have hB := Y.intersectionForm_push_apply_eq_zero (IsotopyClass.mk g₀)
  have e : (toParametrized Y ⟨IsotopyClass.mk g₀, ng⟩).push
      ((toParametrized Y ⟨IsotopyClass.mk f₀, nf⟩).push Y.lagrangian) =
      ((IsotopyClass.mk g₀).comp (IsotopyClass.mk f₀)).push Y.lagrangian := by
    rw [IsotopyClass.comp_push]
    rfl
  refine Eq.symm ((ParametrizedSurfaceSanity.comp_weight_eq_wallTripleIndex _ _
    (by rw [ParametrizedSurfaceSanity.form_ofClosed]; erw [e]; exact hA)
    (by rw [ParametrizedSurfaceSanity.form_ofClosed]; exact hB)).trans ?_)
  simp only [ParametrizedSurfaceSanity.form_ofClosed]
  congr 2

/-- The unit goes to the identity and the integer is the weight. -/
theorem toParametrized_one {Y : ExtendedSurface} (f : Y.extendedMappingClassGroup) :
    toParametrized Y 1 = Morphism.id (ParametrizedSurfaceSanity.ofClosed Y) ∧
      (toParametrized Y f).weight = f.2 :=
  ⟨rfl, rfl⟩

end Parametrized

section Values

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- **The mapping class group of the empty extended surface is the group of integers**: the
empty surface has only one isotopy class of diffeomorphisms, and the integers add up. -/
noncomputable def emptyMulEquiv :
    ExtendedSurface.empty.extendedMappingClassGroup ≃* Multiplicative ℤ where
  toFun f := Multiplicative.ofAdd f.2
  invFun m := ⟨IsotopyClass.id _, Multiplicative.toAdd m⟩
  left_inv f := Prod.ext (ExtendedMorphism.comp_empty ⟨IsotopyClass.id _, f.2⟩ f).1 rfl
  right_inv _ := rfl
  map_mul' g f := (ExtendedMorphism.comp_empty g f).2

/-- The isomorphism of the mapping class group of the empty extended surface with the integers
sends an element to its integer. -/
theorem emptyMulEquiv_apply (f : ExtendedSurface.empty.extendedMappingClassGroup) :
    emptyMulEquiv f = Multiplicative.ofAdd f.2 :=
  rfl

/-- **On the 2-sphere the integers add up**: the mapping class group of the extended 2-sphere
is the product of its group of isotopy classes and the integers. -/
theorem snd_mul_extendedTwoSphere (g f : extendedTwoSphere.extendedMappingClassGroup) :
    (g * f).2 = g.2 + f.2 :=
  (toMorphism _ g).comp_snd_extendedTwoSphere (toMorphism _ f)

end Values

section Torus

open LinearMap.BilinForm Manifold.FlatTorus

/-- The extended tori and the Dehn twist `T : (x, y) ↦ (x + y, y)` of the examples are those of
the tests of the composition of extended morphisms: the torus with the line of a class, for the
two winding classes `a` and `b`, and the Dehn twist as an oriented diffeomorphism. -/
theorem flatTorus_eq :
    flatTorusOne = extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ) ∧
      flatTorusTwo = extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ) ∧
      flatTorusTwist = dehnTwistDiffeo :=
  ⟨rfl, rfl, rfl⟩

/-- **A product with the correction `-1`.**  On the torus with the line of `a`, the Dehn twist
`T` has `(T, n₂) * (T, n₁) = (T ∘ T, n₂ + n₁ - 1)`: the classes of `T ∘ T` and of `T` carry the
line of `a` onto the lines of `a - 2 b` and of `a - b`, and Wall's triple index of these two
lines and of the line of `a` is `-1`. -/
theorem mk_twist_mul_mk_twist (n₂ n₁ : ℤ) :
    (⟨IsotopyClass.mk flatTorusTwist, n₂⟩ * ⟨IsotopyClass.mk flatTorusTwist, n₁⟩ :
        flatTorusOne.extendedMappingClassGroup) =
      ⟨IsotopyClass.mk (flatTorusTwist.trans flatTorusTwist), n₂ + n₁ - 1⟩ := by
  refine Prod.ext rfl ?_
  have eA : ((IsotopyClass.mk flatTorusTwist).comp (IsotopyClass.mk flatTorusTwist)).push
      (Submodule.span ℝ {windingClassOne ℝ}) =
        ℝ ∙ (windingClassOne ℝ - (2 : ℝ) • windingClassTwo ℝ) := by
    rw [IsotopyClass.comp_push]
    exact (congrArg (IsotopyClass.mk flatTorusTwist).push push_mk_flatTorusTwist.1).trans
      push_mk_flatTorusTwist.2.1
  have eB : (IsotopyClass.mk flatTorusTwist).push (Submodule.span ℝ {windingClassOne ℝ}) =
      ℝ ∙ ((-2 : ℝ) • (windingClassOne ℝ - windingClassTwo ℝ)) := by
    rw [Submodule.span_singleton_smul_eq (by norm_num : IsUnit (-2 : ℝ))]
    exact push_mk_flatTorusTwist.1
  have hσ := wallTripleIndex_span_singleton
    (x := windingClassOne ℝ - (2 : ℝ) • windingClassTwo ℝ)
    (y := (-2 : ℝ) • (windingClassOne ℝ - windingClassTwo ℝ)) (z := windingClassOne ℝ)
    (by module)
    (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
    (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
    (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
  have hv : periodForm ℝ (windingClassOne ℝ - (2 : ℝ) • windingClassTwo ℝ)
      ((-2 : ℝ) • (windingClassOne ℝ - windingClassTwo ℝ)) = -2 := by
    rw [periodForm_apply]
    simp only [map_sub, map_smul, periodOne_windingClassOne, periodOne_windingClassTwo,
      periodTwo_windingClassOne, periodTwo_windingClassTwo, smul_eq_mul]
    norm_num
  rw [hv, sign_neg (by norm_num : (-2 : ℝ) < 0)] at hσ
  have key := ExtendedMorphism.comp_snd (Y₁ := flatTorusOne) (Y₂ := flatTorusOne)
    (Y₃ := flatTorusOne) ⟨IsotopyClass.mk flatTorusTwist, n₂⟩ ⟨IsotopyClass.mk flatTorusTwist, n₁⟩
    (isIntersectionForm_flatTorus_periodForm ℝ) eA eB rfl
    (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
    (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
    (apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) _)
  exact key.trans ((congrArg (fun z : ℤ => n₂ + n₁ + z) hσ).trans (by simp [sub_eq_add_neg]))

/-- **The square of `(T, 0)`** on the torus with the line of `a` is `(T ∘ T, -1)`. -/
theorem mk_twist_sq :
    (⟨IsotopyClass.mk flatTorusTwist, 0⟩ ^ 2 : flatTorusOne.extendedMappingClassGroup) =
      ⟨IsotopyClass.mk (flatTorusTwist.trans flatTorusTwist), -1⟩ :=
  (pow_two _).trans (mk_twist_mul_mk_twist 0 0)

/-- **The elements `(f, 0)` are not closed under the product**: there are an extended surface and
two elements of its mapping class group with the integer `0` whose product has a non-zero
integer.  So the map `f ↦ (f, 0)` is not a homomorphism from the isotopy classes. -/
theorem exists_snd_mul_ne_zero :
    ∃ (Y : ExtendedSurface) (g f : Y.extendedMappingClassGroup),
      g.2 = 0 ∧ f.2 = 0 ∧ (g * f).2 ≠ 0 := by
  refine ⟨flatTorusOne, ⟨IsotopyClass.mk flatTorusTwist, 0⟩, ⟨IsotopyClass.mk flatTorusTwist, 0⟩,
    rfl, rfl, ?_⟩
  rw [mk_twist_mul_mk_twist]
  decide

/-- **No correction when the twist fixes the line.**  On the torus with the line of `b`, which
the Dehn twist carries to itself, `(T, n₂) * (T, n₁) = (T ∘ T, n₂ + n₁)`: the product of the
mapping class group depends on the Lagrangian subspace. -/
theorem mk_twist_mul_mk_twist_torusTwo (n₂ n₁ : ℤ) :
    (⟨IsotopyClass.mk flatTorusTwist, n₂⟩ * ⟨IsotopyClass.mk flatTorusTwist, n₁⟩ :
        flatTorusTwo.extendedMappingClassGroup) =
      ⟨IsotopyClass.mk (flatTorusTwist.trans flatTorusTwist), n₂ + n₁⟩ :=
  Prod.ext rfl (snd_mul_of_push_eq (Y := flatTorusTwo) ⟨IsotopyClass.mk flatTorusTwist, n₂⟩
    ⟨IsotopyClass.mk flatTorusTwist, n₁⟩ push_mk_flatTorusTwist.2.2)

/-- **A product of two different twists.**  On the torus with the line of `a`, which the twist
`U : (x, y) ↦ (x, x + y)` carries to itself, `(U, n₂) * (T, n₁) = (U ∘ T, n₂ + n₁)`, the class
of `T` followed by `U`. -/
theorem mk_shear_mul_mk_twist (n₂ n₁ : ℤ) :
    (⟨IsotopyClass.mk flatTorusShear, n₂⟩ * ⟨IsotopyClass.mk flatTorusTwist, n₁⟩ :
        flatTorusOne.extendedMappingClassGroup) =
      ⟨IsotopyClass.mk (flatTorusTwist.trans flatTorusShear), n₂ + n₁⟩ :=
  Prod.ext rfl (snd_mul_of_push_eq (Y := flatTorusOne) ⟨IsotopyClass.mk flatTorusShear, n₂⟩
    ⟨IsotopyClass.mk flatTorusTwist, n₁⟩ push_mk_flatTorusShear.1)

/-- **The order of the factors.**  On the torus with the line of `a`, the class of
`(U, n₂) * (T, n₁)` carries the line of `a` onto the line of `2 a - b`: first `T` carries it
onto the line of `a - b`, then `U` carries that onto the line of `2 a - b`. -/
theorem fst_mk_shear_mul_mk_twist_push (n₂ n₁ : ℤ) :
    (⟨IsotopyClass.mk flatTorusShear, n₂⟩ * ⟨IsotopyClass.mk flatTorusTwist, n₁⟩ :
        flatTorusOne.extendedMappingClassGroup).1.push
        (Submodule.span ℝ {windingClassOne ℝ}) =
      Submodule.span ℝ {(2 : ℝ) • windingClassOne ℝ - windingClassTwo ℝ} :=
  push_mk_flatTorusTwist_trans_flatTorusShear

/-- In the other order, the class of `(T, n₂) * (U, n₁)` carries the line of `a` onto the line of
`a - b`. -/
theorem fst_mk_twist_mul_mk_shear_push (n₂ n₁ : ℤ) :
    (⟨IsotopyClass.mk flatTorusTwist, n₂⟩ * ⟨IsotopyClass.mk flatTorusShear, n₁⟩ :
        flatTorusOne.extendedMappingClassGroup).1.push
        (Submodule.span ℝ {windingClassOne ℝ}) =
      Submodule.span ℝ {windingClassOne ℝ - windingClassTwo ℝ} :=
  push_mk_flatTorusShear_trans_flatTorusTwist

/-- **The mapping class group of the extended torus is not commutative**:
`(U, 0) * (T, 0) ≠ (T, 0) * (U, 0)`. -/
theorem mk_shear_mul_mk_twist_ne :
    (⟨IsotopyClass.mk flatTorusShear, 0⟩ * ⟨IsotopyClass.mk flatTorusTwist, 0⟩ :
        flatTorusOne.extendedMappingClassGroup) ≠
      ⟨IsotopyClass.mk flatTorusTwist, 0⟩ * ⟨IsotopyClass.mk flatTorusShear, 0⟩ := fun h =>
  mk_flatTorusTwist_trans_flatTorusShear_ne (congrArg Prod.fst h)

/-- **The mapping class groups of the torus with the line of `a` and with the line of `b` are
isomorphic**, though their products differ on the same pairs: the class of the identity with the
integer `0` is an extended morphism from the one to the other. -/
theorem nonempty_mulEquiv_torus :
    Nonempty
      (flatTorusOne.extendedMappingClassGroup ≃* flatTorusTwo.extendedMappingClassGroup) :=
  nonempty_mulEquiv (Y₁ := flatTorusOne) (Y₂ := flatTorusTwo)
    ⟨IsotopyClass.id flatTorus, 0⟩

/-- **There is no extended morphism from the empty extended surface to the torus.** -/
theorem isEmpty_extendedMorphism_empty_torus :
    IsEmpty (ExtendedMorphism ExtendedSurface.empty flatTorusOne) :=
  have : Nonempty flatTorusOne.surface.carrier := ⟨proj 0⟩
  isEmpty_extendedMorphism_empty flatTorusOne

end Torus

section ParametrizedBoundary

open ParametrizedSurface ParametrizedSurfaceSanity StereoSphere FurtherTheory

attribute [local instance] FurtherTheory.parametrizedMappingClassGroup

/-- **The closed surfaces are a special case**: `(f, n) ↦ (f, n)` is a homomorphism from the
mapping class group of a closed extended surface to that of the surface with parametrised
boundary without circles. -/
noncomputable def closedHom (Y : ExtendedSurface) :
    Y.extendedMappingClassGroup →*
      Morphism (ParametrizedSurfaceSanity.ofClosed Y) (ParametrizedSurfaceSanity.ofClosed Y) where
  toFun := toParametrized Y
  map_one' := (toParametrized_one (1 : Y.extendedMappingClassGroup)).1
  map_mul' := toParametrized_mul

/-- The homomorphism keeps the integer. -/
theorem closedHom_weight (Y : ExtendedSurface) (f : Y.extendedMappingClassGroup) :
    (closedHom Y f).weight = f.2 :=
  rfl

/-- **A product with the correction `-1`**: on the torus with the line of `a`, taken as a surface
without circles, the product of the Dehn twist with itself, both with the integer `0`, has the
integer `-1`. -/
theorem weight_toParametrized_twist_mul :
    (toParametrized flatTorusOne ⟨IsotopyClass.mk flatTorusTwist, 0⟩ *
      toParametrized flatTorusOne ⟨IsotopyClass.mk flatTorusTwist, 0⟩).weight = -1 :=
  (congrArg Morphism.weight (toParametrized_mul (Y := flatTorusOne) _ _)).symm.trans
    (congrArg Prod.snd (mk_twist_mul_mk_twist 0 0))

/-- **The integers do not simply add up**: on some surface two mapping classes with the integer `0`
have a product with a non-zero integer. -/
theorem exists_weight_mul_ne_zero : ∃ (S : ParametrizedSurface) (g f : Morphism S S),
    g.weight = 0 ∧ f.weight = 0 ∧ (g * f).weight ≠ 0 :=
  ⟨_, _, _, rfl, rfl, weight_toParametrized_twist_mul.trans_ne (by decide)⟩

/-- **The second factor acts first on the circles**: a product carries the circle `i` to the image
under the first factor of the image of `i` under the second. -/
theorem mul_perm {S : ParametrizedSurface} (g f : Morphism S S) (i : S.index) :
    (g * f).perm i = g.perm (f.perm i) :=
  rfl

/-- **`M(D)`: the disc has only one mapping class.**  By the Alexander trick every morphism of
the disc to itself is the class of the identity with an integer. -/
theorem eq_central_disc (f : Morphism (holes 1) (holes 1)) :
    f = ParametrizedSurfaceSanity.central (holes 1) f.weight := by
  obtain ⟨h, hf⟩ := ParametrizedMorphism.exists_rep f
  obtain ⟨σ, c, n⟩ := f
  obtain rfl : σ = _root_.Equiv.refl (Fin 1) := Subsingleton.elim _ _
  obtain ⟨hh, e⟩ := hf
  have hd : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 →
      h (model (z : OnePoint ℂ)) = model (z : OnePoint ℂ) := fun z hz => by
    have hm : 2 * z ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_ofNat]
      linarith
    have e := hh.2 (0 : Fin 1) (2 * z) hm
    change h (model ((2 * ((0 : ℕ) : ℂ) + 2 * z / 2 : ℂ) : OnePoint ℂ)) =
      model ((2 * ((0 : ℕ) : ℂ) + 2 * z / 2 : ℂ) : OnePoint ℂ) at e
    rwa [show (2 * ((0 : ℕ) : ℂ) + 2 * z / 2 : ℂ) = z by push_cast; ring] at e
  obtain ⟨H, h0, h1, ht⟩ := SphereDisc.exists_path_of_eq_on_disc h hd
  have hdisc : ∀ t, ∃ k : DiscHomeo (S := holes 1) (T := holes 1) (_root_.Equiv.refl (Fin 1)),
      ∀ x, H (t, x) = k.1 x := fun t => by
    obtain ⟨k, hk, hko, hkd⟩ := ht t
    have hk' : ∀ (i : Fin 1), ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        k (model ((2 * ((i : ℕ) : ℂ) + z / 2 : ℂ) : OnePoint ℂ)) =
          model ((2 * ((i : ℕ) : ℂ) + z / 2 : ℂ) : OnePoint ℂ) := fun i z hz => by
      rw [Subsingleton.elim i (0 : Fin 1)]
      simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_add]
      refine hkd _ ?_
      rw [norm_div, Complex.norm_ofNat]
      have := mem_closedBall_zero_iff.1 hz
      linarith
    exact ⟨⟨k, hko, hk'⟩, hk⟩
  have hiso : Isotopic (S := holes 1) (T := holes 1) (σ := _root_.Equiv.refl (Fin 1))
      ⟨Homeomorph.refl _, isDiscHomeo_refl⟩ ⟨h, hh⟩ := ⟨H, h0, h1, hdisc⟩
  exact Morphism.ext rfl (heq_of_eq (e.symm.trans (Quot.sound hiso).symm)) rfl

/-- **`M(D) ≅ M(∅) ≅ ℤ`**: the mapping class group of the disc is that of the empty extended
surface, the integer being the only invariant. -/
noncomputable def discMulEquivEmpty : Morphism (holes 1) (holes 1) ≃*
    ExtendedSurface.empty.extendedMappingClassGroup where
  toFun f := ⟨IsotopyClass.id _, f.weight⟩
  invFun g := ParametrizedSurfaceSanity.central (holes 1) g.2
  left_inv f := (eq_central_disc f).symm
  right_inv _ := emptyMulEquiv.injective rfl
  map_mul' g f := Prod.ext (IsotopyClass.id_comp _).symm
    ((comp_weight_holes g f).trans (ExtendedMorphism.comp_empty (IsotopyClass.id _, g.weight)
      (IsotopyClass.id _, f.weight)).2.symm)

/-- The mapping class groups of the disc and of the empty extended surface are isomorphic. -/
theorem nonempty_mulEquiv_disc_empty :
    Nonempty (Morphism (holes 1) (holes 1) ≃*
      ExtendedSurface.empty.extendedMappingClassGroup) :=
  ⟨discMulEquivEmpty⟩

/-- The exchange of the circles and the integer, as a homomorphism on the mapping class group of
a sphere with `n` holes. -/
noncomputable def permWeight (n : ℕ) :
    Morphism (holes n) (holes n) →* _root_.Equiv.Perm (Fin n) × Multiplicative ℤ where
  toFun f := (f.perm, Multiplicative.ofAdd f.weight)
  map_one' := rfl
  map_mul' g f := Prod.ext rfl (congrArg Multiplicative.ofAdd (comp_weight_holes g f))

/-- **`M(A)`: the annulus** has a mapping class exchanging its circles, so its mapping class
group maps onto the permutations of the circles times the integers. -/
theorem permWeight_two_surjective : Function.Surjective (permWeight 2) := by
  rintro ⟨σ, m⟩
  by_cases hσ : σ = 1
  · exact ⟨ParametrizedSurfaceSanity.central _ (Multiplicative.toAdd m), Prod.ext hσ.symm rfl⟩
  · have hswap : σ = _root_.Equiv.swap (0 : Fin 2) 1 := by
      revert hσ; revert σ; decide
    exact ⟨{ braid with weight := Multiplicative.toAdd m }, Prod.ext hswap.symm rfl⟩

/-- **`M(A)` is not `M(∅)`**: the mapping class group of the annulus is not infinite cyclic, as
that of the empty extended surface is. -/
theorem isEmpty_mulEquiv_annulus_empty :
    IsEmpty (Morphism (holes 2) (holes 2) ≃*
      ExtendedSurface.empty.extendedMappingClassGroup) := by
  refine ⟨fun e => ?_⟩
  let φ : Multiplicative ℤ →* _root_.Equiv.Perm (Fin 2) × Multiplicative ℤ :=
    (permWeight 2).comp (e.symm.toMonoidHom.comp emptyMulEquiv.symm.toMonoidHom)
  have hφ : Function.Surjective φ :=
    (permWeight_two_surjective).comp (e.symm.surjective.comp emptyMulEquiv.symm.surjective)
  obtain ⟨a, ha⟩ := hφ (_root_.Equiv.swap (0 : Fin 2) 1, 1)
  obtain ⟨b, hb⟩ := hφ (1, Multiplicative.ofAdd 1)
  have hpow : ∀ x : Multiplicative ℤ, φ x = φ (Multiplicative.ofAdd 1) ^ Multiplicative.toAdd x :=
    fun x => by rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  set c := φ (Multiplicative.ofAdd 1)
  have ha' := congrArg Prod.snd ((hpow a).symm.trans ha)
  have ha₁ := congrArg Prod.fst ((hpow a).symm.trans ha)
  have hb' := congrArg Prod.snd ((hpow b).symm.trans hb)
  simp only [Prod.pow_snd, Prod.pow_fst] at ha' hb' ha₁
  have h2 : Multiplicative.toAdd a * Multiplicative.toAdd c.2 = 0 := by
    simpa [toAdd_zpow] using congrArg Multiplicative.toAdd ha'
  have h3 : Multiplicative.toAdd b * Multiplicative.toAdd c.2 = 1 := by
    simpa [toAdd_zpow] using congrArg Multiplicative.toAdd hb'
  rcases mul_eq_zero.1 h2 with h | h
  · rw [h, zpow_zero] at ha₁
    exact absurd ha₁ (by decide)
  · rw [h, mul_zero] at h3
    exact zero_ne_one h3

/-- The Dehn twist about a hole of the annulus is a mapping class other than the identity. -/
theorem dehnTwist_annulus_ne_one :
    (⟨_root_.Equiv.refl (Fin 2), Quot.mk _ ⟨collarTurn (2 * Real.pi),
      isDiscHomeo_collarTurn exp_two_pi⟩, 0⟩ : Morphism (holes 2) (holes 2)) ≠ 1 := fun h => by
  injection h with h₁ h₂ h₃
  exact collarTurn_class_ne h₂

/-- The first half twist respects the parametrised circles of the pair of pants. -/
theorem isDiscHomeo_pants_first :
    IsDiscHomeo (S := holes 3) (T := holes 3) (_root_.Equiv.swap (0 : Fin 3) 1) halfTwistMap :=
  ⟨preserves_halfTwistMap, SphereDisc.halfTwistMap_disc⟩

/-- The second half twist respects the parametrised circles of the pair of pants. -/
theorem isDiscHomeo_pants_second :
    IsDiscHomeo (S := holes 3) (T := holes 3) (_root_.Equiv.swap (1 : Fin 3) 2)
      SphereDisc.secondHalfTwist :=
  ⟨SphereDisc.preserves_secondHalfTwist, SphereDisc.secondHalfTwist_disc⟩

/-- The morphism of the first half twist of the pair of pants, with the integer `0`. -/
noncomputable def pantsFirst : Morphism (holes 3) (holes 3) :=
  ⟨_root_.Equiv.swap (0 : Fin 3) 1, Quot.mk _ ⟨halfTwistMap, isDiscHomeo_pants_first⟩, 0⟩

/-- The morphism of the second half twist of the pair of pants, with the integer `0`. -/
noncomputable def pantsSecond : Morphism (holes 3) (holes 3) :=
  ⟨_root_.Equiv.swap (1 : Fin 3) 2,
    Quot.mk _ ⟨SphereDisc.secondHalfTwist, isDiscHomeo_pants_second⟩, 0⟩

/-- **The order of the factors in `M(P)`**: the product of the first half twist and the second
moves the first circle to the second, the product in the other order to the third. -/
theorem pants_mul_perm :
    (pantsFirst * pantsSecond).perm (0 : Fin 3) = (1 : Fin 3) ∧
      (pantsSecond * pantsFirst).perm (0 : Fin 3) = (2 : Fin 3) ∧
      (pantsFirst * pantsSecond).weight = 0 :=
  ⟨by decide, by decide, comp_weight_holes pantsFirst pantsSecond⟩

/-- **`M(P)` is not commutative**, unlike the mapping class group of the empty extended
surface, so the two are not isomorphic. -/
theorem isEmpty_mulEquiv_pants_empty :
    IsEmpty (Morphism (holes 3) (holes 3) ≃*
      ExtendedSurface.empty.extendedMappingClassGroup) := by
  refine ⟨fun e => ?_⟩
  have h : pantsFirst * pantsSecond = pantsSecond * pantsFirst :=
    e.injective (emptyMulEquiv.injective (by simp only [map_mul]; exact mul_comm _ _))
  have h' := pants_mul_perm
  rw [h, h'.2.1] at h'
  exact absurd h'.1 (by decide)

end ParametrizedBoundary

end BordismB.ExtendedSurfaceMappingClassGroupSanity
