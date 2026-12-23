import Canon.AlgebraicTopology.ModelCategory.Equivariant.FamilyPair
import Canon.Topology.Homotopy.MappingCone
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.SetTheory.Cardinal.Finite

universe u

open CategoryTheory Limits HomotopicalAlgebra unitInterval MonoidalCategory

namespace FamilyPair.Sanity

/-- The cyclic group of order two. -/
abbrev C2 : Type := Multiplicative (ZMod 2)

end FamilyPair.Sanity

/-- The discrete topology on `C₂`; a local instance of this file only. -/
local instance FamilyPair.Sanity.topologicalSpaceC2 : TopologicalSpace FamilyPair.Sanity.C2 := ⊥

/-- The trivial `ℤ`-shift on types (every shift functor the identity); a local instance of this
file only. -/
local instance FamilyPair.Sanity.typesTrivialShift : HasShift (Type) ℤ :=
  hasShiftMk _ _ { F := fun _ => 𝟭 _, zero := Iso.refl _, add := fun _ _ => Iso.refl _ }

namespace FamilyPair.Sanity

/-- The whole group as a closed subgroup. -/
def topC (G : Type u) [Group G] [TopologicalSpace G] : ClosedSubgroup G := ⟨⊤, isClosed_univ⟩

/-- The empty `G`-space. -/
def emptyGPair (G : Type u) [Group G] [TopologicalSpace G] : ContAction TopCat.{u} G :=
  ⟨Action.trivial G (TopCat.of PEmpty),
    ⟨⟨fun s _ => by convert isOpen_empty; ext ⟨_, x⟩; exact PEmpty.elim x⟩⟩⟩

/-- The map from the empty `G`-space. -/
def fromEmptyGPair {G : Type u} [Group G] [TopologicalSpace G] (X : ContAction TopCat.{u} G) :
    emptyGPair G ⟶ X :=
  ObjectProperty.homMk ⟨TopCat.ofHom ⟨fun x => PEmpty.elim x, continuous_of_discreteTopology⟩,
    fun _ => TopCat.ext fun x => PEmpty.elim x⟩

/-- `C₂` is discrete. -/
theorem discreteTopologyC2 : DiscreteTopology C2 := ⟨rfl⟩

attribute [local instance] discreteTopologyC2

/-- `C₂` has a proper subgroup: `{e} ≠ C₂`. -/
theorem bot_ne_top_C2 : (⊥ : Subgroup C2) ≠ ⊤ := by
  intro h
  have : Multiplicative.ofAdd (1 : ZMod 2) ∈ (⊥ : Subgroup C2) := h ▸ Subgroup.mem_top _
  exact absurd (Subgroup.mem_bot.1 this) (by decide)

/-- A universal space for the empty family is empty. -/
theorem isEmpty_of_isUniversalSpace_empty_pair {G : Type u} [Group G] [TopologicalSpace G]
    [CategoryWithWeakEquivalences TopCat.{u}] [CategoryWithFibrations TopCat.{u}]
    (E : ContAction TopCat.{u} G) (h : ContAction.IsUniversalSpace TopCat.{u} G ∅ E) :
    IsEmpty E.obj.V := by
  obtain ⟨x, -⟩ := h.1 (fromEmptyGPair E) ⟨fun _ h => h.elim, fun _ h => h.elim⟩ (𝟙 E)
  exact ⟨fun e => PEmpty.elim (x.hom.hom e)⟩

/-- The trivial subgroup of a discrete group as a closed subgroup. -/
def botC (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G] : ClosedSubgroup G :=
  ⟨⊥, isClosed_discrete _⟩

/-- `C₂` acting on itself by left translation. -/
def regularC2 : ContAction TopCat.{0} C2 :=
  ⟨⟨TopCat.of C2,
    { toFun := fun g => TopCat.ofHom ⟨fun x : C2 => g * x, continuous_of_discreteTopology⟩,
      map_one' := TopCat.ext fun x => one_mul (x : C2),
      map_mul' := fun g h => TopCat.ext fun x => mul_assoc g h (x : C2) }⟩,
    (Action.isContinuous_def _).2
      (show Continuous fun p : C2 × C2 => p.1 * p.2 from continuous_of_discreteTopology)⟩

/-- The height `C f → [0, 1]` of a point of the mapping cone: `0` at the cone point, `t` at
`(x, t)`, `1` on `Y`. -/
def coneHeight {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    {X Y : ContAction TopCat.{u} G} (f : X ⟶ Y) : (ContAction.mappingCone f).obj.V → I :=
  Quot.lift (Sum.elim (fun _ => 0) (Sum.elim (fun p => p.2) fun _ => 1))
    (by rintro _ _ (x | ⟨x, y, rfl⟩) <;> rfl)

/-- The height `ΣX → [0, 1]` of a point of the unreduced suspension: `t` at `(x, t)`, `0` and `1` at
the two poles `.inr false`, `.inr true`. -/
def suspensionHeight {X : TopCat.{u}} : TopCat.unreducedSuspension.obj X → I :=
  Quot.lift (Sum.elim (fun p => p.2) fun e => if e then 1 else 0)
    (by rintro _ _ ⟨x, e, rfl, rfl⟩; rfl)

end FamilyPair.Sanity

attribute [local instance] FamilyPair.Sanity.discreteTopologyC2

open FamilyPair.Sanity

namespace ClosedSubgroup

/-- `G ∉ P_G`. Catches `P_G` read as the nontrivial subgroups, or as all closed subgroups.
Catalogue: ht-def-universal-space-for-a-family-of-subgroups-2. -/
theorem topC_not_mem_properFamily (G : Type u) [Group G] [TopologicalSpace G] :
    topC G ∉ properFamily G :=
  fun h => h le_rfl

/-- The trivial subgroup of `C₂` is proper, `{e} ∈ P_{C₂}`. Catches `P_G` read as the
nontrivial subgroups (`H ≠ e`), or as the empty family.
Catalogue: ht-def-universal-space-for-a-family-of-subgroups-2. -/
theorem botC_mem_properFamily : botC C2 ∈ properFamily C2 :=
  fun h => bot_ne_top_C2 (le_bot_iff.1 h).symm

/-- Agreement: `P_G` is the family `F[G] = familyNotContaining ⊤` of
`...Spectrum.Equivariant.Diagram.GSpace` (Mandell–May 4.14: for `N = G`, the proper closed
subgroups), not a second notion. Catches `P_G` read as the nontrivial subgroups.
Catalogue: ht-def-universal-space-for-a-family-of-subgroups-2. -/
theorem properFamily_eq_familyNotContaining_top (G : Type u) [Group G] [TopologicalSpace G] :
    properFamily G = familyNotContaining (⊤ : Subgroup G) :=
  rfl

/-- For the global family of trivial groups, `{e} ∈ F ∩ C₂`. Catches membership tested on
`G` instead of on the subgroup `H`.
Catalogue: ht-def-the-subfamily-f-g-and-its-universal-space-e-f-g. -/
theorem botC_mem_ofGlobalFamily :
    botC C2 ∈ ofGlobalFamily C2 (fun K _ _ => Subsingleton K) :=
  ⟨(botC C2).isClosed',
    ⟨fun a b => Subtype.ext ((Subgroup.mem_bot.1 a.2).trans (Subgroup.mem_bot.1 b.2).symm)⟩⟩

/-- For the global family of trivial groups, `C₂ ∉ F ∩ C₂`. Catches `F ∩ G` read as all closed
subgroups.
Catalogue: ht-def-the-subfamily-f-g-and-its-universal-space-e-f-g. -/
theorem topC_not_mem_ofGlobalFamily :
    topC C2 ∉ ofGlobalFamily C2 (fun K _ _ => Subsingleton K) := by
  intro h
  have := congrArg Subtype.val
    (@Subsingleton.elim _ h.2 ⟨Multiplicative.ofAdd 1, trivial⟩ ⟨1, trivial⟩)
  exact absurd this (by decide)

/-- `F ∩ G` on closed subgroups is `GlobalFamily.restrict F G` (Schwede p. 64, on subgroups): the
underlying subgroups of `ofGlobalFamily G F` are exactly the members of `GlobalFamily.restrict F G`.
Catches a parallel definition that disagrees with the global-family restriction.
Catalogue: ht-def-the-subfamily-f-g-and-its-universal-space-e-f-g. -/
theorem toSubgroup_image_ofGlobalFamily (G : Type u) [Group G] [TopologicalSpace G]
    (F : ∀ (K : Type u) [Group K] [TopologicalSpace K], Prop) :
    ClosedSubgroup.toSubgroup '' ofGlobalFamily G F = GlobalFamily.restrict F G := by
  ext K
  constructor
  · rintro ⟨H, hH, rfl⟩
    exact hH
  · intro hK
    exact ⟨⟨K, hK.1⟩, hK, rfl⟩

/-- No pair `(𝒞, 𝒞)` is adjacent: the difference must be a (non-empty) conjugacy class. Catches a
definition allowing an empty difference.
Catalogue: ht-def-adjacent-pair-of-families. -/
theorem not_isAdjacent_self {G : Type u} [Group G] [TopologicalSpace G]
    (𝒞 : Set (ClosedSubgroup G)) : ¬ IsAdjacent 𝒞 𝒞 :=
  fun ⟨_, _, _, _, hH, _⟩ => hH.2 hH.1

/-- Non-instance: `(∅, {e, C₂})` is not adjacent, the difference being two conjugacy classes.
Catches a definition that only asks the difference to CONTAIN a conjugacy class.
Catalogue: ht-def-adjacent-pair-of-families. -/
theorem not_isAdjacent_empty_bot_top : ¬ IsAdjacent ∅ {botC C2, topC C2} := by
  rintro ⟨-, -, -, H, -, h⟩
  obtain ⟨g, hg⟩ := (h (botC C2)).1 ⟨Or.inl rfl, id⟩
  obtain ⟨g', hg'⟩ := (h (topC C2)).1 ⟨Or.inr rfl, id⟩
  have hH : H.toSubgroup = ⊥ :=
    (Subgroup.map_eq_bot_iff_of_injective _ (MulAut.conj g).injective).1 hg.symm
  rw [hH, Subgroup.map_bot] at hg'
  exact bot_ne_top_C2 hg'.symm

end ClosedSubgroup

namespace ContAction

open ClosedSubgroup

section Point

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- `toPoint X` is the only `G`-map `X ⟶ ∗` (its value is forced by its type).
Catalogue: ht-con-the-space-p-g-unreduced-suspension-of-ep-g. -/
theorem eq_toPoint (X : ContAction TopCat.{u} G) (f : X ⟶ point G) : f = toPoint X :=
  ObjectProperty.hom_ext _ (Action.hom_ext _ _ (TopCat.ext fun _ => rfl))

end Point

section Universal

variable {G : Type u} [Group G] [TopologicalSpace G]
  [CategoryWithWeakEquivalences TopCat.{u}] [CategoryWithFibrations TopCat.{u}]

/-- Non-instance: the point is not `EP_G`, it has a `G`-fixed point (for every `G`, whatever the
homotopical structure on spaces). Catches the no-fixed-points clause dropped.
Catalogue: ht-def-universal-space-for-a-family-of-subgroups-2. -/
theorem not_isProperUniversalSpace_onePoint : ¬ IsProperUniversalSpace (point G) := by
  rintro ⟨-, h⟩
  obtain ⟨g, hg⟩ := h PUnit.unit
  exact hg rfl

/-- Degenerate case: for the trivial group `P_G = ∅` and `EP_G = ∅`, the empty space is a proper
universal space. Catches a fixed-point clause or family that excludes the trivial group.
Catalogue: ht-def-universal-space-for-a-family-of-subgroups-2. -/
theorem isProperUniversalSpace_emptyGPair [Subsingleton G] :
    IsProperUniversalSpace (emptyGPair G) := by
  refine ⟨⟨fun X _ _ _ _ => ⟨fromEmptyGPair X, ObjectProperty.hom_ext _ (Action.hom_ext _ _
    (TopCat.ext fun x => PEmpty.elim x))⟩, fun H hH => absurd ?_ hH⟩, fun x => PEmpty.elim x⟩
  exact fun g _ => Subsingleton.elim (1 : G) g ▸ H.toSubgroup.one_mem

end Universal

section Cone

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  {X Y : ContAction TopCat.{u} G}

/-- In the mapping cone the base `X × {0}` is collapsed to the cone point. Catches the base left
uncollapsed (the mapping cylinder with a disjoint point) or no gluing at all.
Catalogue: ht-con-the-relative-universal-space-e-f-f-for-an-inclusion-of-famil. -/
theorem mk_zero_eq_conePoint (f : X ⟶ Y) (x : X.obj.V) :
    (Quot.mk _ (.inr (.inl (x, 0))) : (mappingCone f).obj.V) = mappingCone.conePoint f :=
  Quot.sound (.zero x)

/-- The cone of the identity of the point is the interval, `t ↦ [(∗, t)]` is a bijection
`[0, 1] → C(𝟙 ∗)` (the base `t = 0` is the cone point, the top `t = 1` is the point of `Y`).
Catches a cone without the gluing, or with the base not collapsed.
Catalogue: ht-con-the-relative-universal-space-e-f-f-for-an-inclusion-of-famil. -/
theorem bijective_mappingCone_id_onePoint :
    Function.Bijective fun t : I =>
      (Quot.mk _ (.inr (.inl (PUnit.unit, t))) : (mappingCone (𝟙 (point G))).obj.V) := by
  refine ⟨fun s t h => congrArg (coneHeight (𝟙 (point G))) h, fun z => ?_⟩
  induction z using Quot.ind with | mk s => ?_
  rcases s with ⟨⟩ | ⟨⟨⟩, t⟩ | ⟨⟩
  · exact ⟨0, Quot.sound (.zero PUnit.unit)⟩
  · exact ⟨t, rfl⟩
  · exact ⟨1, Quot.sound (.one PUnit.unit _ rfl)⟩

/-- The cone point is never the image of a point of `Y` under `Y ⟶ C f`, for any `f`. Catches
`Y ⟶ C f` collapsed to the cone point.
Catalogue: ht-con-the-relative-universal-space-e-f-f-for-an-inclusion-of-famil. -/
theorem mappingCone.inr_ne_conePoint (f : X ⟶ Y) (y : Y.obj.V) :
    (mappingCone.inr f).hom.hom y ≠ mappingCone.conePoint f := by
  intro h
  have := congrArg (fun z => ((coneHeight f z : I) : ℝ)) h
  change ((1 : I) : ℝ) = ((0 : I) : ℝ) at this
  exact one_ne_zero (α := ℝ) this

/-- Test for `Y ⟶ C f`: for `f = 𝟙 ∗` the point of `Y` goes to the top `(∗, 1)` of the interval
`C(𝟙 ∗) ≅ [0, 1]`, not to its cone point `(∗, 0)`.
Catalogue: ht-con-the-relative-universal-space-e-f-f-for-an-inclusion-of-famil. -/
theorem mappingCone.inr_id_onePoint :
    (mappingCone.inr (𝟙 (point G))).hom.hom PUnit.unit =
      (Quot.mk _ (.inr (.inl (PUnit.unit, 1))) : (mappingCone (𝟙 (point G))).obj.V) :=
  (Quot.sound (.one PUnit.unit _ rfl)).symm

/-- Agreement with the `ContinuousMap.AttachingMappingCone` of
`Canon.Topology.Homotopy.MappingCone` (notion ht-def-mapping-cone): the underlying space of
`mappingCone f` is homeomorphic to `Y ⊔_f CX`, the cone point going to the vertex of `CX` and each
`y ∈ Y` to `incl y`. So `mappingCone` is that mapping cone with a `G`-action, not a second notion.
Catalogue: ht-con-the-relative-universal-space-e-f-f-for-an-inclusion-of-famil. -/
theorem mappingCone.exists_homeomorph_attachingMappingCone (f : X ⟶ Y) :
    ∃ e : (mappingCone f).obj.V ≃ₜ (TopCat.Hom.hom f.hom.hom).AttachingMappingCone,
      e (mappingCone.conePoint f) = Quot.mk _ (.inr (UnreducedCone.vertex X.obj.V)) ∧
        ∀ y, e ((mappingCone.inr f).hom.hom y) =
          ContinuousMap.AttachingMappingCone.incl (TopCat.Hom.hom f.hom.hom) y := by
  let φ : (mappingCone f).obj.V → (TopCat.Hom.hom f.hom.hom).AttachingMappingCone :=
    Quot.lift (Sum.elim (fun _ => Quot.mk _ (.inr (UnreducedCone.vertex X.obj.V)))
      (Sum.elim (fun p => Quot.mk _ (.inr (UnreducedCone.mk X.obj.V p)))
        fun y => Quot.mk _ (.inl y)))
      (by
        rintro _ _ (x | ⟨x, y, rfl⟩)
        · exact congrArg (fun c => (Quot.mk _ (.inr c) :
            (TopCat.Hom.hom f.hom.hom).AttachingMappingCone))
            (Quot.sound (AdjunctionSpace.Rel.glue x))
        · exact Quot.sound (AdjunctionSpace.Rel.glue x))
  let ψ : (TopCat.Hom.hom f.hom.hom).AttachingMappingCone → (mappingCone f).obj.V :=
    Quot.lift (Sum.elim (fun y => Quot.mk _ (.inr (.inr y)))
      (Quot.lift (Sum.elim (fun _ => Quot.mk _ (.inl PUnit.unit))
          fun p => Quot.mk _ (.inr (.inl p)))
        (by rintro _ _ ⟨x⟩; exact Quot.sound (.zero x))))
      (by rintro _ _ ⟨x⟩; exact Quot.sound (.one x _ rfl))
  have hφ : Continuous φ := continuous_quot_lift _ (continuous_const.sumElim
    ((continuous_quot_mk.comp (continuous_inr.comp (UnreducedCone.mk X.obj.V).continuous)).sumElim
      (continuous_quot_mk.comp continuous_inl)))
  have hψ : Continuous ψ := continuous_quot_lift _
    ((continuous_quot_mk.comp (continuous_inr.comp continuous_inr)).sumElim
      (continuous_quot_lift _ (continuous_const.sumElim
        (continuous_quot_mk.comp (continuous_inr.comp continuous_inl)))))
  refine ⟨⟨⟨φ, ψ, fun z => ?_, fun w => ?_⟩, hφ, hψ⟩, rfl, fun _ => rfl⟩
  · induction z using Quot.ind with | mk s => ?_
    rcases s with ⟨⟩ | ⟨x, t⟩ | y <;> rfl
  · induction w using Quot.ind with | mk s => ?_
    rcases s with y | c
    · rfl
    · induction c using Quot.ind with | mk s => ?_
      rcases s with ⟨⟩ | p <;> rfl

variable [CategoryWithWeakEquivalences TopCat.{u}] [CategoryWithFibrations TopCat.{u}]

/-- The basepoint `Based.pt` of `ẼP_G` is the pole at height `1`, not a point of the open
cylinder and not the other pole.
Catalogue: ht-con-the-space-p-g-unreduced-suspension-of-ep-g. -/
theorem properCofiber.suspensionHeight_pt (E : ContAction TopCat.{u} G)
    (hE : IsProperUniversalSpace E) :
    suspensionHeight (X := E.obj.V) (Based.pt (properCofiber E hE)) = 1 :=
  rfl

/-- The second pole of `ẼP_G` is at height `0`, the other end from the basepoint.
Catalogue: ht-con-the-space-p-g-unreduced-suspension-of-ep-g. -/
theorem properCofiber.suspensionHeight_pole (E : ContAction TopCat.{u} G)
    (hE : IsProperUniversalSpace E) :
    suspensionHeight (X := E.obj.V) (properCofiber.pole E hE) = 0 :=
  rfl

/-- The bottom `EP_G × {0}` of the cylinder is collapsed to the second pole (the basepoint being
the collapsed top `EP_G × {1}`): `[(x, 0)] = pole`. Catches the pole put at the basepoint's end.
Catalogue: ht-con-the-space-p-g-unreduced-suspension-of-ep-g. -/
theorem properCofiber.mk_zero_eq_pole (E : ContAction TopCat.{u} G)
    (hE : IsProperUniversalSpace E) (x : E.obj.V) :
    (Quot.mk _ (.inl (x, 0)) : (properCofiber E hE).right.obj.V) = properCofiber.pole E hE :=
  Quot.sound ⟨x, false, rfl, rfl⟩

/-- `S⁰ → (ẼP_G)^G` is a bijection, `false ↦` the basepoint, `true ↦` the other pole: the
`G`-fixed points of `ẼP_G` are exactly the two poles. Catches the cone on `EP_G`, a trivial action,
and a basepoint or pole at the wrong end.
Catalogue: ht-con-the-space-p-g-unreduced-suspension-of-ep-g. -/
theorem properCofiber.bijective_fixedPoints (E : ContAction TopCat.{u} G)
    (hE : IsProperUniversalSpace E) :
    Function.Bijective fun b : Bool =>
      (⟨cond b (properCofiber.pole E hE) (Based.pt (properCofiber E hE)),
          by cases b <;> exact fun _ => rfl⟩ :
        {z : (properCofiber E hE).right.obj.V //
          ∀ g : G, TopCat.Hom.hom ((properCofiber E hE).right.obj.ρ g) z = z}) := by
  classical
  let inner : (properCofiber E hE).right.obj.V → Option E.obj.V :=
    Quot.lift (Sum.elim (fun p => if p.2 = 0 ∨ p.2 = 1 then none else some p.1) fun _ => none)
      (by rintro _ _ ⟨x, e, rfl, rfl⟩; cases e <;> simp)
  refine ⟨fun b b' h => ?_, fun ⟨z, hz⟩ => ?_⟩
  · have := congrArg (fun z => ((suspensionHeight (X := E.obj.V) z.1 : I) : ℝ)) h
    cases b <;> cases b'
    · rfl
    · exact absurd (show ((1 : I) : ℝ) = ((0 : I) : ℝ) from this) (by simp)
    · exact absurd (show ((0 : I) : ℝ) = ((1 : I) : ℝ) from this) (by simp)
    · rfl
  · induction z using Quot.ind with | mk s => ?_
    rcases s with ⟨x, t⟩ | e
    · by_cases h0 : t = 0
      · subst h0; exact ⟨true, Subtype.ext (Quot.sound ⟨x, false, rfl, rfl⟩).symm⟩
      by_cases h1 : t = 1
      · subst h1; exact ⟨false, Subtype.ext (Quot.sound ⟨x, true, rfl, rfl⟩).symm⟩
      obtain ⟨g, hg⟩ := hE.2 x
      have := congrArg inner (hz g)
      change (if t = 0 ∨ t = 1 then none else some (TopCat.Hom.hom (E.obj.ρ g) x)) =
        (if t = 0 ∨ t = 1 then none else some x) at this
      simp only [h0, h1, or_self, ↓reduceIte, Option.some.injEq] at this
      exact absurd this hg
    · cases e
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩

/-- Degenerate case: for the trivial group, `ẼP_G = S⁰`, `EP_G = ∅`, so `ẼP_G` has exactly two
points. Catches the cone on `EP_G` (one point) and the reduced suspension.
Catalogue: ht-con-the-space-p-g-unreduced-suspension-of-ep-g. -/
theorem card_properCofiber_of_subsingleton [Subsingleton G] (E : ContAction TopCat.{u} G)
    (hE : IsProperUniversalSpace E) : Nat.card (properCofiber E hE).right.obj.V = 2 := by
  have : IsEmpty E.obj.V := ⟨fun x => (hE.2 x).elim fun g hg =>
    hg (by rw [Subsingleton.elim g 1, map_one]; rfl)⟩
  refine (Nat.card_congr (β := Bool)
    ⟨Quot.lift (Sum.elim (fun p => isEmptyElim p.1) id)
      (by rintro _ _ ⟨x, _, _, _⟩; exact isEmptyElim x),
    fun b => Quot.mk _ (.inr b), fun z => ?_, fun b => rfl⟩).trans (by simp)
  induction z using Quot.ind with | mk s => ?_
  rcases s with ⟨x, t⟩ | b
  · exact isEmptyElim x
  · rfl

/-- `E(𝒞', ∅) ≅ (E𝒞')₊` as based `G`-spaces: for the empty family the relative universal
space is `E'` with a disjoint, `G`-fixed basepoint added, the cone point going to the new point.
Catches `E(𝒞', 𝒞)` read as the suspension of `E𝒞`, as `E𝒞'` itself, or based elsewhere.
Catalogue: ht-con-the-relative-universal-space-e-f-f-for-an-inclusion-of-famil. -/
theorem relativeUniversalSpace_empty {𝒞' : Set (ClosedSubgroup G)} (h : ∅ ⊆ 𝒞')
    {E E' : ContAction TopCat.{u} G} (hE : IsUniversalSpace TopCat.{u} G ∅ E)
    (hE' : IsUniversalSpace TopCat.{u} G 𝒞' E') (f : E ⟶ E') :
    Nonempty (relativeUniversalSpace h hE hE' f ≅ addBasepoint.obj E') := by
  have := isEmpty_of_isUniversalSpace_empty_pair E hE
  let e : (relativeUniversalSpace h hE hE' f).right.obj.V ≃ₜ (addBasepoint.obj E').right.obj.V :=
    { toFun := Quot.lift
        (Sum.elim (fun _ => .inr PUnit.unit) (Sum.elim (fun p => isEmptyElim p.1) .inl))
        (by rintro _ _ (x | ⟨x, y, rfl⟩) <;> exact isEmptyElim x)
      invFun := Sum.elim (fun y => Quot.mk _ (.inr (.inr y))) fun _ => Quot.mk _ (.inl PUnit.unit)
      left_inv := fun z => by
        induction z using Quot.ind with | mk s => ?_
        rcases s with ⟨⟩ | ⟨x, t⟩ | y
        · rfl
        · exact isEmptyElim x
        · rfl
      right_inv := by rintro (_ | _) <;> rfl
      continuous_toFun := continuous_quot_lift _ (continuous_const.sumElim
        ((continuous_of_const fun p _ => isEmptyElim p.1).sumElim continuous_inl))
      continuous_invFun := (continuous_quot_mk.comp (continuous_inr.comp continuous_inr)).sumElim
        continuous_const }
  refine ⟨Under.isoMk (ObjectProperty.isoMk _ (Action.mkIso (TopCat.isoOfHomeo e) fun g =>
    TopCat.ext fun z => ?_))
      (ObjectProperty.hom_ext _ (Action.hom_ext _ _ (TopCat.ext fun _ => rfl)))⟩
  induction z using Quot.ind with | mk s => ?_
  rcases s with ⟨⟩ | ⟨x, t⟩ | y
  · rfl
  · exact isEmptyElim x
  · rfl

/-- In `E(𝒞', ∅) = (E𝒞')₊` the basepoint `Based.pt` (the cone point) is not a point of
`E𝒞'`. Catches `E(𝒞', 𝒞)` read as the unreduced suspension of `E𝒞`.
Catalogue: ht-con-the-relative-universal-space-e-f-f-for-an-inclusion-of-famil. -/
theorem relativeUniversalSpace_empty_mk_ne_conePoint {𝒞' : Set (ClosedSubgroup G)} (h : ∅ ⊆ 𝒞')
    {E E' : ContAction TopCat.{u} G} (hE : IsUniversalSpace TopCat.{u} G ∅ E)
    (hE' : IsUniversalSpace TopCat.{u} G 𝒞' E') (f : E ⟶ E') (y : E'.obj.V) :
    @Ne (relativeUniversalSpace h hE hE' f).right.obj.V (Quot.mk _ (.inr (.inr y)))
      (Based.pt (relativeUniversalSpace h hE hE' f)) := by
  have := isEmpty_of_isUniversalSpace_empty_pair E hE
  intro hy
  have := congrArg (Quot.lift (Sum.elim (fun _ => (none : Option E'.obj.V))
    (Sum.elim (fun p => isEmptyElim p.1) some))
      (by rintro _ _ (x | ⟨x, y, rfl⟩) <;> exact isEmptyElim x)) hy
  exact Option.some_ne_none _ this

/-- Agreement with `Under.mk`: `E(𝒞', 𝒞)` is the under-object of `∗` given by the cone-point
`G`-map `∗ ⟶ C f`, the unreduced mapping cone of `f` itself (not of `E𝒞 ⟶ ∗`). Catches
`E(𝒞', 𝒞)` built on the cone of another map.
Catalogue: ht-con-the-relative-universal-space-e-f-f-for-an-inclusion-of-famil. -/
theorem relativeUniversalSpace_eq_under_mk {𝒞 𝒞' : Set (ClosedSubgroup G)} (h : 𝒞 ⊆ 𝒞')
    {E E' : ContAction TopCat.{u} G} (hE : IsUniversalSpace TopCat.{u} G 𝒞 E)
    (hE' : IsUniversalSpace TopCat.{u} G 𝒞' E') (f : E ⟶ E') :
    relativeUniversalSpace h hE hE' f = Under.mk (Y := mappingCone f) (ObjectProperty.homMk
      ⟨TopCat.ofHom (ContinuousMap.const _ (mappingCone.conePoint f)), fun _ => rfl⟩) :=
  rfl

end Cone

section Isotropy

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The isotropy group of the point is `G`: it lies in `X_𝓕` iff `G ∉ 𝓕`.
Catalogue: ht-def-the-subspace-x-of-points-with-isotropy-in. -/
theorem mem_isotropySubspace_onePoint (𝓕 : Set (ClosedSubgroup G)) :
    PUnit.unit ∈ isotropySubspace (point G) 𝓕 ↔ topC G ∉ 𝓕 := by
  constructor
  · exact fun h hmem => h (topC G) hmem fun g => ⟨fun _ => rfl, fun _ => _root_.trivial⟩
  · intro hnot H hH hiff
    refine hnot ?_
    convert hH
    exact toSubgroup_injective (eq_top_iff.2 fun g _ => (hiff g).2 rfl).symm

/-- Test (LMS p. 104): for `𝓕 = {e}`, `X_𝓕` is the singular set, the points with nontrivial
isotropy; `C₂` acting on itself is free, so `X_{e} = ∅`.
Catalogue: ht-def-the-subspace-x-of-points-with-isotropy-in. -/
theorem isotropySubspace_regularC2_bot : isotropySubspace regularC2 {botC C2} = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun (x : C2) hx => hx (botC C2) rfl fun g => ?_
  change g ∈ (⊥ : Subgroup C2) ↔ g * x = x
  rw [Subgroup.mem_bot]
  exact ⟨fun h => h ▸ one_mul x, fun h => mul_right_cancel (h.trans (one_mul x).symm)⟩

/-- Test (LMS p. 104, `X_{F[N]} = X^N`): for discrete `G` (so that every isotropy group is
closed), a point lies in `X_{F[N]}`, `F[N] = familyNotContaining N` the closed subgroups not
containing `N`, iff `N` fixes it.
Catalogue: ht-def-the-subspace-x-of-points-with-isotropy-in. -/
theorem mem_isotropySubspace_familyNotContaining [DiscreteTopology G]
    (X : ContAction TopCat.{u} G) (N : Subgroup G) (x : X.obj.V) :
    x ∈ isotropySubspace X (familyNotContaining N) ↔
      ∀ g ∈ N, TopCat.Hom.hom (X.obj.ρ g) x = x := by
  have h1 : TopCat.Hom.hom (X.obj.ρ 1) x = x := by
    rw [map_one, End.one_def, TopCat.hom_id]; rfl
  have hmul (a b : G) (y : X.obj.V) :
      TopCat.Hom.hom (X.obj.ρ (a * b)) y =
        TopCat.Hom.hom (X.obj.ρ a) (TopCat.Hom.hom (X.obj.ρ b) y) := by
    rw [map_mul, End.mul_def, TopCat.hom_comp]; rfl
  constructor
  · intro hx
    by_contra hN
    let K : Subgroup G :=
      { carrier := {g | TopCat.Hom.hom (X.obj.ρ g) x = x}
        one_mem' := h1
        mul_mem' := fun {a b} ha hb => by
          change TopCat.Hom.hom (X.obj.ρ (a * b)) x = x
          rw [hmul, hb, ha]
        inv_mem' := fun {a} ha => by
          change TopCat.Hom.hom (X.obj.ρ a⁻¹) x = x
          conv_lhs => rw [← (ha : TopCat.Hom.hom (X.obj.ρ a) x = x)]
          rw [← hmul, inv_mul_cancel, h1] }
    exact hx ⟨K, isClosed_discrete _⟩ (fun hle => hN fun g hg => hle hg) fun g => Iff.rfl
  · intro hN H hH hiff
    exact hH fun g hg => (hiff g).2 (hN g hg)

end Isotropy

end ContAction

namespace GSpectrum

/-- In `Type` with `π₀ = 𝟭`, `E[𝒞', 𝒞]₀(X) = (c × E) × X`; for `c = Fin 3`, `E = X = Bool`
it has `12` elements. Catches `c = E(𝒞', 𝒞)` dropped (`4` elements).
Catalogue: ht-def-homology-and-cohomology-theories-concentrated-between-two-fa. -/
theorem card_concentratedHomology :
    Nat.card ((concentratedHomology (Fin 3) Bool (fun _ => 𝟭 (Type)) 0).obj Bool) = 12 := by
  change Nat.card ((Fin 3 × Bool) × Bool) = 12
  simp

/-- In `Type` with `π₀ = 𝟭`, `E₀[𝒞', 𝒞](X) = E × (c × X)`; for `c = Fin 3`, `E = X = Bool`
it has `12` elements. Catches `c = E(𝒞', 𝒞)` dropped (`4` elements).
Catalogue: ht-def-homology-and-cohomology-theories-concentrated-between-two-fa. -/
theorem card_homologyConcentrated :
    Nat.card ((homologyConcentrated (Fin 3) Bool (fun _ => 𝟭 (Type)) 0).obj Bool) = 12 := by
  change Nat.card (Bool × (Fin 3 × Bool)) = 12
  simp

/-- In `Type`, `E[𝒞', 𝒞]⁰(∗) = [∗, c × E]`; for `c = Fin 3`, `E = Bool` it has `6`
elements. Catches `c` dropped (`[∗, E]`, `2` elements) and the other notion (`[c × ∗, E]`, `8`).
Catalogue: ht-def-homology-and-cohomology-theories-concentrated-between-two-fa. -/
theorem card_concentratedCohomology :
    Nat.card (concentratedCohomology (Fin 3) Bool PUnit 0) = 6 := by
  let e : concentratedCohomology (Fin 3) Bool PUnit 0 ≃ (PUnit → Fin 3 × Bool) :=
    (Iso.homCongr (Iso.refl _) ((shiftFunctorZero (Type) ℤ).app _)).trans TypeCat.homEquiv
  rw [Nat.card_congr e, Nat.card_fun]
  simp

/-- In `Type`, `E⁰[𝒞', 𝒞](∗) = [c × ∗, E]`; for `c = Fin 3`, `E = Bool` it has `2³ = 8`
elements. Catches the other notion `[∗, c × E]` (`6` elements) and `c` dropped (`2`).
Catalogue: ht-def-homology-and-cohomology-theories-concentrated-between-two-fa. -/
theorem card_cohomologyConcentrated :
    Nat.card (cohomologyConcentrated (Fin 3) Bool PUnit 0) = 8 := by
  let e : cohomologyConcentrated (Fin 3) Bool PUnit 0 ≃ (Fin 3 × PUnit → Bool) :=
    (Iso.homCongr (Iso.refl _) ((shiftFunctorZero (Type) ℤ).app _)).trans TypeCat.homEquiv
  rw [Nat.card_congr e, Nat.card_fun]
  simp

section General

variable {𝒮 : Type*} [Category 𝒮] [MonoidalCategory 𝒮] {A : Type*} [Category A]

/-- In a braided `𝒮` the two concentrated homologies agree, `E[𝒞', 𝒞]ₙ ≅ Eₙ[𝒞', 𝒞]`, by the
braiding `c ∧ E ≅ E ∧ c` and associativity. Catches a homology that smashes with `c` twice or not
at all on one side.
Catalogue: ht-def-homology-and-cohomology-theories-concentrated-between-two-fa. -/
theorem concentratedHomology_iso_homologyConcentrated [BraidedCategory 𝒮] (c E : 𝒮)
    (π : ℤ → 𝒮 ⥤ A) (n : ℤ) :
    Nonempty (concentratedHomology c E π n ≅ homologyConcentrated c E π n) :=
  ⟨Functor.isoWhiskerRight ((tensoringLeft 𝒮).mapIso (β_ c E) ≪≫ tensorLeftTensor E c) (π n)⟩

/-- For `c = 𝟙` (`E(𝒞', 𝒞) = S⁰`), `Eₙ[𝒞', 𝒞]` is plain `E`-homology `πₙ(E ∧ -)`.
Catalogue: ht-def-homology-and-cohomology-theories-concentrated-between-two-fa. -/
theorem homologyConcentrated_unit (E : 𝒮) (π : ℤ → 𝒮 ⥤ A) (n : ℤ) :
    Nonempty (homologyConcentrated (𝟙_ 𝒮) E π n ≅ tensorLeft E ⋙ π n) :=
  ⟨Functor.isoWhiskerRight (leftUnitorNatIso 𝒮) (tensorLeft E ⋙ π n) ≪≫ Functor.leftUnitor _⟩

variable [HasShift 𝒮 ℤ]

/-- For `c = 𝟙` (`E(𝒞', 𝒞) = S⁰`), `E[𝒞', 𝒞]ⁿ(X) = [X, Σⁿ E]` is plain `E`-cohomology.
Catalogue: ht-def-homology-and-cohomology-theories-concentrated-between-two-fa. -/
theorem concentratedCohomology_unit (E X : 𝒮) (n : ℤ) :
    Nonempty (concentratedCohomology (𝟙_ 𝒮) E X n ≃ ShiftedHom X E n) :=
  ⟨Iso.homCongr (Iso.refl X) ((shiftFunctor 𝒮 n).mapIso (λ_ E))⟩

/-- In a monoidal closed `𝒮`, `E⁰[𝒞', 𝒞](X) = [c ∧ X, E] ≅ [X, F(c, E)]`: the theory is
represented by the function object `F(E(𝒞', 𝒞), E) = (ihom c).obj E`.
Catalogue: ht-def-homology-and-cohomology-theories-concentrated-between-two-fa. -/
theorem cohomologyConcentrated_zero_equiv_ihom [MonoidalClosed 𝒮] (c E X : 𝒮) :
    Nonempty (cohomologyConcentrated c E X 0 ≃ (X ⟶ (ihom c).obj E)) :=
  ⟨(Iso.homCongr (Iso.refl _) ((shiftFunctorZero 𝒮 ℤ).app E)).trans
    ((ihom.adjunction c).homEquiv X E)⟩

end General

end GSpectrum

namespace ClosedSubgroup

/-- Non-instance: for any nontrivial discrete `G`, `(∅, {e, G})` is not adjacent, the difference
`{e, G}` being two conjugacy classes; `e` and `G` are written out as closed subgroups.
Catalogue: ht-def-adjacent-pair-of-families. -/
theorem not_isAdjacent_empty_bot_top_of_nontrivial (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Nontrivial G] :
    ¬ IsAdjacent ∅ {(⟨⊥, isClosed_discrete _⟩ : ClosedSubgroup G), ⟨⊤, isClosed_univ⟩} := by
  rintro ⟨-, -, -, H, -, h⟩
  obtain ⟨g, hg⟩ := (h ⟨⊥, isClosed_discrete _⟩).1 ⟨Or.inl rfl, id⟩
  obtain ⟨g', hg'⟩ := (h ⟨⊤, isClosed_univ⟩).1 ⟨Or.inr rfl, id⟩
  have hH : H.toSubgroup = ⊥ :=
    (Subgroup.map_eq_bot_iff_of_injective _ (MulAut.conj g).injective).1 hg.symm
  rw [hH, Subgroup.map_bot] at hg'
  exact bot_ne_top hg'.symm

end ClosedSubgroup

namespace GSpectrum

/-- In `Type`, for any `ℤ`-shift `sh` (written into the statement, not the file's local
instance), `E[𝒞', 𝒞]⁰(∗) = [∗, Σ⁰(c × E)]`; for `c = Fin 3`, `E = Bool` it has `6` elements.
Catalogue: ht-def-homology-and-cohomology-theories-concentrated-between-two-fa. -/
theorem card_concentratedCohomology_of_hasShift [sh : HasShift (Type) ℤ] :
    Nat.card (@concentratedCohomology (Type) _ _ (Fin 3) Bool sh PUnit 0) = 6 := by
  let e : @concentratedCohomology (Type) _ _ (Fin 3) Bool sh PUnit 0 ≃ (PUnit → Fin 3 × Bool) :=
    (Iso.homCongr (Iso.refl _) ((@shiftFunctorZero (Type) ℤ _ _ sh).app _)).trans
      TypeCat.homEquiv
  rw [Nat.card_congr e, Nat.card_fun]
  simp

/-- In `Type`, for any `ℤ`-shift `sh` (written into the statement, not the file's local
instance), `E⁰[𝒞', 𝒞](∗) = [c × ∗, Σ⁰ E]`; for `c = Fin 3`, `E = Bool` it has `2³ = 8` elements.
Catalogue: ht-def-homology-and-cohomology-theories-concentrated-between-two-fa. -/
theorem card_cohomologyConcentrated_of_hasShift [sh : HasShift (Type) ℤ] :
    Nat.card (@cohomologyConcentrated (Type) _ _ (Fin 3) Bool sh PUnit 0) = 8 := by
  let e : @cohomologyConcentrated (Type) _ _ (Fin 3) Bool sh PUnit 0 ≃ (Fin 3 × PUnit → Bool) :=
    (Iso.homCongr (Iso.refl _) ((@shiftFunctorZero (Type) ℤ _ _ sh).app _)).trans
      TypeCat.homEquiv
  rw [Nat.card_congr e, Nat.card_fun]
  simp

/-- Test, as `card_concentratedHomology`: in `Type` with `π₀ = 𝟭`, `E[𝒞', 𝒞]₀(Bool)` for
`c = Fin 3`, `E = Bool` has `12` elements. A definition that drops `c = E(𝒞', 𝒞)` also drops the
argument `c`; the second branch then elaborates the same check with no `c`, which states `4 = 12`.
In this module only the first branch runs and the statement is that of
`card_concentratedHomology`.
Catalogue: ht-def-homology-and-cohomology-theories-concentrated-between-two-fa. -/
theorem card_concentratedHomology_fin3_bool :
    Nat.card ((by first
      | exact concentratedHomology (Fin 3) Bool (fun _ => 𝟭 (Type)) 0
      | exact concentratedHomology Bool (fun _ => 𝟭 (Type)) 0 : Type ⥤ Type).obj Bool) = 12 := by
  change Nat.card ((Fin 3 × Bool) × Bool) = 12
  simp

/-- Test, as `card_homologyConcentrated`: in `Type` with `π₀ = 𝟭`, `E₀[𝒞', 𝒞](Bool)` for
`c = Fin 3`, `E = Bool` has `12` elements. A definition that drops `c = E(𝒞', 𝒞)` also drops the
argument `c`; the same check with no `c`, states `4 = 12`.
Catalogue: ht-def-homology-and-cohomology-theories-concentrated-between-two-fa. -/
theorem card_homologyConcentrated_fin3_bool :
    Nat.card ((by first
      | exact homologyConcentrated (Fin 3) Bool (fun _ => 𝟭 (Type)) 0
      | exact homologyConcentrated Bool (fun _ => 𝟭 (Type)) 0 : Type ⥤ Type).obj Bool) = 12 := by
  change Nat.card (Bool × (Fin 3 × Bool)) = 12
  simp

/-- Test, as `card_concentratedCohomology_of_hasShift`: in `Type`, for any `ℤ`-shift `sh`,
`E[𝒞', 𝒞]⁰(∗)` for `c = Fin 3`, `E = Bool` has `6` elements. A definition that drops
`c = E(𝒞', 𝒞)` also drops the argument `c` (and the then unused monoidal structure); the second
branch then elaborates the same check with no `c`, which is false for the trivial shift
(`2` elements). In this module only the first branch runs and the statement is that of
`card_concentratedCohomology_of_hasShift`.
Catalogue: ht-def-homology-and-cohomology-theories-concentrated-between-two-fa. -/
theorem card_concentratedCohomology_fin3_bool [sh : HasShift (Type) ℤ] :
    Nat.card (by first
      | exact @concentratedCohomology (Type) _ _ (Fin 3) Bool sh PUnit 0
      | exact @concentratedCohomology (Type) _ Bool sh PUnit 0 : Type) = 6 := by
  let e : @concentratedCohomology (Type) _ _ (Fin 3) Bool sh PUnit 0 ≃ (PUnit → Fin 3 × Bool) :=
    (Iso.homCongr (Iso.refl _) ((@shiftFunctorZero (Type) ℤ _ _ sh).app _)).trans
      TypeCat.homEquiv
  rw [Nat.card_congr e, Nat.card_fun]
  simp

end GSpectrum

namespace FamilyPair.Sanity

/-- If a conjugate `gHg⁻¹` of a subgroup `H` is all of `G`, then so is `H`. -/
theorem top_le_of_top_le_map_conj {G : Type u} [Group G] {H : Subgroup G} (g : G)
    (h : ⊤ ≤ H.map (MulAut.conj g).toMonoidHom) : ⊤ ≤ H := by
  intro x _
  have hx := h (Subgroup.mem_top ((MulAut.conj g) x))
  rw [Subgroup.mem_map_equiv] at hx
  simpa [mul_assoc] using hx

end FamilyPair.Sanity

namespace ClosedSubgroup

/-- Non-instance: for any nontrivial discrete `G`, `(∅, {G})` is not adjacent, since `{G}` is not
closed under passage to subgroups (`{e} ≤ G` is not a member), although `{G} \ ∅` is one conjugacy
class; `G` and `e` are written out as closed subgroups.
Catalogue: ht-def-adjacent-pair-of-families. -/
theorem not_isAdjacent_empty_singleton (G : Type u) [Group G]
    [TopologicalSpace G] [DiscreteTopology G] [Nontrivial G] :
    ¬ IsAdjacent ∅ {(⟨⊤, isClosed_univ⟩ : ClosedSubgroup G)} := by
  rintro ⟨-, h', -⟩
  have := congrArg toSubgroup (h' ⟨⊤, isClosed_univ⟩ rfl ⟨⊥, isClosed_discrete _⟩ 1 bot_le)
  exact bot_ne_top this

/-- For every `G`, `(P_G, all closed subgroups)` is adjacent: both are families, and the
difference is `{G}`, the conjugacy class of `G`. A sound pair (both families non-empty for
nontrivial `G`) that the family clause keeps. Catches a family clause that no pair with a non-empty
smaller family meets.
Catalogue: ht-def-adjacent-pair-of-families. -/
theorem isAdjacent_properFamily_univ (G : Type u) [Group G] [TopologicalSpace G] :
    IsAdjacent (properFamily G) Set.univ := by
  refine ⟨fun H hH K g hK hKtop => hH (FamilyPair.Sanity.top_le_of_top_le_map_conj g
      (hKtop.trans hK)), fun _ _ _ _ _ => trivial, Set.subset_univ _, topC G,
    ⟨trivial, fun h => h le_rfl⟩, fun K => ⟨fun ⟨_, hK⟩ => ⟨1, ?_⟩, fun ⟨g, hg⟩ => ⟨trivial,
      fun h => h (hg.trans (Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective)).ge⟩⟩⟩
  exact (top_le_iff.1 (not_not.1 hK)).trans
    (Subgroup.map_top_of_surjective _ (MulAut.conj 1).surjective).symm

/-- An adjacent pair is nested: `IsAdjacent 𝒞 𝒞'` gives `𝒞 ⊆ 𝒞'`, the smaller family first (the
source writes the pair `(F', F)`, the larger family first).
Catalogue: ht-def-adjacent-pair-of-families. -/
theorem IsAdjacent.subset {G : Type u} [Group G] [TopologicalSpace G]
    {𝒞 𝒞' : Set (ClosedSubgroup G)} (h : IsAdjacent 𝒞 𝒞') : 𝒞 ⊆ 𝒞' :=
  h.2.2.1

/-- Adjacency is not symmetric: no pair is adjacent both ways, the difference `𝒞' \ 𝒞` being
non-empty. So the order of the arguments matters.
Catalogue: ht-def-adjacent-pair-of-families. -/
theorem not_isAdjacent_and_isAdjacent_swap {G : Type u} [Group G] [TopologicalSpace G]
    (𝒞 𝒞' : Set (ClosedSubgroup G)) : ¬ (IsAdjacent 𝒞 𝒞' ∧ IsAdjacent 𝒞' 𝒞) := by
  rintro ⟨⟨-, -, -, H, hH, -⟩, h'⟩
  exact hH.2 (h'.subset hH.1)

end ClosedSubgroup

namespace ClosedSubgroup

/-- For every discrete `G`, `(∅, {e})` is adjacent: `{e}` is a family (a closed subgroup
of a conjugate of `e` is `e`), and `{e} \ ∅` is the conjugacy class of `e`. The definition asks both members of the pair to be families, and `{G}` is not closed under passage to
subgroups once `G` is nontrivial (`not_isAdjacent_empty_singleton`). Catches a conjugation condition that no pair satisfies, and a family clause
that no pair with a one-class difference meets.
Catalogue: ht-def-adjacent-pair-of-families. -/
theorem isAdjacent_empty_singleton_bot (G : Type u) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : IsAdjacent ∅ {botC G} := by
  refine ⟨fun _ h => h.elim, fun H hH K g hK => ?_, Set.empty_subset _, botC G, ⟨rfl, id⟩,
    fun K => ?_⟩
  · rw [Set.mem_singleton_iff] at hH ⊢
    subst hH
    change K.toSubgroup ≤ (⊥ : Subgroup G).map (MulAut.conj g).toMonoidHom at hK
    rw [Subgroup.map_bot, le_bot_iff] at hK
    exact toSubgroup_injective hK
  · rw [Set.sdiff_empty, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      exact ⟨1, (Subgroup.map_bot _).symm⟩
    · rintro ⟨g, hg⟩
      exact toSubgroup_injective (hg.trans (Subgroup.map_bot _))

end ClosedSubgroup
