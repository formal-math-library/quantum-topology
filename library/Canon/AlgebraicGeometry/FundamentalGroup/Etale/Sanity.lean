import Canon.AlgebraicGeometry.FundamentalGroup.Etale
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Tests of the category of covers of a space and of its fibre functor
-/

namespace TopCat

namespace CoverSanity

open CategoryTheory

universe u

section General

variable {X : TopCat.{u}}

/-- The objects of `Covers_X` are exactly the covering maps to `X`: an object of `Over X` underlies
a cover if and only if its structure map is a covering map. -/
theorem exists_cover_obj_eq_iff (f : Over X) :
    (∃ Y : X.Cover, Y.obj = f) ↔ IsCoveringMap f.hom :=
  ⟨fun ⟨Y, h⟩ => h ▸ Y.property, fun h => ⟨⟨f, h⟩, rfl⟩⟩

/-- The total space and the projection of the cover made from a covering map `p : Y → X` are
`Y` and `p`. -/
theorem total_proj_mk {Y : TopCat.{u}} (p : Y ⟶ X) (hp : IsCoveringMap p) :
    Cover.total (X := X) ⟨Over.mk p, hp⟩ = Y ∧ HEq (Cover.proj (X := X) ⟨Over.mk p, hp⟩) p :=
  ⟨rfl, HEq.rfl⟩

/-- The projection of every cover is a covering map. -/
theorem isCoveringMap_proj (Y : X.Cover) : IsCoveringMap Y.proj :=
  Y.property

/-- The projection `X × I → X`, for a discrete space `I`: the sum of copies of `X` indexed by `I`,
each mapped identically to `X`. -/
def prodFst (X : TopCat.{u}) (I : Type u) [TopologicalSpace I] : TopCat.of (X × I) ⟶ X :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

/-- The projection `B × I → B` with `I` discrete is a covering map. -/
theorem isCoveringMap_fst (B I : Type u) [TopologicalSpace B] [TopologicalSpace I]
    [DiscreteTopology I] : IsCoveringMap (Prod.fst : B × I → B) :=
  IsFiberBundle.isCoveringMap (F := I) fun x =>
    ⟨{ toOpenPartialHomeomorph := OpenPartialHomeomorph.refl _
       baseSet := Set.univ
       open_baseSet := isOpen_univ
       source_eq := rfl
       target_eq := by simp
       proj_toFun := fun _ _ => rfl }, Set.mem_univ x⟩

/-- The page's condition, in both directions: a continuous map `p : Y → X` is the projection of a
cover exactly when every point of `X` has an open neighbourhood `U` with `p⁻¹(U)` homeomorphic
over `U` to `U × I`, a sum of copies of `U`, for a discrete space `I`. -/
theorem exists_cover_obj_eq_mk_iff {Y : TopCat.{u}} (p : Y ⟶ X) :
    (∃ Z : X.Cover, Z.obj = Over.mk p) ↔
      ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ (I : Type u) (_ : TopologicalSpace I)
        (_ : DiscreteTopology I) (e : (p ⁻¹' U) ≃ₜ U × I), ∀ y, (e y).1 = ⟨p y.1, y.2⟩ := by
  rw [exists_cover_obj_eq_iff]
  change IsCoveringMap p ↔ _
  constructor
  · intro h x
    obtain ⟨hd, U, hxU, hU, -, H, hH⟩ := h x
    exact ⟨U, hU, hxU, _, inferInstance, hd, H, fun y => Subtype.ext (hH y)⟩
  · intro h
    rw [isCoveringMap_iff_isCoveringMapOn_univ]
    intro x _
    obtain ⟨U, hU, hx, I, _, _, e, he⟩ := h x
    have hp : Continuous p := p.hom.continuous
    have hres : IsCoveringMap (U.restrictPreimage p) := by
      have : U.restrictPreimage p = Prod.fst ∘ e := funext fun y => (he y).symm
      rw [this]
      exact (isCoveringMap_fst U I).comp_homeomorph e
    exact IsCoveringMapOn.of_isCoveringMap_restrictPreimage U hU (hU.preimage hp) hres x hx

/-- The morphisms of `Covers_X` from `p : Y → X` to `q : Z → X` are the continuous maps
`f : Y → Z` with `q ∘ f = p`. -/
def homEquiv (Y Z : X.Cover) :
    (Y ⟶ Z) ≃ {f : C(Y.obj.left, Z.obj.left) // ∀ y, Z.obj.hom (f y) = Y.obj.hom y} where
  toFun f := ⟨f.hom.left.hom, fun y => ConcreteCategory.congr_hom (Over.w f.hom) y⟩
  invFun f := ObjectProperty.homMk (Over.homMk (TopCat.ofHom f.1) (by
    ext y
    exact f.2 y))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Composition in `Covers_X` is composition of maps, and the identity of a cover is the
identity map of its total space. -/
theorem homEquiv_comp_id {Y Z W : X.Cover} (f : Y ⟶ Z) (g : Z ⟶ W) (y : Y.obj.left) :
    (homEquiv Y W (f ≫ g)).1 y = (homEquiv Z W g).1 ((homEquiv Y Z f).1 y) ∧
      (homEquiv Y Y (𝟙 Y)).1 y = y :=
  ⟨rfl, rfl⟩

/-- Two covers are isomorphic in `Covers_X` exactly when their total spaces are homeomorphic
over `X`. -/
theorem nonempty_iso_iff (Y Z : X.Cover) :
    Nonempty (Y ≅ Z) ↔
      ∃ e : Y.obj.left ≃ₜ Z.obj.left, ∀ y, Z.obj.hom (e y) = Y.obj.hom y := by
  constructor
  · rintro ⟨i⟩
    refine ⟨{ toFun := (homEquiv Y Z i.hom).1
              invFun := (homEquiv Z Y i.inv).1
              left_inv := fun y => ?_
              right_inv := fun z => ?_
              continuous_toFun := (homEquiv Y Z i.hom).1.continuous
              continuous_invFun := (homEquiv Z Y i.inv).1.continuous },
      (homEquiv Y Z i.hom).2⟩
    · have h := congrArg (fun f => (homEquiv Y Y f).1 y) i.hom_inv_id
      exact h
    · have h := congrArg (fun f => (homEquiv Z Z f).1 z) i.inv_hom_id
      exact h
  · rintro ⟨e, he⟩
    refine ⟨⟨(homEquiv Y Z).symm ⟨⟨e, e.continuous⟩, he⟩,
      (homEquiv Z Y).symm ⟨⟨e.symm, e.symm.continuous⟩, fun z => ?_⟩, ?_, ?_⟩⟩
    · have h := he (e.symm z)
      rw [e.apply_symm_apply] at h
      exact h.symm
    · apply (homEquiv Y Y).injective
      apply Subtype.ext
      ext y
      exact e.symm_apply_apply y
    · apply (homEquiv Z Z).injective
      apply Subtype.ext
      ext z
      exact e.apply_symm_apply z

/-- The trivial cover `X × I → X` with discrete fibre `I`. -/
def trivial (X : TopCat.{u}) (I : Type u) [TopologicalSpace I] [DiscreteTopology I] : X.Cover :=
  ⟨Over.mk (prodFst X I), isCoveringMap_fst X I⟩

/-- The empty cover `∅ → X`. -/
def empty (X : TopCat.{u}) : X.Cover :=
  ⟨Over.mk (TopCat.ofHom ⟨fun e : PEmpty.{u + 1} => e.elim, continuous_of_discreteTopology⟩),
    @IsCoveringMap.of_isEmpty _ _ _ _ _ (inferInstanceAs (IsEmpty PEmpty.{u + 1}))⟩

/-- The identity cover `X → X`. -/
def identity (X : TopCat.{u}) : X.Cover :=
  ⟨Over.mk (𝟙 X), by
    have h : IsCoveringMap ((Prod.fst : X × PUnit.{u + 1} → X) ∘ (Homeomorph.prodPUnit X).symm) :=
      (isCoveringMap_fst X PUnit.{u + 1}).comp_homeomorph _
    exact h⟩

/-- The empty cover is a cover of every space: covers need not be surjective. -/
theorem isEmpty_empty_left (X : TopCat.{u}) : IsEmpty (empty X).obj.left :=
  inferInstanceAs (IsEmpty PEmpty.{u + 1})

/-- Every space has a cover with empty total space. -/
theorem exists_cover_isEmpty_total (X : TopCat.{u}) : ∃ Y : X.Cover, IsEmpty Y.total :=
  ⟨empty X, isEmpty_empty_left X⟩

/-- The identity cover is a terminal object of `Covers_X`: every cover has exactly one morphism
to it, its projection. -/
theorem existsUnique_hom_identity (Y : X.Cover) :
    ∃! f : Y ⟶ identity X, ∀ y, (homEquiv Y (identity X) f).1 y = Y.obj.hom y := by
  refine ⟨(homEquiv Y (identity X)).symm ⟨Y.obj.hom.hom, fun y => rfl⟩, fun y => rfl, ?_⟩
  intro f hf
  apply (homEquiv Y (identity X)).injective
  apply Subtype.ext
  ext y
  exact hf y

end General

section FiberFunctor

variable {X : TopCat.{u}} (x : X)

/-- The fibre functor sends a cover `p : Y → X` to the set `p⁻¹(x)`. -/
theorem fiberFunctor_obj (Y : X.Cover) :
    (Cover.fiberFunctor x).obj Y = ↥(Y.obj.hom ⁻¹' {x}) :=
  rfl

/-- A point of the total space lies in the fibre over `x` exactly when it maps to `x`, and
every such point is a point of the fibre. -/
theorem exists_fiberFunctor_obj_coe_eq_iff (Y : X.Cover) (y : Y.obj.left) :
    (∃ z : (Cover.fiberFunctor x).obj Y, z.1 = y) ↔ Y.obj.hom y = x :=
  ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun h => ⟨⟨y, h⟩, rfl⟩⟩

/-- The fibre functor sends a morphism of covers to its restriction to the fibres. -/
theorem fiberFunctor_map_coe {Y Z : X.Cover} (f : Y ⟶ Z) (y : (Cover.fiberFunctor x).obj Y) :
    ((Cover.fiberFunctor x).map f y).1 = (homEquiv Y Z f).1 y.1 :=
  rfl

/-- The fibre of the trivial cover `X × I → X` over `x` is `I`. -/
def fiberTrivialEquiv (I : Type u) [TopologicalSpace I] [DiscreteTopology I] :
    (Cover.fiberFunctor x).obj (trivial X I) ≃ I where
  toFun y := y.1.2
  invFun i := ⟨(x, i), rfl⟩
  left_inv y := Subtype.ext (Prod.ext y.2.symm rfl)
  right_inv _ := rfl

/-- The point of the fibre of `X × I → X` over `x` with index `i` is `(x, i)`. -/
theorem fiberTrivialEquiv_symm_coe (I : Type u) [TopologicalSpace I] [DiscreteTopology I]
    (i : I) : ((fiberTrivialEquiv x I).symm i).1 = (x, i) :=
  rfl

/-- The fibre of the empty cover is empty. -/
theorem isEmpty_fiberFunctor_obj_empty : IsEmpty ((Cover.fiberFunctor x).obj (empty X)) :=
  ⟨fun y => (isEmpty_empty_left X).false y.1⟩

/-- The fibre of the identity cover over `x` is the one-point set `{x}`. -/
theorem fiberFunctor_obj_identity_eq (y : (Cover.fiberFunctor x).obj (identity X)) :
    y = ⟨x, rfl⟩ :=
  Subtype.ext y.2

/-- The fibre of the identity cover has exactly one point. -/
theorem card_fiberFunctor_obj_identity :
    Nat.card ((Cover.fiberFunctor x).obj (identity X)) = 1 := by
  have : Unique ((Cover.fiberFunctor x).obj (identity X)) :=
    ⟨⟨⟨x, rfl⟩⟩, fun y => fiberFunctor_obj_identity_eq x y⟩
  exact Nat.card_unique

/-- The fibres of a cover with injective projection have at most one point. -/
theorem subsingleton_fiberFunctor_obj_of_injective (Y : X.Cover)
    (h : Function.Injective Y.obj.hom) : Subsingleton ((Cover.fiberFunctor x).obj Y) :=
  ⟨fun y z => Subtype.ext (h (y.2.trans z.2.symm))⟩

/-- On a connected cover the fibre functor is faithful in the strong sense: two morphisms from a
cover with connected total space that agree at one point of the fibre over `x` are equal. -/
theorem eq_of_fiberFunctor_map_eq {Y Z : X.Cover} [PreconnectedSpace Y.obj.left]
    {f g : Y ⟶ Z} (y : (Cover.fiberFunctor x).obj Y)
    (h : (Cover.fiberFunctor x).map f y = (Cover.fiberFunctor x).map g y) : f = g := by
  apply (homEquiv Y Z).injective
  apply Subtype.ext
  apply DFunLike.coe_injective
  refine Z.property.eq_of_comp_eq (homEquiv Y Z f).1.continuous (homEquiv Y Z g).1.continuous
    (funext fun a => ?_) y.1 (congrArg Subtype.val h)
  exact ((homEquiv Y Z f).2 a).trans ((homEquiv Y Z g).2 a).symm

end FiberFunctor

section Circle

/-- The circle `ℝ/ℤ`. -/
abbrev circle : TopCat.{0} := TopCat.of (AddCircle (1 : ℝ))

/-- The point `1/2` of the circle `ℝ/ℤ`. -/
noncomputable abbrev half : AddCircle (1 : ℝ) := ((1 / 2 : ℝ) : AddCircle (1 : ℝ))

/-- The point `1/2` of the circle is not `0`. -/
theorem half_ne_zero : half ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
  rw [zsmul_eq_mul, mul_one] at hn
  have h2 : ((2 * n : ℤ) : ℝ) = 1 := by
    rw [Int.cast_mul, hn]
    norm_num
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- Twice the point `1/2` of the circle is `0`. -/
theorem two_nsmul_half : 2 • half = 0 := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  norm_num

/-- The points of the circle with `2u = 0` are `0` and `1/2`. -/
theorem two_nsmul_eq_zero_iff (u : AddCircle (1 : ℝ)) : 2 • u = 0 ↔ u = 0 ∨ u = half := by
  rw [AddCircle.nsmul_eq_zero_iff two_pos]
  constructor
  · rintro ⟨m, hm, rfl⟩
    interval_cases m
    · left
      norm_num
    · right
      norm_num
  · rintro (rfl | rfl)
    · exact ⟨0, two_pos, by norm_num⟩
    · exact ⟨1, one_lt_two, by norm_num⟩

/-- Adding `1/2` does not change the double of a point of the circle. -/
theorem two_nsmul_add_half (u : AddCircle (1 : ℝ)) : 2 • (u + half) = 2 • u := by
  rw [nsmul_add, two_nsmul_half, add_zero]

/-- The double of the class of `t/2` is the class of `t`. -/
theorem two_nsmul_coe_div_two (t : ℝ) :
    2 • ((t / 2 : ℝ) : AddCircle (1 : ℝ)) = ((t : ℝ) : AddCircle (1 : ℝ)) := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  congr 1
  push_cast
  ring

/-- The double cover `u ↦ 2u` of the circle by itself (the map `z ↦ z²` of the unit circle). -/
def doubling : circle.Cover :=
  ⟨Over.mk (TopCat.ofHom ⟨fun u : AddCircle (1 : ℝ) => 2 • u, continuous_nsmul 2⟩),
    (AddCircle.isAddQuotientCoveringMap_nsmul (1 : ℝ) (n := 2)
      (isUnit_iff_ne_zero.mpr (by norm_num))).isCoveringMap⟩

/-- The universal cover `ℝ → ℝ/ℤ` of the circle. -/
def line : circle.Cover :=
  ⟨Over.mk (TopCat.ofHom ⟨((↑) : ℝ → AddCircle (1 : ℝ)), continuous_quotient_mk'⟩),
    AddCircle.isCoveringMap_coe (1 : ℝ)⟩

/-- The deck transformation `u ↦ u + 1/2` of the double cover. -/
noncomputable def deck : doubling ⟶ doubling :=
  ObjectProperty.homMk (Over.homMk
    (TopCat.ofHom ⟨fun u : AddCircle (1 : ℝ) => u + half, continuous_id.add continuous_const⟩)
    (by
      ext u
      exact two_nsmul_add_half u))

/-- The morphism `t ↦ t/2` from the universal cover to the double cover. -/
noncomputable def lineToDoubling : line ⟶ doubling :=
  ObjectProperty.homMk (Over.homMk
    (TopCat.ofHom ⟨fun t : ℝ => ((t / 2 : ℝ) : AddCircle (1 : ℝ)),
      continuous_quotient_mk'.comp (continuous_id.div_const 2)⟩)
    (by
      ext t
      exact two_nsmul_coe_div_two t))

/-- The total space of the double cover is connected. -/
theorem connectedSpace_doubling_left : ConnectedSpace doubling.obj.left :=
  show ConnectedSpace (AddCircle (1 : ℝ)) from inferInstance

/-- The double cover is not isomorphic to the trivial cover with two sheets: the total space
of the latter is not connected. -/
theorem not_nonempty_iso_doubling_trivial :
    ¬ Nonempty (doubling ≅ trivial circle (ULift.{0} (Fin 2))) := by
  rw [nonempty_iso_iff]
  rintro ⟨e, -⟩
  have := connectedSpace_doubling_left
  have hc : ConnectedSpace (AddCircle (1 : ℝ) × ULift.{0} (Fin 2)) :=
    e.surjective.connectedSpace e.continuous
  have hclopen : IsClopen ((Prod.snd : AddCircle (1 : ℝ) × ULift.{0} (Fin 2) → _) ⁻¹' {⟨0⟩}) :=
    (isClopen_discrete _).preimage continuous_snd
  rcases isClopen_iff.1 hclopen with h | h
  · have : ((0 : AddCircle (1 : ℝ)), (⟨0⟩ : ULift.{0} (Fin 2))) ∈
        (Prod.snd : AddCircle (1 : ℝ) × ULift.{0} (Fin 2) → _) ⁻¹' {⟨0⟩} := rfl
    rw [h] at this
    exact this
  · have : ((0 : AddCircle (1 : ℝ)), (⟨1⟩ : ULift.{0} (Fin 2))) ∈
        (Prod.snd : AddCircle (1 : ℝ) × ULift.{0} (Fin 2) → _) ⁻¹' {⟨0⟩} := by
      rw [h]
      trivial
    have h01 : (⟨1⟩ : ULift.{0} (Fin 2)) = ⟨0⟩ := this
    exact absurd (congrArg ULift.down h01) (by decide)

/-- The inclusion of the open interval `(0, 1)` in the real line is not a covering map: no
neighbourhood of `0` is evenly covered. -/
theorem not_isCoveringMap_Ioo : ¬ IsCoveringMap (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) := by
  intro h
  obtain ⟨-, U, h0U, hU, -, H, -⟩ := h (0 : ℝ)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 h0U
  have hmem : min (ε / 2) (1 / 2) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (half_pos hε) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hU' : min (ε / 2) (1 / 2) ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hmem.1]
    exact (min_le_left _ _).trans_lt (half_lt_self hε))
  obtain ⟨⟨y, hy⟩, hy0⟩ := (H ⟨⟨_, hmem⟩, hU'⟩).2
  have h1 : y = 0 := hy0
  exact hy.1.ne' h1

/-- The inclusion of the open interval `(0, 1)` in the real line is a local homeomorphism, but
it is not the projection of a cover of the line. -/
theorem not_exists_cover_obj_eq_mk_Ioo :
    IsLocalHomeomorph (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) ∧
      ¬ ∃ Y : (TopCat.of ℝ).Cover, Y.obj = Over.mk (TopCat.ofHom
        ⟨(Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ), continuous_subtype_val⟩) := by
  refine ⟨isOpen_Ioo.isOpenEmbedding_subtypeVal.isLocalHomeomorph, ?_⟩
  rw [exists_cover_obj_eq_iff]
  exact not_isCoveringMap_Ioo

/-- No cover of the real line is homeomorphic over the line to the open interval `(0, 1)` with
its inclusion. -/
theorem not_exists_cover_homeomorph_Ioo :
    ¬ ∃ (Y : (TopCat.of ℝ).Cover) (e : Y.total ≃ₜ Set.Ioo (0 : ℝ) 1),
      ∀ y, Y.proj y = (e y : ℝ) := by
  rintro ⟨Y, e, he⟩
  apply not_isCoveringMap_Ioo
  have h : (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) = Y.obj.hom ∘ e.symm := funext fun t => by
    have h1 := he (e.symm t)
    rw [e.apply_symm_apply] at h1
    exact h1.symm
  rw [h]
  exact Y.property.comp_homeomorph e.symm

/-- The fibre of the double cover of the circle over every point has exactly two points. -/
theorem card_fiberFunctor_obj_doubling (x : circle) :
    Nat.card ((Cover.fiberFunctor x).obj doubling) = 2 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h0 := two_nsmul_coe_div_two t
  have hset : (doubling.obj.hom ⁻¹' {((t : ℝ) : AddCircle (1 : ℝ))} : Set (AddCircle (1 : ℝ))) =
      {((t / 2 : ℝ) : AddCircle (1 : ℝ)), ((t / 2 : ℝ) : AddCircle (1 : ℝ)) + half} := by
    ext u
    change 2 • u = ((t : ℝ) : AddCircle (1 : ℝ)) ↔ _
    rw [← h0, ← sub_eq_zero, ← nsmul_sub, two_nsmul_eq_zero_iff, sub_eq_zero, sub_eq_iff_eq_add']
    rfl
  change Nat.card ↥(doubling.obj.hom ⁻¹' {((t : ℝ) : AddCircle (1 : ℝ))}) = 2
  rw [Nat.card_coe_set_eq]
  exact (congrArg Set.ncard hset).trans
    (Set.ncard_pair fun h => half_ne_zero (by simpa using h.symm))

/-- The point `0` of the fibre of the double cover over `0`. -/
def fiberZero : (Cover.fiberFunctor (0 : circle)).obj doubling :=
  ⟨(0 : AddCircle (1 : ℝ)), nsmul_zero 2⟩

/-- The point `1/2` of the fibre of the double cover over `0`. -/
noncomputable def fiberHalf : (Cover.fiberFunctor (0 : circle)).obj doubling :=
  ⟨half, two_nsmul_half⟩

/-- The fibre functor sends the deck transformation to the transposition of the two points
`0`, `1/2` of the fibre over `0`; in particular not to the identity. -/
theorem fiberFunctor_map_deck :
    (Cover.fiberFunctor (0 : circle)).map deck fiberZero = fiberHalf ∧
      (Cover.fiberFunctor (0 : circle)).map deck fiberHalf = fiberZero ∧
      fiberZero ≠ fiberHalf := by
  refine ⟨Subtype.ext (zero_add half), Subtype.ext ?_, fun h =>
    half_ne_zero (congrArg Subtype.val h).symm⟩
  change half + half = 0
  rw [← two_nsmul, two_nsmul_half]

/-- The fibre of the universal cover `ℝ → ℝ/ℤ` over `0` is the set of integers. -/
noncomputable def fiberLineEquiv : (Cover.fiberFunctor (0 : circle)).obj line ≃ ℤ where
  toFun y := ((AddCircle.coe_eq_zero_iff (1 : ℝ)).mp y.2).choose
  invFun n := ⟨(n : ℝ), (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, by simp⟩⟩
  left_inv y := Subtype.ext (by
    have h := ((AddCircle.coe_eq_zero_iff (1 : ℝ)).mp y.2).choose_spec
    rw [zsmul_eq_mul, mul_one] at h
    exact h)
  right_inv n := by
    have h := ((AddCircle.coe_eq_zero_iff (1 : ℝ)).mp
      ((AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, by simp⟩ :
        (((n : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0)).choose_spec
    rw [zsmul_eq_mul, mul_one] at h
    exact_mod_cast h

/-- The circle has a cover with an infinite fibre: the universal cover `ℝ → ℝ/ℤ`. -/
theorem exists_cover_infinite_proj_preimage :
    ∃ Y : circle.Cover, Infinite (Y.proj ⁻¹' {(0 : circle)}) :=
  ⟨line, Infinite.of_injective fiberLineEquiv.symm fiberLineEquiv.symm.injective⟩

/-- The point of the fibre of `ℝ → ℝ/ℤ` over `0` that corresponds to the integer `n` is `n`. -/
theorem fiberLineEquiv_symm_coe (n : ℤ) : ((n : ℝ) : ℝ) = (fiberLineEquiv.symm n).1 :=
  rfl

/-- On the fibres over `0` the morphism `t ↦ t/2` is the reduction of integers modulo `2`: it
sends an even integer to `0` and an odd integer to `1/2`. -/
theorem fiberFunctor_map_lineToDoubling (n : ℤ) :
    (Cover.fiberFunctor (0 : circle)).map lineToDoubling (fiberLineEquiv.symm n) =
      if Even n then fiberZero else fiberHalf := by
  apply Subtype.ext
  change (((n : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) = _
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := hn
    change _ = (0 : AddCircle (1 : ℝ))
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨m, by push_cast; ring⟩
  · obtain ⟨m, rfl⟩ := Int.not_even_iff_odd.1 hn
    change _ = half
    have h : (((2 * m + 1 : ℤ) : ℝ) / 2 : ℝ) = (1 / 2 : ℝ) + m := by push_cast; ring
    rw [h, AddCircle.coe_add, add_eq_left, AddCircle.coe_eq_zero_iff]
    exact ⟨m, by simp⟩

/-- The deck transformation is not the identity of the double cover. -/
theorem deck_ne_id : deck ≠ 𝟙 doubling := fun h =>
  fiberFunctor_map_deck.2.2 (by
    have h1 := fiberFunctor_map_deck.1
    rw [h, CategoryTheory.Functor.map_id] at h1
    exact h1)

/-- The cover `{true} → {false, true}` of the discrete two-point space by one point. -/
def point : (TopCat.of Bool).Cover :=
  ⟨Over.mk (TopCat.ofHom ⟨fun _ : PUnit.{1} => true, continuous_const⟩),
    IsCoveringMap.of_discreteTopology (E := PUnit.{1}) (X := Bool) _⟩

/-- Over a base that is not connected the fibre depends on the point: the one-point cover of
the two-point space has one point over `true` and none over `false`. -/
theorem card_fiberFunctor_obj_point :
    Nat.card ((Cover.fiberFunctor (X := TopCat.of Bool) true).obj point) = 1 ∧
      IsEmpty ((Cover.fiberFunctor (X := TopCat.of Bool) false).obj point) := by
  constructor
  · have : Unique ((Cover.fiberFunctor (X := TopCat.of Bool) true).obj point) :=
      ⟨⟨⟨PUnit.unit, rfl⟩⟩, fun y => Subtype.ext rfl⟩
    exact Nat.card_unique
  · exact ⟨fun y => Bool.noConfusion (y.2 : true = false)⟩

end Circle

end CoverSanity

end TopCat
