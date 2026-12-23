/-
Tests for the classes of collared bordisms between unoriented bordisms.
-/
import Canon.Bordism.TwoClass
import Canon.Bordism.Unoriented.Forget
import Canon.Bordism.Unoriented.TwoClass
import Canon.Bordism.Unoriented.TwoMappingCylinder
import Canon.Bordism.Unoriented.TwoSum
import Canon.Bordism.Unoriented.Witnesses.Interval
import Canon.Bordism.Unoriented.Witnesses.SqueezedCylinder
import Canon.Bordism.Unoriented.Witnesses.SwapCylinder
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Bordism.TwoForget
import Canon.Lemmas.Bordism.Unoriented.TwoClassCalculus
import Canon.Lemmas.Bordism.Unoriented.TwoCollar
import Canon.Lemmas.Bordism.Unoriented.TwoPseudoIsotopy

/-!
# Tests for `Canon.Bordism.Unoriented.TwoClass`

The class of a bordism between bordisms: two bordisms have the same class exactly when they are
equivalent; every class is the class of a bordism, so that a property of classes holds as soon
as it holds for the classes of bordisms; a map on bordisms which takes the same value on
equivalent bordisms factors through the classes in exactly one way, which characterises the
classes and the class map; equal classes have homeomorphic manifolds, and the class of a bordism
without points is not the class of a bordism with a point.

Examples: the identity class is the class of the cylinder, and also the class of the mapping
cylinder of the identity and of the cylinder with a squeezed collar, which is not the cylinder,
so that different bordisms can have the same class; over two copies of a closed manifold with a
point, the class of the
mapping cylinder of the exchange of the two copies is not the identity class, although the
manifolds are the same, so that over two spheres there are two classes of bordisms from the
bordism to itself.

Pseudo-isotopy: a bordism whose sides are identified through other maps of the cylinders, which
are pseudo-isotopic to the identity relative to the ends, has the same class; the
reparametrisations of the segment are such maps.

Composition: the classes of the bordisms between the bordisms from `M` to `N` are the morphisms
of a category, whose composition sends the classes of two bordisms to the class of any vertical
gluing of them and whose identities are the classes of the cylinders; the class of the mapping
cylinder of the exchange of two copies, composed with itself, is the identity class.
-/

namespace Unoriented.BordismB.TwoClassSanity

open scoped Manifold ContDiff
open TwoBordism

variable {m : ℕ} {M N : ClosedManifold m} {S T : BordismB M N}

/-! ### The class map -/

/-- Two bordisms from `S` to `T` have the same class exactly when they are equivalent. -/
theorem mk_eq_mk_iff_equiv (W W' : TwoBordism S T) : Class.mk W = Class.mk W' ↔ W.Equiv W' :=
  Class.mk_eq_mk_iff

/-- Every class is the class of a bordism. -/
theorem surjective_mk : Function.Surjective (Class.mk : TwoBordism S T → Class S T) :=
  Class.exists_rep

/-- A property of classes holds for all classes as soon as it holds for the classes of
bordisms. -/
theorem forall_class_iff (P : Class S T → Prop) : (∀ a, P a) ↔ ∀ W, P (Class.mk W) :=
  ⟨fun h W => h _, fun h a => by obtain ⟨W, rfl⟩ := Class.exists_rep a; exact h W⟩

/-- The classes are the quotient of the bordisms by equivalence: a map on bordisms which takes
the same value on equivalent bordisms factors through the class map in exactly one way. -/
theorem existsUnique_lift {α : Type} (f : TwoBordism S T → α)
    (hf : ∀ W W', W.Equiv W' → f W = f W') :
    ∃! g : Class S T → α, ∀ W, g (Class.mk W) = f W := by
  refine ⟨Quotient.lift f hf, fun W => rfl, fun g hg => funext fun a => ?_⟩
  obtain ⟨W, rfl⟩ := Class.exists_rep a
  exact hg W

/-- Bordisms with the same class have homeomorphic manifolds. -/
theorem nonempty_homeomorph_of_mk_eq {W W' : TwoBordism S T} (h : Class.mk W = Class.mk W') :
    Nonempty (W.carrier ≃ₜ W'.carrier) := by
  obtain ⟨ψ, -⟩ := Class.mk_eq_mk_iff.1 h
  exact ⟨ψ.toHomeomorph⟩

/-- The class of a bordism without points is not the class of a bordism with a point. -/
theorem mk_ne_mk_of_isEmpty_of_nonempty (W W' : TwoBordism S T) [IsEmpty W.carrier]
    [Nonempty W'.carrier] : Class.mk W ≠ Class.mk W' := fun h => by
  obtain ⟨e⟩ := nonempty_homeomorph_of_mk_eq h
  obtain ⟨x⟩ := ‹Nonempty W'.carrier›
  exact isEmptyElim (e.symm x)

/-! ### Examples -/

/-- The identity class of `S` is the class of the cylinder over `S`. -/
theorem id_eq_mk_cylinder (S : BordismB M N) : Class.id S = Class.mk (TwoBordism.cylinder S) :=
  rfl

/-- The identity class of `S` is also the class of the mapping cylinder of the identity of `S`,
another bordism from `S` to `S`. -/
theorem id_eq_mk_mappingCylinder_refl (S : BordismB M N) :
    Class.id S = Class.mk (mappingCylinder (S := S) (T := S) (Diffeomorph.refl _ _ _)
      ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩) :=
  Class.mk_eq_mk_iff.2 ⟨Diffeomorph.refl _ _ _, 1, one_pos, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- The class map is not injective: over a bordism with a point, the cylinder and the cylinder
with a squeezed collar are two different bordisms with the same class. -/
theorem exists_ne_mk_eq_mk (S : BordismB M N) [Nonempty S.carrier] :
    ∃ W W' : TwoBordism S S, W ≠ W' ∧ Class.mk W = Class.mk W' :=
  ⟨squeezedCylinder S, TwoBordism.cylinder S, squeezedCylinder_ne_cylinder S,
    Class.mk_eq_mk_iff.2 (cylinder_equiv_squeezedCylinder S).symm⟩

/-- Over two copies of a closed manifold with a point, the class of the mapping cylinder of the
exchange of the two copies is not the identity class, although the two bordisms have the same
manifold: a class remembers the collars. -/
theorem mk_swapCylinder_ne_id (S : BordismB M N) [IsEmpty M.carrier] [IsEmpty N.carrier]
    [Nonempty S.carrier] : Class.mk (swapCylinder S) ≠ Class.id (S.sum S) := fun h =>
  not_equiv_cylinder_swapCylinder S (Class.mk_eq_mk_iff.1 h.symm)

/-- So over two spheres, their orientations forgotten, there are two classes of bordisms from
the bordism to itself. -/
theorem exists_class_ne (k : ℕ) :
    ∃ a b : Class ((_root_.BordismB.sphere k).forget.sum (_root_.BordismB.sphere k).forget)
      ((_root_.BordismB.sphere k).forget.sum (_root_.BordismB.sphere k).forget), a ≠ b :=
  haveI : IsEmpty (_root_.BordismB.ClosedOrientedManifold.empty k).forget.carrier :=
    inferInstanceAs (IsEmpty (_root_.BordismB.ClosedOrientedManifold.empty k).carrier)
  haveI : Nonempty (_root_.BordismB.sphere k).forget.carrier :=
    _root_.BordismB.nonempty_sphere_carrier k
  ⟨Class.mk (swapCylinder (_root_.BordismB.sphere k).forget), Class.id _,
    mk_swapCylinder_ne_id (_root_.BordismB.sphere k).forget⟩

/-- A class over a bordism with ends which is not the identity class.  For a bordism `S₀` and a
closed manifold `T` with a point, the cylinder over `S₀` next to the mapping cylinder of the
exchange of two copies of `T` is a bordism from `S₀ ⊔ (T ⊔ T)` to itself whose sides are those
of the cylinder over `S₀`; a segment joins the first copy of `T` in its source to the same copy
in its target in the cylinder, and not here. -/
theorem mk_cylinder_sum_swapCylinder_ne_id {E E' : ClosedManifold m} (S₀ : BordismB M N)
    (T : BordismB E E') [IsEmpty E.carrier] [IsEmpty E'.carrier] [Nonempty T.carrier] :
    Class.mk ((TwoBordism.cylinder S₀).sum (swapCylinder T)) ≠ Class.id (S₀.sum (T.sum T)) :=
  fun h => by
  obtain ⟨x⟩ := ‹Nonempty T.carrier›
  have hbot : _root_.BordismB.cylinderInCollar (S₀.carrier ⊕ (T.carrier ⊕ T.carrier))
      (Manifold.halfLineMk 0, Sum.inr (Sum.inl x)) = (⊥, Sum.inr (Sum.inl x)) :=
    Prod.ext (Subtype.ext ((_root_.BordismB.cylinderInCollar_fst_eq_zero_iff _).2
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) rfl
  have htop : _root_.BordismB.cylinderOutCollar (S₀.carrier ⊕ (T.carrier ⊕ T.carrier))
      (Manifold.halfLineMk 0, Sum.inr (Sum.inl x)) = (⊤, Sum.inr (Sum.inl x)) :=
    Prod.ext (Subtype.ext ((_root_.BordismB.cylinderOutCollar_fst_eq_one_iff _).2
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl))) rfl
  refine TwoBordism.not_equiv_of_path_of_continuous_bool
    (W := TwoBordism.cylinder (S₀.sum (T.sum T)))
    (W' := (TwoBordism.cylinder S₀).sum (swapCylinder T)) (Sum.inr (Sum.inl x))
    (Sum.inr (Sum.inl x)) (fun u => (u, Sum.inr (Sum.inl x)))
    (Continuous.prodMk_left (Sum.inr (Sum.inl x) : S₀.carrier ⊕ (T.carrier ⊕ T.carrier)))
    hbot.symm htop.symm
    (Sum.elim (fun _ => true) fun q : Set.Icc (0 : ℝ) 1 × (T.carrier ⊕ T.carrier) =>
      q.2.isLeft)
    (continuous_const.sumElim ((continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩ :
      Continuous (Sum.isLeft : T.carrier ⊕ T.carrier → Bool)).comp continuous_snd)) ?_
    (Class.mk_eq_mk_iff.1 h.symm)
  exact Bool.noConfusion

/-- So over an interval next to two circles, a bordism whose ends are two points, there is a
class of bordisms from the bordism to itself which is not the identity class. -/
theorem exists_class_ne_id_interval_sum :
    ∃ a : Class (interval.sum ((_root_.BordismB.sphere 0).forget.sum
        (_root_.BordismB.sphere 0).forget))
      (interval.sum ((_root_.BordismB.sphere 0).forget.sum (_root_.BordismB.sphere 0).forget)),
      a ≠ Class.id _ :=
  haveI : IsEmpty (_root_.BordismB.ClosedOrientedManifold.empty 0).forget.carrier :=
    inferInstanceAs (IsEmpty (_root_.BordismB.ClosedOrientedManifold.empty 0).carrier)
  haveI : Nonempty (_root_.BordismB.sphere 0).forget.carrier :=
    _root_.BordismB.nonempty_sphere_carrier 0
  ⟨_, mk_cylinder_sum_swapCylinder_ne_id interval (_root_.BordismB.sphere 0).forget⟩

/-! ### Pseudo-isotopy -/

/-- The diffeomorphism `ψ : W → W'` presents `W'` as `W` with the identifications of its two
sides replaced by other ones: near the boundary `ψ` carries the collars of the source and of the
target of `W` to those of `W'`, and the collars of the sides of `W` over `M` and over `N` to the
collars of the sides of `W'` run through the maps `φ` of `[0, 1] × M` and `χ` of `[0, 1] × N`. -/
def IsSideChange {W W' : TwoBordism S T}
    (ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier)
    (φ : (BordismB.cylinder M).carrier → (BordismB.cylinder M).carrier)
    (χ : (BordismB.cylinder N).carrier → (BordismB.cylinder N).carrier) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
      ψ (W.sourceCollar p) = W'.sourceCollar p) ∧
    (∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < ε →
      ψ (W.targetCollar p) = W'.targetCollar p) ∧
    (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, p.1.1 0 < ε →
      ψ (W.inCollar p) = W'.inCollar (p.1, φ p.2)) ∧
    ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier, p.1.1 0 < ε →
      ψ (W.outCollar p) = W'.outCollar (p.1, χ p.2)

/-- The map `φ` of the cylinder `[0, 1] × A` is pseudo-isotopic to the identity relative to the
ends: there is a diffeomorphism `F` of `[0, ∞) × ([0, 1] × A)` which is `(t, c) ↦ (t, φ c)` for
small `t`, the identity for large `t`, and the identity on the collars of the two ends of the
cylinder, near the ends. -/
def IsPseudoIsotopicToId (A : ClosedManifold m)
    (φ : (BordismB.cylinder A).carrier → (BordismB.cylinder A).carrier) : Prop :=
  ∃ (F : (EuclideanHalfSpace 1 × (BordismB.cylinder A).carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)),
      (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ (EuclideanHalfSpace 1 × (BordismB.cylinder A).carrier))
    (ε R : ℝ), 0 < ε ∧
    (∀ q : EuclideanHalfSpace 1 × (BordismB.cylinder A).carrier, q.1.1 0 < ε →
      F q = (q.1, φ q.2)) ∧
    (∀ q : EuclideanHalfSpace 1 × (BordismB.cylinder A).carrier, R ≤ q.1.1 0 → F q = q) ∧
    (∀ (t : EuclideanHalfSpace 1) (p : EuclideanHalfSpace 1 × A.carrier), p.1.1 0 < ε →
      F (t, (BordismB.cylinder A).inCollar p) = (t, (BordismB.cylinder A).inCollar p)) ∧
    ∀ (t : EuclideanHalfSpace 1) (p : EuclideanHalfSpace 1 × A.carrier), p.1.1 0 < ε →
      F (t, (BordismB.cylinder A).outCollar p) = (t, (BordismB.cylinder A).outCollar p)

/-- Two bordisms are equivalent exactly when one is the other with the identifications of its
sides replaced by the same ones. -/
theorem equiv_iff_exists_isSideChange_id (W W' : TwoBordism S T) :
    W.Equiv W' ↔ ∃ ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)),
      (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier, IsSideChange ψ id id :=
  Iff.rfl

/-- Replacing the identifications of the sides of a bordism between bordisms by pseudo-isotopic
ones does not change its class: if `W'` is `W` with the identifications of its sides run through
maps `φ` and `χ` of the cylinders over `M` and over `N` which are pseudo-isotopic to the identity
relative to the ends, then `W` and `W'` have the same class. -/
theorem mk_eq_mk_of_isPseudoIsotopicToId {W W' : TwoBordism S T}
    (ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier)
    {φ : (BordismB.cylinder M).carrier → (BordismB.cylinder M).carrier}
    {χ : (BordismB.cylinder N).carrier → (BordismB.cylinder N).carrier}
    (hψ : IsSideChange ψ φ χ) (hφ : IsPseudoIsotopicToId M φ) (hχ : IsPseudoIsotopicToId N χ) :
    Class.mk W = Class.mk W' := by
  obtain ⟨ε, hε, hs, ht, hi, ho⟩ := hψ
  obtain ⟨F, ε₁, R₁, hε₁, hF₀, hFR, hFin, hFout⟩ := hφ
  obtain ⟨G, ε₂, R₂, hε₂, hG₀, hGR, hGin, hGout⟩ := hχ
  have h₀ : min ε (min ε₁ ε₂) ≤ ε := min_le_left _ _
  have h₁ : min ε (min ε₁ ε₂) ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : min ε (min ε₁ ε₂) ≤ ε₂ := (min_le_right _ _).trans (min_le_right _ _)
  exact Class.mk_eq_mk_iff.2 (equiv_of_pseudoIsotopy (R := max R₁ R₂) ψ F G φ χ
    (lt_min hε (lt_min hε₁ hε₂))
    (fun q hq => hF₀ q (lt_of_lt_of_le hq h₁)) (fun q hq => hFR q ((le_max_left _ _).trans hq))
    (fun t p hp => hFin t p (lt_of_lt_of_le hp h₁))
    (fun t p hp => hFout t p (lt_of_lt_of_le hp h₁))
    (fun q hq => hG₀ q (lt_of_lt_of_le hq h₂)) (fun q hq => hGR q ((le_max_right _ _).trans hq))
    (fun t p hp => hGin t p (lt_of_lt_of_le hp h₂))
    (fun t p hp => hGout t p (lt_of_lt_of_le hp h₂))
    (fun p hp => hs p (lt_of_lt_of_le hp h₀)) (fun p hp => ht p (lt_of_lt_of_le hp h₀))
    (fun p hp => hi p (lt_of_lt_of_le hp h₀)) (fun p hp => ho p (lt_of_lt_of_le hp h₀)))

/-- A reparametrisation `(u, x) ↦ (ℓ u, x)` of the segment of the cylinder `[0, 1] × A`, by a
map `ℓ` of `[0, 1]` given by a smooth function with positive derivative which is the identity
near both ends, is pseudo-isotopic to the identity relative to the ends. -/
theorem isPseudoIsotopicToId_cylinderMap (A : ClosedManifold m) {L : ℝ → ℝ}
    (hL : ContDiff ℝ ∞ L) (hL' : ∀ u, 0 < deriv L u) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ u, u ≤ δ → L u = u) (h1 : ∀ u, 1 - δ ≤ u → L u = u)
    {ℓ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1} (hℓ : ∀ u, (ℓ u : ℝ) = L u) :
    IsPseudoIsotopicToId A (cylinderMap A ℓ) := by
  obtain ⟨F, ε, hε, h⟩ := exists_pseudoIsotopy_cylinderMap A hL hL' hδ h0 h1 hℓ
  exact ⟨F, ε, 2, hε, h⟩

/-- So the class of a bordism does not depend on the parametrisation of the segments of its
sides. -/
theorem mk_eq_mk_of_isSideChange_cylinderMap {W W' : TwoBordism S T}
    (ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier)
    {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) (hL' : ∀ u, 0 < deriv L u) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ u, u ≤ δ → L u = u) (h1 : ∀ u, 1 - δ ≤ u → L u = u)
    {ℓ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1} (hℓ : ∀ u, (ℓ u : ℝ) = L u)
    (hψ : IsSideChange ψ (cylinderMap M ℓ) (cylinderMap N ℓ)) : Class.mk W = Class.mk W' :=
  mk_eq_mk_of_isPseudoIsotopicToId ψ hψ (isPseudoIsotopicToId_cylinderMap M hL hL' hδ h0 h1 hℓ)
    (isPseudoIsotopicToId_cylinderMap N hL hL' hδ h0 h1 hℓ)

/-! ### Vertical composition -/

/-- The classes of the bordisms between the bordisms from `M` to `N` are the morphisms of a
category.  There is a composition of classes which sends the classes of two bordisms `W₁` and
`W₂` to the class of any vertical gluing of `W₁` and `W₂`, for any identification `k₁`, `k₂` of
two stacked segments with one; the classes of the cylinders are left and right units for it,
and it is associative. -/
theorem exists_comp_isVGluing (M N : ClosedManifold m) :
    ∃ comp : ∀ {S T U : BordismB M N}, Class S T → Class T U → Class S U,
      (∀ {S T U : BordismB M N} (W₁ : TwoBordism S T) (W₂ : TwoBordism T U)
        (X : TwoBordism S U) (k₁ k₂ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)
        (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier),
        IsVGluing k₁ k₂ W₁ W₂ X j₁ j₂ → comp (Class.mk W₁) (Class.mk W₂) = Class.mk X) ∧
      (∀ {S T : BordismB M N} (f : Class S T),
        comp (Class.id S) f = f ∧ comp f (Class.id T) = f) ∧
      ∀ {S T U V : BordismB M N} (f : Class S T) (g : Class T U) (h : Class U V),
        comp (comp f g) h = comp f (comp g h) :=
  ⟨Class.vcomp, fun W₁ W₂ X _ _ j₁ j₂ h =>
    (Class.IsVComp.eq_vcomp ⟨W₁, W₂, X, j₁, j₂, rfl, rfl, rfl, h⟩).symm,
    fun f => ⟨Class.id_vcomp f, Class.vcomp_id f⟩, Class.vcomp_assoc⟩

/-- Any two bordisms between bordisms which share a face have a vertical gluing. -/
theorem exists_isVGluing_of_face {U : BordismB M N} (W₁ : TwoBordism S T)
    (W₂ : TwoBordism T U) :
    ∃ (k₁ k₂ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) (X : TwoBordism S U)
      (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier),
      IsVGluing k₁ k₂ W₁ W₂ X j₁ j₂ :=
  ⟨stdLower, stdUpper,
    exists_isVGluing (isGluing_cylinderMap_std M) (isGluing_cylinderMap_std N) W₁ W₂⟩

/-- The class of the mapping cylinder of the exchange of two copies of a closed manifold is its
own inverse, although it is not the identity class (`mk_swapCylinder_ne_id`): a vertical gluing
of two copies of this mapping cylinder has the class of the cylinder. -/
theorem exists_isVGluing_swapCylinder_mk_eq_id (S : BordismB M N) [IsEmpty M.carrier]
    [IsEmpty N.carrier] :
    ∃ (k₁ k₂ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) (X : TwoBordism (S.sum S) (S.sum S))
      (j₁ : (swapCylinder S).carrier → X.carrier) (j₂ : (swapCylinder S).carrier → X.carrier),
      IsVGluing k₁ k₂ (swapCylinder S) (swapCylinder S) X j₁ j₂ ∧
        Class.mk X = Class.id (S.sum S) := by
  obtain ⟨X, j₁, j₂, hX⟩ := exists_isVGluing (isGluing_cylinderMap_std _)
    (isGluing_cylinderMap_std _) (swapCylinder S) (swapCylinder S)
  let p : CollarDiffeo (S.sum S) (S.sum S) :=
    ⟨Diffeomorph.sumComm (𝓡∂ (m + 1)) S.carrier ∞ S.carrier,
      ⟨1, one_pos, fun p _ => by rcases p.2 with x | x <;> exact isEmptyElim x⟩,
      ⟨1, one_pos, fun p _ => by rcases p.2 with y | y <;> exact isEmptyElim y⟩⟩
  have hp : p.trans p = CollarDiffeo.refl (S.sum S) :=
    CollarDiffeo.ext fun x => by rcases x with x | x <;> rfl
  refine ⟨stdLower, stdUpper, X, j₁, j₂, hX, ?_⟩
  have h : Class.mk X = Class.vcomp (Class.ofDiffeo p) (Class.ofDiffeo p) :=
    Class.IsVComp.eq_vcomp ⟨_, _, X, j₁, j₂, rfl, rfl, rfl, hX⟩
  rw [h, Class.vcomp_ofDiffeo, hp, Class.ofDiffeo_refl]

/-! ### Classes of oriented bordisms -/

/-- Forgetting the orientations is well defined on classes: there is a map from the classes of
oriented bordisms between two oriented bordisms (`BordismB.TwoBordism.Class`) to the classes of
bordisms between the bordisms under them that sends the class of `V` to the class of the
bordism under `V`. -/
theorem exists_forget_class {M N : _root_.BordismB.ClosedOrientedManifold m}
    (S T : _root_.BordismB M N) :
    ∃ f : _root_.BordismB.TwoBordism.Class S T → Class S.forget T.forget,
      ∀ V : _root_.BordismB.TwoBordism S T,
        f (_root_.BordismB.TwoBordism.Class.mk V) = Class.mk V.forget :=
  ⟨Quotient.lift (s := _root_.BordismB.TwoBordism.setoid S T) (fun V => Class.mk V.forget)
    fun _ _ h => Class.mk_eq_mk_iff.2 (_root_.BordismB.TwoBordism.Equiv.forget h), fun _ => rfl⟩

end Unoriented.BordismB.TwoClassSanity
