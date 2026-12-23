/-
Principal bundles under homeomorphisms and disjoint unions of the base.
-/
import Canon.Lemmas.Covering.Equivariant
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.FiniteGauge.Classification
import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.Groupoid
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Principal bundles under homeomorphisms and disjoint unions of the base

The sum of `1 / #Aut P` over the isomorphism classes of principal `Γ`-bundles over a space is
unchanged by homeomorphisms of the space, and over a disjoint union of two spaces it is the
product of the sums for the two spaces.

* `finsum_prod_mul_eq_finsum_mul_finsum`: a sum over pairs of products is the product of the
  sums.
* `CategoryTheory.finsum_isoClass_eq_of_homEquiv'`,
  `CategoryTheory.finsum_isoClass_eq_mul_of_homEquiv'`: sums of functions on the isomorphism
  classes of a groupoid, under an equivalence and for a product.
* `CategoryTheory.finsum_isoClass_eq_of_homEquiv`,
  `CategoryTheory.finsum_isoClass_eq_mul_of_homEquiv`: the case of the function `1 / #Aut`.
* `IsQuotientCoveringMap.restrictPreimage`, `IsQuotientCoveringMap.sumMap`: restrictions and
  disjoint unions of quotient covering maps.
* `FiniteGauge.PrincipalBundleB.mapHomeomorph`, `FiniteGauge.PrincipalBundleB.sum`,
  `FiniteGauge.PrincipalBundleB.restrict`: transport of a bundle along a homeomorphism of the
  base, disjoint union of two bundles, restriction along an embedding.
* `FiniteGauge.PrincipalBundleB.finsum_isoClass_eq_of_homeomorph'`,
  `FiniteGauge.PrincipalBundleB.finsum_isoClass_sum_eq_mul'`: sums of functions on the
  isomorphism classes of bundles, under a homeomorphism and over a disjoint union of bases.
* `FiniteGauge.PrincipalBundleB.finsum_isoClass_eq_of_homeomorph`,
  `FiniteGauge.PrincipalBundleB.finsum_isoClass_sum_eq_mul`: the case of `1 / #Aut`.
* `FiniteGauge.PrincipalBundleB.hom_apply_eq_of_mem_connectedComponent`,
  `FiniteGauge.PrincipalBundleB.nonempty_hom_of_forall_restrict`: a morphism is determined by
  one value over each connected component of the base, and morphisms over the pieces of an
  open partition of the base glue.
* `FiniteGauge.PrincipalBundleB.finite_hom`,
  `FiniteGauge.PrincipalBundleB.finite_isoClass_of_compactSpace`: for a finite group, a compact
  manifold has finitely many bundles up to isomorphism, each with finitely many automorphisms.
* `FiniteGauge.PrincipalBundleB.card_isoClass_circle`: over the circle there are as many bundles
  up to isomorphism as conjugacy classes of the group.
* `FiniteGauge.PrincipalBundleB.exists_map_fst`,
  `FiniteGauge.PrincipalBundleB.exists_map_restrict_bottom`,
  `FiniteGauge.PrincipalBundleB.nonempty_hom_restrict_slice`: a bundle over the cylinder
  `X × [0, 1]` is the pull-back of a bundle over `X`, namely of its part over the bottom, and
  its parts over the slices `X × {t}` are isomorphic.
-/

open Function Topology

universe u v

/-- In a ring without zero divisors the sum of the products `f i * g j` over all pairs `(i, j)`
is the product of the sums, also when a support is infinite and the sums take the value `0`. -/
theorem finsum_prod_mul_eq_finsum_mul_finsum {I J R : Type*} [NonUnitalNonAssocSemiring R]
    [NoZeroDivisors R] (f : I → R) (g : J → R) :
    ∑ᶠ p : I × J, f p.1 * g p.2 = (∑ᶠ i, f i) * ∑ᶠ j, g j := by
  by_cases h : HasFiniteSupport fun p : I × J => f p.1 * g p.2
  · rw [finsum_curry _ h, finsum_mul]
    exact finsum_congr fun i => (mul_finsum g (f i)).symm
  · rw [finsum_of_not_hasFiniteSupport h]
    have hsupp : (support fun p : I × J => f p.1 * g p.2) = support f ×ˢ support g := by
      ext p
      simp
    rw [HasFiniteSupport, hsupp] at h
    by_cases hf : (support f).Finite
    · by_cases hg : (support g).Finite
      · exact absurd (hf.prod hg) h
      · rw [finsum_of_not_hasFiniteSupport (f := g) hg, mul_zero]
    · rw [finsum_of_not_hasFiniteSupport (f := f) hf, zero_mul]

namespace CategoryTheory

variable {C D E : Type*} [Category C] [Category D] [Category E]

/-- In a groupoid, an object has as many automorphisms as endomorphisms. -/
theorem card_aut_eq_card_end [IsGroupoid C] (P : C) : Nat.card (Aut P) = Nat.card (P ⟶ P) :=
  Nat.card_congr ⟨fun α => α.hom, fun f => asIso f, fun _ => Iso.ext rfl, fun _ => rfl⟩

/-- In a groupoid, two objects are isomorphic exactly when there is a morphism between them. -/
theorem isIsomorphic_iff_nonempty_hom [IsGroupoid C] {P Q : C} :
    IsIsomorphic P Q ↔ Nonempty (P ⟶ Q) :=
  ⟨fun ⟨e⟩ => ⟨e.hom⟩, fun ⟨f⟩ => ⟨asIso f⟩⟩

/-- **Sums over the isomorphism classes of equivalent groupoids.** Let `F` send the objects of
the groupoid `C` to objects of the groupoid `D`, in such a way that the morphisms `P ⟶ Q`
correspond to the morphisms `F P ⟶ F Q`, and that every object of `D` receives a morphism from
some `F P`.  If the functions `Z` and `W` on the isomorphism classes of `C` and of `D` take the
same value at the class of `P` and at the class of `F P`, then the sum of `Z` is the sum of
`W`. -/
theorem finsum_isoClass_eq_of_homEquiv' [IsGroupoid C] [IsGroupoid D] {K : Type*}
    [AddCommMonoid K] (F : C → D) (hF : ∀ P Q : C, Nonempty ((P ⟶ Q) ≃ (F P ⟶ F Q)))
    (hsurj : ∀ R : D, ∃ P : C, Nonempty (F P ⟶ R))
    (Z : Quotient (isIsomorphicSetoid C) → K) (W : Quotient (isIsomorphicSetoid D) → K)
    (h : ∀ P : C, Z (Quotient.mk _ P) = W (Quotient.mk _ (F P))) :
    ∑ᶠ c, Z c = ∑ᶠ d, W d := by
  have hwd : ∀ P Q : C, IsIsomorphic P Q → IsIsomorphic (F P) (F Q) := fun P Q h => by
    obtain ⟨e⟩ := hF P Q
    exact isIsomorphic_iff_nonempty_hom.mpr ((isIsomorphic_iff_nonempty_hom.mp h).map e)
  let R : Quotient (isIsomorphicSetoid C) → Quotient (isIsomorphicSetoid D) :=
    Quotient.map F hwd
  have hR : Bijective R := by
    constructor
    · intro c c' h
      induction c using Quotient.inductionOn with | h P =>
      induction c' using Quotient.inductionOn with | h Q =>
      obtain ⟨e⟩ := hF P Q
      have h1 : IsIsomorphic (F P) (F Q) := Quotient.exact h
      exact Quotient.sound (isIsomorphic_iff_nonempty_hom.mpr
        ((isIsomorphic_iff_nonempty_hom.mp h1).map e.symm))
    · intro d
      induction d using Quotient.inductionOn with | h S =>
      obtain ⟨P, hP⟩ := hsurj S
      exact ⟨Quotient.mk _ P, Quotient.sound (isIsomorphic_iff_nonempty_hom.mpr hP)⟩
  refine finsum_eq_of_bijective R hR fun c => ?_
  induction c using Quotient.inductionOn with | h P =>
  exact h P

/-- **Invariance of the mass of a groupoid.** Let `F` send the objects of the groupoid `C` to
objects of the groupoid `D`, in such a way that the morphisms `P ⟶ Q` correspond to the
morphisms `F P ⟶ F Q`, and that every object of `D` receives a morphism from some `F P`.  If
`Z` and `W` are the functions `1 / #Aut` on the isomorphism classes of `C` and of `D`, then the
sum of `Z` is the sum of `W`. -/
theorem finsum_isoClass_eq_of_homEquiv [IsGroupoid C] [IsGroupoid D] {K : Type*}
    [DivisionRing K] (F : C → D) (hF : ∀ P Q : C, Nonempty ((P ⟶ Q) ≃ (F P ⟶ F Q)))
    (hsurj : ∀ R : D, ∃ P : C, Nonempty (F P ⟶ R))
    (Z : Quotient (isIsomorphicSetoid C) → K) (W : Quotient (isIsomorphicSetoid D) → K)
    (hZ : ∀ P : C, Z (Quotient.mk _ P) = 1 / (Nat.card (Aut P) : K))
    (hW : ∀ R : D, W (Quotient.mk _ R) = 1 / (Nat.card (Aut R) : K)) :
    ∑ᶠ c, Z c = ∑ᶠ d, W d := by
  refine finsum_isoClass_eq_of_homEquiv' F hF hsurj Z W fun P => ?_
  obtain ⟨e⟩ := hF P P
  rw [hZ, hW, card_aut_eq_card_end, card_aut_eq_card_end, Nat.card_congr e]

/-- **Sums over the isomorphism classes of a product of groupoids.** Let `S` send pairs of
objects of the groupoids `C` and `D` to objects of the groupoid `E`, in such a way that the
morphisms `S P Q ⟶ S P' Q'` correspond to the pairs of morphisms `P ⟶ P'` and `Q ⟶ Q'`, and that
every object of `E` receives a morphism from some `S P Q`.  If the function `ZE` on the
isomorphism classes of `E` takes at the class of `S P Q` the product of the values of `ZC` at
the class of `P` and of `ZD` at the class of `Q`, then the sum of `ZE` is the product of the
sums of `ZC` and of `ZD`. -/
theorem finsum_isoClass_eq_mul_of_homEquiv' [IsGroupoid C] [IsGroupoid D] [IsGroupoid E]
    {K : Type*} [NonUnitalNonAssocSemiring K] [NoZeroDivisors K] (S : C → D → E)
    (hS : ∀ (P P' : C) (Q Q' : D), Nonempty ((S P Q ⟶ S P' Q') ≃ (P ⟶ P') × (Q ⟶ Q')))
    (hsurj : ∀ R : E, ∃ (P : C) (Q : D), Nonempty (S P Q ⟶ R))
    (ZC : Quotient (isIsomorphicSetoid C) → K) (ZD : Quotient (isIsomorphicSetoid D) → K)
    (ZE : Quotient (isIsomorphicSetoid E) → K)
    (h : ∀ (P : C) (Q : D),
      ZE (Quotient.mk _ (S P Q)) = ZC (Quotient.mk _ P) * ZD (Quotient.mk _ Q)) :
    ∑ᶠ e, ZE e = (∑ᶠ c, ZC c) * ∑ᶠ d, ZD d := by
  have hwd : ∀ (P : C) (Q : D) (P' : C) (Q' : D), IsIsomorphic P P' → IsIsomorphic Q Q' →
      IsIsomorphic (S P Q) (S P' Q') := fun P Q P' Q' h h' => by
    obtain ⟨e⟩ := hS P P' Q Q'
    obtain ⟨f⟩ := isIsomorphic_iff_nonempty_hom.mp h
    obtain ⟨g⟩ := isIsomorphic_iff_nonempty_hom.mp h'
    exact isIsomorphic_iff_nonempty_hom.mpr ⟨e.symm (f, g)⟩
  let R : Quotient (isIsomorphicSetoid C) × Quotient (isIsomorphicSetoid D) →
      Quotient (isIsomorphicSetoid E) := fun p =>
    Quotient.map₂ S (fun P P' h Q Q' h' => hwd P Q P' Q' h h') p.1 p.2
  have hR : Bijective R := by
    constructor
    · rintro ⟨c, d⟩ ⟨c', d'⟩ h
      induction c using Quotient.inductionOn with | h P =>
      induction d using Quotient.inductionOn with | h Q =>
      induction c' using Quotient.inductionOn with | h P' =>
      induction d' using Quotient.inductionOn with | h Q' =>
      obtain ⟨e⟩ := hS P P' Q Q'
      have h1 : IsIsomorphic (S P Q) (S P' Q') := Quotient.exact h
      obtain ⟨f⟩ := isIsomorphic_iff_nonempty_hom.mp h1
      exact Prod.ext (Quotient.sound (isIsomorphic_iff_nonempty_hom.mpr ⟨(e f).1⟩))
        (Quotient.sound (isIsomorphic_iff_nonempty_hom.mpr ⟨(e f).2⟩))
    · intro d
      induction d using Quotient.inductionOn with | h T =>
      obtain ⟨P, Q, hPQ⟩ := hsurj T
      exact ⟨(Quotient.mk _ P, Quotient.mk _ Q),
        Quotient.sound (isIsomorphic_iff_nonempty_hom.mpr hPQ)⟩
  rw [← finsum_prod_mul_eq_finsum_mul_finsum]
  symm
  refine finsum_eq_of_bijective R hR ?_
  rintro ⟨c, d⟩
  induction c using Quotient.inductionOn with | h P =>
  induction d using Quotient.inductionOn with | h Q =>
  exact (h P Q).symm

/-- **The mass of a product of groupoids.** Let `S` send pairs of objects of the groupoids `C`
and `D` to objects of the groupoid `E`, in such a way that the morphisms `S P Q ⟶ S P' Q'`
correspond to the pairs of morphisms `P ⟶ P'` and `Q ⟶ Q'`, and that every object of `E`
receives a morphism from some `S P Q`.  Then the sum of `1 / #Aut` over the isomorphism classes
of `E` is the product of the corresponding sums for `C` and `D`. -/
theorem finsum_isoClass_eq_mul_of_homEquiv [IsGroupoid C] [IsGroupoid D] [IsGroupoid E]
    {K : Type*} [Field K] (S : C → D → E)
    (hS : ∀ (P P' : C) (Q Q' : D), Nonempty ((S P Q ⟶ S P' Q') ≃ (P ⟶ P') × (Q ⟶ Q')))
    (hsurj : ∀ R : E, ∃ (P : C) (Q : D), Nonempty (S P Q ⟶ R))
    (ZC : Quotient (isIsomorphicSetoid C) → K) (ZD : Quotient (isIsomorphicSetoid D) → K)
    (ZE : Quotient (isIsomorphicSetoid E) → K)
    (hZC : ∀ P : C, ZC (Quotient.mk _ P) = 1 / (Nat.card (Aut P) : K))
    (hZD : ∀ Q : D, ZD (Quotient.mk _ Q) = 1 / (Nat.card (Aut Q) : K))
    (hZE : ∀ R : E, ZE (Quotient.mk _ R) = 1 / (Nat.card (Aut R) : K)) :
    ∑ᶠ e, ZE e = (∑ᶠ c, ZC c) * ∑ᶠ d, ZD d := by
  refine finsum_isoClass_eq_mul_of_homEquiv' S hS hsurj ZC ZD ZE fun P Q => ?_
  obtain ⟨e⟩ := hS P P Q Q
  rw [hZC, hZD, hZE, card_aut_eq_card_end, card_aut_eq_card_end, card_aut_eq_card_end,
    Nat.card_congr e, Nat.card_prod, Nat.cast_mul, one_div_mul_one_div]

end CategoryTheory

namespace IsQuotientCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {G : Type*}
  [Group G] [MulAction G E]

/-- The group of a quotient covering map acts on the preimage of every subset of the base. -/
@[implicit_reducible] def mulActionPreimage (hp : IsQuotientCoveringMap p G) (s : Set X) :
    MulAction G (p ⁻¹' s) :=
  SubMulAction.mulAction ⟨p ⁻¹' s, fun g e h => by rwa [Set.mem_preimage, hp.map_smul]⟩

/-- The restriction of a quotient covering map to the preimage of a subset of the base is a
quotient covering map, with the same group. -/
theorem restrictPreimage (hp : IsQuotientCoveringMap p G) (s : Set X) :
    letI := hp.mulActionPreimage s
    IsQuotientCoveringMap (s.restrictPreimage p) G := by
  let := hp.mulActionPreimage s
  have := hp.toContinuousConstSMul
  refine (isQuotientCoveringMap_iff_isCoveringMap_and _ _).mpr
    ⟨hp.isCoveringMap.restrictPreimage s, ?_, ⟨fun g => ?_⟩, ⟨fun g g' e h => ?_⟩, ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨e, rfl⟩ := hp.surjective x
    exact ⟨⟨e, hx⟩, rfl⟩
  · exact ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _
  · exact hp.isCancelSMul.right_cancel' g g' (e : E) (congrArg Subtype.val h)
  · intro e₁ e₂
    constructor
    · intro h
      obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp (congrArg Subtype.val h)
      exact ⟨g, Subtype.ext hg⟩
    · rintro ⟨g, rfl⟩
      exact Subtype.ext (hp.map_smul g)

/-- The disjoint union of two quotient covering maps with the same group is a quotient covering
map. -/
theorem sumMap {E' X' : Type*} [TopologicalSpace E'] [TopologicalSpace X'] {p' : E' → X'}
    [MulAction G E'] (hp : IsQuotientCoveringMap p G) (hp' : IsQuotientCoveringMap p' G) :
    IsQuotientCoveringMap (Sum.map p p') G := by
  have := hp.toContinuousConstSMul
  have := hp'.toContinuousConstSMul
  refine
    { toIsQuotientMap :=
        (hp.isCoveringMap.isOpenMap.sumMap hp'.isCoveringMap.isOpenMap).isQuotientMap
          (hp.isCoveringMap.continuous.sumMap hp'.isCoveringMap.continuous)
          (Sum.map_surjective.mpr ⟨hp.surjective, hp'.surjective⟩)
      continuous_const_smul := fun g =>
        (continuous_const_smul g).sumMap (continuous_const_smul g)
      apply_eq_iff_mem_orbit := ?_
      disjoint := ?_ }
  · rintro (a | a) (b | b)
    · rw [Sum.map_inl, Sum.map_inl, Sum.inl.injEq, hp.apply_eq_iff_mem_orbit]
      exact ⟨fun ⟨g, hg⟩ => ⟨g, congrArg Sum.inl hg⟩,
        fun ⟨g, hg⟩ => ⟨g, Sum.inl_injective hg⟩⟩
    · exact ⟨fun h => by simp at h, fun ⟨g, hg⟩ => by simp at hg⟩
    · exact ⟨fun h => by simp at h, fun ⟨g, hg⟩ => by simp at hg⟩
    · rw [Sum.map_inr, Sum.map_inr, Sum.inr.injEq, hp'.apply_eq_iff_mem_orbit]
      exact ⟨fun ⟨g, hg⟩ => ⟨g, congrArg Sum.inr hg⟩,
        fun ⟨g, hg⟩ => ⟨g, Sum.inr_injective hg⟩⟩
  · rintro (a | a)
    · obtain ⟨U, hU, hgU⟩ := hp.disjoint a
      refine ⟨Sum.inl '' U, isOpenMap_inl.image_mem_nhds hU, fun g => ?_⟩
      rintro ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, c, hc, h⟩
      exact hgU g ⟨c, ⟨b, hb, Sum.inl_injective h.symm⟩, hc⟩
    · obtain ⟨U, hU, hgU⟩ := hp'.disjoint a
      refine ⟨Sum.inr '' U, isOpenMap_inr.image_mem_nhds hU, fun g => ?_⟩
      rintro ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, c, hc, h⟩
      exact hgU g ⟨c, ⟨b, hb, Sum.inr_injective h.symm⟩, hc⟩

end IsQuotientCoveringMap

namespace FiniteGauge

open CategoryTheory

variable {Γ : Type v} [Group Γ]

namespace PrincipalBundleB

/-- The principal bundles over a space form a groupoid: every morphism is invertible. -/
instance isGroupoid {X : Type u} [TopologicalSpace X] : IsGroupoid (PrincipalBundleB Γ X) :=
  ⟨isIso_hom⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

section Homeomorph

/-- The bundle over `Y` obtained from a bundle over `X` and a homeomorphism from `X` to `Y`: the
same total space and action, projecting to `Y` through the homeomorphism. -/
def mapHomeomorph (φ : X ≃ₜ Y) (P : PrincipalBundleB Γ X) : PrincipalBundleB Γ Y where
  TotalSpace := P.TotalSpace
  proj := φ ∘ P.proj
  isQuotientCoveringMap := P.isQuotientCoveringMap.homeomorph_comp φ

/-- Transport along a homeomorphism of the base does not change the morphisms. -/
def mapHomeomorphHomEquiv (φ : X ≃ₜ Y) (P Q : PrincipalBundleB Γ X) :
    (P ⟶ Q) ≃ (P.mapHomeomorph φ ⟶ Q.mapHomeomorph φ) where
  toFun f := ⟨f.toFun, f.continuous_toFun, f.map_smul', fun p => congrArg φ (f.proj_toFun p)⟩
  invFun g := ⟨g.toFun, g.continuous_toFun, g.map_smul', fun p => φ.injective (g.proj_toFun p)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every bundle over `Y` comes, up to isomorphism, from a bundle over the homeomorphic space
`X`. -/
theorem exists_hom_mapHomeomorph (φ : X ≃ₜ Y) (R : PrincipalBundleB Γ Y) :
    ∃ P : PrincipalBundleB Γ X, Nonempty (P.mapHomeomorph φ ⟶ R) :=
  ⟨R.mapHomeomorph φ.symm,
    ⟨⟨id, continuous_id, fun _ _ => rfl, fun p => (φ.apply_symm_apply (R.proj p)).symm⟩⟩⟩

/-- **Sums over the classes of bundles over homeomorphic spaces.** Let `φ` be a homeomorphism
from `X` to `Y`.  If the functions `Z` and `W` on the isomorphism classes of principal
`Γ`-bundles over `X` and over `Y` take the same value at the class of `P` and at the class of
the transport of `P` along `φ`, then the sum of `Z` is the sum of `W`. -/
theorem finsum_isoClass_eq_of_homeomorph' {K : Type*} [AddCommMonoid K] (φ : X ≃ₜ Y)
    (Z : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)) → K)
    (W : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y)) → K)
    (h : ∀ P : PrincipalBundleB Γ X,
      Z (Quotient.mk _ P) = W (Quotient.mk _ (P.mapHomeomorph φ))) :
    ∑ᶠ c, Z c = ∑ᶠ d, W d :=
  finsum_isoClass_eq_of_homEquiv' (mapHomeomorph φ) (fun P Q => ⟨mapHomeomorphHomEquiv φ P Q⟩)
    (exists_hom_mapHomeomorph φ) Z W h

/-- **Invariance under homeomorphisms.** If `X` and `Y` are homeomorphic, the sum of
`1 / #Aut P` over the isomorphism classes of principal `Γ`-bundles is the same for `X` and for
`Y`. -/
theorem finsum_isoClass_eq_of_homeomorph {K : Type*} [DivisionRing K] (φ : X ≃ₜ Y)
    (Z : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)) → K)
    (W : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y)) → K)
    (hZ : ∀ P : PrincipalBundleB Γ X, Z (Quotient.mk _ P) = 1 / (Nat.card (Aut P) : K))
    (hW : ∀ R : PrincipalBundleB Γ Y, W (Quotient.mk _ R) = 1 / (Nat.card (Aut R) : K)) :
    ∑ᶠ c, Z c = ∑ᶠ d, W d :=
  finsum_isoClass_eq_of_homEquiv (mapHomeomorph φ) (fun P Q => ⟨mapHomeomorphHomEquiv φ P Q⟩)
    (exists_hom_mapHomeomorph φ) Z W hZ hW

end Homeomorph

section Sum

/-- The disjoint union of a bundle over `X` and a bundle over `Y`, a bundle over the disjoint
union of `X` and `Y`. -/
def sum (P : PrincipalBundleB Γ X) (Q : PrincipalBundleB Γ Y) : PrincipalBundleB Γ (X ⊕ Y) where
  TotalSpace := P.TotalSpace ⊕ Q.TotalSpace
  proj := Sum.map P.proj Q.proj
  isQuotientCoveringMap := P.isQuotientCoveringMap.sumMap Q.isQuotientCoveringMap

/-- The restriction of a bundle over `Y` along an embedding of `X` into `Y`: the part of the
total space that lies over the image of `X`. -/
noncomputable def restrict (R : PrincipalBundleB Γ Y) {ι : X → Y} (hι : IsEmbedding ι) :
    PrincipalBundleB Γ X :=
  letI := R.isQuotientCoveringMap.mulActionPreimage (Set.range ι)
  { TotalSpace := R.proj ⁻¹' Set.range ι
    proj := hι.toHomeomorph.symm ∘ (Set.range ι).restrictPreimage R.proj
    isQuotientCoveringMap :=
      (R.isQuotientCoveringMap.restrictPreimage (Set.range ι)).homeomorph_comp
        hι.toHomeomorph.symm }

/-- The projection of a restricted bundle, followed by the embedding, is the projection of the
bundle. -/
theorem apply_restrict_proj (R : PrincipalBundleB Γ Y) {ι : X → Y} (hι : IsEmbedding ι)
    (e : R.proj ⁻¹' Set.range ι) : ι ((R.restrict hι).proj e) = R.proj e :=
  congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply ⟨R.proj e, e.2⟩)

variable {P P' : PrincipalBundleB Γ X} {Q Q' : PrincipalBundleB Γ Y}

/-- A pair of morphisms gives a morphism of the disjoint unions. -/
def sumHom (f : P ⟶ P') (g : Q ⟶ Q') : P.sum Q ⟶ P'.sum Q' where
  toFun := Sum.map f.toFun g.toFun
  continuous_toFun := f.continuous_toFun.sumMap g.continuous_toFun
  map_smul' := by
    rintro a (e | e)
    exacts [congrArg Sum.inl (f.map_smul' a e), congrArg Sum.inr (g.map_smul' a e)]
  proj_toFun := by
    rintro (e | e)
    exacts [congrArg Sum.inl (f.proj_toFun e), congrArg Sum.inr (g.proj_toFun e)]

/-- Every morphism between disjoint unions of bundles comes from exactly one pair of
morphisms. -/
theorem sumHom_bijective :
    Bijective fun p : (P ⟶ P') × (Q ⟶ Q') => sumHom p.1 p.2 := by
  constructor
  · rintro ⟨f, g⟩ ⟨f', g'⟩ h
    have h1 : Sum.map f.toFun g.toFun = Sum.map f'.toFun g'.toFun := congrArg Hom.toFun h
    refine Prod.ext (Hom.ext (funext fun e => ?_)) (Hom.ext (funext fun e => ?_))
    · exact Sum.inl_injective (congrFun h1 (Sum.inl e))
    · exact Sum.inr_injective (congrFun h1 (Sum.inr e))
  · intro h
    have hl : ∀ e : P.TotalSpace, ∃ b : P'.TotalSpace, h.toFun (Sum.inl e) = Sum.inl b := by
      intro e
      have h1 := h.proj_toFun (Sum.inl e)
      rcases hb : h.toFun (Sum.inl e) with b | b
      · exact ⟨b, rfl⟩
      · rw [hb] at h1
        exact absurd h1 (by simp [sum])
    have hr : ∀ e : Q.TotalSpace, ∃ b : Q'.TotalSpace, h.toFun (Sum.inr e) = Sum.inr b := by
      intro e
      have h1 := h.proj_toFun (Sum.inr e)
      rcases hb : h.toFun (Sum.inr e) with b | b
      · rw [hb] at h1
        exact absurd h1 (by simp [sum])
      · exact ⟨b, rfl⟩
    choose f hf using hl
    choose g hg using hr
    have hfc : Continuous f :=
      IsEmbedding.inl.isInducing.continuous_iff.mpr
        ((h.continuous_toFun.comp continuous_inl).congr hf)
    have hgc : Continuous g :=
      IsEmbedding.inr.isInducing.continuous_iff.mpr
        ((h.continuous_toFun.comp continuous_inr).congr hg)
    refine ⟨(⟨f, hfc, fun a e => ?_, fun e => ?_⟩, ⟨g, hgc, fun a e => ?_, fun e => ?_⟩),
      ?_⟩
    · have h1 : h.toFun (Sum.inl (a • e)) = a • h.toFun (Sum.inl e) :=
        h.map_smul' a (Sum.inl e)
      rw [hf, hf] at h1
      exact Sum.inl_injective h1
    · have h1 := h.proj_toFun (Sum.inl e)
      rw [hf] at h1
      exact Sum.inl_injective h1
    · have h1 : h.toFun (Sum.inr (a • e)) = a • h.toFun (Sum.inr e) :=
        h.map_smul' a (Sum.inr e)
      rw [hg, hg] at h1
      exact Sum.inr_injective h1
    · have h1 := h.proj_toFun (Sum.inr e)
      rw [hg] at h1
      exact Sum.inr_injective h1
    · refine Hom.ext (funext ?_)
      rintro (e | e)
      exacts [(hf e).symm, (hg e).symm]

/-- Every bundle over a disjoint union is, up to isomorphism, the disjoint union of its
restrictions to the two parts. -/
theorem exists_hom_sum (R : PrincipalBundleB Γ (X ⊕ Y)) :
    ∃ (P : PrincipalBundleB Γ X) (Q : PrincipalBundleB Γ Y), Nonempty (P.sum Q ⟶ R) := by
  refine ⟨R.restrict IsEmbedding.inl, R.restrict IsEmbedding.inr,
    ⟨⟨Sum.elim Subtype.val Subtype.val, continuous_subtype_val.sumElim continuous_subtype_val,
      ?_, ?_⟩⟩⟩
  · rintro a (e | e) <;> rfl
  · rintro (e | e)
    exacts [(R.apply_restrict_proj IsEmbedding.inl e).symm,
      (R.apply_restrict_proj IsEmbedding.inr e).symm]

/-- **Sums over the classes of bundles over a disjoint union.** If the function `Z` on the
isomorphism classes of principal `Γ`-bundles over the disjoint union of `X` and `Y` takes at
the class of the disjoint union of `P` and `Q` the product of the values of `ZX` at the class
of `P` and of `ZY` at the class of `Q`, then the sum of `Z` is the product of the sums of `ZX`
and of `ZY`. -/
theorem finsum_isoClass_sum_eq_mul' {K : Type*} [NonUnitalNonAssocSemiring K]
    [NoZeroDivisors K]
    (ZX : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)) → K)
    (ZY : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y)) → K)
    (Z : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ (X ⊕ Y))) → K)
    (h : ∀ (P : PrincipalBundleB Γ X) (Q : PrincipalBundleB Γ Y),
      Z (Quotient.mk _ (P.sum Q)) = ZX (Quotient.mk _ P) * ZY (Quotient.mk _ Q)) :
    ∑ᶠ e, Z e = (∑ᶠ c, ZX c) * ∑ᶠ d, ZY d :=
  finsum_isoClass_eq_mul_of_homEquiv' sum
    (fun _ _ _ _ => ⟨(Equiv.ofBijective _ sumHom_bijective).symm⟩) exists_hom_sum ZX ZY Z h

/-- **Multiplicativity.** The sum of `1 / #Aut P` over the isomorphism classes of principal
`Γ`-bundles over a disjoint union of two spaces is the product of the sums for the two
spaces. -/
theorem finsum_isoClass_sum_eq_mul {K : Type*} [Field K]
    (ZX : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)) → K)
    (ZY : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y)) → K)
    (Z : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ (X ⊕ Y))) → K)
    (hZX : ∀ P : PrincipalBundleB Γ X, ZX (Quotient.mk _ P) = 1 / (Nat.card (Aut P) : K))
    (hZY : ∀ Q : PrincipalBundleB Γ Y, ZY (Quotient.mk _ Q) = 1 / (Nat.card (Aut Q) : K))
    (hZ : ∀ R : PrincipalBundleB Γ (X ⊕ Y), Z (Quotient.mk _ R) = 1 / (Nat.card (Aut R) : K)) :
    ∑ᶠ e, Z e = (∑ᶠ c, ZX c) * ∑ᶠ d, ZY d :=
  finsum_isoClass_eq_mul_of_homEquiv sum
    (fun _ _ _ _ => ⟨(Equiv.ofBijective _ sumHom_bijective).symm⟩) exists_hom_sum ZX ZY Z hZX
    hZY hZ

end Sum

section Components

variable {X : Type u} [TopologicalSpace X]

/-- Every space carries a principal bundle: the product with the group. -/
instance nonempty : Nonempty (PrincipalBundleB Γ X) :=
  ⟨@PrincipalBundleB.mk Γ _ X _ (X × Γ) (@instTopologicalSpaceProd X Γ _ ⊥)
    (IsQuotientCoveringMap.prodRightMulAction X Γ) Prod.fst
    (IsQuotientCoveringMap.fst_prodRightMulAction X Γ)⟩

/-- Two morphisms of principal bundles that agree at a point `p` agree at every point which
lies over the connected component of the image of `p`. -/
theorem hom_apply_eq_of_mem_connectedComponent {P Q : PrincipalBundleB Γ X} (f g : P ⟶ Q)
    {p : P.TotalSpace} (h : f.toFun p = g.toFun p) {q : P.TotalSpace}
    (hq : P.proj q ∈ connectedComponent (P.proj p)) : f.toFun q = g.toFun q := by
  have hcov := Q.isQuotientCoveringMap.isCoveringMap
  have he : Q.proj ∘ f.toFun = Q.proj ∘ g.toFun :=
    funext fun a => (f.proj_toFun a).trans (g.proj_toFun a).symm
  set S : Set P.TotalSpace := {a | f.toFun a = g.toFun a}
  have hSo : IsOpen S :=
    hcov.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus f.continuous_toFun
      g.continuous_toFun he
  have hSc : IsClosed S :=
    hcov.isSeparatedMap.isClosed_eqLocus f.continuous_toFun g.continuous_toFun he
  have hSinv : ∀ (a : Γᵐᵒᵖ) (e : P.TotalSpace), e ∈ S ↔ a • e ∈ S := by
    intro a e
    change f.toFun e = g.toFun e ↔ f.toFun (a • e) = g.toFun (a • e)
    rw [f.map_smul', g.map_smul']
    exact ⟨fun h => by rw [h], fun h => smul_left_cancel a h⟩
  have hsat : ∀ e e' : P.TotalSpace, P.proj e = P.proj e' → (e ∈ S ↔ e' ∈ S) := by
    intro e e' hee
    obtain ⟨a, rfl⟩ := P.isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp hee
    exact (hSinv a e').symm
  have hopen := P.isQuotientCoveringMap.isCoveringMap.isOpenMap
  have hT : IsClopen (P.proj '' S) := by
    refine ⟨?_, hopen _ hSo⟩
    have : (P.proj '' S)ᶜ = P.proj '' Sᶜ := by
      ext x
      constructor
      · intro hx
        obtain ⟨e, rfl⟩ := P.isQuotientCoveringMap.surjective x
        exact ⟨e, fun he => hx ⟨e, he, rfl⟩, rfl⟩
      · rintro ⟨e, he, rfl⟩ ⟨e', he', hee⟩
        exact he ((hsat e' e hee).mp he')
    rw [← isOpen_compl_iff, this]
    exact hopen _ hSc.isOpen_compl
  obtain ⟨e, he, hee⟩ := hT.connectedComponent_subset ⟨p, h, rfl⟩ hq
  exact (hsat e q hee).mp he

/-- For a finite group and a space with finitely many connected components, there are finitely
many morphisms between two principal bundles. -/
theorem finite_hom [Finite Γ] [Finite (ConnectedComponents X)] (P Q : PrincipalBundleB Γ X) :
    Finite (P ⟶ Q) := by
  have hex : ∀ c : ConnectedComponents X, ∃ p : P.TotalSpace,
      ConnectedComponents.mk (P.proj p) = c := fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨p, rfl⟩ := P.isQuotientCoveringMap.surjective x
    exact ⟨p, rfl⟩
  choose e he using hex
  have hfib : ∀ x : X, Finite (Q.proj ⁻¹' {x}) := fun x => by
    obtain ⟨q, hq⟩ := Q.isQuotientCoveringMap.surjective x
    exact Finite.of_equiv Γ
      (MulOpposite.opEquiv.trans (Q.isQuotientCoveringMap.fiberEquivGroup ⟨q, hq⟩).symm)
  let Φ : (P ⟶ Q) → ∀ c : ConnectedComponents X, Q.proj ⁻¹' {P.proj (e c)} :=
    fun f c => ⟨f.toFun (e c), f.proj_toFun (e c)⟩
  refine Finite.of_injective Φ fun f g hfg => Hom.ext (funext fun q => ?_)
  have h1 : f.toFun (e (ConnectedComponents.mk (P.proj q))) =
      g.toFun (e (ConnectedComponents.mk (P.proj q))) :=
    congrArg Subtype.val (congrFun hfg (ConnectedComponents.mk (P.proj q)))
  refine hom_apply_eq_of_mem_connectedComponent f g h1 ?_
  rw [← connectedComponents_preimage_singleton (x := P.proj (e _)), he]
  rfl

/-- For a finite group and a space with finitely many connected components, a principal bundle
has finitely many automorphisms. -/
theorem finite_aut [Finite Γ] [Finite (ConnectedComponents X)] (P : PrincipalBundleB Γ X) :
    Finite (Aut P) :=
  have := finite_hom P P
  Finite.of_injective (fun α : Aut P => α.hom) fun _ _ h => Iso.ext h

/-- Morphisms of bundles can be glued: if the base is covered by pairwise disjoint open pieces,
and over each piece there is a morphism between the restrictions of two bundles, then there is
a morphism between the bundles. -/
theorem nonempty_hom_of_forall_restrict {ι : Type*} {Y : ι → Type u}
    [∀ i, TopologicalSpace (Y i)] {j : ∀ i, Y i → X} (hj : ∀ i, IsOpenEmbedding (j i))
    (hcov : ∀ x : X, ∃ i, x ∈ Set.range (j i))
    (hdisj : ∀ i i' x, x ∈ Set.range (j i) → x ∈ Set.range (j i') → i = i')
    (P Q : PrincipalBundleB Γ X)
    (h : ∀ i, Nonempty (P.restrict (hj i).isEmbedding ⟶ Q.restrict (hj i).isEmbedding)) :
    Nonempty (P ⟶ Q) := by
  have φ := fun i => (h i).some
  choose idx hidx using fun p : P.TotalSpace => hcov (P.proj p)
  let F : P.TotalSpace → Q.TotalSpace := fun p =>
    ((φ (idx p)).toFun ⟨p, hidx p⟩ : Q.proj ⁻¹' Set.range (j (idx p))).1
  have hF : ∀ (i : ι) (p : P.TotalSpace) (hp : P.proj p ∈ Set.range (j i)),
      F p = ((φ i).toFun ⟨p, hp⟩ : Q.proj ⁻¹' Set.range (j i)).1 := by
    intro i p hp
    obtain rfl : idx p = i := hdisj _ _ _ (hidx p) hp
    rfl
  refine ⟨⟨F, ?_, ?_, ?_⟩⟩
  · rw [continuous_iff_continuousAt]
    intro p
    have hopen : IsOpen (P.proj ⁻¹' Set.range (j (idx p))) :=
      (hj _).isOpen_range.preimage P.isQuotientCoveringMap.isCoveringMap.continuous
    have hcont : ContinuousOn F (P.proj ⁻¹' Set.range (j (idx p))) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : (P.proj ⁻¹' Set.range (j (idx p))).domRestrict F =
          fun q => ((φ (idx p)).toFun q : Q.proj ⁻¹' Set.range (j (idx p))).1 := by
        funext q
        exact hF _ q.1 q.2
      rw [this]
      exact continuous_subtype_val.comp (φ (idx p)).continuous_toFun
    exact hcont.continuousAt (hopen.mem_nhds (hidx p))
  · intro a p
    have hp : P.proj (a • p) ∈ Set.range (j (idx p)) := by
      rw [P.isQuotientCoveringMap.map_smul]
      exact hidx p
    rw [hF _ _ hp, hF _ _ (hidx p)]
    exact congrArg Subtype.val ((φ (idx p)).map_smul' a ⟨p, hidx p⟩)
  · intro p
    rw [hF _ _ (hidx p)]
    have h1 := (φ (idx p)).proj_toFun ⟨p, hidx p⟩
    have h2 := Q.apply_restrict_proj (hj (idx p)).isEmbedding ((φ (idx p)).toFun ⟨p, hidx p⟩)
    have h3 := P.apply_restrict_proj (hj (idx p)).isEmbedding ⟨p, hidx p⟩
    rw [← h2, h1, h3]

/-- Over a compact connected manifold, and for a finite group, there are finitely many
isomorphism classes of principal bundles. -/
theorem finite_isoClass_of_connectedSpace (Γ : Type v) [Group Γ] [Finite Γ] (n : ℕ)
    (X : Type u) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] :
    Finite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X))) := by
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have hX : SemilocallySimplyConnected X :=
    ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin n)) X
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have : Finite (FundamentalGroup X x →* Γ) :=
    ChartedSpace.finite_monoidHom_fundamentalGroup (EuclideanSpace ℝ (Fin n)) X x Γ
  let _ := MonoidHom.conjMulAction (FundamentalGroup X x) Γ
  have : Finite (MulAction.orbitRel.Quotient Γ (FundamentalGroup X x →* Γ)) := Quotient.finite _
  exact Finite.of_equiv _ (isoClassEquivConjClass hX x).symm

/-- A compact manifold has finitely many connected components. -/
theorem _root_.ChartedSpace.finite_connectedComponents (H : Type*) [TopologicalSpace H]
    [LocallyConnectedSpace H] (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [CompactSpace M] : Finite (ConnectedComponents M) := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  have : DiscreteTopology (ConnectedComponents M) :=
    ConnectedComponents.discreteTopology_iff.mpr fun x => isOpen_connectedComponent
  exact finite_of_compact_of_discrete

/-- Over a compact manifold, and for a finite group, there are finitely many isomorphism
classes of principal bundles: a bundle is determined, up to isomorphism, by its restrictions to
the finitely many connected components. -/
theorem finite_isoClass_of_compactSpace (Γ : Type v) [Group Γ] [Finite Γ] (n : ℕ) (X : Type u)
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] :
    Finite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X))) := by
  have : LocallyConnectedSpace X :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) X
  have : DiscreteTopology (ConnectedComponents X) :=
    ConnectedComponents.discreteTopology_iff.mpr fun x => isOpen_connectedComponent
  have : Finite (ConnectedComponents X) :=
    ChartedSpace.finite_connectedComponents (EuclideanSpace ℝ (Fin n)) X
  let U : ConnectedComponents X → TopologicalSpace.Opens X := fun c =>
    ⟨ConnectedComponents.mk ⁻¹' {c},
      (isOpen_discrete {c}).preimage ConnectedComponents.continuous_coe⟩
  have hj : ∀ c, IsOpenEmbedding (Subtype.val : U c → X) := fun c =>
    (U c).2.isOpenEmbedding_subtypeVal
  have hcomp : ∀ c, CompactSpace (U c) := fun c =>
    isCompact_iff_compactSpace.mp
      ((isClosed_discrete {c}).preimage ConnectedComponents.continuous_coe).isCompact
  have hconn : ∀ c, ConnectedSpace (U c) := fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    have h : ((U (ConnectedComponents.mk x) : TopologicalSpace.Opens X) : Set X) =
        connectedComponent x := connectedComponents_preimage_singleton
    exact isConnected_iff_connectedSpace.mp (h ▸ isConnected_connectedComponent)
  have hfin : ∀ c, Finite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ (U c)))) :=
    fun c => finite_isoClass_of_connectedSpace Γ n (U c)
  let Φ : PrincipalBundleB Γ X →
      ∀ c, Quotient (isIsomorphicSetoid (PrincipalBundleB Γ (U c))) :=
    fun P c => Quotient.mk _ (P.restrict (hj c).isEmbedding)
  have hΦ : ∀ P Q : PrincipalBundleB Γ X, Φ P = Φ Q → IsIsomorphic P Q := by
    intro P Q h
    refine isIsomorphic_iff_nonempty_hom.mpr
      (nonempty_hom_of_forall_restrict hj ?_ ?_ P Q fun c => ?_)
    · intro x
      exact ⟨ConnectedComponents.mk x, ⟨⟨x, rfl⟩, rfl⟩⟩
    · rintro c c' x ⟨⟨y, hy⟩, rfl⟩ ⟨⟨y', hy'⟩, hyy⟩
      obtain rfl : y' = y := hyy
      exact hy.symm.trans hy'
    · exact isIsomorphic_iff_nonempty_hom.mp (Quotient.exact (congrFun h c))
  refine Finite.of_injective (fun q : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ X)) =>
    Φ q.out) fun a b hab => ?_
  have h := Quotient.sound (s := isIsomorphicSetoid (PrincipalBundleB Γ X)) (hΦ _ _ hab)
  rwa [Quotient.out_eq, Quotient.out_eq] at h

end Components

section Circle

/-- The isomorphism classes of principal `Γ`-bundles over the circle correspond to the
conjugacy classes of `Γ`: there are as many of the ones as of the others. -/
theorem card_isoClass_circle (Γ : Type v) [Group Γ] :
    Nat.card (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Circle))) =
      Nat.card (ConjClasses Γ) := by
  have : LocallyPathConnectedSpace Circle :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  have hX : SemilocallySimplyConnected Circle :=
    ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 1)) Circle
  let _ := MonoidHom.conjMulAction (FundamentalGroup Circle 1) Γ
  let e : (FundamentalGroup Circle 1 →* Γ) ≃ Γ :=
    (Circle.fundamentalGroupEquiv 1).monoidHomCongrLeftEquiv.trans (zpowersHom Γ).symm
  have he : ∀ (g : Γ) (β : FundamentalGroup Circle 1 →* Γ),
      e (g • β) = g * e β * g⁻¹ :=
    fun g β => MonoidHom.conjMulAction_smul_apply g β _
  refine (Nat.card_congr (isoClassEquivConjClass hX (1 : Circle))).trans
    (Nat.card_congr (Quotient.congr e fun β β' => ?_))
  change β ∈ MulAction.orbit Γ β' ↔ IsConj (e β) (e β')
  rw [isConj_comm, isConj_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, (he g β').symm⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, e.injective ((he g β').trans hg)⟩

end Circle

section Cylinder

/-- The contraction of the cylinder over `X` onto its bottom, read on the source `E` of a
continuous map `p` to the cylinder: at time `s` a point that `p` sends to `(x, t)` is sent to
`(x, (1 - s) t)`. -/
def cylinderContraction {E : Type*} [TopologicalSpace E] (p : C(E, X × unitInterval)) :
    C(unitInterval × E, X × unitInterval) where
  toFun a := ((p a.2).1, unitInterval.symm a.1 * (p a.2).2)
  continuous_toFun := by fun_prop

/-- **A bundle over a cylinder retracts onto its bottom.** For a principal bundle `Q` over
`X × [0, 1]` there is a continuous map from the total space of `Q` to the part of it over
`X × {0}` which commutes with the group, covers the projection `(x, t) ↦ x` and is the identity
over the bottom. -/
theorem exists_map_restrict_bottom (Q : PrincipalBundleB Γ (X × unitInterval)) :
    ∃ F : Q.TotalSpace → (Q.restrict (isEmbedding_prodMkLeft (0 : unitInterval))).TotalSpace,
      Continuous F ∧ (∀ (g : Γᵐᵒᵖ) (e : Q.TotalSpace), F (g • e) = g • F e) ∧
      (∀ e, (Q.restrict (isEmbedding_prodMkLeft (0 : unitInterval))).proj (F e) =
        (Q.proj e).1) ∧
      ∀ e, (Q.proj e).2 = 0 →
        (F e : Q.proj ⁻¹' Set.range fun x : X => (x, (0 : unitInterval))).1 = e := by
  have cov := Q.isQuotientCoveringMap.isCoveringMap
  have hsmul := Q.isQuotientCoveringMap.toContinuousConstSMul
  let p : C(Q.TotalSpace, X × unitInterval) := ⟨Q.proj, cov.continuous⟩
  let H := cylinderContraction p
  have H_0 : ∀ e, H (0, e) = Q.proj (ContinuousMap.id Q.TotalSpace e) := fun e =>
    Prod.ext rfl (by simp [H, cylinderContraction, p])
  let L := cov.liftHomotopy H (ContinuousMap.id _) H_0
  have hL : ∀ s e, Q.proj (L (s, e)) = ((Q.proj e).1, unitInterval.symm s * (Q.proj e).2) :=
    fun s e => congr_fun (cov.liftHomotopy_lifts H (ContinuousMap.id _) H_0) (s, e)
  have hL0 : ∀ e, L (0, e) = e := cov.liftHomotopy_zero H (ContinuousMap.id _) H_0
  have hLc : ∀ e, Continuous fun s : unitInterval => L (s, e) := fun e =>
    L.continuous.comp (continuous_id.prodMk continuous_const)
  have hL1 : ∀ e, Q.proj (L (1, e)) = ((Q.proj e).1, 0) := fun e =>
    (hL 1 e).trans (Prod.ext rfl (by simp))
  have hmem : ∀ e, L (1, e) ∈ Q.proj ⁻¹' Set.range fun x : X => (x, (0 : unitInterval)) :=
    fun e => ⟨(Q.proj e).1, (hL1 e).symm⟩
  refine ⟨fun e => ⟨L (1, e), hmem e⟩,
    (L.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _,
    fun g e => Subtype.ext ?_, fun e => ?_, fun e he => ?_⟩
  · have h := cov.eq_of_comp_eq (hLc (g • e)) ((continuous_const_smul g).comp (hLc e))
      (funext fun s => ?_) 0 ?_
    · exact congr_fun h 1
    · simp only [comp_apply]
      rw [hL, Q.isQuotientCoveringMap.map_smul, Q.isQuotientCoveringMap.map_smul, hL]
    · simp only [comp_apply]
      rw [hL0, hL0]
  · have h := apply_restrict_proj Q (isEmbedding_prodMkLeft (0 : unitInterval))
      ⟨L (1, e), hmem e⟩
    exact congrArg Prod.fst (h.trans (hL1 e))
  · have h := cov.eq_of_comp_eq (hLc e) (continuous_const (y := e)) (funext fun s => ?_) 0
      (hL0 e)
    · exact congr_fun h 1
    · simp only [comp_apply]
      rw [hL, he, mul_zero]
      exact Prod.ext rfl he.symm

/-- **Bundles over a cylinder are pulled back from the base.** For a principal bundle `Q` over
`X × [0, 1]` there are a principal bundle `P` over `X` and a continuous map from the total space
of `Q` to the total space of `P` which commutes with the group and covers the projection
`(x, t) ↦ x`, so that `Q` is the pull-back of `P` along this projection. -/
theorem exists_map_fst (Q : PrincipalBundleB Γ (X × unitInterval)) :
    ∃ (P : PrincipalBundleB Γ X) (F : Q.TotalSpace → P.TotalSpace), Continuous F ∧
      (∀ (g : Γᵐᵒᵖ) (e : Q.TotalSpace), F (g • e) = g • F e) ∧
      ∀ e, P.proj (F e) = (Q.proj e).1 := by
  obtain ⟨F, hF, hFΓ, hFp, -⟩ := Q.exists_map_restrict_bottom
  exact ⟨_, F, hF, hFΓ, hFp⟩

/-- **The slices of a bundle over a cylinder are isomorphic.** For a principal bundle `Q` over
`X × [0, 1]` and every height `t`, the part of `Q` over `X × {t}` admits a morphism, hence an
isomorphism, to the part of `Q` over `X × {0}`. -/
theorem nonempty_hom_restrict_slice (Q : PrincipalBundleB Γ (X × unitInterval))
    (t : unitInterval) :
    Nonempty (Q.restrict (isEmbedding_prodMkLeft t) ⟶
      Q.restrict (isEmbedding_prodMkLeft (0 : unitInterval))) := by
  obtain ⟨F, hF, hFΓ, hFp, -⟩ := Q.exists_map_restrict_bottom
  refine ⟨⟨fun e : Q.proj ⁻¹' Set.range fun x : X => (x, t) => F e.1,
    hF.comp continuous_subtype_val, fun g e => hFΓ g e.1, fun e => ?_⟩⟩
  rw [hFp]
  exact (congrArg Prod.fst (apply_restrict_proj Q (isEmbedding_prodMkLeft t) e)).symm

end Cylinder

end PrincipalBundleB

end FiniteGauge
