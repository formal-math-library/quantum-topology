/-
A dominant map of varieties with one point in the general fibre is birational.
-/
import Canon.AlgebraicGeometry.Morphisms.Birational
import Canon.Lemmas.ClassicalLanglands.Convolution.Birational.Degree
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-!
# Birationality from the general fibre

Let `f : X → Y` be a dominant morphism of integral schemes locally of finite type over an
algebraically closed field of characteristic zero, injective on the closed points over a non-empty
open set.  On affine opens `W ⊆ X` and `U ⊆ Y` the rings of functions agree after inverting some
`c`.  Every closed point over `D(c)` then lies in `W`, so by the Jacobson property the preimage of
`D(c)` is affine and maps isomorphically to it.

## Main results

* `AlgebraicGeometry.isBirational_of_injOn_closedPoints`: the criterion.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}

/-- A closed point of an affine open is a point of its ring of functions. -/
theorem exists_algHom_primeIdealOf [JacobsonSpace X] {W : X.Opens} (hW : IsAffineOpen W)
    [Algebra k Γ(X, W)] [Algebra.FiniteType k Γ(X, W)] {x : X} (hx : x ∈ W)
    (hcl : x ∈ closedPoints X) :
    ∃ h : Γ(X, W) →ₐ[k] k, RingHom.ker h = (hW.primeIdealOf ⟨x, hx⟩).asIdeal :=
  have := hW.primeIdealOf_isMaximal_of_isClosed ⟨x, hx⟩ hcl
  OpenOrbit.exists_ker_eq _

omit [IsAlgClosed k] in
/-- A point of the ring of functions of an affine open gives a closed point of the scheme. -/
theorem exists_mem_closedPoints_primeIdealOf [JacobsonSpace X] {W : X.Opens} (hW : IsAffineOpen W)
    [Algebra k Γ(X, W)] (h : Γ(X, W) →ₐ[k] k) :
    ∃ x, ∃ hx : x ∈ W, x ∈ closedPoints X ∧
      (hW.primeIdealOf ⟨x, hx⟩).asIdeal = RingHom.ker h := by
  let p : PrimeSpectrum Γ(X, W) := ⟨RingHom.ker h, (OpenOrbit.ker_isMaximal h).isPrime⟩
  have hx : hW.fromSpec p ∈ W := by
    rw [← SetLike.mem_coe, ← hW.range_fromSpec]
    exact Set.mem_range_self p
  have hpr : hW.primeIdealOf ⟨hW.fromSpec p, hx⟩ = p :=
    hW.fromSpec.isOpenEmbedding.injective (hW.fromSpec_primeIdealOf _)
  have hp : p ∈ closedPoints (Spec Γ(X, W)) :=
    mem_closedPoints_iff.2 ((PrimeSpectrum.isClosed_singleton_iff_isMaximal p).2
      (OpenOrbit.ker_isMaximal h))
  refine ⟨_, hx, ?_, congrArg PrimeSpectrum.asIdeal hpr⟩
  exact hW.fromSpec.isOpenEmbedding.preimage_closedPoints.ge hp

set_option backward.isDefEq.respectTransparency false in
/-- A dominant morphism of integral schemes locally of finite type over an algebraically closed
field of characteristic zero is birational, if it is injective on the closed points over some
non-empty open set. -/
theorem isBirational_of_injOn_closedPoints [CharZero k] {Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] (f : X ⟶ Y) (sY : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType sY]
    [LocallyOfFiniteType (f ≫ sY)] [IsDominant f] {V : Y.Opens} (hV : (V : Set Y).Nonempty)
    (hinj : Set.InjOn f (closedPoints X ∩ f ⁻¹' V)) : f.IsBirational := by
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f sY
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace sY
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (f ≫ sY)
  -- affine opens
  obtain ⟨y₀, hy₀⟩ := hV
  obtain ⟨U, hU, hyU, hUV⟩ := exists_isAffineOpen_mem_and_subset hy₀
  obtain ⟨_, hxU, x₀, rfl⟩ := f.denseRange.inter_open_nonempty _ U.2 ⟨y₀, hyU⟩
  obtain ⟨W, hW, hxW, hWU⟩ := exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ U) hxU
  replace hWU : W ≤ f ⁻¹ᵁ U := hWU
  have : Nonempty U := ⟨⟨y₀, hyU⟩⟩
  have : Nonempty W := ⟨⟨x₀, hxW⟩⟩
  let eB : k →+* Γ(Y, U) := (sY.appLE ⊤ U le_top).hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  let eA : k →+* Γ(X, W) := ((f.appLE U W hWU).hom).comp eB
  let _ : Algebra k Γ(Y, U) := eB.toAlgebra
  let _ : Algebra k Γ(X, W) := eA.toAlgebra
  have hbij : Function.Bijective (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom :=
    ConcreteCategory.bijective_of_isIso _
  have : Algebra.FiniteType k Γ(Y, U) :=
    RingHom.FiniteType.comp (sY.finiteType_appLE (isAffineOpen_top _) hU le_top)
      (RingHom.FiniteType.of_surjective _ hbij.2)
  have : Algebra.FiniteType k Γ(X, W) :=
    RingHom.FiniteType.comp (f.finiteType_appLE hU hW hWU)
      (RingHom.FiniteType.comp (sY.finiteType_appLE (isAffineOpen_top _) hU le_top)
        (RingHom.FiniteType.of_surjective _ hbij.2))
  let φ : Γ(Y, U) →ₐ[k] Γ(X, W) := { (f.appLE U W hWU).hom with commutes' := fun _ ↦ rfl }
  have hφc : (φ : Γ(Y, U) →+* Γ(X, W)) = (f.appLE U W hWU).hom := rfl
  have hpre : ∀ b, X.basicOpen (φ b) = W ⊓ f ⁻¹ᵁ Y.basicOpen b := fun b ↦
    Scheme.basicOpen_appLE f W U hWU b
  have hφ : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun b hb ↦ ?_
    by_contra hb0
    have hne : ((f ⁻¹ᵁ Y.basicOpen b : X.Opens) : Set X).Nonempty := by
      obtain ⟨y, hy⟩ : ((Y.basicOpen b : Y.Opens) : Set Y).Nonempty :=
        (Opens.ne_bot_iff_nonempty _).1 (mt (basicOpen_eq_bot_iff b).1 hb0)
      obtain ⟨_, hz, x, rfl⟩ := f.denseRange.inter_open_nonempty _ (Y.basicOpen b).2 ⟨y, hy⟩
      exact ⟨x, hz⟩
    obtain ⟨x, hx⟩ := nonempty_preirreducible_inter W.2 (f ⁻¹ᵁ Y.basicOpen b).2 ⟨x₀, hxW⟩ hne
    have h : x ∈ X.basicOpen (φ b) := (hpre b).symm ▸ (show x ∈ W ⊓ _ from hx)
    rw [hb, Scheme.basicOpen_zero] at h
    exact h
  have huniq : ∀ h h' : Γ(X, W) →ₐ[k] k, h.comp φ = h'.comp φ → h (φ 1) ≠ 0 → h = h' := by
    intro h h' heq _
    obtain ⟨x, hx, hxc, hxk⟩ := exists_mem_closedPoints_primeIdealOf hW h
    obtain ⟨x', hx', hxc', hxk'⟩ := exists_mem_closedPoints_primeIdealOf hW h'
    have hff : f x = f x' := by
      refine (hU.fromSpec_primeIdealOf ⟨f x, hWU hx⟩).symm.trans
        (Eq.trans (congrArg _ ?_) (hU.fromSpec_primeIdealOf ⟨f x', hWU hx'⟩))
      rw [← IsAffineOpen.comap_primeIdealOf_appLE U hU W hW hWU hx,
        ← IsAffineOpen.comap_primeIdealOf_appLE U hU W hW hWU hx']
      refine PrimeSpectrum.ext ?_
      rw [PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal, hxk, hxk']
      ext b
      exact ⟨fun hb ↦ (AlgHom.congr_fun heq b).symm.trans hb,
        fun hb ↦ (AlgHom.congr_fun heq b).trans hb⟩
    obtain rfl := hinj ⟨hxc, hUV (hWU hx)⟩ ⟨hxc', hUV (hWU hx')⟩ hff
    exact OpenOrbit.eq_of_ker_le (hxk.symm.trans hxk').le
  obtain ⟨c, -, hc0, hloc⟩ := OpenOrbit.exists_bijective_awayMap φ hφ one_ne_zero huniq
  have hlocB := hU.isLocalization_basicOpen c
  have hlocA := hW.isLocalization_basicOpen ((f.appLE U W hWU).hom c)
  have : IsLocalization.Away ((φ : Γ(Y, U) →+* Γ(X, W)) c)
      Γ(X, X.basicOpen ((f.appLE U W hWU).hom c)) := hlocA
  have hbij' := hloc Γ(Y, Y.basicOpen c) Γ(X, X.basicOpen ((f.appLE U W hWU).hom c))
  -- every closed point over `D(c)` lies in `W`
  have hsub : f ⁻¹ᵁ Y.basicOpen c ≤ W := by
    by_contra hnot
    obtain ⟨x, hxD, hxW⟩ := SetLike.not_le_iff_exists.1 hnot
    obtain ⟨x', ⟨hx'D, hx'W⟩, hx'c⟩ := nonempty_inter_closedPoints
      (Z := ((f ⁻¹ᵁ Y.basicOpen c : X.Opens) : Set X) ∩ (W : Set X)ᶜ) ⟨x, hxD, hxW⟩
      ((f ⁻¹ᵁ Y.basicOpen c).2.isLocallyClosed.inter W.2.isClosed_compl.isLocallyClosed)
    have hyU' : f x' ∈ U := Y.basicOpen_le c hx'D
    have hyc : f x' ∈ closedPoints Y := f.closePoints_subset_preimage_closedPoints hx'c
    obtain ⟨g, hg⟩ := exists_algHom_primeIdealOf (k := k) hU hyU' hyc
    have hgc : g c ≠ 0 := by
      intro h
      have h2 : c ∈ (hU.primeIdealOf ⟨f x', hyU'⟩).asIdeal := hg ▸ h
      have h3 : hU.primeIdealOf ⟨f x', hyU'⟩ ∈ hU.fromSpec ⁻¹ᵁ Y.basicOpen c := by
        show hU.fromSpec _ ∈ Y.basicOpen c
        rw [hU.fromSpec_primeIdealOf]
        exact hx'D
      rw [hU.fromSpec_preimage_basicOpen] at h3
      exact h3 h2
    -- extend the point along the localizations
    let g' : Γ(Y, Y.basicOpen c) →+* k :=
      IsLocalization.Away.lift c (g := g.toRingHom) (Ne.isUnit hgc)
    let e := RingEquiv.ofBijective _ hbij'
    let h : Γ(X, W) →+* k := g'.comp (e.symm.toRingHom.comp (algebraMap _ _))
    have hcomp : ∀ b, h (φ b) = g b := fun b ↦ by
      have he : IsLocalization.Away.map Γ(Y, Y.basicOpen c)
          Γ(X, X.basicOpen ((f.appLE U W hWU).hom c)) (φ : Γ(Y, U) →+* Γ(X, W)) c
          (algebraMap Γ(Y, U) Γ(Y, Y.basicOpen c) b) = algebraMap _ _ (φ b) :=
        IsLocalization.map_eq _ b
      replace he : e (algebraMap _ _ b) = _ := he
      change g' (e.symm (algebraMap _ _ (φ b))) = _
      rw [← he, RingEquiv.symm_apply_apply]
      exact IsLocalization.Away.lift_eq c _ b
    let h' : Γ(X, W) →ₐ[k] k :=
      { h with commutes' := fun r ↦ (hcomp (algebraMap k Γ(Y, U) r)).trans (g.commutes r) }
    obtain ⟨x'', hx'', hx''c, hx''k⟩ := exists_mem_closedPoints_primeIdealOf hW h'
    have hff : f x'' = f x' := by
      refine (hU.fromSpec_primeIdealOf ⟨f x'', hWU hx''⟩).symm.trans
        (Eq.trans (congrArg _ ?_) (hU.fromSpec_primeIdealOf ⟨f x', hyU'⟩))
      rw [← IsAffineOpen.comap_primeIdealOf_appLE U hU W hW hWU hx'']
      refine PrimeSpectrum.ext ?_
      rw [PrimeSpectrum.comap_asIdeal, hx''k, ← hg]
      ext b
      exact ⟨fun hb ↦ (hcomp b).symm.trans hb, fun hb ↦ (hcomp b).trans hb⟩
    obtain rfl := hinj ⟨hx''c, hUV (hWU hx'')⟩ ⟨hx'c, hUV hyU'⟩ hff
    exact hx'W hx''
  have heq : f ⁻¹ᵁ Y.basicOpen c = X.basicOpen ((f.appLE U W hWU).hom c) :=
    ((inf_eq_right.2 hsub).symm).trans (hpre c).symm
  -- the restriction is an isomorphism
  have : IsAffine (Y.basicOpen c) := hU.basicOpen c
  have hiso : IsIso (f ∣_ Y.basicOpen c) := by
    have hpreAff : IsAffineOpen (f ⁻¹ᵁ Y.basicOpen c) := heq ▸ hW.basicOpen _
    have hiff : IsIso (f ∣_ Y.basicOpen c) ↔ IsIso (f.app (Y.basicOpen c)) := by
      refine (HasAffineProperty.iff_of_isAffine (P := .isomorphisms _)).trans
        ((and_iff_right hpreAff).trans ?_)
      rw [Scheme.Hom.app_eq_appLE]
      simp only [morphismRestrict_app', TopologicalSpace.Opens.map_top]
      congr! <;> simp [Scheme.Opens.toScheme_presheaf_obj]
    rw [hiff]
    rw [Scheme.Hom.app_eq_appLE]
    have key : ∀ (T : X.Opens) (e : T ≤ f ⁻¹ᵁ Y.basicOpen c),
        T = X.basicOpen ((f.appLE U W hWU).hom c) → IsIso (f.appLE (Y.basicOpen c) T e) := by
      rintro T e rfl
      rw [hU.appLE_eq_away_map f hW hWU c, ConcreteCategory.isIso_iff_bijective]
      exact hbij'
    exact key _ _ heq
  have hdense : ∀ {Z : Scheme.{u}} [IsIntegral Z] (O : Z.Opens),
      (O : Set Z).Nonempty → Dense (O : Set Z) := fun O hO ↦ O.2.dense hO
  have hne : ((Y.basicOpen c : Y.Opens) : Set Y).Nonempty :=
    (Opens.ne_bot_iff_nonempty _).1 (mt (basicOpen_eq_bot_iff c).1 hc0)
  refine ⟨Y.basicOpen c, hdense _ hne, hdense _ ?_, hiso⟩
  obtain ⟨y, hy⟩ := hne
  obtain ⟨_, hz, x, rfl⟩ := f.denseRange.inter_open_nonempty _ (Y.basicOpen c).2 ⟨y, hy⟩
  exact ⟨x, hz⟩

end AlgebraicGeometry
