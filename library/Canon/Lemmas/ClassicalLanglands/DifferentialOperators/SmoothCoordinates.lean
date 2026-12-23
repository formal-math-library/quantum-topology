import Canon.ClassicalLanglands.DModule.Dimension
import Canon.Lemmas.ClassicalLanglands.DifferentialOperators.AffineOpen
import Canon.Lemmas.ClassicalLanglands.DifferentialOperators.Coordinates
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# Coordinates on a smooth scheme over a field

A smooth scheme over a field has affine neighbourhoods with coordinates, and the dimension of such
a neighbourhood is the only dimension of a point of it.
-/

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

lemma spec_opens_eq_top {U : (Spec (CommRingCat.of k)).Opens} {p : Spec (CommRingCat.of k)}
    (hp : p ∈ U) : U = ⊤ :=
  top_le_iff.1 fun q _ => by rwa [Subsingleton.elim q p]

/-- Standard smoothness from the whole of `Spec k` is standard smoothness of the sections as an
algebra over `k`. -/
lemma isStandardSmoothOfRelativeDimension_sections {n : ℕ} {V : X.left.Opens}
    {U : (Spec (CommRingCat.of k)).Opens} (hU : U = ⊤) {e : V ≤ X.hom ⁻¹ᵁ U}
    (h : (X.hom.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n) :
    Algebra.IsStandardSmoothOfRelativeDimension n k Γ(X.left, V) := by
  subst hU
  have := h.comp (RingHom.IsStandardSmoothOfRelativeDimension.equiv
    (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv)
  exact this

/-- Every point of a smooth scheme over a field has an affine neighbourhood whose functions are
standard smooth over the field. -/
lemma exists_standardSmooth_nhd [Smooth X.hom] (x : X.left) :
    ∃ (n : ℕ) (V : X.left.Opens), IsAffineOpen V ∧ x ∈ V ∧
      Algebra.IsStandardSmoothOfRelativeDimension n k Γ(X.left, V) := by
  obtain ⟨U, hU, V, hV, hx, e, h⟩ := (Smooth.iff_forall_exists_isStandardSmooth X.hom).1 ‹_› x
  obtain rfl : U = ⊤ := spec_opens_eq_top (e hx)
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := h.comp (g := (X.hom.appLE ⊤ V e).hom)
    (RingHom.IsStandardSmoothOfRelativeDimension.equiv
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv).isStandardSmooth
  exact ⟨P.dimension, V, hV, hx, ⟨ι, σ, inferInstance, inferInstance, P, rfl⟩⟩

lemma le_dimensionLocus {n : ℕ} {V : X.left.Opens} (hV : IsAffineOpen V)
    (h : Algebra.IsStandardSmoothOfRelativeDimension n k Γ(X.left, V)) :
    V ≤ dimensionLocus X n := by
  refine le_sSup (show SmoothOfRelativeDimension n (V.ι ≫ X.hom) from ⟨fun y => ?_⟩)
  have hVa : IsAffine (V : Scheme) := hV
  refine ⟨⊤, isAffineOpen_top _, ⊤, isAffineOpen_top _, trivial, le_top, ?_⟩
  have h0 : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      X.hom.appLE ⊤ V le_top).hom.IsStandardSmoothOfRelativeDimension n := h
  have e : (V.ι ≫ X.hom).appLE ⊤ ⊤ le_top = (Scheme.ΓSpecIso (CommRingCat.of k)).hom ≫
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appLE ⊤ V le_top) ≫ V.topIso.inv := by
    rw [← Scheme.Hom.appLE_comp_appLE V.ι X.hom ⊤ V ⊤ le_top (by simp), Scheme.Opens.ι_appLE,
      Category.assoc, Iso.hom_inv_id_assoc]
    rfl
  rw [e, CommRingCat.hom_comp, CommRingCat.hom_comp]
  convert ((RingHom.IsStandardSmoothOfRelativeDimension.equiv
    V.topIso.symm.commRingCatIsoToRingEquiv).comp h0).comp
      (RingHom.IsStandardSmoothOfRelativeDimension.equiv
        (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv) using 1
  all_goals first | omega | rfl

/-- Standard smoothness passes to basic opens. -/
lemma isStandardSmoothOfRelativeDimension_basicOpen {n : ℕ} {V : X.left.Opens} (hV : IsAffineOpen V)
    (h : Algebra.IsStandardSmoothOfRelativeDimension n k Γ(X.left, V)) (f : Γ(X.left, V)) :
    Algebra.IsStandardSmoothOfRelativeDimension n k Γ(X.left, X.left.basicOpen f) := by
  let : Algebra Γ(X.left, V) Γ(X.left, X.left.basicOpen f) :=
    (restrictSections X (X.left.basicOpen_le f)).toRingHom.toAlgebra
  have : IsScalarTower k Γ(X.left, V) Γ(X.left, X.left.basicOpen f) :=
    IsScalarTower.of_algebraMap_eq fun c => ((restrictSections X _).commutes c).symm
  have : IsLocalization.Away f Γ(X.left, X.left.basicOpen f) := hV.isLocalization_basicOpen f
  have := Algebra.IsStandardSmoothOfRelativeDimension.localization_away
    (S := Γ(X.left, X.left.basicOpen f)) f
  simpa using Algebra.IsStandardSmoothOfRelativeDimension.trans n 0 k Γ(X.left, V)
    Γ(X.left, X.left.basicOpen f)

/-- A standard smooth affine open meets only its own part of the scheme. -/
theorem eq_of_mem_dimensionLocus {n m : ℕ} {V : X.left.Opens} (hV : IsAffineOpen V)
    (h : Algebra.IsStandardSmoothOfRelativeDimension n k Γ(X.left, V)) {x : X.left} (hx : x ∈ V)
    (hxm : x ∈ dimensionLocus X m) : m = n := by
  obtain ⟨W, hW', hxW⟩ := Opens.mem_sSup.1 hxm
  change X.left.Opens at W
  have hW : SmoothOfRelativeDimension m (W.ι ≫ X.hom) := hW'
  obtain ⟨U, hU, V', hV', hxV', e, hm⟩ :=
    hW.exists_isStandardSmoothOfRelativeDimension ⟨x, hxW⟩
  have e' : W.ι ''ᵁ V' ≤ X.hom ⁻¹ᵁ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact e hy
  rw [← Scheme.Hom.appLE_comp_appLE W.ι X.hom U (W.ι ''ᵁ V') V' e'
    (W.ι.preimage_image_eq V').ge, Scheme.Opens.ι_appLE] at hm
  have hm' : Algebra.IsStandardSmoothOfRelativeDimension m k Γ(X.left, W.ι ''ᵁ V') :=
    isStandardSmoothOfRelativeDimension_sections (spec_opens_eq_top (e hxV'))
      (e := e') (by
      simpa only [show (homOfLE (le_refl (W.ι ''ᵁ V'))).op = 𝟙 (op (W.ι ''ᵁ V')) from Subsingleton.elim _ _,
        CategoryTheory.Functor.map_id, Category.comp_id] using! hm)
  obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter hV (hV'.image_of_isOpenImmersion W.ι)
    x ⟨hx, ⟨x, hxW⟩, hxV', rfl⟩
  have hn := isStandardSmoothOfRelativeDimension_basicOpen hV h f
  have hmg := isStandardSmoothOfRelativeDimension_basicOpen (hV'.image_of_isOpenImmersion W.ι) hm' g
  rw [← hfg] at hmg
  have : Nonempty (X.left.basicOpen f) := ⟨⟨x, hxf⟩⟩
  have h1 := hn.rank_kaehlerDifferential
  have h2 := hmg.rank_kaehlerDifferential
  exact_mod_cast h2.symm.trans h1

/-- A standard smooth algebra of relative dimension `n` has `n` coordinates. -/
theorem exists_isCoordinateSystem {n : ℕ} (A : Type*) [CommRing A] [Algebra k A] [Nontrivial A]
    [h : Algebra.IsStandardSmoothOfRelativeDimension n k A] :
    ∃ (x : Fin n → A) (d : Fin n → Derivation k A A), IsCoordinateSystem x d := by
  have hr := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := k) (S := A) n
  obtain ⟨ι, σ, _, _, P, hP⟩ := h
  let b := P.basisKaehler
  have := Fintype.ofFinite ((Set.range P.map)ᶜ : Set ι)
  have hc : Fintype.card ((Set.range P.map)ᶜ : Set ι) = n := by
    rw [rank_eq_card_basis b] at hr
    exact_mod_cast hr
  let e : Fin n ≃ ((Set.range P.map)ᶜ : Set ι) := (finCongr hc.symm).trans (Fintype.equivFin _).symm
  let b' := b.reindex e.symm
  have hb : ∀ i, b' i = KaehlerDifferential.D k A (P.val (e i)) := fun i => by
    simp [b', b, P.basisKaehler_apply]
  refine ⟨fun i => P.val (e i), fun i => (b'.coord i).compDer (KaehlerDifferential.D k A),
    ⟨fun i => ?_, fun i j hij => ?_, fun D hD => ?_⟩⟩
  · change b'.coord i (KaehlerDifferential.D k A _) = 1
    rw [← hb]; simp
  · change b'.coord i (KaehlerDifferential.D k A _) = 0
    rw [← hb]; simp [Ne.symm hij]
  · have h0 : D.liftKaehlerDifferential = 0 := b'.ext fun i => by
      rw [hb, D.liftKaehlerDifferential_comp_D]; exact hD i
    rw [← D.liftKaehlerDifferential_comp, h0]
    ext a
    rfl

end ClassicalLanglands
