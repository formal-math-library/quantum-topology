import Canon.Lemmas.DerivedGeometry.EtaleLift.ToAnimatedPiZero
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.LocalHomology
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.PointRing
import Canon.Lemmas.InfinityCat.PrLDuality.NerveTrivialFibration
import Mathlib.RingTheory.RingHom.Etale

/-!
# Localisations as coCartesian edges of dg algebras

For `π` the map from dg algebras to `π₀` of their animated algebras, every element of `π₀` of a
dg algebra is inverted by an edge that is coCartesian for `π` and whose map on `π₀` is the
localisation at the element.

## Main results

* `DerivedGeometry.exists_dgLocalisation_edge`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace InfinityCat

/-- An edge coCartesian for a map to the nerve of a category is coCartesian for every map
naturally isomorphic to it. -/
theorem isCoCartesianEdge_comp_of_natural {D : Type (u + 1)} [Category.{u} D]
    {X Y : SSet.{u + 1}} [Quasicategory X] {p : X ⟶ nerve D} (T : X ⟶ Y) (q : Y ⟶ nerve D)
    (θ : ∀ x, nerveEquiv (p.app _ x) ≅ nerveEquiv (q.app _ (T.app _ x)))
    (hθ : ∀ {x y : X _⦋0⦌} (e : SSet.Edge x y), nerve.homEquiv (e.map p) ≫ (θ y).hom =
      (θ x).hom ≫ nerve.homEquiv (e.map (T ≫ q)))
    {e : X _⦋1⦌} (he : IsCoCartesianEdge p e) : IsCoCartesianEdge (T ≫ q) e :=
  IsEquivalence.isCoCartesianEdge_app.{u + 1, u} (T := 𝟙 X) (isEquivalence_of_isIso (𝟙 X))
    (p := T ≫ q) θ (fun e => hθ e) he

end InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Edges coCartesian for `H₀` are coCartesian for `π₀` of the animated algebras. -/
theorem isCoCartesianEdge_toAnimated_piZero {e : (DGAlgebra k) _⦋1⦌}
    (he : InfinityCat.IsCoCartesianEdge (dgAlgebraPiZero k) e) :
    InfinityCat.IsCoCartesianEdge (toAnimated k ≫ animatedAlgebras.piZero k) e :=
  have := quasicategory_dgAlgebra k
  InfinityCat.isCoCartesianEdge_comp_of_natural (toAnimated k) (animatedAlgebras.piZero k)
    toAnimatedPiZeroIso
    (fun e => naturalOnEdges_toAnimatedPiZeroIso e)
    he

/-- A localisation of semifree algebras with its edge coCartesian for `H₀`. -/
theorem exists_localisation_square (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (a : R.1.zeroHomology) :
    ∃ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      InfinityCat.IsCoCartesianEdge (dgAlgebraPiZero k) (algebraEdge φ).edge ∧
      letI := (CommDGAlgCat.zeroHomologyMap φ).toRingHom.toAlgebra
      IsLocalization.Away a S.1.zeroHomology := by
  let c := CommDGAlgCat.zeroClassEquiv R.1
  let L := Localization.Away (c a)
  have hL : (algebraMap R.1.homologyZero L).Etale :=
    RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway (c a))
  obtain ⟨n, f, E, F, e, he, -, P, t, ht⟩ := CommDGAlgCat.exists_standard_model _ hL
  let S : {R : CommDGAlgCat.{u} k // IsSemifree R} := ⟨E, P.isSemifree R.2⟩
  refine ⟨S, F, SquareExtension.isCoCartesianEdge (R := R) (E := S) P ht, ?_⟩
  let := (CommDGAlgCat.zeroHomologyMap F).toRingHom.toAlgebra
  let := ((algebraMap R.1.homologyZero L).comp c.toRingHom).toAlgebra
  have : IsLocalization.Away a L := by
    have h := IsLocalization.isLocalization_of_base_ringEquiv (M := Submonoid.powers (c a)) L
      c.symm
    rw [Submonoid.map_powers] at h
    convert! h using 2
    exact (c.symm_apply_apply a).symm
  let e' : L ≃ₐ[R.1.zeroHomology] E.zeroHomology :=
    AlgEquiv.ofRingEquiv (f := e.trans (CommDGAlgCat.zeroClassEquiv E).symm) fun r =>
      ((CommDGAlgCat.zeroClassEquiv E).symm_apply_eq).2 ((he (c r)).trans
        (CommDGAlgCat.zeroClassEquiv_zeroHomologyMap F r).symm)
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers a) e'

omit [Algebra ℚ k] in
/-- An edge whose map of rings is, up to identifications of the rings, a localisation at an
element: it is an epimorphism through which exactly the maps inverting the element factor. -/
theorem edgeMap_of_away {X Y : SSet.{u + 1}} (T : X ⟶ Y) (q : Y ⟶ nerve (CommAlgCat.{u} k))
    {x y : X _⦋0⦌} (e : SSet.Edge x y) {A B : Type u} [CommRing A] [CommRing B] [Algebra k A]
    [Algebra k B] (φ : A →ₐ[k] B) (θ : A ≃ₐ[k] pointRing q (𝟙 Y) (T.app _ x))
    (θ' : B ≃ₐ[k] pointRing q (𝟙 Y) (T.app _ y))
    (hψ : ∀ r, (edgeMap q (e.map T)).hom (θ r) = θ' (φ r))
    (f : pointRing (T ≫ q) (𝟙 X) x)
    (hloc : letI := φ.toRingHom.toAlgebra; IsLocalization.Away (θ.symm f) B) :
    Epi (edgeMap (T ≫ q) e) ∧ IsUnit ((edgeMap (T ≫ q) e).hom f) ∧
      ∀ (C : CommAlgCat.{u} k) (g : pointRing (T ≫ q) (𝟙 X) x ⟶ C), IsUnit (g.hom f) →
        ∃ h, edgeMap (T ≫ q) e ≫ h = g := by
  change Epi (edgeMap q (e.map T)) ∧ IsUnit ((edgeMap q (e.map T)).hom f) ∧
    ∀ (C : CommAlgCat.{u} k) (g : pointRing q (𝟙 Y) (T.app _ x) ⟶ C), IsUnit (g.hom f) →
      ∃ h, edgeMap q (e.map T) ≫ h = g
  change pointRing q (𝟙 Y) (T.app _ x) at f
  generalize edgeMap q (e.map T) = ψ at hψ ⊢
  let := φ.toRingHom.toAlgebra
  refine ⟨⟨fun {C} g h w => ?_⟩, ?_, fun C g hg => ?_⟩
  · have key : g.hom.toRingHom.comp θ'.toAlgHom.toRingHom =
        h.hom.toRingHom.comp θ'.toAlgHom.toRingHom :=
      IsLocalization.ringHom_ext (Submonoid.powers (θ.symm f)) (RingHom.ext fun r => by
        have := congrArg (fun m => m.hom (θ r)) w
        simp only [CommAlgCat.hom_comp, AlgHom.comp_apply] at this
        rw [hψ] at this
        exact this)
    refine CommAlgCat.hom_ext (AlgHom.ext fun z => ?_)
    obtain ⟨z, rfl⟩ := θ'.surjective z
    exact RingHom.congr_fun key z
  · have h := IsLocalization.Away.algebraMap_isUnit (S := B) (θ.symm f)
    have e₁ : ψ.hom f = θ' (φ (θ.symm f)) :=
      (congrArg ψ.hom (θ.apply_symm_apply f).symm).trans (hψ _)
    exact (congrArg IsUnit e₁).mpr (h.map θ')
  · let g₀ : A →+* C := g.hom.toRingHom.comp θ.toAlgHom.toRingHom
    have hu : IsUnit (g₀ (θ.symm f)) := by
      change IsUnit (g.hom (θ (θ.symm f)))
      rwa [θ.apply_symm_apply]
    let h₀ : B →+* C := IsLocalization.Away.lift (θ.symm f) hu
    have hh : ∀ r, h₀ (φ r) = g.hom (θ r) := fun r => IsLocalization.Away.lift_eq (θ.symm f) hu r
    let h₁ : B →ₐ[k] C :=
      { h₀ with
        commutes' := fun c => by
          have := hh (algebraMap k _ c)
          simp only [AlgHom.commutes, AlgEquiv.commutes] at this
          exact this }
    refine ⟨CommAlgCat.ofHom (h₁.comp θ'.symm.toAlgHom),
      CommAlgCat.hom_ext (AlgHom.ext fun z => ?_)⟩
    obtain ⟨r, rfl⟩ := θ.surjective z
    change h₀ (θ'.symm (ψ.hom (θ r))) = g.hom (θ r)
    rw [hψ, θ'.symm_apply_apply, hh]

/-- **Localisation edges.** An element of `π₀` of a dg algebra is inverted by an edge coCartesian
for `π₀` whose map of rings is a localisation: it is an epimorphism through which exactly the
maps inverting the element factor. -/
theorem exists_dgLocalisation_edge (s : (DGAlgebra k) _⦋0⦌)
    (f : pointRing (toAnimated k ≫ animatedAlgebras.piZero k) (𝟙 (DGAlgebra k)) s) :
    ∃ (t : (DGAlgebra k) _⦋0⦌) (e : SSet.Edge s t),
      InfinityCat.IsCoCartesianEdge (toAnimated k ≫ animatedAlgebras.piZero k) e.edge ∧
      Epi (edgeMap (toAnimated k ≫ animatedAlgebras.piZero k) e) ∧
      IsUnit ((edgeMap (toAnimated k ≫ animatedAlgebras.piZero k) e).hom f) ∧
      ∀ (A : CommAlgCat.{u} k) (g : pointRing (toAnimated k ≫ animatedAlgebras.piZero k)
          (𝟙 (DGAlgebra k)) s ⟶ A), IsUnit (g.hom f) →
        ∃ h, edgeMap (toAnimated k ≫ animatedAlgebras.piZero k) e ≫ h = g := by
  obtain ⟨R, rfl⟩ : ∃ R, s = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  obtain ⟨S, φ, hco, hloc⟩ := exists_localisation_square R ((zeroHomologyPointRing R).symm f)
  exact ⟨_, algebraEdge φ, isCoCartesianEdge_toAnimated_piZero hco,
    edgeMap_of_away (toAnimated k) (animatedAlgebras.piZero k) (algebraEdge φ)
      (CommDGAlgCat.zeroHomologyMap φ) (zeroHomologyPointRing R) (zeroHomologyPointRing S)
      (edgeMap_zeroHomologyPointRing φ) f hloc⟩

end DerivedGeometry

end
