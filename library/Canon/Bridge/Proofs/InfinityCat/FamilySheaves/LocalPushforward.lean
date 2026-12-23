import Canon.Bridge.Proofs.InfinityCat.FamilySheaves.SliceExchange
import Canon.Lemmas.InfinityCat.FamilySheaves.Affine

/-!
# Pushforward from the base change of a map to a slice

Let `z : L ⟶ K` be a map with compactly generated sheaves and dualisable compact objects on its
source whose pushforward preserves small colimits, and `u : U ⟶ K` an affine left fibration from
parameters with a strongly initial vertex, as a slice of `K`.  Pushforward from the base change
`W` to `L` preserves colimits and is conservative, so although `W` need not be perfect pullback
along `f : W ⟶ U` has a right adjoint, which preserves small colimits and is pointwise once the
maps between the slices are affine (Ben-Zvi, Francis and Nadler, proof of Proposition 3.10).

## Main results

* `InfinityCat.FamilySheaves.IsModuleFamily.exists_adjunction_affine`: affine maps.
* `InfinityCat.FamilySheaves.IsModuleFamily.exists_adjunction_localPushforward`: pushforward.
* `InfinityCat.FamilySheaves.IsModuleFamily.hasPointwisePushforward_local`: it is pointwise.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat.SymmetricMonoidalInfinityCategory
open scoped Cardinal

noncomputable section

namespace InfinityCat.FamilySheaves.IsModuleFamily

open Operators DerivedGeometry

variable {M S K L U W : SSet.{u + 1}} {p : M ⟶ S ⊗ NFin.{u + 1}} [Quasicategory S]
  (hp : IsModuleFamily p) {v : K ⟶ S}

include hp in
/-- Pullback along an affine left fibration has a right adjoint that preserves small colimits and
is conservative. -/
theorem exists_adjunction_affine (hv : leftFibrations v) {z : L ⟶ K} {w : L ⟶ S} (h : z ≫ v = w)
    (hz : leftFibrations z) (haff : IsAffineMorphism z) :
    ∃ G, ∃ _ : InfinityCat.Adjunction (pullbackFunctor hp.family z h) G,
      SSet.PreservesSmallColimits.{u} G.hom ∧ IsConservative G.hom := by
  subst h
  obtain ⟨G, adj, -⟩ := hp.exists_affinePushforward hv hz haff
  exact ⟨G, adj, (hp.hasPointwisePushforward_and_forall_adjoint hv hz haff).2 G adj⟩

include hp in
/-- Maps out of unit sheaves form small sets on parameters over ones where they do, when pullback
has a right adjoint. -/
theorem small_hom_unit_of_adjunction {w : L ⟶ S} {z : L ⟶ K} {h : z ≫ v = w}
    {G : underlyingQCat (sheaves hp.family w) ⟶ underlyingQCat (sheaves hp.family v)}
    (adj : InfinityCat.Adjunction (pullbackFunctor hp.family z h) G)
    (hsmall : ∀ e : (underlyingQCat (sheaves hp.family v)).obj _⦋0⦌,
      (sheaves hp.family v).IsUnitObject e → ∀ d, Small.{u} (hoObj e ⟶ hoObj d))
    {e' : (underlyingQCat (sheaves hp.family w)).obj _⦋0⦌}
    (he' : (sheaves hp.family w).IsUnitObject e')
    (d : (underlyingQCat (sheaves hp.family w)).obj _⦋0⦌) : Small.{u} (hoObj e' ⟶ hoObj d) := by
  obtain ⟨e, he⟩ := Operators.exists_unitObject (sheaves hp.family v)
  obtain ⟨i⟩ := Operators.nonempty_iso_app_of_isUnitObject
    (isSymmetricMonoidalFunctor_pullback hp.family z h) he he'
  exact @small_map _ (hoObj e ⟶ hoObj (G.hom.app _ d)) (hsmall e he _)
    ((Iso.homCongr i.symm (Iso.refl _)).trans
      (adj.homotopyCategoryAdjunction.homEquiv (hoObj e) (hoObj d)))

variable (hv : leftFibrations v) {z : L ⟶ K} {u : U ⟶ K} {a : W ⟶ L} {f : W ⟶ U}
  (hsq : IsPullback a f z u) (hz : leftFibrations z) (hu : leftFibrations u)
  (hua : IsAffineMorphism u) [Quasicategory U] {c : U _⦋0⦌} (hc : IsStronglyInitial c)
  (hL : IsCompactlyGenerated.{u} (underlyingSSet (sheaves hp.family (z ≫ v))))

include hp hv hsq hz hu hua in
omit [Quasicategory U] in
/-- The base change of the affine map to the source of `z` has an affine pushforward. -/
theorem exists_adjunction_baseChange :
    ∃ G, ∃ _ : InfinityCat.Adjunction (pullbackFunctor hp.family a (square_comp hsq.w v)) G,
      SSet.PreservesSmallColimits.{u} G.hom ∧ IsConservative G.hom := by
  have := hv.innerFibration
  have : Quasicategory K := quasicategory_of_innerFibration v
  have := hz.innerFibration
  have : Quasicategory L := quasicategory_of_innerFibration z
  exact hp.exists_adjunction_affine (SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _ hz hv) _
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) hsq.flip hu)
    (hua.of_isPullback hsq.flip hz)

include hp hv hsq hz hu hua hc hL in
/-- **Pushforward from the base change of a map to a slice.** -/
theorem exists_adjunction_localPushforward :
    ∃ G, Nonempty (InfinityCat.Adjunction
      (pullbackFunctor hp.family f (rfl : f ≫ u ≫ v = f ≫ u ≫ v)) G) := by
  obtain ⟨Ga, adja, -⟩ := hp.exists_adjunction_baseChange hv hsq hz hu hua
  obtain ⟨hU, hUd⟩ := hp.sheaves_perfect_of_isStronglyInitial (u ≫ v) hc
  obtain ⟨e, he⟩ := Operators.exists_unitObject (sheaves hp.family (f ≫ u ≫ v))
  have : Quasicategory (underlyingSSet (sheaves hp.family (z ≫ v))) := hL.1
  exact Operators.exists_adjunction_of_small_hom_unit _ (hp.isStableCategory_sheaves _)
    (hp.isStableCategory_sheaves _) hU hUd (hp.preservesSmallColimits_pullbackFunctor f rfl) he
    (hp.small_hom_unit_of_adjunction adja
      (fun e _ d => (hasSmallFillers_of_locallySmall hL.2.2.1).small_hom e d) he)

variable (hLd : ∀ x : (underlying (sheaves hp.family (z ≫ v)).proj : SSet.{u + 1}) _⦋0⦌,
    SSet.IsCardinalCompact.{u} ℵ₀ x → IsDualisable (sheaves hp.family (z ≫ v)).proj x)
  {G : underlyingQCat (sheaves hp.family (z ≫ v)) ⟶ underlyingQCat (sheaves hp.family v)}
  (adj : InfinityCat.Adjunction (pullbackFunctor hp.family z (rfl : z ≫ v = z ≫ v)) G)
  (hG : SSet.PreservesSmallColimits.{u} G.hom)

include hp hv hsq hz hu hua hL adj hG in
omit [Quasicategory U] hL in
/-- Pushforward from the base change to the slice preserves small colimits. -/
theorem preservesSmallColimits_localPushforward
    {Gf : underlyingQCat (sheaves hp.family (f ≫ u ≫ v)) ⟶
      underlyingQCat (sheaves hp.family (u ≫ v))}
    (adjf : InfinityCat.Adjunction
      (pullbackFunctor hp.family f (rfl : f ≫ u ≫ v = f ≫ u ≫ v)) Gf) :
    SSet.PreservesSmallColimits.{u} Gf.hom := by
  obtain ⟨Ga, adja, ha, -⟩ := hp.exists_adjunction_baseChange hv hsq hz hu hua
  obtain ⟨Gu, adju, hGu, hGuc⟩ :=
    hp.exists_adjunction_affine hv (rfl : u ≫ v = u ≫ v) hu hua
  exact hp.preservesSmallColimits_of_square hsq.w adj hG adju hGu hGuc adja ha adjf

include hp hv hsq hz hu hua hc hL hLd adj hG in
/-- **Pushforward from the base change to a slice is pointwise**, the maps from the slices of the
slice being affine. -/
theorem hasPointwisePushforward_local
    (hslice : ∀ y : U _⦋0⦌, ∃ (U' : SSet.{u + 1}) (r : U' ⟶ U) (x : U' _⦋0⦌),
      leftFibrations r ∧ IsAffineMorphism r ∧ r.app _ x = y ∧ IsStronglyInitial x) :
    HasPointwisePushforward p (u ≫ v) f := by
  have := hz.innerFibration
  have hf : leftFibrations f := MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
    hsq hz
  have huv : leftFibrations (u ≫ v) := SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _ hu hv
  have := hf.innerFibration
  have : Quasicategory W := quasicategory_of_innerFibration f
  obtain ⟨Ga, adja, ha, hac⟩ := hp.exists_adjunction_baseChange hv hsq hz hu hua
  obtain ⟨hU, hUd⟩ := hp.sheaves_perfect_of_isStronglyInitial (u ≫ v) hc
  obtain ⟨Gf, ⟨adjf⟩⟩ := hp.exists_adjunction_localPushforward hv hsq hz hu hua hc hL
  have hGf := hp.preservesSmallColimits_localPushforward hv hsq hz hu hua adj hG adjf
  refine hasPointwisePushforward_of_isStronglyFinal_mapSquare hp.family f adjf fun y => ?_
  obtain ⟨U', r, x, hr, hra, hrx, hx⟩ := hslice y
  let b := Limits.pullback.fst f r
  let f' := Limits.pullback.snd f r
  have hsq' : IsPullback b f' f r := IsPullback.of_hasPullback f r
  have hb : leftFibrations b := MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
    hsq'.flip hr
  have hba : IsAffineMorphism b := hra.of_isPullback hsq'.flip hf
  refine ⟨U', _, r, b, f', hsq', x, hr, hrx, hx, fun d => ?_⟩
  have := hr.innerFibration
  have : Quasicategory U' := quasicategory_of_innerFibration r
  obtain ⟨hU', hU'd⟩ := hp.sheaves_perfect_of_isStronglyInitial (r ≫ u ≫ v) hx
  obtain ⟨hPr, hGr⟩ := hp.hasPointwisePushforward_and_forall_adjoint huv hr hra
  obtain ⟨Gr, adjr, hGrc, hGrcons⟩ := hp.exists_adjunction_affine huv (rfl : r ≫ u ≫ v = _) hr hra
  obtain ⟨Gb, adjb, hGb, -⟩ := hp.exists_adjunction_affine
    (SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _ hf huv)
    (square_comp hsq'.w (u ≫ v)) hb hba
  obtain ⟨e', he'⟩ := Operators.exists_unitObject (sheaves hp.family (f' ≫ r ≫ u ≫ v))
  obtain ⟨G'', ⟨adj''⟩⟩ := Operators.exists_adjunction_of_small_hom_unit
    (isSymmetricMonoidalFunctor_pullback hp.family f' (rfl : f' ≫ r ≫ u ≫ v = _))
    (hp.isStableCategory_sheaves _) (hp.isStableCategory_sheaves _) hU' hU'd
    (hp.preservesSmallColimits_pullbackFunctor f' rfl) he'
    (hp.small_hom_unit_of_adjunction adjb (fun e he d => hp.small_hom_unit_of_adjunction adja
      (fun e _ d =>
        have : Quasicategory (underlyingSSet (sheaves hp.family (z ≫ v))) := hL.1
        (hasSmallFillers_of_locallySmall hL.2.2.1).small_hom e d) he d) he')
  have hpb := hp.satisfiesProjectionFormula_of_conservative a (square_comp hsq.w v) hL hLd adja
    ha hac b (square_comp hsq'.w (u ≫ v)) adjb hGb
  exact hp.isStronglyFinal_mapSquare_of_square hsq'.w adjf hGf adjr hGrc hGrcons adjb adj'' hU hUd
    hpb hf hsq'.flip hPr d

end InfinityCat.FamilySheaves.IsModuleFamily

end
