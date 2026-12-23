import Canon.HigherFusion.Condensation.Proofs.Completion
import Canon.HigherFusion.Condensation.Proofs.HoHom

/-!
# Completions are unique up to equivalence

Two completions of one n-fold Segal space are isomorphic in the homotopy category, by an
isomorphism that carries the class of every strict functor into the first to that into the second.

## Main results

* `HigherFusion.Condensation.exists_iso_of_isCompletion`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace HigherFusion.Condensation

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {T T' D : InftyNCat.{u} (n + 1)}

/-- If `e` restricts along `d` to the strict map `d'`, then so does `e` followed by any
morphism, up to restriction of that morphism along `d'`. -/
theorem mapπ₀_precomp_hoHomEquiv_comp (d : X ⟶ T.obj) (d' : X ⟶ T'.obj)
    {e : (levelwiseWeakEquivalences.{u} (n + 1)).Q.obj T ⟶
      (levelwiseWeakEquivalences.{u} (n + 1)).Q.obj T'}
    (he : SSet.mapπ₀ (coherentNat.precomp d T'.obj) (hoHomEquiv T T' e) =
      SSet.π₀.mk (coherentNat.ofNatTrans d'))
    (m : (levelwiseWeakEquivalences.{u} (n + 1)).Q.obj T' ⟶
      (levelwiseWeakEquivalences.{u} (n + 1)).Q.obj D) :
    SSet.mapπ₀ (coherentNat.precomp d D.obj) (hoHomEquiv T D (e ≫ m)) =
      SSet.mapπ₀ (coherentNat.precomp d' D.obj) (hoHomEquiv T' D m) := by
  -- the morphism is a strict map followed by the inverse of an equivalence
  obtain ⟨x, rfl⟩ := (hoHomEquiv T' D).symm.surjective m
  obtain ⟨f, hf⟩ := exists_map_fibrantObj x
  rw [show (hoHomEquiv T' D).symm x = _ from ofCoherent_eq f hf]
  apply (Bridge.isWeakEquivalence_postcomp X (fun K => toFibrant_mem D K.unop)
    (kanComplex_space_obj D) (kanComplex_space_obj (fibrantObj D))).bijective_mapπ₀.1
  rw [← SSet.mapπ₀_comp_apply, ← coherentNat.precomp_postcomp, SSet.mapπ₀_comp_apply,
    ← SSet.mapπ₀_comp_apply (coherentNat.precomp d' D.obj), ← coherentNat.precomp_postcomp,
    SSet.mapπ₀_comp_apply, ← hoHomEquiv_comp_map, ← hoHomEquiv_comp_map, Category.assoc,
    Category.assoc, ← Localization.isoOfHom_hom (levelwiseWeakEquivalences.{u} (n + 1)).Q
      (levelwiseWeakEquivalences.{u} (n + 1)) (toFibrant D) (toFibrant_mem D),
    Iso.inv_hom_id, Category.comp_id, hoHomEquiv_comp_map, hoHomEquiv_map,
    ← SSet.mapπ₀_comp_apply, coherentNat.precomp_postcomp, SSet.mapπ₀_comp_apply, he,
    SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.postcomp_ofNatTrans,
    coherentNat.precomp_ofNatTrans]

/-- **Completions are unique.** Two completions `d` and `d'` of `X` differ by an isomorphism of
the homotopy category, which turns the class of `u` followed by `d` into that of `u` followed by
`d'`, for every functor `u` into `X`. -/
theorem exists_iso_of_isCompletion {d : X ⟶ T.obj} {d' : X ⟶ T'.obj} (hd : IsCompletion d)
    (hd' : IsCompletion d') :
    ∃ e : (levelwiseWeakEquivalences.{u} (n + 1)).Q.obj T ≅
        (levelwiseWeakEquivalences.{u} (n + 1)).Q.obj T',
      ∀ (A : InftyNCat.{u} (n + 1)) (v : A.obj ⟶ X),
        (levelwiseWeakEquivalences.{u} (n + 1)).Q.map
            (ObjectProperty.homMk (v ≫ d) : A ⟶ T) ≫ e.hom =
          (levelwiseWeakEquivalences.{u} (n + 1)).Q.map (ObjectProperty.homMk (v ≫ d')) := by
  obtain ⟨x, hx⟩ := (bijective_mapπ₀_precomp_of_isCompletion hd T'.property).2
    (SSet.π₀.mk (coherentNat.ofNatTrans d'))
  obtain ⟨x', hx'⟩ := (bijective_mapπ₀_precomp_of_isCompletion hd' T.property).2
    (SSet.π₀.mk (coherentNat.ofNatTrans d))
  obtain ⟨e, rfl⟩ := (hoHomEquiv T T').surjective x
  obtain ⟨e', rfl⟩ := (hoHomEquiv T' T).surjective x'
  have hid : ∀ {S : InftyNCat.{u} (n + 1)} (c : X ⟶ S.obj),
      SSet.mapπ₀ (coherentNat.precomp c S.obj) (hoHomEquiv S S (𝟙 _)) =
        SSet.π₀.mk (coherentNat.ofNatTrans c) := fun {S} c => by
    rw [← CategoryTheory.Functor.map_id, hoHomEquiv_map, SSet.mapπ₀_mk,
      coherentNat.precomp_ofNatTrans]
    exact congrArg (fun t => SSet.π₀.mk (coherentNat.ofNatTrans t)) (Category.comp_id c)
  refine ⟨⟨e, e', ?_, ?_⟩, fun A v => ?_⟩
  · apply (hoHomEquiv T T).injective
    apply (bijective_mapπ₀_precomp_of_isCompletion hd T.property).1
    rw [mapπ₀_precomp_hoHomEquiv_comp d d' hx, hx', hid]
  · apply (hoHomEquiv T' T').injective
    apply (bijective_mapπ₀_precomp_of_isCompletion hd' T'.property).1
    rw [mapπ₀_precomp_hoHomEquiv_comp d' d hx', hx, hid]
  · apply (hoHomEquiv A T').injective
    rw [hoHomEquiv_map_comp, hoHomEquiv_map]
    change SSet.mapπ₀ (coherentNat.precomp (v ≫ d) _) _ = _
    rw [coherentNat.precomp_comp,
      SSet.mapπ₀_comp_apply, hx, SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans]
    rfl

end HigherFusion.Condensation
