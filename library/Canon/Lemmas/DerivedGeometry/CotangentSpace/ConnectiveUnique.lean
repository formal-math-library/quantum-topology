import Canon.Lemmas.DerivedGeometry.CotangentSpace.ChainMaps
import Canon.Lemmas.DerivedGeometry.CotangentSpace.ConnectiveComplexes
import Canon.Lemmas.HigherCat.DiscretePullback

/-!
# Connective complexes are determined by the maps out of them

A chain complex of modules without terms in negative degrees is one of normalised chains. So the
components of the maps from it to simplicial modules determine it up to homotopy, by the argument
of Yoneda.

## Main results

* `MainEquivalence.nonempty_homotopyEquiv_of_connective`.
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat DerivedGeometry EnrichedDGCategory
  LanglandsSpectral

noncomputable section

namespace MainEquivalence

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k} {L L' : ChainComplex (ModuleCat.{u} K) ℤ}
  {M M' : SimplicialObject (ModuleCat.{u} K)}

/-- Composition with normalised chains is transport. -/
theorem componentsFunctor_map_of_isChainMapOf {a : (objectFibre (mapsFromOver L) M) _⦋0⦌}
    {b : (objectFibre (mapsFromOver L) M') _⦋0⦌} {φ ψ} (ha : IsChainMapOf a φ)
    (hb : IsChainMapOf b ψ) (h : M ⟶ M') (hφ : φ ≫ (ChainComplex.cochainComplexEquivalence
      _).functor.map ((normalisedChains K).map h) = ψ) :
    (componentsFunctor (leftFibrations_mapsFromOver L)).map h (π₀.mk a) = π₀.mk b := by
  obtain ⟨c, hc⟩ := Transports.exists_right (leftFibrations_mapsFromOver L) (arrowClass h) a
  obtain ⟨χ, hχ⟩ := exists_isChainMapOf c
  obtain ⟨H⟩ := ha.nonempty_homotopy hχ hc
  exact (componentsFunctor_map_mk _ h hc).trans (hχ.π₀_mk_eq hb (H.symm.trans (.ofEq hφ)))

/-- **Connective complexes with the same maps to simplicial modules are homotopy equivalent.** -/
theorem nonempty_homotopyEquiv_of_connective (hL : ∀ i < 0, IsZero (L.X i))
    (hL' : ∀ i < 0, IsZero (L'.X i)) (e : mapsFromOver L ⟶ mapsFromOver L')
    (he : ∀ b, HigherCat.IsWeakEquivalence (overFibreMap e b)) :
    Nonempty (HomotopyEquiv (reindexUp _ L) (reindexUp _ L')) := by
  let E := (ChainComplex.cochainComplexEquivalence (ModuleCat.{u} K)).functor
  let T := componentsMap (leftFibrations_mapsFromOver L) (leftFibrations_mapsFromOver L') e
  have hT (M) : Function.Bijective (T.app M) := (he (objectVertex M)).bijective_mapπ₀
  obtain ⟨M, ⟨a⟩⟩ := exists_iso_normalisedChains hL
  obtain ⟨M', ⟨a'⟩⟩ := exists_iso_normalisedChains hL'
  obtain ⟨v, hv⟩ := exists_point_isChainMapOf (E.map a.hom)
  obtain ⟨w', hw'⟩ := exists_point_isChainMapOf (E.map a'.hom)
  obtain ⟨w, hw⟩ := π₀.mk_surjective (T.app M (π₀.mk v))
  obtain ⟨c, hc⟩ := (hT M').2 (π₀.mk w')
  obtain ⟨v', rfl⟩ := π₀.mk_surjective c
  obtain ⟨φ, hφ⟩ := exists_isChainMapOf w
  obtain ⟨ψ, hψ⟩ := exists_isChainMapOf v'
  obtain ⟨h, hh⟩ := (normalisedChains K ⋙ E).map_surjective (E.map a'.inv ≫ φ)
  obtain ⟨h', hh'⟩ := (normalisedChains K ⋙ E).map_surjective (E.map a.inv ≫ ψ)
  have h₁ : E.map a'.hom ≫ E.map ((normalisedChains K).map h) = φ :=
    (congrArg (E.map a'.hom ≫ ·) hh).trans ((E.mapIso a').hom_inv_id_assoc φ)
  have h₂ : E.map a.hom ≫ E.map ((normalisedChains K).map h') = ψ :=
    (congrArg (E.map a.hom ≫ ·) hh').trans ((E.mapIso a).hom_inv_id_assoc ψ)
  have k₁ : (componentsFunctor (leftFibrations_mapsFromOver L)).map h (π₀.mk v') = π₀.mk v :=
    (hT M).1 ((ConcreteCategory.congr_hom (T.naturality h) (π₀.mk v')).trans ((congrArg _ hc).trans
      ((componentsFunctor_map_of_isChainMapOf hw' hφ h h₁).trans hw)))
  have k₂ : (componentsFunctor (leftFibrations_mapsFromOver L')).map h' (π₀.mk w) = π₀.mk w' :=
    (congrArg _ hw).trans ((ConcreteCategory.congr_hom (T.naturality h') (π₀.mk v)).symm.trans
      ((congrArg (T.app M') (componentsFunctor_map_of_isChainMapOf hv hψ h' h₂)).trans hc))
  obtain ⟨H₁⟩ := hψ.nonempty_homotopy hv (exists_transports_of_map_eq _ h k₁)
  obtain ⟨H₂⟩ := hφ.nonempty_homotopy hw' (exists_transports_of_map_eq _ h' k₂)
  refine ⟨⟨ψ ≫ E.map a'.inv, φ ≫ E.map a.inv, ?_, ?_⟩⟩
  · refine (Homotopy.ofEq ?_).trans ((H₁.compRight (E.map a.inv)).trans
      (.ofEq (E.mapIso a).hom_inv_id))
    refine Eq.trans ?_ (congrArg (fun x => (ψ ≫ x) ≫ E.map a.inv) hh).symm
    simp only [Category.assoc]
  · refine (Homotopy.ofEq ?_).trans ((H₂.compRight (E.map a'.inv)).trans
      (.ofEq (E.mapIso a').hom_inv_id))
    refine Eq.trans ?_ (congrArg (fun x => (φ ≫ x) ≫ E.map a'.inv) hh').symm
    simp only [Category.assoc]

end MainEquivalence
end
