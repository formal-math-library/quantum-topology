import Canon.Lemmas.DerivedGeometry.DGModule.CellPushout
import Canon.Lemmas.DerivedGeometry.DGModule.CellQuotient
import Canon.Lemmas.DerivedGeometry.DGModule.CylinderFactor

/-!
# Cofibres of maps of semifree modules by cells

Every map of semifree modules is an inclusion of cells followed by a quasi-isomorphism, and the
inclusion has a quotient by cells: this is the cofibre of the map.

## Main results

* `DerivedGeometry.SemifreeModule.exists_cellQuotient`: quotients of inclusions of cells;
* `DerivedGeometry.SemifreeModule.exists_cylinder_quotient`.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.SemifreeModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {L N : SemifreeModule A}

/-- An inclusion of cells has a quotient by cells. -/
theorem exists_cellQuotient {L K : SemifreeModule A} (h : L.basis → K.basis)
    (hinj : Function.Injective h) (hdeg : ∀ i, K.degree (h i) = L.degree i)
    (hδ : ∀ i, K.differential (h i) = Finsupp.mapDomain h (L.differential i)) :
    ∃ (P : SemifreeModule A) (q : K.toDGModule ⟶ P.toDGModule) (e : P.basis → K.basis),
      IsCellQuotient (mapBasis h hdeg hδ) q h e := by
  let Z : SemifreeModule A := sigma fun j : PEmpty.{u + 1} => (j.elim : SemifreeModule A)
  have hZ : IsEmpty Z.basis := ⟨fun x => (x : Σ _ : PEmpty.{u + 1}, _).1.elim⟩
  let z₀ : L.toDGModule ⟶ Z.toDGModule := 0
  refine ⟨cellPushout h hinj hdeg hδ z₀, cellPushoutInr h hinj hdeg hδ z₀,
    Sum.elim (fun z => hZ.elim z) Subtype.val, ?_⟩
  exact
    { injective := hinj
      injective_section := by
        rintro (x | x) (y | y) hxy
        exacts [hZ.elim x, hZ.elim x, hZ.elim y, congrArg Sum.inr (Subtype.ext hxy)]
      range_section := by
        ext b
        exact ⟨fun ⟨x, hx⟩ => by
          rcases x with x | x
          · exact hZ.elim x
          · exact hx ▸ x.2, fun hb => ⟨Sum.inr ⟨b, hb⟩, rfl⟩⟩
      degree := hdeg
      degree_section := by
        rintro (x | x)
        exacts [hZ.elim x, rfl]
      map_gen := mapBasis_gen h hdeg hδ
      proj_incl := fun l => ((lift_gen _ _ _ _ (h l)).trans
        (cellPushoutValue_map h hinj z₀ l)).trans Finsupp.mapDomain_zero
      proj_gen := by
        rintro (x | x)
        exacts [hZ.elim x, cellPushoutInr_gen h hinj hdeg hδ z₀ x] }

/-- A map of semifree modules is an inclusion of cells with a quotient, followed by a
quasi-isomorphism. -/
theorem exists_cylinder_quotient (g : L.toDGModule ⟶ N.toDGModule) :
    ∃ (K P : SemifreeModule A) (i : L.toDGModule ⟶ K.toDGModule)
      (q : K.toDGModule ⟶ P.toDGModule) (h : L.basis → K.basis) (e : P.basis → K.basis)
      (r : K.toDGModule ⟶ N.toDGModule),
      IsCellQuotient i q h e ∧ i ≫ r = g ∧ DGModule.quasiIsomorphisms A r := by
  obtain ⟨K, h, hinj, hdeg, hδ, r, hr, hr'⟩ := exists_cylinder g
  obtain ⟨P, q, e, hq⟩ := exists_cellQuotient h hinj hdeg hδ
  exact ⟨K, P, mapBasis h hdeg hδ, q, h, e, r, hq, hr, hr'⟩

end DerivedGeometry.SemifreeModule
