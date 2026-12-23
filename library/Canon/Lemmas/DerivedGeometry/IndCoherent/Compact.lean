import Canon.DerivedGeometry.IndCoherentSheaves
import Canon.InfinityCat.IndCompletionPredicate
import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.InfinityCat.CompactRetract
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.IndCompletionRetract
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# The compact objects of ind-coherent sheaves

An Ind-completion of the coherent sheaves that has an extension to quasi-coherent sheaves has
exactly the coherent sheaves as its compact objects: a compact object is a retract of a coherent
sheaf, and the retraction splits already among coherent sheaves.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 1.2.

## Main results

* `DerivedGeometry.Prestack.isCardinalCompact_iff_exists_coherent`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k} {D : SSet.{u + 1}}
  {j : coherentSheaves Y ⟶ D} {Ψ : D ⟶ (QCoh Y : SSet.{u + 1})}

/-- A retraction whose idempotent comes from the source splits in the source, as soon as its
image splits along a fully faithful functor. -/
theorem nonempty_iso_of_splitting {C₁ C₂ C₃ : Type*} [Category C₁] [Category C₂] [Category C₃]
    {J : C₁ ⥤ C₂} {P : C₂ ⥤ C₃} (I : C₁ ⥤ C₃) [I.Full] [I.Faithful] {A B : C₁} {X : C₂}
    (r : Retract X (J.obj A)) {e : A ⟶ A} (he : J.map e = r.r ≫ r.i)
    (c : P.obj (J.obj A) ≅ I.obj A) (hc : P.map (J.map e) ≫ c.hom = c.hom ≫ I.map e)
    (i : I.obj B ≅ P.obj X) : Nonempty (J.obj B ≅ X) := by
  obtain ⟨p, hp⟩ := I.map_surjective (c.inv ≫ P.map r.r ≫ i.inv)
  obtain ⟨q, hq⟩ := I.map_surjective (i.hom ≫ P.map r.i ≫ c.hom)
  have hpq : p ≫ q = e := I.map_injective (by
    rw [I.map_comp, hp, hq, Category.assoc, Category.assoc, i.inv_hom_id_assoc,
      ← P.map_comp_assoc, ← he, hc, c.inv_hom_id_assoc])
  have hqp : q ≫ p = 𝟙 B := I.map_injective (by
    rw [I.map_comp, hp, hq, Category.assoc, Category.assoc, c.hom_inv_id_assoc,
      ← P.map_comp_assoc, r.retract, P.map_id, Category.id_comp, i.hom_inv_id, I.map_id])
  have hJ : J.map p ≫ J.map q = r.r ≫ r.i := by rw [← J.map_comp, hpq, he]
  refine ⟨⟨J.map q ≫ r.r, r.i ≫ J.map p, ?_, ?_⟩⟩
  · rw [Category.assoc, ← Category.assoc r.r, ← hJ, ← J.map_comp, ← J.map_comp, ← J.map_comp,
      Category.assoc, hqp, Category.comp_id, hqp, J.map_id]
  · rw [Category.assoc, ← Category.assoc (J.map p), hJ, Category.assoc, r.retract_assoc,
      r.retract]

/-- A retract of a coherent sheaf among the ind-coherent sheaves is a coherent sheaf. -/
theorem exists_coherent_iso_of_retract [Quasicategory D] [Quasicategory (coherentSheaves Y)]
    (hff : SSet.Quasicategory.IsFullyFaithful j)
    (hψ : SSet.NatEquiv (j ≫ Ψ) (coherentSheavesIncl Y)) {x : D _⦋0⦌}
    {a : (coherentSheaves Y) _⦋0⦌} (r : Retract (hoObj x) (hoObj (j.app (op ⦋0⦌) a))) :
    ∃ a', Nonempty (hoObj (j.app (op ⦋0⦌) a') ≅ hoObj x) := by
  have := quasicategory_qcoh Y
  let P := mapHomotopyCategory ((truncation 2).map Ψ)
  let J := mapHomotopyCategory ((truncation 2).map j)
  let I := mapHomotopyCategory ((truncation 2).map (coherentSheavesIncl Y))
  have : I.Full := full_mapHomotopyCategory_ι (coherentObjects Y)
  have : I.Faithful := faithful_mapHomotopyCategory_ι (coherentObjects Y)
  obtain ⟨h, h₀, h₁, hh⟩ :=
    CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv hψ
  have hinv := (MapEdge.isInvertibleTransformation_iff h h₀ h₁).1 hh a
  let c : P.obj (J.obj (HomotopyCategory.mk a)) ≅ I.obj (HomotopyCategory.mk a) :=
    @asIso _ _ _ _ _ hinv
  let r' : Retract (HomotopyCategory.mk (V := (truncation 2).obj D) x)
      (J.obj (HomotopyCategory.mk a)) := r
  obtain ⟨E, hE⟩ := TwoCells.exists_homMk_eq (x := j.app _ a) (y := j.app _ a) (r'.r ≫ r'.i)
  obtain ⟨e, he⟩ := exists_homMk_map_eq_of_isFullyFaithful hff E
  let s : Retract (P.obj (HomotopyCategory.mk x)) (I.obj (HomotopyCategory.mk a)) :=
    (r'.map P).trans ⟨c.hom, c.inv, c.hom_inv_id⟩
  have hmem : Ψ.app _ x ∈ coherentObjects Y :=
    mem_coherentObjects_of_retract s ((vertex_mem_fullSubcomplex_iff _).1 a.2)
  let a' : (coherentSheaves Y) _⦋0⦌ := ⟨Ψ.app _ x, (vertex_mem_fullSubcomplex_iff _).2 hmem⟩
  refine ⟨a', ?_⟩
  exact nonempty_iso_of_splitting (J := J) (P := P) I r' (B := HomotopyCategory.mk a')
    (e := HomotopyCategory.homMk e.toTruncated)
    (he.trans hE) c
    (homMk_component_square h h₀ h₁ e).symm (Iso.refl _)

/-- The compact objects of an Ind-completion of the coherent sheaves with an extension to all
quasi-coherent sheaves are the coherent sheaves. -/
theorem isCardinalCompact_iff_exists_coherent (hj : IsIndCompletion.{u} j)
    (hψ : SSet.NatEquiv (j ≫ Ψ) (coherentSheavesIncl Y)) (x : D _⦋0⦌) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 x ↔
      ∃ a, Nonempty (hoObj (j.app (op ⦋0⦌) a) ≅ hoObj x) := by
  obtain ⟨_, _, -, hff, hcpt, -⟩ := id hj
  refine ⟨fun hx => ?_, fun ⟨a, ⟨i⟩⟩ =>
    isCardinalCompact_of_retract ⟨i.inv, i.hom, i.inv_hom_id⟩ (hcpt a)⟩
  obtain ⟨a, ⟨r⟩⟩ := hj.exists_retract hx
  exact exists_coherent_iso_of_retract hff hψ r

end DerivedGeometry.Prestack
