/-
The identity tangle and the turnbacks among shifted smoothings.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.SignedCrossing
import Canon.Lemmas.BarNatan.LooplessSummands
import Canon.Lemmas.TemperleyLieb.GeneratorDiagram

/-!
# The identity tangle and the turnbacks

Over a nonzero ring a shifted smoothing is called an identity tangle exactly when it is isomorphic
to one, and it turns back exactly when no shifted identity tangle is a direct summand of it. A
complex is contractible exactly when it is zero in the homotopy category.

## Main results

* `BarNatan.isIdentityTangle_iff`, `BarNatan.isTurnbackTangle_iff`,
  `BarNatan.isContractibleComplex_iff_isZero`, `BarNatan.isContractibleComplex_iff_homotopyEquiv`.
-/

open CategoryTheory Limits

namespace BarNatan

open TemperleyLiebB (Diagram)

variable {R : Type} [CommRing R] {n : ℕ}

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- A complex is contractible exactly when it is zero up to homotopy. -/
theorem isContractibleComplex_iff_isZero {V : Type*} [Category* V] [Preadditive V] {ι : Type*}
    {c : ComplexShape ι} {K : HomologicalComplex V c} :
    IsContractibleComplex K ↔ IsZero ((HomotopyCategory.quotient V c).obj K) :=
  (HomotopyCategory.isZero_quotient_obj_iff K).symm

open scoped ZeroObject in
/-- A complex is contractible exactly when it is homotopy equivalent to the zero complex. -/
theorem isContractibleComplex_iff_homotopyEquiv {V : Type*} [Category* V] [Preadditive V]
    [HasZeroObject V] {ι : Type*} {c : ComplexShape ι} {K : HomologicalComplex V c} :
    IsContractibleComplex K ↔ Nonempty (HomotopyEquiv K (0 : HomologicalComplex V c)) :=
  ⟨fun ⟨h⟩ ↦ ⟨⟨0, 0, (Homotopy.ofEq comp_zero).trans h.symm,
      Homotopy.ofEq ((isZero_zero _).eq_of_src _ _)⟩⟩,
    fun ⟨e⟩ ↦ ⟨e.homotopyHomInvId.symm.trans (Homotopy.ofEq (by
      rw [(isZero_zero _).eq_of_tgt e.hom 0, zero_comp]))⟩⟩

/-- The arcs of a smoothing are those of the identity tangle exactly when its diagram is. -/
theorem pair_eq_id_iff {O : Smoothing (n + n)} :
    O.pair = (Smoothing.ofDiagram (Diagram.id n)).pair ↔ O.toDiagram = Diagram.id n := by
  refine ⟨fun h => ?_, fun h => funext (Smoothing.pair_eq_of_toDiagram
    (h.trans (Smoothing.toDiagram_ofDiagram _).symm))⟩
  rw [← Smoothing.toDiagram_ofDiagram (Diagram.id n)]
  exact Subtype.ext (funext fun x => congrArg (boundaryEquiv n n).symm (congrFun h _))

/-- A shifted smoothing is an identity tangle exactly when it is isomorphic to the identity tangle
with some shift. -/
theorem isIdentityTangle_iff [Nontrivial R] {X : ShiftedDotted R (n + n)} :
    IsIdentityTangle X ↔ ∃ s, Nonempty (X ≅ .of R (.ofDiagram (.id n)) s) := by
  have : IsEmpty (Smoothing.ofDiagram (Diagram.id n)).Loop := inferInstanceAs (IsEmpty (Fin 0))
  refine ⟨fun h => ⟨X.shift, ⟨ShiftedDotted.isoOfDiagram _ _
    (h.1.trans (Smoothing.toDiagram_ofDiagram _).symm)
    (h.2.trans (Smoothing.loopCount_ofDiagram _).symm) rfl⟩⟩, fun ⟨s, ⟨e⟩⟩ => ?_⟩
  obtain ⟨hp, hl, -⟩ := ShiftedDotted.pair_eq_of_iso R e
  exact ⟨pair_eq_id_iff.1 hp, Fintype.card_eq_zero_iff.2 hl⟩

/-- A shifted smoothing turns back exactly when no identity tangle is a direct summand of it. -/
theorem isTurnbackTangle_iff [Nontrivial R] {X : ShiftedDotted R (n + n)} :
    IsTurnbackTangle X ↔ ∀ s D, IsEmpty ((Mat_.embedding _).obj X ≅
      (Mat_.embedding _).obj (.of R (.ofDiagram (.id n)) s) ⊞ D) := by
  have : IsEmpty (Smoothing.ofDiagram (Diagram.id n)).Loop := inferInstanceAs (IsEmpty (Fin 0))
  have key := ShiftedDotted.exists_iso_biprod_iff R (M := (Mat_.embedding _).obj X)
    (A := Smoothing.ofDiagram (Diagram.id n))
  refine ⟨fun h s D => ⟨fun e => ?_⟩, fun h => ?_⟩
  · obtain ⟨x, hx⟩ := key.1 ⟨s, D, ⟨e⟩⟩
    exact h.ne_id (pair_eq_id_iff.1 hx)
  · have hne : X.smoothing.toDiagram ≠ Diagram.id n := fun hX => by
      obtain ⟨s, D, ⟨e⟩⟩ := key.2 ⟨PUnit.unit, pair_eq_id_iff.2 hX⟩
      exact (h s D).false e
    obtain ⟨i, hi, h'⟩ := Diagram.exists_inr_succ_of_ne_id hne
    exact Or.inr ⟨_, _, h'⟩

end BarNatan
