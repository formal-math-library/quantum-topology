import Canon.Bridge.Proofs.DerivedGeometry.ModuleCyclicFibre
import Canon.Lemmas.CategoryTheory.Triangulated.QuotientExtension
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.BoundedBelowFinite
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CoherentOfCover
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.QCohTStructure

/-!
# Cyclic modules on a chart extend to coherent sheaves

A module on a chart with cyclic homology in degree zero alone is a quotient of the structure
sheaf there.  The quotient of the structure sheaf by the connective part of the fibre of the
adjoint map is then, in degree zero, a sheaf that restricts to it; its homology is at every chart
a quotient of the degree zero homology of the algebra, so it is coherent.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 1.3.

## Main results

* `DerivedGeometry.Prestack.exists_coherent_of_cyclic`.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite InfinityFoundations
  InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {v : (DGAlgebra k) _⦋0⦌}
  [HasShift (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) ℤ]
  [Preadditive (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
  [HasZeroObject (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
  {φ : SuspensionIso (underlying (modProj v) : SSet.{u + 1})
    (shiftFunctor (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) (1 : ℤ))}

/-- The homology of the third object of a triangle of modules is finitely generated in a degree
where that of the second is, if that of the first is one degree lower. -/
theorem forall_hasFiniteHomology_of_distTriang
    [IsNoetherianRing (CommDGAlgCat.zeroHomology (algebraOf v).1)]
    (hdist : ∀ T : Triangle (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})),
      T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    {T : Triangle (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))}
    (hT : T ∈ distTriang _) {n : ℤ}
    (h₁ : ∀ a, ((tupleOf T.obj₁.as.as.1.1).obj a).toDGModule.HasFiniteHomology (n - 1))
    (h₂ : ∀ a, ((tupleOf T.obj₂.as.as.1.1).obj a).toDGModule.HasFiniteHomology n) :
    ∀ a, ((tupleOf T.obj₃.as.as.1.1).obj a).toDGModule.HasFiniteHomology n := by
  obtain ⟨z, hz, hpo, ⟨i₁⟩, ⟨i₂⟩, ⟨i₃⟩⟩ := exists_square_of_distTriang hdist hT
  exact forall_tupleOf_of_retract (x := T.obj₃.as.as) ⟨i₃.hom, i₃.inv, i₃.hom_inv_id⟩
    (fun M => M.HasFiniteHomology n) (fun g h hgh hN => hN.of_maps g h hgh)
    (hasFiniteHomology_of_isPushoutSquare_fibre hz hpo
      (forall_tupleOf_of_retract (y := T.obj₁.as.as) ⟨i₁.inv, i₁.hom, i₁.inv_hom_id⟩
        (fun M => M.HasFiniteHomology (n - 1)) (fun g h hgh hN => hN.of_maps g h hgh) h₁)
      (forall_tupleOf_of_retract (y := T.obj₂.as.as) ⟨i₂.inv, i₂.hom, i₂.inv_hom_id⟩
        (fun M => M.HasFiniteHomology n) (fun g h hgh hN => hN.of_maps g h hgh) h₂))

namespace Prestack

variable {Z : Prestack k}
  [HasShift (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ]
  [Preadditive (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [HasZeroObject (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  {κ : Type w} [Finite κ] {y : κ → AffineChart Z}
  [∀ i, HasShift (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ (y i).1)) : SSet.{u + 1})) ℤ]
  [∀ i, Preadditive (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ (y i).1)) : SSet.{u + 1}))]
  [∀ i, HasZeroObject (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ (y i).1)) : SSet.{u + 1}))]
  [∀ i (n : ℤ), (shiftFunctor (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ (y i).1)) : SSet.{u + 1})) n).Additive]
  [∀ i, Pretriangulated (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ (y i).1)) : SSet.{u + 1}))]
  [∀ i, (hoFunctor.map (underlyingEvaluation Z (y i).1)).toFunctor.CommShift ℤ]
  [∀ i, (hoFunctor.map (underlyingEvaluation Z (y i).1)).toFunctor.IsTriangulated]
  {r : ∀ i, hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra Z).app _ (y i).1)) : SSet.{u + 1}) ⥤
    hoFunctor.obj (QCoh Z : SSet.{u + 1})}
  [∀ i, (r i).Full] [∀ i, (r i).Faithful]

/-- **Cyclic modules on a member of a cover by charts extend to coherent sheaves.** -/
theorem exists_coherent_of_cyclic (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hfin : ∀ y, IsAffineOpenPoint Z y → animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ y))
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) →
      ∃ i, Nonempty (Edge (y i).1.1.1 x))
    (hbasic : ∀ (c : AffineChart Z) (a : c.algebra.1.zeroCycles),
      ∃ (z : AffineChart Z) (h : z.algebra.1 = Localisation.algebra a),
        IsChartMap c z (Localisation.incl a ≫ eqToHom h.symm) ∧
        ∀ p, Nonempty (Edge z.1.1.1 p) ↔ ∃ e : Edge c.1.1.1 p,
          IsUnit ((pointMap (animatedAlgebras.piZero k) Z.proj e).hom
            (c.piZeroEquiv (CommDGAlgCat.toZeroHomology _ a))))
    (φ : ∀ i, SuspensionIso
      (underlying (modProj ((dgPoints.algebra Z).app _ (y i).1)) : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj
        (underlying (modProj ((dgPoints.algebra Z).app _ (y i).1)) : SSet.{u + 1})) (1 : ℤ)))
    (hdist : ∀ i, ∀ T : Triangle (hoFunctor.obj
        (underlying (modProj ((dgPoints.algebra Z).app _ (y i).1)) : SSet.{u + 1})),
      T ∈ distTriang _ ↔ IsCofiberTriangle (φ i) T)
    (adj : ∀ i, (hoFunctor.map (underlyingEvaluation Z (y i).1)).toFunctor ⊣ r i)
    {t : TStructure (hoFunctor.obj (QCoh Z : SSet.{u + 1}))}
    {Q : Set ((QCoh Z : SSet.{u + 1}) _⦋0⦌)}
    (hle : connectiveSheaves Z = {F | t.le 0 (hoObj F)}) (hge : ∀ F, t.ge 0 (hoObj F) ↔ F ∈ Q)
    (hQ : ∀ F ∈ Q, ∀ i a (n : ℤ), 0 < n →
      ((valueTuple Z F (y i).1).obj a).toDGModule.HomologyVanishes n)
    (i : κ) {x : (underlying (modProj ((dgPoints.algebra Z).app _ (y i).1)) : SSet.{u + 1}) _⦋0⦌}
    (hx : ∀ a (n : ℤ), n ≠ 0 → ((tupleOf x.1.1).obj a).toDGModule.HomologyVanishes n)
    (hcyc : ∀ a, ∃ x₀ ∈ ((tupleOf x.1.1).obj a).toDGModule.cycles 0,
      ((tupleOf x.1.1).obj a).toDGModule.cycles 0 ≤
        ((tupleOf x.1.1).obj a).toDGModule.zeroSpan {x₀} ⊔
          ((tupleOf x.1.1).obj a).toDGModule.boundaries 0) :
    ∃ s ∈ coherentObjects Z, Nonempty (hoObj x ≅
      hoObj ((underlyingEvaluation Z (y i).1).app _ s)) := by
  let L := fun j => (hoFunctor.map (underlyingEvaluation Z (y j).1)).toFunctor
  choose t' ht' using fun j => exists_tStructure_underlying_modProj (φ j) (hdist j)
  have hle₀ : ∀ {X : hoFunctor.obj (QCoh Z : SSet.{u + 1})}, t.le 0 X → ∀ j a (n : ℤ), n < 0 →
      ((valueTuple Z X.as.as (y j).1).obj a).toDGModule.HomologyVanishes n :=
    fun {X} hX j a n hn => by
    have h : X.as.as ∈ connectiveSheaves Z := by rw [hle]; exact hX
    exact h (y j).1 a n hn
  have hge₀ : ∀ {X : hoFunctor.obj (QCoh Z : SSet.{u + 1})}, t.ge 0 X → ∀ j a (n : ℤ), 0 < n →
      ((valueTuple Z X.as.as (y j).1).obj a).toDGModule.HomologyVanishes n := fun {X} hX =>
    hQ _ ((hge X.as.as).1 hX)
  have hO : t.le 0 (hoObj (structureSheaf Z)) := by
    have h : structureSheaf Z ∈ connectiveSheaves Z := fun p a n hn =>
      homologyVanishes_structureSheaf_of_neg Z p hn a
    rwa [hle] at h
  obtain ⟨P, f, u, δ, hPOx, hP⟩ := exists_connective_fibre_of_cyclic (φ i)
    (o := (underlyingEvaluation Z (y i).1).app _ (structureSheaf Z))
    (tupleOf_structureSheaf Z (y i).1) (fun a n hn => hx a n hn.ne) hcyc
  obtain ⟨K, C, X, S, a, b, c, a', b', c', hKC, hXS, hK, hX, hS, hS', ⟨e⟩⟩ :=
    exists_quotient_extension (adj i) (t := t) (t' := t' i)
      (fun X hX => (ht' i 0 _).1.2 fun a m hm => hle₀ hX i a m (by omega))
      (fun X hX => (ht' i 0 _).2.2 fun a m hm => hge₀ hX i a m (by omega))
      (O := hoObj (structureSheaf Z)) hO
      ((ht' i 0 P.as.as).1.2 fun a m hm => hP a m (by omega))
      ((ht' i 0 x).2.2 fun a m hm => hx a m (by omega)) hPOx
  refine ⟨S.as.as, mem_coherentObjects_of_charts hT hcov hbasic fun j a => ?_, ⟨e.symm⟩⟩
  have hN := (y j).finiteType_zeroHomology hfin
  have : IsNoetherianRing (CommDGAlgCat.zeroHomology (y j).algebra.1) :=
    Algebra.FiniteType.isNoetherianRing k _
  refine ⟨⟨0, 0, fun n hn => hn.elim (hle₀ hS j a n) (hge₀ hS' j a n)⟩, fun n => ?_⟩
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · exact (hle₀ hS j a n hn).hasFiniteHomology
  · refine forall_hasFiniteHomology_of_distTriang (hdist j) ((L j).map_distinguished _ hXS)
      (fun a => DGModule.HomologyVanishes.hasFiniteHomology
        (hle₀ (t.le_monotone (show (-1 : ℤ) ≤ 0 by omega) _ hX) j a _ (by omega))) ?_ a
    refine forall_hasFiniteHomology_of_distTriang (hdist j) ((L j).map_distinguished _ hKC)
      (fun a => DGModule.HomologyVanishes.hasFiniteHomology (hle₀ hK j a _ (by omega))) ?_
    show ∀ a, ((valueTuple Z (structureSheaf Z) (y j).1).obj a).toDGModule.HasFiniteHomology 0
    rw [valueTuple, tupleOf_structureSheaf]
    exact fun _ => SemifreeModule.hasFiniteHomology_unit_zero
  · exact (hge₀ hS' j a n hn).hasFiniteHomology

end Prestack

end DerivedGeometry

end
