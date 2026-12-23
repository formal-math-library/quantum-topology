import Canon.Bridge.Proofs.DerivedGeometry.ModuleTStructure
import Canon.Bridge.Proofs.DerivedGeometry.SupportedCoherentStable
import Canon.Lemmas.CategoryTheory.Triangulated.TStructureCover
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.UnitHomologyAt
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.ChartLocality
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.HomotopyOfTStructure
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy

/-!
# The t-structure on quasi-coherent sheaves, from a finite affine cover

The connective sheaves are the connective part of a t-structure whose coconnective part consists
of the sheaves with no homology in positive degrees at every affine chart, when the evaluations
at the charts of a finite cover have fully faithful right adjoints, detect zero together, and
pushing forward from one chart keeps coconnective objects coconnective and cuts off, at a chart
where a sheaf is connective, the truncation of that sheaf.  Both parts are read on the cover, where
they are those of modules, and an object is truncated at one chart after the other.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.3, 1.5.

## Main results

* `DerivedGeometry.exists_tStructure_underlying_modProj`: the t-structures at the charts;
* `DerivedGeometry.Prestack.isTStructure_connectiveSheaves_of_cover`: the t-structure.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  SSet Simplicial Opposite InfinityFoundations InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- Modules over a vertex have the t-structure by degrees of homology. -/
theorem exists_tStructure_underlying_modProj {v : (DGAlgebra k) _⦋0⦌}
    [HasShift (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) ℤ]
    [Preadditive (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
    [HasZeroObject (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
    [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) n).Additive]
    [Pretriangulated (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
    (φ : SuspensionIso (underlying (modProj v) : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) (1 : ℤ)))
    (hdist : ∀ T : Triangle (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})),
      T ∈ distTriang _ ↔ IsCofiberTriangle φ T) :
    ∃ t : TStructure (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})),
      ∀ (n : ℤ) (x : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌),
        (t.le n (hoObj x) ↔
          ∀ a m, m < -n → ((tupleOf x.1.1).obj a).toDGModule.HomologyVanishes m) ∧
        (t.ge n (hoObj x) ↔
          ∀ a m, -n < m → ((tupleOf x.1.1).obj a).toDGModule.HomologyVanishes m) := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  obtain ⟨t, hle, hge⟩ :=
    (isTStructure_moduleCategory (R := R)).exists_homotopy_tStructure hdist
  refine ⟨t, fun n x => ?_⟩
  let z : (underlying (modProj (algebraVertex R)) : SSet.{u + 1}) _⦋0⦌ := ((hoObj x)⟦n⟧).as.as
  have hz := fun m => homologyVanishes_iff_of_shift_iso φ (x := x) (y := z) (m := n) (Iso.refl _) m
  constructor
  · rw [← t.shift_le n 0 n (add_zero n)]
    refine (hle z).trans ⟨fun h a m hm => ?_, fun h a m hm => ?_⟩
    · have := (hz (m + n)).1 (fun b => h b _ (by omega)) a
      rwa [add_sub_cancel_right] at this
    · exact (hz m).2 (fun b => h b _ (by omega)) a
  · rw [← t.shift_ge n 0 n (add_zero n)]
    refine (hge z).trans ⟨fun h a m hm => ?_, fun h a m hm => ?_⟩
    · have := (hz (m + n)).1 (fun b => h b _ (by omega)) a
      rwa [add_sub_cancel_right] at this
    · exact (hz m).2 (fun b => h b _ (by omega)) a

namespace Prestack

variable {Z : Prestack k}
  [HasShift (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ]
  [Preadditive (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [HasZeroObject (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [CategoryTheory.IsTriangulated (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  {κ : Type w} [Finite κ] {c : κ → AffineChart Z}
  [∀ i, HasShift (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ (c i).1)) : SSet.{u + 1})) ℤ]
  [∀ i, Preadditive (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ (c i).1)) : SSet.{u + 1}))]
  [∀ i, HasZeroObject (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ (c i).1)) : SSet.{u + 1}))]
  [∀ i (n : ℤ), (shiftFunctor (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ (c i).1)) : SSet.{u + 1})) n).Additive]
  [∀ i, Pretriangulated (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ (c i).1)) : SSet.{u + 1}))]
  {r : ∀ i, hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra Z).app _ (c i).1)) : SSet.{u + 1}) ⥤
    hoFunctor.obj (QCoh Z : SSet.{u + 1})}
  [∀ i, (r i).Full] [∀ i, (r i).Faithful]

/-- **The t-structure on quasi-coherent sheaves**, from a finite cover by charts. -/
theorem isTStructure_connectiveSheaves_of_cover
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hbasic : ∀ (y : AffineChart Z) (a : y.algebra.1.zeroCycles),
      ∃ (z : AffineChart Z) (h : z.algebra.1 = Localisation.algebra a),
        IsChartMap y z (Localisation.incl a ≫ eqToHom h.symm) ∧
        ∀ p, Nonempty (Edge z.1.1.1 p) ↔ ∃ e : Edge y.1.1.1 p,
          IsUnit ((pointMap (animatedAlgebras.piZero k) Z.proj e).hom
            (y.piZeroEquiv (CommDGAlgCat.toZeroHomology _ a))))
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) →
      ∃ i, Nonempty (Edge (c i).1.1.1 x))
    {ψ : SuspensionIso (QCoh Z : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) (1 : ℤ))}
    (hdist : ∀ T : Triangle (hoFunctor.obj (QCoh Z : SSet.{u + 1})),
      T ∈ distTriang _ ↔ IsCofiberTriangle ψ T)
    (φ : ∀ i, SuspensionIso
      (underlying (modProj ((dgPoints.algebra Z).app _ (c i).1)) : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj
        (underlying (modProj ((dgPoints.algebra Z).app _ (c i).1)) : SSet.{u + 1})) (1 : ℤ)))
    (hdist' : ∀ i, ∀ T : Triangle (hoFunctor.obj
        (underlying (modProj ((dgPoints.algebra Z).app _ (c i).1)) : SSet.{u + 1})),
      T ∈ distTriang _ ↔ IsCofiberTriangle (φ i) T)
    (hD : IsStableCategory (QCoh Z : SSet.{u + 1}))
    (hcD : SSet.IsCocomplete.{u} (QCoh Z : SSet.{u + 1}))
    (hev : ∀ i, SSet.PreservesSmallColimits.{u} (underlyingEvaluation Z (c i).1))
    (adj : ∀ i, (hoFunctor.map (underlyingEvaluation Z (c i).1)).toFunctor ⊣ r i)
    (hzero : ∀ X, (∀ i,
      IsZero ((hoFunctor.map (underlyingEvaluation Z (c i).1)).toFunctor.obj X)) → IsZero X)
    (hpush : ∀ (i j : κ)
      (b : (underlying (modProj ((dgPoints.algebra Z).app _ (c i).1)) : SSet.{u + 1}) _⦋0⦌),
      (∀ a m, 0 ≤ m → ((tupleOf b.1.1).obj a).toDGModule.HomologyVanishes m) →
      ∀ a m, 0 ≤ m → ((valueTuple Z ((r i).obj (hoObj b)).as.as
        (c j).1).obj a).toDGModule.HomologyVanishes m)
    (hcut : ∀ (i j : κ) (F : (QCoh Z : SSet.{u + 1}) _⦋0⦌)
      (x b : (underlying (modProj ((dgPoints.algebra Z).app _ (c i).1)) : SSet.{u + 1}) _⦋0⦌)
      (f : hoObj x ⟶ hoObj ((underlyingEvaluation Z (c i).1).app _ F))
      (g : hoObj ((underlyingEvaluation Z (c i).1).app _ F) ⟶ hoObj b)
      (h : hoObj b ⟶ (hoObj x)⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang _ →
      (∀ a m, m < 0 → ((tupleOf x.1.1).obj a).toDGModule.HomologyVanishes m) →
      (∀ a m, 0 ≤ m → ((tupleOf b.1.1).obj a).toDGModule.HomologyVanishes m) →
      (∀ a m, m < 0 → ((valueTuple Z F (c j).1).obj a).toDGModule.HomologyVanishes m) →
      IsZero ((hoFunctor.map (underlyingEvaluation Z (c j).1)).toFunctor.obj
        ((r i).obj (hoObj b)))) :
    IsTStructure (QCoh Z : SSet.{u + 1}) (connectiveSheaves Z)
      {F | ∀ (y : AffineChart Z) a (n : ℤ), 0 < n →
        ((valueTuple Z F y.1).obj a).toDGModule.HomologyVanishes n} := by
  have := hD.quasicategory
  have := fun i => (isStableCategory_underlying_modProj
    (v := (dgPoints.algebra Z).app _ (c i).1)).quasicategory
  choose _ hex using fun i => exists_isTriangulated_of_preservesSmallColimits (hev i)
    (isStableCategory_underlying_modProj (v := (dgPoints.algebra Z).app _ (c i).1)).exists_zero
    ψ (φ i) hD.exists_zero (hasColimitsOfShape_of_isCocomplete hcD fun _ => inferInstance) hdist
    (hdist' i)
  choose t ht using fun i => exists_tStructure_underlying_modProj (φ i) (hdist' i)
  have ht₁ : ∀ i b, (t i).ge 1 b ↔
      ∀ a m, 0 ≤ m → ((tupleOf b.as.as.1.1).obj a).toDGModule.HomologyVanishes m := fun i b =>
    (ht i 1 b.as.as).2.trans
      ⟨fun h a m hm => h a m (by omega), fun h a m hm => h a m (by omega)⟩
  obtain ⟨t', ht'⟩ := exists_tStructure_of_localisations
    (fun i => (hoFunctor.map (underlyingEvaluation Z (c i).1)).toFunctor) r adj t hzero
    (fun i j b hb => (ht₁ j _).2 (hpush i j b.as.as ((ht₁ i b).1 hb)))
    fun i j X a b f g h hT' ha hb hX => hcut i j X.as.as a.as.as b.as.as f g h hT'
      (fun a' m hm => ((ht i 0 a.as.as).1.1 ha) a' m (by omega)) ((ht₁ i b).1 hb)
      fun a' m hm => ((ht j 0 _).1.1 hX) a' m (by omega)
  have hts := isTStructure_of_homotopy ψ hD t' hdist
  have hle : {F | t'.le 0 (hoObj F)} = connectiveSheaves Z := Set.ext fun F => by
    refine (ht' 0 (hoObj F)).1.trans ⟨fun h => ?_, fun h i => (ht i 0 _).1.2 fun a m hm => ?_⟩
    · refine mem_connectiveSheaves_of_charts hT hcov F fun i a m hm => ?_
      exact ((ht i 0 _).1.1 (h i)) a m (by omega)
    · exact h (c i).1 a m (by omega)
  have hge : {F | t'.ge 0 (hoObj F)} = {F | ∀ (y : AffineChart Z) a (n : ℤ), 0 < n →
      ((valueTuple Z F y.1).obj a).toDGModule.HomologyVanishes n} := Set.ext fun F => by
    refine (ht' 0 (hoObj F)).2.trans ⟨fun h y a n hn => ?_, fun h i => (ht i 0 _).2.2 fun a m hm =>
      ?_⟩
    · exact homologyVanishes_of_charts hT hcov hbasic F n
        (fun i b => ((ht i 0 _).2.1 (h i)) b n (by omega)) y a
    · exact h (c i) a m (by omega)
  rw [← hle, ← hge]
  exact hts

end Prestack

end DerivedGeometry

end
