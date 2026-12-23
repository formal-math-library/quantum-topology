import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Bridge.Proofs.DerivedGeometry.ModuleCyclicFibre
import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.Lemmas.CategoryTheory.Triangulated.DevissageBound
import Canon.Lemmas.CategoryTheory.Triangulated.DevissageHom
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.QCohTStructure
import Canon.Lemmas.DerivedGeometry.IndCoherent.QCohColimits
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.ChartIntersections
import Canon.Lemmas.DerivedGeometry.ProperPushforward.Proofs.PointPushforward
import Canon.Lemmas.DerivedGeometry.UnitSheaf

/-!
# The cohomology of sheaves vanishes above the number of charts

On a prestack with affine diagonal covered by `m` affine charts the structure sheaf has no non-zero
map to the shift by `n ≥ m` of a connective sheaf.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.3, Proposition 2.2.2.

## Main results

* `DerivedGeometry.Prestack.eq_zero_of_charts`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  SSet Simplicial InfinityFoundations InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- The algebra as a module has no non-zero map to a module without homology in degree zero. -/
theorem eq_zero_of_unitSection {v : (DGAlgebra k) _⦋0⦌}
    [Preadditive (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
    {x y : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌} (hx : x.1.1 = (unitSection k).app _ v)
    (hy : ∀ a, ((tupleOf y.1.1).obj a).toDGModule.HomologyVanishes 0) (f : hoObj x ⟶ hoObj y) :
    f = 0 := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  obtain rfl : x = unitObject R :=
    Subtype.ext (Subtype.ext (hx.trans (unitSection_algebraVertex R)))
  let _ : Preadditive (hoFunctor.obj (moduleCategory R)) :=
    inferInstanceAs (Preadditive (hoFunctor.obj (underlying (modProj (algebraVertex R)) : SSet)))
  obtain ⟨N, rfl⟩ := exists_eq_moduleObject (R := R) y
  obtain ⟨b⟩ := nonempty_unit_iso_shift_zero (R := R)
  have h := (forall_hom_shift_unit_eq_zero_iff R 0 N).2 (by
    have := (forall_tupleOf_iff (R := R) (moduleObject R N) 0).1 hy
    rwa [moduleOf_moduleObject] at this) (b.hom ≫ f)
  exact (cancel_epi b.hom).1 (h.trans comp_zero.symm)

variable {P : Prestack k} [HasShift (hoFunctor.obj (QCoh P : SSet.{u + 1})) ℤ]
  [Preadditive (hoFunctor.obj (QCoh P : SSet.{u + 1}))]
  [HasZeroObject (hoFunctor.obj (QCoh P : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh P : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj (QCoh P : SSet.{u + 1}))]
  (φ : SuspensionIso (QCoh P : SSet.{u + 1})
    (shiftFunctor (hoFunctor.obj (QCoh P : SSet.{u + 1})) (1 : ℤ)))
  (hdist : ∀ T : Triangle (hoFunctor.obj (QCoh P : SSet.{u + 1})),
    T ∈ distTriang _ ↔ IsCofiberTriangle φ T)

include hdist in
/-- **Cohomology vanishes above the number of charts.** -/
theorem eq_zero_of_charts (hdiag : HasAffineDiagonal P.proj) {ι : Type*}
    [Fintype ι] {c : ι → (dgPoints P : SSet.{u + 1}) _⦋0⦌} (hc : ∀ i, IsAffineOpenPoint P (c i).1.1)
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) P.proj x) →
      ∃ i, Nonempty (Edge (c i).1.1 x))
    {F : (QCoh P : SSet.{u + 1}) _⦋0⦌} (hF : F ∈ connectiveSheaves P) {n : ℤ}
    (hn : Fintype.card ι ≤ n)
    (f : (hoObj (structureSheaf P) : hoFunctor.obj (QCoh P : SSet.{u + 1})) ⟶ (hoObj F)⟦n⟧) :
    f = 0 := by
  have hT := isEquivalence_toAnimated k
  -- the triangulated homotopy categories, with exact evaluations
  have hSP := isStableCategory_qcoh (k := k) P
  have hM := fun v : (DGAlgebra k) _⦋0⦌ => isStableCategory_underlying_modProj (v := v)
  have := hSP.quasicategory
  have := fun v => (hM v).quasicategory
  choose _ _ _ _ _ χ htri hdistM using fun v => exists_isTriangulated_hoFunctor _ (hM v)
  have := htri
  choose _ hexP using fun y => exists_isTriangulated_of_preservesSmallColimits
    (preservesSmallColimits_underlyingEvaluation P y)
    (hM ((dgPoints.algebra P).app _ y)).exists_zero φ (χ _) hSP.exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh P) fun _ => inferInstance)
    hdist (hdistM _)
  have := hexP
  choose t ht using fun v => exists_tStructure_underlying_modProj (χ v) (hdistM v)
  -- pushforwards from the charts
  have hc' := hc
  choose U hU hmem hinit using hc
  choose G _ hadj hfull hfaith hread using fun i =>
    exists_chart_pushforward hT hdiag (hU i) (hmem i) (hinit i)
  have := hfull
  have := hfaith
  let adj := fun i => (hadj i).some
  let := fun i => (adj i).rightAdjointCommShift ℤ
  let ev := fun y => (hoFunctor.map (underlyingEvaluation P y)).toFunctor
  let R := fun i => (hoFunctor.map (G i)).toFunctor
  let LP : ℤ → ObjectProperty (hoFunctor.obj (QCoh P : SSet.{u + 1})) := fun a X =>
    ∀ y, (t _).IsLE ((ev y).obj X) a
  -- pushing forward from a chart keeps connective sheaves connective
  have hR₀ : ∀ i X, LP 0 X → LP 0 ((R i).obj ((ev (c i)).obj X)) := by
    intro i X hX y
    let b := (underlyingEvaluation P (c i)).app _ X.as.as
    obtain ⟨H, ⟨adjH⟩, hH⟩ := exists_point_pushforward hT hdiag (c i)
    have : (t _).IsLE ((ev y).obj ((hoFunctor.map H).toFunctor.obj ((ev (c i)).obj X))) 0 :=
      ⟨(ht _ 0 ((underlyingEvaluation P y).app _ (H.app _ b))).1.2 fun a n hn =>
        hH b (fun a n hn => (ht _ 0 b).1.1 (hX (c i)).le a n (by omega)) y a n (by omega)⟩
    exact (t _).isLE_of_iso
      ((ev y).mapIso ((adjH.rightAdjointUniq (adj i)).app ((ev (c i)).obj X))) 0
  refine eq_zero_of_jointly_zero_detecting adj ?_ ?_ LP ?_ ?_ ?_ (u := hoObj (structureSheaf P)) ?_
    (a := -n) (by omega) ?_ f
  · exact fun i j X => PerfectStacks.isZero_restriction_pushforward hc'
      (fun i {P' Q} hP' hy hi hQ z hz hzinit => by
        obtain rfl : P' = U i := (eq_setOf_edge (fun _ _ e => hP'.mem_of_edge e) hi).trans
          (eq_setOf_edge (fun _ _ e => (hU i).mem_of_edge e) (hinit i)).symm
        exact hread i hQ hz hzinit) adj i j X
  · exact isZero_of_isZero_evaluation hT hc' hcov
  · exact fun a T hT' h₁ h₂ y => isLE_map_obj₃ (t _) (ev y) hT' (h₁ y) (h₂ y)
  · exact fun a X hX y => by
      have := hX y
      have : (t _).IsLE (((ev y).obj X)⟦(-1 : ℤ)⟧) (a + 1) := (t _).isLE_shift _ a (-1) (a + 1)
      exact (t _).isLE_of_iso (show ((ev y).obj X)⟦(-1 : ℤ)⟧ ≅ (ev y).obj (X⟦(-1 : ℤ)⟧) from
        (((ev y).commShiftIso (-1 : ℤ)).app X).symm) (a + 1)
  · -- a shift moves this to level zero
    intro i a X hX y
    have h := hR₀ i (X⟦a⟧) (fun y => by
      have := hX y
      have : (t _).IsLE (((ev y).obj X)⟦a⟧) 0 := (t _).isLE_shift _ a a 0
      exact (t _).isLE_of_iso (show ((ev y).obj X)⟦a⟧ ≅ (ev y).obj (X⟦a⟧) from
        (((ev y).commShiftIso a).app X).symm) 0) y
    have : (t _).IsLE (((ev y).obj ((R i).obj ((ev (c i)).obj X)))⟦a⟧) 0 :=
      (t _).isLE_of_iso
        (show (ev y).obj ((R i).obj ((ev (c i)).obj (X⟦a⟧))) ≅ _ from
          (ev y).mapIso ((ev (c i) ⋙ R i).commShiftIso a |>.app X) ≪≫
            ((ev y).commShiftIso a).app _) 0
    exact (t _).isLE_of_shift ((ev y).obj ((R i).obj ((ev (c i)).obj X))) a a 0
  · intro i a ha X hX g
    refine eq_zero_of_unitSection (x := (underlyingEvaluation P (c i)).app _ (structureSheaf P))
      (y := (underlyingEvaluation P (c i)).app _ X.as.as) ?_ ?_ g
    · exact evaluation_structureSheaf P (c i)
    · exact fun b => (ht _ a ((underlyingEvaluation P (c i)).app _ X.as.as)).1.1 (hX (c i)).le b 0
        (by omega)
  · intro y
    have : (t _).IsLE ((ev y).obj (hoObj F)) 0 :=
      ⟨(ht _ 0 ((underlyingEvaluation P y).app _ F)).1.2 fun a m hm => hF y a m (by omega)⟩
    have : (t _).IsLE (((ev y).obj (hoObj F))⟦n⟧) (-n) := (t _).isLE_shift _ 0 n (-n)
    exact (t _).isLE_of_iso (show ((ev y).obj (hoObj F))⟦n⟧ ≅ (ev y).obj ((hoObj F)⟦n⟧) from
      (((ev y).commShiftIso n).app (hoObj F)).symm) (-n)

end DerivedGeometry.Prestack

end
