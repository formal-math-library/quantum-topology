import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CoherentGenerationInputs
import Canon.Lemmas.DerivedGeometry.IndCoherent.ClassicalSmooth

/-!
# Compact modules are bounded below with finite homology

Over an algebra with Noetherian `H₀` and finitely generated homology in each degree, a module is
called bounded below with finite homology when its homology vanishes in low degrees and is finitely
generated in each.  These modules form a thick triangulated subcategory that contains the algebra,
so it contains every compact module; in particular the values of a compact sheaf at the charts of
a scheme almost of finite type are such.

See more: Lurie, *Higher algebra*, Proposition 7.2.4.17.

## Main results

* `DerivedGeometry.isTriangulated_boundedBelowFiniteValues`;
* `DerivedGeometry.Prestack.boundedBelowFiniteValues_evaluation_of_compact`.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite InfinityFoundations
  InfinityCat
open scoped ZeroObject
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums prop_of_factorsFiniteSums)

noncomputable section

namespace DerivedGeometry

namespace SemifreeModule

/-- The algebra as a semifree module has finitely generated homology where the algebra has. -/
theorem hasFiniteHomology_unit {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {n : ℤ}
    (hA : (DGModule.self R.obj).HasFiniteHomology n) :
    (unit R.obj).toDGModule.HasFiniteHomology n := by
  classical
  obtain ⟨s, hs, hgen⟩ := hA
  let f : (DGModule.self R.obj).carrier →+ (unit R.obj).toDGModule.carrier :=
    Finsupp.singleAddHom (M := R.obj.carrier) PUnit.unit.{u + 1}
  refine ⟨s.image f, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact ⟨single_mem_deg_unit (hs ha).1,
      (unit_d_single a).trans ((congrArg _ (hs ha).2).trans (Finsupp.single_zero _))⟩
  · change PUnit.{u + 1} →₀ R.obj.carrier at x
    have e : x = Finsupp.single PUnit.unit (x PUnit.unit) := Finsupp.unique_single x
    have hd := (unit_d_single (x PUnit.unit)).symm.trans ((congrArg _ e.symm).trans hx.2)
    have ha : x PUnit.unit ∈ (DGModule.self R.obj).cycles n :=
      ⟨mem_deg_unit_iff.1 hx.1, Finsupp.single_injective _ (hd.trans (Finsupp.single_zero _).symm)⟩
    let W : AddSubgroup (DGModule.self R.obj).carrier :=
      AddSubgroup.comap f ((unit R.obj).toDGModule.zeroSpan (s.image f) ⊔
        (unit R.obj).toDGModule.boundaries n)
    have hle : (DGModule.self R.obj).zeroSpan s ⊔ (DGModule.self R.obj).boundaries n ≤ W := by
      refine sup_le ((AddSubgroup.closure_le _).2 ?_) fun b hb => ?_
      · rintro _ ⟨c, hc, hc', b, hb, rfl⟩
        refine AddSubgroup.mem_sup_left (AddSubgroup.subset_closure
          ⟨c, hc, hc', f b, Finset.mem_image_of_mem _ hb, ?_⟩)
        exact Finsupp.smul_single c PUnit.unit b
      · obtain ⟨w, hw, rfl⟩ := hb
        exact AddSubgroup.mem_sup_right ⟨f w, single_mem_deg_unit hw, unit_d_single w⟩
    rw [e]
    exact hle (hgen ha)

end SemifreeModule

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- Vanishing homology is finitely generated. -/
theorem DGModule.HomologyVanishes.hasFiniteHomology {A : DGAlgCat.{u} k} {M : DGModule A} {n : ℤ}
    (h : M.HomologyVanishes n) : M.HasFiniteHomology n :=
  ⟨∅, by simp, h.trans le_sup_right⟩

variable (v : (DGAlgebra k) _⦋0⦌)

/-- The modules over a vertex with entries bounded below and with finitely generated homology in
each degree. -/
def boundedBelowFiniteValues :
    ObjectProperty (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) :=
  fun X => (∃ b : ℤ, ∀ a n, n < b →
      ((tupleOf X.as.as.1.1).obj a).toDGModule.HomologyVanishes n) ∧
    ∀ a n, ((tupleOf X.as.as.1.1).obj a).toDGModule.HasFiniteHomology n

variable {v}

/-- The property does not depend on the object in its isomorphism class, nor on retracts. -/
theorem isStableUnderRetracts_boundedBelowFiniteValues :
    (boundedBelowFiniteValues v).IsStableUnderRetracts := by
  refine ⟨fun {X Y} r hY => ?_⟩
  obtain ⟨⟨b, hb⟩, hfin⟩ := hY
  exact ⟨⟨b, fun a n hn => forall_tupleOf_of_retract (x := X.as.as) (y := Y.as.as) r
      (fun M => M.HomologyVanishes n) (fun g h hgh hN => hN.of_maps g h hgh)
      (fun a' => hb a' n hn) a⟩,
    fun a n => forall_tupleOf_of_retract (x := X.as.as) (y := Y.as.as) r
      (fun M => M.HasFiniteHomology n) (fun g h hgh hN => hN.of_maps g h hgh)
      (fun a' => hfin a' n) a⟩

/-- An object isomorphic to a bounded below module with finite homology is one. -/
theorem isClosedUnderIsomorphisms_boundedBelowFiniteValues :
    (boundedBelowFiniteValues v).IsClosedUnderIsomorphisms :=
  ⟨fun e hX => isStableUnderRetracts_boundedBelowFiniteValues.of_retract
    ⟨e.inv, e.hom, e.inv_hom_id⟩ hX⟩

section

variable [IsNoetherianRing (CommDGAlgCat.zeroHomology (algebraOf v).1)]
  {z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (underlying (modProj v) : SSet.{u + 1})}
  (hz : IsZeroVertex (underlying (modProj v) : SSet.{u + 1}) (z.app _ (unitSquareVertex 0 1)))
  (hpo : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))

include hz hpo

/-- The homology of a cofibre is finitely generated where that of the target is and that of the
source is one degree lower. -/
theorem hasFiniteHomology_of_isPushoutSquare_fibre {n : ℤ}
    (h₀ : ∀ a, ((tupleOf (z.app _ (unitSquareVertex 0 0)).1.1).obj a).toDGModule.HasFiniteHomology
      (n - 1))
    (h₁ : ∀ a, ((tupleOf (z.app _ (unitSquareVertex 1 0)).1.1).obj a).toDGModule.HasFiniteHomology
      n) :
    ∀ a, ((tupleOf (z.app _ (unitSquareVertex 1 1)).1.1).obj a).toDGModule.HasFiniteHomology n := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  have : IsNoetherianRing (CommDGAlgCat.zeroHomology R.1) := ‹_›
  obtain ⟨L, K, P, i, q, h, e, hq, ⟨eL⟩, ⟨eK⟩, ⟨eP⟩⟩ :=
    exists_cellQuotient_of_isPushoutSquare (R := R) hz hpo
  have hL := (forall_tupleOf_iff_of_iso eL (fun M => M.HasFiniteHomology (n - 1))
    (fun g g' hg hN => hN.of_maps g g' hg)).1 h₀
  have hK := (forall_tupleOf_iff_of_iso eK (fun M => M.HasFiniteHomology n)
    (fun g g' hg hN => hN.of_maps g g' hg)).1 h₁
  obtain ⟨s, j, hsj⟩ := hq.exists_retract_cone
  refine (forall_tupleOf_iff_of_iso eP (fun M => M.HasFiniteHomology n)
    (fun g g' hg hN => hN.of_maps g g' hg)).2 ?_
  refine DGModule.HasFiniteHomology.of_retract (add_zero 0)
    ⟨_, SemifreeModule.toAddMonoidHom_mem_homCycles s⟩
    ⟨_, SemifreeModule.toAddMonoidHom_mem_homCycles j⟩
    ((DGModule.homComp_homClass _ _ _).trans
      (congrArg DGModule.homClass (Subtype.ext (AddMonoidHom.ext fun x =>
        congrArg (fun f => DGModule.Hom.toLinearMap f x) hsj)))) ?_
  rw [add_zero]
  exact SemifreeModule.hasFiniteHomology_cone i hL hK

/-- The homology of a fibre is finitely generated where that of the source is and that of the
target is one degree higher. -/
theorem hasFiniteHomology_source_of_isPushoutSquare_fibre {n : ℤ}
    (h₀ : ∀ a, ((tupleOf (z.app _ (unitSquareVertex 1 0)).1.1).obj a).toDGModule.HasFiniteHomology
      n)
    (h₁ : ∀ a, ((tupleOf (z.app _ (unitSquareVertex 1 1)).1.1).obj a).toDGModule.HasFiniteHomology
      (n + 1)) :
    ∀ a, ((tupleOf (z.app _ (unitSquareVertex 0 0)).1.1).obj a).toDGModule.HasFiniteHomology n := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  have : IsNoetherianRing (CommDGAlgCat.zeroHomology R.1) := ‹_›
  obtain ⟨L, K, P, i, q, h, e, hq, ⟨eL⟩, ⟨eK⟩, ⟨eP⟩⟩ :=
    exists_cellQuotient_of_isPushoutSquare (R := R) hz hpo
  have hK := (forall_tupleOf_iff_of_iso eK (fun M => M.HasFiniteHomology n)
    (fun g g' hg hN => hN.of_maps g g' hg)).1 h₀
  have hP := (forall_tupleOf_iff_of_iso eP (fun M => M.HasFiniteHomology (n + 1))
    (fun g g' hg hN => hN.of_maps g g' hg)).1 h₁
  obtain ⟨s, j, hsj⟩ := hq.exists_retract_cone_proj
  exact (forall_tupleOf_iff_of_iso eL (fun M => M.HasFiniteHomology n)
    (fun g g' hg hN => hN.of_maps g g' hg)).2
      (DGModule.HasFiniteHomology.of_retract (add_neg_cancel (1 : ℤ)) s j hsj
        (SemifreeModule.hasFiniteHomology_cone q (by rwa [add_sub_cancel_right]) hP))

end

section Triangle

variable [HasShift (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) ℤ]
  [Preadditive (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
  [HasZeroObject (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
  {φ : SuspensionIso (underlying (modProj v) : SSet.{u + 1})
    (shiftFunctor (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) (1 : ℤ))}
  (hdist : ∀ T : Triangle (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})),
    T ∈ distTriang _ ↔ IsCofiberTriangle φ T)

include hdist

omit [CharZero k] in
/-- A triangle of modules over a vertex is, corner by corner, a null pushout square. -/
theorem exists_square_of_distTriang
    {T : Triangle (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))}
    (hT : T ∈ distTriang _) :
    ∃ z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (underlying (modProj v) : SSet.{u + 1}),
      IsZeroVertex (underlying (modProj v) : SSet.{u + 1}) (z.app _ (unitSquareVertex 0 1)) ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
      Nonempty (T.obj₁ ≅ hoObj (z.app _ (unitSquareVertex 0 0))) ∧
      Nonempty (T.obj₂ ≅ hoObj (z.app _ (unitSquareVertex 1 0))) ∧
      Nonempty (T.obj₃ ≅ hoObj (z.app _ (unitSquareVertex 1 1))) := by
  obtain ⟨D, hD, ⟨e⟩⟩ := (hdist T).1 hT
  have hv : ∀ a b, (cofiberShapeSquare D 2).app _ (unitSquareVertex a b) =
      D.app _ (cofiberShapeVertex a.castSucc b) := fun a b => by
    refine congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => ?_) rfl)
    fin_cases a <;> rfl
  exact ⟨cofiberShapeSquare D 2, (congrArg (IsZeroVertex _) (hv 0 1)).mpr hD.isZero_lower,
    hD.isPushout_left, ⟨Triangle.π₁.mapIso e ≪≫ eqToIso (congrArg hoObj (hv 0 0).symm)⟩,
    ⟨Triangle.π₂.mapIso e ≪≫ eqToIso (congrArg hoObj (hv 1 0).symm)⟩,
    ⟨Triangle.π₃.mapIso e ≪≫ eqToIso (congrArg hoObj (hv 1 1).symm)⟩⟩

/-- The cofibre of a map of bounded below modules with finite homology is one, and so is the
fibre. -/
theorem boundedBelowFiniteValues_of_distTriang
    [IsNoetherianRing (CommDGAlgCat.zeroHomology (algebraOf v).1)]
    {T : Triangle (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))}
    (hT : T ∈ distTriang _) :
    (boundedBelowFiniteValues v T.obj₁ → boundedBelowFiniteValues v T.obj₂ →
      boundedBelowFiniteValues v T.obj₃) ∧
    (boundedBelowFiniteValues v T.obj₂ → boundedBelowFiniteValues v T.obj₃ →
      boundedBelowFiniteValues v T.obj₁) := by
  obtain ⟨z, hz, hpo, ⟨i₁⟩, ⟨i₂⟩, ⟨i₃⟩⟩ := exists_square_of_distTriang hdist hT
  let P := boundedBelowFiniteValues v
  have := isClosedUnderIsomorphisms_boundedBelowFiniteValues (v := v)
  refine ⟨fun h₁ h₂ => P.prop_of_iso i₃.symm ?_, fun h₂ h₃ => P.prop_of_iso i₁.symm ?_⟩
  · obtain ⟨⟨b, hb⟩, hf⟩ := P.prop_of_iso i₁ h₁
    obtain ⟨⟨b', hb'⟩, hf'⟩ := P.prop_of_iso i₂ h₂
    exact ⟨⟨min b b', fun a n hn => homologyVanishes_of_isPushoutSquare_fibre hz hpo
        (fun a => hb a _ (by omega)) (fun a => hb' a _ (by omega)) a⟩,
      fun a n => hasFiniteHomology_of_isPushoutSquare_fibre hz hpo (fun a => hf a _)
        (fun a => hf' a _) a⟩
  · obtain ⟨⟨b, hb⟩, hf⟩ := P.prop_of_iso i₂ h₂
    obtain ⟨⟨b', hb'⟩, hf'⟩ := P.prop_of_iso i₃ h₃
    exact ⟨⟨min b (b' - 1), fun a n hn => homologyVanishes_source_of_isPushoutSquare_fibre hz hpo
        (fun a => hb a _ (by omega)) (fun a => hb' a _ (by omega)) a⟩,
      fun a n => hasFiniteHomology_source_of_isPushoutSquare_fibre hz hpo (fun a => hf a _)
        (fun a => hf' a _) a⟩

/-- **The bounded below modules with finite homology form a triangulated subcategory.** -/
theorem isTriangulated_boundedBelowFiniteValues
    [IsNoetherianRing (CommDGAlgCat.zeroHomology (algebraOf v).1)] :
    (boundedBelowFiniteValues v).IsTriangulated := by
  have hM := isStableCategory_underlying_modProj (v := v)
  have := hM.quasicategory
  have := isClosedUnderIsomorphisms_boundedBelowFiniteValues (v := v)
  let P := boundedBelowFiniteValues v
  obtain ⟨z, hz⟩ := hM.exists_zero
  have h0 : P.ContainsZero :=
    ⟨⟨hoObj z, isZero_hoObj_of_isZeroVertex hz,
      ⟨0, fun a n _ => (homologyVanishes_and_isCoherent_of_isZeroVertex hz).1 a n⟩,
      fun a n => ((homologyVanishes_and_isCoherent_of_isZeroVertex hz).2 a).2 n⟩⟩
  have h₀ : P (0 : hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})) :=
    P.prop_of_isZero (isZero_zero _)
  have hsucc : ∀ X, P (X⟦(1 : ℤ)⟧) ↔ P X := fun X => by
    have hT := rot_of_distTriang _ (contractible_distinguished X)
    exact ⟨fun h => (boundedBelowFiniteValues_of_distTriang hdist hT).2 h₀ h,
      fun h => (boundedBelowFiniteValues_of_distTriang hdist hT).1 h h₀⟩
  have hshift : ∀ (n : ℤ) X, P X → P (X⟦n⟧) := fun n => by
    induction n using Int.induction_on with
    | zero => exact fun X hX => P.prop_of_iso ((shiftFunctorZero _ ℤ).app X).symm hX
    | succ n ih =>
      exact fun X hX => P.prop_of_iso ((shiftFunctorAdd' _ (n : ℤ) 1 _ rfl).app X).symm
        ((hsucc _).2 (ih X hX))
    | pred n ih =>
      exact fun X hX => (hsucc _).1 (P.prop_of_iso
        ((shiftFunctorAdd' _ (-(n : ℤ) - 1) 1 (-(n : ℤ)) (by omega)).app X) (ih X hX))
  have : P.IsStableUnderShift ℤ := ⟨fun n => ⟨fun X hX => hshift n X hX⟩⟩
  have : P.IsTriangulatedClosed₃ :=
    .mk' fun T hT => (boundedBelowFiniteValues_of_distTriang hdist hT).1
  have : P.IsTriangulatedClosed₂ := .of_isTriangulatedClosed₃
  exact { exists_zero := h0.exists_zero }

/-- The compact modules are bounded below with finite homology, if the algebra has finitely
generated homology in each degree. -/
theorem boundedBelowFiniteValues_of_compact
    [IsNoetherianRing (CommDGAlgCat.zeroHomology (algebraOf v).1)]
    [CategoryTheory.IsTriangulated (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
    [HasCoproducts.{u} (hoFunctor.obj (underlying (modProj v) : SSet.{u + 1}))]
    (hself : ∀ n, (DGModule.self (algebraOf v).1.obj).HasFiniteHomology n)
    {X : hoFunctor.obj (underlying (modProj v) : SSet.{u + 1})}
    (hX : factorsFiniteSums.{u} _ X) : boundedBelowFiniteValues v X := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  let : Preadditive (hoFunctor.obj (moduleCategory R)) := ‹_›
  have := locallySmall_underlying_modProj (algebraVertex R)
  have := isTriangulated_boundedBelowFiniteValues hdist
  have := isClosedUnderIsomorphisms_boundedBelowFiniteValues (v := algebraVertex R)
  have := isStableUnderRetracts_boundedBelowFiniteValues (v := algebraVertex R)
  let U := (SemifreeModule.unit R.1.obj).shift 0
  obtain ⟨i, r, hri, -⟩ := SemifreeModule.exists_shiftCycles (SemifreeModule.unit R.1.obj) 0
  have hU : boundedBelowFiniteValues (algebraVertex R) (hoObj (moduleObject R U)) := by
    have key : ∀ P : ∀ {A : DGAlgCat.{u} k}, DGModule A → Prop,
        P U.toDGModule → ∀ a, P ((tupleOf (moduleObject R U).1.1).obj a).toDGModule := fun P h => by
      rw [show tupleOf (moduleObject R U).1.1 = _ from
        tupleOf_moduleCategoryIncl R (moduleObject R U), moduleOf_moduleObject]
      exact fun _ => h
    refine ⟨⟨0, fun a n hn => key (fun M => M.HomologyVanishes n) ?_ a⟩, fun a n =>
      key (fun M => M.HasFiniteHomology n) ?_ a⟩
    · refine DGModule.HomologyVanishes.of_retract (neg_add_cancel (0 : ℤ)) i r
        ((DGModule.homComp_homClass _ _ _).trans (congrArg DGModule.homClass
          (Subtype.ext (AddMonoidHom.ext hri)))) ?_
      refine (SemifreeModule.homologyVanishes_unit_iff _).2 fun x hx _ => ?_
      obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree R.2
      exact ⟨0, zero_mem _, by rw [G.eq_zero_of_neg (by omega) hx, map_zero]⟩
    · exact DGModule.HasFiniteHomology.of_retract (neg_add_cancel (0 : ℤ)) i r
        ((DGModule.homComp_homClass _ _ _).trans (congrArg DGModule.homClass
          (Subtype.ext (AddMonoidHom.ext hri))))
        (SemifreeModule.hasFiniteHomology_unit (hself _))
  exact prop_of_factorsFiniteSums (fun _ : PUnit.{u + 1} => hoObj (moduleObject R U))
    (boundedBelowFiniteValues (algebraVertex R)) (fun _ => factorsFiniteSums_shift_unit R 0)
    (fun _ => hU) (fun b hb => isZero_of_forall_hom_unit_eq_zero φ b fun n f => hb ⟨⟩ n f) hX

end Triangle

namespace Prestack


/-- The value of a compact sheaf at a chart is bounded below with finite homology, if
pushforward from the chart preserves coproducts. -/
theorem boundedBelowFiniteValues_evaluation_of_compact {Z : Prestack k}
    (hZ : ∀ y, IsAffineOpenPoint Z y → animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ y))
    (c : AffineChart Z)
    [Preadditive (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
    [HasCoproducts.{u} (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
    [HasShift (hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra Z).app _ c.1)) : SSet.{u + 1})) ℤ]
    [Preadditive (hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra Z).app _ c.1)) : SSet.{u + 1}))]
    [HasZeroObject (hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra Z).app _ c.1)) : SSet.{u + 1}))]
    [∀ n : ℤ, (shiftFunctor (hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra Z).app _ c.1)) : SSet.{u + 1})) n).Additive]
    [Pretriangulated (hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra Z).app _ c.1)) : SSet.{u + 1}))]
    [CategoryTheory.IsTriangulated (hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra Z).app _ c.1)) : SSet.{u + 1}))]
    [HasCoproducts.{u} (hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra Z).app _ c.1)) : SSet.{u + 1}))]
    {ψ : SuspensionIso (underlying (modProj ((dgPoints.algebra Z).app _ c.1)) : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj
        (underlying (modProj ((dgPoints.algebra Z).app _ c.1)) : SSet.{u + 1})) (1 : ℤ))}
    (hdist' : ∀ T : Triangle (hoFunctor.obj
        (underlying (modProj ((dgPoints.algebra Z).app _ c.1)) : SSet.{u + 1})),
      T ∈ distTriang _ ↔ IsCofiberTriangle ψ T)
    {R : hoFunctor.obj (underlying (modProj ((dgPoints.algebra Z).app _ c.1)) : SSet.{u + 1}) ⥤
      hoFunctor.obj (QCoh Z : SSet.{u + 1})}
    (adj : (hoFunctor.map (underlyingEvaluation Z c.1)).toFunctor ⊣ R) [R.Additive]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) R]
    {X : hoFunctor.obj (QCoh Z : SSet.{u + 1})} (hX : factorsFiniteSums.{u} _ X) :
    boundedBelowFiniteValues _ ((hoFunctor.map (underlyingEvaluation Z c.1)).toFunctor.obj X) :=
  have := isNoetherianRing_zeroHomology_of_isAffineOpenPoint hZ c.1 c.2
  boundedBelowFiniteValues_of_compact hdist' (fun n => c.hasFiniteHomology_self hZ n)
    (factorsFiniteSums_obj adj hX)

end Prestack

end DerivedGeometry

end
