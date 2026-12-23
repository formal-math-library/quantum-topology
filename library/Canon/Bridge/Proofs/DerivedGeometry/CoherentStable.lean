import Canon.Bridge.Proofs.DerivedGeometry.ModuleTStructure
import Canon.Bridge.Proofs.DerivedGeometry.SupportedCoherentStable
import Canon.DerivedGeometry.SchemeAlmostFiniteType
import Canon.Lemmas.DerivedGeometry.DGModule.CellQuotientHomology
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract

/-!
# Coherent sheaves form a stable infinity-category

In a null pushout square of modules the homology of each of the outer corners vanishes where that
of the other two does in the same and the adjacent degree.  So one bound on the degrees for all
affine opens passes to cofibres and fibres of quasi-coherent sheaves, as finite generation does
over Noetherian rings: the coherent sheaves on a prestack locally almost of finite type form a
stable full subcategory.

## Main results

* `DerivedGeometry.Prestack.isNoetherianRing_zeroHomology_of_isAffineOpenPoint`
* `DerivedGeometry.Prestack.isStableCategory_isExact_coherentSheaves`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

attribute [local instance 2000] Preorder.smallCategory

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

section

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- A property of the homology of modules holds of an object isomorphic to a module exactly when
it holds of that module. -/
theorem forall_tupleOf_iff_of_iso {x : (moduleCategory R) _⦋0⦌} {M : SemifreeModule R.1.obj}
    (e : hoObj x ≅ hoObj (moduleObject R M)) (P : ∀ {A : DGAlgCat.{u} k}, DGModule A → Prop)
    (hP : ∀ {A : DGAlgCat.{u} k} {M N : DGModule A} (g : M ⟶ N) (h : N ⟶ M),
      (∀ n, ∀ z ∈ M.cycles n, h.toLinearMap (g.toLinearMap z) - z ∈ M.boundaries n) →
        P N → P M) :
    (∀ a, P ((tupleOf ((moduleCategoryIncl R).app _ x)).obj a).toDGModule) ↔ P M.toDGModule := by
  constructor
  · intro h
    have h' := forall_tupleOf_of_retract (v := algebraVertex R) (x := moduleObject R M) (y := x)
      ⟨e.inv, e.hom, e.inv_hom_id⟩ P hP h
    rw [show tupleOf (moduleObject R M).1.1 = _ from tupleOf_moduleCategoryIncl R
      (moduleObject R M),
      moduleOf_moduleObject] at h'
    exact h' (⟨0, Nat.one_pos⟩ : Fin 1)
  · intro h
    refine forall_tupleOf_of_retract (v := algebraVertex R) (x := x) (y := moduleObject R M)
      ⟨e.hom, e.inv, e.hom_inv_id⟩ P hP ?_
    rw [show tupleOf (moduleObject R M).1.1 = _ from tupleOf_moduleCategoryIncl R
      (moduleObject R M),
      moduleOf_moduleObject]
    exact fun _ => h

end

section

variable {v : (DGAlgebra k) _⦋0⦌}

/-- The entries of a zero object have no homology and are coherent. -/
theorem homologyVanishes_and_isCoherent_of_isZeroVertex
    {x : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌}
    (hx : IsZeroVertex (underlying (modProj v) : SSet.{u + 1}) x) :
    (∀ a n, ((tupleOf x.1.1).obj a).toDGModule.HomologyVanishes n) ∧
      ∀ a, ((tupleOf x.1.1).obj a).toDGModule.IsCoherent := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  have := quasicategory_moduleCategory R
  let Z : SemifreeModule R.1.obj :=
    SemifreeModule.sigma fun j : PEmpty.{u + 1} => (j.elim : SemifreeModule R.1.obj)
  have : IsEmpty Z.basis := ⟨fun y => (y : Σ _ : PEmpty.{u + 1}, _).1.elim⟩
  have hZ : IsZeroVertex (moduleCategory R) (moduleObject R Z) :=
    toModuleCategory_vertexOf Z ▸ isZeroVertex_app_iso (moduleNerveIso R)
      (isZeroVertex_of_isEmpty (Z := (Z : (semifreeModules R).Obj)) _ rfl)
  obtain ⟨e⟩ := nonempty_iso_of_isZeroVertex (C := moduleCategory R) hx hZ
  have : Subsingleton Z.toDGModule.carrier :=
    inferInstanceAs (Subsingleton (Z.basis →₀ R.1.obj.carrier))
  have hv : ∀ n, Z.toDGModule.HomologyVanishes n := fun n z _ =>
    Subsingleton.elim 0 z ▸ zero_mem _
  refine ⟨fun a n => (forall_tupleOf_iff_of_iso e (fun M => M.HomologyVanishes n)
      (fun g h hg hN => hN.of_maps g h hg)).2 (hv n) a,
    (forall_tupleOf_iff_of_iso e (fun M => M.IsCoherent)
      (fun g h hg hN => hN.of_maps g h hg)).2 ⟨⟨0, 0, fun n _ => hv n⟩, fun n => ?_⟩⟩
  exact ⟨∅, by simp, fun z _ => Subsingleton.elim 0 z ▸ zero_mem _⟩

variable {z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (underlying (modProj v) : SSet.{u + 1})}
  (hz : IsZeroVertex (underlying (modProj v) : SSet.{u + 1})
    (z.app _ (unitSquareVertex 0 1)))
  (hpo : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))

include hz hpo

/-- The homology of a cofibre vanishes where that of the target does and that of the source does
one degree lower. -/
theorem homologyVanishes_of_isPushoutSquare_fibre {n : ℤ}
    (h₀ : ∀ a, ((tupleOf (z.app _ (unitSquareVertex 0 0)).1.1).obj a).toDGModule.HomologyVanishes
      (n - 1))
    (h₁ : ∀ a, ((tupleOf (z.app _ (unitSquareVertex 1 0)).1.1).obj a).toDGModule.HomologyVanishes
      n) :
    ∀ a, ((tupleOf (z.app _ (unitSquareVertex 1 1)).1.1).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  obtain ⟨L, K, P, i, q, h, e, hq, ⟨eL⟩, ⟨eK⟩, ⟨eP⟩⟩ :=
    exists_cellQuotient_of_isPushoutSquare (R := R) hz hpo
  have hL := (forall_tupleOf_iff_of_iso eL (fun M => M.HomologyVanishes (n - 1))
    (fun g g' hg hN => hN.of_maps g g' hg)).1 h₀
  have hK := (forall_tupleOf_iff_of_iso eK (fun M => M.HomologyVanishes n)
    (fun g g' hg hN => hN.of_maps g g' hg)).1 h₁
  exact (forall_tupleOf_iff_of_iso eP (fun M => M.HomologyVanishes n)
    (fun g g' hg hN => hN.of_maps g g' hg)).2 (hq.homologyVanishes_of_bijOn
      (fun y hy => ⟨0, zero_mem _, by simpa using neg_mem (hK hy)⟩) fun x hx _ => hL hx)

/-- The homology of a fibre vanishes where that of the source does and that of the target does
one degree higher. -/
theorem homologyVanishes_source_of_isPushoutSquare_fibre {n : ℤ}
    (h₀ : ∀ a, ((tupleOf (z.app _ (unitSquareVertex 1 0)).1.1).obj a).toDGModule.HomologyVanishes
      n)
    (h₁ : ∀ a, ((tupleOf (z.app _ (unitSquareVertex 1 1)).1.1).obj a).toDGModule.HomologyVanishes
      (n + 1)) :
    ∀ a, ((tupleOf (z.app _ (unitSquareVertex 0 0)).1.1).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  obtain ⟨L, K, P, i, q, h, e, hq, ⟨eL⟩, ⟨eK⟩, ⟨eP⟩⟩ :=
    exists_cellQuotient_of_isPushoutSquare (R := R) hz hpo
  have hK := (forall_tupleOf_iff_of_iso eK (fun M => M.HomologyVanishes n)
    (fun g g' hg hN => hN.of_maps g g' hg)).1 h₀
  have hP := (forall_tupleOf_iff_of_iso eP (fun M => M.HomologyVanishes (n + 1))
    (fun g g' hg hN => hN.of_maps g g' hg)).1 h₁
  obtain ⟨s, j, hsj⟩ := hq.exists_retract_cone_proj
  exact (forall_tupleOf_iff_of_iso eL (fun M => M.HomologyVanishes n)
    (fun g g' hg hN => hN.of_maps g g' hg)).2
      (DGModule.HomologyVanishes.of_retract (add_neg_cancel (1 : ℤ)) s j hsj
        (SemifreeModule.homologyVanishes_cone q (by rwa [add_sub_cancel_right]) hP))

variable [IsNoetherianRing (CommDGAlgCat.zeroHomology (algebraOf v).1)]

/-- Cofibres of coherent modules are coherent. -/
theorem isCoherent_of_isPushoutSquare_fibre
    (h₀ : ∀ a, ((tupleOf (z.app _ (unitSquareVertex 0 0)).1.1).obj a).toDGModule.IsCoherent)
    (h₁ : ∀ a, ((tupleOf (z.app _ (unitSquareVertex 1 0)).1.1).obj a).toDGModule.IsCoherent) :
    ∀ a, ((tupleOf (z.app _ (unitSquareVertex 1 1)).1.1).obj a).toDGModule.IsCoherent := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  have : IsNoetherianRing (CommDGAlgCat.zeroHomology R.1) := ‹_›
  obtain ⟨L, K, P, i, q, h, e, hq, ⟨eL⟩, ⟨eK⟩, ⟨eP⟩⟩ :=
    exists_cellQuotient_of_isPushoutSquare (R := R) hz hpo
  have hL := (forall_tupleOf_iff_of_iso eL (fun M => M.IsCoherent)
    (fun g g' hg hN => hN.of_maps g g' hg)).1 h₀
  have hK := (forall_tupleOf_iff_of_iso eK (fun M => M.IsCoherent)
    (fun g g' hg hN => hN.of_maps g g' hg)).1 h₁
  exact (forall_tupleOf_iff_of_iso eP (fun M => M.IsCoherent)
    (fun g g' hg hN => hN.of_maps g g' hg)).2 (hq.isCoherent hL hK)

/-- Fibres of coherent modules are coherent. -/
theorem isCoherent_source_of_isPushoutSquare_fibre
    (h₀ : ∀ a, ((tupleOf (z.app _ (unitSquareVertex 1 0)).1.1).obj a).toDGModule.IsCoherent)
    (h₁ : ∀ a, ((tupleOf (z.app _ (unitSquareVertex 1 1)).1.1).obj a).toDGModule.IsCoherent) :
    ∀ a, ((tupleOf (z.app _ (unitSquareVertex 0 0)).1.1).obj a).toDGModule.IsCoherent := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  have : IsNoetherianRing (CommDGAlgCat.zeroHomology R.1) := ‹_›
  obtain ⟨L, K, P, i, q, h, e, hq, ⟨eL⟩, ⟨eK⟩, ⟨eP⟩⟩ :=
    exists_cellQuotient_of_isPushoutSquare (R := R) hz hpo
  have hK := (forall_tupleOf_iff_of_iso eK (fun M => M.IsCoherent)
    (fun g g' hg hN => hN.of_maps g g' hg)).1 h₀
  have hP := (forall_tupleOf_iff_of_iso eP (fun M => M.IsCoherent)
    (fun g g' hg hN => hN.of_maps g g' hg)).1 h₁
  exact (forall_tupleOf_iff_of_iso eL (fun M => M.IsCoherent)
    (fun g g' hg hN => hN.of_maps g g' hg)).2 (hq.isCoherent_source hK hP)

end

namespace Prestack

variable {Y : Prestack k}

/-- The algebras of the affine opens of a prestack locally almost of finite type have Noetherian
homology in degree zero. -/
theorem isNoetherianRing_zeroHomology_of_isAffineOpenPoint
    (hY : ∀ y, IsAffineOpenPoint Y y → animatedAlgebras.IsAlmostFiniteType (Y.proj.app _ y))
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (hy : IsAffineOpenPoint Y y.1.1) :
    IsNoetherianRing (CommDGAlgCat.zeroHomology
      (algebraOf ((dgPoints.algebra Y).app _ y)).1) := by
  have h := (hY y.1.1 hy).1
  rw [show Y.proj.app _ y.1.1 = (toAnimated k).app _ y.1.2 from y.2] at h
  have : Algebra.FiniteType k (simplexAlgebra y.1.2 (0 : Fin 1)).1.zeroHomology :=
    h.equiv (zeroHomologyEquiv y.1.2 (0 : Fin 1)).symm
  exact Algebra.FiniteType.isNoetherianRing k
    (simplexAlgebra y.1.2 (0 : Fin 1)).1.zeroHomology

/-- **The coherent sheaves form a stable infinity-category with exact inclusion**, on a prestack
locally almost of finite type whose quasi-coherent sheaves form one with colimits detected by the
evaluations. -/
theorem isStableCategory_isExact_coherentSheaves
    (hY : ∀ y, IsAffineOpenPoint Y y → animatedAlgebras.IsAlmostFiniteType (Y.proj.app _ y))
    (hS : IsStableCategory (QCoh Y : SSet.{u + 1}))
    (hdet : ∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n))
      (d : K ⊗ Δ[1] ⟶ (QCoh Y : SSet.{u + 1})) (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌),
      ι₁ ≫ d = const x → (InfinityCat.IsColimitCocone d x ↔
        ∀ y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
          InfinityCat.IsColimitCocone (d ≫ underlyingEvaluation Y y)
            ((underlyingEvaluation Y y).app _ x))) :
    IsStableCategory (coherentSheaves Y : SSet.{u + 1}) ∧
      SSet.IsRightExact (coherentSheavesIncl Y) ∧ SSet.IsLeftExact (coherentSheavesIncl Y) := by
  have := hS.quasicategory
  have h₀ : ∃ v ∈ coherentObjects Y, IsZeroVertex _ v := by
    obtain ⟨x, hx⟩ := hS.exists_zero
    have h := fun y => homologyVanishes_and_isCoherent_of_isZeroVertex
      (v := (dgPoints.algebra Y).app _ y) (isZeroVertex_underlyingEvaluation hS hdet hx y)
    exact ⟨x, ⟨⟨0, 0, fun y _ a n _ => (h y).1 a n⟩, fun y _ a => ((h y).2 a).2⟩, hx⟩
  have hiso : ∀ {F G : (QCoh Y : SSet.{u + 1}) _⦋0⦌}, (hoObj F ≅ hoObj G) →
      F ∈ coherentObjects Y → G ∈ coherentObjects Y :=
    fun e h => mem_coherentObjects_of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩ h
  have hcof : ∀ z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (QCoh Y : SSet.{u + 1}),
      IsZeroVertex _ (z.app _ (unitSquareVertex 0 1)) →
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 0 0) ∈ coherentObjects Y →
      z.app _ (unitSquareVertex 1 0) ∈ coherentObjects Y →
      z.app _ (unitSquareVertex 1 1) ∈ coherentObjects Y := by
    rintro z hz hp ⟨⟨b, c, hb⟩, hc⟩ ⟨⟨b', c', hb'⟩, hc'⟩
    refine ⟨⟨min b' (b + 1), max c' (c + 1), fun y hy a n hn => ?_⟩, fun y hy => ?_⟩
    · exact homologyVanishes_of_isPushoutSquare_fibre (v := (dgPoints.algebra Y).app _ y)
        (z := z ≫ underlyingEvaluation Y y) (isZeroVertex_underlyingEvaluation hS hdet hz y)
        (isPushoutSquare_underlyingEvaluation hS hdet hp y)
        (fun a => hb y hy a (n - 1) (by omega)) (fun a => hb' y hy a n (by omega)) a
    · have := isNoetherianRing_zeroHomology_of_isAffineOpenPoint hY y hy
      exact fun a => (isCoherent_of_isPushoutSquare_fibre (v := (dgPoints.algebra Y).app _ y)
        (z := z ≫ underlyingEvaluation Y y) (isZeroVertex_underlyingEvaluation hS hdet hz y)
        (isPushoutSquare_underlyingEvaluation hS hdet hp y)
        (fun a => ⟨⟨b, c, hb y hy a⟩, hc y hy a⟩) (fun a => ⟨⟨b', c', hb' y hy a⟩, hc' y hy a⟩) a).2
  have hfib : ∀ z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (QCoh Y : SSet.{u + 1}),
      IsZeroVertex _ (z.app _ (unitSquareVertex 0 1)) →
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 1 0) ∈ coherentObjects Y →
      z.app _ (unitSquareVertex 1 1) ∈ coherentObjects Y →
      z.app _ (unitSquareVertex 0 0) ∈ coherentObjects Y := by
    rintro z hz hp ⟨⟨b, c, hb⟩, hc⟩ ⟨⟨b', c', hb'⟩, hc'⟩
    have hp' := (isPullbackSquare_iff_isPushoutSquare hS z hz).1 hp
    refine ⟨⟨min b (b' - 1), max c (c' - 1), fun y hy a n hn => ?_⟩, fun y hy => ?_⟩
    · exact homologyVanishes_source_of_isPushoutSquare_fibre (v := (dgPoints.algebra Y).app _ y)
        (z := z ≫ underlyingEvaluation Y y) (isZeroVertex_underlyingEvaluation hS hdet hz y)
        (isPushoutSquare_underlyingEvaluation hS hdet hp' y)
        (fun a => hb y hy a n (by omega)) (fun a => hb' y hy a (n + 1) (by omega)) a
    · have := isNoetherianRing_zeroHomology_of_isAffineOpenPoint hY y hy
      exact fun a => (isCoherent_source_of_isPushoutSquare_fibre (v := (dgPoints.algebra Y).app _ y)
        (z := z ≫ underlyingEvaluation Y y) (isZeroVertex_underlyingEvaluation hS hdet hz y)
        (isPushoutSquare_underlyingEvaluation hS hdet hp' y)
        (fun a => ⟨⟨b, c, hb y hy a⟩, hc y hy a⟩) (fun a => ⟨⟨b', c', hb' y hy a⟩, hc' y hy a⟩) a).2
  exact ⟨InfinityCat.isStableCategory_fullSubcomplex hS h₀ hiso hcof hfib,
    InfinityCat.isExact_fullSubcomplex_ι hS h₀ hiso hcof hfib⟩

end Prestack

end DerivedGeometry
