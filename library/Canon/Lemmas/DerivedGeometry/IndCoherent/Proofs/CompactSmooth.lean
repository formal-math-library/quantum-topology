import Canon.Bridge.Proofs.DerivedGeometry.ModulePerfectCompact
import Canon.Lemmas.CategoryTheory.Triangulated.FamilyLocalObjects
import Canon.Lemmas.DerivedGeometry.IndCoherent.ClassicalSmooth
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CyclicExtension
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.TStructure
import Canon.Lemmas.DerivedGeometry.StructureSheafHomology
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.ChartLocality
import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts
import Canon.Lemmas.InfinityCat.Proofs.CompactFiniteSums
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Proofs.AffineOpens

/-!
# Coherent sheaves are compact exactly on classical smooth schemes

Compactness of a quasi-coherent sheaf is local on a finite affine cover, and over an affine the
compact modules are the perfect ones.  So over a classical smooth scheme coherent sheaves are
compact.  Conversely, if they are, and compact sheaves are coherent, the structure sheaf is
coherent and, cyclic discrete modules extending from the members of the cover to coherent sheaves,
those modules are perfect, so the members are classical and smooth, and hence so is the scheme.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 1.3.

## Main results

* `DerivedGeometry.Prestack.isCardinalCompact_of_cover`: compactness is local;
* `DerivedGeometry.Prestack.isCardinalCompact_of_isClassical_of_smooth`: over a classical smooth
  scheme coherent sheaves are compact;
* `DerivedGeometry.Prestack.isClassical_and_exists_smooth_of_compact`: the converse.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  CategoryTheory.Triangulated.CompactThick SSet Simplicial Opposite InfinityCat InfinityFoundations

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A semifree module on finitely many generators is a retract of a finite one. -/
theorem SemifreeModule.isRetractOfFinite_of_finite {A : DGAlgCat.{u} k} (Q : SemifreeModule A)
    [Finite Q.basis] : Q.IsRetractOfFinite :=
  ⟨Q, ‹_›, _, (DGModule.homCycleOfHom (𝟙 Q.toDGModule)).2, _,
    (DGModule.homCycleOfHom (𝟙 Q.toDGModule)).2, by
      have h : ∀ f : Q.toDGModule.carrier →+ Q.toDGModule.carrier, (∀ x, f x = 0) →
          f ∈ DGModule.homBoundaries Q.toDGModule Q.toDGModule 0 := fun f hf => by
        rw [show f = 0 from AddMonoidHom.ext hf]
        exact zero_mem _
      exact h _ fun x => sub_self x⟩

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- The semifree modules with cyclic homology in degree zero alone over the algebra of a vertex
are retracts of finite ones when those among the objects of its modules are. -/
theorem forall_isRetractOfFinite_of_objects {v : (DGAlgebra k) _⦋0⦌}
    (h : ∀ x : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌,
      (∀ a (n : ℤ), n ≠ 0 → ((tupleOf x.1.1).obj a).toDGModule.HomologyVanishes n) →
      (∀ a, ∃ x₀ ∈ ((tupleOf x.1.1).obj a).toDGModule.cycles 0,
        ((tupleOf x.1.1).obj a).toDGModule.cycles 0 ≤
          ((tupleOf x.1.1).obj a).toDGModule.zeroSpan {x₀} ⊔
            ((tupleOf x.1.1).obj a).toDGModule.boundaries 0) →
        ∀ a, ((tupleOf x.1.1).obj a).IsRetractOfFinite) :
    ∀ F : SemifreeModule (algebraOf v).1.obj,
      (∀ n : ℤ, n ≠ 0 → F.toDGModule.HomologyVanishes n) →
      (∃ x₀ ∈ F.toDGModule.cycles 0,
        F.toDGModule.cycles 0 ≤ F.toDGModule.zeroSpan {x₀} ⊔ F.toDGModule.boundaries 0) →
      F.IsRetractOfFinite := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  refine show ∀ F : SemifreeModule R.1.obj, (∀ n : ℤ, n ≠ 0 → F.toDGModule.HomologyVanishes n) →
      (∃ x₀ ∈ F.toDGModule.cycles 0,
        F.toDGModule.cycles 0 ≤ F.toDGModule.zeroSpan {x₀} ⊔ F.toDGModule.boundaries 0) →
      F.IsRetractOfFinite from fun F hF hcyc => ?_
  have h' := h (moduleObject R F)
  rw [show tupleOf (moduleObject R F).1.1 = _ from tupleOf_moduleCategoryIncl R (moduleObject R F),
    moduleOf_moduleObject] at h'
  exact h' (fun _ => hF) (fun _ => hcyc) (⟨0, Nat.one_pos⟩ : Fin 1)

omit [CharZero k] in
/-- The coherent objects of the modules over a vertex are retracts of finite modules when the
coherent semifree modules over its algebra are. -/
theorem forall_isRetractOfFinite_of_semifree {v : (DGAlgebra k) _⦋0⦌}
    (h : ∀ F : SemifreeModule (algebraOf v).1.obj, F.toDGModule.IsCoherent → F.IsRetractOfFinite)
    (x : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌)
    (hx : ∀ a, ((tupleOf x.1.1).obj a).toDGModule.IsCoherent) :
    ∀ a, ((tupleOf x.1.1).obj a).IsRetractOfFinite := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
  rw [show tupleOf (moduleObject R M).1.1 = _ from tupleOf_moduleCategoryIncl R (moduleObject R M),
    moduleOf_moduleObject] at hx ⊢
  exact fun _ => h M (hx (⟨0, Nat.one_pos⟩ : Fin 1))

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
  (φ : ∀ i, SuspensionIso (underlying (modProj ((dgPoints.algebra Z).app _ (y i).1)) : SSet.{u + 1})
    (shiftFunctor (hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra Z).app _ (y i).1)) : SSet.{u + 1})) (1 : ℤ)))
  (hdist : ∀ i, ∀ T : Triangle (hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra Z).app _ (y i).1)) : SSet.{u + 1})),
    T ∈ distTriang _ ↔ IsCofiberTriangle (φ i) T)
  {r : ∀ i, hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra Z).app _ (y i).1)) : SSet.{u + 1}) ⥤
    hoFunctor.obj (QCoh Z : SSet.{u + 1})}
  [∀ i, (r i).Full] [∀ i, (r i).Faithful]
  [∀ i, ∀ J : Type u, PreservesColimitsOfShape (Discrete J) (r i)]
  (adj : ∀ i, (hoFunctor.map (underlyingEvaluation Z (y i).1)).toFunctor ⊣ r i)
  (hzero : ∀ X, (∀ i, IsZero ((hoFunctor.map (underlyingEvaluation Z (y i).1)).toFunctor.obj X)) →
    IsZero X)
  (hker : ∀ i j X, IsZero ((hoFunctor.map (underlyingEvaluation Z (y j).1)).toFunctor.obj X) →
    IsZero ((hoFunctor.map (underlyingEvaluation Z (y j).1)).toFunctor.obj
      ((r i).obj ((hoFunctor.map (underlyingEvaluation Z (y i).1)).toFunctor.obj X))))
  (hD : IsStableCategory (QCoh Z : SSet.{u + 1}))
  (hcD : SSet.IsCocomplete.{u} (QCoh Z : SSet.{u + 1}))

/-- The modules over a vertex have all small colimits. -/
theorem isCocomplete_underlying_modProj (v : (DGAlgebra k) _⦋0⦌) :
    SSet.IsCocomplete.{u} (underlying (modProj v) : SSet.{u + 1}) := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  exact fun K hK p => moduleCategory_exists_isColimitCocone R K hK p

include φ hdist adj hzero hker hD hcD in
/-- **Compactness is local**: a sheaf whose values at the members of the cover are perfect is
compact. -/
theorem isCardinalCompact_of_cover (s : (QCoh Z : SSet.{u + 1}) _⦋0⦌)
    (hs : ∀ i a, ((valueTuple Z s (y i).1).obj a).IsRetractOfFinite) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 s := by
  have := hD.quasicategory
  have : HasCoproducts.{u} (hoFunctor.obj (QCoh Z : SSet.{u + 1})) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} hcD
  have := fun i => (isStableCategory_underlying_modProj
    (v := (dgPoints.algebra Z).app _ (y i).1)).quasicategory
  have : ∀ i, HasCoproducts.{u} (hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra Z).app _ (y i).1)) : SSet.{u + 1})) := fun i =>
    DiscreteDiagram.hasCoproducts.{u, u + 1} (isCocomplete_underlying_modProj _)
  let := fun i => (adj i).rightAdjointCommShift ℤ
  have : ∀ i, (r i).IsTriangulated := fun i =>
    have := (adj i).commShift_of_leftAdjoint ℤ
    (adj i).isTriangulated_rightAdjoint
  refine (isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete hD hcD s).2
    (factorsFiniteSums_of_family adj hzero hker fun i => ?_)
  exact (isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete isStableCategory_underlying_modProj
    (isCocomplete_underlying_modProj _) ((underlyingEvaluation Z (y i).1).app _ s)).1
    ((isCardinalCompact_iff_forall_isRetractOfFinite (φ i) (hdist i) _).2 (hs i))

omit [Finite κ] [∀ i, (r i).Full] [∀ i, (r i).Faithful] in
include φ hdist adj hD hcD in
/-- The value of a compact sheaf at a member of the cover is perfect. -/
theorem forall_isRetractOfFinite_of_isCardinalCompact {s : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hs : SSet.IsCardinalCompact.{u} Cardinal.aleph0 s) (i : κ) :
    ∀ a, ((valueTuple Z s (y i).1).obj a).IsRetractOfFinite := by
  have : HasCoproducts.{u} (hoFunctor.obj (QCoh Z : SSet.{u + 1})) :=
    have := hD.quasicategory
    DiscreteDiagram.hasCoproducts.{u, u + 1} hcD
  have := (isStableCategory_underlying_modProj
    (v := (dgPoints.algebra Z).app _ (y i).1)).quasicategory
  have : HasCoproducts.{u} (hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra Z).app _ (y i).1)) : SSet.{u + 1})) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} (isCocomplete_underlying_modProj _)
  have := (adj i).right_adjoint_additive
  let x := (underlyingEvaluation Z (y i).1).app _ s
  have h₁ : factorsFiniteSums.{u} _ (hoObj s) :=
    (isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete hD hcD s).1 hs
  have h₂ : factorsFiniteSums.{u} _
      ((hoFunctor.map (underlyingEvaluation Z (y i).1)).toFunctor.obj (hoObj s)) :=
    factorsFiniteSums_obj (adj i) h₁
  have h₃ : SSet.IsCardinalCompact.{u} Cardinal.aleph0 x :=
    (isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete
      (isStableCategory_underlying_modProj (v := (dgPoints.algebra Z).app _ (y i).1))
      (isCocomplete_underlying_modProj _) x).2 h₂
  exact (isCardinalCompact_iff_forall_isRetractOfFinite (φ i) (hdist i) x).1 h₃

include φ hdist adj hzero hker hD hcD in
/-- **Over a classical smooth scheme coherent sheaves are compact.** -/
theorem isCardinalCompact_of_isClassical_of_smooth (hT : IsEquivalence (toAnimated k))
    (hZ : IsSchemeAlmostFiniteType Z)
    (h : IsClassical Z ∧
      ∃ (X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
        (e : (classicalPoints Z.obj).left ⟶ schemePointsNerve X₀),
          IsUnderlyingScheme Z.obj X₀ e ∧ AlgebraicGeometry.Smooth X₀.hom)
    {s : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (hs : s ∈ coherentObjects Z) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 s :=
  isCardinalCompact_of_cover φ hdist adj hzero hker hD hcD s fun i =>
    forall_isRetractOfFinite_of_semifree
      (fun _ hF => (y i).isRetractOfFinite_of_isClassical_of_smooth hT hZ
        hZ.isAlmostFiniteType h hF)
      ((underlyingEvaluation Z (y i).1).app _ s) fun a =>
        ⟨hs.1.imp fun _ => Exists.imp fun _ hb n hn => hb _ (y i).2 a n hn, hs.2 _ (y i).2 a⟩

include φ hdist adj hzero hker hD hcD in
/-- When coherent sheaves are exactly the compact ones, the members of the cover are classical and
smooth. -/
theorem homologyVanishes_and_smooth_of_compact (hT : IsEquivalence (toAnimated k))
    (hfin : ∀ y, IsAffineOpenPoint Z y → animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ y))
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) →
      ∃ i, Nonempty (Edge (y i).1.1.1 x))
    (hbasic : ∀ (c : AffineChart Z) (a : c.algebra.1.zeroCycles),
      ∃ (z : AffineChart Z) (h : z.algebra.1 = Localisation.algebra a),
        IsChartMap c z (Localisation.incl a ≫ eqToHom h.symm) ∧
        ∀ p, Nonempty (Edge z.1.1.1 p) ↔ ∃ e : Edge c.1.1.1 p,
          IsUnit ((pointMap (animatedAlgebras.piZero k) Z.proj e).hom
            (c.piZeroEquiv (CommDGAlgCat.toZeroHomology _ a))))
    {t : TStructure (hoFunctor.obj (QCoh Z : SSet.{u + 1}))}
    {Q : Set ((QCoh Z : SSet.{u + 1}) _⦋0⦌)}
    (hle : connectiveSheaves Z = {F | t.le 0 (hoObj F)}) (hge : ∀ F, t.ge 0 (hoObj F) ↔ F ∈ Q)
    (hQ : ∀ F ∈ Q, ∀ i a (n : ℤ), 0 < n →
      ((valueTuple Z F (y i).1).obj a).toDGModule.HomologyVanishes n)
    (hall : ∀ s ∈ coherentObjects Z, SSet.IsCardinalCompact.{u} Cardinal.aleph0 s)
    (hcpt : ∀ x, SSet.IsCardinalCompact.{u} Cardinal.aleph0 x →
      ∃ s ∈ coherentObjects Z, Nonempty (hoObj s ≅ hoObj x)) (i : κ) :
    (∀ n : ℤ, n ≠ 0 → (DGModule.self (y i).algebra.1.obj).HomologyVanishes n) ∧
      Algebra.Smooth k (y i).algebra.1.zeroHomology := by
  have := (y i).finiteType_zeroHomology hfin
  -- the structure sheaf is compact, hence coherent
  obtain ⟨s, hs, ⟨e⟩⟩ := hcpt _ (isCardinalCompact_of_cover φ hdist adj hzero hker hD hcD
    (structureSheaf Z) fun j a => by
      revert a
      rw [valueTuple, tupleOf_structureSheaf]
      exact fun _ => @SemifreeModule.isRetractOfFinite_of_finite _ _ _ _
        (inferInstanceAs (Finite PUnit.{u + 1})))
  obtain ⟨b₀, c₀, hb⟩ := (mem_coherentObjects_of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩ hs).1
  have hO := hb _ (y i).2
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree (y i).algebra.2
  refine homologyVanishes_and_smooth_of_forall_isRetractOfFinite
    (fun _ he _ ha => G.eq_zero_of_neg he ha) ((y i).hasFiniteHomology_self hfin)
    ⟨?_, (y i).hasFiniteHomology_self hfin⟩
    fun F _ => forall_isRetractOfFinite_of_objects (fun x hx hcyc => ?_) F
  · rw [valueTuple, tupleOf_structureSheaf] at hO
    refine ⟨b₀, c₀, fun n hn z hz => ?_⟩
    obtain ⟨c, hc, hcz⟩ := (SemifreeModule.homologyVanishes_unit_iff n).1
      (hO (⟨0, Nat.one_pos⟩ : Fin 1) n hn) z hz.1 hz.2
    exact ⟨c, hc, hcz⟩
  · obtain ⟨s', hs', ⟨ε⟩⟩ := exists_coherent_of_cyclic hT hfin hcov hbasic φ hdist adj hle hge hQ
      i hx hcyc
    refine (isCardinalCompact_iff_forall_isRetractOfFinite (φ i) (hdist i) x).1 ?_
    have := (isStableCategory_underlying_modProj
      (v := (dgPoints.algebra Z).app _ (y i).1)).quasicategory
    exact isCardinalCompact_of_retract ⟨ε.hom, ε.inv, ε.hom_inv_id⟩
      ((isCardinalCompact_iff_forall_isRetractOfFinite (φ i) (hdist i) _).2
        (forall_isRetractOfFinite_of_isCardinalCompact φ hdist adj hD hcD (hall s' hs') i))

include φ hdist adj hzero hker hD hcD in
/-- **Coherent sheaves are exactly the compact ones only over classical smooth schemes.** -/
theorem isClassical_and_exists_smooth_of_compact (hT : IsEquivalence (toAnimated k))
    (hZ : IsSchemeAlmostFiniteType Z)
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) →
      ∃ i, Nonempty (Edge (y i).1.1.1 x))
    (hbasic : ∀ (c : AffineChart Z) (a : c.algebra.1.zeroCycles),
      ∃ (z : AffineChart Z) (h : z.algebra.1 = Localisation.algebra a),
        IsChartMap c z (Localisation.incl a ≫ eqToHom h.symm) ∧
        ∀ p, Nonempty (Edge z.1.1.1 p) ↔ ∃ e : Edge c.1.1.1 p,
          IsUnit ((pointMap (animatedAlgebras.piZero k) Z.proj e).hom
            (c.piZeroEquiv (CommDGAlgCat.toZeroHomology _ a))))
    {t : TStructure (hoFunctor.obj (QCoh Z : SSet.{u + 1}))}
    {Q : Set ((QCoh Z : SSet.{u + 1}) _⦋0⦌)}
    (hle : connectiveSheaves Z = {F | t.le 0 (hoObj F)}) (hge : ∀ F, t.ge 0 (hoObj F) ↔ F ∈ Q)
    (hQ : ∀ F ∈ Q, ∀ i a (n : ℤ), 0 < n →
      ((valueTuple Z F (y i).1).obj a).toDGModule.HomologyVanishes n)
    (hall : ∀ s ∈ coherentObjects Z, SSet.IsCardinalCompact.{u} Cardinal.aleph0 s)
    (hcpt : ∀ x, SSet.IsCardinalCompact.{u} Cardinal.aleph0 x →
      ∃ s ∈ coherentObjects Z, Nonempty (hoObj s ≅ hoObj x)) :
    IsClassical Z ∧
      ∃ (X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
        (e : (classicalPoints Z.obj).left ⟶ schemePointsNerve X₀),
          IsUnderlyingScheme Z.obj X₀ e ∧ AlgebraicGeometry.Smooth X₀.hom := by
  have H := homologyVanishes_and_smooth_of_compact φ hdist adj hzero hker hD hcD hT
    hZ.isAlmostFiniteType hcov hbasic hle hge hQ hall hcpt
  refine ⟨(isClassical_iff_charts hT hZ.1.1 (.of_finite hZ.1.2)).2 fun c n hn => ?_, ?_⟩
  · have h := homologyVanishes_of_charts hT hcov hbasic (structureSheaf Z) n (fun i a => by
      revert a
      rw [valueTuple, tupleOf_structureSheaf]
      exact fun _ => (SemifreeModule.homologyVanishes_unit_iff n).2
        fun z hz hd => (H i).1 n hn ⟨hz, hd⟩) c
    revert h
    rw [valueTuple, tupleOf_structureSheaf]
    intro h z hz
    obtain ⟨w, hw, hwz⟩ := (SemifreeModule.homologyVanishes_unit_iff n).1
      (h (⟨0, Nat.one_pos⟩ : Fin 1)) z hz.1 hz.2
    exact ⟨w, hw, hwz⟩
  · obtain ⟨X₀, e, he, -⟩ := hZ.2.2
    exact ⟨X₀, e, he, smooth_of_affineOpenPoints he (fun i => (y i).2) hcov
      fun i => (y i).smooth_zeroHomology_iff.1 (H i).2⟩

end Prestack

end DerivedGeometry

end
