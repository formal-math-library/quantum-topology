import Canon.Bridge.Proofs.DerivedGeometry.CoherentCofibres
import Canon.Lemmas.DerivedGeometry.SingularSupport.SupportedRetract
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.IdempotentColimitRetract
import Canon.Lemmas.InfinityCat.Stable.FullSubcategoryExact

/-!
# Coherent sheaves with prescribed support form a stable infinity-category

Evaluation of quasi-coherent sheaves at a point carries null pushout squares to null pushout
squares once colimits of sheaves are detected by the evaluations.  Coherence with support in `N`
passes to cofibres and fibres of modules, and the zero module has it, so the coherent sheaves
with support in `N` form a stable full subcategory of the quasi-coherent sheaves.

## Main results

* `DerivedGeometry.Prestack.isPushoutSquare_underlyingEvaluation`
* `DerivedGeometry.Prestack.isStableCategory_isExact_supportedCoherent`
* `DerivedGeometry.Prestack.isIdempotentComplete_supportedCoherent_of_hasSmallColimits`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

attribute [local instance 2000] Preorder.smallCategory

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- A module without generators is coherent with support in any set. -/
theorem SemifreeModule.isCoherentWithSupport_of_isEmpty
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (F : SemifreeModule R.1.obj) [IsEmpty F.basis]
    (N : Set (PrimeSpectrum (DG.SingularityRing R.1))) :
    IsCoherentWithSupport R N ((moduleCategoryIncl R).app _ (moduleObject R F)) := by
  have : Subsingleton F.toDGModule.carrier :=
    inferInstanceAs (Subsingleton (F.basis →₀ R.1.obj.carrier))
  have : Fact (IsSemifree R.1) := ⟨R.2⟩
  refine (isCoherentWithSupport_moduleObject_iff F).2
    ⟨⟨⟨0, 0, fun n _ x _ => ?_⟩, fun n => ⟨∅, by simp, fun x _ => ?_⟩⟩, fun p hp => ?_⟩
  · obtain rfl := Subsingleton.elim x 0
    exact zero_mem _
  · obtain rfl := Subsingleton.elim x 0
    exact zero_mem _
  · have h : DGModule.homId F.toDGModule = 0 := (DGModule.homClass_eq_zero_iff _).2
      ⟨0, zero_mem _, AddMonoidHom.ext fun x => Subsingleton.elim _ _⟩
    exact absurd ((Ideal.eq_top_iff_one _).2 (DG.mapSupport_subset_zeroLocus hp
      (show (1 : DG.SingularityRing R.1) • _ = _ by rw [h, map_zero, smul_zero]))) p.isPrime.ne_top

section

variable {v : (DGAlgebra k) _⦋0⦌} {N : Set (PrimeSpectrum (DG.SingularityRing (algebraOf v).1))}

/-- The modules over the algebra of a vertex form a stable infinity-category. -/
theorem isStableCategory_underlying_modProj :
    IsStableCategory (underlying (modProj v) : SSet.{u + 1}) := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  exact isStableCategory_moduleCategory R

/-- A zero object is coherent with support in any set. -/
theorem isCoherentWithSupport_of_isZeroVertex
    {x : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌}
    (hx : IsZeroVertex (underlying (modProj v) : SSet.{u + 1}) x) :
    IsCoherentWithSupport (algebraOf v) N x.1.1 := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  have := quasicategory_moduleCategory R
  let Z : SemifreeModule R.1.obj :=
    SemifreeModule.sigma fun j : PEmpty.{u + 1} => (j.elim : SemifreeModule R.1.obj)
  have : IsEmpty Z.basis := ⟨fun y => (y : Σ _ : PEmpty.{u + 1}, _).1.elim⟩
  have hZ : IsZeroVertex (moduleCategory R) (moduleObject R Z) :=
    toModuleCategory_vertexOf Z ▸ isZeroVertex_app_iso (moduleNerveIso R)
      (isZeroVertex_of_isEmpty (Z := (Z : (semifreeModules R).Obj)) _ rfl)
  obtain ⟨e⟩ := nonempty_iso_of_isZeroVertex (C := moduleCategory R) hx hZ
  exact IsCoherentWithSupport.of_iso (R := R) e
    (SemifreeModule.isCoherentWithSupport_of_isEmpty Z _)

variable [IsNoetherianRing (CommDGAlgCat.zeroHomology (algebraOf v).1)]
  {z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (underlying (modProj v) : SSet.{u + 1})}
  (hz : IsZeroVertex (underlying (modProj v) : SSet.{u + 1})
    (z.app _ (unitSquareVertex 0 1)))
  (hpo : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))

include hz hpo

/-- Cofibres of coherent modules with support, over the algebra of any vertex. -/
theorem isCoherentWithSupport_of_isPushoutSquare_fibre
    (h₀ : IsCoherentWithSupport (algebraOf v) N (z.app _ (unitSquareVertex 0 0)).1.1)
    (h₁ : IsCoherentWithSupport (algebraOf v) N (z.app _ (unitSquareVertex 1 0)).1.1) :
    IsCoherentWithSupport (algebraOf v) N (z.app _ (unitSquareVertex 1 1)).1.1 := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  have : IsNoetherianRing (CommDGAlgCat.zeroHomology R.1) := ‹_›
  exact IsCoherentWithSupport.of_isPushoutSquare (R := R) hz hpo h₀ h₁

/-- Fibres of coherent modules with support, over the algebra of any vertex. -/
theorem isCoherentWithSupport_source_of_isPushoutSquare_fibre
    (h₀ : IsCoherentWithSupport (algebraOf v) N (z.app _ (unitSquareVertex 1 0)).1.1)
    (h₁ : IsCoherentWithSupport (algebraOf v) N (z.app _ (unitSquareVertex 1 1)).1.1) :
    IsCoherentWithSupport (algebraOf v) N (z.app _ (unitSquareVertex 0 0)).1.1 := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  have : IsNoetherianRing (CommDGAlgCat.zeroHomology R.1) := ‹_›
  exact IsCoherentWithSupport.of_isPullbackSquare (R := R) hz
    ((isPullbackSquare_iff_isPushoutSquare (isStableCategory_moduleCategory R) z hz).2 hpo) h₀ h₁

end

namespace Prestack

variable {Y : Prestack k} {N : SupportCondition Y}

section

variable (hS : IsStableCategory (QCoh Y : SSet.{u + 1}))
  (hdet : ∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n))
    (d : K ⊗ Δ[1] ⟶ (QCoh Y : SSet.{u + 1})) (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌),
    ι₁ ≫ d = const x → (InfinityCat.IsColimitCocone d x ↔
      ∀ y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
        InfinityCat.IsColimitCocone (d ≫ underlyingEvaluation Y y)
          ((underlyingEvaluation Y y).app _ x)))

include hS hdet

/-- Evaluation preserves zero objects when it detects colimits. -/
theorem isZeroVertex_underlyingEvaluation {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hx : IsZeroVertex _ x) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    IsZeroVertex _ ((underlyingEvaluation Y y).app _ x) := by
  have := hS.quasicategory
  have : Quasicategory (underlying (modProj ((dgPoints.algebra Y).app _ y)) : SSet.{u + 1}) :=
    (isStableCategory_underlying_modProj (k := k)).quasicategory
  let K : SSet.{u + 1} := ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1})
  have hK : ∀ n, IsEmpty (K.obj n) := fun n => ⟨fun s => s.2⟩
  have : IsEmpty (K _⦋0⦌) := hK _
  have : IsEmpty ((K ⊗ Δ[1]) _⦋0⦌) :=
    inferInstanceAs (IsEmpty (K _⦋0⦌ × (Δ[1] : SSet.{u + 1}) _⦋0⦌))
  obtain ⟨d⟩ := nonempty_hom_of_isEmpty (X := K ⊗ Δ[1]) (QCoh Y : SSet.{u + 1})
  exact isZeroVertex_of_isStronglyInitial isStableCategory_underlying_modProj.exists_zero
    ((isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).1
      ((hdet K (fun _ => inferInstance) d x (hom_ext_of_isEmpty_vertex _ _)).1
        ((isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).2
          (isStronglyInitial_of_isHomInitial hx.1)) y))

/-- Evaluation preserves pushout squares when it detects colimits. -/
theorem isPushoutSquare_underlyingEvaluation
    {z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (QCoh Y : SSet.{u + 1})}
    (hz : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (z ≫ underlyingEvaluation Y y))
      ((unitSquareTriangle 1 0).map (z ≫ underlyingEvaluation Y y)) := by
  have := hS.quasicategory
  have : Quasicategory (underlying (modProj ((dgPoints.algebra Y).app _ y)) : SSet.{u + 1}) :=
    (isStableCategory_underlying_modProj (k := k)).quasicategory
  rw [isPushoutSquare_iff_squareSpan] at hz ⊢
  exact (hdet _ (fun _ => inferInstance) _ _ hz.1).1 hz y

end

/-- **The coherent sheaves with singular support in `N` form a stable infinity-category with exact
inclusion**, when the quasi-coherent sheaves form one with colimits detected by the evaluations
and the algebras of the affines smooth over `Y` are Noetherian in degree zero. -/
theorem isStableCategory_isExact_supportedCoherent (hS : IsStableCategory (QCoh Y : SSet.{u + 1}))
    (hdet : ∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n))
      (d : K ⊗ Δ[1] ⟶ (QCoh Y : SSet.{u + 1})) (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌),
      ι₁ ≫ d = const x → (InfinityCat.IsColimitCocone d x ↔
        ∀ y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
          InfinityCat.IsColimitCocone (d ≫ underlyingEvaluation Y y)
            ((underlyingEvaluation Y y).app _ x)))
    (hN : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
      IsNoetherianRing (CommDGAlgCat.zeroHomology
        (algebraOf ((smoothPoints.algebra Y).app _ y)).1)) :
    IsStableCategory (supportedCoherent Y N : SSet.{u + 1}) ∧
      SSet.IsRightExact (supportedCoherent Y N).ι ∧
      SSet.IsLeftExact (supportedCoherent Y N).ι := by
  have := hS.quasicategory
  let P : Set ((QCoh Y : SSet.{u + 1}) _⦋0⦌) :=
    {F | ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
      IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ y)) (N y)
        (sectionValue Y F y.1)}
  have h₀ : ∃ v ∈ P, IsZeroVertex _ v := by
    obtain ⟨x, hx⟩ := hS.exists_zero
    refine ⟨x, fun y => ?_, hx⟩
    rw [sectionValue_eq_underlyingEvaluation]
    exact isCoherentWithSupport_of_isZeroVertex (v := (dgPoints.algebra Y).app _ y.1) (N := N y)
      (isZeroVertex_underlyingEvaluation hS hdet hx y.1)
  have hiso : ∀ {F G : (QCoh Y : SSet.{u + 1}) _⦋0⦌}, (hoObj F ≅ hoObj G) → F ∈ P → G ∈ P := by
    exact fun e h => (vertex_mem_fullSubcomplex_iff _).1
      (mem_supportedCoherent_of_iso e.symm ((vertex_mem_fullSubcomplex_iff _).2 h))
  have hcof : ∀ z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (QCoh Y : SSet.{u + 1}),
      IsZeroVertex _ (z.app _ (unitSquareVertex 0 1)) →
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 0 0) ∈ P → z.app _ (unitSquareVertex 1 0) ∈ P →
      z.app _ (unitSquareVertex 1 1) ∈ P := by
    intro z hz h h₀ h₁ y
    have h₀' := h₀ y
    have h₁' := h₁ y
    rw [sectionValue_eq_underlyingEvaluation] at h₀' h₁' ⊢
    have : IsNoetherianRing
        (CommDGAlgCat.zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y.1)).1) := hN y
    exact isCoherentWithSupport_of_isPushoutSquare_fibre
      (v := (dgPoints.algebra Y).app _ y.1) (z := z ≫ underlyingEvaluation Y y.1)
      (isZeroVertex_underlyingEvaluation hS hdet hz y.1)
      (isPushoutSquare_underlyingEvaluation hS hdet h y.1) h₀' h₁'
  have hfib : ∀ z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (QCoh Y : SSet.{u + 1}),
      IsZeroVertex _ (z.app _ (unitSquareVertex 0 1)) →
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 1 0) ∈ P → z.app _ (unitSquareVertex 1 1) ∈ P →
      z.app _ (unitSquareVertex 0 0) ∈ P := by
    intro z hz h h₀ h₁ y
    have h₀' := h₀ y
    have h₁' := h₁ y
    rw [sectionValue_eq_underlyingEvaluation] at h₀' h₁' ⊢
    have : IsNoetherianRing
        (CommDGAlgCat.zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y.1)).1) := hN y
    exact isCoherentWithSupport_source_of_isPushoutSquare_fibre
      (v := (dgPoints.algebra Y).app _ y.1) (z := z ≫ underlyingEvaluation Y y.1)
      (isZeroVertex_underlyingEvaluation hS hdet hz y.1)
      (isPushoutSquare_underlyingEvaluation hS hdet
        ((isPullbackSquare_iff_isPushoutSquare hS z hz).1 h) y.1) h₀' h₁'
  exact ⟨InfinityCat.isStableCategory_fullSubcomplex hS h₀ hiso hcof hfib,
    InfinityCat.isExact_fullSubcomplex_ι hS h₀ hiso hcof hfib⟩

omit [CharZero k] in
/-- **The coherent sheaves with singular support in `N` form an idempotent complete
infinity-category**, when the quasi-coherent sheaves have small colimits. -/
theorem isIdempotentComplete_supportedCoherent_of_hasSmallColimits [Algebra ℚ k]
    (hQ : HasSmallColimits.{u} (QCoh Y : SSet.{u + 1})) :
    SSet.IsIdempotentComplete (supportedCoherent Y N : SSet.{u + 1}) := by
  have := quasicategory_qcoh Y
  refine isIdempotentComplete_fullSubcomplex
    (fun p => hQ idemShape.{u + 1} (fun _ => Countable.toSmall _) p) fun r hy => ?_
  exact (vertex_mem_fullSubcomplex_iff _).1
    (mem_supportedCoherent_of_retract r ((vertex_mem_fullSubcomplex_iff _).2 hy))

end Prestack

end DerivedGeometry
