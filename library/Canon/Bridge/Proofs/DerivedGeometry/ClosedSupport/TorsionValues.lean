import Canon.Bridge.Proofs.DerivedGeometry.ClosedSupport.CellTorsion
import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdgeMap
import Canon.Lemmas.DerivedGeometry.ClosedSupport.Equations
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.QCohTensorColimits
import Canon.Lemmas.InfinityCat.LeftFibrationComposite
import Canon.Lemmas.InfinityCat.MarkedDescent.VanishingValues

/-!
# Modules vanishing on an open set of points are torsion at its equations

Let `K` be left fibred over semifree algebras and `U` a set of its vertices which, under a vertex
`y` over `R`, is cut out by cycles `c` of degree zero: the target of an edge over `φ` is in `U`
exactly when the classes of `φ c` generate the unit ideal.  The modules at `y` that vanish on `U`
are those torsion at each `c`, all of them if the classes are nilpotent, and transport to the
Koszul algebra detects their invertible maps.

## Main results

* `DerivedGeometry.openEquations_of_edgeAlgebraMap`: equations in the form of maps of algebras.
* `DerivedGeometry.openEquations_of_edge`: equations move along edges.
* `DerivedGeometry.mem_vanishingValues_moduleOne_iff`: the torsion criterion.
* `DerivedGeometry.mem_vanishingValues_of_isNilpotent`: the nilpotent case.
* `DerivedGeometry.isInvertibleEdge_of_mem_vanishingValues`: detection.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat InfinityCat.MarkedPair CommDGAlgCat

namespace DerivedGeometry

variable {k : Type u} [Field k] {K : SSet.{u + 1}} {v : K ⟶ DGAlgebra k}

/-- Edges over maps of algebras compose to an edge over the composite. -/
theorem exists_edge_algebraEdge_comp (hv : SSet.leftFibrations v) {y y' y'' : K _⦋0⦌}
    {R S T : {R : CommDGAlgCat.{u} k // IsSemifree R}} {φ : R.1 ⟶ S.1} {ψ : S.1 ⟶ T.1}
    (g : SSet.Edge y y') (hg : v.app _ g.edge = (algebraEdge φ).edge)
    (g' : SSet.Edge y' y'') (hg' : v.app _ g'.edge = (algebraEdge ψ).edge) :
    ∃ g'' : SSet.Edge y y'', v.app _ g''.edge = (algebraEdge (φ ≫ ψ)).edge := by
  have hy : v.app _ y = algebraVertex R :=
    ((g.map v).src_eq.symm.trans (congrArg _ hg)).trans (algebraEdge φ).src_eq
  have hy'' : v.app _ y'' = algebraVertex T :=
    ((g'.map v).tgt_eq.symm.trans (congrArg _ hg')).trans (algebraEdge ψ).tgt_eq
  obtain ⟨σ₀⟩ := (nerve.nonempty_compStruct_iff (algebraMapHom φ) (algebraMapHom ψ)
    (algebraMapHom (φ ≫ ψ))).2 (homOfMap_comp φ ψ).symm
  let σ := σ₀.map (CoherentNerve.ofNerve (semifreeAlgebras k).Obj)
  obtain ⟨g'', hg'', -⟩ := hv.exists_composite g g'
    (b := (algebraEdge (φ ≫ ψ)).ofEq hy.symm hy''.symm)
    (SSet.Edge.CompStruct.mk σ.simplex (σ.d₂.trans hg.symm) (σ.d₀.trans hg'.symm) σ.d₁)
  exact ⟨g'', hg''⟩

/-- The map of algebras of the edge of a map is that map. -/
theorem edgeAlgebraMap_algebraEdge {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (φ : R.1 ⟶ S.1) : ClosedSupport.edgeAlgebraMap (algebraEdge φ) = φ := by
  refine ((Category.id_comp _).trans (Category.comp_id _)).trans ?_
  exact simplexMap_algebraEdge φ

/-- A condition on classes pushed along an edge is that on classes pushed along its map. -/
theorem edgeAlgebraMap_condition_iff {ι : Type*}
    (P : ∀ T : CommDGAlgCat.{u} k, (ι → T.zeroHomology) → Prop) {s t : (DGAlgebra k) _⦋0⦌}
    (g : SSet.Edge s t) {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (φ : (algebraOf s).1 ⟶ S.1) (hg : g.edge = (algebraEdge φ).edge)
    (c : ι → zeroCycles (algebraOf s).1) :
    P (algebraOf t).1 (fun a => CommDGAlgCat.toZeroHomology _
        (zeroCyclesMap (ClosedSupport.edgeAlgebraMap g) (c a))) ↔
      P S.1 (fun a => CommDGAlgCat.toZeroHomology S.1 (zeroCyclesMap φ (c a))) := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq s
  obtain rfl : t = algebraVertex S :=
    (g.tgt_eq.symm.trans (congrArg _ hg)).trans (algebraEdge φ).tgt_eq
  obtain rfl : g = algebraEdge (R := R) φ := SSet.Edge.ext hg
  exact iff_of_eq (congrArg (fun m : R.1 ⟶ S.1 => P S.1 fun a =>
    CommDGAlgCat.toZeroHomology S.1 (zeroCyclesMap m (c a)))
    (edgeAlgebraMap_algebraEdge (R := R) φ))

/-- Equations given through the maps of algebras of edges are equations through every map whose
edge they are. -/
theorem openEquations_of_edgeAlgebraMap {ι : Type*} {U : Set (K _⦋0⦌)} {y : K _⦋0⦌}
    {c : ι → zeroCycles (algebraOf (v.app _ y)).1}
    (h : ∀ (y' : K _⦋0⦌) (g : SSet.Edge y y'), y' ∈ U ↔ Ideal.span (Set.range fun a =>
      CommDGAlgCat.toZeroHomology _
        (zeroCyclesMap (ClosedSupport.edgeAlgebraMap (g.map v)) (c a))) = ⊤)
    (y' : K _⦋0⦌) (g : SSet.Edge y y') (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (φ : (algebraOf (v.app _ y)).1 ⟶ S.1) (hg : v.app _ g.edge = (algebraEdge φ).edge) :
    y' ∈ U ↔ Ideal.span (Set.range fun a =>
      CommDGAlgCat.toZeroHomology S.1 (zeroCyclesMap φ (c a))) = ⊤ :=
  (h y' g).trans (edgeAlgebraMap_condition_iff (fun _ f => Ideal.span (Set.range f) = ⊤)
    (g.map v) φ hg c)

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {ι : Type*} {c : ι → zeroCycles R.1}
  {U : Set (K _⦋0⦌)} {y : K _⦋0⦌}
  (hU : ∀ (y' : K _⦋0⦌) (g : SSet.Edge y y') (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (φ : R.1 ⟶ S.1), v.app _ g.edge = (algebraEdge φ).edge →
      (y' ∈ U ↔ Ideal.span (Set.range fun a => CommDGAlgCat.toZeroHomology S.1 (zeroCyclesMap φ (c a))) = ⊤))

include hU in
/-- Equations of `U` under a vertex give equations under the targets of its edges. -/
theorem openEquations_of_edge (hv : SSet.leftFibrations v) {y' : K _⦋0⦌} (g : SSet.Edge y y')
    {S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {φ : R.1 ⟶ S.1}
    (hg : v.app _ g.edge = (algebraEdge φ).edge) (y'' : K _⦋0⦌) (g' : SSet.Edge y' y'')
    (T : {R : CommDGAlgCat.{u} k // IsSemifree R}) (ψ : S.1 ⟶ T.1)
    (hg' : v.app _ g'.edge = (algebraEdge ψ).edge) :
    y'' ∈ U ↔ Ideal.span (Set.range fun a =>
      CommDGAlgCat.toZeroHomology T.1 (zeroCyclesMap ψ (zeroCyclesMap φ (c a)))) = ⊤ := by
  obtain ⟨g'', hg''⟩ := exists_edge_algebraEdge_comp hv g hg g' hg'
  exact hU y'' g'' T (φ ≫ ψ) hg''

variable [CharZero k] (hy : v.app _ y = algebraVertex R)
include hU hy

/-- **The modules at `y` vanishing on `U` are those torsion at its equations.** -/
theorem mem_vanishingValues_moduleOne_iff (hv : SSet.leftFibrations v)
    (x : (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) _⦋0⦌) :
    x.1 ∈ vanishingValues (moduleOneProj k) v U y ↔
      ∀ a, (fibreModule x).toDGModule.IsTorsionAt (c a).1 := by
  have := quasicategory_dgAlgebra k
  have hq := (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  refine ⟨fun h a => ?_, fun h y' hy' g e he hqe h₁ => ?_⟩
  · obtain ⟨g₁, hs, hvg, -⟩ := (isCoCartesianFibration_of_leftFibrations hv).2 y
      (algebraEdge (R := R) (S := ⟨openPoint (c a), isSemifree_openPoint R.2 (c a)⟩)
        (openPointIncl (c a))).edge
      ((algebraEdge _).src_eq.trans hy.symm)
    obtain ⟨y', hy'⟩ : ∃ y', K.δ 0 g₁ = y' := ⟨_, rfl⟩
    let g : SSet.Edge y y' := SSet.Edge.mk g₁ hs hy'
    obtain ⟨e, h₁, hqe, he⟩ := hq.2 x.1 (algebraEdge (R := R)
      (S := ⟨openPoint (c a), isSemifree_openPoint R.2 (c a)⟩) (openPointIncl (c a))).edge
      ((algebraEdge _).src_eq.trans ((vertex_mem_fibre_iff (moduleOneProj k) _ _).1 x.2).symm)
    obtain ⟨F, hF⟩ := hq.exists_isAssociatedFunctor (algebraEdge (R := R)
      (S := ⟨openPoint (c a), isSemifree_openPoint R.2 (c a)⟩) (openPointIncl (c a)))
    refine (isZeroVertex_transport_openPointIncl_iff (c a) rfl hF x).1
      ((hF.isFibreZero_iff hq x he hqe h₁).1 (h y' ?_ g e he (hqe.trans hvg.symm) h₁))
    exact (hU y' g _ _ hvg).2 (Ideal.eq_top_of_isUnit_mem _
      (Ideal.subset_span ⟨a, rfl⟩) (isUnit_toZeroHomology_openPointIncl (c a)))
  · obtain ⟨S, hS⟩ := exists_algebraVertex_eq (v.app _ y')
    obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq ((g.map v).ofEq hy hS.symm)
    have hvg : v.app _ g.edge = (algebraEdge φ).edge := hφ.symm
    obtain ⟨F, hF⟩ := hq.exists_isAssociatedFunctor (algebraEdge φ)
    exact (hF.isFibreZero_iff hq x he (hqe.trans hvg) h₁).2 (isZeroVertex_of_isTorsionAt
      ((hU y' g S φ hvg).1 hy') fun a => isTorsionAt_transport rfl hF (c a) (h a))

/-- **If the classes of the equations are nilpotent, every module vanishes on `U`.** -/
theorem mem_vanishingValues_of_isNilpotent (hv : SSet.leftFibrations v)
    (hc : ∀ a, IsNilpotent (CommDGAlgCat.toZeroHomology R.1 (c a)))
    (x : (InfinityCat.fibre (moduleOneProj k) (v.app _ y) : SSet.{u + 1}) _⦋0⦌) :
    x.1 ∈ vanishingValues (moduleOneProj k) v U y := by
  have hx : (moduleOneProj k).app _ x.1 = algebraVertex R :=
    ((vertex_mem_fibre_iff (moduleOneProj k) _ _).1 x.2).trans hy
  exact (mem_vanishingValues_moduleOne_iff hU hy hv
    ⟨x.1, (vertex_mem_fibre_iff (moduleOneProj k) _ _).2 hx⟩).2
      fun a => DGModule.isTorsionAt_of_isNilpotent (hc a)

end DerivedGeometry

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Transport to a Koszul algebra, between fibres at any names of its ends, detects invertible
maps of torsion objects. -/
theorem isInvertibleEdge_of_map_koszulIncl {r : ℕ} (c : Fin r → zeroCycles R.1)
    {s t : (DGAlgebra k) _⦋0⦌} (f : SSet.Edge s t) (hs : s = algebraVertex R)
    (hf : f.edge = (algebraEdge (R := R)
      (S := ⟨koszulAlgebra c, isSemifree_koszulAlgebra R.2 c⟩) (koszulIncl c)).edge)
    {F : (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) ⟶
      InfinityCat.fibre (moduleOneProj k) t}
    (hF : IsAssociatedFunctor (moduleOneProj k) f F)
    {p p' : (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) _⦋0⦌} (l : SSet.Edge p p')
    (hp : ∀ x : (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) _⦋0⦌,
      x.1 = p.1 → ∀ a, (fibreModule x).toDGModule.IsTorsionAt (c a).1)
    (hp' : ∀ x : (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) _⦋0⦌,
      x.1 = p'.1 → ∀ a, (fibreModule x).toDGModule.IsTorsionAt (c a).1)
    (hl : IsInvertibleEdge (l.map F)) : IsInvertibleEdge l := by
  subst hs
  obtain rfl : t = algebraVertex ⟨koszulAlgebra c, isSemifree_koszulAlgebra R.2 c⟩ :=
    (f.tgt_eq.symm.trans (congrArg _ hf)).trans (algebraEdge _).tgt_eq
  have := quasicategory_dgAlgebra k
  have hq := (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  have := hq.1
  have := quasicategory_fibre (moduleOneProj k) (algebraVertex R)
  have := quasicategory_fibre (moduleOneProj k)
    (algebraVertex ⟨koszulAlgebra c, isSemifree_koszulAlgebra R.2 c⟩)
  exact (isInvertibleEdge_iff_isIso_class l).2 ((SSet.isInvertibleEdge_iff_isIso_homMk l).1
    (isInvertibleEdge_of_transport_koszulIncl c hf hF l (hp p rfl) (hp' p' rfl)
      ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 ((isInvertibleEdge_iff_isIso_class _).1 hl))))

variable {K : SSet.{u + 1}} {v : K ⟶ DGAlgebra k} {U : Set (K _⦋0⦌)} {y : K _⦋0⦌}

/-- **Transport to the Koszul algebra of the equations detects invertible maps of the modules
vanishing on `U`.** -/
theorem isInvertibleEdge_of_mem_vanishingValues {r : ℕ} {c : Fin r → zeroCycles R.1}
    (hU : ∀ (y' : K _⦋0⦌) (g : SSet.Edge y y') (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (φ : R.1 ⟶ S.1), v.app _ g.edge = (algebraEdge φ).edge →
        (y' ∈ U ↔ Ideal.span (Set.range fun a => CommDGAlgCat.toZeroHomology S.1 (zeroCyclesMap φ (c a))) = ⊤))
    (hy : v.app _ y = algebraVertex R) (hv : SSet.leftFibrations v) {y' : K _⦋0⦌}
    (α : SSet.Edge y y') (hα : v.app _ α.edge = (algebraEdge (R := R)
      (S := ⟨koszulAlgebra c, isSemifree_koszulAlgebra R.2 c⟩) (koszulIncl c)).edge)
    {F : (InfinityCat.fibre (moduleOneProj k) (v.app _ y) : SSet.{u + 1}) ⟶
      InfinityCat.fibre (moduleOneProj k) (v.app _ y')}
    (hF : IsAssociatedFunctor (moduleOneProj k) (α.map v) F)
    {p p' : (InfinityCat.fibre (moduleOneProj k) (v.app _ y) : SSet.{u + 1}) _⦋0⦌}
    (l : SSet.Edge p p') (hp : p.1 ∈ vanishingValues (moduleOneProj k) v U y)
    (hp' : p'.1 ∈ vanishingValues (moduleOneProj k) v U y)
    (hl : IsInvertibleEdge (l.map F)) : IsInvertibleEdge l :=
  isInvertibleEdge_of_map_koszulIncl c (α.map v) hy hα hF l
    (fun x hx => (mem_vanishingValues_moduleOne_iff hU hy hv x).1 (hx ▸ hp))
    (fun x hx => (mem_vanishingValues_moduleOne_iff hU hy hv x).1 (hx ▸ hp')) hl

end DerivedGeometry
