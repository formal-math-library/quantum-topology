import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.DG.ModuleDegrees
import Canon.Lemmas.DerivedGeometry.DGModule.CellQuotientTruncation
import Canon.Lemmas.DerivedGeometry.DGModule.FiniteBaseChange
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges

/-!
# Values of sheaves bounded below with finite homology along maps of dg points

The value of a quasi-coherent sheaf at the end of a map of dg points is, up to quasi-isomorphism,
the base change of that at the start.  Over algebras with Noetherian `H₀` and finitely generated
homology it is therefore bounded below with finite homology as soon as that at the start is.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 5.2.

## Main results

* `DerivedGeometry.Prestack.homologyVanishes_valueTuple_of_edge_of_lt`: the lower bound.
* `DerivedGeometry.Prestack.hasFiniteHomology_valueTuple_of_edge`: finite generation.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
  (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) {y y' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The value at the end of a map of dg points is the base change of that at the start. -/
theorem exists_quasiIso_baseChange_valueTuple (e : SSet.Edge y y')
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex R)
    (hy' : (dgPoints.algebra Y).app _ y' = algebraVertex S) :
    ∃ (φ : R.1 ⟶ S.1) (M : SemifreeModule R.1.obj) (N : SemifreeModule S.1.obj)
      (g : (M.baseChange φ.hom).toDGModule ⟶ N.toDGModule),
      valueTuple Y F y = oneTuple R M ∧ valueTuple Y F y' = oneTuple S N ∧
        DGModule.quasiIsomorphisms S.1.obj g := by
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq ((e.map (dgPoints.algebra Y)).ofEq hy hy')
  have he : (dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge := hφ.symm
  have hproj := congrArg (fun a => a.app (op ⦋1⦌) e.edge) (sectionMap_proj F)
  let v : (singleModules k : SSet.{u + 1}) _⦋1⦌ := ⟨(sectionMap Y F).app _ e.edge, by
    have h := congrArg Prod.snd hproj
    exact (mem_ofSimplex_vertex_iff _ _).2 (h.trans rfl)⟩
  obtain ⟨P, Q, f, hf⟩ := SemifreePair.exists_edge_eq v
  have halg : (algebraEdge (SemifreePair.algMap f)).edge = (algebraEdge φ).edge :=
    (moduleFamilyToAlgebra_edge f).symm.trans
      ((congrArg (fun w => (moduleFamilyToAlgebra k).app _ w) hf).trans
        ((congrArg Prod.fst hproj).trans he))
  have h₀ : P.alg = R := congrArg (fun s : (DGAlgebra k) _⦋1⦌ => simplexAlgebra s (0 : Fin 2)) halg
  have h₁ : Q.alg = S := congrArg (fun s : (DGAlgebra k) _⦋1⦌ => simplexAlgebra s (1 : Fin 2)) halg
  obtain ⟨_, M⟩ := P
  obtain ⟨_, N⟩ := Q
  subst h₀ h₁
  refine ⟨SemifreePair.algMap f, M, N, _, ?_, ?_,
    (SemifreePair.isCoCartesianEdge_edge_proj_iff f).1 (hf ▸ isCoCartesianEdge_sectionMap F e.edge)⟩
  · rw [← tupleOf_sectionMap, ← e.src_eq, SSet.δ_naturality_apply,
      show (sectionMap Y F).app _ e.edge = SemifreePair.edge f from hf.symm]
    rfl
  · rw [← tupleOf_sectionMap, ← e.tgt_eq, SSet.δ_naturality_apply,
      show (sectionMap Y F).app _ e.edge = SemifreePair.edge f from hf.symm]
    rfl

/-- A bound below on homology passes along every map of dg points. -/
theorem homologyVanishes_valueTuple_of_edge_of_lt (e : SSet.Edge y y')
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex R)
    (hy' : (dgPoints.algebra Y).app _ y' = algebraVertex S)
    [IsNoetherianRing (CommDGAlgCat.zeroHomology R.1)]
    (hfinR : ∀ n, (DGModule.self R.1.obj).HasFiniteHomology n) {b : ℤ}
    (hlow : ∀ a, ∀ n < b, ((valueTuple Y F y).obj a).toDGModule.HomologyVanishes n)
    (hF : ∀ a n, ((valueTuple Y F y).obj a).toDGModule.HasFiniteHomology n) :
    ∀ a, ∀ n < b, ((valueTuple Y F y').obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨φ, M, N, g, hM, hN, hg⟩ := exists_quasiIso_baseChange_valueTuple F e hy hy'
  rw [hM] at hlow hF
  rw [hN]
  obtain ⟨F', -, hge, hres⟩ := DGModule.exists_finiteCells_resolution
    (IsSemifree.deg_eq_bot R.2) hfinR M.toDGModule (hlow (0 : Fin 1)) (hF (0 : Fin 1))
  obtain ⟨r, i, hri, -⟩ := SemifreeModule.exists_homComp_eq_homId M.isSemifreeResolution_self hres
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective r
  obtain ⟨i, rfl⟩ := QuotientAddGroup.mk_surjective i
  obtain ⟨h, hh, hd⟩ := AddSubgroup.mem_map.1
    (AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq_iff_sub_mem.1 hri))
  rw [zero_add] at hh hd
  intro _ n hn
  refine homologyVanishes_of_quasiIsomorphism hg
    (SemifreeModule.homologyVanishes_baseChange_of_retraction φ.hom r.2 i.2 hh hd fun x hx => ?_)
  obtain rfl : x = 0 := Finsupp.ext fun j => (Submodule.mem_bot k).1
    (IsSemifree.deg_eq_bot S.2 (n - F'.degree j) (by have := hge j; omega) ▸ hx.1 j)
  exact zero_mem _

/-- **Finite generation of homology, below a bound, passes along every map of dg points.** -/
theorem hasFiniteHomology_valueTuple_of_edge (e : SSet.Edge y y')
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex R)
    (hy' : (dgPoints.algebra Y).app _ y' = algebraVertex S)
    [IsNoetherianRing (CommDGAlgCat.zeroHomology R.1)]
    [IsNoetherianRing (CommDGAlgCat.zeroHomology S.1)]
    (hfinR : ∀ n, (DGModule.self R.1.obj).HasFiniteHomology n)
    (hfinS : ∀ n, (DGModule.self S.1.obj).HasFiniteHomology n) {b : ℤ}
    (hlow : ∀ a, ∀ n < b, ((valueTuple Y F y).obj a).toDGModule.HomologyVanishes n)
    (hF : ∀ a n, ((valueTuple Y F y).obj a).toDGModule.HasFiniteHomology n) :
    ∀ a n, ((valueTuple Y F y').obj a).toDGModule.HasFiniteHomology n := by
  obtain ⟨φ, M, N, g, hM, hN, hg⟩ := exists_quasiIso_baseChange_valueTuple F e hy hy'
  rw [hM] at hlow hF
  rw [hN]
  exact fun _ n => (SemifreeModule.hasFiniteHomology_baseChange φ (IsSemifree.deg_eq_bot R.2)
    (IsSemifree.deg_eq_bot S.2) hfinR hfinS M (hlow (0 : Fin 1)) (hF (0 : Fin 1)) n).of_surjOn
      (f := g) (hg n).1

end DerivedGeometry.Prestack

end
