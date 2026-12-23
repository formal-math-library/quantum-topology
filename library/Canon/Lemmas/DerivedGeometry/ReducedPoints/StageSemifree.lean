import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.ReducedPoints.KoszulResolution

/-!
# The stages over a semifree algebra are semifree

Adjoining an odd generator is attaching one cell of degree one, so it keeps an algebra semifree.
Hence the Koszul algebras of powers over a semifree algebra, and their resolutions, are semifree.

## Main results

* `DerivedGeometry.IsSemifree.of_inverse`, `DerivedGeometry.IsSemifree.adjoinOdd`.
* `CommDGAlgCat.isSemifree_koszulStage`, `CommDGAlgCat.isSemifree_resolutionTower`.
-/

universe u

open CategoryTheory Opposite DerivedGeometry

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R R' : CommDGAlgCat.{u} k}

/-- An algebra isomorphic to a semifree algebra is semifree. -/
theorem IsSemifree.of_inverse (hR : IsSemifree R) (f : R ⟶ R') (g : R' ⟶ R) (hfg : f ≫ g = 𝟙 R)
    (hgf : g ≫ f = 𝟙 R') : IsSemifree R' := by
  obtain ⟨ι, o, x, n, hx, hxx, b, hb⟩ := hR
  let e : R.obj.carrier ≃ₗ[k] R'.obj.carrier :=
    LinearEquiv.ofLinearMap f.hom.toAlgHom.toLinearMap g.hom.toAlgHom.toLinearMap
      (LinearMap.ext fun a => congrArg (fun φ : R' ⟶ R' => φ.hom.toAlgHom a) hgf)
      (LinearMap.ext fun a => congrArg (fun φ : R ⟶ R => φ.hom.toAlgHom a) hfg)
  refine ⟨ι, o, fun i => f.hom.toAlgHom (x i), n, fun i => f.hom.map_mem (hx i),
    fun i hi => by rw [← map_mul, hxx i hi, map_zero], b.map e,
    fun a => ?_⟩
  rw [Module.Basis.map_apply, hb]
  show f.hom.toAlgHom (orderedMonomial x a.1) = _
  rw [orderedMonomial, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => map_pow f.hom.toAlgHom (x i) _)

variable [Algebra ℚ k]

/-- An odd generator keeps an algebra semifree. -/
theorem IsSemifree.adjoinOdd {B : CommDGAlgCat.{u} k} (hB : IsSemifree B)
    (G : CommDGAlgCat.zeroCycles B) : IsSemifree (CommDGAlgCat.adjoinOdd G) := by
  have hG : ∀ _ : PUnit.{u + 1}, G.1 ∈ B.obj.deg (((1 : ℕ) : ℤ) - 1) := fun _ => by simpa using G.2.1
  let E := CellExtension.ofCycles B (fun _ : PUnit.{u + 1} => 1) (fun _ => G.1) hG (fun _ => G.2.2)
  obtain ⟨φ, hφ, hφy⟩ := CommDGAlgCat.exists_desc_adjoinOdd G E.incl
    ⟨E.gen PUnit.unit, E.gen_mem PUnit.unit⟩
    (CellExtension.ofCycles_d_gen (B := B) (fun _ : PUnit.{u + 1} => 1) (fun _ => G.1) hG
      (fun _ => G.2.2) PUnit.unit)
  let ψ : E.total ⟶ CommDGAlgCat.adjoinOdd G :=
    CellExtension.liftCycles (fun _ : PUnit.{u + 1} => 1) (fun _ => G.1) hG (fun _ => G.2.2)
      (CommDGAlgCat.toAdjoinOdd G) (y := fun _ => CommDGAlgCat.oddGenerator G)
      (fun _ => by exact CommDGAlgCat.oddGenerator_mem G)
      (fun _ => CommDGAlgCat.d_oddGenerator G)
  have hψ : E.incl ≫ ψ = CommDGAlgCat.toAdjoinOdd G := CellExtension.incl_lift _ _ _
  have hψy : ψ.hom.toAlgHom (E.gen PUnit.unit) = CommDGAlgCat.oddGenerator G :=
    CellExtension.extend_gen (E := E) (CommDGAlgCat.toAdjoinOdd G) (y := fun _ => CommDGAlgCat.oddGenerator G)
      (fun _ => by exact CommDGAlgCat.oddGenerator_mem G) PUnit.unit
  refine IsSemifree.of_inverse (CellExtension.isSemifree_total E hB) ψ φ
    (CellExtension.hom_ext ?_ fun _ => ?_) (CommDGAlgCat.adjoinOdd_hom_ext G ?_ ?_)
  · rw [← Category.assoc, hψ, hφ, Category.comp_id]
  · exact (congrArg φ.hom.toAlgHom hψy).trans hφy
  · rw [← Category.assoc, hφ, hψ, Category.comp_id]
  · exact (congrArg ψ.hom.toAlgHom hφy).trans hψy

end DerivedGeometry

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k}
  (hA : ∀ i : ℤ, i < 0 → ∀ a ∈ A.obj.deg i, a = 0)
  (hH : ∀ q : ℤ, 0 < q → homogeneousCycles A q ≤ homogeneousBoundaries A q)
  (l : List (zeroCycles A))

/-- The Koszul algebras over a semifree algebra are semifree. -/
theorem isSemifree_koszulStage (hR : IsSemifree A) (n : ℕᵒᵖ) :
    IsSemifree ((koszulStage l).tower.obj n) := by
  induction l with
  | nil => exact hR
  | cons f l ih => exact ih.adjoinOdd _

/-- The resolutions over a semifree algebra are semifree. -/
theorem isSemifree_resolutionTower [IsNoetherianRing A.zeroHomology] (hR : IsSemifree A) (j : ℕ) :
    IsSemifree ((resolutionTower hA hH l).obj (op j)) :=
  CellExtension.isSemifree_total _ (isSemifree_koszulStage l hR _)

end CommDGAlgCat
