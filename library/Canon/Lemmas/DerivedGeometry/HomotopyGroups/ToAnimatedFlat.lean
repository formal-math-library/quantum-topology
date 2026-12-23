import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.DerivedGeometry.Etale
import Canon.Lemmas.DerivedGeometry.AnimatedDG.Conservative
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdgeMap
import Canon.Lemmas.DerivedGeometry.FlatDescent.SemilinearBaseChange

/-!
# Flatness of dg algebras and of their animated algebras

For a `ℚ`-algebra `k`, a map of semifree dg algebras whose animated edge is flat is flat: the
identification of components with `H₀` and of homotopy groups with homology is natural along the
edge, and homology in negative degrees vanishes.

## Main results

* `DerivedGeometry.isFlatMap_of_isFlat`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

namespace DerivedGeometry

open CommDGAlgCat

variable {k : Type u} [CommRing k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
variable [Algebra ℚ k]

/-- Along a simplex, `H₀` is flat where `π₀` is. -/
theorem flat_homologyZeroMap_simplexMap {m : SimplexCategoryᵒᵖ} (σ : (DGAlgebra k).obj m)
    {i j : Fin (m.unop.len + 1)} (h : i ≤ j)
    (hf : ((animatedAlgebras.piZeroChain ((toAnimated k).app m σ)).map (homOfLE h)).hom.toRingHom.Flat) :
    (homologyZeroMap (simplexMap σ h)).Flat := by
  have e : homologyZeroMap (simplexMap σ h) =
      ((piZeroEquiv σ j).symm.toRingHom.comp
        ((animatedAlgebras.piZeroChain ((toAnimated k).app m σ)).map (homOfLE h)).hom.toRingHom).comp
          (piZeroEquiv σ i).toRingHom :=
    RingHom.ext fun r => ((piZeroEquiv σ j).symm_apply_apply _).symm.trans
      (congrArg (piZeroEquiv σ j).symm (piZeroEquiv_map σ h r))
  rw [e]
  exact RingHom.Flat.respectsIso.2 _ (piZeroEquiv σ i)
    (RingHom.Flat.respectsIso.1 _ (piZeroEquiv σ j).symm hf)

/-- The inverse identification of the components is natural along a simplex. -/
theorem piZeroEquiv_symm_map {m : SimplexCategoryᵒᵖ} (σ : (DGAlgebra k).obj m)
    {i j : Fin (m.unop.len + 1)} (h : i ≤ j)
    (r : (animatedAlgebras.piZeroChain ((toAnimated k).app m σ)).obj i) :
    (piZeroEquiv σ j).symm
        (((animatedAlgebras.piZeroChain ((toAnimated k).app m σ)).map (homOfLE h)).hom r) =
      homologyZeroMap (simplexMap σ h) ((piZeroEquiv σ i).symm r) :=
  (piZeroEquiv σ j).symm_apply_eq.2 ((congrArg _ ((piZeroEquiv σ i).apply_symm_apply r)).symm.trans
    (piZeroEquiv_map σ h _).symm)

set_option synthInstance.maxHeartbeats 100000 in
/-- The inverse identification of the homotopy groups is semilinear. -/
theorem homotopyGroupEquiv_symm_smul {m : SimplexCategoryᵒᵖ} (σ : (DGAlgebra k).obj m)
    (i : Fin (m.unop.len + 1)) (n : ℕ)
    (r : (animatedAlgebras.piZeroChain ((toAnimated k).app m σ)).obj i)
    (x : animatedAlgebras.homotopyGroup n ((toAnimated k).app m σ) i) :
    (homotopyGroupEquiv σ i n).symm (r • x) =
      (piZeroEquiv σ i).symm r • (homotopyGroupEquiv σ i n).symm x :=
  (homotopyGroupEquiv σ i n).symm_apply_eq.2 (by
    rw [homotopyGroupEquiv_smul, RingEquiv.apply_symm_apply, AddEquiv.apply_symm_apply])

/-- The inverse identification of the homotopy groups is natural along a simplex. -/
theorem homotopyGroupEquiv_symm_map {m : SimplexCategoryᵒᵖ} (σ : (DGAlgebra k).obj m) (n : ℕ)
    {i j : Fin (m.unop.len + 1)} (h : i ≤ j)
    (x : animatedAlgebras.homotopyGroup n ((toAnimated k).app m σ) i) :
    (homotopyGroupEquiv σ j n).symm
        (animatedAlgebras.homotopyGroupMap n ((toAnimated k).app m σ) h x) =
      homologyModuleMap (simplexMap σ h) (n : ℤ) ((homotopyGroupEquiv σ i n).symm x) :=
  (homotopyGroupEquiv σ j n).symm_apply_eq.2
    ((congrArg _ ((homotopyGroupEquiv σ i n).apply_symm_apply x)).symm.trans
      (homotopyGroupEquiv_map σ n h _).symm)

set_option synthInstance.maxHeartbeats 100000 in
/-- Along a simplex, homology in a degree `N ≥ 0` is a base change where the homotopy group is. -/
theorem isSemilinearBaseChange_homologyModuleMap_simplexMap {m : SimplexCategoryᵒᵖ}
    (σ : (DGAlgebra k).obj m) (N : ℕ) {i j : Fin (m.unop.len + 1)} (h : i ≤ j)
    (hb : (animatedAlgebras.homotopyGroupMap N ((toAnimated k).app m σ) h).IsSemilinearBaseChange) :
    (homologyModuleMap (simplexMap σ h) (N : ℤ)).IsSemilinearBaseChange := by
  exact hb.of_equiv _ (piZeroEquiv σ i).symm.toRingHom (piZeroEquiv σ j).symm.toRingHom
    (homotopyGroupEquiv σ i N).symm.toAddMonoidHom
    (homotopyGroupEquiv σ j N).symm.toAddMonoidHom
    (piZeroEquiv σ j).symm.surjective (homotopyGroupEquiv σ i N).symm.surjective
    (homotopyGroupEquiv σ j N).symm.bijective (piZeroEquiv_symm_map σ h)
    (homotopyGroupEquiv_symm_smul σ i N) (homotopyGroupEquiv_symm_smul σ j N)
    (homotopyGroupEquiv_symm_map σ N h)

/-- Along a simplex, homology is a base change in every degree where the homotopy groups are. -/
theorem isHomologyBaseChange_simplexMap {m : SimplexCategoryᵒᵖ}
    (σ : (DGAlgebra k).obj m) {i j : Fin (m.unop.len + 1)} (h : i ≤ j)
    (hb : ∀ N, (animatedAlgebras.homotopyGroupMap N ((toAnimated k).app m σ) h).IsSemilinearBaseChange) :
    IsHomologyBaseChange (simplexMap σ h) := fun n => by
  obtain hn | ⟨N, rfl⟩ : n < 0 ∨ ∃ N : ℕ, n = N := by
    obtain hn | hn := lt_or_ge n 0
    · exact .inl hn
    · exact .inr ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
  · have hzero : ∀ (A : SemifreeObj k), Subsingleton (A.1.homologyModule n) := fun A =>
      subsingleton_of_forall_eq 0 fun z => by
        obtain ⟨c, rfl⟩ := toHomologyModule_surjective _ z
        obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree A.2
        rw [show c = 0 from Subtype.ext (G.eq_zero_of_neg hn c.2.1), map_zero]
    have := hzero (simplexAlgebra σ i)
    have := hzero (simplexAlgebra σ j)
    exact LinearMap.isSemilinearBaseChange_of_subsingleton _
  · exact isSemilinearBaseChange_homologyModuleMap_simplexMap σ N h (hb N)

-- Unfolding `IsFlat` at an edge into the statements at its two vertices is slow.
set_option maxHeartbeats 1000000 in
/-- An edge of dg algebras whose animated edge is flat has a flat map. -/
theorem isFlatMap_simplexMap (σ : (DGAlgebra k).obj (op ⦋1⦌))
    (h : animatedAlgebras.IsFlat ((toAnimated k).app (op ⦋1⦌) σ)) :
    IsFlatMap (simplexMap σ (Fin.zero_le (1 : Fin 2))) :=
  ⟨flat_homologyZeroMap_simplexMap σ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le 1) h.1,
    isHomologyBaseChange_simplexMap σ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le 1) h.2⟩

/-- **A map of semifree algebras with flat animated edge is flat.** -/
theorem isFlatMap_of_isFlat (φ : R.1 ⟶ S.1)
    (h : animatedAlgebras.IsFlat ((toAnimated k).app _ (algebraEdge φ).edge)) :
    IsFlatMap φ := by
  have := isFlatMap_simplexMap (algebraEdge φ).edge h
  exact Eq.mp (congrArg IsFlatMap (simplexMap_algebraEdge φ)) this

end DerivedGeometry
