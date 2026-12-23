import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdgeMap
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects
import Canon.Lemmas.DerivedGeometry.EtaleLift.EtaleInvariance
import Canon.Lemmas.DerivedGeometry.FlatDescent.SemilinearBaseChange
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology

/-!
# Faithfully flat maps of animated algebras and of dg algebras

Faithfully flat maps of animated algebras compose and are invariant under invertible maps in the
homotopy category.  A map of semifree algebras whose map of animated algebras is faithfully flat
is faithfully flat, as homotopy groups are homology and semifree algebras have no homology in
negative degree.

## Main results

* `DerivedGeometry.animatedAlgebras.IsFaithfullyFlat.of_homMk_eq`: invariance.
* `DerivedGeometry.isFaithfullyFlatMap_of_toAnimated`: the comparison.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace animatedAlgebras

variable {x y z : (animatedAlgebras k) _⦋0⦌}

/-- Faithfully flat maps compose. -/
theorem IsFaithfullyFlat.comp {e₀₁ : SSet.Edge x y} {e₁₂ : SSet.Edge y z} {e₀₂ : SSet.Edge x z}
    (s : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) (h₀₁ : IsFaithfullyFlat e₀₁.edge)
    (h₁₂ : IsFaithfullyFlat e₁₂.edge) : IsFaithfullyFlat e₀₂.edge := by
  refine ⟨IsFlat.comp s h₀₁.1 h₁₂.1, ?_⟩
  have hd₂ := h₀₁.2
  have hd₀ := h₁₂.2
  rw [← s.d₂] at hd₂
  rw [← s.d₀] at hd₀
  rw [← s.d₁]
  have hP := RingHom.FaithfullyFlat.respectsIso.{u}
  have h₁ := (piZeroMap_map_iff (SimplexCategory.δ 2).op s.simplex hP (i := (0 : Fin 2))
    (j := (1 : Fin 2)) (Fin.zero_le _) (i' := (0 : Fin 3)) (j' := (1 : Fin 3)) rfl rfl
    (Fin.zero_le _)).1 hd₂
  have h₂ := (piZeroMap_map_iff (SimplexCategory.δ 0).op s.simplex hP (i := (0 : Fin 2))
    (j := (1 : Fin 2)) (Fin.zero_le _) (i' := (1 : Fin 3)) (j' := (2 : Fin 3)) rfl rfl
    (Fin.le_last _)).1 hd₀
  refine (piZeroMap_map_iff (SimplexCategory.δ 1).op s.simplex hP (i := (0 : Fin 2))
    (j := (1 : Fin 2)) (Fin.zero_le _) (i' := (0 : Fin 3)) (j' := (2 : Fin 3)) rfl rfl
    (Fin.zero_le _)).2 ?_
  have hcomp := (piZeroChain s.simplex).map_comp (homOfLE (Fin.zero_le (1 : Fin 3)))
    (homOfLE (Fin.le_last (1 : Fin 3)))
  exact (congrArg (fun t => t.hom.toRingHom.FaithfullyFlat) hcomp).mpr
    (RingHom.FaithfullyFlat.stableUnderComposition _ _ h₁ h₂)

/-- An invertible map is faithfully flat. -/
theorem isFaithfullyFlat_of_isInvertibleEdge (e : SSet.Edge x y)
    (he : InfinityCat.IsInvertibleEdge e) : IsFaithfullyFlat e.edge := by
  have hP : IsIso ((piZeroChain (e.edge : (animatedAlgebras k).obj (op ⦋1⦌))).map
      (homOfLE (Fin.zero_le (1 : Fin 2)))) :=
    isIso_map'_of_isInvertibleEdge (e.map (piZero k)) (he.map _)
  exact ⟨(isEtale_of_isInvertibleEdge e he).1, RingHom.FaithfullyFlat.of_bijective
    (ConcreteCategory.bijective_of_isIso
      ((piZeroChain (e.edge : (animatedAlgebras k).obj (op ⦋1⦌))).map
        (homOfLE (Fin.zero_le (1 : Fin 2)))))⟩

/-- **Being faithfully flat is invariant under invertible maps in the homotopy category.** -/
theorem IsFaithfullyFlat.of_homMk_eq {x' y' : (animatedAlgebras k) _⦋0⦌} {e : SSet.Edge x y}
    {e' : SSet.Edge x' y'} {i : SSet.Edge x' x} {j : SSet.Edge y y'}
    (hi : InfinityCat.IsInvertibleEdge i) (hj : InfinityCat.IsInvertibleEdge j)
    (h : homMk (V := (truncation 2).obj (animatedAlgebras k)) e'.toTruncated =
      homMk (V := (truncation 2).obj (animatedAlgebras k)) i.toTruncated ≫
        homMk (V := (truncation 2).obj (animatedAlgebras k)) e.toTruncated ≫
          homMk (V := (truncation 2).obj (animatedAlgebras k)) j.toTruncated)
    (he : IsFaithfullyFlat e.edge) : IsFaithfullyFlat e'.edge := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj (animatedAlgebras k)) i.toTruncated ≫
      homMk (V := (truncation 2).obj (animatedAlgebras k)) e.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff i e g).2 hg.symm
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff g j e').2 (by rw [h, hg, Category.assoc])
  exact ((isFaithfullyFlat_of_isInvertibleEdge i hi).comp s he).comp t
    (isFaithfullyFlat_of_isInvertibleEdge j hj)

end animatedAlgebras

variable {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1)

/-- The homology of a semifree algebra vanishes in negative degrees. -/
theorem subsingleton_homologyModule_of_neg (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) {n : ℤ}
    (hn : n < 0) : Subsingleton (R.1.homologyModule n) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨⟨x, hx, hx'⟩, rfl⟩ := CommDGAlgCat.toHomologyModule_surjective n a
  obtain ⟨⟨y, hy, hy'⟩, rfl⟩ := CommDGAlgCat.toHomologyModule_surjective n b
  refine congrArg _ (Subtype.ext ?_)
  rw [R.2.deg_eq_bot n hn, SetLike.mem_coe, Submodule.mem_bot] at hx hy
  exact hx.trans hy.symm

variable [Algebra ℚ k]

section Simplex

variable {m : SimplexCategoryᵒᵖ} (σ : (DGAlgebra k).obj m) {i j : Fin (m.unop.len + 1)}
  (hij : i ≤ j)

/-- The map of components along a simplex is the map of homology in degree zero, up to the
identifications. -/
theorem homologyZeroMap_simplexMap : CommDGAlgCat.homologyZeroMap (simplexMap σ hij) =
    ((piZeroEquiv σ j).symm.toRingHom.comp
      ((animatedAlgebras.piZeroChain ((toAnimated k).app m σ)).map
        (homOfLE hij)).hom.toRingHom).comp (piZeroEquiv σ i).toRingHom :=
  RingHom.ext fun x => (piZeroEquiv σ j).injective
    ((piZeroEquiv_map σ hij x).trans ((piZeroEquiv σ j).apply_symm_apply _).symm)

set_option synthInstance.maxHeartbeats 100000 in
/-- A base change of homotopy groups along a simplex is one of homology. -/
theorem isSemilinearBaseChange_homologyModuleMap (n : ℕ)
    (h : (animatedAlgebras.homotopyGroupMap n ((toAnimated k).app m σ) hij).IsSemilinearBaseChange) :
    (CommDGAlgCat.homologyModuleMap (simplexMap σ hij) (n : ℤ)).IsSemilinearBaseChange := by
  let a : (simplexAlgebra σ i).1.homologyModule (n : ℤ) →ₛₗ[(piZeroEquiv σ i).toRingHom]
      animatedAlgebras.homotopyGroup n ((toAnimated k).app m σ) i :=
    { toFun := homotopyGroupEquiv σ i n
      map_add' := map_add _
      map_smul' := homotopyGroupEquiv_smul σ i n }
  let b : animatedAlgebras.homotopyGroup n ((toAnimated k).app m σ) j
      →ₛₗ[(piZeroEquiv σ j).symm.toRingHom] (simplexAlgebra σ j).1.homologyModule (n : ℤ) :=
    { toFun := (homotopyGroupEquiv σ j n).symm
      map_add' := map_add _
      map_smul' := fun r x => (homotopyGroupEquiv σ j n).injective (by
        rw [AddEquiv.apply_symm_apply, homotopyGroupEquiv_smul, AddEquiv.apply_symm_apply]
        exact congrArg (· • x) ((piZeroEquiv σ j).apply_symm_apply r).symm) }
  have : RingHomCompTriple (piZeroEquiv σ i).toRingHom
      ((animatedAlgebras.piZeroChain ((toAnimated k).app m σ)).map (homOfLE hij)).hom.toRingHom
      (((animatedAlgebras.piZeroChain ((toAnimated k).app m σ)).map
        (homOfLE hij)).hom.toRingHom.comp (piZeroEquiv σ i).toRingHom) := ⟨rfl⟩
  have : RingHomCompTriple (((animatedAlgebras.piZeroChain ((toAnimated k).app m σ)).map
      (homOfLE hij)).hom.toRingHom.comp (piZeroEquiv σ i).toRingHom)
      (piZeroEquiv σ j).symm.toRingHom (CommDGAlgCat.homologyZeroMap (simplexMap σ hij)) :=
    ⟨((homologyZeroMap_simplexMap σ hij).trans (RingHom.comp_assoc _ _ _)).symm⟩
  have ha : a.IsSemilinearBaseChange := LinearMap.IsSemilinearBaseChange.of_bijective
    (piZeroEquiv σ i).bijective (homotopyGroupEquiv σ i n).bijective
  have hb : b.IsSemilinearBaseChange := LinearMap.IsSemilinearBaseChange.of_bijective
    (piZeroEquiv σ j).symm.bijective (homotopyGroupEquiv σ j n).symm.bijective
  have e : CommDGAlgCat.homologyModuleMap (simplexMap σ hij) (n : ℤ) =
      b.comp ((animatedAlgebras.homotopyGroupMap n ((toAnimated k).app m σ) hij).comp a) :=
    LinearMap.ext fun x => (homotopyGroupEquiv σ j n).injective
      ((homotopyGroupEquiv_map σ n hij x).trans
        ((homotopyGroupEquiv σ j n).apply_symm_apply _).symm)
  rw [e]
  exact (ha.comp h).comp hb

end Simplex

set_option maxHeartbeats 3000000 in
/-- An edge of semifree algebras with faithfully flat map of animated algebras has faithfully
flat map. -/
theorem isFaithfullyFlatMap_simplexMap (σ : (DGAlgebra k) _⦋1⦌)
    (h : animatedAlgebras.IsFaithfullyFlat ((toAnimated k).app (op ⦋1⦌) σ)) :
    CommDGAlgCat.IsFaithfullyFlatMap (simplexMap (m := op ⦋1⦌) σ (Fin.zero_le (1 : Fin 2))) := by
  obtain ⟨⟨-, hb⟩, hff⟩ := h
  refine ⟨?_, fun n => ?_⟩
  · rw [homologyZeroMap_simplexMap]
    exact RingHom.FaithfullyFlat.respectsIso.2 _ _
      (RingHom.FaithfullyFlat.respectsIso.1 _ _ hff)
  rcases lt_or_ge n 0 with hn | hn
  · have := subsingleton_homologyModule_of_neg (simplexAlgebra (m := op ⦋1⦌) σ (0 : Fin 2)) hn
    have := subsingleton_homologyModule_of_neg (simplexAlgebra (m := op ⦋1⦌) σ (1 : Fin 2)) hn
    exact LinearMap.isSemilinearBaseChange_of_subsingleton _
  · obtain ⟨n, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
    exact isSemilinearBaseChange_homologyModuleMap (m := op ⦋1⦌) σ (i := (0 : Fin 2))
      (j := (1 : Fin 2)) (Fin.zero_le (1 : Fin 2)) n (hb n)

/-- **A map of semifree algebras is faithfully flat when its map of animated algebras is.** -/
theorem isFaithfullyFlatMap_of_toAnimated
    (h : animatedAlgebras.IsFaithfullyFlat ((toAnimated k).app (op ⦋1⦌) (algebraEdge φ).edge)) :
    CommDGAlgCat.IsFaithfullyFlatMap φ := by
  have h' := isFaithfullyFlatMap_simplexMap _ h
  generalize hψ : simplexMap (m := op ⦋1⦌) (algebraEdge φ).edge (Fin.zero_le (1 : Fin 2)) = ψ at h'
  rw [simplexMap_algebraEdge φ] at hψ
  subst hψ
  exact h'

end DerivedGeometry

end
