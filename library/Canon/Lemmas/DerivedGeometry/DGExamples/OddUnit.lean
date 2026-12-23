import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.DerivedGeometry.DGExamples.OddCollapse

/-!
# The unit and the identity of an algebra with a homotopy group of degree one

For the dual numbers with a closed `ε` of degree one, the identity is bijective on every homotopy
group, and the unit `ℚ → ℚ[ε]` is bijective on components and injective on the higher homotopy
groups, of which only the target has one that is not zero.

* `DerivedGeometry.DGExamples.oddIdentityEdge`, `DerivedGeometry.DGExamples.oddUnitEdge`: the
  edges.
-/

noncomputable section

namespace DerivedGeometry.DGExamples

open CategoryTheory Simplicial Opposite CommDGAlgCat animatedAlgebras

section Homology

variable {k : Type} [CommRing k] [Algebra ℚ k] {σ : (DGAlgebra k) _⦋1⦌}
  {φ : (simplexAlgebra σ (0 : Fin 2)).1 ⟶ (simplexAlgebra σ (1 : Fin 2)).1}

set_option synthInstance.maxHeartbeats 100000 in
/-- Along an edge the homotopy groups map as the homology does. -/
theorem bijective_homotopyGroupMap_iff (hφ : simplexMap σ (Fin.zero_le (1 : Fin 2)) = φ) (n : ℕ) :
    Function.Bijective
        (homotopyGroupMap n ((toAnimated k).app (op ⦋1⦌) σ) (Fin.zero_le (1 : Fin 2))) ↔
      Function.Bijective (homologyModuleMap φ (n : ℤ)) := by
  subst hφ
  let e₀ := homotopyGroupEquiv σ (0 : Fin 2) n
  let e₁ := homotopyGroupEquiv σ (1 : Fin 2) n
  have e : ⇑(homotopyGroupMap n ((toAnimated k).app (op ⦋1⦌) σ) (Fin.zero_le (1 : Fin 2))) ∘ ⇑e₀ =
      ⇑e₁ ∘ ⇑(homologyModuleMap (simplexMap σ (Fin.zero_le (1 : Fin 2))) (n : ℤ)) :=
    funext fun x => (homotopyGroupEquiv_map σ n (Fin.zero_le (1 : Fin 2)) x).symm
  exact ((Function.Bijective.of_comp_iff _ e₀.bijective).symm.trans
    (iff_of_eq (congrArg Function.Bijective e))).trans
      (Function.Bijective.of_comp_iff' e₁.bijective _)

/-- The homotopy group at the source of an edge vanishes with the homology there. -/
theorem subsingleton_homotopyGroup_source (n : ℕ)
    (h : Subsingleton ((simplexAlgebra σ (0 : Fin 2)).1.homologyModule (n : ℤ))) :
    Subsingleton (homotopyGroup n ((toAnimated k).app (op ⦋1⦌) σ) (0 : Fin 2)) :=
  @Function.Injective.subsingleton _ _ _
    (homotopyGroupEquiv σ (0 : Fin 2) n).symm.injective h

/-- The homotopy group at the target of an edge is nontrivial with the homology there. -/
theorem nontrivial_homotopyGroup_target (n : ℕ)
    (h : Nontrivial ((simplexAlgebra σ (1 : Fin 2)).1.homologyModule (n : ℤ))) :
    Nontrivial (homotopyGroup n ((toAnimated k).app (op ⦋1⦌) σ) (1 : Fin 2)) :=
  @Function.Injective.nontrivial _ _ h _ (homotopyGroupEquiv σ (1 : Fin 2) n).injective

end Homology

section Edge

variable {k : Type} [CommRing k] [Algebra ℚ k] {R S : {R : CommDGAlgCat.{0} k // IsSemifree R}}
  (φ : R.1 ⟶ S.1)

/-- Along the edge of a map the homotopy groups map as the homology does. -/
theorem bijective_homotopyGroupMap_algebraEdge (n : ℕ)
    (h : Function.Bijective (homologyModuleMap φ (n : ℤ))) :
    Function.Bijective (homotopyGroupMap n ((toAnimated k).app (op ⦋1⦌) (algebraEdge φ).edge)
      (Fin.zero_le (1 : Fin 2))) :=
  (bijective_homotopyGroupMap_iff (σ := (algebraEdge φ).edge) (φ := φ)
    (simplexMap_algebraEdge φ) n).2 h

/-- Along the edge of a map the components map as the homology of degree zero does. -/
theorem bijective_piZeroMap_algebraEdge (h : Function.Bijective (homologyZeroMap φ)) :
    Function.Bijective ((piZeroChain ((toAnimated k).app (op ⦋1⦌) (algebraEdge φ).edge)).map
      (homOfLE (Fin.zero_le (1 : Fin 2)))).hom :=
  bijective_piZeroMap_of_simplexMap (σ := (algebraEdge φ).edge) (φ := φ)
    (simplexMap_algebraEdge φ) h

end Edge

/-- The identity, as an edge. -/
def oddIdentityEdge : (animatedAlgebras ℚ) _⦋1⦌ :=
  (toAnimated ℚ).app (op ⦋1⦌) (algebraEdge (R := ⟨closedOddDual, isSemifree_closedOddDual⟩)
    (S := ⟨closedOddDual, isSemifree_closedOddDual⟩) (𝟙 _)).edge

/-- The unit, as an edge. -/
def oddUnitEdge : (animatedAlgebras ℚ) _⦋1⦌ :=
  (toAnimated ℚ).app (op ⦋1⦌) (algebraEdge (R := ⟨groundAlgebra ℚ, isSemifree_groundAlgebra ℚ⟩)
    (S := ⟨closedOddDual, isSemifree_closedOddDual⟩) (fromGround _)).edge

/-- The identity fixes every homology class. -/
theorem homologyMap_id_apply (x : closedOddDual.obj.homology) :
    DGAlgCat.homologyMap (𝟙 closedOddDual :).hom x = x := by
  obtain ⟨z, rfl⟩ := RingCon.mkₐ_surjective (α := ℚ) _ x
  rfl

/-- The identity is bijective on components. -/
theorem bijective_piZeroMap_oddIdentityEdge : Function.Bijective
    ((piZeroChain oddIdentityEdge).map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom := by
  have h₀ : ∀ r, homologyZeroMap (𝟙 closedOddDual) r = r :=
    fun r => Subtype.ext (homologyMap_id_apply _)
  have h := bijective_piZeroMap_algebraEdge (R := ⟨closedOddDual, isSemifree_closedOddDual⟩)
    (S := ⟨closedOddDual, isSemifree_closedOddDual⟩) (𝟙 closedOddDual)
    ⟨fun a b e => (h₀ a).symm.trans (e.trans (h₀ b)), fun a => ⟨a, h₀ a⟩⟩
  unfold oddIdentityEdge
  exact h

/-- The identity is bijective on every homotopy group. -/
theorem bijective_homotopyGroupMap_oddIdentityEdge (n : ℕ) : Function.Bijective
    (homotopyGroupMap n oddIdentityEdge (Fin.zero_le (1 : Fin 2))) := by
  have hn : ∀ r, homologyModuleMap (𝟙 closedOddDual) (n : ℤ) r = r :=
    fun r => Subtype.ext (homologyMap_id_apply _)
  have h := bijective_homotopyGroupMap_algebraEdge
    (R := ⟨closedOddDual, isSemifree_closedOddDual⟩)
    (S := ⟨closedOddDual, isSemifree_closedOddDual⟩) (𝟙 closedOddDual) n
    ⟨fun a b e => (hn a).symm.trans (e.trans (hn b)), fun a => ⟨a, hn a⟩⟩
  unfold oddIdentityEdge
  exact h

/-- The dual numbers have a class of degree one. -/
theorem nontrivial_homologyModule_odd :
    Nontrivial (closedOddDual.homologyModule ((1 : ℕ) : ℤ)) :=
  let ⟨x, hx, _⟩ := exists_ne_zero_homologyModuleMap_collapse
  ⟨⟨x, 0, hx⟩⟩

section Target

variable {k : Type} [CommRing k] [Algebra ℚ k] {R S : {R : CommDGAlgCat.{0} k // IsSemifree R}}
  (φ : R.1 ⟶ S.1) (n : ℕ)

/-- The source of the edge of a map has the homotopy groups of its algebra. -/
theorem subsingleton_homotopyGroup_algebraEdge
    (h : Subsingleton (R.1.homologyModule (n : ℤ))) :
    Subsingleton (homotopyGroup n ((toAnimated k).app (op ⦋1⦌) (algebraEdge φ).edge) (0 : Fin 2)) :=
  subsingleton_homotopyGroup_source (σ := (algebraEdge φ).edge) n h

/-- The target of the edge of a map has the homotopy groups of its algebra. -/
theorem nontrivial_homotopyGroup_algebraEdge
    (h : Nontrivial (S.1.homologyModule (n : ℤ))) :
    Nontrivial (homotopyGroup n ((toAnimated k).app (op ⦋1⦌) (algebraEdge φ).edge) (1 : Fin 2)) :=
  nontrivial_homotopyGroup_target (σ := (algebraEdge φ).edge) n h

end Target

/-- The identity edge has a nonzero homotopy group of degree one at its target. -/
theorem nontrivial_homotopyGroup_oddIdentityEdge :
    Nontrivial (homotopyGroup 1 oddIdentityEdge (1 : Fin 2)) := by
  have h := nontrivial_homotopyGroup_algebraEdge
    (R := ⟨closedOddDual, isSemifree_closedOddDual⟩)
    (S := ⟨closedOddDual, isSemifree_closedOddDual⟩) (𝟙 closedOddDual) 1
    nontrivial_homologyModule_odd
  unfold oddIdentityEdge
  exact h

/-- The unit is bijective on components. -/
theorem bijective_piZeroMap_oddUnitEdge : Function.Bijective
    ((piZeroChain oddUnitEdge).map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom := by
  have key : ∀ q : ℚ, homologyZeroMap (fromGround closedOddDual)
      (zeroCycleClass (groundAlgebra ℚ) (algebraMap ℚ _ q)) =
      zeroCycleClass closedOddDual (algebraMap ℚ _ q) := fun q => by
    rw [homologyZeroMap_zeroCycleClass]
    exact congrArg _ (Subtype.ext ((fromGround closedOddDual).hom.toAlgHom.commutes q))
  have h₀ : Function.Bijective (homologyZeroMap (fromGround closedOddDual)) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun r hr => ?_, fun r => ?_⟩
    · obtain ⟨a, rfl⟩ := zeroCycleClass_surjective r
      obtain ⟨q, rfl⟩ : ∃ q : ℚ, algebraMap ℚ (zeroCycles (groundAlgebra ℚ)) q = a :=
        ⟨(a.1 : ℚ), Subtype.ext rfl⟩
      obtain ⟨b, -, hb⟩ := (zeroCycleClass_eq_zero_iff _).1 ((key q).symm.trans hr)
      have h0 : (0 : ℚ) = q := congrArg TrivSqZeroExt.fst hb
      rw [← h0, map_zero, map_zero]
    · obtain ⟨a, rfl⟩ := zeroCycleClass_surjective r
      obtain ⟨q, hq⟩ := a.2.1
      exact ⟨_, (key q).trans (congrArg _ (Subtype.ext hq))⟩
  have h := bijective_piZeroMap_algebraEdge (R := ⟨groundAlgebra ℚ, isSemifree_groundAlgebra ℚ⟩)
    (S := ⟨closedOddDual, isSemifree_closedOddDual⟩) (fromGround closedOddDual) h₀
  unfold oddUnitEdge
  exact h

/-- The higher homotopy groups at the source of the unit edge vanish. -/
theorem subsingleton_homotopyGroup_oddUnitEdge (n : ℕ) :
    Subsingleton (homotopyGroup (n + 1) oddUnitEdge (0 : Fin 2)) := by
  have h0 : Subsingleton ((groundAlgebra ℚ).homologyModule ((n + 1 : ℕ) : ℤ)) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨a, rfl⟩ := toHomologyModule_surjective (A := groundAlgebra ℚ) _ x
    obtain ⟨b, rfl⟩ := toHomologyModule_surjective (A := groundAlgebra ℚ) _ y
    have h : ∀ c : homogeneousCycles (groundAlgebra ℚ) ((n + 1 : ℕ) : ℤ), c = 0 := fun c =>
      Subtype.ext (eq_zero_of_mem_groundDeg ℚ (by omega) c.2.1)
    rw [h a, h b]
  have h := subsingleton_homotopyGroup_algebraEdge
    (R := ⟨groundAlgebra ℚ, isSemifree_groundAlgebra ℚ⟩)
    (S := ⟨closedOddDual, isSemifree_closedOddDual⟩) (fromGround closedOddDual) (n + 1) h0
  unfold oddUnitEdge
  exact h

/-- The unit is injective on the higher homotopy groups. -/
theorem injective_homotopyGroupMap_oddUnitEdge (n : ℕ) : Function.Injective
    (homotopyGroupMap (n + 1) oddUnitEdge (Fin.zero_le (1 : Fin 2))) :=
  have := subsingleton_homotopyGroup_oddUnitEdge n
  Function.injective_of_subsingleton _

/-- The unit edge has a nonzero homotopy group of degree one at its target. -/
theorem nontrivial_homotopyGroup_oddUnitEdge :
    Nontrivial (homotopyGroup 1 oddUnitEdge (1 : Fin 2)) := by
  have h := nontrivial_homotopyGroup_algebraEdge
    (R := ⟨groundAlgebra ℚ, isSemifree_groundAlgebra ℚ⟩)
    (S := ⟨closedOddDual, isSemifree_closedOddDual⟩) (fromGround closedOddDual) 1
    nontrivial_homologyModule_odd
  unfold oddUnitEdge
  exact h

/-- A semilinear map that exhibits a base change of a zero module has a zero target. -/
theorem subsingleton_of_isSemilinearBaseChange {R S M N : Type*} [CommRing R] [CommRing S]
    {θ : R →+* S} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [Subsingleton M]
    {g : M →ₛₗ[θ] N} (hg : g.IsSemilinearBaseChange) : Subsingleton N := by
  let := θ.toAlgebra
  let := Module.compHom N θ
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hb : IsBaseChange S
      ({ toFun := g, map_add' := map_add g, map_smul' := fun a x => g.map_smulₛₗ a x } :
        M →ₗ[R] N) := hg
  exact hb.equiv.symm.injective.subsingleton

end DerivedGeometry.DGExamples

end
