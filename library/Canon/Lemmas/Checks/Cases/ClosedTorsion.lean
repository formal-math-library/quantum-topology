/-
The three-torus and the product of the sphere and the circle, with their torsions.
-/
import Canon.EulerStructure.MaximalAbelianTorsion
import Canon.Lemmas.Bordism.ThickenedCircle
import Canon.Lemmas.EulerStructure.IntegralMilnorTorsion
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold.TorusHomologyBound
import Canon.Lemmas.SingularHomology.HurewiczCircle
import Canon.Lemmas.SingularHomology.RationalRank
import Canon.Lemmas.Topology.CWComplex.FiniteSpaces

/-!
# Closed three-manifolds with finite cell structures

The theorems on torsions of three-manifolds speak of closed connected oriented smooth manifolds over
the half-space with a finite CW structure, an Euler structure and a homology orientation, and they
distinguish the first Betti numbers one and at least two.  The three-torus and `S² × S¹` have all
this at once.

## Main statements

* `Checks.ClosedTorsion.exists_threeTorus`: the three-torus, of first Betti number three.
* `Checks.ClosedTorsion.exists_sphereCircle`: `S² × S¹`, with a generator of its first homology.
-/

open AlgebraicTopology Manifold Module Set Topology
open Topology.CWComplex
open scoped Manifold ContDiff

namespace Checks.ClosedTorsion

/-- A torus has a finite CW structure. -/
theorem exists_finite_cwComplex_flatTorus (d : ℕ) :
    ∃ _ : CWComplex (univ : Set (FlatTorus d)), RelCWComplex.Finite (univ : Set (FlatTorus d)) := by
  induction d with
  | zero =>
    have : Subsingleton (FlatTorus 0) := inferInstanceAs (Subsingleton (Fin 0 → UnitAddCircle))
    exact exists_finite_cwComplex_of_points fun A _ => (Set.subsingleton_of_subsingleton).isClosed
  | succ d ih =>
    exact exists_finite_cwComplex_of_homeomorph
      (exists_finite_cwComplex_prod ih UnitAddCircle.exists_finite_cwComplex)
      (FlatTorus.splitHomeomorph d)

/-- The rational Betti numbers of a torus are at most the binomial coefficients. -/
private theorem finite_homology_rat_and_finrank_le (d n : ℕ) :
    Module.Finite ℚ ((singularChainComplexB ℚ (FlatTorus d)).homology n) ∧
      finrank ℚ ((singularChainComplexB ℚ (FlatTorus d)).homology n) ≤ d.choose n :=
  match d, n with
  | d, 0 => by
    have := FlatTorus.isPathConnected_torus d
    let e := singularHomologyZeroLinearEquivOfPathConnected (ModuleCat.of ℚ (ULift.{0} ℚ))
      (FlatTorus d)
    have : Module.Finite ℚ (ULift.{0} ℚ) := Module.Finite.equiv ULift.moduleEquiv.symm
    refine ⟨Module.Finite.equiv e.symm, ?_⟩
    refine (e.finrank_eq.trans (ULift.moduleEquiv.finrank_eq.trans (finrank_self ℚ))).le.trans ?_
    rw [Nat.choose_zero_right]
  | 0, n + 1 => by
    have : Subsingleton (FlatTorus 0) := inferInstanceAs (Subsingleton (Fin 0 → UnitAddCircle))
    have : Subsingleton ((singularChainComplexB ℚ (FlatTorus 0)).homology (n + 1)) :=
      subsingleton_singularHomology_of_totallyDisconnectedSpace (ModuleCat.of ℚ (ULift.{0} ℚ))
        (Nat.succ_ne_zero n) (FlatTorus 0)
    exact ⟨inferInstance, by simp [finrank_zero_of_subsingleton]⟩
  | d + 1, n + 1 => by
    obtain ⟨i₁, h₁⟩ := finite_homology_rat_and_finrank_le d (n + 1)
    obtain ⟨i₀, h₀⟩ := finite_homology_rat_and_finrank_le d n
    obtain ⟨hfin, hle⟩ :=
      @SingularHomology.finite_homology_prod_circle_and_finrank_le ℚ _
        (ModuleCat.of ℚ (ULift.{0} ℚ)) (FlatTorus d) _ n i₁ i₀
    let e := singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℚ (ULift.{0} ℚ)) (n + 1)
      (FlatTorus.splitHomeomorph d)
    refine ⟨Module.Finite.equiv e, ?_⟩
    refine e.finrank_eq.symm.le.trans (hle.trans ?_)
    rw [Nat.choose_succ_succ]
    exact (add_le_add h₁ h₀).trans_eq (add_comm _ _)

open CategoryTheory in
/-- A functor that vanishes on the point, but not on the circle, has dimension at least three on the
three-torus, by the three coordinate circles. -/
private theorem three_le_finrank (F : TopCat.{0} ⥤ ModuleCat.{0} ℚ)
    [Subsingleton (F.obj (TopCat.of PUnit.{1}))] [Nontrivial (F.obj (TopCat.of UnitAddCircle))]
    [Module.Finite ℚ (F.obj (TopCat.of (FlatTorus 3)))] :
    3 ≤ finrank ℚ (F.obj (TopCat.of (FlatTorus 3))) := by
  let i (k : Fin 3) : TopCat.of UnitAddCircle ⟶ TopCat.of (FlatTorus 3) :=
    TopCat.ofHom ⟨fun x => (Pi.single k x : Fin 3 → UnitAddCircle),
      (continuous_pi fun j => by
        by_cases h : j = k
        · exact (continuous_id : Continuous fun x : UnitAddCircle => x).congr fun x => by
            rw [h, Pi.single_eq_same]
            rfl
        · exact (continuous_const :
            Continuous fun _ : UnitAddCircle => (0 : UnitAddCircle)).congr fun x => by
              rw [Pi.single_eq_of_ne h] :
        Continuous fun x : UnitAddCircle => (Pi.single k x : Fin 3 → UnitAddCircle))⟩
  let p (j : Fin 3) : TopCat.of (FlatTorus 3) ⟶ TopCat.of UnitAddCircle :=
    TopCat.ofHom ⟨fun q => q j,
      (continuous_apply j : Continuous fun q : Fin 3 → UnitAddCircle => q j)⟩
  have hs (k : Fin 3) (x : F.obj (TopCat.of UnitAddCircle)) :
      (F.map (p k)).hom ((F.map (i k)).hom x) = x := by
    have h : i k ≫ p k = 𝟙 _ := TopCat.hom_ext (ContinuousMap.ext fun (y : UnitAddCircle) =>
      (by rw [Pi.single_eq_same] : (Pi.single k y : Fin 3 → UnitAddCircle) k = y))
    have h' : F.map (i k) ≫ F.map (p k) = 𝟙 _ :=
      (F.map_comp _ _).symm.trans ((congrArg (fun f => F.map f) h).trans (F.map_id _))
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h') x
  have hn {j k : Fin 3} (hjk : j ≠ k) (x : F.obj (TopCat.of UnitAddCircle)) :
      (F.map (p j)).hom ((F.map (i k)).hom x) = 0 := by
    let u : TopCat.of UnitAddCircle ⟶ TopCat.of PUnit.{1} :=
      TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
    let v : TopCat.of PUnit.{1} ⟶ TopCat.of UnitAddCircle :=
      TopCat.ofHom (ContinuousMap.const _ 0)
    have h : i k ≫ p j = u ≫ v := TopCat.hom_ext (ContinuousMap.ext fun (y : UnitAddCircle) =>
      (by rw [Pi.single_eq_of_ne hjk] : (Pi.single k y : Fin 3 → UnitAddCircle) j = 0))
    have h' : F.map (i k) ≫ F.map (p j) = F.map u ≫ F.map v :=
      (F.map_comp _ _).symm.trans ((congrArg (fun f => F.map f) h).trans (F.map_comp _ _))
    refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h') x).trans ?_
    exact (congrArg (fun z => (F.map v).hom z)
      (Subsingleton.elim ((F.map u).hom x) 0)).trans (F.map v).hom.map_zero
  obtain ⟨c, hc⟩ := exists_ne (0 : F.obj (TopCat.of UnitAddCircle))
  have hli : LinearIndependent ℚ fun k => (F.map (i k)).hom c := by
    refine Fintype.linearIndependent_iff.2 fun g hg j => ?_
    have h := congrArg (fun z => (F.map (p j)).hom z) hg
    simp only [map_sum, map_smul, map_zero] at h
    have h₂ := (Finset.sum_eq_single j (fun k _ hk => by rw [hn hk.symm, smul_zero])
      (fun hj => (hj (Finset.mem_univ j)).elim)).symm.trans h
    rw [hs] at h₂
    exact (smul_eq_zero.1 h₂).resolve_right hc
  exact (Fintype.card_fin 3).symm.trans_le hli.fintype_card_le_finrank

/-- The three-torus, charted over the half-space, has first Betti number three. -/
theorem bettiNumber_one_threeTorus :
    bettiNumber 1 (OverHalfSpace 3 (FlatTorus 3)) = 3 := by
  have hb : bettiNumber 1 UnitAddCircle = 1 := by
    let φ : UnitAddCircle ≃ₜ Circle × PUnit.{1} :=
      (AddCircle.homeomorphCircle one_ne_zero).trans (Homeomorph.prodPUnit Circle).symm
    let ψ := (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 φ).trans
      (Hurewicz.homologyOneCircleProdEquiv
        (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv PUnit.unit)
    rw [bettiNumber_eq_finrank_of_linearEquiv ψ, Module.finrank_self, Nat.cast_one]
  let F : CategoryTheory.Functor TopCat.{0} (ModuleCat.{0} ℚ) :=
    (singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ (ULift.{0} ℚ))
  have hc : finrank ℚ (F.obj (TopCat.of UnitAddCircle)) = 1 :=
    (finrank_homology_rat_eq_bettiNumber UnitAddCircle 1).trans
      ((congrArg (fun c => Cardinal.toNat c) hb).trans (map_one Cardinal.toNat))
  have : Subsingleton (F.obj (TopCat.of PUnit.{1})) :=
    subsingleton_singularHomology_of_totallyDisconnectedSpace (ModuleCat.of ℚ (ULift.{0} ℚ))
      one_ne_zero PUnit.{1}
  have : Nontrivial (F.obj (TopCat.of UnitAddCircle)) :=
    Module.nontrivial_of_finrank_pos (R := ℚ) (zero_lt_one.trans_eq hc.symm)
  have : Module.Finite ℚ (F.obj (TopCat.of (FlatTorus 3))) :=
    (finite_homology_rat_and_finrank_le 3 1).1
  have h : finrank ℚ ((singularChainComplexB ℚ (FlatTorus 3)).homology 1) = 3 :=
    le_antisymm ((finite_homology_rat_and_finrank_le 3 1).2.trans_eq (Nat.choose_one_right 3))
      (three_le_finrank F)
  exact (bettiNumber_eq_of_homotopyEquiv 1 (ModelChange.homeomorph (EuclideanHalfSpace.expChart 3)
    (FlatTorus 3) (chartAt_mem_source_expChart 3 _)).toHomotopyEquiv).symm.trans
      ((Cardinal.toNat_eq_iff (by norm_num)).1
        ((finrank_homology_rat_eq_bettiNumber (FlatTorus 3) 1).symm.trans h))

/-- **The three-torus.**  It has a finite CW structure, and with it an Euler structure, a homology
orientation and a maximal abelian torsion; its first Betti number is three. -/
theorem exists_threeTorus :
    bettiNumber 1 (OverHalfSpace 3 (FlatTorus 3)) = 3 ∧
    ∃ (_ : CWComplex (univ : Set (OverHalfSpace 3 (FlatTorus 3))))
      (_ : CWComplex.Finite (univ : Set (OverHalfSpace 3 (FlatTorus 3))))
      (e : EulerStructure (OverHalfSpace 3 (FlatTorus 3)))
      (w : HomologyOrientation (OverHalfSpace 3 (FlatTorus 3))) (q : _),
      IsMaximalAbelianTorsion e w q := by
  obtain ⟨_, _⟩ := exists_finite_cwComplex_of_homeomorph (exists_finite_cwComplex_flatTorus 3)
    (ModelChange.homeomorph (EuclideanHalfSpace.expChart 3) (FlatTorus 3)
      (chartAt_mem_source_expChart 3 _))
  have : ConnectedSpace (FlatTorus 3) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
  exact ⟨bettiNumber_one_threeTorus, _, _, exists_isMaximalAbelianTorsion
    ⟨OverHalfSpace.orientation 3 (FlatTorus.orientation 3)⟩⟩

/-- The product of the sphere and the circle, charted over the half-space, as a product. -/
noncomputable def sphereCircle :
    OverHalfSpace 3 BordismB.SphereCircle.Carrier ≃ₜ
      Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ((ModelChange.homeomorph (EuclideanHalfSpace.expChart 3) BordismB.SphereCircle.Carrier
    (chartAt_mem_source_expChart 3 _)).symm.trans BordismB.SphereCircle.prod.toHomeomorph).trans
    (Homeomorph.prodComm _ _)

/-- **`S² × S¹`.**  It has a finite CW structure, and with it an Euler structure, a homology
orientation and a maximal abelian torsion; its first homology group is infinite cyclic. -/
theorem exists_sphereCircle :
    (∃ (α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (OverHalfSpace 3 BordismB.SphereCircle.Carrier))) ≃+ ℤ) (c : _), α c = 1) ∧
    bettiNumber 1 (OverHalfSpace 3 BordismB.SphereCircle.Carrier) = 1 ∧
    ∃ (_ : CWComplex (univ : Set (OverHalfSpace 3 BordismB.SphereCircle.Carrier)))
      (_ : CWComplex.Finite (univ : Set (OverHalfSpace 3 BordismB.SphereCircle.Carrier)))
      (e : EulerStructure (OverHalfSpace 3 BordismB.SphereCircle.Carrier))
      (w : HomologyOrientation (OverHalfSpace 3 BordismB.SphereCircle.Carrier)) (q : _),
      IsMaximalAbelianTorsion e w q := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  let ψ := (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 1
    sphereCircle).trans (Hurewicz.homologyOneCircleProdEquiv
      (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
      (Classical.arbitrary (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))
  refine ⟨⟨ψ.toAddEquiv, ψ.symm 1, ψ.apply_symm_apply 1⟩, ?_, ?_⟩
  · rw [bettiNumber_eq_finrank_of_linearEquiv ψ, Module.finrank_self, Nat.cast_one]
  · obtain ⟨_, _⟩ := exists_finite_cwComplex_of_homeomorph
      (exists_finite_cwComplex_prod
        (exists_finite_cwComplex_of_homeomorph UnitAddCircle.exists_finite_cwComplex
          (AddCircle.homeomorphCircle one_ne_zero))
        (EuclideanSpace.exists_finite_cwComplex_sphere 2)) sphereCircle.symm
    exact ⟨_, _, exists_isMaximalAbelianTorsion
      ⟨OverHalfSpace.orientation 3 BordismB.SphereCircle.manifold.orientation⟩⟩

end Checks.ClosedTorsion
