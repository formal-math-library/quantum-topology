import Canon.AlgebraicTopology.CupProduct
import Canon.AlgebraicTopology.EquivariantCohomology.Transgression
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Orbit.SphereValues
import Canon.Lemmas.Gauge.ClassicalGroupTopology
import Canon.Lemmas.KTheory.FHT.PointSplitting
import Canon.Lemmas.KTheory.Transgression.CircleRestriction
import Canon.Lemmas.KTheory.Transgression.GroupFilling
import Canon.Lemmas.KTheory.Transgression.Onto
import Canon.Lemmas.KTheory.Transgression.SpecialUnitaryLevel
import Canon.Lemmas.FurtherNotions.Transgression.CircleLevel
import Canon.Lie.CompactForm.Sanity
import Canon.Topology.GSpace.UniversalFree.Sanity

/-!
# Tests for the transgression to the conjugation action

* For the circle group, a compact Lie group, the first Chern class of `BG` transgresses to the
  generator of the first cohomology of the group, and the level `c²` has a twisting whose integral
  over the group is `2 c`.
* For a compact, simply connected group the transgression is an isomorphism from the levels
  `H⁴(BG; ℤ)` to `H³_G(G; ℤ)`.
* For `SU(2)` the twistings are the multiples of the one of the level one, and the twisting of the
  level `m`, integrated over the maximal torus, is `2 m c`.
* For the integers, with the real line as `EG`, the first cohomology of `BG`, the circle, has a
  generator whose transgression at the class `[0, k]` is `k`: the loop runs `k` times forwards.
* On the free loops of the circle the transgression of the generator is the winding number.
* For the torus, the integral over the first circle of the product of the two generators is the
  generator of the second.
* The transgression can be computed with any equivariant choice of paths; the loop of `[e, g]`
  starts at the image of `e`.
-/

section TransgressionTests

open CategoryTheory MonoidalCategory Simplicial Opposite AlgebraicTopology SingularSimplex

/-- A cocycle of the circle with value `1` on the loop once around. -/
theorem exists_unitCocycle :
    ∃ w : singularCocyclesB ℤ Circle ℤ 1,
      (w : singularCochain Circle ℤ 1) (ofPath (Circle.loop 0 1)) = 1 ∧
        (Submodule.Quotient.mk w : singularCohomologyB ℤ Circle ℤ 1) =
          (singularCohomologyOneCircle ℤ ℤ).symm 1 := by
  obtain ⟨w, hw⟩ := singularCohomologyB.exists_mk_eq
    ((singularCohomologyOneCircle ℤ ℤ).symm (1 : ℤ))
  exact ⟨w, by rw [← singularCohomologyOneCircle_mk w, hw, LinearEquiv.apply_symm_apply], hw⟩

/-- A cocycle of degree one vanishes on a constant simplex. -/
theorem cocycle_const_eq_zero {X : Type} [TopologicalSpace X]
    (w : singularCocyclesB ℤ X ℤ 1) (x : X) :
    (w : singularCochain X ℤ 1) (ofMap (ContinuousMap.const _ x)) = 0 := by
  have h := congrFun (mem_singularCocycles_iff.1 w.2) (ofMap (ContinuousMap.const _ x))
  have e : ∀ i : Fin 3, (TopCat.toSSet.obj (TopCat.of X)).δ i (ofMap (ContinuousMap.const _ x)) =
      ofMap (ContinuousMap.const _ x) := fun i => ext_toMap fun _ => rfl
  simpa [singularCoboundary, Fin.sum_univ_three, e] using h

/-- The integral over the first circle of the product of the generators of the two circles of
the torus is the generator of the second. -/
theorem slantCircle_cupProduct_generators :
    singularCohomologyOneCircle ℤ ℤ (slantCircle Circle 1
      (cupProductB (LinearMap.mul ℤ ℤ)
        (singularCohomologyB.map ℤ ℤ 1 (ContinuousMap.fst : C(Circle × Circle, Circle))
          ((singularCohomologyOneCircle ℤ ℤ).symm 1))
        (singularCohomologyB.map ℤ ℤ 1 (ContinuousMap.snd : C(Circle × Circle, Circle))
          ((singularCohomologyOneCircle ℤ ℤ).symm 1)))) = 1 := by
  obtain ⟨w, hw, hw'⟩ := exists_unitCocycle
  rw [← hw']
  refine (singularCohomologyOneCircle_mk _).trans ?_
  let σ := ofPath (Circle.loop 0 1)
  let q := circleSweep Circle
  change ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) •
    cochainCup (LinearMap.mul ℤ ℤ) 1 1
      (singularCochainMap ℤ ℤ 1 (ContinuousMap.fst : C(Circle × Circle, Circle)) w.1)
      (singularCochainMap ℤ ℤ 1 (ContinuousMap.snd : C(Circle × Circle, Circle)) w.1)
      (prismSimplex q σ i) = 1
  have hfront : frontFace 1 (1 + 1) = SimplexCategory.δ 2 := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    fin_cases i <;> rfl
  have hback : backFace 1 (1 + 1) = SimplexCategory.δ 0 := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    fin_cases i <;> rfl
  let S := TopCat.toSSet.obj (TopCat.of (Circle × Circle))
  have hval : ∀ i : Fin 2, cochainCup (LinearMap.mul ℤ ℤ) 1 1
      (singularCochainMap ℤ ℤ 1 (ContinuousMap.fst : C(Circle × Circle, Circle)) w.1)
      (singularCochainMap ℤ ℤ 1 (ContinuousMap.snd : C(Circle × Circle, Circle)) w.1)
      (prismSimplex q σ i) =
      singularCochainMap ℤ ℤ 1 (ContinuousMap.fst : C(Circle × Circle, Circle)) w.1
          (S.δ 2 (prismSimplex q σ i)) *
        singularCochainMap ℤ ℤ 1 (ContinuousMap.snd : C(Circle × Circle, Circle)) w.1
          (S.δ 0 (prismSimplex q σ i)) := fun i => by
    change LinearMap.mul ℤ ℤ _ _ = _
    rw [hfront, hback]
    rfl
  have e0 : S.δ 0 (prismSimplex q σ 0) = prismLevelSimplex q σ 0 := δ_castSucc_prismSimplex q σ 0
  have e2 : S.δ 2 (prismSimplex q σ 0) =
      prismSimplex q ((TopCat.toSSet.obj (TopCat.of Circle)).δ 1 σ) 0 :=
    δ_succ_prismSimplex_castSucc q σ (i := 0) (k := 1) (by decide)
  have e2' : S.δ 2 (prismSimplex q σ 1) = prismLevelSimplex q σ 2 := δ_succ_prismSimplex q σ 1
  have vfst : (w : singularCochain Circle ℤ 1) ((TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.fst : C(Circle × Circle, Circle)))).app (op ⦋1⦌)
        (prismSimplex q ((TopCat.toSSet.obj (TopCat.of Circle)).δ 1 σ) 0)) = 1 := by
    refine (congrArg w.1 (ext_toMap (t := ofPath (Circle.loop 0 1)) fun z => ?_)).trans hw
    rw [toMap_ofPath]
    change Circle.exp (2 * Real.pi * ((prismMap (0 : Fin 1) z).2 : ℝ)) =
      Circle.exp (0 + (1 : ℤ) * (z 1) * (2 * Real.pi))
    congr 1
    rw [show ((prismMap (0 : Fin 1) z).2 : ℝ) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin 2 => (0 : Fin 1).castSucc < k), z k from rfl]
    rw [show Finset.univ.filter (fun k : Fin 2 => (0 : Fin 1).castSucc < k) = {1} by decide]
    simp [mul_comm]
  have vsnd : (w : singularCochain Circle ℤ 1) ((TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.snd : C(Circle × Circle, Circle)))).app (op ⦋1⦌)
        (prismLevelSimplex q σ 0)) = 1 := by
    refine (congrArg w.1 (ext_toMap (t := σ) fun z => ?_)).trans hw
    rfl
  have vbot : (w : singularCochain Circle ℤ 1) ((TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.fst : C(Circle × Circle, Circle)))).app (op ⦋1⦌)
        (prismLevelSimplex q σ 2)) = 0 := by
    refine (congrArg w.1 (ext_toMap (t := ofMap (ContinuousMap.const _ 1)) fun z => ?_)).trans
      (cocycle_const_eq_zero w 1)
    rw [toMap_ofMap]
    change Circle.exp (2 * Real.pi * ((prismLevel (n := 1) 2 z).2 : ℝ)) = 1
    rw [prismLevel_succ]
    simp
  rw [Fin.sum_univ_two, hval, hval, e0, e2, e2']
  simp only [singularCochainMap, LinearMap.funLeft_apply]
  rw [vfst, vsnd, vbot]
  simp

/-- On the free loops of the circle the transgression of the generator is the winding number. -/
theorem exists_freeLoopTransgression_circle :
    ∃ φ : singularCocyclesB ℤ C(Circle, Circle) ℤ 0,
      freeLoopTransgression Circle 0 ((singularCohomologyOneCircle ℤ ℤ).symm 1) =
          Submodule.Quotient.mk φ ∧
        ∀ k : ℤ, (φ : singularCochain C(Circle, Circle) ℤ 0) (vertexAt (Circle.zpowMap k)) = k := by
  obtain ⟨w, hw, hw'⟩ := exists_unitCocycle
  rw [← hw']
  let ev : C(Circle × C(Circle, Circle), Circle) :=
    ⟨fun p => p.2 p.1, continuous_snd.eval continuous_fst⟩
  refine ⟨⟨prismCochain (circleSweep _) 0 (singularCochainMap ℤ ℤ 1 ev w.1),
    prismCochain_mem_singularCocycles (homotopySlice_circleSweep _) 0
      (singularCocycleMap ℤ ℤ 1 _ w).2⟩, rfl, fun k => ?_⟩
  have hk : (w : singularCochain Circle ℤ 1)
      ((TopCat.toSSet.map (TopCat.ofHom (Circle.zpowMap k))).app (op ⦋1⦌)
        (ofPath (Circle.loop 0 1))) = k := by
    have h := singularCohomologyOneCircle_map_zpow (R := ℤ) (A := ℤ) k (Submodule.Quotient.mk w)
    rw [singularCohomologyOneCircle_mk w, hw, smul_eq_mul, mul_one] at h
    exact ((singularCohomologyOneCircle_mk _).symm.trans h)
  refine Eq.trans ?_ hk
  change ∑ i : Fin 1, (-1 : ℤ) ^ (i : ℕ) • (w : singularCochain Circle ℤ 1)
    ((TopCat.toSSet.map (TopCat.ofHom ev)).app (op ⦋1⦌)
      (prismSimplex (circleSweep _) (vertexAt (Circle.zpowMap k)) i)) = _
  rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
  refine congrArg w.1 (ext_toMap fun z => ?_)
  change (Circle.exp (2 * Real.pi * ((prismMap (0 : Fin 1) z).2 : ℝ))) ^ k =
    (toMap (ofPath (Circle.loop 0 1)) z) ^ k
  rw [toMap_ofPath]
  change _ = Circle.exp (0 + (1 : ℤ) * (z 1) * (2 * Real.pi)) ^ k
  rw [show ((prismMap (0 : Fin 1) z).2 : ℝ) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin 2 => (0 : Fin 1).castSucc < j), z j from rfl,
    show Finset.univ.filter (fun j : Fin 2 => (0 : Fin 1).castSucc < j) = {1} by decide]
  simp only [Finset.sum_singleton, Int.cast_one, one_mul, zero_add, mul_comm (z 1) _]

/-- Every equivariant choice of paths computes the transgression. -/
theorem transgression_eq_of_pathToTranslate {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (EG : TopGSpace G)
    (hEG : TopGSpace.IsUniversalFree G EG) (n : ℕ) (R : TopGSpace.PathToTranslate EG)
    (a : singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ (n + 1)) :
    TopGSpace.transgression EG hEG n a = singularCohomologyB.map ℤ ℤ n R.loop
      (freeLoopTransgression (Action.orbitSpace.obj EG.obj) n a) := by
  rw [TopGSpace.transgression_eq EG hEG n R]
  rfl

/-- The loop of `[e, g]` starts at the image of `e`. -/
theorem loop_apply_one {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (EG : TopGSpace G) (R : TopGSpace.PathToTranslate EG) (e : EG.obj.V) (g : G) :
    R.loop (Quot.mk _ (e, g)) 1 = Action.orbitProjection EG.obj e := by
  rw [show (1 : Circle) = Circle.exp (2 * Real.pi * ((0 : unitInterval) : ℝ)) by simp]
  exact (loopsOfPaths_circleExp R.orbitPath R.orbitPath_one _ 0).trans
    (congrArg (Action.orbitProjection EG.obj) (R.path_zero e g))

section Circle

open TopGSpace.CircleUniversalSphere

/-- **On a level.**  For the circle group `G`, with the infinite sphere as `EG` and `c` the first
Chern class of `BG`, the twisting of `c²`, integrated over `G`, is `2 c`, which is not zero. -/
theorem slantCircle_transgression_level :
    slantCircle _ 2 (singularCohomologyB.map ℤ ℤ 3 productMap
      (TopGSpace.transgression space isUniversalFree 3
        (cupProductB (p := 2) (q := 2) (LinearMap.mul ℤ ℤ) chern chern))) = (2 : ℤ) • chern ∧
      (2 : ℤ) • chern ≠ 0 :=
  ⟨slantCircle_transgression_chern_sq, fun h => two_ne_zero ((zsmul_chern_eq_zero_iff 2).1 h)⟩

/-- The class `c` itself goes to the generator of the first cohomology of `G` on each fibre of
`EG ×_G G → BG`. -/
theorem transgression_fibre_eq_one (e : Point) :
    singularCohomologyOneCircle ℤ ℤ (singularCohomologyB.map ℤ ℤ 1 (fibreMap e)
      (TopGSpace.transgression space isUniversalFree 1 chern)) = 1 :=
  singularCohomologyOneCircle_transgression_chern e

end Circle

/-- The line with the translations by the integers. -/
abbrev intLine : TopGSpace (Multiplicative ℤ) :=
  ⟨{  V := TopCat.of ℝ
      ρ :=
        { toFun k := TopCat.ofHom ⟨fun x => (k.toAdd : ℝ) + x, by fun_prop⟩
          map_one' := TopCat.ext fun x : ℝ => show ((0 : ℤ) : ℝ) + x = x by simp
          map_mul' k l := TopCat.ext fun x : ℝ =>
            show ((k.toAdd + l.toAdd : ℤ) : ℝ) + x = k.toAdd + (l.toAdd + x) by
              push_cast; ring } },
    show Continuous fun p : Multiplicative ℤ × ℝ => (p.1.toAdd : ℝ) + p.2 from
      ((continuous_of_discreteTopology (f := fun k : Multiplicative ℤ => (k.toAdd : ℝ))).comp
        continuous_fst).add continuous_snd⟩

/-- The image of a point of the line in the circle. -/
noncomputable def lineToCircle : C(Action.orbitSpace.obj intLine.obj, Circle) :=
  ⟨Quot.lift (fun x : ℝ => Circle.exp (2 * Real.pi * x)) fun (x y : ℝ) ⟨g, hg⟩ => by
      obtain rfl : (g.toAdd : ℝ) + x = y := hg
      rw [mul_add, Circle.exp_add, mul_comm (2 * Real.pi) ((g.toAdd : ℤ) : ℝ),
        Circle.exp_int_mul_two_pi, one_mul],
    continuous_quot_lift _ (by fun_prop)⟩

/-- The straight paths from `e` to its translates. -/
noncomputable def straightPath : TopGSpace.PathToTranslate intLine :=
  ⟨⟨fun p : unitInterval × (ℝ × Multiplicative ℤ) =>
    (p.2.1 + (p.1 : ℝ) * (p.2.2.toAdd : ℝ) : ℝ),
    (continuous_fst.comp continuous_snd).add ((continuous_subtype_val.comp continuous_fst).mul
      ((continuous_of_discreteTopology (f := fun k : Multiplicative ℤ => (k.toAdd : ℝ))).comp
        (continuous_snd.comp continuous_snd)))⟩,
  fun (e : ℝ) g => by
    change e + ((0 : unitInterval) : ℝ) * (g.toAdd : ℝ) = e
    simp,
  fun (e : ℝ) g => by
    change e + ((1 : unitInterval) : ℝ) * (g.toAdd : ℝ) = (g.toAdd : ℝ) + e
    simp [add_comm],
  fun k t (e : ℝ) g => by
    change ((k.toAdd : ℝ) + e) + (t : ℝ) * ((k * g * k⁻¹).toAdd : ℝ) =
      (k.toAdd : ℝ) + (e + (t : ℝ) * (g.toAdd : ℝ))
    rw [mul_comm k g, mul_inv_cancel_right, add_assoc]⟩

/-- For the integers, with the line as `EG`, the transgression of the generator of the circle `BG`
has the value `k` at `[0, k]`. -/
theorem exists_transgression_int_generator :
    ∃ (h : TopGSpace.IsUniversalFree (Multiplicative ℤ) intLine)
      (φ : singularCocyclesB ℤ ((TopGSpace.borelConstruction intLine).obj
        (TopGSpace.conjugation (Multiplicative ℤ))) ℤ 0),
      TopGSpace.transgression intLine h 0 (singularCohomologyB.map ℤ ℤ 1 lineToCircle
          ((singularCohomologyOneCircle ℤ ℤ).symm 1)) = Submodule.Quotient.mk φ ∧
      ∀ k : ℤ, (φ : singularCochain ((TopGSpace.borelConstruction intLine).obj
          (TopGSpace.conjugation (Multiplicative ℤ))) ℤ 0)
        (vertexAt (X := (TopGSpace.borelConstruction intLine).obj
          (TopGSpace.conjugation (Multiplicative ℤ)))
          (Quot.mk _ ((0 : ℝ), Multiplicative.ofAdd k))) = k := by
  have hI : TopGSpace.IsUniversalFree (Multiplicative ℤ) intLine :=
    TopGSpace.isUniversalFree_realLine
  refine ⟨hI, ?_⟩
  obtain ⟨w, hw, hw'⟩ := exists_unitCocycle
  rw [← hw', TopGSpace.transgression_eq intLine _ 0 straightPath]
  refine ⟨singularCocycleMap ℤ ℤ 0 straightPath.loop
    ⟨prismCochain (circleSweep _) 0 (singularCochainMap ℤ ℤ 1
      ⟨fun p : Circle × C(Circle, Action.orbitSpace.obj intLine.obj) => p.2 p.1,
        continuous_snd.eval continuous_fst⟩ (singularCochainMap ℤ ℤ 1 lineToCircle w.1)),
      prismCochain_mem_singularCocycles (homotopySlice_circleSweep _) 0
        (singularCocycleMap ℤ ℤ 1 _ (singularCocycleMap ℤ ℤ 1 lineToCircle w)).2⟩, rfl, fun k => ?_⟩
  have hk : (w : singularCochain Circle ℤ 1)
      ((TopCat.toSSet.map (TopCat.ofHom (Circle.zpowMap k))).app (op ⦋1⦌)
        (ofPath (Circle.loop 0 1))) = k := by
    have h := singularCohomologyOneCircle_map_zpow (R := ℤ) (A := ℤ) k (Submodule.Quotient.mk w)
    rw [singularCohomologyOneCircle_mk w, hw, smul_eq_mul, mul_one] at h
    exact ((singularCohomologyOneCircle_mk _).symm.trans h)
  refine Eq.trans ?_ hk
  let X := (TopGSpace.borelConstruction intLine).obj
    (TopGSpace.conjugation (Multiplicative ℤ))
  let B := Action.orbitSpace.obj intLine.obj
  let b : X := Quot.mk _ ((0 : ℝ), Multiplicative.ofAdd k)
  let ev : C(Circle × C(Circle, B), B) :=
    ⟨fun p => p.2 p.1, continuous_snd.eval continuous_fst⟩
  change ∑ i : Fin 1, (-1 : ℤ) ^ (i : ℕ) • (w : singularCochain Circle ℤ 1)
    ((TopCat.toSSet.map (TopCat.ofHom lineToCircle)).app (op ⦋1⦌)
      ((TopCat.toSSet.map (TopCat.ofHom ev)).app (op ⦋1⦌)
        (prismSimplex (circleSweep _)
          ((TopCat.toSSet.map (TopCat.ofHom straightPath.loop)).app (op ⦋0⦌) (vertexAt b)) i))) = _
  rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
  refine congrArg w.1 (ext_toMap fun z => ?_)
  change lineToCircle (straightPath.loop b
      (Circle.exp (2 * Real.pi * ((prismMap (0 : Fin 1) z).2 : ℝ)))) =
    (toMap (ofPath (Circle.loop 0 1)) z) ^ k
  rw [TopGSpace.PathToTranslate.loop, loopsOfPaths_circleExp, toMap_ofPath]
  change Circle.exp (2 * Real.pi * (0 + ((prismMap (0 : Fin 1) z).2 : ℝ) * (k : ℝ))) =
    Circle.exp (0 + (1 : ℤ) * (z 1) * (2 * Real.pi)) ^ k
  rw [← Circle.exp_zsmul, show ((prismMap (0 : Fin 1) z).2 : ℝ) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin 2 => (0 : Fin 1).castSucc < j), z j from rfl,
    show Finset.univ.filter (fun j : Fin 2 => (0 : Fin 1).castSucc < j) = {1} by decide]
  congr 1
  simp only [Finset.sum_singleton, zsmul_eq_mul, Int.cast_one]
  ring

end TransgressionTests

namespace Supplements.TransgressionSanity

open AlgebraicTopology CategoryTheory KTheory KTheory.SU2Torus LieAlgebra.IsKilling
  SpecialUnitaryLevel TopGSpace TopGSpace.CircleUniversalSphere

/-- Let the coboundary of a cochain `β` of `E` be pulled back from a cochain of the base.  When `β`
bounds on the orbits, up to constants, the cochain of the base is a coboundary. -/
theorem mem_singularCoboundaries_of_orbits {E B F : Type} [TopologicalSpace E] [TopologicalSpace B]
    [Group F] [TopologicalSpace F] [MulAction F E] [ContinuousSMul F E] {p : C(E, B)}
    (h : IsSimplexTorsor F p) {n : ℕ} (S : SimplexSection p (n + 1))
    {Λ : singularCochain B ℤ (n + 2)} {β : singularCochain E ℤ (n + 1)}
    (hβ : singularCoboundary ℤ E ℤ (n + 1) β = singularCochainMap ℤ ℤ (n + 2) p Λ)
    (hw : ∀ e : E, singularCochainMap ℤ ℤ (n + 1) (orbitOf F e) β -
      singularCochainMap ℤ ℤ (n + 1) (ContinuousMap.const F e) β ∈
        singularCoboundariesB ℤ F ℤ (n + 1)) :
    Λ ∈ singularCoboundariesB ℤ B ℤ (n + 2) := by
  refine ⟨fun σ => β (SingularSimplex.ofMap (S.lift (n + 1) (SingularSimplex.toMap σ))),
    funext fun σ => ?_⟩
  obtain ⟨σ, rfl⟩ : ∃ σ', SingularSimplex.ofMap σ' = σ := ⟨_, SingularSimplex.ofMap_toMap σ⟩
  obtain ⟨t, ht⟩ := h.exists_lift (n + 2) σ
  -- the difference of the orbits and of the constants is a coboundary on the product
  let Ψ : C(F × stdSimplex ℝ (Fin (n + 3)), E) := ⟨fun z => z.1 • t z.2, by fun_prop⟩
  let q : C(F × stdSimplex ℝ (Fin (n + 3)), E) := t.comp .snd
  let u := singularCochainMap ℤ ℤ (n + 1) Ψ β - singularCochainMap ℤ ℤ (n + 1) q β
  obtain ⟨ψ, hψ⟩ : u ∈ singularCoboundariesB ℤ (F × stdSimplex ℝ (Fin (n + 3))) ℤ (n + 1) := by
    have hpq : p.comp Ψ = p.comp q := ContinuousMap.ext fun z => h.proj_smul _ _
    have hu : u ∈ singularCocyclesB ℤ (F × stdSimplex ℝ (Fin (n + 3))) ℤ (n + 1) := by
      rw [mem_singularCocycles_iff, map_sub, ← singularCochainMap_singularCoboundary,
        ← singularCochainMap_singularCoboundary, hβ, sub_eq_zero]
      exact congrArg (singularCochainMap ℤ ℤ (n + 2) · Λ) hpq
    have : ContractibleSpace (stdSimplex ℝ (Fin (n + 3))) :=
      (convex_stdSimplex ℝ (Fin (n + 3))).contractibleSpace ⟨_, (stdSimplex.vertex 0).2⟩
    obtain ⟨y, ⟨K⟩⟩ := id_nullhomotopic (stdSimplex ℝ (Fin (n + 3)))
    let r : C(F × stdSimplex ℝ (Fin (n + 3)), F × stdSimplex ℝ (Fin (n + 3))) :=
      ⟨fun z => (z.1, y), by fun_prop⟩
    have H : (ContinuousMap.id _).Homotopy r :=
      { toFun z := (z.2.1, K (z.1, z.2.2))
        continuous_toFun := by fun_prop
        map_zero_left z := Prod.ext rfl (K.map_zero_left z.2)
        map_one_left z := Prod.ext rfl (K.map_one_left z.2) }
    have h₁ := singularCochainMap_sub_mem_singularCoboundaries ℤ ℤ (n + 1) H ⟨u, hu⟩
    obtain ⟨η, hη⟩ := hw (t y)
    have h₂ : singularCochainMap ℤ ℤ (n + 1) r u ∈
        singularCoboundariesB ℤ (F × stdSimplex ℝ (Fin (n + 3))) ℤ (n + 1) :=
      ⟨singularCochainMap ℤ ℤ n .fst η, by
        rw [← singularCochainMap_singularCoboundary, hη]
        rfl⟩
    have h₃ := add_mem h₁ h₂
    rwa [sub_add_cancel, singularCochainMap_id] at h₃
  -- the lifts of the faces differ from the faces of the lift by a map of the boundary to the group
  choose f hf using fun i : Fin (n + 3) => h.exists_smul_eq (t.comp (simplexFace i))
    (S.lift (n + 1) (σ.comp (simplexFace i))) (by
      rw [S.comp_lift (n + 1) le_rfl, ← ht]
      rfl)
  obtain ⟨d, hd⟩ := exists_glue_faces f fun i j y y' hy => by
    have h₁ := hf i y
    have h₂ := hf j y'
    rw [S.lift_eq_of_face_eq σ i j y y' hy, ← h₂] at h₁
    have h₃ : t (simplexFace i y) = t (simplexFace j y') := congrArg t hy
    have h₄ : f i y • t (simplexFace j y') = f j y' • t (simplexFace j y') := by
      rw [← h₃]
      exact h₁.trans (congrArg (f j y' • ·) h₃.symm)
    exact (inv_mul_eq_one.1 (h.free ((f j y')⁻¹ * f i y) (t (simplexFace j y')) (by
      rw [mul_smul, h₄, inv_smul_smul]))).symm
  have h₁ := sum_boundaryFace_singularCoboundary (singularCochainMap ℤ ℤ n
    (d.prodMk (boundaryInclusion (n + 2))) ψ)
  rw [← singularCochainMap_singularCoboundary, hψ] at h₁
  have h₂ : ∀ i : Fin (n + 3), singularCochainMap ℤ ℤ (n + 1)
      (d.prodMk (boundaryInclusion (n + 2))) u (SingularSimplex.ofMap (boundaryFace i)) =
        β (SingularSimplex.ofMap (S.lift (n + 1) (σ.comp (simplexFace i)))) -
          β (SingularSimplex.ofMap (t.comp (simplexFace i))) := fun i => by
    have e : Ψ.comp ((d.prodMk (boundaryInclusion (n + 2))).comp (boundaryFace i)) =
        S.lift (n + 1) (σ.comp (simplexFace i)) := ContinuousMap.ext fun y => by
      refine Eq.trans ?_ (hf i y)
      exact congrArg (· • t (simplexFace i y)) (congrArg (fun k => k y) (hd i))
    rw [← e]
    rfl
  simp only [h₂, smul_sub, Finset.sum_sub_distrib] at h₁
  have h₃ := congrFun hβ (SingularSimplex.ofMap t)
  rw [singularCoboundary_apply_eq_sum] at h₃
  rw [singularCoboundary_apply_eq_sum]
  refine (sub_eq_zero.1 h₁).trans (h₃.trans ?_)
  exact congrArg (fun k => Λ (SingularSimplex.ofMap k)) ht

attribute [local instance] pointAction continuousSMul_point in
/-- For a connected group whose first and second homotopy groups vanish the transgression is an
isomorphism in degree three. -/
theorem bijective_transgression_of_fillsBoundary {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [PathConnectedSpace G] {EG : TopGSpace G}
    (hEG : IsUniversalFree G EG) (hG : ∀ k < 3, FillsBoundary G k) :
    Function.Bijective (transgression EG hEG 3) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, exists_transgression_eq hEG hG⟩
  obtain ⟨Λ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨R⟩ := nonempty_pathToTranslate EG hEG
  have : ContractibleSpace EG.obj.V := hEG.2
  have hp := isSimplexTorsor_orbitProjection hEG
  obtain ⟨S⟩ := hp.nonempty_simplexSection 3 hG
  have := subsingleton_singularCohomology_of_contractibleSpace ℤ EG.obj.V ℤ (n := 4) (by decide)
  obtain ⟨β, hβ⟩ := singularCohomologyB.mk_eq_zero_iff.1 (this.elim
    (Submodule.Quotient.mk (singularCocycleMap ℤ ℤ 4 (orbitProj EG) Λ)) 0)
  have h₁ := singularCohomologyB.mk_eq_zero_iff.1
    ((transgression_eq_prismCohomology hEG 3 R (Submodule.Quotient.mk Λ)).symm.trans ha)
  refine singularCohomologyB.mk_eq_zero_iff.2
    (mem_singularCoboundaries_of_orbits hp (n := 2) S hβ fun e => ?_)
  have h₂ := prismCochain_orbitPath_fibre R Λ.1 β hβ e
  obtain ⟨η, hη⟩ := h₁
  have h₃ : singularCochainMap ℤ ℤ 3 (conjugationFibre EG e) (prismCochain R.orbitPath 3 Λ.1) ∈
      singularCoboundariesB ℤ G ℤ 3 :=
    ⟨singularCochainMap ℤ ℤ 2 (conjugationFibre EG e) η, by
      rw [← singularCochainMap_singularCoboundary, hη]
      rfl⟩
  have h₄ := sub_mem h₃ h₂
  rwa [sub_sub_cancel] at h₄

/-- **Levels and twistings.**  For a compact, simply connected group of matrices the transgression
is an isomorphism from the group `H⁴(BG; ℤ)` of levels to `H³_G(G; ℤ)`. -/
theorem bijective_transgression {n L : Type} [Fintype n] [DecidableEq n] [LieRing L]
    [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L]
    {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G] {φ : L →ₗ[ℂ] Matrix n n ℂ}
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) {EG : TopGSpace G}
    (hEG : IsUniversalFree G EG) : Function.Bijective (transgression EG hEG 3) :=
  have := ConjugationTwisting.simplyConnectedSpace_group hG.simplyConnectedSpace
  bijective_transgression_of_fillsBoundary hEG fun k hk =>
    fillsBoundary_of_isSimplyConnectedCompactForm G φ hG k (Nat.le_of_lt_succ hk)

/-- The third cohomology of `SU(2)`, a three-sphere, is infinite cyclic. -/
theorem nonempty_cohomologyThree_su : Nonempty (singularCohomologyB ℤ su ℤ 3 ≃ₗ[ℤ] ℤ) := by
  obtain ⟨x, e, hx⟩ := exists_isSphereClass_sphere ℤ 3
  let a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ Metric.sphere (0 : Quaternion ℝ) 1 :=
    Quaternion.linearIsometryEquivTuple.symm.toHomeomorph.subtype fun x => by
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
      exact Eq.congr_left (Quaternion.linearIsometryEquivTuple.symm.norm_map x).symm
  let b : Matrix.specialUnitaryGroup (Fin 2) ℂ ≃ₜ su :=
    { toFun g := ⟨⟨g.1, g.2.1⟩, g.2.2⟩
      invFun u := ⟨u.1.1, u.1.2, u.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  obtain ⟨y, hy⟩ := hx.exists_of_homotopyEquiv
    ((a.trans (Gauge.sphereHomeomorphSpecialUnitaryGroup.trans b)).toHomotopyEquiv)
  exact FarTopology.SkeinFloer.nonempty_equiv_of_isSphereClass (by decide) hy

/-- The group `SU(2)` is a simply connected compact form of `sl₂`. -/
theorem isSimplyConnectedCompactForm_su :
    IsSimplyConnectedCompactForm (matrixSubmonoid su) incl := by
  rw [matrixSubmonoid_su]
  exact CompactFormSanity.isSimplyConnectedCompactForm_specialUnitaryGroup_two

/-- The group `SU(2)` is compact. -/
theorem compactSpace_su : CompactSpace su :=
  isCompact_iff_compactSpace.1 <|
    Topology.IsInducing.subtypeVal.isCompact_iff.2 isSimplyConnectedCompactForm_su.isCompact

attribute [local instance] compactSpace_su

/-- The circle of the diagonal matrices is continuous. -/
theorem continuous_diagonal : Continuous diagonal := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_subtype_val
  · exact continuous_subtype_val.comp continuous_inv

/-- **A level of `SU(2)` on the maximal torus**, the circle of the diagonal matrices: when the level
restricts to `m c²` there, the integral of its twisting over the circle is `2 m c`. -/
theorem slantCircle_transgression_su {EG : TopGSpace su} (hEG : IsUniversalFree su EG)
    {lam : singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ 4} {m : ℤ}
    (h : IsCircleLevel diagonal EG lam m) (f : C(Point, EG.obj.V))
    (hf : ∀ (z : Circle) (x : Point),
      f ((space.obj.ρ z).hom x) = (EG.obj.ρ (diagonal z)).hom (f x)) :
    slantCircle _ 2 (singularCohomologyB.map ℤ ℤ 3 productMap (singularCohomologyB.map ℤ ℤ 3
      (conjugationMap diagonal continuous_diagonal f hf) (transgression EG hEG 3 lam))) =
        (2 * m) • chern := by
  let g : C(Action.orbitSpace.obj space.obj, Action.orbitSpace.obj EG.obj) :=
    ⟨Quot.map f fun x y ⟨z, hz⟩ => ⟨diagonal z, by
        rw [← hz]
        exact (hf z x).symm⟩,
      isQuotientMap_quot_mk.continuous_iff.2 (continuous_quot_mk.comp f.continuous)⟩
  rw [map_transgression diagonal continuous_diagonal f hf isUniversalFree hEG g (fun _ => rfl) 3,
    h space isUniversalFree f g hf (fun _ => rfl) chern exists_eq_zsmul_chern, map_zsmul, map_zsmul,
    map_zsmul, slantCircle_transgression_chern_sq, smul_smul, mul_comm]

/-- The universal space of the circle maps to every universal space of `SU(2)`. -/
theorem exists_map_diagonal {EG : TopGSpace su} (hEG : IsUniversalFree su EG) :
    ∃ f : C(Point, EG.obj.V), ∀ (z : Circle) (x : Point),
      f ((space.obj.ρ z).hom x) = (EG.obj.ρ (diagonal z)).hom (f x) := by
  have : ContractibleSpace (restrictAlong diagonal continuous_diagonal EG).obj.V := hEG.2
  obtain ⟨F⟩ := isUniversalFree.1.nonempty_hom (restrictAlong diagonal continuous_diagonal EG)
  exact ⟨F.hom.hom.hom, fun z x => Action.hom_apply_smul F z x⟩

attribute [local instance] pointAction continuousSMul_point in
/-- The twistings of `SU(2)` embed in the integers. -/
theorem exists_injective_su {EG : TopGSpace su} (hEG : IsUniversalFree su EG) :
    ∃ ι : singularCohomologyB ℤ ((borelConstruction EG).obj (conjugation su)) ℤ 3 →ₗ[ℤ] ℤ,
      Function.Injective ι := by
  obtain ⟨E⟩ := nonempty_cohomologyThree_su
  obtain ⟨R⟩ := nonempty_pathToTranslate EG hEG
  have : ContractibleSpace EG.obj.V := hEG.2
  obtain ⟨e⟩ : Nonempty EG.obj.V := inferInstance
  have hp := isSimplexTorsor_orbitProjection hEG
  have hG : ∀ k < 3, FillsBoundary su k := fun k hk => fillsBoundary_of_isSimplyConnectedCompactForm
    su incl isSimplyConnectedCompactForm_su k (Nat.le_of_lt_succ hk)
  obtain ⟨S⟩ := hp.nonempty_simplexSection 3 hG
  refine ⟨E.toLinearMap.comp (singularCohomologyB.map ℤ ℤ 3 (conjugationFibre EG e)),
    E.injective.comp ((injective_iff_map_eq_zero _).2 fun c hc => ?_)⟩
  obtain ⟨ω, rfl⟩ := singularCohomologyB.exists_mk_eq c
  exact singularCohomologyB.mk_eq_zero_iff.2 <| mem_singularCoboundaries_of_fibre hp
    (isSimplexTorsor_borelBase hEG (conjugation su)) (q := R.start) R.start_mk (n := 2) S ω e
      (singularCohomologyB.mk_eq_zero_iff.1 hc)

/-- In a group that embeds in the integers, an element with the value `2 c` is a generator when
the values are even multiples of `c`. -/
theorem existsUnique_eq_zsmul {A B : Type} [AddCommGroup A] [AddCommGroup B] {ι : A →+ ℤ}
    (hι : Function.Injective ι) (T : A →+ B) {c : B} (hc : ∀ k : ℤ, k • c = 0 ↔ k = 0) {t x : A}
    {m : ℤ} (ht : T t = (2 * 1 : ℤ) • c) (hx : T x = (2 * m) • c) : ∃! m : ℤ, x = m • t := by
  have h₁ : ∀ k : ℤ, T (x - k • t) = (2 * (m - k)) • c := fun k => by
    rw [map_sub, map_zsmul, ht, hx, smul_smul, ← sub_smul]
    ring_nf
  have h₂ : ι t • (x - m • t) = ι (x - m • t) • t := hι <| by
    rw [map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, mul_comm]
  have h₃ := congrArg T h₂
  rw [map_zsmul, map_zsmul, h₁, ht, sub_self, mul_zero, zero_smul, smul_zero, smul_smul, eq_comm,
    hc] at h₃
  refine ⟨m, sub_eq_zero.1 (hι ?_), fun k hk => ?_⟩
  · rw [map_zero]
    omega
  · have h₄ := h₁ k
    rw [hk, sub_self, map_zero, eq_comm, hc] at h₄
    omega

/-- **The twistings of `SU(2)`** are the multiples of the twisting of the level one, the level that
restricts to `c²` on the circle of the diagonal matrices, such as minus the second Chern class. -/
theorem existsUnique_transgression_su {EG : TopGSpace su} (hEG : IsUniversalFree su EG) :
    (∃ lam, IsCircleLevel diagonal EG lam 1) ∧ ∀ lam, IsCircleLevel diagonal EG lam 1 →
      ∀ x : singularCohomologyB ℤ ((borelConstruction EG).obj (conjugation su)) ℤ 3,
        ∃! m : ℤ, x = m • transgression EG hEG 3 lam := by
  have := hEG.2
  refine ⟨?_, fun lam h x => ?_⟩
  · obtain ⟨j, j', hj, hj'⟩ := exists_map_milnorJoin su.subtype continuous_subtype_val hEG.1
    refine ⟨singularCohomologyB.map ℤ ℤ 4 j' (-_), fun EU hEU f g hf hg c hc =>
      (map_neg_chernTwo hj hj' ((KhovanovB.isUnitaryChernClasses_iff _ _).2 ⟨rfl, rfl⟩) hEU hf hg
        hc).trans (one_zsmul _).symm⟩
  obtain ⟨f, hf⟩ := exists_map_diagonal hEG
  obtain ⟨ι, hι⟩ := exists_injective_su hEG
  obtain ⟨μ, rfl⟩ := (bijective_transgression isSimplyConnectedCompactForm_su hEG).2 x
  obtain ⟨m, hm⟩ := exists_isCircleLevel continuous_diagonal μ
  let κ := conjugationMap (EU := space) (EG := EG) diagonal continuous_diagonal f hf
  exact existsUnique_eq_zsmul (ι := ι.toAddMonoidHom) hι
    ((slantCircle _ 2).comp ((singularCohomologyB.map ℤ ℤ 3 productMap).comp
      (singularCohomologyB.map ℤ ℤ 3 κ))).toAddMonoidHom zsmul_chern_eq_zero_iff
    (slantCircle_transgression_su hEG h f hf) (slantCircle_transgression_su hEG hm f hf)

end Supplements.TransgressionSanity
