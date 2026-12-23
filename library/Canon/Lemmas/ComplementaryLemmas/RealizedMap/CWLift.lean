import Canon.Lemmas.CobordismLurie.TopologicalEquivariant.CellSection
import Canon.Lemmas.FoundationalLemmas.FixedPoints.HomotopyLifting
import Canon.Lemmas.Topology.CubeGauge
import Canon.Topology.CWComplex.HomotopyType

/-!
# Maps out of CW complexes lift along weak homotopy equivalences

For a weak homotopy equivalence `f : A → B` the start of the paths in `B` that end in the image of
`f` is a Serre fibration along which maps extend from the boundary of a cube to the cube. Along such
a map every map out of a CW complex lifts, cell by cell. So a map into `B` from a space of the
homotopy type of a CW complex is homotopic to a map that factors through `f`.

## Main results

* `ComplementaryLemmas.RealizedMap.exists_lift_of_cwComplex`: the lift.
* `ComplementaryLemmas.RealizedMap.exists_comp_homotopic`: the factorisation up to homotopy.
-/

open Set Metric Topology DeltaGeneratedQuillen FoundationalLemmas.FixedPoints unitInterval
open scoped ContinuousMap

namespace ComplementaryLemmas.RealizedMap

/-- A map with fillers for the boundaries of cubes has fillers for spheres in discs. -/
theorem exists_filler_closedBall {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    {p : C(E, B)} (hp : HasCubeLifts p) (k : ℕ) (b : C(closedBall (0 : Fin k → ℝ) 1, B))
    (w : C(sphere (0 : Fin k → ℝ) 1, E))
    (h : ∀ s, p (w s) = b ⟨s.1, sphere_subset_closedBall s.2⟩) :
    ∃ c : C(closedBall (0 : Fin k → ℝ) 1, E), (∀ x, p (c x) = b x) ∧
      ∀ s : sphere (0 : Fin k → ℝ) 1, c ⟨s.1, sphere_subset_closedBall s.2⟩ = w s := by
  obtain ⟨e, he⟩ := Cube.exists_homeomorph_closedBall (ContinuousLinearEquiv.refl ℝ (Fin k → ℝ))
  let j : C(Cube.boundary (Fin k), sphere (0 : Fin k → ℝ) 1) :=
    ⟨fun v => ⟨e v, mem_sphere_zero_iff_norm.2 ((he v).1 v.2)⟩, by fun_prop⟩
  obtain ⟨L, hL, hpL⟩ := hp k (w.comp j) (b.comp e) fun v => (h (j v)).symm
  refine ⟨L.comp e.symm, fun x => ?_, fun s => ?_⟩
  · refine (DFunLike.congr_fun hpL (e.symm x)).trans ?_
    exact congrArg b (e.apply_symm_apply x)
  · have hs : e.symm ⟨s.1, sphere_subset_closedBall s.2⟩ ∈ Cube.boundary (Fin k) :=
      (he _).2 (by rw [e.apply_symm_apply]; exact mem_sphere_zero_iff_norm.1 s.2)
    refine (hL ⟨_, hs⟩).trans (congrArg w (Subtype.ext ?_))
    change (e (e.symm _)).1 = s.1
    rw [e.apply_symm_apply]

/-- A map out of a CW complex lifts along a map with fillers for the boundaries of cubes. -/
theorem exists_lift_of_cwComplex {X E B : Type} [TopologicalSpace X] [TopologicalSpace E]
    [TopologicalSpace B] [T2Space X] [CWComplex (univ : Set X)] {p : C(E, B)}
    (hp : HasCubeLifts p) (b : C(X, B)) : ∃ c : C(X, E), p.comp c = b := by
  let W : Type := {z : X × E // p z.2 = b z.1}
  let q : C(W, X) := ⟨fun z => z.1.1, by fun_prop⟩
  let r : C(W, E) := ⟨fun z => z.1.2, by fun_prop⟩
  have hr : ∀ z, p (r z) = b (q z) := fun z => z.2
  let aX : MulAction Unit X :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  let aW : MulAction Unit W :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have : ContinuousSMul Unit X := ⟨continuous_snd⟩
  have : ContinuousSMul Unit W := ⟨continuous_snd⟩
  have hb : IsPrincipalBundle Unit (id : X → X) :=
    IsPrincipalBundle.of_homeomorph (Homeomorph.prodUnique X Unit).symm fun _ _ => rfl
  obtain ⟨J, hJ, -⟩ := CobordismLurie.TopEq.exists_equivariant_section hb q (fun _ _ => rfl)
    fun k v w hw => by
      obtain ⟨c, hc, hcw⟩ := exists_filler_closedBall hp k (b.comp v) (r.comp w)
        fun s => (hr (w s)).trans (congrArg b (hw s))
      exact ⟨⟨fun x => ⟨(v x, c x), hc x⟩, by fun_prop⟩, fun _ => rfl,
        fun s => Subtype.ext (Prod.ext (hw s).symm (hcw s))⟩
  exact ⟨r.comp J, ContinuousMap.ext fun x => (hr (J x)).trans (congrArg b (hJ x))⟩

/-- **A map into the target of a weak homotopy equivalence** from a space of the homotopy type of a
CW complex is homotopic to one that factors through the weak homotopy equivalence. -/
theorem exists_comp_homotopic {X A B : Type} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] (hX : HasCWHomotopyType X) {f : C(A, B)} (hf : f.IsWeakHomotopyEquiv)
    (b : C(X, B)) : ∃ c : C(X, A), (f.comp c).Homotopic b := by
  obtain ⟨K, _, _, ⟨e⟩⟩ := hX
  obtain ⟨h0, hn⟩ := isPiBijective_endPathsStart hf
  obtain ⟨c, hc⟩ := exists_lift_of_cwComplex
    (hasCubeLifts_of_bijective (isSerreFibration_endPathsStart f) h0.2 hn) (b.comp e.invFun)
  have h₁ : (b.comp e.invFun).Homotopic (f.comp ⟨fun x => (c x).1.1, by fun_prop⟩) :=
    ⟨{ toFun := fun z => (c z.2).1.2 z.1
       continuous_toFun := by fun_prop
       map_zero_left := fun x => DFunLike.congr_fun hc x
       map_one_left := fun x => (c x).2 }⟩
  exact ⟨(⟨fun x => (c x).1.1, by fun_prop⟩ : C(K, A)).comp e.toFun,
    (h₁.symm.comp (ContinuousMap.Homotopic.refl e.toFun)).trans
      ((ContinuousMap.Homotopic.refl b).comp e.left_inv)⟩

end ComplementaryLemmas.RealizedMap
