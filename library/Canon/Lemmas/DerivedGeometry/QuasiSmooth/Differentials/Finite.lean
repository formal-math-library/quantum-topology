import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.Amplitude

/-!
# Differentials of a semifree algebra on finitely many generators

The semifree module on the generators resolves the differentials.  On finitely many generators of
degrees in `[a, b]` the differentials are therefore perfect of Tor amplitude `[a, b]`; conversely
the degree of a closed generator, without a generator one degree above it, lies in every such
interval as soon as there is a map to the ground ring.

* `DerivedGeometry.FreeGenerators.isPerfectOfTorAmplitude_differentials`;
* `DerivedGeometry.FreeGenerators.degree_mem_Icc_of_resolution`.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry.FreeGenerators

open DGModule DG

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k} (G : FreeGenerators A)

/-- The semifree module on the generators resolves the differentials. -/
theorem isSemifreeResolution_differentialsModule :
    IsSemifreeResolution G.differentialsModule (differentials A) := by
  refine ⟨G.toDifferentials.toLinearMap.toAddMonoidHom,
    SemifreeModule.mem_homCycles_of_hom G.toDifferentials, fun n => ⟨fun y hy => ?_, ?_⟩⟩
  · refine ⟨G.coordinates y, ⟨G.ofDifferentials.map_mem hy.1, ?_⟩, ?_⟩
    · exact (G.ofDifferentials.map_d y).symm.trans
        ((congrArg G.ofDifferentials.toLinearMap hy.2).trans (map_zero _))
    · exact congrArg QuotientAddGroup.mk (G.combineD_coordinates y)
  · rintro x - ⟨w, hw, hwx⟩
    refine ⟨G.coordinates w, G.ofDifferentials.map_mem hw, ?_⟩
    exact (G.ofDifferentials.map_d w).symm.trans
      ((congrArg G.coordinates hwx).trans (G.coordinates_combineD x))

/-- On finitely many generators the differentials are a retract of a finite module. -/
theorem isRetractOfFinite_differentialsModule [Finite G.Index] :
    G.differentialsModule.IsRetractOfFinite := by
  have hid : AddMonoidHom.id _ ∈
      homCycles G.differentialsModule.toDGModule G.differentialsModule.toDGModule 0 :=
    SemifreeModule.mem_homCycles_of_hom (𝟙 G.differentialsModule.toDGModule)
  refine ⟨G.differentialsModule, ‹Finite G.Index›, _, hid, _, hid, ?_⟩
  simp

/-- On generators of degrees in an interval the differentials have Tor amplitude in it. -/
theorem hasTorAmplitude_differentialsModule {a b : ℤ}
    (h : ∀ i, a ≤ (G.degree i : ℤ) ∧ (G.degree i : ℤ) ≤ b) :
    G.differentialsModule.HasTorAmplitude a b := by
  intro B φ hB n hn (x : G.Index →₀ B.obj.carrier) ⟨hx, _⟩
  refine ⟨0, zero_mem _, ?_⟩
  rw [map_zero]
  refine (Finsupp.ext fun i => ?_ : (0 : G.Index →₀ B.obj.carrier) = x)
  have hi : x i ∈ B.obj.deg (n - (G.degree i : ℤ)) := hx i
  rw [hB _ (by have := h i; simp only [Set.mem_Icc] at hn; omega), Submodule.mem_bot] at hi
  exact hi.symm

/-- On finitely many generators of degrees in an interval the differentials are perfect of that
Tor amplitude. -/
theorem isPerfectOfTorAmplitude_differentials [Finite G.Index] {a b : ℤ}
    (h : ∀ i, a ≤ (G.degree i : ℤ) ∧ (G.degree i : ℤ) ≤ b) :
    IsPerfectOfTorAmplitude (differentials A) a b :=
  ⟨_, G.isSemifreeResolution_differentialsModule, G.isRetractOfFinite_differentialsModule,
    G.hasTorAmplitude_differentialsModule h⟩

/-- A closed generator with none a degree above it has its degree in every Tor amplitude. -/
theorem degree_mem_Icc_of_resolution [Nontrivial k] {a b : ℤ} {Q : SemifreeModule A.obj}
    (hQ : IsSemifreeResolution Q (differentials A)) (hamp : Q.HasTorAmplitude a b)
    (φ : A ⟶ groundAlgebra k) {i : G.Index} (hi : A.obj.d (G.gen i) = 0)
    (hne : ∀ j, G.degree j ≠ G.degree i + 1) : (G.degree i : ℤ) ∈ Set.Icc a b := by
  classical
  by_contra hn
  have hbot : ∀ n : ℤ, n ≠ 0 → (groundAlgebra k).obj.deg n = ⊥ := fun n hn =>
    eq_bot_iff.2 fun c hc => (Submodule.mem_bot _).2 (eq_zero_of_mem_groundDeg k hn hc)
  let M := G.differentialsModule.baseChange φ.hom
  let x : G.Index →₀ (groundAlgebra k).obj.carrier := Finsupp.single i 1
  let δ : G.Index → (G.Index →₀ (groundAlgebra k).obj.carrier) := fun j =>
    (G.partialD (A.obj.d (G.gen j))).mapRange φ.hom.toAlgHom (map_zero _)
  have hx : x ∈ M.toDGModule.cycles (G.degree i) := by
    refine ⟨M.single_mem (SetLike.one_mem_graded (groundAlgebra k).obj.deg)
      (zero_add (G.degree i : ℤ)), ?_⟩
    show SemifreeModule.extendD (groundAlgebra k).obj (ι := G.Index) δ (Finsupp.single i 1) = 0
    rw [SemifreeModule.extendD_single, DGAlgCat.d_unit,
      show δ i = 0 by simp [δ, hi]]
    simp
  obtain ⟨(w : G.Index →₀ (groundAlgebra k).obj.carrier), hw, hwx⟩ :=
    G.homologyVanishes_baseChange hQ hamp (groundAlgebra k) φ hbot hn hx
  have hw0 : w = 0 := Finsupp.ext fun j => by
    have hj : w j ∈ (groundAlgebra k).obj.deg ((G.degree i : ℤ) + 1 - G.degree j) := hw j
    rw [hbot _ (by have := hne j; omega), Submodule.mem_bot] at hj
    exact hj
  subst hw0
  have h0 : (0 : G.Index →₀ (groundAlgebra k).obj.carrier) = x := (map_zero _).symm.trans hwx
  exact one_ne_zero (α := k)
    ((Finsupp.single_eq_same (a := i)).symm.trans (DFunLike.congr_fun h0 i).symm)

end DerivedGeometry.FreeGenerators
