import Canon.Export.Manifold.RelativePullback
import Canon.Lemmas.AlgebraicTopology.CoboundaryClass
import Canon.Lemmas.AlgebraicTopology.RelativePath
import Canon.Lemmas.RelativeCohomology.Excision
import Canon.Lemmas.RelativeCohomology.Homotopy
import Canon.Lemmas.RelativeCohomology.TripleExact
import Mathlib.CategoryTheory.Whiskering

/-!
# Tests for the pull-back of relative cohomology

Identity and composition, the class of the constant `1` in degree zero, and in degree one the value
on loops, with the values `1` and `0` for the identity and a constant map of the circle.
-/

namespace Export

open CategoryTheory Opposite Simplicial

universe u v w

namespace RelativePullbackTest

open AlgebraicTopology

section General

variable (R : Type w) [CommRing R] {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] (A : Type v) [AddCommGroup A] [Module R A]

/-- The identity of a pair induces the identity. -/
theorem relativePullback_id {S : Set X} (n : ℕ) :
    relativePullback R A n (ContinuousMap.id X) (Set.mapsTo_id S) = id := by
  refine funext fun c => ?_
  induction c using Submodule.Quotient.induction_on with
  | _ φ => rfl

/-- The pull-back of a composite is the composite of the pull-backs in the opposite order. -/
theorem relativePullback_comp {S : Set X} {T : Set Y} {U : Set Z} (n : ℕ) (f : C(X, Y))
    (g : C(Y, Z)) (hf : Set.MapsTo f S T) (hg : Set.MapsTo g T U) :
    relativePullback R A n (g.comp f) (hg.comp hf) =
      relativePullback R A n f hf ∘ relativePullback R A n g hg := by
  refine funext fun c => ?_
  induction c using Submodule.Quotient.induction_on with
  | _ φ => rfl

end General

/-- A homeomorphism of pairs induces a bijection. -/
theorem bijective_relativePullback_homeomorph {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]
    {S : Set X} (n : ℕ) (e : X ≃ₜ Y) :
    Function.Bijective (relativePullback R A n (e : C(X, Y))
      (Set.mapsTo_image e S : Set.MapsTo e S (e '' S))) := by
  have hb : Set.MapsTo e.symm (e '' S) S := fun _ ⟨x, hx, h⟩ => h ▸ by simpa using hx
  refine Function.bijective_iff_has_inverse.2
    ⟨relativePullback R A n (e.symm : C(Y, X)) hb, fun c => ?_, fun c => ?_⟩
  · induction c using Submodule.Quotient.induction_on with
    | _ φ =>
      refine (congrFun (relativePullback_comp R A n (e.symm : C(Y, X)) (e : C(X, Y)) hb
        (Set.mapsTo_image e S)) (Submodule.Quotient.mk φ)).symm.trans ?_
      simp only [Homeomorph.toContinuousMap_comp_symm]
      exact congrFun (relativePullback_id R A n) _
  · induction c using Submodule.Quotient.induction_on with
    | _ φ =>
      refine (congrFun (relativePullback_comp R A n (e : C(X, Y)) (e.symm : C(Y, X))
        (Set.mapsTo_image e S) hb) (Submodule.Quotient.mk φ)).symm.trans ?_
      simp only [Homeomorph.symm_comp_toContinuousMap]
      exact congrFun (relativePullback_id R A n) _

section Axioms

variable (R : Type w) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (A : Type v) [AddCommGroup A] [Module R A]

/-- **Homotopy axiom.** Maps of pairs that are homotopic through maps of pairs have the same
pull-back in every degree. -/
theorem relativePullback_eq_of_homotopicOfPairs {S : Set X} {T : Set Y} (n : ℕ) {f g : C(X, Y)}
    (hf : Set.MapsTo f S T) (hg : Set.MapsTo g S T)
    (h : ContinuousMap.HomotopicOfPairs f g S T) :
    relativePullback R A n f hf = relativePullback R A n g hg :=
  congrArg DFunLike.coe (relativeCohomology.map_eq_of_homotopicOfPairs R A n hf hg h)

/-- **Exactness axiom.** The pull-backs along a map of pairs and along its restriction to the
subspaces commute with the connecting homomorphisms `H^n(S) → H^(n + 1)(X, S)`. -/
theorem relativePullback_connecting {S : Set X} {T : Set Y} (n : ℕ) (f : C(X, Y))
    (hf : Set.MapsTo f S T) (f' : C(↥S, ↥T)) (hf' : ∀ s, (f' s : Y) = f s)
    (c : relativeCohomology R ↥T A ∅ n) :
    relativePullback R A (n + 1) f hf (relativeCohomology.connecting R A T ∅ n c) =
      relativeCohomology.connecting R A S ∅ n
        (relativePullback R A n f' (Set.mapsTo_empty f' ∅) c) :=
  relativeCohomology.map_connecting R A f hf f' hf' _ n c

/-- **Excision axiom.** The inclusion of a subspace whose interior covers the space together with
that of `S` induces a bijection. -/
theorem bijective_relativePullback_excision {W S : Set X} (n : ℕ)
    (h : interior W ∪ interior S = Set.univ) :
    Function.Bijective (relativePullback R A n (⟨Subtype.val, continuous_subtype_val⟩ : C(↥W, X))
      (Set.mapsTo_preimage Subtype.val S)) :=
  relativeCohomology.bijective_map_excision R A _ Topology.IsEmbedding.subtypeVal S
    (by simpa using h) n _

end Axioms

/-- The ends of the unit interval. -/
abbrev ends : Set unitInterval := {0, 1}

/-- Two ends that are joined by a path of ends are equal. -/
theorem eq_of_joined_ends (x y : ends) (h : Joined x y) : x = y := by
  have : Finite ends := Set.toFinite _
  exact eq_of_joined_of_totallyDisconnectedSpace x y h

/-- Turning the interval round exchanges its ends. -/
theorem mapsTo_symm_ends : Set.MapsTo unitInterval.symmHomeomorph ends ends := by
  rintro x (rfl | rfl) <;> simp

/-- **Value in relative degree one.** Turning the interval round induces `-1` on the class of
`(I, ∂I)` with value `1` on the interval: a pulled-back class of degree one reads the image of a
path in its direction. -/
theorem exists_evalPath_relativePullback_symm :
    ∃ c : relativeCohomology ℤ unitInterval ℤ ends 1, ∀ γ : Path (0 : unitInterval) 1,
      relativeCohomology.evalPath ℤ ℤ ends (by simp) (by simp) γ c = 1 ∧
        relativeCohomology.evalPath ℤ ℤ ends (by simp) (by simp) γ
          (relativePullback ℤ ℤ 1 (unitInterval.symmHomeomorph : C(_, _)) mapsTo_symm_ends c) =
            -1 := by
  classical
  refine ⟨relativeCohomology.coboundaryClass ℤ eq_of_joined_ends fun x => if x = 1 then 1 else 0,
    fun γ => ⟨?_, ?_⟩⟩
  · rw [relativeCohomology.evalPath_coboundaryClass]
    simp
  · have h := relativeCohomology.map_coboundaryClass ℤ eq_of_joined_ends eq_of_joined_ends
      (unitInterval.symmHomeomorph : C(_, _)) mapsTo_symm_ends
      (fun x : unitInterval => if x = 1 then (1 : ℤ) else 0)
    refine (congrArg _ h).trans ?_
    rw [relativeCohomology.evalPath_coboundaryClass]
    simp

/-- A constant cochain of degree zero is a cocycle relative to the empty set. -/
theorem const_mem (X : Type) [TopologicalSpace X] (m : ℤ) :
    (fun _ => m : singularCochain X ℤ 0) ∈ relativeCocycles ℤ X ℤ (∅ : Set X) 0 := by
  refine ⟨?_, ?_⟩
  · rw [relativeCochains, SetLike.mem_coe, LinearMap.mem_ker]
    exact singularCochainMap_restrict_empty ℤ 0 _
  · refine LinearMap.mem_ker.2 (funext fun σ => ?_)
    simp [singularCoboundary, Fin.sum_univ_two]

/-- The class of the constant `1` pulls back to the class of the constant `1`. -/
theorem relativePullback_const (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    relativePullback ℤ ℤ 0 f (Set.mapsTo_empty f (∅ : Set Y))
        (Submodule.Quotient.mk ⟨_, const_mem Y 1⟩) =
      Submodule.Quotient.mk ⟨_, const_mem X 1⟩ :=
  rfl

/-- On the point the class of the constant `1` is not zero, so the pull-back along the identity
is not the zero map. -/
theorem const_ne_zero :
    (Submodule.Quotient.mk ⟨_, const_mem PUnit 1⟩ :
      relativeCohomology ℤ PUnit ℤ (∅ : Set PUnit) 0) ≠ 0 := by
  intro h
  rw [Submodule.Quotient.mk_eq_zero] at h
  have h' : (fun _ => (1 : ℤ) : singularCochain PUnit ℤ 0) = 0 := by
    simpa [Submodule.submoduleOf, relativeCoboundaries] using h
  have := congrFun h' ((TopCat.toSSetObjEquiv (TopCat.of PUnit) (op ⦋0⦌)).symm
    (ContinuousMap.const _ PUnit.unit))
  simp at this

/-- **Degree one.** The value of a pulled-back class on a loop is the value of the class on the
image of the loop. -/
theorem evalLoop_relativePullback (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {S : Set X} {T : Set Y} (hf : Set.MapsTo f S T) {x : X} (γ : Path x x)
    (c : relativeCohomology ℤ Y ℤ T 1) :
    relativeCohomology.evalLoop ℤ ℤ S γ (relativePullback ℤ ℤ 1 f hf c) =
      relativeCohomology.evalLoop ℤ ℤ T (γ.map f.continuous) c := by
  induction c using Submodule.Quotient.induction_on with
  | _ φ =>
    change singularCochainMap ℤ ℤ 1 f (φ : singularCochain Y ℤ 1) (SingularSimplex.ofPath γ) =
      (φ : singularCochain Y ℤ 1) (SingularSimplex.ofPath (γ.map f.continuous))
    rw [singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath]

/-- **Value in degree one.** A class of the circle with value `1` on the loop pulls back along
the identity to a class with value `1`, and along a constant map to a class with value `0`. -/
theorem exists_evalLoop_relativePullback_circle :
    ∃ c : relativeCohomology ℤ Circle ℤ (∅ : Set Circle) 1,
      relativeCohomology.evalLoop ℤ ℤ ∅ (Circle.loop 0 1)
          (relativePullback ℤ ℤ 1 (ContinuousMap.id Circle) (Set.mapsTo_id ∅) c) = 1 ∧
        relativeCohomology.evalLoop ℤ ℤ ∅ (Circle.loop 0 1)
          (relativePullback ℤ ℤ 1 (ContinuousMap.const Circle 1) (Set.mapsTo_empty _ ∅) c) = 0 := by
  obtain ⟨b, hb⟩ := (singularCohomologyOneCircle ℤ ℤ).surjective (1 : ℤ)
  induction b using Submodule.Quotient.induction_on with
  | _ φ =>
    have hm : φ.1 ∈ relativeCocycles ℤ Circle ℤ (∅ : Set Circle) 1 := by
      refine ⟨?_, φ.2⟩
      rw [relativeCochains, SetLike.mem_coe, LinearMap.mem_ker]
      exact singularCochainMap_restrict_empty ℤ 1 _
    refine ⟨Submodule.Quotient.mk ⟨φ.1, hm⟩, (singularCohomologyOneCircle_mk φ).symm.trans hb, ?_⟩
    refine (evalLoop_relativePullback Circle Circle _ _ _ _).trans ?_
    have e : (Circle.loop 0 1).map (ContinuousMap.const Circle (1 : Circle)).continuous =
        Path.refl 1 := by ext t; rfl
    rw [e]
    exact relativeCohomology.evalLoop_refl _ _ _

/-- **A map of degree two.** Squaring on the circle doubles the value of every class on the circle,
so it does not induce the identity, nor the map of any other degree. -/
theorem evalLoop_relativePullback_sq (c : relativeCohomology ℤ Circle ℤ (∅ : Set Circle) 1) :
    relativeCohomology.evalLoop ℤ ℤ ∅ (Circle.loop 0 1)
        (relativePullback ℤ ℤ 1 ⟨fun z : Circle => z * z, by fun_prop⟩ (Set.mapsTo_empty _ ∅) c) =
      2 * relativeCohomology.evalLoop ℤ ℤ ∅ (Circle.loop 0 1) c := by
  refine (evalLoop_relativePullback Circle Circle _ _ _ _).trans ?_
  refine (relativeCohomology.evalLoop_congr ∅ _ ((Circle.loop 0 1).trans (Circle.loop 0 1))
    (fun s => ?_) c).trans ((relativeCohomology.evalLoop_trans ∅ _ _ c).trans
      (two_mul _).symm)
  have h : ∀ t, Circle.loop 0 1 t = Circle.exp (t * (2 * Real.pi)) := fun t =>
    congrArg Circle.exp (by push_cast; ring)
  rw [Path.trans_apply]
  split_ifs with hs
  · rw [h]
    refine ((congrArg (fun z => z * z) (h s)).trans (Circle.exp_add _ _).symm).trans ?_
    exact congrArg Circle.exp (by push_cast; ring)
  · rw [h]
    refine ((congrArg (fun z => z * z) (h s)).trans (Circle.exp_add _ _).symm).trans ?_
    refine ((Circle.periodic_exp _).symm.trans ?_).symm
    exact congrArg Circle.exp (by push_cast; ring)

end RelativePullbackTest

end Export
