/-
The class of a map to the circle relative to a totally disconnected set.
-/
import Canon.Lemmas.AlgebraicTopology.WindingClassMap
import Canon.Lemmas.Topology.CircleFibre

/-!
# The class of a map to the circle relative to a totally disconnected set

The pull-back along a map `ℓ : X → S¹` of the cocycle of the circle vanishes on the singular
simplices that lie in a totally disconnected subset `T` of `X`, because such simplices are
constant.  So it gives a class of `H^1(X, T; A)` for every such `T`, not only for a set with at
most one point as in `AlgebraicTopology.windingClass`.

## Main definitions and results

* `AlgebraicTopology.windingClassOn R ℓ T hT a`: the class of `H^1(X, T; A)` of `ℓ` and `a`.
* `AlgebraicTopology.evalLoop_windingClassOn`: its value on a loop `γ` is the winding number of
  `ℓ ∘ γ` times `a`.
* `AlgebraicTopology.evalPath_windingClassOn_eq_zero`: it vanishes on a path between two points
  of `T` with the same image, along which `ℓ` misses a point of the circle.
* `AlgebraicTopology.relativeCohomology.map_windingClassOn`: it is natural.
-/

open Set

namespace AlgebraicTopology

universe v w

variable (R : Type w) [CommRing R] {X : Type} [TopologicalSpace X]
  {A : Type v} [AddCommGroup A] [Module R A]

/-- The pull-back of the cocycle of the circle along a map `ℓ : X → S¹` is a relative cocycle of
`X` modulo any totally disconnected subset: a singular simplex in such a subset is constant. -/
theorem singularCochainMap_circleCochain_mem_relativeCocycles_of_isTotallyDisconnected
    (ℓ : C(X, Circle)) {T : Set X} (hT : IsTotallyDisconnected T) (a : A) :
    singularCochainMap R A 1 ℓ (circleCochain A a) ∈ relativeCocycles R X A T 1 := by
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [relativeCochains, LinearMap.mem_ker, singularCochainMap_restrict_eq_zero_iff]
    intro σ hσ
    rw [singularCochainMap_apply, ← SingularSimplex.ofPath_edgePath σ,
      SingularSimplex.toSSet_map_ofPath, circleCochain, SingularCochain.homCochain_ofPath]
    have hsub : (range (SingularSimplex.toMap σ)).Subsingleton :=
      hT _ (range_subset_iff.2 hσ) (isPreconnected_range (SingularSimplex.toMap σ).continuous)
    have hconst : ∀ s, SingularSimplex.toMap σ s =
        SingularSimplex.toMap σ (stdSimplex.vertex 0) :=
      fun s => hsub (mem_range_self s) (mem_range_self _)
    rw [SingularCochain.conjValue_congr (Circle.exp 0) (windingHom A a)
      ((SingularSimplex.edgePath σ).map ℓ.continuous)
      (Path.refl (ℓ (SingularSimplex.toMap σ (stdSimplex.vertex 0)))) rfl
      (congrArg ℓ (hconst _)) (fun t => congrArg ℓ (hconst _)),
      ← SingularCochain.homCochain_ofPath]
    exact SingularCochain.map_ofPath_refl (circleCochain_mem_oneCocycles A a) _
  · have h : circleCochain A a ∈ singularCocyclesB R Circle A 1 := by
      rw [singularCocycles_one_eq]
      exact circleCochain_mem_oneCocycles A a
    exact (singularCocycleMap R A 1 ℓ ⟨_, h⟩).2

/-- The class of `H^1(X, T; A)` of a continuous map `ℓ : X → S¹` and an element `a` of `A`, for
a totally disconnected subset `T` of `X`: the class of the pull-back along `ℓ` of the cocycle
of the circle whose value on a loop is its winding number times `a`. -/
noncomputable def windingClassOn (ℓ : C(X, Circle)) (T : Set X) (hT : IsTotallyDisconnected T)
    (a : A) : relativeCohomology R X A T 1 :=
  Submodule.Quotient.mk ⟨singularCochainMap R A 1 ℓ (circleCochain A a),
    singularCochainMap_circleCochain_mem_relativeCocycles_of_isTotallyDisconnected R ℓ hT a⟩

/-- For a subset with at most one point, this is the class `AlgebraicTopology.windingClass`. -/
theorem windingClassOn_eq_windingClass (ℓ : C(X, Circle)) (T : Set X) (hT : T.Subsingleton)
    (hT' : IsTotallyDisconnected T) (a : A) :
    windingClassOn R ℓ T hT' a = windingClass R ℓ T hT a :=
  rfl

/-- The value of the class of a map `ℓ : X → S¹` on a loop `γ` of `X` is the winding number of
the loop `ℓ ∘ γ` of the circle times `a`. -/
theorem evalLoop_windingClassOn (ℓ : C(X, Circle)) (T : Set X) (hT : IsTotallyDisconnected T)
    (a : A) {x : X} (γ : Path x x) :
    relativeCohomology.evalLoop R A T γ (windingClassOn R ℓ T hT a) =
      Multiplicative.toAdd (Circle.fundamentalGroupEquiv (ℓ x)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map ℓ.continuous)))) • a := by
  rw [windingClassOn, relativeCohomology.evalLoop_mk]
  change singularCochainMap R A 1 ℓ (circleCochain A a) (SingularSimplex.ofPath γ) = _
  rw [singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath, circleCochain_ofPath]

/-- The cocycle of the circle vanishes on a path with equal ends that misses a point. -/
theorem circleCochain_ofPath_eq_zero_of_forall_ne (a : A) {p q : Circle} (δ : Path p q)
    (h : p = q) {z₀ : Circle} (hz : ∀ t, δ t ≠ z₀) :
    circleCochain A a (SingularSimplex.ofPath δ) = 0 := by
  subst h
  obtain ⟨G, hG⟩ := Circle.exists_lift_of_forall_ne
    (⟨Subtype.val, continuous_subtype_val⟩ : C({w : Circle // w ≠ z₀}, Circle)) z₀ fun w => w.2
  have h0 : Circle.fundamentalGroupEquiv p
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) = Multiplicative.ofAdd 0 :=
    (Circle.fundamentalGroupEquiv_apply_eq_iff δ
      ⟨fun t => G ⟨δ t, hz t⟩, G.continuous.comp (δ.continuous.subtype_mk hz)⟩
      (fun t => hG ⟨δ t, hz t⟩) 0).2 (by
        rw [Int.cast_zero, zero_mul, add_zero]
        exact congrArg G (Subtype.ext (δ.target.trans δ.source.symm)))
  rw [circleCochain_ofPath, h0, toAdd_ofAdd, zero_smul]

/-- The class of a map `ℓ : X → S¹` vanishes on a path between two points of `T` with the same
image under `ℓ`, along which `ℓ` misses a point of the circle. -/
theorem evalPath_windingClassOn_eq_zero (ℓ : C(X, Circle)) (T : Set X)
    (hT : IsTotallyDisconnected T) (a : A) {x y : X} (hx : x ∈ T) (hy : y ∈ T) (γ : Path x y)
    (hxy : ℓ x = ℓ y) {z₀ : Circle} (hz : ∀ t, ℓ (γ t) ≠ z₀) :
    relativeCohomology.evalPath R A T hx hy γ (windingClassOn R ℓ T hT a) = 0 := by
  rw [windingClassOn, relativeCohomology.evalPath_mk]
  change singularCochainMap R A 1 ℓ (circleCochain A a) (SingularSimplex.ofPath γ) = 0
  rw [singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath]
  exact circleCochain_ofPath_eq_zero_of_forall_ne a (γ.map ℓ.continuous) hxy hz

/-- The class of a map to the circle is natural: its pull-back along `j` is the class of the
composite map. -/
theorem relativeCohomology.map_windingClassOn {Y : Type} [TopologicalSpace Y] (j : C(X, Y))
    {S : Set X} {T : Set Y} (hj : MapsTo j S T) (ℓ : C(Y, Circle))
    (hT : IsTotallyDisconnected T) (hS : IsTotallyDisconnected S) (a : A) :
    relativeCohomology.map R A 1 j hj (windingClassOn R ℓ T hT a) =
      windingClassOn R (ℓ.comp j) S hS a := by
  rw [windingClassOn, relativeCohomology.map_mk, windingClassOn]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change singularCochainMap R A 1 j (singularCochainMap R A 1 ℓ (circleCochain A a)) =
    singularCochainMap R A 1 (ℓ.comp j) (circleCochain A a)
  rw [singularCochainMap_comp, LinearMap.comp_apply]

end AlgebraicTopology
