import Canon.AlgebraicTopology.ClassifyingSpace.PL
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.Homotopy.Contractible

universe u

open Bundle Manifold Metric

noncomputable section

namespace ClassifyingSpacePLSanity

/-- The product projection `X × F → X` is trivial over all of `X`. -/
def trivializationFst (X F : Type*) [TopologicalSpace X] [TopologicalSpace F] :
    Trivialization F (Prod.fst : X × F → X) where
  toOpenPartialHomeomorph := (Homeomorph.refl (X × F)).toOpenPartialHomeomorph
  baseSet := Set.univ
  open_baseSet := isOpen_univ
  source_eq := by
    simp only [Homeomorph.refl_toOpenPartialHomeomorph, OpenPartialHomeomorph.refl_partialEquiv,
      PartialEquiv.refl_source, Set.preimage_univ]
  target_eq := by
    simp only [Homeomorph.refl_toOpenPartialHomeomorph, OpenPartialHomeomorph.refl_partialEquiv,
      PartialEquiv.refl_target, Set.univ_prod_univ]
  proj_toFun := fun _ _ => rfl

/-- Any two vectors of `ℝ⁰` are equal. -/
theorem euclideanSpace_zero_eq (v w : EuclideanSpace ℝ (Fin 0)) : v = w := by
  ext i; exact i.elim0

/-- Any two maps into a subsingleton are homotopic. -/
theorem homotopic_of_subsingleton {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Subsingleton Y] (f g : C(X, Y)) : f.Homotopic g := by
  have h : f = g := ContinuousMap.ext fun _ => Subsingleton.elim _ _
  exact h ▸ ContinuousMap.Homotopic.refl f

/-- Two points of a discrete space whose constant maps from a point are homotopic are equal. -/
theorem eq_of_homotopic_const {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y] (a b : Y)
    (h : (ContinuousMap.const PUnit.{1} a).Homotopic (ContinuousMap.const PUnit.{1} b)) :
    a = b := by
  obtain ⟨H⟩ := h
  have hc : Continuous fun t : unitInterval => H (t, PUnit.unit) := by fun_prop
  have := PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
  simp only [ContinuousMap.Homotopy.apply_zero, ContinuousMap.Homotopy.apply_one,
    ContinuousMap.const_apply] at this
  exact this

/-- The trivial bundle `X × ℝⁿ → X`. -/
abbrev trivialBundle (n : ℕ) (X : Type u) [TopologicalSpace X] : EuclideanBundle n X where
  Total := X × EuclideanSpace ℝ (Fin n)
  proj := Prod.fst
  trivializationAt _ := trivializationFst X _
  mem_baseSet _ := Set.mem_univ _

/-- The `ℝⁿ`-bundle underlying a fibre bundle `E` with fibre `ℝⁿ` in the sense of Mathlib's
`FiberBundle`, with its chosen trivializations. -/
abbrev ofFiberBundle {n : ℕ} {B : Type u} [TopologicalSpace B] (E : B → Type u)
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] : EuclideanBundle n B where
  Total := TotalSpace (EuclideanSpace ℝ (Fin n)) E
  proj := TotalSpace.proj
  trivializationAt b := FiberBundle.trivializationAt (EuclideanSpace ℝ (Fin n)) E b
  mem_baseSet b := FiberBundle.mem_baseSet_trivializationAt _ _ b

/-- The `2`-sphere `S² ⊆ ℝ³`, with its smooth structure. -/
abbrev sphereTwo : Type := sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1

/-- The tangent bundle `TS² → S²` as an `ℝ²`-bundle. -/
abbrev tangentBundleSphere : EuclideanBundle 2 sphereTwo :=
  ofFiberBundle (TangentSpace (𝓡 2) : sphereTwo → Type)

/-- The antipodal map `x ↦ -x` of `S²`. -/
def antipodal : C(sphereTwo, sphereTwo) := ⟨fun x => ⟨-x, by simp⟩, by fun_prop⟩

/-- The pullback `a*TS²` of the tangent bundle along the antipodal map `a`. -/
abbrev antipodalPullback : EuclideanBundle 2 sphereTwo :=
  ofFiberBundle
    ((antipodal : sphereTwo → sphereTwo) *ᵖ (TangentSpace (𝓡 2) : sphereTwo → Type))

/-- Every fibre of an `ℝⁿ`-bundle is nonempty. Catches trivializations that are not required to
cover the base (the empty total space would then be a bundle over every space).
Catalogue: ht-con-classifying-space-for-topological-microbundles. -/
theorem fiber_nonempty {n : ℕ} {X : Type u} [TopologicalSpace X] (ξ : EuclideanBundle n X)
    (x : X) : ∃ e, ξ.proj e = x := by
  let t := ξ.trivializationAt x
  have hx : ((x, 0) : X × EuclideanSpace ℝ (Fin n)) ∈ t.target :=
    t.mem_target.2 (ξ.mem_baseSet x)
  exact ⟨_, t.proj_symm_apply hx⟩

/-- The fibres of an `ℝ⁰`-bundle are single points (`ℝ⁰`-bundles are homeomorphisms onto the
base). Catches trivializations not required to contain the point, or a fibre other than `ℝⁿ`.
Catalogue: ht-con-classifying-space-for-topological-microbundles. -/
theorem fiber_subsingleton_zero {X : Type u} [TopologicalSpace X] (ξ : EuclideanBundle 0 X)
    {e e' : ξ.Total} (h : ξ.proj e = ξ.proj e') : e = e' := by
  let t := ξ.trivializationAt (ξ.proj e)
  have he : e ∈ t.source := t.mem_source.2 (ξ.mem_baseSet _)
  have he' : e' ∈ t.source := t.mem_source.2 (h ▸ ξ.mem_baseSet _)
  refine t.toOpenPartialHomeomorph.injOn he he' (Prod.ext ?_ (euclideanSpace_zero_eq _ _))
  rw [t.coe_coe, t.coe_fst he, t.coe_fst he', h]

/-- The trivial line bundle `I × ℝ → I` is an `ℝ¹`-bundle.
Catalogue: ht-con-classifying-space-for-topological-microbundles. -/
theorem nonempty_euclideanBundle_interval : Nonempty (EuclideanBundle 1 unitInterval) :=
  ⟨trivialBundle 1 unitInterval⟩

/-- The tangent bundle `TS² → S²` of the `2`-sphere is an `ℝ²`-bundle, through the
trivializations of Mathlib's tangent bundle. It is not trivial: its Euler number is
`χ(S²) = 2` (hairy ball theorem).
Catalogue: ht-con-classifying-space-for-topological-microbundles. -/
theorem nonempty_euclideanBundle_sphere : Nonempty (EuclideanBundle 2 sphereTwo) :=
  ⟨tangentBundleSphere⟩

/-- The identity of the trivial line bundle over `I` is a bundle map.
Catalogue: ht-con-classifying-space-for-topological-microbundles. -/
theorem nonempty_map_id :
    Nonempty ((trivialBundle 1 unitInterval).Map (trivialBundle 1 unitInterval)) :=
  ⟨{ base := ContinuousMap.id _, toFun := ContinuousMap.id _,
     bijOn := fun _ => Set.bijOn_id _ }⟩

/-- The canonical map `a*TS² → TS²` of the pullback along the antipodal map `a`, a bundle map
covering `a`: the fibre `T_{-x}S²` over `x` goes identically onto the fibre over `a(x) = -x`. -/
def antipodalLift : antipodalPullback.Map tangentBundleSphere where
  base := antipodal
  toFun := ⟨Pullback.lift antipodal, Pullback.continuous_lift _ _ _⟩
  bijOn x := by
    refine ⟨fun p hp => ?_, fun p hp q hq h => ?_, fun q hq => ?_⟩
    · simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp ⊢
      exact congrArg antipodal hp
    · obtain ⟨b, v⟩ := p
      obtain ⟨c, w⟩ := q
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp hq
      subst hp hq
      change (⟨antipodal c, v⟩ : TotalSpace _ (TangentSpace (𝓡 2) : sphereTwo → Type)) =
        ⟨antipodal c, w⟩ at h
      cases eq_of_heq (TotalSpace.mk.inj h).2
      rfl
    · obtain ⟨c, w⟩ := q
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hq
      subst hq
      exact ⟨⟨x, w⟩, rfl, rfl⟩

/-- The pullback of the tangent bundle of `S²` along the antipodal map has a bundle map to
`TS²` covering the antipodal map (not the identity).
Catalogue: ht-con-classifying-space-for-topological-microbundles. -/
theorem nonempty_map_antipodal : Nonempty (antipodalPullback.Map tangentBundleSphere) :=
  ⟨antipodalLift⟩

/-- A bundle map of the trivial `ℝ¹`-bundle over a point to itself is injective: the collapse
`(∗, v) ↦ (∗, 0)` onto the zero section is not a bundle map. Catches a bundle map that only
carries fibres into fibres (not bijectively).
Catalogue: ht-con-classifying-space-for-topological-microbundles. -/
theorem map_injective_point (φ : (trivialBundle 1 PUnit.{1}).Map (trivialBundle 1 PUnit.{1})) :
    Function.Injective φ.toFun := fun _ _ h =>
  (φ.bijOn PUnit.unit).injOn (Subsingleton.elim _ _) (Subsingleton.elim _ _) h

/-- A bundle map from the trivial bundle over a point onto the fibre of `η` over `b`. Catches
trivializations not defined at their point (no chart through the fibre over `b`).
Catalogue: ht-con-classifying-space-for-topological-microbundles. -/
theorem exists_map_point {n : ℕ} {Y : Type u} [TopologicalSpace Y] (η : EuclideanBundle n Y)
    (b : Y) : ∃ φ : (trivialBundle n PUnit.{u + 1}).Map η, ∀ p, φ.base p = b := by
  let t := η.trivializationAt b
  have hb := η.mem_baseSet b
  have hT : ∀ v : EuclideanSpace ℝ (Fin n), (b, v) ∈ t.target := fun _ => t.mem_target.2 hb
  refine ⟨{ base := ContinuousMap.const _ b
            toFun := ⟨fun p : PUnit.{u + 1} × EuclideanSpace ℝ (Fin n) =>
                t.toOpenPartialHomeomorph.symm (b, p.2),
              t.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
                (f := fun p : PUnit.{u + 1} × EuclideanSpace ℝ (Fin n) => (b, p.2)) (by fun_prop)
                fun p => hT p.2⟩
            bijOn := fun _ => ⟨fun p _ => t.proj_symm_apply (hT p.2), ?_, ?_⟩ }, fun _ => rfl⟩
  · intro p _ q _ h
    have h2 := congrArg Prod.snd (t.toOpenPartialHomeomorph.symm.injOn
      (hT p.2) (hT q.2) h)
    exact Prod.ext (Subsingleton.elim _ _) h2
  · intro y hy
    have hy' : η.proj y = b := hy
    have hs : y ∈ t.source := t.mem_source.2 (hy' ▸ hb)
    refine ⟨(PUnit.unit, (t y).2), Subsingleton.elim _ _, ?_⟩
    change t.toOpenPartialHomeomorph.symm (b, (t y).2) = y
    rw [← hy', t.mk_proj_snd hs]
    exact t.left_inv hs

end ClassifyingSpacePLSanity

end
