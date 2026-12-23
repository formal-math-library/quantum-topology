/-
Tests for extended X-surfaces, weighted X-cobordisms and HQFTs with gluing anomaly.
-/
import Canon.DefectTQFT.HQFT.ExtendedHQFT
import Canon.AlgebraicTopology.HQFT.Basic.Sanity
import Canon.Lemmas.HQFT.StateSum.Cylinder.Construct
import Canon.Lemmas.HQFT.StateSum.Cylinder.Stack
import Canon.Lemmas.HQFT.StateSum.Homeomorphs
import Canon.Lemmas.HQFT.VacuumHQFT
import Canon.Lemmas.HQFT.Cover.Double
import Canon.Lemmas.Topology.SumComponentMem
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.SurfaceModel
import Canon.Lemmas.Bordism.PushLagrangian
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.DefectTQFT.HQFT.SphereCobordism
import Canon.Lemmas.FurtherTheory.HQFT.CobordismHomeomorph
import Canon.Lemmas.FurtherTheory.HQFT.MappingCylinder
import Canon.Lemmas.FurtherTheory.HQFT.TorusMaps
import Canon.Lemmas.FurtherTheory.HQFT.TwoTori
import Canon.Lemmas.LinearAlgebra.MaslovVanishing
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.PartCohomology
import Canon.Bordism.Extended.Sanity
import Canon.Lemmas.HQFT.Cover.Deck
import Canon.Lemmas.HQFT.Cover.FoldedTorus
import Canon.Lemmas.HQFT.SignTwist
import Canon.Lemmas.DefectTQFT.HQFT.Extended.Surfaces

/-!
# Tests for HQFTs with gluing anomaly

* The torus with a constant map and a line of its first cohomology is an extended X-surface; with
  the zero subspace it is none, nor are two tori with all classes of the first one.  The classes
  that extend over a filling are a Lagrangian subspace.
* Isomorphisms see the Lagrangian subspaces and need not be identities: the quarter turn relates
  two lines of the torus, but lines of rational and of irrational slope are not isomorphic.
* Disjoint unions see the Lagrangian subspaces, and any two extended X-surfaces have one.
* Cylinders over a surface between Lagrangian subspaces compose with the outer subspaces at the
  ends and the weight corrected by their Maslov index, with its sign; with another line at one end
  a cylinder is no composite.
* Mapping cylinders of isomorphisms glue to that of the composite and act as the isomorphisms do;
  those of other X-homeomorphisms compose with a correction.
* In every theory the exchange of two pieces acts as the exchange of the tensor factors, and the
  rotation of three copies as theirs.
* In every theory the weight acts through a character of the integers, its anomaly, and every unit
  is the anomaly of some theory; cylinders between Lagrangian subspaces compose up to the anomaly.
* Values on closed manifolds: multiplicative, invariant under isomorphisms and homotopies of the
  map.  For the lifts through the double cover of the circle the 3-torus has the value two or zero
  according to its map.
* Isomorphisms respect disjoint unions: two theories with the same spaces, operators and values
  whose identifications for disjoint unions differ by signs are not isomorphic.
-/

noncomputable section

namespace DefectTQFT.ExtendedHQFTSanity

open scoped Manifold ContDiff TensorProduct Topology
open Set AlgebraicTopology HQFT HQFT.Model Manifold.FlatTorus SurfaceModel FurtherTheory

universe v w

variable {X : Type v} [TopologicalSpace X] (x : X)

/-! ### Extended X-surfaces -/

/-- Without map and base point the torus is the standard oriented torus. -/
theorem toClosedSurface_torusX : toClosedSurface (torusX x) = BordismB.flatTorus := by
  have gen : ∀ o : ManifoldOrientation (𝓡 2) (Manifold.FlatTorus 2), (∀ p, o.sign p = 1) →
      ∀ p, o.toOrientation.toFun p = (Manifold.FlatTorus.orientation 2).toFun p := fun o h p =>
    (if_pos (h p)).trans (Module.Basis.orientation_reindex _ _)
  have ext : ∀ a b : Manifold.Orientation (𝓡 2) (Manifold.FlatTorus 2),
      a.toFun = b.toFun → a = b := by
    rintro ⟨_, _⟩ ⟨_, _⟩ rfl
    rfl
  exact congrArg (fun o => (⟨Manifold.FlatTorus 2, o⟩ : BordismB.ClosedOrientedManifold 2))
    (ext _ _ (funext (gen (torusX x).orientation fun _ => rfl)))

/-- A line of the torus is Lagrangian. -/
theorem isLagrangian_span {u : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hu : u ≠ 0) :
    (toClosedSurface (torusX x)).IsLagrangianB (Submodule.span ℝ {u}) := by
  have key : ∀ S : BordismB.ClosedOrientedManifold 2, S = BordismB.flatTorus →
      ∀ L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1),
        (∀ L' : Submodule ℝ (singularCohomologyB ℝ BordismB.flatTorus.carrier ℝ 1), HEq L L' →
          BordismB.flatTorus.IsLagrangianB L') → S.IsLagrangianB L := by
    rintro S rfl L h
    exact h L HEq.rfl
  exact key _ (toClosedSurface_torusX x) _ fun L' h =>
    (eq_of_heq h) ▸ isLagrangian_flatTorus_line hu

/-- The torus with a constant map and the line of a non-zero class. -/
def extTorus (u : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1) (hu : u ≠ 0) :
    ExtendedXSurface X x :=
  ⟨torusX x, Submodule.span ℝ {u}, isLagrangian_span x hu⟩

/-- No extended X-surface is the torus with the zero subspace. -/
theorem not_exists_extTorus_bot :
    ¬ ∃ M : ExtendedXSurface X x, M.toXManifold = torusX x ∧
      HEq M.lagrangian (⊥ : Submodule ℝ (singularCohomologyB ℝ (torusX x).M ℝ 1)) := by
  rintro ⟨⟨T, L, h⟩, rfl, h0⟩
  cases eq_of_heq h0
  exact BordismB.not_isLagrangian_flatTorus_bot (toClosedSurface_torusX x ▸ h)

/-- No weighted X-cobordism is the cylinder over the torus with the zero subspace at its outgoing
end: both ends carry Lagrangian subspaces. -/
theorem not_exists_cylinder_bot :
    ¬ ∃ W : WeightedXCobordism X x, W.toXCobordism = (torusX x).cylinderCobordism ∧
      HEq W.lagrangian₁ (⊥ : Submodule ℝ (singularCohomologyB ℝ (torusX x).M ℝ 1)) := by
  rintro ⟨⟨C, L₀, h₀, L₁, h₁, n⟩, rfl, h⟩
  exact not_exists_extTorus_bot x ⟨⟨torusX x, L₁, h₁⟩, rfl, h⟩

/-- The 2-sphere with a base point, the constant map and the zero subspace. -/
def extSphere : ExtendedXSurface X x where
  toXManifold :=
    { M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
      orientation := SphereCobordism.ofOrientation (Manifold.sphereOrientation 2)
      basepoints := {⟨EuclideanSpace.single 0 1, by simp⟩}
      existsUnique_basepoint := fun m => by
        have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
          Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank])
            (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one)
        exact ⟨_, ⟨rfl, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩,
          fun p hp => hp.1⟩
      charMap := ContinuousMap.const _ x
      charMap_basepoint := fun _ _ => rfl }
  lagrangian := ⊥
  isLagrangian := by
    have key : ∀ S : BordismB.ClosedOrientedManifold 2,
        S = BordismB.ClosedOrientedManifold.sphere 2 → S.IsLagrangianB ⊥ := by
      rintro S rfl
      exact BordismB.ClosedOrientedManifold.exists_isIntersectionForm_isLagrangian_sphere ⊥
    exact key _ (congrArg (fun o => (⟨_, o⟩ : BordismB.ClosedOrientedManifold 2))
      (SphereCobordism.toOrientation_ofOrientation (Manifold.sphereOrientation 2)))

/-- The two winding lines give two different extended X-surfaces on one X-surface. -/
theorem extTorus_ne : extTorus x _ (windingClassOne_ne_zero ℝ) ≠
    extTorus x _ (windingClassTwo_ne_zero ℝ) := by
  intro h
  exact BordismB.extendedTorus_lagrangian_ne (eq_of_heq (ExtendedXSurface.mk.inj h).2)

/-- An extended X-surface with the map forgotten is an extended surface in the sense of
invertible and Reshetikhin–Turaev theories, and conversely its subspace is half-dimensional. -/
theorem exists_extendedSurface (M : ExtendedXSurface X x) :
    ∃ S : BordismB.ExtendedSurface, S.surface = toClosedSurface M.toXManifold ∧
      HEq S.lagrangian M.lagrangian :=
  ⟨⟨toClosedSurface M.toXManifold, M.lagrangian, M.isLagrangian⟩, rfl, HEq.rfl⟩

/-- **Fillings.**  When the surface of an X-surface bounds a compact oriented 3-manifold, the
classes that extend over it are a Lagrangian subspace. -/
theorem exists_of_filling (M : XManifold.{0} X x 2)
    (W : BordismB (BordismB.ClosedOrientedManifold.empty 2) (toClosedSurface M)) :
    ∃ S : ExtendedXSurface X x, S.toXManifold = M ∧
      HEq S.lagrangian (LinearMap.range (singularCohomologyB.map ℝ ℝ 1 W.outEnd)) := by
  have : IsEmpty (BordismB.ClosedOrientedManifold.empty 2).carrier := inferInstance
  obtain ⟨β₀, h₀, hL⟩ := BordismB.ClosedOrientedManifold.isLagrangian_of_isEmpty
    (BordismB.ClosedOrientedManifold.empty 2) ⊤
  obtain ⟨β, h⟩ := FieldTheoryResults.RTDefect.exists_isCupPairing (toClosedSurface M)
  have key := W.isLagrangianB_pushLagrangian h₀ h hL
  rw [BordismB.pushLagrangian, Submodule.comap_top, Submodule.map_top] at key
  exact ⟨⟨M, _, β, h, key⟩, rfl, HEq.rfl⟩

/-- The X-surface of two pieces. -/
def sumX (M N : XManifold.{0} X x 2) : XManifold.{0} X x 2 where
  M := M.M ⊕ N.M
  orientation := M.orientation.sum N.orientation
  basepoints := Sum.inl '' M.basepoints ∪ Sum.inr '' N.basepoints
  existsUnique_basepoint := by
    rintro (a | b)
    · obtain ⟨p, ⟨hp, hc⟩, hu⟩ := M.existsUnique_basepoint a
      refine ⟨Sum.inl p, ⟨Or.inl ⟨p, hp, rfl⟩, inl_mem_connectedComponent_inl_iff.2 hc⟩, ?_⟩
      rintro _ ⟨⟨q, hq, rfl⟩ | ⟨q, -, rfl⟩, hc'⟩
      · exact congrArg Sum.inl (hu q ⟨hq, inl_mem_connectedComponent_inl_iff.1 hc'⟩)
      · exact absurd hc' inr_notMem_connectedComponent_inl
    · obtain ⟨p, ⟨hp, hc⟩, hu⟩ := N.existsUnique_basepoint b
      refine ⟨Sum.inr p, ⟨Or.inr ⟨p, hp, rfl⟩, inr_mem_connectedComponent_inr_iff.2 hc⟩, ?_⟩
      rintro _ ⟨⟨q, -, rfl⟩ | ⟨q, hq, rfl⟩, hc'⟩
      · exact absurd hc' inl_notMem_connectedComponent_inr
      · exact congrArg Sum.inr (hu q ⟨hq, inr_mem_connectedComponent_inr_iff.1 hc'⟩)
  charMap := ⟨Sum.elim M.charMap N.charMap, M.charMap.continuous.sumElim N.charMap.continuous⟩
  charMap_basepoint := by
    rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact M.charMap_basepoint p hp
    · exact N.charMap_basepoint p hp

/-- The two pieces make up the X-surface of two pieces. -/
def sumXUnion (M N : XManifold.{0} X x 2) : M.DisjointUnion N (sumX x M N) where
  i := Sum.inl
  j := Sum.inr
  isLocalDiffeomorph_i := isLocalDiffeomorph_inl
  isLocalDiffeomorph_j := isLocalDiffeomorph_inr
  injective_i := Sum.inl_injective
  injective_j := Sum.inr_injective
  isPreserving_i := M.orientation.isPreserving_inl _
  isPreserving_j := ManifoldOrientation.isPreserving_inr _ N.orientation
  isCompl_range := isCompl_range_inl_range_inr
  basepoints := rfl
  charMap_i _ := rfl
  charMap_j _ := rfl

/-- The surface under two pieces is the disjoint union of the surfaces under them. -/
theorem toClosedSurface_sumX (M N : XManifold.{0} X x 2) :
    toClosedSurface (sumX x M N) = (toClosedSurface M).sum (toClosedSurface N) := by
  have ext : ∀ a b : Manifold.Orientation (𝓡 2) (M.M ⊕ N.M), a.toFun = b.toFun → a = b := by
    rintro ⟨_, _⟩ ⟨_, _⟩ rfl
    rfl
  exact congrArg (fun o => (⟨M.M ⊕ N.M, o⟩ : BordismB.ClosedOrientedManifold 2))
    (ext _ _ (funext fun p => by cases p <;> rfl))

/-- The surface under two tori is the disjoint union of two standard oriented tori. -/
theorem toClosedSurface_twoTori :
    toClosedSurface (sumX x (torusX x) (torusX x)) = BordismB.flatTorus.sum BordismB.flatTorus := by
  rw [toClosedSurface_sumX, toClosedSurface_torusX]

/-- The cup product pairing of two tori is the orthogonal sum of the period forms. -/
theorem isCupPairing_twoTori : (BordismB.flatTorus.sum BordismB.flatTorus).IsCupPairing
    (p := 1) (q := 1) ℝ (singularCohomologyB.sumForm (periodForm ℝ) (periodForm ℝ)) :=
  BordismB.ClosedOrientedManifold.IsCupPairing.sumForm
    (M := BordismB.flatTorus) (N := BordismB.flatTorus)
    (BordismB.ClosedOrientedManifold.isCupPairing_flatTorus_periodForm ℝ)
    (BordismB.ClosedOrientedManifold.isCupPairing_flatTorus_periodForm ℝ)

/-- **Half the dimension is not enough.**  No extended X-surface is made of two tori with the
classes that vanish on the second torus, half of the first cohomology. -/
theorem not_exists_twoTori_ker :
    ¬ ∃ M : ExtendedXSurface X x, M.toXManifold = sumX x (torusX x) (torusX x) ∧
      HEq M.lagrangian (LinearMap.ker (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInr :
        C(Manifold.FlatTorus 2, Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2)))) := by
  have key : ∀ S : BordismB.ClosedOrientedManifold 2,
      S = BordismB.flatTorus.sum BordismB.flatTorus →
      ∀ L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1),
        HEq L firstTorusClasses → ¬ S.IsLagrangianB L := by
    rintro S rfl L h ⟨β, hβ, hL⟩
    cases eq_of_heq h
    obtain rfl := hβ.eq isCupPairing_twoTori
    exact not_isLagrangianB_firstTorusClasses hL
  rintro ⟨⟨M, L, hL⟩, rfl, h⟩
  exact key _ (toClosedSurface_twoTori x) L h hL

/-- Two tori with the classes that have the same first and opposite second periods on them. -/
def mirrorTori : ExtendedXSurface X x where
  toXManifold := sumX x (torusX x) (torusX x)
  lagrangian := mirrorClasses
  isLagrangian := by
    have key : ∀ S : BordismB.ClosedOrientedManifold 2,
        S = BordismB.flatTorus.sum BordismB.flatTorus →
        ∀ L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1),
          HEq L mirrorClasses → S.IsLagrangianB L := by
      rintro S rfl L h
      cases eq_of_heq h
      exact ⟨_, isCupPairing_twoTori, isLagrangianB_mirrorClasses⟩
    exact key _ (toClosedSurface_twoTori x) _ HEq.rfl

/-- **Lagrangian subspaces of a disjoint union need not be sums.**  The classes of the subspace of
`mirrorTori` have the same first periods and opposite second periods on the two tori. -/
theorem mem_lagrangian_mirrorTori
    (c : singularCohomologyB ℝ (Manifold.FlatTorus 2 ⊕ Manifold.FlatTorus 2) ℝ 1) :
    c ∈ (mirrorTori x).lagrangian ↔
      periodOne ℝ (singularCohomologyB.map ℝ ℝ 1 ContinuousMap.sumInl c) =
          periodOne ℝ (singularCohomologyB.map ℝ ℝ 1 ContinuousMap.sumInr c) ∧
        periodTwo ℝ (singularCohomologyB.map ℝ ℝ 1 ContinuousMap.sumInl c) =
          -periodTwo ℝ (singularCohomologyB.map ℝ ℝ 1 ContinuousMap.sumInr c) :=
  mem_mirrorClasses

/-! ### Isomorphisms of extended X-surfaces -/

/-- The identity of an extended X-surface. -/
def isoRefl (M : ExtendedXSurface X x) : M.Iso M where
  toXHomeomorph := XManifold.XHomeomorph.refl M.toXManifold
  map_lagrangian := by rw [show (⟨(XManifold.XHomeomorph.refl M.toXManifold).toDiffeomorph,
      (XManifold.XHomeomorph.refl M.toXManifold).toDiffeomorph.continuous⟩ :
        C(M.toXManifold.M, M.toXManifold.M)) = ContinuousMap.id _ from rfl,
    singularCohomologyB.map_id, Submodule.map_id]

/-- The identity of the torus is no isomorphism between two different lines. -/
theorem iso_extTorus_ne
    (e : (extTorus x _ (windingClassOne_ne_zero ℝ)).Iso
      (extTorus x _ (windingClassTwo_ne_zero ℝ))) :
    ∃ m : Manifold.FlatTorus 2, e.toXHomeomorph.toDiffeomorph m ≠ m := by
  by_contra hc
  push Not at hc
  have h := e.map_lagrangian
  have heq : (⟨e.toXHomeomorph.toDiffeomorph, e.toXHomeomorph.toDiffeomorph.continuous⟩ :
      C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) = ContinuousMap.id _ :=
    ContinuousMap.ext hc
  replace h := (congrArg (fun f : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2) =>
    Submodule.map (singularCohomologyB.map ℝ ℝ 1 f) _) heq).symm.trans h
  rw [singularCohomologyB.map_id] at h
  erw [Submodule.map_id] at h
  exact BordismB.extendedTorus_lagrangian_ne h.symm

/-- The composite of two isomorphisms of extended X-surfaces. -/
def isoTrans {M N L : ExtendedXSurface X x} (f : M.Iso N) (g : N.Iso L) : M.Iso L where
  toXHomeomorph := f.toXHomeomorph.trans g.toXHomeomorph
  map_lagrangian := by
    rw [← f.map_lagrangian, ← g.map_lagrangian, ← Submodule.map_comp,
      ← singularCohomologyB.map_comp]
    rfl

/-- The inverse of an isomorphism of extended X-surfaces. -/
def isoSymm {M N : ExtendedXSurface X x} (f : M.Iso N) : N.Iso M where
  toXHomeomorph := f.toXHomeomorph.symm
  map_lagrangian := by
    rw [← f.map_lagrangian, ← Submodule.map_comp, ← singularCohomologyB.map_comp]
    refine (congrArg (fun h : C(N.toXManifold.M, N.toXManifold.M) =>
      N.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 h))
      (ContinuousMap.ext fun m => f.toXHomeomorph.toDiffeomorph.apply_symm_apply m :
        _ = ContinuousMap.id _)).trans ?_
    rw [singularCohomologyB.map_id, Submodule.map_id]

/-- A map with an integer matrix pulls the line of `u'` back to the line of `u` when it pulls the
class back. -/
theorem map_matrixX_span (S : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    {u u' : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1}
    (h : singularCohomologyB.map ℝ ℝ 1 (matrixContinuousMap S.1) u' = u) :
    (Submodule.span ℝ {u'}).map (singularCohomologyB.map ℝ ℝ 1
      (⟨(matrixX x S).toDiffeomorph, (matrixX x S).toDiffeomorph.continuous⟩ :
        C(Manifold.FlatTorus 2, Manifold.FlatTorus 2))) = Submodule.span ℝ {u} := by
  have key : ∀ φ : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1 →ₗ[ℝ] _, φ u' = u →
      (Submodule.span ℝ {u'}).map φ = Submodule.span ℝ {u} := fun φ h => by
    rw [LinearMap.map_span, image_singleton, h]
  exact key _ h

/-- The map of the torus with an integer matrix of determinant one is an isomorphism onto the torus
with the line of a class from the torus with the line of the pulled back class. -/
def matrixIso (S : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    {u u' : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hu : u ≠ 0) (hu' : u' ≠ 0)
    (h : singularCohomologyB.map ℝ ℝ 1 (matrixContinuousMap S.1) u' = u) :
    (extTorus x u hu).Iso (extTorus x u' hu') where
  toXHomeomorph := matrixX x S
  map_lagrangian := map_matrixX_span x S h

/-- The matrix of the quarter turn of the plane. -/
def quarterTurn : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

/-- The quarter turn pulls the second winding class back to the first. -/
theorem map_quarterTurn : singularCohomologyB.map ℝ ℝ 1 (matrixContinuousMap quarterTurn.1)
    (windingClassTwo ℝ) = windingClassOne ℝ := by
  refine eq_of_periodOne_eq_of_periodTwo_eq ℝ ?_ ?_
  · rw [periodOne_map_matrixContinuousMap, periodOne_windingClassOne, periodOne_windingClassTwo,
      periodTwo_windingClassTwo]
    simp [quarterTurn]
  · rw [periodTwo_map_matrixContinuousMap, periodTwo_windingClassOne, periodOne_windingClassTwo,
      periodTwo_windingClassTwo]
    simp [quarterTurn]

/-- **Isomorphisms need not be identities.**  The quarter turn is an isomorphism between the torus
with the first and the torus with the second winding line. -/
def turnIso : (extTorus x _ (windingClassOne_ne_zero ℝ)).Iso
    (extTorus x _ (windingClassTwo_ne_zero ℝ)) :=
  matrixIso x quarterTurn _ _ map_quarterTurn

/-- The torus with the first winding line is isomorphic to the torus with the second, though not by
the identity. -/
theorem nonempty_iso_extTorus : Nonempty ((extTorus x _ (windingClassOne_ne_zero ℝ)).Iso
    (extTorus x _ (windingClassTwo_ne_zero ℝ))) :=
  ⟨turnIso x⟩

/-- The tori with all the lines of coprime integer slopes are isomorphic. -/
theorem nonempty_iso_of_isCoprime {p q : ℤ} (h : IsCoprime p q)
    (hu : (p : ℝ) • windingClassOne ℝ + (q : ℝ) • windingClassTwo ℝ ≠ 0) :
    Nonempty ((extTorus x _ hu).Iso (extTorus x _ (windingClassOne_ne_zero ℝ))) := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨matrixIso x ⟨!![p, q; -b, a], by rw [Matrix.det_fin_two_of]; linarith⟩ hu _ ?_⟩
  refine eq_of_periodOne_eq_of_periodTwo_eq ℝ ?_ ?_
  · rw [periodOne_map_matrixContinuousMap]
    simp [periodOne_windingClassOne, periodOne_windingClassTwo, periodTwo_windingClassOne]
  · rw [periodTwo_map_matrixContinuousMap]
    simp [periodTwo_windingClassOne, periodTwo_windingClassTwo, periodOne_windingClassOne]

/-- **Not all lines are alike.**  The torus with a line of irrational slope is not isomorphic to
the torus with the line of the first winding class, by any X-homeomorphism. -/
theorem isEmpty_iso_of_irrational {s : ℝ} (hs : Irrational s)
    (hu : windingClassOne ℝ + s • windingClassTwo ℝ ≠ 0) :
    IsEmpty ((extTorus x _ hu).Iso (extTorus x _ (windingClassOne_ne_zero ℝ))) :=
  ⟨fun e => by
    have h : e.toXHomeomorph.toDiffeomorph (0 : Manifold.FlatTorus 2) ∈
        ({0} : Set (Manifold.FlatTorus 2)) :=
      e.toXHomeomorph.image_basepoints.subset (mem_image_of_mem _ rfl)
    exact map_span_windingClassOne_ne
      ⟨e.toXHomeomorph.toDiffeomorph, e.toXHomeomorph.toDiffeomorph.continuous⟩ h hs
      e.map_lagrangian⟩

/-- **Isotopic maps respect the same subspaces.**  An X-homeomorphism isotopic to an isomorphism of
extended X-surfaces is one. -/
theorem exists_iso_of_isotopic {M N : ExtendedXSurface X x} (f : M.Iso N)
    (g : M.toXManifold.XHomeomorph N.toXManifold) (h : f.toXHomeomorph.Isotopic g) :
    ∃ e : M.Iso N, e.toXHomeomorph = g := by
  obtain ⟨F, hF, h₀, h₁, -⟩ := h
  refine ⟨⟨g, (congrArg (fun φ => N.lagrangian.map φ) ?_).trans f.map_lagrangian⟩, rfl⟩
  exact singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 (ContinuousMap.Homotopic.symm ⟨{
    toFun := fun p => F (p.2, p.1)
    continuous_toFun := hF.comp continuous_swap
    map_zero_left := h₀
    map_one_left := h₁ }⟩)

/-! ### Disjoint unions -/

/-- The first cohomology of an empty X-surface is zero. -/
theorem subsingleton_cohomology {x : X} {M : XManifold.{0} X x 2} (h : IsEmpty M.M) :
    Subsingleton (singularCohomologyB ℝ M.M ℝ 1) :=
  singularCohomologyB.subsingleton_of_isEmpty ℝ ℝ 1

/-- The empty extended X-surface. -/
def extEmpty : ExtendedXSurface X x where
  toXManifold := emptyX X x 2
  lagrangian := ⊥
  isLagrangian := by
    have : IsEmpty (toClosedSurface (emptyX X x 2)).carrier :=
      inferInstanceAs (IsEmpty (emptyX X x 2).M)
    exact BordismB.ClosedOrientedManifold.isLagrangian_of_isEmpty _ _

/-- An extended X-surface is its disjoint union with the empty one. -/
def disjointUnionExtEmpty (M : ExtendedXSurface X x) : M.DisjointUnion (extEmpty x) M where
  toDisjointUnion := BasicSanity.disjointUnionEmpty M.toXManifold
  lagrangian_eq := by
    have : Subsingleton (singularCohomologyB ℝ (emptyX X x 2).M ℝ 1) :=
      subsingleton_cohomology inferInstance
    refine SetLike.ext fun c => ?_
    refine ⟨fun hc => Submodule.mem_inf.2 ⟨?_, ?_⟩, fun hc => ?_⟩
    · show singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.id _) c ∈ M.lagrangian
      rw [singularCohomologyB.map_id]
      exact hc
    · exact (Submodule.mem_bot ℝ).2 (Subsingleton.elim _ _)
    · have h : singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.id _) c ∈ M.lagrangian := hc.1
      rwa [singularCohomologyB.map_id] at h

/-- A disjoint union with the empty surface cannot change the line. -/
theorem disjointUnion_extTorus_ne
    (D : (extTorus x _ (windingClassOne_ne_zero ℝ)).DisjointUnion (extEmpty x)
      (extTorus x _ (windingClassTwo_ne_zero ℝ))) :
    ∃ m : Manifold.FlatTorus 2, D.toDisjointUnion.i m ≠ m := by
  by_contra hc
  push Not at hc
  have : Subsingleton (singularCohomologyB ℝ (extEmpty x).toXManifold.M ℝ 1) :=
    subsingleton_cohomology (inferInstanceAs (IsEmpty (emptyX X x 2).M))
  have h := D.lagrangian_eq
  have heq : (⟨D.toDisjointUnion.i, D.toDisjointUnion.isLocalDiffeomorph_i.contMDiff.continuous⟩ :
      C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) = ContinuousMap.id _ :=
    ContinuousMap.ext hc
  replace h := h.trans (congrArg (fun f : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2) =>
    Submodule.comap (singularCohomologyB.map ℝ ℝ 1 f) _ ⊓ _) heq)
  rw [singularCohomologyB.map_id] at h
  erw [Submodule.comap_id] at h
  rw [Subsingleton.elim (extEmpty x).lagrangian ⊤, Submodule.comap_top] at h
  erw [inf_top_eq] at h
  exact BordismB.extendedTorus_lagrangian_ne h.symm

/-- Any two extended X-surfaces have a disjoint union. -/
theorem exists_disjointUnion (M N : ExtendedXSurface X x) :
    ∃ L : ExtendedXSurface X x, Nonempty (M.DisjointUnion N L) := by
  have key : ∀ S, S = (toClosedSurface M.toXManifold).sum (toClosedSurface N.toXManifold) →
      ∀ L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1),
        HEq L (BordismB.sumLagrangian (M := toClosedSurface M.toXManifold)
          (M' := toClosedSurface N.toXManifold) M.lagrangian N.lagrangian) → S.IsLagrangianB L := by
    rintro S rfl L h
    cases eq_of_heq h
    exact BordismB.ClosedOrientedManifold.IsLagrangianB.sum M.isLagrangian N.isLagrangian
  exact ⟨⟨sumX x M.toXManifold N.toXManifold,
      BordismB.sumLagrangian (M := toClosedSurface M.toXManifold)
        (M' := toClosedSurface N.toXManifold) M.lagrangian N.lagrangian,
      key _ (toClosedSurface_sumX x M.toXManifold N.toXManifold) _ HEq.rfl⟩,
    ⟨⟨sumXUnion x M.toXManifold N.toXManifold, rfl⟩⟩⟩

/-- Two tori with their lines make up a surface each of whose Lagrangian classes restricts to the
two tori into the two lines, and every pair of classes of the lines arises. -/
theorem disjointUnion_twoTori :
    ∃ (L : ExtendedXSurface X x)
      (D : (extTorus x _ (windingClassOne_ne_zero ℝ)).DisjointUnion
        (extTorus x _ (windingClassTwo_ne_zero ℝ)) L),
      ∀ c, c ∈ L.lagrangian ↔
        singularCohomologyB.map ℝ ℝ 1
            (⟨D.toDisjointUnion.i, D.toDisjointUnion.isLocalDiffeomorph_i.contMDiff.continuous⟩ :
              C((torusX x).M, L.toXManifold.M)) c ∈ Submodule.span ℝ {windingClassOne ℝ} ∧
          singularCohomologyB.map ℝ ℝ 1
            (⟨D.toDisjointUnion.j, D.toDisjointUnion.isLocalDiffeomorph_j.contMDiff.continuous⟩ :
              C((torusX x).M, L.toXManifold.M)) c ∈ Submodule.span ℝ {windingClassTwo ℝ} := by
  obtain ⟨L, ⟨D⟩⟩ := exists_disjointUnion x (extTorus x _ (windingClassOne_ne_zero ℝ))
    (extTorus x _ (windingClassTwo_ne_zero ℝ))
  exact ⟨L, D, fun c => by rw [D.lagrangian_eq]; exact Submodule.mem_inf⟩

/-- Two spheres make up an extended X-surface whose subspace is all of the first cohomology. -/
theorem disjointUnion_twoSpheres :
    ∃ L : ExtendedXSurface X x,
      Nonempty ((extSphere x).DisjointUnion (extSphere x) L) ∧ L.lagrangian = ⊤ := by
  obtain ⟨L, ⟨D⟩⟩ := exists_disjointUnion x (extSphere x) (extSphere x)
  have : Subsingleton (singularCohomologyB ℝ (extSphere x).toXManifold.M ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  refine ⟨L, ⟨D⟩, ?_⟩
  rw [D.lagrangian_eq, Subsingleton.elim (extSphere x).lagrangian ⊤, Submodule.comap_top,
    Submodule.comap_top, inf_top_eq]

/-! ### Weighted cobordisms -/

/-- The cylinder over an X-surface with Lagrangian subspaces at its two ends and a weight. -/
def cylW (M : XManifold.{0} X x 2) (L L' : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1))
    (hL : (toClosedSurface M).IsLagrangianB L) (hL' : (toClosedSurface M).IsLagrangianB L')
    (n : ℤ) :
    WeightedXCobordism X x where
  toXCobordism := M.cylinderCobordism
  lagrangian₀ := L
  isLagrangian₀ := hL
  lagrangian₁ := L'
  isLagrangian₁ := hL'
  weight := n

/-- A cylinder carries a subspace to itself. -/
theorem pushLagrangian_cylW (M : XManifold.{0} X x 2)
    (L L' : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1))
    (hL : (toClosedSurface M).IsLagrangianB L) (hL' : (toClosedSurface M).IsLagrangianB L')
    (n : ℤ) :
    (cylW x M L L' hL hL' n).pushLagrangian = L := by
  refine Eq.trans (congrArg (fun f => (Submodule.comap f L).map _) (map_incl_eq x M)) ?_
  exact map_comap_retract _ (cylProj x M) (ContinuousMap.ext fun _ => rfl) L

/-- A cylinder carries a subspace back to itself. -/
theorem pullLagrangian_cylW (M : XManifold.{0} X x 2)
    (L L' : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1))
    (hL : (toClosedSurface M).IsLagrangianB L) (hL' : (toClosedSurface M).IsLagrangianB L')
    (n : ℤ) :
    (cylW x M L L' hL hL' n).pullLagrangian = L' := by
  refine Eq.trans (congrArg (fun f => (Submodule.comap f L').map _) (map_incl_eq x M).symm) ?_
  exact map_comap_retract _ (cylProj x M) (ContinuousMap.ext fun _ => rfl) L'

/-- The cylinder over the torus from one non-zero line to another. -/
abbrev lineCyl {u u' : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hu : u ≠ 0)
    (hu' : u' ≠ 0) (n : ℤ) : WeightedXCobordism X x :=
  cylW x (torusX x) _ _ (isLagrangian_span x hu) (isLagrangian_span x hu') n

/-- The intersection form of the torus surface is the period form. -/
theorem cupPairing_torusX_eq
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1)}
    (h : (toClosedSurface (torusX x)).IsCupPairing (p := 1) (q := 1) ℝ β) : β = periodForm ℝ := by
  have key : ∀ S : BordismB.ClosedOrientedManifold 2, S = BordismB.flatTorus →
      ∀ B : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1),
        S.IsCupPairing (p := 1) (q := 1) ℝ B → ∀ C, HEq B C →
          BordismB.flatTorus.IsCupPairing (p := 1) (q := 1) ℝ C := by
    rintro S rfl B hB C rfl
    exact hB
  exact (key _ (toClosedSurface_torusX x) β h β HEq.rfl).eq
    (BordismB.isIntersectionForm_flatTorus_periodForm ℝ)

/-- The weight of a composite of two cylinders over the torus glued by the identity. -/
theorem weight_eq_of_isGluing
    {L₁ L₂ L₂' L₃ : Submodule ℝ (singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1)}
    {h₁ : (toClosedSurface (torusX x)).IsLagrangianB L₁}
    {h₂ : (toClosedSurface (torusX x)).IsLagrangianB L₂}
    {h₂' : (toClosedSurface (torusX x)).IsLagrangianB L₂'}
    {h₃ : (toClosedSurface (torusX x)).IsLagrangianB L₃} {a b : ℤ} {W : WeightedXCobordism X x}
    {f : (cylW x (torusX x) L₁ L₂ h₁ h₂ a).base₁.Iso (cylW x (torusX x) L₂' L₃ h₂' h₃ b).base₀}
    {g : XCobordism.Gluing (torusX x).cylinderCobordism (torusX x).cylinderCobordism
      W.toXCobordism f.toXHomeomorph}
    (hf : ∀ m : Manifold.FlatTorus 2, f.toXHomeomorph.toDiffeomorph m = m)
    (h : WeightedXCobordism.IsGluing _ _ W f g) :
    W.weight = a + b - (periodForm ℝ).maslovIndexB L₁ L₂ L₃ := by
  obtain ⟨-, -, β, hβ, hw⟩ := h
  have hid : (⟨f.toXHomeomorph.toDiffeomorph, f.toXHomeomorph.toDiffeomorph.continuous⟩ :
      C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) = ContinuousMap.id _ := ContinuousMap.ext hf
  refine hw.trans (congrArg (fun z => a + b - z) ?_)
  have hL : ∀ L : Submodule ℝ (singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1),
      L.map (singularCohomologyB.map ℝ ℝ 1
        (⟨f.toXHomeomorph.toDiffeomorph, f.toXHomeomorph.toDiffeomorph.continuous⟩ :
          C(Manifold.FlatTorus 2, Manifold.FlatTorus 2))) = L := fun L => by
    rw [hid, singularCohomologyB.map_id, Submodule.map_id]
  exact congr (congr (congrArg₂ LinearMap.BilinForm.maslovIndexB (cupPairing_torusX_eq x hβ)
    (pushLagrangian_cylW x (torusX x) L₁ L₂ h₁ h₂ a)) rfl)
    ((congrArg (fun L => Submodule.map _ L)
      (pullLagrangian_cylW x (torusX x) L₂' L₃ h₂' h₃ b)).trans (hL L₃))

/-- **The sign of the correction.**  Gluing by the identity the cylinders from the first winding
line to the second and from the second to that of the sum adds one to the weights. -/
theorem weight_of_isGluing_torus {a b : ℤ} {W : WeightedXCobordism X x}
    {f : (lineCyl x (windingClassOne_ne_zero ℝ) (windingClassTwo_ne_zero ℝ) a).base₁.Iso
      (lineCyl x (windingClassTwo_ne_zero ℝ)
        windingSum_ne_zero b).base₀}
    {g : XCobordism.Gluing (torusX x).cylinderCobordism (torusX x).cylinderCobordism
      W.toXCobordism f.toXHomeomorph}
    (hf : ∀ m : Manifold.FlatTorus 2, f.toXHomeomorph.toDiffeomorph m = m)
    (h : WeightedXCobordism.IsGluing _ _ W f g) : W.weight = a + b + 1 := by
  refine (weight_eq_of_isGluing x hf h).trans (Eq.trans (congrArg (fun z : ℤ => a + b - z)
    (LinearMap.BilinForm.maslovIndex_span_singleton _ (periodForm_self ℝ)
      (periodForm_windingClassOne_windingClassTwo ℝ))) ?_)
  ring

/-- The composite through the middle line equal to the first line has no correction. -/
theorem weight_of_isGluing_torus_same {a b : ℤ} {W : WeightedXCobordism X x}
    {f : (lineCyl x (windingClassOne_ne_zero ℝ) (windingClassOne_ne_zero ℝ) a).base₁.Iso
      (lineCyl x (windingClassOne_ne_zero ℝ) (windingClassTwo_ne_zero ℝ) b).base₀}
    {g : XCobordism.Gluing (torusX x).cylinderCobordism (torusX x).cylinderCobordism
      W.toXCobordism f.toXHomeomorph}
    (hf : ∀ m : Manifold.FlatTorus 2, f.toXHomeomorph.toDiffeomorph m = m)
    (h : WeightedXCobordism.IsGluing _ _ W f g) : W.weight = a + b := by
  rw [weight_eq_of_isGluing x hf h]
  erw [LinearMap.BilinForm.maslovIndex_self_left _ (periodForm_self ℝ)]
  ring

/-- The identity of the middle torus with the line of the second winding class. -/
def midIso (a b : ℤ) :
    (lineCyl x (windingClassOne_ne_zero ℝ) (windingClassTwo_ne_zero ℝ) a).base₁.Iso
      (lineCyl x (windingClassTwo_ne_zero ℝ)
        windingSum_ne_zero b).base₀ :=
  isoRefl x (extTorus x _ (windingClassTwo_ne_zero ℝ))

/-- **A composite with a correction.**  The cylinders from the first winding line to the second
and from the second to that of the sum glue to a cylinder of the weight `a + b + 1` and of no
other weight. -/
theorem isGluing_torus_iff (a b c : ℤ) :
    WeightedXCobordism.IsGluing
      (lineCyl x (windingClassOne_ne_zero ℝ) (windingClassTwo_ne_zero ℝ) a)
      (lineCyl x (windingClassTwo_ne_zero ℝ) windingSum_ne_zero b)
      (lineCyl x (windingClassOne_ne_zero ℝ) windingSum_ne_zero c)
      (midIso x a b) (cylGluing x (torusX x)) ↔ c = a + b + 1 := by
  constructor
  · exact fun h => weight_of_isGluing_torus x (fun _ => rfl) h
  · intro hc
    have hid : ∀ L : Submodule ℝ (singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1),
        L.map (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.id _)) = L := fun L => by
      rw [singularCohomologyB.map_id, Submodule.map_id]
    have key : ∀ S : BordismB.ClosedOrientedManifold 2, S = BordismB.flatTorus →
        ∀ B : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1), HEq B (periodForm ℝ) →
          S.IsCupPairing (p := 1) (q := 1) ℝ B := by
      rintro S rfl B rfl
      exact BordismB.isIntersectionForm_flatTorus_periodForm ℝ
    refine ⟨hid _, hid _, periodForm ℝ, key _ (toClosedSurface_torusX x) _ HEq.rfl, ?_⟩
    refine hc.trans (Eq.symm ((congrArg (fun z : ℤ => a + b - z) ?_).trans
      (show a + b - (-1) = a + b + 1 by ring)))
    refine (congr (congr (congrArg₂ LinearMap.BilinForm.maslovIndexB rfl
      (pushLagrangian_cylW x (torusX x) _ _ _ _ a)) rfl)
      ((congrArg (fun L => Submodule.map _ L)
        (pullLagrangian_cylW x (torusX x) _ _ _ _ b)).trans (hid _))).trans ?_
    exact LinearMap.BilinForm.maslovIndex_span_singleton _ (periodForm_self ℝ)
      (periodForm_windingClassOne_windingClassTwo ℝ)

/-- Cylinders over a surface between three Lagrangian subspaces glue to a cylinder exactly when it
has the outer two of them at its ends and its weight is the sum of the weights minus the Maslov
index of the three subspaces. -/
theorem isGluing_cylW_iff_outer (M : XManifold.{0} X x 2)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.M ℝ 1)}
    (hβ : (toClosedSurface M).IsCupPairing (p := 1) (q := 1) ℝ β)
    {L₁ L₂ L₃ K₁ K₃ : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1)}
    (h₁ : (toClosedSurface M).IsLagrangianB L₁) (h₂ : (toClosedSurface M).IsLagrangianB L₂)
    (h₃ : (toClosedSurface M).IsLagrangianB L₃) (k₁ : (toClosedSurface M).IsLagrangianB K₁)
    (k₃ : (toClosedSurface M).IsLagrangianB K₃) (a b c : ℤ) :
    WeightedXCobordism.IsGluing (cylW x M L₁ L₂ h₁ h₂ a) (cylW x M L₂ L₃ h₂ h₃ b)
      (cylW x M K₁ K₃ k₁ k₃ c) (isoRefl x ⟨M, L₂, h₂⟩) (cylGluing x M) ↔
        K₁ = L₁ ∧ K₃ = L₃ ∧ c = a + b - β.maslovIndexB L₁ L₂ L₃ := by
  have hid : ∀ L : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1),
      L.map (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.id _)) = L := fun L => by
    rw [singularCohomologyB.map_id, Submodule.map_id]
  have key : ∀ β' : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.M ℝ 1),
      β'.maslovIndexB (cylW x M L₁ L₂ h₁ h₂ a).pushLagrangian L₂
        ((cylW x M L₂ L₃ h₂ h₃ b).pullLagrangian.map
          (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.id _))) = β'.maslovIndexB L₁ L₂ L₃ :=
    fun β' => by
      rw [pushLagrangian_cylW, pullLagrangian_cylW]
      erw [hid]
  constructor
  · rintro ⟨e₁, e₃, β', hβ', hw⟩
    obtain rfl : β' = β := hβ'.eq hβ
    exact ⟨(hid K₁).symm.trans e₁, (hid K₃).symm.trans e₃,
      hw.trans (congrArg (fun z : ℤ => a + b - z) (key β'))⟩
  · rintro ⟨rfl, rfl, hc⟩
    exact ⟨hid _, hid _, β, hβ, hc.trans (congrArg (fun z : ℤ => a + b - z) (key β).symm)⟩

/-- **Wrong outer lines.**  A cylinder over the torus that does not begin at the line where the
first piece begins, or does not end where the second ends, is no composite of the two, whatever its
weight. -/
theorem not_isGluing_torus_outer (a b c : ℤ) :
    ¬ WeightedXCobordism.IsGluing
        (lineCyl x (windingClassOne_ne_zero ℝ) (windingClassTwo_ne_zero ℝ) a)
        (lineCyl x (windingClassTwo_ne_zero ℝ) (windingClassOne_ne_zero ℝ) b)
        (lineCyl x (windingClassTwo_ne_zero ℝ) (windingClassOne_ne_zero ℝ) c)
        (isoRefl x (extTorus x _ (windingClassTwo_ne_zero ℝ))) (cylGluing x (torusX x)) ∧
      ¬ WeightedXCobordism.IsGluing
        (lineCyl x (windingClassOne_ne_zero ℝ) (windingClassTwo_ne_zero ℝ) a)
        (lineCyl x (windingClassTwo_ne_zero ℝ) (windingClassOne_ne_zero ℝ) b)
        (lineCyl x (windingClassOne_ne_zero ℝ) (windingClassTwo_ne_zero ℝ) c)
        (isoRefl x (extTorus x _ (windingClassTwo_ne_zero ℝ))) (cylGluing x (torusX x)) := by
  have h₂ := isLagrangian_span x (windingClassTwo_ne_zero ℝ)
  obtain ⟨β, hβ, -⟩ := id h₂
  exact ⟨fun h => BordismB.extendedTorus_lagrangian_ne
      ((isGluing_cylW_iff_outer x (torusX x) hβ _ h₂ _ _ _ a b c).1 h).1.symm,
    fun h => BordismB.extendedTorus_lagrangian_ne
      ((isGluing_cylW_iff_outer x (torusX x) hβ _ h₂ _ _ _ a b c).1 h).2.1.symm⟩

/-- Cylinders over a surface between three Lagrangian subspaces glue to a cylinder whose weight is
the sum of the weights minus the Maslov index of the three subspaces, and to no other cylinder. -/
theorem isGluing_cylW_iff (M : XManifold.{0} X x 2)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.M ℝ 1)}
    (hβ : (toClosedSurface M).IsCupPairing (p := 1) (q := 1) ℝ β)
    {L₁ L₂ L₃ : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1)}
    (h₁ : (toClosedSurface M).IsLagrangianB L₁) (h₂ : (toClosedSurface M).IsLagrangianB L₂)
    (h₃ : (toClosedSurface M).IsLagrangianB L₃) (a b c : ℤ) :
    WeightedXCobordism.IsGluing (cylW x M L₁ L₂ h₁ h₂ a) (cylW x M L₂ L₃ h₂ h₃ b)
      (cylW x M L₁ L₃ h₁ h₃ c) (isoRefl x ⟨M, L₂, h₂⟩) (cylGluing x M) ↔
        c = a + b - β.maslovIndexB L₁ L₂ L₃ :=
  (isGluing_cylW_iff_outer x M hβ h₁ h₂ h₃ h₁ h₃ a b c).trans (by simp)

/-- The empty manifold with a weight, from the empty surface to itself. -/
def emptyW (n : ℤ) : WeightedXCobordism X x :=
  cylW x (emptyX X x 2) ⊥ ⊥ (extEmpty x).isLagrangian (extEmpty x).isLagrangian n

/-- The empty manifold glued to itself is the empty manifold. -/
def emptyGluing (a b c : ℤ) :
    XCobordism.Gluing (emptyW x a).toXCobordism (emptyW x b).toXCobordism
      (emptyW x c).toXCobordism (XManifold.XHomeomorph.refl (emptyX X x 2)) := by
  have : IsEmpty (emptyX X x 2).cylinderCobordism.W :=
    ⟨fun p : InstantonFloer.OrientedCylinder.Space 2 (emptyX X x 2).M =>
      isEmptyElim (α := (emptyX X x 2).M) (cylProj x (emptyX X x 2) p)⟩
  exact
    { j₀ := id
      j₁ := id
      isClosedEmbedding₀ := Topology.IsClosedEmbedding.id
      isClosedEmbedding₁ := Topology.IsClosedEmbedding.id
      contMDiff₀ := contMDiff_id
      contMDiff₁ := contMDiff_id
      isPreserving₀ := fun p => (this.false p).elim
      isPreserving₁ := fun p => (this.false p).elim
      glue := fun m => isEmptyElim (α := (emptyX X x 2).M) m
      range_inter := Set.ext fun p => (this.false p).elim
      range_union := Set.ext fun p => (this.false p).elim
      base₀ := XManifold.XHomeomorph.refl _
      base₁ := XManifold.XHomeomorph.refl _
      incl₀_comp := fun m => isEmptyElim (α := (emptyX X x 2).M) m
      incl₁_comp := fun m => isEmptyElim (α := (emptyX X x 2).M) m
      charMap₀ := fun p => (this.false p).elim
      charMap₁ := fun p => (this.false p).elim }

/-- Empty manifolds compose by adding the weights, and in no other way. -/
theorem isGluing_emptyW_iff (a b c : ℤ) :
    WeightedXCobordism.IsGluing (emptyW x a) (emptyW x b) (emptyW x c) (isoRefl x (extEmpty x))
      (emptyGluing x a b c) ↔ c = a + b := by
  have hs : Subsingleton (singularCohomologyB ℝ (emptyX X x 2).M ℝ 1) :=
    subsingleton_cohomology inferInstance
  have hμ : ∀ (β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ (emptyX X x 2).M ℝ 1)) L₁ L₂ L₃,
      β.maslovIndexB L₁ L₂ L₃ = 0 := fun β L₁ L₂ L₃ => by
    have h1 : β = 0 := LinearMap.ext fun v => LinearMap.ext fun w => by
      rw [Subsingleton.elim v 0]; simp
    rw [Subsingleton.elim L₂ L₁]
    exact LinearMap.BilinForm.maslovIndex_self_left β (fun v => by rw [h1]; rfl) L₁ L₃
  constructor
  · rintro ⟨-, -, β, -, hw⟩
    exact hw.trans ((congrArg (fun z : ℤ => a + b - z) (hμ β _ _ _)).trans (sub_zero _))
  · intro hc
    obtain ⟨β, hβ, -⟩ := (emptyW x a).isLagrangian₁
    have hsub : ∀ L L' : Submodule ℝ (singularCohomologyB ℝ (emptyX X x 2).M ℝ 1), L = L' :=
      fun L L' => SetLike.ext fun v => by simp [Subsingleton.elim v 0]
    exact ⟨hsub _ _, hsub _ _, β, hβ,
      hc.trans ((congrArg (fun z : ℤ => a + b - z) (hμ β _ _ _)).trans (sub_zero _)).symm⟩

/-- Weights add up in a composite over an empty surface. -/
theorem weight_eq_add_of_isGluing {W₀ W₁ W : WeightedXCobordism X x} {f : W₀.base₁.Iso W₁.base₀}
    {g : XCobordism.Gluing W₀.toXCobordism W₁.toXCobordism W.toXCobordism f.toXHomeomorph}
    (h : WeightedXCobordism.IsGluing W₀ W₁ W f g) (he : IsEmpty W₀.toXCobordism.xBase₁.M) :
    W.weight = W₀.weight + W₁.weight := by
  obtain ⟨-, -, β, -, hw⟩ := h
  have hs : Subsingleton (singularCohomologyB ℝ W₀.toXCobordism.xBase₁.M ℝ 1) :=
    subsingleton_cohomology he
  have h0 : ∀ a b, β a b = 0 := fun a b => by rw [Subsingleton.elim a 0, map_zero]; rfl
  rw [hw, LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem β (fun a _ b _ => h0 a b)
    (fun a _ b _ => by simp [Subsingleton.elim a 0]), sub_zero]

/-! ### Isomorphisms of weighted cobordisms -/

/-- Weights tell cobordisms apart. -/
theorem isEmpty_iso_emptyW {a b : ℤ} (h : a ≠ b) : IsEmpty ((emptyW x a).Iso (emptyW x b)) :=
  ⟨fun e => h e.weight_eq⟩

/-- Every weighted cobordism is isomorphic to itself. -/
theorem nonempty_iso_refl (W : WeightedXCobordism X x) : Nonempty (W.Iso W) :=
  ⟨⟨XCobordism.XHomeomorph.refl W.toXCobordism, (isoRefl x W.base₀).map_lagrangian,
    (isoRefl x W.base₁).map_lagrangian, rfl⟩⟩

/-- Cylinders which start from different lines are isomorphic by no map that fixes the incoming
torus. -/
theorem iso_lineCyl_ne₀ {u u' : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hu : u ≠ 0)
    (hu' : u' ≠ 0) {a b : ℤ}
    (F : (lineCyl x (windingClassOne_ne_zero ℝ) hu a).Iso
      (lineCyl x (windingClassTwo_ne_zero ℝ) hu' b)) :
    ∃ m : Manifold.FlatTorus 2, F.toXHomeomorph.base₀.toDiffeomorph m ≠ m :=
  iso_extTorus_ne x F.base₀

/-- Cylinders which end at different lines are isomorphic by no map that fixes the outgoing
torus. -/
theorem iso_lineCyl_ne₁ {u u' : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hu : u ≠ 0)
    (hu' : u' ≠ 0) {a b : ℤ}
    (F : (lineCyl x hu (windingClassOne_ne_zero ℝ) a).Iso
      (lineCyl x hu' (windingClassTwo_ne_zero ℝ) b)) :
    ∃ m : Manifold.FlatTorus 2, F.toXHomeomorph.base₁.toDiffeomorph m ≠ m :=
  iso_extTorus_ne x F.base₁

/-- The composite of two isomorphisms of weighted X-cobordisms. -/
def cobTrans {W W' W'' : WeightedXCobordism X x} (F : W.Iso W') (G : W'.Iso W'') : W.Iso W'' where
  toXHomeomorph := xCobordismTrans F.toXHomeomorph G.toXHomeomorph
  map_lagrangian₀ := (isoTrans x F.base₀ G.base₀).map_lagrangian
  map_lagrangian₁ := (isoTrans x F.base₁ G.base₁).map_lagrangian
  weight_eq := F.weight_eq.trans G.weight_eq

/-- The inverse of an isomorphism of weighted X-cobordisms. -/
def cobSymm {W W' : WeightedXCobordism X x} (F : W.Iso W') : W'.Iso W where
  toXHomeomorph := xCobordismSymm F.toXHomeomorph
  map_lagrangian₀ := (isoSymm x F.base₀).map_lagrangian
  map_lagrangian₁ := (isoSymm x F.base₁).map_lagrangian
  weight_eq := F.weight_eq.symm

/-- The product of an X-homeomorphism with an interval is an isomorphism of the cylinders between
Lagrangian subspaces that correspond under it. -/
def cylIso {M N : XManifold.{0} X x 2} (f : M.XHomeomorph N)
    {L₀ L₁ : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1)}
    {K₀ K₁ : Submodule ℝ (singularCohomologyB ℝ N.M ℝ 1)}
    (hL₀ : (toClosedSurface M).IsLagrangianB L₀) (hL₁ : (toClosedSurface M).IsLagrangianB L₁)
    (hK₀ : (toClosedSurface N).IsLagrangianB K₀) (hK₁ : (toClosedSurface N).IsLagrangianB K₁)
    (e₀ : ExtendedXSurface.Iso ⟨M, L₀, hL₀⟩ ⟨N, K₀, hK₀⟩)
    (e₁ : ExtendedXSurface.Iso ⟨M, L₁, hL₁⟩ ⟨N, K₁, hK₁⟩)
    (h₀ : e₀.toXHomeomorph = f) (h₁ : e₁.toXHomeomorph = f) (n : ℤ) :
    (cylW x M L₀ L₁ hL₀ hL₁ n).Iso (cylW x N K₀ K₁ hK₀ hK₁ n) where
  toXHomeomorph := XManifold.cylinderMap f
  map_lagrangian₀ := by
    subst h₀
    exact e₀.map_lagrangian
  map_lagrangian₁ := by
    subst h₁
    exact e₁.map_lagrangian
  weight_eq := rfl

/-- **Isomorphisms of cobordisms need not be identities.**  The quarter turn gives an isomorphism
between the cylinders over the torus which carry the first and the second winding line at both
ends. -/
def turnCyl (n : ℤ) : (lineCyl x (windingClassOne_ne_zero ℝ) (windingClassOne_ne_zero ℝ) n).Iso
    (lineCyl x (windingClassTwo_ne_zero ℝ) (windingClassTwo_ne_zero ℝ) n) :=
  cylIso x (turnIso x).toXHomeomorph _ _ _ _ (turnIso x) (turnIso x) rfl rfl n

/-- The cylinders over the torus between equal winding lines are isomorphic for the two lines. -/
theorem nonempty_iso_lineCyl (n : ℤ) :
    Nonempty ((lineCyl x (windingClassOne_ne_zero ℝ) (windingClassOne_ne_zero ℝ) n).Iso
      (lineCyl x (windingClassTwo_ne_zero ℝ) (windingClassTwo_ne_zero ℝ) n)) :=
  ⟨turnCyl x n⟩

/-- A cylinder over the torus that starts from a line of irrational slope is isomorphic to none that
starts from the first winding line. -/
theorem isEmpty_iso_lineCyl_of_irrational {s : ℝ} (hs : Irrational s)
    (h : windingClassOne ℝ + s • windingClassTwo ℝ ≠ 0)
    {u u' : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hu : u ≠ 0) (hu' : u' ≠ 0)
    (a b : ℤ) :
    IsEmpty ((lineCyl x h hu a).Iso (lineCyl x (windingClassOne_ne_zero ℝ) hu' b)) :=
  ⟨fun F => (isEmpty_iso_of_irrational x hs h).false F.base₀⟩

/-! ### Mapping cylinders -/

/-- The mapping cylinder of an X-homeomorphism with Lagrangian subspaces at its two ends and a
weight. -/
def mapCylW {M N : XManifold.{0} X x 2} (f : M.XHomeomorph N)
    {L : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1)}
    {K : Submodule ℝ (singularCohomologyB ℝ N.M ℝ 1)}
    (hL : (toClosedSurface M).IsLagrangianB L) (hK : (toClosedSurface N).IsLagrangianB K) (n : ℤ) :
    WeightedXCobordism X x where
  toXCobordism := mappingCylinder f
  lagrangian₀ := L
  isLagrangian₀ := hL
  lagrangian₁ := K
  isLagrangian₁ := hK
  weight := n

/-- Restriction along `i` and then along `s` is restriction along the composite. -/
theorem map_map_comap {A B C W : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace W] (j : C(C, W)) (i : C(A, W)) (s : C(B, A))
    (L : Submodule ℝ (singularCohomologyB ℝ C ℝ 1)) :
    (L.comap (singularCohomologyB.map ℝ ℝ 1 j)).map (singularCohomologyB.map ℝ ℝ 1 (i.comp s)) =
      ((L.comap (singularCohomologyB.map ℝ ℝ 1 j)).map (singularCohomologyB.map ℝ ℝ 1 i)).map
        (singularCohomologyB.map ℝ ℝ 1 s) := by
  rw [singularCohomologyB.map_comp, Submodule.map_comp]

/-- The mapping cylinder of `f` carries a subspace of its source to the one that corresponds to it
under `f`. -/
theorem pushLagrangian_mapCylW {M N : XManifold.{0} X x 2} (f : M.XHomeomorph N)
    {L : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1)}
    {K : Submodule ℝ (singularCohomologyB ℝ N.M ℝ 1)}
    (hL : (toClosedSurface M).IsLagrangianB L) (hK : (toClosedSurface N).IsLagrangianB K) (n : ℤ) :
    (mapCylW x f hL hK n).pushLagrangian = L.map (singularCohomologyB.map ℝ ℝ 1
      (⟨f.toDiffeomorph.symm, f.toDiffeomorph.symm.continuous⟩ : C(N.M, M.M))) :=
  (map_map_comap (⟨M.slice ⊥, M.continuous_slice ⊥⟩ :
      C(M.M, InstantonFloer.OrientedCylinder.Space 2 M.M))
    (⟨M.slice ⊤, M.continuous_slice ⊤⟩ : C(M.M, InstantonFloer.OrientedCylinder.Space 2 M.M))
    (⟨f.toDiffeomorph.symm, f.toDiffeomorph.symm.continuous⟩ : C(N.M, M.M)) L).trans
    (congrArg (Submodule.map _) (pushLagrangian_cylW x M L L hL hL n))

/-- A homeomorphism carries back the subspaces that its inverse carries forwards. -/
theorem comap_symm_eq_map {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B))
    (s : C(B, A)) (h : s.comp f = ContinuousMap.id A) (h' : f.comp s = ContinuousMap.id B)
    (K : Submodule ℝ (singularCohomologyB ℝ B ℝ 1)) :
    K.comap (singularCohomologyB.map ℝ ℝ 1 s) = K.map (singularCohomologyB.map ℝ ℝ 1 f) := by
  have e : ∀ c, singularCohomologyB.map ℝ ℝ 1 f (singularCohomologyB.map ℝ ℝ 1 s c) = c :=
      fun c => by
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, h, singularCohomologyB.map_id,
      LinearMap.id_apply]
  have e' : ∀ c, singularCohomologyB.map ℝ ℝ 1 s (singularCohomologyB.map ℝ ℝ 1 f c) = c :=
    fun c => by
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, h', singularCohomologyB.map_id,
        LinearMap.id_apply]
  ext c
  constructor
  · exact fun hc => ⟨_, hc, e c⟩
  · rintro ⟨b, hb, rfl⟩
    exact Submodule.mem_comap.2 (by rwa [e' b])

/-- The mapping cylinder of `f` carries a subspace of its target back along `f`. -/
theorem pullLagrangian_mapCylW {M N : XManifold.{0} X x 2} (f : M.XHomeomorph N)
    {L : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1)}
    {K : Submodule ℝ (singularCohomologyB ℝ N.M ℝ 1)}
    (hL : (toClosedSurface M).IsLagrangianB L) (hK : (toClosedSurface N).IsLagrangianB K) (n : ℤ) :
    (mapCylW x f hL hK n).pullLagrangian = K.map (singularCohomologyB.map ℝ ℝ 1
      (⟨f.toDiffeomorph, f.toDiffeomorph.continuous⟩ : C(M.M, N.M))) := by
  let i : C(M.M, InstantonFloer.OrientedCylinder.Space 2 M.M) :=
    ⟨M.slice ⊤, M.continuous_slice ⊤⟩
  let j : C(M.M, InstantonFloer.OrientedCylinder.Space 2 M.M) :=
    ⟨M.slice ⊥, M.continuous_slice ⊥⟩
  let s : C(N.M, M.M) := ⟨f.toDiffeomorph.symm, f.toDiffeomorph.symm.continuous⟩
  have h : (K.comap (singularCohomologyB.map ℝ ℝ 1 (i.comp s))).map
      (singularCohomologyB.map ℝ ℝ 1 j) = K.comap (singularCohomologyB.map ℝ ℝ 1 s) := by
    rw [singularCohomologyB.map_comp, Submodule.comap_comp,
      show singularCohomologyB.map ℝ ℝ 1 i = singularCohomologyB.map ℝ ℝ 1 j from
        (map_incl_eq x M).symm]
    exact map_comap_retract j (cylProj x M) (ContinuousMap.ext fun _ => rfl) _
  exact h.trans (comap_symm_eq_map ⟨f.toDiffeomorph, f.toDiffeomorph.continuous⟩ s
    (ContinuousMap.ext fun m => f.toDiffeomorph.symm_apply_apply m)
    (ContinuousMap.ext fun m => f.toDiffeomorph.apply_symm_apply m) K)

/-- **Composites of mapping cylinders.**  The mapping cylinders of `f : M → N` and `g : N → P` with
Lagrangian subspaces at their ends glue along `N` to that of the composite, the weights adding up
but for the Maslov index of the three subspaces, carried to `N`. -/
theorem isGluing_mapCylW_iff {M N P : XManifold.{0} X x 2} (f : M.XHomeomorph N)
    (g : N.XHomeomorph P) {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ N.M ℝ 1)}
    (hβ : (toClosedSurface N).IsCupPairing (p := 1) (q := 1) ℝ β)
    {L : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1)}
    {K : Submodule ℝ (singularCohomologyB ℝ N.M ℝ 1)}
    {J : Submodule ℝ (singularCohomologyB ℝ P.M ℝ 1)} (hL : (toClosedSurface M).IsLagrangianB L)
    (hK : (toClosedSurface N).IsLagrangianB K) (hJ : (toClosedSurface P).IsLagrangianB J)
    (a b c : ℤ) :
    WeightedXCobordism.IsGluing (mapCylW x f hL hK a) (mapCylW x g hK hJ b)
      (mapCylW x (f.trans g) hL hJ c)
      ⟨mappingCylinderEnd f, (isoRefl x ⟨N, K, hK⟩).map_lagrangian⟩
      (mappingCylinderGluing f g) ↔
        c = a + b - β.maslovIndexB
          (L.map (singularCohomologyB.map ℝ ℝ 1
            (⟨f.toDiffeomorph.symm, f.toDiffeomorph.symm.continuous⟩ : C(N.M, M.M)))) K
          (J.map (singularCohomologyB.map ℝ ℝ 1
            (⟨g.toDiffeomorph, g.toDiffeomorph.continuous⟩ : C(N.M, P.M)))) := by
  have hid : ∀ {M : XManifold.{0} X x 2} (L : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1)),
      L.map (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.id _)) = L := fun L => by
    rw [singularCohomologyB.map_id, Submodule.map_id]
  have key : ∀ β' : LinearMap.BilinForm ℝ (singularCohomologyB ℝ N.M ℝ 1),
      β'.maslovIndexB (mapCylW x f hL hK a).pushLagrangian K
        ((mapCylW x g hK hJ b).pullLagrangian.map
          (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.id _))) = β'.maslovIndexB
          (L.map (singularCohomologyB.map ℝ ℝ 1
            (⟨f.toDiffeomorph.symm, f.toDiffeomorph.symm.continuous⟩ : C(N.M, M.M)))) K
          (J.map (singularCohomologyB.map ℝ ℝ 1
            (⟨g.toDiffeomorph, g.toDiffeomorph.continuous⟩ : C(N.M, P.M)))) :=
    fun β' => by
      rw [pushLagrangian_mapCylW, pullLagrangian_mapCylW]
      erw [hid]
  constructor
  · rintro ⟨-, -, β', hβ', hw⟩
    obtain rfl : β' = β := hβ'.eq hβ
    exact hw.trans (congrArg (fun z : ℤ => a + b - z) (key β'))
  · intro hc
    exact ⟨hid (M := M) _, hid (M := P) _, β, hβ,
      hc.trans (congrArg (fun z : ℤ => a + b - z) (key β).symm)⟩

/-- The mapping cylinder of an isomorphism of extended X-surfaces, of weight zero. -/
def mapCyl {M N : ExtendedXSurface X x} (f : M.Iso N) : WeightedXCobordism X x :=
  mapCylW x f.toXHomeomorph M.isLagrangian N.isLagrangian 0

/-- The outgoing base of the mapping cylinder of an isomorphism onto `N` is `N`. -/
def mapCylEnd {M N : ExtendedXSurface X x} (f : M.Iso N) : (mapCyl x f).base₁.Iso N where
  toXHomeomorph := mappingCylinderEnd f.toXHomeomorph
  map_lagrangian := (isoRefl x N).map_lagrangian

/-- The mapping cylinder of the identity is the cylinder of weight zero. -/
theorem mapCyl_isoRefl (M : ExtendedXSurface X x) : mapCyl x (isoRefl x M) =
    cylW x M.toXManifold M.lagrangian M.lagrangian M.isLagrangian M.isLagrangian 0 :=
  rfl

/-- **Mapping cylinders are functorial.**  The mapping cylinders of two isomorphisms of extended
X-surfaces glue to the mapping cylinder of the composite, with no correction of the weights. -/
theorem isGluing_mapCyl {M N P : ExtendedXSurface X x} (f : M.Iso N) (g : N.Iso P) :
    WeightedXCobordism.IsGluing (mapCyl x f) (mapCyl x g) (mapCyl x (isoTrans x f g))
      (mapCylEnd x f) (mappingCylinderGluing f.toXHomeomorph g.toXHomeomorph) := by
  obtain ⟨β, hβ, -⟩ := id N.isLagrangian
  refine (isGluing_mapCylW_iff x f.toXHomeomorph g.toXHomeomorph hβ M.isLagrangian N.isLagrangian
    P.isLagrangian 0 0 0).2 ?_
  rw [show M.lagrangian.map (singularCohomologyB.map ℝ ℝ 1
      (⟨f.toXHomeomorph.toDiffeomorph.symm, f.toXHomeomorph.toDiffeomorph.symm.continuous⟩ :
        C(N.toXManifold.M, M.toXManifold.M))) = N.lagrangian from (isoSymm x f).map_lagrangian]
  erw [LinearMap.BilinForm.maslovIndex_self_left β hβ.isAlt]
  rfl

/-! ### Theories -/

variable (k : Type w) [CommRing k]

/-- The scalar HQFT with extension data forgotten. -/
def scalarTheory (c : kˣ) : ExtendedHQFT X x k :=
  ExtendedHQFT.ofHQFT (BasicSanity.scalarHQFT X x 2 k c)

/-- The vacuum HQFT with extension data forgotten. -/
def vacuumTheory : ExtendedHQFT X x k :=
  ExtendedHQFT.ofHQFT (vacuumHQFT X x 2 k)

/-- The theory that vanishes on non-empty surfaces and sees the weight of an empty manifold: it
acts by `c` to the weight. -/
def weightTheory (c : kˣ) : ExtendedHQFT X x k :=
  { vacuumTheory x k with
    τ := fun W => ((c ^ W.weight : kˣ) : k) • (vacuumTheory x k).τ W
    τ_natural := fun {W W'} F => by
      rw [LinearMap.smul_comp, LinearMap.comp_smul, (vacuumTheory x k).τ_natural F, F.weight_eq]
    τ_disjointUnion := fun {W₁ W₂ W} D D₀ D₁ h₀ h₁ hw => by
      rw [LinearMap.comp_smul, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
        LinearMap.smul_comp, LinearMap.smul_comp, smul_smul, hw, zpow_add, Units.val_mul,
        (vacuumTheory x k).τ_disjointUnion D D₀ D₁ h₀ h₁ hw]
    τ_gluing := fun {W₀ W₁ W} f g e₀ e₁ h₀ h₁ hg => by
      have h := (vacuumTheory x k).τ_gluing f g e₀ e₁ h₀ h₁ hg
      simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, ← h]
      by_cases hW : IsEmpty W.toXCobordism.W
      · rw [weight_eq_add_of_isGluing x hg
          ⟨fun m => hW.false (g.j₀ (W₀.toXCobordism.incl₁ m))⟩, zpow_add, Units.val_mul]
      · rw [show (vacuumTheory x k).τ W = 0 from vacuumTau_of_not_isEmpty k _ hW,
          LinearMap.zero_comp, smul_zero, smul_zero]
    τ_cylinder := fun {M W} C e₀ e₁ h₀ h₁ hw => by
      rw [hw, zpow_zero, Units.val_one, one_smul]
      exact (vacuumTheory x k).τ_cylinder C e₀ e₁ h₀ h₁ hw
    τ_homotopy := fun W g h₀ h₁ hg e₀ e₁ he₀ he₁ => by
      rw [LinearMap.smul_comp, LinearMap.comp_smul,
        (vacuumTheory x k).τ_homotopy W g h₀ h₁ hg e₀ e₁ he₀ he₁] }

variable {k}

/-- In a theory that forgets the extension data weights and lines do not matter. -/
theorem ofHQFT_τ_weight (H : HQFT.{0} X x 2 k) (W : WeightedXCobordism X x) (n : ℤ) :
    (ExtendedHQFT.ofHQFT H).τ { W with weight := n } = (ExtendedHQFT.ofHQFT H).τ W :=
  rfl

/-- The scalar theory has the value one on every closed manifold, of any weight. -/
theorem value_scalarTheory (c : kˣ) (W : WeightedXCobordism X x)
    (h₀ : IsEmpty W.toXCobordism.xBase₀.M) (h₁ : IsEmpty W.toXCobordism.xBase₁.M) :
    (scalarTheory x k c).value W h₀ h₁ = 1 := by
  show c • (c⁻¹ • (1 : k)) = 1
  rw [smul_smul, mul_inv_cancel, one_smul]

/-- In every theory the identity acts as the identity. -/
theorem act_isoRefl (E : ExtendedHQFT X x k) (M : ExtendedXSurface X x) :
    E.act (isoRefl x M) = LinearEquiv.refl k _ := by
  refine LinearEquiv.ext fun v => ?_
  have h := LinearEquiv.congr_fun (E.act_comp (isoRefl x M) (isoRefl x M) (isoRefl x M)
    fun _ => rfl) v
  exact (E.act (isoRefl x M)).injective (by simpa using h.symm)

/-- An isomorphism isotopic to the identity acts as the identity. -/
theorem act_eq_self_of_isotopic (E : ExtendedHQFT X x k) {M : ExtendedXSurface X x} (f : M.Iso M)
    (hf : f.toXHomeomorph.Isotopic (XManifold.XHomeomorph.refl M.toXManifold)) (v : E.space M) :
    E.act f v = v := by
  rw [E.act_isotopic f (isoRefl x M) hf, act_isoRefl]
  rfl

/-- In every theory an isomorphism of extended X-surfaces acts as its mapping cylinder does. -/
theorem act_mapCylEnd_τ_mapCyl (E : ExtendedHQFT X x k) {M N : ExtendedXSurface X x} (f : M.Iso N)
    (v : E.space M) : E.act (mapCylEnd x f) (E.τ (mapCyl x f) v) = E.act f v := by
  let e : M.Iso (mapCyl x f).base₁ := isoTrans x f (isoSymm x (mapCylEnd x f))
  have h := LinearMap.congr_fun (E.τ_cylinder (W := mapCyl x f)
    (mappingCylinderData f.toXHomeomorph) (isoRefl x M) e rfl rfl rfl) v
  have hv : E.act (isoRefl x M) v = v := LinearEquiv.congr_fun (act_isoRefl x E M) v
  have hc := LinearEquiv.congr_fun (E.act_comp e (mapCylEnd x f) f fun _ => rfl) v
  exact (congrArg (E.act (mapCylEnd x f)) ((congrArg _ hv).symm.trans h)).trans hc.symm

/-- In every theory a cylinder of weight zero between equal subspaces acts as the identity. -/
theorem τ_cylW (E : ExtendedHQFT X x k) (M : ExtendedXSurface X x)
    (v : E.space
      (cylW x M.toXManifold M.lagrangian M.lagrangian M.isLagrangian M.isLagrangian 0).base₀) :
    E.τ (cylW x M.toXManifold M.lagrangian M.lagrangian M.isLagrangian M.isLagrangian 0) v = v := by
  have h := LinearMap.congr_fun (E.τ_cylinder
    (W := cylW x M.toXManifold M.lagrangian M.lagrangian M.isLagrangian M.isLagrangian 0)
    M.toXManifold.cylinderData (isoRefl x M) (isoRefl x M) rfl rfl rfl) v
  have hv : E.act (isoRefl x M) v = v := LinearEquiv.congr_fun (act_isoRefl x E M) v
  exact (congrArg _ hv).symm.trans (h.trans hv)

/-- In every theory the empty manifold of weight zero has the value one. -/
theorem value_emptyW (E : ExtendedHQFT X x k) :
    E.value (emptyW x 0) (inferInstanceAs (IsEmpty (emptyX X x 2).M))
      (inferInstanceAs (IsEmpty (emptyX X x 2).M)) = 1 := by
  refine (congrArg (E.unitIso _ _) (τ_cylW x E (extEmpty x) _)).trans ?_
  exact LinearEquiv.apply_symm_apply _ _

/-- In every theory a cylinder of weight zero between equal subspaces acts bijectively. -/
theorem bijective_τ_cylW (E : ExtendedHQFT X x k) (M : ExtendedXSurface X x) :
    Function.Bijective
      (E.τ (cylW x M.toXManifold M.lagrangian M.lagrangian M.isLagrangian M.isLagrangian 0)) := by
  rw [show ⇑(E.τ (cylW x M.toXManifold M.lagrangian M.lagrangian M.isLagrangian M.isLagrangian 0))
    = id from funext (τ_cylW x E M)]
  exact Function.bijective_id

/-- An isomorphism of theories preserves the values on closed manifolds. -/
theorem value_eq_of_isIsomorphic {E E' : ExtendedHQFT X x k} (h : E.IsIsomorphic E')
    (W : WeightedXCobordism X x) (h₀ : IsEmpty W.toXCobordism.xBase₀.M)
    (h₁ : IsEmpty W.toXCobordism.xBase₁.M) : E.value W h₀ h₁ = E'.value W h₀ h₁ := by
  obtain ⟨ρ, -, hτ, -, hu⟩ := h
  have hu₀ : ∀ v, E'.unitIso W.base₀ h₀ (ρ W.base₀ v) = E.unitIso W.base₀ h₀ v := fun v =>
    LinearMap.congr_fun (hu W.base₀ h₀) v
  have hρ : ρ W.base₀ ((E.unitIso W.base₀ h₀).symm 1) = (E'.unitIso W.base₀ h₀).symm 1 := by
    apply (E'.unitIso W.base₀ h₀).injective
    rw [hu₀, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have h1 := LinearMap.congr_fun (hτ W) ((E.unitIso W.base₀ h₀).symm 1)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at h1
  rw [hρ] at h1
  unfold ExtendedHQFT.value
  rw [← h1]
  exact (LinearMap.congr_fun (hu W.base₁ h₁) _).symm

/-- Every theory is isomorphic to itself. -/
theorem isIsomorphic_refl (E : ExtendedHQFT X x k) : E.IsIsomorphic E := by
  refine ⟨fun M => LinearEquiv.refl k _, fun f => ?_, fun W => ?_, fun D => ?_, fun M h => ?_⟩ <;>
    simp

/-- The outgoing base of the mapping cylinder of an isomorphism onto `N` is `N` itself. -/
theorem base₁_mapCyl {M N : ExtendedXSurface X x} (f : M.Iso N) : (mapCyl x f).base₁ = N := by
  have key : ∀ (c : C(N.toXManifold.M, X)) (hc : ∀ p ∈ N.toXManifold.basepoints, c p = x)
      (h : (toClosedSurface (XManifold.mk N.toXManifold.toPointedClosedManifold c hc)).IsLagrangianB
        N.lagrangian), c = N.toXManifold.charMap →
      ExtendedXSurface.mk (XManifold.mk N.toXManifold.toPointedClosedManifold c hc) N.lagrangian h =
        N := by
    rintro c hc h rfl
    rfl
  exact key _ _ _ (ContinuousMap.ext fun m => f.toXHomeomorph.symm.charMap_comp m)

/-- Any family of isomorphisms of the spaces commutes with the action of an identity. -/
theorem natural_of_eq {E E' : ExtendedHQFT X x k} (ρ : ∀ M, E.space M ≃ₗ[k] E'.space M)
    {P N : ExtendedXSurface X x} (h : P = N) (e : P.Iso N)
    (he : ∀ m, HEq (e.toXHomeomorph.toDiffeomorph m) m) (v : E.space P) :
    ρ N (E.act e v) = E'.act e (ρ P v) := by
  subst h
  have hid : ∀ (E : ExtendedHQFT X x k) (v : E.space P), E.act e v = v := fun E v =>
    (E.act e).injective (LinearEquiv.congr_fun (E.act_comp e e e fun m =>
      (congrArg _ (eq_of_heq (he m))).symm) v).symm
  rw [hid, hid]

/-- **Naturality for isomorphisms is that for cobordisms.**  An isomorphism of extended X-surfaces
acts as its mapping cylinder does, so isomorphisms of the spaces that are natural for the operators
of weighted cobordisms are natural for it. -/
theorem natural_of_forall_τ {E E' : ExtendedHQFT X x k} (ρ : ∀ M, E.space M ≃ₗ[k] E'.space M)
    (h : ∀ W, (ρ W.base₁).toLinearMap ∘ₗ E.τ W = E'.τ W ∘ₗ (ρ W.base₀).toLinearMap)
    {M N : ExtendedXSurface X x} (f : M.Iso N) :
    (ρ N).toLinearMap ∘ₗ (E.act f).toLinearMap = (E'.act f).toLinearMap ∘ₗ (ρ M).toLinearMap := by
  refine LinearMap.ext fun v => ?_
  change ρ N (E.act f v) = E'.act f (ρ M v)
  rw [← act_mapCylEnd_τ_mapCyl x E f v, ← act_mapCylEnd_τ_mapCyl x E' f (ρ M v),
    natural_of_eq x ρ (base₁_mapCyl x f) (mapCylEnd x f) fun _ => HEq.rfl]
  exact congrArg _ (LinearMap.congr_fun (h (mapCyl x f)) v)

/-- Scalar theories of different scalars are isomorphic. -/
theorem isIsomorphic_scalarTheory (a b : kˣ) :
    (scalarTheory x k a).IsIsomorphic (scalarTheory x k b) := by
  refine ⟨fun _ => (LinearEquiv.smulOfUnit (a * b⁻¹) : k ≃ₗ[k] k), fun _ => ?_, fun _ => ?_,
    fun _ => ?_, fun _ _ => ?_⟩
  · rfl
  · rfl
  · exact (BasicSanity.scalarHom k a b).app_tensor
      (M := emptyX X x 2) (N := emptyX X x 2) (L := emptyX X x 2)
      (BasicSanity.disjointUnionEmpty (emptyX X x 2))
  · exact (BasicSanity.scalarHom k a b).app_unit (emptyX X x 2) inferInstance

/-- The vacuum theory is not isomorphic to the scalar theory: its space of the torus is zero. -/
theorem not_isIsomorphic_vacuumTheory [Nontrivial k] :
    ¬ (scalarTheory x k 1).IsIsomorphic (vacuumTheory x k) := by
  rintro ⟨ρ, -⟩
  let M : ExtendedXSurface X x := extTorus x _ (windingClassOne_ne_zero ℝ)
  have : Nonempty (torusX x).M := ⟨(0 : Manifold.FlatTorus 2)⟩
  have : Subsingleton ((vacuumTheory x k).space M) :=
    subsingleton_space_vacuumHQFT X x 2 k (torusX x)
  exact one_ne_zero (α := k) ((ρ M).injective (Subsingleton.elim (ρ M (1 : k)) (ρ M (0 : k))))

/-- The identification of an empty surface with the ground ring is natural. -/
theorem unitIso_act (E : ExtendedHQFT X x k) {M N : ExtendedXSurface X x}
    (hM : IsEmpty M.toXManifold.M) (hN : IsEmpty N.toXManifold.M) (e : M.Iso N)
    (v : E.space M) : E.unitIso N hN (E.act e v) = E.unitIso M hM v := by
  have union : ∀ P : ExtendedXSurface X x, IsEmpty P.toXManifold.M →
      ∃ D : (extEmpty x).DisjointUnion P (extEmpty x), D.toDisjointUnion.i = id := fun P hP => by
    have hs : Subsingleton (singularCohomologyB ℝ (emptyX X x 2).M ℝ 1) :=
      subsingleton_cohomology inferInstance
    have : IsEmpty (emptyX X x 2).M := inferInstance
    refine ⟨⟨{
        i := id
        j := fun p => hP.elim p
        isLocalDiffeomorph_i := fun p => this.elim p
        isLocalDiffeomorph_j := fun p => hP.elim p
        injective_i := Function.injective_id
        injective_j := fun p => hP.elim p
        isPreserving_i := fun p => this.elim p
        isPreserving_j := fun p => hP.elim p
        isCompl_range := by
          rw [range_id, range_eq_empty]
          exact isCompl_top_bot
        basepoints := Set.ext fun p => this.elim p
        charMap_i := fun _ => rfl
        charMap_j := fun p => hP.elim p }, ?_⟩, rfl⟩
    exact SetLike.ext fun c => by
      have : c = 0 := hs.elim c 0
      simp [this]
  obtain ⟨D, hD⟩ := union M hM
  obtain ⟨D', hD'⟩ := union N hN
  have hA : IsEmpty (extEmpty x).toXManifold.M := inferInstanceAs (IsEmpty (emptyX X x 2).M)
  have hn := E.tensorIso_natural D D' (isoRefl x (extEmpty x)) e (isoRefl x (extEmpty x))
    (fun m => hA.elim m)
    (fun m => hM.elim m)
  have hr := LinearMap.congr_fun
    (E.tensorIso_unit_right D hM (isoRefl x (extEmpty x)) fun m => hA.elim m)
  have hr' := LinearMap.congr_fun
    (E.tensorIso_unit_right D' hN (isoRefl x (extEmpty x)) fun m => hA.elim m)
  let z := (E.unitIso (extEmpty x) hA).symm 1
  have h1 := LinearMap.congr_fun hn ((E.tensorIso D).symm (z ⊗ₜ[k] v))
  simp only [act_isoRefl, LinearEquiv.refl_toLinearMap, LinearMap.comp_apply,
    LinearMap.id_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    TensorProduct.map_tmul] at h1
  have e1 := hr ((E.tensorIso D).symm (z ⊗ₜ[k] v))
  have e2 := hr' ((E.tensorIso D).symm (z ⊗ₜ[k] v))
  simp only [act_isoRefl, LinearEquiv.refl_symm, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.refl_apply, LinearEquiv.apply_symm_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, TensorProduct.rid_tmul, h1] at e1 e2
  have e3 := congrArg (E.unitIso (extEmpty x) hA) (e2.trans e1.symm)
  simpa [z] using e3

/-- The value does not change under isomorphisms of weighted cobordisms. -/
theorem value_eq_of_iso (E : ExtendedHQFT X x k) {W W' : WeightedXCobordism X x} (F : W.Iso W')
    (h₀ : IsEmpty W.toXCobordism.xBase₀.M) (h₁ : IsEmpty W.toXCobordism.xBase₁.M)
    (h₀' : IsEmpty W'.toXCobordism.xBase₀.M) (h₁' : IsEmpty W'.toXCobordism.xBase₁.M) :
    E.value W' h₀' h₁' = E.value W h₀ h₁ := by
  have e : (E.unitIso W'.base₀ h₀').symm 1 = E.act F.base₀ ((E.unitIso W.base₀ h₀).symm 1) := by
    apply (E.unitIso W'.base₀ h₀').injective
    rw [LinearEquiv.apply_symm_apply, unitIso_act x E h₀ h₀', LinearEquiv.apply_symm_apply]
  have h := LinearMap.congr_fun (E.τ_natural F) ((E.unitIso W.base₀ h₀).symm 1)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  unfold ExtendedHQFT.value
  rw [e, h, unitIso_act x E h₁ h₁']

/-- In every theory stacked cylinders between three subspaces act as one cylinder whose weight
is the corrected sum. -/
theorem τ_cylW_composite {k : Type w} [CommRing k] (E : ExtendedHQFT X x k)
    (M : XManifold.{0} X x 2)
    (L₁ L₂ L₃ : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1))
    (h₁ : (toClosedSurface M).IsLagrangianB L₁) (h₂ : (toClosedSurface M).IsLagrangianB L₂)
    (h₃ : (toClosedSurface M).IsLagrangianB L₃) (a b c : ℤ)
    (h : WeightedXCobordism.IsGluing (cylW x M L₁ L₂ h₁ h₂ a) (cylW x M L₂ L₃ h₂ h₃ b)
      (cylW x M L₁ L₃ h₁ h₃ c) (isoRefl x ⟨M, L₂, h₂⟩) (cylGluing x M)) :
    E.τ (cylW x M L₁ L₃ h₁ h₃ c) ∘ₗ (E.act (isoRefl x ⟨M, L₁, h₁⟩)).toLinearMap =
      (E.act (isoRefl x ⟨M, L₃, h₃⟩)).toLinearMap ∘ₗ E.τ (cylW x M L₂ L₃ h₂ h₃ b) ∘ₗ
        (E.act (isoRefl x ⟨M, L₂, h₂⟩)).toLinearMap ∘ₗ E.τ (cylW x M L₁ L₂ h₁ h₂ a) :=
  E.τ_gluing (W₀ := cylW x M L₁ L₂ h₁ h₂ a) (W₁ := cylW x M L₂ L₃ h₂ h₃ b)
    (W := cylW x M L₁ L₃ h₁ h₃ c) (isoRefl x ⟨M, L₂, h₂⟩) (cylGluing x M)
    (isoRefl x ⟨M, L₁, h₁⟩) (isoRefl x ⟨M, L₃, h₃⟩) rfl rfl h

/-- The value of a theory on the empty manifold of weight `n`. -/
def anomaly (E : ExtendedHQFT X x k) (n : ℤ) : k :=
  E.value (emptyW x n) (inferInstanceAs (IsEmpty (emptyX X x 2).M))
    (inferInstanceAs (IsEmpty (emptyX X x 2).M))

/-- An X-cobordism is its disjoint union with the empty one. -/
def disjointUnionEmptyW (W : XCobordism.{0} X x 2) :
    W.DisjointUnion (emptyX X x 2).cylinderCobordism W := by
  have : IsEmpty (emptyX X x 2).cylinderCobordism.W :=
    ⟨fun p : InstantonFloer.OrientedCylinder.Space 2 (emptyX X x 2).M =>
      isEmptyElim (α := (emptyX X x 2).M) (cylProj x (emptyX X x 2) p)⟩
  exact
    { i := id
      j := isEmptyElim
      isLocalDiffeomorph_i := (Diffeomorph.refl (𝓡∂ 3) W.W ∞).isLocalDiffeomorph
      isLocalDiffeomorph_j := isEmptyElim
      injective_i := Function.injective_id
      injective_j := isEmptyElim
      isPreserving_i := W.orientation.isPreserving_id
      isPreserving_j := isEmptyElim
      isCompl_range := by
        rw [range_id, range_eq_empty]
        exact isCompl_top_bot
      charMap_i := fun _ => rfl
      charMap_j := isEmptyElim
      base₀ := BasicSanity.disjointUnionEmpty W.xBase₀
      base₁ := BasicSanity.disjointUnionEmpty W.xBase₁
      incl₀_i := fun _ => rfl
      incl₀_j := fun m => isEmptyElim (α := (emptyX X x 2).M) m
      incl₁_i := fun _ => rfl
      incl₁_j := fun m => isEmptyElim (α := (emptyX X x 2).M) m }

/-- In every theory the space of a surface is its own tensor product with the ground ring, the
space of the empty surface. -/
theorem tensorIso_disjointUnionExtEmpty (E : ExtendedHQFT X x k) (M : ExtendedXSurface X x)
    (h : IsEmpty (extEmpty x).toXManifold.M) (v : E.space M) :
    E.tensorIso (disjointUnionExtEmpty x M) v = v ⊗ₜ (E.unitIso (extEmpty x) h).symm 1 := by
  have hu : ∀ v : E.space M, TensorProduct.rid k (E.space M) (TensorProduct.map LinearMap.id
      (E.unitIso (extEmpty x) h).toLinearMap (E.tensorIso (disjointUnionExtEmpty x M) v)) = v := by
    intro v
    have h := LinearMap.congr_fun (E.tensorIso_unit_right (disjointUnionExtEmpty x M) h
      (isoRefl x M) fun _ => rfl) v
    rw [act_isoRefl] at h
    exact h
  rw [← (E.tensorIso (disjointUnionExtEmpty x M)).apply_symm_apply
    (v ⊗ₜ (E.unitIso (extEmpty x) h).symm 1)]
  congr 1
  refine Eq.trans ?_ (hu _)
  rw [LinearEquiv.apply_symm_apply, TensorProduct.map_tmul]
  simp

/-- The pieces of a disjoint union in the other order. -/
def unionSymm {M N L : ExtendedXSurface X x} (D : M.DisjointUnion N L) : N.DisjointUnion M L where
  toDisjointUnion := D.toDisjointUnion.symm
  lagrangian_eq := D.lagrangian_eq.trans (inf_comm _ _)

/-- The empty surface contributes the ground ring on the left as well. -/
theorem tensorIso_unionSymm_extEmpty (E : ExtendedHQFT X x k) (M : ExtendedXSurface X x)
    (h : IsEmpty (extEmpty x).toXManifold.M) (v : E.space M) :
    E.tensorIso (unionSymm x (disjointUnionExtEmpty x M)) v =
      (E.unitIso (extEmpty x) h).symm 1 ⊗ₜ v := by
  have hu := LinearMap.congr_fun (E.tensorIso_unit_left (unionSymm x (disjointUnionExtEmpty x M)) h
    (isoRefl x M) fun _ => rfl) v
  rw [act_isoRefl] at hu
  have he := (LinearEquiv.rTensor (E.space M) (E.unitIso (extEmpty x) h)).injective
  refine he ((TensorProduct.lid k (E.space M)).injective (Eq.trans hu ?_))
  simp

/-- **The exchange of two pieces.**  An isomorphism from a disjoint union of `M` and `N` to one of
`N` and `M` that keeps the pieces acts on the tensor products as the exchange of the factors. -/
theorem tensorIso_act_exchange (E : ExtendedHQFT X x k) {M N L L' : ExtendedXSurface X x}
    (D : M.DisjointUnion N L) (D' : N.DisjointUnion M L') (f : L.Iso L')
    (hi : ∀ m, f.toXHomeomorph.toDiffeomorph (D.toDisjointUnion.i m) = D'.toDisjointUnion.j m)
    (hj : ∀ m, f.toXHomeomorph.toDiffeomorph (D.toDisjointUnion.j m) = D'.toDisjointUnion.i m)
    (v : E.space L) :
    E.tensorIso D' (E.act f v) =
      TensorProduct.comm k (E.space M) (E.space N) (E.tensorIso D v) := by
  have h := LinearMap.congr_fun (E.tensorIso_natural D (unionSymm x D') (isoRefl x M)
    (isoRefl x N) f hi hj) v
  rw [act_isoRefl, act_isoRefl, LinearEquiv.refl_toLinearMap, LinearEquiv.refl_toLinearMap,
    TensorProduct.map_id, LinearMap.id_comp] at h
  exact (LinearMap.congr_fun (E.tensorIso_swap (unionSymm x D') D' (fun _ => rfl) fun _ => rfl)
    (E.act f v)).trans (congrArg _ h)

/-- **Three copies.**  An isomorphism that moves the first of three copies of a surface to the
second, the second to the third and the third to the first moves the factors in the same way. -/
theorem tensorIso_act_rotation (E : ExtendedHQFT X x k) {M P L : ExtendedXSurface X x}
    (D : M.DisjointUnion M P) (D' : P.DisjointUnion M L) (D'' : M.DisjointUnion P L)
    (h₁ : ∀ m, D'.toDisjointUnion.i (D.toDisjointUnion.i m) = D''.toDisjointUnion.i m)
    (h₂ : ∀ m, D'.toDisjointUnion.i (D.toDisjointUnion.j m) =
      D''.toDisjointUnion.j (D.toDisjointUnion.i m))
    (h₃ : ∀ m, D'.toDisjointUnion.j m = D''.toDisjointUnion.j (D.toDisjointUnion.j m))
    (f : L.Iso L)
    (hi : ∀ p, f.toXHomeomorph.toDiffeomorph (D'.toDisjointUnion.i p) = D''.toDisjointUnion.j p)
    (hj : ∀ m, f.toXHomeomorph.toDiffeomorph (D'.toDisjointUnion.j m) = D''.toDisjointUnion.i m)
    (u v w : E.space M) :
    E.act f ((E.tensorIso D').symm ((E.tensorIso D).symm (u ⊗ₜ v) ⊗ₜ w)) =
      (E.tensorIso D').symm ((E.tensorIso D).symm (w ⊗ₜ u) ⊗ₜ v) := by
  have hassoc : ∀ a b c : E.space M,
      (E.tensorIso D').symm ((E.tensorIso D).symm (a ⊗ₜ b) ⊗ₜ c) =
        (E.tensorIso D'').symm (a ⊗ₜ (E.tensorIso D).symm (b ⊗ₜ c)) := fun a b c => by
    have h := LinearMap.congr_fun (E.tensorIso_assoc D D' D D'' h₁ h₂ h₃)
      ((E.tensorIso D').symm ((E.tensorIso D).symm (a ⊗ₜ b) ⊗ₜ c))
    have he := (LinearEquiv.lTensor (E.space M) (E.tensorIso D)).injective
    rw [LinearEquiv.eq_symm_apply]
    refine he (Eq.trans h.symm ?_)
    simp
  rw [hassoc w u v, LinearEquiv.eq_symm_apply, tensorIso_act_exchange x E D' D'' f hi hj,
    LinearEquiv.apply_symm_apply, TensorProduct.comm_tmul]

/-- **Weights act by scalars.**  In every theory adding `n` to the weight of a cobordism multiplies
its operator by the value of the empty manifold of weight `n`. -/
theorem τ_add_weight (E : ExtendedHQFT X x k) (W : WeightedXCobordism X x) (n : ℤ) :
    E.τ { W with weight := W.weight + n } = anomaly x E n • E.τ W := by
  have hA : IsEmpty (extEmpty x).toXManifold.M := inferInstanceAs (IsEmpty (emptyX X x 2).M)
  have h := E.τ_disjointUnion (W₁ := W) (W₂ := emptyW x n)
    (W := { W with weight := W.weight + n }) (disjointUnionEmptyW x W.toXCobordism)
    (disjointUnionExtEmpty x W.base₀) (disjointUnionExtEmpty x W.base₁) rfl rfl rfl
  refine LinearMap.ext fun v : E.space W.base₀ => ?_
  let w : E.space W.base₁ := E.τ { W with weight := W.weight + n } v
  have h₁ : (w : E.space W.base₁) ⊗ₜ[k] (E.unitIso (extEmpty x) hA).symm 1 =
      E.τ W v ⊗ₜ[k] (E.τ (emptyW x n) ((E.unitIso (extEmpty x) hA).symm 1) :
        E.space (extEmpty x)) :=
    (tensorIso_disjointUnionExtEmpty x E W.base₁ hA w).symm.trans
      ((LinearMap.congr_fun h v).trans (congrArg (TensorProduct.map (E.τ W) (E.τ (emptyW x n)))
        (tensorIso_disjointUnionExtEmpty x E W.base₀ hA v)))
  have h₂ := congrArg (fun t => TensorProduct.rid k (E.space W.base₁)
    (TensorProduct.map LinearMap.id (E.unitIso (extEmpty x) hA).toLinearMap t)) h₁
  simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    TensorProduct.rid_tmul, one_smul, LinearMap.id_apply] at h₂
  exact h₂

/-- The anomaly of weight zero is one. -/
theorem anomaly_zero (E : ExtendedHQFT X x k) : anomaly x E 0 = 1 :=
  value_emptyW x E

/-- Adding `n` to the weight of a closed manifold multiplies the value by that of the empty
manifold of weight `n`. -/
theorem value_add_weight (E : ExtendedHQFT X x k) (W : WeightedXCobordism X x)
    (h₀ : IsEmpty W.toXCobordism.xBase₀.M) (h₁ : IsEmpty W.toXCobordism.xBase₁.M) (n : ℤ) :
    E.value { W with weight := W.weight + n } h₀ h₁ = anomaly x E n * E.value W h₀ h₁ :=
  (congrArg (fun f : E.space W.base₀ →ₗ[k] E.space W.base₁ =>
    E.unitIso W.base₁ h₁ (f ((E.unitIso W.base₀ h₀).symm 1))) (τ_add_weight x E W n)).trans
    (map_smul (E.unitIso W.base₁ h₁) _ _)

/-- The anomaly turns sums of weights into products. -/
theorem anomaly_add (E : ExtendedHQFT X x k) (a b : ℤ) :
    anomaly x E (a + b) = anomaly x E a * anomaly x E b :=
  (value_add_weight x E (emptyW x a) _ _ b).trans (mul_comm _ _)

/-- The operator of the cylinder of weight zero between two Lagrangian subspaces of one surface. -/
def cylOp (E : ExtendedHQFT X x k) (M : XManifold.{0} X x 2)
    {L L' : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1)}
    (h : (toClosedSurface M).IsLagrangianB L) (h' : (toClosedSurface M).IsLagrangianB L') :
    E.space ⟨M, L, h⟩ →ₗ[k] E.space ⟨M, L', h'⟩ :=
  E.τ (cylW x M L L' h h' 0)

/-- **Cylinders between Lagrangian subspaces compose up to the anomaly of their Maslov index.** -/
theorem cylOp_cylOp (E : ExtendedHQFT X x k) (M : XManifold.{0} X x 2)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.M ℝ 1)}
    (hβ : (toClosedSurface M).IsCupPairing (p := 1) (q := 1) ℝ β)
    {L₁ L₂ L₃ : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1)}
    (h₁ : (toClosedSurface M).IsLagrangianB L₁) (h₂ : (toClosedSurface M).IsLagrangianB L₂)
    (h₃ : (toClosedSurface M).IsLagrangianB L₃) (v : E.space ⟨M, L₁, h₁⟩) :
    cylOp x E M h₂ h₃ (cylOp x E M h₁ h₂ v) =
      anomaly x E (-β.maslovIndexB L₁ L₂ L₃) • cylOp x E M h₁ h₃ v := by
  have hg := (isGluing_cylW_iff x M hβ h₁ h₂ h₃ 0 0 (0 + -β.maslovIndexB L₁ L₂ L₃)).2 (by ring)
  have h := LinearMap.congr_fun (τ_cylW_composite x E M L₁ L₂ L₃ h₁ h₂ h₃ 0 0 _ hg) v
  have hw := LinearMap.congr_fun (τ_add_weight x E (cylW x M L₁ L₃ h₁ h₃ 0)
    (-β.maslovIndexB L₁ L₂ L₃)) v
  have hr : ∀ (N : ExtendedXSurface X x) (u : E.space N), E.act (isoRefl x N) u = u := fun N u =>
    LinearEquiv.congr_fun (act_isoRefl x E N) u
  refine Eq.trans ?_ hw
  refine Eq.trans ?_ (h.symm.trans (congrArg (E.τ _) (hr ⟨M, L₁, h₁⟩ v)))
  refine Eq.symm ((hr ⟨M, L₃, h₃⟩ _).trans ?_)
  exact congrArg (E.τ (cylW x M L₂ L₃ h₂ h₃ 0)) (hr ⟨M, L₂, h₂⟩ _)

/-- The cylinders between two Lagrangian subspaces of one surface act inversely to each other. -/
theorem cylOp_cylOp_self (E : ExtendedHQFT X x k) (M : XManifold.{0} X x 2)
    {L L' : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1)}
    (h : (toClosedSurface M).IsLagrangianB L) (h' : (toClosedSurface M).IsLagrangianB L')
    (v : E.space ⟨M, L, h⟩) : cylOp x E M h' h (cylOp x E M h h' v) = v := by
  obtain ⟨β, hβ, -⟩ := id h
  have h0 : anomaly x E (-β.maslovIndexB L L' L) = 1 :=
    (congrArg (fun z : ℤ => anomaly x E (-z))
      (LinearMap.BilinForm.maslovIndex_self_outer β hβ.isAlt L L')).trans (anomaly_zero x E)
  refine (cylOp_cylOp x E M hβ h h' h v).trans ?_
  exact (congrArg (· • cylOp x E M h h v) h0).trans
    ((one_smul k _).trans (τ_cylW x E ⟨M, L, h⟩ v))

/-- **The gluing anomaly on the torus.**  In every theory the cylinders from the first winding line
to the second and from there to the line of the sum act as the cylinder from the first line to that
of the sum times the value of the empty manifold of weight one. -/
theorem cylOp_cylOp_torus (E : ExtendedHQFT X x k)
    (v : E.space (extTorus x _ (windingClassOne_ne_zero ℝ))) :
    cylOp x E (torusX x) (isLagrangian_span x (windingClassTwo_ne_zero ℝ))
        (isLagrangian_span x windingSum_ne_zero)
        (cylOp x E (torusX x) (isLagrangian_span x (windingClassOne_ne_zero ℝ))
          (isLagrangian_span x (windingClassTwo_ne_zero ℝ)) v) =
      anomaly x E 1 • cylOp x E (torusX x) (isLagrangian_span x (windingClassOne_ne_zero ℝ))
        (isLagrangian_span x windingSum_ne_zero) v := by
  have hβ : (toClosedSurface (torusX x)).IsCupPairing (p := 1) (q := 1) ℝ (periodForm ℝ) := by
    obtain ⟨β, hβ, -⟩ := isLagrangian_span x (windingClassOne_ne_zero ℝ)
    exact cupPairing_torusX_eq x hβ ▸ hβ
  refine (cylOp_cylOp x E (torusX x) hβ (isLagrangian_span x (windingClassOne_ne_zero ℝ))
    (isLagrangian_span x (windingClassTwo_ne_zero ℝ)) (isLagrangian_span x windingSum_ne_zero)
    v).trans ?_
  exact congrArg (fun z : ℤ => anomaly x E (-z) • cylOp x E (torusX x)
    (isLagrangian_span x (windingClassOne_ne_zero ℝ)) (isLagrangian_span x windingSum_ne_zero) v)
    (LinearMap.BilinForm.maslovIndex_span_singleton _ (periodForm_self ℝ)
      (periodForm_windingClassOne_windingClassTwo ℝ))

/-- The anomaly of `weightTheory`. -/
theorem anomaly_weightTheory (c : kˣ) (n : ℤ) :
    anomaly x (weightTheory x k c) n = ((c ^ n : kˣ) : k) := by
  have h : anomaly x (vacuumTheory x k) n = 1 := value_emptyW x (vacuumTheory x k)
  refine (map_smul ((vacuumTheory x k).unitIso _ _) _ _).trans ?_
  exact (congrArg (((c ^ n : kˣ) : k) • ·) h).trans (by simp)

/-- **Every unit is an anomaly.**  For every unit of the ground ring there is a theory in which the
empty manifold of weight `n` has its `n`-th power as value. -/
theorem exists_anomaly_eq (c : kˣ) :
    ∃ E : ExtendedHQFT X x k, ∀ n : ℤ, anomaly x E n = ((c ^ n : kˣ) : k) :=
  ⟨weightTheory x k c, anomaly_weightTheory x c⟩

/-- A theory with an anomaly is isomorphic to none in which the extension data are forgotten. -/
theorem not_isIsomorphic_ofHQFT {c : kˣ} (hc : c ≠ 1) (H : HQFT.{0} X x 2 k) :
    ¬ (weightTheory x k c).IsIsomorphic (ExtendedHQFT.ofHQFT H) := fun h => hc <| by
  have h1 := value_eq_of_isIsomorphic x h (emptyW x 1) (inferInstanceAs (IsEmpty (emptyX X x 2).M))
    (inferInstanceAs (IsEmpty (emptyX X x 2).M))
  have h2 := anomaly_weightTheory x c 1
  have h3 : anomaly x (ExtendedHQFT.ofHQFT H) 1 = 1 := value_emptyW x (ExtendedHQFT.ofHQFT H)
  rw [zpow_one] at h2
  exact Units.ext (h2.symm.trans (h1.trans h3))

/-- The torus with the winding line and the map `t ↦ t 0` to the circle. -/
def woundTorus : ExtendedXSurface (AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) where
  toXManifold :=
    { torus with
      charMap := ⟨fun t : Manifold.FlatTorus 2 => (t : UnitAddTorus (Fin 2)) 0,
        continuous_apply (0 : Fin 2)⟩
      charMap_basepoint := fun p hp => by
        change p = (0 : Manifold.FlatTorus 2) at hp
        subst hp
        rfl }
  lagrangian := Submodule.span ℝ {windingClassOne ℝ}
  isLagrangian := isLagrangian_span (0 : AddCircle (1 : ℝ)) (windingClassOne_ne_zero ℝ)

/-- The theory of the lifts through the double cover of the circle, with extension data
forgotten, vanishes on a torus wound once around the circle. -/
theorem subsingleton_space_woundTorus (K : Type w) [CommRing K] :
    Subsingleton ((ExtendedHQFT.ofHQFT (coverHQFT (x := (0 : AddCircle (1 : ℝ))) (n := 2)
      (windCirc 2) (isCoveringMap_windCirc two_ne_zero) (finite_fiber_windCirc two_ne_zero)
      K)).space woundTorus) := by
  have : IsEmpty (Lifts (windCirc 2) woundTorus.toXManifold.charMap) := ⟨fun G => by
    let i : C(AddCircle (1 : ℝ), Manifold.FlatTorus 2) :=
      ⟨fun s => ((fun _ => s : UnitAddTorus (Fin 2)) : Manifold.FlatTorus 2),
        continuous_pi fun _ => continuous_id⟩
    exact (isEmpty_lifts_windCirc_two (m := 1) odd_one).false
      (Lifts.pull i (g' := windCirc 1) (fun s => by
        rw [windCirc_apply, one_smul]
        rfl) G)⟩
  exact inferInstanceAs (Subsingleton (Lifts (windCirc 2) woundTorus.toXManifold.charMap →₀ K))

/-- A theory that forgets the extension data does not see the two subspaces at the ends of a
cylinder, nor its weight: it acts as the identity. -/
theorem τ_cylW_ofHQFT (H : HQFT.{0} X x 2 k) (M : XManifold.{0} X x 2)
    (L L' : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1))
    (hL : (toClosedSurface M).IsLagrangianB L) (hL' : (toClosedSurface M).IsLagrangianB L') (n : ℤ)
    (v : H.space M) : (ExtendedHQFT.ofHQFT H).τ (cylW x M L L' hL hL' n) v = v := by
  have hrefl : H.act (XManifold.XHomeomorph.refl M) = LinearEquiv.refl k _ := by
    refine LinearEquiv.ext fun w => ?_
    have h := LinearEquiv.congr_fun (H.act_comp (XManifold.XHomeomorph.refl M)
      (XManifold.XHomeomorph.refl M) (XManifold.XHomeomorph.refl M) fun _ => rfl) w
    exact (H.act (XManifold.XHomeomorph.refl M)).injective (by simpa using h.symm)
  have h := LinearMap.congr_fun (H.τ_cylinder (W := M.cylinderCobordism) M.cylinderData) v
  change H.τ M.cylinderCobordism (H.act (XManifold.XHomeomorph.refl M) v) =
    H.act (XManifold.XHomeomorph.refl M) v at h
  rw [hrefl] at h
  exact h

/-! ### Values on closed manifolds -/

/-- A closed manifold acts on the space of the empty surface as the multiplication by its value. -/
theorem unitIso_τ (E : ExtendedHQFT X x k) (W : WeightedXCobordism X x)
    (h₀ : IsEmpty W.toXCobordism.xBase₀.M) (h₁ : IsEmpty W.toXCobordism.xBase₁.M)
    (v : E.space W.base₀) :
    E.unitIso W.base₁ h₁ (E.τ W v) = E.value W h₀ h₁ * E.unitIso W.base₀ h₀ v := by
  have hv : v = E.unitIso W.base₀ h₀ v • (E.unitIso W.base₀ h₀).symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  conv_lhs => rw [hv]
  rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  rfl

/-- A closed oriented 3-manifold with a map to the target and a weight, from the empty surface to
itself. -/
def closedW (M : BordismB.ClosedOrientedManifold 3) (g : C(M.carrier, X)) (n : ℤ) :
    WeightedXCobordism X x where
  toXCobordism :=
    { W := Manifold.OverHalfSpace 3 M.carrier
      orientation := SphereCobordism.ofOrientation
        (Manifold.OverHalfSpace.orientation 3 M.orientation)
      base₀ := (emptyX X x 2).toPointedClosedManifold
      base₁ := (emptyX X x 2).toPointedClosedManifold
      incl₀ := isEmptyElim (α := (emptyX X x 2).M)
      incl₁ := isEmptyElim (α := (emptyX X x 2).M)
      isClosedEmbedding₀ := .of_continuous_injective_isClosedMap
        (continuous_iff_continuousAt.2 (isEmptyElim (α := (emptyX X x 2).M)))
        (isEmptyElim (α := (emptyX X x 2).M)) fun s _ => by
          rw [Set.eq_empty_of_isEmpty s, Set.image_empty]
          exact isClosed_empty
      isClosedEmbedding₁ := .of_continuous_injective_isClosedMap
        (continuous_iff_continuousAt.2 (isEmptyElim (α := (emptyX X x 2).M)))
        (isEmptyElim (α := (emptyX X x 2).M)) fun s _ => by
          rw [Set.eq_empty_of_isEmpty s, Set.image_empty]
          exact isClosed_empty
      contMDiff₀ := isEmptyElim (α := (emptyX X x 2).M)
      contMDiff₁ := isEmptyElim (α := (emptyX X x 2).M)
      disjoint_range := by
        rw [Set.range_eq_empty]
        exact Set.empty_disjoint _
      range_union := by
        rw [Set.range_eq_empty, Set.union_empty]
        exact ModelWithCorners.Boundaryless.boundary_eq_empty.symm
      orientation₀ := isEmptyElim (α := (emptyX X x 2).M)
      orientation₁ := isEmptyElim (α := (emptyX X x 2).M)
      charMap := g.comp (Manifold.OverHalfSpace.diffeomorph 3 M.carrier ∞).symm
      charMap_basepoint₀ := isEmptyElim (α := (emptyX X x 2).M)
      charMap_basepoint₁ := isEmptyElim (α := (emptyX X x 2).M) }
  lagrangian₀ := ⊥
  isLagrangian₀ := (extEmpty x).isLagrangian
  lagrangian₁ := ⊥
  isLagrangian₁ := (extEmpty x).isLagrangian
  weight := n

variable {x}

/-- The value of a theory on a closed oriented 3-manifold with a map and a weight. -/
def closedValue (E : ExtendedHQFT X x k) (M : BordismB.ClosedOrientedManifold 3)
    (g : C(M.carrier, X)) (n : ℤ) : k :=
  E.value (closedW x M g n) (inferInstanceAs (IsEmpty (emptyX X x 2).M))
    (inferInstanceAs (IsEmpty (emptyX X x 2).M))

/-- The theory of the lifts through a covering map has on a closed manifold with a map the number
of lifts of that map as value. -/
theorem value_coverHQFT {E : Type} [TopologicalSpace E] (p : C(E, X)) (hp : IsCoveringMap p)
    (hfin : ∀ y, Finite (p ⁻¹' {y})) (W : WeightedXCobordism X x)
    (h₀ : IsEmpty W.toXCobordism.xBase₀.M) (h₁ : IsEmpty W.toXCobordism.xBase₁.M) :
    (ExtendedHQFT.ofHQFT (coverHQFT p hp hfin k)).value W h₀ h₁ =
      (Nat.card {G : C(W.toXCobordism.W, E) // ∀ w, p (G w) = W.toXCobordism.charMap w} : k) := by
  have := finite_lifts_cobordism hp hfin W.toXCobordism
  have hs := subsingleton_lifts_of_isEmpty (p := p) W.toXCobordism.xBase₀ h₀
  let a := liftOfIsEmpty p W.toXCobordism.xBase₀ h₀
  have ha : (coverUnitIso p k W.toXCobordism.xBase₀ h₀).symm 1 = Finsupp.single a 1 := by
    rw [LinearEquiv.symm_apply_eq, coverUnitIso_single]
  show coverUnitIso p k W.toXCobordism.xBase₁ h₁ (coverTau p k W.toXCobordism
    ((coverUnitIso p k W.toXCobordism.xBase₀ h₀).symm 1)) = _
  rw [ha, coverTau_single, one_smul, coverTauVec]
  have := Fintype.ofFinite {G : Lifts p W.toXCobordism.charMap // G.res₀ = a}
  rw [finsum_eq_sum_of_fintype, map_sum]
  simp only [coverUnitIso_single, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  congr 1
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun G => hs.elim _ _)

/-- The theory of the lifts through a covering map has on a closed manifold with a map the number
of lifts of that map as value. -/
theorem closedValue_coverHQFT {E : Type} [TopologicalSpace E] (p : C(E, X))
    (hp : IsCoveringMap p) (hfin : ∀ y, Finite (p ⁻¹' {y})) (M : BordismB.ClosedOrientedManifold 3)
    (g : C(M.carrier, X)) (n : ℤ) :
    closedValue (ExtendedHQFT.ofHQFT (coverHQFT (x := x) p hp hfin k)) M g n =
      (Nat.card {G : C(M.carrier, E) // ∀ m, p (G m) = g m} : k) :=
  value_coverHQFT p hp hfin _ _ _

/-- The theory of the lifts through the double cover of the circle, with extension data
forgotten. -/
def doubleTheory (K : Type w) [CommRing K] :
    ExtendedHQFT (AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) K :=
  ExtendedHQFT.ofHQFT (coverHQFT (n := 2) (windCirc 2) (isCoveringMap_windCirc two_ne_zero)
    (finite_fiber_windCirc two_ne_zero) K)

/-- A connected closed manifold with the constant map to the circle has two lifts through the
double cover. -/
theorem closedValue_doubleTheory_const (M : BordismB.ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] (n : ℤ) :
    closedValue (doubleTheory k) M (ContinuousMap.const _ 0) n = 2 := by
  refine (closedValue_coverHQFT _ _ _ M _ n).trans ?_
  have hc : Nat.card {G : C(M.carrier, AddCircle (1 : ℝ)) //
      ∀ m, windCirc 2 (G m) = ContinuousMap.const M.carrier (0 : AddCircle (1 : ℝ)) m} = 2 := by
    obtain ⟨a, ha, h2⟩ : ∃ a : AddCircle (1 : ℝ),
        a ≠ 0 ∧ ∀ y, windCirc 2 y = 0 ↔ y = 0 ∨ y = a :=
      ⟨_, half_ne_zero, fun _ => two_zsmul_eq_zero_iff⟩
    obtain ⟨m₀⟩ : Nonempty M.carrier := inferInstance
    refine Nat.card_eq_two_iff.2 ⟨⟨.const _ 0, fun m => (h2 _).2 (Or.inl rfl)⟩,
      ⟨.const _ a, fun m => (h2 _).2 (Or.inr rfl)⟩, fun h => ?_, eq_univ_of_forall fun G => ?_⟩
    · exact ha (ContinuousMap.congr_fun (congrArg Subtype.val h) m₀).symm
    · have hT : (univ : Set M.carrier).MapsTo G.1 {0, a} := fun m _ => (h2 _).1 (G.2 m)
      have hG : ∀ m, G.1 m = G.1 m₀ := fun m => isPreconnected_univ.constant_of_mapsTo
        (toFinite _).isDiscrete G.1.continuous.continuousOn hT (mem_univ m) (mem_univ m₀)
      rcases (h2 _).1 (G.2 m₀) with h0 | h0
      · exact Or.inl (Subtype.ext (ContinuousMap.ext fun m => (hG m).trans h0))
      · exact Or.inr (Subtype.ext (ContinuousMap.ext fun m => (hG m).trans h0))
  rw [hc, Nat.cast_ofNat]

/-- The standard oriented torus of dimension three. -/
def torusThree : BordismB.ClosedOrientedManifold 3 :=
  ⟨Manifold.FlatTorus 3, Manifold.FlatTorus.orientation 3⟩

/-- The coordinate of the torus of dimension three, a map to the circle. -/
def windThree (i : Fin 3) : C(torusThree.carrier, AddCircle (1 : ℝ)) :=
  ⟨fun t : UnitAddTorus (Fin 3) => t i, continuous_apply i⟩

instance : ConnectedSpace torusThree.carrier :=
  inferInstanceAs (ConnectedSpace (Fin 3 → UnitAddCircle))

instance : ConnectedSpace (BordismB.ClosedOrientedManifold.sphere 3).carrier :=
  Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank])
    (0 : EuclideanSpace ℝ (Fin 4)) zero_le_one)

/-- The 3-sphere with the constant map has the value two in the theory of the double cover. -/
theorem closedValue_doubleTheory_sphere (n : ℤ) :
    closedValue (doubleTheory k) (BordismB.ClosedOrientedManifold.sphere 3)
      (ContinuousMap.const _ 0) n = 2 :=
  closedValue_doubleTheory_const _ n

/-- **The value sees the map to the target.**  In the theory of the double cover of the circle the
torus of dimension three has the value two with a constant map and the value zero when it is wound
once around the circle. -/
theorem closedValue_doubleTheory_torus (n : ℤ) (i : Fin 3) :
    closedValue (doubleTheory k) torusThree (ContinuousMap.const _ 0) n = 2 ∧
      closedValue (doubleTheory k) torusThree (windThree i) n = 0 := by
  refine ⟨closedValue_doubleTheory_const _ n, (closedValue_coverHQFT _ _ _ _ _ n).trans ?_⟩
  have : IsEmpty {G : C(torusThree.carrier, AddCircle (1 : ℝ)) //
      ∀ m, windCirc 2 (G m) = windThree i m} := ⟨fun G => by
    let d : C(AddCircle (1 : ℝ), torusThree.carrier) :=
      ⟨fun s => (fun _ => s : UnitAddTorus (Fin 3)), continuous_pi fun _ => continuous_id⟩
    exact (isEmpty_lifts_windCirc_two (m := 1) odd_one).false ⟨G.1.comp d, fun s =>
      (G.2 (d s)).trans (one_smul ℤ s).symm⟩⟩
  rw [Nat.card_of_isEmpty, Nat.cast_zero]

/-- Empty extended X-surfaces are isomorphic. -/
def isoOfIsEmpty {M N : ExtendedXSurface X x} (hM : IsEmpty M.toXManifold.M)
    (hN : IsEmpty N.toXManifold.M) : M.Iso N where
  toXHomeomorph :=
    { toDiffeomorph :=
        { toEquiv := Equiv.equivOfIsEmpty _ _
          contMDiff_toFun := hM.elim
          contMDiff_invFun := hN.elim }
      isPreserving := hM.elim
      image_basepoints := Set.ext hN.elim
      charMap_comp := hM.elim }
  map_lagrangian := by
    have hs := subsingleton_cohomology hM
    exact SetLike.ext fun c => by simp [hs.elim c 0]

/-- The unit of an empty surface is natural. -/
theorem act_unitIso_symm (E : ExtendedHQFT X x k) {M N : ExtendedXSurface X x}
    (hM : IsEmpty M.toXManifold.M) (hN : IsEmpty N.toXManifold.M) (e : M.Iso N) (a : k) :
    E.act e ((E.unitIso M hM).symm a) = (E.unitIso N hN).symm a := by
  rw [LinearEquiv.eq_symm_apply, unitIso_act x E hM hN, LinearEquiv.apply_symm_apply]

/-- **Homotopy invariance.**  The value on a closed manifold does not change when the map to the
target changes by a homotopy. -/
theorem value_eq_of_homotopic (E : ExtendedHQFT X x k) (W : WeightedXCobordism X x)
    (h₀ : IsEmpty W.toXCobordism.xBase₀.M) (h₁ : IsEmpty W.toXCobordism.xBase₁.M)
    (g : C(W.toXCobordism.W, X)) (h : W.toXCobordism.charMap.Homotopic g) :
    E.value { W with toXCobordism := ⟨W.toXCobordism.toCobordism, g, h₀.elim, h₁.elim⟩ } h₀ h₁ =
      E.value W h₀ h₁ := by
  have hb : (𝓡∂ 3).boundary W.toXCobordism.W = ∅ := by
    have : IsEmpty W.toXCobordism.base₀.M := h₀
    have : IsEmpty W.toXCobordism.base₁.M := h₁
    rw [← W.toXCobordism.range_union, Set.range_eq_empty, Set.range_eq_empty, Set.union_empty]
  have hh : W.toXCobordism.charMap.HomotopicRel g ((𝓡∂ 3).boundary W.toXCobordism.W) := by
    rw [hb]
    exact ContinuousMap.homotopicRel_empty.2 h
  have key := LinearMap.congr_fun (E.τ_homotopy W g h₀.elim h₁.elim hh (isoOfIsEmpty h₀ h₀)
    (isoOfIsEmpty h₁ h₁) h₀.elim h₁.elim) ((E.unitIso W.base₀ h₀).symm 1)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at key
  unfold ExtendedHQFT.value
  refine Eq.trans ?_ ((congrArg (E.unitIso _ _) key).trans (unitIso_act x E h₁ h₁ _ _))
  exact congrArg (fun a => E.unitIso _ _ (E.τ _ a)) (act_unitIso_symm E h₀ h₀ _ 1).symm

/-- Homotopic maps of a closed oriented 3-manifold have the same value. -/
theorem closedValue_eq_of_homotopic (E : ExtendedHQFT X x k) (M : BordismB.ClosedOrientedManifold 3)
    {g g' : C(M.carrier, X)} (h : g.Homotopic g') (n : ℤ) :
    closedValue E M g' n = closedValue E M g n :=
  value_eq_of_homotopic E (closedW x M g n) _ _ _ (h.comp (.refl _))

/-- The unit of a disjoint union of empty surfaces is the product of the units. -/
theorem unitIso_disjointUnion (E : ExtendedHQFT X x k) {M N L : ExtendedXSurface X x}
    (D : M.DisjointUnion N L) (hM : IsEmpty M.toXManifold.M) (hN : IsEmpty N.toXManifold.M)
    (hL : IsEmpty L.toXManifold.M) (v : E.space L) :
    TensorProduct.lid k k (TensorProduct.map (E.unitIso M hM).toLinearMap
      (E.unitIso N hN).toLinearMap (E.tensorIso D v)) = E.unitIso L hL v := by
  have h := LinearMap.congr_fun (E.tensorIso_unit_right D hN (isoOfIsEmpty hM hL) hM.elim) v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  have h' := congrArg (E.unitIso M hM) h
  have e : E.unitIso M hM ((E.act (isoOfIsEmpty hM hL)).symm v) = E.unitIso L hL v := by
    rw [← unitIso_act x E hM hL (isoOfIsEmpty hM hL), LinearEquiv.apply_symm_apply]
  rw [e] at h'
  rw [← h']
  induction E.tensorIso D v using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The value of a disjoint union of closed manifolds is the product of the values, the weights
adding up. -/
theorem value_disjointUnion (E : ExtendedHQFT X x k) {W₁ W₂ W : WeightedXCobordism X x}
    (D : W₁.toXCobordism.DisjointUnion W₂.toXCobordism W.toXCobordism)
    (hw : W.weight = W₁.weight + W₂.weight)
    (h₀ : IsEmpty W.toXCobordism.xBase₀.M) (h₁ : IsEmpty W.toXCobordism.xBase₁.M)
    (h₀' : IsEmpty W₁.toXCobordism.xBase₀.M) (h₁' : IsEmpty W₁.toXCobordism.xBase₁.M)
    (h₀'' : IsEmpty W₂.toXCobordism.xBase₀.M) (h₁'' : IsEmpty W₂.toXCobordism.xBase₁.M) :
    E.value W h₀ h₁ = E.value W₁ h₀' h₁' * E.value W₂ h₀'' h₁'' := by
  have sub : ∀ {M : XManifold.{0} X x 2}, IsEmpty M.M →
      ∀ L L' : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1), L = L' := fun {M} h L L' => by
    have := subsingleton_cohomology h
    exact SetLike.ext fun c => by
      rw [Subsingleton.elim c 0]
      exact ⟨fun _ => L'.zero_mem, fun _ => L.zero_mem⟩
  let D₀ : W₁.base₀.DisjointUnion W₂.base₀ W.base₀ :=
    ⟨D.base₀, sub h₀ _ _⟩
  let D₁ : W₁.base₁.DisjointUnion W₂.base₁ W.base₁ :=
    ⟨D.base₁, sub h₁ _ _⟩
  have e : E.tensorIso D₀ ((E.unitIso W.base₀ h₀).symm 1) =
      (E.unitIso W₁.base₀ h₀').symm 1 ⊗ₜ (E.unitIso W₂.base₀ h₀'').symm 1 := by
    apply (TensorProduct.congr (E.unitIso W₁.base₀ h₀') (E.unitIso W₂.base₀ h₀'')).injective
    apply (TensorProduct.lid k k).injective
    refine (unitIso_disjointUnion E D₀ h₀' h₀'' h₀ _).trans ?_
    simp
  have h := LinearMap.congr_fun (E.τ_disjointUnion D D₀ D₁ rfl rfl hw)
    ((E.unitIso W.base₀ h₀).symm 1)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e, TensorProduct.map_tmul] at h
  unfold ExtendedHQFT.value
  rw [← unitIso_disjointUnion E D₁ h₁' h₁'' h₁, h]
  simp

/-! ### Isomorphisms and disjoint unions -/

/-- A cobordism `W` from two copies of a surface `M` gives a quadratic map on the space of `M`.  It
has non-trivial zeros in both of two isomorphic theories or in none. -/
theorem exists_τ_tmul_self_eq_zero_iff {E E' : ExtendedHQFT X x k} (h : E.IsIsomorphic E')
    {M : ExtendedXSurface X x} {W : WeightedXCobordism X x} (D : M.DisjointUnion M W.base₀) :
    (∃ v, v ≠ 0 ∧ E.τ W ((E.tensorIso D).symm (v ⊗ₜ v)) = 0) ↔
      ∃ v, v ≠ 0 ∧ E'.τ W ((E'.tensorIso D).symm (v ⊗ₜ v)) = 0 := by
  obtain ⟨ρ, -, hτ, hD, -⟩ := h
  have key : ∀ v, E'.τ W ((E'.tensorIso D).symm (ρ M v ⊗ₜ ρ M v)) =
      ρ W.base₁ (E.τ W ((E.tensorIso D).symm (v ⊗ₜ v))) := fun v => by
    have h1 := LinearMap.congr_fun (hD D) ((E.tensorIso D).symm (v ⊗ₜ v))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      TensorProduct.map_tmul] at h1
    rw [← h1, LinearEquiv.symm_apply_apply]
    exact (LinearMap.congr_fun (hτ W) _).symm
  constructor
  · rintro ⟨v, hv, h0⟩
    exact ⟨ρ M v, (ρ M).map_ne_zero_iff.2 hv, by rw [key, h0, map_zero]⟩
  · rintro ⟨v, hv, h0⟩
    refine ⟨(ρ M).symm v, (ρ M).symm.map_ne_zero_iff.2 hv, (ρ W.base₁).injective ?_⟩
    rw [← key, LinearEquiv.apply_symm_apply, h0, map_zero]

/-- The shift by half a turn is an involution of the theory of the double cover of the circle. -/
theorem deckHom_halfShift_self (K : Type w) [CommRing K]
    (M : XManifold.{0} (AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) 2)
    (v : CoverSpace (windCirc 2) K M) :
    coverDeck halfShift windCirc_two_halfShift K M
      (coverDeck halfShift windCirc_two_halfShift K M v) = v := by
  suffices h : coverDeck halfShift windCirc_two_halfShift K M ∘ₗ
      coverDeck halfShift windCirc_two_halfShift K M = LinearMap.id from LinearMap.congr_fun h v
  refine Finsupp.lhom_ext fun G r => ?_
  rw [LinearMap.comp_apply, coverDeck_single, coverDeck_single, LinearMap.id_apply]
  congr 1
  refine Lifts.ext fun z => ?_
  show G.1 z + (((1 / 2 : ℝ) : ℝ) : AddCircle (1 : ℝ)) + (((1 / 2 : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
    G.1 z
  rw [add_assoc, ← two_zsmul, two_zsmul_eq_zero_iff.2 (Or.inr rfl), add_zero]

/-- The theory of the double cover of the circle, where the identifications for disjoint unions have
the opposite sign on products of two vectors that are odd for the exchange of the two sheets. -/
def twistedTheory (K : Type w) [CommRing K] [Invertible (2 : K)] :
    ExtendedHQFT (AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) K :=
  ExtendedHQFT.ofHQFT (signTwist
    (coverHQFT (n := 2) (windCirc 2) (isCoveringMap_windCirc two_ne_zero)
      (finite_fiber_windCirc two_ne_zero) K)
    (deckHom _ _ _ K halfShift windCirc_two_halfShift) (deckHom_halfShift_self K))

/-- The twist changes no value on a closed manifold. -/
theorem value_twistedTheory (K : Type w) [CommRing K] [Invertible (2 : K)]
    (W : WeightedXCobordism (AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)))
    (h₀ : IsEmpty W.toXCobordism.xBase₀.M) (h₁ : IsEmpty W.toXCobordism.xBase₁.M) :
    (twistedTheory K).value W h₀ h₁ = (doubleTheory K).value W h₀ h₁ := rfl

/-- **Isomorphisms respect disjoint unions.**  Over an ordered ring the theory of the double cover
and its twist are not isomorphic, though all their spaces, operators and values agree. -/
theorem not_isIsomorphic_twistedTheory (K : Type w) [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] [Invertible (2 : K)] :
    ¬ (doubleTheory K).IsIsomorphic (twistedTheory K) := fun h => by
  let M := extTorus (0 : AddCircle (1 : ℝ)) _ (windingClassOne_ne_zero ℝ)
  let W : WeightedXCobordism (AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) :=
    { toXCobordism := foldedTorus 0
      lagrangian₀ := _
      isLagrangian₀ := ShortProofs.SurgeryHQFT.isLagrangianB_union M M _ (foldedTorusUnion 0)
      lagrangian₁ := ⊥
      isLagrangian₁ := (extEmpty (0 : AddCircle (1 : ℝ))).isLagrangian
      weight := 0 }
  let D : M.DisjointUnion M W.base₀ := ⟨foldedTorusUnion 0, rfl⟩
  have hp := isCoveringMap_windCirc two_ne_zero
  let a : Lifts (windCirc 2) (torusX (0 : AddCircle (1 : ℝ))).charMap :=
    ⟨ContinuousMap.const _ 0, fun _ => smul_zero _⟩
  have hz : ∃ v, v ≠ 0 ∧
      (twistedTheory K).τ W (((twistedTheory K).tensorIso D).symm (v ⊗ₜ v)) = 0 := by
    let b := a.deck halfShift windCirc_two_halfShift
    have hab : b ≠ a := fun e => half_ne_zero (by
      have := congrArg (fun c : Lifts _ (torusX (0 : AddCircle (1 : ℝ))).charMap =>
        c.1 (0 : Manifold.FlatTorus 2)) e
      exact (zero_add _).symm.trans this)
    refine ⟨Finsupp.single a 1, Finsupp.single_ne_zero.2 one_ne_zero,
      (coverUnitIso (windCirc 2) K _ (inferInstanceAs
        (IsEmpty (emptyX (AddCircle (1 : ℝ)) 0 2).M))).injective ?_⟩
    refine Eq.trans (b := liftPairing (windCirc 2) K (oddSign
      (coverDeck halfShift windCirc_two_halfShift K _)
      (coverDeck halfShift windCirc_two_halfShift K _)
        (Finsupp.single a 1 ⊗ₜ Finsupp.single a 1))) rfl ?_
    rw [oddSign_tmul, coverDeck_single, map_smul, map_sub, map_add, map_add,
      liftPairing_single hp, liftPairing_single hp, liftPairing_single hp, liftPairing_single hp,
      if_pos rfl, if_pos rfl, if_neg hab, if_neg hab.symm, add_zero, add_zero, sub_self, smul_zero]
    exact (map_zero _).symm
  obtain ⟨v, hv, h0⟩ := (exists_τ_tmul_self_eq_zero_iff h D).2 hz
  change CoverSpace (windCirc 2) K (torusX (0 : AddCircle (1 : ℝ))) at v
  have h1 := (liftPairing_tmul hp v v).symm.trans
    ((congrArg (coverUnitIso (windCirc 2) K _ _) h0).trans (map_zero _))
  refine hv (Finsupp.ext fun b => ?_)
  by_contra hb
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_self_nonneg (v c)).1 h1 b
    (Finsupp.mem_support_iff.2 hb)
  exact hb (mul_self_eq_zero.1 h2)

end DefectTQFT.ExtendedHQFTSanity

end
