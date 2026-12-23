import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.ComplementaryLemmas.DerivedScheme.AffineStacks
import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.AnimatedInitial
import Canon.Lemmas.DerivedGeometry.BaseChange.AffineLineSelfIntersection
import Canon.Lemmas.DerivedGeometry.PullbackOfEquivalence
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Algebra
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SmoothEdgeBaseChange
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteAlgebras
import Canon.Lemmas.InfinityCat.EquivalentOverPullback
import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseInitial
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.DoubledLine
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves

/-!
# The affine line and the self-intersection of a point of it

The point, the affine line and the derived self-intersection of a point of the line are affine
schemes.  The first two are smooth and the third is not, its algebra having homotopy in degree one.

## Main results

* `ComplementaryLemmas.DerivedScheme.isSmoothSchematic_toPoint`: smooth affine schemes.
* `ComplementaryLemmas.DerivedScheme.line`: the affine line, with its properties.
* `ComplementaryLemmas.DerivedScheme.exists_isStronglyInitial_selfIntersection`
* `ComplementaryLemmas.DerivedScheme.not_areNaturallyEquivalentOver_line`: the map of the line to a point
  of it is not the identity, up to equivalence.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack Opposite
  MonoidalCategory CartesianMonoidalCategory CommDGAlgCat

noncomputable section

namespace ComplementaryLemmas.DerivedScheme

variable {k : Type u} [CommRing k]

/-- The algebra of the point is initial. -/
theorem isStronglyInitial_point :
    IsStronglyInitial (X := (point k).points) (animatedAlgebras.ofAlgebra (k := k) k) :=
  animatedAlgebras.isStronglyInitial_ofAlgebra

/-- The ground ring is smooth over itself. -/
theorem isSmoothOverBase_ground :
    animatedAlgebras.IsSmoothOverBase (animatedAlgebras.ofAlgebra (k := k) k) :=
  ⟨SSet.Edge.id _, animatedAlgebras.isSmooth_σ _⟩

/-- Every map from the point is a section of the map to the point. -/
theorem isSection_toPoint {V : Prestack k} (s : point k ⟶ V) :
    AreNaturallyEquivalentOver (point k).proj (Hom.points (s ≫ toPoint V)) (𝟙 (point k).points) := by
  have h : s ≫ toPoint V = 𝟙 _ := by
    ext1
    ext1
    exact Over.w s.hom
  rw [h]
  have := (point k).property.innerFibration
  exact AreNaturallyEquivalentOver.refl _ _

/-- The identity of a prestack is an equivalence. -/
theorem isEquivalence_id_points (Y : Prestack k) :
    InfinityCat.IsEquivalence (Hom.points (𝟙 Y)) :=
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  ⟨inferInstance, inferInstance, 𝟙 Y.points, areNaturallyEquivalent_refl _,
    areNaturallyEquivalent_refl _⟩

/-- A map of algebras gives a map of affine schemes in the other direction. -/
theorem exists_map_of_edge {Y V : Prestack k} {y : Y.points _⦋0⦌} {v : V.points _⦋0⦌}
    (hy : IsStronglyInitial y) (e : SSet.Edge (V.proj.app _ v) (Y.proj.app _ y)) :
    ∃ f : Y ⟶ V, ∃ d : SSet.Edge v ((Hom.points f).app _ y), V.proj.app _ d.edge = e.edge := by
  obtain ⟨t, ht, d, hd⟩ := LeftClass.exists_edge_from V.property rfl e
  obtain ⟨f, hf, rfl⟩ :=
    SSet.leftFibrations.exists_map_of_isStronglyInitial V.property Y.proj hy t ht
  exact ⟨ObjectProperty.homMk (Over.homMk f hf), d, hd⟩

/-- Equivalent affine schemes have algebras with homotopy in the same degrees. -/
theorem isTruncated_of_isEquivalence {Y Z : Prestack k} {t : Z ⟶ Y}
    (ht : InfinityCat.IsEquivalence (Hom.points t)) {z : Z.points _⦋0⦌} (hz : IsStronglyInitial z)
    {y : Y.points _⦋0⦌} (hy : IsStronglyInitial y) {n : ℕ}
    (h : animatedAlgebras.IsTruncated n (Z.proj.app _ z)) :
    animatedAlgebras.IsTruncated n (Y.proj.app _ y) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  have htz := (SSet.leftFibrations.isStronglyInitial_app_iff Z.property Y.property (Hom.points t)
    (Hom.points_proj t) (fun a => by
      obtain ⟨a, rfl⟩ := SSet.yonedaEquiv.symm.surjective a
      rw [SSet.yonedaEquiv_symm_zero]
      exact isWeakEquivalence_fibre_of_isEquivalence t ht a) z).2 hz
  obtain ⟨e⟩ := htz.nonempty_edge y
  refine (animatedAlgebras.isTruncated_iff_of_isInvertibleEdge (e.map Y.proj)
    ((IsStronglyInitial.isInvertibleEdge htz hy e).map Y.proj)).1 ?_
  have hz' : Y.proj.app _ ((Hom.points t).app _ z) = Z.proj.app _ z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj t) _) z
  rwa [hz']

variable [Algebra ℚ k]

/-- A smooth affine scheme is smooth and schematic over the point. -/
theorem isSmoothSchematic_toPoint {V : Prestack k} {v : V.points _⦋0⦌} (hv : IsStronglyInitial v)
    (sv : animatedAlgebras.IsSmoothOverBase (V.proj.app _ v)) : IsSmoothSchematic (toPoint V) := by
  obtain ⟨e, he⟩ := sv
  exact isSmoothSchematic_of_isAffineMorphismWith (isAffineMorphismWith_of_isSmooth
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) (point k).property V.property
    isStronglyInitial_point hv e he)

/-- The identity of an affine scheme is smooth and schematic. -/
theorem isSmoothSchematic_id {V : Prestack k} {v : V.points _⦋0⦌} (hv : IsStronglyInitial v) :
    IsSmoothSchematic (𝟙 V) := by
  have h : animatedAlgebras.IsSmooth ((SSet.Edge.id v).map V.proj).edge := by
    rw [SSet.Edge.map_id]
    exact animatedAlgebras.isSmooth_σ _
  exact isSmoothSchematic_of_isAffineMorphismWith (isAffineMorphismWith_of_isSmooth
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) V.property
    (MorphismProperty.id_mem leftHornInclusions.{u + 1}.rlp V.points) hv hv (SSet.Edge.id v) h)

/-- The algebra of an affine scheme that is a smooth stack is discrete. -/
theorem isTruncated_of_isSmoothStack {Y : Prestack k} {y : Y.points _⦋0⦌}
    (hy : IsStronglyInitial y) (h : IsSmoothStack Y) :
    animatedAlgebras.IsTruncated 0 (Y.proj.app _ y) := by
  have hY := FurtherNotions.isDerivedStack_of_isStronglyInitial Y.property hy
  obtain ⟨e, he⟩ := h.2 y ((Prestack.isSmoothOver_iff hY (n := 0) ⟨_, hy⟩).2
    (isSmoothOfLevel_of_isStronglyInitial 0 Y.property hy).1)
  exact isTruncated_of_isFlat e he.1 (isTruncated_discreteVertex (CommAlgCat.of k k))

/-- A cycle of degree one that bounds nothing is a homotopy class of degree one. -/
theorem not_isTruncated_zero {P : (semifreeAlgebras k).Obj} {c : P.1.obj.carrier}
    (hc : c ∈ homogeneousCycles P.1 1) (h : c ∉ homogeneousBoundaries P.1 1) :
    ¬ animatedAlgebras.IsTruncated 0 ((toAnimated k).app _ (CoherentNerve.vertexOf P)) := fun ht =>
  h ((homotopyClass_eq_zero_iff (CoherentNerve.vertexOf P) 0 1 ⟨c, hc⟩).1
    ((ht 1 one_pos).elim _ _))

/-! ### The affine line -/

variable (k : Type) [Field k]

/-- The affine line. -/
abbrev line : Prestack k :=
  Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (CommAlgCat.of k (Polynomial k))))

/-- The identity point of the line is initial. -/
theorem isStronglyInitial_line :
    IsStronglyInitial (X := (line k).points) (Spec.identityPoint _) :=
  HomInitial.isStronglyInitial_identity _

/-- The algebra of the line is the polynomial ring. -/
theorem proj_line : (line k).proj.app _ (Spec.identityPoint _) =
    animatedAlgebras.ofAlgebra (k := k) (Polynomial k) :=
  (Spec.proj_identityPoint _).trans (DiscreteValues.discreteSimplex_mk₀ _)

/-- The line is smooth. -/
theorem isSmoothOverBase_line : animatedAlgebras.IsSmoothOverBase
    ((line k).proj.app _ (Spec.identityPoint _)) := by
  have : Algebra.Smooth k (Polynomial k) := {}
  rw [proj_line]
  exact ⟨DiscreteValues.ofAlgebraEdge (Algebra.ofId k _),
    isSmooth_discreteEdge (φ := CommAlgCat.ofHom (Algebra.ofId k _))
      (RingHom.smooth_algebraMap.2 ‹_›)⟩

/-- The line has a point. -/
theorem exists_point_line : Nonempty (point k ⟶ line k) := by
  obtain ⟨f, -⟩ := exists_map_of_edge (V := line k) (isStronglyInitial_point (k := k))
    (v := Spec.identityPoint _) ((DiscreteValues.ofAlgebraEdge (Polynomial.aeval (0 : k))).ofEq
      (proj_line k).symm rfl)
  exact ⟨f⟩

/-- The polynomial ring is no retract of the ground field. -/
theorem isEmpty_retract {A B : CommAlgCat.{0} k} (φ : A ≃ₐ[k] Polynomial k) (ψ : B ≃ₐ[k] k)
    {a : A ⟶ B} {e : B ⟶ A} (he : a ≫ e = 𝟙 A) : False := by
  have ha : Function.Injective a.hom :=
    Function.LeftInverse.injective (g := e.hom) fun x => congrArg (fun f => f.hom x) he
  let q : Polynomial k →ₐ[k] k := (ψ.toAlgHom.comp a.hom).comp φ.symm.toAlgHom
  have hq : Function.Injective q := (ψ.injective.comp ha).comp φ.symm.injective
  refine Polynomial.X_sub_C_ne_zero (q Polynomial.X) (hq ?_)
  rw [map_sub, map_zero, ← Polynomial.algebraMap_eq, AlgHom.commutes]
  exact sub_self _

/-- **The map of the line to a point of it is not equivalent to the identity.** -/
theorem not_areNaturallyEquivalentOver_line (o : point k ⟶ line k) {f : line k ⟶ line k}
    (hf : f = toPoint (line k) ≫ o) :
    ¬ AreNaturallyEquivalentOver (line k).proj (Hom.points f) (𝟙 (line k).points) := fun h => by
  subst hf
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations (line k).property
  obtain ⟨-, H, h₀, h₁, -, -⟩ := h
  let c : (line k).points _⦋0⦌ := Spec.identityPoint _
  have hc := isStronglyInitial_line k
  let w := (Hom.points o).app _ (animatedAlgebras.ofAlgebra (k := k) k)
  obtain ⟨i⟩ := isStronglyInitial_point.nonempty_edge ((Hom.points (toPoint (line k))).app _ c)
  have j : SSet.Edge w _ := i.map (Hom.points o)
  obtain ⟨a⟩ := hc.nonempty_edge w
  have d : SSet.Edge ((Hom.points o).app _ ((Hom.points (toPoint (line k))).app _ c)) c := by
    refine SSet.Edge.mk (yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ H)) ?_ ?_
    · rw [δ_one_component, h₀]
      rfl
    · rw [δ_zero_component, h₁]
      rfl
  obtain ⟨e, -⟩ := InfinityCat.exists_compStruct j d
  have he := AffineOpenPoints.pointMap_comp_of_isStronglyInitial (animatedAlgebras.piZero k)
    (line k).proj hc a e
  obtain ⟨φ⟩ := AffineOpenPoints.nonempty_algEquiv_of_proj_eq (line k) c
    (CommAlgCat.of k (Polynomial k)) (Spec.proj_identityPoint _)
  have hw : (line k).proj.app _ w = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj o) _)
      (animatedAlgebras.ofAlgebra (k := k) k)).trans (DiscreteValues.discreteSimplex_mk₀ k).symm
  obtain ⟨ψ⟩ := AffineOpenPoints.nonempty_algEquiv_of_proj_eq (line k) w (CommAlgCat.of k k) hw
  exact isEmpty_retract k φ ψ he

variable [CharZero k]

/-- **The derived self-intersection of a point of the line** is affine, but its algebra has homotopy
in degree one. -/
theorem exists_isStronglyInitial_selfIntersection (o : point k ⟶ line k) :
    ∃ z : (fibreProduct o o).points _⦋0⦌, IsStronglyInitial z ∧
      ¬ animatedAlgebras.IsTruncated 0 ((fibreProduct o o).proj.app _ z) := by
  obtain ⟨P, z, hz, hzP, -, -, c, hc, hb, -⟩ :=
    exists_isStronglyInitial_selfIntersection_affineLine
      (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) (line k).property
      (isStronglyInitial_line k) (Spec.proj_identityPoint _) o.hom
  exact ⟨z, hz, fun h => not_isTruncated_zero hc hb (hzP ▸ h)⟩

end ComplementaryLemmas.DerivedScheme

end
