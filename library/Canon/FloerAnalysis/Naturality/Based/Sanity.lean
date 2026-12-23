/-
Tests of based three-manifolds and their diffeomorphisms.
-/
import Canon.EulerStructure.Smooth.Sanity
import Canon.FloerAnalysis.Naturality.Based
import Canon.HeegaardFloer.TorsionStructure
import Canon.Lemmas.SharedLemmasB.OrientedThreeManifolds
import Canon.Lemmas.EulerStructure.SphereField
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.Orientation.PreservesId
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.FloerAnalysis.HalfTurnSlide
import Canon.Lemmas.FloerAnalysis.Naturality.BasedPushForward
import Canon.Lemmas.FloerAnalysis.Naturality.IsotopyPushforward
import Canon.Lemmas.FurtherTheory.SpinClass.SphereFields
import Canon.Lemmas.FurtherTheory.SpinClass.ZeroSurgery
import Canon.Lemmas.FloerTheory.SphereCircleConstant
import Canon.Lemmas.FloerTheory.SphereCircleSwap
import Canon.Manifold3.ContactSpinClass.Sanity
import Canon.Surface.MappingClassGroup
import Mathlib.Tactic

/-!
# Tests of based three-manifolds and their diffeomorphisms

* The half-turn manifold and the three-sphere, each with a point, are based three-manifolds; on
  every one a continuous function has a least value, a locally constant one is constant,
  continuous functions tell points apart, and charts are related by smooth maps.  Without the point
  they are the three-manifolds of instanton homology.
* Based diffeomorphisms compose and invert; the identity is not one onto the reversed manifold,
  nor onto the manifold with another point.
* Isotopy is an equivalence, and for self-maps it is the isotopy of the mapping class group of
  the manifold with one marked point.
* A rotation of the sphere about the chosen point is isotopic to the identity without being the
  identity; the quarter turn of the half-turn manifold is not isotopic to the identity, so there
  are at least two isotopy classes.  Neither is the half turn, although diffeomorphisms that move
  the chosen point join it to the identity.
* Every `Spin^c` structure has exactly one image under every based diffeomorphism, and the
  identity carries a structure to itself only; this image is the one that the underlying
  diffeomorphism gives for manifolds without a chosen point.
* The sphere has one `Spin^c` structure, that of its standard contact form, although it has fields
  without zeros that are not homotopic; the surgery along the unknot framed by `0` has one for every
  integer.
* The product of the sphere and the circle has three structures at least, those of the radial field,
  of its opposite and of a constant field; a diffeomorphism isotopic to the identity fixes each
  structure, as the half turn of the sphere does, and the symmetry of the product that reflects the
  sphere and inverts the circle, which fixes the chosen point and exchanges the two, is not isotopic
  to the identity.
-/

noncomputable section

namespace FloerAnalysis

open scoped Manifold ContDiff
open Metric

namespace BasedThreeManifold

/-- Example: the half-turn manifold with the image of the origin. -/
def halfTurn : BasedThreeManifold :=
  haveI := HalfTurnModel.connectedSpace
  { carrier := Manifold.HalfTurn
    orientation := Manifold.HalfTurn.orientation
    basepoint := HalfTurnModel.origin }

/-- The unit vector of the first axis of four-space, as a point of the three-sphere. -/
def northPole : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- Example: the three-sphere with a point. -/
def sphere3 (w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : BasedThreeManifold :=
  haveI : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_cast)
        0 zero_le_one)
  { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
    orientation := Manifold.sphereOrientation 3
    basepoint := w }

/-- The based manifold with the opposite orientation. -/
def reversed (X : BasedThreeManifold) : BasedThreeManifold :=
  { carrier := X.carrier
    orientation := -X.orientation
    basepoint := X.basepoint }

/-- The based manifold with another point. -/
def withPoint (X : BasedThreeManifold) (p : X.carrier) : BasedThreeManifold :=
  { carrier := X.carrier
    orientation := X.orientation
    basepoint := p }

/-- The three-sphere has exactly one `Spin^c` structure, whatever the chosen point. -/
theorem nonempty_unique_spinClass_sphere3 (w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Nonempty (Unique (sphere3 w).SpinClass) :=
  SmoothEulerStructure.nonempty_unique_sphereThree

/-- The structure of the sphere contains fields that are not homotopic on the whole sphere: the
homotopy is only asked for off a point. -/
theorem exists_mk_eq_not_homotopic_sphere3 (w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ (s : (sphere3 w).SpinClass) (u v : ∀ q : (sphere3 w).carrier, TangentSpace (𝓡 3) q)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
      (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v),
      Manifold.VectorFieldClass.mk u hu = s ∧ Manifold.VectorFieldClass.mk v hv = s ∧
        ¬ ∃ F : ℝ → ∀ q : (sphere3 w).carrier, TangentSpace (𝓡 3) q,
          ContinuousOn (fun p : ℝ × (sphere3 w).carrier =>
            (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡 3) (sphere3 w).carrier))
            (Set.Icc 0 1 ×ˢ Set.univ) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q, F t q ≠ 0) ∧ ∀ q, F 0 q = u q ∧ F 1 q = v q := by
  obtain ⟨u, v, h⟩ := SmoothEulerStructure.exists_quot_mk_ne_sphereThree fun _ _ h => h
  exact ⟨_, u.1, v.1, u.2, v.2, rfl, SmoothEulerStructure.sphere_eq _ _,
    fun hF => h (Quot.sound hF)⟩

/-- Example: the standard contact form of the sphere has exactly one structure, that of the fields
it is positive on. -/
theorem existsUnique_isContactSpinClass_sphere3 (w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃! s : (sphere3 w).SpinClass,
      Manifold3.IsContactSpinClass (sphere3 w).orientation Manifold3.ContactSanity.sphereForm s :=
  ⟨_, (Manifold3.ContactSpinClassSanity.isContactSpinClass_sphereForm_iff _).2 rfl,
    fun s hs => (Manifold3.ContactSpinClassSanity.isContactSpinClass_sphereForm_iff s).1 hs⟩

/-- Value: the surgery along the unknot framed by `0`, which is `S² × S¹` with `H² = ℤ`, has one
structure for every integer.  Opposite fields have opposite numbers, and the twist of a field
along the core of the new solid torus, by which a generator of `H²` acts, adds one. -/
theorem exists_spinClass_equiv_int (X : BasedThreeManifold)
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → X.carrier}
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0) 0 1
      X.orientation φ)
    {K : Knot.Link (𝓡 3) X.carrier 1} {T' : Knot.Tube K}
    (hT' : Manifold3.ZeroSurgery.IsNewTube φ T') :
    ∃ e : X.SpinClass ≃ ℤ,
      (∀ (u : ∀ q : X.carrier, TangentSpace (𝓡 3) q)
        (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
        (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) fun q => -u q),
        e (.mk _ hu') = -e (.mk u hu)) ∧
      ∀ (u v : ∀ q : X.carrier, TangentSpace (𝓡 3) q)
        (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
        (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v),
        Manifold3.IsChargeStructure.IsTwistOn Set.univ T' u v → e (.mk v hv) = e (.mk u hu) + 1 :=
  Manifold3.ZeroSurgery.exists_equiv_int hφ hT'

/-- There is such a surgery, so some based manifold has exactly as many structures as there are
integers. -/
theorem exists_nonempty_spinClass_equiv_int :
    ∃ X : BasedThreeManifold, Nonempty (X.SpinClass ≃ ℤ) := by
  obtain ⟨N, φ, K, T', hN, hφ, hT'⟩ := Manifold3.ZeroSurgery.exists_isSurgeryMap
  let X : BasedThreeManifold :=
    { carrier := N.carrier
      orientation := N.orientation
      basepoint := hN.toNonempty.some }
  exact ⟨X, ⟨(exists_spinClass_equiv_int X hφ hT').choose⟩⟩

/-- The structures do not see the chosen point. -/
theorem spinClass_withPoint (X : BasedThreeManifold) (p : X.carrier) :
    (X.withPoint p).SpinClass = X.SpinClass :=
  rfl

open SharedLemmasB.OrientedThreeManifolds in
/-- **Without the point** a based three-manifold is a three-manifold of instanton homology, and its
diffeomorphisms are the orientation-preserving ones of this that respect the point. -/
theorem exists_equiv_orientedThreeManifold :
    ∃ e : BasedThreeManifold ≃ Σ M : InstantonFloer.OrientedThreeManifold, M.Y,
      ∀ X X' : BasedThreeManifold, Nonempty (BasedDiffeomorphism X X') ↔
        ∃ d : (e X).1.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ (e X').1.Y,
          (e X).1.orientation.IsPreserving (e X').1.orientation d ∧ d (e X).2 = (e X').2 := by
  let f (X : BasedThreeManifold) : Σ M : InstantonFloer.OrientedThreeManifold, M.Y :=
    ⟨{ Y := X.carrier, orientation := signsEquiv.symm X.orientation }, X.basepoint⟩
  have h (X X' : BasedThreeManifold) (d : X.carrier → X'.carrier) :
      X.orientation.Preserves X'.orientation d ↔
        (f X).1.orientation.IsPreserving (f X').1.orientation d := by
    refine Iff.trans ?_ (preserves_iff (f X).1 (f X').1 d)
    change _ ↔ (signsEquiv (signsEquiv.symm X.orientation)).Preserves
      (signsEquiv (signsEquiv.symm X'.orientation)) d
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let g (M : Σ M : InstantonFloer.OrientedThreeManifold, M.Y) : BasedThreeManifold :=
    { carrier := M.1.Y, orientation := signsEquiv M.1.orientation, basepoint := M.2 }
  refine ⟨⟨f, g, fun X => by simp [f, g], fun M => ?_⟩, fun X X' =>
    ⟨fun ⟨d⟩ => ⟨d.toDiffeomorph, (h X X' _).1 d.preserves, d.map_basepoint⟩, ?_⟩⟩
  swap
  · rintro ⟨d, hd, hw⟩
    exact ⟨⟨d, (h X X' _).2 hd, hw⟩⟩
  exact congrArg (fun o => (⟨{ M.1 with orientation := o }, M.2⟩ :
    Σ M : InstantonFloer.OrientedThreeManifold, M.Y)) (signsEquiv.symm_apply_apply M.1.orientation)

/-- A continuous real function on a based three-manifold has a least value. -/
theorem exists_forall_le (X : BasedThreeManifold) {f : X.carrier → ℝ} (hf : Continuous f) :
    ∃ x, ∀ y, f x ≤ f y := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn ⟨X.basepoint, trivial⟩ hf.continuousOn
  exact ⟨x, fun y => hx (Set.mem_univ y)⟩

/-- Two points of a based three-manifold are told apart by a continuous real function. -/
theorem exists_continuous_ne (X : BasedThreeManifold) {x y : X.carrier} (h : x ≠ y) :
    ∃ f : X.carrier → ℝ, Continuous f ∧ f x ≠ f y := by
  obtain ⟨f, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
    isClosed_singleton (Set.disjoint_singleton.2 h)
  exact ⟨f, f.continuous, by simp [h0 rfl, h1 rfl]⟩

/-- Two charts of a based three-manifold are related by a smooth map. -/
theorem contDiffOn_chart_change (X : BasedThreeManifold)
    {e e' : OpenPartialHomeomorph X.carrier (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin 3)) X.carrier)
    (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin 3)) X.carrier) :
    ContDiffOn ℝ ∞ (e' ∘ e.symm) (e.symm ≫ₕ e').source := by
  have h := HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓡 3)) he he'
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  simpa only [contDiffPregroupoid, mfld_simps] using h.1

/-- A locally constant function on a based three-manifold takes only its value at the chosen
point. -/
theorem apply_eq_of_isLocallyConstant (X : BasedThreeManifold) {f : X.carrier → Bool}
    (hf : IsLocallyConstant f) (x : X.carrier) : f x = f X.basepoint :=
  hf.apply_eq_of_isPreconnected isPreconnected_univ trivial trivial

section SphereCircle

open HeegaardFloer.SphereCircleModel

attribute [local instance] HeegaardFloer.SphereCircleModel.fact_finrank
  HeegaardFloer.SphereCircleModel.chartedSpace HeegaardFloer.SphereCircleModel.isManifold

/-- The product of the two-sphere and the circle with a point. -/
def sphereCircle : BasedThreeManifold :=
  haveI := FloerTheory.SphereCircleClasses.connectedSpace
  { carrier := Space
    orientation := HeegaardFloer.SphereCircleModel.orientation
    basepoint := (⟨EuclideanSpace.single 0 1, by simp⟩, 1) }

/-- Example: on the product of the sphere and the circle the radial field and its opposite give
two different structures. -/
theorem exists_spinClass_ne_sphereCircle : ∃ s s' : sphereCircle.SpinClass, s ≠ s' :=
  ⟨radialClass, Manifold.VectorFieldClass.mk (fun p : Space => -radialField p)
    (SmoothEulerStructure.IsRelativeVectorField.neg
      ⟨contMDiff_radialField.continuous, radialField_ne_zero, fun p hp => by
        rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hp
        exact absurd hp (Set.notMem_empty p)⟩),
    fun h => FloerTheory.SphereCircleClasses.not_homologous_neg (Quotient.exact h)⟩

/-- Example: with the constant field there are three different structures at least. -/
theorem exists_three_spinClasses_sphereCircle :
    ∃ s t u : sphereCircle.SpinClass, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  have hr : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) radialField :=
    ⟨contMDiff_radialField.continuous, radialField_ne_zero, fun p hp => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hp
      exact absurd hp (Set.notMem_empty p)⟩
  have hf : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) (frame 0) :=
    ⟨(contMDiff_frame 0).continuous, FloerTheory.SphereCircleClasses.frame_ne_zero 0, fun p hp => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hp
      exact absurd hp (Set.notMem_empty p)⟩
  exact ⟨Manifold.VectorFieldClass.mk _ hr,
    Manifold.VectorFieldClass.mk (fun p : Space => -radialField p) hr.neg,
    Manifold.VectorFieldClass.mk (frame 0) hf,
    fun h => FloerTheory.SphereCircleClasses.not_homologous_neg (Quotient.exact h),
    fun h => FloerTheory.SphereCircleClasses.not_homologous_frame 0 (Quotient.exact h.symm),
    fun h => FloerTheory.SphereCircleClasses.not_homologous_neg_frame 0 (Quotient.exact h.symm)⟩

end SphereCircle

end BasedThreeManifold

namespace BasedDiffeomorphism

open BasedThreeManifold

variable {X X' X'' : BasedThreeManifold}

/-- Example: the identity. -/
def refl (X : BasedThreeManifold) : BasedDiffeomorphism X X where
  toDiffeomorph := Diffeomorph.refl (𝓡 3) X.carrier ∞
  preserves := Manifold.Orientation.Preserves.id X.orientation
  map_basepoint := rfl

/-- Based diffeomorphisms compose. -/
def trans (d : BasedDiffeomorphism X X') (e : BasedDiffeomorphism X' X'') :
    BasedDiffeomorphism X X'' where
  toDiffeomorph := d.toDiffeomorph.trans e.toDiffeomorph
  preserves := e.preserves.comp d.preserves
    (e.toDiffeomorph.contMDiff.mdifferentiable (by simp))
    (d.toDiffeomorph.contMDiff.mdifferentiable (by simp))
  map_basepoint := (congrArg e.toDiffeomorph d.map_basepoint).trans e.map_basepoint

/-- Based diffeomorphisms invert. -/
def symm (d : BasedDiffeomorphism X X') : BasedDiffeomorphism X' X where
  toDiffeomorph := d.toDiffeomorph.symm
  preserves := d.preserves.of_inverse d.toDiffeomorph.apply_symm_apply
    (d.toDiffeomorph.contMDiff.mdifferentiable (by simp))
    (d.toDiffeomorph.symm.contMDiff.mdifferentiable (by simp))
  map_basepoint := by rw [← d.map_basepoint, d.toDiffeomorph.symm_apply_apply]

/-- The identity is no based diffeomorphism onto the manifold with the opposite orientation. -/
theorem not_exists_id_reversed (X : BasedThreeManifold) :
    ¬ ∃ d : BasedDiffeomorphism X X.reversed, ∀ x, d x = x := by
  rintro ⟨d, hd⟩
  have h : X.orientation.Reverses X.orientation id :=
    (funext hd : (⇑d.toDiffeomorph : X.carrier → X.carrier) = id) ▸ d.preserves
  exact Module.Ray.ne_neg_self _ (congrArg
    (fun o : Manifold.Orientation (𝓡 3) X.carrier => o.toFun X.basepoint)
    (Manifold.Orientation.eq_of_preserves_id h))

/-- The identity is no based diffeomorphism onto the manifold with another point. -/
theorem not_exists_id_withPoint (X : BasedThreeManifold) {p : X.carrier} (hp : p ≠ X.basepoint) :
    ¬ ∃ d : BasedDiffeomorphism X (X.withPoint p), ∀ x, d x = x :=
  fun ⟨d, hd⟩ => hp (d.map_basepoint.symm.trans (hd _))

/-! ### Isotopy -/

/-- A based diffeomorphism is isotopic to itself. -/
theorem areIsotopic_refl (d : BasedDiffeomorphism X X') : AreIsotopic d d :=
  ⟨fun _ => d, d.toDiffeomorph.contMDiff.comp contMDiff_snd, fun _ => rfl, fun _ => rfl⟩

/-- Isotopy is symmetric. -/
theorem areIsotopic_symm {d d' : BasedDiffeomorphism X X'} (h : AreIsotopic d d') :
    AreIsotopic d' d := by
  obtain ⟨Ψ, hΨ, h0, h1⟩ := h
  refine ⟨fun t => Ψ (1 - t), ?_, fun x => ?_, fun x => ?_⟩
  · exact hΨ.comp ((ContDiff.contMDiff (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 1 - t)).comp
      contMDiff_fst |>.prodMk contMDiff_snd)
  · simp [h1]
  · simp [h0]

/-- An isotopy gives a homotopy through maps that carry chosen point to chosen point. -/
theorem exists_homotopy {d d' : BasedDiffeomorphism X X'} (h : AreIsotopic d d') :
    ∃ F : C(unitInterval × X.carrier, X'.carrier), (∀ x, F (0, x) = d x) ∧
      (∀ x, F (1, x) = d' x) ∧ ∀ t, F (t, X.basepoint) = X'.basepoint := by
  obtain ⟨Ψ, hΨ, h0, h1⟩ := h
  exact ⟨⟨fun p => Ψ p.1 p.2, hΨ.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩,
    h0, h1, fun t => (Ψ t).map_basepoint⟩

/-- A based self-diffeomorphism is a member of the group of the manifold with one marked point. -/
theorem toHomeomorph_mem (d : BasedDiffeomorphism X X) :
    d.toDiffeomorph.toHomeomorph ∈ Surface.diffeoGroup X.orientation {X.basepoint} := by
  refine ⟨⟨⟨d.toDiffeomorph.contMDiff, d.toDiffeomorph.symm.contMDiff, d.preserves⟩, ?_⟩, ?_⟩
  · intro x hx
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (Set.notMem_empty x)
  · show _ '' {X.basepoint} = _
    rw [Set.image_singleton]
    exact congrArg _ d.map_basepoint

/-- For self-maps isotopy is that of the mapping class group with one marked point. -/
theorem areIsotopic_iff_smoothIsotopicThrough (d d' : BasedDiffeomorphism X X) :
    AreIsotopic d d' ↔ Surface.SmoothIsotopicThrough (𝓡 3)
      (Surface.diffeoGroup X.orientation {X.basepoint}) d.toDiffeomorph.toHomeomorph
        d'.toDiffeomorph.toHomeomorph := by
  constructor
  · rintro ⟨Ψ, hΨ, h0, h1⟩
    exact ⟨fun t => (Ψ t).toDiffeomorph.toHomeomorph, fun t => toHomeomorph_mem _, hΨ,
      Homeomorph.ext h0, Homeomorph.ext h1⟩
  · rintro ⟨F, hF, hsm, h0, h1⟩
    have hpt : ∀ t, F t X.basepoint = X.basepoint := fun t =>
      Set.mem_singleton_iff.1 ((hF t).2.subset (Set.mem_image_of_mem _ rfl))
    exact ⟨fun t => ⟨⟨(F t).toEquiv, (hF t).1.1.1, (hF t).1.1.2.1⟩, (hF t).1.1.2.2, hpt t⟩, hsm,
      fun x => congrArg (fun f : X.carrier ≃ₜ X.carrier => f x) h0,
      fun x => congrArg (fun f : X.carrier ≃ₜ X.carrier => f x) h1⟩

/-- Being isotopic to the identity is lying in the subgroup by which the mapping class group
divides. -/
theorem isIsotopicToId_iff_mem (φ : BasedDiffeomorphism X X) :
    IsIsotopicToId φ ↔ (⟨φ.toDiffeomorph.toHomeomorph, toHomeomorph_mem φ⟩ :
      Surface.diffeoGroup X.orientation {X.basepoint}) ∈
        Surface.smoothIsotopicToOne X.orientation {X.basepoint} := by
  rw [Surface.mem_smoothIsotopicToOne]
  constructor
  · rintro ⟨i, hi, h⟩
    have h' := ((areIsotopic_iff_smoothIsotopicThrough i φ).1 h).symm
    rwa [show i.toDiffeomorph.toHomeomorph = 1 from Homeomorph.ext hi] at h'
  · intro h
    refine ⟨refl X, fun _ => rfl, (areIsotopic_iff_smoothIsotopicThrough _ φ).2 ?_⟩
    rw [show (refl X).toDiffeomorph.toHomeomorph = 1 from Homeomorph.ext fun _ => rfl]
    exact h.symm

/-- Isotopy is transitive on the self-maps. -/
theorem areIsotopic_trans {d d' d'' : BasedDiffeomorphism X X} (h : AreIsotopic d d')
    (h' : AreIsotopic d' d'') : AreIsotopic d d'' := by
  rw [areIsotopic_iff_smoothIsotopicThrough] at h h' ⊢
  exact h.trans h' d'.toDiffeomorph.symm.contMDiff

/-- The identity is isotopic to the identity. -/
theorem isIsotopicToId_refl (X : BasedThreeManifold) : IsIsotopicToId (refl X) :=
  ⟨refl X, fun _ => rfl, areIsotopic_refl _⟩

/-- The quarter turn, as a based diffeomorphism of the half-turn manifold. -/
def quarterTurn : BasedDiffeomorphism halfTurn halfTurn where
  toDiffeomorph := HalfTurnModel.quarterTurn
  preserves := HalfTurnModel.preserves_quarterTurn
  map_basepoint := HalfTurnModel.quarterTurn_origin

/-- Non-example: the quarter turn is not isotopic to the identity. -/
theorem not_areIsotopic_refl_quarterTurn : ¬ AreIsotopic (refl halfTurn) quarterTurn := by
  intro h
  obtain ⟨F, h0, h1, h2⟩ := exists_homotopy h
  exact HalfTurnModel.not_homotopic_rel_origin ⟨F, h0, h1, h2⟩

/-- Non-example: so it is not isotopic to any based map that is the identity. -/
theorem not_isIsotopicToId_quarterTurn : ¬ IsIsotopicToId quarterTurn := by
  rintro ⟨i, hi, h⟩
  obtain ⟨F, h0, h1, h2⟩ := exists_homotopy h
  exact HalfTurnModel.not_homotopic_rel_origin ⟨F, fun Q => (h0 Q).trans (hi Q), h1, h2⟩

/-- Non-example: the half turn is not isotopic to the identity. -/
theorem not_areIsotopic_refl_halfTurn :
    ¬ AreIsotopic (refl halfTurn) (quarterTurn.trans quarterTurn) := by
  intro h
  obtain ⟨F, h0, h1, h2⟩ := exists_homotopy h
  exact HalfTurnModel.not_homotopic_rel_origin_halfTurn ⟨F, h0, h1, h2⟩

/-- The chosen point must stay where it is at every time: the half turn is isotopic to the identity
in the mapping class group of the manifold without marked points. -/
theorem smoothIsotopicThrough_halfTurn :
    Surface.SmoothIsotopicThrough (𝓡 3) (Surface.diffeoGroup halfTurn.orientation ∅)
      (refl halfTurn).toDiffeomorph.toHomeomorph
        (quarterTurn.trans quarterTurn).toDiffeomorph.toHomeomorph := by
  refine ⟨fun t => (HalfTurnModel.slide t).toHomeomorph, fun t => ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩,
    HalfTurnModel.contMDiff_slide, Homeomorph.ext HalfTurnModel.slide_zero,
    Homeomorph.ext HalfTurnModel.slide_one⟩
  · exact (HalfTurnModel.slide t).contMDiff
  · exact (HalfTurnModel.slide t).symm.contMDiff
  · exact HalfTurnModel.preserves_slide t
  · intro x hx
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (Set.notMem_empty x)
  · exact Set.image_empty _

/-- A rotation of four-space that fixes the first two axes has positive determinant. -/
theorem det_rotLastTwo_pos (t : ℝ) :
    0 < LinearMap.det ((Manifold.rotLastTwo (Circle.exp t)).toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
  have h : ((Manifold.rotLastTwo (Circle.exp t)).toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      ((Manifold.rotLastTwo (Circle.exp (t / 2))).toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘ₗ
      ((Manifold.rotLastTwo (Circle.exp (t / 2))).toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
    refine LinearMap.ext fun x => ?_
    show Manifold.rotLastTwo (Circle.exp t) x = _
    rw [show t = t / 2 + t / 2 by ring, Circle.exp_add, Manifold.rotLastTwo_mul_apply]
    norm_num
  rw [h, LinearMap.det_comp]
  exact mul_self_pos.2 (LinearEquiv.isUnit_det' _).ne_zero

/-- The rotation by the angle `t` of the last two axes, as a based diffeomorphism of the sphere
with the chosen point on the first axis. -/
def rotation (t : ℝ) : BasedDiffeomorphism (sphere3 northPole) (sphere3 northPole) :=
  haveI := Manifold.fact_finrank_euclideanSpace_succ 3
  { toDiffeomorph :=
      { toEquiv := Manifold.sphereEquiv (Manifold.rotLastTwo (Circle.exp t))
        contMDiff_toFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top
        contMDiff_invFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top }
    preserves := (Manifold.preserves_sphereEquiv_iff 3 _).2 (det_rotLastTwo_pos t)
    map_basepoint := Subtype.ext (Manifold.rotLastTwo_apply_of_eq_zero _ (by simp [sphere3,
      northPole]) (by simp [sphere3, northPole])) }

/-- The real part of a point of the unit circle given by its angle. -/
theorem re_circleExp (a : ℝ) : (Circle.exp a : ℂ).re = Real.cos a := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of a point of the unit circle given by its angle. -/
theorem im_circleExp (a : ℝ) : (Circle.exp a : ℂ).im = Real.sin a := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The rotations depend smoothly on time and point. -/
theorem contDiff_rotation (θ : ℝ) : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) =>
    Manifold.rotLastTwo (Circle.exp (p.1 * θ)) p.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [-Circle.coe_exp, re_circleExp, im_circleExp] <;> fun_prop

/-- The rotations of the sphere depend smoothly on time and point. -/
theorem contMDiff_rotation (θ : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        Manifold.sphereEquiv (Manifold.rotLastTwo (Circle.exp (p.1 * θ))) p.2 := by
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  have h := (contDiff_rotation θ).contMDiff.comp (contMDiff_fst.prodMk_space
    ((contMDiff_coe_sphere (n := 3) (E := EuclideanSpace ℝ (Fin 4)) (m := ∞)).comp
      (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (M := ℝ))))
  exact h.codRestrict_sphere _

/-- Example: a rotation about the chosen point is isotopic to the identity. -/
theorem isIsotopicToId_rotation (θ : ℝ) : IsIsotopicToId (rotation θ) := by
  refine ⟨rotation 0, fun x => Subtype.ext ?_, fun s => rotation (s * θ), contMDiff_rotation θ,
    fun x => ?_, fun x => ?_⟩
  · show Manifold.rotLastTwo (Circle.exp 0) x.1 = x.1
    rw [Circle.exp_zero, Manifold.rotLastTwo_one_apply]
  · show rotation (0 * θ) x = rotation 0 x
    rw [zero_mul]
  · show rotation (1 * θ) x = rotation θ x
    rw [one_mul]

/-- A half turn about the chosen point is not the identity map, but is isotopic to it. -/
theorem exists_isIsotopicToId_ne :
    ∃ φ : BasedDiffeomorphism (sphere3 northPole) (sphere3 northPole),
      IsIsotopicToId φ ∧ ∃ x, φ x ≠ x := by
  refine ⟨rotation Real.pi, isIsotopicToId_rotation _, ⟨EuclideanSpace.single 2 1, by simp⟩,
    fun h => ?_⟩
  have h2 : Manifold.rotLastTwo (Circle.exp Real.pi) (EuclideanSpace.single 2 1) 2 =
      (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 4)) 2 :=
    congrArg (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (q : EuclideanSpace ℝ (Fin 4)) 2) h
  simp [-Circle.coe_exp, re_circleExp] at h2
  norm_num at h2

/-! ### Images of `Spin^c` structures -/

/-- The identity carries a structure to itself only. -/
theorem eq_of_pushesForward_refl {s s' : Manifold.VectorFieldClass (𝓡 3) X.carrier}
    (h : PushesForward (refl X) s s') : s' = s := by
  obtain ⟨u, hu, u', hu', rfl, rfl, heq⟩ := h
  obtain rfl : u' = u := funext fun q => by
    have h := heq q
    erw [mfderiv_id] at h
    exact h
  rfl

/-- Every structure has an image. -/
theorem exists_pushesForward (d : BasedDiffeomorphism X X')
    (s : Manifold.VectorFieldClass (𝓡 3) X.carrier) :
    ∃ s', PushesForward d s s' := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quotient.exists_rep s
  let e := d.toDiffeomorph
  let u' : ∀ q : X'.carrier, TangentSpace (𝓡 3) q :=
    fun q => mfderiv (𝓡 3) (𝓡 3) e (e.symm q) (u (e.symm q))
  have hc : Continuous fun q : X'.carrier =>
      (⟨q, u' q⟩ : TangentBundle (𝓡 3) X'.carrier) := by
    have h := (e.contMDiff.continuous_tangentMap (by simp)).comp
      (hu.1.comp e.symm.continuous)
    refine h.congr fun q => ?_
    show (⟨e (e.symm q), u' q⟩ : TangentBundle (𝓡 3) X'.carrier) = ⟨q, u' q⟩
    rw [e.apply_symm_apply]
  have hne : ∀ q, u' q ≠ 0 := fun q hq => by
    refine hu.2.1 (e.symm q) ?_
    refine (e.mfderivToContinuousLinearEquiv (by simp) (e.symm q)).map_eq_zero_iff.1 ?_
    exact hq
  have hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u' :=
    ⟨hc, hne, fun q hq => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hq
      exact absurd hq (Set.notMem_empty q)⟩
  refine ⟨_, u, hu, u', hu', rfl, rfl, fun q => ?_⟩
  show u' (e q) = mfderiv (𝓡 3) (𝓡 3) e q (u q)
  exact congrArg (fun p : X.carrier =>
    (mfderiv (𝓡 3) (𝓡 3) e p (u p) : EuclideanSpace ℝ (Fin 3))) (e.symm_apply_apply q)

/-- The inverse carries the image back to the structure. -/
theorem pushesForward_symm {d : BasedDiffeomorphism X X'}
    {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
    {s' : Manifold.VectorFieldClass (𝓡 3) X'.carrier} (h : PushesForward d s s') :
    PushesForward d.symm s' s := by
  obtain ⟨u, hu, u', hu', rfl, rfl, heq⟩ := h
  refine ⟨u', hu', u, hu, rfl, rfl, fun q => ?_⟩
  have hd : ∀ (p : X.carrier) (v : TangentSpace (𝓡 3) p),
      (mfderiv (𝓡 3) (𝓡 3) d.toDiffeomorph.symm (d.toDiffeomorph p)
        (mfderiv (𝓡 3) (𝓡 3) d.toDiffeomorph p v) : EuclideanSpace ℝ (Fin 3)) = v := fun p v => by
    have h := mfderiv_comp_apply p
      ((d.toDiffeomorph.symm.contMDiff.mdifferentiable (by simp)) _)
      ((d.toDiffeomorph.contMDiff.mdifferentiable (by simp)) _) v
    rw [show ⇑d.toDiffeomorph.symm ∘ ⇑d.toDiffeomorph = id from
      funext d.toDiffeomorph.symm_apply_apply] at h
    erw [mfderiv_id] at h
    exact h.symm
  obtain ⟨p, rfl⟩ := d.toDiffeomorph.surjective q
  show u (d.toDiffeomorph.symm (d.toDiffeomorph p)) =
    mfderiv (𝓡 3) (𝓡 3) d.toDiffeomorph.symm (d.toDiffeomorph p) (u' (d.toDiffeomorph p))
  erw [heq p]
  exact (congrArg (fun r : X.carrier => (u r : EuclideanSpace ℝ (Fin 3)))
    (d.toDiffeomorph.symm_apply_apply p)).trans (hd p (u p)).symm

/-- A structure has at most one image: homologous fields are carried to homologous fields. -/
theorem eq_of_pushesForward {d : BasedDiffeomorphism X X'}
    {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
    {s' s'' : Manifold.VectorFieldClass (𝓡 3) X'.carrier}
    (h : PushesForward d s s') (h' : PushesForward d s s'') : s' = s'' := by
  obtain ⟨u, hu, u', hu', rfl, rfl, heq⟩ := h
  obtain ⟨v, hv, v', hv', hvu, rfl, heq'⟩ := h'
  exact Quotient.sound
    (SmoothEulerStructure.Homologous.map_diffeomorph d.toDiffeomorph heq heq'
      (Quotient.exact hvu).symm)

/-- The images make a bijection between the structures of the two manifolds. -/
theorem existsUnique_pushesForward_preimage (d : BasedDiffeomorphism X X')
    (s' : Manifold.VectorFieldClass (𝓡 3) X'.carrier) : ∃! s, PushesForward d s s' := by
  obtain ⟨s, h⟩ := exists_pushesForward d.symm s'
  obtain ⟨t, ht⟩ := exists_pushesForward d s
  have key : ∀ {a b}, PushesForward d a b → PushesForward d.symm b a :=
    fun h => pushesForward_symm h
  have : t = s' := eq_of_pushesForward (d := d) ht (pushesForward_symm h)
  exact ⟨s, this ▸ ht, fun a ha => eq_of_pushesForward (key ha) h⟩

/-- The identity of the sphere carries some structure to itself. -/
theorem exists_pushesForward_refl_sphere :
    ∃ s : Manifold.VectorFieldClass (𝓡 3) (sphere3 northPole).carrier,
      PushesForward (refl (sphere3 northPole)) s s := by
  obtain ⟨s', h⟩ := exists_pushesForward (refl (sphere3 northPole))
    (Manifold.VectorFieldClass.mk _ Manifold3.isRelativeVectorField_quatFrame_single)
  exact ⟨_, eq_of_pushesForward_refl h ▸ h⟩

/-- The chosen points play no part in the image of a structure: it is carried by the underlying
diffeomorphism, and by every based diffeomorphism with the same underlying one. -/
theorem pushesForward_iff_isCarriedBy (d : BasedDiffeomorphism X X')
    (s : Manifold.VectorFieldClass (𝓡 3) X.carrier)
    (s' : Manifold.VectorFieldClass (𝓡 3) X'.carrier) :
    PushesForward d s s' ↔ IsCarriedBy d.toDiffeomorph s s' :=
  Iff.rfl

section Fixed

variable {X : BasedThreeManifold}

/-- A diffeomorphism isotopic to the identity carries every structure to itself and to no other. -/
theorem pushesForward_iff_of_isIsotopicToId {φ : BasedDiffeomorphism X X} (h : IsIsotopicToId φ)
    (s s' : X.SpinClass) : PushesForward φ s s' ↔ s' = s := by
  obtain ⟨i, hi, hiso⟩ := h
  obtain rfl : i = BasedDiffeomorphism.id X := ext hi
  have hs := hiso.pushesForward (pushesForward_id s)
  exact ⟨fun h' => eq_of_pushesForward h' hs, fun h' => h' ▸ hs⟩

/-- Example: the half turn of the sphere about the chosen point, which is not the identity,
carries a structure to itself. -/
theorem exists_pushesForward_rotation :
    ∃ s, PushesForward (rotation Real.pi) s s ∧ ∃ x, rotation Real.pi x ≠ x := by
  refine ⟨Manifold.VectorFieldClass.mk _ Manifold3.isRelativeVectorField_quatFrame_single,
    (pushesForward_iff_of_isIsotopicToId (isIsotopicToId_rotation _) _ _).2 rfl, ?_⟩
  refine ⟨⟨EuclideanSpace.single 2 1, by simp⟩, fun h => ?_⟩
  have h2 : Manifold.rotLastTwo (Circle.exp Real.pi) (EuclideanSpace.single 2 1) 2 =
      (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 4)) 2 :=
    congrArg (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (q : EuclideanSpace ℝ (Fin 4)) 2) h
  simp [-Circle.coe_exp, re_circleExp] at h2
  norm_num at h2

end Fixed

section Moved

open HeegaardFloer.SphereCircleModel

attribute [local instance] HeegaardFloer.SphereCircleModel.fact_finrank
  HeegaardFloer.SphereCircleModel.chartedSpace HeegaardFloer.SphereCircleModel.isManifold

/-- The symmetry of the product of the sphere and the circle that reflects the sphere and inverts
the circle, as a map of the based manifold. -/
def sphereCircleSwap : BasedDiffeomorphism sphereCircle sphereCircle where
  toDiffeomorph := FloerTheory.SphereCircleSwap.swap
  preserves := FloerTheory.SphereCircleSwap.preserves_swap
  map_basepoint := FloerTheory.SphereCircleSwap.swap_apply_single _

/-- Example: the symmetry carries the class of the radial field to that of the opposite field, not
to itself, so it is not isotopic to the identity. -/
theorem exists_pushesForward_ne :
    ∃ s s' : sphereCircle.SpinClass, s ≠ s' ∧ PushesForward sphereCircleSwap s s' ∧
      ¬ PushesForward sphereCircleSwap s s ∧ ¬ IsIsotopicToId sphereCircleSwap := by
  have hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) radialField :=
    ⟨contMDiff_radialField.continuous, radialField_ne_zero, fun p hp => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hp
      exact absurd hp (Set.notMem_empty p)⟩
  have hp : PushesForward sphereCircleSwap (Manifold.VectorFieldClass.mk radialField hu)
      (Manifold.VectorFieldClass.mk (fun p : Space => -radialField p) hu.neg) :=
    ⟨radialField, hu, _, hu.neg, rfl, rfl,
      fun p => (FloerTheory.SphereCircleSwap.mfderiv_swap_radialField p).symm⟩
  have hne : Manifold.VectorFieldClass.mk radialField hu ≠
      Manifold.VectorFieldClass.mk (fun p : Space => -radialField p) hu.neg :=
    fun h => FloerTheory.SphereCircleClasses.not_homologous_neg (Quotient.exact h)
  exact ⟨_, _, hne, hp, fun h => hne (eq_of_pushesForward h hp),
    fun h => hne ((pushesForward_iff_of_isIsotopicToId h _ _).1 hp).symm⟩

end Moved

end BasedDiffeomorphism

end FloerAnalysis

end
