/-
Tests for meridians and values on meridians of a surgery.
-/
import Canon.Kirby.Surgery.Sanity
import Canon.Kirby.SurgeryMeridian
import Canon.Kirby.SurgeryMeridian.Witnesses
import Canon.Kirby.SurgeryMeridian.Witnesses.MeridianFrames
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Kirby.SurgeryMeridianLinking
import Canon.Lemmas.Kirby.SurgerySolidTorus
import Canon.Lemmas.Knot.LinkingAngle
import Canon.Lemmas.Knot.MeridianPair
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Manifold.GeneralisedSpinStructure.Sanity
import Canon.WRT.Pair

/-!
# Tests for the meridians of a surgery

* The data of an exterior are those of surgery: a manifold is a result of surgery exactly when it
  has them, and they agree with `WRT.IsSurgeryOnTori`; the tube determines the framing.  The
  3-sphere has them for the empty link and Euclidean space for no link.
* The gluing: the exterior is embedded, every parallel on the boundary of the tube bounds an
  embedded disc in the manifold, the exterior and these discs cover it, and it is compact,
  connected and Hausdorff.
* The great circle: framing `0` gives an exterior in `S¹ × S²` and none in the 3-sphere, framing
  `±1` one in the 3-sphere; framing `-4` gives one in the lens space `L(4, 1)` with the orientation
  from the sphere, none with the opposite one, and framing `4` none with the first.
* The radius is immaterial: values are the same on the meridian of every radius above one.
* The positive meridian stays outside the closed tube; for the standard tubes of the great circle
  it runs counterclockwise, so it links the circle positively.
* A class has exactly one value on a meridian whose image is a loop at the base point's component,
  multiplicative in the class and `1` for the trivial class, and none when there is no such loop.
* Twisting a structure by a class multiplies the values; the linking angle around the great
  circle gives a class with the value `-1`.
* Read through the identity of the sphere, the structure of the sphere has the meridian value
  `1` on every component, and no other; through a constant map it has none.
* Direction, with coefficients in `ℤ`, where a value differs from its inverse: the linking class
  has the value `1` on the meridian of the great circle and `-1` on that of the reversed circle,
  and the trivial `(ℤ, 0)`-structure of the complement, twisted by it, has the value `1` only.
* Reversing a component inverts the values of structures on its meridian.
* The linking equations on the great circle: with framing `0` a class of `S¹ × S²` has the value
  `-1`; with framing `1` every class of the sphere has the value `1`, and its spin structure has
  the value `-1` and no other, as the characteristic equation `1 · s = 1` asks.
-/

noncomputable section

namespace Kirby.SurgeryMeridianSanity

open scoped Manifold ContDiff
open Metric Manifold3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

section Exterior

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- Surgery is the existence of the data of an exterior. -/
theorem isSurgery_iff_exists_isSurgeryExterior :
    IsSurgery L M o ↔ IsManifold I ∞ M ∧ ∃ T g, IsSurgeryExterior L T M o g := by
  constructor
  · rintro ⟨hM, T, hT, h, g, hg, hs, ho⟩
    exact ⟨hM, T, g, hT, ⟨h, hg⟩, hs, ho⟩
  · rintro ⟨hM, T, g, hT, ⟨h, hg⟩, hs, ho⟩
    exact ⟨hM, T, hT, h, g, hg, hs, ho⟩

/-- The data of an exterior are framings read on the tube and surgery on its solid tori. -/
theorem isSurgeryExterior_iff_isSurgeryOnTori (T : Knot.Tube L.toLink)
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) :
    IsSurgeryExterior L T M o g ↔
      (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
        WRT.IsSurgeryOnTori (fun i => T i) M o g := by
  constructor
  · rintro ⟨hT, ⟨h, hg⟩, hs, ho⟩
    exact ⟨hT, h, hg, hs, ho⟩
  · rintro ⟨hT, h, hg, hs, ho⟩
    exact ⟨hT, ⟨h, hg⟩, hs, ho⟩

/-- The tube of an exterior determines the framing. -/
theorem framing_eq {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {f f' : Fin n → ℤ} {T : Knot.Tube L'} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (h : IsSurgeryExterior (⟨L', f⟩ : Knot.IntFramedLink _ _ n) T M o g)
    (h' : IsSurgeryExterior (⟨L', f'⟩ : Knot.IntFramedLink _ _ n) T M o g) : f = f' :=
  funext fun i => (h.1 i).symm.trans (h'.1 i)

/-- A manifold with the data of an exterior is compact, connected and Hausdorff. -/
theorem compact_connected_t2_of_isSurgeryExterior {T : Knot.Tube L.toLink}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (h : IsSurgeryExterior L T M o g) :
    CompactSpace M ∧ ConnectedSpace M ∧ T2Space M := by
  have ht := h.t2Space
  obtain ⟨-, ⟨e, -⟩, -, -⟩ := h
  have := Trace.compactSpace_boundary_attachingMap T
  have := Trace.connectedSpace_boundary_attachingMap T
  exact ⟨e.symm.compactSpace,
    e.symm.surjective.connectedSpace e.symm.continuous, ht⟩

/-- The exterior of the open tube is embedded by `g`. -/
theorem injOn_continuousOn_exterior {T : Knot.Tube L.toLink}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (h : IsSurgeryExterior L T M o g) :
    Set.InjOn g T.openTubeᶜ ∧ ContinuousOn g T.openTubeᶜ := by
  refine ⟨fun x hx y hy hxy => ?_, ?_⟩
  · obtain ⟨-, ⟨e, he⟩, -, -⟩ := h
    have h2 : Trace.ball (attachingMap T) ⟨x, sphere_subset_closedBall x.2⟩ =
        Trace.ball (attachingMap T) ⟨y, sphere_subset_closedBall y.2⟩ := by
      rw [← he x hx, ← he y hy, hxy]
    exact Subtype.ext (congrArg Subtype.val (Trace.ball_injective _ h2) :)
  · exact h.continuousOn_exterior.mono (fun x hx => hx)

/-- Each solid torus is replaced by one in which the parallels, and not the meridians, bound
discs: on the boundary of the tube the circle `v ↦ T i (arg v, z)`, with `z` fixed, is the
boundary of an embedded closed disc of the manifold. -/
theorem exists_disc_parallel {T : Knot.Tube L.toLink}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (h : IsSurgeryExterior L T M o g)
    (i : Fin n) (z : Circle) :
    ∃ d : C(closedBall (0 : ℂ) 1, M), Function.Injective d ∧
      ∀ v : Circle, d ⟨v, mem_closedBall_zero_iff.2 v.norm_coe.le⟩ =
        g (T i (Complex.arg (v : ℂ), (z : ℂ))) := by
  obtain ⟨Ψ, hinj, -, -, -, hval⟩ := h.exists_solidTori
  let j : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 2) :=
    ⟨fun a => ⟨a, closedBall_subset_closedBall one_le_two a.2⟩, by fun_prop⟩
  refine ⟨⟨fun a => Ψ i (z, j a), by fun_prop⟩, fun a b hab => ?_, fun v => ?_⟩
  · exact Subtype.ext (congrArg (fun c => ((c.2 : closedBall (0 : ℂ) 2) : ℂ)) (hinj i hab) :)
  · simpa using hval i z v (j ⟨v, mem_closedBall_zero_iff.2 v.norm_coe.le⟩) 1 le_rfl (by simp [j])

/-- Every point of the manifold comes from the exterior or from one of the new solid tori. -/
theorem mem_exterior_or_solidTorus {T : Knot.Tube L.toLink}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (h : IsSurgeryExterior L T M o g) :
    ∃ Ψ : Fin n → C(Circle × closedBall (0 : ℂ) 2, M),
      (∀ i, Function.Injective (Ψ i)) ∧
        ∀ x, x ∈ g '' T.exterior ∨ ∃ i, x ∈ Set.range (Ψ i) := by
  obtain ⟨Ψ, hinj, -, hcov, -, -⟩ := h.exists_solidTori
  exact ⟨Ψ, hinj, fun x =>
    (hcov x).imp (fun hx => interior_subset hx) fun ⟨i, hi⟩ => ⟨i, interior_subset hi⟩⟩

end Exterior

/-- Example.  The 3-sphere is the exterior of the empty link with the handles, of which there are
none. -/
theorem exists_isSurgeryExterior_sphere
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    ∃ T g, IsSurgeryExterior L T (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) g :=
  (isSurgery_iff_exists_isSurgeryExterior.1 (Kirby.isSurgery_sphere_of_fin_zero L)).2

/-- Euclidean space has the data for no framed link. -/
theorem not_isSurgeryExterior_euclideanSpace {n : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (T : Knot.Tube L.toLink) (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3)) :
    ¬ IsSurgeryExterior L T (EuclideanSpace ℝ (Fin 3)) o g := fun h =>
  have := NormedSpace.noncompactSpace ℝ (EuclideanSpace ℝ (Fin 3))
  Kirby.not_isSurgery_of_noncompactSpace
    (isSurgery_iff_exists_isSurgeryExterior.2 ⟨inferInstance, T, g, h⟩)

/-- Value.  The great circle with framing `0` has its exterior in `S¹ × S²`, with any
orientation, and none in the 3-sphere. -/
theorem exists_isSurgeryExterior_greatCircle_zero
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    (∃ T g, IsSurgeryExterior ⟨Knot.SphereTube.greatCircle, fun _ => 0⟩ T
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o g) ∧
      ∀ (o' : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) T g,
        ¬ IsSurgeryExterior ⟨Knot.SphereTube.greatCircle, fun _ => 0⟩ T
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) o' g :=
  ⟨(isSurgery_iff_exists_isSurgeryExterior.1 (Kirby.isSurgery_greatCircle_zero o)).2,
    fun o' T g h => Kirby.not_isSurgery_greatCircle_zero_sphere o'
      (isSurgery_iff_exists_isSurgeryExterior.2 ⟨inferInstance, T, g, h⟩)⟩

/-- The great circle with framing `0` has no exterior in the 3-sphere with its orientation. -/
theorem not_isSurgeryExterior_greatCircle_zero_sphere : ∀ T g,
    ¬ IsSurgeryExterior ⟨Knot.SphereTube.greatCircle, fun _ => 0⟩ T
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) g :=
  fun T g h => Kirby.not_isSurgery_greatCircle_zero_sphere _
    (isSurgery_iff_exists_isSurgeryExterior.2 ⟨inferInstance, T, g, h⟩)

/-- Value.  The great circle with framing `1` or `-1` has its exterior in the 3-sphere. -/
theorem exists_isSurgeryExterior_greatCircle {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∃ T g, IsSurgeryExterior ⟨Knot.SphereTube.greatCircle, fun _ => ε⟩ T
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) g :=
  (isSurgery_iff_exists_isSurgeryExterior.1 (Kirby.isSurgery_greatCircle hε)).2

/-- Value.  The great circle with framing `-4` has its exterior in the lens space `L(4, 1)` with
the orientation that comes from the 3-sphere. -/
theorem exists_isSurgeryExterior_lens :
    ∃ T g, IsSurgeryExterior ⟨Knot.SphereTube.greatCircle, fun _ => -4⟩ T
      (SphereQuotient Quaternion.quarterSubgroup)
      (SphereQuotient.orientation Quaternion.quarterSubgroup) g :=
  (isSurgery_iff_exists_isSurgeryExterior.1
    Kirby.SurgerySanity.isSurgery_greatCircle_neg_four_lens).2

/-- The orientation is that of the sphere: with the opposite one there is no exterior. -/
theorem not_isSurgeryExterior_lens_neg : ∀ T g,
    ¬ IsSurgeryExterior ⟨Knot.SphereTube.greatCircle, fun _ => -4⟩ T
      (SphereQuotient Quaternion.quarterSubgroup)
      (-SphereQuotient.orientation Quaternion.quarterSubgroup) g :=
  fun T g h => Kirby.SurgerySanity.not_isSurgery_greatCircle_neg_four_lens_neg
    (isSurgery_iff_exists_isSurgeryExterior.2 ⟨inferInstance, T, g, h⟩)

/-- The sign of the framing is the linking number: with framing `4` there is no exterior with the
orientation from the sphere. -/
theorem not_isSurgeryExterior_four_lens : ∀ T g,
    ¬ IsSurgeryExterior ⟨Knot.SphereTube.greatCircle, fun _ => 4⟩ T
      (SphereQuotient Quaternion.quarterSubgroup)
      (SphereQuotient.orientation Quaternion.quarterSubgroup) g :=
  fun T g h => Kirby.SurgerySanity.not_isSurgery_greatCircle_four_lens
    (isSurgery_iff_exists_isSurgeryExterior.2 ⟨inferInstance, T, g, h⟩)

/-- In the presentations of the 3-sphere the tube determines the framing. -/
theorem framing_eq_sphere : ∀ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (f f' : Fin n → ℤ)
    (T : Knot.Tube L) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsSurgeryExterior (⟨L, f⟩ : Knot.IntFramedLink _ _ n) T
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) g →
      IsSurgeryExterior (⟨L, f'⟩ : Knot.IntFramedLink _ _ n) T
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) g → f = f' :=
  fun _ _ _ _ _ _ h h' => framing_eq h h'

section Meridian

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- Conjugating the disc coordinate of the parametrisation, which reverses its orientation, does
not change the positive meridian. -/
theorem positiveMeridian_conjOn : ∀ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (T : Knot.Tube L) (i : Fin n) (z : Circle),
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
        (Manifold.sphereOrientation 3) (T i) →
        (T.conjOn fun _ => true).positiveMeridian i z = T.positiveMeridian i z := by
  intro n L T i z hT
  have hn : - -Manifold.sphereOrientation 3 = Manifold.sphereOrientation 3 :=
    (fun o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
      show - -o = o by
        obtain ⟨f, hf⟩ := o
        show Manifold.Orientation.mk _ _ = _
        congr 1
        exact funext fun x => neg_neg (f x)) _
  have h1 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves (-Manifold.sphereOrientation 3)
      ((T.conjOn fun _ => true) i) := T.preserves_comp_discConj i (by rw [hn]; exact hT)
  have h2 := Knot.Tube.not_preserves_neg _ i h1
  rw [hn] at h2
  simp only [Knot.Tube.positiveMeridian, ContinuousMap.coe_mk, if_pos hT, if_neg h2,
    Knot.Tube.conjOn_apply]
  simp [Knot.Tube.discConjIf, map_ofNat]

/-- Value.  For the standard tubes of the great circle the positive meridian runs counterclockwise
in the disc coordinate; such a circle has linking number `1` with the great circle. -/
theorem positiveMeridian_greatCircle : ∀ (k : ℤ) (z : Circle),
    (Knot.SphereTube.tube k).positiveMeridian 0 z = Knot.SphereTube.tube k 0 (0, 2 * (z : ℂ)) ∧
      ((Knot.SphereTube.tube k).meridianPair 0).sphereLinkingNumber 0 1 = 1 :=
  fun k _ => ⟨if_pos (Knot.SphereTube.preservesOrientation_tube k 0),
    Knot.SphereTube.sphereLinkingNumber_meridianPair_tube k⟩

/-- The positive meridian stays outside the closed tube. -/
theorem positiveMeridian_notMem_closedTube (T : Knot.Tube L) (i : Fin n) (z : Circle) :
    T.positiveMeridian i z ∉ T.closedTube := by
  have key : ∀ w : ℂ, ‖w‖ = 2 → T i (0, w) ∉ T.closedTube := by
    intro w hw hm
    obtain ⟨j, ⟨t, v⟩, ⟨-, hv⟩, he⟩ := Set.mem_iUnion.1 hm
    rw [mem_closedBall_zero_iff, (T.injective he).2.1, hw] at hv
    norm_num at hv
  simp only [Knot.Tube.positiveMeridian, ContinuousMap.coe_mk]
  split_ifs <;> exact key _ (by simp [Circle.norm_coe])

variable {M : Type*} [TopologicalSpace M] {x₀ : M} {G : Type*} [CommGroup G]

/-- A class has at most one value on a meridian. -/
theorem isMeridianClassValue_unique (h : FundamentalGroup M x₀ →* G)
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (T : Knot.Tube L) (i : Fin n) {a b : G}
    (ha : IsMeridianClassValue h g T i a) (hb : IsMeridianClassValue h g T i b) : a = b := by
  obtain ⟨γ, u, hγ, hu, rfl⟩ := ha
  obtain ⟨γ', u', hγ', hu', rfl⟩ := hb
  obtain rfl : γ' = γ := ContinuousMap.ext fun z => (hγ' z).trans (hγ z).symm
  exact hu.map_eq h hu'

/-- The radius is immaterial: under a map of the exterior that is smooth there and preserves
orientation, values of classes and of structures are those read on any curve to which the positive
meridian is homotopic in the exterior, so on the meridian of every radius greater than one. -/
theorem exists_radius_homotopy_and_values (T : Knot.Tube L) (i : Fin n) {r : ℝ} (hr : 1 < r) :
    ∃ K : C(unitInterval × Circle, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ z, ∃ w : ℂ, ‖w‖ = r ∧ K (1, z) = T i (0, w)) ∧
      (∀ (h : FundamentalGroup M x₀ →* G) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (a : G),
        ContinuousOn g T.closedTubeᶜ →
          ((∃ (γ : C(Circle, M)) (u : FundamentalGroup M x₀), (∀ z, γ z = g (K (1, z))) ∧
              FundamentalGroup.RepresentsLoop u γ ∧ h u = a) ↔
            IsMeridianClassValue h g T i a)) ∧
      ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
        [IsManifold (𝓡 3) 1 N] [ConnectedSpace N] (o : Manifold.Orientation (𝓡 3) N)
        (p₀ : Manifold.OrientedFrameBundle o) (c : G)
        (σ : Manifold.GeneralisedSpinStructure o p₀ c)
        (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N) (a : G),
        ContMDiffOn (𝓡 3) (𝓡 3) 1 g T.closedTubeᶜ →
        (∀ x, x ∉ T.closedTube → (Manifold.sphereOrientation 3).PreservesAt o g x) →
        σ.IsMeridianValue g T i a →
        ∀ (q₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3))
          (σ₀ : FundamentalGroup (Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3)) q₀
            →* G), Manifold.IsGeneralisedSpinClass c σ₀ →
          ∀ γ γ', (∀ z, (γ z).1.1 = K (1, z)) →
            Manifold.OrientedFrameBundle.IsImageLoop g γ (γ' : C(Circle,
              Manifold.OrientedFrameBundle o)) →
            ∀ u u', FundamentalGroup.RepresentsLoop (x₀ := q₀) u γ →
              FundamentalGroup.RepresentsLoop (x₀ := p₀) u' γ' → σ.1 u' = a * σ₀ u := by
  obtain ⟨c, -, hc⟩ := T.exists_conjOn_positiveMeridian
  let ρ : unitInterval → ℝ := fun s => (1 - (s : ℝ)) * 2 + (s : ℝ) * r
  have hρ : ∀ s, 1 < ρ s := fun s => by
    have : 0 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 1 := ⟨s.2.1, s.2.2⟩
    show 1 < (1 - (s : ℝ)) * 2 + (s : ℝ) * r
    rcases eq_or_lt_of_le this.1 with h | h
    · rw [← h]; norm_num
    · nlinarith
  let K : C(unitInterval × Circle, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨fun p => T.conjOn c i (0, ((ρ p.1 : ℝ) : ℂ) * (p.2 : ℂ)),
      ((T.conjOn c).contMDiff i).continuous.comp (by fun_prop)⟩
  have h0 : ∀ z, K (0, z) = T.positiveMeridian i z := fun z => by simp [K, ρ, hc]
  have hw : ∀ p : unitInterval × Circle,
      ∃ w : ℂ, ‖w‖ = ρ p.1 ∧ K p = T i (0, w) := fun p => by
    have hn : ‖((ρ p.1 : ℝ) : ℂ) * (p.2 : ℂ)‖ = ρ p.1 := by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
        abs_of_pos (zero_lt_one.trans (hρ p.1))]
    cases hb : c i
    · exact ⟨_, hn, by simp [K, Knot.Tube.conjOn_apply, hb, Knot.Tube.discConjIf]⟩
    · exact ⟨(starRingEnd ℂ) _, (RCLike.norm_conj _).trans hn,
        by simp [K, Knot.Tube.conjOn_apply, hb, Knot.Tube.discConjIf]⟩
  have hK : ∀ p, K p ∉ T.closedTube := fun p => by
    obtain ⟨w, hn, he⟩ := hw p
    exact he ▸ T.apply_notMem_closedTube_of_one_lt i (hn ▸ hρ p.1)
  refine ⟨K, fun z => ?_, fun h g a hg => isMeridianClassValue_iff_of_homotopy h hg K h0 hK, ?_⟩
  · obtain ⟨w, hn, he⟩ := hw (1, z)
    exact ⟨w, by simpa [ρ] using hn, he⟩
  · intro N _ _ _ _ o p₀ d σ g a hg ho ha q₀ σ₀ hσ₀ γ γ' hγ hi u u' hu hu'
    exact ((σ.isMeridianValue_iff_of_homotopy hg ho K h0 hK).2 ha).2 q₀ σ₀ hσ₀ γ γ' hγ hi u u'
      hu hu'

/-- A class has a value on every meridian. -/
theorem exists_isMeridianClassValue [PathConnectedSpace M] (h : FundamentalGroup M x₀ →* G)
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (T : Knot.Tube L)
    (hg : ContinuousOn g T.closedTubeᶜ) (i : Fin n) : ∃ a, IsMeridianClassValue h g T i a := by
  let γ : C(Circle, M) := ⟨fun z => g (T.positiveMeridian i z),
    hg.comp_continuous (T.positiveMeridian i).continuous
      (positiveMeridian_notMem_closedTube T i)⟩
  obtain ⟨u, hu⟩ := FundamentalGroup.exists_representsLoop x₀ γ
  exact ⟨h u, γ, u, fun _ => rfl, hu, rfl⟩

/-- The trivial class has the value `1` where classes have values, and values multiply. -/
theorem isMeridianClassValue_one_and_mul
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (T : Knot.Tube L) (i : Fin n) :
    (∀ (h : FundamentalGroup M x₀ →* G) (a : G), IsMeridianClassValue h g T i a →
        IsMeridianClassValue (1 : FundamentalGroup M x₀ →* G) g T i 1) ∧
      ∀ (h h' : FundamentalGroup M x₀ →* G) (a b : G), IsMeridianClassValue h g T i a →
        IsMeridianClassValue h' g T i b → IsMeridianClassValue (h * h') g T i (a * b) := by
  refine ⟨fun h a ⟨γ, u, hγ, hu, _⟩ => ⟨γ, u, hγ, hu, rfl⟩, ?_⟩
  rintro h h' a b ⟨γ, u, hγ, hu, rfl⟩ ⟨γ', u', hγ', hu', rfl⟩
  obtain rfl : γ' = γ := ContinuousMap.ext fun z => (hγ' z).trans (hγ z).symm
  exact ⟨γ', u, hγ', hu, by rw [MonoidHom.mul_apply, hu.map_eq h' hu']⟩

/-- When the image of the meridian lies off the component of the base point there is no value. -/
theorem not_isMeridianClassValue_off_component : ∀ (T : Knot.Tube Knot.SphereTube.greatCircle)
    (h : FundamentalGroup Bool true →* ℤˣ) (a : ℤˣ),
      ¬ IsMeridianClassValue h (fun _ => false) T 0 a := by
  rintro T h a ⟨γ, u, hγ, hu, -⟩
  obtain ⟨q⟩ := hu.joined
  have := PreconnectedSpace.constant inferInstance q.continuous (x := 0) (y := 1)
  rw [q.source, q.target, hγ] at this
  exact Bool.noConfusion this

/-- A loop of frames of the 3-sphere over a given loop. -/
theorem exists_frameLoop (q : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3))
    (c : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ γ : C(Circle, Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3)),
      ∀ z, (γ z).1.1 = c z := by
  let y := (Manifold.ClosedBall.SphereFrames.toPair
    (Manifold.ClosedBall.sphereFrameHomeomorph 3 q)).1
  let w : C(Circle, Manifold.ClosedBall.SphereFrames 3) :=
    Manifold.ClosedBall.SphereFrames.ofPair.comp ((ContinuousMap.const Circle y).prodMk c)
  refine ⟨⟨fun z => (Manifold.ClosedBall.sphereFrameHomeomorph 3).symm (w z),
    (Manifold.ClosedBall.sphereFrameHomeomorph 3).symm.continuous.comp w.continuous⟩, fun z => ?_⟩
  exact congrArg Prod.snd (Manifold.ClosedBall.SphereFrames.toPair_ofPair (y, c z))

variable {c : G}

/-- The values on a meridian of a structure and of its twist by a class of the manifold differ by
the value of that class. -/
theorem isMeridianValue_twist {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) 1 N] [ConnectedSpace N]
    {o : Manifold.Orientation (𝓡 3) N} {p₀ : Manifold.OrientedFrameBundle o}
    (σ : Manifold.GeneralisedSpinStructure o p₀ c)
    (α : FundamentalGroup N (Manifold.OrientedFrameBundle.proj p₀) →* G)
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N) (T : Knot.Tube L) (i : Fin n) {a b : G}
    (ha : σ.IsMeridianValue g T i a) (hb : IsMeridianClassValue α g T i b) :
    Manifold.GeneralisedSpinStructure.IsMeridianValue
      (⟨σ.1 * α.comp (FundamentalGroup.map Manifold.OrientedFrameBundle.proj p₀),
        Manifold.GeneralisedSpinStructure.isGeneralisedSpinClass_twist α σ⟩ :
          Manifold.GeneralisedSpinStructure o p₀ c) g T i (a * b) := by
  refine ⟨ha.1, ?_⟩
  obtain ⟨η, v, hη, hv, rfl⟩ := hb
  intro q₀ σ₀ hσ₀ γ γ' hγ hγ' u u' hu hu'
  change σ.1 u' * α (FundamentalGroup.map Manifold.OrientedFrameBundle.proj p₀ u') = _
  have he : Manifold.OrientedFrameBundle.proj.comp γ' = η :=
    ContinuousMap.ext fun z => ((hγ' z).1.trans (congrArg g (hγ z))).trans (hη z).symm
  have r := hu'.map Manifold.OrientedFrameBundle.proj
  rw [he] at r
  rw [ha.2 q₀ σ₀ hσ₀ γ γ' hγ hγ' u u' hu hu', r.map_eq α hv]
  ac_rfl

/-- Orientation reversal: on the meridian of a reversed component the value is inverted,
`s' = -s` in additive notation. -/
theorem isMeridianValue_rev {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) 1 N] [ConnectedSpace N]
    {o : Manifold.Orientation (𝓡 3) N} {p₀ : Manifold.OrientedFrameBundle o}
    (σ : Manifold.GeneralisedSpinStructure o p₀ c)
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N) (T : Knot.Tube L) (i : Fin n) {a : G}
    (hT : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      (Manifold.sphereOrientation 3) (T i))
    (ha : σ.IsMeridianValue g T i a) : σ.IsMeridianValue g T.rev i a⁻¹ := by
  have hm : ∀ z, T.rev.positiveMeridian i z = T.positiveMeridian i z⁻¹ := fun z => by
    simp only [Knot.Tube.positiveMeridian, ContinuousMap.coe_mk,
      if_pos (Knot.Tube.rev_preserves hT), if_pos hT]
    rw [Knot.Tube.rev_apply, neg_zero, Circle.coe_inv_eq_conj, map_mul, map_ofNat]
  let inv : C(Circle, Circle) := ⟨fun z => z⁻¹, continuous_inv⟩
  obtain ⟨⟨q₀, σ₀, hσ₀, γ, γ', hγ, hi, ⟨u, hu⟩, u', hu'⟩, hall⟩ := ha
  refine ⟨⟨q₀, σ₀, hσ₀, γ.comp inv, γ'.comp inv, fun z => (hγ _).trans (hm z).symm,
    fun z => hi _, ⟨u⁻¹, hu.inv fun z => rfl⟩, u'⁻¹, hu'.inv fun z => rfl⟩, ?_⟩
  intro q τ hτ e e' he hie v v' hv hv'
  have h := hall q τ hτ (e.comp inv) (e'.comp inv)
    (fun z => (he _).trans ((hm _).trans (congrArg _ (inv_inv z)))) (fun z => hie _) v⁻¹ v'⁻¹
    (hv.inv fun z => rfl) (hv'.inv fun z => rfl)
  rw [map_inv, map_inv, inv_eq_iff_eq_inv, mul_inv, inv_inv] at h
  exact h

/-- The structure of the sphere has one value on a loop of frames, at any base frame. -/
theorem apply_eq_of_sphere
    [ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)] (hc : c * c = 1)
    {p₀ q₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3)}
    (σ : Manifold.GeneralisedSpinStructure (Manifold.sphereOrientation 3) p₀ c)
    {σ₀ : FundamentalGroup (Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3)) q₀ →* G}
    (hσ₀ : Manifold.IsGeneralisedSpinClass c σ₀)
    {γ : C(Circle, Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3))}
    {u' : FundamentalGroup (Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3)) p₀}
    {u : FundamentalGroup (Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3)) q₀}
    (hu' : FundamentalGroup.RepresentsLoop u' γ) (hu : FundamentalGroup.RepresentsLoop u γ) :
    σ.1 u' = σ₀ u := by
  obtain ⟨δ⟩ := Manifold.OrientedFrameBundle.joined p₀ q₀
  let τ : Manifold.GeneralisedSpinStructure (Manifold.sphereOrientation 3) p₀ c :=
    ⟨σ₀.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).toMonoidHom,
      fun p j k h g hg => hσ₀ p j k h _
        ((FundamentalGroup.representsLoop_mulEquivOfPath_iff δ).2 hg)⟩
  have hs := (Nat.card_eq_one_iff_unique.1
    (Manifold.GeneralisedSpinStructure.natCard_sphere_three hc p₀)).1
  rw [hs.elim σ τ]
  exact FundamentalGroup.RepresentsLoop.map_eq σ₀
    ((FundamentalGroup.representsLoop_mulEquivOfPath_iff δ).2 hu') hu

/-- Value.  Read through the identity, the structure of the sphere has the value `1` on every
meridian. -/
theorem isMeridianValue_sphere
    [ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)] (hc : c * c = 1)
    {p₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3)}
    (σ : Manifold.GeneralisedSpinStructure (Manifold.sphereOrientation 3) p₀ c)
    (T : Knot.Tube L) (i : Fin n) : σ.IsMeridianValue id T i 1 := by
  constructor
  · obtain ⟨γ, hγ⟩ := exists_frameLoop p₀ (T.positiveMeridian i)
    have : PathConnectedSpace (Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3)) :=
      ⟨⟨p₀⟩, Manifold.OrientedFrameBundle.joined⟩
    exact ⟨p₀, σ.1, σ.2, γ, γ, hγ,
      (Manifold.GeneralisedSpinStructure.isImageLoop_id_iff γ γ).2 rfl,
      FundamentalGroup.exists_representsLoop p₀ γ, FundamentalGroup.exists_representsLoop p₀ γ⟩
  intro q₀ σ₀ hσ₀ γ γ' _ hγ' u u' hu hu'
  obtain rfl := (Manifold.GeneralisedSpinStructure.isImageLoop_id_iff γ γ').1 hγ'
  rw [one_mul, apply_eq_of_sphere hc σ hσ₀ hu' hu]

/-- Value.  It has no other value. -/
theorem eq_one_of_isMeridianValue_sphere
    [ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)] (hc : c * c = 1)
    {p₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3)}
    (σ : Manifold.GeneralisedSpinStructure (Manifold.sphereOrientation 3) p₀ c)
    (T : Knot.Tube L) (i : Fin n) {a : G} (ha : σ.IsMeridianValue id T i a) : a = 1 := by
  obtain ⟨γ, hγ⟩ := exists_frameLoop p₀ (T.positiveMeridian i)
  have : PathConnectedSpace (Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3)) :=
    ⟨⟨p₀⟩, Manifold.OrientedFrameBundle.joined⟩
  obtain ⟨u, hu⟩ := FundamentalGroup.exists_representsLoop p₀ γ
  have hi := (Manifold.GeneralisedSpinStructure.isImageLoop_id_iff γ γ).2 rfl
  have h1 := ha.2 p₀ σ.1 σ.2 γ γ hγ hi u u hu hu
  have h2 := (isMeridianValue_sphere hc σ T i).2 p₀ σ.1 σ.2 γ γ hγ hi u u hu hu
  exact mul_right_cancel (h1.symm.trans h2)

end Meridian

/-- Value.  A class of the circle, read through the linking angle around the great circle, has the
value `-1` on the meridian of the great circle, and not the value `1`. -/
theorem exists_isMeridianClassValue_neg_one :
    ∃ (h : FundamentalGroup Circle 1 →* ℤˣ) (T : Knot.Tube Knot.SphereTube.greatCircle)
      (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Circle),
      IsMeridianClassValue h g T 0 (-1) ∧ ¬ IsMeridianClassValue h g T 0 1 := by
  classical
  obtain ⟨c, hc⟩ :=
    (Knot.SphereTube.tube 0).exists_conjOn_preserves (Manifold.sphereOrientation 3)
  set T := (Knot.SphereTube.tube 0).conjOn c
  let b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ := fun x =>
    (Knot.Tube.discConjIf (c 0) (0, ⟨(x : EuclideanSpace ℝ (Fin 4)) 2,
      (x : EuclideanSpace ℝ (Fin 4)) 3⟩)).2
  let g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Circle := fun x => Circle.exp (Complex.arg (b x))
  let h : FundamentalGroup Circle 1 →* ℤˣ :=
    (zpowersHom ℤˣ (-1)).comp (Circle.fundamentalGroupEquiv 1).toMonoidHom
  have hg : ∀ z : Circle, g (T.positiveMeridian 0 z) = z := fun z => by
    have hm : T.positiveMeridian 0 z = T 0 (0, 2 * (z : ℂ)) := by
      simp only [Knot.Tube.positiveMeridian, ContinuousMap.coe_mk, if_pos (hc 0)]
    obtain ⟨r, hr, hb⟩ : ∃ r : ℝ, 0 < r ∧ b (T.positiveMeridian 0 z) = (r : ℂ) * z := by
      refine ⟨2 * (Knot.SphereTube.rho (Knot.Tube.discConjIf (c 0) (0, 2 * (z : ℂ))))⁻¹,
        mul_pos two_pos (inv_pos.2 (Knot.SphereTube.rho_pos _)), ?_⟩
      rw [hm]
      apply Complex.ext <;> cases hc' : c 0 <;>
        simp [b, T, hc', Knot.Tube.conjOn_apply, Knot.Tube.discConjIf, Knot.SphereTube.tube,
          Knot.SphereTube.tubeMap, Knot.SphereTube.tubeFun, Knot.SphereTube.twist] <;> ring
    refine Subtype.ext ?_
    show Complex.exp (Complex.arg (b (T.positiveMeridian 0 z)) * Complex.I) = z
    rw [hb, Complex.arg_real_mul _ hr]
    have := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at this
  have hu := FundamentalGroup.representsLoop_circleClass (ContinuousMap.id Circle)
  have hv : h (FundamentalGroup.circleClass (ContinuousMap.id Circle)) = -1 := by
    change zpowersHom ℤˣ (-1) (Circle.fundamentalGroupEquiv 1
      (FundamentalGroup.circleClass (ContinuousMap.id Circle))) = -1
    rw [Circle.fundamentalGroupEquiv_circleClass_id]
    simp
  refine ⟨h, T, g, ⟨_, _, fun z => (hg z).symm, hu, hv⟩, fun h1 => ?_⟩
  exact absurd (isMeridianClassValue_unique h T 0 h1 ⟨_, _, fun z => (hg z).symm, hu, hv⟩)
    (by decide)

/-- Value, direction.  With integer coefficients the linking angle of the great circle has the
value `1` on the positive meridian and not `-1`. -/
theorem isMeridianClassValue_linkingAngle :
    IsMeridianClassValue (Circle.fundamentalGroupEquiv 1).toMonoidHom Knot.SphereTube.linkingAngle
        (Knot.SphereTube.tube 0) 0 (Multiplicative.ofAdd (1 : ℤ)) ∧
      ¬ IsMeridianClassValue (Circle.fundamentalGroupEquiv 1).toMonoidHom
        Knot.SphereTube.linkingAngle (Knot.SphereTube.tube 0) 0
        (Multiplicative.ofAdd (-1 : ℤ)) := by
  have h : IsMeridianClassValue (Circle.fundamentalGroupEquiv 1).toMonoidHom
      Knot.SphereTube.linkingAngle (Knot.SphereTube.tube 0) 0 (Multiplicative.ofAdd (1 : ℤ)) := by
    refine ⟨ContinuousMap.id Circle, _, fun z => ?_,
      FundamentalGroup.representsLoop_circleClass (ContinuousMap.id Circle),
      Circle.fundamentalGroupEquiv_circleClass_id⟩
    rw [(positiveMeridian_greatCircle 0 z).1, Knot.SphereTube.linkingAngle_tube]
    rfl
  exact ⟨h, fun h' => absurd (isMeridianClassValue_unique _ _ 0 h h') (by decide)⟩

/-- Orientation reversal.  The meridian of a reversed component runs the other way, and there the
linking angle has the value `-1`. -/
theorem isMeridianClassValue_linkingAngle_rev :
    IsMeridianClassValue (Circle.fundamentalGroupEquiv 1).toMonoidHom Knot.SphereTube.linkingAngle
      (Knot.SphereTube.tube 0).rev 0 (Multiplicative.ofAdd (-1 : ℤ)) := by
  let inv : C(Circle, Circle) := ⟨fun z => z⁻¹, continuous_inv⟩
  obtain ⟨u, hu⟩ := FundamentalGroup.exists_representsLoop (1 : Circle) inv
  refine ⟨inv, u, fun z => ?_, hu, ((Circle.representsLoop_iff inv u).1 hu).trans ?_⟩
  · have hT := Knot.SphereTube.preservesOrientation_tube 0 0
    have h1 : (Knot.SphereTube.tube 0).rev.positiveMeridian 0 z =
        Knot.SphereTube.tube 0 0 (0, 2 * ((z⁻¹ : Circle) : ℂ)) := by
      simp only [Knot.Tube.positiveMeridian, ContinuousMap.coe_mk,
        if_pos (Knot.Tube.rev_preserves hT)]
      rw [Knot.Tube.rev_apply, neg_zero, Circle.coe_inv_eq_conj, map_mul, map_ofNat]
    rw [h1, Knot.SphereTube.linkingAngle_tube]
    rfl
  · rw [show inv = ⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow _⟩ from
      ContinuousMap.ext fun z => (zpow_neg_one z).symm, Circle.degree_zpow (-1)]

/-- The linking class of the complement of the great circle has the value `1` on the meridian, read
through any retraction of the sphere onto the complement. -/
theorem isMeridianClassValue_linkingClass (x : SurgeryMeridianWitness.offCircle)
    (r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → SurgeryMeridianWitness.offCircle)
    (hr : ∀ y : SurgeryMeridianWitness.offCircle, r y = y) :
    IsMeridianClassValue (Knot.SphereTube.linkingClass x) r (Knot.SphereTube.tube 0) 0
      (Multiplicative.ofAdd (1 : ℤ)) := by
  have hmem : ∀ z, (Knot.SphereTube.tube 0).positiveMeridian 0 z ∈
      SurgeryMeridianWitness.offCircle := fun z =>
    Manifold3.UnknotSurgery.mem_complement_of_notMem_closedTube 0
      (positiveMeridian_notMem_closedTube _ 0 z)
  let η : C(Circle, SurgeryMeridianWitness.offCircle) :=
    ⟨fun z => ⟨_, hmem z⟩, ((Knot.SphereTube.tube 0).positiveMeridian 0).continuous.subtype_mk _⟩
  obtain ⟨v, hv⟩ := FundamentalGroup.exists_representsLoop x η
  exact ⟨η, v, fun z => (hr ⟨_, hmem z⟩).symm, hv, Knot.SphereTube.linkingClass_eq_ofAdd_one 0
    (fun z => (positiveMeridian_greatCircle 0 z).1) hv⟩

set_option maxHeartbeats 800000 in
/-- The trivial structure of the complement of the great circle has the value `1` on the meridian of
the great circle. -/
theorem isMeridianValue_trivial_complement [ConnectedSpace Knot.SphereTube.greatCircle.complement]
    (p₀ : Manifold.OrientedFrameBundle
      ((Manifold.sphereOrientation 3).restrictOpens Knot.SphereTube.greatCircle.complement))
    (r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Knot.SphereTube.greatCircle.complement)
    (hr : ∀ y : Knot.SphereTube.greatCircle.complement, r y = y) :
    Manifold.GeneralisedSpinStructure.IsMeridianValue
        (⟨1, fun _ _ _ _ _ _ => rfl⟩ : Manifold.GeneralisedSpinStructure
          ((Manifold.sphereOrientation 3).restrictOpens Knot.SphereTube.greatCircle.complement) p₀
          (1 : Multiplicative ℤ)) r (Knot.SphereTube.tube 0) 0 1 := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Manifold.connectedSpace_sphere 3
  set T := Knot.SphereTube.tube 0
  have hmem : ∀ z, T.positiveMeridian 0 z ∈ SurgeryMeridianWitness.offCircle := fun z =>
    Manifold3.UnknotSurgery.mem_complement_of_notMem_closedTube 0
      (positiveMeridian_notMem_closedTube T 0 z)
  have hd : ∀ x ∈ SurgeryMeridianWitness.offCircle, MDifferentiableAt (𝓡 3) (𝓡 3) r x :=
    fun x hx => (Manifold.contMDiffAt_of_eq_on_opens (contMDiff_id (n := 1)) hr
      ⟨x, hx⟩).mdifferentiableAt one_ne_zero
  let σ₁ : Manifold.GeneralisedSpinStructure
      ((Manifold.sphereOrientation 3).restrictOpens SurgeryMeridianWitness.offCircle) p₀
      (1 : Multiplicative ℤ) := ⟨1, fun _ _ _ _ _ _ => rfl⟩
  obtain ⟨q, -⟩ := Manifold.OrientedFrameBundle.exists_proj_eq (Manifold.sphereOrientation 3)
    (by simp) (T.positiveMeridian 0 1)
  have : PathConnectedSpace (Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3)) :=
    ⟨⟨q⟩, Manifold.OrientedFrameBundle.joined⟩
  have : PathConnectedSpace (Manifold.OrientedFrameBundle
      ((Manifold.sphereOrientation 3).restrictOpens SurgeryMeridianWitness.offCircle)) :=
    ⟨⟨p₀⟩, Manifold.OrientedFrameBundle.joined⟩
  let τ : Manifold.GeneralisedSpinStructure (Manifold.sphereOrientation 3) q
      (1 : Multiplicative ℤ) := ⟨1, fun _ _ _ _ _ _ => rfl⟩
  obtain ⟨γ, hγ⟩ := exists_frameLoop q (T.positiveMeridian 0)
  obtain ⟨δ, -, hδ⟩ := SurgeryMeridianWitness.exists_lift SurgeryMeridianWitness.offCircle γ
    fun z => hγ z ▸ hmem z
  have hδ' : Manifold.OrientedFrameBundle.IsImageLoop r γ δ := by
    refine fun z => ⟨by rw [(hδ z).1, hr], fun k => ?_⟩
    rw [(hδ z).2 k, ← tangentMap_comp_at (I' := 𝓡 3) _ (hd _ ((δ z).1.2 k).1.2)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero),
      show r ∘ (Subtype.val : SurgeryMeridianWitness.offCircle → _) = id from funext hr,
      tangentMap_id]
    rfl
  obtain ⟨u, hu⟩ := FundamentalGroup.exists_representsLoop q γ
  obtain ⟨u', hu'⟩ := FundamentalGroup.exists_representsLoop p₀ δ
  show σ₁.IsMeridianValue r T 0 1
  refine ⟨⟨q, τ.1, τ.2, γ, δ, hγ, hδ', ⟨u, hu⟩, u', hu'⟩, ?_⟩
  intro q₀ σ₀ hσ₀ e e' _ _ w w' hw _
  obtain ⟨w₁, hw₁⟩ := FundamentalGroup.exists_representsLoop q e
  rw [one_mul, ← apply_eq_of_sphere (one_mul 1) τ hσ₀ hw₁ hw]
  rfl

/-- Value, coefficients other than signs.  For `G = ℤ` and trivial spin character the structure of
the complement of the great circle that is the linking class on frames has the value `1` on the
meridian and not `-1`: the difference is taken as `σ` over the structure of the sphere. -/
theorem isMeridianValue_linkingClass : ∀
    (p₀ : Manifold.OrientedFrameBundle
      ((Manifold.sphereOrientation 3).restrictOpens Knot.SphereTube.greatCircle.complement))
    (r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Knot.SphereTube.greatCircle.complement),
    (∀ y : Knot.SphereTube.greatCircle.complement, r y = y) →
    ∀ [ConnectedSpace Knot.SphereTube.greatCircle.complement]
      (σ : Manifold.GeneralisedSpinStructure
        ((Manifold.sphereOrientation 3).restrictOpens Knot.SphereTube.greatCircle.complement) p₀
        (1 : Multiplicative ℤ)),
      (∀ u, σ.1 u = Knot.SphereTube.linkingClass (Manifold.OrientedFrameBundle.proj p₀)
        (FundamentalGroup.map Manifold.OrientedFrameBundle.proj p₀ u)) →
      σ.IsMeridianValue r (Knot.SphereTube.tube 0) 0 (Multiplicative.ofAdd 1) ∧
        ¬ σ.IsMeridianValue r (Knot.SphereTube.tube 0) 0 (Multiplicative.ofAdd (-1)) := by
  intro p₀ r hr _ σ hσ
  have hval := isMeridianValue_trivial_complement p₀ r hr
  have htw := isMeridianValue_twist _ _ r (Knot.SphereTube.tube 0) 0 hval
    (isMeridianClassValue_linkingClass (Manifold.OrientedFrameBundle.proj p₀) r hr)
  rw [one_mul (Multiplicative.ofAdd (1 : ℤ))] at htw
  have hv : σ.IsMeridianValue r (Knot.SphereTube.tube 0) 0 (Multiplicative.ofAdd 1) := by
    refine ⟨htw.1, fun q₀ σ₀ hσ₀ e e' he he' w w' hw hw' => ?_⟩
    refine (hσ w').trans (Eq.trans ?_ (htw.2 q₀ σ₀ hσ₀ e e' he he' w w' hw hw'))
    exact (one_mul _).symm
  refine ⟨hv, fun h => ?_⟩
  obtain ⟨q, τ, hτ, γ, δ, hγ, hδ, ⟨u, hu⟩, u', hu'⟩ := hv.1
  have e := mul_right_cancel ((hv.2 q τ hτ γ δ hγ hδ u u' hu hu').symm.trans
    (h.2 q τ hτ γ δ hγ hδ u u' hu hu'))
  exact absurd e (by decide)

section LinkingEquations

attribute [local instance] Manifold.connectedSpace_sphere

/-- The value does not depend on the orientation of the disc coordinate of the tube. -/
theorem isMeridianValue_conjOn : ∀ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (T : Knot.Tube L) (i : Fin n),
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
        (Manifold.sphereOrientation 3) (T i) →
      (∀ z : Circle, (T.conjOn fun _ => true).positiveMeridian i z = T.positiveMeridian i z) ∧
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) 1 M] [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M)
        (p₀ : Manifold.OrientedFrameBundle o) (G : Type) [CommGroup G] (c : G)
        (σ : Manifold.GeneralisedSpinStructure o p₀ c) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (a : G),
        σ.IsMeridianValue g (T.conjOn fun _ => true) i a ↔ σ.IsMeridianValue g T i a := by
  intro n L T i hT
  have h := positiveMeridian_conjOn n L T i
  refine ⟨fun z => h z hT, ?_⟩
  intro M _ _ _ _ o p₀ G _ c σ g a
  simp only [Manifold.GeneralisedSpinStructure.IsMeridianValue, h _ hT]

/-- On the great circle the meridian runs counterclockwise, and there the structure of the sphere
has the value `1` only. -/
theorem isMeridianValue_greatCircle : ∀ (k : ℤ),
    (∀ z : Circle,
      (Knot.SphereTube.tube k).positiveMeridian 0 z = Knot.SphereTube.tube k 0 (0, 2 * (z : ℂ))) ∧
    ∀ (p₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3))
      (σ : Manifold.GeneralisedSpinStructure (Manifold.sphereOrientation 3) p₀ (-1 : ℤˣ)) (a : ℤˣ),
      σ.IsMeridianValue id (Knot.SphereTube.tube k) 0 a ↔ a = 1 := by
  intro k
  refine ⟨fun z => (positiveMeridian_greatCircle k z).1, fun p₀ σ a => ⟨fun h => ?_, ?_⟩⟩
  · exact eq_one_of_isMeridianValue_sphere (show (-1 : ℤˣ) * -1 = 1 by decide) σ _ 0 h
  · rintro rfl
    exact isMeridianValue_sphere (show (-1 : ℤˣ) * -1 = 1 by decide) σ _ 0

/-- Value.  The spin structure of the sphere has the value `1` on the meridian of the great
circle. -/
theorem exists_isMeridianValue_sphere_greatCircle :
    ∃ (p₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3))
      (σ : Manifold.GeneralisedSpinStructure (Manifold.sphereOrientation 3) p₀ (-1 : ℤˣ))
      (T : Knot.Tube Knot.SphereTube.greatCircle), σ.IsMeridianValue id T 0 1 := by
  let p₀ := SurgeryMeridianWitness.dualFrames 1
  obtain ⟨-, ⟨σ⟩⟩ := Nat.card_eq_one_iff_unique.1
    (Manifold.GeneralisedSpinStructure.natCard_sphere_three (c := (-1 : ℤˣ)) (by decide) p₀)
  exact ⟨p₀, σ, Knot.SphereTube.tube 0, isMeridianValue_sphere (by decide) σ _ 0⟩

/-- A structure has no value through a map whose differential vanishes. -/
theorem not_isMeridianValue_const : ∀ (T : Knot.Tube Knot.SphereTube.greatCircle)
    (p₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3))
    (σ : Manifold.GeneralisedSpinStructure (Manifold.sphereOrientation 3) p₀ (-1 : ℤˣ))
    (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (a : ℤˣ),
      ¬ σ.IsMeridianValue (fun _ => y) T 0 a := by
  rintro T p₀ σ y a ⟨⟨q₀, σ₀, -, γ, γ', -, hi, -⟩, -⟩
  obtain ⟨b, -, hb⟩ := (γ' 1).2
  let i := SurgeryMeridianWitness.idx 0
  have h := congrArg (fun v => Bundle.TotalSpace.snd v) ((hb i).symm.trans ((hi 1).2 i))
  simp only [tangentMap] at h
  refine b.ne_zero i (h.trans ?_)
  rw [mfderiv_const]
  rfl

/-- So some structure of the sphere has, for every candidate, not that value through a constant
map. -/
theorem exists_forall_not_isMeridianValue_const :
    ∃ (p₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3))
      (σ : Manifold.GeneralisedSpinStructure (Manifold.sphereOrientation 3) p₀ (-1 : ℤˣ)),
      ∀ (T : Knot.Tube Knot.SphereTube.greatCircle) (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (a : ℤˣ), ¬ σ.IsMeridianValue (fun _ => y) T 0 a := by
  obtain ⟨p₀, σ, -, -⟩ := exists_isMeridianValue_sphere_greatCircle
  exact ⟨p₀, σ, fun T y a => not_isMeridianValue_const T p₀ σ y a⟩

/-- Value, framing `0`: the linking equation `0 · h = 0` leaves the value free, and a class of
`S¹ × S²` has the value `-1`. -/
theorem exists_isMeridianClassValue_zeroFramed
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (g : _ → _), IsSurgeryExterior ⟨Knot.SphereTube.greatCircle, fun _ => 0⟩ (Knot.SphereTube.tube 0)
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o' g ∧
      ∃ h : FundamentalGroup (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (1, y) →* ℤˣ,
        IsMeridianClassValue h g (Knot.SphereTube.tube 0) 0 (-1) := by
  obtain ⟨o', g, hx, hz⟩ := SurgeryMeridianWitness.exists_zeroFramedExterior o
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  let γ : C(Circle, Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun z => g ((Knot.SphereTube.tube 0).positiveMeridian 0 z),
      hx.2.2.1.continuousOn.comp_continuous
        ((Knot.SphereTube.tube 0).positiveMeridian 0).continuous
        (positiveMeridian_notMem_closedTube _ 0)⟩
  obtain ⟨u, hu⟩ := FundamentalGroup.exists_representsLoop ((1 : Circle), y) γ
  let fst : C(Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Circle) := ⟨Prod.fst, continuous_fst⟩
  let d : FundamentalGroup Circle 1 →* ℤˣ :=
    (zpowersHom ℤˣ (-1)).comp (Circle.fundamentalGroupEquiv 1).toMonoidHom
  refine ⟨o', g, hx, d.comp (FundamentalGroup.map fst (1, y)), γ, u, fun _ => rfl, hu, ?_⟩
  have he : fst.comp γ = ContinuousMap.id Circle := ContinuousMap.ext hz
  have r := hu.map fst
  rw [he] at r
  rw [MonoidHom.comp_apply,
    r.map_eq d (FundamentalGroup.representsLoop_circleClass (ContinuousMap.id Circle))]
  change zpowersHom ℤˣ (-1) (Circle.fundamentalGroupEquiv 1
    (FundamentalGroup.circleClass (ContinuousMap.id Circle))) = -1
  rw [Circle.fundamentalGroupEquiv_circleClass_id]
  simp

/-- Value, framing `1`: the linking equation `1 · h = 0` has the solution `1` alone. -/
theorem isMeridianClassValue_oneFramed_iff
    {x₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x₀ →* ℤˣ) (a : ℤˣ) :
    IsMeridianClassValue h (Kirby.fullTwistSphere (-1)) (Knot.SphereTube.tube 1) 0 a ↔ a = 1 := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have h1 : ∀ u, h u = 1 := fun u => by rw [Subsingleton.elim u 1, map_one]
  refine ⟨fun ⟨γ, u, _, _, hu⟩ => hu.symm.trans (h1 u), ?_⟩
  rintro rfl
  obtain ⟨b, γ, u, hγ, hu, -⟩ := exists_isMeridianClassValue h (Knot.SphereTube.tube 1)
    SurgeryMeridianWitness.isSurgeryExterior_twist.2.2.1.continuousOn 0
  exact ⟨γ, u, hγ, hu, h1 u⟩

/-- Value, framing `1`: the spin structure of the resulting sphere has the value `-1` and no
other, the solution of the characteristic equation `1 · s = 1`. -/
theorem isMeridianValue_oneFramed_iff : ∀
    (p₀ : Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3))
    (σ : Manifold.GeneralisedSpinStructure (Manifold.sphereOrientation 3) p₀ (-1 : ℤˣ)) (a : ℤˣ),
      IsSurgeryExterior ⟨Knot.SphereTube.greatCircle, fun _ => 1⟩ (Knot.SphereTube.tube 1)
          (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
          (Kirby.fullTwistSphere (-1)) ∧
        (σ.IsMeridianValue (Kirby.fullTwistSphere (-1)) (Knot.SphereTube.tube 1) 0 a ↔
          a = -1) := by
  intro p₀ σ a
  refine ⟨SurgeryMeridianWitness.isSurgeryExterior_twist, ?_⟩
  have : PathConnectedSpace (Manifold.OrientedFrameBundle (Manifold.sphereOrientation 3)) :=
    ⟨⟨p₀⟩, Manifold.OrientedFrameBundle.joined⟩
  obtain ⟨γ, hγ⟩ := exists_frameLoop p₀ ((Knot.SphereTube.tube 1).positiveMeridian 0)
  obtain ⟨γ', hγ'⟩ := SurgeryMeridianWitness.exists_imageLoop_twist γ fun z =>
    Manifold3.UnknotSurgery.mem_complement_of_notMem_closedTube 1
      (hγ z ▸ positiveMeridian_notMem_closedTube _ 0 z)
  obtain ⟨u, hu⟩ := FundamentalGroup.exists_representsLoop p₀ γ
  obtain ⟨u', hu'⟩ := FundamentalGroup.exists_representsLoop p₀ γ'
  constructor
  · intro ha
    have h1 := ha.2 p₀ σ.1 σ.2 γ γ' hγ hγ' u u' hu hu'
    rw [SurgeryMeridianWitness.apply_twist_image σ γ γ' hγ hγ' hu hu'] at h1
    exact mul_right_cancel (h1.symm.trans (neg_one_mul (σ.1 u)).symm)
  · rintro rfl
    refine ⟨⟨p₀, σ.1, σ.2, γ, γ', hγ, hγ', ⟨u, hu⟩, u', hu'⟩, ?_⟩
    intro q₀ σ₀ hσ₀ e e' he he' v v' hv hv'
    obtain ⟨w, hw⟩ := FundamentalGroup.exists_representsLoop p₀ e
    rw [SurgeryMeridianWitness.apply_twist_image σ e e' he he' hw hv',
      apply_eq_of_sphere (by decide) σ hσ₀ hw hv, neg_one_mul]

end LinkingEquations

end Kirby.SurgeryMeridianSanity

end
