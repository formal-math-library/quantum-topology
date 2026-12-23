/-
Tests for lasagna algebras.
-/
import Canon.AlgebraicTopology.EulerCharacteristic.Sanity
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.Lasagna.Filling.Sanity
import Canon.Lasagna.Theory
import Canon.Lasagna.Theory.Witnesses.Exterior
import Canon.Lemmas.Lasagna.ConstantTheory
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Models.EmptyTheory
import Canon.Lemmas.Lasagna.FlatDisc
import Canon.Lemmas.Lasagna.ShiftedTheory
import Canon.Models.RoundAnnulus
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Models.RingDiagram
import Canon.Lasagna.Theory.Witnesses.Exchange
import Canon.Lasagna.Theory.Witnesses.FramedTorus

/-!
# Tests for `Lasagna.Theory`

* For `N = 1` rank one on every link with multiplication of labels is a lasagna algebra, and it
  is not zero: the empty diagram has the value `1`.
* So is the exterior algebra on two odd generators, in which products of odd labels are not zero.
* The degree rule: an empty surface adds nothing, and for `N = 0` a disc adds `(0, 1)`.
* Radial diagrams exist, over the empty link and over a great circle, and their balls are scaled
  by a positive factor.
* Every diagram is isotopic rel boundary to itself, diagrams with different balls are not, nor are
  tubes over two circles and tubes that exchange them; isotopic diagrams kill the same labels.
* A torus in the ball has two framings that no isotopy joins.
* In every lasagna algebra the identity diffeomorphism acts as the identity, a radial diagram as
  the identity, a label killed inside an inserted diagram kills the value of the whole, turning
  the parametrisations of the balls moves the labels with them, and the inverse diffeomorphism
  undoes the transport.
* For every `N` the theory of the empty link is a lasagna algebra, not zero; the flat disc has
  degree `(0, 1 - N)`; in an algebra of rank one everywhere the disc has the value `1` in bidegree
  `(0, -1)` for `N = 2`.
* The annulus with a stretched framing and a ball off the origin are not radial; the former is
  isotopic rel boundary to the radial annulus, so it acts as the identity in every theory.
* Mapping cylinders act as the diffeomorphisms do.
* Isotopic diagrams have the same degree, and a reflection of the framing carries no annulus to
  itself.
* A filling is a skein with a homogeneous label on each ball; those labelled in `A`, with any number of
  balls, are the generators of the skein lasagna module of `A`.
* With labels in `KhR_N` it is a skein with a homogeneous class of the `gl_N` homology of each input
  link.
* A cap of a 2-sphere over the round unknot is a filling of `ℝ⁴` for each label of its ball; the core
  circle in the boundary of `S¹ × B³` has no filling; in the 4-ball fillings are labelled diagrams.
* The surface of a filling is properly embedded outside the balls, which are disjoint; its boundary
  link is the boundary, outward normal first, framed along the boundary of the manifold.
-/

noncomputable section

namespace Lasagna

open scoped Manifold ContDiff DirectSum
open Metric ConstantTheory
open EmptyTheory (emptyTheory)

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- **Example.**  The empty diagram of the constant theory has the value `1`. -/
theorem evaluate_constantTheory_empty :
    coefficient ℚ (Diagram.empty.surface.degree 1 (Fin.elim0 : Fin 0 → ℤ × ℤ))
      ((constantTheory ℚ).evaluate Diagram.empty Fin.elim0 fun i => i.elim0) = 1 := by
  refine (coefficient_scalar_prod (degree_one Diagram.empty.surface _) fun i => i.elim0).trans ?_
  simp

/-- The surface without points moves no bidegree. -/
theorem degree_empty {ι : Type} [Fintype ι] (N : ℕ) (d : ι → ℤ × ℤ) :
    (Surface.empty : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))).degree N d = ∑ i, d i := by
  have e : AlgebraicTopology.eulerCharacteristic
      (Surface.empty : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))).carrier = 0 :=
    (AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_homeomorph_invariant
      (Homeomorph.empty : (∅ : Set (EuclideanSpace ℝ (Fin 4))) ≃ₜ Empty)).trans
      AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_empty
  simp [Surface.degree, e]

/-- A surface of Euler characteristic `1` moves the quantum degree by `1 - N` and the homological
degree not at all. -/
theorem degree_of_eulerCharacteristic_eq_one {ι : Type} [Fintype ι] (N : ℕ)
    (S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
    (h : AlgebraicTopology.eulerCharacteristic S.carrier = 1) (d : ι → ℤ × ℤ) :
    S.degree N d = ∑ i, d i + (0, 1 - (N : ℤ)) := by
  simp [Surface.degree, h]

/-- For `N = 0` a convex piece of surface, a disc for example, moves the quantum degree up by
`1`. -/
theorem degree_zero_convex : ∀ S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)),
    Convex ℝ S.carrier → S.carrier.Nonempty →
    S.degree 0 (Fin.elim0 : Fin 0 → ℤ × ℤ) = (0, 1) := fun S hc hn => by
  have := hc.contractibleSpace hn
  simp [Surface.degree,
    AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_contractible S.carrier]

/-- The ball `p ↦ -p/2`; in dimension four it keeps the orientation. -/
def antipodalBall : Ball (Manifold.Orientation.euclidean 4) where
  toFun p := (-(1 / 2) : ℝ) • p
  exists_open' := by
    refine ⟨Set.univ, isOpen_univ, Set.subset_univ _,
      (contDiff_id.const_smul (-(1 / 2) : ℝ)).contMDiff.contMDiffOn,
      fun p _ q _ e => smul_right_injective _ (by norm_num : (-(1 / 2) : ℝ) ≠ 0) e,
      fun p _ => ?_, fun _ _ => BoundarylessManifold.isInteriorPoint⟩
    refine ⟨LinearEquiv.smulOfNeZero ℝ _ (-(1 / 2) : ℝ) (by norm_num), fun v => ?_, ?_⟩
    · rw [mfderiv_eq_fderiv]
      erw [((hasFDerivAt_id p).const_smul (-(1 / 2) : ℝ)).fderiv]
      rfl
    · have key : ∀ x : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
          (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))),
          _root_.Orientation.map _ (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 4))
            (-(1 / 2) : ℝ) (by norm_num)) x = x := fun x => by
        refine (Orientation.map_eq_iff_det_pos x _ (Fintype.card_fin _)).2 ?_
        have e : ((LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 4)) (-(1 / 2) : ℝ)
            (by norm_num) : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) :
            EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
            (-(1 / 2) : ℝ) • LinearMap.id := rfl
        rw [e, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
        norm_num
      exact congrArg
        (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 4)) (finCongr _)) (key _)

/-- The antipodal ball lies inside the unit ball. -/
theorem image_antipodalBall_subset : antipodalBall.image ⊆ Metric.ball 0 1 := by
  rintro _ ⟨p, hp, rfl⟩
  rw [mem_ball_zero_iff]
  have := mem_closedBall_zero_iff.1 hp
  simp [antipodalBall, norm_smul]
  linarith

/-- **Non-example.**  The ball `p ↦ -p/2`, without surface, is not radial: a collar carries each
point of a link to itself, not to its antipode. -/
theorem exists_not_isRadial_antipodal :
    ∃ (K : SphereLink) (D : Diagram (fun _ : Unit => K) K), K.carrier = ∅ ∧
      D.surface.carrier = ∅ ∧ (∀ p, (D.ball ()).toFun p = (-(1 / 2) : ℝ) • p) ∧ ¬ D.IsRadial := by
  refine ⟨SphereLink.empty, ⟨fun _ => antipodalBall, Surface.empty, fun i j h => absurd rfl h,
    fun _ => by simp [Surface.empty],
    fun _ => ⟨by simp [Surface.empty], fun v hv => hv.elim, by simp [OrientedFramedLink.empty]⟩,
    fun _ => image_antipodalBall_subset, Set.empty_subset _,
    ⟨by simp [Surface.empty], fun v hv => hv.elim, by simp [OrientedFramedLink.empty]⟩,
    by simp [Surface.empty]⟩, OrientedFramedLink.carrier_empty, rfl, fun _ => rfl, ?_⟩
  rintro ⟨r, hr, -, h, -, -⟩
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 0)
    (h (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) (by simp))
  simp [antipodalBall] at h1
  linarith

/-- **Example.**  The ball of radius `1/2` about the origin, without surface, is a radial diagram
over the empty link. -/
theorem exists_isRadial_empty :
    ∃ D : Diagram (fun _ : Unit => SphereLink.empty) SphereLink.empty, D.IsRadial := by
  refine ⟨⟨fun _ => Ball.affine 0 (1 / 2) (by norm_num), Surface.empty,
    fun i j h => absurd rfl h, fun _ => by simp [Surface.empty],
    fun _ => ⟨by simp [Surface.empty], fun v hv => hv.elim, by simp [OrientedFramedLink.empty]⟩,
    fun _ => ?_, Set.empty_subset _,
    ⟨by simp [Surface.empty], fun v hv => hv.elim, by simp [OrientedFramedLink.empty]⟩,
    by simp [Surface.empty]⟩, 1 / 2, by norm_num, by norm_num,
    fun p _ => by simp [Ball.affine], ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [mem_ball_zero_iff]
    have := mem_closedBall_zero_iff.1 hp
    simp [Ball.affine, norm_smul]
    linarith
  · simp [Surface.empty]
  · simp [Surface.empty, OrientedFramedLink.empty]

/-- **Example.**  The annulus between the spheres of radii `1/2` and `1` over a great circle,
framed by the field of its untwisted tube, is a radial diagram over that circle. -/
theorem exists_isRadial_greatCircle :
    ∃ (K : SphereLink) (D : Diagram (fun _ : Unit => K) K),
      K.carrier.Nonempty ∧ D.IsRadial := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let T := Knot.SphereTube.tube 0
  have hd : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.SphereTube.greatCircle 0) t (1 : ℝ) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T 0) (t, (0 : ℂ)) ((1 : ℝ), (0 : ℂ)) := fun t => by
    rw [show (Knot.SphereTube.greatCircle 0 : ℝ → _) = fun s => T 0 ((1 : ℝ) * s, (0 : ℂ)) from
        funext fun s => by rw [one_mul]; exact (T.core 0 s).symm,
      T.mfderiv_parallel_apply 0 0 1 t, one_mul]
  let K : SphereLink := ⟨{v | ∃ (t l : ℝ), 0 < l ∧ v = ⟨T 0 (t, (0 : ℂ)),
      l • mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T 0) (t, (0 : ℂ)) ((1 : ℝ), (0 : ℂ))⟩},
    Set.range (T.parallelField 0 1 0), 1, Knot.SphereTube.greatCircle, T.coreField 1,
    T.contMDiff_coreField 1, T.periodic_coreField 1, T.proj_coreField 1,
    T.coreField_ne one_ne_zero, by
      ext v
      constructor
      · rintro ⟨t, l, hl, rfl⟩
        refine ⟨0, t, l, hl, Bundle.TotalSpace.ext (T.core 0 t) (heq_of_eq ?_)⟩
        exact congrArg (l • ·) (hd t).symm
      · rintro ⟨i, t, l, hl, rfl⟩
        obtain rfl : i = 0 := Subsingleton.elim _ _
        refine ⟨t, l, hl, Bundle.TotalSpace.ext (T.core 0 t).symm (heq_of_eq ?_)⟩
        exact congrArg (l • ·) (hd t), by
      ext v
      exact ⟨fun ⟨t, h⟩ => ⟨0, t, h.symm⟩, fun ⟨i, t, h⟩ =>
        ⟨t, by rw [h, Subsingleton.elim i 0]; rfl⟩⟩⟩
  obtain ⟨D, hb, hcar, hnor⟩ := Ring.exists_diagram T 0 0 1 K one_ne_zero rfl rfl
  refine ⟨K, D, ⟨T 0 (0, 0), ⟨_, ⟨0, 1, one_pos, rfl⟩, rfl⟩⟩, 1 / 2, by norm_num, by norm_num,
    fun q _ => hb q, ?_, ?_⟩
  · rw [hcar]
    ext x
    constructor
    · rintro ⟨t, ρ, hρ, rfl⟩
      exact ⟨T 0 (t, 0), ⟨_, ⟨t, 1, one_pos, rfl⟩, rfl⟩, ρ, hρ, rfl⟩
    · rintro ⟨q, ⟨_, ⟨t, l, -, rfl⟩, rfl⟩, ρ, hρ, rfl⟩
      exact ⟨t, ρ, hρ, rfl⟩
  · rw [hnor]
    have key : ∀ (ρ : ℝ) (v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
        tangentMap (𝓡 3) (𝓡 4)
            (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
              ρ • (q : EuclideanSpace ℝ (Fin 4))) v =
          tangentMap (𝓡 4) (𝓡 4) (fun q : EuclideanSpace ℝ (Fin 4) => ρ • q)
            (tangentMap (𝓡 3) (𝓡 4)
              (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q : _)) v) := fun ρ v => by
      refine tangentMap_comp_at v ?_ ?_
      · exact ((contDiff_id.const_smul ρ).contMDiff.mdifferentiable (n := ∞) (by simp)) _
      · exact ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3) (m := ∞)).mdifferentiable
          (by simp)) _
    ext x
    constructor
    · rintro ⟨t, ρ, hρ, rfl⟩
      exact ⟨_, ⟨t, rfl⟩, ρ, hρ, by rw [← key, Ring.tangentMap_smul_coe]; rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, ρ, hρ, rfl⟩
      exact ⟨t, ρ, hρ, by rw [← key, Ring.tangentMap_smul_coe]; rfl⟩

/-- A radial diagram kills no non-zero label. -/
theorem evaluate_radial_ne_zero : ∀ (A : Theory.{0} ℚ 1) (K : SphereLink)
    (D : Diagram (fun _ : Unit => K) K), D.IsRadial → ∀ (p : ℤ × ℤ) (x : A.space K p), x ≠ 0 →
    A.evaluate D (fun _ => p) (fun _ => x) ≠ 0 := fun A K D h p x hx e => hx (by
  classical
  have h' := A.evaluate_radial' D h p x
  rw [e, map_zero] at h'
  have h'' := congrArg (fun z => (z : ⨁ q, A.space K q) p) h'
  simpa using h''.symm)

variable {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)

/-- The identity of the sphere acts as the identity. -/
theorem transport_refl_apply (h) (K : SphereLink) (hK) (p : ℤ × ℤ) (x : A.space K p) :
    A.transport (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) h K K hK p x
      = x :=
  A.transport_refl' h K hK p x

/-- The value of a radial diagram is the identity. -/
theorem evaluate_radial {K : SphereLink} (D : Diagram (fun _ : Unit => K) K) (h : D.IsRadial)
    (p : ℤ × ℤ) (x : A.space K p) :
    DirectSum.of (fun q => A.space K q) (D.surface.degree N fun _ => p)
        (A.evaluate D (fun _ => p) fun _ => x) =
      DirectSum.of (fun q => A.space K q) p x :=
  A.evaluate_radial' D h p x

/-- A label killed inside an inserted diagram kills the value of the whole. -/
theorem evaluate_insertion_eq_zero : ∀ (A : Theory.{0} ℚ 1) {ι₁ ι₂ : Type} [Fintype ι₁]
    [Fintype ι₂] [LinearOrder ι₁] [LinearOrder ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink} {K T : SphereLink}
    (D₁ : Diagram L₁ K) (D₂ : Diagram (fun i : Option ι₂ => i.elim K L₂) T)
    (D : Diagram (Sum.elim L₁ L₂) T), IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface →
    ∀ (d₁ : ι₁ → ℤ × ℤ) (d₂ : ι₂ → ℤ × ℤ) (v₁ : ∀ i, A.space (L₁ i) (d₁ i))
      (v₂ : ∀ i, A.space (L₂ i) (d₂ i)),
    letI := sumOrder ι₁ ι₂
    A.evaluate D₁ d₁ v₁ = 0 →
      A.evaluate D (Sum.elim d₁ d₂) (fun i => Sum.casesOn i v₁ v₂) = 0 := by
  intro A ι₁ ι₂ _ _ _ _ L₁ L₂ K T D₁ D₂ D h d₁ d₂ v₁ v₂ h₁
  letI := sumOrder ι₁ ι₂
  letI := optionOrder ι₂
  have e := A.evaluate_comp' D₁ D₂ D h d₁ d₂ v₁ v₂
  refine (map_eq_zero_iff _ (DirectSum.of_injective (β := fun q => A.space T q) _)).1 ((?_ : _ = _).trans (e.trans ?_))
  · congr 2
    funext i
    rcases i with j | j <;> rfl
  · rw [(A.evaluate D₂ _).map_coord_zero (none : Option ι₂) h₁]
    exact map_zero _

/-- The inverse diffeomorphism undoes the transport. -/
theorem transport_symm_transport (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hg hg') (K K' : SphereLink) (hK hK')
    (hr : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞))
    (hKr : K.IsMappedTo (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) K)
    (p : ℤ × ℤ) (x : A.space K p) :
    A.transport g.symm hg' K' K hK' p (A.transport g hg K K' hK p x) = x := by
  have e : g.trans g.symm =
      Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞ := by
    ext q : 1
    exact g.symm_apply_apply q
  rw [← A.transport_trans' g g.symm hg hg' (e ▸ hr) K K' K hK hK' (e ▸ hKr) p x]
  convert A.transport_refl' hr K hKr p x using 3

/-- Turning the parametrisations of the balls moves their labels: a label that the diagram
kills goes to one that the turned diagram kills. -/
theorem evaluate_turned_eq_zero : ∀ (A : Theory.{0} ℚ 1) {ι : Type} [Fintype ι] [LinearOrder ι]
    {L : ι → SphereLink} {T : SphereLink} (D D' : Diagram L T)
    (g : ι → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hg : ∀ i, (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (g i))
    (hL : ∀ i, (L i).IsMappedTo (g i) (L i)), D'.surface = D.surface →
    (∀ i, (D.ball i).image = (D'.ball i).image) →
    (∀ i p, (D.ball i).sphereMap p = (D'.ball i).sphereMap (g i p)) →
    ∀ (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)), A.evaluate D d v = 0 →
      A.evaluate D' d (fun i => A.transport (g i) (hg i) (L i) (L i) (hL i) (d i) (v i)) = 0 := by
  intro A ι _ _ L T D D' g hg hL hS hb hs d v hv
  have key := A.evaluate_natural' D D' (Diffeomorph.refl (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞)
    (Equiv.refl ι) g (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
    ⟨by simp [hS], by simp [hS, tangentMap_id], by simp [hS, tangentMap_id],
      fun i => by simp [hb i], hs, hg, hL⟩
    (Manifold.Orientation.Preserves.id _) (by simp) (fun _ => rfl)
    (Manifold.Orientation.Preserves.id _) ⟨by simp [tangentMap_id], by simp [tangentMap_id]⟩
    d d v (fun i => A.transport (g i) (hg i) (L i) (L i) (hL i) (d i) (v i)) fun _ => rfl
  rw [hv, map_zero, map_zero, smul_zero] at key
  exact (map_eq_zero_iff _ (DirectSum.of_injective (β := fun q => A.space T q) _)).1 key

/-- Every diagram is isotopic rel boundary to itself. -/
theorem isIsotopicRel_refl : ∀ {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}
    (D : Diagram L T), D.IsIsotopicRel D := by
  intro ι _ L T D
  classical
  obtain ⟨S, _, _, _, _, _, oS, f, ν, hf, hinj, -, hν, hproj, htan, hcar, hbd, hfr, hnor⟩ :=
    D.surface.exists_parametrization'
  let K : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    Function.extend f (fun s => (ν s).snd) 0
  have hK : ∀ s, K (f s) = (ν s).snd := fun s => hinj.extend_apply _ _ s
  have hn : D.surface.normal = (fun x => (⟨x, K x⟩ :
      TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) '' D.surface.carrier := by
    rw [hnor, hcar, ← Set.range_comp]
    congr 1
    funext s
    exact Bundle.TotalSpace.ext (hproj s) (heq_of_eq (hK s).symm)
  refine ⟨fun _ _ _ => rfl, fun _ => Diffeomorph.refl (𝓡 4) _ ∞, fun _ => K, ?_, fun _ => rfl,
    fun _ _ => ⟨rfl, fun _ => rfl⟩, by simp, by simp [tangentMap_id], ?_, ?_,
    fun _ _ _ _ => rfl, by simp [tangentMap_id, hn], hn⟩
  · exact contDiff_snd
  · refine ContinuousOn.comp (g := K) (t := D.surface.carrier) ?_ continuousOn_snd
      fun x hx => hx.2
    have he : Topology.IsClosedEmbedding f := hf.continuous.isClosedEmbedding hinj
    have hc : Continuous fun s => (ν s).snd := by
      have := (tangentBundleModelSpaceHomeomorph (𝓡 4)).continuous.comp hν.continuous
      exact this.snd
    rw [hcar, continuousOn_iff_continuous_domRestrict]
    refine (he.isEmbedding.toHomeomorph.comp_continuous_iff').1 ?_
    exact hc.congr fun s => (hK s).symm
  · rintro t - q hq h
    rw [hfr] at hq
    obtain ⟨s, b, -, rfl⟩ := hq
    simp only [hK] at h
    obtain ⟨a₀, a₁, e⟩ := Submodule.mem_span_pair.1 h
    refine htan s (a₀ • b 0 + a₁ • b 1) (Bundle.TotalSpace.ext (hproj s) (heq_of_eq ?_))
    rw [map_add, map_smul, map_smul]
    exact e.symm

/-- Diagrams with balls of different sizes are not isotopic rel boundary. -/
theorem exists_not_isIsotopicRel :
    ∃ D D' : Diagram (fun _ : Unit => SphereLink.empty) SphereLink.empty,
      ¬ D.IsIsotopicRel D' := by
  let mk : (r : ℝ) → (hr : 0 < r) → r < 1 →
      Diagram (fun _ : Unit => SphereLink.empty) SphereLink.empty := fun r hr h1 =>
    ⟨fun _ => Ball.affine 0 r hr, Surface.empty,
      fun i j h => absurd rfl h, fun _ => by simp [Surface.empty],
      fun _ => ⟨by simp [Surface.empty], fun v hv => hv.elim, by simp [OrientedFramedLink.empty]⟩,
      fun _ => (by
        rintro _ ⟨p, hp, rfl⟩
        rw [mem_ball_zero_iff]
        have := mem_closedBall_zero_iff.1 hp
        simp [Ball.affine, norm_smul, abs_of_pos hr]
        nlinarith),
      Set.empty_subset _,
      ⟨by simp [Surface.empty], fun v hv => hv.elim, by simp [OrientedFramedLink.empty]⟩,
      by simp [Surface.empty]⟩
  refine ⟨mk (1 / 2) (by norm_num) (by norm_num), mk (1 / 4) (by norm_num) (by norm_num),
    fun h => ?_⟩
  have h' := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0)
    (h.1 () (EuclideanSpace.single 0 1) (by simp))
  simp [mk, Ball.affine] at h'

/-- **The outer sphere rests.**  An isotopy of `ℝ⁴` that rests on the ball, but not on the outer
sphere, carries the radial diagram over two circles to one whose tubes exchange the circles.  The
two are not isotopic rel boundary. -/
theorem exists_not_isIsotopicRel_turned :
    ∃ (K : SphereLink) (D D' : Diagram (fun _ : Unit => K) K)
      (F : ℝ → EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4)),
      D.IsRadial ∧ D'.ball = D.ball ∧
      ContDiff ℝ ∞ (fun x : ℝ × EuclideanSpace ℝ (Fin 4) => F x.1 x.2) ∧ (∀ x, F 0 x = x) ∧
      (∀ t, ∀ x ∈ (D.ball ()).image, F t x = x) ∧
      F 1 '' D.surface.carrier = D'.surface.carrier ∧
      Prod.map (tangentMap (𝓡 4) (𝓡 4) (F 1)) (tangentMap (𝓡 4) (𝓡 4) (F 1)) ''
        D.surface.frames = D'.surface.frames ∧
      tangentMap (𝓡 4) (𝓡 4) (F 1) '' D.surface.normal = D'.surface.normal ∧
      ¬ D.IsIsotopicRel D' := by
  obtain ⟨D, hD, hb⟩ := Diagram.exists_isRadial Exchange.circles.link one_half_pos one_half_lt_one
  obtain ⟨D', hb', hS⟩ := Exchange.exists_turned hb
  exact ⟨_, D, D', Exchange.shells, hD, hb', Exchange.contDiff_turn_angle 1, Exchange.shells_zero,
    fun t _ hx => Exchange.shells_eq_self_of_mem hb t hx, by rw [hS]; rfl, by rw [hS]; rfl,
    by rw [hS]; rfl, Exchange.not_isIsotopicRel hD hb hS⟩

/-- **Isotopies keep the framing.**  A torus in the ball with the framing that points inwards is not
isotopic to the same torus with a framing that turns once along a circle. -/
theorem exists_not_isIsotopicRel_framing :
    ∃ (T : SphereLink) (D D' : Diagram (Fin.elim0 : Fin 0 → SphereLink) T), T.carrier = ∅ ∧
      D'.surface.carrier = D.surface.carrier ∧ D'.surface.frames = D.surface.frames ∧
        ¬ D.IsIsotopicRel D' :=
  FramedTorus.exists_not_isIsotopicRel

/-- A label killed by a diagram is killed by every diagram isotopic to it rel boundary. -/
theorem evaluate_isotopic_eq_zero : ∀ (A : Theory.{0} ℚ 1) {ι : Type} [Fintype ι] [LinearOrder ι]
    {L : ι → SphereLink} {T : SphereLink} (D D' : Diagram L T), D.IsIsotopicRel D' →
    ∀ (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)), A.evaluate D d v = 0 →
      A.evaluate D' d v = 0 := by
  intro A ι _ _ L T D D' h d v hv
  have key := A.evaluate_isotopic' D D' h d v
  rw [hv, map_zero] at key
  exact (map_eq_zero_iff _ (DirectSum.of_injective (β := fun q => A.space T q) _)).1 key

/-- **Example at every level.**  For each `N`, so for `N = 2`, a lasagna algebra is not zero: in
the theory of the empty link the empty diagram has the value `1`. -/
theorem evaluate_emptyTheory_empty (N : ℕ) :
    EmptyTheory.coefficient ℚ SphereLink.empty _
      ((emptyTheory ℚ N).evaluate Diagram.empty Fin.elim0 fun i => i.elim0) = 1 :=
  (EmptyTheory.coefficient_evaluate ℚ Diagram.empty rfl Fin.elim0 fun i => i.elim0).trans (by simp)

/-- A link with points has the module zero in the theory of the empty link. -/
theorem subsingleton_emptyTheory_space (N : ℕ) (p : ℤ × ℤ) (x : (emptyTheory ℚ N).space roundUnknot p) :
    x = 0 := by
  have h0 : EmptyTheory.coefficient ℚ roundUnknot p x = 0 :=
    EmptyTheory.coefficient_of_not ℚ (fun h => ?_) x
  · exact (EmptyTheory.scalar_coefficient ℚ roundUnknot p x).symm.trans
      ((congrArg _ h0).trans (map_zero _))
  exact Set.notMem_empty _ (h.2.subset
    (⟨_, ⟨0, 1, one_pos, rfl⟩, rfl⟩ : Knot.SphereTube.greatCircle 0 0 ∈ roundUnknot.carrier))

/-- The flat disc has Euler characteristic `1`. -/
theorem eulerCharacteristic_range_disc :
    AlgebraicTopology.eulerCharacteristic (Set.range FlatDisc.disc) = 1 := by
  have hr : Set.range FlatDisc.disc =
      FlatDisc.plane '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s.val, mem_closedBall_zero_iff.2 s.norm_val_le, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨Kirby.UnknotZeroTrace.Disc.mk y (mem_closedBall_zero_iff.1 hy),
        congrArg FlatDisc.plane (Kirby.UnknotZeroTrace.Disc.val_mk _ _)⟩
  have hc : Convex ℝ (Set.range FlatDisc.disc) := by
    rw [hr]
    exact (convex_closedBall _ _).linear_image FlatDisc.plane.toLinearMap
  have hn : (Set.range FlatDisc.disc).Nonempty := by
    rw [hr]
    exact ⟨_, 0, mem_closedBall_self zero_le_one, rfl⟩
  have := hc.contractibleSpace hn
  exact AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_contractible
    (Set.range FlatDisc.disc)

/-- **The shift at every level.**  The flat disc moves the quantum degree by `1 - N`: for
`N = 2` down by one. -/
theorem exists_degree_disc (N : ℕ) :
    ∃ S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)), S.carrier = Set.range FlatDisc.disc ∧
      S.degree N (Fin.elim0 : Fin 0 → ℤ × ℤ) = (0, 1 - (N : ℤ)) := by
  refine ⟨⟨_, _, _, _, Kirby.UnknotZeroTrace.Disc, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Kirby.UnknotZeroTrace.Disc.orientation, FlatDisc.disc,
    FlatDisc.discField, FlatDisc.contMDiff_disc, FlatDisc.disc_injective,
    FlatDisc.mfderiv_disc_injective, FlatDisc.contMDiff_discField, fun _ => rfl,
    FlatDisc.discField_ne, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  refine (degree_of_eulerCharacteristic_eq_one N _ ?_ _).trans (by simp)
  exact eulerCharacteristic_range_disc

/-- **A value at `N = 2`.**  In a lasagna algebra with rank one in every bidegree the disc over
the great circle has the value `1` in bidegree `(0, -1)`, which is not bidegree `(0, 1)`. -/
theorem exists_evaluate_disc_two :
    ∃ (T : SphereLink) (D : Diagram (Fin.elim0 : Fin 0 → SphereLink) T),
      T.carrier.Nonempty ∧
      DirectSum.of (fun _ : ℤ × ℤ => ℚ) (D.surface.degree 2 (Fin.elim0 : Fin 0 → ℤ × ℤ))
          ((ShiftedTheory.shiftedTheory ℚ 2).evaluate D Fin.elim0 fun i => i.elim0) =
        DirectSum.of (fun _ : ℤ × ℤ => ℚ) (0, -1) 1 := by
  obtain ⟨T, D, hT, -, hc⟩ := exists_diagram_greatCircle
  refine ⟨T, D, ?_, ?_⟩
  · rw [hT]
    exact ⟨_, Set.mem_iUnion.2 ⟨0, 0, rfl⟩⟩
  have hd : D.surface.degree 2 (Fin.elim0 : Fin 0 → ℤ × ℤ) = (0, -1) :=
    (degree_of_eulerCharacteristic_eq_one 2 _ (hc ▸ eulerCharacteristic_range_disc) _).trans
      (by simp)
  have hv : (show ℚ from
      (ShiftedTheory.shiftedTheory ℚ 2).evaluate D Fin.elim0 fun i => i.elim0) = 1 := by
    simp only [ShiftedTheory.shiftedTheory]
    refine (ShiftedTheory.oddFreeProduct_apply _ _ _).trans ?_
    rw [if_pos (show ShiftedTheory.AtMostOneOdd (Fin.elim0 : Fin 0 → ℤ × ℤ) from fun i => i.elim0)]
    exact Finset.prod_empty
  rw [hd]
  exact congrArg _ hv

/-- **Non-example.**  A ball off the origin, without surface, is not radial over the empty
link. -/
theorem exists_not_isRadial_empty :
    ∃ (K : SphereLink) (D : Diagram (fun _ : Unit => K) K), K.carrier = ∅ ∧
      D.surface.carrier = ∅ ∧ ¬ D.IsRadial := by
  let c : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 (1 / 4)
  have hc : ‖c‖ = 1 / 4 := by simp [c]
  refine ⟨SphereLink.empty, ⟨fun _ => Ball.affine c (1 / 4) (by norm_num), Surface.empty,
    fun i j h => absurd rfl h, fun _ => by simp [Surface.empty],
    fun _ => ⟨by simp [Surface.empty], fun v hv => hv.elim, by simp [OrientedFramedLink.empty]⟩,
    fun _ => ?_, Set.empty_subset _,
    ⟨by simp [Surface.empty], fun v hv => hv.elim, by simp [OrientedFramedLink.empty]⟩,
    by simp [Surface.empty]⟩, OrientedFramedLink.carrier_empty, rfl, fun h => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [mem_ball_zero_iff]
    have := mem_closedBall_zero_iff.1 hp
    refine (norm_add_le c ((1 / 4 : ℝ) • p)).trans_lt ?_
    rw [hc, norm_smul]
    norm_num
    linarith
  · obtain ⟨r, -, -, hb, -, -⟩ := h
    have h0 := hb 0 (mem_closedBall_self zero_le_one)
    simp [Ball.affine, c] at h0

/-- **Non-example and isotopy.**  The round annulus with its framing stretched in the middle has
the balls, points and bases of the radial annulus; it is not radial, and it is isotopic rel
boundary to the radial one. -/
theorem exists_isIsotopicRel_not_isRadial :
    ∃ D D' : Diagram (fun _ : Unit => roundUnknot) roundUnknot, D.IsRadial ∧ ¬ D'.IsRadial ∧
      D'.surface.carrier = D.surface.carrier ∧ D.IsIsotopicRel D' := by
  obtain ⟨D, hD, hr, hc, hfr, hn⟩ := RoundAnnulus.exists_diagram
  obtain ⟨D', hb', hc', hbd', hfr', hn'⟩ := RoundAnnulus.exists_stretched hD hr
  have hplane : ∀ x ∈ D.surface.carrier, ∃ y : EuclideanSpace ℝ (Fin 2),
      1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 1 ∧ x = FlatDisc.plane y :=
    fun x hx => RoundAnnulus.exists_plane_of_mem_cone (by norm_num) (hc.subset hx)
  have hfield : ∀ w ∈ D.surface.normal, w = ⟨w.proj, ‖w.proj‖ • FlatDisc.normalVector⟩ :=
    fun w hw => RoundAnnulus.coneFraming_eq (by norm_num) (hn.subset hw)
  refine ⟨D, D', hD, fun h => ?_, hc', fun i p _ => by rw [hb'],
    fun _ => Diffeomorph.refl (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞,
    fun t x => ((1 + t * RoundAnnulus.bump x) * ‖x‖) • FlatDisc.normalVector, contDiff_snd,
    fun x => rfl, fun t p => ⟨rfl, fun i => rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨-, -, hn''⟩ := h.surface_eq (r := 1 / 2) (fun q hq => by rw [hb']; exact hr q hq)
    let x : EuclideanSpace ℝ (Fin 4) := (3 / 4 : ℝ) • (FlatDisc.plane (RoundAnnulus.circle 0))
    have hx : x ∈ D.surface.carrier := hc.symm ▸
      ⟨Knot.SphereTube.greatCircle 0 0, ⟨_, ⟨0, 1, one_pos, rfl⟩, rfl⟩, 3 / 4,
        ⟨by norm_num, by norm_num⟩,
        congrArg ((3 / 4 : ℝ) • ·) (FlatDisc.coe_greatCircle_eq_plane 0).symm⟩
    have hxn : ‖x‖ = 3 / 4 := by
      rw [norm_smul, FlatDisc.norm_plane, RoundAnnulus.norm_circle]
      norm_num
    have hw := RoundAnnulus.coneFraming_eq (r := 1 / 2) (by norm_num)
      (hn''.subset (hn'.symm.subset (Set.mem_image_of_mem _ hx)))
    have hv := congrArg (fun q : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) =>
      (show EuclideanSpace ℝ (Fin 4) from q.2) 2) hw
    simp [FlatDisc.normalVector, hxn] at hv
    exact RoundAnnulus.bump_ne_zero hxn (by linarith)
  · exact (Set.image_id' _).trans hc'.symm
  · rw [hfr', show ((Diffeomorph.refl (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ : _ → _)) = id from rfl,
      tangentMap_id, Prod.map_id, Set.image_id]
  · exact ((((continuous_const.add (continuous_fst.mul
      (RoundAnnulus.contDiff_bump.continuous.comp continuous_snd))).mul
        (continuous_norm.comp continuous_snd))).smul continuous_const).continuousOn
  · intro t ht w hw hmem
    have hw' := hfr' ▸ hw
    obtain ⟨y, u, v, -, -, rfl⟩ := hfr hw'
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hmem
    have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 2) hab
    simp [FlatDisc.normalVector, FlatDisc.plane_apply] at h2
    obtain ⟨z, hz, hz', ez⟩ := hplane _ (D.surface.proj_mem_carrier_of_mem_frames hw').1
    have hy : ‖FlatDisc.plane y‖ = ‖z‖ := by
      rw [show FlatDisc.plane y = FlatDisc.plane z from ez, FlatDisc.norm_plane]
    have hb0 : 0 ≤ RoundAnnulus.bump (FlatDisc.plane y) :=
      RoundAnnulus.bump_nonneg (hy ▸ hz) (hy ▸ hz')
    rcases h2 with h2 | ⟨h20, h21⟩
    · rw [FlatDisc.plane_apply] at hb0
      nlinarith [mul_nonneg ht.1 hb0]
    · have hy0 : y = 0 := by
        ext i
        fin_cases i <;> simp [h20, h21]
      rw [hy0, map_zero, norm_zero] at hy
      linarith
  · intro t _ x hx
    rw [hbd', D.boundary_eq'] at hx
    have hb0 : RoundAnnulus.bump x = 0 := by
      rcases hx with ⟨p, -, rfl⟩ | hx'
      swap
      obtain ⟨i, p, -, rfl⟩ := Set.mem_iUnion.1 hx'
      rotate_left
      · simp [RoundAnnulus.bump, show Ball.standard.sphereMap p = (p : EuclideanSpace ℝ (Fin 4))
          from rfl]
      · rw [show (D.ball ()).sphereMap p = (1 / 2 : ℝ) • (p : EuclideanSpace ℝ (Fin 4)) from
          hr _ (sphere_subset_closedBall p.2)]
        simp [RoundAnnulus.bump, norm_smul]
        norm_num
    simp [hb0]
  · rw [show ((Diffeomorph.refl (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ : _ → _)) = id from rfl,
      tangentMap_id, Set.image_id, hc']
    refine (Eq.trans ?_ (congrArg _ D.surface.proj_image_normal))
    rw [Set.image_image]
    exact (Set.image_id _).symm.trans (Set.image_congr fun w hw =>
      (hfield w hw).trans (Bundle.TotalSpace.ext rfl (heq_of_eq (by simp; rfl))))
  · rw [hn', hc']
    simp only [one_mul]

/-- **The framing matters.**  Some diagram has the ball and the points of a radial one, is
isotopic to it rel boundary and is not radial. -/
theorem exists_framing_not_isRadial :
    ∃ (K : SphereLink) (D D' : Diagram (fun _ : Unit => K) K), D.IsRadial ∧ ¬ D'.IsRadial ∧
      D'.surface.carrier = D.surface.carrier ∧ D.IsIsotopicRel D' :=
  ⟨roundUnknot, exists_isIsotopicRel_not_isRadial⟩

/-- A diagram isotopic rel boundary to a radial one, such as the stretched annulus, acts as the
identity in every lasagna algebra, of every level. -/
theorem evaluate_isotopic_radial {K : SphereLink} (D D' : Diagram (fun _ : Unit => K) K)
    (h : D.IsRadial) (h' : D.IsIsotopicRel D') (p : ℤ × ℤ) (x : A.space K p) :
    DirectSum.of (fun q => A.space K q) (D'.surface.degree N fun _ => p)
        (A.evaluate D' (fun _ => p) fun _ => x) =
      DirectSum.of (fun q => A.space K q) p x :=
  (A.evaluate_isotopic' D D' h' (fun _ => p) fun _ => x).trans (A.evaluate_radial' D h p x)

/-- Diagrams isotopic rel boundary have the same degree, at every level. -/
theorem degree_eq_of_isIsotopicRel (n : ℕ) {ι : Type} [Fintype ι] {L : ι → SphereLink}
    {T : SphereLink} {D D' : Diagram L T} (h : D.IsIsotopicRel D') (d : ι → ℤ × ℤ) :
    D.surface.degree n d = D'.surface.degree n d := by
  obtain ⟨-, F, H, -, -, -, hc, -⟩ := h
  have e : D.surface.carrier ≃ₜ D'.surface.carrier :=
    ((F 1).toHomeomorph.image D.surface.carrier).trans (Homeomorph.setCongr hc)
  simp [Surface.degree,
    AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_homeomorph_invariant e]

/-- **Non-example.**  The reflection of the coordinate `x₂` fixes the round annulus pointwise and
turns its framing round: it does not carry the annulus to itself. -/
theorem exists_not_isCarriedTo :
    ∃ D : Diagram (fun _ : Unit => roundUnknot) roundUnknot,
      (∀ x ∈ D.surface.carrier, RoundAnnulus.flip 2 x = x) ∧
      ∀ g, ¬ IsCarriedTo (RoundAnnulus.flip 2) (Equiv.refl Unit) g D.ball
        (fun _ => roundUnknot) D.surface D.ball (fun _ => roundUnknot) D.surface := by
  obtain ⟨D, hD, hr, hc, -, hn⟩ := RoundAnnulus.exists_diagram
  refine ⟨D, fun x hx => ?_, fun g h => ?_⟩
  · obtain ⟨y, -, -, rfl⟩ := RoundAnnulus.exists_plane_of_mem_cone (by norm_num) (hc.subset hx)
    ext i
    rw [RoundAnnulus.flip_apply]
    fin_cases i <;> simp [FlatDisc.plane_apply]
  · have hmem : (⟨(1 : ℝ) • ((Knot.SphereTube.greatCircle 0 0 :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)),
        (1 : ℝ) • FlatDisc.normalVector⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) ∈
        D.surface.normal := hn.symm ▸
      ⟨(Knot.SphereTube.tube 0).coreField 1 0 0, ⟨0, rfl⟩, 1, ⟨by norm_num, le_rfl⟩,
        Bundle.TotalSpace.ext (congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
            (1 : ℝ) • (p : EuclideanSpace ℝ (Fin 4)))
            ((Knot.SphereTube.tube 0).proj_coreField 1 0 0).symm)
          (heq_of_eq (congrArg ((1 : ℝ) • ·) (RoundAnnulus.sphereVec_coreField 0).symm))⟩
    have hw := RoundAnnulus.coneFraming_eq (r := 1 / 2) (by norm_num)
      (hn.subset (h.2.2.1.subset (Set.mem_image_of_mem _ hmem)))
    have hv := congrArg (fun q : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) =>
      (show EuclideanSpace ℝ (Fin 4) from q.2) 2) hw
    have hd := fun u : EuclideanSpace ℝ (Fin 4) => DFunLike.congr_fun
      ((RoundAnnulus.flip 2).toContinuousLinearEquiv.hasFDerivAt
        (x := (1 : ℝ) • ((Knot.SphereTube.greatCircle 0 0 :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)))).hasMFDerivAt.mfderiv u
    simp only [tangentMap] at hv
    erw [hd] at hv
    simp [FlatDisc.normalVector] at hv
    change RoundAnnulus.flip 2 (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 2 = 1 at hv
    rw [RoundAnnulus.flip_apply] at hv
    simp at hv
    linarith

/-- The sign of exchanging two labels: it is `-1` exactly if both homological degrees are odd; the
quantum degrees and the identity renumbering never matter. -/
theorem koszulSign_values :
    koszulSign (Equiv.swap (0 : Fin 2) 1) ![(1, 0), (1, 5)] = -1 ∧
    koszulSign (Equiv.swap (0 : Fin 2) 1) ![(3, 2), (-1, 0)] = -1 ∧
    koszulSign (Equiv.swap (0 : Fin 2) 1) ![(1, 1), (2, 1)] = 1 ∧
    koszulSign (Equiv.swap (0 : Fin 2) 1) ![(0, 3), (3, 3)] = 1 ∧
    koszulSign (Equiv.refl (Fin 2)) ![(1, 0), (1, 0)] = 1 ∧
    koszulSign ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) ![(1, 0), (1, 0), (1, 0)] = 1 :=
  by decide

/-- **Exchanging odd labels.**  In every lasagna algebra two odd labels of a diagram, taken in the
other order, give minus the value. -/
theorem evaluate_exchange_odd : ∀ (A : Theory.{0} ℚ 1) {L : Fin 2 → SphereLink} {T : SphereLink}
    (D : Diagram L T) (D' : Diagram (fun i => L (Equiv.swap 0 1 i)) T),
    D'.surface = D.surface → (∀ i, D'.ball i = D.ball (Equiv.swap 0 1 i)) →
    ∀ (d : Fin 2 → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)), (∀ i, Odd (d i).1) →
      DirectSum.of (fun q => A.space T q) (D.surface.degree 1 d) (A.evaluate D d v) =
        -DirectSum.of (fun q => A.space T q)
          (D'.surface.degree 1 fun i => d (Equiv.swap 0 1 i))
          (A.evaluate D' (fun i => d (Equiv.swap 0 1 i)) fun i => v (Equiv.swap 0 1 i)) := by
  intro A L T D D' hS hb d v hd
  have hid : ∀ K : SphereLink, K.IsMappedTo
      (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) K :=
    fun K => ⟨by simp [tangentMap_id], by simp [tangentMap_id]⟩
  have key := A.evaluate_natural' D' D (Diffeomorph.refl (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞)
    (Equiv.swap 0 1) (fun _ => Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
    (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
    ⟨by simp [hS], by simp [hS, tangentMap_id], by simp [hS, tangentMap_id],
      fun i => by simp [hb i], fun i p => by simp [hb i],
      fun _ => Manifold.Orientation.Preserves.id _, fun i => hid _⟩
    (Manifold.Orientation.Preserves.id _) (by simp) (fun _ => rfl)
    (Manifold.Orientation.Preserves.id _) (hid T)
    (fun i => d (Equiv.swap 0 1 i)) d (fun i => v (Equiv.swap 0 1 i)) v
    fun i => by rw [A.transport_refl']
  have hsign : koszulSign (Equiv.swap (0 : Fin 2) 1) (fun i => d (Equiv.swap 0 1 i)) = -1 := by
    have h : Odd ((d 1).1 * (d 0).1) := (hd 1).mul (hd 0)
    simp [koszulSign, Fin.prod_univ_two, h.neg_one_zpow]
  erw [A.transport_refl'] at key
  rw [hsign] at key
  simpa using key

/-- **Odd labels.**  There is a lasagna algebra in which every diagram has a value that is not zero
on some labels of which any two given ones are odd. -/
theorem exists_odd_evaluate_ne_zero : ∃ A : Theory.{0} ℚ 1, ∀ (ι : Type) [Fintype ι]
    [LinearOrder ι] (L : ι → SphereLink) (T : SphereLink) (D : Diagram L T) (i j : ι), i ≠ j →
    ∃ (d : ι → ℤ × ℤ) (v : ∀ k, A.space (L k) (d k)),
      (d i).1 = 1 ∧ (d j).1 = 1 ∧ A.evaluate D d v ≠ 0 := by
  refine ⟨Exterior.theory ℚ, fun ι _ _ L T D i j hij => ?_⟩
  let d : ι → ℤ × ℤ := fun k => (if k = i then (1, 0) else 0) + if k = j then (1, 1) else 0
  have hd : ∀ k, Exterior.IsMonomial (d k) := fun k => by
    by_cases hi : k = i
    · simp [d, hi, hij, Exterior.IsMonomial]
    · by_cases hj : k = j
      · simp [d, hj, hij.symm, Exterior.IsMonomial]
      · simp [d, hi, hj, Exterior.IsMonomial]
  have hs : ∑ k, d k = (2, 1) := by simp [d, Finset.sum_add_distrib]
  refine ⟨d, fun k => (⟨1, Or.inl (hd k)⟩ : Exterior.piece ℚ (d k)), by simp [d, hij],
    by simp [d, hij.symm], fun h => ?_⟩
  have h1 : Exterior.coefficient ℚ d * ∏ k : ι, (1 : ℚ) = 0 := congrArg Subtype.val h
  rw [Exterior.coefficient, if_pos (by simp [hs, Exterior.IsMonomial])] at h1
  simp at h1

/-- **The one-input-ball part is functorial.**  A diagram with one ball inserted into another
gives the composite of the two homomorphisms. -/
theorem evaluate_comp_oneBall {L K T : SphereLink} (D₁ : Diagram (fun _ : Unit => L) K)
    (D₂ : Diagram (fun i : Option Empty => i.elim K fun e => e.elim) T)
    (D₂' : Diagram (fun _ : Unit => K) T)
    (D : Diagram (Sum.elim (fun _ : Unit => L) fun e : Empty => e.elim) T)
    (D' : Diagram (fun _ : Unit => L) T)
    (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface)
    (hS : D'.surface = D.surface) (hb : D'.ball () = D.ball (.inl ()))
    (hS₂ : D₂'.surface = D₂.surface) (hb₂ : D₂'.ball () = D₂.ball none)
    (p : ℤ × ℤ) (x : A.space L p) :
    DirectSum.of (fun q => A.space T q) (D'.surface.degree N fun _ => p)
        (A.evaluate D' (fun _ => p) fun _ => x) =
      DirectSum.of (fun q => A.space T q)
        (D₂'.surface.degree N fun _ => D₁.surface.degree N fun _ => p)
        (A.evaluate D₂' (fun _ => D₁.surface.degree N fun _ => p)
          fun _ => A.evaluate D₁ (fun _ => p) fun _ => x) := by
  have : Subsingleton (Unit ⊕ Empty) := (Equiv.sumEmpty Unit Empty).subsingleton
  have : Subsingleton (Option Empty) := (Equiv.ofUnique (Option Empty) Unit).subsingleton
  let _ := sumOrder Unit Empty
  let _ := optionOrder Empty
  have hid : ∀ K : SphereLink, K.IsMappedTo
      (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) K :=
    fun K => ⟨by simp [tangentMap_id], by simp [tangentMap_id]⟩
  have same : ∀ {ι : Type} [Fintype ι] [LinearOrder ι] [Subsingleton ι] {M : ι → SphereLink}
      {K' : SphereLink} (e : Unit ≃ ι) (E' : Diagram (fun _ : Unit => K') T) (E : Diagram M T)
      (hM : ∀ u, M (e u) = K') (_ : E'.surface = E.surface) (_ : E'.ball () = E.ball (e ()))
      (q : ℤ × ℤ) (y : A.space K' q) (d : ι → ℤ × ℤ) (v : ∀ i, A.space (M i) (d i))
      (_ : d (e ()) = q) (_ : HEq (v (e ())) y),
      DirectSum.of (fun q => A.space T q) (E.surface.degree N d) (A.evaluate E d v) =
        DirectSum.of (fun q => A.space T q) (E'.surface.degree N fun _ => q)
          (A.evaluate E' (fun _ => q) fun _ => y) := by
    intro ι _ _ _ M K' e E' E hM hE hball q y d v hd hv
    obtain rfl : M = fun _ => K' :=
      funext fun i => (congrArg M (Subsingleton.elim i (e ()))).trans (hM ())
    obtain rfl : d = fun _ => q :=
      funext fun i => (congrArg d (Subsingleton.elim i (e ()))).trans hd
    have key := A.evaluate_natural' E' E (Diffeomorph.refl (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞)
      e (fun _ => Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
      (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
      ⟨by simp [hE], by simp [hE, tangentMap_id], by simp [hE, tangentMap_id],
        fun _ => by simp [hball], fun _ p => by simp [hball],
        fun _ => Manifold.Orientation.Preserves.id _, fun _ => hid K'⟩
      (Manifold.Orientation.Preserves.id _) (by simp) (fun _ => rfl)
      (Manifold.Orientation.Preserves.id _) (hid T) (fun _ => q) (fun _ => q) (fun _ => y) v
      fun _ => by rw [A.transport_refl', eq_of_heq hv]
    erw [A.transport_refl'] at key
    rwa [koszulSign_of_subsingleton, Units.val_one, one_smul] at key
  have key := A.evaluate_comp' D₁ D₂ D h (fun _ => p) (fun e : Empty => e.elim) (fun _ => x)
    fun e => e.elim
  rw [same (Equiv.sumEmpty Unit Empty).symm D' D (fun _ => rfl) hS hb p x _ _ rfl HEq.rfl,
    same (Equiv.ofUnique Unit (Option Empty)) D₂' D₂ (fun _ => rfl) hS₂ hb₂
      (D₁.surface.degree N fun _ => p) (A.evaluate D₁ (fun _ => p) fun _ => x) _ _ rfl HEq.rfl]
    at key
  exact key

/-- The frames of a radial diagram are those of the product over the link. -/
theorem frames_of_isRadial {K : SphereLink} (D : Diagram (fun _ : Unit => K) K) (h : D.IsRadial) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ D.surface.frames = K.coneFrames r := by
  have hrad := h
  obtain ⟨r, h0, h1, hr, -⟩ := h
  exact ⟨r, h0, h1, (hrad.surface_eq hr).2.1⟩

/-- A radial diagram moves no bidegree. -/
theorem degree_of_isRadial {K : SphereLink} (D : Diagram (fun _ : Unit => K) K) (h : D.IsRadial)
    (n : ℕ) (p : ℤ × ℤ) : D.surface.degree n (fun _ : Unit => p) = p := by
  simp [Surface.degree, ShiftedTheory.eulerCharacteristic_of_isRadial h, Prod.mk_zero_zero]

/-- **Mapping cylinders.**  The radial diagram with its ball parametrised through a diffeomorphism
`g` of the sphere induces the isomorphism of `g`. -/
theorem evaluate_mappingCylinder {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    {K K' : SphereLink} (hK : K.IsMappedTo g K')
    (D : Diagram (fun _ : Unit => K) K') (D' : Diagram (fun _ : Unit => K') K')
    (h' : D'.IsRadial) (hS : D'.surface = D.surface)
    (hb : (D.ball ()).image = (D'.ball ()).image)
    (hs : ∀ p, (D.ball ()).sphereMap p = (D'.ball ()).sphereMap (g p))
    (p : ℤ × ℤ) (x : A.space K p) :
    DirectSum.of (fun q => A.space K' q) (D.surface.degree N fun _ => p)
        (A.evaluate D (fun _ => p) fun _ => x) =
      DirectSum.of (fun q => A.space K' q) p (A.transport g hg K K' hK p x) := by
  have hid : ∀ K : SphereLink, K.IsMappedTo
      (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) K :=
    fun K => ⟨by simp [tangentMap_id], by simp [tangentMap_id]⟩
  have key := A.evaluate_natural' D D' (Diffeomorph.refl (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞)
    (Equiv.refl Unit) (fun _ => g) (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
    ⟨by simp [hS], by simp [hS, tangentMap_id], by simp [hS, tangentMap_id],
      fun i => by simp [hb], fun i q => by simp [hs q], fun _ => hg, fun _ => hK⟩
    (Manifold.Orientation.Preserves.id _) (by simp) (fun _ => rfl)
    (Manifold.Orientation.Preserves.id _) (hid K') (fun _ => p) (fun _ => p) (fun _ => x)
    (fun _ => A.transport g hg K K' hK p x) fun _ => rfl
  rw [A.evaluate_radial' D' h' p _] at key
  erw [A.transport_refl', koszulSign_of_subsingleton, Units.val_one, one_smul] at key
  exact key.symm

/-- **Over the integers.**  Bigraded abelian groups are the case `R = ℤ`: there too a lasagna
algebra exists at every level, and it is not zero. -/
theorem exists_integral_theory (N : ℕ) :
    ∃ A : Theory.{0} ℤ N, ∃ (v : A.space SphereLink.empty
      (Diagram.empty.surface.degree N (Fin.elim0 : Fin 0 → ℤ × ℤ))),
      v = A.evaluate Diagram.empty Fin.elim0 (fun i => i.elim0) ∧ v ≠ 0 := by
  refine ⟨emptyTheory ℤ N, _, rfl, fun h => ?_⟩
  have e := EmptyTheory.coefficient_evaluate ℤ (N := N) Diagram.empty rfl Fin.elim0 fun i => i.elim0
  erw [h, map_zero] at e
  rw [Finset.univ_eq_empty, Finset.prod_empty] at e
  exact zero_ne_one e

section filling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W} {bd : OrientedFramedLink I W}
  {ι : Type} [Finite ι] {L : ι → SphereLink} {B : Option (Theory.{0} R N)}

/-- **Labels.**  A filling with labels in `A` is a skein, that is a filling without labels, with a
homogeneous element of the module of `L i` on the `i`-th ball for each `i`: each choice of them
occurs, once. -/
theorem exists_filling_equiv_skein_prod (A : Theory.{0} R N) :
    ∃ e : Filling o bd L R N A ≃ Filling o bd L ×
        ((i : ι) → {v : ∀ p : ℤ × ℤ, A.space (L i) p // ∃ p, ∀ q ≠ p, v q = 0}),
      ∀ F, (e F).1.ball = F.ball ∧ (e F).1.surface = F.surface ∧
        ∀ i, ((e F).2 i).1 = (F.label i).1 :=
  ⟨{ toFun := fun F => ({ F with label := () }, F.label)
     invFun := fun p => { p.1 with label := p.2 }
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ => ⟨rfl, rfl, fun _ => rfl⟩⟩

/-- **Labels in `KhR_N`.**  If `A` is functorial `gl_N` Khovanov–Rozansky homology and the `i`-th
input link is the link of a diagram `X i`, vertically framed, then a filling is a skein with a
homogeneous class of the `gl_N` homology of that diagram on the `i`-th ball for each `i`: each
choice of them occurs, once. -/
theorem exists_filling_equiv_khR {A : Theory.{0} R N} (hA : FoamCat.IsFoamKhRAlgebra A)
    (X : ι → FoamCat.DrawnLink) (hL : ∀ i, IsVerticalLink (L i) (X i).link) :
    ∃ (f : ∀ i (p : ℤ × ℤ), A.space (L i) p ≃ₗ[R]
        FoamCat.KhR.part N R (X i).diagram (FoamCat.framedDegree N (X i) p))
      (e : Filling o bd L R N A ≃ Filling o bd L × ((i : ι) → {v : ∀ p : ℤ × ℤ,
        FoamCat.KhR.part N R (X i).diagram (FoamCat.framedDegree N (X i) p) //
          ∃ p, ∀ q ≠ p, v q = 0})),
      ∀ F, (e F).1.ball = F.ball ∧ (e F).1.surface = F.surface ∧
        ∀ i p, ((e F).2 i).1 p = f i p ((F.label i).1 p) := by
  obtain ⟨f, -⟩ := hA
  obtain ⟨e, he⟩ := exists_filling_equiv_skein_prod (o := o) (bd := bd) (L := L) A
  exact ⟨fun i => f (X i) (L i) (hL i),
    e.trans ((Equiv.refl _).prodCongr (Equiv.piCongrRight fun i =>
      (Equiv.piCongrRight fun p => (f (X i) (L i) (hL i) p).toEquiv).subtypeEquiv fun v =>
        exists_congr fun p => forall₂_congr fun q _ => (LinearEquiv.map_eq_zero_iff _).symm)),
    fun F => ⟨(he F).1, (he F).2.1, fun i p => congrArg _ (congrFun ((he F).2.2 i) p)⟩⟩

/-- **Example.**  A cap of a 2-sphere over the round unknot, with the ball that it stands on, is a
filling of `ℝ⁴`, and the label of the ball may be any homogeneous element of the unknot's module. -/
theorem exists_filling_cap_label (A : Theory.{0} R N) (v : ∀ p : ℤ × ℤ, A.space roundUnknot p)
    (hv : ∃ p, ∀ q ≠ p, v q = 0) :
    ∃ F : Filling (Manifold.Orientation.euclidean 4)
        (OrientedFramedLink.empty (𝓡 4) (EuclideanSpace ℝ (Fin 4))) (fun _ : Unit => roundUnknot)
        R N A,
      (F.label ()).1 = v ∧ F.surface.carrier.Nonempty ∧ F.surface.boundary.Nonempty := by
  obtain ⟨F, h⟩ := exists_filling_cap
  exact ⟨{ F with label := fun _ => ⟨v, hv⟩ }, rfl, h⟩

/-- Without balls there is nothing to label: the surface determines the filling. -/
theorem filling_eq_of_surface_eq : ∀ {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)
    (bd : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
    (F F' : Filling (Manifold.Orientation.euclidean 4) bd (Fin.elim0 : Fin 0 → SphereLink) R N A),
    F.surface = F'.surface → F = F' := by
  rintro R _ N A bd ⟨b, S, _, _, _, _, _, _, _, l⟩ ⟨b', S', _, _, _, _, _, _, _, l'⟩ rfl
  obtain rfl : b = b' := funext fun i => i.elim0
  obtain rfl : l = l' := funext fun i => i.elim0
  rfl

/-- **No filling.**  The core circle in the boundary of `S¹ × B³` is not null-homologous, so it has no
filling, whatever the balls, their links and the labels. -/
theorem exists_link_isEmpty_labelled :
    ∃ bd : OrientedFramedLink ((𝓡 1).prod (𝓡∂ 3)) (Circle × Manifold.ClosedBall 3),
      (∃ p, bd.carrier = {x | x.2 = p}) ∧
      ∀ (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 3)) (Circle × Manifold.ClosedBall 3)) (n : ℕ)
        (L : Fin n → SphereLink) {R : Type} [CommRing R] {N : ℕ} (A : Option (Theory.{0} R N)),
        IsEmpty (Filling o bd L R N A) := by
  obtain ⟨bd, h, -, hF⟩ := exists_link_isEmpty_filling
  exact ⟨bd, h, fun o n L _ _ _ A => ⟨fun F => (hF o n L).false { F with label := () }⟩⟩

/-- **Fillings of the 4-ball.**  In the closed unit 4-ball, with a link in its boundary, a filling is
the same as a lasagna diagram with a homogeneous label on each input ball. -/
theorem filling_unitBall_diagram_label {W : Type} [TopologicalSpace W] [T2Space W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {o : Manifold.Orientation (𝓡∂ 4) W} {j : W → EuclideanSpace ℝ (Fin 4)} (hj : IsUnitBall o j)
    {bd : OrientedFramedLink (𝓡∂ 4) W}
    {K : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4))} {T : SphereLink}
    (hbd : bd.IsMappedTo j K)
    (hT : T.IsMappedTo (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4))) K) (A : Theory.{0} R N) :
    (∀ F : Filling o bd L R N A, ∃ D : Diagram L T,
        IsImageUnder j F.ball F.surface D.ball D.surface) ∧
      ∀ v : ∀ i (p : ℤ × ℤ), A.space (L i) p, (∀ i, ∃ p, ∀ q ≠ p, v i q = 0) →
        ∀ D : Diagram L T, ∃ F : Filling o bd L R N A,
          (∀ i, (F.label i).1 = v i) ∧ IsImageUnder j F.ball F.surface D.ball D.surface := by
  obtain ⟨h, h'⟩ := filling_unitBall_diagram hj hbd hT L
  refine ⟨fun F => h { F with label := () }, fun v hv D => ?_⟩
  obtain ⟨F, hF⟩ := h' D
  exact ⟨{ F with label := fun i => ⟨v i, hv i⟩ }, fun _ => rfl, hF⟩

/-- **Bare skeins.**  Balls and a surface are those of a filling exactly when the surface is properly
embedded outside the interiors of the balls, as the source asks of balls that have no
parametrisations; the input links are then unique. -/
theorem isBareSkein_iff_existsUnique_labelled (A : Theory.{0} R N) (b : ι → Ball o)
    (S : Surface I W) :
    FurtherNotions.LasagnaBalls.IsBareSkein b S bd ↔
      ∃! L : ι → SphereLink, ∃ F : Filling o bd L R N A, F.ball = b ∧ F.surface = S := by
  rw [isBareSkein_iff_existsUnique_filling]
  exact existsUnique_congr fun L =>
    ⟨fun ⟨F, h⟩ => ⟨{ F with label := fun _ => ⟨0, 0, fun _ _ => rfl⟩ }, h⟩,
      fun ⟨F, h⟩ => ⟨{ F with label := () }, h⟩⟩

/-- **Proper embedding.**  The points of the surface of a filling on the boundary of the manifold
or in one of the balls are exactly the boundary points of the surface. -/
theorem filling_surface_inter (F : Filling o bd L R N B) :
    F.surface.carrier ∩ (I.boundary W ∪ ⋃ i, (F.ball i).image) = F.surface.boundary :=
  filling_properlyEmbedded { F with label := () }

/-- The boundary link is a framed link in the boundary of the manifold. -/
theorem filling_link_tangent (F : Filling o bd L R N B) :
    bd.tangents ∪ bd.framing ⊆ (Manifold.tangentBundleWithBoundary I W).2 0 :=
  filling_boundary_tangent { F with label := () }

/-- **The sources' dimension.**  A manifold in which some filling has an input ball is
4-dimensional. -/
theorem finrank_eq_four_of_filling [Nonempty ι] (F : Filling o bd L R N B) :
    Module.finrank ℝ E = 4 :=
  filling_finrank_eq_four { F with label := () }

/-- The centres of two balls of a filling differ: the balls are disjoint. -/
theorem filling_ball_centres_ne : ∀ {R : Type} [CommRing R] {N : ℕ} (A : Option (Theory.{0} R N))
    (bd : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4))) (L : Fin 2 → SphereLink)
    (F : Filling (Manifold.Orientation.euclidean 4) bd L R N A),
    (F.ball 0).toFun 0 ≠ (F.ball 1).toFun 0 :=
  fun _ bd L F => filling_centres_ne bd L { F with label := () }

/-- The surface of a filling misses the centres of the balls: it lies outside them. -/
theorem filling_ball_centre_notMem :
    ∀ {R : Type} [CommRing R] {N : ℕ} (A : Option (Theory.{0} R N))
      (bd : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4))) (L : Unit → SphereLink)
      (F : Filling (Manifold.Orientation.euclidean 4) bd L R N A),
      (F.ball ()).toFun 0 ∉ F.surface.carrier :=
  fun _ bd L F => filling_centre_notMem_carrier bd L { F with label := () }

/-- Without balls the boundary of the surface is the boundary link. -/
theorem filling_boundary_eq_of_noBalls :
    ∀ {R : Type} [CommRing R] {N : ℕ} (A : Option (Theory.{0} R N))
      (bd : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
      (F : Filling (Manifold.Orientation.euclidean 4) bd (Fin.elim0 : Fin 0 → SphereLink) R N A),
      F.surface.boundary = bd.carrier :=
  fun _ bd F => filling_surface_boundary_eq bd { F with label := () }

/-- **Sign rule.**  On the boundary of the half-space, where the positive bases of the surface turn
negatively from the inward normal to the angle in the plane `(x₁, x₂)`, the boundary link of a
filling runs anticlockwise: it is the boundary of the surface, the outward normal being first. -/
theorem filling_link_pos : ∀ [T2Space (EuclideanHalfSpace 4)]
    {R : Type} [CommRing R] {N : ℕ} (A : Option (Theory.{0} R N))
    (o : Manifold.Orientation (𝓡∂ 4) (EuclideanHalfSpace 4))
    (bd : OrientedFramedLink (𝓡∂ 4) (EuclideanHalfSpace 4))
    (F : Filling o bd (Fin.elim0 : Fin 0 → SphereLink) R N A),
    (∀ p ∈ F.surface.frames, p.1.proj.1 0 = 0 →
      (show EuclideanSpace ℝ (Fin 4) from p.1.2) 0 *
          (p.1.proj.1 1 * (show EuclideanSpace ℝ (Fin 4) from p.2.2) 2 -
            p.1.proj.1 2 * (show EuclideanSpace ℝ (Fin 4) from p.2.2) 1) -
        (show EuclideanSpace ℝ (Fin 4) from p.2.2) 0 *
          (p.1.proj.1 1 * (show EuclideanSpace ℝ (Fin 4) from p.1.2) 2 -
            p.1.proj.1 2 * (show EuclideanSpace ℝ (Fin 4) from p.1.2) 1) < 0) →
    ∀ v ∈ bd.tangents, v.proj.1 0 = 0 → (show EuclideanSpace ℝ (Fin 4) from v.2) 0 = 0 →
      0 < v.proj.1 1 * (show EuclideanSpace ℝ (Fin 4) from v.2) 2 -
        v.proj.1 2 * (show EuclideanSpace ℝ (Fin 4) from v.2) 1 :=
  fun _ o bd F => filling_boundary_pos o bd { F with label := () }

/-- The framing of the boundary link stays in the boundary plane: no vector of it has a component
across the plane. -/
theorem filling_link_framing : ∀ [T2Space (EuclideanHalfSpace 4)]
    {R : Type} [CommRing R] {N : ℕ} (A : Option (Theory.{0} R N))
    (o : Manifold.Orientation (𝓡∂ 4) (EuclideanHalfSpace 4))
    (bd : OrientedFramedLink (𝓡∂ 4) (EuclideanHalfSpace 4)),
    Filling o bd (Fin.elim0 : Fin 0 → SphereLink) R N A →
    ∀ v ∈ bd.framing, v.proj.1 0 = 0 → (show EuclideanSpace ℝ (Fin 4) from v.2) 0 = 0 :=
  fun _ o bd F => filling_boundary_framing o bd { F with label := () }

end filling

end Lasagna

namespace Supplements.LasagnaFilling

open scoped Manifold ContDiff
open Lasagna

variable {R : Type} [CommRing R] {N : ℕ} {A : Theory.{0} R N} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*}
  [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W]
  {o : Manifold.Orientation I W} {bd : OrientedFramedLink I W}

/-- **Homogeneity.**  A label of a filling has one bidegree only. -/
theorem filling_label_homogeneous : ∀ {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)
    (bd : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4))) (L : Unit → SphereLink)
    (F : Filling (Manifold.Orientation.euclidean 4) bd L R N A) (p q : ℤ × ℤ),
    (F.label ()).1 p ≠ 0 → (F.label ()).1 q ≠ 0 → p = q := fun _ _ _ F p q hp hq => by
  obtain ⟨r, hr⟩ := (F.label ()).2
  exact (not_imp_comm.1 (hr p) hp).trans (not_imp_comm.1 (hr q) hq).symm

/-- **Independent labels.**  The labels of two balls may have different bidegrees: the balls and the
surface of a skein may be given any homogeneous labels. -/
theorem exists_filling_label : ∀ {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)
    (bd : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4))) (L : Fin 2 → SphereLink)
    (_ : Filling (Manifold.Orientation.euclidean 4) bd L) (p : Fin 2 → ℤ × ℤ)
    (x : ∀ i, A.space (L i) (p i)),
    ∃ F : Filling (Manifold.Orientation.euclidean 4) bd L R N A,
      ∀ i, (F.label i).1 = Pi.single (p i) (x i) := fun _ _ _ F p x =>
  ⟨{ F with
      label := fun i => ⟨Pi.single (p i) (x i), p i, fun _ h => Pi.single_eq_of_ne h _⟩ },
    fun _ => rfl⟩

/-- A filling is given by its balls, its surface and its labels. -/
theorem filling_ext {B : Option (Theory.{0} R N)} {ι : Type} [Finite ι] {L : ι → SphereLink}
    {F F' : Filling o bd L R N B} (hb : F.ball = F'.ball) (hS : F.surface = F'.surface)
    (hl : F.label = F'.label) : F = F' := by
  obtain ⟨b, S, _, _, _, _, _, _, _, l⟩ := F
  obtain ⟨b', S', _, _, _, _, _, _, _, l'⟩ := F'
  obtain rfl : b = b' := hb
  obtain rfl : S = S' := hS
  obtain rfl : l = l' := hl
  rfl

/-- The type of all lasagna fillings with labels in `A`, with any number of balls and any input
links. -/
abbrev AllFillings (A : Theory.{0} R N) (o : Manifold.Orientation I W) (bd : OrientedFramedLink I W) :
    Type _ :=
  Σ (n : ℕ) (L : Fin n → SphereLink), Filling o bd L R N A

/-- A generator of the skein lasagna module as a lasagna filling: the vector `G.label i` of bidegree
`G.labelDegree i` is a homogeneous element. -/
def toFilling (G : LabelledFilling A o bd) : AllFillings A o bd :=
  ⟨G.numBalls, G.link,
    { G.filling with
      label := fun i => ⟨Pi.single (G.labelDegree i) (G.label i), G.labelDegree i,
        fun _ h => Pi.single_eq_of_ne h _⟩ }⟩

/-- **Generators.**  Every lasagna filling with labels in `A`, with any number of balls and any input
links, is a generator of the skein lasagna module of `A`. -/
theorem surjective_toFilling :
    Function.Surjective (toFilling : LabelledFilling A o bd → AllFillings A o bd) := by
  rintro ⟨n, L, F⟩
  choose p hp using fun i => (F.label i).2
  have hv : ∀ i, Pi.single (p i) ((F.label i).1 (p i)) = (F.label i).1 :=
    fun i => funext fun q => by
      obtain rfl | hq := eq_or_ne q (p i)
      · exact Pi.single_eq_same _ _
      · exact (Pi.single_eq_of_ne hq _).trans (hp i q hq).symm
  exact ⟨⟨n, L, { F with label := () }, p, fun i => (F.label i).1 (p i)⟩, Sigma.ext rfl
    (heq_of_eq (Sigma.ext rfl (heq_of_eq (filling_ext rfl rfl
      (funext fun i => Subtype.ext (hv i))))))⟩

/-- **Classes.**  The class of a generator in the skein lasagna module is that of the lasagna filling:
it does not depend on the bidegrees given to zero labels. -/
theorem mk_eq_of_toFilling_eq {G G' : LabelledFilling A o bd} (h : toFilling G = toFilling G') :
    SkeinModule.mk G = SkeinModule.mk G' := by
  have hz : ∀ {n : ℕ} (L : Fin n → SphereLink) (F : Filling o bd L) (d : Fin n → ℤ × ℤ)
      (v : ∀ i, A.space (L i) (d i)) (i : Fin n), v i = 0 →
      SkeinModule.mk (⟨n, L, F, d, v⟩ : LabelledFilling A o bd) = 0 := by
    intro n L F d v i hv
    have hu : Function.update v i ((0 : R) • (0 : A.space (L i) (d i)) + (0 : R) • 0) = v := by
      rw [smul_zero, add_zero, ← hv, Function.update_eq_self]
    refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inl (Or.inl
      ⟨n, L, F, d, v, i, 0, 0, 0, 0, ?_⟩)))
    rw [hu, Finsupp.single_zero, add_zero, sub_zero]
  obtain ⟨n, L, F, d, v⟩ := G
  obtain ⟨n', L', F', d', v'⟩ := G'
  have hn : n = n' := congrArg Sigma.fst h
  subst hn
  have h1 := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  have hL : L = L' := congrArg Sigma.fst h1
  subst hL
  have h2 := eq_of_heq (Sigma.mk.inj_iff.1 h1).2
  have hl : ∀ i, (Pi.single (d i) (v i) : ∀ p, A.space (L i) p) = Pi.single (d' i) (v' i) :=
    fun i => congrArg (fun Q => (Q.label i).1) h2
  obtain rfl : F = F' := filling_ext (congrArg (fun Q => Q.ball) h2)
    (congrArg (fun Q => Q.surface) h2) rfl
  by_cases h0 : ∃ i, v i = 0
  · obtain ⟨i, hi⟩ := h0
    have hi' : v' i = 0 := by
      have := congrFun (hl i) (d' i)
      rw [hi, Pi.single_zero, Pi.single_eq_same] at this
      exact this.symm
    rw [hz L F d v i hi, hz L F d' v' i hi']
  · obtain rfl : d = d' := funext fun i => by
      by_contra hne
      refine h0 ⟨i, ?_⟩
      have := congrFun (hl i) (d i)
      rwa [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
    obtain rfl : v = v' := funext fun i => Pi.single_injective (d i) (hl i)
    rfl

end Supplements.LasagnaFilling

end
