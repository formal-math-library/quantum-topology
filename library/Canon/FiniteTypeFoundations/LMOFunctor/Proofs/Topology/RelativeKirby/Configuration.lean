/-
A tangle with a surgery link read in the box through a diffeomorphism of the sphere.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.SphereBox
import Canon.Lemmas.Tangle.FramedMapImage
import Canon.Lemmas.Tangle.FramedTensorIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingStep
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Configurations and their normal forms

Let `ψ` be the exterior map of a surgery of the sphere onto itself along `L`, and `P` a framed
tangle in a box.  A configuration is a diffeomorphism `A` of the sphere and a map `u` of space near
`P` that `ψ` follows by a diffeomorphism `G`: near the exterior of the box `ψ ∘ A = G`, near `P`
`ψ ∘ u = G`.  Read back through `A`, the image of `P` and the link `L` form a framed tangle, the
normal form of the configuration.

## Main definitions and results

* `FiniteTypeFoundations.RelativeKirby.IsConfiguration`, `IsNormalForm`
* `FiniteTypeFoundations.RelativeKirby.IsConfiguration.exists_isNormalForm`
-/

open Set Filter Topology
open Canon (SphereThree SpatialFramedLink toSphereThree ofSphereThree IsOrientationPreserving
  ManifoldOrientation)
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

/-- Three-space. -/
private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {a m : ℕ}

/-- A configuration of the framed tangle `P` beside the surgery link `L` with exterior map `ψ`:
`A` places the exterior of the box and `u` the tangle, and `ψ` takes both where `G` does. -/
structure IsConfiguration (P : FramedTangleB a m) (L : SpatialFramedLink)
    (ψ : SphereThree → SphereThree) (G A : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree)
    (u : ℝ × ℝ × ℝ → E) : Prop where
  /-- The placement keeps the orientation. -/
  orientation : IsOrientationPreserving (ManifoldOrientation.sphere 3)
    (ManifoldOrientation.sphere 3) A
  /-- The exterior of the box is placed in space. -/
  exterior_finite : ∀ q ∈ boxExterior P.width P.height, A q ≠ SphereThree.northPole
  /-- Near the exterior. -/
  exterior : ∀ᶠ q in 𝓝ˢ (boxExterior P.width P.height),
    A q ∉ L.toLink.sphereImage ∧ ψ (A q) = G q
  /-- Near the tangle. -/
  passive : ∀ᶠ p in 𝓝ˢ P.carrier, ContDiffAt ℝ ∞ u p ∧ u p ∉ L.toLink.image ∧
    ψ (toSphereThree (u p)) = G (boxSphere p)

/-- The framed tangle `S` is `P` followed by `L`, both read in the box. -/
def IsNormalForm (P : FramedTangleB a m) (L : SpatialFramedLink)
    (A : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (u : ℝ × ℝ × ℝ → E)
    (S : FramedTangleB a (m + L.numComponents)) : Prop :=
  S.width = P.width ∧ S.height = P.height ∧
  (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, S.arc i t = readBox A (u (P.arc i t)) ∧
    S.arcFrame i t = fderiv ℝ (readBox A ∘ u) (P.arc i t) (P.arcFrame i t)) ∧
  (∀ j t, S.circle (Fin.castAdd _ j) t = readBox A (u (P.circle j t)) ∧
    S.circleFrame (Fin.castAdd _ j) t =
      fderiv ℝ (readBox A ∘ u) (P.circle j t) (P.circleFrame j t)) ∧
  ∀ j t, S.circle (Fin.natAdd m j) t = readBox A (L.curve j t) ∧
    S.circleFrame (Fin.natAdd m j) t = fderiv ℝ (readBox A) (L.curve j t) (L.framing j t)

/-- A map smooth near a compact set agrees near it with a smooth map. -/
theorem exists_contDiff_eventuallyEq {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {K : Set X}
    (hK : IsCompact K) (hf : ∀ᶠ x in 𝓝ˢ K, ContDiffAt ℝ ∞ f x) :
    ∃ g : X → Y, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝ˢ K] f := by
  have : ProperSpace X := FiniteDimensional.proper_real X
  obtain ⟨V, hV, hKV, hfV⟩ := eventually_nhdsSet_iff_exists.1 hf
  obtain ⟨K', hK', hKK', hK'V⟩ := exists_compact_between hK hV hKV
  obtain ⟨K'', hK'', hKK'', hK''V⟩ := exists_compact_between hK' hV hK'V
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, X) (n := (⊤ : ℕ∞))
    (isOpen_interior (s := K'')).isClosed_compl hK'.isClosed
    (disjoint_left.2 fun x hx hx' => hx (hKK'' hx'))
  refine ⟨fun x => χ x • f x, contDiff_iff_contDiffAt.2 fun x => ?_, ?_⟩
  · by_cases hx : x ∈ K''
    · exact (χ.contMDiff.contDiff.contDiffAt).smul (hfV x (hK''V hx))
    · refine (contDiffAt_const (c := (0 : Y))).congr_of_eventuallyEq ?_
      filter_upwards [hK''.isClosed.isOpen_compl.mem_nhds hx] with y hy
      rw [show χ y = 0 from h0 fun h => hy (interior_subset h), zero_smul]
  · refine eventually_nhdsSet_iff_exists.2 ⟨interior K', isOpen_interior, hKK', fun x hx => ?_⟩
    show χ x • f x = f x
    rw [show χ x = 1 from h1 (interior_subset hx), one_smul]

/-- A map with a differentiable inverse near a point has an injective differential there. -/
theorem fderiv_injective_of_eventually_leftInverse {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {g : Y → X} {x : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (h : ∀ᶠ y in 𝓝 x, g (f y) = y) : Function.Injective (fderiv ℝ f x) := by
  refine Function.LeftInverse.injective (g := fderiv ℝ g (f x)) fun v => ?_
  have e : fderiv ℝ (g ∘ f) x = ContinuousLinearMap.id ℝ X :=
    ((Filter.EventuallyEq.fderiv_eq (f := id) h).trans fderiv_id)
  rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp x hg hf, e]
  rfl

namespace IsConfiguration

variable {P : FramedTangleB a m} {L : SpatialFramedLink} {ψ : SphereThree → SphereThree}
  {G A : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {u : ℝ × ℝ × ℝ → E}

/-- The point at infinity of the box is placed off the link and the tangle. -/
theorem northPole_ne (h : IsConfiguration P L ψ G A u) :
    (∀ x ∈ L.toLink.image, A SphereThree.northPole ≠ toSphereThree x) ∧
      ∀ p ∈ P.carrier, A SphereThree.northPole ≠ toSphereThree (u p) := by
  obtain ⟨hN, hψ⟩ := h.exterior.self_of_nhdsSet _ (isCompact_boxExterior P.width P.height).2
  refine ⟨fun x hx e => hN (e ▸ mem_image_of_mem _ hx), fun p hp e => ?_⟩
  obtain ⟨-, -, h1⟩ := h.passive.self_of_nhdsSet p hp
  exact (boxSphere_spec p).2.2.2 (G.injective (h1.symm.trans (e ▸ hψ)))

/-- The link is read inside the box. -/
theorem readBox_mem_openBox (h : IsConfiguration P L ψ G A u) {x : E}
    (hx : x ∈ L.toLink.image) : readBox A x ∈ TangleB.openBox P.width P.height := by
  obtain ⟨h1, -⟩ := readBox_spec (h.northPole_ne.1 x hx)
  by_contra hb
  have hm : boxSphere (readBox A x) ∈ boxExterior P.width P.height := fun ⟨p, hp, e⟩ =>
    hb ((boxSphere_spec p).1 e ▸ hp)
  exact (h.exterior.self_of_nhdsSet _ hm).1 (h1 ▸ mem_image_of_mem _ hx)

variable {o : ManifoldOrientation (𝓡 3) SphereThree}

/-- The tangle is read inside the box, where it is; on the faces it stays. -/
theorem readBox_comp_eventuallyEq (h : IsConfiguration P L ψ G A u) (g : L.IsGluedBy o ψ)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ P.carrier) :
    (p ∈ TangleB.openBox P.width P.height →
      readBox A (u p) ∈ TangleB.openBox P.width P.height) ∧
      (p ∉ TangleB.openBox P.width P.height → readBox A ∘ u =ᶠ[𝓝 p] id) := by
  obtain ⟨_, _, -, gl⟩ := g
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · obtain ⟨-, -, h1⟩ := h.passive.self_of_nhdsSet p hp
    obtain ⟨h2, -⟩ := readBox_spec (h.northPole_ne.2 p hp)
    by_contra hr
    have hm : boxSphere (readBox A (u p)) ∈ boxExterior P.width P.height := fun ⟨q, hq, e⟩ =>
      hr ((boxSphere_spec q).1 e ▸ hq)
    have h3 := (h.exterior.self_of_nhdsSet _ hm).2
    rw [h2, h1] at h3
    exact hm ⟨p, hb, G.injective h3⟩
  · have hm : boxSphere p ∈ boxExterior P.width P.height := fun ⟨q, hq, e⟩ =>
      hb ((boxSphere_spec q).1 e ▸ hq)
    filter_upwards [(boxSphere_spec p).2.2.1.continuousAt.eventually
      (eventually_nhdsSet_iff_forall.1 h.exterior _ hm),
      eventually_nhdsSet_iff_forall.1 h.passive p hp] with q hq hq'
    refine readBox_of_eq (gl.exterior_injective hq.1 ?_ (hq.2.trans hq'.2.2.symm))
    exact fun ⟨x, hx, e⟩ => hq'.2.1 (Canon.toSphereThree_injective e ▸ hx)

/-- The reading of the tangle has an injective differential. -/
theorem fderiv_readBox_comp_injective (h : IsConfiguration P L ψ G A u) (g : L.IsGluedBy o ψ)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ P.carrier) :
    ContDiffAt ℝ ∞ (readBox A ∘ u) p ∧ Function.Injective (fderiv ℝ (readBox A ∘ u) p) := by
  obtain ⟨_, _, -, gl⟩ := g
  obtain ⟨hu, hoff, hψ⟩ := h.passive.self_of_nhdsSet p hp
  obtain ⟨h2, hr⟩ := readBox_spec (h.northPole_ne.2 p hp)
  have hd : ContDiffAt ℝ ∞ (readBox A ∘ u) p := hr.comp p hu
  let θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q =>
    spaceEquiv.symm (ofSphereThree (G.symm (ψ (A (boxSphere q)))))
  have hne : G.symm (ψ (A (boxSphere (readBox A (u p))))) ≠ SphereThree.northPole := by
    rw [h2, hψ, G.symm_apply_apply]
    exact (boxSphere_spec p).2.2.2
  have hθ : DifferentiableAt ℝ θ ((readBox A ∘ u) p) := by
    have hl := gl.exterior_localDiffeomorph (A (boxSphere (readBox A (u p)))) (h2 ▸
      fun ⟨x, hx, e⟩ => hoff (Canon.toSphereThree_injective e ▸ hx))
    have hι : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ boxSphere (readBox A (u p)) :=
      Canon.contMDiff_toSphereThree.contMDiffAt.comp _
        spaceEquiv.contDiff.contMDiff.contMDiffAt
    have h3 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (G.symm ∘ ψ ∘ A ∘ boxSphere)
        (readBox A (u p)) :=
      G.symm.contMDiff.contMDiffAt.comp _
        (hl.contMDiffAt.comp (readBox A (u p))
          (ContMDiffAt.comp (readBox A (u p)) A.contMDiff.contMDiffAt hι))
    have h4 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞
        (ofSphereThree ∘ (G.symm ∘ ψ ∘ A ∘ boxSphere)) (readBox A (u p)) :=
      ContMDiffAt.comp (I' := 𝓡 3) (readBox A (u p))
        (Canon.isLocalDiffeomorphAt_ofSphereThree hne).1.contMDiffAt h3
    exact (spaceEquiv.symm.contDiff.contDiffAt.comp _
      (contMDiffAt_iff_contDiffAt.1 h4)).differentiableAt (by simp)
  refine ⟨hd, fderiv_injective_of_eventually_leftInverse (hd.differentiableAt (by simp)) hθ ?_⟩
  filter_upwards [eventually_nhdsSet_iff_forall.1 h.passive p hp,
    hu.continuousAt.eventually (((Canon.continuous_toSphereThree).tendsto _).eventually
      (isOpen_compl_singleton.mem_nhds (h.northPole_ne.2 p hp).symm))] with q hq hq'
  show spaceEquiv.symm (ofSphereThree (G.symm (ψ (A (boxSphere (readBox A (u q))))))) = q
  rw [(readBox_spec (Ne.symm hq')).1, hq.2.2, G.symm_apply_apply, boxSphere,
    Canon.ofSphereThree_toSphereThree, ContinuousLinearEquiv.symm_apply_apply]

/-- The reading of the link has an injective differential. -/
theorem fderiv_readBox_injective (h : IsConfiguration P L ψ G A u) {x : E}
    (hx : x ∈ L.toLink.image) :
    ContDiffAt ℝ ∞ (readBox A) x ∧ Function.Injective (fderiv ℝ (readBox A) x) := by
  have hne := h.northPole_ne.1 x hx
  obtain ⟨h1, hd⟩ := readBox_spec hne
  refine ⟨hd, fderiv_injective_of_eventually_leftInverse
    (g := fun q => ofSphereThree (A (boxSphere q))) (hd.differentiableAt (by simp)) ?_ ?_⟩
  · have h3 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞
        (fun q => ofSphereThree (A (boxSphere q))) (readBox A x) :=
      (Canon.isLocalDiffeomorphAt_ofSphereThree (h1 ▸ Canon.toSphereThree_ne_northPole x)).1
        |>.contMDiffAt.comp (readBox A x) (A.contMDiff.contMDiffAt.comp _
          (Canon.contMDiff_toSphereThree.contMDiffAt.comp _
            spaceEquiv.contDiff.contMDiff.contMDiffAt))
    exact (contMDiffAt_iff_contDiffAt.1 h3).differentiableAt (by simp)
  · filter_upwards [(Canon.continuous_toSphereThree.tendsto x).eventually
      (isOpen_compl_singleton.mem_nhds hne.symm)] with y hy
    rw [(readBox_spec (Ne.symm hy)).1, Canon.ofSphereThree_toSphereThree]

/-- The reading is the image of the tangle under a smooth map of space. -/
theorem exists_isCarriedBy (h : IsConfiguration P L ψ G A u) (g : L.IsGluedBy o ψ) :
    ∃ Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Φ =ᶠ[𝓝ˢ P.carrier] readBox A ∘ u ∧
      P.IsCarriedBy Φ fun q => fderiv ℝ Φ q.1 q.2 := by
  obtain ⟨Φ, hΦ, he⟩ := exists_contDiff_eventuallyEq (TangleB.isCompact_carrier P.toTangleB)
    (f := readBox A ∘ u) (eventually_nhdsSet_iff_forall.2 fun p hp => by
      have h1 := eventually_nhdsSet_iff_forall.1 h.passive p hp
      filter_upwards [h1, h1.self_of_nhds.1.continuousAt.eventually
        ((Canon.continuous_toSphereThree.tendsto _).eventually
          (isOpen_compl_singleton.mem_nhds (h.northPole_ne.2 p hp).symm))] with q hq hq'
      exact (readBox_spec (Ne.symm hq')).2.comp q hq.1)
  have hv : ∀ p ∈ P.carrier, Φ p = readBox A (u p) := he.self_of_nhdsSet
  have hd : ∀ p ∈ P.carrier, fderiv ℝ Φ p = fderiv ℝ (readBox A ∘ u) p := fun p hp =>
    Filter.EventuallyEq.fderiv_eq (eventually_nhdsSet_iff_forall.1 he p hp)
  have hend : ∀ i, (P.arc i 0 ∈ P.carrier ∧ P.arc i 0 ∉ TangleB.openBox P.width P.height) ∧
      (P.arc i 1 ∈ P.carrier ∧ P.arc i 1 ∉ TangleB.openBox P.width P.height) := fun i =>
    ⟨⟨.inl (mem_iUnion.2 ⟨i, 0, left_mem_Icc.2 zero_le_one, rfl⟩), fun hb =>
        (P.arc_zero_mem i).2.2.2.elim (fun e => hb.2.2.2.2.1.ne' e) fun e => hb.2.2.2.2.2.ne e⟩,
      .inl (mem_iUnion.2 ⟨i, 1, right_mem_Icc.2 zero_le_one, rfl⟩), fun hb =>
        (P.arc_one_mem i).2.2.2.elim (fun e => hb.2.2.2.2.1.ne' e) fun e => hb.2.2.2.2.2.ne e⟩
  have hid : ∀ p ∈ P.carrier, p ∉ TangleB.openBox P.width P.height →
      Φ p = p ∧ ∀ v, fderiv ℝ Φ p v = v := fun p hp hb => by
    have h1 := (h.readBox_comp_eventuallyEq g hp).2 hb
    refine ⟨(hv p hp).trans h1.self_of_nhds, fun v => ?_⟩
    rw [hd p hp, h1.fderiv_eq, fderiv_id]
    rfl
  refine ⟨Φ, he, ⟨hΦ, fun p hp p' hp' e => ?_, fun q hq => ?_, fun p hp hb => ?_,
    fun i => (hid _ (hend i).1.1 (hend i).1.2).1, fun i => (hid _ (hend i).2.1 (hend i).2.2).1⟩,
    ((hΦ.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_apply contDiff_snd,
    fun p ν v hν hvel r e => ?_,
    fun i => (hid _ (hend i).1.1 (hend i).1.2).2 _, fun i => (hid _ (hend i).2.1 (hend i).2.2).2 _⟩
  · rw [hv p hp, hv p' hp'] at e
    have e1 := congrArg (A ∘ boxSphere) e
    simp only [Function.comp_apply, (readBox_spec (h.northPole_ne.2 p hp)).1,
      (readBox_spec (h.northPole_ne.2 p' hp')).1] at e1
    have h1 := (h.passive.self_of_nhdsSet p hp).2.2
    rw [e1, (h.passive.self_of_nhdsSet p' hp').2.2] at h1
    exact (boxSphere_spec p).1 (G.injective h1).symm
  · obtain ⟨hp, hq0⟩ : q.1 ∈ P.carrier ∧ q.2 ≠ 0 := by
      rcases hq with ⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩
      · exact ⟨.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩),
          smul_ne_zero hk.ne' (P.arc_deriv_ne_zero i t ht)⟩
      · exact ⟨.inr (mem_iUnion.2 ⟨j, t, rfl⟩), smul_ne_zero hk.ne' (P.circle_deriv_ne_zero j t)⟩
    rw [hd q.1 hp]
    exact fun e => hq0 ((h.fderiv_readBox_comp_injective g hp).2 (e.trans (map_zero _).symm))
  · rw [hv p hp]
    exact (h.readBox_comp_eventuallyEq g hp).1 hb
  · have hp : p ∈ P.carrier := P.fst_mem_carrier_of_mem_framing hν
    rw [← map_smul, hd p hp] at e
    exact P.ne_smul_of_mem_framing hν hvel r ((h.fderiv_readBox_comp_injective g hp).2 e)

/-- **A configuration has a normal form.** -/
theorem exists_isNormalForm (h : IsConfiguration P L ψ G A u) (g : L.IsGluedBy o ψ) :
    ∃ S : FramedTangleB a (m + L.numComponents), IsNormalForm P L A u S := by
  obtain ⟨Φ, he, hc⟩ := h.exists_isCarriedBy g
  have himg : ∀ i t, L.curve i t ∈ L.toLink.image := fun i t => mem_iUnion.2 ⟨i, t, rfl⟩
  have hv : ∀ p ∈ P.carrier, Φ p = readBox A (u p) := he.self_of_nhdsSet
  have hap : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, P.arc i t ∈ P.carrier :=
    fun i t ht => .inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
  have hcp : ∀ j t, P.circle j t ∈ P.carrier := fun j t => .inr (mem_iUnion.2 ⟨j, t, rfl⟩)
  have hd : ∀ p ∈ P.carrier, fderiv ℝ Φ p = fderiv ℝ (readBox A ∘ u) p := fun p hp =>
    Filter.EventuallyEq.fderiv_eq (eventually_nhdsSet_iff_forall.1 he p hp)
  have hone : ∀ x ∈ L.toLink.image, A (boxSphere (readBox A x)) = toSphereThree x := fun x hx =>
    (readBox_spec (h.northPole_ne.1 x hx)).1
  have hsep : ∀ p ∈ P.carrier, ∀ x ∈ L.toLink.image, Φ p ≠ readBox A x := fun p hp x hx e => by
    have e1 := congrArg (A ∘ boxSphere) ((hv p hp).symm.trans e)
    simp only [Function.comp_apply, (readBox_spec (h.northPole_ne.2 p hp)).1, hone x hx] at e1
    exact (h.passive.self_of_nhdsSet p hp).2.1 (Canon.toSphereThree_injective e1 ▸ hx)
  have hsm : ∀ j, ContDiff ℝ ∞ fun t => readBox A (L.curve j t) := fun j =>
    contDiff_iff_contDiffAt.2 fun t =>
      (h.fderiv_readBox_injective (himg j t)).1.comp t (L.smooth j).contDiffAt
  have hder : ∀ j t, deriv (fun s => readBox A (L.curve j s)) t =
      fderiv ℝ (readBox A) (L.curve j t) (deriv (L.curve j) t) := fun j t =>
    fderiv_comp_deriv t ((h.fderiv_readBox_injective (himg j t)).1.differentiableAt (by simp))
      ((L.smooth j).differentiable (by simp) t)
  let S : FramedTangleB a (m + L.numComponents) :=
    { width := P.width
      height := P.height
      width_pos := P.width_pos
      height_pos := P.height_pos
      arc := hc.image.arc
      circle := Fin.addCases hc.image.circle fun j t => readBox A (L.curve j t)
      arc_contDiff := hc.image.arc_contDiff
      circle_contDiff := Fin.addCases (by simpa using hc.image.circle_contDiff) (by simpa using hsm)
      circle_periodic := Fin.addCases (by simpa using hc.image.circle_periodic) fun j => by
        simp only [Fin.addCases_right]
        exact fun t => congrArg (readBox A) (L.periodic j t)
      arc_deriv_ne_zero := hc.image.arc_deriv_ne_zero
      circle_deriv_ne_zero := Fin.addCases (by simpa using hc.image.circle_deriv_ne_zero)
        fun j t => by
          simp only [Fin.addCases_right, hder]
          exact fun e => L.deriv_ne_zero j t
            ((h.fderiv_readBox_injective (himg j t)).2 (e.trans (map_zero _).symm))
      arc_injective := hc.image.arc_injective
      circle_injective := fun j j' t ht t' ht' e => by
        induction j using Fin.addCases <;> induction j' using Fin.addCases <;>
          simp only [Fin.addCases_left, Fin.addCases_right] at e
        · exact (hc.image.circle_injective _ _ t ht t' ht' e).imp (congrArg _) _root_.id
        · exact absurd e (hsep _ (hcp _ t) _ (himg _ t'))
        · exact absurd e.symm (hsep _ (hcp _ t') _ (himg _ t))
        · have e1 := congrArg (A ∘ boxSphere) e
          simp only [Function.comp_apply, hone _ (himg _ _)] at e1
          obtain ⟨rfl, k, hk⟩ := L.eq_imp _ _ _ _ (Canon.toSphereThree_injective e1)
          refine ⟨rfl, ?_⟩
          have h1 : (-1 : ℝ) < k := by linarith [ht.2, ht'.1]
          have h2 : (k : ℝ) < 1 := by linarith [ht.1, ht'.2]
          obtain rfl : k = 0 := by
            have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
            have h2' : k < (1 : ℤ) := by exact_mod_cast h2
            omega
          simpa using hk.symm
      arc_ne_circle := fun i j t ht t' e => by
        induction j using Fin.addCases <;>
          simp only [Fin.addCases_left, Fin.addCases_right] at e
        · exact hc.image.arc_ne_circle i _ t ht t' e
        · exact hsep _ (hap i t ht) _ (himg _ t') e
      arc_mem_openBox := hc.image.arc_mem_openBox
      circle_mem_openBox := fun j t => by
        induction j using Fin.addCases <;> simp only [Fin.addCases_left, Fin.addCases_right]
        · exact hc.image.circle_mem_openBox _ t
        · exact h.readBox_mem_openBox (himg _ t)
      arc_zero_mem := hc.image.arc_zero_mem
      arc_one_mem := hc.image.arc_one_mem
      arcFrame := hc.image.arcFrame
      circleFrame := Fin.addCases hc.image.circleFrame
        fun j t => fderiv ℝ (readBox A) (L.curve j t) (L.framing j t)
      arcFrame_not_tangent := hc.image.arcFrame_not_tangent
      arcFrame_zero := hc.image.arcFrame_zero
      arcFrame_one := hc.image.arcFrame_one
      arcFrame_contDiff := hc.image.arcFrame_contDiff
      circleFrame_not_tangent := fun j t r => by
        induction j using Fin.addCases <;> simp only [Fin.addCases_left, Fin.addCases_right]
        · exact hc.image.circleFrame_not_tangent _ t r
        · rw [hder, ← map_smul]
          exact fun e => (L.isFraming _).ne_smul_deriv t r
            ((h.fderiv_readBox_injective (himg _ t)).2 e)
      circleFrame_periodic := Fin.addCases (by simpa using hc.image.circleFrame_periodic)
        fun j t => by
          simp only [Fin.addCases_right, L.periodic j t, (L.isFraming j).periodic t]
      circleFrame_contDiff := Fin.addCases (by simpa using hc.image.circleFrame_contDiff)
        fun j => by
          simp only [Fin.addCases_right]
          exact contDiff_iff_contDiffAt.2 fun t =>
            (((h.fderiv_readBox_injective (himg j t)).1.fderiv_right (m := ∞) (by simp)).comp t
              (L.smooth j).contDiffAt).clm_apply (L.isFraming j).smooth.contDiffAt }
  refine ⟨S, rfl, rfl, fun i t ht => ⟨hv _ (hap i t ht), ?_⟩, fun j t => ?_, fun j t => ?_⟩
  · exact congrArg (fun φ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => φ (P.arcFrame i t)) (hd _ (hap i t ht))
  · simp only [S, Fin.addCases_left]
    exact ⟨hv _ (hcp j t), congrArg
      (fun φ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => φ (P.circleFrame j t)) (hd _ (hcp j t))⟩
  · simp [S]

end IsConfiguration

end FiniteTypeFoundations.RelativeKirby

end
