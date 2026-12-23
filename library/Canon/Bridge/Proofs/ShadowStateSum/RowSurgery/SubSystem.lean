import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.StarPicture
import Canon.Trisection.Proofs.ChainMail.Picture.Rings

/-!
# Some of the components of an arch system, with turned tubes

Some of the components of a link with arches, among them the rings of some of the arches, are again
a link with arches. Their tubes may be turned round the cores by any smooth angle that is trivial
where the tubes cross the chosen arches, so that the angles stay constant along the arches. A
change of framing is such a turn.

## Main definitions

* `Canon.CraneYetter.SubArches`: the chosen components and arches and the turns;
* `Canon.CraneYetter.SubArches.system`: the arch system of the chosen components.

## Main results

* `Canon.CraneYetter.SubArches.isOpenTubeFamily_tube`;
* `Canon.CraneYetter.SubArches.sphereTube_tube`;
* `Canon.CraneYetter.SubArches.cutTubes_system`.
-/

open Set Metric Function Topology Real
open scoped ContDiff

noncomputable section

namespace Canon.CraneYetter

open Link Link.IsOpenTubeFamily

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A choice of components and of arches with their rings among them, and for each component an
angle along it, trivial on rings and where a chosen strand crosses a chosen arch on its
boundary. -/
structure SubArches {L : SpatialFramedLink} {κ : Type} (A : ArchSystem L.toLink κ)
    (κ₁ : Type) where
  /-- The number of the chosen components. -/
  numComponents : ℕ
  /-- The chosen components. -/
  index : Fin numComponents ↪ Fin L.numComponents
  /-- The chosen arches. -/
  arch : κ₁ ↪ κ
  /-- The ring of a chosen arch among the chosen components. -/
  ring : κ₁ → Fin numComponents
  index_ring : ∀ t, index (ring t) = A.ring (arch t)
  mem_ring : ∀ j, index j ∈ range A.ring → j ∈ range ring
  /-- The angle by which the tube is turned. -/
  turn : Fin numComponents → Circle → Circle
  contDiff_turn : ∀ j, ContDiff ℝ ∞ fun u : ℝ => (turn j (Circle.exp (2 * π * u)) : ℂ)
  turn_ring : ∀ t b, turn (ring t) b = 1
  turn_arch : ∀ t, ∀ x ∈ archWindow, ∀ j ∉ range ring, ∀ b a : Circle,
    sphereTube A.tube (index j) (b, (a : ℂ)) = A.archMap (arch t) x → turn j b = 1

namespace SubArches

variable {L : SpatialFramedLink} {κ κ₁ : Type} {A : ArchSystem L.toLink κ} (S : SubArches A κ₁)

/-- The link of the chosen components. -/
@[reducible] def link : SpatialFramedLink where
  numComponents := S.numComponents
  curve := (L.selectComponents S.index).curve
  smooth := (L.selectComponents S.index).smooth
  periodic := (L.selectComponents S.index).periodic
  deriv_ne_zero := (L.selectComponents S.index).deriv_ne_zero
  eq_imp := (L.selectComponents S.index).eq_imp
  framing := (L.selectComponents S.index).framing
  isFraming := (L.selectComponents S.index).isFraming

/-- The turn at a parameter. -/
def turnAt (j : Fin S.numComponents) (u : ℝ) : ℂ := S.turn j (Circle.exp (2 * π * u))

/-- The turned tubes. -/
def tube (j : Fin S.numComponents) (p : ℝ × ℂ) : E :=
  A.tube (S.index j) (p.1, S.turnAt j p.1 * p.2)

theorem injective_ring : Injective S.ring := fun t t' e =>
  S.arch.injective (A.injective_ring (by rw [← S.index_ring, ← S.index_ring, e]))

theorem index_notMem_ring {j : Fin S.numComponents} (hj : j ∉ range S.ring) :
    S.index j ∉ range A.ring := fun h => hj (S.mem_ring j h)

/-- A point of a turned tube is one of the tube at a turned point. -/
theorem sphereTube_tube (j : Fin S.numComponents) (b : Circle) (e : ℂ) :
    sphereTube (L := S.link.toLink) S.tube j (b, e) =
      sphereTube A.tube (S.index j) (b, (S.turn j b : ℂ) * e) := by
  simp only [sphereTube, comp_apply, onSolidTorus, tube, turnAt]
  rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]

/-- The points of the open turned tubes are those of the open tubes. -/
theorem exists_sphereTube_tube_iff {j : Fin S.numComponents} {q : SphereThree} :
    (∃ p : Circle × ℂ, ‖p.2‖ < 1 ∧ sphereTube (L := S.link.toLink) S.tube j p = q) ↔
      ∃ p : Circle × ℂ, ‖p.2‖ < 1 ∧ sphereTube A.tube (S.index j) p = q := by
  constructor
  · rintro ⟨⟨b, e⟩, he, rfl⟩
    exact ⟨(b, (S.turn j b : ℂ) * e), by simpa [norm_mul, Circle.norm_coe] using he,
      (S.sphereTube_tube j b e).symm⟩
  · rintro ⟨⟨b, e⟩, he, rfl⟩
    refine ⟨(b, (S.turn j b : ℂ)⁻¹ * e), by simpa [norm_mul, Circle.norm_coe] using he, ?_⟩
    rw [S.sphereTube_tube, mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]

/-- The turned tubes are tubes of the chosen components. -/
theorem isOpenTubeFamily_tube (hA : L.toLink.IsOpenTubeFamily A.tube) :
    S.link.toLink.IsOpenTubeFamily S.tube := by
  have hper : ∀ j u, S.turnAt j (u + 1) = S.turnAt j u := fun j u => by
    rw [turnAt, mul_add, Circle.exp_add, mul_one, Circle.exp_two_pi, mul_one]; rfl
  have hsm : ∀ j, ContDiff ℝ ∞ (S.turnAt j) := S.contDiff_turn
  refine ⟨fun j => ?_, fun j u z => ?_, fun j p => ?_, fun i j p q e => ?_, fun j u => ?_⟩
  · exact (hA.smooth _).comp (contDiff_fst.prodMk (((hsm j).comp contDiff_fst).mul contDiff_snd))
  · simp only [tube]
    rw [hA.periodic, hper]
  · set c := S.turnAt j
    set d := deriv c p.1
    have hc : HasDerivAt c d p.1 := ((hsm j).differentiable (by simp) p.1).hasDerivAt
    let D : ℝ × ℂ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (c p.1 • ContinuousLinearMap.snd ℝ ℝ ℂ +
        p.2 • (ContinuousLinearMap.toSpanSingleton ℝ d).comp (ContinuousLinearMap.fst ℝ ℝ ℂ))
    have hd : HasFDerivAt (fun q : ℝ × ℂ => (q.1, c q.1 * q.2)) D p :=
      hasFDerivAt_fst.prodMk ((hc.hasFDerivAt.comp p hasFDerivAt_fst).mul hasFDerivAt_snd)
    have hD : Bijective D := by
      have hi : Injective D := (injective_iff_map_eq_zero _).2 fun v hv => by
        have h1 : v.1 = 0 := congrArg Prod.fst hv
        have h2 := congrArg Prod.snd hv
        simp [D, h1] at h2
        refine Prod.ext h1 ?_
        simpa [c, turnAt, Circle.coe_ne_zero] using h2
      exact ⟨hi, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hi⟩
    have h := ((hA.smooth (S.index j)).differentiable (by simp) (p.1, c p.1 * p.2)).hasFDerivAt.comp
      p hd
    rw [show S.tube j = A.tube (S.index j) ∘ fun q : ℝ × ℂ => (q.1, c q.1 * q.2) from rfl, h.fderiv]
    exact (hA.deriv_bijective _ _).comp hD
  · obtain ⟨h1, h2, k, hk⟩ := hA.eq_imp _ _ _ _ e
    obtain rfl := S.index.injective h1
    have hcp : Periodic (S.turnAt i) 1 := hper i
    have hqp : S.turnAt i q.1 = S.turnAt i p.1 := by
      rw [show q.1 = p.1 + k from hk]
      simpa using hcp.int_mul k p.1
    simp only [hqp] at h2
    exact ⟨rfl, mul_left_cancel₀ (Circle.coe_ne_zero _) h2, k, hk⟩
  · simp only [tube, mul_zero]
    exact hA.core _ _

/-- The cross sections of the chosen strands in a chosen arch. -/
def holes (t : κ₁) : Set ℂ :=
  {z | z ∈ A.holes (S.arch t) ∧ ∃ j ∉ range S.ring, ∃ p : Circle × ℂ,
    ‖p.2‖ < 1 ∧ sphereTube A.tube (S.index j) p = A.archMap (S.arch t) (z, 0)}

/-- Along a vertical line of an arch through its holes the strand is the same. -/
theorem eq_of_vertical (hA : L.toLink.IsOpenTubeFamily A.tube) {t : κ} {z : ℂ}
    (hz : z ∈ A.holes t) {u u' : ℝ} (hu : |u| ≤ 2) (hu' : |u'| ≤ 2) {i i' : Fin L.numComponents}
    {p p' : Circle × ℂ} (hp : ‖p.2‖ < 1) (hp' : ‖p'.2‖ < 1)
    (e : sphereTube A.tube i p = A.archMap t (z, u))
    (e' : sphereTube A.tube i' p' = A.archMap t (z, u')) : i = i' := by
  have hz2 : ‖z‖ ≤ 2 :=
    ((mem_ball_zero_iff.1 (A.holes_subset t hz)).trans (by norm_num)).le
  let K : Fin L.numComponents → Set SphereThree := fun j =>
    sphereTube A.tube j '' {p | ‖p.2‖ ≤ 1}
  have hK : ∀ j, IsClosed (K j) := fun j =>
    (isCompact_solidSet.image ((continuous_toSphereThree.comp
      (continuous_onSolidTorus (hA.periodic j) (hA.smooth j).continuous)))).isClosed
  have hdisj : ∀ j k, j ≠ k → Disjoint (K j) (K k) := fun j k hjk =>
    disjoint_left.2 fun q ⟨a, _, ha⟩ ⟨b, _, hb⟩ =>
      hjk (hA.sphereTube_eq (ha.trans hb.symm)).1
  set I := (fun v => A.archMap t (z, v)) '' Icc (-2 : ℝ) 2
  have hI : IsPreconnected I := isPreconnected_Icc.image _ (continuous_toSphereThree.comp
    ((A.isOpenEmbedding_arch t).continuous.comp (by fun_prop))).continuousOn
  by_contra hne
  obtain ⟨q, -, hqi, hq⟩ := isPreconnected_closed_iff.1 hI (K i) (⋃ (j) (_ : j ≠ i), K j) (hK i)
    (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => hK j)
    (by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨j, -, r, hr, er⟩ := (A.mem_strand_iff t (z, v) ⟨hz2, abs_le.2 hv⟩).2 hz
      rcases eq_or_ne j i with rfl | hj
      · exact .inl ⟨r, hr.le, er⟩
      · exact .inr (mem_iUnion₂.2 ⟨j, hj, r, hr.le, er⟩))
    ⟨_, ⟨u, abs_le.1 hu, rfl⟩, p, hp.le, e⟩
    ⟨_, ⟨u', abs_le.1 hu', rfl⟩, mem_iUnion₂.2 ⟨i', Ne.symm hne, p', hp'.le, e'⟩⟩
  obtain ⟨j, hj, hqj⟩ := mem_iUnion₂.1 hq
  exact disjoint_left.1 (hdisj i j hj.symm) hqi hqj

/-- **The arch system of the chosen components.** -/
def system (hA : L.toLink.IsOpenTubeFamily A.tube) : ArchSystem S.link.toLink κ₁ where
  tube := S.tube
  ring := S.ring
  injective_ring := S.injective_ring
  arch t := A.arch (S.arch t)
  isOpenEmbedding_arch t := A.isOpenEmbedding_arch _
  injOn_arch t t' x hx x' hx' e := by
    obtain ⟨h1, h2⟩ := A.injOn_arch _ _ x hx x' hx' e
    exact ⟨S.arch.injective h1, h2⟩
  ring_tube t b e he := by
    rw [S.sphereTube_tube, S.turn_ring, Circle.coe_one, one_mul, S.index_ring]
    exact A.ring_tube _ b e he
  holes := S.holes
  holes_subset t z hz := A.holes_subset _ hz.1
  mem_strand_iff t x hx := by
    simp only [S.exists_sphereTube_tube_iff]
    constructor
    · rintro ⟨j, hj, p, hp, e⟩
      have hz : x.1 ∈ A.holes (S.arch t) :=
        (A.mem_strand_iff _ x hx).1 ⟨_, S.index_notMem_ring hj, p, hp, e⟩
      obtain ⟨i, -, q, hq, eq⟩ := (A.mem_strand_iff (S.arch t) (x.1, 0)
        ⟨hx.1, by simp⟩).2 hz
      obtain rfl := eq_of_vertical hA hz hx.2 (by simp) hp hq e eq
      exact ⟨hz, j, hj, q, hq, eq⟩
    · rintro ⟨hz, j, hj, p, hp, e⟩
      obtain ⟨i, -, q, hq, eq⟩ := (A.mem_strand_iff (S.arch t) x hx).2 hz
      obtain rfl := eq_of_vertical hA hz (by simp) hx.2 hp hq e eq
      exact ⟨j, hj, q, hq, eq⟩
  mem_strandBoundary t x hx j hj b a e := by
    rw [S.sphereTube_tube, ← Circle.coe_mul] at e
    have h1 : S.turn j b = 1 := S.turn_arch t x hx j hj b _ e
    rw [h1, one_mul] at e
    obtain ⟨hz, hline⟩ := A.mem_strandBoundary _ x hx _ (S.index_notMem_ring hj) b a e
    refine ⟨hz, fun u hu => ?_⟩
    obtain ⟨b', hb'⟩ := hline u hu
    refine ⟨b', ?_⟩
    rw [S.sphereTube_tube, S.turn_arch t (x.1, u) ⟨hx.1, hu⟩ j hj b' a hb', Circle.coe_one,
      one_mul, hb']

variable (hA : L.toLink.IsOpenTubeFamily A.tube)

/-- The middle of the chosen arches lies in that of all. -/
theorem middle_system_subset : (S.system hA).middle ⊆ A.middle :=
  iUnion_subset fun t => subset_iUnion_of_subset (S.arch t) subset_rfl

/-- The cut tubes of the chosen system are the chosen open tubes outside the chosen middles. -/
theorem cutTubes_system : (S.system hA).cutTubes =
    {q | ∃ j ∉ range S.ring, ∃ p : Circle × ℂ,
      ‖p.2‖ < 1 ∧ sphereTube A.tube (S.index j) p = q} \ (S.system hA).middle := by
  simp only [ArchSystem.cutTubes, system, S.exists_sphereTube_tube_iff]

end SubArches

end Canon.CraneYetter

end
