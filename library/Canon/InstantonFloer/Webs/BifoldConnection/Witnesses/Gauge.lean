/-
Automorphisms of a bifold bundle that lift to sections of its associated bundle of groups SU(2).
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Compatible
import Canon.Lemmas.GaugeAnalysis.BifoldSigns
import Canon.Lemmas.GaugeAnalysis.Marking.FrameLift
import Canon.Lemmas.GaugeAnalysis.Marking.QuaternionExtension

/-!
# The gauge group of determinant one

The adjoint action of `SO(3)` on `SU(2)` associates to an `SO(3)` bundle `P` a bundle of groups,
whose sections act on `P` by conjugation.  An automorphism of `P` that is given by such a section
extends to every lift of `P` to an `SU(2)` bundle, and conversely.

## Main definitions

* `InstantonWeb.BundleMarking.IsIsoOver`: isomorphisms of bundles over a set.
* `InstantonWeb.BundleMarking.IsSpinSection`: sections of the bundle of groups over an automorphism.

## Main results

* `InstantonWeb.BundleMarking.isCompatible_iff_exists_isSpinSection`: the automorphisms which extend
  to a lift are those which lift to a section.
* `InstantonWeb.BundleMarking.IsSpinSection.exists_extension`: sections extend across a submanifold
  of codimension two.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter GaugeAnalysis GaugeAnalysis.BifoldConnection GaugeAnalysis.Marking
open FarTopology.Excision (CircleModel.eq_or_neg_of_lifts)
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)
open FarTopology.Excision.ParallelFrame (unit_mul_star lifts_mul exists_lifts)

noncomputable section

namespace InstantonWeb.BundleMarking

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P Q : BifoldBundle A} {R T w : Set M}
  {τ : FrameZeroForm A}

/-- The rotations `τ` of the frames are over the set `T`, off the singular set, an isomorphism from
the bundle `P` to the bundle `Q`. -/
structure IsIsoOver (P Q : BifoldBundle A) (T : Set M) (τ : FrameZeroForm A) : Prop where
  /-- It is smooth. -/
  contDiffOn : ∀ i, ContDiffOn ℝ ∞ (τ i) {x | A.IsRegularPoint i x ∧ A.chart i x ∈ T}
  /-- It consists of rotations. -/
  isRotation : ∀ i x, A.IsRegularPoint i x → A.chart i x ∈ T → IsRotation (τ i x)
  /-- It commutes with the changes of frames. -/
  transition_mul : ∀ i j x y, A.IsRegularPoint i x → A.IsRegularPoint j y →
    A.chart i x = A.chart j y → A.chart i x ∈ T →
      Q.transition i j x y * τ i x = τ j y * P.transition i j x y

/-- The unit quaternions `g` of the frames are over the set `T`, off the singular set, a continuous
section over the automorphism `τ` of the bundle with fibre `SU(2)` associated to `P` by the adjoint
action. -/
structure IsSpinSection (P : BifoldBundle A) (T : Set M) (τ : FrameZeroForm A)
    (g : A.Index → Coord n → ℍ[ℝ]) : Prop where
  /-- It is continuous. -/
  continuousOn : ∀ i, ContinuousOn (g i) {x | A.IsRegularPoint i x ∧ A.chart i x ∈ T}
  /-- It lies over the automorphism. -/
  liftsRotation : ∀ i x, A.IsRegularPoint i x → A.chart i x ∈ T → LiftsRotation (g i x) (τ i x)
  /-- The changes of frames act by conjugation. -/
  mul_eq : ∀ i j x y, A.IsRegularPoint i x → A.IsRegularPoint j y → A.chart i x = A.chart j y →
    A.chart i x ∈ T → ∀ q, LiftsRotation q (P.transition i j x y) → q * g i x = g j y * q

/-- The inverse of a change of frames. -/
theorem star_transition (P : BifoldBundle A) {i j : A.Index} {x y : Coord n}
    (hx : A.IsRegularPoint i x) (hy : A.IsRegularPoint j y) (e : A.chart i x = A.chart j y) :
    star (P.transition i j x y) = P.transition j i y x :=
  left_inv_eq_right_inv (P.isRotation _ _ _ _ hx hy e).1
    (by rw [P.transition_comp _ _ _ _ _ _ hy hx hy e.symm e, P.transition_self _ _ hy])

/-- An automorphism given by a section extends to every lift. -/
theorem IsSpinSection.isCompatible {g : A.Index → Coord n → ℍ[ℝ]} (h : IsSpinSection P T τ g)
    (L : SpinLift P R) : L.IsCompatible L T τ := by
  have hreg : ∀ p ∈ L.pieces, ∀ x ∈ p.2, A.IsRegularPoint p.1 x := fun p hp x hx =>
    ((L.isOpen_piece p hp).2 x hx).1
  refine ⟨fun p q x y => L.lift p q x y * g p.1 x, fun p hp q hq x hx y hy e hm =>
    lifts_mul (L.liftsRotation p hp q hq x hx y hy e) (h.liftsRotation _ _ (hreg p hp x hx) hm),
    fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' hm => ?_,
    fun p hp q hq U ψ hl => ?_⟩
  · rw [mul_assoc, ← h.mul_eq _ _ _ _ (hreg p hp x hx) (hreg p' hp' x' hx') e hm _
      (L.liftsRotation p hp p' hp' x hx x' hx' e), ← mul_assoc, ← mul_assoc,
      L.lift_comp p hp p' hp' q' hq' x hx x' hx' y' hy' e (e.symm.trans e''),
      L.lift_comp p hp q hq q' hq' x hx y hy y' hy' e' (e'.symm.trans e'')]
  · exact ((L.continuousOn_lift p hp q hq U ψ hl).mono fun r hr => ⟨hr.1, hr.2.1⟩).mul
      ((h.continuousOn p.1).mono fun r hr => ⟨hreg p hp r hr.1.2, hr.2.2⟩)

/-- **From extensions to sections.**  An automorphism over a set on which there is a lift is given
by a section if it extends to the lift. -/
theorem exists_isSpinSection (hτ : IsIsoOver P P T τ) (L : SpinLift P R) (hT : T ⊆ R)
    (h : L.IsCompatible L T τ) : ∃ g, IsSpinSection P T τ g := by
  classical
  obtain ⟨u, h1, h2, h3⟩ := h
  have hreg : ∀ p ∈ L.pieces, ∀ y ∈ p.2, A.IsRegularPoint p.1 y := fun p hp y hy =>
    ((L.isOpen_piece p hp).2 y hy).1
  have hex : ∀ i x, ∃ g : ℍ[ℝ], A.IsRegularPoint i x → A.chart i x ∈ T → ∀ p ∈ L.pieces, ∀ y ∈ p.2,
      A.chart p.1 y = A.chart i x → ∀ c, LiftsRotation c (P.transition p.1 i y x) →
        g = c * u p p y y * star c := by
    intro i x
    by_cases hx : A.IsRegularPoint i x ∧ A.chart i x ∈ T
    · obtain ⟨p₀, hp₀, y₀, hy₀, e₀⟩ := L.exists_piece _ (hT hx.2)
      obtain ⟨c₀, hc₀⟩ := exists_lifts (P.isRotation _ _ _ _ (hreg p₀ hp₀ y₀ hy₀) hx.1 e₀)
      refine ⟨c₀ * u p₀ p₀ y₀ y₀ * star c₀, fun _ _ p hp y hy e c hc => ?_⟩
      have e' := e₀.trans e.symm
      have hl := L.liftsRotation p₀ hp₀ p hp y₀ hy₀ y hy e'
      have k := h2 p₀ hp₀ p hp p₀ hp₀ p hp y₀ hy₀ y hy y₀ hy₀ y hy e' rfl e' (e₀.symm ▸ hx.2)
      have hcl := lifts_mul hc hl
      rw [P.transition_comp _ _ _ _ _ _ (hreg p₀ hp₀ y₀ hy₀) (hreg p hp y hy) hx.1 e' e] at hcl
      have hu : u p p y y = L.lift p₀ p y₀ y * u p₀ p₀ y₀ y₀ * star (L.lift p₀ p y₀ y) := by
        rw [← k, mul_assoc, (unit_mul_star hl.1).1, mul_one]
      have hs : c * u p p y y * star c =
          c * L.lift p₀ p y₀ y * u p₀ p₀ y₀ y₀ * star (c * L.lift p₀ p y₀ y) := by
        rw [hu, star_mul]
        simp only [mul_assoc]
      rw [hs]
      rcases CircleModel.eq_or_neg_of_lifts hcl hc₀ with e | e <;> rw [e]
      simp only [star_neg, neg_mul, mul_neg, neg_neg]
    · exact ⟨0, fun h h' => absurd ⟨h, h'⟩ hx⟩
  choose g hg using hex
  refine ⟨g, fun i x₀ hx₀ => ?_, fun i x hx hm => ?_, fun i j x y hx hy e hm q hq => ?_⟩
  · obtain ⟨p, hp, y, hy, e⟩ := L.exists_piece _ (hT hx₀.2)
    obtain ⟨U, ψ, hU, hxU, hUd, hψx, hψm, hψs, hψc⟩ :=
      A.exists_lift i p.1 x₀ hx₀.1.1 y (hreg p hp y hy).1 e.symm
    obtain ⟨f, hf, hfP⟩ := P.exists_extension i p.1 U ψ ⟨hU, hUd, hψm, hψs, hψc⟩
    have hψ : ContinuousOn ψ U := hψs.continuousOn
    have hO : IsOpen ((U ∩ ψ ⁻¹' p.2) ∩ {x | IsFree (A.axes i) x}) :=
      (hψ.isOpen_inter_preimage hU (L.isOpen_piece p hp).1).inter (isOpen_setOf_isFree _)
    have hr : ∀ r ∈ (U ∩ ψ ⁻¹' p.2) ∩ {x | IsFree (A.axes i) x}, A.IsRegularPoint i r :=
      fun r hr => ⟨hUd hr.1.1, hr.2⟩
    obtain ⟨N, c, hN, hxN, hNO, hc, hcl⟩ := exists_continuousOn_lifts hO (f := f)
      (hf.continuousOn.mono fun r hr => hr.1.1) (fun r hr' => by
        rw [hfP r hr'.1.1 hr'.2]
        exact P.isRotation _ _ _ _ (hr r hr') (hreg p hp _ hr'.1.2) (hψc r hr'.1.1).symm)
      ⟨⟨hxU, show ψ x₀ ∈ p.2 from hψx.symm ▸ hy⟩, hx₀.1.2⟩
    have hu : ContinuousOn (fun r => u p p r r) {r ∈ p.2 | A.chart p.1 r ∈ T} :=
      (h3 p hp p hp (A.domain p.1) id ⟨A.isOpen_domain _, Subset.rfl, mapsTo_id _, contDiffOn_id,
        fun _ _ => rfl⟩).mono fun r hr => ⟨⟨(hreg p hp r hr.1).1, hr.1⟩, hr.1, hr.2⟩
    have key : ∀ r ∈ {x | A.IsRegularPoint i x ∧ A.chart i x ∈ T} ∩ N,
        g i r = star (c r) * u p p (ψ r) (ψ r) * star (star (c r)) := fun r hr' => by
      have hrO := hNO hr'.2
      have e' := hψc r hrO.1.1
      refine hg i r hr'.1.1 hr'.1.2 p hp _ hrO.1.2 e' _ ?_
      rw [← star_transition P hr'.1.1 (hreg p hp _ hrO.1.2) e'.symm, ← hfP r hrO.1.1 hrO.2]
      exact liftsRotation_star (hfP r hrO.1.1 hrO.2 ▸ P.isRotation _ _ _ _ hr'.1.1
        (hreg p hp _ hrO.1.2) e'.symm) (hcl r hr'.2)
    refine (continuousWithinAt_inter (hN.mem_nhds hxN)).1 ?_
    refine ContinuousWithinAt.congr ?_ key (key x₀ ⟨hx₀, hxN⟩)
    have hc' : ContinuousOn (fun r => star (c r))
        ({x | A.IsRegularPoint i x ∧ A.chart i x ∈ T} ∩ N) := (hc.mono inter_subset_right).star
    exact ((hc'.mul (hu.comp (hψ.mono fun r hr' => (hNO hr'.2).1.1) fun r hr' =>
      ⟨(hNO hr'.2).1.2, by rw [hψc r (hNO hr'.2).1.1]; exact hr'.1.2⟩)).mul hc'.star) x₀ ⟨hx₀, hxN⟩
  · obtain ⟨p, hp, y, hy, e⟩ := L.exists_piece _ (hT hm)
    have hy' := hreg p hp y hy
    have hrot := P.isRotation _ _ _ _ hy' hx e
    obtain ⟨c, hc⟩ := exists_lifts hrot
    rw [hg i x hx hm p hp y hy e c hc]
    have k := lifts_mul (lifts_mul hc (h1 p hp p hp y hy y hy rfl (e ▸ hm)))
      (liftsRotation_star hrot hc)
    rwa [P.transition_self _ _ hy', one_mul, hτ.transition_mul _ _ _ _ hy' hx e (e ▸ hm),
      mul_assoc (τ i x), mul_star_of_isRotation hrot, mul_one] at k
  · obtain ⟨p, hp, z, hz, e'⟩ := L.exists_piece _ (hT hm)
    have hz' := hreg p hp z hz
    obtain ⟨c, hc⟩ := exists_lifts (P.isRotation _ _ _ _ hz' hx e')
    have hqc := lifts_mul hq hc
    rw [P.transition_comp _ _ _ _ _ _ hz' hx hy e' e] at hqc
    rw [hg i x hx hm p hp z hz e' c hc, hg j y hy (e ▸ hm) p hp z hz (e'.trans e) _ hqc, star_mul]
    simp only [mul_assoc]
    rw [(unit_mul_star hq.1).2, mul_one]

/-- **Automorphisms of determinant one.**  An automorphism of a bundle extends to its lift over a
set exactly if it lifts there to a section of the associated bundle with fibre `SU(2)`. -/
theorem isCompatible_iff_exists_isSpinSection (hτ : IsIsoOver P P T τ) (L : SpinLift P R)
    (hT : T ⊆ R) : L.IsCompatible L T τ ↔ ∃ g, IsSpinSection P T τ g :=
  ⟨exists_isSpinSection hτ L hT, fun ⟨_, h⟩ => h.isCompatible L⟩

/-- **Sections extend** across a submanifold of codimension two. -/
theorem IsSpinSection.exists_extension (hτ : IsIsoOver P P T τ) (hT : IsOpen T)
    (hTw : IsOpen (T \ w)) (hw : ∀ m ∈ T ∩ w, ∃ V, IsCodimTwoAt n V w m)
    {g : A.Index → Coord n → ℍ[ℝ]} (h : IsSpinSection P (T \ w) τ g) :
    ∃ g', IsSpinSection P T τ g' := by
  let D : A.Index → Set (Coord n) := fun i => {x | A.IsRegularPoint i x ∧ A.chart i x ∈ T}
  have hD : ∀ i, IsOpen (D i) := fun i => isOpen_setOf_isRegularPoint A i hT
  have hDw : ∀ i, D i \ A.chart i ⁻¹' w = {x | A.IsRegularPoint i x ∧ A.chart i x ∈ T \ w} :=
    fun i => by
      ext x
      exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  have hext := fun i => exists_continuousOn_extension (w := A.chart i ⁻¹' w) (hD i)
    (by rw [hDw]; exact isOpen_setOf_isRegularPoint A i hTw) (fun x hx V hV => by
      obtain ⟨W, hW⟩ := hw _ ⟨hx.1.2, hx.2⟩
      obtain ⟨φ, hφ, e⟩ := exists_openPartialHomeomorph_chart hx.1.1
      obtain ⟨Φ, l, hΦ, hl, hwl⟩ := exists_chart_of_isCodimTwoAt hW
      refine exists_isPreconnected_sdiff_of_chart (by simp) (φ.trans Φ) ?_ hl (fun z hz => ?_)
        hx.2 hV
      · simpa [hφ, e] using hΦ
      · rw [OpenPartialHomeomorph.trans_source] at hz
        rw [mem_preimage, ← e, hwl _ hz.2]
        rfl)
    (hτ.contDiffOn i).continuousOn (fun x hx => hτ.isRotation i x hx.1 hx.2)
    (hDw i ▸ h.continuousOn i) fun x hx => h.liftsRotation i x hx.1.1 ⟨hx.1.2, hx.2⟩
  choose hd g' hg' he hl using hext
  refine ⟨g', hg', fun i x hx hm => hl i x ⟨hx, hm⟩, fun i j x y hx hy e hm q hq => ?_⟩
  obtain ⟨U, ψ, hU, hxU, hUd, hψx, hψm, hψs, hψc⟩ := A.exists_lift i j x hx.1 y hy.1 e
  obtain ⟨f, hf, hfP⟩ := P.exists_extension i j U ψ ⟨hU, hUd, hψm, hψs, hψc⟩
  have hψ : ContinuousAt ψ x := hψs.continuousOn.continuousAt (hU.mem_nhds hxU)
  have hyD : y ∈ D j := ⟨hy, e ▸ hm⟩
  have hW : IsOpen (U ∩ ψ ⁻¹' D j ∩ D i) :=
    (hψs.continuousOn.isOpen_inter_preimage hU (hD j)).inter (hD i)
  obtain ⟨N, c, hN, hxN, hNW, hc, hcl⟩ := exists_continuousOn_lifts hW (f := f)
    (hf.continuousOn.mono fun r hr => hr.1.1) (fun r hr => by
      rw [hfP r hr.1.1 hr.2.1.2]
      exact P.isRotation _ _ _ _ hr.2.1 hr.1.2.1 (hψc r hr.1.1).symm)
    ⟨⟨hxU, show ψ x ∈ D j from hψx.symm ▸ hyD⟩, hx, hm⟩
  have : (𝓝[(A.chart i ⁻¹' w)ᶜ] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hd i ⟨hx, hm⟩)
  have hcx : ContinuousAt c x := hc.continuousAt (hN.mem_nhds hxN)
  have hgi : ContinuousAt (g' i) x := (hg' i).continuousAt ((hD i).mem_nhds ⟨hx, hm⟩)
  have hgj : ContinuousAt (fun r => g' j (ψ r)) x :=
    ContinuousAt.comp (by rw [hψx]; exact (hg' j).continuousAt ((hD j).mem_nhds hyD)) hψ
  have key : c x * g' i x = g' j (ψ x) * c x := by
    refine tendsto_nhds_unique (l := 𝓝[(A.chart i ⁻¹' w)ᶜ] x)
      ((hcx.mul hgi).tendsto.mono_left nhdsWithin_le_nhds)
      (((hgj.mul hcx).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hxN)] with r hr hrN
    have hrW := hNW hrN
    have er := hψc r hrW.1.1
    have k := h.mul_eq i j r (ψ r) hrW.2.1 hrW.1.2.1 er.symm ⟨hrW.2.2, hr⟩ (c r)
      (hfP r hrW.1.1 hrW.2.1.2 ▸ hcl r hrN)
    have hj : ψ r ∈ D j \ A.chart j ⁻¹' w := ⟨hrW.1.2, fun h' => hr (by
      rwa [mem_preimage, er] at h')⟩
    show g' j (ψ r) * c r = c r * g' i r
    rw [he i ⟨hrW.2, hr⟩, he j hj, k]
  rw [hψx] at key
  have hcP : LiftsRotation (c x) (P.transition i j x y) := by
    have := hcl x hxN
    rwa [hfP x hxU hx.2, hψx] at this
  rcases CircleModel.eq_or_neg_of_lifts hq hcP with rfl | rfl
  · exact key
  · rw [neg_mul, mul_neg, key]

end InstantonWeb.BundleMarking
