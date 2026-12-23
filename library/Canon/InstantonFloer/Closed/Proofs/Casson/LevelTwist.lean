/-
The levels of a critical connection of a word of layers differ by the twists of the word.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarGauge
import Canon.InstantonFloer.Closed.Proofs.Casson.LayerTower
import Canon.InstantonFloer.Closed.Proofs.Casson.LevelTuple
import Canon.InstantonFloer.Closed.Proofs.Casson.TwistBandMove
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.TwistWord

/-!
# The levels of a critical connection

Let a connection solve the equation of a word of layers below the height `H` of a collar.  Then it
is flat there off the strips of the layers.  The tuples of two levels without a layer between them
are conjugate by the transport along the line over the base point, and across a layer the tuple is
moved by the twist flow of its curve for its signed time: the loops off the strip are carried
along, and the crossing arc changes by the exponential of the holonomy at the corner of a square
about the disc of the layer.  So the tuple above all layers is the word applied to the tuple below
them.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.levelTuple_eq_conjugate`: no layer between.
* `FarTopology.InstantonClosed.Casson.CollarLayers.twistFlow_levelTuple`: across a layer.
* `FarTopology.InstantonClosed.Casson.CollarLayers.layerWord_levelTuple`: across all layers.
* `FarTopology.InstantonClosed.Casson.CollarLayers.IsLayerCritical.exists_conjugate_layerWord`: for
  critical connections of the word.
* `FarTopology.InstantonClosed.Casson.CollarLayers.toFun_line_eq_one`: the line where `A` is zero.
* `FarTopology.InstantonClosed.Casson.CollarLayers.layerWord_levelTuple_eq`,
  `FarTopology.InstantonClosed.Casson.CollarLayers.levelTuple_eq_of_flat_slab`: then no conjugation.
-/

noncomputable section

open Set Metric Filter InstantonFloer.Closed Canon.CassonHeegaard SU2Rep
open scoped Manifold ContDiff Quaternion Topology

namespace FarTopology.InstantonClosed.Casson

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The two ways round a square have the same transport. -/
private theorem toFun_square {X G : Type} [TopologicalSpace X] [Group G] (τ : PathTransport X G)
    {a b a' b' : X} (p : Path a b) (p' : Path a' b') (v : Path a a') (v' : Path b b')
    (F : C(unitInterval × unitInterval, X)) (hp : ∀ t, F (t, 0) = p t)
    (hp' : ∀ t, F (t, 1) = p' t)
    (hv : ∀ r, F (0, r) = v r) (hv' : ∀ r, F (1, r) = v' r) :
    τ.toFun p * τ.toFun v' = τ.toFun v * τ.toFun p' := by
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let q : Path (0 : unitInterval) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩
  let P : Path ((0 : unitInterval), (0 : unitInterval)) (1, 0) :=
    q.map (f := fun t => (t, (0 : unitInterval))) (by fun_prop)
  let P' : Path ((0 : unitInterval), (1 : unitInterval)) (1, 1) :=
    q.map (f := fun t => (t, (1 : unitInterval))) (by fun_prop)
  let V : Path ((0 : unitInterval), (0 : unitInterval)) (0, 1) :=
    q.map (f := fun t => ((0 : unitInterval), t)) (by fun_prop)
  let V' : Path ((1 : unitInterval), (0 : unitInterval)) (1, 1) :=
    q.map (f := fun t => ((1 : unitInterval), t)) (by fun_prop)
  have h := (τ.comap F).map_homotopic
    (SimplyConnectedSpace.paths_homotopic (P.trans V') (V.trans P'))
  rw [PathTransport.map_trans, PathTransport.map_trans] at h
  rw [← τ.toFun_congr (P.map F.continuous) p hp, ← τ.toFun_congr (V'.map F.continuous) v' hv',
    ← τ.toFun_congr (V.map F.continuous) v hv, ← τ.toFun_congr (P'.map F.continuous) p' hp']
  exact h

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o o' : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o'}
  {A : Form M}

/-- The inverse of the transport along a segment of a disc is its segment transport. -/
private theorem exists_isSegmentTransport {X : Type} [TopologicalSpace X] {j : X → M}
    (hA : IsConnection A) (hj : Continuous j)
    (hflat : ∀ x, ∀ᶠ y in 𝓝 (j x), ∀ a, starCurvature e A a y = 0)
    {τ : PathTransport X (unitary ℍ[ℝ])} (hτ : IsFlatTransport e A j τ) {φ : ℝ × E2 → M}
    (hφ : ContMDiff 𝓘(ℝ, ℝ × E2) (𝓡 3) ∞ φ) (y w : E2) {a b : X} (p : Path a b)
    (hp : ∀ r : unitInterval, j (p r) = φ (0, y + ((r : ℝ) - 1 / 2) • w)) :
    ∃ W, IsSegmentTransport A e (fun σ => φ (0, y + σ • w)) W ∧
      W (1 / 2) = (((τ.toFun p)⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) := by
  set z : ℝ → ℝ × E2 := fun σ => (0, y + σ • w)
  have hz : ContDiff ℝ ∞ z := by fun_prop
  have hzd : ∀ σ, HasDerivAt z (0, w) σ := fun σ => HasDerivAt.prodMk (hasDerivAt_const σ 0)
    ((((hasDerivAt_id σ).smul_const w).const_add y).congr_deriv (one_smul ℝ w))
  set k : ℝ := (2 * Real.pi)⁻¹
  have hk : k * (2 * Real.pi) = 1 := inv_mul_cancel₀ Real.two_pi_pos.ne'
  set a' : ℝ × ℝ → ℍ[ℝ] := fun x => k • layerPullback e φ A (z (-(1 / 2) + k * x.1)) (0, w)
  have ha : ContDiff ℝ ∞ a' :=
    ((contDiff_layerPullback hφ hA _).comp (hz.comp (by fun_prop))).const_smul k
  have hre : ∀ x, (a' x).re = 0 := fun x => by simp [a', re_layerPullback hA]
  set u : ℝ → ℍ[ℝ] := fun r => LinearTransport.transport 0 a' (r, 0)
  have hu : ∀ r, HasDerivAt u (-a' (r, 0) * u r) r := fun r =>
    LinearTransport.hasDerivAt_transport 0 ha r 0
  have hu0 : u 0 = 1 := LinearTransport.transport_zero 0 ha hre 0
  refine ⟨fun σ => u (2 * Real.pi * (σ + 1 / 2)),
    ⟨by simp [hu0], fun σ _ => ?_⟩, ?_⟩
  · have h := (hu (2 * Real.pi * (σ + 1 / 2))).scomp σ
      (((hasDerivAt_id σ).add_const (1 / 2 : ℝ)).const_mul (2 * Real.pi))
    refine (h.congr_deriv ?_).hasDerivWithinAt
    have hpt : -(1 / 2) + k * (2 * Real.pi * (σ + 1 / 2)) = σ := by
      rw [← mul_assoc, hk]; ring
    rw [show alongCurve e A (fun σ => φ (0, y + σ • w)) σ =
        layerPullback e φ A (z σ) (0, w) from alongCurve_comp hφ (hzd σ)]
    simp only [a', hpt, mul_one, neg_mul, smul_neg, smul_mul_assoc, smul_smul]
    rw [mul_comm, hk, one_smul]
  · have h := hτ.coe_inv_eq hA hj hflat p (c := fun r => φ (z (-(1 / 2) + k * r)))
      ((hφ.comp (hz.comp (by fun_prop)).contMDiff).of_le (by simp))
      (fun r => by
        rw [hp, show -(1 / 2) + k * (2 * Real.pi * r) = (r : ℝ) - 1 / 2 by
          rw [← mul_assoc, hk]; ring])
      (u := u) (fun r => (hu r).congr_deriv (by
        rw [show alongCurve e A (fun r => φ (z (-(1 / 2) + k * r))) r = a' (r, 0) from
          (alongCurve_comp_affine (q := φ ∘ z) (hφ.comp hz.contMDiff) _ k r).trans
            (congrArg (k • ·) (alongCurve_comp hφ (hzd _)))])) hu0
      fun r => LinearTransport.norm_transport 0 ha hre _
    rw [h]
    norm_num

/-- Where the connection vanishes about a path its transport is trivial. -/
private theorem toFun_eq_one_of_zero {X : Type} [TopologicalSpace X] {j : X → M}
    {τ : PathTransport X (unitary ℍ[ℝ])} (hτ : IsFlatTransport e A j τ) {a b : X} (p : Path a b)
    (hzero : ∀ t, ∀ᶠ y in 𝓝 (j (p t)), ∀ c, A c y = 0) : τ.toFun p = 1 := by
  choose U hU hUo hUm using fun t => eventually_nhds_iff.1 (hzero t)
  have hg : IsUnitGauge e A (⋃ t, U t) (fun _ => 1) :=
    ⟨contMDiffOn_const, fun y hy c => by
      obtain ⟨t, ht⟩ := mem_iUnion.1 hy
      rw [show e.deriv c (fun _ => ((1 : unitary ℍ[ℝ]) : ℍ[ℝ])) y = 0 from
        Manifold.frameDeriv_fun_const e.toFun c _ y, mul_zero, hU t y ht c]⟩
  simpa using hτ (isOpen_iUnion hUo) hg p fun t => mem_iUnion.2 ⟨t, hUm t⟩

namespace CollarLayers

variable {g N : ℕ} (C : CollarLayers o g)

/-- The part of the coordinates of a collar below the height `H` off the strips of the layers. -/
private def freePart (T : Fin N → TwistCurve g) (H : ℝ) : Set (C.surface × ℝ) :=
  {z | z.2 < H ∧ ∀ k : Fin N, z.2 ∈ Icc (layerHeight k - 1 / 2) (layerHeight k + 1 / 2) →
    z.1 ∉ innerStrip (C.band (T k)).band}

variable {T : Fin N → TwistCurve g} {H : ℝ}

/-- A level off the layers is in the free part. -/
private theorem level_mem {h : ℝ} (hh : h < H)
    (hl : ∀ k : Fin N, h ∉ Icc (layerHeight k - 1 / 2) (layerHeight k + 1 / 2)) (p : C.surface) :
    (p, h) ∈ C.freePart T H :=
  ⟨hh, fun k hk => absurd hk (hl k)⟩

/-- The line over the base point is in the free part. -/
private theorem line_mem (r : Iio H) : (C.base, (r : ℝ)) ∈ C.freePart T H :=
  ⟨r.2, fun k _ => (C.band (T k)).base_notMem_innerStrip⟩

/-- The free part is open. -/
private theorem isOpen_freePart : IsOpen (C.freePart T H) := by
  simp only [freePart, ofPred_and, ofPred_forall]
  refine (isOpen_lt continuous_snd continuous_const).inter (isOpen_iInter_of_finite fun k => ?_)
  have h : IsClosed (innerStrip (C.band (T k)).band ×ˢ
      Icc (layerHeight k - 1 / 2) (layerHeight k + 1 / 2)) :=
    (C.isCompact_innerStrip (T k)).isClosed.prod isClosed_Icc
  convert h.isOpen_compl using 1
  ext z
  exact ⟨fun hh hz => hh hz.2 hz.1, fun hh h2 h1 => hh ⟨h1, h2⟩⟩

/-- A level as a map to the free part. -/
private def levelMap (h : ℝ) (hh : ∀ p, (p, h) ∈ C.freePart T H) :
    C(C.surface, ↥(C.freePart T H)) :=
  ⟨fun p => ⟨(p, h), hh p⟩, by fun_prop⟩

/-- The line over the base point as a map to the free part. -/
private def lineMap (T : Fin N → TwistCurve g) (H : ℝ) : C(Iio H, ↥(C.freePart T H)) :=
  ⟨fun r => ⟨(C.base, r), line_mem C r⟩, by fun_prop⟩

/-- A vertical path in the free part. -/
private def vert (b : C.surface) {h h' : ℝ} (q : Path h h')
    (hb : ∀ r, (b, q r) ∈ C.freePart T H) :
    Path (⟨(b, h), by simpa using hb 0⟩ : ↥(C.freePart T H)) ⟨(b, h'), by simpa using hb 1⟩ where
  toFun r := ⟨(b, q r), hb r⟩
  source' := by simp
  target' := by simp

/-- Along a path whose verticals are free the transports of two levels differ by the verticals. -/
private theorem level_vert (τ : PathTransport ↥(C.freePart T H) (unitary ℍ[ℝ]))
    {a b : C.surface} (p : Path a b) {h h' : ℝ} (q : Path h h')
    (hpq : ∀ t r, (p t, q r) ∈ C.freePart T H) (hh : ∀ x, (x, h) ∈ C.freePart T H)
    (hh' : ∀ x, (x, h') ∈ C.freePart T H) :
    (τ.comap (C.levelMap h hh)).toFun p *
        τ.toFun (C.vert b q fun r => by simpa using hpq 1 r) =
      τ.toFun (C.vert a q fun r => by simpa using hpq 0 r) *
        (τ.comap (C.levelMap h' hh')).toFun p :=
  toFun_square τ (p.map (C.levelMap h hh).continuous) (p.map (C.levelMap h' hh').continuous)
    _ _ ⟨fun z => ⟨(p z.1, q z.2), hpq _ _⟩, by fun_prop⟩
    (fun _ => Subtype.ext (Prod.ext rfl q.source)) (fun _ => Subtype.ext (Prod.ext rfl q.target))
    (fun _ => Subtype.ext (Prod.ext p.source rfl)) fun _ => Subtype.ext (Prod.ext p.target rfl)

/-- Transports along the segment between two levels of a point are those of the line. -/
private theorem vert_base (τ : PathTransport ↥(C.freePart T H) (unitary ℍ[ℝ])) {h h' : Iio H}
    (q : Path h h') (hb : ∀ r, (C.base, (Path.segment (h : ℝ) h') r) ∈ C.freePart T H) :
    τ.toFun (C.vert C.base (Path.segment (h : ℝ) h') hb) =
      (τ.comap (C.lineMap T H)).toFun q := by
  have : ContractibleSpace (Iio H) := (convex_Iio H).contractibleSpace ⟨h, h.2⟩
  let q' : Path h h' :=
    { toFun := fun r => ⟨Path.segment (h : ℝ) h' r, (hb r).1⟩
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  rw [(τ.comap (C.lineMap T H)).map_homotopic (SimplyConnectedSpace.paths_homotopic q q')]
  exact τ.toFun_congr _ (q'.map (C.lineMap T H).continuous) fun r => rfl

/-- Two levels of one gap, inside the free part. -/
private theorem conjugate_gap (τ : PathTransport ↥(C.freePart T H) (unitary ℍ[ℝ])) {h h' : Iio H}
    (ha : ∀ p, (p, (h : ℝ)) ∈ C.freePart T H) (hb : ∀ p, (p, (h' : ℝ)) ∈ C.freePart T H)
    (hgap : ∀ x ∈ uIcc (h : ℝ) h', ∀ k : Fin N,
      x ∉ Icc (layerHeight k - 1 / 2) (layerHeight k + 1 / 2))
    (q : Path h h') :
    C.levelTuple (τ.comap (C.levelMap h ha)) =
      conjugate (unitaryMatrix ((τ.comap (C.lineMap T H)).toFun q))
        (C.levelTuple (τ.comap (C.levelMap h' hb))) := by
  have hcol : ∀ (x : C.surface) r, (x, (Path.segment (h : ℝ) h') r) ∈ C.freePart T H := by
    intro x r
    have hr : (Path.segment (h : ℝ) h') r ∈ uIcc (h : ℝ) h' := by
      rw [← segment_eq_uIcc, ← Path.range_segment]
      exact mem_range_self r
    exact C.level_mem ((le_max_iff.1 hr.2).elim (fun h1 => h1.trans_lt h.2)
      fun h1 => h1.trans_lt h'.2) (hgap _ hr) x
  have hcarry : ∀ p : Path C.base C.base,
      (τ.comap (C.levelMap h ha)).toFun p * (τ.comap (C.lineMap T H)).toFun q =
        (τ.comap (C.lineMap T H)).toFun q * (τ.comap (C.levelMap h' hb)).toFun p := fun p => by
    rw [← C.vert_base τ q (hcol C.base)]
    exact C.level_vert τ p _ (fun t r => hcol _ r) ha hb
  funext j
  obtain ⟨p, hp⟩ := Quotient.exists_rep (C.generators j)
  have hp' : C.generators j = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) := hp.symm
  show unitaryMatrix _ = _ * unitaryMatrix _ * _
  rw [hp', PathTransport.holonomyHom_mk, PathTransport.holonomyHom_mk,
    eq_inv_mul_of_mul_eq (hcarry p).symm]
  simp only [← map_inv, ← map_mul]
  congr 1
  group

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {s : Fin N → ℝ}
  {ν : Fin N → Form M} (hA : IsConnection A)
  (hν : ∀ k : Fin N,
    IsGradient e ((C.isLayer_layerMap e (T k) (layerHeight k)).datum.eval e) A (ν k))
  (heq : ∀ x ∈ C.U ∪ C.heights (Iio H), ∀ a, starCurvature e A a x + ∑ k, s k • ν k a x = 0)
include hA hν heq

/-- About the free part the connection is flat. -/
private theorem eventually_flat {z : C.surface × ℝ} (hz : z ∈ C.freePart T H) :
    ∀ᶠ y in 𝓝 (C.collar z), ∀ a, starCurvature e A a y = 0 := by
  filter_upwards [((C.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap) _
    C.isOpen_freePart).mem_nhds (mem_image_of_mem _ hz)]
  rintro _ ⟨⟨p, h⟩, ⟨hh, hp⟩, rfl⟩ a
  refine C.starCurvature_eq_zero_of_notMem hν hA
    (heq _ (Or.inr (C.collar_mem_heights.2 hh))) (fun k hm => ?_) a
  obtain ⟨t, ⟨-, ht⟩, he⟩ := hm
  rw [C.layerMap_eq] at he
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (C.injective he)
  have h0 := (PiLp.norm_apply_le t.2 0).trans (mem_closedBall_zero_iff.1 ht)
  have h1 := (PiLp.norm_apply_le t.2 1).trans (mem_closedBall_zero_iff.1 ht)
  rw [Real.norm_eq_abs] at h0 h1
  refine hp k ?_ ⟨(t.1, t.2 0), ⟨trivial, abs_le.1 h0⟩, rfl⟩
  have hb : |C.bandSign e (T k) * t.2 1| ≤ 1 / 2 := by
    rw [abs_mul, show |C.bandSign e (T k)| = 1 by unfold bandSign; split_ifs <;> norm_num, one_mul]
    exact h1
  show layerHeight k + C.bandSign e (T k) * t.2 1 ∈ _
  constructor <;> linarith [(abs_le.1 hb).1, (abs_le.1 hb).2]

/-- Over the disc of a layer only that layer counts. -/
private theorem layer_equation_below (k : Fin N) (hk : layerHeight k + 1 ≤ H) {t : ℝ × E2}
    (ht : ‖t.2‖ < 1) (a : Fin 3) :
    starCurvature e A a (C.layerMap e (T k) (layerHeight k) t) +
      s k • ν k a (C.layerMap e (T k) (layerHeight k) t) = 0 := by
  have h1 : |t.2 1| < 1 := (PiLp.norm_apply_le t.2 1).trans_lt ht
  have hσ : |C.bandSign e (T k) * t.2 1| < 1 := by
    rwa [abs_mul, show |C.bandSign e (T k)| = 1 by unfold bandSign; split_ifs <;> norm_num,
      one_mul]
  have hx : C.layerMap e (T k) (layerHeight k) t ∈ C.U ∪ C.heights (Iio H) := by
    rw [C.layerMap_eq]
    exact Or.inr (C.collar_mem_heights.2 (mem_Iio.2 (by linarith [(abs_lt.1 hσ).2])))
  rw [C.starCurvature_layerMap hν hA k (heq _ hx) h1 a,
    (C.isLayer_layerMap e (T k) _).gradient_apply hA (hν k) ht a]
  module

/-- Across a layer, from the bottom of its square to the top in its own coordinates. -/
private theorem twist_square (k : Fin N) (hk : layerHeight k + 1 ≤ H)
    {τ : PathTransport ↥(C.freePart T H) (unitary ℍ[ℝ])}
    (hτ : IsFlatTransport e A (fun z : ↥(C.freePart T H) => C.collar z) τ) {h h' : Iio H}
    (hh : (h : ℝ) = layerHeight k - C.bandSign e (T k) * (3 / 5))
    (hh' : (h' : ℝ) = layerHeight k + C.bandSign e (T k) * (3 / 5))
    (ha : ∀ p, (p, (h : ℝ)) ∈ C.freePart T H) (hb : ∀ p, (p, (h' : ℝ)) ∈ C.freePart T H)
    (q : Path h h') :
    twistFlow (T k) (s k) (C.levelTuple (τ.comap (C.levelMap h ha))) =
      conjugate (unitaryMatrix ((τ.comap (C.lineMap T H)).toFun q))
        (C.levelTuple (τ.comap (C.levelMap h' hb))) := by
  set c : ℝ := layerHeight k with hc
  set σ : ℝ := C.bandSign e (T k) with hσ
  set φ := C.layerMap e (T k) c with hφdef
  set B := C.band (T k)
  have hφ : IsLayer e φ := C.isLayer_layerMap e (T k) c
  have hσ1 : |σ| = 1 := by rw [hσ]; unfold bandSign; split_ifs <;> norm_num
  have hj : Continuous fun z : ↥(C.freePart T H) => C.collar z :=
    C.isLocalDiffeomorph.contMDiff.continuous.comp continuous_subtype_val
  have hflat : ∀ z : ↥(C.freePart T H), ∀ᶠ y in 𝓝 (C.collar z),
      ∀ a, starCurvature e A a y = 0 := fun z => C.eventually_flat hA hν heq z.2
  set seg := Path.segment (h : ℝ) h' with hseg
  have hsegval : ∀ r : unitInterval, seg r = c + σ * ((2 * (r : ℝ) - 1) * (3 / 5)) := fun r => by
    simp only [hseg, Path.segment_apply, AffineMap.lineMap_apply_module, hh, hh', smul_eq_mul]
    ring
  have hcol : ∀ x : C.surface, x ∉ innerStrip B.band → ∀ r, (x, seg r) ∈ C.freePart T H := by
    intro x hx r
    have hr : |seg r - c| ≤ 3 / 5 := by
      rw [hsegval, add_sub_cancel_left, abs_mul, hσ1, one_mul, abs_le]
      constructor <;> nlinarith [r.2.1, r.2.2]
    refine ⟨?_, fun l hl => ?_⟩
    · show seg r < H
      linarith [(abs_le.1 hr).2]
    · by_cases hlk : l = k
      · exact hlk ▸ hx
      · have h3 := two_le_abs_layerHeight_sub (Fin.val_injective.ne hlk)
        have h4 : |layerHeight l - c| ≤ 11 / 10 := by
          have := abs_le.1 hr
          rw [abs_le]
          constructor <;> linarith [hl.1, hl.2]
        linarith
  set τa := τ.comap (C.levelMap h ha) with hτa
  set τb := τ.comap (C.levelMap h' hb) with hτb
  let V : ∀ x : C.surface, x ∉ innerStrip B.band → unitary ℍ[ℝ] := fun x hx =>
    τ.toFun (C.vert x seg (hcol x hx))
  have hcarry : ∀ {x x' : C.surface} (p : Path x x') (hp : ∀ t, p t ∉ innerStrip B.band),
      τa.toFun p * V x' (by simpa using hp 1) = V x (by simpa using hp 0) * τb.toFun p :=
    fun p hp => C.level_vert τ p seg (fun t r => hcol _ (hp t) r) ha hb
  have hbase := B.base_notMem_innerStrip
  have hw : V C.base hbase = (τ.comap (C.lineMap T H)).toFun q := C.vert_base τ q _
  -- the band, unrolled
  have : ContractibleSpace (ℝ × ℝ) := inferInstance
  set band : C(ℝ × ℝ, C.surface) :=
    ⟨B.band, B.isLocalDiffeomorph.contMDiff.continuous⟩ with hband
  let β (ρ : PathTransport C.surface (unitary ℍ[ℝ])) (x y : ℝ × ℝ) : unitary ℍ[ℝ] :=
    (ρ.comap band).toFun (Path.segment x y)
  have hβ : ∀ ρ x y z, β ρ x y * β ρ y z = β ρ x z := fun ρ x y z => by
    show (ρ.comap band).toFun _ * (ρ.comap band).toFun _ = _
    rw [← PathTransport.map_trans]
    exact (ρ.comap band).map_homotopic (SimplyConnectedSpace.paths_homotopic _ _)
  have hsp : ∀ (x y : ℝ × ℝ) (r : unitInterval), (Path.segment x y) r =
      ((1 - (r : ℝ)) * x.1 + r * y.1, (1 - (r : ℝ)) * x.2 + r * y.2) := fun x y r => by
    simp [Path.segment_apply, AffineMap.lineMap_apply_module, Prod.ext_iff]
  have hout : ∀ (τ u : ℝ), 1 / 2 < |u| → B.band (τ, u) ∉ innerStrip B.band := by
    rintro τ u hu ⟨⟨τ', u'⟩, ⟨-, h'⟩, he⟩
    obtain rfl : u' = u := (B.injective_mod _ _ he).1
    exact absurd (abs_le.2 h') (not_le.2 hu)
  have houtL : ∀ r : unitInterval, (B.band ((Path.segment ((0 : ℝ), (-1 : ℝ)) (0, -(3 / 5))) r)) ∉
      innerStrip B.band := fun r => by
    rw [hsp]
    refine hout _ _ ?_
    rw [abs_of_neg] <;> nlinarith [r.2.1, r.2.2]
  have houtR : ∀ r : unitInterval, (B.band ((Path.segment ((0 : ℝ), (3 / 5 : ℝ)) (0, 1)) r)) ∉
      innerStrip B.band := fun r => by
    rw [hsp]
    refine hout _ _ ?_
    rw [abs_of_pos] <;> nlinarith [r.2.1, r.2.2]
  have hm1 : B.band (0, -1) ∉ innerStrip B.band := hout _ _ (by norm_num)
  have hp1 : B.band (0, 1) ∉ innerStrip B.band := hout _ _ (by norm_num)
  have hmR : B.band (0, -(3 / 5)) ∉ innerStrip B.band := hout _ _ (by norm_num)
  have hpR : B.band (0, 3 / 5) ∉ innerStrip B.band := hout _ _ (by norm_num)
  -- loops off the strip are carried along
  have eS := hcarry B.start B.start_notMem
  have eF := hcarry B.finish B.finish_notMem
  have e1 : β τa (0, -1) (0, -(3 / 5)) * V _ hmR = V _ hm1 * β τb (0, -1) (0, -(3 / 5)) :=
    hcarry ((Path.segment ((0 : ℝ), (-1 : ℝ)) (0, -(3 / 5))).map band.continuous) houtL
  have e3 : β τa (0, 3 / 5) (0, 1) * V _ hp1 = V _ hpR * β τb (0, 3 / 5) (0, 1) :=
    hcarry ((Path.segment ((0 : ℝ), (3 / 5 : ℝ)) (0, 1)).map band.continuous) houtR
  rw [hw] at eS eF
  -- the crossing arc and the lower loop in pieces
  have hacross : ∀ ρ : PathTransport C.surface (unitary ℍ[ℝ]), ρ.toFun B.across =
      β ρ (0, -1) (0, -(3 / 5)) * β ρ (0, -(3 / 5)) (0, 3 / 5) * β ρ (0, 3 / 5) (0, 1) :=
    fun ρ => by
      rw [hβ, hβ]
      refine ρ.toFun_congr B.across ((Path.segment _ _).map band.continuous) fun r => ?_
      rw [Path.map_coe, Function.comp_apply, hsp, B.across_apply]
      show _ = B.band _
      congr 2 <;> ring
  have hlower : τa.toFun B.lower = β τa (0, -1) (0, -(3 / 5)) *
      β τa (0, -(3 / 5)) (2 * Real.pi, -(3 / 5)) * (β τa (0, -1) (0, -(3 / 5)))⁻¹ := by
    have hper : β τa (2 * Real.pi, -(3 / 5)) (2 * Real.pi, -1) =
        β τa (0, -(3 / 5)) (0, -1) := by
      refine τa.toFun_congr ((Path.segment _ _).map band.continuous)
        ((Path.segment _ _).map band.continuous) fun r => ?_
      simp only [Path.map_coe, Function.comp_apply, hsp, hband, ContinuousMap.coe_mk]
      rw [show (1 - (r : ℝ)) * (2 * Real.pi) + r * (2 * Real.pi) = 0 + 2 * Real.pi by ring]
      exact (B.periodic _ 0).trans (congrArg B.band (Prod.ext (by ring) rfl))
    have hrev : β τa (0, -(3 / 5)) (0, -1) = (β τa (0, -1) (0, -(3 / 5)))⁻¹ :=
      eq_inv_of_mul_eq_one_right (by
        rw [hβ]
        show (τa.comap band).toFun _ = 1
        rw [Path.segment_same, PathTransport.map_refl])
    rw [← hrev, ← hper, hβ, hβ]
    refine τa.toFun_congr B.lower ((Path.segment _ _).map band.continuous) fun r => ?_
    rw [Path.map_coe, Function.comp_apply, hsp, B.lower_apply]
    show _ = B.band _
    congr 2 <;> ring
  -- the sides of the square
  have hsquare : ∀ (y w : E2) {a b : ↥(C.freePart T H)} (p : Path a b),
      (∀ r : unitInterval, C.collar ((p r : C.surface × ℝ)) = φ (0, y + ((r : ℝ) - 1 / 2) • w)) →
      ∃ W, IsSegmentTransport A e (fun σ => φ (0, y + σ • w)) W ∧
        W (1 / 2) = (((τ.toFun p)⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) :=
    fun y w a b p hp => exists_isSegmentTransport hA hj hflat hτ hφ.contMDiff y w p hp
  obtain ⟨Bt, hBt, hBv⟩ := hsquare !₂[0, -(3 / 5)] !₂[2 * (3 / 5), 0]
    (((Path.segment ((0 : ℝ), (-(3 / 5) : ℝ)) (0, 3 / 5)).map band.continuous).map
      (C.levelMap h ha).continuous) fun r =>
    (congrArg C.collar (Prod.ext (congrArg B.band ((hsp _ _ r).trans
        (Prod.ext (by simp) (by simp; ring))))
        (by show (h : ℝ) = _; rw [hh]; simp [← hσ]; ring))).trans
      (C.layerMap_eq e (T k) c _).symm
  obtain ⟨Up, hUp, hUv⟩ := hsquare !₂[0, 3 / 5] !₂[2 * (3 / 5), 0]
    (((Path.segment ((0 : ℝ), (-(3 / 5) : ℝ)) (0, 3 / 5)).map band.continuous).map
      (C.levelMap h' hb).continuous) fun r =>
    (congrArg C.collar (Prod.ext (congrArg B.band ((hsp _ _ r).trans
        (Prod.ext (by simp) (by simp; ring)))) (by show (h' : ℝ) = _; rw [hh']; simp [← hσ]))).trans
      (C.layerMap_eq e (T k) c _).symm
  obtain ⟨Lf, hLf, hLv⟩ := hsquare !₂[-(3 / 5), 0] !₂[0, 2 * (3 / 5)]
    (C.vert _ seg (hcol _ hmR)) fun r =>
    (congrArg C.collar (Prod.ext (congrArg B.band (by simp)) ((hsegval r).trans
        (by simp [← hσ, -mul_eq_mul_left_iff]; ring)))).trans (C.layerMap_eq e (T k) c _).symm
  obtain ⟨Rt, hRt, hRv⟩ := hsquare !₂[3 / 5, 0] !₂[0, 2 * (3 / 5)]
    (C.vert _ seg (hcol _ hpR)) fun r =>
    (congrArg C.collar (Prod.ext (congrArg B.band (by simp)) ((hsegval r).trans
        (by simp [← hσ, -mul_eq_mul_left_iff]; ring)))).trans (C.layerMap_eq e (T k) c _).symm
  have hline : ∀ (y w : E2) (f : ℝ → ℝ × E2) (W : ℝ → ℍ[ℝ]),
      (∀ σ, f σ = (0, y + σ • w)) → IsSegmentTransport A e (fun σ => φ (0, y + σ • w)) W →
        IsSegmentTransport A e (fun σ => φ (f σ)) W := fun y w f W hf hW => by
    simpa only [hf] using hW
  have key := hφ.transport_square hA (hν k) (s k)
    (fun t ht a => C.layer_equation_below hA hν heq k hk ht a)
    (R := 3 / 5) (by norm_num) (by norm_num) 0
    (hline _ _ (fun u => (0, !₂[2 * (3 / 5) * u, -(3 / 5)])) _ (fun u => by
      refine Prod.ext rfl ?_; ext i; fin_cases i <;> simp [mul_comm]) hBt)
    (hline _ _ (fun u => (0, !₂[2 * (3 / 5) * u, 3 / 5])) _ (fun u => by
      refine Prod.ext rfl ?_; ext i; fin_cases i <;> simp [mul_comm]) hUp)
    (hline _ _ (fun u => (0, !₂[-(3 / 5), 2 * (3 / 5) * u])) _ (fun u => by
      refine Prod.ext rfl ?_; ext i; fin_cases i <;> simp [mul_comm]) hLf)
    (hline _ _ (fun u => (0, !₂[3 / 5, 2 * (3 / 5) * u])) _ (fun u => by
      refine Prod.ext rfl ?_; ext i; fin_cases i <;> simp [mul_comm]) hRt)
  rw [hBv, hUv, hLv, hRv] at key
  -- the holonomy at the corner
  set ℓ : unitary ℍ[ℝ] := (β τa (0, -(3 / 5)) (2 * Real.pi, -(3 / 5)))⁻¹ with hℓdef
  have hℓ : (ℓ : ℍ[ℝ]) = layerHolonomy e φ A (0, !₂[-(3 / 5), -(3 / 5)]) := by
    have ha' := contDiff_loopPullback e hφ.contMDiff hA
    set y₀ : E2 := !₂[-(3 / 5), -(3 / 5)] with hy₀
    have hhol : layerHolonomy e φ A (0, y₀) =
        LinearTransport.transport 0 (loopPullback e φ A) (2 * Real.pi, y₀) := by
      rw [← holonomy_eq_transport e hφ.contMDiff hA 0 y₀, layerHolonomy]
      simp
    rw [hhol]
    refine hτ.coe_inv_eq hA hj hflat
      (((Path.segment ((0 : ℝ), (-(3 / 5) : ℝ)) (2 * Real.pi, -(3 / 5))).map band.continuous).map
        (C.levelMap h ha).continuous) (c := fun r => φ (r, y₀))
      ((hφ.contMDiff.comp (contMDiff_id.prodMk_space contMDiff_const)).of_le (by simp))
      (fun r => ?_) (u := fun r => LinearTransport.transport 0 (loopPullback e φ A) (r, y₀))
      (fun r => (LinearTransport.hasDerivAt_transport 0 ha' r y₀).congr_deriv
        (by rw [alongCurve_eq_loopPullback e hφ.contMDiff]))
      (LinearTransport.transport_zero 0 ha' (re_loopPullback e hA) _)
      fun r => LinearTransport.norm_transport 0 ha' (re_loopPullback e hA) _
    exact (congrArg C.collar (Prod.ext (congrArg B.band ((hsp _ _ r).trans
        (Prod.ext (by simp [mul_comm]) (by simp [hy₀]; ring))))
        (by show (h : ℝ) = _; rw [hh]; simp [hy₀, ← hσ]; ring))).trans
          (C.layerMap_eq e (T k) c _).symm
  set VL := V _ hmR
  set VR := V _ hpR
  set A2 := β τa (0, -(3 / 5)) (0, 3 / 5)
  set A2' := β τb (0, -(3 / 5)) (0, 3 / 5)
  set E : unitary ℍ[ℝ] := (VR⁻¹ * A2⁻¹)⁻¹ * (A2'⁻¹ * VL⁻¹) with hEdef
  have hE : unitaryMatrix E = twistPower (-s k) (unitaryMatrix ℓ) := by
    refine unitaryMatrix_eq_twistPower ?_
    rw [hℓ, hEdef]
    have key' : ((A2'⁻¹ * VL⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) = ((VR⁻¹ * A2⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) *
        NormedSpace.exp (-s k • imPart (layerHolonomy e φ A (0, !₂[-(3 / 5), -(3 / 5)]))) := key
    rw [Submonoid.coe_mul, key', ← mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel,
      OneMemClass.coe_one, one_mul]
  -- the pair of the two holonomies
  set w : unitary ℍ[ℝ] := (τ.comap (C.lineMap T H)).toFun q
  set Φa : FundamentalGroup C.surface C.base →* Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    unitaryMatrix.comp (τa.holonomyHom C.base)
  set Φb : FundamentalGroup C.surface C.base →* Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    (MulAut.conj (unitaryMatrix w)).toMonoidHom.comp (unitaryMatrix.comp (τb.holonomyHom C.base))
  have hxa : C.levelTuple τa = Φa ∘ C.generators := rfl
  have hxb : conjugate (unitaryMatrix w) (C.levelTuple τb) = Φb ∘ C.generators := rfl
  rw [hxb, hxa, twistFlow]
  refine (TwistCurve.eq_twistMove_of_fixed (T k) ?_ fun z hz => ?_).symm
  · have hX : ∀ ρ : PathTransport C.surface (unitary ℍ[ℝ]),
        ρ.holonomyHom C.base (C.generators (T k).crossingIndex) =
          (ρ.toFun B.start * (β ρ (0, -1) (0, -(3 / 5)) * β ρ (0, -(3 / 5)) (0, 3 / 5) *
            β ρ (0, 3 / 5) (0, 1)) * ρ.toFun B.finish)⁻¹ := fun ρ => by
      rw [← B.crossing_eq, PathTransport.holonomyHom_mk, PathTransport.map_trans,
        PathTransport.map_trans, hacross]
    set P := τa.toFun B.start * β τa (0, -1) (0, -(3 / 5))
    have hcv : curveValue (T k) (Φa ∘ C.generators) =
        unitaryMatrix P * unitaryMatrix ℓ * (unitaryMatrix P)⁻¹ := by
      rw [← map_curveValue, ← B.lower_eq]
      show unitaryMatrix (τa.holonomyHom C.base _) = _
      rw [PathTransport.holonomyHom_mk, PathTransport.map_trans, PathTransport.map_trans,
        show τa.toFun B.start.symm = (τa.toFun B.start)⁻¹ from
          eq_inv_of_mul_eq_one_left (by
            rw [← PathTransport.map_trans, τa.map_homotopic (γ' := Path.refl _)
              ⟨(Path.Homotopy.reflSymmTrans B.start).symm⟩, PathTransport.map_refl]),
        hlower, hℓdef, ← map_mul, ← map_inv, ← map_mul]
      congr 1
      simp only [P]
      group
    have hneg : twistPower (s k) (unitaryMatrix ℓ) = (unitaryMatrix E)⁻¹ := by
      rw [hE]
      exact eq_inv_of_mul_eq_one_left (by rw [← twistPower_add, add_neg_cancel, twistPower_zero])
    show unitaryMatrix w * unitaryMatrix (τb.holonomyHom C.base _) * (unitaryMatrix w)⁻¹ =
      unitaryMatrix (τa.holonomyHom C.base _) * _
    rw [hcv, twistPower_conj, hneg, hX, hX]
    simp only [← map_inv, ← map_mul]
    congr 1
    rw [eq_inv_mul_of_mul_eq eS.symm, eq_inv_mul_of_mul_eq e1.symm, eq_inv_mul_of_mul_eq e3.symm,
      eq_inv_mul_of_mul_eq eF.symm, hEdef]
    simp only [P, A2, A2']
    group
  · rw [show (fun p => ((Φa ∘ C.generators) p, (Φb ∘ C.generators) p)) =
        (Φa.prod Φb) ∘ C.generators from rfl, TwistCurve.map_fixedElements] at hz
    obtain ⟨z', hz', rfl⟩ := hz
    obtain ⟨p, rfl, hp⟩ := B.fixed_notMem z' hz'
    have e := hcarry p hp
    rw [hw] at e
    show unitaryMatrix (τa.holonomyHom C.base _) =
      unitaryMatrix w * unitaryMatrix (τb.holonomyHom C.base _) * (unitaryMatrix w)⁻¹
    simp only [PathTransport.holonomyHom_mk, ← map_inv, ← map_mul]
    rw [eq_inv_mul_of_mul_eq e.symm]
    congr 1
    group

/-- The transport on the free part. -/
private theorem exists_freeTransport :
    ∃ τ : PathTransport ↥(C.freePart T H) (unitary ℍ[ℝ]),
      IsFlatTransport e A (fun z : ↥(C.freePart T H) => C.collar z) τ :=
  exists_isFlatTransport_of_flat hA
    (C.isLocalDiffeomorph.contMDiff.continuous.comp continuous_subtype_val)
    fun z => C.eventually_flat hA hν heq z.2

/-- The transport of a level is that of the free part. -/
private theorem eq_comap_level {τ : PathTransport ↥(C.freePart T H) (unitary ℍ[ℝ])}
    (hτ : IsFlatTransport e A (fun z : ↥(C.freePart T H) => C.collar z) τ) {h : ℝ}
    (hh : ∀ p, (p, h) ∈ C.freePart T H) {τ' : PathTransport C.surface (unitary ℍ[ℝ])}
    (hτ' : IsFlatTransport e A (fun p => C.collar (p, h)) τ') :
    τ' = τ.comap (C.levelMap h hh) :=
  hτ'.unique hA (C.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop))
    (fun p => C.eventually_flat hA hν heq (hh p)) (hτ.comap (C.levelMap h hh))

/-- The transport of the line is that of the free part. -/
private theorem eq_comap_line {τ : PathTransport ↥(C.freePart T H) (unitary ℍ[ℝ])}
    (hτ : IsFlatTransport e A (fun z : ↥(C.freePart T H) => C.collar z) τ)
    {ρ : PathTransport (Iio H) (unitary ℍ[ℝ])}
    (hρ : IsFlatTransport e A (fun r : Iio H => C.collar (C.base, r)) ρ) :
    ρ = τ.comap (C.lineMap T H) :=
  hρ.unique hA (C.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop))
    (fun r => C.eventually_flat hA hν heq (C.line_mem (T := T) r)) (hτ.comap (C.lineMap T H))

variable {ρ : PathTransport (Iio H) (unitary ℍ[ℝ])}
  (hρ : IsFlatTransport e A (fun r : Iio H => C.collar (C.base, r)) ρ)
include hρ

/-- **No layer between**: the tuples of two levels are conjugate by the transport along the line
over the base point. -/
theorem levelTuple_eq_conjugate {h h' : Iio H} (q : Path h h')
    (hgap : ∀ x ∈ uIcc (h : ℝ) h', ∀ k : Fin N,
      x ∉ Icc (layerHeight k - 1 / 2) (layerHeight k + 1 / 2))
    {τ τ' : PathTransport C.surface (unitary ℍ[ℝ])}
    (hτ : IsFlatTransport e A (fun p => C.collar (p, h)) τ)
    (hτ' : IsFlatTransport e A (fun p => C.collar (p, h')) τ') :
    C.levelTuple τ = conjugate (unitaryMatrix (ρ.toFun q)) (C.levelTuple τ') := by
  obtain ⟨τX, hτX⟩ := C.exists_freeTransport hA hν heq
  have ha := C.level_mem (T := T) h.2 (hgap _ left_mem_uIcc)
  have hb := C.level_mem (T := T) h'.2 (hgap _ right_mem_uIcc)
  rw [C.eq_comap_level hA hν heq hτX ha hτ, C.eq_comap_level hA hν heq hτX hb hτ',
    C.eq_comap_line hA hν heq hτX hρ]
  exact C.conjugate_gap τX ha hb hgap q

omit hA hν heq hρ in
/-- Conjugations compose. -/
private theorem conjugate_conjugate (a b : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (x : SUTwoTuple (Fin g × Fin 2)) : conjugate a (conjugate b x) = conjugate (a * b) x := by
  funext j
  simp only [conjugate]
  group

omit hA hν heq hρ in
/-- Twist flows commute with conjugation. -/
private theorem twistFlow_conjugate (T : TwistCurve g) (t : ℝ)
    (a : Matrix.specialUnitaryGroup (Fin 2) ℂ) (x : SUTwoTuple (Fin g × Fin 2)) :
    twistFlow T t (conjugate a x) = conjugate a (twistFlow T t x) :=
  twistFlow_conj T t a x

/-- **Across a layer** the tuple is moved by the twist flow of its curve for its signed time. -/
theorem twistFlow_levelTuple (k : Fin N) (hk : layerHeight k + 1 ≤ H) {h h' : Iio H}
    (q : Path h h') (hlt : (h : ℝ) < layerHeight k - 1 / 2) (hgt : layerHeight k + 1 / 2 < (h' : ℝ))
    (hlow : ∀ l : Fin N, l < k → layerHeight l + 1 / 2 < (h : ℝ))
    (hhigh : ∀ l : Fin N, k < l → (h' : ℝ) < layerHeight l - 1 / 2)
    {τ τ' : PathTransport C.surface (unitary ℍ[ℝ])}
    (hτ : IsFlatTransport e A (fun p => C.collar (p, h)) τ)
    (hτ' : IsFlatTransport e A (fun p => C.collar (p, h')) τ') :
    twistFlow (T k) (C.bandSign e (T k) * s k) (C.levelTuple τ) =
      conjugate (unitaryMatrix (ρ.toFun q)) (C.levelTuple τ') := by
  obtain ⟨τX, hτX⟩ := C.exists_freeTransport hA hν heq
  set lo : Iio H := ⟨layerHeight k - 3 / 5, mem_Iio.2 (by linarith)⟩
  set hi : Iio H := ⟨layerHeight k + 3 / 5, mem_Iio.2 (by linarith)⟩
  have hsep : ∀ l : Fin N, (l < k → layerHeight l + 2 ≤ layerHeight k) ∧
      (k < l → layerHeight k + 2 ≤ layerHeight l) := fun l => by
    constructor <;> intro hl
    · have : (l : ℕ) + (1 : ℝ) ≤ (k : ℕ) := by exact_mod_cast hl
      simp only [layerHeight]; linarith
    · have : (k : ℕ) + (1 : ℝ) ≤ (l : ℕ) := by exact_mod_cast hl
      simp only [layerHeight]; linarith
  have hgap1 : ∀ x ∈ uIcc (h : ℝ) lo, ∀ l : Fin N,
      x ∉ Icc (layerHeight l - 1 / 2) (layerHeight l + 1 / 2) := by
    rintro x ⟨h1, h2⟩ l ⟨h3, h4⟩
    have h1' := min_le_iff.1 h1
    have h2' := le_max_iff.1 h2
    simp only [lo] at h1' h2'
    rcases lt_trichotomy l k with hl | rfl | hl
    · have := (hsep l).1 hl
      rcases h1' with h1' | h1' <;> linarith [hlow l hl]
    · rcases h2' with h2' | h2' <;> linarith
    · have := (hsep l).2 hl
      rcases h2' with h2' | h2' <;> linarith
  have hgap3 : ∀ x ∈ uIcc (hi : ℝ) h', ∀ l : Fin N,
      x ∉ Icc (layerHeight l - 1 / 2) (layerHeight l + 1 / 2) := by
    rintro x ⟨h1, h2⟩ l ⟨h3, h4⟩
    have h1' := min_le_iff.1 h1
    have h2' := le_max_iff.1 h2
    simp only [hi] at h1' h2'
    rcases lt_trichotomy l k with hl | rfl | hl
    · have := (hsep l).1 hl
      rcases h1' with h1' | h1' <;> linarith
    · rcases h1' with h1' | h1' <;> linarith
    · have := (hsep l).2 hl
      rcases h2' with h2' | h2' <;> linarith [hhigh l hl]
  have ha := C.level_mem (T := T) h.2 (hgap1 _ left_mem_uIcc)
  have hla := C.level_mem (T := T) lo.2 (hgap1 _ right_mem_uIcc)
  have hha := C.level_mem (T := T) hi.2 (hgap3 _ left_mem_uIcc)
  have hb := C.level_mem (T := T) h'.2 (hgap3 _ right_mem_uIcc)
  rw [C.eq_comap_level hA hν heq hτX ha hτ, C.eq_comap_level hA hν heq hτX hb hτ',
    C.eq_comap_line hA hν heq hτX hρ]
  have : ContractibleSpace (Iio H) := (convex_Iio H).contractibleSpace ⟨h, h.2⟩
  let q₁ : Path h lo := PathConnectedSpace.somePath _ _
  let q₂ : Path lo hi := PathConnectedSpace.somePath _ _
  let q₃ : Path hi h' := PathConnectedSpace.somePath _ _
  have hmid : twistFlow (T k) (C.bandSign e (T k) * s k)
      (C.levelTuple (τX.comap (C.levelMap lo hla))) =
      conjugate (unitaryMatrix ((τX.comap (C.lineMap T H)).toFun q₂))
        (C.levelTuple (τX.comap (C.levelMap hi hha))) := by
    by_cases hs : C.bandSign e (T k) = 1
    · rw [hs, one_mul]
      exact C.twist_square hA hν heq k hk hτX (by simp [lo, hs]) (by simp [hi, hs]) hla hha q₂
    · have hs' : C.bandSign e (T k) = -1 := by
        revert hs; unfold bandSign; split_ifs <;> simp
      have hback := C.twist_square hA hν heq k hk hτX (h := hi) (h' := lo)
        (by simp [hi, hs']) (by simp [lo, hs']; ring) hha hla q₂.symm
      have hinv : (τX.comap (C.lineMap T H)).toFun q₂ *
          (τX.comap (C.lineMap T H)).toFun q₂.symm = 1 := by
        rw [← PathTransport.map_trans, PathTransport.map_homotopic _ (γ' := Path.refl _)
          (SimplyConnectedSpace.paths_homotopic _ _), PathTransport.map_refl]
      have hlo := congrArg
        (conjugate (unitaryMatrix ((τX.comap (C.lineMap T H)).toFun q₂))) hback
      rw [conjugate_conjugate, ← map_mul, hinv, map_one, ← twistFlow_conjugate,
        show conjugate (1 : Matrix.specialUnitaryGroup (Fin 2) ℂ)
          (C.levelTuple (τX.comap (C.levelMap lo hla))) = C.levelTuple (τX.comap
            (C.levelMap lo hla)) by funext j; simp [conjugate]] at hlo
      rw [hs', neg_one_mul, ← hlo, ← twistFlow_add, neg_add_cancel, twistFlow_zero]
  rw [(τX.comap (C.lineMap T H)).map_homotopic
      (SimplyConnectedSpace.paths_homotopic q ((q₁.trans q₂).trans q₃)),
    PathTransport.map_trans, PathTransport.map_trans, C.conjugate_gap τX ha hla hgap1 q₁,
    twistFlow_conjugate, hmid, C.conjugate_gap τX hha hb hgap3 q₃, conjugate_conjugate,
    conjugate_conjugate, map_mul, map_mul, mul_assoc]

/-- **Across all layers**: the tuple above them is the word applied to the tuple below them. -/
theorem layerWord_levelTuple (hH : 2 * (N : ℝ) ≤ H) {h h' : Iio H} (q : Path h h')
    (hlow : (h : ℝ) < 1 / 2) (hhigh : 2 * (N : ℝ) - 1 / 2 < (h' : ℝ))
    {τ τ' : PathTransport C.surface (unitary ℍ[ℝ])}
    (hτ : IsFlatTransport e A (fun p => C.collar (p, h)) τ)
    (hτ' : IsFlatTransport e A (fun p => C.collar (p, h')) τ') :
    layerWord T (fun k => C.bandSign e (T k) * s k) (C.levelTuple τ) =
      conjugate (unitaryMatrix (ρ.toFun q)) (C.levelTuple τ') := by
  have hN : ∀ k : Fin N, ((k : ℕ) : ℝ) + 1 ≤ N := fun k => by exact_mod_cast k.2
  suffices key : ∀ n ≤ N, ∀ (r : Iio H) (q : Path h r), 2 * (n : ℝ) - 1 / 2 < (r : ℝ) →
      (∀ k : Fin N, n ≤ k → (r : ℝ) < layerHeight k - 1 / 2) →
      ∀ τr, IsFlatTransport e A (fun p => C.collar (p, r)) τr →
        ((List.ofFn fun k => (T k, C.bandSign e (T k) * s k)).take n).foldl
            (fun y p => twistFlow p.1 p.2 y) (C.levelTuple τ) =
          conjugate (unitaryMatrix (ρ.toFun q)) (C.levelTuple τr) by
    have := key N le_rfl h' q hhigh (fun k hk => absurd k.2 (not_lt.2 hk)) τ' hτ'
    rwa [List.take_of_length_le (by simp)] at this
  intro n hn
  induction n with
  | zero =>
    intro r q _ hr τr hτr
    refine C.levelTuple_eq_conjugate hA hν heq hρ q (fun x hx k hk => ?_) hτ hτr
    have h1 : (h : ℝ) < layerHeight k - 1 / 2 := by
      have : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
      simp only [layerHeight]
      linarith
    rcases le_max_iff.1 hx.2 with hx | hx <;> linarith [hk.1, hr k (Nat.zero_le _)]
  | succ n ih =>
    intro r q hr hr' τr hτr
    set k : Fin N := ⟨n, hn⟩
    set m : Iio H := ⟨2 * n, mem_Iio.2 (by
      have := hN k
      simp only [k] at this
      linarith)⟩
    have hcmp : ∀ l : Fin N, n ≤ l → 2 * (n : ℝ) + 1 / 2 ≤ layerHeight l - 1 / 2 := fun l hl => by
      have : (n : ℝ) ≤ (l : ℕ) := by exact_mod_cast hl
      simp only [layerHeight]
      linarith
    have hm : ∀ l : Fin N, (m : ℝ) ∉ Icc (layerHeight l - 1 / 2) (layerHeight l + 1 / 2) := by
      rintro l ⟨h3, h4⟩
      simp only [m] at h3 h4
      rcases le_or_gt n l with hl | hl
      · linarith [hcmp l hl]
      · have : ((l : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hl
        simp only [layerHeight] at h4
        linarith
    obtain ⟨τm, hτm⟩ := exists_isFlatTransport (e := e) (X := C.surface) hA
      (C.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop : Continuous fun p =>
        (p, (m : ℝ))))
      fun p => C.eventually_flat hA hν heq (C.level_mem m.2 hm p)
    have : ContractibleSpace (Iio H) := (convex_Iio H).contractibleSpace ⟨h, h.2⟩
    let q₁ : Path h m := PathConnectedSpace.somePath _ _
    let q₂ : Path m r := PathConnectedSpace.somePath _ _
    have hstep := C.twistFlow_levelTuple hA hν heq hρ k
      (by have := hN k; simp only [layerHeight]; linarith) q₂
      (by simp only [layerHeight, m, k]; linarith)
      (by simp only [layerHeight, k]; push_cast at hr; linarith)
      (fun l hl => by
        have : ((l : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hl
        simp only [layerHeight, m]
        linarith)
      (fun l hl => hr' l hl) hτm hτr
    rw [ρ.map_homotopic (SimplyConnectedSpace.paths_homotopic q (q₁.trans q₂)),
      PathTransport.map_trans, map_mul, ← conjugate_conjugate, ← hstep, List.take_add_one,
      List.foldl_append,
      ih (Nat.le_of_succ_le hn) m q₁ (by simp only [m]; linarith)
        (fun l hl => by simp only [m]; linarith [hcmp l hl]) τm hτm,
      List.getElem?_ofFn, dif_pos (show n < N from hn)]
    exact twistFlow_conjugate _ _ _ _

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] hA hν heq in
/-- Where the connection vanishes about the line the transports along it are trivial. -/
theorem toFun_line_eq_one
    (hzero : ∀ r : Iio H, ∀ᶠ y in 𝓝 (C.collar (C.base, (r : ℝ))), ∀ a, A a y = 0)
    {h h' : Iio H} (q : Path h h') : ρ.toFun q = 1 :=
  toFun_eq_one_of_zero hρ q fun t => hzero (q t)

omit hρ in
/-- **Across all layers when the connection vanishes about the line**: the tuple above them is the
word applied to the tuple below them. -/
theorem layerWord_levelTuple_eq
    (hzero : ∀ r : Iio H, ∀ᶠ y in 𝓝 (C.collar (C.base, (r : ℝ))), ∀ a, A a y = 0)
    (hH : 2 * (N : ℝ) ≤ H) {h h' : ℝ} (hlow : h < 1 / 2) (hhigh : 2 * (N : ℝ) - 1 / 2 < h')
    (hh : h < H) (hh' : h' < H) {τ τ' : PathTransport C.surface (unitary ℍ[ℝ])}
    (hτ : IsFlatTransport e A (fun p => C.collar (p, h)) τ)
    (hτ' : IsFlatTransport e A (fun p => C.collar (p, h')) τ') :
    layerWord T (fun k => C.bandSign e (T k) * s k) (C.levelTuple τ) = C.levelTuple τ' := by
  obtain ⟨τX, hτX⟩ := C.exists_freeTransport hA hν heq
  have hρ := hτX.comap (C.lineMap T H)
  have : ContractibleSpace (Iio H) := (convex_Iio H).contractibleSpace ⟨h', hh'⟩
  let q : Path (⟨h, hh⟩ : Iio H) ⟨h', hh'⟩ := PathConnectedSpace.somePath _ _
  rw [C.layerWord_levelTuple hA hν heq hρ hH q hlow hhigh hτ hτ',
    C.toFun_line_eq_one hρ hzero q, map_one]
  funext j
  simp [conjugate]

omit hA hν heq hρ in
/-- **The twists of a critical connection of the word**: up to conjugation its tuple above the
layers is the word applied to the tuple below them. -/
theorem IsLayerCritical.exists_conjugate_layerWord (hA : C.IsLayerCritical e T s A) {h h' : ℝ}
    (hlow : h < 1 / 2) (hhigh : 2 * (N : ℝ) - 1 / 2 < h')
    {τ τ' : PathTransport C.surface (unitary ℍ[ℝ])}
    (hτ : IsFlatTransport e A (fun p => C.collar (p, h)) τ)
    (hτ' : IsFlatTransport e A (fun p => C.collar (p, h')) τ') :
    ∃ k, layerWord T (fun i => C.bandSign e (T i) * s i) (C.levelTuple τ) =
      conjugate k (C.levelTuple τ') := by
  obtain ⟨hAc, ν, hν, he⟩ := hA
  set H : ℝ := max (2 * (N : ℝ)) (max h h') + 1
  have h1 : h < H := by linarith [le_max_right (2 * (N : ℝ)) (max h h'), le_max_left h h']
  have h2 : h' < H := by linarith [le_max_right (2 * (N : ℝ)) (max h h'), le_max_right h h']
  have heq : ∀ x ∈ C.U ∪ C.heights (Iio H), ∀ a,
      starCurvature e A a x + ∑ k, s k • ν k a x = 0 := fun x _ a => he a x
  obtain ⟨ρ, hρ⟩ := exists_isFlatTransport_of_flat (e := e) hAc
    (C.isLocalDiffeomorph.contMDiff.continuous.comp
      (by fun_prop : Continuous fun r : Iio H => (C.base, (r : ℝ))))
    fun r => C.eventually_flat hAc hν heq (C.line_mem (T := T) r)
  have : ContractibleSpace (Iio H) := (convex_Iio H).contractibleSpace ⟨h, h1⟩
  exact ⟨_, C.layerWord_levelTuple hAc hν heq hρ
    (by linarith [le_max_left (2 * (N : ℝ)) (max h h')]) (h := ⟨h, h1⟩) (h' := ⟨h', h2⟩)
    (PathConnectedSpace.somePath _ _) hlow hhigh hτ hτ'⟩

omit hA hν heq hρ in
omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- **The levels of a flat slab** have one tuple when the connection vanishes about the line. -/
theorem levelTuple_eq_of_flat_slab {l r : ℝ} (hA : IsConnection A)
    (hflat : ∀ z ∈ C.heights (Ioo l r), ∀ a, starCurvature e A a z = 0)
    (hzero : ∀ x ∈ Ioo l r, ∀ᶠ y in 𝓝 (C.collar (C.base, x)), ∀ a, A a y = 0) {h h' : ℝ}
    (hh : h ∈ Ioo l r) (hh' : h' ∈ Ioo l r) {τ τ' : PathTransport C.surface (unitary ℍ[ℝ])}
    (hτ : IsFlatTransport e A (fun p => C.collar (p, h)) τ)
    (hτ' : IsFlatTransport e A (fun p => C.collar (p, h')) τ') :
    C.levelTuple τ = C.levelTuple τ' := by
  have hc : Continuous fun z : C.surface × Ioo l r => C.collar (z.1, (z.2 : ℝ)) :=
    C.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop)
  have hev : ∀ (x : C.surface) (y : ℝ), y ∈ Ioo l r →
      ∀ᶠ z in 𝓝 (C.collar (x, y)), ∀ a, starCurvature e A a z = 0 := fun x y hy =>
    mem_of_superset ((C.isOpen_heights isOpen_Ioo).mem_nhds (C.collar_mem_heights.2 hy)) hflat
  obtain ⟨τX, hτX⟩ := exists_isFlatTransport_of_flat (e := e) hA hc fun z => hev z.1 z.2 z.2.2
  let ι : Ioo l r → C(C.surface, C.surface × Ioo l r) := fun y =>
    ⟨fun x => (x, y), by fun_prop⟩
  have hlev : ∀ (y : Ioo l r) (ρ : PathTransport C.surface (unitary ℍ[ℝ])),
      IsFlatTransport e A (fun p => C.collar (p, (y : ℝ))) ρ → ρ = τX.comap (ι y) :=
    fun y ρ hρ => hρ.unique hA (C.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop))
      (fun x => hev x y y.2) (hτX.comap (ι y))
  rw [hlev ⟨h, hh⟩ τ hτ, hlev ⟨h', hh'⟩ τ' hτ']
  have : PathConnectedSpace (Ioo l r) :=
    isPathConnected_iff_pathConnectedSpace.1 ((convex_Ioo l r).isPathConnected ⟨h, hh⟩)
  let q : Path (⟨h, hh⟩ : Ioo l r) ⟨h', hh'⟩ := PathConnectedSpace.somePath _ _
  funext j
  obtain ⟨p, hp⟩ := Quotient.exists_rep (C.generators j)
  have hp' : C.generators j = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) := hp.symm
  have hsq := toFun_square τX (p.map (ι ⟨h, hh⟩).continuous) (p.map (ι ⟨h', hh'⟩).continuous)
    ((Path.refl C.base).prod q) ((Path.refl C.base).prod q)
    ⟨fun z => (p z.1, q z.2), by fun_prop⟩ (fun _ => Prod.ext rfl q.source)
    (fun _ => Prod.ext rfl q.target) (fun _ => Prod.ext p.source rfl) fun _ => Prod.ext p.target rfl
  rw [toFun_eq_one_of_zero hτX ((Path.refl C.base).prod q) fun t => hzero _ (q t).2, one_mul,
    mul_one] at hsq
  simp only [levelTuple, hp', PathTransport.holonomyHom_mk]
  exact congrArg (fun u => unitaryMatrix u⁻¹) hsq

end CollarLayers

end FarTopology.InstantonClosed.Casson

end
