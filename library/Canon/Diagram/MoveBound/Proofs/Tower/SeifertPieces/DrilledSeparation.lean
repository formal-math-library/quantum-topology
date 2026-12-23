/-
Tori that separate the two tori of a drilled level.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.DrilledFibre
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.KillingClass
import Canon.Lemmas.LowDimensionalTopology.Tower.ManifoldFrontier
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Lemmas.Topology.CircleClass
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.TietzeExtension

/-!
# The strip of a drilled level

The strip from the torus of a level to the drilled tube over the middle fibre gives a map of the
drilled level to the circle: the second coordinate runs once round the circle across the strip.
It winds once along the second coordinate circle of the torus and not along the fibre.

Take a second map of the level that winds along the fibre.  If a closed set of the interior
separates the two tori and a product of powers of the two maps lifts on it, the product may be
made trivial on the set, kept on the side of the torus and trivial on the side of the tube, and
extended trivially over the tube.  The fibre winds equally on both tori, so the second exponent
is zero; the windings of a level with one torus being dependent, so is the first.

## Main results

* `LowDimensionalTopology.Tower.IsCollarDrilled.exists_stripMap`: the map.
* `LowDimensionalTopology.Tower.IsCollarDrilled.eq_zero_of_lift_of_separates`: no product of powers of it
  and of a map that winds along the fibre has a lift on a separating set.
* `LowDimensionalTopology.Tower.IsCollarDrilled.exists_toAdd_mul_ne_of_separates`: the two windings are
  independent on a separating torus.
* `LowDimensionalTopology.Tower.toAdd_circleHom_mul_eq`: they are dependent on a piece with one torus.
-/

open Set Topology Complex Diagram
open scoped unitInterval Real
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Two homomorphisms to the integers of a group that one element normally generates are
dependent. -/
theorem toAdd_mul_eq_of_normalClosure {G : Type*} [Group G] {x : G}
    (htop : Subgroup.normalClosure ({x} : Set G) = ⊤) (ψ φ : G →* Multiplicative ℤ) (a b : G) :
    (ψ a).toAdd * (φ b).toAdd = (ψ b).toAdd * (φ a).toAdd := by
  have key : ∀ y, ∃ k : ℤ, ψ x ^ k = ψ y ∧ φ x ^ k = φ y := fun y => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1
      (show ψ.prod φ y ∈ Subgroup.zpowers (ψ.prod φ x) from (htop ▸
        Subgroup.normalClosure_le_normal (N := (Subgroup.zpowers (ψ.prod φ x)).comap (ψ.prod φ))
          (singleton_subset_iff.2 (Subgroup.mem_zpowers (ψ.prod φ x)))) (Subgroup.mem_top y))
    exact ⟨k, congrArg Prod.fst hk, congrArg Prod.snd hk⟩
  obtain ⟨k, hk, hk'⟩ := key a
  obtain ⟨m, hm, hm'⟩ := key b
  rw [← hk, ← hk', ← hm, ← hm']
  simp only [toAdd_zpow, smul_eq_mul]
  ring

/-- The windings of two maps of a connected manifold in space bounded by one torus are
dependent. -/
theorem toAdd_circleHom_mul_eq {P : Set (EuclideanSpace ℝ (Fin 3))} (hc : IsCompact P)
    (hconn : IsConnected P) (hman : TopManifold.IsTopologicalManifold 3 P)
    (htorus : Nonempty (frontier P ≃ₜ Circle × Circle)) (f g : C(P, Circle)) (x : P)
    (a b : FundamentalGroup P x) :
    (circleHom f x a).toAdd * (circleHom g x b).toAdd =
      (circleHom f x b).toAdd * (circleHom g x a).toAdd := by
  obtain ⟨e⟩ := htorus
  let ρ : C(Circle × Circle, P) :=
    ⟨fun z => ⟨e.symm z, hc.isClosed.frontier_subset (e.symm z).2⟩, by fun_prop⟩
  have hρ : IsEmbedding ρ := (IsEmbedding.subtypeVal.comp e.symm.isEmbedding).codRestrict
    P fun z => hc.isClosed.frontier_subset (e.symm z).2
  have hr : range ρ = TopManifold.boundary 3 P := by
    rw [boundary_eq_preimage_frontier hman]
    ext y
    exact ⟨fun ⟨z, hz⟩ => hz ▸ (e.symm z).2, fun hy =>
      ⟨e ⟨y, hy⟩, Subtype.ext (congrArg Subtype.val (e.symm_apply_apply ⟨y, hy⟩) :)⟩⟩
  obtain ⟨δ, hδ, -⟩ := exists_killing_class hc hconn hman ρ hρ hr
  have : ConnectedSpace P := isConnected_iff_connectedSpace.1 hconn
  have := hman.pathConnectedSpace
  let m := fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (ρ (1, 1)) x)
  obtain ⟨a, rfl⟩ := m.surjective a
  obtain ⟨b, rfl⟩ := m.surjective b
  simp only [m, circleHom_mulEquivOfPath]
  exact toAdd_mul_eq_of_normalClosure hδ _ _ a b

/-- A map of a level with one torus that does not wind along the fibre, along which another map
winds, does not wind at all. -/
theorem IsSeifertLevel.circleHom_eq_one {t : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    {h : ∀ x : X, FundamentalGroup X x} (hX : IsSeifertLevel t X h)
    (hconn : IsConnected (frontier X)) {Φ G : C(X, Circle)} {x : X}
    (hΦ : circleHom Φ x (h x) ≠ 1) (hG : circleHom G x (h x) = 1) (a : FundamentalGroup X x) :
    circleHom G x a = 1 := by
  obtain ⟨z, hz⟩ := hconn.nonempty
  have htorus : Nonempty (frontier X ≃ₜ Circle × Circle) := by
    have h := hX.tori z hz
    rwa [hconn.isPreconnected.connectedComponentIn hz] at h
  have := toAdd_circleHom_mul_eq hX.polyhedron.isCompact hX.isConnected hX.isManifold htorus
    G Φ x a (h x)
  rw [hG, toAdd_one, zero_mul, mul_eq_zero] at this
  exact this.elim (fun h => Multiplicative.toAdd.injective h) fun h =>
    absurd (Multiplicative.toAdd.injective h) hΦ

/-- The second coordinate run from zero to one across the middle quarter of its period. -/
def stripRamp (z : ℂ) : ℝ := max 0 (min 1 (4 * (Int.fract z.im - 1 / 2) + 1 / 2))

theorem stripRamp_of_le {z : ℂ} (h : Int.fract z.im ≤ 3 / 8) : stripRamp z = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem stripRamp_of_ge {z : ℂ} (h : 5 / 8 ≤ Int.fract z.im) : stripRamp z = 1 := by
  rw [stripRamp, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The angle of the ramp is continuous. -/
theorem continuous_exp_stripRamp : Continuous fun z => Circle.exp (2 * π * stripRamp z) := by
  have h : ContinuousOn
      (fun r : ℝ => Circle.exp (2 * π * max 0 (min 1 (4 * (r - 1 / 2) + 1 / 2))))
      (Icc 0 1) := by
    fun_prop
  refine (ContinuousOn.comp_fract'' h ?_).comp Complex.continuous_im
  norm_num

variable {X : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x}
  {c : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
  {ci : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) × ℝ}
  {N : ℕ} {χ : ℂ → EuclideanSpace ℝ (Fin 3)} {d : EuclideanSpace ℝ (Fin 3) → ℂ} {τ : SolidTori 1}

namespace IsCollarDrilled

variable (hd : IsCollarDrilled X h c ci N χ d τ)
include hd

/-- The chart lies in the piece, off the drilled tube. -/
theorem chart_mem (hX : IsClosed X) (z : ℂ) : χ z ∈ X \ τ.openSet :=
  ⟨hX.frontier_subset (hd.chart.range_eq ▸ mem_range_self z), fun h =>
    (disjoint_left.1 (disjoint_frontier_closure_openSet hd.closure_subset))
      (hd.chart.range_eq ▸ mem_range_self z) (subset_closure h)⟩

/-- Open sets of the open collar have open images. -/
theorem isOpen_image_collar {U : Set (ℂ × ℝ)} (hU : IsOpen U) (hU' : U ⊆ univ ×ˢ Ioo 0 1) :
    IsOpen ((fun p : ℂ × ℝ => c (χ p.1, p.2)) '' U) := by
  set q : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => c (χ p.1, p.2)
  have hp : ∀ (z : ℂ) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → (χ z, s) ∈ frontier X ×ˢ Icc (0 : ℝ) 1 :=
    fun z s hs => ⟨hd.chart.range_eq ▸ mem_range_self z, hs⟩
  have hqc : ContinuousOn q (univ ×ˢ Icc 0 1) :=
    hd.continuousOn.comp ((hd.chart.continuous.comp continuous_fst).prodMk
      continuous_snd).continuousOn fun p hp' => hp p.1 p.2 hp'.2
  have hcov : U ⊆ ⋃ p : ℂ × ℝ, Metric.ball p (1 / 2) := fun x _ =>
    mem_iUnion.2 ⟨x, Metric.mem_ball_self (by norm_num)⟩
  rw [← inter_eq_left.2 hcov, inter_iUnion, image_iUnion]
  refine isOpen_iUnion fun p => Brouwer.isOpen_image_of_injOn_of_finrank_eq
    (by simp [Module.finrank_prod, Complex.finrank_real_complex])
    (hU.inter Metric.isOpen_ball)
    (hqc.mono fun x hx => ⟨mem_univ _, Ioo_subset_Icc_self (hU' hx.1).2⟩) fun x hx y hy hxy => ?_
  have he := (hd.invOn.1 (hp x.1 _ (Ioo_subset_Icc_self (hU' hx.1).2))).symm.trans
    ((congrArg ci hxy).trans (hd.invOn.1 (hp y.1 _ (Ioo_subset_Icc_self (hU' hy.1).2))))
  simp only [Prod.mk.injEq] at he
  obtain ⟨a, b, hab⟩ := (hd.chart.eq_iff _ _).1 he.1
  have h1 : dist x.1 y.1 < 1 := by
    have := (max_lt_iff.1 ((Prod.dist_eq (x := x) (y := p)) ▸ Metric.mem_ball.1 hx.2)).1
    have := (max_lt_iff.1 ((Prod.dist_eq (x := y) (y := p)) ▸ Metric.mem_ball.1 hy.2)).1
    linarith [dist_triangle_right x.1 y.1 p.1]
  rw [dist_eq_norm, hab] at h1
  have ha : |(a : ℝ)| < 1 := by simpa using (Complex.abs_re_le_norm _).trans_lt h1
  have hb : |(b : ℝ)| < 1 := by simpa using (Complex.abs_im_le_norm _).trans_lt h1
  have ha0 : a = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast ha)
  have hb0 : b = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hb)
  refine Prod.ext (sub_eq_zero.1 ?_) he.2
  rw [hab, ha0, hb0]
  simp

/-- **The strip map.** -/
theorem exists_stripMap (hX : IsCompact X) : ∃ F : C(↥(X \ τ.openSet), Circle),
    ∀ (y : ↥(X \ τ.openSet)) (z : ℂ), (y : EuclideanSpace ℝ (Fin 3)) = χ z →
      F y = Circle.exp (2 * π * stripRamp z) := by
  classical
  have hXc := hX.isClosed
  set C := c '' (frontier X ×ˢ Icc (0 : ℝ) (1 / 4)) with hCdef
  have hsub : frontier X ×ˢ Icc (0 : ℝ) (1 / 4) ⊆ frontier X ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono le_rfl (Icc_subset_Icc le_rfl (by norm_num))
  have hfr : IsCompact (frontier X) := hX.of_isClosed_subset isClosed_frontier hXc.frontier_subset
  have hC : IsCompact C :=
    (hfr.prod isCompact_Icc).image_of_continuousOn (hd.continuousOn.mono hsub)
  have hχmem : ∀ z, χ z ∈ frontier X := fun z => hd.chart.range_eq ▸ mem_range_self z
  have hrep : ∀ z, Circle.exp (2 * π * stripRamp (d (χ z))) = Circle.exp (2 * π * stripRamp z) := by
    intro z
    obtain ⟨hz, -⟩ := hd.chart.section_spec _ (hχmem z)
    obtain ⟨a, b, hab⟩ := (hd.chart.eq_iff _ _).1 hz
    have him : (d (χ z)).im = z.im + (b : ℝ) := by
      have := congrArg Complex.im hab
      simp at this
      linarith
    simp only [stripRamp, him, Int.fract_add_intCast]
  let sq : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1
  have := isCompact_iff_compactSpace.1 (isCompact_Icc.reProdIm (isCompact_Icc (a := (0 : ℝ))
    (b := 1)) : IsCompact sq)
  let χ' : ℂ → ↥(frontier X) := fun z => ⟨χ z, hχmem z⟩
  have hχ'c : Continuous χ' := hd.chart.continuous.subtype_mk _
  have hquot : IsQuotientMap fun z : sq => χ' z :=
    IsClosedMap.isQuotientMap (hχ'c.comp continuous_subtype_val).isClosedMap
      (hχ'c.comp continuous_subtype_val) fun y =>
        ⟨⟨d y, (hd.chart.section_spec _ y.2).2⟩, Subtype.ext (hd.chart.section_spec _ y.2).1⟩
  have hΘ : Continuous fun x : ↥(frontier X) => Circle.exp (2 * π * stripRamp (d x)) := by
    rw [hquot.continuous_iff]
    exact (continuous_exp_stripRamp.comp continuous_subtype_val).congr fun z => (hrep z).symm
  let f : EuclideanSpace ℝ (Fin 3) → Circle := fun x =>
    if x ∈ C then Circle.exp (2 * π * stripRamp (d (ci x).1)) else 1
  have hfC : ∀ z s, s ∈ Icc (0 : ℝ) (1 / 4) →
      f (c (χ z, s)) = Circle.exp (2 * π * stripRamp z) := fun z s hs => by
    simp only [f, C, if_pos (mem_image_of_mem c (mk_mem_prod (hχmem z) hs))]
    rw [hd.invOn.1 (hsub ⟨hχmem z, hs⟩), hrep]
  have hfc : ContinuousOn f C := by
    let e : C → ↥(frontier X) := fun x => ⟨(ci x).1, by
      obtain ⟨p, hp, hx⟩ := x.2
      rw [← hx, hd.invOn.1 (hsub hp)]
      exact hp.1⟩
    have hec : Continuous e := (continuous_fst.comp (continuousOn_iff_continuous_domRestrict.1
      (hd.continuousOn_inv.mono (image_mono hsub)))).subtype_mk _
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hΘ.comp hec).congr fun x => by simp [f, e]
  -- at the edge of the strip the value is one
  have hedge : ∀ x ∈ closure ((X \ τ.openSet) \ C), x ∈ C → f x = 1 := by
    intro x hx hxC
    obtain ⟨⟨p, s⟩, ⟨hp, hs⟩, rfl⟩ := hxC
    obtain ⟨z, rfl⟩ := hd.chart.range_eq.symm.subset hp
    rw [hfC z s hs]
    rcases le_or_gt (Int.fract z.im) (3 / 8) with h1 | h1
    · rw [stripRamp_of_le h1, mul_zero, Circle.exp_zero]
    rcases le_or_gt (5 / 8) (Int.fract z.im) with h2 | h2
    · rw [stripRamp_of_ge h2, mul_one, Circle.exp_two_pi]
    exfalso
    rcases hs.1.lt_or_eq with h0 | rfl
    · -- a neighbourhood in the strip or in the tube
      let U : Set (ℂ × ℝ) := {q | 1 / 4 < Int.fract z.im + (q.1.im - z.im) ∧
        Int.fract z.im + (q.1.im - z.im) < 3 / 4 ∧ 0 < q.2 ∧ q.2 < 3 / 4}
      have hU : IsOpen U := by
        have h1 : Continuous fun q : ℂ × ℝ => Int.fract z.im + (q.1.im - z.im) := by fun_prop
        exact (isOpen_lt continuous_const h1).inter ((isOpen_lt h1 continuous_const).inter
          ((isOpen_lt continuous_const continuous_snd).inter
            (isOpen_lt continuous_snd continuous_const)))
      have hUsub : U ⊆ univ ×ˢ Ioo 0 1 := fun q hq =>
        ⟨mem_univ _, hq.2.2.1, by linarith [hq.2.2.2]⟩
      let V := (fun q : ℂ × ℝ => c (χ q.1, q.2)) '' U
      have hV : IsOpen V := hd.isOpen_image_collar hU hUsub
      obtain ⟨y, ⟨q, hq, rfl⟩, hy⟩ := mem_closure_iff.1 hx V hV
        ⟨(z, s), ⟨by linarith, by linarith, h0, by linarith [hs.2]⟩, rfl⟩
      rcases le_or_gt q.2 (1 / 4) with hle | hgt
      · exact hy.2 ⟨(χ q.1, q.2), ⟨hχmem q.1, hq.2.2.1.le, hle⟩, rfl⟩
      · refine hy.1.2 (hd.openSet_eq ▸ ⟨q, ⟨?_, ?_⟩, rfl⟩)
        · have : Int.fract q.1.im = Int.fract z.im + (q.1.im - z.im) := by
            refine Int.fract_eq_iff.2 ⟨by linarith [hq.1], by linarith [hq.2.1], ⌊z.im⌋, ?_⟩
            rw [Int.fract]; ring
          rw [this, abs_lt]
          exact ⟨by linarith [hq.1], by linarith [hq.2.1]⟩
        · rw [abs_lt]
          exact ⟨by linarith, by linarith [hq.2.2.2]⟩
    · rw [hd.zero _ (hχmem z)] at hx
      obtain ⟨W, hW, hxW, hsubW⟩ := mem_nhdsWithin.1 (hd.nhds _ (hχmem z))
      -- near the frontier the height is small
      let e := fun w => (ci w).2
      have hC1 : IsCompact (c '' (frontier X ×ˢ Icc (0 : ℝ) 1)) :=
        (hfr.prod isCompact_Icc).image_of_continuousOn hd.continuousOn
      have hhi : IsClosed (c '' (frontier X ×ˢ Icc (1 / 4 : ℝ) 1)) :=
        ((hfr.prod isCompact_Icc).image_of_continuousOn
          (hd.continuousOn.mono (prod_mono le_rfl (Icc_subset_Icc (by norm_num) le_rfl)))).isClosed
      have hnot : χ z ∉ c '' (frontier X ×ˢ Icc (1 / 4 : ℝ) 1) := by
        rintro ⟨⟨p, r⟩, ⟨hp, hr⟩, hpr⟩
        have : (ci (c (p, r))).2 = (ci (χ z)).2 := congrArg (fun w => (ci w).2) hpr
        rw [hd.invOn.1 ⟨hp, ⟨le_trans (by norm_num) hr.1, hr.2⟩⟩, ← hd.zero _ (hχmem z),
          hd.invOn.1 ⟨hχmem z, le_rfl, zero_le_one⟩] at this
        simp only at this
        linarith [hr.1]
      obtain ⟨y, hyW, hy⟩ := mem_closure_iff.1 hx (W ∩ (c '' (frontier X ×ˢ Icc (1 / 4 : ℝ) 1))ᶜ)
        (hW.inter hhi.isOpen_compl) ⟨hxW, hnot⟩
      obtain ⟨⟨p, r⟩, ⟨hp, hr⟩, rfl⟩ := hsubW ⟨hyW.1, hy.1.1⟩
      rcases le_or_gt r (1 / 4) with hle | hgt
      · exact hy.2 ⟨(p, r), ⟨hp, hr.1, hle⟩, rfl⟩
      · exact hyW.2 ⟨(p, r), ⟨hp, hgt.le, hr.2.le⟩, rfl⟩
  have hfY : ContinuousOn f (X \ τ.openSet) := by
    have hcover : X \ τ.openSet ⊆ C ∪ closure ((X \ τ.openSet) \ C) := fun x hx => by
      by_cases h : x ∈ C
      · exact Or.inl h
      · exact Or.inr (subset_closure ⟨hx, h⟩)
    refine (ContinuousOn.union_of_isClosed hfc ?_ hC.isClosed isClosed_closure).mono hcover
    refine (continuousOn_const (c := (1 : Circle))).congr fun x hx => ?_
    by_cases h : x ∈ C
    · exact hedge x hx h
    · simp only [f, if_neg h]
  refine ⟨⟨fun y => f y, continuousOn_iff_continuous_domRestrict.1 hfY⟩, fun y z hy => ?_⟩
  show f y = _
  rw [hy, ← hd.zero _ (hχmem z), hfC z 0 ⟨le_rfl, by norm_num⟩]

/-- **No combination lifts on a separating set.**  Let `Φ` wind along the fibre of the level.  If
the product of powers of the strip map and of `Φ` has a real lift on a closed set of the interior
that separates the two tori, both exponents are zero. -/
theorem eq_zero_of_lift_of_separates {t : ℕ} (hX : IsSeifertLevel t X h)
    (hconn : IsConnected (frontier X)) (Φ : C(X, Circle))
    (hΦ : ∀ x : X, circleHom Φ x (h x) ≠ 1) {F : C(↥(X \ τ.openSet), Circle)}
    (hF : ∀ (y : ↥(X \ τ.openSet)) (z : ℂ), (y : EuclideanSpace ℝ (Fin 3)) = χ z →
      F y = Circle.exp (2 * π * stripRamp z))
    {S : Set ↥(X \ τ.openSet)} (hS : IsClosed S)
    (hin : ∀ y ∈ S, (y : EuclideanSpace ℝ (Fin 3)) ∈ interior (X \ τ.openSet))
    {a b : ↥(X \ τ.openSet)} (ha : (a : EuclideanSpace ℝ (Fin 3)) ∈ frontier X)
    (hb : (b : EuclideanSpace ℝ (Fin 3)) ∈ frontier τ.openSet)
    (hsep : connectedComponentIn Sᶜ a ≠ connectedComponentIn Sᶜ b) {n e : ℤ} {l : C(S, ℝ)}
    (hl : ∀ y : S, Circle.exp (l y) = F y ^ n * Φ (Set.inclusion sdiff_subset y.1) ^ e) :
    n = 0 ∧ e = 0 := by
  classical
  have hXc := hX.polyhedron.isCompact
  have hman := hX.isManifold
  obtain ⟨L, hL⟩ := l.exists_restrict_eq hS
  have hYman := isTopologicalManifold_drilled hman hd.closure_subset
  have := TopManifold.IsTopologicalManifold.locallyPathConnectedSpace hYman
  set A := connectedComponentIn Sᶜ a
  have hAopen : IsOpen A := hS.isOpen_compl.connectedComponentIn
  have hfrA : frontier A ⊆ S := fun y hy => by
    by_contra hyS
    have hy' : connectedComponentIn Sᶜ y ∈ 𝓝 y :=
      hS.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hyS)
    obtain ⟨w, hw, hwA⟩ := mem_closure_iff_nhds.1 hy.1 _ hy'
    have he : connectedComponentIn Sᶜ y = A :=
      (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hwA).symm
    exact hy.2 (by rw [hAopen.interior_eq, ← he]; exact mem_connectedComponentIn hyS)
  let i : C(↥(X \ τ.openSet), X) := ⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩
  let F' : C(↥(X \ τ.openSet), Circle) :=
    ⟨fun y => F y ^ n * Φ (i y) ^ e * (Circle.exp (L y))⁻¹, by fun_prop⟩
  have hF'S : ∀ y ∈ S, F' y = 1 := fun y hy => by
    show F y ^ n * Φ (i y) ^ e * _ = 1
    rw [show L y = l ⟨y, hy⟩ from congr($hL ⟨y, hy⟩), hl ⟨y, hy⟩]
    exact mul_inv_cancel _
  let G₀ : ↥(X \ τ.openSet) → Circle := A.piecewise F' 1
  have hG₀ : Continuous G₀ :=
    continuous_piecewise (fun y hy => hF'S y (hfrA hy)) F'.continuous.continuousOn
      continuous_const.continuousOn
  -- the torus of the tube and that of the level
  have hside : ∀ {T : Set (EuclideanSpace ℝ (Fin 3))}, IsPreconnected T →
      T ⊆ frontier (X \ τ.openSet) → ∀ y : ↥(X \ τ.openSet), (y : EuclideanSpace ℝ (Fin 3)) ∈ T →
      ∀ y' : ↥(X \ τ.openSet), (y' : EuclideanSpace ℝ (Fin 3)) ∈ T →
      y' ∈ connectedComponentIn Sᶜ y := by
    intro T hT hTf y hy y' hy'
    have hsub : T ⊆ X \ τ.openSet :=
      hTf.trans (hXc.isClosed.inter τ.isOpen_openSet.isClosed_compl).frontier_subset
    have hP : IsPreconnected (Subtype.val ⁻¹' T : Set ↥(X \ τ.openSet)) := by
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rwa [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
    exact hP.subset_connectedComponentIn hy (fun w hw hwS => (hTf hw).2 (hin w hwS)) hy'
  have hfrY := frontier_drilled hXc.isClosed hd.closure_subset
  have hzero : ∀ y : ↥(X \ τ.openSet), (y : EuclideanSpace ℝ (Fin 3)) ∈ frontier τ.openSet →
      G₀ y = 1 := fun y hy => by
    have hTp : IsPreconnected (frontier τ.openSet) := by
      rw [frontier_openSet_eq]; exact τ.isPreconnected_torus 0
    have hyb := hside hTp (hfrY ▸ subset_union_right) b hb y hy
    exact piecewise_eq_of_notMem _ _ _ fun hyA =>
      hsep ((connectedComponentIn_eq hyA).trans (connectedComponentIn_eq hyb).symm)
  have hone : ∀ y : ↥(X \ τ.openSet), (y : EuclideanSpace ℝ (Fin 3)) ∈ frontier X →
      G₀ y = F' y := fun y hy => piecewise_eq_of_mem _ _ _
    (hside hconn.isPreconnected (hfrY ▸ subset_union_left) a ha y hy)
  -- the map of the level
  let G₁ : EuclideanSpace ℝ (Fin 3) → Circle := fun x =>
    if hx : x ∈ X \ τ.openSet then G₀ ⟨x, hx⟩ else 1
  have hG₁ : ContinuousOn G₁ ((X \ τ.openSet) ∪ closure τ.openSet) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (hXc.isClosed.inter τ.isOpen_openSet.isClosed_compl) isClosed_closure
    · rw [continuousOn_iff_continuous_domRestrict]
      exact hG₀.congr fun y => by simp only [G₁, Set.domRestrict_apply]; rw [dif_pos y.2]
    · refine (continuousOn_const (c := (1 : Circle))).congr fun x hx => ?_
      simp only [G₁]
      split_ifs with hx'
      · exact hzero ⟨x, hx'⟩ (τ.isOpen_openSet.frontier_eq.symm ▸ ⟨hx, hx'.2⟩)
      · rfl
  let G : C(X, Circle) := ⟨fun x => G₁ x, continuousOn_iff_continuous_domRestrict.1
    (hG₁.mono fun x hx => by
      by_cases h : x ∈ τ.openSet
      · exact Or.inr (subset_closure h)
      · exact Or.inl ⟨hx, h⟩)⟩
  have hG : ∀ y, G (i y) = G₀ y := fun y => dif_pos y.2
  have hdeg : ∀ {x : X} (p : Path x x) (Γ : C(I, ℝ)) (k : ℤ),
      (∀ s, Circle.exp (Γ s) = G (p s)) →
      Γ 1 = Γ 0 + k * (2 * π) → circleHom G x (fromPath (qmk p)) = Multiplicative.ofAdd k :=
    fun p Γ k hΓ hk =>
      (Circle.fundamentalGroupEquiv_apply_eq_iff (p.map G.continuous) Γ hΓ k).2 hk
  have hXm : ∀ z, χ z ∈ X := fun z => (hd.chart_mem hXc.isClosed z).1
  set x₀ : X := ⟨χ 0, hXm 0⟩
  let w : C(ℂ, ↥(X \ τ.openSet)) :=
    ⟨fun z => ⟨χ z, hd.chart_mem hXc.isClosed z⟩, hd.chart.continuous.subtype_mk _⟩
  have hGχ : ∀ z, G (i (w z)) =
      Circle.exp (2 * π * stripRamp z) ^ n * Φ (i (w z)) ^ e * (Circle.exp (L (w z)))⁻¹ := by
    intro z
    rw [hG, hone (w z) (hd.chart.range_eq ▸ mem_range_self z), ← hF (w z) z rfl]
    rfl
  -- along the fibre in the torus of the level
  obtain ⟨p, hp, hph⟩ := hd.fibre x₀ rfl
  have hpw : ∀ s : I, p s = i (w (s : ℝ)) := fun s => Subtype.ext (hp s)
  obtain ⟨Δ, hΔ⟩ := Circle.exists_lift_exp (p.map Φ.continuous)
  set k := (circleHom Φ x₀ (h x₀)).toAdd with hk
  have hΔk : Δ 1 = Δ 0 + k * (2 * π) :=
    (Circle.fundamentalGroupEquiv_apply_eq_iff (p.map Φ.continuous) Δ hΔ k).1
      (show circleHom Φ x₀ (fromPath (qmk p)) = _ by rw [hph, hk, ofAdd_toAdd])
  have hψ : circleHom G x₀ (h x₀) = Multiplicative.ofAdd (e * k) := by
    rw [← hph]
    refine hdeg p ⟨fun s => e * Δ s - L (w (s : ℝ)), by fun_prop⟩ (e * k) (fun s => ?_) ?_
    · show Circle.exp (e * Δ s - L (w (s : ℝ))) = _
      rw [hpw, hGχ, stripRamp_of_le (by simp; norm_num), mul_zero, Circle.exp_zero, one_zpow,
        one_mul, ← hpw, Circle.exp_sub, div_eq_mul_inv, Circle.exp_intCast_mul, hΔ]
      rfl
    · have : w 1 = w 0 := Subtype.ext ((hd.chart.eq_iff _ _).2 ⟨1, 0, by simp⟩)
      simp [hΔk, this]
      ring
  -- along the tube
  obtain ⟨hY, hYf, -, hYmap⟩ := hd.exists_isFibreClass hX
  obtain ⟨q, hq, -, hqh⟩ := hYf.exists_loop b (hfrY ▸ Or.inr hb)
  have hqτ : ∀ s, (q s : EuclideanSpace ℝ (Fin 3)) ∈ frontier τ.openSet := fun s =>
    by_contra fun hne => by
      obtain ⟨_, -, hy, hy'⟩ := isPreconnected_closed_iff.1
        ((isPreconnected_range q.continuous).image _ continuous_subtype_val.continuousOn)
        (frontier X) (frontier τ.openSet) isClosed_frontier isClosed_frontier
        (by rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩; exact hfrY ▸ hq r)
        ⟨q s, mem_image_of_mem _ (mem_range_self s),
          ((hfrY ▸ hq s : _ ∈ frontier X ∪ frontier τ.openSet)).resolve_right hne⟩
        ⟨b, ⟨b, ⟨0, q.source⟩, rfl⟩, hb⟩
      exact disjoint_left.1 (disjoint_frontier_closure_openSet hd.closure_subset) hy
        (frontier_subset_closure hy')
  have hψb : circleHom G (i b) (h (i b)) = 1 := by
    rw [show h (i b) = FundamentalGroup.map i b (hY b) from (hYmap b).symm, ← hqh]
    exact hdeg (q.map i.continuous) 0 0
      (fun s => by simp [show G (i (q s)) = 1 from (hG _).trans (hzero _ (hqτ s))]) (by simp)
  have := isConnected_iff_connectedSpace.1 hX.isConnected
  have := hman.pathConnectedSpace
  have he0 : e = 0 := by
    have h1 : circleHom G x₀ (h x₀) = 1 := by
      rw [← hψb, ← hX.isFibreClass.natural x₀ (i b) (PathConnectedSpace.somePath _ _),
        circleHom_mulEquivOfPath]
    have := congrArg Multiplicative.toAdd (hψ.symm.trans h1)
    rw [toAdd_ofAdd, toAdd_one, mul_eq_zero] at this
    exact this.resolve_right fun hk0 =>
      hΦ x₀ (Multiplicative.toAdd.injective (by rwa [hk] at hk0))
  refine ⟨?_, he0⟩
  let m : Path x₀ x₀ :=
    { toFun := fun s => i (w ((s : ℝ) * Complex.I))
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp [x₀, w, i])
      target' := Subtype.ext ((hd.chart.eq_iff _ _).2 ⟨0, 1, by simp⟩) }
  -- the lift along the second circle
  let g : ℝ → ℝ := fun r => max 0 (min 1 (4 * (r - 1 / 2) + 1 / 2))
  have hm : circleHom G x₀ (fromPath (qmk m)) = Multiplicative.ofAdd n := by
    refine hdeg m ⟨fun s => n * (2 * π * g s) - L (w ((s : ℝ) * Complex.I)), by fun_prop⟩ n
      (fun s => ?_) ?_
    · show Circle.exp (n * (2 * π * g s) - L (w ((s : ℝ) * Complex.I))) =
        G (i (w ((s : ℝ) * Complex.I)))
      rw [hGχ, he0, zpow_zero, mul_one, Circle.exp_sub, div_eq_mul_inv, Circle.exp_intCast_mul]
      congr 2
      rcases s.2.2.lt_or_eq with h1 | h1
      · simp only [g, stripRamp, show ((s : ℝ) * Complex.I).im = (s : ℝ) by simp,
          Int.fract_eq_self.2 ⟨s.2.1, h1⟩]
      · rw [show g s = 1 by rw [h1]; norm_num [g], stripRamp_of_le (by simp [h1]; norm_num),
          mul_one, mul_zero, Circle.exp_two_pi, Circle.exp_zero]
    · have : w (((1 : I) : ℝ) * Complex.I) = w (((0 : I) : ℝ) * Complex.I) :=
        Subtype.ext ((hd.chart.eq_iff _ _).2 ⟨0, 1, by simp⟩)
      simp only [ContinuousMap.coe_mk, this]
      norm_num [g]
      ring
  refine ofAdd_eq_one.1 (hm.symm.trans (hX.circleHom_eq_one hconn (hΦ x₀) ?_ _))
  rw [hψ, he0, zero_mul, ofAdd_zero]

/-- **The windings are independent on a separating torus.** -/
theorem exists_toAdd_mul_ne_of_separates {t : ℕ} (hX : IsSeifertLevel t X h)
    (hconn : IsConnected (frontier X)) (Φ : C(X, Circle))
    (hΦ : ∀ x : X, circleHom Φ x (h x) ≠ 1) {F : C(↥(X \ τ.openSet), Circle)}
    (hF : ∀ (y : ↥(X \ τ.openSet)) (z : ℂ), (y : EuclideanSpace ℝ (Fin 3)) = χ z →
      F y = Circle.exp (2 * π * stripRamp z))
    {S : Set ↥(X \ τ.openSet)} (hS : IsClosed S) [PathConnectedSpace S]
    [LocallyPathConnectedSpace S]
    (hin : ∀ y ∈ S, (y : EuclideanSpace ℝ (Fin 3)) ∈ interior (X \ τ.openSet))
    {a b : ↥(X \ τ.openSet)} (ha : (a : EuclideanSpace ℝ (Fin 3)) ∈ frontier X)
    (hb : (b : EuclideanSpace ℝ (Fin 3)) ∈ frontier τ.openSet)
    (hsep : connectedComponentIn Sᶜ a ≠ connectedComponentIn Sᶜ b) (y : S) :
    let j : C(S, ↥(X \ τ.openSet)) := ⟨Subtype.val, continuous_subtype_val⟩
    let f := (circleHom F (j y)).comp (FundamentalGroup.map j y)
    let φ := (circleHom (Φ.comp ⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩) (j y)).comp
      (FundamentalGroup.map j y)
    ∃ u v, (f u).toAdd * (φ v).toAdd ≠ (f v).toAdd * (φ u).toAdd := by
  intro j f φ
  by_contra hall
  push Not at hall
  let Φ' : C(↥(X \ τ.openSet), Circle) :=
    Φ.comp ⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩
  have key : ∀ n e : ℤ, (∀ u, n * (f u).toAdd + e * (φ u).toAdd = 0) → n = 0 ∧ e = 0 := by
    intro n e hne
    obtain ⟨l, hl⟩ := Circle.exists_lift_of_forall_map_eq_one
      ((Circle.zpowMap n).comp (F.comp j) * (Circle.zpowMap e).comp (Φ'.comp j)) y fun u => by
        refine (Circle.fundamentalGroupEquiv _).injective ?_
        rw [Circle.fundamentalGroupEquiv_map_mul, map_one, FundamentalGroup.map_comp_apply,
          FundamentalGroup.map_comp_apply (Circle.zpowMap e)]
        refine (congrArg₂ (· * ·) (Circle.fundamentalGroupEquiv_map_zpow n _ _)
          (Circle.fundamentalGroupEquiv_map_zpow e _ _)).trans ?_
        rw [FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply]
        refine Multiplicative.toAdd.injective ?_
        simp only [toAdd_mul, toAdd_zpow, toAdd_one, smul_eq_mul]
        exact hne u
    exact hd.eq_zero_of_lift_of_separates hX hconn Φ hΦ hF hS hin ha hb hsep (l := l)
      fun z => hl z
  by_cases h0 : ∀ u, (f u).toAdd = 0
  · exact one_ne_zero (key 1 0 fun u => by simp [h0 u]).1
  · obtain ⟨u, hu⟩ := not_forall.1 h0
    exact hu (neg_eq_zero.1 (key (φ u).toAdd (-(f u).toAdd) fun v => by
      linear_combination -(hall u v)).2)

end IsCollarDrilled

end LowDimensionalTopology.Tower

end
