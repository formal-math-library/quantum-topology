/-
The motion which makes a boundary coupon a small centred square.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.CouponArc

/-!
# The motion of a boundary coupon

In the disc around a boundary coupon the square is first enlarged, then, in coordinates with the
centre over the point which names the coupon, squeezed into a small square, so small that its part
in the collar lies over the open vertical diameter.

## Main definitions

* `DefectTQFT.FRS.Network.IsCouponMotion`: what the motion achieves.

## Main results

* `DefectTQFT.FRS.Network.IsCouponChart.exists_motion`: it exists.
-/

open CategoryTheory MonoidalCategory Set Filter Function
open RibbonGraphB (unitSquare)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}
  {D : Double X} {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier}
  {W : X.Bulk → Net.Disc X.carrier}

/-- The isotopy `ψ` of the disc `U` keeps the sides of the line of depth `1`, the named point and
the line of a field, and makes the coupon `c` a small square about the centre of the disc `V`,
with the network along rays from it. -/
structure IsCouponMotion (N : Network X) (depth : X.carrier → ℝ) (proj : X.carrier → X.carrier)
    (c : Fin N.graph.coupons) (U : Net.Disc X.carrier)
    (ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier) (V : Net.Disc X.carrier) : Prop where
  support : ψ.support ⊆ U.carrier
  side : ∀ x ∈ U.carrier, (depth (ψ.toFun 1 x) = 1 ↔ depth x = 1) ∧
    (depth (ψ.toFun 1 x) < 1 ↔ depth x < 1)
  named : ∀ y, N.kind c = .boundaryVertex y → ∃ x ∈ N.plaque c '' unitSquare,
    depth x = 1 ∧ proj (ψ.toFun 1 x) = y.1
  leg : ∀ b r, N.IsBoundaryLeg b r → ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ U.carrier →
    proj (ψ.toFun 1 (N.strand r s).1) = X.bdryPt b
  line : ∀ b, ∀ x ∈ U.carrier, x ∈ collarLine depth proj (X.bdryPt b) →
    (∃ r, N.IsBoundaryLeg b r ∧ ψ.invFun 1 x ∈ (fun s => (N.strand r s).1) '' Icc 0 1) ∨
      ∃ c, N.kind c = .boundaryField b ∧ ψ.invFun 1 x ∈ N.plaque c '' unitSquare
  subset : V.carrier ⊆ U.carrier
  interior : V.carrier ⊆ (𝓡∂ 2).interior X.carrier
  axis : ∀ x ∈ V.carrier, (depth x = 1 ↔ V.coord x 0 = V.centre 0) ∧
    (depth x < 1 ↔ V.centre 0 < V.coord x 0)
  near_axis : ∀ x ∈ ψ.toFun 1 '' (N.plaque c '' unitSquare), depth x ≤ 1 →
    ∃ y ∈ V.openPart, depth y = 1 ∧ proj x = proj y
  field_centre : ∀ b, N.kind c = .boundaryField b → proj V.centrePt = X.bdryPt b
  named_centre : ∀ y, N.kind c = .boundaryVertex y → proj V.centrePt = y.1
  square : ∃ a : ℝ, 0 < a ∧ a * 2 < V.radius ∧
    ∀ x, x ∈ ψ.toFun 1 '' (N.plaque c '' unitSquare) ↔ x ∈ V.chart.source ∧
      ∀ i, |V.coord x i - V.centre i| ≤ a
  rays : ∃ (n : ℕ) (t : Fin n → ℝ), 0 < n ∧ (N.kind c = .edge → n = 2) ∧
    Function.Injective (fun j => Net.dir (t j)) ∧
    ∀ x ∈ V.carrier, x ∉ ψ.toFun 1 '' (N.plaque c '' unitSquare) →
      (x ∈ ψ.toFun 1 '' N.trace ↔ ∃ j ρ, V.coord x = Net.polar V.centre ρ (t j) ∧ 0 ≤ ρ)

/-- Half lines in coordinates relative to the centre are rays of polar coordinates. -/
theorem exists_angle (a o : ℝ) (ho : o = 1 ∨ o = -1) :
    ∃ t l : ℝ, 0 < l ∧ Net.dir t 0 = l * a ∧ Net.dir t 1 = l * o := by
  obtain ⟨t, ht⟩ := Net.exists_polar_eq (0 : Net.Plane) !₂[a, o]
  set ρ := dist (!₂[a, o] : Net.Plane) 0
  have h0 : ρ * Net.dir t 0 = a := by simpa [Net.polar] using congrArg (fun z : Net.Plane => z 0) ht
  have h1 : ρ * Net.dir t 1 = o := by simpa [Net.polar] using congrArg (fun z : Net.Plane => z 1) ht
  have hρ : 0 < ρ := lt_of_le_of_ne dist_nonneg fun e => by
    rw [← e, zero_mul] at h1
    rcases ho with rfl | rfl <;> norm_num at h1
  refine ⟨t, ρ⁻¹, inv_pos.2 hρ, ?_, ?_⟩
  · rw [← h0, inv_mul_cancel_left₀ hρ.ne']
  · rw [← h1, inv_mul_cancel_left₀ hρ.ne']

/-- A multiple of a point of a side lies in a square just when the factor is small. -/
theorem smul_mem_closedSquare_iff {a o s : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (ho : o = 1 ∨ o = -1)
    (hs : 0 ≤ s) : s • ((a, o) : ℝ × ℝ) ∈ Plane.closedSquare ↔ s ≤ 1 := by
  have ha' : |a| < 1 := abs_lt.2 ha
  have hoo : |o| = 1 := by rcases ho with rfl | rfl <;> simp
  simp only [Plane.closedSquare, mem_prod, mem_Icc, ← abs_le, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, abs_mul, abs_of_nonneg hs, hoo, _root_.mul_one]
  exact ⟨fun h => h.2, fun h => ⟨by nlinarith [abs_nonneg a], h⟩⟩

/-- Polar coordinates along the angle of `(a, o)` are multiples of `(a, o)`. -/
theorem coord_eq_polar_iff {V : Net.Disc X.carrier} {x : X.carrier} {a o t l : ℝ}
    (ht0 : Net.dir t 0 = l * a) (ht1 : Net.dir t 1 = l * o) (ρ : ℝ) :
    V.coord x = Net.polar V.centre ρ t ↔ V.rel x = (ρ * l) • (a, o) := by
  rw [Net.Disc.rel, Prod.ext_iff]
  constructor
  · intro h
    constructor <;> simp [h, Net.polar, ht0, ht1, mul_assoc]
  · rintro ⟨h1, h2⟩
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Net.polar, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination h1 + (-ρ) * ht0
    · simp only [Fin.mk_one, Net.polar, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination h2 + (-ρ) * ht1

/-- Angles of different points of the horizontal sides are different. -/
theorem injective_angles {n : ℕ} {a o t l : Fin n → ℝ} (ho : ∀ j, o j = 1 ∨ o j = -1)
    (hl : ∀ j, 0 < l j) (ht0 : ∀ j, Net.dir (t j) 0 = l j * a j)
    (ht1 : ∀ j, Net.dir (t j) 1 = l j * o j) (hinj : Function.Injective fun j => (a j, o j)) :
    Function.Injective fun j => Net.dir (t j) := fun i j h => hinj <| by
  have h0 := congrArg (fun z : Net.Plane => z 0) h
  have h1 := congrArg (fun z : Net.Plane => z 1) h
  simp only at h0 h1
  rw [ht0, ht0] at h0
  rw [ht1, ht1] at h1
  have eo : o i = o j ∧ l i = l j := by
    rcases ho i with ei | ei <;> rcases ho j with ej | ej <;> rw [ei, ej] at h1 ⊢ <;>
      refine ⟨?_, ?_⟩ <;> linarith [hl i, hl j]
  rw [eo.2] at h0
  exact Prod.ext (mul_left_cancel₀ (hl j).ne' h0) eo.1

variable {c : Fin N.graph.coupons} {U : Net.Disc X.carrier}

namespace IsCouponChart

variable (hU : N.IsCouponChart W depth proj c U)
include hU

/-- The square of the coupon lies in the disc. -/
theorem mem_plaque_iff {x : X.carrier} :
    x ∈ N.plaque c '' unitSquare ↔ x ∈ U.carrier ∧ U.rel x ∈ Plane.closedSquare := by
  refine ⟨fun hx => ?_, fun h => (hU.square x).2 ⟨h.1.1, h.2⟩⟩
  obtain ⟨hs, hQ⟩ := (hU.square x).1 hx
  refine ⟨⟨hs, ?_⟩, hQ⟩
  rw [mem_preimage, Metric.mem_closedBall, ← pow_le_pow_iff_left₀ dist_nonneg U.radius_pos.le
    two_ne_zero, U.dist_coord, hU.radius, Net.lenSq]
  nlinarith [hQ.1.1, hQ.1.2, hQ.2.1, hQ.2.2]

omit hU in
/-- A point of the square of half side `B` has squared length at most `2 B²`. -/
private theorem lenSq_le {B : ℝ} {q : ℝ × ℝ} (h : B⁻¹ • q ∈ Plane.closedSquare) (hB : 0 < B) :
    Net.lenSq q ≤ 2 * B ^ 2 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2 h3 h4
  have e : ∀ t : ℝ, B * (B⁻¹ * t) = t := fun t => by field_simp
  rw [Net.lenSq, ← e q.1, ← e q.2]
  have a1 : (B⁻¹ * q.1) ^ 2 ≤ 1 := by nlinarith
  have a2 : (B⁻¹ * q.2) ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left a1 (sq_nonneg B), mul_le_mul_of_nonneg_left a2 (sq_nonneg B)]

/-- **The motion of a boundary coupon exists.** -/
theorem exists_motion (hN : N.IsSettled D depth proj W) (hlegs : N.HasStraightLegs depth proj)
    (hl : N.IsLineCoupon c) : ∃ ψ V, N.IsCouponMotion depth proj c U ψ V := by
  classical
  have hc0 := hU.radius_lt_centre
  set B : ℝ := 6 / 5 with hB
  have hB0 : 0 < B := by norm_num [hB]
  -- the enlargement
  obtain ⟨ψ₁, hψ₁s, hψ₁f, hψ₁i, hψ₁k, hψ₁k'⟩ :=
    U.exists_radialMove hc0 (r := 2) (R := 3) (k := 5 / 6) two_pos (by norm_num)
      (by rw [hU.radius]; norm_num) (by norm_num) (by norm_num)
  have hkB : (5 / 6 : ℝ)⁻¹ = B := by norm_num [hB]
  have hEQ : ∀ z ∈ U.carrier, U.rel z ∈ Plane.closedSquare →
      U.rel (ψ₁.invFun 1 z) = B • U.rel z := fun z hz hQ => by
    rw [← hkB]
    refine hψ₁k' z hz ?_
    have := lenSq_le (B := 1) (q := U.rel z) (by simpa using hQ) one_pos
    norm_num at this ⊢
    linarith
  have hEB : ∀ z ∈ U.carrier, B⁻¹ • U.rel (ψ₁.invFun 1 z) ∈ Plane.closedSquare ↔
      U.rel z ∈ Plane.closedSquare := fun z hz => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨hy, -⟩ := hψ₁i z hz
      have e := hψ₁k _ hy ((lenSq_le h hB0).trans (by norm_num [hB]))
      rw [ψ₁.right_inv] at e
      rw [e, show (5 / 6 : ℝ) = B⁻¹ by norm_num [hB]]
      exact h
    · rw [hEQ z hz h, inv_smul_smul₀ hB0.ne']
      exact h
  -- the move of the larger square
  obtain ⟨F, G, hFm, ⟨v, hv, hFv, hfieldc, hnamedc⟩, hfield⟩ : ∃ F G : ℝ × ℝ → ℝ × ℝ,
      Plane.IsSquareMove F G ∧
      (∃ v ∈ Icc (-1 : ℝ) 1, F (B⁻¹ • (0, v)) = 0 ∧
        (∀ b, N.kind c = .boundaryField b → proj (U.point (0, v)) = X.bdryPt b) ∧
        ∀ y, N.kind c = .boundaryVertex y → proj (U.point (0, v)) = y.1) ∧
      ∀ b, N.kind c = .boundaryField b → ∃ a ∈ Ioo (0 : ℝ) 1,
        (∀ x ∈ U.carrier, OnRay a (-1) (U.rel x) → x ∈ collarLine depth proj (X.bdryPt b)) ∧
        (∀ r, N.IsBoundaryLeg b r → ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ U.carrier →
          OnRay a (-1) (U.rel (N.strand r s).1)) ∧
        ∀ x ∈ U.carrier, x ∈ collarLine depth proj (X.bdryPt b) ↔
          ∃ s : ℝ, 0 ≤ s ∧ F (B⁻¹ • U.rel x) = s • (a, -1) := by
    rcases id hl with ⟨b, hb⟩ | ⟨y, hy⟩
    · obtain ⟨F, G, hFm, ⟨v, hv, hp, hFv⟩, ha⟩ :=
        hU.exists_centring_field hN hlegs hb (B := B) (by norm_num [hB]) (by norm_num [hB])
      refine ⟨F, G, hFm, ⟨v, hv, hFv, fun b' hb' => ?_, fun y hy => by simp_all⟩, fun b' hb' => ?_⟩
      all_goals obtain rfl : b = b' := by rw [hb] at hb'; simpa using hb'
      exacts [hp, ha]
    · obtain ⟨F, G, hFm, v, hv, hp, hFv⟩ :=
        hU.exists_centring_vertex hN hy (B := B) (by norm_num [hB])
      refine ⟨F, G, hFm, ⟨v, hv, hFv, fun b hb => by simp_all, fun y' hy' => ?_⟩,
        fun b hb => by simp_all⟩
      obtain rfl : y = y' := by rw [hy] at hy'; simpa using hy'
      exact hp
  have hfixF : ∀ q : ℝ × ℝ, B ≤ |q.2| → F (B⁻¹ • q) = B⁻¹ • q := fun q hq => hFm.fixed _ <|
    Or.inr <| by
      simp only [Prod.smul_snd, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hB0]
      rwa [le_inv_mul_iff₀ hB0, _root_.mul_one]
  -- the new coordinates
  obtain ⟨V, hVR, hVsrc, hVrel, hVmem, hVint, -⟩ := U.exists_changedDisc hc0
    (F := fun q => B • F (B⁻¹ • q)) (G := fun q => B • G (B⁻¹ • q))
    ((hFm.contDiff.comp (contDiff_id.const_smul _)).const_smul _)
    ((hFm.contDiff_inv.comp (contDiff_id.const_smul _)).const_smul _)
    (fun q => by simp [inv_smul_smul₀ hB0.ne', hFm.left_inv (B⁻¹ • q), smul_inv_smul₀ hB0.ne'])
    (fun q => by simp [inv_smul_smul₀ hB0.ne', hFm.right_inv (B⁻¹ • q), smul_inv_smul₀ hB0.ne'])
    (ρ := 3) (R := 5) three_pos (by norm_num) (by rw [hU.radius]; norm_num) (fun q hq => by
      show B • F (B⁻¹ • q) = q
      rw [hFm.fixed, smul_inv_smul₀ hB0.ne']
      by_contra hn
      simp only [not_or, not_le, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_inv,
        abs_of_pos hB0, inv_mul_lt_iff₀ hB0] at hn
      rw [Net.lenSq, ← sq_abs q.1, ← sq_abs q.2] at hq
      norm_num [hB] at hn
      nlinarith [abs_nonneg q.1, abs_nonneg q.2, hn.1, hn.2])
  have hV0 : V.radius < V.centre 0 := V.radius_lt_centre hVint
  have hVU : V.carrier ⊆ U.carrier := fun x hx => hVsrc hx.1
  have hzero : ∀ x ∈ V.carrier, ((V.rel x).1 = 0 ↔ depth x = 1) ∧
      (0 < (V.rel x).1 ↔ depth x < 1) := fun x hx => by
    obtain ⟨h1, h2⟩ := hU.line hl x (hVU hx)
    rw [hVrel x hx.1]
    simp only [Prod.smul_fst, smul_eq_mul, mul_eq_zero, hB0.ne', false_or, mul_pos_iff_of_pos_left
      hB0, hFm.axis, hFm.side, Prod.smul_fst, inv_eq_zero, mul_pos_iff_of_pos_left (inv_pos.2 hB0)]
    exact ⟨h1.symm, h2.symm⟩
  have hsquare : ∀ x ∈ V.chart.source,
      B⁻¹ • V.rel x ∈ Plane.closedSquare ↔ B⁻¹ • U.rel x ∈ Plane.closedSquare := fun x hx => by
    rw [hVrel x hx, inv_smul_smul₀ hB0.ne', hFm.square]
  have hshort : ∀ x ∈ V.chart.source, Net.lenSq (V.rel x) ≤ 25 → x ∈ V.carrier := fun x hx hq => by
    refine ⟨hx, ?_⟩
    rw [mem_preimage, Metric.mem_closedBall, ← pow_le_pow_iff_left₀ dist_nonneg V.radius_pos.le
      two_ne_zero, V.dist_coord, hVR]
    linarith
  -- the centre
  have hB2 : |v| ≤ B := (abs_le.2 hv).trans (by norm_num [hB])
  obtain ⟨hpO, hpr⟩ := hU.point_spec (B := B) (by norm_num [hB]) (q := (0, v))
    (by simpa using hB0.le) hB2
  set p := U.point (0, v)
  have hpU : p ∈ U.carrier := U.openPart_subset_carrier hpO
  have hpV : p ∈ V.carrier := (hVmem p hpU).2 (by
    rw [hpr, Net.lenSq]
    nlinarith [hv.1, hv.2])
  have hp0 : V.rel p = 0 := by rw [hVrel p hpV.1, hpr, hFv, smul_zero]
  have hcentre : V.centrePt = p := by
    rw [← (V.rel_spec hpV).2, hp0]
    simp only [Net.Disc.centrePt, Net.Disc.point, Prod.fst_zero, Prod.snd_zero]
    congr 1
    ext i
    fin_cases i <;> simp
  -- how small
  have hd1 : depth p = 1 := ((hU.line hl p hpU).1).2 (by rw [hpr])
  set K := proj '' ({x | depth x = 1} \ V.openPart)
  have hK : IsClosed K := by
    refine (((isClosed_eq hN.isCollar.1.contMDiff.continuous continuous_const).sdiff
      V.isOpen_openPart).isCompact.image_of_continuousOn fun x hx => ?_).isClosed
    exact (hN.isCollar.2.1 x hx.1.le).continuousAt.continuousWithinAt
  have hpK : proj p ∉ K := by
    rintro ⟨x, ⟨hx, hxo⟩, e⟩
    refine hxo ?_
    have e' : x = p := hN.isCollar.2.2.2.2.injOn (show depth x ≤ 1 from hx.le)
      (show depth p ≤ 1 from hd1.le) (Prod.ext e (hx.trans hd1.symm))
    rw [e', V.mem_openPart_iff hpV, hp0, hVR, Net.lenSq]
    norm_num
  have hev : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), proj (V.point q) ∉ K := by
    have hlen : Net.lenSq (0 : ℝ × ℝ) < V.radius ^ 2 := by rw [hVR, Net.lenSq]; norm_num
    have he : V.point 0 = p := by rw [← hp0, (V.rel_spec hpV).2]
    have hpc : ContinuousAt proj (V.point 0) := by
      rw [he]
      exact (hN.isCollar.2.1 p hd1.le).continuousAt
    exact (ContinuousAt.comp hpc (V.contMDiffAt_point hV0 hlen).continuousAt).eventually
      (hK.isOpen_compl.mem_nhds (by rw [comp_apply, he]; exact hpK))
  obtain ⟨δ, hδ, hδK⟩ := Metric.eventually_nhds_iff.1 hev
  set κ : ℝ := min δ 1 / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 2 := by
    rw [hκ]; linarith [min_le_right δ 1]
  have hκB : κ * B < δ := by
    rw [hκ, hB]; linarith [min_le_left δ 1, lt_min hδ one_pos]
  obtain ⟨S, hSs, hSf, hSi, hSk, hSk'⟩ := V.exists_radialMove hV0 (r := 2) (R := 4) (k := κ)
    two_pos (by norm_num) (by rw [hVR]; norm_num) hκ0 (by linarith)
  set ψ := ψ₁.symm.trans S
  have hψ : ∀ x, ψ.toFun 1 x = S.toFun 1 (ψ₁.invFun 1 x) := fun x => rfl
  have hψi : ∀ x, ψ.invFun 1 x = ψ₁.toFun 1 (S.invFun 1 x) := fun x => rfl
  have hscale : ∀ q : ℝ × ℝ, (κ * B)⁻¹ • q ∈ Plane.closedSquare ↔
      |q.1| ≤ κ * B ∧ |q.2| ≤ κ * B := fun q => by
    have h0 : 0 < κ * B := mul_pos hκ0 hB0
    have e : ∀ t : ℝ, (κ * B)⁻¹ * t ∈ Icc (-1 : ℝ) 1 ↔ |t| ≤ κ * B := fun t => by
      rw [mem_Icc, ← abs_le, abs_mul, abs_inv, abs_of_pos h0, inv_mul_le_iff₀ h0, _root_.mul_one]
    exact and_congr (e q.1) (e q.2)
  have himage : ∀ x, x ∈ ψ.toFun 1 '' (N.plaque c '' unitSquare) ↔
      x ∈ V.carrier ∧ (κ * B)⁻¹ • V.rel x ∈ Plane.closedSquare := by
    refine fun x => ⟨?_, fun ⟨hx, hQ⟩ => ?_⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hzU, hzQ⟩ := hU.mem_plaque_iff.1 hz
      obtain ⟨hyU, -⟩ := hψ₁i z hzU
      have hyQ := (hEB z hzU).2 hzQ
      have hyV : ψ₁.invFun 1 z ∈ V.carrier := (hVmem _ hyU).2
        ((lenSq_le hyQ hB0).trans (by norm_num [hB]))
      have hyQ' := (hsquare _ hyV.1).2 hyQ
      rw [hψ]
      refine ⟨(hSf _ hyV).1, ?_⟩
      rw [hSk _ hyV ((lenSq_le hyQ' hB0).trans (by norm_num [hB])), mul_inv_rev, smul_smul,
        _root_.mul_assoc, inv_mul_cancel₀ hκ0.ne', _root_.mul_one]
      exact hyQ'
    · obtain ⟨hyV, -⟩ := hSi x hx
      have he : V.rel (S.invFun 1 x) = κ⁻¹ • V.rel x := hSk' x hx
        ((lenSq_le hQ (mul_pos hκ0 hB0)).trans (by rw [hB]; nlinarith [sq_pos_of_pos hκ0]))
      have hyQ : B⁻¹ • U.rel (S.invFun 1 x) ∈ Plane.closedSquare := by
        rw [← hsquare _ hyV.1, he, smul_smul, ← mul_inv_rev]
        exact hQ
      refine ⟨ψ.invFun 1 x, hU.mem_plaque_iff.2 ⟨(hψ₁f _ (hVU hyV)).1, ?_⟩, ψ.right_inv 1 x⟩
      rw [hψi, ← hEB _ (hψ₁f _ (hVU hyV)).1, ψ₁.left_inv]
      exact hyQ
  have hSU : ∀ y ∈ U.carrier, S.toFun 1 y ∈ U.carrier ∧
      (S.invFun 1 y ∈ U.carrier) := fun y hy => by
    by_cases hyV : y ∈ V.carrier
    · exact ⟨hVU (hSf y hyV).1, hVU (hSi y hyV).1⟩
    · have hn : y ∉ S.support := fun h => hyV (hSs h)
      exact ⟨(S.fixed 1 y hn).symm ▸ hy, (S.inv_fixed 1 hn).symm ▸ hy⟩
  refine ⟨ψ, V,
    { support := union_subset hψ₁s (hSs.trans hVU)
      side := fun x hx => ?_
      named := fun y hy => ?_
      leg := fun b r hr s hs hx => ?_
      line := fun b x hx hxL => ?_
      subset := hVU
      interior := hVint
      axis := fun x hx => ?_
      near_axis := fun x hx hxd => ?_
      field_centre := fun b hb => hcentre ▸ hfieldc b hb
      named_centre := fun y hy => hcentre ▸ hnamedc y hy
      square := ⟨κ * B, mul_pos hκ0 hB0, by rw [hVR, hB]; linarith, fun x => ?_⟩
      rays := ?_ }⟩
  · -- the sides
    obtain ⟨hy, g, hg, he⟩ := hψ₁i x hx
    obtain ⟨h1, h2⟩ := hU.line hl x hx
    obtain ⟨h1', h2'⟩ := hU.line hl _ hy
    rw [he] at h1' h2'
    simp only [Prod.smul_fst, smul_eq_mul, mul_eq_zero, hg.ne', false_or,
      mul_pos_iff_of_pos_left hg] at h1' h2'
    have e1 := h1'.trans h1.symm
    have e2 := h2'.trans h2.symm
    rw [hψ]
    by_cases hyV : ψ₁.invFun 1 x ∈ V.carrier
    · obtain ⟨hz, g', hg', he'⟩ := hSf _ hyV
      obtain ⟨i1, i2⟩ := hzero _ hyV
      obtain ⟨j1, j2⟩ := hzero _ hz
      rw [he'] at j1 j2
      simp only [Prod.smul_fst, smul_eq_mul, mul_eq_zero, hg'.ne', false_or,
        mul_pos_iff_of_pos_left hg'] at j1 j2
      exact ⟨(j1.symm.trans i1).trans e1, (j2.symm.trans i2).trans e2⟩
    · rw [S.fixed 1 _ fun h => hyV (hSs h)]
      exact ⟨e1, e2⟩
  · -- the named point
    have hpi : p ∈ ψ.toFun 1 '' (N.plaque c '' unitSquare) :=
      (himage p).2 ⟨hpV, by
        rw [hp0, smul_zero]
        exact ⟨⟨by simp, by simp⟩, by simp, by simp⟩⟩
    obtain ⟨z, hz, hze⟩ := hpi
    obtain ⟨hzU, -⟩ := hU.mem_plaque_iff.1 hz
    refine ⟨z, hz, ?_, hze ▸ hnamedc y hy⟩
    obtain ⟨hy1, g, hg, he⟩ := hψ₁i z hzU
    have hy0 : ψ₁.invFun 1 z = S.invFun 1 p := by rw [← hze, hψ, S.left_inv]
    obtain ⟨hq, g', -, hq'⟩ := hSi p hpV
    rw [hp0, smul_zero] at hq'
    have hdy : depth (ψ₁.invFun 1 z) = 1 := hy0 ▸ ((hzero _ hq).1).1 (by rw [hq']; rfl)
    have h0 := ((hU.line hl _ hy1).1).1 hdy
    rw [he, Prod.smul_fst, smul_eq_mul, mul_eq_zero] at h0
    exact ((hU.line hl z hzU).1).2 (h0.resolve_left hg.ne')
  · -- the leg
    have hxl : (N.strand r s).1 ∈ collarLine depth proj (X.bdryPt b) :=
      ⟨((hlegs.line b r hr).2 s hs).1.le, ((hlegs.line b r hr).2 s hs).2⟩
    have hb : N.kind c = .boundaryField b := by
      by_contra hb
      exact disjoint_left.1 (hU.lines b hb) hx hxl
    obtain ⟨a, ha, hray, hleg, hiff⟩ := hfield b hb
    obtain ⟨t, ht, hte⟩ := (onRay_iff (Or.inr rfl)).1 (hleg r hr s hs hx)
    have ha' : a ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
    obtain ⟨hy, g, hg, he⟩ := hψ₁i _ hx
    set y := ψ₁.invFun 1 (N.strand r s).1
    have hyr : U.rel y = (g * t) • (a, -1) := by rw [he, hte, smul_smul]
    have hgB : B ≤ g * t := by
      by_contra hlt
      have hyQ : B⁻¹ • U.rel y ∈ Plane.closedSquare := by
        rw [hyr, smul_smul, smul_mem_closedSquare_iff ha' (Or.inr rfl) (by positivity),
          inv_mul_le_iff₀ hB0, _root_.mul_one]
        exact (not_le.1 hlt).le
      have hxQ := (hEB _ hx).1 hyQ
      have h1 : t = 1 := le_antisymm
        ((smul_mem_closedSquare_iff ha' (Or.inr rfl) (by linarith)).1 (hte ▸ hxQ)) ht
      have hgB' : g • (a, (-1 : ℝ)) = B • (a, -1) := by
        have := hEQ _ hx hxQ
        rw [he, hte, h1, one_smul] at this
        exact this
      have := congrArg Prod.snd hgB'
      simp at this
      rw [h1, _root_.mul_one] at hlt
      exact hlt this.ge
    have hyF : F (B⁻¹ • U.rel y) = B⁻¹ • U.rel y := hfixF _ <| by
      rw [hyr]
      simpa [abs_of_pos (hB0.trans_le hgB)] using hgB
    have hyL : y ∈ collarLine depth proj (X.bdryPt b) := (hiff y hy).2
      ⟨B⁻¹ * (g * t), by positivity, by rw [hyF, hyr, smul_smul]⟩
    suffices hSy : S.toFun 1 y ∈ collarLine depth proj (X.bdryPt b) from hSy.2
    by_cases hyV : y ∈ V.carrier
    · obtain ⟨hz, g', hg', he'⟩ := hSf y hyV
      refine (hiff _ (hVU hz)).2 ⟨g' * (B⁻¹ * (g * t)), by positivity, ?_⟩
      have e1 := hVrel _ hz.1
      have e2 := hVrel y hyV.1
      rw [e2, hyF, e1, hyr] at he'
      refine smul_right_injective _ hB0.ne' (he'.trans ?_)
      simp only [smul_smul]
      congr 1
      ring
    · rwa [S.fixed 1 y fun h => hyV (hSs h)]
  · -- the line
    have hb : N.kind c = .boundaryField b := by
      by_contra hb
      exact disjoint_left.1 (hU.lines b hb) hx hxL
    obtain ⟨a, ha, hray, -, hiff⟩ := hfield b hb
    have ha' : a ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], ha.2⟩
    obtain ⟨t, ht, hte⟩ := (hiff x hx).1 hxL
    set y := S.invFun 1 x with hy
    have hyU : y ∈ U.carrier := (hSU x hx).2
    obtain ⟨t', ht', hye⟩ : ∃ t' : ℝ, 0 ≤ t' ∧ F (B⁻¹ • U.rel y) = t' • (a, -1) := by
      by_cases hxV : x ∈ V.carrier
      · obtain ⟨hyV, g, hg, he⟩ := hSi x hxV
        refine ⟨g * t, by positivity, ?_⟩
        rw [hVrel _ hyV.1, hVrel x hxV.1, hte] at he
        refine smul_right_injective _ hB0.ne' (he.trans ?_)
        simp only [smul_smul]
        congr 1
        ring
      · rw [hy, S.inv_fixed 1 fun h => hxV (hSs h)]
        exact ⟨t, ht, hte⟩
    rw [hψi, ← hy]
    obtain ⟨hzU, g, hg, hze⟩ := hψ₁f y hyU
    set z := ψ₁.toFun 1 y
    by_cases hzQ : U.rel z ∈ Plane.closedSquare
    · exact Or.inr ⟨c, hb, hU.mem_plaque_iff.2 ⟨hzU, hzQ⟩⟩
    have hyQ : B⁻¹ • U.rel y ∉ Plane.closedSquare := fun h => hzQ <| (hEB z hzU).1 <| by
      rwa [ψ₁.left_inv]
    have ht1 : 1 < t' := by
      by_contra hle
      exact hyQ ((hFm.square _).1 (hye ▸
        (smul_mem_closedSquare_iff ha' (Or.inr rfl) ht').2 (not_lt.1 hle)))
    have hfix : F (t' • (a, (-1 : ℝ))) = t' • (a, (-1 : ℝ)) := hFm.fixed _ <| Or.inr <| by
      simpa [abs_of_pos (one_pos.trans ht1)] using ht1.le
    have hyr : B⁻¹ • U.rel y = t' • (a, (-1 : ℝ)) :=
      hFm.left_inv.injective (hye.trans hfix.symm)
    have hzr : U.rel z = (g * B * t') • (a, (-1 : ℝ)) := by
      rw [hze, ← smul_inv_smul₀ hB0.ne' (U.rel y), hyr, smul_smul, smul_smul]
    have hz1 : 1 < g * B * t' := by
      by_contra hle
      exact hzQ (hzr ▸ (smul_mem_closedSquare_iff ha' (Or.inr rfl) (by positivity)).2
        (not_lt.1 hle))
    have hzL := hray z hzU ((onRay_iff (Or.inr rfl)).2 ⟨_, hz1.le, hzr⟩)
    refine (hN.shifted.2.2.2.1 b z hzL).imp id fun ⟨c', hc', hm⟩ => ⟨c', hc', hm⟩
  · -- the axis
    obtain ⟨h1, h2⟩ := hzero x hx
    exact ⟨h1.symm.trans sub_eq_zero, h2.symm.trans sub_pos⟩
  · -- over the diameter
    obtain ⟨hxV, hxQ⟩ := (himage x).1 hx
    obtain ⟨hb1, hb2⟩ := (hscale _).1 hxQ
    have hxK : proj x ∉ K := by
      rw [← (V.rel_spec hxV).2]
      refine hδK ?_
      rw [dist_zero_right]
      exact (max_le hb1 hb2).trans_lt hκB
    obtain ⟨hbd, -⟩ := hN.isCollar.2.2.2.2.mapsTo (show depth x ≤ 1 from hxd)
    obtain ⟨y, -, hye⟩ := hN.isCollar.2.2.2.2.surjOn
      (show ((proj x, 1) : X.carrier × ℝ) ∈ _ from ⟨hbd, right_mem_Icc.2 zero_le_one⟩)
    obtain ⟨e1, e2⟩ := Prod.mk_inj.1 hye
    exact ⟨y, by_contra fun hn => hxK ⟨y, ⟨e2, hn⟩, e1⟩, e2, e1.symm⟩
  · -- the square
    rw [himage, hscale]
    refine ⟨fun ⟨hx, h1, h2⟩ => ⟨hx.1, fun i => ?_⟩, fun ⟨hx, h⟩ => ?_⟩
    · fin_cases i
      exacts [h1, h2]
    · have h1 : |(V.rel x).1| ≤ κ * B := h 0
      have h2 : |(V.rel x).2| ≤ κ * B := h 1
      refine ⟨hshort x hx ?_, h1, h2⟩
      rw [Net.lenSq, ← sq_abs (V.rel x).1, ← sq_abs (V.rel x).2]
      have hκB2 : κ * B ≤ 1 := by rw [hB]; linarith
      nlinarith [abs_nonneg (V.rel x).1, abs_nonneg (V.rel x).2]
  · -- the rays
    obtain ⟨n, a, o, hn, hedge, hao, hinj, hrays⟩ := hU.rays
    choose t l hl' ht0 ht1 using fun j => exists_angle (a j) (o j) (hao j).2
    refine ⟨n, t, hn, hedge, injective_angles (fun j => (hao j).2) hl' ht0 ht1 hinj,
      fun x hxV hxQ => ?_⟩
    obtain ⟨hyV, g, hg, he⟩ := hSi x hxV
    set y := S.invFun 1 x
    obtain ⟨hzU, g', hg', he'⟩ := hψ₁f y (hVU hyV)
    set z := ψ₁.toFun 1 y
    have hzp : z ∉ N.plaque c '' unitSquare := fun h => hxQ ⟨z, h, by
      rw [hψ, ψ₁.left_inv, S.right_inv]⟩
    have hzQ : U.rel z ∉ Plane.closedSquare := fun h => hzp (hU.mem_plaque_iff.2 ⟨hzU, h⟩)
    have hyQ : B⁻¹ • U.rel y ∉ Plane.closedSquare := fun h => hzQ <| (hEB z hzU).1 <| by
      rwa [ψ₁.left_inv]
    have hone : ∀ j, (∃ ρ, V.coord x = Net.polar V.centre ρ (t j) ∧ 0 ≤ ρ) ↔
        OnRay (a j) (o j) (U.rel z) := fun j => by
      obtain ⟨hja, hjo⟩ := hao j
      have hpol := coord_eq_polar_iff (V := V) (x := x) (ht0 j) (ht1 j)
      rw [onRay_iff hjo]
      constructor
      · rintro ⟨ρ, hρ, hρ0⟩
        have hs : 0 ≤ B⁻¹ * (g * (ρ * l j)) :=
          mul_nonneg (inv_pos.2 hB0).le (mul_nonneg hg.le (mul_nonneg hρ0 (hl' j).le))
        have hFy : F (B⁻¹ • U.rel y) = (B⁻¹ * (g * (ρ * l j))) • (a j, o j) := by
          refine smul_right_injective _ hB0.ne' ?_
          show B • F (B⁻¹ • U.rel y) = B • _
          rw [← hVrel y hyV.1, he, (hpol ρ).1 hρ, smul_smul, smul_smul,
            mul_inv_cancel_left₀ hB0.ne']
        set s := B⁻¹ * (g * (ρ * l j))
        have hs1 : 1 < s := by
          by_contra hle
          exact hyQ ((hFm.square _).1 (hFy ▸
            (smul_mem_closedSquare_iff hja hjo hs).2 (not_lt.1 hle)))
        have hfix : F (s • (a j, o j)) = s • (a j, o j) := hFm.fixed _ <| Or.inr <| by
          rcases hjo with h | h <;> simp [h, abs_of_pos (one_pos.trans hs1), hs1.le]
        have hyr := hFm.left_inv.injective (hFy.trans hfix.symm)
        refine ⟨g' * B * s, not_lt.1 fun hlt => hzQ ?_, ?_⟩
        · rw [he', ← smul_inv_smul₀ hB0.ne' (U.rel y), hyr, smul_smul, smul_smul]
          exact (smul_mem_closedSquare_iff hja hjo (by positivity)).2 hlt.le
        · rw [he', ← smul_inv_smul₀ hB0.ne' (U.rel y), hyr, smul_smul, smul_smul]
      · rintro ⟨s, hs, hse⟩
        have hyr : U.rel y = (g'⁻¹ * s) • (a j, o j) := by
          rw [← inv_smul_smul₀ hg'.ne' (U.rel y), ← he', hse, smul_smul]
        have hs0 : 0 ≤ g'⁻¹ * s := mul_nonneg (inv_pos.2 hg').le (by linarith)
        have hbig : B ≤ g'⁻¹ * s := not_lt.1 fun hlt => hyQ <| by
          rw [hyr, smul_smul]
          refine (smul_mem_closedSquare_iff hja hjo (by positivity)).2 ?_
          rw [inv_mul_le_iff₀ hB0, _root_.mul_one]
          exact hlt.le
        have hFy : F (B⁻¹ • U.rel y) = B⁻¹ • U.rel y := hfixF _ <| by
          rw [hyr]
          rcases hjo with h | h <;> simp [h, abs_of_nonneg hs0, hbig]
        refine ⟨g⁻¹ * (g'⁻¹ * s) / l j, (hpol _).2 ?_,
          div_nonneg (mul_nonneg (inv_pos.2 hg).le hs0) (hl' j).le⟩
        rw [div_mul_cancel₀ _ (hl' j).ne', ← smul_smul, ← hyr,
          ← smul_inv_smul₀ hB0.ne' (U.rel y), ← hFy, ← hVrel y hyV.1, he, inv_smul_smul₀ hg.ne']
    rw [exists_congr hone, ← hrays z hzU hzp]
    refine ⟨fun ⟨w, hw, e⟩ => ?_, fun h => ⟨z, h, by rw [hψ, ψ₁.left_inv, S.right_inv]⟩⟩
    have : ψ.invFun 1 x = w := e ▸ ψ.left_inv 1 w
    rw [hψi] at this
    exact (show w = z from this.symm) ▸ hw

end IsCouponChart

end DefectTQFT.FRS.Network

end
