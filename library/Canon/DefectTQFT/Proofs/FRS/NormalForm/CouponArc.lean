/-
Straightening the line of a boundary field inside its coupon.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.CouponChart
import Canon.DefectTQFT.Proofs.FRS.NormalForm.DiscMoves
import Canon.DefectTQFT.Proofs.FRS.NormalForm.SquareCentring
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.CollarMap

/-!
# The line of a field in its coupon

In the disc around the coupon of a boundary field the line of the collar over the insertion runs
from the axis through a slightly larger square to the ray of the leg, so a move of that square
makes it a half line from the centre.

## Main results

* `DefectTQFT.FRS.Network.IsCouponChart.exists_centring_field`: the move.
* `DefectTQFT.FRS.Network.IsCouponChart.exists_centring_vertex`: the move at a named vertex.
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

/-- A ray beyond the square consists of the multiples from `1` of the point it starts at. -/
theorem onRay_iff {a o : ℝ} (ho : o = 1 ∨ o = -1) {q : ℝ × ℝ} :
    OnRay a o q ↔ ∃ s : ℝ, 1 ≤ s ∧ q = s • (a, o) := by
  have hoo : o * o = 1 := by rcases ho with rfl | rfl <;> norm_num
  refine ⟨fun ⟨h1, h2⟩ => ⟨q.2 * o, h1, Prod.ext ?_ ?_⟩, ?_⟩
  · simp only [Prod.smul_fst, smul_eq_mul]
    linear_combination h2
  · simp only [Prod.smul_snd, smul_eq_mul]
    linear_combination -q.2 * hoo
  · rintro ⟨s, hs, rfl⟩
    have e : s * o * o = s := by linear_combination s * hoo
    refine ⟨by simpa [e] using hs, ?_⟩
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination -(a * s) * hoo

variable {c : Fin N.graph.coupons} {U : Net.Disc X.carrier}

namespace IsCouponChart

variable (hU : N.IsCouponChart W depth proj c U)
include hU

/-- The radius of the disc stays off the boundary. -/
theorem radius_lt_centre : U.radius < U.centre 0 := U.radius_lt_centre hU.interior

/-- A square of side less than `4` about the centre lies in the open disc. -/
theorem point_spec {B : ℝ} (hB : B ≤ 2) {q : ℝ × ℝ} (h1 : |q.1| ≤ B) (h2 : |q.2| ≤ B) :
    U.point q ∈ U.openPart ∧ U.rel (U.point q) = q := by
  have hl : Net.lenSq q < U.radius ^ 2 := by
    rw [hU.radius, Net.lenSq, ← sq_abs q.1, ← sq_abs q.2]
    nlinarith [abs_nonneg q.1, abs_nonneg q.2]
  obtain ⟨h, h'⟩ := U.point_spec hU.radius_lt_centre hl.le
  exact ⟨(U.mem_openPart_iff h).2 (by rwa [h']), h'⟩

/-- The points of depth `1` over which a field lies are on its coupon, hence on the axis. -/
theorem exists_axis_point (hN : N.IsSettled D depth proj W)
    (hlegs : N.HasStraightLegs depth proj) {b : X.Bdry} (hb : N.kind c = .boundaryField b)
    {x : X.carrier} (hx : x ∈ collarLine depth proj (X.bdryPt b)) (hd : depth x = 1) :
    x ∈ U.carrier ∧ ∃ v ∈ Icc (-1 : ℝ) 1, U.rel x = (0, v) := by
  have hsq : x ∈ N.plaque c '' unitSquare := by
    rcases hN.shifted.2.2.2.1 b x hx with ⟨r, hr, s, hs, e⟩ | ⟨c', hc', h⟩
    · have e' : (N.strand r s).1 = x := e
      exact absurd (e' ▸ ((hlegs.line b r hr).2 s hs).1) hd.not_lt
    · obtain rfl : c' = c := (hN.boundaryField b).unique hc' hb
      exact h
  obtain ⟨hxs, hxQ⟩ := (hU.square x).1 hsq
  have hxU : x ∈ U.carrier := by
    have hp := hU.point_spec (B := 1) (by norm_num) (abs_le.2 hxQ.1) (abs_le.2 hxQ.2)
    have e : U.point (U.rel x) = x := by
      refine (show U.coord.symm (U.centre + !₂[(U.rel x).1, (U.rel x).2]) = x from ?_)
      rw [show U.centre + !₂[(U.rel x).1, (U.rel x).2] = U.coord x by
        ext i
        fin_cases i <;> simp [Net.Disc.rel]]
      exact U.coord.left_inv (U.coord_source.symm ▸ hxs)
    exact e ▸ U.openPart_subset_carrier hp.1
  have h0 := ((hU.line (Or.inl ⟨b, hb⟩) x hxU).1).1 hd
  exact ⟨hxU, (U.rel x).2, hxQ.2, Prod.ext h0 rfl⟩

omit hU in
/-- Scaled down by `B`, the square of half side `B` is the unit one. -/
private theorem scaled_mem {B : ℝ} (hB : 1 < B) {q : ℝ × ℝ} :
    B⁻¹ • q ∈ Plane.closedSquare ↔ |q.1| ≤ B ∧ |q.2| ≤ B := by
  have h0 : (0 : ℝ) < B := one_pos.trans hB
  have e : ∀ t : ℝ, B⁻¹ * t ∈ Icc (-1 : ℝ) 1 ↔ |t| ≤ B := fun t => by
    rw [mem_Icc, ← abs_le, abs_mul, abs_inv, abs_of_pos h0, inv_mul_le_iff₀ h0, _root_.mul_one]
  exact and_congr (e q.1) (e q.2)

/-- **The line of a field becomes a half line.**  A move of the square of half side `B` takes the
point over the insertion to the centre and the line to the half line of the leg. -/
theorem exists_centring_field (hN : N.IsSettled D depth proj W)
    (hlegs : N.HasStraightLegs depth proj) {b : X.Bdry} (hb : N.kind c = .boundaryField b)
    {B : ℝ} (hB : 1 < B) (hB2 : B ≤ 2) :
    ∃ F G : ℝ × ℝ → ℝ × ℝ, Plane.IsSquareMove F G ∧
      (∃ v ∈ Icc (-1 : ℝ) 1, proj (U.point (0, v)) = X.bdryPt b ∧ F (B⁻¹ • (0, v)) = 0) ∧
      ∃ a ∈ Ioo (0 : ℝ) 1,
        (∀ x ∈ U.carrier, OnRay a (-1) (U.rel x) → x ∈ collarLine depth proj (X.bdryPt b)) ∧
        (∀ r, N.IsBoundaryLeg b r → ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ U.carrier →
          OnRay a (-1) (U.rel (N.strand r s).1)) ∧
        ∀ x ∈ U.carrier, x ∈ collarLine depth proj (X.bdryPt b) ↔
          ∃ s : ℝ, 0 ≤ s ∧ F (B⁻¹ • U.rel x) = s • (a, -1) := by
  have hl : N.IsLineCoupon c := Or.inl ⟨b, hb⟩
  have hB0 : (0 : ℝ) < B := one_pos.trans hB
  obtain ⟨a, ha, hray, hcov, hleg⟩ := hU.field b hb
  obtain ⟨η, Ψ, hΨ⟩ := exists_isCollarMap X.orientation hN.isCollar (X.bdryPt_boundary b)
  set L : ℝ → X.carrier := fun τ => Ψ !₂[τ, 0]
  have hbox : ∀ τ ∈ Ioc (0 : ℝ) 1, (!₂[τ, 0] : Net.Plane) ∈ collarBox η := fun τ hτ =>
    ⟨hτ, by simp [hΨ.pos]⟩
  have hLd : ∀ τ ∈ Ioc (0 : ℝ) 1, depth (L τ) = τ := fun τ hτ => hΨ.depth_eq _ (hbox τ hτ)
  have hLm : ∀ τ ∈ Ioc (0 : ℝ) 1, L τ ∈ collarLine depth proj (X.bdryPt b) := fun τ hτ =>
    ⟨(hLd τ hτ).trans_le hτ.2, hΨ.proj_line _ (hbox τ hτ) rfl⟩
  have hback : ∀ x ∈ collarLine depth proj (X.bdryPt b), 0 < depth x → x = L (depth x) :=
    fun x hx h0 => by
    obtain ⟨u, -, e, hu⟩ := hΨ.mem.self_of_nhds x h0 hx.1 hx.2
    rwa [hu rfl] at e
  have hLs : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ L (Ioc 0 1) := by
    have h1 : ContDiff ℝ ∞ fun τ : ℝ => (!₂[τ, 0] : Net.Plane) := by
      refine contDiff_euclidean.2 fun i => ?_
      fin_cases i
      exacts [contDiff_id, contDiff_const]
    exact hΨ.drawing.smooth.comp h1.contMDiff.contMDiffOn hbox
  -- the point of the axis
  have h1I : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := right_mem_Ioc.2 one_pos
  obtain ⟨hpU, v, hv, hpv⟩ := hU.exists_axis_point hN hlegs hb (hLm 1 h1I) (hLd 1 h1I)
  -- the point on the bottom of the larger square
  set q₁ : ℝ × ℝ := B • (a, -1) with hq₁
  have hq₁B : |q₁.1| ≤ B ∧ |q₁.2| ≤ B := by
    constructor <;> simp only [hq₁, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul,
      abs_of_pos hB0, abs_neg, abs_one, _root_.mul_one, le_refl]
    exact mul_le_of_le_one_right hB0.le (abs_le.2 ⟨by linarith [ha.1], ha.2.le⟩)
  obtain ⟨hxb, hxbr⟩ := hU.point_spec hB2 hq₁B.1 hq₁B.2
  set xb := U.point q₁
  have hxbU := U.openPart_subset_carrier hxb
  have hxbL : xb ∈ collarLine depth proj (X.bdryPt b) :=
    hray xb hxbU ((onRay_iff (Or.inr rfl)).2 ⟨B, hB.le, hxbr⟩)
  set τ₁ := depth xb
  have hτ₁ : τ₁ ∈ Ioo (1 / 2 : ℝ) 1 := by
    refine ⟨hU.half hl xb hxbU, ((hU.line hl xb hxbU).2).2 ?_⟩
    rw [hxbr, hq₁]
    exact mul_pos hB0 ha.1
  have hτ₁I : τ₁ ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hτ₁.1], hτ₁.2.le⟩
  have hLτ₁ : L τ₁ = xb := (hback xb hxbL hτ₁I.1).symm
  -- inside and outside of the larger square
  set O : Set X.carrier := U.openPart ∩ U.rel ⁻¹' (Ioo (-B) B ×ˢ Ioo (-B) B)
  have hO : IsOpen O := (U.continuousOn_rel.mono U.openPart_subset_carrier).isOpen_inter_preimage
    U.isOpen_openPart (isOpen_Ioo.prod isOpen_Ioo)
  set K : Set X.carrier := U.point '' (Icc (-B) B ×ˢ Icc (-B) B)
  have hK : IsClosed K := by
    refine ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn fun q hq => ?_).isClosed
    refine (U.contMDiffAt_point hU.radius_lt_centre ?_).continuousAt.continuousWithinAt
    obtain ⟨h, h'⟩ := hU.point_spec hB2 (abs_le.2 hq.1) (abs_le.2 hq.2)
    have := (U.mem_openPart_iff (U.openPart_subset_carrier h)).1 h
    rwa [h'] at this
  have hKU : ∀ x ∈ U.carrier, |(U.rel x).1| ≤ B → |(U.rel x).2| ≤ B → x ∈ K :=
    fun x hx h1 h2 => ⟨U.rel x, ⟨abs_le.1 h1, abs_le.1 h2⟩, (U.rel_spec hx).2⟩
  have hKm : ∀ x ∈ K, x ∈ U.openPart ∧ |(U.rel x).1| ≤ B ∧ |(U.rel x).2| ≤ B := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨h, h'⟩ := hU.point_spec hB2 (abs_le.2 hq.1) (abs_le.2 hq.2)
    exact ⟨h, h'.symm ▸ abs_le.2 hq.1, h'.symm ▸ abs_le.2 hq.2⟩
  have hOK : O ⊆ K := fun x hx => hKU x (U.openPart_subset_carrier hx.1)
    (abs_lt.2 hx.2.1).le (abs_lt.2 hx.2.2).le
  have hedge : ∀ τ ∈ Ioc (0 : ℝ) 1, L τ ∈ K → L τ ∉ O → τ = τ₁ := by
    intro τ hτ hK' hO'
    obtain ⟨ho, h1, h2⟩ := hKm _ hK'
    have hedge' : |(U.rel (L τ)).1| = B ∨ |(U.rel (L τ)).2| = B := by
      by_contra hn
      rw [not_or] at hn
      exact hO' ⟨ho, abs_lt.1 (lt_of_le_of_ne h1 hn.1), abs_lt.1 (lt_of_le_of_ne h2 hn.2)⟩
    have hoU := U.openPart_subset_carrier ho
    rcases hcov _ hoU (hLm τ hτ) with hsq | hon
    · obtain ⟨-, hQ⟩ := (hU.square _).1 hsq
      exact absurd hedge' (by
        rintro (h | h) <;> linarith [abs_le.2 hQ.1, abs_le.2 hQ.2])
    obtain ⟨s, hs, hse⟩ := (onRay_iff (Or.inr rfl)).1 hon
    have hsB : s = B := by
      rw [hse] at h2 hedge'
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_neg, abs_one,
        _root_.mul_one, abs_of_pos (one_pos.trans_le hs), abs_of_pos ha.1] at h2 hedge'
      rcases hedge' with h | h
      · nlinarith [ha.2]
      · exact h
    rw [← hLd τ hτ]
    refine congrArg depth ?_
    rw [← (U.rel_spec hoU).2, hse, hsB]
  have hside : ∀ J : Set ℝ, _root_.IsPreconnected J → J ⊆ Ioc 0 1 → τ₁ ∉ J →
      (∀ τ ∈ J, L τ ∈ O) ∨ ∀ τ ∈ J, L τ ∉ K := fun J hJ hJI hJ1 => by
    rcases (hJ.image L (hLs.continuousOn.mono hJI)).subset_or_subset hO hK.isOpen_compl
      (disjoint_left.2 fun x hx hx' => hx' (hOK hx))
      (by
        rintro _ ⟨τ, hτ, rfl⟩
        by_cases h : L τ ∈ K
        · exact Or.inl (by_contra fun hn => hJ1 (hedge τ (hJI hτ) h hn ▸ hτ))
        · exact Or.inr h) with h | h
    · exact Or.inl fun τ hτ => h (mem_image_of_mem L hτ)
    · exact Or.inr fun τ hτ => h (mem_image_of_mem L hτ)
  have hinside : ∀ τ ∈ Ioc τ₁ 1, L τ ∈ O := by
    refine (hside _ isPreconnected_Ioc (fun τ h => ⟨hτ₁I.1.trans h.1, h.2⟩)
      fun h => lt_irrefl _ h.1).resolve_right fun h => h 1 ⟨hτ₁.2, le_rfl⟩ ?_
    refine hKU _ hpU ?_ ?_ <;> rw [hpv]
    · simpa using hB0.le
    · exact (abs_le.2 hv).trans hB.le
  have houtside : ∀ τ ∈ Ioo 0 τ₁, L τ ∉ K := by
    refine (hside _ isPreconnected_Ioo (fun τ h => ⟨h.1, h.2.le.trans hτ₁I.2⟩)
      fun h => lt_irrefl _ h.2).resolve_left fun h => ?_
    have hh := h (1 / 4) ⟨by norm_num, by linarith [hτ₁.1]⟩
    have := hU.half hl _ (U.openPart_subset_carrier hh.1)
    rw [hLd _ ⟨by norm_num, by norm_num⟩] at this
    norm_num at this
  -- the arc
  set τ : ℝ → ℝ := fun t => 1 - t * (1 - τ₁)
  set γ : ℝ → ℝ × ℝ := fun t => B⁻¹ • U.rel (L (τ t)) with hγ
  have hτI : ∀ t ∈ Icc (0 : ℝ) 1, τ t ∈ Icc τ₁ 1 := fun t ht => by
    constructor <;> simp only [τ] <;> nlinarith [ht.1, ht.2, hτ₁.2]
  have hτI' : ∀ t ∈ Icc (0 : ℝ) 1, τ t ∈ Ioc (0 : ℝ) 1 := fun t ht =>
    ⟨hτ₁I.1.trans_le (hτI t ht).1, (hτI t ht).2⟩
  have hτK : ∀ t ∈ Icc (0 : ℝ) 1, L (τ t) ∈ K := fun t ht => by
    rcases (hτI t ht).1.eq_or_lt with e | h
    · rw [← e, hLτ₁]
      exact ⟨q₁, ⟨abs_le.1 hq₁B.1, abs_le.1 hq₁B.2⟩, rfl⟩
    · exact hOK (hinside _ ⟨h, (hτI t ht).2⟩)
  have hτc : ∀ t ∈ Icc (0 : ℝ) 1, L (τ t) ∈ U.carrier := fun t ht =>
    U.openPart_subset_carrier (hKm _ (hτK t ht)).1
  have hγs : ContDiffOn ℝ ∞ γ (Icc 0 1) := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun t => U.rel (L (τ t))) (Icc 0 1) :=
      U.contMDiffOn_rel.comp (hLs.comp
        (contDiff_const.sub (contDiff_id.mul contDiff_const)).contMDiff.contMDiffOn hτI')
        fun t ht => (hτc t ht).1
    exact (contMDiffOn_iff_contDiffOn.1 h1).const_smul B⁻¹
  have hτd : ∀ t, HasDerivAt τ (-(1 - τ₁)) t := fun t => by
    simpa [τ] using ((hasDerivAt_id t).mul_const (1 - τ₁)).const_sub 1
  -- depth in the coordinates
  set f : ℝ × ℝ → ℝ := fun q => depth (U.point q)
  have hfd : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ f (U.rel (L (τ t)))
      (B • derivWithin γ (Icc 0 1) t) = -(1 - τ₁) ∧ DifferentiableAt ℝ f (U.rel (L (τ t))) := by
    intro t ht
    have hlen := (U.mem_openPart_iff (hτc t ht)).1 (hKm _ (hτK t ht)).1
    have hf : DifferentiableAt ℝ f (U.rel (L (τ t))) :=
      (contMDiffAt_iff_contDiffAt.1 ((hN.isCollar.1.contMDiff.contMDiffAt).comp _
        (U.contMDiffAt_point hU.radius_lt_centre hlen))).differentiableAt (by simp)
    refine ⟨?_, hf⟩
    have e : ∀ s, B • γ s = U.rel (L (τ s)) := fun s => by
      rw [hγ]
      exact smul_inv_smul₀ hB0.ne' _
    have h1 : HasDerivWithinAt (fun s => f (B • γ s)) (fderiv ℝ f (U.rel (L (τ t)))
        (B • derivWithin γ (Icc 0 1) t)) (Icc 0 1) t :=
      hf.hasFDerivAt.comp_hasDerivWithinAt_of_eq t
        ((hγs.differentiableOn (by simp) t ht).hasDerivWithinAt.const_smul B) (e t).symm
    have h2 : HasDerivWithinAt (fun s => f (B • γ s)) (-(1 - τ₁)) (Icc 0 1) t := by
      refine (hτd t).hasDerivWithinAt.congr (fun s hs => ?_) ?_ <;> rw [e]
      · exact (congrArg depth (U.rel_spec (hτc s hs)).2).trans (hLd _ (hτI' s hs))
      · exact (congrArg depth (U.rel_spec (hτc t ht)).2).trans (hLd _ (hτI' t ht))
    exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ h1 h2
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin γ (Icc 0 1) t ≠ 0 := fun t ht h0 => by
    have := (hfd t ht).1
    rw [h0, smul_zero, map_zero] at this
    linarith [hτ₁.2]
  have hτ0 : L (τ 0) = L 1 := by simp [τ]
  have hτ1 : L (τ 1) = xb := by rw [show τ 1 = τ₁ by simp [τ], hLτ₁]
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hvB : v / B ∈ Ioo (-1 : ℝ) 1 := by
    constructor
    · rw [lt_div_iff₀ hB0]; linarith [hv.1]
    · rw [div_lt_iff₀ hB0]; linarith [hv.2]
  have hγ0 : γ 0 = (0, v / B) := by simp [hγ, hτ0, hpv, div_eq_inv_mul]
  have hγ1 : γ 1 = (a, -1) := by
    simp only [hγ, hτ1, hxbr, hq₁, inv_smul_smul₀ hB0.ne']
  have htr : (derivWithin γ (Icc 0 1) 0).1 ≠ 0 := fun h0 => by
    obtain ⟨h, hf⟩ := hfd 0 h01
    rw [hτ0, hpv] at h hf
    have hvert : fderiv ℝ f (0, v) (0, 1) = 0 := by
      have h1 := hf.hasFDerivAt.comp_hasDerivAt v
        ((hasDerivAt_const v (0 : ℝ)).prodMk (hasDerivAt_id v))
      refine h1.unique ((hasDerivAt_const v (1 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [Ioo_mem_nhds (show -(2 : ℝ) < v by linarith [hv.1])
        (show v < 2 by linarith [hv.2])] with s hs
      obtain ⟨hm, hm'⟩ := hU.point_spec le_rfl (q := (0, s)) (by simp) (abs_lt.2 hs).le
      exact ((hU.line hl _ (U.openPart_subset_carrier hm)).1).2 (congrArg Prod.fst hm')
    rw [show B • derivWithin γ (Icc 0 1) 0 = (B * (derivWithin γ (Icc 0 1) 0).2) • ((0, 1) : ℝ × ℝ)
      from Prod.ext (by simp [h0]) (by simp), map_smul, hvert, smul_zero] at h
    linarith [hτ₁.2]
  have hinj : InjOn γ (Icc 0 1) := fun s hs t ht e => by
    have e' : L (τ s) = L (τ t) := by
      rw [← (U.rel_spec (hτc s hs)).2, ← (U.rel_spec (hτc t ht)).2]
      exact congrArg U.point (smul_right_injective _ (inv_ne_zero hB0.ne') e)
    have := congrArg depth e'
    rw [hLd _ (hτI' s hs), hLd _ (hτI' t ht)] at this
    simp only [τ, sub_right_inj, mul_eq_mul_right_iff] at this
    exact this.resolve_right (by linarith [hτ₁.2])
  have hin : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := fun t ht => by
    have h1 : τ t ∈ Ioo τ₁ 1 := by
      constructor <;> simp only [τ] <;> nlinarith [ht.1, ht.2, hτ₁.2]
    obtain ⟨ho, hu, hv'⟩ := hinside _ ⟨h1.1, h1.2.le⟩
    have hpos : 0 < (U.rel (L (τ t))).1 := ((hU.line hl _ (U.openPart_subset_carrier ho)).2).1 (by
      rw [hLd _ (hτI' t (Ioo_subset_Icc_self ht))]
      exact h1.2)
    have hiff : ∀ x : ℝ, x ∈ Ioo (-B) B → B⁻¹ * x ∈ Ioo (-1 : ℝ) 1 := fun x hx => by
      constructor
      · rw [← div_eq_inv_mul, lt_div_iff₀ hB0]; linarith [hx.1]
      · rw [← div_eq_inv_mul, div_lt_iff₀ hB0]; linarith [hx.2]
    exact ⟨⟨mul_pos (inv_pos.2 hB0) hpos, (hiff _ hu).2⟩, hiff _ hv'⟩
  have hend : ∀ᶠ t in 𝓝[Icc 0 1] (1 : ℝ), (γ t).1 = a * -(γ t).2 := by
    have hc : ContinuousWithinAt (fun t => (γ t).2) (Icc 0 1) 1 :=
      (continuous_snd.comp_continuousOn hγs.continuousOn) 1 (right_mem_Icc.2 zero_le_one)
    have h := hc.tendsto
    simp only [hγ1] at h
    filter_upwards [h.eventually (gt_mem_nhds (show (-1 : ℝ) < -B⁻¹ by
      rw [neg_lt_neg_iff]; exact inv_lt_one_of_one_lt₀ hB)), self_mem_nhdsWithin] with t ht htI
    have hout : L (τ t) ∉ N.plaque c '' unitSquare := fun hsq => by
      have h2 := ((hU.square _).1 hsq).2.2.1
      simp only [hγ, Prod.smul_snd, smul_eq_mul] at ht
      have := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hB0).le
      linarith
    obtain ⟨-, hon⟩ := (hcov _ (hτc t htI) (hLm _ (hτI' t htI))).resolve_left hout
    simp only [hγ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hon]
    ring
  obtain ⟨F, G, hFm, hF0, hFγ⟩ := Plane.exists_centring_arc hvB ha hγs
    (fun t ht => by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      exact hne t (Ioo_subset_Icc_self ht))
    htr hinj hin hγ0 hγ1 hend
  have hp : U.point (0, v) = L 1 := by rw [← hpv, (U.rel_spec hpU).2]
  refine ⟨F, G, hFm, ⟨v, hv, hp ▸ (hLm 1 h1I).2, ?_⟩, a, ha, hray, hleg,
    fun x hx => ⟨fun hxL => ?_, ?_⟩⟩
  · simpa [div_eq_inv_mul] using hF0
  · by_cases hQ : B⁻¹ • U.rel x ∈ Plane.closedSquare
    · obtain ⟨h1, h2⟩ := (scaled_mem hB).1 hQ
      have hd : depth x ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hU.half hl x hx], hxL.1⟩
      have hxe := hback x hxL hd.1
      have hge : τ₁ ≤ depth x := not_lt.1 fun hlt =>
        houtside _ ⟨hd.1, hlt⟩ (hxe ▸ hKU x hx h1 h2)
      have h11 : 0 < 1 - τ₁ := by linarith [hτ₁.2]
      have hm : B⁻¹ • U.rel x ∈ γ '' Icc 0 1 := by
        refine ⟨(1 - depth x) / (1 - τ₁), ⟨div_nonneg (by linarith [hd.2]) h11.le,
          (div_le_one h11).2 (by linarith)⟩, ?_⟩
        simp only [hγ, τ, div_mul_cancel₀ _ h11.ne', sub_sub_cancel, ← hxe]
      have hm' := mem_image_of_mem F hm
      rw [hFγ] at hm'
      obtain ⟨s, hs, e⟩ := hm'
      exact ⟨s, hs.1, e.symm.trans (Prod.ext (by simp) (by simp))⟩
    · rcases hcov x hx hxL with hsq | hon
      · exfalso
        refine hQ ((scaled_mem hB).2 ?_)
        obtain ⟨-, hh⟩ := (hU.square x).1 hsq
        exact ⟨(abs_le.2 hh.1).trans hB.le, (abs_le.2 hh.2).trans hB.le⟩
      obtain ⟨s, hs, hse⟩ := (onRay_iff (Or.inr rfl)).1 hon
      have hsB : B ≤ s := not_lt.1 fun hlt => hQ <| (scaled_mem hB).2 <| by
        rw [hse]
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_neg, abs_one,
          _root_.mul_one, abs_of_pos (one_pos.trans_le hs), abs_of_pos ha.1]
        exact ⟨by nlinarith [ha.2], hlt.le⟩
      refine ⟨B⁻¹ * s, mul_nonneg (inv_pos.2 hB0).le (by linarith), ?_⟩
      rw [hFm.fixed, hse, smul_smul]
      refine Or.inr ?_
      rw [hse]
      simp only [Prod.smul_snd, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hB0, abs_neg, abs_one,
        _root_.mul_one, abs_of_pos (one_pos.trans_le hs)]
      rw [le_inv_mul_iff₀ hB0]
      simpa using hsB
  · rintro ⟨s, hs, e⟩
    by_cases h1 : s ≤ 1
    · have hm : s • (a, (-1 : ℝ)) ∈ F '' (γ '' Icc 0 1) := by
        rw [hFγ]
        exact ⟨s, ⟨hs, h1⟩, Prod.ext (by simp) (by simp)⟩
      obtain ⟨_, ⟨t, ht, rfl⟩, e'⟩ := hm
      have e'' : U.rel (L (τ t)) = U.rel x :=
        smul_right_injective _ (inv_ne_zero hB0.ne') (hFm.left_inv.injective (e'.trans e.symm))
      rw [← (U.rel_spec hx).2, ← e'', (U.rel_spec (hτc t ht)).2]
      exact hLm _ (hτI' t ht)
    · rw [not_le] at h1
      have hfix : F (s • (a, (-1 : ℝ))) = s • (a, (-1 : ℝ)) := hFm.fixed _ <| Or.inr <| by
        simpa [abs_of_pos (one_pos.trans h1)] using h1.le
      have e' : B⁻¹ • U.rel x = s • (a, (-1 : ℝ)) :=
        hFm.left_inv.injective (e.trans hfix.symm)
      refine hray x hx ((onRay_iff (Or.inr rfl)).2 ⟨B * s, by nlinarith, ?_⟩)
      rw [← smul_smul, ← e', smul_inv_smul₀ hB0.ne']

/-- **The named point of a vertex becomes the centre.** -/
theorem exists_centring_vertex (hN : N.IsSettled D depth proj W) {y}
    (hy : N.kind c = .boundaryVertex y) {B : ℝ} (hB : 1 < B) :
    ∃ F G : ℝ × ℝ → ℝ × ℝ, Plane.IsSquareMove F G ∧
      ∃ v ∈ Icc (-1 : ℝ) 1, proj (U.point (0, v)) = y.1 ∧ F (B⁻¹ • (0, v)) = 0 := by
  have hl : N.IsLineCoupon c := Or.inr ⟨y, hy⟩
  obtain ⟨x₀, hx₀, hc₀, hnamed⟩ := hN.shifted.2.2.1 c hl.symm
  obtain ⟨t, ht, hp⟩ := hnamed y hy
  have hq : ((x₀, t) : ℝ × ℝ) ∈ unitSquare := ⟨Ioo_subset_Icc_self hx₀, ht⟩
  have hd : depth (N.plaque c (x₀, t)) = 1 := (hc₀ _ hq).1.2 rfl
  obtain ⟨hxs, hxQ⟩ := (hU.square _).1 (mem_image_of_mem _ hq)
  obtain ⟨hin, hrel⟩ :=
    hU.point_spec (B := 1) (by norm_num) (abs_le.2 hxQ.1) (abs_le.2 hxQ.2)
  have e : U.point (U.rel (N.plaque c (x₀, t))) = N.plaque c (x₀, t) := by
    refine (show U.coord.symm (U.centre + !₂[(U.rel (N.plaque c (x₀, t))).1,
      (U.rel (N.plaque c (x₀, t))).2]) = N.plaque c (x₀, t) from ?_)
    rw [show U.centre + !₂[(U.rel (N.plaque c (x₀, t))).1, (U.rel (N.plaque c (x₀, t))).2] =
      U.coord (N.plaque c (x₀, t)) by
        ext i
        fin_cases i <;> simp [Net.Disc.rel]]
    exact U.coord.left_inv (U.coord_source.symm ▸ hxs)
  have h0 := ((hU.line hl _ (U.openPart_subset_carrier hin)).1).1 (e.symm ▸ hd)
  rw [hrel] at h0
  set v := (U.rel (N.plaque c (x₀, t))).2
  have hB0 : (0 : ℝ) < B := one_pos.trans hB
  have hvB : v / B ∈ Ioo (-1 : ℝ) 1 := by
    constructor
    · rw [lt_div_iff₀ hB0]; linarith [hxQ.2.1]
    · rw [div_lt_iff₀ hB0]; linarith [hxQ.2.2]
  obtain ⟨F, G, hFm, hF, -, -⟩ := Plane.exists_centring hvB
  refine ⟨F, G, hFm, v, hxQ.2, ?_, by simpa [div_eq_inv_mul] using hF⟩
  rw [show ((0, v) : ℝ × ℝ) = U.rel (N.plaque c (x₀, t)) from Prod.ext h0.symm rfl, e]
  exact hp

end IsCouponChart

end DefectTQFT.FRS.Network

end
