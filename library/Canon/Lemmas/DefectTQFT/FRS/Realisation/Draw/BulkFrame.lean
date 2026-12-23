/-
Parts drawn in the band around a zone are contents of its disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.BandPart
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.InteriorContent
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Ring

/-!
# Contents of bulk discs from parts in bands

A disc around a zone, in its chart and fixed by the push, is read in the band of the angles from
a cut and the radii beyond the zone.  There the enlarged fixed part and the fringe are given by
inequalities on the radius, so a part of the plane with few properties is a content.

## Main definitions

* `DefectTQFT.FRS.IsBulkDisc P b W ε₀`: the disc `W` around the zone of `b`.

## Main results

* `DefectTQFT.FRS.nonempty_content_of_band`: parts in the band are contents.
-/

open CategoryTheory MonoidalCategory Set Metric Filter RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane Disc polar)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- The disc `W` is in the chart and around the centre of the zone of `b`, larger by more than
`2ε₀`, inside the surface, fixed by the push and away from the other enlarged zones. -/
structure IsBulkDisc (P : Model D) (b : X.Bulk) (W : Disc X.carrier) (ε₀ : ℝ) : Prop where
  chart : W.chart = (P.zone b).chart
  centre : W.centre = (P.zone b).centre
  radius : (P.zone b).radius + 2 * ε₀ < W.radius
  fix : ∀ x ∈ W.carrier, P.push x = x
  interior : W.carrier ⊆ (𝓡∂ 2).interior X.carrier
  rings : ∀ b', b' ≠ b →
    Disjoint W.carrier (P.ring b' (Iic ((P.zone b').radius + 2 * ε₀)))

namespace IsBulkDisc

variable {P : Model D} {b : X.Bulk} {W : Disc X.carrier} {ε₀ : ℝ} (hB : IsBulkDisc P b W ε₀)
include hB

theorem radius_lt_centre : W.radius < W.centre 0 :=
  radius_lt_centre_of_interior (hB.interior (W.openPart_subset_carrier W.centrePt_mem_openPart))

theorem coord_eq : W.coord = (P.zone b).coord := by
  rw [Disc.coord, Disc.coord, hB.chart]

theorem one_lt_depth {y : X.carrier} (hy : y ∈ W.carrier) : 1 < P.depth y :=
  hB.fix y hy ▸ P.one_lt_depth_push (hB.interior hy)

theorem mem_ring_iff {y : X.carrier} (hy : y ∈ W.carrier) (b' : X.Bulk) {S : Set ℝ}
    (hS : S ⊆ Iic ((P.zone b').radius + 2 * ε₀)) :
    y ∈ P.ring b' S ↔ b' = b ∧ dist (W.coord y) W.centre ∈ S := by
  constructor
  · intro h
    obtain rfl : b' = b := by
      by_contra hne
      exact disjoint_left.1 (hB.rings b' hne) hy (P.ring_mono hS h)
    exact ⟨rfl, by rw [hB.coord_eq, hB.centre]; exact h.2⟩
  · rintro ⟨rfl, h⟩
    exact ⟨hB.chart ▸ hy.1, by rw [hB.coord_eq, hB.centre] at h; exact h⟩

theorem mem_inside_iff {ε : ℝ} (hle : ε ≤ 2 * ε₀) (hsmall : 1 / 2 + 2 * ε₀ < 1)
    {y : X.carrier} (hy : y ∈ W.carrier) :
    y ∈ P.inside ε ↔ dist (W.coord y) W.centre < (P.zone b).radius + ε := by
  have hd := hB.one_lt_depth hy
  have key : ∀ b', y ∈ P.ring b' (Iio ((P.zone b').radius + ε)) ↔
      b' = b ∧ dist (W.coord y) W.centre ∈ Iio ((P.zone b').radius + ε) := fun b' =>
    hB.mem_ring_iff hy b' fun x (hx : x < _) => mem_Iic.2 (by linarith)
  refine ⟨?_, fun h => Or.inr (mem_iUnion.2 ⟨b, (key b).2 ⟨rfl, h⟩⟩)⟩
  rintro (h | h)
  · linarith [show P.depth y < 1 / 2 + ε from h]
  · obtain ⟨b', hb'⟩ := mem_iUnion.1 h
    obtain ⟨rfl, hlt⟩ := (key b').1 hb'
    exact hlt

theorem mem_fringe_iff {ε : ℝ} (hle : ε ≤ ε₀) (hsmall : 1 / 2 + 2 * ε₀ < 1)
    {y : X.carrier} (hy : y ∈ W.carrier) :
    y ∈ P.fringe ε ↔ dist (W.coord y) W.centre ∈
      Ioo (P.zone b).radius ((P.zone b).radius + 2 * ε) := by
  have hd := hB.one_lt_depth hy
  have key : ∀ b', y ∈ P.ring b' (Ioo (P.zone b').radius ((P.zone b').radius + 2 * ε)) ↔
      b' = b ∧ dist (W.coord y) W.centre ∈
        Ioo (P.zone b').radius ((P.zone b').radius + 2 * ε) := fun b' =>
    hB.mem_ring_iff hy b' fun x hx => mem_Iic.2 (by linarith [hx.2])
  refine ⟨?_, fun h => Or.inr (mem_iUnion.2 ⟨b, (key b).2 ⟨rfl, h⟩⟩)⟩
  rintro (h | h)
  · linarith [h.2]
  · obtain ⟨b', hb'⟩ := mem_iUnion.1 h
    obtain ⟨rfl, hlt⟩ := (key b').1 hb'
    exact hlt

variable {τ : ℝ → ℝ}

/-- The band lands in the disc, where the radius is the distance from the centre. -/
theorem annulusMap_mem {z : Plane} (hz : z ∈ band (P.zone b).radius W.radius) :
    annulusMap P.push W τ z ∈ W.carrier ∧
      W.coord (annulusMap P.push W τ z) = polar W.centre (z 1) (z 0 + τ (z 1)) ∧
      dist (W.coord (annulusMap P.push W τ z)) W.centre = z 1 := by
  have h0 := (P.zone b).radius_pos
  set y := W.coord.symm (polar W.centre (z 1) (z 0 + τ (z 1)))
  have hy : y ∈ W.carrier := W.carrier_eq_image ▸
    mem_image_of_mem _ (polar_mem_disc hB.radius_lt_centre h0.le le_rfl hz.2 _)
  have hc : W.coord y = polar W.centre (z 1) (z 0 + τ (z 1)) :=
    coord_symm_polar hB.radius_lt_centre h0.le le_rfl hz.2 _
  rw [show annulusMap P.push W τ z = P.push y from rfl, hB.fix y hy]
  exact ⟨hy, hc, by rw [hc, Net.dist_polar, abs_of_pos (h0.trans_le hz.2.1)]⟩

/-- The band does not meet its cut. -/
theorem annulusMap_ne_cut {z : Plane} (hz : z ∈ band (P.zone b).radius W.radius) {ρ : ℝ}
    (hρ : ρ ∈ Icc (P.zone b).radius W.radius) :
    annulusMap P.push W τ z ≠ W.coord.symm (polar W.centre ρ (τ ρ)) := fun e => by
  have h0 := (P.zone b).radius_pos
  obtain ⟨-, hc, hd⟩ := hB.annulusMap_mem (τ := τ) hz
  rw [e, coord_symm_polar hB.radius_lt_centre h0.le le_rfl hρ] at hc hd
  rw [Net.dist_polar, abs_of_pos (h0.trans_le hρ.1)] at hd
  subst hd
  obtain ⟨l, hl⟩ := Net.dir_eq_dir_iff.1
    (smul_right_injective Plane (h0.trans_le hρ.1).ne' (add_left_cancel hc))
  have hpi : 0 < 2 * Real.pi := by positivity
  have h2 : (0 : ℝ) < l := by nlinarith [hz.1.1]
  have h3 : (l : ℝ) < 1 := by nlinarith [hz.1.2]
  have : 0 < l ∧ l < 1 := ⟨by exact_mod_cast h2, by exact_mod_cast h3⟩
  omega

/-- A point of the disc off the zone is in the band or on the cut. -/
theorem exists_annulusMap_eq {y : X.carrier} (hy : y ∈ W.carrier)
    (hlo : (P.zone b).radius ≤ dist (W.coord y) W.centre) :
    (∃ z ∈ band (P.zone b).radius W.radius, z 1 = dist (W.coord y) W.centre ∧
      annulusMap P.push W τ z = y) ∨
      y = W.coord.symm
        (polar W.centre (dist (W.coord y) W.centre) (τ (dist (W.coord y) W.centre))) := by
  set ρ := dist (W.coord y) W.centre with hρ
  obtain ⟨φ, hφ⟩ := Net.exists_polar_eq W.centre (W.coord y)
  rw [← hρ] at hφ
  have hy' : W.coord.symm (W.coord y) = y := W.coord.left_inv (by rw [W.coord_source]; exact hy.1)
  set c := toIcoMod Real.two_pi_pos 0 (φ - τ ρ) with hc
  have hmem := toIcoMod_mem_Ico' Real.two_pi_pos (φ - τ ρ)
  have hdir : Net.dir (c + τ ρ) = Net.dir φ := Net.dir_eq_dir_iff.2
    ⟨toIcoDiv Real.two_pi_pos 0 (φ - τ ρ), by
      rw [hc, toIcoMod, zsmul_eq_mul]
      ring⟩
  have hpol : polar W.centre ρ (c + τ ρ) = W.coord y := by
    rw [← hφ]; simp only [polar, hdir]
  rcases hmem.1.eq_or_lt with h0 | h0
  · refine Or.inr ?_
    rw [← show polar W.centre ρ (c + τ ρ) = polar W.centre ρ (τ ρ) by
      rw [show c = 0 from h0.symm, zero_add], hpol, hy']
  · have hz : (!₂[c, ρ] : Plane) ∈ band (P.zone b).radius W.radius :=
      ⟨by simpa using And.intro h0 hmem.2, by simpa using And.intro hlo (mem_closedBall.1 hy.2)⟩
    refine Or.inl ⟨_, hz, by simp, ?_⟩
    obtain ⟨h1, h2, -⟩ := hB.annulusMap_mem (τ := τ) hz
    rw [← W.coord.left_inv (x := annulusMap P.push W τ !₂[c, ρ])
      (by rw [W.coord_source]; exact h1.1), h2]
    simpa [hpol] using hy'

end IsBulkDisc

/-- The velocity in the slice of a curve which, near a time, runs along another one. -/
theorem curveVelocity_eq_of_eventuallyEq {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] {f : ℝ → Y × ℝ} {g : ℝ → Y} {R : ℝ → ℝ} {R' s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (he : f =ᶠ[𝓝[Icc 0 1] s] fun u => (g (R u), 0))
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) g (R s))
    (hR : HasDerivWithinAt R R' (Icc 0 1) s) :
    curveVelocity f s =
      R' • ((show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) g (R s) (1 : ℝ)), 0) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) s :=
    (uniqueDiffOn_Icc zero_lt_one s hs).uniqueMDiffWithinAt
  have h1 := hg.hasMFDerivAt.comp_hasMFDerivWithinAt s hR.hasFDerivWithinAt.hasMFDerivWithinAt
  have h2 := (h1.prodMk (hasMFDerivWithinAt_const (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) _ s))
    |>.congr_of_eventuallyEq he (he.eq_of_nhdsWithin hs)
  unfold curveVelocity
  erw [h2.mfderivWithin hu]
  refine Prod.ext ?_ (mul_zero R').symm
  show (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) g (R s) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (ContinuousLinearMap.toSpanSingleton ℝ R' (1 : ℝ)) = _
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  exact (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) g (R s) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (show R' = R' • (1 : ℝ) from (mul_one R').symm)).trans
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) g (R s) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).map_smul R' 1)

/-- **A part of the band is a content.**

* Its coupons are vertices and edges beyond the radius `R₁ = radius + 2ε₀`, its ribbons graphs
  over the radius which end beyond `R₁` or at the zone, there only freely.
* It is connected, and above the radius `a` of the slots it has only angles below those of the
  rays.
* In the fringe it has the points of `K₁`, run through in the same way. -/
theorem nonempty_content_of_band (P : Model D) {G E : Set X.carrier} (t : X.Bulk → ℝ → ℝ)
    {ε ε₀ : ℝ} (hε : 0 < ε) (hε₀ : 2 * ε ≤ ε₀) {K₁ : Network X} (hK₁ : IsFringe P K₁ ε₀)
    {b : X.Bulk} {W : Disc X.carrier} (hB : IsBulkDisc P b W ε₀) {n : ℕ} {θ : Fin n → ℝ → ℝ}
    (h : Net.IsStar G W θ) (hqE : X.bulkPt b ∉ E)
    (ht : ContDiffOn ℝ ∞ (t b) (Icc (P.zone b).radius W.radius))
    (htK : ∀ ρ ∈ Icc (P.zone b).radius ((P.zone b).radius + 2 * ε₀),
      W.coord.symm (polar W.centre ρ (t b ρ)) ∉ K₁.trace)
    {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ j, ContDiffOn ℝ ∞ (φ j) (Icc (P.zone b).radius W.radius) ∧
      MapsTo (φ j) (Icc (P.zone b).radius W.radius) (Ioo 0 (2 * Real.pi)))
    (heq : ∀ j, ∀ ρ ∈ Icc (P.zone b).radius W.radius,
      annulusMap P.push W (t b) !₂[φ j ρ, ρ] = P.push (W.rayCurve θ j ρ))
    (hmem : ∀ z ∈ band (P.zone b).radius W.radius,
      W.coord.symm (polar W.centre (z 1) (z 0 + t b (z 1))) ∈ G → ∃ j, z 0 = φ j (z 1))
    {m : ℝ} (hm : ∀ j, ∀ ρ ∈ Icc (P.zone b).radius W.radius, m < φ j ρ)
    {a : ℝ} (ha : a ∈ Ioo ((P.zone b).radius + 2 * ε₀) W.radius) {σ : ℝ}
    (hσ : ∀ z ∈ band (P.zone b).radius W.radius, ∀ u v : Plane, 0 < σ * area u v →
      IsPositivePair X.orientation (annulusMap P.push W (t b) z)
        (drawDeriv (annulusMap P.push W (t b)) (band (P.zone b).radius W.radius) z u)
        (drawDeriv (annulusMap P.push W (t b)) (band (P.zone b).radius W.radius) z v))
    (L : PlanePart X (band (P.zone b).radius W.radius) σ n (fun j => !₂[φ j a, a])
      (fun j => !₂[deriv (φ j) a, 1]) (fun _ => true) (fun _ => A))
    (χ : L.Inner → ℝ → ℝ) (p q : L.Inner → ℝ) (hcore : ∀ r, L.core r = graphCurve (χ r) (p r) (q r))
    (hkind : ∀ hD hs hi c, (L.toLocalPart (Φ := annulusMap P.push W (t b)) hD hs hi).IsFanOrEdge c)
    (hcoupon : ∀ c, ∀ z ∈ unitSquare, (P.zone b).radius + 2 * ε₀ < L.square c z 1)
    (himage : ∀ z ∈ L.image, z 1 < W.radius ∧ (z 1 ≤ a ∨ z 0 < m))
    (hconn : IsPreconnected L.image) (hcolour : ∀ r, L.colour r = A)
    (hends : ∀ r, p r ≠ q r ∧
      (p r = (P.zone b).radius ∨ (P.zone b).radius + 2 * ε₀ < p r) ∧
      (q r = (P.zone b).radius ∨ (P.zone b).radius + 2 * ε₀ < q r) ∧
      ((P.zone b).radius + 2 * ε₀ < p r ∨ (P.zone b).radius + 2 * ε₀ < q r))
    (hfree : ∀ r e, (∃ c, .inl r ∈ L.legs c (!e)) ∨
      radiusAt (p r) (q r) (level e) = (P.zone b).radius)
    (hlow : ∀ z ∈ band (P.zone b).radius W.radius, z 1 ≤ (P.zone b).radius + 2 * ε →
      (z ∈ L.image ↔ annulusMap P.push W (t b) z ∈ K₁.trace))
    (hsame : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      radiusAt (p r) (q r) s ∈ Ioo (P.zone b).radius ((P.zone b).radius + 2 * ε) →
      ∃ r₁, ∃ s₁ ∈ Icc (0 : ℝ) 1, A = K₁.colouring.ribbon r₁ ∧
        SameAt (fun s => (annulusMap P.push W (t b) (L.core r s), (0 : ℝ))) (fun _ => (0, 1)) s
          (K₁.strand r₁) (K₁.framing r₁) s₁) :
    Nonempty (Content P G E t ε K₁ (X.bulkPt b) W θ) := by
  have hin := hB.radius_lt_centre
  have h0 : 0 < (P.zone b).radius := (P.zone b).radius_pos
  have hε₀' : 0 < ε₀ := hK₁.pos
  have hD : IsDrawingMap (annulusMap P.push W (t b)) (band (P.zone b).radius W.radius) :=
    isDrawingMap_annulusMap P.contMDiff_push
    P.injective_push P.injective_mfderiv_push hin h0 (by linarith [hB.radius]) le_rfl ht
  have hint : ∀ c, ∀ z ∈ unitSquare,
      annulusMap P.push W (t b) (L.square c z) ∈ (𝓡∂ 2).interior X.carrier :=
    fun c z hz => hB.interior (hB.annulusMap_mem (L.square_mem c hz)).1
  set part := L.toLocalPart hD hσ hint
  have himg : part.image = (annulusMap P.push W (t b)) '' L.image := L.image_toLocalPart hD hσ hint
  have hW : ∀ z ∈ band (P.zone b).radius W.radius, annulusMap P.push W (t b) z ∈ W.carrier ∧
      dist (W.coord (annulusMap P.push W (t b) z)) W.centre = z 1 :=
    fun z hz => ⟨(hB.annulusMap_mem hz).1, (hB.annulusMap_mem hz).2.2⟩
  have hins : ∀ z ∈ band (P.zone b).radius W.radius,
      annulusMap P.push W (t b) z ∈ P.inside ε ↔ z 1 < (P.zone b).radius + ε := fun z hz => by
    rw [hB.mem_inside_iff (by linarith) hK₁.small (hW z hz).1, (hW z hz).2]
  have hclos : ∀ z ∈ band (P.zone b).radius W.radius,
      annulusMap P.push W (t b) z ∈ closure (P.inside ε) → z 1 ≤ (P.zone b).radius + ε := by
    intro z hz hy
    have htarget : ∀ b', closedBall (P.zone b').centre ((P.zone b').radius + ε) ⊆
        (P.zone b').coord.target := fun b' =>
      (closedBall_subset_closedBall (by linarith)).trans (hK₁.target b')
    rcases P.closure_inside_subset htarget hy with hd | hd
    · linarith [show P.depth (annulusMap P.push W (t b) z) ≤ 1 / 2 + ε from hd,
        hB.one_lt_depth (hW z hz).1, hK₁.small]
    · obtain ⟨b', hb'⟩ := mem_iUnion.1 hd
      obtain ⟨rfl, hle⟩ := (hB.mem_ring_iff (hW z hz).1 b'
        (Iic_subset_Iic.2 (by linarith))).1 hb'
      exact (hW z hz).2 ▸ hle
  have hdeep : ∀ z ∈ band (P.zone b).radius W.radius,
      1 < P.depth (annulusMap P.push W (t b) z) := fun z hz =>
    hB.one_lt_depth (hW z hz).1
  have haI : a ∈ Icc (P.zone b).radius W.radius := ⟨by linarith [ha.1], ha.2.le⟩
  have hcm : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, L.core r s 1 = radiusAt (p r) (q r) s := fun r s _ => by
    rw [hcore]; simp
  have hnb : ∀ j, W.rayCurve θ j a ∉ (𝓡∂ 2).boundary X.carrier := fun j hb => by
    rw [← ModelWithCorners.compl_interior] at hb
    exact hb (hB.interior (h.rayCurve_mem ⟨by linarith [ha.1], ha.2.le⟩).2)
  have hbdy : ∀ y ∈ W.carrier, y ∉ (𝓡∂ 2).boundary X.carrier := fun y hy hb => by
    rw [← ModelWithCorners.compl_interior] at hb
    exact hb (hB.interior hy)
  have hnoField : ∀ c, ¬ (part.kind c).IsBoundary := fun c => by
    rcases hkind hD hσ hint c with ⟨i, hk, -⟩ | ⟨x, y, hk, -⟩ <;>
      exact fun hb => by rw [show part.kind c = _ from hk] at hb; exact hb
  refine ⟨{
    a := fun _ => a
    pt := fun j => (annulusMap P.push W (t b)) !₂[φ j a, a]
    vec := fun j => drawDeriv (annulusMap P.push W (t b)) (band (P.zone b).radius W.radius)
      !₂[φ j a, a] !₂[deriv (φ j) a, 1]
    out := fun _ => true
    col := fun _ => A
    part := part
    a_mem := fun _ => ⟨by linarith [ha.1], ha.2⟩
    pt_eq := fun j => heq j a haI
    vec_eq := fun j => ⟨1, one_pos, ?_⟩
    out_interior := fun j _ => ⟨rfl, iff_of_true rfl hqE⟩
    out_boundary := fun j hb => absurd hb (hnb j)
    image_subset := ?_
    meet := ?_
    connected := ?_
    covered := fun y hy hb => absurd hb (hbdy y (W.openPart_subset_carrier hy))
    coupon := fun c => ⟨?_, Or.inl ⟨hkind hD hσ hint c, fun z hz =>
      hdeep _ (L.square_mem c hz)⟩⟩
    inner := fun r => Or.inl ⟨hcolour r, fun s hs => hdeep _ (L.core_mem r hs)⟩
    module_bottom := fun c x hb => absurd hb (hnoField c)
    leg_bottom := fun c b' x hk => absurd (hk ▸ trivial) (hnoField c)
    module_slot := fun j hb => absurd hb (hnb j)
    field := fun b' hb => absurd ?_ (hbdy (X.bulkPt b) ?_)
    free := fun r e => ?_
    inner_times := fun r => ?_
    fringe_eq := ?_
    fringe_same := fun r s hs hfr => ?_
    ring_lt := ?_
    cut := ?_ }⟩
  · rw [one_smul]
    exact mfderivWithin_comp_rayCurve hin h0 le_rfl ht P.contMDiff_push P.injective_push
      P.injective_mfderiv_push (hφ j).1 (hφ j).2 (heq j) ⟨by linarith [ha.1], ha.2⟩
  · rw [himg]
    rintro _ ⟨z, hz, rfl⟩
    have hzU := L.image_subset hz
    refine ⟨Or.inl ⟨annulusMap P.push W (t b) z, ⟨(hW z hzU).1.1, ?_⟩, hB.fix _ (hW z hzU).1⟩,
      fun hzone => ?_⟩
    · rw [mem_preimage, mem_ball, (hW z hzU).2]
      exact (himage z hz).1
    · obtain ⟨b', hb'⟩ := mem_iUnion.1 hzone
      rw [P.openPart_eq_ring] at hb'
      obtain ⟨rfl, hlt⟩ := (hB.mem_ring_iff (hW z hzU).1 b'
        fun x (hx : x < _) => mem_Iic.2 (by linarith)).1 hb'
      exact absurd ((hW z hzU).2 ▸ hlt) (not_lt.2 hzU.2.1)
  · intro y hy hyi
    rw [himg] at hyi
    obtain ⟨z, hz, e⟩ := hyi
    have hzU := L.image_subset hz
    have e' := P.injective_push e
    obtain ⟨j, hj⟩ := hmem z hzU (e' ▸ hy)
    refine Or.inr ⟨j, z 1, ⟨h0.trans_le hzU.2.1, ?_⟩, P.injective_push (e.symm.trans ?_)⟩
    · refine (himage z hz).2.resolve_right fun hlt => ?_
      linarith [hm j (z 1) hzU.2]
    · rw [← heq j _ hzU.2, ← hj]
      congr 1
      ext i
      fin_cases i <;> simp
  · rw [himg, inter_eq_left.2 (by rintro _ ⟨z, hz, rfl⟩; exact (hdeep z (L.image_subset hz)).le)]
    exact hconn.image _ (hD.smooth.continuousOn.mono L.image_subset)
  · rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hcl
    have hle : L.square c z 1 ≤ (P.zone b).radius + ε := hclos _ (L.square_mem c hz) hcl
    linarith [hcoupon c z hz]
  · exact hb ▸ X.bdryPt_boundary b'
  · rw [← P.zone_centre b, show (P.zone b).centrePt = W.centrePt by
      simp only [Disc.centrePt, hB.coord_eq, hB.centre]]
    exact W.openPart_subset_carrier W.centrePt_mem_openPart
  · refine (hfree r e).imp id fun he => (hins _ (L.core_mem r (by cases e <;> simp [level]))).2 ?_
    rw [hcm r _ (by cases e <;> simp [level]), he]
    linarith
  · obtain ⟨hne, hp, hq, hpq⟩ := hends r
    have hset : {s ∈ Icc (0 : ℝ) 1 | part.core r s ∉ P.inside ε} =
        {s ∈ Icc (0 : ℝ) 1 | (P.zone b).radius + ε ≤ radiusAt (p r) (q r) s} := Set.ext fun s =>
      and_congr_right fun hs => by
        show (annulusMap P.push W (t b)) (L.core r s) ∉ _ ↔ _
        rw [hins _ (L.core_mem r hs), not_lt, hcm r s hs]
    have hfr : ∀ e, part.core r (level e) ∉ frontier (P.inside ε) := fun e hf => by
      have hs : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
      rw [(P.isOpen_inside ε).frontier_eq] at hf
      have h1 := hclos _ (L.core_mem r hs) hf.1
      have h2 := mt (hins _ (L.core_mem r hs)).2 hf.2
      rw [hcm r _ hs] at h1 h2
      cases e <;> simp [level] at h1 h2
      · rcases hp with hp | hp <;> linarith
      · rcases hq with hq | hq <;> linarith
    rw [hset]
    refine ⟨⟨fun x hx y hy z hz => ⟨⟨hx.1.1.trans hz.1, hz.2.trans hy.1.2⟩, ?_⟩⟩, ?_,
      hfr false, hfr true⟩
    · have h1 : radiusAt (p r) (q r) z ∈
          uIcc (radiusAt (p r) (q r) x) (radiusAt (p r) (q r) y) := by
        rcases le_total (p r) (q r) with hle | hle
        · refine Icc_subset_uIcc ⟨?_, ?_⟩ <;> simp only [radiusAt] <;> nlinarith [hz.1, hz.2]
        · refine Icc_subset_uIcc' ⟨?_, ?_⟩ <;> simp only [radiusAt] <;> nlinarith [hz.1, hz.2]
      exact (le_min hx.2 hy.2).trans h1.1
    · -- the later end, or the end beyond and the crossing
      rcases le_or_gt ((P.zone b).radius + ε) (p r) with h1 | h1
      · rcases le_or_gt ((P.zone b).radius + ε) (q r) with h2 | h2
        · exact ⟨0, ⟨by simp, by rwa [radiusAt_zero]⟩, 1, ⟨by simp, by rwa [radiusAt_one]⟩,
            zero_ne_one⟩
        · have hd : 0 < p r - q r := by linarith
          have hpq' : (P.zone b).radius + 2 * ε₀ < p r := hpq.resolve_right (by linarith)
          refine ⟨0, ⟨by simp, by rwa [radiusAt_zero]⟩,
            (p r - ((P.zone b).radius + ε)) / (p r - q r),
            ⟨⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩, le_of_eq ?_⟩,
            (div_pos (by linarith) hd).ne⟩
          simp only [radiusAt]
          field_simp
          ring
      · have hpq' : (P.zone b).radius + 2 * ε₀ < q r := hpq.resolve_left (by linarith)
        have hd : 0 < q r - p r := by linarith
        refine ⟨1, ⟨by simp, by rw [radiusAt_one]; linarith⟩,
          ((P.zone b).radius + ε - p r) / (q r - p r),
          ⟨⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩, le_of_eq ?_⟩,
          ((div_lt_one hd).2 (by linarith)).ne'⟩
        simp only [radiusAt]
        field_simp
        ring
  · rintro x ⟨hin', hhalf, hzone⟩ hx
    obtain hxW : x ∈ W.carrier := by
      rcases hx with ⟨w, hw, rfl⟩ | ⟨-, h1, hp⟩
      · rwa [hB.fix w hw]
      · exact absurd (P.proj_mem_boundary h1.le) (hbdy _ hp)
    set ρ := dist (W.coord x) W.centre with hρ
    have hlo : (P.zone b).radius ≤ ρ := not_lt.1 fun hlt => hzone <| mem_iUnion.2 ⟨b, by
      rw [P.openPart_eq_ring]
      exact (hB.mem_ring_iff hxW b fun y (hy : y < _) => mem_Iic.2 (by linarith)).2 ⟨rfl, hlt⟩⟩
    have hhi : ρ ≤ (P.zone b).radius + 2 * ε := by
      rcases hin' with hi | hi
      · linarith [(hB.mem_inside_iff (by linarith) hK₁.small hxW).1 hi]
      · exact ((hB.mem_fringe_iff (by linarith) hK₁.small hxW).1 hi).2.le
    have hρI : ρ ∈ Icc (P.zone b).radius W.radius := ⟨hlo, mem_closedBall.1 hxW.2⟩
    rw [himg]
    rcases hB.exists_annulusMap_eq (τ := t b) hxW hlo with ⟨z, hz, hz1, rfl⟩ | hcut
    · rw [← hlow z hz (hz1 ▸ hhi)]
      exact ⟨fun ⟨z', hz', e⟩ => hD.injOn (L.image_subset hz') hz e ▸ hz',
        mem_image_of_mem _⟩
    · rw [hcut]
      refine iff_of_false ?_ (htK ρ ⟨hlo, by linarith⟩)
      rintro ⟨z, hz, e⟩
      exact hB.annulusMap_ne_cut (L.image_subset hz) hρI e
  · have hz := L.core_mem r hs
    rw [show part.core r s = (annulusMap P.push W (t b)) (L.core r s) from rfl,
      hB.mem_fringe_iff (by linarith) hK₁.small (hW _ hz).1, (hW _ hz).2, hcm r s hs] at hfr
    obtain ⟨r₁, s₁, hs₁, hc, hsm⟩ := hsame r s hs hfr
    exact ⟨r₁, s₁, hs₁, (hcolour r).trans hc, hsm⟩
  · intro b' hb' j
    obtain rfl := X.bulkPt_injective hb'
    linarith [ha.1]
  · intro b' hb' ρ hρ
    obtain rfl := X.bulkPt_injective hb'
    rw [himg, hB.fix _ (W.carrier_eq_image ▸
      mem_image_of_mem _ (polar_mem_disc hin h0.le le_rfl hρ _))]
    rintro ⟨z, hz, e⟩
    exact hB.annulusMap_ne_cut (L.image_subset hz) hρ e

end DefectTQFT.FRS

end
