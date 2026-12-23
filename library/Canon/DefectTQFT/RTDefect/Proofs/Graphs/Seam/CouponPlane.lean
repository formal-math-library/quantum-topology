/-
Coordinates of the plane around a coupon in which its legs are straight.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.CouponCurves
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.FieldShadow
import Canon.DefectTQFT.Proofs.FRS.NormalForm.LegLaws
import Canon.DefectTQFT.RTDefect.Proofs.DualDrawing.FlatGraph
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.LegCoords
import Canon.Lemmas.Analysis.SmoothClamp

/-!
# Coordinates around a coupon

A coupon of a network in the slice has, inside any neighbourhood of its square, an embedded plane
in which it is the rectangle over `[l, r]` between the heights `1/3` and `2/3`, and in which the
rest of the network is the half lines through given places of its bases, run upwards.

## Main definitions

* `FieldTheoryResults.RTDefect.IsCouponPlane`: such a plane.

## Main results

* `FieldTheoryResults.RTDefect.exists_couponPlane`: they exist.
-/

open CategoryTheory MonoidalCategory Set Filter Function Topology DefectTQFT.FRS
open DefectTQFT.FRS.Network DefectTQFT.RTDefect
open RibbonGraphB (level outward unitSquare IsSameCoupon)
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}

/-- The rectangle over `[l, r]` between the heights `1/3` and `2/3`, read from the unit square. -/
def rectPoint (l r : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (l + q.1 * (r - l), (1 + q.2) / 3)

/-- The heights beyond a base of that rectangle. -/
def sideHeights (top : Bool) : Set ℝ :=
  bif top then Ici (2 / 3) else Iic (1 / 3)

/-- An embedded plane in which the coupon `c` is the rectangle over `[l, r]` and the network is
otherwise the upward half lines through the places of its legs. -/
structure IsCouponPlane (N : Network X) (c : Fin N.graph.coupons) (l r : ℝ)
    (place : N.LegIndex c → ℝ) (Ψ : ℝ × ℝ → X.carrier) : Prop where
  /-- The coordinates are smooth. -/
  smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Ψ
  /-- They are injective. -/
  injective : Function.Injective Ψ
  /-- They preserve the orientation. -/
  positive : ∀ q, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt
    X.orientation Ψ q
  /-- The plane lies inside. -/
  interior : ∀ q, Ψ q ∈ (𝓡∂ 2).interior X.carrier
  /-- The coupon is the rectangle. -/
  square : IsSameCoupon (unitSquare.domRestrict (N.plaque c))
    (unitSquare.domRestrict fun q => Ψ (rectPoint l r q))
  /-- Other coupons keep away. -/
  only : ∀ c', c' ≠ c → Disjoint (N.plaque c' '' unitSquare) (range Ψ)
  /-- The legs start from their bases. -/
  point : ∀ j, (N.strand (legAt j).1 (level (legAt j).2)).1 = Ψ (place j, (1 + level j.1) / 3)
  /-- The half lines belong to the legs. -/
  line : ∀ j, ∀ t ∈ sideHeights j.1,
    ∃ s ∈ Icc (0 : ℝ) 1, (N.strand (legAt j).1 s).1 = Ψ (place j, t)
  /-- The ribbons in the plane are the half lines, run upwards. -/
  ribbon : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q, (N.strand r s).1 = Ψ q → ∃ j : N.LegIndex c,
    (legAt j).1 = r ∧ q.1 = place j ∧ q.2 ∈ sideHeights j.1 ∧
      ∃ x > (0 : ℝ), (curveVelocity (N.strand r) s).1 =
        x • (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Ψ q (0, 1) : EuclideanSpace ℝ (Fin 2))

omit [RightRigidCategory C] in
/-- A map of the plane which takes the axes to a positive pair preserves the orientation. -/
theorem preservesAt_of_positivePair_axes {f : ℝ × ℝ → X.carrier} {q : ℝ × ℝ}
    (h : IsPositivePair X.orientation (f q) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f q ((1 : ℝ), (0 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f q ((0 : ℝ), (1 : ℝ)))) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt X.orientation f q := by
  refine (Manifold.Orientation.preservesAt_or_neg _ _
    (bijective_of_isPositivePair (L := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) f q) h)).resolve_right
      fun hn => ?_
  obtain ⟨b, hb, hbo⟩ := h
  obtain ⟨b', hb', hb'o⟩ := isPositivePair_of_preservesAt hn
  have he : b' = b := Module.Basis.eq_of_apply_eq fun i => by rw [hb, hb']
  rw [he, hbo] at hb'o
  exact Module.Ray.ne_neg_self _ hb'o

/-- The stub of a leg in the coordinates of a coupon: while it follows its graph its height
grows with the time. -/
private theorem stub_height {c : Fin N.graph.coupons} {x₀ : ℝ} {O : Set (ℝ × ℝ)}
    {G : ℝ × ℝ → X.carrier} (hG : N.IsCouponParam c x₀ O G)
    (hslice : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).2 = 0) {r : Fin N.graph.ribbons}
    {top : Bool} {f : ℝ → ℝ} {σ : ℝ} (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hfwd : ∀ u ∈ Icc 0 σ, ∃ q ∈ O,
      G q = (N.strand r (level (!top) - outward (!top) * u)).1 ∧ q.1 = f q.2 ∧
        1 ≤ q.2 * outward top)
    (hp : (invFunOn G O (N.strand r (level (!top))).1).2 = outward top) :
    ∀ s s', |s - level (!top)| ≤ σ → |s' - level (!top)| ≤ σ → s ∈ Icc (0 : ℝ) 1 →
      s' ∈ Icc (0 : ℝ) 1 → s < s' →
        (invFunOn G O (N.strand r s).1).2 < (invFunOn G O (N.strand r s').1).2 := by
  set T : ℝ → ℝ := fun u => level (!top) - outward (!top) * u with hTdef
  set k : ℝ → ℝ × ℝ := fun u => invFunOn G O (N.strand r (T u)).1 with hkdef
  have hk : ∀ u ∈ Icc 0 σ, k u ∈ O ∧ G (k u) = (N.strand r (T u)).1 ∧
      (k u).1 = f (k u).2 ∧ 1 ≤ (k u).2 * outward top := fun u hu => by
    obtain ⟨q, hq, he, h1, h2⟩ := hfwd u hu
    have : k u = q := by
      show invFunOn G O (N.strand r (T u)).1 = q
      rw [← he]
      exact hG.injOn.leftInvOn_invFunOn hq
    rw [this]
    exact ⟨hq, he, h1, h2⟩
  have hTI : ∀ u ∈ Icc 0 σ, T u ∈ Icc (0 : ℝ) 1 := fun u hu => by
    cases top <;> simp [T, level, outward] <;> constructor <;> linarith [hu.1, hu.2]
  have hcont : ContinuousOn (fun u => (k u).2) (Icc 0 σ) := by
    refine continuous_snd.comp_continuousOn (hG.contMDiffOn_inverse.continuousOn.comp
      ((N.continuousOn_fst_strand r).comp (by fun_prop) fun u hu => hTI u hu) fun u hu => ?_)
    exact ⟨k u, (hk u hu).1, (hk u hu).2.1⟩
  have hinj : InjOn (fun u => (k u).2) (Icc 0 σ) := fun u hu u' hu' h => by
    have hkk : k u = k u' :=
      Prod.ext (by rw [(hk u hu).2.2.1, (hk u' hu').2.2.1, show (k u).2 = (k u').2 from h]) h
    have hT := (N.strand_injective r r _ (hTI u hu) _ (hTI u' hu') (Prod.ext
      (((hk u hu).2.1.symm.trans (congrArg G hkk)).trans (hk u' hu').2.1)
      ((hslice r _ (hTI u hu)).trans (hslice r _ (hTI u' hu')).symm))).2
    cases top <;> simp [T, level, outward] at hT <;> linarith
  have h0 : (k 0).2 = outward top := by
    simpa [k, T] using hp
  have hmem0 : (0 : ℝ) ∈ Icc (0 : ℝ) σ := left_mem_Icc.2 hσ
  intro s s' hs hs' hsI hs'I hlt
  have key : ∀ z, |z - level (!top)| ≤ σ → z ∈ Icc (0 : ℝ) 1 →
      ∃ u ∈ Icc 0 σ, T u = z ∧ u = (level (!top) - z) * outward (!top) := by
    intro z hz hzI
    refine ⟨_, ⟨?_, ?_⟩, ?_, rfl⟩
    all_goals cases top <;> simp [T, level, outward] at hz ⊢
    all_goals linarith [hzI.1, hzI.2, (abs_le.1 hz).1, (abs_le.1 hz).2]
  obtain ⟨u, hu, rfl, hue⟩ := key s hs hsI
  obtain ⟨u', hu', rfl, hue'⟩ := key s' hs' hs'I
  show (k u).2 < (k u').2
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hσ hcont hinj with hm | hm
  · -- heights grow along the stub: it is the upper one
    cases top with
    | true =>
      refine hm hu hu' ?_
      simpa [T, level, outward] using hlt
    | false =>
      exfalso
      have hu0 : 0 < u ∨ 0 < u' := by
        by_contra hno
        push Not at hno
        have e1 : u = 0 := le_antisymm hno.1 hu.1
        have e2 : u' = 0 := le_antisymm hno.2 hu'.1
        exact hlt.ne (by rw [e1, e2])
      obtain ⟨z, hz, hz0⟩ : ∃ z ∈ Icc 0 σ, 0 < z := by
        rcases hu0 with h | h
        exacts [⟨u, hu, h⟩, ⟨u', hu', h⟩]
      have h1 := hm hmem0 hz hz0
      have h2 := (hk z hz).2.2.2
      simp [h0, outward] at h1 h2
      linarith
  · cases top with
    | false =>
      refine hm hu' hu ?_
      simpa [T, level, outward] using hlt
    | true =>
      exfalso
      have hu0 : 0 < u' := by
        have : u < u' := by simpa [T, level, outward] using hlt
        linarith [hu.1]
      have h1 := hm hmem0 hu' hu0
      have h2 := (hk u' hu').2.2.2
      simp [h0, outward] at h1 h2
      linarith

/-- **Coupon planes exist**, inside any neighbourhood of the square.  The leg `j` sits at `x j`,
and the increasing map `g top` takes the wanted place `cc j` of a leg at the base `top` there. -/
theorem exists_couponPlane (D : Double X) {c : Fin N.graph.coupons}
    (hslice : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).2 = 0)
    (hdir : ∀ j : N.LegIndex c, (legAt j).2 = !j.1) {x cc : N.LegIndex c → ℝ}
    (hx : ∀ j, x j ∈ Ioo (0 : ℝ) 1 ∧
      (N.strand (legAt j).1 (level (legAt j).2)).1 = N.plaque c (x j, level j.1))
    {g : Bool → ℝ → ℝ} (hg : ∀ b, ContDiff ℝ ∞ (g b)) (hg' : ∀ b y, 0 < deriv (g b) y)
    (hg0 : ∀ b, g b 0 = 0) (hg1 : ∀ b, g b 1 = 1) (hgc : ∀ j : N.LegIndex c, g j.1 (cc j) = x j)
    {l r : ℝ} (hlr : l < r) {V : Set X.carrier} (hV : IsOpen V)
    (hcV : N.plaque c '' unitSquare ⊆ V) :
    ∃ Ψ, IsCouponPlane N c l r (fun j => l + cc j * (r - l)) Ψ ∧ range Ψ ⊆ V := by
  classical
  obtain ⟨O, G, hG⟩ := exists_couponParam (N := N) D c
    (x₀ := 1 / 2) (by norm_num : (1 : ℝ) / 2 ∈ Ioo (0 : ℝ) 1)
  set af : ℝ × ℝ → ℝ × ℝ := fun q => (2 * q.1 - 1, 2 * q.2 - 1)
  have haf : ContDiff ℝ ∞ af := by fun_prop
  have haf_inj : Function.Injective af := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.mk_inj.1 h
    exact Prod.ext (by linarith) (by linarith)
  set G₁ := G ∘ af with hG₁
  set O₁ := af ⁻¹' O
  have hO₁ : IsOpen O₁ := hG.isOpen.preimage haf.continuous
  have hG₁s : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ G₁ O₁ :=
    hG.smooth.comp haf.contMDiff.contMDiffOn fun q hq => hq
  have hcen : ∀ q : ℝ × ℝ, centredCoord (1 / 2) q = af q := fun q => Prod.ext (by
    show centredPlace (1 / 2) q.1 = 2 * q.1 - 1
    rw [centredPlace]
    field_simp
    ring) rfl
  have haf_sq : ∀ q ∈ unitSquare, af q ∈ DefectTQFT.Plane.closedSquare := fun q hq => by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [af] <;>
      linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
  have hG₁q : ∀ q ∈ unitSquare, q ∈ O₁ ∧ G₁ q = N.plaque c q := fun q hq =>
    ⟨hG.square (haf_sq q hq), by
      show G (af q) = _
      rw [← hcen, hG.apply q hq]⟩
  -- the orientation
  set P := {q | (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt
    X.orientation G₁ q} ∩ O₁
  have hP : IsOpen P := isOpen_iff_eventually.2 fun q ⟨hq, hqO⟩ =>
    (hq.eventually (((hG₁s.of_le (by simp)).contMDiffAt (hO₁.mem_nhds hqO)))).and
      (hO₁.eventually_mem hqO)
  have hQP : unitSquare ⊆ P := fun q hq => by
    refine ⟨preservesAt_of_positivePair_axes ?_, (hG₁q q hq).1⟩
    have hd := (hG₁s.contMDiffAt (hO₁.mem_nhds (hG₁q q hq).1)).mdifferentiableAt (by simp)
    have h := fun v : ℝ × ℝ => IsFitted.mfderiv_eq_squareDeriv (f := N.plaque c) hq hd
      (fun z hz => (hG₁q z hz).2) v
    have hp := N.plaque_positive c q hq
    exact (show ∀ p, p = N.plaque c q → ∀ u v : EuclideanSpace ℝ (Fin 2),
        u = squareDeriv (N.plaque c) q (1, 0) → v = squareDeriv (N.plaque c) q (0, 1) →
          IsPositivePair X.orientation p u v by rintro _ rfl _ _ rfl rfl; exact hp)
      _ (hG₁q q hq).2 _ _ (h (1, 0)) (h (0, 1))
  -- the stubs
  have hlegx : ∀ j : N.LegIndex c, ∃ (f : ℝ → ℝ) (σ ε : ℝ), 0 < σ ∧ σ ≤ 1 ∧ 0 < ε ∧
      ContDiff ℝ ∞ f ∧ f (outward j.1) = 2 * x j - 1 ∧
      (invFunOn G O (N.strand (legAt j).1 (level (!j.1))).1).2 = outward j.1 ∧
      (∀ u ∈ Icc 0 σ, ∃ q ∈ O,
        G q = (N.strand (legAt j).1 (level (!j.1) - outward (!j.1) * u)).1 ∧
          q.1 = f q.2 ∧ 1 ≤ q.2 * outward j.1) ∧
      ∀ b, b * outward j.1 ∈ Icc 1 (1 + ε) → (f b, b) ∈ O ∧ ∃ u ∈ Icc 0 σ,
        G (f b, b) = (N.strand (legAt j).1 (level (!j.1) - outward (!j.1) * u)).1 := by
    intro j
    have hl : ((legAt j).1, !j.1) ∈ N.graph.legs c j.1 := by
      rw [← hdir j]
      exact legAt_mem j
    obtain ⟨xc, f, σ, ε, hxc, hσ, hσ1, hε, hf, hf0, hpt, hfwd, hback⟩ := hG.exists_stub hl
    have hq : ((x j, level j.1) : ℝ × ℝ) ∈ unitSquare := mk_level_mem_unitSquare (hx j).1 j.1
    have ho : 2 * level j.1 - 1 = outward j.1 := by cases j.1 <;> norm_num [level, outward]
    have hcO : ((xc, outward j.1) : ℝ × ℝ) ∈ O :=
      hG.square ⟨Ioo_subset_Icc_self hxc, by cases j.1 <;> norm_num [outward]⟩
    have hxe : xc = 2 * x j - 1 := by
      have h := hG.injOn hcO (hG₁q _ hq).1 (by
        rw [← hpt]
        exact ((congrArg (fun e => (N.strand (legAt j).1 (level e)).1) (hdir j)).symm.trans
          (hx j).2).trans (hG₁q _ hq).2.symm)
      exact congrArg Prod.fst h
    refine ⟨f, σ, ε, hσ, hσ1, hε, hf, hf0.trans hxe, ?_, hfwd, hback⟩
    rw [hpt, hG.injOn.leftInvOn_invFunOn hcO]
  choose f σ ε hσ hσ1 hε hf hf0 hp hfwd hback using hlegx
  -- what the plane has to avoid
  set K : Fin N.graph.ribbons → Set ℝ := fun ρ =>
    Icc (0 : ℝ) 1 ∩ ⋂ j : N.LegIndex c, ⋂ (_ : (legAt j).1 = ρ),
      {u | σ j ≤ |u - level (!j.1)|}
  set bad : Set X.carrier := (⋃ c' ∈ {c' | c' ≠ c}, N.plaque c' '' unitSquare) ∪
    ⋃ ρ, (fun u => (N.strand ρ u).1) '' K ρ
  have hbad : IsClosed bad := by
    refine ((toFinite _).isClosed_biUnion fun c' _ => ((isCompact_Icc.prod
      isCompact_Icc).image_of_continuousOn (N.plaque_contMDiffOn c').continuousOn).isClosed).union
      (isClosed_iUnion_of_finite fun ρ => ?_)
    have hK : IsClosed (K ρ) := isClosed_Icc.inter (isClosed_iInter fun j => isClosed_iInter
      fun _ => isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
    exact ((isCompact_Icc.of_isClosed_subset hK inter_subset_left).image_of_continuousOn
      ((N.continuousOn_fst_strand ρ).mono inter_subset_left)).isClosed
  have hbadc : Disjoint (N.plaque c '' unitSquare) bad := by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ (h | h)
    · obtain ⟨c', hc', u', hu', e⟩ := mem_iUnion₂.1 h
      exact hc' (N.plaque_injective c' c u' hu' u hu e).1
    · obtain ⟨ρ, s, ⟨hs, hsK⟩, e⟩ := mem_iUnion.1 h
      obtain ⟨e', top, hl, rfl, -⟩ := exists_level_of_mem_plaque hs (hslice ρ s hs) hu e
      obtain ⟨i, hi⟩ := exists_legAt hl
      have h1 := mem_iInter₂.1 hsK ⟨top, i⟩ (by rw [hi])
      have he' : e' = !top := (congrArg Prod.snd hi).symm.trans (hdir ⟨top, i⟩)
      simp only [mem_ofPred_eq, he', sub_self, abs_zero] at h1
      linarith [hσ ⟨top, i⟩]
  -- the shear and the moves
  set cv : N.LegIndex c → ℝ → ℝ := fun j b => (f j (2 * b - 1) + 1) / 2 with hcv
  have hcvs : ∀ j, ContDiff ℝ ∞ (cv j) := fun j =>
    (((hf j).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).add
      contDiff_const).div_const _
  have hcv0 : ∀ j, cv j (level j.1) = x j := fun j => by
    show (f j (2 * level j.1 - 1) + 1) / 2 = x j
    rw [show 2 * level j.1 - 1 = outward j.1 by cases j.1 <;> norm_num [level, outward], hf0]
    ring
  have hsep : ∀ i j : N.LegIndex c, i ≠ j → i.1 = j.1 → x i ≠ x j := fun i j hij ht he => by
    have h := N.strand_injective (legAt i).1 (legAt j).1 (level (legAt i).2) (level_mem_Icc _)
      (level (legAt j).2) (level_mem_Icc _) (Prod.ext ((hx i).2.trans
        ((by rw [he, ht] : N.plaque c (x i, level i.1) = N.plaque c (x j, level j.1)).trans
          (hx j).2.symm)) ((hslice _ _ (level_mem_Icc _)).trans
            (hslice _ _ (level_mem_Icc _)).symm))
    exact hij (injective_legAt (Prod.ext h.1 (by rw [hdir, hdir, ht])))
  obtain ⟨ρ₀, hρ₀, hρsep, hρx⟩ : ∃ ρ₀ > 0,
      (∀ i j, i ≠ j → i.1 = j.1 → 2 * ρ₀ ≤ |x i - x j|) ∧ ∀ i, ρ₀ ≤ x i ∧ ρ₀ ≤ 1 - x i := by
    obtain ⟨d, hd, hds⟩ := DefectTQFT.Plane.exists_separation x
    have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 2 * ρ ≤ d ∧ ∀ i, ρ ≤ x i ∧ ρ ≤ 1 - x i := by
      refine Filter.Eventually.and ?_ (eventually_all.2 fun i => ?_)
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (half_pos hd))] with ρ hρ
        linarith [show ρ ≤ d / 2 from hρ]
      · exact mem_nhdsWithin_of_mem_nhds (Filter.inter_mem (Iic_mem_nhds (hx i).1.1)
          (Iic_mem_nhds (by linarith [(hx i).1.2] : (0 : ℝ) < 1 - x i)))
    obtain ⟨ρ, ⟨h1, h2⟩, hρ0⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨ρ, hρ0, fun i j hij he => h1.trans (hds i j (hsep i j hij he)), h2⟩
  obtain ⟨H, H', hH, hH', hl, hr, hH2, hHm, hHfix, η, hη, hHc⟩ :=
    DefectTQFT.Plane.exists_shear (e := fun i : N.LegIndex c => level i.1) (x := x) (c := cv)
      (l := fun i _ => x i) hcvs (fun i => contDiff_const) hcv0 (fun i => rfl) hρ₀
      fun i j hij he => hρsep i j hij (by
        cases hi : i.1 <;> cases hj : j.1 <;>
          first | rfl | (exfalso; simp [level, hi, hj] at he))
  have hH'2 : ∀ q, (H' q).2 = q.2 := fun q => by
    conv_rhs => rw [← hr q, hH2]
  have hsides : ∀ b, (H (0, b)).1 = 0 ∧ (H (1, b)).1 = 1 := fun b => by
    refine ⟨congrArg Prod.fst (hHfix (0, b) fun i => Or.inr ?_),
      congrArg Prod.fst (hHfix (1, b) fun i => Or.inr ?_)⟩
    · rw [zero_sub, abs_neg, abs_of_pos (hx i).1.1]; exact (hρx i).1
    · rw [abs_of_pos (by linarith [(hx i).1.2])]; exact (hρx i).2
  have hH'Q : ∀ q, H' q ∈ unitSquare ↔ q ∈ unitSquare := by
    intro q
    conv_rhs => rw [← hr q]
    have key : ∀ a b : ℝ, H (a, b) ∈ unitSquare ↔ ((a, b) : ℝ × ℝ) ∈ unitSquare := fun a b => by
      refine and_congr ?_ (by rw [hH2])
      obtain ⟨e0, e1⟩ := hsides b
      constructor <;> intro hq
      · exact ⟨(hHm b).le_iff_le.1 (e0.trans_le hq.1), (hHm b).le_iff_le.1 (hq.2.trans_eq e1.symm)⟩
      · exact ⟨e0 ▸ (hHm b).monotone hq.1, e1 ▸ (hHm b).monotone hq.2⟩
    exact (key (H' q).1 (H' q).2).symm
  obtain ⟨L, hL, hLi, hL2, hLd, hLQ, hLsides, hLlow, hLhigh⟩ := exists_blend hg hg' hg0 hg1
  set M : ℝ × ℝ → ℝ × ℝ := H' ∘ L with hM
  have hMs : ContDiff ℝ ∞ M := hH'.comp hL
  have hM2 : ∀ q, (M q).2 = q.2 := fun q => (hH'2 _).trans (hL2 q)
  have hMi : Function.Injective M := hr.injective.comp hLi
  have hMQ : ∀ q, M q ∈ unitSquare ↔ q ∈ unitSquare := fun q => (hH'Q _).trans (hLQ q)
  have hMmono : ∀ b, StrictMono fun a => (M (a, b)).1 := fun b a a' haa => by
    have h1 : (L (a, b)).1 < (L (a', b)).1 :=
      strictMono_of_deriv_pos (f := fun a => (L (a, b)).1) (fun y => hLd (y, b)) haa
    refine (hHm b).lt_iff_lt.1 ?_
    have e : ∀ y : ℝ, (H ((M (y, b)).1, b)).1 = (L (y, b)).1 := fun y => by
      conv_rhs => rw [← hr (L (y, b))]
      exact congrArg (fun p => (H p).1) (Prod.ext rfl (hM2 (y, b)).symm)
    rw [e, e]
    exact h1
  have hMd : ∀ q, Function.Injective (fderiv ℝ M q) := fun q => by
    rw [hM, fderiv_comp q (hH'.differentiable (by simp) _) (hL.differentiable (by simp) q),
      ContinuousLinearMap.coe_comp]
    refine Function.Injective.comp ?_ (fderiv_heightMap hL hL2 (hLd q)).1.injective
    have h1 : (fderiv ℝ H (H' (L q))).comp (fderiv ℝ H' (L q)) = ContinuousLinearMap.id ℝ _ := by
      rw [← fderiv_comp (L q) (hH.differentiable (by simp) _) (hH'.differentiable (by simp) _),
        show H ∘ H' = id from funext hr, fderiv_id]
    intro v w e
    have e1 := DFunLike.congr_fun h1 v
    have e2 := DFunLike.congr_fun h1 w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1 e2
    rw [← e1, ← e2, e]
  have hMleg : ∀ j : N.LegIndex c, ∀ b, |b - level j.1| < η → |b - level j.1| < 1 / 3 →
      M (cc j, b) = (cv j b, b) := fun j b h1 h3 => by
    have hLb : L (cc j, b) = (x j, b) := by
      have := hgc j
      cases htop : j.1 <;> rw [htop] at h3 this <;> simp [level] at h3 <;> rw [abs_lt] at h3
      · rw [hLlow _ _ (by linarith), this]
      · rw [hLhigh _ _ (by linarith), this]
    show H' (L (cc j, b)) = _
    rw [hLb, ← hHc j b h1, hl]
  have hccI : ∀ j, cc j ∈ Ioo (0 : ℝ) 1 := fun j => by
    have hm := strictMono_of_deriv_pos (hg' j.1)
    exact ⟨hm.lt_iff_lt.1 (by rw [hg0, hgc]; exact (hx j).1.1),
      hm.lt_iff_lt.1 (by rw [hg1, hgc]; exact (hx j).1.2)⟩
  -- the small neighbourhood
  set O₂ : Set (ℝ × ℝ) := P ∩ G₁ ⁻¹' (V \ bad)
  have hO₂ : IsOpen O₂ := by
    have : O₂ = P ∩ (O₁ ∩ G₁ ⁻¹' (V \ bad)) := by
      ext q
      exact ⟨fun h => ⟨h.1, h.1.2, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [this]
    exact hP.inter (hG₁s.continuousOn.isOpen_inter_preimage hO₁ (hV.sdiff hbad))
  have hQO₂ : unitSquare ⊆ O₂ := fun q hq => by
    refine ⟨hQP hq, ?_⟩
    have hm : G₁ q ∈ N.plaque c '' unitSquare := ⟨q, hq, (hG₁q q hq).2.symm⟩
    exact ⟨hcV hm, disjoint_left.1 hbadc hm⟩
  obtain ⟨μ, hμ, hμO, hμη, hμ3, hμε⟩ : ∃ μ > (0 : ℝ),
      Icc (-μ) (1 + μ) ×ˢ Icc (-μ) (1 + μ) ⊆ M ⁻¹' O₂ ∧ μ < η ∧ μ < 1 / 3 ∧
        ∀ j, 2 * μ ≤ ε j := by
    obtain ⟨δ, hδ, hδO⟩ := (isCompact_Icc.prod isCompact_Icc).exists_thickening_subset_open
      (hO₂.preimage hMs.continuous) fun q hq => hQO₂ ((hMQ q).2 hq)
    have hev : ∀ᶠ μ in 𝓝[>] (0 : ℝ), μ < δ ∧ μ < η ∧ μ < 1 / 3 ∧ ∀ j, 2 * μ ≤ ε j := by
      refine Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)) ?_
      refine Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hη)) ?_
      refine Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num)))
        (eventually_all.2 fun j => ?_)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (half_pos (hε j)))] with ν hν
      linarith [show ν ≤ ε j / 2 from hν]
    obtain ⟨μ, ⟨h1, h2, h3, h4⟩, h0⟩ := (hev.and self_mem_nhdsWithin).exists
    have h0' : (0 : ℝ) < μ := h0
    refine ⟨μ, h0', fun q hq => hδO ?_, h2, h3, h4⟩
    rw [Metric.mem_thickening_iff]
    refine ⟨(max 0 (min q.1 1), max 0 (min q.2 1)),
      ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩,
        le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, ?_⟩
    have key : ∀ t ∈ Icc (-μ) (1 + μ), |t - max 0 (min t 1)| ≤ μ := fun t ht => by
      rcases le_total t 1 with h | h
      · rw [min_eq_left h]
        rcases le_total t 0 with h' | h'
        · rw [max_eq_left h', abs_le]; constructor <;> linarith [ht.1]
        · rw [max_eq_right h', sub_self, abs_zero]; exact h0'.le
      · rw [min_eq_right h, max_eq_right zero_le_one, abs_le]
        constructor <;> linarith [ht.2]
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact (max_le (key _ hq.1) (key _ hq.2)).trans_lt h1
  obtain ⟨φ₀, hφ₀, hφ₀', hφ₀id, hφ₀b⟩ := SmoothReparam.exists_clamp
    (a := 1 / 2) (b := 1 / 2 + μ) (by norm_num) (by linarith)
  set φ : ℝ → ℝ := fun t => 1 / 2 + φ₀ (t - 1 / 2) with hφdef
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.add (hφ₀.comp (contDiff_id.sub contDiff_const))
  have hφd : ∀ t, HasDerivAt φ (deriv φ₀ (t - 1 / 2)) t := fun t => by
    have h := ((hφ₀.differentiable (by simp)) (t - 1 / 2)).hasDerivAt.comp t
      ((hasDerivAt_id t).sub_const (1 / 2))
    exact (h.const_add (1 / 2)).congr_deriv (by simp)
  have hφm : StrictMono φ := strictMono_of_deriv_pos fun t => by
    rw [(hφd t).deriv]; exact hφ₀' _
  have hφid : ∀ t ∈ Icc (0 : ℝ) 1, φ t = t := fun t ht => by
    show 1 / 2 + φ₀ _ = t
    rw [hφ₀id _ (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
    ring
  have hφb : ∀ t, φ t ∈ Ioo (-μ) (1 + μ) := fun t => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hφ₀b (t - 1 / 2))
    constructor <;> simp only [φ] <;> linarith
  have hrl : 0 < r - l := sub_pos.2 hlr
  set S : ℝ × ℝ → ℝ × ℝ := fun q => (φ ((q.1 - l) / (r - l)), φ (3 * q.2 - 1)) with hS
  have hSs : ContDiff ℝ ∞ S :=
    (hφ.comp ((contDiff_fst.sub contDiff_const).div_const _)).prodMk
      (hφ.comp ((contDiff_const.mul contDiff_snd).sub contDiff_const))
  have hSi : Function.Injective S := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.mk_inj.1 h
    have h1' := hφm.injective h1
    rw [div_eq_div_iff hrl.ne' hrl.ne'] at h1'
    have h2' := hφm.injective h2
    exact Prod.ext (by nlinarith) (by linarith)
  have hSO : ∀ q, M (S q) ∈ O₂ := fun q =>
    hμO ⟨Ioo_subset_Icc_self (hφb _), Ioo_subset_Icc_self (hφb _)⟩
  have hSp : ∀ q, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation) S q := fun q => by
    have hd : HasFDerivAt S (((deriv φ₀ ((q.1 - l) / (r - l) - 1 / 2) / (r - l)) •
        ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((deriv φ₀ (3 * q.2 - 1 - 1 / 2) * 3) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
      refine ((((hφd _).comp q.1 (((hasDerivAt_id q.1).sub_const l).div_const
        (r - l))).congr_deriv ?_).comp_hasFDerivAt q hasFDerivAt_fst).prodMk
        ((((hφd _).comp q.2 (((hasDerivAt_id q.2).const_mul (3 : ℝ)).sub_const
          1)).congr_deriv ?_).comp_hasFDerivAt q hasFDerivAt_snd) <;>
        simp [div_eq_mul_inv]
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos planeOrientation ?_
    rw [hd.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
    exact mul_pos (div_pos (hφ₀' _) hrl) (mul_pos (hφ₀' _) (by norm_num))
  set Ψ : ℝ × ℝ → X.carrier := fun q => G₁ (M (S q)) with hΨ
  have hΨeq : ∀ q, Ψ q = G (af (M (S q))) := fun q => rfl
  have hΨs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Ψ := fun q =>
    ContMDiffAt.comp (g := G₁) (f := M ∘ S) q
      (hG₁s.contMDiffAt (hO₁.mem_nhds (hSO q).1.2)) (hMs.comp hSs).contMDiff.contMDiffAt
  have hΨp : ∀ q, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt
      X.orientation Ψ q := fun q =>
    Manifold.Orientation.PreservesAt.comp (f := M ∘ S) (hSO q).1.1
      (Manifold.Orientation.PreservesAt.comp (f := S)
        (preservesAt_heightMap hMs hM2 (fun b => (hMmono b).monotone) (hMd _)) (hSp q)
        (hMs.contMDiff.mdifferentiableAt (by simp)) (hSs.contMDiff.mdifferentiableAt (by simp)))
      ((hG₁s.contMDiffAt (hO₁.mem_nhds (hSO q).1.2)).mdifferentiableAt (by simp))
      ((hMs.comp hSs).contMDiff.mdifferentiableAt (by simp))
  have hΨi : Function.Injective Ψ := fun p q h =>
    hSi (hMi (haf_inj (hG.injOn (hSO p).1.2 (hSO q).1.2 h)))
  have hΨR : range Ψ ⊆ V \ bad := range_subset_iff.2 fun q => (hSO q).2
  have hplace : ∀ j, φ ((l + cc j * (r - l) - l) / (r - l)) = cc j := fun j => by
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hrl.ne',
      hφid _ (Ioo_subset_Icc_self (hccI j))]
  -- heights beyond a base
  have hside : ∀ top t, t ∈ sideHeights top ↔ 0 ≤ (φ (3 * t - 1) - level top) * outward top := by
    intro top t
    cases top <;> simp [sideHeights, level, outward]
    · constructor <;> intro h
      · exact (hφm.monotone (show 3 * t - 1 ≤ 0 by linarith)).trans_eq (hφid 0 (by simp))
      · have := hφm.le_iff_le.1 (h.trans_eq (hφid 0 (by simp)).symm)
        linarith
    · constructor <;> intro h
      · exact (hφid 1 (by simp)).symm.trans_le (hφm.monotone (show 1 ≤ 3 * t - 1 by linarith))
      · have := hφm.le_iff_le.1 ((hφid 1 (by simp)).trans_le h)
        linarith
  have hwin : ∀ top t, t ∈ sideHeights top →
      |φ (3 * t - 1) - level top| < η ∧ |φ (3 * t - 1) - level top| < 1 / 3 ∧
        (2 * φ (3 * t - 1) - 1) * outward top ∈ Icc 1 (1 + 2 * μ) := by
    intro top t ht
    have h := (hside top t).1 ht
    have hb := hφb (3 * t - 1)
    have habs : |φ (3 * t - 1) - level top| ≤ μ := by
      cases top <;> simp [level, outward] at h ⊢ <;> rw [abs_le] <;>
        constructor <;> linarith [hb.1, hb.2]
    refine ⟨habs.trans_lt hμη, habs.trans_lt hμ3, ?_⟩
    obtain ⟨a1, a2⟩ := abs_le.1 habs
    cases top <;> simp [level, outward] at h a1 a2 ⊢ <;> constructor <;> linarith
  have hline : ∀ j : N.LegIndex c, ∀ t, t ∈ sideHeights j.1 →
      af (M (S (l + cc j * (r - l), t))) =
        (f j (2 * φ (3 * t - 1) - 1), 2 * φ (3 * t - 1) - 1) := fun j t ht => by
    obtain ⟨h1, h2, -⟩ := hwin j.1 t ht
    show af (M (φ ((l + cc j * (r - l) - l) / (r - l)), φ (3 * t - 1))) = _
    rw [hplace, hMleg j _ h1 h2]
    simp only [af, cv]
    exact Prod.ext (by ring) rfl
  have hrange : ∀ q, Ψ q ∈ (𝓡∂ 2).interior X.carrier := fun q =>
    hG.isOpen_image.2 ⟨_, (hSO q).1.2, rfl⟩
  have hbij : ∀ q, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Ψ q) := fun q =>
    bijective_of_isPositivePair (isPositivePair_of_preservesAt (hΨp q))
  -- a ribbon in the plane
  have hrib : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q, (N.strand ρ s).1 = Ψ q → ∃ j : N.LegIndex c,
      (legAt j).1 = ρ ∧ |s - level (!j.1)| < σ j ∧ q.1 = l + cc j * (r - l) ∧
        q.2 ∈ sideHeights j.1 := by
    intro ρ s hs q he
    have hnb := (hΨR (mem_range_self q)).2
    rw [← he] at hnb
    obtain ⟨j, hj, hjs⟩ : ∃ j : N.LegIndex c, (legAt j).1 = ρ ∧ |s - level (!j.1)| < σ j := by
      by_contra hno
      push Not at hno
      exact hnb (Or.inr (mem_iUnion.2 ⟨ρ, s, ⟨hs, mem_iInter₂.2 hno⟩, rfl⟩))
    refine ⟨j, hj, hjs, ?_⟩
    obtain ⟨q', hq', he', h1, h2⟩ := hfwd j |s - level (!j.1)| ⟨abs_nonneg _, hjs.le⟩
    have hss : level (!j.1) - outward (!j.1) * |s - level (!j.1)| = s := by
      cases j.1 <;> simp [level, outward]
      · rw [abs_of_nonpos (by linarith [hs.2])]; ring
      · exact hs.1
    rw [hss, hj, he] at he'
    obtain rfl : q' = af (M (S q)) := hG.injOn hq' (hSO q).1.2 (he'.trans (hΨeq q))
    have hb : (M (S q)).2 = φ (3 * q.2 - 1) := hM2 _
    simp only [af, hb] at h1 h2
    have hq2 : q.2 ∈ sideHeights j.1 := by
      rw [hside]
      cases htop : j.1 <;> simp [htop, level, outward] at h2 ⊢ <;> linarith
    refine ⟨?_, hq2⟩
    have h3 := hline j q.2 hq2
    have : S q = S (l + cc j * (r - l), q.2) := hMi (haf_inj (by
      rw [h3]
      simp only [af, hb]
      exact Prod.ext h1 rfl))
    exact congrArg Prod.fst (hSi this)
  refine ⟨Ψ, ⟨hΨs, hΨi, hΨp, hrange, ?_, fun c' hc' => ?_, fun j => ?_, fun j t ht => ?_,
    fun ρ s hs q he => ?_⟩, fun y hy => (hΨR hy).1⟩
  · -- the square
    have hrect : ∀ q ∈ unitSquare, Ψ (rectPoint l r q) = N.plaque c (M q) := fun q hq => by
      show G₁ (M (φ ((l + q.1 * (r - l) - l) / (r - l)), φ (3 * ((1 + q.2) / 3) - 1))) = _
      rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hrl.ne', hφid _ hq.1,
        show 3 * ((1 + q.2) / 3) - 1 = q.2 by ring, hφid _ hq.2]
      exact (hG₁q _ ((hMQ _).2 hq)).2
    have hcpt : CompactSpace unitSquare :=
      isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
    let e : unitSquare ≃ unitSquare := Equiv.ofBijective (fun q => ⟨M q.1, (hMQ _).2 q.2⟩)
      ⟨fun p q h => Subtype.ext (hMi (congrArg Subtype.val h)), fun q => by
        have hq : H q.1 ∈ unitSquare := (hH'Q _).1 (by rw [hl]; exact q.2)
        obtain ⟨a, -, e⟩ := intermediate_value_Icc (f := fun a => (L (a, q.1.2)).1)
          zero_le_one ((continuous_fst.comp hL.continuous).comp
            (continuous_id.prodMk continuous_const)).continuousOn
          (show (H q.1).1 ∈ Icc (L (0, q.1.2)).1 (L (1, q.1.2)).1 by
            rw [(hLsides _).1, (hLsides _).2]
            exact hq.1)
        have hp : M (a, q.1.2) = q.1 := by
          show H' (L (a, q.1.2)) = q.1
          rw [show L (a, q.1.2) = H q.1 from Prod.ext e (by rw [hL2, hH2]), hl]
        exact ⟨⟨(a, q.1.2), (hMQ _).1 (by rw [hp]; exact q.2)⟩, Subtype.ext hp⟩⟩
    refine ⟨Continuous.homeoOfEquivCompactToT2 (f := e)
      ((hMs.continuous.comp continuous_subtype_val).subtype_mk _), fun q => hrect q.1 q.2,
      fun q => ⟨?_, ?_⟩, fun q q' he _ hle => ?_⟩
    · show (M q.1).2 = 0 ↔ _
      rw [hM2]
    · show (M q.1).2 = 1 ↔ _
      rw [hM2]
    · show (M q.1).1 ≤ (M q'.1).1
      rw [show q.1 = (q.1.1, q.1.2) from rfl,
        show q'.1 = (q'.1.1, q.1.2) from Prod.ext rfl he.symm]
      exact (hMmono _).monotone hle
  · exact disjoint_left.2 fun y hy hyR => (hΨR hyR).2 (Or.inl (mem_biUnion hc' hy))
  · -- the start of a leg
    rw [(hx j).2, ← (hG₁q _ (mk_level_mem_unitSquare (hx j).1 j.1)).2]
    show G₁ (x j, level j.1) =
      G₁ (M (φ ((l + cc j * (r - l) - l) / (r - l)), φ (3 * ((1 + level j.1) / 3) - 1)))
    rw [hplace, show 3 * ((1 + level j.1) / 3) - 1 = level j.1 by ring,
      hφid _ (level_mem_Icc _), hMleg j _ (by simpa using hη) (by simp), hcv0]
  · -- the half lines
    obtain ⟨-, -, hI⟩ := hwin j.1 t ht
    obtain ⟨-, u, hu, he⟩ := hback j (2 * φ (3 * t - 1) - 1)
      ⟨hI.1, hI.2.trans (by linarith [hμε j])⟩
    refine ⟨level (!j.1) - outward (!j.1) * u, ?_, ?_⟩
    · cases j.1 <;> simp [level, outward] <;> constructor <;> linarith [hu.1, hu.2, hσ1 j]
    · rw [← he, hΨeq, hline j t ht]
  · -- the ribbons
    obtain ⟨j, hj, hjs, hq1, hq2⟩ := hrib ρ s hs q he
    refine ⟨j, hj, hq1, hq2, ?_⟩
    subst hj
    set pt : ℝ → X.carrier := fun u => (N.strand (legAt j).1 u).1 with hpt
    have hopen := Clasper.SupportedIsotopy.isOpen_image_of_bijective_mfderiv
      (j := Ψ) isOpen_univ (fun _ _ => BoundarylessManifold.isInteriorPoint) hΨs.contMDiffOn
      fun z _ => hbij z
    set kk : ℝ → ℝ × ℝ := invFunOn Ψ univ ∘ pt with hkk
    have hks : kk s = q := by
      show invFunOn Ψ univ (pt s) = q
      rw [show pt s = Ψ q from he]
      exact hΨi.injOn.leftInvOn_invFunOn (mem_univ q)
    have hmemW : pt s ∈ Ψ '' univ := ⟨q, mem_univ q, he.symm⟩
    have hsm : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ kk (Icc 0 1) s :=
      ContMDiffAt.comp_contMDiffWithinAt s
        (show ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ (invFunOn Ψ univ) (pt s) by
          rw [show pt s = Ψ q from he]
          exact Clasper.SupportedIsotopy.contMDiffAt_invFunOn isOpen_univ
            (fun _ _ => BoundarylessManifold.isInteriorPoint) hΨs.contMDiffOn hΨi.injOn
            (fun z _ => hbij z) (mem_univ q))
        (N.contMDiffOn_fst_strand _ s hs)
    obtain ⟨w, hw⟩ : ∃ w, HasDerivWithinAt kk w (Icc 0 1) s :=
      ⟨_, ((contMDiffWithinAt_iff_contDiffWithinAt.1 hsm).differentiableWithinAt
        (by simp)).hasDerivWithinAt⟩
    -- near `s` the ribbon stays on the half line
    have hev : ∀ᶠ u in 𝓝[Icc 0 1] s,
        pt u ∈ Ψ '' univ ∧ |u - level (!j.1)| < σ j ∧ (kk u).1 = q.1 := by
      have h1 : ∀ᶠ u in 𝓝[Icc 0 1] s, pt u ∈ Ψ '' univ :=
        (N.continuousOn_fst_strand _ s hs).eventually_mem (hopen.1.mem_nhds hmemW)
      have h2 : ∀ᶠ u in 𝓝[Icc 0 1] s, |u - level (!j.1)| < σ j :=
        mem_nhdsWithin_of_mem_nhds ((isOpen_lt (continuous_id.sub continuous_const).abs
          continuous_const).mem_nhds hjs)
      obtain ⟨δ, hδ, hδs⟩ :=
        DefectTQFT.Plane.exists_separation fun i : N.LegIndex c => l + cc i * (r - l)
      have h3 : ∀ᶠ u in 𝓝[Icc 0 1] s, |(kk u).1 - q.1| < δ := by
        have ht : Tendsto (fun u => |(kk u).1 - q.1|) (𝓝[Icc 0 1] s) (𝓝 0) := by
          have h := (((continuous_fst.tendsto _).comp hw.continuousWithinAt).sub_const q.1).abs
          simpa [hks] using h
        exact ht.eventually (gt_mem_nhds hδ)
      filter_upwards [h1, h2, h3, self_mem_nhdsWithin] with u hu1 hu2 hu3 huI
      refine ⟨hu1, hu2, ?_⟩
      obtain ⟨i, -, -, hi1, -⟩ := hrib _ u huI (kk u) (invFunOn_eq hu1).symm
      by_contra hne
      rw [hi1, hq1] at hu3 hne
      exact (hδs i j hne).not_gt hu3
    have hw1 : w.1 = 0 := by
      have ha := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hw
      have hb : HasDerivWithinAt (fun u => (kk u).1) 0 (Icc 0 1) s :=
        (hasDerivWithinAt_const s _ q.1).congr_of_eventuallyEq
          (hev.mono fun u hu => hu.2.2) (by rw [hks])
      exact (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _ ha hb
    have hw2 : 0 ≤ w.2 := by
      have ha : HasDerivWithinAt (fun u => (kk u).2) w.2 (Icc 0 1) s :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hw
      obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhdsWithin_iff.1 hev
      set J := Icc (max 0 (s - δ / 2)) (min 1 (s + δ / 2))
      have hJ : J ⊆ Metric.ball s δ ∩ Icc 0 1 := fun u hu => by
        refine ⟨?_, (le_max_left _ _).trans hu.1, hu.2.trans (min_le_left _ _)⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;>
          linarith [(le_max_right _ _).trans hu.1, hu.2.trans (min_le_right _ _)]
      have hlt : max 0 (s - δ / 2) < min 1 (s + δ / 2) :=
        max_lt (lt_min zero_lt_one (by linarith [hs.1]))
          (lt_min (by linarith [hs.2]) (by linarith))
      have hsJ : s ∈ J := ⟨max_le hs.1 (by linarith), le_min hs.2 (by linarith)⟩
      refine (ha.mono fun u hu => (hJ hu).2).nonneg_of_monotoneOn
        (uniqueDiffWithinAt_iff_accPt.1 (uniqueDiffOn_Icc hlt s hsJ)) fun u hu u' hu' hle => ?_
      rcases hle.eq_or_lt with rfl | hlt'
      · rfl
      obtain ⟨hu1, hu2, -⟩ := hδs (hJ hu)
      obtain ⟨hu1', hu2', -⟩ := hδs (hJ hu')
      have key : ∀ z, pt z ∈ Ψ '' univ →
          (invFunOn G O (pt z)).2 = 2 * φ (3 * (kk z).2 - 1) - 1 := fun z hz => by
        have e : invFunOn G O (Ψ (kk z)) = af (M (S (kk z))) :=
          hG.injOn.leftInvOn_invFunOn (hSO _).1.2
        rw [show Ψ (kk z) = pt z from invFunOn_eq hz] at e
        rw [e]
        show 2 * (M (S (kk z))).2 - 1 = _
        rw [hM2]
      have h := stub_height hG hslice (hσ j).le (hσ1 j) (hfwd j) (hp j) u u' hu2.le hu2'.le
        (hJ hu).2 (hJ hu').2 hlt'
      rw [key u hu1, key u' hu1'] at h
      have := hφm.lt_iff_lt.1 (show φ (3 * (kk u).2 - 1) < φ (3 * (kk u').2 - 1) by linarith)
      show (kk u).2 ≤ (kk u').2
      linarith
    -- the velocity
    let dΨ : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Ψ q
    have hv : (curveVelocity (N.strand (legAt j).1) s).1 = dΨ w := by
      have hu := (uniqueDiffOn_Icc zero_lt_one s hs).uniqueMDiffWithinAt
      have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (Ψ ∘ kk) (Icc 0 1) s
          (dΨ.comp (ContinuousLinearMap.toSpanSingleton ℝ w)) := by
        have hG' : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Ψ (kk s) dΨ := by
          rw [hks]; exact (hΨs.mdifferentiableAt (by simp)).hasMFDerivAt
        exact hG'.comp_hasMFDerivWithinAt s
          (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 hw.hasFDerivWithinAt)
      have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) pt (Icc 0 1) s
          (dΨ.comp (ContinuousLinearMap.toSpanSingleton ℝ w)) :=
        h1.congr_of_eventuallyEq (hev.mono fun u hu => (invFunOn_eq hu.1).symm)
          (invFunOn_eq hmemW).symm
      have h3 := ((hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ))
        (N.strand (legAt j).1 s)).comp_hasMFDerivWithinAt s
        ((N.strand_contMDiffOn (legAt j).1 s hs).mdifferentiableWithinAt
          (n := ∞) (by simp)).hasMFDerivWithinAt).mfderivWithin hu
      have e1 := DFunLike.congr_fun ((h2.mfderivWithin hu).symm.trans h3) (1 : ℝ)
      change dΨ ((1 : ℝ) • w) = _ at e1
      rw [one_smul] at e1
      exact e1.symm
    have hw' : w = w.2 • ((0, 1) : ℝ × ℝ) := Prod.ext (by simp [hw1]) (by simp)
    refine ⟨w.2, lt_of_le_of_ne hw2 fun h0 => ?_, ?_⟩
    · refine (N.isFramedCurve (legAt j).1).velocity_ne_zero hs (Prod.ext ?_ ?_)
      · rw [hv, hw', ← h0]
        simp
      · exact curveVelocity_snd_eq_zero (N.strand_contMDiffOn _) hs (hslice _)
    · rw [hv]
      conv_lhs => rw [hw']
      exact map_smul dΨ _ _

end FieldTheoryResults.RTDefect

end
