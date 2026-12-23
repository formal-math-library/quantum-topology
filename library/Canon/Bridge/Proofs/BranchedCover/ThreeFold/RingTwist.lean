/-
Switching one crossing of a ringed diagram by a full twist.
-/
import Canon.Bridge.Proofs.BranchedCover.ThreeFold.RingLink
import Canon.Bridge.Proofs.BranchedCover.ThreeFold.StrandPair

/-!
# Switching a crossing by a twist

A full twist about the circle in the coordinates at a crossing turns a framed link over a ringed
diagram into an equivalent one with that crossing switched and the circle added; the other rings
stay where they are.

## Main results

* `BranchedCover.RingedDiagram.exists_twist`
-/

open Function Set Filter Topology
open scoped ContDiff

noncomputable section

namespace BranchedCover

open Canon Canon.CrossingModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {M : Canon.Link} {p q : Fin M.numComponents × ℝ} {c : ℝ} {σ m : ℤ}

/-- The coordinates at a crossing along the first branch. -/
theorem pairWindow_first (hm : m = 1 ∨ m = -1) {P : ℂ} {z : ℝ} (hP : P.im = -(z / 4)) :
    pairWindow M p q c σ m (point m P z) = !₂[M.curve p.1 (p.2 + c * z / 16) 0,
      M.curve p.1 (p.2 + c * z / 16) 1, M.curve p.1 (p.2 + c * z / 16) 2 +
        (M.curve q.1 q.2 2 - M.curve p.1 p.2 2) * ((3 * P.re + 3 / 2) / 3)] := by
  rw [pairWindow, toSlab_point hm, hP, Canon.Link.crossingLift]
  ext j
  fin_cases j <;> simp <;> ring_nf

/-- The coordinates at a crossing along the second branch. -/
theorem pairWindow_second (hm : m = 1 ∨ m = -1) (hs : M.shadow p.1 p.2 = M.shadow q.1 q.2)
    {P : ℂ} {z : ℝ} (hP : P.im = z / 4) :
    pairWindow M p q c σ m (point m P z) = !₂[M.curve q.1 (q.2 + c * ((σ : ℝ) * z) / 16) 0,
      M.curve q.1 (q.2 + c * ((σ : ℝ) * z) / 16) 1, M.curve p.1 p.2 2 +
        (M.curve q.1 (q.2 + c * ((σ : ℝ) * z) / 16) 2 - M.curve p.1 p.2 2) *
          ((3 * P.re + 3 / 2) / 3)] := by
  have h0 : M.curve p.1 p.2 0 = M.curve q.1 q.2 0 := congrArg Prod.fst hs
  have h1 : M.curve p.1 p.2 1 = M.curve q.1 q.2 1 := congrArg Prod.snd hs
  rw [pairWindow, toSlab_point hm, hP, Canon.Link.crossingLift]
  ext j
  fin_cases j <;> simp
  · rw [show z / 32 - z / 4 / 8 = 0 by ring, show z / 32 + z / 4 / 8 = z / 16 by ring,
      mul_zero, add_zero, h0, ← mul_div_assoc, ← mul_div_assoc]
    ring
  · rw [show z / 32 - z / 4 / 8 = 0 by ring, show z / 32 + z / 4 / 8 = z / 16 by ring,
      mul_zero, add_zero, h1, ← mul_div_assoc, ← mul_div_assoc]
    ring
  · rw [show z / 32 - z / 4 / 8 = 0 by ring, show z / 32 + z / 4 / 8 = z / 16 by ring,
      mul_zero, add_zero]
    ring_nf

/-- A full twist at a crossing of the components `M` of a framed link switches it and adds the
circle of its coordinates, if the other components keep away from the coordinates. -/
theorem exists_switch_twist {ι : Type*} {R : ι → ℝ → E} {G : SpatialFramedLink}
    (eG : Fin M.numComponents ⊕ ι ≃ Fin G.numComponents)
    (hl : ∀ k, G.curve (eG (.inl k)) = M.curve k) (hr : ∀ j, G.curve (eG (.inr j)) = R j)
    (hsM : M.shadow p.1 p.2 = M.shadow q.1 q.2)
    (hch : M.IsCrossingChart p.1 q.1 p.2 q.2 c) (hc1 : c < 1)
    (havoid : ∀ y ∈ Canon.Link.crossingSlab, ∀ j t,
      R j t ≠ M.crossingLift p.1 q.1 p.2 q.2 c y) :
    ∃ (m : ℤ) (g : Fin M.numComponents → ℝ → ℝ) (G' : SpatialFramedLink)
      (e : Option (Fin M.numComponents ⊕ ι) ≃ Fin G'.numComponents),
      (m = 1 ∨ m = -1) ∧ G'.IsFennRourkeEquivalent G ∧
      (∀ k t, G'.curve (e (some (.inl k))) t = !₂[M.curve k t 0, M.curve k t 1, g k t]) ∧
      (∀ j, G'.curve (e (some (.inr j))) = R j) ∧
      (∀ t, G'.curve (e none) t = pairWindow M p q c 1 m (HopfPair.horizontalCircle t)) ∧
      (∀ k, ContDiff ℝ ∞ (g k) ∧ Periodic (g k) 1) ∧
      (∀ r r' : Fin M.numComponents × ℝ, M.shadow r.1 r.2 = M.shadow r'.1 r'.2 →
        g r.1 r.2 = g r'.1 r'.2 → SameParam r r') ∧
      g p.1 p.2 = M.curve q.1 q.2 2 ∧ g q.1 q.2 = M.curve p.1 p.2 2 ∧
      ∀ r r' : Fin M.numComponents × ℝ, ¬SameParam r r' →
        M.shadow r.1 r.2 = M.shadow r'.1 r'.2 → ¬SameParam r p → ¬SameParam r q →
          g r.1 r.2 = M.curve r.1 r.2 2 := by
  obtain ⟨m, hm, ψ, hψ⟩ := exists_pairBall (σ := 1) hch (.inl rfl)
  have hre : ∀ z, (straight z / 2).re = 1 / 2 ∧ (straight z / 2).im = z / 4 := fun z =>
    ⟨by simp [straight], by simp [straight]; ring⟩
  have hsw : ∀ z, (switched z / 2).im = z / 4 := fun z => by simp [switched]; ring
  have hnorm : ∀ z, |z| ≤ 2 → ‖straight z / 2‖ ≤ 1 ∧ ‖switched z / 2‖ ≤ 1 := fun z hz => by
    obtain ⟨h1, h2⟩ := sq_norm_straight_le hz
    simp only [norm_div, Complex.norm_ofNat, div_le_one (by norm_num : (0 : ℝ) < 2)]
    exact ⟨by nlinarith [norm_nonneg (straight z)], by nlinarith [norm_nonneg (switched z)]⟩
  have hcyl : ∀ (P : ℂ) (z : ℝ), ‖P‖ ≤ 1 → |z| ≤ 2 → point m P z ∈ cylinder := fun P z hP hz =>
    point_mem_cylinder hm hP hz
  obtain ⟨F, eF, hFl, hFr, hFG⟩ : ∃ (F : SpatialFramedLink)
      (eF : Fin M.numComponents ⊕ ι ≃ Fin F.numComponents),
      (∀ k t, F.curve (eF (.inl k)) t = ψ.toFun 1 (M.curve k t)) ∧
      (∀ j t, F.curve (eF (.inr j)) t = ψ.toFun 1 (R j t)) ∧ F.IsFennRourkeEquivalent G :=
    ⟨G.move ψ, eG, fun k t => congrArg (fun v : ℝ → E => ψ.toFun 1 (v t)) (hl k),
      fun j t => congrArg (fun v : ℝ → E => ψ.toFun 1 (v t)) (hr j),
      isFennRourkeEquivalent_of_isotopic (G.isIsotopic_move ψ).isIsotopicUnoriented⟩
  set pL : Fin F.numComponents × ℝ := (eF (.inl p.1), p.2) with hpL
  set qL : Fin F.numComponents × ℝ := (eF (.inl q.1), q.2) with hqL
  -- the crossing is the only part of the link in the cylinder
  have hall : ∀ i t, F.curve i t ∈ cylinder →
      SameParam (pL.1, pL.2 + c * F.curve i t 2 / 16) (i, t) ∨
        SameParam (qL.1, qL.2 + c * (((1 : ℤ) : ℝ) * F.curve i t 2) / 16) (i, t) := by
    intro i t hx
    set x := F.curve i t with hxdef
    have hslab := toSlab_mem_crossingSlab (σ := 1) (.inl rfl) hm fun j =>
      (abs_le_two_of_mem_cylinder hx j).trans_lt (by norm_num)
    obtain ⟨k | j, rfl⟩ := eF.surjective i
    · have hx' : M.curve k t = M.crossingLift p.1 q.1 p.2 q.2 c (toSlab 1 m x) := by
        refine ψ.injective_at 1 ((hFl k t).symm.trans ?_)
        exact (hψ x hx).symm
      rcases hch.inter _ hslab k t hx' with ⟨hk, h0, -, j, hj⟩ | ⟨hk, -, h0, j, hj⟩ <;>
        rw [toSlab_apply] at h0 hj <;> simp at h0 hj
      · exact Or.inl ⟨by simp [hpL, hk], j, by
          simp only [hpL]; linear_combination hj + (-c) * h0⟩
      · exact Or.inr ⟨by simp [hqL, hk], j, by
          simp only [hqL]; push_cast; linear_combination hj + (-c) * h0⟩
    · exfalso
      refine havoid _ hslab j t (ψ.injective_at 1 ((hFr j t).symm.trans ?_))
      exact (hψ x hx).symm
  have hin : ∀ i t, F.curve i t 0 ^ 2 + F.curve i t 1 ^ 2 ≤ 1 → |F.curve i t 2| ≤ 3 / 2 →
      F.curve i t ∈ cylinder := fun i t h1 h2 => ⟨h1, h2.trans (by norm_num)⟩
  have hth : IsPairThrough 1 m F.toLink pL qL c :=
    { dir := .inl rfl
      sign := hm
      pos := hch.pos
      small := hc1
      first := fun z hz => by
        rw [← hψ _ (hcyl _ z (by rw [norm_neg]; exact (hnorm z hz).1) hz),
          pairWindow_first hm (by rw [Complex.neg_im, (hre z).2])]
        refine (hFl p.1 _).trans (congrArg (ψ.toFun 1) ?_)
        ext j; fin_cases j <;> norm_num [(hre z).1] <;> rfl
      second := fun z hz => by
        rw [← hψ _ (hcyl _ z (hnorm z hz).1 hz), pairWindow_second hm hsM (hre z).2]
        refine (hFl q.1 _).trans (congrArg (ψ.toFun 1) ?_)
        ext j; fin_cases j <;> simp [(hre z).1] <;> ring
      meets := fun i t h1 h2 => hall i t (hin i t h1 h2) }
  obtain ⟨J, hJ, eJ, hJc, -, hJs⟩ :=
    SpatialFramedLink.exists_circle_added F hm hth.notMem_twistWall
  obtain ⟨χ, hχc, hχ⟩ := hth.exists_isotopy (J := J.toLink) eJ hJc
  obtain ⟨N, hN⟩ : ∃ N : Fin F.numComponents → ℝ → E, ∀ i t,
      N i t = ψ.invFun 1 (pairFamily 1 m F.toLink pL qL c 1 i t) := ⟨_, fun i t => rfl⟩
  obtain ⟨G', eJ', hG'J, hG'c, hG's⟩ : ∃ (G' : SpatialFramedLink)
      (e : Option (Fin F.numComponents) ≃ Fin G'.numComponents), G'.IsFennRourkeEquivalent J ∧
      (∀ t, G'.curve (e none) t = pairWindow M p q c 1 m (HopfPair.horizontalCircle t)) ∧
      ∀ i t, G'.curve (e (some i)) t = N i t := by
    refine ⟨(J.move χ).move ψ.symm, eJ, Relation.EqvGen.trans _ _ _
      (isFennRourkeEquivalent_of_isotopic ((J.move χ).isIsotopic_move ψ.symm).isIsotopicUnoriented)
      (isFennRourkeEquivalent_of_isotopic (J.isIsotopic_move χ).isIsotopicUnoriented),
      fun t => ?_, fun i t => ?_⟩
    · show ψ.invFun 1 (χ.toFun 1 (J.curve (eJ none) t)) = _
      rw [hJc, hχc]
      have hmem : HopfPair.horizontalCircle t ∈ cylinder := by
        simp [cylinder, HopfPair.horizontalCircle]
      conv_lhs => rw [← hψ _ hmem]
      exact ψ.left_inv 1 _
    · show ψ.invFun 1 (χ.toFun 1 (J.curve (eJ (some i)) t)) = _
      rw [(hJs i t).1, hχ i t, hN]
  -- outside the cylinder nothing has moved
  have hout : ∀ i t, ¬(F.curve i t 0 ^ 2 + F.curve i t 1 ^ 2 ≤ 1 ∧ |F.curve i t 2| ≤ 3 / 2) →
      N i t = ψ.invFun 1 (F.curve i t) := fun i t ht => by
    rw [hN, hth.family_eq_self 1 ht]
  have hfirst : ∀ z, |z| ≤ 2 → ∀ i t, SameParam (pL.1, pL.2 + c * z / 16) (i, t) →
      N i t = pairWindow M p q c 1 m (point m (-(switched z / 2)) z) := fun z hz i t h => by
    rw [hN, hth.family_first hz 1 h, between_one]
    conv_lhs => rw [← hψ _ (hcyl _ z (by rw [norm_neg]; exact (hnorm z hz).2) hz)]
    exact ψ.left_inv 1 _
  have hsecond : ∀ z, |z| ≤ 2 → ∀ i t,
      SameParam (qL.1, qL.2 + c * (((1 : ℤ) : ℝ) * z) / 16) (i, t) →
      N i t = pairWindow M p q c 1 m (point m (switched z / 2) z) := fun z hz i t h => by
    rw [hN, hth.family_second hz 1 h, between_one]
    conv_lhs => rw [← hψ _ (hcyl _ z (hnorm z hz).2 hz)]
    exact ψ.left_inv 1 _
  have hring : ∀ j t, N (eF (.inr j)) t = R j t := fun j t => by
    rw [hout _ t fun h => ?_, hFr, ψ.left_inv]
    rcases hall _ t (hin _ t h.1 h.2) with ⟨e', -⟩ | ⟨e', -⟩ <;>
      simp [hpL, hqL] at e'
  have hshadow : ∀ k t, N (eF (.inl k)) t 0 = M.curve k t 0 ∧
      N (eF (.inl k)) t 1 = M.curve k t 1 := fun k t => by
    by_cases ht : F.curve (eF (.inl k)) t 0 ^ 2 + F.curve (eF (.inl k)) t 1 ^ 2 ≤ 1 ∧
        |F.curve (eF (.inl k)) t 2| ≤ 3 / 2
    · have hz : |F.curve (eF (.inl k)) t 2| ≤ 2 := ht.2.trans (by norm_num)
      rcases hall _ t (hin _ t ht.1 ht.2) with h | h
      · rw [hfirst _ hz _ _ h, pairWindow_first hm (by rw [Complex.neg_im, hsw])]
        obtain ⟨hk, j, hj⟩ := h
        obtain rfl : k = p.1 := by simpa [hpL] using hk.symm
        simp only [hpL] at hj
        constructor <;> (conv_rhs => rw [hj, M.curve_add_int]) <;> simp
      · rw [hsecond _ hz _ _ h, pairWindow_second hm hsM (hsw _)]
        obtain ⟨hk, j, hj⟩ := h
        obtain rfl : k = q.1 := by simpa [hqL] using hk.symm
        simp only [hqL] at hj
        constructor <;> (conv_rhs => rw [hj, M.curve_add_int]) <;> simp
    · rw [hout _ t ht, hFl, ψ.left_inv]
      exact ⟨rfl, rfl⟩
  have hlift : ∀ k t, N (eF (.inl k)) t =
      !₂[M.curve k t 0, M.curve k t 1, N (eF (.inl k)) t 2] := fun k t => by
    ext j; fin_cases j <;> simp [(hshadow k t).1, (hshadow k t).2]
  have hmid : (switched 0 / 2).re = -1 / 2 := by simp [switched, side_zero]
  let e : Option (Fin M.numComponents ⊕ ι) ≃ Fin G'.numComponents :=
    (Equiv.optionCongr eF).trans eJ'
  refine ⟨m, fun k t => N (eF (.inl k)) t 2, G', e, hm,
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ hG'J hJ) hFG,
    fun k t => (hG's _ t).trans (hlift k t),
    fun j => funext fun t => (hG's _ t).trans (hring j t), hG'c,
    fun k => ⟨?_, fun t => ?_⟩, fun r r' hsr hfr => ?_, ?_, ?_,
    fun r r' hne hsr hp hq => ?_⟩
  · simp only [hN]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp
      ((ψ.smooth_inv_at 1).comp ((hth.contDiff_family (eF (.inl k))).comp
        ((contDiff_const (c := (1 : ℝ))).prodMk contDiff_id)))
  · simp only [hN]
    rw [hth.family_periodic 1 (eF (.inl k)) t]
  · simp only [Canon.Link.shadow, Prod.mk.injEq] at hsr
    have hc : G'.curve (eJ' (some (eF (.inl r.1)))) r.2 =
        G'.curve (eJ' (some (eF (.inl r'.1)))) r'.2 := by
      rw [hG's, hG's, hlift r.1, hlift r'.1]
      ext j; fin_cases j
      · simpa using hsr.1
      · simpa using hsr.2
      · simpa using hfr
    obtain ⟨hij, k, hk⟩ := G'.eq_imp _ _ _ _ hc
    exact ⟨by simpa using hij, k, hk⟩
  · have h := hfirst 0 (by norm_num) (eF (.inl p.1)) p.2 ⟨rfl, 0, by simp [hpL]⟩
    show N (eF (.inl p.1)) p.2 2 = _
    rw [h, pairWindow_first hm (by rw [Complex.neg_im, hsw])]
    simp [hmid]
    ring
  · have h := hsecond 0 (by norm_num) (eF (.inl q.1)) q.2 ⟨rfl, 0, by simp [hqL]⟩
    show N (eF (.inl q.1)) q.2 2 = _
    rw [h, pairWindow_second hm hsM (hsw _)]
    simp [hmid]
    norm_num
  · show N (eF (.inl r.1)) r.2 2 = _
    rw [hout _ _ fun ht => ?_, hFl, ψ.left_inv]
    set x := F.curve (eF (.inl r.1)) r.2 with hxdef
    have hx := hin _ _ ht.1 ht.2
    have hslab := toSlab_mem_crossingSlab (σ := 1) (.inl rfl) hm fun j =>
      (abs_le_two_of_mem_cylinder hx j).trans_lt (by norm_num)
    have hx' : M.curve r.1 r.2 = M.crossingLift p.1 q.1 p.2 q.2 c (toSlab 1 m x) := by
      refine ψ.injective_at 1 ((hFl r.1 r.2).symm.trans ?_)
      exact (hψ x hx).symm
    have hxy : M.shadow r'.1 r'.2 = (M.crossingLift p.1 q.1 p.2 q.2 c (toSlab 1 m x) 0,
        M.crossingLift p.1 q.1 p.2 q.2 c (toSlab 1 m x) 1) := by
      rw [← hx', ← hsr]
      rfl
    -- a second branch over a point of one axis is that axis, or the crossing itself
    rcases hch.inter _ hslab r.1 r.2 hx' with ⟨hk, h0, -, j, hj⟩ | ⟨hk, -, h0, j, hj⟩ <;>
      rcases hch.shadow_inter _ hslab r'.1 r'.2 hxy with ⟨hk', h0', j', hj'⟩ | ⟨hk', h0', j', hj'⟩
    · exact hne ⟨hk.trans hk'.symm, j' - j, by push_cast; linarith⟩
    · rw [h0', mul_zero, add_zero] at hj
      exact hp ⟨hk, -j, by push_cast; linarith⟩
    · rw [h0', mul_zero, add_zero] at hj
      exact hq ⟨hk, -j, by push_cast; linarith⟩
    · exact hne ⟨hk.trans hk'.symm, j' - j, by push_cast; linarith⟩

namespace RingedDiagram

variable {D : RingedDiagram} {f : Fin D.link.numComponents → ℝ → ℝ} {ε : ℝ}
  {mid half : Fin D.numRings → ℝ}

/-- A full twist at a crossing switches it and adds the circle of its coordinates. -/
theorem exists_twist {G : SpatialFramedLink} (hG : D.IsRealisedBy G f ε mid half)
    (hf : D.IsSeparating f) {p q : Fin D.link.numComponents × ℝ}
    (hs : D.link.shadow p.1 p.2 = D.link.shadow q.1 q.2) {c : ℝ}
    (hch : (D.link.withHeight D.isGeneric f hf.smooth hf.periodic hf.separates).IsCrossingChart
      p.1 q.1 p.2 q.2 c) (hc1 : c < 1)
    (havoid : ∀ y ∈ Canon.Link.crossingSlab, ∀ j s, |s| ≤ ε →
      D.link.crossingChart p q (c * y 2, c * y 0) ≠ D.segmentPoint j s) (hε : 0 ≤ ε) :
    ∃ (m : ℤ) (f' : Fin D.link.numComponents → ℝ → ℝ) (G' : SpatialFramedLink)
      (e : Option (Fin D.link.numComponents ⊕ Fin D.numRings) ≃ Fin G'.numComponents),
      (m = 1 ∨ m = -1) ∧ G'.IsFennRourkeEquivalent G ∧
      (∀ k, G'.curve (e (some (.inl k))) = D.lift f' k) ∧
      (∀ j, G'.curve (e (some (.inr j))) = D.ring ε mid half j) ∧
      (∀ t, G'.curve (e none) t = pairWindow
        (D.link.withHeight D.isGeneric f hf.smooth hf.periodic hf.separates) p q c 1 m
          (HopfPair.horizontalCircle t)) ∧
      D.IsSeparating f' ∧ f' p.1 p.2 = f q.1 q.2 ∧ f' q.1 q.2 = f p.1 p.2 ∧
      ∀ r r' : Fin D.link.numComponents × ℝ, ¬SameParam r r' →
        D.link.shadow r.1 r.2 = D.link.shadow r'.1 r'.2 → ¬SameParam r p → ¬SameParam r q →
          f' r.1 r.2 = f r.1 r.2 := by
  obtain ⟨eG, hl, hr⟩ := hG
  have hc2 : ∀ k t, (D.link.withHeight D.isGeneric f hf.smooth hf.periodic hf.separates).curve k t
      = !₂[D.link.curve k t 0, D.link.curve k t 1, f k t] := fun k t => rfl
  have hsh : (D.link.withHeight D.isGeneric f hf.smooth hf.periodic hf.separates).shadow =
      D.link.shadow := Canon.Link.shadow_withHeight
  obtain ⟨m, g, G', e, hm, hG', hgl, hgr, hgc, hgs, hsep, hgp, hgq, hgo⟩ :=
    exists_switch_twist (M := D.link.withHeight D.isGeneric f hf.smooth hf.periodic hf.separates)
      (R := D.ring ε mid half) eG hl hr (p := p) (q := q) (by rw [hsh]; exact hs) hch hc1
      fun y hy j t heq => havoid y hy j (ε * Real.cos (2 * Real.pi * t))
        (by rw [abs_mul, abs_of_nonneg hε]
            exact mul_le_of_le_one_right hε (Real.abs_cos_le_one _))
        (by
          have e0 := congrArg (fun v : E => v 0) heq
          have e1 := congrArg (fun v : E => v 1) heq
          simp [ring, Canon.Link.crossingLift, hc2] at e0 e1
          refine Prod.ext ?_ ?_
          · simp only [Canon.Link.crossingChart, Canon.Link.shadow, Prod.fst_add, Prod.fst_sub]
            exact e0.symm
          · simp only [Canon.Link.crossingChart, Canon.Link.shadow, Prod.snd_add, Prod.snd_sub]
            exact e1.symm)
  have hlift : ∀ (k : Fin D.link.numComponents) t,
      G'.curve (e (some (.inl k))) t = D.lift g k t := fun k t => by
    refine (hgl k t).trans ?_
    ext j; fin_cases j <;> simp [lift] <;> rfl
  have h2 : ∀ r : Fin D.link.numComponents × ℝ,
      (D.link.withHeight D.isGeneric f hf.smooth hf.periodic hf.separates).curve r.1 r.2 2 =
        f r.1 r.2 := fun r => Canon.Link.withHeight_apply_two r.1 r.2
  refine ⟨m, g, G', e, hm, hG', fun k => funext (hlift k), hgr, hgc,
    ⟨fun k => (hgs k).1, fun k => (hgs k).2, fun r r' hr' hr'' hsr hfr =>
      D.link.eq_of_sameParam_of_mem hr' hr'' (hsep r r' (by rw [hsh]; exact hsr) hfr)⟩,
    hgp.trans (h2 q), hgq.trans (h2 p),
    fun r r' hne hsr hp hq => (hgo r r' hne (by rw [hsh]; exact hsr) hp hq).trans (h2 r)⟩

end RingedDiagram

end BranchedCover
