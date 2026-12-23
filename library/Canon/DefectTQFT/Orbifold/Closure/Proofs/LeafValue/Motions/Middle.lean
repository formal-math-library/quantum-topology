/-
The middle between four threads made straight, with cuts at given levels.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.CutMoved
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.PlaceBlend
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.SidedBand

/-!
# Straight sides of the middle

A diagram has a band between four threads and finitely many levels ready for cuts, of which only
the ends of the band lie in it.  A move at the cuts and a change of the framings, both near the
band and the levels, make the threads straight lines in the plane of the centres framed to the
viewer, keep all else in a strip between the middle two and give cuts at all the levels.

## Main definitions

* `FurtherProofs.Orbifold.straightThreads`: four straight threads.
* `FurtherProofs.Orbifold.IsStraightBetween`: a band with straight threads outside a strip.

## Main results

* `FurtherProofs.Orbifold.exists_straightMiddle`: the straightened diagram, with the same value.
-/

open CategoryTheory MonoidalCategory Set Filter Function Topology RibbonGraphB
open RibbonGraphB.Diagram FieldTheoryResults.Orbifold
open DefectTQFT.FRS
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- **Four straight threads** over the heights in `I`, in the plane of the centres, framed to the
viewer, with the letters `ℓ`. -/
def straightThreads (ℓ : Fin 4 → C × Bool) (I : Set ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ i, ∃ h ∈ I, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
    z = ((1 / 2, sidePlace i, h), (0, 0, x * outward (ℓ i).2), (y, 0, w), (ℓ i).1)}

/-- **A band with straight threads outside a strip**: the figure outside a strip between the
middle two is the four straight threads, and the coupons that meet the band are in it and in the
strip. -/
def IsStraightBetween (E : Diagram A B) (a b : ℝ) (ℓ : Fin 4 → C × Bool) : Prop :=
  ∃ lo hi, (sidePlace 1 < lo ∧ lo < hi ∧ hi < sidePlace 2) ∧
    {z ∈ E.figure.1 | z.1.2.2 ∈ Icc a b ∧ z.1.2.1 ∉ Ioo lo hi} = straightThreads ℓ (Icc a b) ∧
    ∀ c, ∀ q ∈ unitSquare, (E.plaque c q).2.2 ∈ Icc a b →
      ∀ q' ∈ unitSquare, (E.plaque c q').2.2 ∈ Icc a b ∧ (E.plaque c q').2.1 ∈ Ioo lo hi

/-- The side of the viewer is kept through a move at the cuts. -/
theorem viewer_cutMove {β ξ : ℝ × ℝ → ℝ} (hβ : Differentiable ℝ β) (hξ : Differentiable ℝ ξ)
    (hslope : ∀ p, 0 < 1 + fderiv ℝ ξ p (1, 0)) {p τ w τ' w' : ℝ × ℝ × ℝ}
    (hτ : τ' = fderiv ℝ (cutMove β ξ 1) p τ) (hw : w' = fderiv ℝ (cutMove β ξ 1) p w)
    (h : w.2.1 * τ.2.2 = w.2.2 * τ.2.1 → 0 < viewerPart τ w) :
    w'.2.1 * τ'.2.2 = w'.2.2 * τ'.2.1 → 0 < viewerPart τ' w' := fun e => by
  subst hτ hw
  exact viewerPart_pos_map (keepsViewer_cutMove hβ hξ (hslope _)) h e

/-- Two places of threads as far apart as a bump are the same. -/
theorem eq_of_near_sidePlace {i j : Fin 4} {y : ℝ} (hi : |y - sidePlace i| < 1 / 20)
    (hj : |y - sidePlace j| < 1 / 20) : i = j := by
  rw [abs_lt] at hi hj
  fin_cases i <;> fin_cases j <;> first | rfl |
    (exfalso; norm_num [sidePlace] at hi hj; linarith [hi.1, hi.2, hj.1, hj.2])

/-- The vertical component of a velocity, written with the sign of the pass. -/
theorem exists_scaled_speed (D : Diagram A B) {r : Fin D.graph.ribbons} {s v a : ℝ}
    (hv : (deriv (D.strand r) s).2.2 = v) (hv0 : v ≠ 0) (ha : 0 < a) :
    ∃ x > (0 : ℝ), a * outward (D.graph.dir r) * v = x * outward (D.rowSign r s) := by
  refine ⟨a * |v|, mul_pos ha (abs_pos.2 hv0), ?_⟩
  simp only [Diagram.rowSign, hv]
  rcases lt_or_gt_of_ne hv0 with h | h
  · rw [if_neg h.not_gt, abs_of_neg h]
    cases D.graph.dir r <;> simp [outward]
  · rw [if_pos h, abs_of_pos h]
    ring

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The middle made straight, with cuts.**  A diagram has a band between four threads with the
letters `ℓ` and levels ready for cuts, of which just the ends of the band lie in it.  Then a diagram
with the same value is its image under a move at the cuts resting off a given neighbourhood of
the band and the levels, with framings changed there alone and kept on the side of the viewer; in
the band its threads are straight outside a strip, and it has cuts at the levels with centred
sections that read the rows. -/
theorem exists_straightMiddle (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred)
    (D : Diagram A B) {a b : ℝ} {γ : Fin 4 → ℝ → ℝ × ℝ × ℝ} (h : IsSidedBand D a b γ)
    {ℓ : Fin 4 → C × Bool}
    (hℓ : ∀ i, ∀ z ∈ Icc a b, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s = γ i z →
      D.colouring.ribbon r = (ℓ i).1 ∧ D.rowSign r s = (ℓ i).2)
    {L U : Set ℝ} (hL : HasCutLevels D L) (haL : a ∈ L) (hbL : b ∈ L)
    (honly : ∀ z ∈ L, z ∈ Icc a b → z = a ∨ z = b) (hU : IsOpen U) (hLU : L ⊆ U)
    (habU : Icc a b ⊆ U) :
    ∃ (β ξ : ℝ × ℝ → ℝ) (F : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ) (E : Diagram A B)
      (hE : E.shape = Shape.mk D.graph D.colouring
        (fun r s => cutMove β ξ 1 (D.strand r s)) F (fun c q => cutMove β ξ 1 (D.plaque c q))),
      ContDiff ℝ ∞ β ∧ ContDiff ℝ ∞ ξ ∧ (∀ p, 0 < 1 + fderiv ℝ ξ p (1, 0)) ∧
      (∀ p, p.2 ∉ U → β =ᶠ[𝓝 p] 0 ∧ ξ =ᶠ[𝓝 p] 0) ∧
      (∀ r s, (D.strand r s).2.2 ∉ U → F r s = D.framing r s) ∧
      (∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
        ((D.framing r s).2.1 * (deriv (D.strand r) s).2.2 =
          (D.framing r s).2.2 * (deriv (D.strand r) s).2.1 →
            0 < viewerPart (deriv (D.strand r) s) (D.framing r s)) →
        (F r s).2.1 * (deriv ((E.ofShape _ hE).strand r) s).2.2 =
          (F r s).2.2 * (deriv ((E.ofShape _ hE).strand r) s).2.1 →
            0 < viewerPart (deriv ((E.ofShape _ hE).strand r) s) (F r s)) ∧
      E.presentedVal hθ hA hB = D.presentedVal hθ hA hB ∧
      IsStraightBetween (E.ofShape _ hE) a b ℓ ∧
      ∀ z ∈ L, ∀ {n : ℕ} (r : Fin n → Fin D.graph.ribbons) (s : Fin n → ℝ), D.IsRowAt z r s →
        (E.ofShape _ hE).toSurface.IsCut z ∧ ∃ X : Boundary C, X.IsCentred ∧
          X.toSurface.IsSection (E.ofShape _ hE).toSurface.figure z ∧
          X.colWord = D.rowWord r s := by
  -- the heights at which something may change
  set U₀ := U ∩ Ioo 0 1 ∩ (L \ {a, b})ᶜ
  have hU₀ : IsOpen U₀ :=
    (hU.inter isOpen_Ioo).inter (hL.finite.sdiff).isClosed.isOpen_compl
  have hab₀ : Icc a b ⊆ U₀ := fun z hz => ⟨⟨habU hz, h.pos.trans_le hz.1,
    hz.2.trans_lt h.lt_one⟩, fun hm => hm.2 (honly z hm.1 hz)⟩
  obtain ⟨δ, γ', ξ₁, lo, hi, hδ, ⟨h0δ, h1δ, hδU⟩, hγ', hfol, hξ₁, hs₁, hξ₁U, hξ₁e, hstr,
    ⟨hlo, hlh, hhi⟩, hgap⟩ := h.exists_slide hU₀ hab₀
  set band := Ioo (a - δ) (b + δ)
  have hbandU : band ⊆ U₀ := fun z hz => hδU (Ioo_subset_Icc_self hz)
  have habband : Icc a b ⊆ band := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hnoface : ∀ top, level top ∉ U₀ := fun top hm => level_notMem_openUnit top hm.1.2
  have hξ₁d : Differentiable ℝ ξ₁ := hξ₁.differentiable (by simp)
  obtain ⟨D₁, hD₁, hv₁⟩ := exists_cutMoved hθ hA hB D (β := fun _ => 0) contDiff_const hξ₁ hs₁
    hξ₁e (fun y top => ⟨EventuallyEq.rfl, hξ₁U (y, level top) (hnoface top)⟩)
    fun x _ hx l _ => by simpa using hx
  set S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := cutMove (fun _ => 0) ξ₁ 1
  have hS : ∀ p, S p = (p.1, p.2.1 + ξ₁ p.2, p.2.2) := fun p => by simp [S, cutMove]
  have hmono₁ : ∀ z, StrictMono fun u => u + ξ₁ (u, z) := fun z => by
    simpa using strictMono_slide hξ₁d hs₁ (right_mem_Icc.2 zero_le_one) z
  have hinj₁ : ∀ p q, (S p).2 = (S q).2 → p.2 = q.2 := fun p q e => by
    simp only [hS, Prod.mk.injEq] at e
    obtain ⟨e₁, e₂⟩ := e
    rw [show p.2 = (p.2.1, q.2.2) from Prod.ext rfl e₂] at e₁
    exact Prod.ext ((hmono₁ q.2.2).injective e₁) e₂
  set D₁' := D₁.ofShape _ hD₁
  have hSd : Differentiable ℝ S := fun p => by
    rw [show S = fun p : ℝ × ℝ × ℝ => (p.1, p.2.1 + ξ₁ p.2, p.2.2) from funext hS]
    fun_prop
  -- the threads after the slide
  set d : Fin 4 → ℝ → ℝ := fun i z => (γ' i z).1
  have hd : ∀ i, ContDiffOn ℝ ∞ (d i) band := fun i => (hγ' i).1.fst
  have hside : ∀ i, ∀ z ∈ Icc a b, S (γ i z) = (d i z, sidePlace i, z) := fun i z hz => by
    have e := hstr z (habband hz) i
    rw [(hγ' i).2 hz] at e
    have hz' := h.height i z hz
    have hp : (γ i z).2 = ((γ i z).2.1, z) := Prod.ext rfl hz'
    rw [hS, hp]
    simp only [d, (hγ' i).2 hz]
    rw [e]
  have hev₁ : ∀ i, ∀ z ∈ Icc a b, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s = γ i z →
      ∀ᶠ v in 𝓝 s, (D.strand r v).2.2 ∈ band ∧
        S (D.strand r v) = (d i (D.strand r v).2.2, sidePlace i, (D.strand r v).2.2) := by
    intro i z hz r s hs e
    have ht : Tendsto (fun v => (D.strand r v).2.2) (𝓝 s) (𝓝 z) := by
      have := (D.strand_contDiff r).continuous.snd.snd.tendsto s
      rwa [e, h.height i z hz] at this
    filter_upwards [hfol i z hz r s hs e, ht.eventually (isOpen_Ioo.mem_nhds (habband hz))]
      with v hv hvb
    refine ⟨hvb, ?_⟩
    have e' := hstr _ hvb i
    rw [← hv] at e'
    simp only [hS, d, ← hv]
    exact Prod.ext rfl (Prod.ext e' rfl)
  have hclass : ∀ x ∈ D.support, x.2.2 ∈ Icc a b →
      (∃ i, x = γ i x.2.2) ∨ (S x).2.1 ∈ Ioo lo hi := fun x hx hxz => by
    by_cases hi' : ∀ i, x ≠ γ i x.2.2
    · exact .inr (by rw [hS]; exact hgap x hx hxz hi')
    · push Not at hi'
      exact .inl hi'
  have hsideNot : ∀ i, sidePlace i ∉ Icc lo hi := fun i hm => sidePlace_notMem_Ioo i
    ⟨hlo.trans_le hm.1, hm.2.trans_lt hhi⟩
  have hat : ∀ i, ∀ z ∈ Icc a b, ∀ x ∈ D.support, (S x).2 = (sidePlace i, z) → x = γ i z := by
    intro i z hz x hx e
    have ez : x.2.2 = z := by
      have := congrArg Prod.snd e
      simpa [hS] using this
    have ey : (S x).2.1 = sidePlace i := congrArg Prod.fst e
    rcases hclass x hx (ez ▸ hz) with ⟨j, hj⟩ | hj
    · rw [ez] at hj
      rw [hj, hside j z hz] at ey
      rw [hj, strictMono_sidePlace.injective ey]
    · exact absurd (Ioo_subset_Icc_self (ey ▸ hj)) (hsideNot i)
  have hcoupon : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∈ Icc a b →
      ∀ i, D.plaque c q ≠ γ i (D.plaque c q).2.2 := fun c q hq hz i e => by
    have hc := h.coupon c q hq hz
    rw [e, h.height i _ hz] at hc
    have hmo := (h.ordered _ hz).monotone
    rcases (show i ≤ 1 ∨ (2 : Fin 4) ≤ i by fin_cases i <;> decide) with hi' | hi'
    · exact absurd hc.1 (hmo hi').not_gt
    · exact absurd hc.2 (hmo hi').not_gt
  -- the closed sets in front that the threads avoid
  set P₁ : Set (ℝ × ℝ) := ⋃ c, (fun q => (S (D.plaque c q)).2) '' unitSquare
  set bad := fun r => Icc (0 : ℝ) 1 ∩ {s | (D.framing r s).2.1 * (deriv (D.strand r) s).2.2 =
      (D.framing r s).2.2 * (deriv (D.strand r) s).2.1 ∧
    viewerPart (deriv (D.strand r) s) (D.framing r s) ≤ 0}
  have hbadc : ∀ r, IsCompact (bad r) := fun r => by
    have hd : Continuous (deriv (D.strand r)) := (D.strand_contDiff r).continuous_deriv (by simp)
    have hw : Continuous (D.framing r) := (D.framing_contDiff r).continuous
    refine isCompact_Icc.inter_right
      ((isClosed_eq (hw.snd.fst.mul hd.snd.snd) (hw.snd.snd.mul hd.snd.fst)).inter
        (isClosed_le (f := fun s => viewerPart (deriv (D.strand r) s) (D.framing r s)) ?_
          continuous_const))
    unfold viewerPart
    fun_prop
  set Bad : Set (ℝ × ℝ) := ⋃ r, (fun s => (S (D.strand r s)).2) '' bad r
  set mid := Icc (a - δ / 2) (b + δ / 2)
  have hmid : mid ⊆ band := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  set far : Fin 4 → Set (ℝ × ℝ) := fun i =>
    Prod.snd '' (S '' D.support ∩ {x | x.2.2 ∈ mid} ∩ {x | 1 / 2 ≤ |x.1 - d i x.2.2|})
  have hfar : ∀ i, IsClosed (far i) := fun i => by
    have hc : IsClosed ({x : ℝ × ℝ × ℝ | x.2.2 ∈ mid} ∩
        (fun x => |x.1 - d i x.2.2|) ⁻¹' Ici (1 / 2)) :=
      ((continuous_fst.continuousOn.sub ((hd i).continuousOn.comp continuous_snd.snd.continuousOn
        fun x hx => hmid hx)).abs).preimage_isClosed_of_isClosed
        (isClosed_Icc.preimage continuous_snd.snd) isClosed_Ici
    show IsClosed (Prod.snd '' (S '' D.support ∩ _ ∩ _))
    rw [inter_assoc]
    exact (((D.isCompact_support.image hSd.continuous).inter_right hc).image
      continuous_snd).isClosed
  set O : Fin 4 → Set (ℝ × ℝ) := fun i =>
    ({y | |y - sidePlace i| < 1 / 20} \ Icc lo hi) ×ˢ Ioo (a - δ / 2) (b + δ / 2) \
      (P₁ ∪ Bad ∪ far i)
  have hO : ∀ i, IsOpen (O i) := fun i =>
    (((isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).sdiff
      isClosed_Icc).prod isOpen_Ioo).sdiff
      (((isClosed_iUnion_of_finite fun c => ((isCompact_Icc.prod isCompact_Icc).image
        (hSd.continuous.comp (D.plaque_contDiff c).continuous).snd).isClosed).union
      (isClosed_iUnion_of_finite fun r => ((hbadc r).image
        (hSd.continuous.comp (D.strand_contDiff r).continuous).snd).isClosed)).union (hfar i))
  have hseg : ∀ i, (fun z => (sidePlace i, z)) '' Icc a b ⊆ O i := by
    rintro i _ ⟨z, hz, rfl⟩
    refine ⟨⟨⟨by simp, hsideNot i⟩, by linarith [hz.1], by linarith [hz.2]⟩, ?_⟩
    rintro ((hm | hm) | hm)
    · obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 hm
      have ez : (D.plaque c q).2.2 = z := by simpa [hS] using congrArg Prod.snd e
      have hp := hat i z hz _ (.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩)) e
      exact hcoupon c q hq (ez ▸ hz) i (by rw [ez]; exact hp)
    · obtain ⟨r, s, ⟨hs, hb₁, hb₂⟩, e⟩ := mem_iUnion.1 hm
      have hp := hat i z hz _ (.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩)) e
      exact (h.framed i z hz r s hs hp hb₁).not_ge hb₂
    · obtain ⟨x, ⟨⟨⟨p, hp, rfl⟩, -⟩, hx⟩, e⟩ := hm
      obtain rfl := hat i z hz p hp e
      rw [mem_ofPred_eq, hside i z hz] at hx
      norm_num at hx
  choose K hK hsegK hKO using fun i => exists_compact_between
    (isCompact_Icc.image (continuous_const.prodMk continuous_id)) (hO i) (hseg i)
  choose ρ hρ hρ01 hρ1 hρ0 using fun i => exists_contDiff_one_nhds_of_subset_interior
    (t := K i) (isCompact_Icc.image (continuous_const.prodMk continuous_id)).isClosed (hsegK i)
  have hρO : ∀ i y, ρ i y ≠ 0 → y ∈ O i := fun i y hy =>
    hKO i (by_contra fun hn => hy (hρ0 i y hn))
  have honeρ : ∀ i y, ρ i y ≠ 0 → ∀ j, j ≠ i → ρ j y = 0 := fun i y hy j hj =>
    by_contra fun hy' => hj (eq_of_near_sidePlace (hρO j y hy').1.1.1 (hρO i y hy).1.1.1)
  set χs : ℝ × ℝ → ℝ := fun y => ∑ i, ρ i y
  set βs : ℝ × ℝ → ℝ := fun y => ∑ i, ρ i y * (1 / 2 - d i y.2)
  have hsum : ∀ (f : Fin 4 → ℝ → ℝ) i y, ρ i y ≠ 0 → (∑ j, ρ j y * f j y.2) = ρ i y * f i y.2 :=
    fun f i y hy => Finset.sum_eq_single i (fun j _ hj => by simp [honeρ i y hy j hj]) (by simp)
  have hχs : ∀ i y, ρ i y ≠ 0 → χs y = ρ i y := fun i y hy => by
    simpa using hsum (fun _ _ => 1) i y hy
  have hχsO : ∀ y, χs y ≠ 0 → ∃ i, y ∈ O i := fun y hy => by
    obtain ⟨i, -, hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    exact ⟨i, hρO i y hi'⟩
  have hχs01 : ∀ y, χs y ∈ Icc (0 : ℝ) 1 := fun y => by
    refine ⟨Finset.sum_nonneg fun i _ => (hρ01 i y).1, ?_⟩
    by_cases hy : ∃ i, ρ i y ≠ 0
    · obtain ⟨i, hi'⟩ := hy
      rw [hχs i y hi']
      exact (hρ01 i y).2
    · push Not at hy
      simp [χs, hy]
  have hβs : ContDiff ℝ ∞ βs := ContDiff.sum fun i _ => contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y.2 ∈ band
    · exact (hρ i).contDiffAt.mul (contDiffAt_const.sub
        (((hd i).contDiffAt (isOpen_Ioo.mem_nhds hy)).comp y contDiffAt_snd))
    · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [(hK i).isClosed.isOpen_compl.mem_nhds fun hm => hy
        (hmid (Ioo_subset_Icc_self (hKO i hm).1.2))] with w hw
      simp [hρ0 i w hw]
  -- the passes at the levels that are not on the threads
  set U₂ : Set (ℝ × ℝ) :=
    Ioo lo hi ×ˢ band ∪ Ioo 0 1 ×ˢ (U ∩ Ioo 0 1 ∩ (Icc (a - δ) (b + δ))ᶜ)
  have hU₂ : IsOpen U₂ := (isOpen_Ioo.prod isOpen_Ioo).union
    (isOpen_Ioo.prod ((hU.inter isOpen_Ioo).inter isClosed_Icc.isOpen_compl))
  have hdisj : ∀ i y, y ∈ O i → y ∉ U₂ := fun i y hy hm => by
    rcases hm with hm | hm
    · exact hy.1.1.2 (Ioo_subset_Icc_self hm.1)
    · exact hm.2.2 ⟨by linarith [hy.1.2.1], by linarith [hy.1.2.2]⟩
  set P := {x : Fin D.graph.ribbons × ℝ |
    (x.2 ∈ Icc 0 1 ∧ (D.strand x.1 x.2).2.2 ∈ L) ∧ (S (D.strand x.1 x.2)).2 ∈ U₂}
  have : Finite P := ((D.finite_passes hL.finite hL.regular).subset fun x hx => hx.1).to_subtype
  obtain ⟨βi, ξi, hβi, hξi, hβiU, hξiU, hsi, hevi, hdepthi⟩ := exists_cutSlide
    (fun i : P => fun v => S (D.strand i.1.1 v)) (fun i => i.1.2)
    (fun i => D₁'.strand_contDiff _)
    (fun i => by
      simp only [hS]
      rw [(D.hasDerivAt_strand_height _ _).deriv]
      exact hL.regular _ _ i.2.1.1 i.2.1.2)
    (fun i j e => Subtype.ext (hL.places _ _ _ i.2.1.1 _ j.2.1.1 i.2.1.2 (hinj₁ _ _ e)))
    (D.isCompact_support.image hSd.continuous)
    (fun i x hx e => by
      obtain ⟨p, hp, rfl⟩ := hx
      have e₃ := hinj₁ p _ e
      rcases hp with hp | hp
      · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
        have h' := hL.places _ r _ i.2.1.1 _ hs i.2.1.2 e₃.symm
        rw [Prod.mk.injEq] at h'
        rw [h'.1, h'.2]
      · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
        exact absurd (congrArg Prod.snd e₃ ▸ i.2.1.2) (hL.coupon c q hq))
    hU₂ (fun i => i.2.2)
  have hout : ∀ p, p ∉ U₂ → βi =ᶠ[𝓝 p] 0 ∧ ξi =ᶠ[𝓝 p] 0 := fun p hp =>
    ⟨notMem_tsupport_iff_eventuallyEq.1 fun hm => hp (hβiU hm),
      notMem_tsupport_iff_eventuallyEq.1 fun hm => hp (hξiU hm)⟩
  have hξid : Differentiable ℝ ξi := hξi.differentiable (by simp)
  have hmonoi : ∀ z, StrictMono fun u => u + ξi (u, z) := fun z => by
    simpa using strictMono_slide hξid hsi (right_mem_Icc.2 zero_le_one) z
  -- the strip is kept by the second slide
  have hlev : ∀ z ∈ band, ∀ u, u ∉ Ioo lo hi → ξi (u, z) = 0 := fun z hz u hu =>
    (hout (u, z) fun hm => hm.elim (fun hm => hu hm.1) fun hm =>
      hm.2.2 (Ioo_subset_Icc_self hz)).2.self_of_nhds
  have hkeep : ∀ z ∈ band, ∀ u, (u + ξi (u, z) ∈ Ioo lo hi ↔ u ∈ Ioo lo hi) := fun z hz u => by
    have h₀ := hlev z hz lo fun hm => lt_irrefl _ hm.1
    have h₁ := hlev z hz hi fun hm => lt_irrefl _ hm.2
    constructor
    · intro hm
      refine ⟨((hmonoi z).lt_iff_lt (a := lo)).1 ?_, ((hmonoi z).lt_iff_lt (b := hi)).1 ?_⟩
      · simpa [h₀] using hm.1
      · simpa [h₁] using hm.2
    · intro hm
      refine ⟨?_, ?_⟩
      · simpa [h₀] using hmonoi z hm.1
      · simpa [h₁] using hmonoi z hm.2
  have hfix : ∀ i y z, (y + ξi (y, z), z) ∈ O i → ξi (y, z) = 0 ∧ (y, z) ∈ O i := fun i y z hm => by
    have hz : z ∈ band := hmid (Ioo_subset_Icc_self hm.1.2)
    have h0 := hlev z hz y fun hy => hm.1.1.2 (Ioo_subset_Icc_self ((hkeep z hz y).2 hy))
    exact ⟨h0, by rwa [h0, add_zero] at hm⟩
  have hinner : ∀ z, z ∉ U ∩ Ioo 0 1 → ∀ y, (y, z) ∉ U₂ := fun z hz y hm => by
    rcases hm with hm | hm
    · exact hz (hbandU hm.2).1
    · exact hz hm.2.1
  have hρface : ∀ z, z ∉ U ∩ Ioo 0 1 → ∀ y, βs =ᶠ[𝓝 (y, z)] 0 ∧ χs =ᶠ[𝓝 (y, z)] 0 :=
    fun z hz y => by
    have hn : ∀ᶠ w in 𝓝 (y, z), ∀ i, ρ i w = 0 := eventually_all.2 fun i =>
      ((hK i).isClosed.isOpen_compl.eventually_mem (x := (y, z)) fun hm =>
        hz (hbandU (hmid (Ioo_subset_Icc_self (hKO i hm).1.2))).1).mono fun w hw => hρ0 i w hw
    exact ⟨hn.mono fun w hw => by simp [βs, hw], hn.mono fun w hw => by simp [χs, hw]⟩
  set β₂ : ℝ × ℝ → ℝ := fun y => βi y + βs y
  have hβ₂ : ContDiff ℝ ∞ β₂ := hβi.add hβs
  obtain ⟨D₂, hD₂, hv₂⟩ := exists_cutMoved hθ hA hB D₁' hβ₂ hξi hsi
    (fun z => by
      have hn : ∀ u : ℝ, u ∉ Ioo (0 : ℝ) 1 → (u, z) ∉ U₂ := fun u hu hm => hm.elim
        (fun hm => hu ⟨(sidePlace_mem 1).1.trans (hlo.trans hm.1.1),
          hm.1.2.trans (hhi.trans (sidePlace_mem 2).2)⟩) fun hm => hu hm.1
      exact ⟨(hout _ (hn 0 (by simp))).2.self_of_nhds, (hout _ (hn 1 (by simp))).2.self_of_nhds⟩)
    (fun y top => by
      have hn := level_notMem_openUnit top
      obtain ⟨h₁, h₂⟩ := hout (y, level top) (hinner _ (fun hm => hn hm.2) y)
      refine ⟨?_, h₂⟩
      filter_upwards [h₁, (hρface _ (fun hm => hn hm.2) y).1] with w hw hw'
      simp [β₂, hw, hw'])
    fun x hx hx01 l hl => by
      have hx' : x ∈ S '' D.support := by
        rcases hx with hm | hm
        · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hm
          exact ⟨_, .inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩), rfl⟩
        · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hm
          exact ⟨_, .inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩), rfl⟩
      by_cases hy : ∃ i, ρ i x.2 ≠ 0
      · obtain ⟨i, hi'⟩ := hy
        have hxO := hρO i _ hi'
        have hnear : |x.1 - d i x.2.2| < 1 / 2 := not_le.1 fun hle => hxO.2
          (.inr ⟨x, ⟨⟨hx', Ioo_subset_Icc_self hxO.1.2⟩, hle⟩, rfl⟩)
        have hb : β₂ x.2 = ρ i x.2 * (1 / 2 - d i x.2.2) := by
          simp only [β₂, βs, (hout _ (hdisj i _ hxO)).1.self_of_nhds, Pi.zero_apply, zero_add,
            hsum (fun i z => 1 / 2 - d i z) i _ hi']
        rw [hb]
        have hm : x.1 + (1 / 2 - d i x.2.2) ∈ Ioo (0 : ℝ) 1 := by
          rw [abs_lt] at hnear
          constructor <;> linarith
        have hw : l * ρ i x.2 ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg hl.1 (hρ01 i x.2).1, mul_le_one₀ hl.2 (hρ01 i x.2).1 (hρ01 i x.2).2⟩
        have := convex_Ioo (0 : ℝ) 1 hx01 hm (sub_nonneg.2 hw.2) hw.1 (sub_add_cancel _ _)
        simp only [smul_eq_mul] at this
        convert this using 1
        ring
      · push Not at hy
        simpa [β₂, βs, hy] using hdepthi x hx' hx01 l hl
  set T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := cutMove β₂ ξi 1
  set D₂' := D₂.ofShape _ hD₂
  have hβ₂d : Differentiable ℝ β₂ := hβ₂.differentiable (by simp)
  have hT : ∀ p, T p = (p.1 + β₂ p.2, p.2.1 + ξi p.2, p.2.2) := fun p => by simp [T, cutMove]
  have hTd : Differentiable ℝ T := fun p => by
    rw [show T = fun p : ℝ × ℝ × ℝ => (p.1 + β₂ p.2, p.2.1 + ξi p.2, p.2.2) from funext hT]
    fun_prop
  have hheight : ∀ p, (T (S p)).2.2 = p.2.2 := fun p => by simp [hT, hS]
  have hvel₁ : ∀ (r : Fin D.graph.ribbons) s, deriv (D₁'.strand r) s =
      fderiv ℝ S (D.strand r s) (deriv (D.strand r) s) :=
    fun r s => deriv_comp_space (hSd _) ((D.strand_contDiff r).differentiable (by simp) _)
  have hvel : ∀ (r : Fin D.graph.ribbons) s, deriv (D₂'.strand r) s =
      fderiv ℝ T (S (D.strand r s)) (deriv (D₁'.strand r) s) :=
    fun r s => deriv_comp_space (hTd _) ((D₁'.strand_contDiff r).differentiable (by simp) _)
  have hspeed : ∀ (r : Fin D.graph.ribbons) s,
      (deriv (D₂'.strand r) s).2.2 = (deriv (D.strand r) s).2.2 := fun r s => by
    rw [hvel, hvel₁, fderiv_cutMove hβ₂d hξid,
      fderiv_cutMove (differentiable_const _) hξ₁d]
  have hgood : ∀ r s, ((D.framing r s).2.1 * (deriv (D.strand r) s).2.2 =
        (D.framing r s).2.2 * (deriv (D.strand r) s).2.1 →
          0 < viewerPart (deriv (D.strand r) s) (D.framing r s)) →
      (D₂'.framing r s).2.1 * (deriv (D₂'.strand r) s).2.2 =
        (D₂'.framing r s).2.2 * (deriv (D₂'.strand r) s).2.1 →
          0 < viewerPart (deriv (D₂'.strand r) s) (D₂'.framing r s) := fun r s hh =>
    viewer_cutMove hβ₂d hξid hsi (hvel r s) rfl
      (viewer_cutMove (differentiable_const _) hξ₁d hs₁ (hvel₁ r s) rfl hh)
  -- the weight of the framings
  set V := U ∩ Ioo 0 1 ∩ (⋃ c, (fun q => (D.plaque c q).2.2) '' unitSquare)ᶜ
  have hV : IsOpen V := (hU.inter isOpen_Ioo).inter (isClosed_iUnion_of_finite fun c =>
    ((isCompact_Icc.prod isCompact_Icc).image
      (D.plaque_contDiff c).continuous.snd.snd).isClosed).isOpen_compl
  set badH : Set ℝ := ⋃ r, (fun s => (D.strand r s).2.2) '' bad r
  have hbadH : IsClosed badH := isClosed_iUnion_of_finite fun r =>
    ((hbadc r).image (D.strand_contDiff r).continuous.snd.snd).isClosed
  obtain ⟨KL, hKL, hLKL, hKLV⟩ := exists_compact_between hL.finite.isCompact (hV.sdiff hbadH)
    fun z hz => (⟨⟨⟨hLU hz, hL.mem hz⟩, fun hm => by
        obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 hm
        exact hL.coupon c q hq (by subst e; exact hz)⟩, fun hm => by
        obtain ⟨r, s, ⟨hs, hb₁, hb₂⟩, e⟩ := mem_iUnion.1 hm
        exact (hL.framed r s hs (by subst e; exact hz) hb₁).not_ge hb₂⟩ : z ∈ V \ badH)
  obtain ⟨χL, hχL, hχL01, hχL1, hχL0⟩ :=
    exists_contDiff_one_nhds_of_subset_interior (t := KL) hL.finite.isClosed hLKL
  set χ : ℝ × ℝ → ℝ := fun y => 1 - (1 - χs y) * (1 - χL y.2)
  have hχ0 : ∀ y, χ y ≠ 0 → χs y ≠ 0 ∨ χL y.2 ≠ 0 := fun y hy => by
    by_contra hc
    push Not at hc
    exact hy (by simp [χ, hc])
  have hslid : ∀ i p, (T (S p)).2 ∈ O i → (S p).2 ∈ O i := fun i p hm => by
    rw [show (T (S p)).2 = ((S p).2.1 + ξi ((S p).2.1, (S p).2.2), (S p).2.2) by simp [hT]] at hm
    exact (hfix i _ _ hm).2
  obtain ⟨E, hE, hv₃⟩ := exists_placeBlendedFramings hθ hA hB D₂' (χ := χ)
    (contDiff_const.sub ((contDiff_const.sub (ContDiff.sum fun i _ => hρ i)).mul
      (contDiff_const.sub (hχL.comp contDiff_snd))))
    (fun y => ⟨sub_nonneg.2 (mul_le_one₀ (sub_le_self _ (hχs01 y).1)
        (sub_nonneg.2 (hχL01 _).2) (sub_le_self _ (hχL01 _).1)),
      sub_le_self _ (mul_nonneg (sub_nonneg.2 (hχs01 y).2) (sub_nonneg.2 (hχL01 _).2))⟩)
    (fun y top => by
      have hn := level_notMem_openUnit top
      filter_upwards [(hρface _ (fun hm => hn hm.2) y).2,
        (hKL.isClosed.isOpen_compl.preimage continuous_snd).eventually_mem
          (x := (y, level top)) fun hm => hn (hKLV hm).1.1.2] with w hw hw'
      simp [χ, hw, hχL0 _ hw'])
    (fun c q hq => by_contra fun hne => by
      rcases hχ0 _ hne with hs' | hs'
      · obtain ⟨i, hi'⟩ := hχsO _ hs'
        exact (hslid i _ hi').2 (.inl (.inl (mem_iUnion.2 ⟨c, q, hq, rfl⟩)))
      · rw [show (D₂'.plaque c q).2.2 = _ from hheight (D.plaque c q)] at hs'
        exact (hKLV (by_contra fun hn => hs' (hχL0 _ hn))).1.2 (mem_iUnion.2 ⟨c, q, hq, rfl⟩))
    (fun r s hs hne => hgood r s fun e => not_le.1 fun hle => by
      rcases hχ0 _ hne with hs' | hs'
      · obtain ⟨i, hi'⟩ := hχsO _ hs'
        exact (hslid i _ hi').2 (.inl (.inr (mem_iUnion.2 ⟨r, s, ⟨hs, e, hle⟩, rfl⟩)))
      · rw [show (D₂'.strand r s).2.2 = _ from hheight (D.strand r s)] at hs'
        exact (hKLV (by_contra fun hn => hs' (hχL0 _ hn))).2
          (mem_iUnion.2 ⟨r, s, ⟨hs, e, hle⟩, rfl⟩))
  -- the one move
  set ψ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + ξ₁ p, p.2)
  have hψ : ContDiff ℝ ∞ ψ := (contDiff_fst.add hξ₁).prodMk contDiff_snd
  set β : ℝ × ℝ → ℝ := fun p => β₂ (ψ p)
  set ξ : ℝ × ℝ → ℝ := fun p => ξ₁ p + ξi (ψ p)
  have hξ : ContDiff ℝ ∞ ξ := hξ₁.add (hξi.comp hψ)
  have hΦ : ∀ p, cutMove β ξ 1 p = T (S p) := fun p => by
    simp [cutMove, hT, hS, β, ξ, ψ, add_assoc]
  set F : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ := fun r s =>
    viewerBlend (χ (T (S (D.strand r s))).2) (D₂'.framing r s)
  have hE' : E.shape = Shape.mk D.graph D.colouring (fun r s => cutMove β ξ 1 (D.strand r s)) F
      (fun c q => cutMove β ξ 1 (D.plaque c q)) := by
    simp only [hΦ]
    exact hE
  set E' := E.ofShape _ hE'
  have hstrand : ∀ r : Fin D.graph.ribbons, E'.strand r = D₂'.strand r :=
    fun r => funext fun s => hΦ _
  have hderiv : ∀ (r : Fin D.graph.ribbons) s,
      deriv (E'.strand r) s = deriv (D₂'.strand r) s := fun r s => by
    rw [hstrand]
  have hoffU : ∀ p : ℝ × ℝ, p.2 ∉ U → ξ₁ =ᶠ[𝓝 p] 0 ∧ β₂ =ᶠ[𝓝 (ψ p)] 0 ∧ ξi =ᶠ[𝓝 (ψ p)] 0 :=
    fun p hp => by
      obtain ⟨h₁, h₂⟩ := hout (ψ p) (hinner p.2 (fun hm => hp hm.1) _)
      refine ⟨hξ₁U p fun hm => hp hm.1.1, ?_, h₂⟩
      filter_upwards [h₁, (hρface p.2 (fun hm => hp hm.1) (p.1 + ξ₁ p)).1] with w hw hw'
      simp [β₂, hw, hw']
  refine ⟨β, ξ, F, E, hE', hβ₂.comp hψ, hξ, fun p => ?_, fun p hp => ?_, fun r s hrs => ?_,
    fun r s hs hh => ?_, hv₃.trans ((presentedVal_eq_of_figure_eq hθ hA hB (by
      rw [show D₂' = D₂ from ofShape_eq _ _ _])).trans (hv₂.trans
        ((presentedVal_eq_of_figure_eq hθ hA hB (by
          rw [show D₁' = D₁ from ofShape_eq _ _ _])).trans hv₁))), ?_, fun z hz n r s hrow => ?_⟩
  · have h₁ : HasDerivAt (fun v => v + ξ₁ (v, p.2)) (1 + fderiv ℝ ξ₁ p (1, 0)) p.1 :=
      (hasDerivAt_id' p.1).add (hasDerivAt_across hξ₁d p.1 p.2)
    have h₂ := ((hasDerivAt_id' _).add (hasDerivAt_across hξid _ p.2)).comp p.1 h₁
    have h₃ : HasDerivAt (fun v => v + ξ (v, p.2)) (1 + fderiv ℝ ξ p (1, 0)) p.1 :=
      (hasDerivAt_id' p.1).add (hasDerivAt_across (hξ.differentiable (by simp)) p.1 p.2)
    rw [h₃.unique (h₂.congr_of_eventuallyEq (.of_eq (funext fun v => by
      simp [ξ, ψ, add_assoc])))]
    exact mul_pos (hsi _) (hs₁ p)
  · obtain ⟨h₁, h₂, h₃⟩ := hoffU p hp
    refine ⟨(hψ.continuous.tendsto p).eventually h₂, ?_⟩
    filter_upwards [h₁, (hψ.continuous.tendsto p).eventually h₃] with w hw hw'
    simp [ξ, hw, hw']
  · obtain ⟨h₁, h₂, h₃⟩ := hoffU _ hrs
    have hS' : S =ᶠ[𝓝 (D.strand r s)] id := by
      filter_upwards [(continuous_snd.tendsto _).eventually h₁] with w hw
      simp [hS, hw]
    have hψ0 : ψ (D.strand r s).2 = (D.strand r s).2 := by simp [ψ, h₁.self_of_nhds]
    rw [hψ0] at h₂ h₃
    have hT' : T =ᶠ[𝓝 (D.strand r s)] id := by
      filter_upwards [(continuous_snd.tendsto _).eventually h₂,
        (continuous_snd.tendsto _).eventually h₃] with w hw hw'
      simp [hT, hw, hw']
    have hχz : χ (D.strand r s).2 = 0 := by
      have h' := (hρface (D.strand r s).2.2 (fun hm => hrs hm.1) (D.strand r s).2.1).2.self_of_nhds
      simp [χ, h', hχL0 (D.strand r s).2.2 fun hm => hrs (hKLV hm).1.1.1]
    show viewerBlend _ (fderiv ℝ T (S (D.strand r s))
      (fderiv ℝ S (D.strand r s) (D.framing r s))) = _
    rw [hS'.self_of_nhds, id, hT'.self_of_nhds, id, hχz, viewerBlend_zero, hS'.fderiv_eq,
      hT'.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
  · show (F r s).2.1 * (deriv (E'.strand r) s).2.2 = (F r s).2.2 * (deriv (E'.strand r) s).2.1 →
      0 < viewerPart (deriv (E'.strand r) s) (F r s)
    rw [hderiv]
    exact (viewer_viewerBlend (l := χ (T (S (D.strand r s))).2) ⟨sub_nonneg.2 (mul_le_one₀
      (sub_le_self _ (hχs01 _).1) (sub_nonneg.2 (hχL01 _).2) (sub_le_self _ (hχL01 _).1)),
      sub_le_self _ (mul_nonneg (sub_nonneg.2 (hχs01 _).2) (sub_nonneg.2 (hχL01 _).2))⟩
      (hgood r s hh)).1
  all_goals
    have hsided : ∀ i, ∀ w ∈ Icc a b, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s = γ i w →
        ∀ᶠ v in 𝓝 s, E'.strand r v = (1 / 2, sidePlace i, (D.strand r v).2.2) ∧
          E'.framing r v = (1, 0, 0) := by
      intro i w hw r s hs e
      have ht : Tendsto (fun v => ((sidePlace i, (D.strand r v).2.2) : ℝ × ℝ)) (𝓝 s)
          (𝓝 (sidePlace i, w)) := by
        have := (continuous_const.prodMk (D.strand_contDiff r).continuous.snd.snd).tendsto s
          (f := fun v => ((sidePlace i, (D.strand r v).2.2) : ℝ × ℝ))
        rwa [e, h.height i w hw] at this
      filter_upwards [hev₁ i w hw r s hs e, ht.eventually ((hρ1 i).filter_mono
        (nhds_le_nhdsSet (mem_image_of_mem _ hw)))] with v hv hv1
      have hne : ρ i (sidePlace i, (D.strand r v).2.2) ≠ 0 := by simp [hv1]
      have hnU := hdisj i _ (hρO i _ hne)
      have hTS : T (S (D.strand r v)) = (1 / 2, sidePlace i, (D.strand r v).2.2) := by
        rw [hv.2, hT]
        simp only [β₂, βs, (hout _ hnU).1.self_of_nhds, (hout _ hnU).2.self_of_nhds,
          Pi.zero_apply, zero_add, add_zero, hsum (fun i z => 1 / 2 - d i z) i _ hne, hv1,
          one_mul, add_sub_cancel]
      refine ⟨(hΦ _).trans hTS, ?_⟩
      show viewerBlend _ _ = _
      rw [hTS]
      simp [χ, hχs i _ hne, hv1, viewerBlend]
    have hband : ∀ x ∈ D.support, x.2.2 ∈ Icc a b →
        (∃ i, x = γ i x.2.2) ∨ (T (S x)).2.1 ∈ Ioo lo hi := fun x hx hxz =>
      (hclass x hx hxz).imp_right fun hm => by
        rw [hT, hS] at *
        exact (hkeep _ (habband hxz) _).2 hm
  · refine ⟨lo, hi, ⟨hlo, hlh, hhi⟩, ?_, fun c q hq hcz q' hq' => ?_⟩
    · ext z
      constructor
      · rintro ⟨hzf, hz, hzn⟩
        obtain ⟨r, s, hs, x, hx, y, hy, w, rfl⟩ : ∃ r : Fin D.graph.ribbons, ∃ s ∈ Icc (0 : ℝ) 1,
            ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ, z = (E'.strand r s,
              (x * outward (D.graph.dir r)) • deriv (E'.strand r) s,
              y • F r s + w • deriv (E'.strand r) s, D.colouring.ribbon r) := hzf
        simp only [show E'.strand r s = T (S (D.strand r s)) from hΦ _, hheight] at hz hzn
        obtain ⟨i, e⟩ := (hband _ (.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩)) hz).resolve_right hzn
        have hev := hsided i _ hz r s hs e
        obtain ⟨e₁, e₂⟩ := hℓ i _ hz r s hs e
        have hvel' : deriv (E'.strand r) s = (0, 0, (deriv (D.strand r) s).2.2) := by
          rw [Filter.EventuallyEq.deriv_eq (f := fun v =>
            ((1 / 2 : ℝ), sidePlace i, (D.strand r v).2.2)) (hev.mono fun v hv => hv.1)]
          exact ((hasDerivAt_const s _).prodMk ((hasDerivAt_const s _).prodMk
            (D.hasDerivAt_strand_height r s))).deriv
        obtain ⟨x', hx', ex⟩ := exists_scaled_speed D (r := r) (s := s) rfl
          (h.steep i _ hz r s hs e) hx
        refine ⟨i, _, hz, x', hx', y, hy, w * (deriv (D.strand r) s).2.2, ?_⟩
        rw [← e₁, ← e₂]
        simp only [hev.self_of_nhds.1, show F r s = (1, 0, 0) from hev.self_of_nhds.2, hvel',
          Prod.smul_mk, smul_eq_mul,
          mul_zero, mul_one, Prod.mk_add_mk, add_zero, zero_add, ← ex, one_div]
      · rintro ⟨i, w, hw, x, hx, y, hy, c, rfl⟩
        obtain ⟨r, s, hs, e⟩ := h.shows i w hw
        have hev := hsided i w hw r s hs e
        have hw' : (D.strand r s).2.2 = w := by rw [e, h.height i w hw]
        obtain ⟨e₁, e₂⟩ := hℓ i w hw r s hs e
        have hv0 := h.steep i w hw r s hs e
        obtain ⟨x', hx', ex⟩ := exists_scaled_speed D (r := r) (s := s) rfl hv0 hx
        have hvel' : deriv (E'.strand r) s = (0, 0, (deriv (D.strand r) s).2.2) := by
          rw [Filter.EventuallyEq.deriv_eq (f := fun v =>
            ((1 / 2 : ℝ), sidePlace i, (D.strand r v).2.2)) (hev.mono fun v hv => hv.1)]
          exact ((hasDerivAt_const s _).prodMk ((hasDerivAt_const s _).prodMk
            (D.hasDerivAt_strand_height r s))).deriv
        refine ⟨(?_ : ∃ r : Fin D.graph.ribbons, ∃ s ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ),
            ∃ y > (0 : ℝ), ∃ w : ℝ, _ = (E'.strand r s,
              (x * outward (D.graph.dir r)) • deriv (E'.strand r) s,
              y • F r s + w • deriv (E'.strand r) s, D.colouring.ribbon r)),
          hw, fun hm => hsideNot i (Ioo_subset_Icc_self hm)⟩
        refine ⟨r, s, hs, x * x / x', div_pos (mul_pos hx hx) hx', y, hy,
          c / (deriv (D.strand r) s).2.2, ?_⟩
        rw [← e₁, ← e₂]
        simp only [hev.self_of_nhds.1, show F r s = (1, 0, 0) from hev.self_of_nhds.2, hvel',
          Prod.smul_mk, smul_eq_mul,
          mul_zero, mul_one, Prod.mk_add_mk, add_zero, zero_add, hw', div_mul_cancel₀ _ hv0,
          one_div]
        refine Prod.ext rfl (Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl)
        show x * outward (D.rowSign r s) = _
        calc x * outward (D.rowSign r s) = x / x' * (x' * outward (D.rowSign r s)) := by
              field_simp
          _ = _ := by rw [← ex]; field_simp
    · have ez : ∀ q, (E'.plaque c q).2.2 = (D.plaque c q).2.2 := fun q => by
        rw [show E'.plaque c q = T (S (D.plaque c q)) from hΦ _, hheight]
      rw [ez] at hcz
      have hc : _root_.IsPreconnected ((fun q => (D.plaque c q).2.2) '' unitSquare) :=
        (isPreconnected_Icc.prod isPreconnected_Icc).image _
          (D.plaque_contDiff c).continuous.snd.snd.continuousOn
      have hin : (D.plaque c q').2.2 ∈ Icc a b := by
        refine ⟨le_of_not_gt fun hlt => ?_, le_of_not_gt fun hlt => ?_⟩
        · obtain ⟨w, hw, e⟩ := hc.Icc_subset (mem_image_of_mem _ hq') (mem_image_of_mem _ hq)
            ⟨hlt.le, hcz.1⟩
          exact hL.coupon c w hw (by subst e; exact haL)
        · obtain ⟨w, hw, e⟩ := hc.Icc_subset (mem_image_of_mem _ hq) (mem_image_of_mem _ hq')
            ⟨hcz.2, hlt.le⟩
          exact hL.coupon c w hw (by subst e; exact hbL)
      refine ⟨(ez q').symm ▸ hin, ?_⟩
      rw [show E'.plaque c q' = T (S (D.plaque c q')) from hΦ _]
      refine (hband _ (.inr (mem_iUnion.2 ⟨c, q', hq', rfl⟩)) hin).resolve_left ?_
      rintro ⟨i, e⟩
      exact hcoupon c q' hq' hin i e
  · have hcut : ∀ r' u, u ∈ Icc (0 : ℝ) 1 → (D.strand r' u).2.2 = z →
        ∀ᶠ v in 𝓝 u, (E'.strand r' v).1 = 1 / 2 ∧
          (E'.strand r' v).2.1 = (E'.strand r' u).2.1 ∧ E'.framing r' v = (1, 0, 0) := by
      intro r' u hu e
      by_cases hP : (S (D.strand r' u)).2 ∈ U₂
      · have hm : (r', u) ∈ P := ⟨⟨hu, e.symm ▸ hz⟩, hP⟩
        have hc := (D₁'.strand_contDiff r').continuous.snd
        filter_upwards [hevi ⟨(r', u), hm⟩,
          (hc.continuousAt (x := u)).preimage_mem_nhds (hU₂.mem_nhds hP),
          ((D.strand_contDiff r').continuous.snd.snd.continuousAt (x := u)).eventually
            (hχL1.filter_mono (nhds_le_nhdsSet (show (D.strand r' u).2.2 ∈ L from e.symm ▸ hz)))]
          with v hv hvU hvL
        have hρv : ∀ i, ρ i (S (D.strand r' v)).2 = 0 := fun i =>
          by_contra fun hn => hdisj i _ (hρO i _ hn) hvU
        have h₁ := hv.1
        have h₂ := hv.2
        simp only [cutMove, one_mul] at h₁ h₂
        refine ⟨?_, ?_, ?_⟩
        · show (cutMove β ξ 1 _).1 = _
          rw [hΦ, hT]
          simpa [β₂, βs, hρv] using h₁
        · show (cutMove β ξ 1 _).2.1 = (cutMove β ξ 1 _).2.1
          rw [hΦ, hΦ]
          simp only [hT]
          rw [h₂]
          have h₂' := (hevi ⟨(r', u), hm⟩).self_of_nhds.2
          simp only [cutMove, one_mul] at h₂'
          exact h₂'.symm
        · show viewerBlend _ _ = _
          simp [χ, hheight, hvL, viewerBlend]
      · have hzab : z ∈ Icc a b := by
          by_contra hn
          refine hP (.inr ⟨?_, ?_⟩)
          · exact (D₁'.strand_mem_openCube r' u hu fun e' he' hue => by
              obtain ⟨top, _, -, -, -, hp, -⟩ := D₁'.free_end _ he'
              have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hp
              rw [← hue, show (D₁'.strand r' u) = S (D.strand r' u) from rfl, hS] at h3
              simp only [e] at h3
              exact level_notMem_openUnit top (h3 ▸ hL.mem hz)).1.2
          · rw [show (S (D.strand r' u)).2.2 = z by rw [hS]; exact e]
            refine ⟨⟨hLU hz, hL.mem hz⟩, fun hm => hn ?_⟩
            have hzI : z ∈ ({a, b} : Set ℝ) := by_contra fun hzI => (hδU hm).2 ⟨hz, hzI⟩
            rcases hzI with rfl | rfl
            exacts [left_mem_Icc.2 h.lt.le, right_mem_Icc.2 h.lt.le]
        rcases hband _ (.inl (mem_iUnion.2 ⟨r', u, hu, rfl⟩)) (e ▸ hzab) with ⟨i, hi'⟩ | hm
        · rw [e] at hi'
          have hev := hsided i z hzab r' u hu hi'
          filter_upwards [hev] with v hv
          rw [hv.1, hev.self_of_nhds.1]
          exact ⟨rfl, rfl, hv.2⟩
        · refine absurd (.inl ⟨?_, ?_⟩) hP
          · rw [hT] at hm
            exact (hkeep _ (habband (show (S (D.strand r' u)).2.2 ∈ Icc a b by
              rw [hS]; exact e ▸ hzab)) _).1 hm
          · rw [hS]
            exact habband (e ▸ hzab)
    have hheight' : ∀ (r' : Fin D.graph.ribbons) u,
        (deriv (E'.strand r') u).2.2 = (deriv (D.strand r') u).2.2 :=
      fun r' u => by rw [hderiv, hspeed]
    have hz' : ∀ (r' : Fin D.graph.ribbons) u,
        (E'.strand r' u).2.2 = (D.strand r' u).2.2 := fun r' u => by
      rw [show E'.strand r' u = T (S (D.strand r' u)) from hΦ _, hheight]
    have hlev' : E'.toSurface.IsStraightLevel z :=
      { avoid := fun c q hq e => hL.coupon c q hq (show (D.plaque c q).2.2 ∈ L by
          rw [← hheight (D.plaque c q), ← hΦ]
          exact e.symm ▸ hz)
        speed_ne := fun r' u hu e => by
          rw [show E'.toSurface.speed r' u = (deriv (E'.strand r') u).2.2 from
            (E'.hasDerivAt_strand_height r' u).deriv]
          exact fun h0 => hL.regular r' u hu ((hz' r' u).symm.trans e ▸ hz)
            ((hheight' r' u).symm.trans h0)
        straight := fun r' u hu e => by
          have hc := hcut r' u hu ((hz' r' u).symm.trans e)
          filter_upwards [hc.filter_mono nhdsWithin_le_nhds] with v hv
          refine ⟨Prod.ext ?_ ?_, ?_, ?_⟩
          · exact hv.1.trans hc.self_of_nhds.1.symm
          · exact hv.2.1
          · show (E'.framing r' v).1 = (E'.framing r' u).1
            rw [hv.2.2, hc.self_of_nhds.2.2]
          · show (E'.framing r' v).2.1 = (E'.framing r' u).2.1
            rw [hv.2.2, hc.self_of_nhds.2.2] }
    have hrow' : E'.IsRowAt z r s :=
      ⟨hrow.mem, fun i => (hz' _ _).trans (hrow.height i), fun i j hij => by
        have hlt := hrow.ordered hij
        show (cutMove β ξ 1 (D.strand (r i) (s i))).2.1 <
          (cutMove β ξ 1 (D.strand (r j) (s j))).2.1
        simp only [hΦ, hT, hS]
        have e : ∀ k, (D.strand (r k) (s k)).2 = ((D.strand (r k) (s k)).2.1, z) := fun k =>
          Prod.ext rfl (hrow.height k)
        rw [e i, e j]
        exact hmonoi z (hmono₁ z hlt), fun r' u hu e => hrow.all r' u hu ((hz' r' u).symm.trans e)⟩
    refine ⟨hlev'.isCut (Ioo_subset_Icc_self (hL.mem hz)), ?_⟩
    obtain ⟨X, hX, hsec, hword, -⟩ := exists_section_of_crossings (hL.mem hz) hlev' hrow'
      fun i => ⟨(hcut _ _ (hrow.mem i) (hrow.height i)).self_of_nhds.1,
        (hcut _ _ (hrow.mem i) (hrow.height i)).self_of_nhds.2.2⟩
    refine ⟨X, hX, hsec, hword.trans (congrArg List.ofFn (funext fun i => ?_))⟩
    show (D.colouring.ribbon (r i), if 0 < (deriv (E'.strand (r i)) (s i)).2.2 then
      D.graph.dir (r i) else !D.graph.dir (r i)) = _
    exact congrArg (fun v : ℝ => (D.colouring.ribbon (r i),
      if 0 < v then D.graph.dir (r i) else !D.graph.dir (r i))) (hheight' (r i) (s i))

end FurtherProofs.Orbifold

end
