/-
The strands of the tubed split and the period as a word in them and the stable letter.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.StableLetter.Marks

/-!
# The strands and the period

The split along the pushed tube of `l` has the strands of the other annuli.  Those of its second
piece are crossings of the band between loops of the surface, but the last, which runs over the
tube as well and is two crossings with such a loop between.  So there are as many strands as
circles of the surface: the strands of the first piece moved by loops of the surface, and the
loop over the tube, each carrying the copy of a circle of the surface at one level to that of the
next at the other, and with the stable letter they spell the period.

## Main results

* `CyclicSurgery.IsBandSplit.exists_strands`
-/

open Set Function Topology Real
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open CyclicSurgery.Compress
open FundamentalGroup (RepresentsLoop)
open Manifold3.CyclicSurgery (Tower.strandWord)

noncomputable section

namespace CyclicSurgery

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]

namespace IsBandSplit

variable {P : Split M} {C : Canon.TwoSidedCut M} {R : C(M, M)} (hD : IsBandSplit P C R) {l : ℕ}
  {hl : Odd l} {hn : 2 ≤ P.num} [PathConnectedSpace (P.tubeSplit hl hn).surface]
  {x₀ : (P.tubeSplit hl hn).surface} (hx₀ : (x₀ : M) ∈ range P.torus) {s : C.surface}
  {σm : Quotient (x₀ : M) (C.collar (s, -1))} {σp : Quotient (x₀ : M) (C.collar (s, 1))}
  (hm : IsTubed C R (P.tubedAt l) σm) (hp : IsTubed C R (P.tubedAt l) σp)

include hD hx₀ hm hp in
/-- **The strands.** Strands in the first piece carry the copy at the level `1` of a circle of
the surface to that at the level `-1` of the next one, and spell the periods with the stable
letter; the circles are those of the even levels. -/
theorem exists_strands (hS : IsPathConnected C.surface) (hconn : IsPathConnected (P.tubedAt l))
    (hinj : Injective ((P.tubeSplit hl hn).pieceHomOne x₀))
    {jm jp : FundamentalGroup C.surface s →*
      FundamentalGroup (P.tubeSplit hl hn).pieceOne (Set.inclusion inter_subset_left x₀)}
    (hjm : ∀ d, (P.tubeSplit hl hn).pieceHomOne x₀ (jm d) =
      FundamentalGroup.fromPath ((σm.trans (levelClass C (-1) d.toPath)).trans σm.symm))
    (hjp : ∀ d, (P.tubeSplit hl hn).pieceHomOne x₀ (jp d) =
      FundamentalGroup.fromPath ((σp.trans (levelClass C 1 d.toPath)).trans σp.symm)) :
    ∃ (c : ℕ → FundamentalGroup C.surface s)
      (st : ℕ → FundamentalGroup (P.tubeSplit hl hn).pieceOne (Set.inclusion inter_subset_left x₀))
      (B : FundamentalGroup (P.tubeSplit hl hn).pieceOne (Set.inclusion inter_subset_left x₀)),
      B ∈ ((P.tubeSplit hl hn).surfaceHomOne x₀).range ∧ c P.num = c 0 ∧
      (∀ k, 1 ≤ k → k ≤ P.num → ∀ f : C(Circle, C.surface),
        (∀ u, C.collar (f u, -1) = R (P.circle (2 * k + l + 1) u)) → RepresentsLoop (c k) f) ∧
      (∀ j < P.num, st j * jp (c j) * (st j)⁻¹ = jm (c (j + 1))) ∧
      (∀ j < P.num - 1, ∃ a ∈ ((P.tubeSplit hl hn).surfaceHomOne x₀).range,
        ∃ b ∈ ((P.tubeSplit hl hn).surfaceHomOne x₀).range,
          st j = a * (P.tubeSplit hl hn).strandOne x₀ j * b⁻¹ ∧
          jp (c j) = b * (P.tubeSplit hl hn).surfaceHomOne x₀
            ((P.tubeSplit hl hn).loop x₀ (2 * j)) * b⁻¹ ∧
          jm (c (j + 1)) = a * (P.tubeSplit hl hn).surfaceHomOne x₀
            ((P.tubeSplit hl hn).loop x₀ (2 * j + 1)) * a⁻¹) ∧
      st (P.num - 1) ∈ ((P.tubeSplit hl hn).surfaceHomOne x₀).range ∧
      ∀ a b : ℤ, (P.tubeSplit hl hn).pieceHomOne x₀ B *
          (P.tubeSplit hl hn).periodHom x₀ (.ofAdd (a, b)) *
          ((P.tubeSplit hl hn).pieceHomOne x₀ B)⁻¹ =
        Tower.strandWord (fun j => (P.tubeSplit hl hn).pieceHomOne x₀ (st j))
            (fun _ => crossClass C σm σp) P.num ^ b *
          (P.tubeSplit hl hn).pieceHomOne x₀ (jp (c 0)) ^ a := by
  classical
  obtain ⟨m, hnum⟩ : ∃ m, P.num = m + 1 := ⟨P.num - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hTm : P.num - 1 = m := by omega
  set J := (P.tubeSplit hl hn).pieceHomOne x₀
  set t := crossClass C σm σp
  obtain ⟨hx, -⟩ := mem_tubedAt_of_mem_torus x₀.2 hx₀
  have hJ : ∀ {g}, g ∈ loopsIn hx → ∃ a ∈ ((P.tubeSplit hl hn).surfaceHomOne x₀).range, J a = g :=
      fun {g} hg => by
    rw [loopsIn_tubedAt_eq hx₀] at hg
    exact hg
  have hlodd : ∀ k : ℕ, Even (2 * k + l + 1) := fun k => by
    obtain ⟨i, rfl⟩ := hl
    exact ⟨k + i + 1, by ring⟩
  have hoff : ∀ {h k : ℕ}, 1 ≤ h → h ≤ 2 * m → k = h + l + 1 → P.rimAngle k ∉ P.band l :=
    fun {h k} h1 h2 e => e ▸ P.rimAngle_add_notMem_band h1 (by omega)
  have hcircle : ∀ {h k : ℕ}, h + 1 ≤ 2 * m → k = h + 1 + l + 1 →
      (P.tubeSplit hl hn).circle (h + 1) = P.circle k := fun {h k} h2 e => by
    rw [e, P.tubeSplit_circle hl hn (by omega) (by omega)]
  have hrigid : ∀ {p q a b : ℕ}, 1 ≤ p → p ≤ 2 * m → 1 ≤ q → q ≤ 2 * m → a = p + l + 1 →
      b = q + l + 1 → ∀ u ∈ Icc (0 : ℝ) 1, mergeAngle (P.num - 1) l
        (AffineMap.lineMap (p : ℝ) q u) = AffineMap.lineMap (a : ℝ) b u := by
    intro p q a b hp1 hp2 hq1 hq2 ea eb u hu
    have hp1' : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hp2' : (p : ℝ) ≤ 2 * ((P.num - 1 : ℕ) : ℝ) := by rw [hTm]; exact_mod_cast hp2
    have hq2' : (q : ℝ) ≤ 2 * ((P.num - 1 : ℕ) : ℝ) := by rw [hTm]; exact_mod_cast hq2
    subst ea eb
    simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
    rw [mergeAngle_of_one_le (by omega) l (by nlinarith [hu.1, hu.2])
      (by nlinarith [hu.1, hu.2])]
    push_cast
    ring
  let one : ℕ → FundamentalGroup M (x₀ : M) := fun j =>
    (P.tubeSplit hl hn).globalClass x₀ (0, (2 * j + 1 : ℕ)) (0, (2 * j + 1 + 1 : ℕ))
  let two : ℕ → FundamentalGroup M (x₀ : M) := fun j =>
    (P.tubeSplit hl hn).globalClass x₀ (0, (2 * j + 2 : ℕ)) (0, (2 * j + 2 + 1 : ℕ))
  let G : ℕ → FundamentalGroup M (x₀ : M) := fun h =>
    J ((P.tubeSplit hl hn).surfaceHomOne x₀ ((P.tubeSplit hl hn).loop x₀ h))
  have hone : ∀ j, J ((P.tubeSplit hl hn).strandOne x₀ j) = one j := fun j =>
    (P.tubeSplit hl hn).map_planeClass x₀ inter_subset_left _ _
      (((P.tubeSplit hl hn).mapsTo_segment_strand (2 * j + 1)).mono_right
      ((P.tubeSplit hl hn).annulus_subset_pieceOne (odd_two_mul_add_one j)))
  -- the bands between the marks
  have hmid : ∀ j, j + 1 < m → ∃ a ∈ ((P.tubeSplit hl hn).surfaceHomOne x₀).range,
      ∃ b ∈ ((P.tubeSplit hl hn).surfaceHomOne x₀).range, ∃ δ, two j = (J b)⁻¹ * t * J a ∧
        J a * G (2 * j + 1) * (J a)⁻¹ = J (jm δ) ∧ J b * G (2 * j + 2) * (J b)⁻¹ = J (jp δ) ∧
        ∀ f : C(Circle, C.surface), (∀ u, C.collar (f u, -1) =
          R (P.circle (2 * (j + 1) + l + 1) u)) → RepresentsLoop δ f := by
    intro j hj
    have ha := hoff (h := 2 * j + 2) (k := 2 * (j + 1) + l + 1) (by omega) (by omega) (by omega)
    have hb := hoff (h := 2 * j + 3) (k := 2 * (j + 1) + l + 1 + 1) (by omega) (by omega)
      (by omega)
    obtain ⟨pa, hpa, hpa'⟩ := P.exists_tubed_markClass hl hn x₀ hx₀ ha
    obtain ⟨pb, hpb, hpb'⟩ := P.exists_tubed_markClass hl hn x₀ hx₀ hb
    obtain ⟨A, hA, B, hB, δ, h1, h2, h3, h4⟩ :=
      hD.exists_band hx hx₀ hm hp hS (hlodd (j + 1)) pa hpa pb hpb
    rw [hpa', hpb'] at h1
    rw [hpa'] at h2
    rw [hpb'] at h3
    obtain ⟨a, ha', rfl⟩ := hJ hA
    obtain ⟨b, hb', rfl⟩ := hJ hB
    refine ⟨a, ha', b, hb', δ, ?_, ?_, ?_, h4⟩
    · exact (P.globalClass_eq_closeUp hl hn x₀ ha hb
        (hrigid (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))).trans h1
    · rw [hjm, show G (2 * j + 1) = _ from P.loop_eq_closeUp hl hn x₀ ha
        (hcircle (by omega) (by omega))]
      exact h2
    · rw [hjp, show G (2 * j + 2) = _ from P.loop_eq_closeUp hl hn x₀ hb
        (hcircle (by omega) (by omega))]
      exact h3
  -- the two bands beside the tube
  have hlast : ∃ aM ∈ ((P.tubeSplit hl hn).surfaceHomOne x₀).range,
      ∃ bM ∈ ((P.tubeSplit hl hn).surfaceHomOne x₀).range,
      ∃ a₀ ∈ ((P.tubeSplit hl hn).surfaceHomOne x₀).range,
      ∃ b₀ ∈ ((P.tubeSplit hl hn).surfaceHomOne x₀).range, ∃ δ δ₀,
        two (m - 1) = (J b₀)⁻¹ * t * J (a₀ * bM⁻¹) * t * J aM ∧
        J aM * G (2 * m - 1) * (J aM)⁻¹ = J (jm δ) ∧
        J (a₀ * bM⁻¹) * J (jp δ) * (J (a₀ * bM⁻¹))⁻¹ = J (jm δ₀) ∧
        J b₀ * G 0 * (J b₀)⁻¹ = J (jp δ₀) ∧
        (∀ f : C(Circle, C.surface), (∀ u, C.collar (f u, -1) =
          R (P.circle (2 * m + l + 1) u)) → RepresentsLoop δ f) ∧
        ∀ f : C(Circle, C.surface), (∀ u, C.collar (f u, -1) =
          R (P.circle (2 * (m + 1) + l + 1) u)) → RepresentsLoop δ₀ f := by
    have hd := hoff (h := 2 * m) (k := 2 * m + l + 1) (by omega) le_rfl rfl
    have he : P.rimAngle ((2 * m + l + 3 + 1 : ℕ) : ℝ) ∉ P.band l := by
      have e : P.rimAngle ((2 * m + l + 3 + 1 : ℕ) : ℝ) = P.rimAngle ((1 + l + 1 : ℕ) : ℝ) :=
        P.rimAngle_eq_iff.2 ⟨1, by rw [hnum]; push_cast; ring⟩
      exact e ▸ hoff (h := 1) le_rfl (by omega) rfl
    obtain ⟨pd, hpd, hpd'⟩ := P.exists_tubed_markClass hl hn x₀ hx₀ hd
    obtain ⟨pe, hpe, hpe'⟩ := P.exists_tubed_markClass hl hn x₀ hx₀ he
    obtain ⟨r, hr⟩ := hconn.joinedIn _ hx (P.tubeMap (1, ((2 * m + l + 1 + 1 : ℕ) : ℝ)))
      (.inl (P.circle_mem_surface _ 1))
    let v := P.vertPath ((2 * m + l + 1 + 1 : ℕ) : ℝ) ((2 * m + l + 3 : ℕ) : ℝ)
    have hv : ∀ u, v u ∈ P.tubedAt l := fun u => by
      refine .inr ⟨(1, Path.segment ((2 * m + l + 1 + 1 : ℕ) : ℝ) ((2 * m + l + 3 : ℕ) : ℝ) u +
        ((-1 : ℤ) : ℝ) * (2 * P.num)), ⟨trivial, ?_⟩, P.tubeMap_add _ _ _⟩
      rw [hnum, Path.segment_apply, AffineMap.lineMap_apply_module]
      simp only [smul_eq_mul]
      push_cast
      exact ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
    let r' : Path (x₀ : M) (P.tubeMap (1, ((2 * m + l + 3 : ℕ) : ℝ))) := r.trans v
    have hr' : ∀ u, r' u ∈ P.tubedAt l := Path.trans_mem hr hv
    have hann : closeUp (qmk r) (qmk v) (qmk r') = 1 := by
      rw [closeUp, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_symm]
      rfl
    obtain ⟨A, hA, B, hB, δ, h1, h2, h3, h4⟩ :=
      hD.exists_band hx hx₀ hm hp hS (hlodd m) pd hpd r hr
    obtain ⟨A₀, hA₀, B₀, hB₀, δ₀, k1, k2, k3, k4⟩ := hD.exists_band hx hx₀ hm hp hS
      (show Even (2 * m + l + 3) by
        have := hlodd (m + 1)
        rwa [show 2 * (m + 1) + l + 1 = 2 * m + l + 3 by omega] at this) r' hr' pe hpe
    rw [hpd'] at h1 h2
    rw [hpe'] at k1 k3
    obtain ⟨a, ha', rfl⟩ := hJ hA
    obtain ⟨b, hb', rfl⟩ := hJ hB
    obtain ⟨a₀, ha₀, rfl⟩ := hJ hA₀
    obtain ⟨b₀, hb₀, rfl⟩ := hJ hB₀
    refine ⟨a, ha', b, hb', a₀, ha₀, b₀, hb₀, δ, δ₀, ?_, ?_, ?_, ?_, h4, ?_⟩
    · have hlin : ∀ u ∈ Icc (0 : ℝ) 1, mergeAngle (P.num - 1) l (AffineMap.lineMap
          ((2 * (m - 1) + 2 : ℕ) : ℝ) ((2 * (m - 1) + 2 + 1 : ℕ) : ℝ) u) =
          AffineMap.lineMap ((2 * m + l + 1 : ℕ) : ℝ) ((2 * m + l + 3 + 1 : ℕ) : ℝ) u :=
          fun u hu => by
        rw [show 2 * (m - 1) + 2 = 2 * m by omega, hTm]
        simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
        push_cast
        rw [show (1 - u) * (2 * (m : ℝ)) + u * (2 * (m : ℝ) + 1) =
            u + ((1 : ℤ) : ℝ) * (2 * m) by push_cast; ring,
          mergeAngle_add_int_mul (by omega) l, mergeAngle_of_le_one (by omega) l hu.1 hu.2]
        push_cast
        ring
      have hcut : two (m - 1) = closeUp (P.markClass hl hn x₀ hd)
          (((qmk (P.vertPath _ ((2 * m + l + 1 + 1 : ℕ) : ℝ))).trans (qmk v)).trans
            (qmk (P.vertPath _ _))) (P.markClass hl hn x₀ he) := by
        rw [show two (m - 1) = _ from P.globalClass_eq_closeUp hl hn x₀ hd he hlin,
          P.vertPath_trans, P.vertPath_trans]
      rw [hcut, ← closeUp_mul _ _ (qmk r'), ← closeUp_mul _ _ (qmk r), hann, one_mul, k1, h1,
        map_mul, map_inv]
      simp only [t]
      group
    · rw [hjm, show G (2 * m - 1) = _ from P.loop_eq_closeUp hl hn x₀ hd (by
        rw [show 2 * m - 1 + 1 = 2 * m by omega, P.tubeSplit_circle hl hn (by omega) (by omega)])]
      exact h2
    · have hsame : closeUp (qmk r') (qmk (P.circleLoop _)) (qmk r') =
          closeUp (qmk r) (qmk (P.circleLoop _)) (qmk r) := by
        have e := congrArg (fun q => closeUp (qmk r) q (qmk r'))
          (P.circleLoop_trans_vertPath ((2 * m + l + 1 + 1 : ℕ) : ℝ) ((2 * m + l + 3 : ℕ) : ℝ))
        rw [← closeUp_mul _ _ (qmk r), ← closeUp_mul _ _ (qmk r'), hann, one_mul, mul_one] at e
        exact e.symm
      rw [hsame] at k2
      rw [hjm, hjp, map_mul, map_inv]
      change _ * closeUp σp _ σp * _ = closeUp σm _ σm
      rw [← h3, ← k2]
      group
    · rw [hjp, show G 0 = _ from P.loop_eq_closeUp hl hn x₀ he (by
        rw [P.tubeSplit_circle hl hn le_rfl (by omega),
          show 2 * m + l + 3 + 1 = 1 + l + 1 + 2 * P.num by omega, P.circle_add_two_mul_num])]
      exact k3
    · rw [show 2 * (m + 1) + l + 1 = 2 * m + l + 3 by omega]
      exact k4
  choose! aJ haJ bJ hbJ δJ hJ1 hJ2 hJ3 hJ4 using hmid
  obtain ⟨aM, haM, bM, hbM, a₀, ha₀, b₀, hb₀, δM, δ₀, hL1, hL2, hL3, hL4, hL5, hL6⟩ := hlast
  let a : ℕ → _ := fun k => if k < m then aJ (k - 1) else aM
  let b : ℕ → _ := fun k => if k = 0 then b₀ else bJ (k - 1)
  let c : ℕ → FundamentalGroup C.surface s := fun k =>
    if k = 0 ∨ k = m + 1 then δ₀ else if k < m then δJ (k - 1) else δM
  let st := fun j =>
    if j < m then a (j + 1) * (P.tubeSplit hl hn).strandOne x₀ j * (b j)⁻¹ else a₀ * bM⁻¹
  have ha : ∀ j, j < m → a (j + 1) ∈ ((P.tubeSplit hl hn).surfaceHomOne x₀).range := fun j hj => by
    simp only [a]
    split_ifs with h
    exacts [haJ _ (by omega), haM]
  have hb : ∀ j, j < m → b j ∈ ((P.tubeSplit hl hn).surfaceHomOne x₀).range := fun j hj => by
    simp only [b]
    split_ifs with h
    exacts [hb₀, hbJ _ (by omega)]
  have hlow : ∀ j, j < m → J (a (j + 1)) * G (2 * j + 1) * (J (a (j + 1)))⁻¹ = J (jm (c (j + 1))) :=
    fun j hj => by
    simp only [a, c, Nat.succ_ne_zero, false_or, if_neg (show j + 1 ≠ m + 1 by omega)]
    by_cases h : j + 1 < m
    · rw [if_pos h, if_pos h, Nat.add_sub_cancel]
      exact hJ2 j h
    · rw [if_neg h, if_neg h, show 2 * j + 1 = 2 * m - 1 by omega]
      exact hL2
  have hupp : ∀ j, j < m → J (b j) * G (2 * j) * (J (b j))⁻¹ = J (jp (c j)) := fun j hj => by
    simp only [b, c]
    rcases Nat.eq_zero_or_pos j with rfl | h
    · simpa using hL4
    · rw [if_neg (by omega), if_neg (by omega), if_pos hj,
        show 2 * j = 2 * (j - 1) + 2 by omega]
      exact hJ3 (j - 1) (by omega)
  have hG : ∀ j, one j * G (2 * j) * (one j)⁻¹ = G (2 * j + 1) := fun j => by
    simp only [G, ← hone, ← map_inv, ← map_mul]
    exact congrArg J ((P.tubeSplit hl hn).conj_strandOne x₀ j)
  refine ⟨c, st, b₀, hb₀, by simp [c, hnum], fun k h1 h2 f hf => ?_, fun j hj => hinj ?_,
    fun j hj => ?_, ?_, ?_⟩
  · simp only [c]
    split_ifs with h h'
    · obtain rfl : k = m + 1 := by omega
      exact hL6 f hf
    · refine hJ4 (k - 1) (by omega) f fun u => ?_
      rw [show k - 1 + 1 = k by omega]
      exact hf u
    · obtain rfl : k = m := by omega
      exact hL5 f hf
  · rw [map_mul, map_mul, map_inv]
    simp only [st]
    by_cases h : j < m
    · rw [if_pos h, map_mul, map_mul, map_inv, hone, ← hlow j h, ← hupp j h, ← hG j]
      group
    · obtain rfl : j = m := by omega
      rw [if_neg h, show c j = δM by simp [c, show j ≠ 0 by omega],
        show c (j + 1) = δ₀ by simp [c]]
      exact hL3
  · rw [hTm] at hj
    refine ⟨a (j + 1), ha j hj, b j, hb j hj, by simp [st, hj], hinj ?_, hinj ?_⟩
    · rw [map_mul, map_mul, map_inv]
      exact (hupp j hj).symm
    · rw [map_mul, map_mul, map_inv]
      exact (hlow j hj).symm
  · rw [hTm]
    simp only [st, lt_irrefl, if_false]
    exact mul_mem ha₀ (inv_mem hbM)
  · -- the periods
    let A' : ℕ → FundamentalGroup M (x₀ : M) := fun k => J (a k)
    let B' : ℕ → FundamentalGroup M (x₀ : M) := fun k => J (b k)
    have hword : (P.tubeSplit hl hn).periodHom x₀ (.ofAdd (0, 1)) = Tower.strandWord one two m := by
      have h := ((P.tubeSplit hl hn).globalClass_num x₀).symm.trans
        ((P.tubeSplit hl hn).map_strandWord x₀ (MonoidHom.id _) (P.tubeSplit hl hn).num).symm
      rw [show (P.tubeSplit hl hn).num = m from hTm] at h
      exact h
    have htel : Tower.strandWord one two m =
        (J b₀)⁻¹ * Tower.strandWord (fun j => J (st j)) (fun _ => t) (m + 1) * J b₀ := by
      have h := strandWord_telescope (f := one) (g := two) (t := t) (A := A') (B := B')
        (s := fun j => J (st j)) hm1 (fun j hj => ?_) (fun j hj => ?_) ?_
      · simpa [B', b] using h
      · simp only [A', B', st, if_pos hj, map_mul, map_inv, hone]
        group
      · simp only [A', B', a, b, if_pos hj, if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel]
        exact hJ1 j hj
      · simpa [A', B', a, b, st] using hL1
    have h0 : (P.tubeSplit hl hn).periodHom x₀ (.ofAdd (1, 0)) = G 0 :=
      ((P.tubeSplit hl hn).periodHom_fst x₀ inter_subset_left).symm
    intro u v
    have hsum : (Multiplicative.ofAdd (u, v) : Multiplicative (ℤ × ℤ)) =
        Multiplicative.ofAdd (0, 1) ^ v * Multiplicative.ofAdd (1, 0) ^ u := by
      rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
      simp
    have hc0 : J (jp (c 0)) = J b₀ * G 0 * (J b₀)⁻¹ := by
      simpa [c] using hL4.symm
    rw [hsum, map_mul, map_zpow, map_zpow, hword, htel, h0, hnum, hc0, conj_zpow,
      show (J b₀)⁻¹ * Tower.strandWord (fun j => J (st j)) (fun _ => t) (m + 1) * J b₀ =
        (J b₀)⁻¹ * Tower.strandWord (fun j => J (st j)) (fun _ => t) (m + 1) * ((J b₀)⁻¹)⁻¹ by
          rw [inv_inv], conj_zpow]
    group

end IsBandSplit

end CyclicSurgery

end
