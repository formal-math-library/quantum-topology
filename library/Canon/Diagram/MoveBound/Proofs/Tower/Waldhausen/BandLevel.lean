/-
A level of a family of bands as numbers of discs of a subdivided target.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.BandFamily
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.BandSubdivision
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.SignLevel
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith

/-!
# A level of a family of bands

The target is subdivided so that the height of a family of bands is linear on each tetrahedron of
the band.  A level that misses the heights of the vertices crosses every edge at most once, and a
rescaling of the weights carries the flat surface between the vertices above and below onto it.

## Main results

* `LowDimensionalTopology.Tower.IsBandFamily.exists_level`.

This file contains auxiliary lemmas only.
-/

open Set Function Diagram Manifold3 NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open NormalSurfaces.Conjugacy NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy

noncomputable section

namespace LowDimensionalTopology.Tower

/-- An affine function at a point of weights of sum one. -/
theorem affineMap_apply_weights {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    (R : (Fin n → ℝ) →ₗ[ℝ] W) (h : W →ᵃ[ℝ] ℝ) {v : Fin n → ℝ} (hv : ∑ i, v i = 1) :
    h (R v) = ∑ i, v i * h (R (Pi.single i 1)) := by
  have hd : ∀ z, h z = h.linear z + h 0 := fun z => congrFun h.decomp z
  have hlin : h.linear (R v) = ∑ i, v i * h.linear (R (Pi.single i 1)) := by
    conv_lhs => rw [pi_eq_sum_univ' v, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, smul_eq_mul]
  rw [hd, hlin]
  simp_rw [hd (R (Pi.single _ 1)), mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hv, one_mul]

/-- The size of an adapted subdivision is a short tower. -/
theorem adaptedBound_le {x n q : ℕ} (hx : 10 ≤ x) (hn : n + 2 ≤ x) (hq : q ≤ x ^ 4) :
    4 * ((2 * q + 1) ^ (n + 1) + 1) ^ (n + 2) ≤ iteratedExp 4 x := by
  have h1 : x < 2 ^ x := x.lt_two_pow_self
  have hfour : 4 * x ≤ 2 ^ x := by
    clear hn hq h1
    induction x, hx using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have : 4 ≤ 2 ^ k := le_trans (by omega) ih
      rw [pow_succ]
      omega
  have hbase : 2 * q + 1 ≤ 2 ^ (5 * x) := by
    calc 2 * q + 1 ≤ x ^ 5 := by
          have := Nat.one_le_pow 4 x (by omega)
          rw [pow_succ]
          nlinarith
      _ ≤ (2 ^ x) ^ 5 := Nat.pow_le_pow_left h1.le 5
      _ = 2 ^ (5 * x) := by rw [← pow_mul, mul_comm]
  have hinner : (2 * q + 1) ^ (n + 1) + 1 ≤ 2 ^ (5 * x * x + 1) := by
    have h := (Nat.pow_le_pow_left hbase (n + 1)).trans
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) (show n + 1 ≤ x by omega))
    rw [← pow_mul] at h
    rw [pow_succ 2 (5 * x * x)]
    linarith [Nat.one_le_two_pow (n := 5 * x * x)]
  calc 4 * ((2 * q + 1) ^ (n + 1) + 1) ^ (n + 2) ≤ 2 ^ 2 * (2 ^ (5 * x * x + 1)) ^ x :=
        Nat.mul_le_mul le_rfl ((Nat.pow_le_pow_left hinner _).trans
          (Nat.pow_le_pow_right (Nat.two_pow_pos _) hn))
    _ = 2 ^ (2 + (5 * x * x + 1) * x) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ 2 ^ 2 ^ x := by
        refine Nat.pow_le_pow_right two_pos ?_
        calc 2 + (5 * x * x + 1) * x ≤ x ^ 4 := by nlinarith [Nat.mul_le_mul hx (le_refl x)]
          _ ≤ (2 ^ x) ^ 4 := Nat.pow_le_pow_left h1.le 4
          _ = 2 ^ (4 * x) := by rw [← pow_mul, mul_comm]
          _ ≤ 2 ^ 2 ^ x := Nat.pow_le_pow_right two_pos hfour
    _ = iteratedExp 3 x := rfl
    _ ≤ iteratedExp 4 x := iteratedExp_le_iteratedExp (by norm_num) le_rfl

variable {dY : ℕ × List (List ℕ)} {s K : ℕ}

open scoped Classical in
/-- **The vertices on the two sides of a level** of a family of bands, in a subdivided target. -/
theorem IsBandFamily.exists_sides (hdY : IsTetrahedronList dY) (hs : (tetraList dY).length ≤ s)
    (hl : dY.1 ≤ s) {S : Set (tetrahedraSpace dY)} {c : S × ℝ → tetrahedraSpace dY}
    (hb : IsBandFamily K S c) :
    ∃ a ∈ Ioo (-1 : ℝ) 1, ∃ (d : ℕ × List (List ℕ))
      (R : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ)
      (plus minus : Fin (d.1 + 1) → Prop) (g : Fin (d.1 + 1) → ℝ),
      IsSubdividedTarget (iteratedExp 4 (s + K + 10)) dY d R ∧
      (∀ v, minus v → ¬ plus v) ∧ (∀ v, 0 < g v) ∧
      (∀ m ∈ d.2, (∃ v : Fin (d.1 + 1), (v : ℕ) ∈ m ∧ plus v) →
        (∃ v : Fin (d.1 + 1), (v : ℕ) ∈ m ∧ minus v) →
        ∀ v : Fin (d.1 + 1), (v : ℕ) ∈ m → plus v ∨ minus v) ∧
      ∀ v ∈ tetrahedraSpace d,
        (∃ p : S × ℝ, (c p : Fin (dY.1 + 1) → ℝ) = R v ∧ p.2 = a) ↔
          (∀ i, v i ≠ 0 → plus i ∨ minus i) ∧
            (∑ i, if plus i then v i * g i else 0) = ∑ i, if plus i then 0 else v i * g i := by
  obtain ⟨F, hFK, hF4, hband, hF⟩ := hb.exists_hulls
  choose h hh using fun C : F => hF C C.2
  have hcinj := hb.isOpenEmbedding.injective
  -- the height at a point
  let HasH : (Fin (dY.1 + 1) → ℝ) → ℝ → Prop := fun z r =>
    ∃ p : S × ℝ, (c p : Fin (dY.1 + 1) → ℝ) = z ∧ p.2 = r
  have huniq : ∀ {z r r'}, HasH z r → HasH z r' → r = r' := fun ⟨p, hp, hr⟩ ⟨q, hq, hr'⟩ => by
    rw [← hr, ← hr', hcinj (Subtype.ext (hp.trans hq.symm))]
  have hhull : ∀ (C : F), ∀ z ∈ convexHull ℝ ((C : Finset (Fin (dY.1 + 1) → ℝ)) : Set _),
      HasH z (h C z) := fun C z hz => by
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hband.symm.subset (mem_iUnion₂.2 ⟨C.1, C.2, hz⟩)
    exact ⟨p, rfl, (hh C p hp hz).symm⟩
  obtain ⟨d, R, hd, hd2, hd1, hinj, himg, hmem⟩ := exists_adapted_subdivision hdY
    (fun C : F => (C : Finset (Fin (dY.1 + 1) → ℝ))) (fun C => hF4 C C.2)
    fun q : F × Bool => h q.1 + AffineMap.const ℝ _ (if q.2 then (1 / 2 : ℝ) else -(1 / 2))
  -- the level
  have hfin : (⋃ v : Fin (d.1 + 1), {r | HasH (R (Pi.single v 1)) r}).Finite :=
    Set.finite_iUnion fun v => Subsingleton.finite fun r hr r' hr' => huniq hr hr'
  obtain ⟨a, haI, ha⟩ :=
    (Ioo_infinite (show (-(1 / 2) : ℝ) < 1 / 2 by norm_num)).exists_notMem_finite hfin
  have hne : ∀ v r, HasH (R (Pi.single v 1)) r → r ≠ a := fun v r hr e =>
    ha (mem_iUnion.2 ⟨v, e ▸ hr⟩)
  let plus : Fin (d.1 + 1) → Prop := fun v => ∃ r ∈ Ioc a (1 / 2), HasH (R (Pi.single v 1)) r
  let minus : Fin (d.1 + 1) → Prop := fun v =>
    ∃ r ∈ Ico (-(1 / 2) : ℝ) a, HasH (R (Pi.single v 1)) r
  let g : Fin (d.1 + 1) → ℝ := fun v =>
    if hv : ∃ r, HasH (R (Pi.single v 1)) r then |hv.choose - a| else 1
  have hgr : ∀ v r, HasH (R (Pi.single v 1)) r → g v = |r - a| := fun v r hr => by
    have hv : ∃ r, HasH (R (Pi.single v 1)) r := ⟨r, hr⟩
    simp only [g, dif_pos hv, huniq hv.choose_spec hr]
  have hpm : ∀ v, minus v → ¬ plus v := fun v ⟨r, hr, hr'⟩ ⟨q, hq, hq'⟩ => by
    linarith [huniq hr' hq', hr.2, hq.1]
  have hface : ∀ {m : List ℕ} {v : Fin (d.1 + 1)}, (v : ℕ) ∈ m →
      (Pi.single v 1 : Fin (d.1 + 1) → ℝ) ∈ faceSet d.1 m := fun {m v} hv =>
    mem_faceSet.2 ⟨single_mem_stdSimplex ℝ v, fun i hi =>
      Pi.single_eq_of_ne (M := fun _ => ℝ) (fun e : i = v => hi (e ▸ hv)) _⟩
  -- with a point above the lower bound and one below the upper, all of it is between them
  have hsides : ∀ m ∈ d.2, ∀ x ∈ R '' faceSet d.1 m, ∀ x' ∈ R '' faceSet d.1 m, ∀ r r',
      HasH x r → HasH x' r' → r ∈ Ioc (-(1 / 2) : ℝ) (1 / 2) → r' < 1 / 2 → ∃ C : F,
        R '' faceSet d.1 m ⊆ convexHull ℝ ((C : Finset (Fin (dY.1 + 1) → ℝ)) : Set _) ∧
        ∀ v : Fin (d.1 + 1), (v : ℕ) ∈ m →
          plus v ∧ a < h C (R (Pi.single v 1)) ∨ minus v ∧ h C (R (Pi.single v 1)) < a := by
    intro m hm x hx x' hx' r r' hr hr' hrI hr'I
    obtain ⟨C, hC⟩ : ∃ C : F,
        R '' faceSet d.1 m ⊆ convexHull ℝ ((C : Finset (Fin (dY.1 + 1) → ℝ)) : Set _) := by
      refine (hmem m hm).1.resolve_right fun hout => ?_
      obtain ⟨p, rfl, rfl⟩ := hr
      obtain ⟨U, hU, hUO⟩ := isOpen_induced_iff.1 (hb.isOpenEmbedding.isOpenMap _
        (isOpen_lt (continuous_snd.abs) continuous_const : IsOpen {p : S × ℝ | |p.2| < 1}))
      have hp1 : |p.2| < 1 := abs_lt.2 ⟨by linarith [hrI.1], by linarith [hrI.2]⟩
      have hpU : (c p : Fin (dY.1 + 1) → ℝ) ∈ U := hUO.symm.subset (mem_image_of_mem c hp1)
      obtain ⟨z, hzU, hzY, hzn⟩ := mem_closure_iff.1 (hout hx) U hU hpU
      obtain ⟨q, hq, hqz⟩ := hUO.subset
        (show (⟨z, hzY⟩ : tetrahedraSpace dY) ∈ Subtype.val ⁻¹' U from hzU)
      have hzB : z ∈ Subtype.val '' (c '' {p | |p.2| ≤ 1}) :=
        ⟨⟨z, hzY⟩, ⟨q, le_of_lt (show |q.2| < 1 from hq), hqz⟩, rfl⟩
      obtain ⟨C, hC, hzC⟩ := mem_iUnion₂.1 (hband.subset hzB)
      exact hzn (mem_iUnion.2 ⟨⟨C, hC⟩, hzC⟩)
    refine ⟨C, hC, fun v hv => ?_⟩
    have hzm := mem_image_of_mem R (hface hv)
    have hx0 : h C x = r := huniq (hhull C x (hC hx)) hr
    have hx1 : h C x' = r' := huniq (hhull C x' (hC hx')) hr'
    have hlo := (hmem m hm).2 (C, true)
    have hhi := (hmem m hm).2 (C, false)
    simp only [AffineMap.coe_add, Pi.add_apply, AffineMap.const_apply, if_true,
      Bool.false_eq_true, if_false] at hlo hhi
    have hI : h C (R (Pi.single v 1)) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
      constructor
      · rcases hlo with hlo | hlo
        · linarith [hlo _ hzm]
        · linarith [hlo x hx, hrI.1]
      · rcases hhi with hhi | hhi
        · linarith [hhi x' hx']
        · linarith [hhi _ hzm]
    have hH := hhull C _ (hC hzm)
    rcases lt_trichotomy (h C (R (Pi.single v 1))) a with hlt | heq | hgt
    · exact Or.inr ⟨⟨_, ⟨hI.1, hlt⟩, hH⟩, hlt⟩
    · exact absurd heq (hne v _ hH)
    · exact Or.inl ⟨⟨_, ⟨hgt, hI.2⟩, hH⟩, hgt⟩
  refine ⟨a, ⟨by linarith [haI.1], by linarith [haI.2]⟩, d, R, plus, minus, g, ?_, hpm,
    fun v => ?_, ?_, fun v hv => ?_⟩
  · have hlen : (tetraList d).length ≤ d.2.length := by
      refine (List.subperm_of_subset (nodup_tetraList d) (fun l hl => ?_)).length_le.trans
        (List.length_map (as := d.2) (sortLabels d.1)).le
      obtain ⟨k, hk, rfl⟩ := mem_tetraList.1 hl
      exact List.mem_map_of_mem hk
    have hM := adaptedBound_le (x := s + K + 10) (n := dY.1)
      (q := ((tetraList dY).length + Fintype.card F) * (2 ^ 4 * (dY.1 + 2)) +
        Fintype.card (F × Bool)) (by omega) (by omega) (by
        simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool]
        have h2 : ((tetraList dY).length + F.card) * (2 ^ 4 * (dY.1 + 2)) ≤
            (s + K + 10) * (16 * (s + K + 10)) := Nat.mul_le_mul (by omega) (by omega)
        have h3 : 10 * 10 ≤ (s + K + 10) * (s + K + 10) :=
          Nat.mul_le_mul (by omega) (by omega)
        nlinarith [Nat.mul_le_mul_left ((s + K + 10) * (s + K + 10)) h3])
    exact ⟨hd, (hlen.trans hd2).trans ((Nat.le_mul_of_pos_left _ four_pos).trans hM),
      hd1.trans hM, hinj, himg⟩
  · simp only [g]
    split_ifs with hv
    · exact abs_pos.2 (sub_ne_zero.2 (hne v _ hv.choose_spec))
    · exact one_pos
  · rintro m hm ⟨v₁, hv₁, r₁, hr₁, h₁⟩ ⟨v₂, hv₂, r₂, hr₂, h₂⟩ v hv
    obtain ⟨C, -, hall⟩ := hsides m hm _ (mem_image_of_mem R (hface hv₁)) _
      (mem_image_of_mem R (hface hv₂)) r₁ r₂ h₁ h₂ ⟨by linarith [hr₁.1, haI.1], hr₁.2⟩
      (by linarith [hr₂.2, haI.2])
    exact (hall v hv).imp And.left And.left
  -- the points of the level
  obtain ⟨⟨hv0, hv1⟩, m, hm, hvm⟩ := mem_space_iff_support.1 hv
  have hmR : R v ∈ R '' faceSet d.1 m := mem_image_of_mem R
    (mem_faceSet.2 ⟨⟨hv0, hv1⟩, fun k hk => by_contra fun hne' => hk (hvm k hne')⟩)
  have hval : ∀ (C : F),
      R '' faceSet d.1 m ⊆ convexHull ℝ ((C : Finset (Fin (dY.1 + 1) → ℝ)) : Set _) →
      (∀ v : Fin (d.1 + 1), (v : ℕ) ∈ m →
        plus v ∧ a < h C (R (Pi.single v 1)) ∨ minus v ∧ h C (R (Pi.single v 1)) < a) →
      h C (R v) - a =
        (∑ i, if plus i then v i * g i else 0) - ∑ i, if plus i then 0 else v i * g i := by
    intro C hC hall
    rw [affineMap_apply_weights R (h C) hv1]
    calc (∑ i, v i * h C (R (Pi.single i 1))) - a
        = ∑ i, v i * (h C (R (Pi.single i 1)) - a) := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hv1, one_mul]
      _ = _ := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : v i = 0
          · simp [hi]
          rw [hgr i _ (hhull C _ (hC (mem_image_of_mem R (hface (hvm i hi)))))]
          rcases hall i (hvm i hi) with ⟨hp, hlt⟩ | ⟨hm', hlt⟩
          · rw [if_pos hp, if_pos hp, abs_of_pos (sub_pos.2 hlt), sub_zero]
          · rw [if_neg (hpm i hm'), if_neg (hpm i hm'), abs_of_neg (sub_neg.2 hlt)]
            ring
  constructor
  · intro hH
    obtain ⟨C, hC, hall⟩ := hsides m hm _ hmR _ hmR a a hH hH ⟨haI.1, haI.2.le⟩ haI.2
    have e := hval C hC hall
    rw [huniq (hhull C _ (hC hmR)) hH, sub_self] at e
    exact ⟨fun i hi => (hall i (hvm i hi)).imp And.left And.left, sub_eq_zero.1 e.symm⟩
  · rintro ⟨hsupp, heq⟩
    have hg : ∀ i, 0 < g i := fun i => by
      simp only [g]
      split_ifs with hh'
      exacts [abs_pos.2 (sub_ne_zero.2 (hne i _ hh'.choose_spec)), one_pos]
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hv1.trans_ne one_ne_zero)
    obtain ⟨⟨j, hj, hjp⟩, k, hk, hkn⟩ := exists_both_of_equal_sums (P := plus)
      (v := fun i => v i * g i) (Finset.sum_pos' (fun j _ => mul_nonneg (hv0 j) (hg j).le)
        ⟨i, Finset.mem_univ i, mul_pos ((hv0 i).lt_of_ne' hi) (hg i)⟩) heq
    obtain ⟨r, hr, hrH⟩ := hjp
    obtain ⟨r', hr', hrH'⟩ := (hsupp k (left_ne_zero_of_mul hk)).resolve_left hkn
    obtain ⟨C, hC, hall⟩ := hsides m hm _
      (mem_image_of_mem R (hface (hvm j (left_ne_zero_of_mul hj)))) _
      (mem_image_of_mem R (hface (hvm k (left_ne_zero_of_mul hk)))) r r' hrH hrH'
      ⟨by linarith [hr.1, haI.1], hr.2⟩ (by linarith [hr'.2, haI.2])
    obtain ⟨p, hp, hpr⟩ := hhull C _ (hC hmR)
    have e := hval C hC hall
    rw [heq, sub_self, sub_eq_zero] at e
    exact ⟨p, hp, hpr.trans e⟩

open scoped Classical in
/-- **A level of a family of bands, crossing every edge at most once.** -/
theorem IsBandFamily.exists_level (hdY : IsTetrahedronList dY) (hs : (tetraList dY).length ≤ s)
    (hl : dY.1 ≤ s) {S : Set (tetrahedraSpace dY)} {c : S × ℝ → tetrahedraSpace dY}
    (hb : IsBandFamily K S c) :
    ∃ a ∈ Ioo (-1 : ℝ) 1, ∃ (d : ℕ × List (List ℕ))
      (R : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ)
      (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
      (y : Fin (tetraList d).length × Fin 10 → ℕ),
      IsSubdividedTarget (iteratedExp 4 (s + K + 10)) dY d R ∧
      (∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b) ∧
      IsLabelledNumbers V y ∧ (∀ t, ∑ k : Fin 10, y (t, k) ≤ 1) ∧
      (∀ t a b, edgeGaps y t a b ≤ 2) ∧
      (∃ pos : Fin (d.1 + 1) → Fin (d.1 + 1) → Prop,
        ∀ t (k : Fin 7) (a b : Fin 4), y (t, k.castLE (by norm_num)) ≠ 0 →
          a ∈ separatedCorners k → b ∉ separatedCorners k →
          (pos (V t a) (V t b) ↔ ¬ pos (V t b) (V t a)) ∧
          ∀ a' b', a' ∈ separatedCorners k → b' ∉ separatedCorners k →
            (pos (V t a) (V t b) ↔ pos (V t a') (V t b'))) ∧
      (∃ ν, IsEdgeSideChoice V y ν) ∧
      ∃ Φ : tetrahedraSpace d ≃ₜ tetrahedraSpace dY,
        Φ '' (Subtype.val ⁻¹' placedBand V y {0}) = c '' {p | p.2 = a} := by
  obtain ⟨a, ha, d, R, plus, minus, g, hsub, hpm, hg, hboth, hlevel⟩ := hb.exists_sides hdY hs hl
  obtain ⟨V, y, hlab, hnum, hweight, honce, htwo, hside, hflat⟩ :=
    exists_signLevelNumbers hsub.isList hpm hboth
  obtain ⟨ψ, hψ⟩ := exists_rescaling d hg
  have : CompactSpace (tetrahedraSpace d) := compactSpace_tetrahedraSpace
  have hm : MapsTo R (tetrahedraSpace d) (tetrahedraSpace dY) :=
    fun x hx => hsub.image_eq ▸ mem_image_of_mem R hx
  let ρ : tetrahedraSpace d ≃ₜ tetrahedraSpace dY := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (hm.restrict R _ _)
      ⟨(hm.restrict_inj).2 hsub.injOn, (hm.restrict_surjective_iff).2 hsub.image_eq.superset⟩)
    ((R.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _)
  have key : ∀ v : tetrahedraSpace d, (ψ v).1 ∈ placedBand V y {0} ↔
      ∃ p : S × ℝ, (c p : Fin (dY.1 + 1) → ℝ) = R v.1 ∧ p.2 = a := by
    intro v
    obtain ⟨hN, he⟩ := hψ v
    rw [hflat (ψ v).1 (ψ v).2, hlevel v.1 v.2]
    have hsupp : ∀ i, (ψ v).1 i ≠ 0 ↔ v.1 i ≠ 0 := fun i => by
      simp [he, (hg i).ne', hN.ne']
    refine and_congr (forall_congr' fun i => by rw [hsupp i]) ?_
    have e : ∀ f : Fin (d.1 + 1) → Prop, ∀ _ : DecidablePred f,
        (∑ i, if f i then (ψ v).1 i else 0) =
          (∑ i, if f i then v.1 i * g i else 0) / ∑ j, v.1 j * g j := fun f _ => by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by rw [he]; split_ifs <;> simp
    have e' : (∑ i, if plus i then 0 else (ψ v).1 i) =
        (∑ i, if plus i then 0 else v.1 i * g i) / ∑ j, v.1 j * g j := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by rw [he]; split_ifs <;> simp
    rw [e plus _, e', div_left_inj' hN.ne']
  refine ⟨a, ha, d, R, V, y, hsub, hlab, hnum, hweight, honce, htwo, hside, ψ.symm.trans ρ, ?_⟩
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨p, hp, hpa⟩ := (key (ψ.symm u)).1 (by rwa [Homeomorph.apply_symm_apply])
    exact ⟨p, hpa, Subtype.ext hp⟩
  · rintro ⟨p, hpa, rfl⟩
    obtain ⟨u, hu⟩ := (ψ.symm.trans ρ).surjective (c p)
    refine ⟨u, ?_, hu⟩
    show u.1 ∈ placedBand V y {0}
    rw [← ψ.apply_symm_apply u]
    exact (key (ψ.symm u)).2 ⟨p, (congrArg Subtype.val hu).symm, hpa⟩

end LowDimensionalTopology.Tower
