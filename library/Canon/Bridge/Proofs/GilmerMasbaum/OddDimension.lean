/-
The dimension of the state space at a root of unity of order twice an odd number.
-/
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.StateSignTwist
import Canon.Other.Proofs.Lemmas.Skein.CurveVelocity
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalTurn
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalSlideVector
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SignReduction
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SliceDimension
import Canon.Other.Proofs.Lemmas.TQFT.Collar.Action
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.StateSpaceDimension

/-!
# The dimension of the state space at a primitive root of order twice an odd number

At a primitive `2 p`-th root of unity, `p` odd, the links with any given signs round the holes
span the state space of the standard handlebody.  So the rows of petals, remembering their signs,
span `2 ^ g` copies of it, while replacing colours `a` by `p - 2 - a` makes the colourings up to
the level `2 ^ g` times those below `(p - 1) / 2`.

## Main results

* `Canon.BHMVPlanar.windingSign_holeAngle_of_straight`
* `Canon.TL.petalMultiplicity_flip`
* `Canon.BHMVPlanar.finrank_bhmvStateSpace_le_card_colouredPath`
-/

noncomputable section

open Set Function Bundle Topology CategoryTheory Module Polynomial
open Canon.PlanarMatching (petalSize petalMatching)
open Canon.Skein.LineKink (Space framed)
open Canon.Skein.Encircling (planarLift)
open scoped Manifold ContDiff

namespace Canon

namespace TL

/-- Replacing some colours of a row of petals by their differences from the level does not change
the multiplicities: the intermediate colours are replaced alike. -/
theorem petalMultiplicity_flip {k : ℕ} : ∀ {g : ℕ} (a b : Fin g → ℕ),
    (∀ j, a j ≤ k ∧ (b j = a j ∨ b j = k - a j)) → ∀ c ≤ k,
      petalMultiplicity k b c = petalMultiplicity k a c
  | 0, a, b, _, c, _ => rfl
  | g + 1, a, b, h, c, hc => by
    have ih : ∀ d : Fin (k + 1), petalMultiplicity k (fun j => b j.castSucc) d =
        petalMultiplicity k (fun j => a j.castSucc) d := fun d =>
      petalMultiplicity_flip _ _ (fun j => h j.castSucc) d (Nat.le_of_lt_succ d.isLt)
    obtain ⟨ha, hb | hb⟩ := h (Fin.last g)
    · simp only [petalMultiplicity, ih, hb]
    · simp only [petalMultiplicity, ih, hb]
      refine Fintype.sum_equiv Fin.revPerm _ _ fun e => ?_
      have he := e.isLt
      have hrev : (Fin.revPerm e : ℕ) = k - e := by simp [Fin.revPerm_apply, Fin.val_rev]
      have h₁ : truncatedCG k e (k - a (Fin.last g)) c =
          truncatedCG k (k - e) (a (Fin.last g)) c := by
        unfold truncatedCG
        split_ifs <;> first | rfl | omega
      rw [hrev, h₁]
      refine congrArg (· * _) (Finset.sum_congr rfl fun d _ => ?_)
      have hd := d.isLt
      have h₂ : truncatedCG k d (k - a (Fin.last g)) e =
          truncatedCG k d (a (Fin.last g)) (k - e) := by
        unfold truncatedCG
        split_ifs <;> first | rfl | omega
      rw [h₂]

end TL

namespace BHMVPlanar

variable {g : ℕ}

/-- A link that runs straight over the centres of the holes has the parity of its numbers of
strands there. -/
theorem windingSign_holeAngle_of_straight {a : Fin g → ℕ} {ε : ℝ} (hε : 0 < ε)
    (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g]))
    (hstr : ∀ j, {z ∈ (inSpace L).support | |z.proj 0 - petalCentre j| ≤ ε ∧ 0 ≤ z.proj 1} =
      framed (𝓡 3) (slabMap id) ''
        planarLift {p | |p.1 - petalCentre j| ≤ ε ∧ ∃ i, p.2 = lineHeight a j i})
    (j : Fin g) : L.windingSign (holeAngle (⟨0, j⟩ : Hole [g])) = (-1) ^ a j := by
  set q : Hole [g] := ⟨0, j⟩
  set K := inSpace L
  have hX : holeX q.1 q.2 = petalCentre j := rfl
  have hnear : ∀ x ∈ K.image, |x 0 - petalCentre j| ≤ ε → 0 ≤ x 1 →
      ∃ i, x 1 = lineHeight a j i ∧ x 2 = 1 / 2 := by
    rintro x ⟨z, hz, rfl⟩ h0 h1
    have hm := mem_image_of_mem TotalSpace.proj ((hstr j).subset ⟨hz, h0, h1⟩)
    rw [proj_image_framed_planarLift] at hm
    obtain ⟨p, ⟨-, i, hi⟩, e⟩ := hm
    exact ⟨i, by rw [← e]; simpa using hi, by rw [← e]; simp⟩
  have hcut : K.image ∩ cutPlane q.1 q.2 =
      range fun i => (!₂[petalCentre j, lineHeight a j i, 1 / 2] : Space) := by
    ext x
    constructor
    · rintro ⟨hx, hx0, hx1, -⟩
      rw [hX] at hx0
      obtain ⟨i, hi, h2⟩ := hnear x hx (by rw [hx0, sub_self, abs_zero]; exact hε.le) (by linarith)
      exact ⟨i, PiLp.ext fun k => by fin_cases k <;> simp [hx0, hi, h2]⟩
    · rintro ⟨i, rfl⟩
      refine ⟨?_, by simp [hX], by simpa using (lineHeight_mem a j i).1, by simp; norm_num⟩
      have hp : (!₂[petalCentre j, lineHeight a j i, 1 / 2] : Space) ∈ TotalSpace.proj ''
          (framed (𝓡 3) (slabMap id) ''
            planarLift {p | |p.1 - petalCentre j| ≤ ε ∧ ∃ i, p.2 = lineHeight a j i}) := by
        rw [proj_image_framed_planarLift]
        exact ⟨(petalCentre j, lineHeight a j i), ⟨by simpa using hε.le, i, rfl⟩, rfl⟩
      rw [← hstr j] at hp
      obtain ⟨z, ⟨hz, -⟩, e⟩ := hp
      exact ⟨z, hz, e⟩
  refine windingSign_holeAngle_eq q L (fun i t ht => ?_) ?_
  swap
  · have hinj : Injective fun i => (!₂[petalCentre j, lineHeight a j i, 1 / 2] : Space) :=
      fun i i' e => (strictAnti_lineHeight a j).injective
        (by simpa using congrArg (fun v : Space => v 1) e)
    rw [hcut, ← image_univ, hinj.injOn.encard_image, encard_univ]
    simp
  obtain ⟨ht0, ht1, -⟩ := ht
  rw [hX] at ht0
  have hc : Continuous (K.curve i) := (K.contMDiff_curve i).continuous
  have hcoord : ∀ k : Fin 3, Continuous fun u => K.curve i u k := fun k =>
    (PiLp.continuous_apply 2 _ k).comp hc
  have hloc : ∀ᶠ u in 𝓝 t, ∃ l, K.curve i u 1 = lineHeight a j l ∧ K.curve i u 2 = 1 / 2 := by
    have h0 := (hcoord 0).continuousAt.eventually_mem
      ((isOpen_Ioo (a := petalCentre j - ε) (b := petalCentre j + ε)).mem_nhds
        ⟨by linarith, by linarith⟩ : Ioo (petalCentre j - ε) (petalCentre j + ε) ∈
          𝓝 (K.curve i t 0))
    have h1 := (hcoord 1).continuousAt.eventually_mem
      ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds (show (0 : ℝ) < K.curve i t 1 by linarith))
    filter_upwards [h0, h1] with u hu0 hu1
    exact hnear _ (K.proj_band_mem_image i u) (abs_le.2 ⟨by linarith [hu0.1], by linarith [hu0.2]⟩)
      hu1.le
  have hconst1 : (fun u => K.curve i u 1) =ᶠ[𝓝 t] fun _ => K.curve i t 1 := by
    set F : Set ℝ := range (lineHeight a j) \ {K.curve i t 1}
    have hF : IsClosed F := ((finite_range _).subset sdiff_subset).isClosed
    filter_upwards [hloc, (hcoord 1).continuousAt.eventually_mem
      (hF.isOpen_compl.mem_nhds (show K.curve i t 1 ∈ Fᶜ from fun h => h.2 rfl))] with u hloc hu
    by_contra hne
    obtain ⟨l, hl, -⟩ := hloc
    exact hu ⟨⟨l, hl.symm⟩, hne⟩
  have hconst2 : (fun u => K.curve i u 2) =ᶠ[𝓝 t] fun _ => (1 / 2 : ℝ) := by
    filter_upwards [hloc] with u ⟨l, hl, hl'⟩ using hl'
  intro h0
  have hne : deriv (K.curve i) t ≠ 0 := by
    have h : (curveVelocity (𝓡 3) (K.curve i) t : Space) ≠ 0 :=
      (K.isFramedLinkBand.independent i t).ne_zero 0
    rwa [curveVelocity_eq_deriv] at h
  have hd := ((K.contMDiff_curve i).contDiff.differentiable (by simp) t).hasDerivAt
  have hk : ∀ k : Fin 3, deriv (K.curve i) t k = deriv (fun u => K.curve i u k) t := fun k =>
    (((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hd).deriv).symm
  refine hne (PiLp.ext fun k => ?_)
  rw [hk]
  fin_cases k
  · exact h0
  · exact hconst1.deriv_eq.trans (deriv_const _ _)
  · exact hconst2.deriv_eq.trans (deriv_const _ _)

variable {A : ℂˣ} {δ : ℂ}

/-- The span of the links that wind round the holes with given signs. -/
def classSpan (A : ℂˣ) (s : Hole [g] → ℤˣ) : Submodule ℂ (bhmvStateSpace ℂ A [g]) :=
  Submodule.span ℂ (bhmvStateSpace.vector ℂ A ''
    {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g]) | ∀ q, L.windingSign (holeAngle q) = s q})

/-- At a primitive root of order twice an odd number the links of every class span: those of even
class by the sign twist from the opposite parameter, and longitudes, which are invertible, change
the class. -/
theorem classSpan_eq_top {p : ℕ} (hodd : Odd p) (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (s : Hole [g] → ℤˣ) : classSpan A s = ⊤ := by
  classical
  obtain ⟨ε, hε, hcirc⟩ := Skein.exists_isFlipSign (standardOrientation 3)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  obtain ⟨σ, hσ, hσv⟩ := bhmvStateSpace.exists_signTwist (genera := [g]) hε hcirc
    (A := -A) (B := A) (neg_neg A).symm
  have hA' : IsPrimitiveRoot ((-A : ℂˣ) : ℂ) p := by
    have h : IsPrimitiveRoot ((-(A : ℂ)) ^ 2) p := by
      rw [neg_sq]
      exact hA.pow (by omega) rfl
    refine ⟨?_, fun l hl => h.dvd_of_pow_eq_one l ?_⟩
    · obtain ⟨l, rfl⟩ := hodd
      rw [Units.val_neg, (show Odd (2 * l + 1) from ⟨l, rfl⟩).neg_pow]
      refine neg_eq_iff_eq_neg.2
        ((mul_self_eq_one_iff.1 ?_).resolve_left (hA.pow_ne_one_of_pos_of_lt (by omega) (by omega)))
      rw [← pow_add, ← hA.pow_eq_one]
      ring
    · rw [Units.val_neg] at hl
      rw [← pow_mul, mul_comm, pow_mul, hl, one_pow]
  have hC := StandardCollar.isBoundaryCollar g
  have heven : classSpan A (fun _ : Hole [g] => 1) = ⊤ := by
    obtain ⟨Φ, hΦ⟩ := exists_algHom_isTQFTOperator (R := ℂ) (A := -A) hC
    have h := span_vector_even_eq_top (genera := [g]) hodd hp hA' fun q =>
      let ⟨x, hx⟩ := (longitudeKind q.1 q.2).exists_apply_vector hΦ
      ⟨Φ x, hx⟩
    rw [eq_top_iff, ← LinearMap.range_eq_top.2 hσ, LinearMap.range_eq_map, ← h,
      Submodule.map_span_le]
    rintro _ ⟨L, hL, rfl⟩
    rw [hσv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, hL, rfl⟩)
  obtain ⟨Φ, hΦ⟩ := exists_algHom_isTQFTOperator (R := ℂ) (A := A) hC
  suffices h : ∀ S : Finset (Hole [g]),
      classSpan A (fun q => if q ∈ S then s q else 1) = ⊤ by simpa using h Finset.univ
  intro S
  induction S using Finset.induction with
  | empty => simpa using heven
  | insert q S hq ih =>
    rcases Int.units_eq_one_or (s q) with hs | hs
    · refine Eq.trans (congrArg (classSpan A) (funext fun r => ?_)) ih
      rcases eq_or_ne r q with rfl | hr
      · simp [hq, hs]
      · simp [hr]
    obtain ⟨x, hx⟩ := (longitudeKind q.1 q.2).exists_apply_vector hΦ
    have hone := aeval_longitude_eq_one hodd hp hA hx
    -- the colour `p - 2` is a multiple of the longitude, which is thus onto
    have hsurj : LinearMap.range (Φ x) = ⊤ := by
      refine eq_top_iff.2 fun v _ => ?_
      have h0 : (Chebyshev.S ℂ ((p : ℤ) - 2)).coeff 0 = 0 := by
        rw [← Chebyshev.map_S (Int.castRingHom ℂ), coeff_map]
        by_contra h
        obtain ⟨l, rfl⟩ := hodd
        obtain ⟨a, ha⟩ := two_dvd_of_coeff_chebyshevS_ne_zero (((2 * l + 1 : ℕ) : ℤ) - 2) 0
          fun e => h (by rw [e, map_zero])
        omega
      obtain ⟨P, hP⟩ := X_dvd_iff.2 h0
      rw [hP, map_mul, aeval_X] at hone
      exact ⟨aeval (Φ x) P v, by rw [← Module.End.mul_apply, hone, Module.End.one_apply]⟩
    rw [eq_top_iff, ← hsurj, LinearMap.range_eq_map, ← ih, classSpan, Submodule.map_span_le]
    rintro _ ⟨L, hL, rfl⟩
    obtain ⟨M, hM, hMq, hMr⟩ := exists_pow_apply_eq_of_odd hx L (k := 1) odd_one
    rw [pow_one] at hM
    refine hM ▸ Submodule.subset_span ⟨M, fun r => ?_, rfl⟩
    rcases eq_or_ne r q with rfl | hr
    · simp [hMq, hL r, hq, hs]
    · rw [hMr r hr, hL r]
      simp [hr]

/-- A row of pairs of diagrams with a turn gives, in the skein module, the vector of a row with
two strands fewer in one bundle. -/
theorem exists_petalVector_update_eq (hδA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)
    (a : Fin g → ℕ) (x : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a))
    (X : ∀ l, PlanarMatching (a l) (a l) × PlanarMatching (a l) (a l))
    (hX : ∃ l, (X l).1 ≠ PlanarMatching.id (a l) ∨ (X l).2 ≠ PlanarMatching.id (a l)) :
    ∃ j c y, a j = c + 2 ∧ petalVector A δ a (x ≫ TL.diagram δ (petalMatching X)) =
      petalVector A δ (update a j c) y := by
  obtain ⟨j, s, k, n, hn, i, E, hk, hi, hE⟩ := TL.exists_petalMatching_eq_comp_cupAt (δ := δ) hX
  obtain ⟨c, hc⟩ : ∃ c, a j = c + 2 := ⟨a j - 2, by omega⟩
  have hsum := StrandShift.rowOffset_update_of_lt a j c j.isLt
  have hroom := StrandShift.rowOffset_add_two_mul_le a j
  simp only [← StrandShift.petalSize_eq_rowOffset] at hsum hroom
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let q : Fin (m + 1) :=
    ⟨StrandShift.rowOffset a j + (if s then 0 else c) + (c - k), by split_ifs <;> omega⟩
  have hcast : ∀ {N M : ℕ} (e : N = M) (f : TLCat.of δ 0 ⟶ TLCat.of δ N),
      f ≫ eqToHom (TL.of_congr e) = TL.castHom rfl e f := by
    rintro N M rfl f
    rw [eqToHom_refl, Category.comp_id, TL.castHom_rfl]
  have hm : petalSize (update a j c) = m := by omega
  refine ⟨j, c, TL.castHom rfl hm.symm ((x ≫ TL.diagram δ E) ≫
    TL.diagram δ (PlanarMatching.capAt q)), hc, ?_⟩
  rw [hE, ← Category.assoc, ← Category.assoc, hcast hn.symm]
  exact petalVector_slide hδA hc (k := k) (by omega) hn hm
    (by rw [hi, StrandShift.val_petalPlace_eq]; split_ifs <;> omega) (q := q) rfl _

/-- Rows of petals with their signs round the holes span as many copies of the state space as
there are sign patterns. -/
theorem iSup_range_single_mkQ_petalVector {p : ℕ} (hodd : Odd p) (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hδA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (hδ : δ ≠ 0) :
    ⨆ a : Fin g → ℕ, LinearMap.range
        ((LinearMap.single ℂ (fun _ : Fin g → ℤˣ => bhmvStateSpace ℂ A [g])
          fun j => (-1) ^ a j).comp ((Submodule.mkQ _).comp (petalVector A δ a))) = ⊤ := by
  classical
  rw [eq_top_iff, ← LinearMap.iSup_range_single]
  refine iSup_le fun e => ?_
  rintro _ ⟨v, rfl⟩
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have hv := ((iSup_range_mkQ_petalVector (g := 0) hδA hδ).ge (Submodule.mem_top (x := v)))
    induction hv using Submodule.iSup_induction' with
    | mem a w hw =>
      obtain ⟨x, rfl⟩ := hw
      refine Submodule.mem_iSup_of_mem a ⟨x, ?_⟩
      rw [Subsingleton.elim e fun j => (-1) ^ a j]
      rfl
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  have hv := (classSpan_eq_top hodd hp hA (fun q : Hole [g] => e ⟨q.2, by
    obtain ⟨i, j⟩ := q
    exact j.isLt.trans_le (by fin_cases i; simp)⟩)).ge (Submodule.mem_top (x := v))
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨L, hL, rfl⟩ := hw
    obtain ⟨a, ha⟩ := exists_cutsStraight hg L
    obtain ⟨L', ε, hiso, hε, -, hbox, hstr⟩ := ha (lineHeight a)
      (fun j => (strictAnti_lineHeight a j).injective) (lineHeight_mem a)
    obtain ⟨x, hx⟩ := mk_mem_range_petalVector_of_straight hg hδA hδ a hε L' hbox hstr
    refine Submodule.mem_iSup_of_mem a ⟨x, ?_⟩
    have he : e = fun j => (-1) ^ a j := funext fun j => by
      rw [← windingSign_holeAngle_of_straight hε L' hstr j,
        ← FramedLink.windingSign_eq_of_isIsotopic (continuous_holeAngle _) hiso,
        hL (⟨0, j⟩ : Hole [g])]
    simp only [LinearMap.comp_apply, hx, he]
    rw [bhmvStateSpace.vector, SkeinModule.mk_eq_mk_of_isIsotopic hiso]
    rfl
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- The colourings up to an odd level are, with their multiplicities, `2 ^ g` copies of those
below half of it. -/
theorem sum_petalMultiplicity_two_mul (m : ℕ) :
    ∑ a : Fin g → Fin (2 * m), TL.petalMultiplicity (2 * m - 1) (fun j => (a j : ℕ)) 0 =
      2 ^ g * ∑ a : Fin g → Fin m, TL.petalMultiplicity (2 * m - 1) (fun j => (a j : ℕ)) 0 := by
  let e : Bool × Fin m ≃ Fin (2 * m) :=
    { toFun := fun x => ⟨if x.1 then 2 * m - 1 - x.2 else x.2, by split_ifs <;> omega⟩
      invFun := fun b => (decide (m ≤ b), ⟨if m ≤ b then 2 * m - 1 - b else b, by
        split_ifs <;> omega⟩)
      left_inv := fun ⟨b, x⟩ => by
        have := x.isLt
        cases b
        · exact Prod.ext (decide_eq_false (show ¬ m ≤ (x : ℕ) by omega))
            (Fin.ext (if_neg (show ¬ m ≤ (x : ℕ) by omega)))
        · refine Prod.ext (decide_eq_true (show m ≤ 2 * m - 1 - x by omega))
            (Fin.ext ((if_pos (show m ≤ 2 * m - 1 - x by omega)).trans ?_))
          show 2 * m - 1 - (2 * m - 1 - x) = x
          omega
      right_inv := fun b => by
        have := b.isLt
        refine Fin.ext ?_
        by_cases h : m ≤ (b : ℕ)
        · simp only [h, decide_true, if_true]; omega
        · simp [h] }
  rw [← Fintype.sum_equiv ((Equiv.arrowProdEquivProdArrow (Fin g) (fun _ => Bool)
      (fun _ => Fin m)).symm.trans (Equiv.arrowCongr (Equiv.refl (Fin g)) e))
    (fun x : (Fin g → Bool) × (Fin g → Fin m) =>
      TL.petalMultiplicity (2 * m - 1) (fun j => (x.2 j : ℕ)) 0) _ fun x => ?_,
    Fintype.sum_prod_type]
  · simp
  · refine (TL.petalMultiplicity_flip _ _ (fun j => ?_) 0 (Nat.zero_le _)).symm
    have := (x.2 j).isLt
    refine ⟨by omega, ?_⟩
    show (e (x.1 j, x.2 j) : ℕ) = _ ∨ (e (x.1 j, x.2 j) : ℕ) = _
    simp only [e, Equiv.coe_fn_mk]
    cases x.1 j <;> simp

/-- At a primitive `2 p`-th root of unity, `p` odd, the dimension of the state space is at most
the number of coloured paths of petals coloured below `(p - 1) / 2`. -/
theorem finrank_bhmvStateSpace_le_card_colouredPath {m : ℕ} (hm : 1 ≤ m)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) :
    Module.Finite ℂ (bhmvStateSpace ℂ A [g]) ∧
      finrank ℂ (bhmvStateSpace ℂ A [g]) ≤ Fintype.card (ColouredPath (2 * m - 1) m g) := by
  have hA2 : IsPrimitiveRoot ((A : ℂ) ^ 2) (2 * m + 1) := hA.pow (by omega) rfl
  have hA4 : IsPrimitiveRoot ((A : ℂ) ^ 4) (2 * m + 1) := by
    have := hA2.pow_of_coprime 2 (Nat.coprime_two_left.2 ⟨m, rfl⟩)
    rwa [← pow_mul] at this
  set δ : ℂ := -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2
  have hq : IsPrimitiveRoot (((-A ^ 2 : ℂˣ) : ℂ) ^ 2) (2 * m + 1) := by
    push_cast
    rwa [neg_sq, ← pow_mul]
  have hqδ : ((-A ^ 2 : ℂˣ) : ℂ) + (((-A ^ 2)⁻¹ : ℂˣ) : ℂ) = δ := by
    simp [δ, inv_pow]
    ring
  have hord : orderOf (A ^ 4) = 2 * m + 1 := by
    rw [← orderOf_units, Units.val_pow_eq_pow_val, ← hA4.eq_orderOf]
  have hu : ∀ j : ℕ, 1 ≤ j → j < 2 * m - 1 + 1 → (Chebyshev.S ℂ j).eval δ ≠ 0 := fun j _ hj =>
    hqδ ▸ chebyshevS_ne_zero_of_isPrimitiveRoot_sq hq (by omega)
  have h0 : (Chebyshev.S ℂ (2 * m - 1 + 1 : ℕ)).eval δ = 0 := by
    have := chebyshevS_eq_zero_of_isPrimitiveRoot_sq (m := 2 * m + 1) (by omega) hq
    rw [show 2 * m - 1 + 1 = 2 * m + 1 - 1 by omega, ← hqδ]
    exact this
  have hδ0 : δ ≠ 0 := by simpa using hu 1 le_rfl (by omega)
  have hrK : ((2 * m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  let W := fun _ : Fin g → ℤˣ => bhmvStateSpace ℂ A [g]
  let v := fun a : Fin g → ℕ => (LinearMap.single ℂ W fun j => (-1) ^ a j).comp
    ((Submodule.mkQ _).comp (petalVector A δ a))
  obtain ⟨hfin, hle⟩ := TL.finrank_le_sum_petalMultiplicity (k := 2 * m - 1)
    (V := (Fin g → ℤˣ) → bhmvStateSpace ℂ A [g]) v hu h0
    (fun a x z hz => by
      have h := mkQ_petalVector_comp_eq_zero (δ := δ) (r := 2 * m + 1) (by omega) hord hrK rfl hδ0
        a x hz
      exact (congrArg (LinearMap.single ℂ W fun j => (-1) ^ a j) h).trans (map_zero _))
    (fun a x X hX => by
      obtain ⟨j, c, y, hc, he⟩ := exists_petalVector_update_eq (δ := δ) rfl a x X hX
      refine Submodule.mem_iSup_of_mem (update a j c) (Submodule.mem_iSup_of_mem ?_ ⟨y, ?_⟩)
      · exact Finset.sum_lt_sum (fun l _ => by
          rcases eq_or_ne l j with rfl | hl <;> simp [*]) ⟨j, Finset.mem_univ _, by simp [hc]⟩
      · have hsign : (fun l => (-1 : ℤˣ) ^ update a j c l) = fun l => (-1) ^ a l :=
          funext fun l => by
            rcases eq_or_ne l j with rfl | hl
            · simp [hc, pow_add]
            · simp [hl]
        simp only [v, LinearMap.comp_apply]
        rw [he, hsign])
    (by omega) (iSup_range_single_mkQ_petalVector ⟨m, rfl⟩ (by omega) hA rfl hδ0)
  have hV : Module.Finite ℂ (bhmvStateSpace ℂ A [g]) :=
    Module.Finite.of_surjective (LinearMap.proj (R := ℂ) (φ := W) fun _ => 1)
      fun w => ⟨fun _ => w, rfl⟩
  refine ⟨hV, Nat.le_of_mul_le_mul_left (c := 2 ^ g) ?_ (by positivity)⟩
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_units_int, smul_eq_mul] at hle
  refine hle.trans (le_of_eq ?_)
  rw [card_colouredPath, ← sum_petalMultiplicity_two_mul]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rfl

end BHMVPlanar

end Canon

end
