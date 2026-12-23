/-
A saddle lowers the Euler characteristic by one.
-/
import Canon.Lemmas.BarNatan.DiskCob3.CrossingPicture
import Canon.Lemmas.BarNatan.DiskCob3.SaddleDisc
import Canon.Lemmas.BarNatan.Underlying.Parts
import Canon.Lemmas.Khovanov.MarkedRegion.CurveEnds
import Canon.Lemmas.SimplicialComplex.EulerCharacteristicSpace
import Canon.Lemmas.SingularHomology.EulerBranchedCover
import Canon.Lemmas.SingularHomology.EulerHandles

/-!
# The Euler characteristic of a saddle

If a strip over the two arcs of a smoothing of a crossing is replaced by the saddle, the Euler
characteristic becomes smaller by one.  By the Mayer–Vietoris sequence the change does not depend on
the rest of the surface, and for the saddle alone a disc takes the place of two discs.

## Main results

* `BarNatan.DiskCob3.eulerCharacteristic_of_saddle`
-/

open Set Metric Topology AlgebraicTopology
open BarNatan.Underlying (eulerCharacteristic_biUnion)
open Supplements.MarkedRegion (eulerCharacteristic_arc)

noncomputable section

namespace AlgebraicTopology

/-- The Euler characteristic of a set in the union of two open ones, if its homology and the one of
the part in both are of finite type. -/
theorem eulerCharacteristic_eq_of_subset_union {E : Type} [TopologicalSpace E] {X U V : Set E}
    (hU : IsOpen U) (hV : IsOpen V) (hX : X ⊆ U ∪ V) {N : ℕ} (f : IsHomologyFinite X N)
    (fI : IsHomologyFinite ↥(X ∩ (U ∩ V)) N) : eulerCharacteristic X =
      eulerCharacteristic ↥(X ∩ U) + eulerCharacteristic ↥(X ∩ V) -
        eulerCharacteristic ↥(X ∩ (U ∩ V)) := by
  have e : ∀ W : Set E, Nonempty (↥((Subtype.val : X → E) ⁻¹' W) ≃ₜ ↥(X ∩ W)) := fun W =>
    ⟨(IsEmbedding.subtypeVal.homeomorphImage _).trans
      (.setCongr (Subtype.image_preimage_coe X W))⟩
  obtain ⟨eU⟩ := e U
  obtain ⟨eV⟩ := e V
  obtain ⟨eI⟩ := e (U ∩ V)
  have hcov : interior ((Subtype.val : X → E) ⁻¹' U) ∪ interior ((Subtype.val : X → E) ⁻¹' V) =
      univ := by
    rw [(hU.preimage continuous_subtype_val).interior_eq,
      (hV.preimage continuous_subtype_val).interior_eq]
    exact eq_univ_of_forall fun x => hX x.2
  have fI' := fI.of_homeomorph eI.symm
  rw [(IsHomologyFinite.of_cover _ _ hcov (.left_of_cover hcov f fI')
    (.left_of_cover ((union_comm _ _).trans hcov) f (by rwa [inter_comm])) fI').2,
    eulerCharacteristic_eq_of_homeomorph eU, eulerCharacteristic_eq_of_homeomorph eV,
    ← eulerCharacteristic_eq_of_homeomorph eI]
  rfl

end AlgebraicTopology

namespace BarNatan.DiskCob3

open CylinderCobordism (solidCylinder)

/-- The four strips near the wall in which a saddle does not move. -/
def wallStrips : Set (ℂ × ℝ) :=
  {p | (p.1 ^ 2).re = 0 ∧ 1 / 2 < ‖p.1‖ ^ 2 ∧ ‖p.1‖ < 1 ∧ p.2 ∈ Icc (0 : ℝ) 1}

theorem isHomologyFinite_wallStrips : IsHomologyFinite wallStrips 1 := by
  let F : Set (ℂ × ℝ) := {p | (p.1 ^ 2).re = 0 ∧ ‖p.1‖ = 1 ∧ p.2 = 0}
  have hF : F.Finite := by
    refine (((Polynomial.nthRoots 4 (-1 : ℂ)).toFinset.finite_toSet).image
      fun z => ((z, 0) : ℂ × ℝ)).subset ?_
    rintro ⟨z, t⟩ ⟨h1, h2, h3⟩
    refine ⟨z, ?_, Prod.ext rfl h3.symm⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (by norm_num)]
    have h4 : (z ^ 2).im ^ 2 = 1 := by
      have h5 : ‖z ^ 2‖ ^ 2 = 1 := by rw [norm_pow, h2, one_pow, one_pow]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, h1] at h5
      linarith
    have h6 : z ^ 4 = (z ^ 2) ^ 2 := by ring
    rw [h6]
    apply Complex.ext
    · rw [pow_two (z ^ 2), Complex.mul_re, h1, Complex.neg_re, Complex.one_re]
      linarith
    · rw [pow_two (z ^ 2), Complex.mul_im, h1, Complex.neg_im, Complex.one_im]
      ring
  have : Finite F := hF
  have hn : ∀ p ∈ wallStrips, 0 < ‖p.1‖ := fun p hp => (norm_nonneg _).lt_of_ne fun h => by
    have := hp.2.1
    rw [← h] at this
    norm_num at this
  have hsq : ∀ (s : ℝ) (z : ℂ), ((s • z) ^ 2).re = s ^ 2 * (z ^ 2).re := fun s z => by
    rw [smul_pow, Complex.smul_re, smul_eq_mul]
  have key : Nonempty (ContinuousMap.HomotopyEquiv wallStrips F) := by
    refine Geometry.SimplicialComplex.nonempty_homotopyEquiv_of_segment
      (r := fun p => (‖p.1‖⁻¹ • p.1, 0)) (g := fun p => (3 / 4 : ℝ) • p)
      (fun p hp => ContinuousAt.continuousWithinAt (((continuous_fst.norm.continuousAt.inv₀
        (hn p hp).ne').smul continuous_fst.continuousAt).prodMk continuousAt_const))
      (by fun_prop) (fun p hp => ⟨by rw [hsq, hp.1, mul_zero], by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn p hp).ne'], rfl⟩)
      (fun p hp => ⟨?_, ?_, ?_, ?_⟩) ?_ fun p hp => ?_
    · rw [Prod.smul_fst, hsq, hp.1, mul_zero]
    · rw [Prod.smul_fst, norm_smul, hp.2.1]
      norm_num
    · rw [Prod.smul_fst, norm_smul, hp.2.1]
      norm_num
    · rw [Prod.smul_snd, hp.2.2]
      norm_num
    · rintro ⟨w, t⟩ ⟨h1, h2, h3, h4⟩ _ ⟨a, b, ha, hb, hab, rfl⟩
      have hw : 0 < ‖w‖ := hn (w, t) ⟨h1, h2, h3, h4⟩
      have e1 : (a • (w, t) + b • (3 / 4 : ℝ) • (‖w‖⁻¹ • w, (0 : ℝ)) : ℂ × ℝ) =
          ((a + b * (3 / 4 * ‖w‖⁻¹)) • w, a * t) := by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, Prod.smul_fst, smul_smul, add_smul, mul_assoc]
        · simp
      have e2 : ‖(a + b * (3 / 4 * ‖w‖⁻¹)) • w‖ = a * ‖w‖ + b * (3 / 4) := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), add_mul, mul_assoc, mul_assoc,
          inv_mul_cancel₀ hw.ne', mul_one]
      change (a • (w, t) + b • (3 / 4 : ℝ) • (‖w‖⁻¹ • w, (0 : ℝ)) : ℂ × ℝ) ∈ wallStrips
      rw [e1]
      refine ⟨by rw [hsq, h1, mul_zero], ?_, ?_, mul_nonneg ha h4.1,
        mul_le_one₀ (by linarith) h4.1 h4.2⟩
      · rw [e2]
        have h5 : 1 / 2 < min ‖w‖ (3 / 4) ^ 2 := by
          rcases min_choice ‖w‖ (3 / 4) with h | h <;> rw [h]
          exacts [h2, by norm_num]
        refine h5.trans_le (pow_le_pow_left₀ (le_min hw.le (by norm_num)) ?_ 2)
        have h6 := mul_le_mul_of_nonneg_left (min_le_left ‖w‖ (3 / 4)) ha
        have h7 := mul_le_mul_of_nonneg_left (min_le_right ‖w‖ (3 / 4)) hb
        calc min ‖w‖ (3 / 4) = a * min ‖w‖ (3 / 4) + b * min ‖w‖ (3 / 4) := by
              rw [← add_mul, hab, one_mul]
          _ ≤ _ := add_le_add h6 h7
      · rw [e2]
        change ‖w‖ < 1 at h3
        nlinarith
    · refine Prod.ext ?_ hp.2.2.symm
      change ‖(3 / 4 : ℝ) • p.1‖⁻¹ • (3 / 4 : ℝ) • p.1 = p.1
      rw [norm_smul, hp.2.1, smul_smul]
      norm_num
  obtain ⟨e⟩ := key
  exact (isHomologyFinite_of_homotopyEquiv_discrete e).1

/-- The strips over the arcs of a smoothing of a crossing. -/
def strips (a : ℝ) : Set (ℂ × ℝ) :=
  {z | ‖z‖ ≤ 1 ∧ crossingFun a z = 0} ×ˢ Icc 0 1

theorem eulerCharacteristic_strips {a : ℝ} (ha : a ^ 2 = 1) :
    (∃ N, IsHomologyFinite (strips a) N) ∧ eulerCharacteristic (strips a) = 2 := by
  obtain ⟨q, hq, rfl⟩ : ∃ q < 2, (-1 : ℝ) ^ q = a := by
    rcases eq_or_eq_neg_of_sq_eq_sq a 1 (by rw [ha, one_pow]) with h | h
    exacts [⟨0, two_pos, by rw [h, pow_zero]⟩, ⟨1, one_lt_two, by rw [h, pow_one]⟩]
  have h1 : {z | ‖z‖ ≤ 1 ∧ crossingFun ((-1) ^ q) z = 0} =
      ⋃ i ∈ ({q, q + 2} : Finset ℕ), turnedArc i := by
    ext z
    have h2 : ((-Complex.I) ^ (q + 2) * z).re = -((-Complex.I) ^ q * z).re := by
      simp [pow_add]
    have h3 : (-1 : ℝ) ^ (q + 2) = (-1) ^ q := by rw [pow_add, neg_one_sq, mul_one]
    simp only [Finset.mem_insert, Finset.mem_singleton, iUnion_iUnion_eq_or_left,
      iUnion_iUnion_eq_left, mem_union, mem_turnedArc, h2, h3, mem_ofPred_eq]
    rw [← and_or_left, ← and_or_left, and_congr_right_iff]
    intro
    rw [and_iff_left]
    exact (le_total 0 _).imp id fun h => by linarith
  have h2 : ∀ i ∈ ({q, q + 2} : Finset ℕ), ∃ x y, Jordan.IsArc (turnedArc i) x y := by
    intro i hi
    have hi4 : i < 4 := by
      rcases Finset.mem_insert.1 hi with h | h
      · omega
      · rw [Finset.mem_singleton] at h
        omega
    exact ⟨_, _, isArc_turnedArc ⟨i, hi4⟩⟩
  have h3 := eulerCharacteristic_biUnion (s := ({q, q + 2} : Finset ℕ)) (K := turnedArc)
    (fun i hi => by
      obtain ⟨x, y, h⟩ := h2 i hi
      exact h.isCompact)
    (by
      rw [Finset.coe_pair]
      exact pairwise_pair.2 fun _ => ⟨disjoint_turnedArc q, (disjoint_turnedArc q).symm⟩)
    fun i hi => by
      obtain ⟨x, y, h⟩ := h2 i hi
      exact ⟨_, (eulerCharacteristic_arc h).1⟩
  rw [← h1] at h3
  have h4 : ∑ i ∈ ({q, q + 2} : Finset ℕ), eulerCharacteristic (turnedArc i) = 2 := by
    rw [Finset.sum_congr rfl fun i hi => by
      obtain ⟨x, y, h⟩ := h2 i hi
      exact (eulerCharacteristic_arc h).2]
    simp
  rw [h4] at h3
  obtain ⟨⟨N, h5⟩, h6⟩ := h3
  have := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨h7, h8⟩ := h5.prod_of_contractibleSpace (Y := Icc (0 : ℝ) 1)
  exact ⟨⟨N, h7.of_homeomorph (Homeomorph.Set.prod _ _).symm⟩,
    (eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.prod _ _)).trans (h8.trans h6)⟩

theorem eulerCharacteristic_saddle {a : ℝ} (ha : a ^ 2 = 1) :
    IsHomologyFinite (saddle a) 1 ∧ eulerCharacteristic (saddle a) = 1 := by
  obtain ⟨e, -⟩ := isBallPair_saddle ha
  have := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have := e.contractibleSpace
  exact ⟨isHomologyFinite_of_contractibleSpace,
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace _⟩

/-- **A saddle lowers the Euler characteristic by one.** -/
theorem eulerCharacteristic_of_saddle {a b : ℝ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1)
    {X X' : Set (ℂ × ℝ)} (h : ∀ p, ‖p.1‖ ≤ 1 → (p ∈ X ↔ p ∈ saddle a))
    (h' : ∀ p, ‖p.1‖ ≤ 1 → (p ∈ X' ↔ p ∈ strips b)) (ho : ∀ p, 1 ≤ ‖p.1‖ → (p ∈ X ↔ p ∈ X'))
    (f : ∃ N, IsHomologyFinite X N) (f' : ∃ N, IsHomologyFinite X' N) :
    eulerCharacteristic X' = eulerCharacteristic X + 1 := by
  let U : Set (ℂ × ℝ) := {p | ‖p.1‖ < 1}
  let V : Set (ℂ × ℝ) := {p | 1 / 2 < ‖p.1‖ ^ 2}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hV : IsOpen V := isOpen_lt continuous_const (by fun_prop)
  have hUV : ∀ X : Set (ℂ × ℝ), X ⊆ U ∪ V := fun X p _ => by
    rcases lt_or_ge ‖p.1‖ 1 with h | h
    · exact Or.inl h
    · exact Or.inr (show 1 / 2 < ‖p.1‖ ^ 2 by nlinarith)
  have hs : ∀ p : ℂ × ℝ, 1 / 2 < ‖p.1‖ ^ 2 → ∀ c, crossingFun c p.1 = (p.1 ^ 2).re :=
    fun p hp c => by
      rw [crossingFun, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, sub_zero]
  have hin : ∀ p : ℂ × ℝ, ‖p.1‖ ≤ 1 → 1 / 2 < ‖p.1‖ ^ 2 →
      (p ∈ saddle a ↔ (p.1 ^ 2).re = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1) ∧
        (p ∈ strips b ↔ (p.1 ^ 2).re = 0 ∧ p.2 ∈ Icc (0 : ℝ) 1) := fun p h1 h2 => by
    constructor
    · change p ∈ closedBall 0 1 ×ˢ Icc 0 1 ∧ _ ↔ _
      rw [hs p h2, mem_prod, mem_closedBall_zero_iff, and_iff_right h1, and_comm]
    · change (_ ∧ _) ∧ _ ↔ _
      rw [hs p h2, and_iff_right h1]
  have key : ∀ {X X' : Set (ℂ × ℝ)}, (∀ p, ‖p.1‖ ≤ 1 → (p ∈ X ↔ p ∈ saddle a)) →
      (∀ p, ‖p.1‖ ≤ 1 → (p ∈ X' ↔ p ∈ strips b)) → (∀ p, 1 ≤ ‖p.1‖ → (p ∈ X ↔ p ∈ X')) →
      (∃ N, IsHomologyFinite X N) → (∃ N, IsHomologyFinite X' N) →
      eulerCharacteristic X' - eulerCharacteristic X =
        eulerCharacteristic ↥(strips b ∩ U) - eulerCharacteristic ↥(saddle a ∩ U) := by
    intro X X' h h' ho ⟨N, f⟩ ⟨N', f'⟩
    have e1 : X ∩ U = saddle a ∩ U := ext fun p => and_congr_left fun hp => h p (le_of_lt hp)
    have e2 : X' ∩ U = strips b ∩ U := ext fun p => and_congr_left fun hp => h' p (le_of_lt hp)
    have e3 : X ∩ (U ∩ V) = wallStrips := by
      ext p
      constructor
      · rintro ⟨h1, h2, h3⟩
        have h4 := (hin p h2.le h3).1.1 ((h p h2.le).1 h1)
        exact ⟨h4.1, h3, h2, h4.2⟩
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨(h p h3.le).2 ((hin p h3.le h2).1.2 ⟨h1, h4⟩), h3, h2⟩
    have e5 : X ∩ V = X' ∩ V := by
      ext p
      refine and_congr_left fun hp => ?_
      rcases le_total ‖p.1‖ 1 with h1 | h1
      · rw [h p h1, h' p h1, (hin p h1 hp).1, (hin p h1 hp).2]
      · exact ho p h1
    have e4 : X' ∩ (U ∩ V) = wallStrips := by
      rw [← e3, inter_comm U, ← inter_assoc, ← inter_assoc, e5]
    have h1 := eulerCharacteristic_eq_of_subset_union hU hV (hUV X) (f.mono (le_max_left N 1))
      (by rw [e3]; exact isHomologyFinite_wallStrips.mono (le_max_right N 1))
    have h2 := eulerCharacteristic_eq_of_subset_union hU hV (hUV X') (f'.mono (le_max_left N' 1))
      (by rw [e4]; exact isHomologyFinite_wallStrips.mono (le_max_right N' 1))
    rw [h1, h2, e1, e2, e3, e4, e5]
    ring
  have h1 := key h h' ho f f'
  have h2 := key (X := saddle a) (X' := strips b) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun p hp => by
      rcases hp.eq_or_lt with hp | hp
      · rw [(hin p hp.ge (by rw [← hp]; norm_num)).1, (hin p hp.ge (by rw [← hp]; norm_num)).2]
      · exact iff_of_false (fun h => (mem_closedBall_zero_iff.1 h.1.1).not_gt hp)
          fun h => h.1.1.not_gt hp)
    ⟨_, (eulerCharacteristic_saddle ha).1⟩ (eulerCharacteristic_strips hb).1
  rw [(eulerCharacteristic_saddle ha).2, (eulerCharacteristic_strips hb).2] at h2
  linarith

end BarNatan.DiskCob3

end
