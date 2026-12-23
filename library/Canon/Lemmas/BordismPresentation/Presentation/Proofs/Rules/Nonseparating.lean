/-
The stabiliser of the first curve of a Humphries system, in every positive genus.
-/
import Canon.Surface.Wajnryb.Proofs.GenusOne
import Canon.Surface.Wajnryb.Proofs.Stabiliser.Surjective
import Canon.Surface.Wajnryb.Proofs.Twists.Braid
import Canon.Surface.Wajnryb.Proofs.Twists.Commute

/-!
# Subgroups holding the stabiliser of a nonseparating curve

On a closed oriented surface of genus `g ≥ 1` with left-handed twists `T` about a Humphries
system, a subgroup with the twists `T i`, `i ≠ 2`, the turn `T 2 T 1 T 1 T 2` and, from genus
three on, the conjugate of `T 0` by the square of the product up the chain contains every class
fixing that of the first curve.  From genus two on this is `Surface.Wajnryb.mem_of_smul_eq`, the
conjugates of the later twists being read off from the braid relations; on the torus the
centraliser of a transvection is spanned by it and minus one, and minus one is the cube of the
product of the two twists.

## Main results

* `BordismPresentation.Nonseparating.upWord_conj_twist`: the product up the chain conjugates each
  twist to the next, in every genus.
* `BordismPresentation.Nonseparating.commute_transvection`: the centraliser in `SL(2, ℤ)` of a
  transvection.
* `BordismPresentation.Nonseparating.mem_of_smul_eq`: the criterion.
-/

noncomputable section

open Set Function
open FreeGroup (of)
open scoped Manifold ContDiff MatrixGroups
open Surface Surface.Wajnryb

namespace BordismPresentation.Nonseparating

/-- In a family whose neighbours from one on braid and whose other pairs commute, the product of
an initial segment moves each member of the segment but the last to the next. -/
theorem prod_range_mul {G : Type*} [Group G] {x : ℕ → G} {N n i : ℕ}
    (hb : ∀ i, 1 ≤ i → i + 1 ≤ N → x i * x (i + 1) * x i = x (i + 1) * x i * x (i + 1))
    (hc : ∀ i j, 1 ≤ i → i + 2 ≤ j → j ≤ N → Commute (x i) (x j))
    (hi : 1 ≤ i) (hin : i + 1 ≤ n) (hn : n ≤ N) :
    ((List.range' 1 n).map x).prod * x i = x (i + 1) * ((List.range' 1 n).map x).prod := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Relations.prod_range_succ]
    rcases Nat.lt_or_ge i n with h | h
    · rw [mul_assoc, ← (hc i (n + 1) hi (by omega) (by omega)).eq, ← mul_assoc,
        ih (by omega) (by omega), mul_assoc]
    · obtain rfl : i = n := by omega
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      have hcm : Commute (x (m + 1 + 1)) ((List.range' 1 m).map x).prod :=
        Relations.commute_prod_range fun j hj hj' => (hc j _ hj (by omega) (by omega)).symm
      rw [Relations.prod_range_succ]
      calc ((List.range' 1 m).map x).prod * x (m + 1) * x (m + 1 + 1) * x (m + 1)
          = ((List.range' 1 m).map x).prod * (x (m + 1) * x (m + 1 + 1) * x (m + 1)) := by
            group
        _ = ((List.range' 1 m).map x).prod * x (m + 1 + 1) * (x (m + 1) * x (m + 1 + 1)) := by
            rw [hb (m + 1) (by omega) (by omega)]; group
        _ = x (m + 1 + 1) * (((List.range' 1 m).map x).prod * x (m + 1) * x (m + 1 + 1)) := by
            rw [← hcm.eq]; group

/-- A matrix of determinant one which commutes with the transvection is, up to sign, a power of
it. -/
theorem commute_transvection {t M : SL(2, ℤ)}
    (ht : (t : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1]) (h : Commute t M) :
    ∃ n : ℤ, M = t ^ n ∨ M = -(t ^ n) := by
  have htT : t = ModularGroup.T := Subtype.ext (by rw [ht, ModularGroup.coe_T])
  have e : ∀ i j, ((t * M : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i j =
      ((M * t : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i j := fun i j => by rw [h.eq]
  have h00 := e 0 0
  have h01 := e 0 1
  have hdet : (M : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := M.2
  simp [Matrix.SpecialLinearGroup.coe_mul, ht, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  rw [Matrix.det_fin_two, h00, mul_zero, sub_zero] at hdet
  have h11 : M 0 0 = M 1 1 := by linarith
  rw [h11] at hdet
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with hs | hs
  · refine ⟨M 0 1, .inl (Subtype.ext ?_)⟩
    rw [htT, ModularGroup.coe_T_zpow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h11, hs]
  · refine ⟨-(M 0 1), .inr (Subtype.ext ?_)⟩
    rw [Matrix.SpecialLinearGroup.coe_neg, htT, ModularGroup.coe_T_zpow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h11, hs]

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}
  {Sg : ClosedOriented S g} {c : ℕ → Set S} {T : ℕ → HomeoMod Sg.orientation (∅ : Set S)}

/-- The product up the chain of twists conjugates each to the next, in every genus. -/
theorem upWord_conj_twist (hc : IsHumphriesSystem g c)
    (hT : ∀ i, 1 ≤ i → i ≤ 2 * g → IsLeftDehnTwist Sg.orientation (c i) (T i)) {i : ℕ}
    (hi : 1 ≤ i) (hi' : i + 1 ≤ 2 * g) : upWord g T * T i * (upWord g T)⁻¹ = T (i + 1) := by
  have hidx : ∀ {i}, 1 ≤ i → i ≤ 2 * g → i ∈ humphriesIndices g := fun {i} h1 h2 => by
    unfold humphriesIndices
    split <;> simp <;> omega
  have hs : ∀ i, 1 ≤ i → i ≤ 2 * g → IsSimpleClosedCurve (c i) := fun i h1 h2 =>
    (hc.isNonseparatingCurve i (hidx h1 h2)).1
  have hb : ∀ i, 1 ≤ i → i + 1 ≤ 2 * g →
      T i * T (i + 1) * T i = T (i + 1) * T i * T (i + 1) := fun i h1 h2 =>
    (hT i h1 (by omega)).braid (hT _ (by omega) h2) (hs i h1 (by omega)) (hs _ (by omega) h2)
      (hc.crossOnce _ (hidx h1 (by omega)) _ (hidx (by omega) h2) (.inl ⟨h1, rfl⟩))
  have hcm : ∀ i j, 1 ≤ i → i + 2 ≤ j → j ≤ 2 * g → Commute (T i) (T j) := fun i j h1 h2 h3 =>
    (hT i h1 (by omega)).commute (hT j (by omega) h3) (hs j (by omega) h3)
      (hc.disjoint _ (hidx h1 (by omega)) _ (hidx (by omega) h3) (by omega)
        (by unfold humphriesMeets; omega))
  rw [show upWord g T * T i = T (i + 1) * upWord g T from prod_range_mul hb hcm hi hi' le_rfl,
    mul_inv_cancel_right]

/-- A class fixing that of a curve commutes with the twist about it. -/
theorem commute_of_smul_eq {d : Set S} {t a : HomeoMod Sg.orientation (∅ : Set S)}
    (ht : IsLeftDehnTwist Sg.orientation d t) (hd : IsSimpleClosedCurve d)
    (ha : a • CurveClass.mk d hd = CurveClass.mk d hd) : Commute a t := by
  induction a using QuotientGroup.induction_on with
  | H u =>
    rw [CurveClass.mk_smul_mk, CurveClass.mk_eq_mk_iff] at ha
    exact mul_inv_eq_iff_eq_mul.1 ((ht.conj u).eq_of_isotopic ht ha)

omit [CompactSpace S] in
/-- On the torus a class commuting with the first twist is a power of it, possibly times the
cube of the product of the two twists. -/
theorem exists_zpow_of_commute (Sg : ClosedOriented S 1) (d : Fin 2 → Set S)
    (t : Fin 2 → HomeoMod Sg.orientation (∅ : Set S)) (hd : IsCurveChain d)
    (ht : ∀ i, IsLeftDehnTwist Sg.orientation (d i) (t i))
    {a : HomeoMod Sg.orientation (∅ : Set S)} (ha : Commute a (t 0)) :
    ∃ n : ℤ, a = t 0 ^ n ∨ a = (t 0 * t 1) ^ 3 * t 0 ^ n := by
  obtain ⟨hsur, hker⟩ := isPresentation_genus_one Sg d t hd ht
  let u : SL(2, ℤ) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two_of]⟩
  let v : SL(2, ℤ) := ⟨!![1, 0; -1, 1], by simp [Matrix.det_fin_two_of]⟩
  have hf : (FreeGroup.lift ![u, v]).ker = (FreeGroup.lift t).ker := by
    rw [hker]
    exact Matrix.SpecialLinearGroup.ker_eq_normalClosure_of_transvections
      (φ := FreeGroup.lift ![u, v]) (by simp [u]) (by simp [v])
  let L := (FreeGroup.lift t).liftOfSurjective hsur ⟨FreeGroup.lift ![u, v], hf.ge⟩
  have hL : ∀ w, L (FreeGroup.lift t w) = FreeGroup.lift ![u, v] w :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨FreeGroup.lift ![u, v], hf.ge⟩
  have hinj : Injective L := by
    rw [injective_iff_map_eq_one]
    intro y hy
    obtain ⟨w, rfl⟩ := hsur y
    rw [hL] at hy
    exact MonoidHom.mem_ker.1 (hf ▸ MonoidHom.mem_ker.2 hy)
  have h0 : L (t 0) = u := by simpa using hL (of 0)
  have h1 : L (t 1) = v := by simpa using hL (of 1)
  have hneg : (u * v) ^ 3 = -1 := Subtype.ext (by
    simp only [u, v, pow_succ, pow_zero, one_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, Matrix.one_fin_two]
    decide)
  obtain ⟨n, hn | hn⟩ := commute_transvection (t := u) (M := L a) rfl
    (h0 ▸ (ha.map L).symm)
  · exact ⟨n, .inl (hinj (by rw [map_zpow, h0, hn]))⟩
  · exact ⟨n, .inr (hinj (by
      rw [map_mul, map_pow, map_mul, map_zpow, h0, h1, hn, hneg, neg_one_mul]))⟩

/-- **The criterion in every positive genus.**  A subgroup with the twists other than the second,
the turn and, from genus three on, the conjugate of the zeroth by the square of the product up
the chain contains every class fixing that of the first curve. -/
theorem mem_of_smul_eq (hg : 1 ≤ g) (hc : IsHumphriesSystem g c)
    (hex : ∀ i ∈ humphriesIndices g, ∃ τ, IsDehnTwist Sg.orientation ∅ (c i) τ)
    (hT : ∀ i ∈ humphriesIndices g, IsLeftDehnTwist Sg.orientation (c i) (T i))
    (K : Subgroup (HomeoMod Sg.orientation (∅ : Set S)))
    (hK : ∀ i ∈ humphriesIndices g, i ≠ 2 → T i ∈ K) (hflip : flipWord T ∈ K)
    (h0 : 3 ≤ g → upWord g T * upWord g T * T 0 * (upWord g T * upWord g T)⁻¹ ∈ K)
    (h1 : IsSimpleClosedCurve (c 1)) {a : HomeoMod Sg.orientation (∅ : Set S)}
    (ha : a • CurveClass.mk (c 1) h1 = CurveClass.mk (c 1) h1) : a ∈ K := by
  have hidx : ∀ {i}, 1 ≤ i → i ≤ 2 * g → i ∈ humphriesIndices g := fun {i} h1 h2 => by
    unfold humphriesIndices
    split <;> simp <;> omega
  rcases (show g = 1 ∨ 2 ≤ g by omega) with rfl | hg2
  · have hc1 : IsCurveChain fun i : Fin 2 => c (i + 1) :=
      ⟨fun i => (hc.isNonseparatingCurve _ (hidx (by omega) (by omega))).1,
        fun i j h => hc.crossOnce _ (hidx (by omega) (by omega)) _ (hidx (by omega) (by omega))
          (.inl ⟨by omega, by omega⟩),
        fun i j h => absurd h (by omega)⟩
    have hm1 : T 1 ∈ K := hK 1 (hidx le_rfl (by omega)) (by omega)
    obtain ⟨n, hn | hn⟩ := exists_zpow_of_commute Sg (fun i : Fin 2 => c (i + 1))
      (fun i => T (i + 1)) hc1 (fun i => hT _ (hidx (by omega) (by omega)))
      (a := a) (commute_of_smul_eq (hT 1 (hidx le_rfl (by omega))) h1 ha)
    · rw [hn]
      exact zpow_mem hm1 n
    · rw [hn]
      refine mul_mem ?_ (zpow_mem hm1 n)
      have hbr : T 1 * T 2 * T 1 = T 2 * T 1 * T 2 :=
        (hT 1 (hidx le_rfl (by omega))).braid (hT 2 (hidx (by omega) le_rfl)) h1
          (hc.isNonseparatingCurve _ (hidx (by omega) le_rfl)).1
          (hc.crossOnce _ (hidx le_rfl (by omega)) _ (hidx (by omega) le_rfl)
            (.inl ⟨le_rfl, rfl⟩))
      have e : (T 1 * T 2) ^ 3 = T 1 * flipWord T * T 1 := by
        calc (T 1 * T 2) ^ 3 = T 1 * T 2 * T 1 * (T 2 * T 1 * T 2) := by
              simp only [pow_succ, pow_zero, one_mul, mul_assoc]
          _ = T 1 * T 2 * T 1 * (T 1 * T 2 * T 1) := by rw [hbr]
          _ = T 1 * flipWord T * T 1 := by simp only [flipWord, mul_assoc]
      show (T 1 * T 2) ^ 3 ∈ K
      rw [e]
      exact mul_mem (mul_mem hm1 hflip) hm1
  · have hle : ∀ {i}, i ≤ 2 * g → i ∈ humphriesIndices g :=
      DehnLickorish.mem_humphriesIndices_of_le hg2
    refine Surface.Wajnryb.mem_of_smul_eq hg2 hc hex (fun i hi => hT i (hle hi)) K
      (fun i hi => hK i (hle hi)) hflip (fun i hi => ?_) h1 ha
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · refine h0 ?_
      by_contra h3
      simp [humphriesIndices, show ¬ 2 ≤ g - 1 by omega] at hi
    · have hi2 : i + 2 ≤ 2 * g := by
        unfold humphriesIndices at hi
        split at hi <;> simp at hi <;> omega
      have hT' : ∀ i, 1 ≤ i → i ≤ 2 * g → IsLeftDehnTwist Sg.orientation (c i) (T i) :=
        fun i _ h => hT i (hle h)
      rw [show upWord g T * upWord g T * T i * (upWord g T * upWord g T)⁻¹ =
          upWord g T * (upWord g T * T i * (upWord g T)⁻¹) * (upWord g T)⁻¹ by group,
        upWord_conj_twist hc hT' hpos (by omega),
        upWord_conj_twist hc hT' (by omega) (by omega)]
      exact hK _ (hle (by omega)) (by omega)

end BordismPresentation.Nonseparating
