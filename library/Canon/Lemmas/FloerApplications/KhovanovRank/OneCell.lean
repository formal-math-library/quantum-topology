/-
Lemmas only: the homology of a scalar extended by pairs of homogeneous polynomials.
-/
import Canon.Lemmas.FloerApplications.KhovanovRank.HomogeneousSequence
import Canon.Lemmas.FloerApplications.KhovanovRank.Partners
import Mathlib.Algebra.CharP.Algebra

/-!
# A scalar extended by pairs

Over a field of characteristic two let linear forms `ell` and quadratic forms `Q` form a regular
sequence, and let a linear form `L` and pairs of forms of degrees `(1, 1)`, `(2, 0)` or `(0, 2)`,
the form of degree zero being zero, generate the same ideal and satisfy `L * L + ∑ f g = 0`.
Written in the `ell` and `Q`, the operator `L + ∑ f X + g Y` is conjugate to a combination of
constant operators with constant partners, so its homology is free over the quotient by the
ideal (`FarFloer.KhovanovRank.exists_hasFreeHomology_pairs`).
-/

open Finset Matrix MvPolynomial

namespace FarFloer.KhovanovRank

variable {K σ : Type*} [Field K] {k l : ℕ} {ell : Fin k → MvPolynomial σ K}
  {Q : Fin l → MvPolynomial σ K}

/-- A combination with sums as coefficients. -/
theorem PairSystem.element_add {R : Type*} [CommRing R] {ι B : Type*} [Fintype ι] [Fintype B]
    [DecidableEq B] (S : PairSystem ι B R) (a b a' b' : ι → R) :
    S.element (fun i => a i + a' i) (fun i => b i + b' i) =
      S.element a b + S.element a' b' := by
  simp only [element, add_smul, sum_add_distrib]
  abel

/-- The two forms of a pair in the sequence, with the shape of its degrees. -/
private theorem exists_pair_expansion (hell : ∀ e, (ell e).IsHomogeneous 1)
    (hQ : ∀ m, (Q m).IsHomogeneous 2) {f g : MvPolynomial σ K}
    (hf : f ∈ Ideal.span (Set.range (Fin.append ell Q)))
    (hg : g ∈ Ideal.span (Set.range (Fin.append ell Q)))
    (hdeg : f.IsHomogeneous 1 ∧ g.IsHomogeneous 1 ∨ f.IsHomogeneous 2 ∧ g = 0 ∨
      f = 0 ∧ g.IsHomogeneous 2) :
    ∃ (a b : Fin (k + l) → K) (u v : Fin k → MvPolynomial σ K),
      (∀ e, constantCoeff (u e) = 0) ∧ (∀ e, constantCoeff (v e) = 0) ∧
      f = ∑ e, Fin.append ell Q e * (MvPolynomial.C (a e) + Fin.append u 0 e) ∧
      g = ∑ e, Fin.append ell Q e * (MvPolynomial.C (b e) + Fin.append v 0 e) ∧
      ((u = 0 ∧ v = 0 ∧ ∀ m, a (Fin.natAdd k m) = 0 ∧ b (Fin.natAdd k m) = 0) ∨
        (∀ e, a (Fin.castAdd l e) = 0 ∧ b (Fin.castAdd l e) = 0) ∧
          ((f = 0 ∧ a = 0 ∧ u = 0) ∨ (g = 0 ∧ b = 0 ∧ v = 0))) := by
  rcases hdeg with ⟨h1, h2⟩ | ⟨h1, rfl⟩ | ⟨rfl, h2⟩
  · obtain ⟨c, hc⟩ := exists_eq_sum_of_mem_span hell hQ h1 hf
    obtain ⟨c', hc'⟩ := exists_eq_sum_of_mem_span hell hQ h2 hg
    refine ⟨Fin.append c 0, Fin.append c' 0, 0, 0, by simp, by simp, ?_, ?_,
      Or.inl ⟨rfl, rfl, fun m => by simp⟩⟩ <;>
      simp [Fin.sum_univ_add, hc, hc', mul_comm]
  · obtain ⟨c, u, hu, hc⟩ := exists_eq_add_of_mem_span hell hQ h1 hf
    refine ⟨Fin.append 0 c, 0, u, 0, hu, by simp, ?_, ?_,
      Or.inr ⟨fun e => by simp, Or.inr ⟨rfl, rfl, rfl⟩⟩⟩ <;>
      simp [Fin.sum_univ_add, hc, mul_comm, add_comm]
  · obtain ⟨c, v, hv, hc⟩ := exists_eq_add_of_mem_span hell hQ h2 hg
    refine ⟨0, Fin.append 0 c, 0, v, by simp, hv, ?_, ?_,
      Or.inr ⟨fun e => by simp, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩ <;>
      simp [Fin.sum_univ_add, hc, mul_comm, add_comm]

/-- The constant coefficients in the sequence of generators of its ideal determine it. -/
private theorem eq_zero_of_orthogonal (hcc : ∀ e, constantCoeff (Fin.append ell Q e) = 0)
    (hreg : ∀ e f, Fin.append ell Q e * f ∈ Ideal.span (Fin.append ell Q '' {j | j < e}) →
      f ∈ Ideal.span (Fin.append ell Q '' {j | j < e}))
    {G : Set (MvPolynomial σ K)} (hG : ∀ e, Fin.append ell Q e ∈ Ideal.span G)
    (lam : Fin (k + l) → K)
    (h : ∀ x ∈ G, ∃ r : Fin (k + l) → MvPolynomial σ K,
      x = ∑ e, Fin.append ell Q e * r e ∧ ∑ e, lam e * constantCoeff (r e) = 0) :
    lam = 0 := by
  classical
  funext e₀
  obtain ⟨r, hr, hr0⟩ : ∃ r : Fin (k + l) → MvPolynomial σ K,
      Fin.append ell Q e₀ = ∑ e, Fin.append ell Q e * r e ∧
      ∑ e, lam e * constantCoeff (r e) = 0 := by
    have hmem := hG e₀
    generalize Fin.append ell Q e₀ = y at hmem ⊢
    induction hmem using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => exact ⟨0, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨r, rfl, hr⟩ := hx
      obtain ⟨s, rfl, hs⟩ := hy
      exact ⟨r + s, by simp [mul_add, sum_add_distrib], by
        simp [mul_add, sum_add_distrib, hr, hs]⟩
    | smul c x _ hx =>
      obtain ⟨r, rfl, hr⟩ := hx
      refine ⟨fun e => c * r e, by simp [mul_sum, mul_left_comm], ?_⟩
      simp only [map_mul, mul_left_comm (lam _), ← mul_sum, hr, mul_zero]
  have hs := constantCoeff_eq_zero_of_sum_mul _ hcc hreg
    (fun e => r e - if e = e₀ then 1 else 0) (by
      simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq',
        mem_univ, if_true, mul_comm (r _), ← hr, sub_self])
  have he : ∀ e, constantCoeff (r e) = if e = e₀ then (1 : K) else 0 := fun e => by
    have := hs e
    rw [map_sub, sub_eq_zero] at this
    rw [this]; split_ifs <;> simp
  simpa [he] using hr0

variable [CharP K 2] {ι B : Type*} [Fintype ι] [Fintype B]
  [DecidableEq B] (S : PairSystem ι B K)

/-- Free homology from coefficients with dual vectors. -/
private theorem exists_hasFreeHomology_of_coefficients {R : Type*} [CommRing R] [Algebra K R]
    [CharP R 2] {app : Fin (k + l) → R}
    (hreg : ∀ e f, app e * f ∈ Ideal.span (app '' {j | j < e}) →
      f ∈ Ideal.span (app '' {j | j < e}))
    {L : R} {f g : ι → R} {t : Fin (k + l) → K} {a b a' b' : Fin (k + l) → ι → K}
    {u v : Fin k → ι → R} (hL : L = ∑ e, app e * algebraMap K R (t e))
    (hf : ∀ i, f i = ∑ e, app e * (algebraMap K R (a e i) + Fin.append (fun e => u e i) 0 e))
    (hg : ∀ i, g i = ∑ e, app e * (algebraMap K R (b e i) + Fin.append (fun e => v e i) 0 e))
    (hq : ∀ e, t e * t e + ∑ i, a e i * b e i = 0)
    (hB : ∀ e e', e ≠ e' → ∑ i, (a e i * b e' i + b e i * a e' i) = 0)
    (hw : ∀ e e', ∑ i, (a e i * b' e' i + b e i * a' e' i) = if e = e' then 1 else 0)
    (hau : ∀ e e', ∑ i, (algebraMap K R (a e i) * v e' i + algebraMap K R (b e i) * u e' i) = 0)
    (hwu : ∀ e e', ∑ i, (algebraMap K R (a' (Fin.castAdd l e) i) * v e' i +
      algebraMap K R (b' (Fin.castAdd l e) i) * u e' i) = 0)
    (huu : ∀ e e', ∑ i, (u e i * v e' i + v e i * u e' i) = 0)
    (hu2 : ∀ e, ∑ i, u e i * v e i = 0) :
    ∃ (m : ℕ) (gen : Fin m → B → R), m * 2 ^ (k + l) = Fintype.card B ∧
      HasFreeHomology (Matrix.mulVecLin (S.total R L f g)) (Ideal.span (Set.range app)) gen := by
  -- the operators over the ring
  let φ : K → R := algebraMap K R
  let W : Fin (k + l) → Matrix B B R :=
    fun e => (S.map R).element (fun i => φ (a' e i)) fun i => φ (b' e i)
  let A : Fin (k + l) → Matrix B B R :=
    fun e => φ (t e) • 1 + (S.map R).element (fun i => φ (a e i)) fun i => φ (b e i)
  let M : Fin k → Matrix B B R := fun e => (S.map R).element (u e) (v e)
  have hmap : ∀ x y z w : ι → K, ∑ i, (φ (x i) * φ (y i) + φ (z i) * φ (w i)) =
      φ (∑ i, (x i * y i + z i * w i)) := fun x y z w => by simp [φ, map_sum]
  have hparts : HasPartners (fun e => (A e).mulVecLin) fun e => (W e).mulVecLin :=
    (S.map R).hasPartners _ _ _ _ _
      (fun e => by simpa [φ, map_sum] using congrArg φ (hq e))
      (fun e e' h => by rw [hmap, hB e e' h]; exact map_zero _)
      (fun e e' => by rw [hmap, hw e e']; split_ifs <;> simp [φ])
  have hAW : ∀ e, A e * W e + W e * A e = 1 := fun e =>
    Matrix.toLin'.injective <| LinearMap.ext fun x => by
      simpa [Matrix.toLin'_apply, add_mulVec, mulVec_mulVec] using hparts.partner e x
  have hcommAW : ∀ e e', e ≠ e' → Commute (A e) (W e') := fun e e' h =>
    ((Commute.one_left _).smul_left _).add_left ((S.map R).element_comm (by
      rw [hmap, hw e e', if_neg h]; exact map_zero _))
  have hAM : ∀ e e', Commute (A e) (M e') := fun e e' =>
    ((Commute.one_left _).smul_left _).add_left ((S.map R).element_comm (hau e e'))
  have hWM : ∀ e e', Commute (W (Fin.castAdd l e)) (M e') := fun e e' =>
    (S.map R).element_comm (hwu e e')
  have hMM : ∀ e e', Commute (M e) (M e') := fun e e' => (S.map R).element_comm (huu e e')
  have hM2 : ∀ e, M e * M e = 0 := fun e => by
    simp only [M, PairSystem.element_mul_self, hu2, zero_smul]
  obtain ⟨U, V, hUV, hVU, hUz, hUx⟩ := exists_conjugation PairSystem.add_self
    (fun e => A (Fin.castAdd l e)) (fun e => W (Fin.castAdd l e)) M (fun e => hAW _)
    (fun e e' h => hcommAW _ _ fun h' => h (Fin.castAdd_injective k l h'))
    (fun e e' => hAM _ _) hWM hMM hM2 univ
  -- the homology of the constant combination
  let T : Fin (k + l) → Matrix B B K :=
    fun e => t e • 1 + S.element (a e) (b e)
  have hT : ∀ e, (T e).map (algebraMap K R) = A e := fun e => by
    rw [Matrix.map_add _ (map_add _), S.map_element]
    congr 1
    ext x y
    rcases eq_or_ne x y with rfl | h
    · simp [φ]
    · simp [φ, h]
  obtain ⟨m, gen, hker, hgen, hind, hm⟩ := exists_basis_common_kernel (R := R) T
  refine ⟨m, fun i => U *ᵥ gen i, ?_, ?_⟩
  · have h := finrank_common_kernel (S.hasPartners t a b a' b'
      hq hB hw) ⊤ (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    rw [top_inf_eq, finrank_top, Module.finrank_fintype_fun_eq_card] at h
    rw [hm]
    exact h
  have hfree := hasFreeHomology_sum_smul (CharTwo.two_eq_zero (R := R)) hparts app hreg
    (fun i e => by simpa [hT] using hker i e)
    (fun x hx => hgen x fun e => by simpa [hT] using hx e) hind
  have hD : S.total R L f g = U * (∑ e, app e • A e) * V := by
    have htot : S.total R L f g = ∑ e, app e • (A e + (S.map R).element
        (fun i => Fin.append (fun e => u e i) 0 e) fun i => Fin.append (fun e => v e i) 0 e) := by
      simp only [A, add_assoc, ← PairSystem.element_add, smul_add, smul_smul]
      rw [sum_add_distrib, ← sum_smul, ← (S.map R).element_sum_mul]
      refine congrArg₂ _ ?_ (congrArg₂ _ (funext hf) (funext hg))
      exact congrArg (· • (1 : Matrix B B R)) hL
    rw [htot, mul_sum, sum_mul, Fin.sum_univ_add, Fin.sum_univ_add]
    refine congrArg₂ _ (sum_congr rfl fun e _ => ?_) (sum_congr rfl fun e _ => ?_)
    · simp only [Fin.append_left, mul_smul_comm, smul_mul_assoc, hUx e (mem_univ e)]
      rfl
    · have hz : Commute U (A (Fin.natAdd k e)) := hUz _ fun x _ =>
        ⟨hcommAW _ _ fun h => by
          have := congrArg Fin.val h
          simp at this
          omega, hAM _ _⟩
      simp [PairSystem.element, hz.eq, mul_assoc, hUV]
  refine hfree.of_homotopyEquivalence
    { toMap := U.mulVecLin
      invMap := V.mulVecLin
      homotopy := 0
      homotopy' := 0
      toMap_comm := fun x => ?_
      invMap_comm := fun x => ?_
      invMap_toMap := fun x => by simp [mulVec_mulVec, hVU]
      toMap_invMap := fun x => by simp [mulVec_mulVec, hUV] }
  all_goals
    simp only [hD, mulVecLin_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      ← Matrix.smul_mulVec, ← sum_mulVec, mulVec_mulVec]
    congr 1
  · rw [mul_assoc, hVU, mul_one]
  · rw [← mul_assoc V, ← mul_assoc V, hVU, one_mul, sum_mul]
    simp only [smul_mul_assoc]

variable [Finite σ]

/-- The coefficients of the pairs in the sequence, with dual vectors, and the vanishing of their
forms. -/
private theorem exists_coefficients (hell : ∀ e, (ell e).IsHomogeneous 1)
    (hQ : ∀ m, (Q m).IsHomogeneous 2)
    (hreg : ∀ e f, Fin.append ell Q e * f ∈ Ideal.span (Fin.append ell Q '' {j | j < e}) →
      f ∈ Ideal.span (Fin.append ell Q '' {j | j < e}))
    {L : MvPolynomial σ K} {f g : ι → MvPolynomial σ K} (hL : L.IsHomogeneous 1)
    (hdeg : ∀ i, (f i).IsHomogeneous 1 ∧ (g i).IsHomogeneous 1 ∨
      (f i).IsHomogeneous 2 ∧ g i = 0 ∨ f i = 0 ∧ (g i).IsHomogeneous 2)
    (hsum : L * L + ∑ i, f i * g i = 0)
    (hP : Ideal.span (insert L (Set.range f ∪ Set.range g)) =
      Ideal.span (Set.range (Fin.append ell Q))) :
    ∃ (t : Fin (k + l) → K) (a b a' b' : Fin (k + l) → ι → K)
      (u v : Fin k → ι → MvPolynomial σ K),
      L = ∑ e, Fin.append ell Q e * MvPolynomial.C (t e) ∧
      (∀ i, f i = ∑ e, Fin.append ell Q e *
        (MvPolynomial.C (a e i) + Fin.append (fun e => u e i) 0 e)) ∧
      (∀ i, g i = ∑ e, Fin.append ell Q e *
        (MvPolynomial.C (b e i) + Fin.append (fun e => v e i) 0 e)) ∧
      (∀ e, t e * t e + ∑ i, a e i * b e i = 0) ∧
      (∀ e e', e ≠ e' → ∑ i, (a e i * b e' i + b e i * a e' i) = 0) ∧
      (∀ e e', ∑ i, (a e i * b' e' i + b e i * a' e' i) = if e = e' then 1 else 0) ∧
      (∀ e e', ∑ i, (MvPolynomial.C (a e i) * v e' i + MvPolynomial.C (b e i) * u e' i) = 0) ∧
      (∀ e e', ∑ i, (MvPolynomial.C (a' (Fin.castAdd l e) i) * v e' i +
        MvPolynomial.C (b' (Fin.castAdd l e) i) * u e' i) = 0) ∧
      (∀ e e', ∑ i, (u e i * v e' i + v e i * u e' i) = 0) ∧
      ∀ e, ∑ i, u e i * v e i = 0 := by
  classical
  have := Fintype.ofFinite σ
  set app := Fin.append ell Q with happ
  have hcc : ∀ e, constantCoeff (app e) = 0 := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) <;> rw [constantCoeff_eq]
    · simpa [happ] using (hell i).coeff_eq_zero (d := 0) (by simp)
    · simpa [happ] using (hQ i).coeff_eq_zero (d := 0) (by simp)
  have hmem : ∀ x ∈ insert L (Set.range f ∪ Set.range g), x ∈ Ideal.span (Set.range app) :=
    fun x hx => hP ▸ Ideal.subset_span hx
  choose a b u v hu hv hf hg hkind using fun i => exists_pair_expansion hell hQ
    (hmem (f i) (Or.inr (Or.inl ⟨i, rfl⟩))) (hmem (g i) (Or.inr (Or.inr ⟨i, rfl⟩))) (hdeg i)
  obtain ⟨t₀, ht₀⟩ := exists_eq_sum_of_mem_span hell hQ hL (hmem L (Set.mem_insert _ _))
  let t : Fin (k + l) → K := Fin.append t₀ 0
  let Lin : ι → Prop := fun i =>
    u i = 0 ∧ v i = 0 ∧ ∀ m, a i (Fin.natAdd k m) = 0 ∧ b i (Fin.natAdd k m) = 0
  -- the quadratic identity on the linear parts
  have hH : ∀ lam : Fin k → K, (∑ e, t₀ e * lam e) * (∑ e, t₀ e * lam e) +
      ∑ i, (∑ e, a i (e.castAdd l) * lam e) * (∑ e, b i (e.castAdd l) * lam e) = 0 := by
    intro lam
    obtain ⟨x, hx⟩ := exists_point hell hQ hreg lam
    have h0 := congrArg (eval x) hsum
    rw [map_add, map_mul, map_sum, map_zero] at h0
    rw [← h0]
    refine congrArg₂ _ ?_ (sum_congr rfl fun i _ => ?_)
    · rw [ht₀]; simp [hx]
    · rcases hkind i with ⟨h1, h2, h3⟩ | ⟨h1, ⟨h2, -, -⟩ | ⟨h2, -, -⟩⟩
      · rw [map_mul, hf i, hg i]
        simp [Fin.sum_univ_add, h1, h2, h3, hx, mul_comm]
      · simp [h1, h2]
      · simp [h1, h2]
  have hzero : ∀ i e e', (u i = 0 ∧ v i = 0 ∧ ∀ m, a i (Fin.natAdd k m) = 0 ∧
      b i (Fin.natAdd k m) = 0) ∨ (∀ e, a i (Fin.castAdd l e) = 0 ∧ b i (Fin.castAdd l e) = 0) →
      a i (Fin.castAdd l e) * b i (Fin.natAdd k e') +
        b i (Fin.castAdd l e) * a i (Fin.natAdd k e') = 0 := by
    rintro i e e' (⟨-, -, h⟩ | h) <;> simp [h]
  have hq : ∀ e, t e * t e + ∑ i, a i e * b i e = 0 := by
    refine Fin.addCases (fun e => ?_) (fun m => ?_)
    · simpa [t, Pi.single_apply] using hH (Pi.single e 1)
    · refine (add_eq_right.2 (by simp [t])).trans (sum_eq_zero fun i _ => ?_)
      rcases hkind i with ⟨-, -, h⟩ | ⟨-, ⟨-, h, -⟩ | ⟨-, h, -⟩⟩ <;> simp [h]
  have hB : ∀ e e', e ≠ e' → ∑ i, (a i e * b i e' + b i e * a i e') = 0 := by
    refine Fin.addCases (fun e => Fin.addCases (fun e' hne => ?_) fun m _ => ?_)
      (fun m => Fin.addCases (fun e' _ => ?_) fun m' _ => ?_)
    · have h1 := hH (Pi.single e 1 + Pi.single e' 1)
      have h2 := hH (Pi.single e 1)
      have h3 := hH (Pi.single e' 1)
      simp only [Pi.add_apply, mul_add, sum_add_distrib, Pi.single_apply, mul_ite, mul_one,
        mul_zero, sum_ite_eq', mem_univ, if_true, add_mul] at h1 h2 h3
      have hswap : ∑ i, a i (e'.castAdd l) * b i (e.castAdd l) =
          ∑ i, b i (e.castAdd l) * a i (e'.castAdd l) := sum_congr rfl fun i _ => mul_comm _ _
      simp only [sum_add_distrib] at h1 ⊢
      linear_combination h1 - h2 - h3 - CharTwo.add_self_eq_zero (t₀ e * t₀ e') - hswap
    · exact sum_eq_zero fun i _ => hzero i e m ((hkind i).imp id And.left)
    · refine sum_eq_zero fun i _ => ?_
      linear_combination hzero i e' m ((hkind i).imp id And.left)
    · refine sum_eq_zero fun i _ => ?_
      rcases hkind i with ⟨-, -, h⟩ | ⟨-, ⟨-, h, -⟩ | ⟨-, h, -⟩⟩ <;> simp [h]
  -- dual coefficient vectors, on the pairs of the same kind
  obtain ⟨N, hN⟩ := exists_dual_family (fun e => Sum.elim (fun i => a i e) fun i => b i e)
    fun lam hlam => by
      have ha : ∀ i, ∑ e, lam e * a i e = 0 := fun i => hlam (Sum.inl i)
      have hb : ∀ i, ∑ e, lam e * b i e = 0 := fun i => hlam (Sum.inr i)
      refine eq_zero_of_orthogonal hcc hreg (G := insert L (Set.range f ∪ Set.range g))
        (fun e => hP ▸ Ideal.subset_span ⟨e, rfl⟩) lam ?_
      rintro x (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      · refine ⟨fun e => MvPolynomial.C (t e), by simp [ht₀, t, Fin.sum_univ_add, mul_comm],
          ?_⟩
        have h1 := hH fun e => lam (e.castAdd l)
        have hs : ∑ i, (∑ e, a i (Fin.castAdd l e) * lam (Fin.castAdd l e)) *
            (∑ e, b i (Fin.castAdd l e) * lam (Fin.castAdd l e)) = 0 := by
          refine sum_eq_zero fun i _ => ?_
          rcases hkind i with ⟨-, -, h⟩ | ⟨h, -⟩
          · have := ha i
            rw [Fin.sum_univ_add] at this
            simp [h, mul_comm (lam _)] at this
            simp [this]
          · simp [h]
        rw [hs, add_zero, mul_self_eq_zero] at h1
        simpa [t, Fin.sum_univ_add, mul_comm] using h1
      · refine ⟨_, hf i, ?_⟩
        have h0 : ∀ e, constantCoeff (Fin.append (u i) (0 : Fin l → MvPolynomial σ K) e) = 0 :=
          Fin.addCases (by simp [hu i]) (by simp)
        simpa [h0] using ha i
      · refine ⟨_, hg i, ?_⟩
        have h0 : ∀ e, constantCoeff (Fin.append (v i) (0 : Fin l → MvPolynomial σ K) e) = 0 :=
          Fin.addCases (by simp [hv i]) (by simp)
        simpa [h0] using hb i
  let mask : Fin (k + l) → ι → Prop :=
    Fin.append (fun _ i => Lin i) (fun _ i => ¬ Lin i)
  let a' : Fin (k + l) → ι → K := fun e i => if mask e i then N e (Sum.inr i) else 0
  let b' : Fin (k + l) → ι → K := fun e i => if mask e i then N e (Sum.inl i) else 0
  have hw : ∀ e e', ∑ i, (a i e * b' e' i + b i e * a' e' i) = if e = e' then 1 else 0 := by
    intro e e'
    have hne : ∀ x m, Fin.castAdd l x ≠ Fin.natAdd k m := fun x m h => by
      have := congrArg Fin.val h
      simp at this
      omega
    refine Eq.trans ?_ (hN e e')
    rw [Fintype.sum_sum_type, ← sum_add_distrib]
    by_cases hsame : (∀ i, ¬ mask e' i → a i e = 0 ∧ b i e = 0)
    · refine sum_congr rfl fun i _ => ?_
      simp only [a', b', Sum.elim_inl, Sum.elim_inr]
      by_cases hi : mask e' i
      · simp [hi]
      · simp [hi, hsame i hi]
    · -- different blocks
      have hboth : (∀ i, mask e' i → a i e = 0 ∧ b i e = 0) ∧ e ≠ e' := by
        revert hsame
        refine Fin.addCases (fun x => ?_) (fun x => ?_) e <;>
          refine Fin.addCases (fun y => ?_) (fun y => ?_) e' <;> intro hsame
        · refine absurd (fun i hi => ?_) hsame
          rcases hkind i with h | ⟨h, -⟩
          · exact absurd h (show ¬ Lin i by simpa [mask] using hi)
          · exact h x
        · refine ⟨fun i hi => ?_, hne x y⟩
          rcases hkind i with h | ⟨h, -⟩
          · exact absurd h (show ¬ Lin i by simpa [mask] using hi)
          · exact h x
        · refine ⟨fun i hi => ?_, (hne y x).symm⟩
          exact (show Lin i by simpa [mask] using hi).2.2 x
        · refine absurd (fun i hi => ?_) hsame
          exact (show Lin i by simpa [mask] using hi).2.2 x
      have h0 := hN e e'
      rw [Fintype.sum_sum_type, ← sum_add_distrib, if_neg hboth.2] at h0
      rw [h0]
      refine (sum_eq_zero fun i _ => ?_)
      simp only [a', b']
      by_cases hi : mask e' i
      · simp [hboth.1 i hi]
      · simp [hi]
  refine ⟨t, fun e i => a i e, fun e i => b i e, a', b', fun e i => u i e, fun e i => v i e,
    by simp [ht₀, t, happ, Fin.sum_univ_add, mul_comm], hf, hg, hq, hB, hw, fun e e' => ?_,
    fun e e' => ?_, fun e e' => ?_, fun e => ?_⟩ <;> refine sum_eq_zero fun i _ => ?_
  · rcases hkind i with ⟨h1, h2, -⟩ | ⟨-, ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩⟩ <;> simp [h1, h2]
  · by_cases hi : Lin i
    · simp [hi.1, hi.2.1]
    · simp [a', b', mask, hi]
  all_goals
    rcases hkind i with ⟨h1, -⟩ | ⟨-, ⟨-, -, h1⟩ | ⟨-, -, h1⟩⟩ <;> simp [h1]

/-- **The homology of a scalar extended by pairs** is free over the quotient by the ideal of the
scalar and the pairs. -/
theorem exists_hasFreeHomology_pairs (hell : ∀ e, (ell e).IsHomogeneous 1)
    (hQ : ∀ m, (Q m).IsHomogeneous 2)
    (hreg : ∀ e f, Fin.append ell Q e * f ∈ Ideal.span (Fin.append ell Q '' {j | j < e}) →
      f ∈ Ideal.span (Fin.append ell Q '' {j | j < e}))
    {L : MvPolynomial σ K} {f g : ι → MvPolynomial σ K} (hL : L.IsHomogeneous 1)
    (hdeg : ∀ i, (f i).IsHomogeneous 1 ∧ (g i).IsHomogeneous 1 ∨
      (f i).IsHomogeneous 2 ∧ g i = 0 ∨ f i = 0 ∧ (g i).IsHomogeneous 2)
    (hsum : L * L + ∑ i, f i * g i = 0)
    (hP : Ideal.span (insert L (Set.range f ∪ Set.range g)) =
      Ideal.span (Set.range (Fin.append ell Q))) :
    ∃ (m : ℕ) (gen : Fin m → B → MvPolynomial σ K), m * 2 ^ (k + l) = Fintype.card B ∧
      HasFreeHomology (Matrix.mulVecLin (S.total (MvPolynomial σ K) L f g))
        (Ideal.span (Set.range (Fin.append ell Q))) gen := by
  classical
  obtain ⟨t, a, b, a', b', u, v, ht, hf, hg, hq, hB, hw, hau, hwu, huu, hu2⟩ :=
    exists_coefficients hell hQ hreg hL hdeg hsum hP
  exact exists_hasFreeHomology_of_coefficients S hreg ht hf hg hq hB hw hau hwu huu hu2

end FarFloer.KhovanovRank
