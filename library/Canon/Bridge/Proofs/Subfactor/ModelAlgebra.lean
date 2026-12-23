import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.Assembly
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.RowPacking

/-!
# Popa's classification from factoriality of the model algebra alone

The classification in the other part of the library assumes extreme traces on both rows of relative
commutants. Its proof uses only the row `N′ ∩ M_k`, whose union generates the model algebra
`M^st`; here the steps that carried both hypotheses are stated with that one.

## Main results

* `Canon.Subfactor.areConjugate_of_isIsomorphic_of_extreme`
-/

noncomputable section

open scoped ENNReal ComplexOrder

universe u v

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra PopaClassification PopaClassification.IsTunnel

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]

/-- In the tunnel of an amenable subfactor, `S i` times a minimal projection of a Følner set is
spanned by `S (i + 1)` and the relative commutant. -/
theorem PopaClassification.IsTunnel.exists_cover_of_amenable {S : ℕ → Subfactor M} {e : ℕ → M}
    {lam : ℝ} (h : IsTunnel S e lam) (hf : (S 1).HasFiniteIndex) (T : (S 1).JonesTower)
    (hnorm : T.principalGraph.graphNorm ^ 2 = (S 1).index) :
    ∀ i, Even i → 2 ≤ i → ∀ δ > (0 : ℝ), ∃ (n m : ℕ) (p : Fin m → M) (K : Finset (Fin m)),
      i + 1 ≤ n ∧ K.Nonempty ∧
      (∀ k, p k ∈ relComm S (i + 1) n ∧ IsStarProjection (p k) ∧ p k ≠ 0 ∧
        ∀ a ∈ relComm S (i + 1) n, ∃ c : ℂ, p k * a * p k = c • p k) ∧
      (∀ k k', k ≠ k' → ∀ a ∈ relComm S (i + 1) n, p k * a * p k' = 0) ∧
      (∑ k ∈ Kᶜ, (tr (p k)).re ^ 2 ≤ δ * ∑ k ∈ K, (tr (p k)).re ^ 2) ∧
      ∀ k ∈ K, ∀ y ∈ S i, ∃ (r : ℕ) (l : Fin r → Fin m) (z a : Fin r → M),
        (∀ s, z s ∈ S (i + 1) ∧ z s * p (l s) = z s ∧ a s ∈ relComm S i n ∧
          p (l s) * a s = a s ∧ a s * p k = a s) ∧ y * p k = ∑ s, z s * a s := by
  intro i hi _ δ hδ
  have hext : (S 1).IsExtremal := IsAmenable.isExtremal ⟨hf, T, hnorm⟩
  obtain ⟨_, D, P, K, hm2, hle, hK, hPmin, hPorth, hPsum, hPK⟩ :=
    T.exists_folnerLevel hnorm hδ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hle
  have hm : Even m := (Nat.even_add.1 hm2).2 even_two
  obtain ⟨Φ, hΦinj, hΦmem, hΦiff, hΦe, hΦtr⟩ := h.exists_rowHom hf hext T hi hm
  have := T.finiteDimensional_evenRow
  have hrow := T.isRowData_evenRow
  set ι := T.commutantIncl (Nat.zero_le (m + 2)) with hι
  set p : Fin D → M := fun k => Φ (ι (P k)) with hp
  have hpmem : ∀ k, p k ∈ relComm S (i + 1) (i + m + 3) := fun k => (hΦiff _).2 ⟨P k, rfl⟩
  have hpproj : ∀ k, IsStarProjection (p k) := fun k => ((hPmin k).1.map ι).map Φ
  have htr : ∀ k, tr (p k) = tr (P k : T.obj (m + 2)) := fun k =>
    (hΦtr _).trans (hrow.trace_map (m + 2) (P k))
  refine ⟨i + m + 3, D, p, K, by omega, hK, fun k => ⟨hpmem k, hpproj k, fun h0 => ?_, ?_⟩,
    fun k k' hkk a ha => ?_, by simpa only [htr] using hPsum, fun k hk y hy => ?_⟩
  · exact (hPmin k).2.1 (hrow.map_injective (m + 2)
      (hΦinj (h0.trans (by rw [map_zero, map_zero]))))
  · intro a ha
    obtain ⟨X, rfl⟩ := (hΦiff a).1 ha
    obtain ⟨c, hc⟩ := (hPmin k).exists_mul_mul_eq_smul (hrow.trace_pos _) X
    exact ⟨c, by simp only [hp, ← map_mul, hc, map_smul]⟩
  · obtain ⟨X, rfl⟩ := (hΦiff a).1 ha
    simp only [hp, ← map_mul, hPorth k k' hkk X, map_zero]
  · obtain ⟨hPI, hPq⟩ := hPK k hk
    let V : Submodule ℂ M := Submodule.span ℂ {x | ∃ (l : Fin D) (z a : M),
      (z ∈ S (i + 1) ∧ z * p l = z ∧ a ∈ relComm S i (i + m + 3) ∧
        p l * a = a ∧ a * p k = a) ∧ x = z * a}
    -- `S (i + 1)` times the row, cut by `p k`, lies in the span
    have hbase : ∀ z ∈ S (i + 1), ∀ C, z * Φ (C * ι (P k)) ∈ V := by
      intro z hz C
      obtain ⟨r, q, hq, -, hsum⟩ := exists_isMinimalProjection_sum_eq (p := (1 : T.evenRow (m + 2)))
        (.one _)
      have h1 : z * Φ (C * ι (P k)) = ∑ t, z * Φ (ι (q t) * C * ι (P k)) := by
        simp only [mul_assoc (ι (q _))]
        rw [← Finset.mul_sum, ← map_sum, ← Finset.sum_mul, ← map_sum, hsum, map_one, one_mul]
      rw [h1]
      refine Submodule.sum_mem _ fun t _ => ?_
      by_cases h0 : ι (q t) * C * ι (P k) = 0
      · rw [h0, map_zero, mul_zero]
        exact V.zero_mem
      · obtain ⟨l, u, hu, hu'⟩ := hPq (q t) (hq t) ⟨C, h0⟩
        obtain ⟨w, -, hv, hvl, -⟩ :=
          exists_supported_partialIsometry (hPmin l).1 (hq t).1 hu hu'
        have hlv : P l * star w = star w := by
          simpa [(hPmin l).1.isSelfAdjoint.star_eq] using congrArg star hvl
        refine Submodule.subset_span
          ⟨l, z * Φ (ι w), Φ (ι (star w) * C * ι (P k)), ⟨?_, ?_, hΦmem _, ?_, ?_⟩, ?_⟩
        · exact mul_mem hz (mem_relComm_iff.1 ((hΦiff _).2 ⟨_, rfl⟩)).1
        · simp only [hp, mul_assoc, ← map_mul, hvl]
        · simp only [hp, ← mul_assoc, ← map_mul, hlv]
        · simp only [hp, mul_assoc, ← map_mul, (hPmin k).1.isIdempotentElem.eq]
        · rw [mul_assoc z, ← map_mul Φ, ← mul_assoc (ι w), ← mul_assoc (ι w),
            ← map_mul ι, hv]
    have hspan : ∀ X ∈ basicIdeal (A := T.evenRow) (fun j => T.commutantProj (Nat.zero_le j))
        (m + 3), y * (Φ X * p k) ∈ V := fun X hX => by
      induction hX using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨⟨a, b⟩, rfl⟩ := hx
        obtain ⟨z, hz, hze⟩ := h.exists_mul_proj_eq i
          (mul_mem hy (mem_relComm_iff.1 (hΦmem a)).1)
        have := hbase z hz (T.commutantProj (Nat.zero_le (m + 1)) * b)
        rw [map_mul, map_mul, hΦe] at this
        simp only [map_mul, hΦe, ← mul_assoc] at this ⊢
        rwa [hze]
      | zero => simp
      | add _ _ _ _ hx hy => rw [map_add, add_mul, mul_add]; exact V.add_mem hx hy
      | smul c _ _ hx =>
        rw [map_smul, smul_mul_assoc, mul_smul_comm]
        exact V.smul_mem c hx
    have hy' : y * p k ∈ V := by
      have := hspan _ hPI
      rwa [show Φ (T.commutantIncl _ (P k)) = p k from rfl,
        (hpproj k).isIdempotentElem.eq] at this
    obtain ⟨r, c, x, hx⟩ := Submodule.mem_span_set'.1 hy'
    choose l z a hza heq using fun s => (x s).2
    refine ⟨r, l, fun s => c s • z s, a, fun s => ?_, ?_⟩
    · obtain ⟨hz, hzp, ha, hpa, hap⟩ := hza s
      exact ⟨(S (i + 1)).toStarSubalgebra.smul_mem hz _, by rw [smul_mul_assoc, hzp], ha, hpa,
        hap⟩
    · rw [← hx]
      exact Finset.sum_congr rfl fun s _ => by rw [heq s, smul_mul_assoc]

/-- Projections of an odd row of a tunnel of total trace at most one can be packed in a later odd
row, when the trace is extreme on the row `N′ ∩ M_k`. -/
theorem PopaClassification.IsTunnel.exists_packing_of_extreme {S : ℕ → Subfactor M} {e : ℕ → M}
    {lam : ℝ} (h : IsTunnel S e lam) (hf : (S 1).HasFiniteIndex) (T : (S 1).JonesTower)
    (hnorm : T.principalGraph.graphNorm ^ 2 = (S 1).index)
    (hext : IsExtremeTracialState (A := T.evenRow) (fun k => T.commutantIncl (Nat.zero_le k))
      (fun k => T.commutantTr (Nat.zero_le k))) :
    ∀ i, Even i → 2 ≤ i → ∀ n, i + 1 ≤ n → ∀ (r : ℕ) (P : Fin r → M),
      (∀ k, P k ∈ relComm S (i + 1) n ∧ IsStarProjection (P k)) → ∑ k, (tr (P k)).re ≤ 1 →
      ∀ δ > (0 : ℝ), ∃ N' ≥ n, ∃ w : Fin r → M,
        (∀ k, w k ∈ relComm S (i + 1) N' ∧ IsStarProjection (star (w k) * w k) ∧
          P k * (star (w k) * w k) = star (w k) * w k ∧
          (tr (P k)).re - (tr (star (w k) * w k)).re ≤ δ) ∧
        ∀ k k', k ≠ k' → star (w k) * w k' = 0 := by
  have hN : (S 1).IsExtremal := IsAmenable.isExtremal ⟨hf, T, hnorm⟩
  intro i hi _ n hn r P hP hsum δ hδ
  obtain ⟨f, hfi, -, hfm, hfs, hft, hfc, hfr, -⟩ := h.exists_regionMap hf hN T
  have hmono : ∀ {a b : ℕ}, a ≤ b → ∀ x : M, x ∈ relComm S (i + 1) a →
      x ∈ relComm S 0 b := fun hab x hx => mem_relComm_iff.2
    ⟨h.top x, fun z hz => (mem_relComm_iff.1 hx).2 z (h.subset hab hz)⟩
  have hlift : ∀ b, (hb : n ≤ b) → ∀ k,
      f b ⟨P k, hmono hb _ (hP k).1⟩ = f n ⟨P k, hmono le_rfl _ (hP k).1⟩ := fun b hb k => by
    induction b, hb using Nat.le_induction with
    | base => rfl
    | succ b hb ih => rw [hfc b ⟨P k, hmono hb _ (hP k).1⟩ _ rfl, ih]
  let Q : Fin r → T.Union := fun k => f n ⟨P k, hmono le_rfl _ (hP k).1⟩
  obtain ⟨L, hL, W, hW, horth⟩ := T.exists_packing_commutantRegion hN hext hδ
    (hi.add even_two) (show i + 2 ≤ n + 1 by omega) Q
    (fun k => ⟨(hfr n (i + 1) n hn le_rfl).subset
        ⟨⟨P k, hmono le_rfl _ (hP k).1⟩, (hP k).1, rfl⟩,
      ⟨show Q k * Q k = Q k by
          rw [← hfm]
          exact congrArg (f n) (Subtype.ext (hP k).2.isIdempotentElem.eq),
        show star (Q k) = Q k by
          rw [← hfs]
          exact congrArg (f n) (Subtype.ext (hP k).2.isSelfAdjoint.star_eq)⟩⟩)
    (by simpa only [Q, hft] using hsum)
  obtain ⟨b, rfl⟩ : ∃ b, L = b + 1 := ⟨L - 1, by omega⟩
  have hnb : n ≤ b := by omega
  choose w hwS hwW using fun k => (hfr b (i + 1) b (by omega) le_rfl).symm.subset
    (show star (W k) ∈ (T.commutantRegion (i + 1 + 1) (b + 1) : Set T.Union) from
      star_mem (hW k).1)
  have hww : ∀ k, f b (star (w k) * w k) = star (W k) * W k := fun k => by
    rw [hfm, hfs, hwW, star_star]
  have hsq : ∀ k, IsStarProjection (star (w k) * w k) := fun k =>
    ⟨hfi _ (by rw [hfm, hww]; exact (hW k).2.1.isIdempotentElem.eq),
      IsSelfAdjoint.star_mul_self _⟩
  refine ⟨b, hnb, fun k => w k, fun k => ⟨hwS k, ?_, ?_, ?_⟩, fun k k' hkk => ?_⟩
  · exact (hsq k).map (relComm S 0 b).subtype
  · refine congrArg Subtype.val (hfi b (a₁ := ⟨P k, hmono hnb _ (hP k).1⟩ *
      (star (w k) * w k)) (a₂ := star (w k) * w k) ?_)
    rw [hfm, hww, hlift _ hnb k]
    have h2 := congrArg star (hW k).2.2.1
    rw [star_mul, (hW k).2.1.isSelfAdjoint.star_eq] at h2
    rwa [show star (Q k) = Q k by
      rw [← hfs]; exact congrArg (f n) (Subtype.ext (hP k).2.isSelfAdjoint.star_eq)] at h2
  · have h2 := (hW k).2.2.2
    rw [← hww, hft] at h2
    simpa only [Q, hft, MulMemClass.coe_mul, StarMemClass.coe_star] using h2
  · refine congrArg Subtype.val (hfi b (a₁ := star (w k) * w k') (a₂ := 0) ?_)
    rw [hfm, hfs, hwW, hwW, star_star, horth k' k hkk.symm, map_zero]

/-- An amenable subfactor of hyperfinite factors of index other than `1` whose trace is extreme on
the row `N′ ∩ M_k` has an amenable tunnel. -/
theorem exists_isAmenableTunnel_of_extreme (N : Subfactor M) (hM : IsHyperfinite M)
    (hN : IsHyperfinite N) (hf : N.HasFiniteIndex) (T : N.JonesTower)
    (hnorm : T.principalGraph.graphNorm ^ 2 = N.index)
    (hext : IsExtremeTracialState (A := T.evenRow) (fun k => T.commutantIncl (Nat.zero_le k))
      (fun k => T.commutantTr (Nat.zero_le k))) (h1 : N.index ≠ 1) :
    ∃ (S : ℕ → Subfactor M) (e : ℕ → M) (lam : ℝ), IsAmenableTunnel S e lam ∧ S 1 = N := by
  obtain ⟨S, e, lam, h, hS, -⟩ := exists_isTunnel N hf h1
  subst hS
  exact ⟨S, e, lam,
    { toIsTunnel := h
      approx := h.exists_matrix_approx hM hN
      frame := h.exists_frame hf (IsAmenable.isExtremal ⟨hf, T, hnorm⟩)
      cover := h.exists_cover_of_amenable hf T hnorm
      packing := h.exists_packing_of_extreme hf T hnorm hext
      small := h.exists_small }, rfl⟩

/-- Amenable subfactors of hyperfinite factors with extreme traces on the rows `N′ ∩ M_k` and
isomorphic standard invariants are conjugate. -/
theorem areConjugate_of_isIsomorphic_of_extreme {Q : Type v} [CStarAlgebra Q]
    [FiniteVonNeumannAlgebra Q]
    [IIOneFactor Q] {N : Subfactor M} {P : Subfactor Q} (hM : IsHyperfinite M)
    (hN : IsHyperfinite N) (hQ : IsHyperfinite Q) (hP : IsHyperfinite P) (T : N.JonesTower)
    (T' : P.JonesTower) (hTn : T.principalGraph.graphNorm ^ 2 = N.index)
    (hTn' : T'.principalGraph.graphNorm ^ 2 = P.index)
    (hTe : IsExtremeTracialState (A := T.evenRow) (fun k => T.commutantIncl (Nat.zero_le k))
      (fun k => T.commutantTr (Nat.zero_le k)))
    (hTe' : IsExtremeTracialState (A := T'.evenRow) (fun k => T'.commutantIncl (Nat.zero_le k))
      (fun k => T'.commutantTr (Nat.zero_le k)))
    {L L' : StandardLambdaLattice} (hL : N.IsStandardInvariant L) (hL' : P.IsStandardInvariant L')
    (hiso : L.IsIsomorphic L') : N.AreConjugate P := by
  have hNf := T.hasFiniteIndex
  have hPf := T'.hasFiniteIndex
  have hNx : N.IsExtremal := IsAmenable.isExtremal ⟨hNf, T, hTn⟩
  have hPx : P.IsExtremal := IsAmenable.isExtremal ⟨hPf, T', hTn'⟩
  obtain ⟨U, hT⟩ := hL
  obtain ⟨U', hT'⟩ := hL'
  have hind : N.index = P.index := by rw [hT.1, hT'.1, hiso.lam_eq]
  by_cases h1 : N.index = 1
  · obtain ⟨θ, -⟩ := exists_starAlgEquiv_of_isHyperfinite hM hQ
    have hN : ∀ x, x ∈ N := (index_eq_one_iff N).1 h1
    have hP : ∀ x, x ∈ P := (index_eq_one_iff P).1 (hind ▸ h1)
    exact ⟨θ, Set.ext fun y => ⟨fun _ => hP y, fun _ => ⟨θ.symm y, hN _, θ.apply_symm_apply y⟩⟩⟩
  obtain ⟨S, e, lam, h, rfl⟩ := exists_isAmenableTunnel_of_extreme N hM hN hNf T hTn hTe h1
  obtain ⟨S', e', lam', h', rfl⟩ := exists_isAmenableTunnel_of_extreme P hQ hP hPf T' hTn' hTe'
    (hind ▸ h1)
  obtain ⟨f, hf, -, hmul, hstar, htr, hc, hreg, -⟩ :=
    h.toIsTunnel.exists_regionMap hNf hNx U
  obtain ⟨f', hf', -, hmul', hstar', htr', hc', hreg', -⟩ :=
    h'.toIsTunnel.exists_regionMap hPf hPx U'
  obtain ⟨ψ, hψtr, hψc, hψs⟩ := JonesTower.exists_regionEquiv hT hT' hiso
  obtain ⟨g, hgtr, hgc, hgs⟩ := exists_relCommEquiv f f' hf hf' hmul hmul' hstar hstar' htr htr'
    hc hc' (fun n a ha => hreg n a n ha le_rfl) (fun n a ha => hreg' n a n ha le_rfl)
    (fun n x hx => by
      rw [SetLike.mem_coe, mem_relComm_iff] at hx ⊢
      exact ⟨hx.1, fun y hy => hx.2 y (h'.antitone n hy)⟩) ψ hψtr hψc hψs
  exact areConjugate_of_relCommEquiv h h' hM hQ g hgtr hgc hgs

end Canon.Subfactor

end
