import Canon.Bridge.Proofs.Subfactor.FiniteDepth.DoubleTunnel
import Canon.Bridge.Proofs.Subfactor.FiniteDepth.TunnelRow
import Canon.Other.Proofs.Lemmas.Subfactor.HyperfiniteGroup
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.Generating
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.TunnelExistence
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.TunnelProperties

/-!
# A subfactor of finite depth of a hyperfinite factor is hyperfinite

No theorem of Connes is used. The even levels `S (2 j)` of a tunnel are corners of `M`, hence
hyperfinite, and when the rows are stationary, as they are for `1/4 < λ`, they form an amenable
tunnel: the traces of the rows are extreme. Popa's construction then moves the relative commutants
by unitaries of `S 2 ⊆ S 1` to an increasing dense sequence in `M`, and the expectation carries it
to one in `S 1`.

## Main results

* `Canon.Subfactor.PopaClassification.IsTunnel.isAmenableTunnel_double`
* `Canon.Subfactor.PopaClassification.IsTunnel.isHyperfinite_one`
* `Canon.Subfactor.isHyperfinite_of_index_lt_four`
-/

noncomputable section

open scoped ComplexOrder ENNReal

universe u

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra PopaClassification

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {S : ℕ → Subfactor M} {e : ℕ → M} {lam : ℝ}

namespace PopaClassification.IsTunnel

variable (h : IsTunnel S e lam)

include h

/-- Approximation by finite dimensional algebras passes from `S j` to its corner `S (j + 2)`. -/
theorem exists_approx_add_two (j : ℕ)
    (happ : ∀ (F : Finset (S j)), ∀ ε > (0 : ℝ), ∃ B : StarSubalgebra ℂ (S j),
      FiniteDimensional ℂ B ∧ ∀ x ∈ F, ∃ y ∈ B, ‖toL2 (x - y)‖ < ε)
    (F : Finset (S (j + 2))) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : StarSubalgebra ℂ (S (j + 2)), FiniteDimensional ℂ B ∧
      ∀ x ∈ F, ∃ y ∈ B, ‖toL2 (x - y)‖ < ε := by
  classical
  have he := h.isStarProjection j
  let p : S j := ⟨e j, h.mem j⟩
  have hp : IsStarProjection p :=
    ⟨Subtype.ext he.isIdempotentElem.eq, Subtype.ext he.isSelfAdjoint.star_eq⟩
  let up : S (j + 2) →ₗ[ℂ] S j :=
    { toFun := fun a => ⟨(a : M) * e j, mul_mem (h.subset (by omega) a.2) (h.mem j)⟩
      map_add' := fun a b => Subtype.ext (add_mul (a : M) b (e j))
      map_smul' := fun c a => Subtype.ext (smul_mul_assoc c (a : M) (e j)) }
  have hcomm : ∀ a : S (j + 2), e j * (a : M) = a * e j := fun a => (h.commute j a a.2).symm
  have hmul : ∀ a b, up (a * b) = up a * up b := fun a b => Subtype.ext <| by
    show (a : M) * b * e j = a * e j * (b * e j)
    rw [← mul_assoc, mul_assoc (a : M) (e j), hcomm b, ← mul_assoc,
      mul_assoc ((a : M) * b), he.isIdempotentElem.eq]
  have hnorm : ∀ a, ‖toL2 (up a)‖ = Real.sqrt lam * ‖toL2 a‖ := fun a => by
    have h1 := h.norm_toL2_mul_proj j (h.antitone (j + 1) a.2)
    rw [norm_toL2, norm_toL2] at h1 ⊢
    exact h1
  have hlam := Real.sqrt_pos.2 h.lam_pos
  have hinj : Function.Injective up := (injective_iff_map_eq_zero up).2 fun a ha => by
    have h1 := hnorm a
    rw [ha, map_zero, norm_zero, eq_comm, mul_eq_zero_iff_left hlam.ne', norm_eq_zero] at h1
    exact toL2_injective (h1.trans (map_zero _).symm)
  have hfix : ∀ a, p * up a * p = up a := fun a => Subtype.ext <| by
    show e j * ((a : M) * e j) * e j = a * e j
    rw [← mul_assoc, hcomm, mul_assoc, mul_assoc, he.isIdempotentElem.eq, he.isIdempotentElem.eq]
  obtain ⟨V, hV, hpV, hVmul, hVstar, hnear⟩ := exists_corner_approx happ hp (F.image up)
    (fun x hx => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx; exact hfix a)
    (ε := Real.sqrt lam * ε) (by positivity)
  have hup1 : up 1 = p := Subtype.ext (one_mul _)
  let B : StarSubalgebra ℂ (S (j + 2)) :=
    { carrier := {a | up a ∈ V}
      mul_mem' := fun {a b} ha hb => show up (a * b) ∈ V from hmul a b ▸ hVmul _ ha _ hb
      one_mem' := show up 1 ∈ V from hup1 ▸ hpV
      add_mem' := fun {a b} ha hb =>
        show up (a + b) ∈ V from (map_add up a b).symm ▸ V.add_mem ha hb
      zero_mem' := show up 0 ∈ V from (map_zero up).symm ▸ V.zero_mem
      algebraMap_mem' := fun c => by
        show up (algebraMap ℂ _ c) ∈ V
        rw [Algebra.algebraMap_eq_smul_one, map_smul, hup1]
        exact V.smul_mem c hpV
      star_mem' := fun {a} ha => by
        show up (star a) ∈ V
        rw [show up (star a) = star (up a) from Subtype.ext <| by
          show star (a : M) * e j = star ((a : M) * e j)
          rw [star_mul, he.isSelfAdjoint.star_eq, h.commute j _ (star_mem a.2)]]
        exact hVstar _ ha }
  refine ⟨B, FiniteDimensional.of_injective
    ({ toFun := fun a => ⟨up a.1, a.2⟩
       map_add' := fun a b => Subtype.ext (map_add up a.1 b.1)
       map_smul' := fun c a => Subtype.ext (map_smul up c a.1) } : B →ₗ[ℂ] V)
    fun a b hab => Subtype.ext (hinj (congrArg Subtype.val hab)), fun x hx => ?_⟩
  obtain ⟨b, hb, hlt⟩ := hnear _ (Finset.mem_image_of_mem up hx)
  obtain ⟨c, hc, hc'⟩ := h.exists_proj_mul_mul_eq j b.2
  have hy : up ⟨c, hc⟩ = p * b * p := Subtype.ext hc'.symm
  refine ⟨⟨c, hc⟩, show up ⟨c, hc⟩ ∈ V from hy ▸ hVmul _ (hVmul _ hpV _ hb) _ hpV,
    lt_of_mul_lt_mul_left ?_ hlam.le⟩
  rw [← hnorm, map_sub, hy, show up x - p * b * p = p * (up x - b) * p by
    rw [mul_sub, sub_mul, hfix]]
  exact (norm_toL2_mul_mul_le hp.norm_le hp.norm_le _).trans_lt hlt

/-- The even levels are approximable when `M` is hyperfinite. -/
theorem exists_approx_even (hM : IsHyperfinite M) :
    ∀ (j : ℕ) (F : Finset (S (2 * j))), ∀ ε > (0 : ℝ), ∃ B : StarSubalgebra ℂ (S (2 * j)),
      FiniteDimensional ℂ B ∧ ∀ x ∈ F, ∃ y ∈ B, ‖toL2 (x - y)‖ < ε
  | 0, F, ε, hε => by
    classical
    obtain ⟨B, hB, happ⟩ := FiniteVonNeumannAlgebra.exists_finiteDimensional_approx hM
      (F.image (fun x : S (2 * 0) => (x : M))) hε
    let inc : S (2 * 0) →⋆ₐ[ℂ] M := (S (2 * 0)).toStarSubalgebra.subtype
    refine ⟨B.comap inc, FiniteDimensional.of_injective
      ({ toFun := fun a => ⟨inc a.1, a.2⟩
         map_add' := fun a b => Subtype.ext (map_add inc a.1 b.1)
         map_smul' := fun c a => Subtype.ext (map_smul inc c a.1) } : B.comap inc →ₗ[ℂ] B)
      fun a b hab => Subtype.ext (Subtype.ext (congrArg (fun z : B => (z : M)) hab)),
      fun x hx => ?_⟩
    obtain ⟨y, hy, hlt⟩ := happ _ (Finset.mem_image_of_mem _ hx)
    exact ⟨⟨y, h.top y⟩, hy, by rw [norm_toL2] at hlt ⊢; exact hlt⟩
  | j + 1, F, ε, hε => h.exists_approx_add_two (2 * j) (exists_approx_even hM j) F hε

/-- With stationary rows, the even levels of the tunnel of a subfactor of a hyperfinite factor form
an amenable tunnel. -/
theorem isAmenableTunnel_double (hM : IsHyperfinite M) (hf : (S 1).HasFiniteIndex)
    (hext : (S 1).IsExtremal)
    (hrow : ∀ i, ∃ k, (1 : relComm S i (i + k)) ∈
      basicIdeal (A := fun L => relComm S i (i + L)) (h.rowProj i) k) :
    IsAmenableTunnel (fun j => S (2 * j)) (fun j => stepTwoProj e lam (2 * j)) (lam ^ 2) where
  toIsTunnel := h.isTunnel_double
  approx j F hF ε hε := by
    classical
    obtain ⟨K, hK⟩ := FiniteVonNeumannAlgebra.exists_matrix_approx_of_forall_approx
      (h.exists_approx_even hM j)
      (F.attach.image fun x : {z // z ∈ F} => (⟨x.1, hF x.1 x.2⟩ : S (2 * j))) hε
    refine ⟨K, fun n hn hn0 => ?_⟩
    obtain ⟨φ, hφ⟩ := hK n hn hn0
    refine ⟨(S (2 * j)).toStarSubalgebra.subtype.comp φ, fun X => (φ X).2, fun x hx => ?_⟩
    obtain ⟨X, hX⟩ := hφ _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨x, hx⟩))
    exact ⟨X, by rw [norm_toL2] at hX; exact hX⟩
  frame i n hin := h.exists_frame hf hext (2 * i) (2 * n) (by omega)
  cover i _ _ δ hδ := by
    classical
    obtain ⟨n₁, -, hn₁⟩ := h.exists_span_relComm hf hext (hrow (2 * i))
    obtain ⟨n₂, -, hn₂⟩ := h.exists_span_relComm hf hext (hrow (2 * i + 1))
    set n := n₁ + n₂ + (i + 1) with hn
    set R := relComm S (2 * i + 2) (2 * n) with hR
    have : FiniteDimensional ℂ R := h.finiteDimensional _ _ (by omega)
    let φ : R →ₗ[ℂ] ℂ := tr.comp R.subtype.toAlgHom.toLinearMap
    have hφ : ∀ x : R, x ≠ 0 → 0 < φ (star x * x) := fun x hx =>
      tr_star_mul_self_pos (x : M) fun h0 => hx (Subtype.ext h0)
    obtain ⟨T, hT, hT'⟩ := exists_minimalProjection_representatives hφ
    let p : Fin T.card → R := fun k => (T.equivFin.symm k : R)
    have hpmin : ∀ k, IsMinimalProjection (p k) := fun k => hT _ (T.equivFin.symm k).2
    have hle : ∀ x ∈ R, x ∈ relComm S (2 * i) (2 * n) := fun x hx =>
      relComm_le_relComm h.antitone (by omega) le_rfl hx
    refine ⟨n, T.card, fun k => (p k : M), Finset.univ, by omega, ?_, fun k => ⟨(p k).2,
      (hpmin k).1.map R.subtype, fun h0 => (hpmin k).2.1 (Subtype.ext h0), fun a ha => ?_⟩,
      fun k k' hkk a ha => ?_, ?_, fun k _ y hy => ?_⟩
    · obtain ⟨q, hq, -⟩ := exists_isMinimalProjection_le (p := (1 : R)) (.one _) fun h0 => by
        simpa [tr_one] using congrArg (fun x : R => tr (x : M)) h0
      obtain ⟨s, ⟨hs, -⟩, -⟩ := hT' q hq
      exact ⟨T.equivFin ⟨s, hs⟩, Finset.mem_univ _⟩
    · obtain ⟨c, hc⟩ := (hpmin k).exists_mul_mul_eq_smul hφ ⟨a, ha⟩
      exact ⟨c, congrArg Subtype.val hc⟩
    · by_contra hne
      obtain ⟨v, hv, hv'⟩ := (hpmin k').exists_partialIsometry_of_ne_zero hφ (hpmin k)
        (x := (⟨a, ha⟩ : R)) fun h0 => hne (congrArg Subtype.val h0)
      obtain ⟨s, -, huniq⟩ := hT' (p k') (hpmin k')
      have h1 : p k = s := huniq _ ⟨(T.equivFin.symm k).2, v, hv, hv'⟩
      have h2 : p k' = s := huniq _ ⟨(T.equivFin.symm k').2, p k',
        by rw [(hpmin k').1.isSelfAdjoint.star_eq, (hpmin k').1.isIdempotentElem.eq],
        by rw [(hpmin k').1.isSelfAdjoint.star_eq, (hpmin k').1.isIdempotentElem.eq]⟩
      exact hkk (T.equivFin.symm.injective (Subtype.ext (h1.trans h2.symm)))
    · rw [Finset.compl_univ, Finset.sum_empty]
      exact mul_nonneg hδ.le (Finset.sum_nonneg fun k _ => sq_nonneg _)
    · let V : Submodule ℂ M := Submodule.span ℂ {x | ∃ (l : Fin T.card) (z a : M),
        (z ∈ S (2 * i + 2) ∧ z * p l = z ∧ a ∈ relComm S (2 * i) (2 * n) ∧
          (p l : M) * a = a ∧ a * p k = a) ∧ x = z * a}
      have hbase : ∀ z ∈ S (2 * i + 2), ∀ a ∈ relComm S (2 * i) (2 * n),
          z * a * p k ∈ V := by
        intro z hz a ha
        obtain ⟨r, q, hq, -, hsum⟩ :=
          exists_isMinimalProjection_sum_eq (p := (1 : R)) (.one _)
        have h1 : z * a * p k = ∑ t, z * (q t : M) * a * p k := by
          have h2 : ∑ t, (q t : M) = 1 := by
            simpa using congrArg (fun x : R => (x : M)) hsum
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, h2, mul_one]
        rw [h1]
        refine Submodule.sum_mem _ fun t _ => ?_
        obtain ⟨s, ⟨hs, v, hv, hv'⟩, -⟩ := hT' (q t) (hq t)
        obtain ⟨w, hw, -, -, hsw⟩ :=
          exists_supported_partialIsometry (hq t).1 (hT s hs).1 hv hv'
        set l := T.equivFin ⟨s, hs⟩ with hl
        have hpl : p l = s := by simp [p, hl]
        have hwM : (p l : M) * w = w := by rw [hpl]; exact congrArg Subtype.val hsw
        have hwq : star (w : M) * w = q t := congrArg Subtype.val hw
        refine Submodule.subset_span ⟨l, z * star (w : M), (w : M) * a * p k,
          ⟨mul_mem hz (star_mem (mem_relComm_iff.1 w.2).1), ?_,
            mul_mem (mul_mem (hle _ w.2) ha) (hle _ (p k).2), ?_, ?_⟩, ?_⟩
        · have h3 := congrArg star hwM
          have h4 : star (p l : M) = p l := congrArg Subtype.val (hpmin l).1.isSelfAdjoint.star_eq
          rw [star_mul, h4] at h3
          rw [mul_assoc, h3]
        · rw [← mul_assoc, ← mul_assoc, hwM]
        · have h4 : (p k : M) * p k = p k := congrArg Subtype.val (hpmin k).1.isIdempotentElem.eq
          rw [mul_assoc, h4]
        · rw [← hwq]
          noncomm_ring
      have hspan : y * p k ∈ V := by
        have h1 := hn₁ (2 * n) (by omega) y hy
        clear hy
        induction h1 using Submodule.span_induction with
        | mem _ hx =>
          obtain ⟨z, hz, a, ha, rfl⟩ := hx
          have h2 := hn₂ (2 * n) (by omega) z hz
          clear hz
          induction h2 using Submodule.span_induction with
          | mem _ hx =>
            obtain ⟨z', hz', b, hb, rfl⟩ := hx
            rw [mul_assoc z']
            exact hbase z' hz' _ (mul_mem
              (relComm_le_relComm h.antitone (Nat.le_succ _) le_rfl hb) ha)
          | zero => simp
          | add _ _ _ _ hx hy => rw [add_mul, add_mul]; exact add_mem hx hy
          | smul c _ _ hx => rw [smul_mul_assoc, smul_mul_assoc]; exact V.smul_mem c hx
        | zero => simp
        | add _ _ _ _ hx hy => rw [add_mul]; exact add_mem hx hy
        | smul c _ _ hx => rw [smul_mul_assoc]; exact V.smul_mem c hx
      obtain ⟨r, c, x, hx⟩ := Submodule.mem_span_set'.1 hspan
      choose l z a hza heq using fun s => (x s).2
      refine ⟨r, l, fun s => c s • z s, a, fun s => ?_, ?_⟩
      · obtain ⟨hz, hzp, ha, hpa, hap⟩ := hza s
        exact ⟨(S (2 * i + 2)).toStarSubalgebra.smul_mem hz _, by rw [smul_mul_assoc, hzp], ha,
          hpa, hap⟩
      · rw [← hx]
        exact Finset.sum_congr rfl fun s _ => by rw [heq s, smul_mul_assoc]
  packing i _ _ n hn r P hP hsum δ hδ := by
    obtain ⟨N', hN', w, hw, hort⟩ := h.exists_packing_relComm hf hext (hrow (2 * (i + 1)))
      (n := 2 * n) (by omega) P hP hsum hδ
    exact ⟨N', by omega, w, fun k => ⟨relComm_le_relComm h.antitone le_rfl
      (by omega : N' ≤ 2 * N') (hw k).1, (hw k).2⟩, hort⟩
  small i δ hδ := by
    obtain ⟨n, hn, r, q, hq, hort, hone⟩ := h.exists_small (2 * i) δ hδ
    exact ⟨n, by omega, r, q, fun k => ⟨relComm_le_relComm h.antitone le_rfl
      (by omega : n ≤ 2 * n) (hq k).1, (hq k).2⟩, hort, hone⟩

/-- The first subfactor of an extremal tunnel with stationary rows in a hyperfinite factor is
hyperfinite. -/
theorem isHyperfinite_one (hM : IsHyperfinite M) (hf : (S 1).HasFiniteIndex)
    (hext : (S 1).IsExtremal)
    (hrow : ∀ i, ∃ k, (1 : relComm S i (i + k)) ∈
      basicIdeal (A := fun L => relComm S i (i + L)) (h.rowProj i) k) :
    IsHyperfinite (S 1) := by
  obtain ⟨n, U, hn, hU, hstab, hdense⟩ :=
    (h.isAmenableTunnel_double hM hf hext hrow).exists_generating hM
  have hU1 : ∀ k, U k ∈ S 1 := fun k => h.antitone 1 (hU k).1
  have hmono : ∀ k, relComm S 0 (2 * n k) ≤ relComm S 0 (2 * n (k + 1)) := fun k =>
    relComm_le_relComm h.antitone le_rfl (by have := hn (show k < k + 1 by omega); omega)
  let f : ℕ → (S 1 →⋆ₐ[ℂ] M) := fun k =>
    (Unitary.conjStarAlgAut ℂ M ⟨U k, (hU k).2⟩ : M →⋆ₐ[ℂ] M).comp (S 1).toStarSubalgebra.subtype
  have hf' : ∀ k (y : S 1), f k y = U k * (y : M) * star (U k) := fun k y => rfl
  let A : ℕ → StarSubalgebra ℂ (S 1) := fun k => (relComm S 0 (2 * n k)).comap (f k)
  refine isHyperfinite_of_dense (A := A) (monotone_nat_of_le_succ fun k y hy => ?_)
    (fun k => ?_) fun x ε hε => ?_
  · show f (k + 1) y ∈ relComm S 0 (2 * n (k + 1))
    have hmem : f k y ∈ relComm S 0 (2 * n k) := hy
    have h1 := hstab k (f k y) hmem
    rw [hf'] at hmem h1
    have hu := Unitary.star_mul_self_of_mem (hU k).2
    have hu' := Unitary.mul_star_self_of_mem (hU (k + 1)).2
    rw [show star (U k) * (U k * (y : M) * star (U k)) * U k =
      (star (U k) * U k) * y * (star (U k) * U k) by noncomm_ring, hu, one_mul, mul_one] at h1
    rw [hf', ← h1, show U (k + 1) * (star (U (k + 1)) * (U k * (y : M) * star (U k)) * U (k + 1)) *
        star (U (k + 1)) = (U (k + 1) * star (U (k + 1))) * (U k * (y : M) * star (U k)) *
        (U (k + 1) * star (U (k + 1))) by noncomm_ring, hu', one_mul, mul_one]
    exact hmono k hmem
  · have := h.finiteDimensional 0 (2 * n k) (Nat.zero_le _)
    refine FiniteDimensional.of_injective
      ({ toFun := fun a => ⟨f k a.1, a.2⟩
         map_add' := fun a b => Subtype.ext (map_add (f k) a.1 b.1)
         map_smul' := fun c a => Subtype.ext (map_smul (f k) c a.1) } :
        A k →ₗ[ℂ] relComm S 0 (2 * n k)) fun a b hab => ?_
    exact Subtype.ext (Subtype.ext (EquivLike.injective
      (Unitary.conjStarAlgAut ℂ M ⟨U k, (hU k).2⟩) (congrArg Subtype.val hab)))
  · -- the expectation on `S 1` stays in the relative commutant and is nearer
    obtain ⟨k₀, a₀, ha₀, hlt₀⟩ := hdense x ε hε
    -- move to a level with `S (2 n k) ⊆ S 1`
    obtain ⟨k, a, hk, ha, hlt⟩ : ∃ k a, 1 ≤ n k ∧ a ∈ relComm S 0 (2 * n k) ∧
        twoNorm ((x : M) - star (U k) * a * U k) < ε :=
      ⟨k₀ + 1, a₀, (Nat.zero_le (n k₀)).trans_lt (hn (Nat.lt_succ_self k₀)), hmono k₀ ha₀,
        by rw [hstab k₀ a₀ ha₀]; exact hlt₀⟩
    obtain ⟨hU1k, hUu⟩ : U k ∈ S 1 ∧ U k ∈ unitary M := ⟨hU1 k, (hU k).2⟩
    set b := ((S 1).condExp a : M) with hb
    have hbm : b ∈ relComm S 0 (2 * n k) := by
      refine mem_relComm_iff.2 ⟨h.top _, fun s hs => ?_⟩
      have hs1 : s ∈ S 1 := h.subset (by omega) hs
      have h1 := congrArg Subtype.val ((S 1).condExp_mul_left ⟨s, hs1⟩ a)
      rw [(mem_relComm_iff.1 ha).2 s hs, (S 1).condExp_mul_right a ⟨s, hs1⟩] at h1
      exact h1.symm
    refine ⟨k, ⟨star (U k) * b * U k,
      mul_mem (mul_mem (star_mem hU1k) ((S 1).condExp a).2) hU1k⟩, ?_, ?_⟩
    · show f k _ ∈ relComm S 0 (2 * n k)
      rw [hf', show U k * (star (U k) * b * U k) * star (U k) =
        (U k * star (U k)) * b * (U k * star (U k)) by noncomm_ring,
        Unitary.mul_star_self_of_mem hUu, one_mul, mul_one]
      exact hbm
    · have hproj : (x : M) - star (U k) * b * U k =
          ((S 1).condExp ((x : M) - star (U k) * a * U k) : M) := by
        have h1 := (S 1).condExp_mul_right (star (U k) * a) ⟨U k, hU1k⟩
        have h2 := (S 1).condExp_mul_left ⟨star (U k), star_mem hU1k⟩ a
        rw [map_sub, h1, h2, (S 1).condExp_coe x]
        rfl
      show twoNorm ((x : M) - star (U k) * b * U k) < ε
      rw [← norm_toL2] at hlt ⊢
      rw [hproj, toL2_condExp]
      exact (Submodule.norm_starProjection_apply_le _ _).trans_lt hlt

end PopaClassification.IsTunnel

/-- An extremal subfactor of index below `4` of a hyperfinite factor is hyperfinite. -/
theorem isHyperfinite_of_index_lt_four (N : Subfactor M) (hM : IsHyperfinite M)
    (hext : N.IsExtremal) (hlt : N.index < 4) : IsHyperfinite N := by
  have hf : N.HasFiniteIndex := ne_top_of_lt hlt
  by_cases h1 : N.index = 1
  · obtain ⟨A, hA, hAfd, hd⟩ := hM.exists_dense
    have htop := (index_eq_one_iff N).1 h1
    refine isHyperfinite_of_dense (A := fun k => (A k).comap N.toStarSubalgebra.subtype)
      (fun a b hab x hx => hA hab hx) (fun k => ?_) fun x ε hε => ?_
    · have := hAfd k
      exact FiniteDimensional.of_injective
        ({ toFun := fun a => ⟨(a.1 : M), a.2⟩
           map_add' := fun a b => rfl
           map_smul' := fun c a => rfl } :
          (A k).comap N.toStarSubalgebra.subtype →ₗ[ℂ] A k)
        fun a b hab => Subtype.ext (Subtype.ext (congrArg (fun z : A k => (z : M)) hab))
    · obtain ⟨k, a, ha, hlt'⟩ := hd x ε hε
      exact ⟨k, ⟨a, htop a⟩, ha, hlt'⟩
  obtain ⟨S, e, lam, h, rfl, hind⟩ := exists_isTunnel N hf h1
  refine h.isHyperfinite_one hM hf hext fun i =>
    (h.isRowData_relComm hf hext i).exists_one_mem_basicIdeal ?_
  rw [hind, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
    ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hlt
  rw [one_div, inv_lt_comm₀ (by norm_num) h.lam_pos]
  exact hlt

end Canon.Subfactor

end
