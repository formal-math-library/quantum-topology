import Canon.Analysis.VonNeumannAlgebra.Subfactor.PimsnerPopa
import Mathlib.Analysis.InnerProductSpace.Adjoint


universe u

namespace VonNeumannAlgebra.JonesTower.FurtherChecks

open scoped InnerProductSpace

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem mapsTo_closure_span {S : Set H} {T : H →L[ℂ] H}
    (h : ∀ v ∈ S, T v ∈ (Submodule.span ℂ S).topologicalClosure) :
    ∀ v ∈ (Submodule.span ℂ S).topologicalClosure,
      T v ∈ (Submodule.span ℂ S).topologicalClosure := by
  have hle : (Submodule.span ℂ S).topologicalClosure ≤
      (Submodule.span ℂ S).topologicalClosure.comap (T : H →ₗ[ℂ] H) :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 h)
      ((Submodule.isClosed_topologicalClosure _).preimage T.continuous)
  exact fun v hv => hle hv

omit [CompleteSpace H] in
theorem apply_eq_zero_of_mem_closure_span {S : Set H} {T : H →L[ℂ] H}
    (h : ∀ v ∈ S, T v = 0) :
    ∀ v ∈ (Submodule.span ℂ S).topologicalClosure, T v = 0 := by
  have hle : (Submodule.span ℂ S).topologicalClosure ≤ LinearMap.ker (T : H →ₗ[ℂ] H) :=
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.2 fun v hv => LinearMap.mem_ker.2 (h v hv)) T.isClosed_ker
  exact fun v hv => LinearMap.mem_ker.1 (hle hv)

theorem commute_starProjection (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    {T : H →L[ℂ] H} (h1 : ∀ v ∈ K, T v ∈ K) (h2 : ∀ v ∈ K, star T v ∈ K) :
    T * K.starProjection = K.starProjection * T := by
  ext v
  have hw : T (v - K.starProjection v) ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro k hk
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
    exact Submodule.inner_right_of_mem_orthogonal (h2 k hk)
      (Submodule.sub_starProjection_mem_orthogonal v)
  have hsplit : T v = T (K.starProjection v) + T (v - K.starProjection v) := by
    rw [← map_add]
    congr 1
    abel
  simp only [mul_apply_eq_comp]
  rw [hsplit, map_add,
    Submodule.starProjection_eq_self_iff.2 (h1 _ (K.starProjection_apply_mem v)),
    (Submodule.starProjection_apply_eq_zero_iff K).2 hw, add_zero]

omit [CompleteSpace H] in
theorem starProjection_congr {K K' : Submodule ℂ H} [K.HasOrthogonalProjection]
    [K'.HasOrthogonalProjection] (h : K = K') : K.starProjection = K'.starProjection := by
  subst h
  rfl

theorem eq_zero_or_eq_one_of_mem_center {A : VonNeumannAlgebra H} (hA : A.IsFactor)
    {p : H →L[ℂ] H} (hp : IsIdempotentElem p) (h1 : p ∈ A) (h2 : p ∈ A.commutant) :
    p = 0 ∨ p = 1 := by
  have hmem : p ∈ (A : Set (H →L[ℂ] H)) ∩ (A.commutant : Set (H →L[ℂ] H)) := ⟨h1, h2⟩
  rw [hA.inter_commutant] at hmem
  obtain ⟨c, rfl⟩ := hmem
  rcases subsingleton_or_nontrivial H with hH | hH
  · exact Or.inl (ContinuousLinearMap.ext fun v => Subsingleton.elim _ _)
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv' : (c * c) • v = c • v := by
    have := congrArg (fun q : H →L[ℂ] H => q v) hp.eq
    simpa [Algebra.algebraMap_eq_smul_one, mul_smul] using this
  have hc : c * (c - 1) = 0 := by
    have h0 : (c * c - c) • v = 0 := by rw [sub_smul, hv', sub_self]
    rw [mul_sub, mul_one]
    exact (smul_eq_zero.1 h0).resolve_right hv
  rcases mul_eq_zero.1 hc with h | h
  · left
    rw [h, map_zero]
  · right
    rw [sub_eq_zero.1 h, map_one]

variable {N M : VonNeumannAlgebra H}

theorem closure_alg_zero (T : JonesTower N M) :
    (Submodule.span ℂ ((fun z : H →L[ℂ] H => z T.traceVec) ''
      (T.alg 0 : Set (H →L[ℂ] H)))).topologicalClosure =
    (Submodule.span ℂ ((fun z : H →L[ℂ] H => z T.traceVec) ''
      (N : Set (H →L[ℂ] H)))).topologicalClosure := by
  rw [T.alg_zero]

theorem eq_zero_of_mul_jonesProj_eq_zero (T : JonesTower N M) {n : H →L[ℂ] H}
    (hn : n ∈ T.alg 0) (h : n * T.jonesProj 0 = 0) : n = 0 := by
  obtain ⟨S, hS⟩ : ∃ S : Set H,
      S = {w | ∃ m ∈ T.alg 0, m * T.jonesProj 0 = 0 ∧ ∃ v, w = m v} := ⟨_, rfl⟩
  have hSK : ∀ w ∈ S, w ∈ (Submodule.span ℂ S).topologicalClosure := fun w hw =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span hw)
  have hinv : ∀ a ∈ T.alg 0, ∀ w ∈ (Submodule.span ℂ S).topologicalClosure,
      a w ∈ (Submodule.span ℂ S).topologicalClosure := by
    intro a ha
    refine mapsTo_closure_span fun w hw => hSK _ ?_
    rw [hS] at hw ⊢
    obtain ⟨m, hm, hm0, v, rfl⟩ := hw
    exact ⟨a * m, mul_mem ha hm, by rw [mul_assoc, hm0, mul_zero], v, rfl⟩
  have hinv' : ∀ c ∈ (T.alg 0).commutant, ∀ w ∈ (Submodule.span ℂ S).topologicalClosure,
      c w ∈ (Submodule.span ℂ S).topologicalClosure := by
    intro c hc
    refine mapsTo_closure_span fun w hw => hSK _ ?_
    rw [hS] at hw ⊢
    obtain ⟨m, hm, hm0, v, rfl⟩ := hw
    refine ⟨m, hm, hm0, c v, ?_⟩
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp,
      VonNeumannAlgebra.mem_commutant_iff.1 hc m hm]
  have hP1 : (Submodule.span ℂ S).topologicalClosure.starProjection ∈ (T.alg 0).commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro g hg
    exact commute_starProjection _ (hinv g hg) (hinv _ (star_mem hg))
  have hP2 : (Submodule.span ℂ S).topologicalClosure.starProjection ∈ T.alg 0 := by
    rw [← (T.alg 0).commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
    intro g hg
    exact commute_starProjection _ (hinv' g hg) (hinv' _ (star_mem hg))
  rcases eq_zero_or_eq_one_of_mem_center (T.isTypeIIOne_alg 0).1.snd.1
      (Submodule.isIdempotentElem_starProjection _) hP2 hP1 with hP | hP
  · ext v
    have hmem : n v ∈ (Submodule.span ℂ S).topologicalClosure :=
      hSK _ (by rw [hS]; exact ⟨n, hn, h, v, rfl⟩)
    rw [← Submodule.starProjection_eq_self_iff.2 hmem, hP]
    rfl
  · exfalso
    apply T.jonesProj_ne_zero 0
    ext v
    have hzero := apply_eq_zero_of_mem_closure_span (T := T.jonesProj 0) (S := S) (by
      intro w hw
      rw [hS] at hw
      obtain ⟨m, hm, hm0, v, rfl⟩ := hw
      rw [← mul_apply_eq_comp, ← T.jonesProj_comm 0 m hm, hm0]
      rfl)
    have hv : v ∈ (Submodule.span ℂ S).topologicalClosure := by
      rw [← Submodule.starProjection_eq_self_iff, hP]
      rfl
    exact hzero v hv

theorem eq_zero_of_mem_mul_jonesProj_eq_zero (T : JonesTower N M) {z : H →L[ℂ] H}
    (hz : z ∈ T.alg 1) (h : z * T.jonesProj 0 = 0) : z = 0 := by
  obtain ⟨y, hy, hyv, hye⟩ :=
    T.jonesProj_mul_jonesProj 0 (star z * z) (mul_mem (star_mem hz) hz)
  have hy0 : y * T.jonesProj 0 = 0 := by
    rw [← hye, mul_assoc, mul_assoc, h, mul_zero, mul_zero]
  have hy' : y = 0 := eq_zero_of_mul_jonesProj_eq_zero T hy hy0
  rw [hy', zero_apply] at hyv
  have hΩ : (Submodule.span ℂ ((fun z : H →L[ℂ] H => z T.traceVec) ''
      (T.alg 0 : Set (H →L[ℂ] H)))).topologicalClosure.starProjection T.traceVec =
      T.traceVec := by
    rw [Submodule.starProjection_eq_self_iff]
    exact Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨1, one_mem _, by simp⟩)
  have h1 : ⟪T.traceVec, (star z * z) T.traceVec⟫_ℂ = 0 := by
    calc ⟪T.traceVec, (star z * z) T.traceVec⟫_ℂ
        = ⟪(Submodule.span ℂ ((fun z : H →L[ℂ] H => z T.traceVec) ''
            (T.alg 0 : Set (H →L[ℂ] H)))).topologicalClosure.starProjection T.traceVec,
            (star z * z) T.traceVec⟫_ℂ := by rw [hΩ]
      _ = 0 := by rw [Submodule.inner_starProjection_left_eq_right, ← hyv, inner_zero_right]
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_zero] at h1
  exact (T.isTraceVector 1).eq_zero_of_apply_eq_zero z hz h1

theorem eq_zero_of_mul_mul_jonesProj_eq_zero (T : JonesTower N M) {s : H →L[ℂ] H}
    (h : ∀ x ∈ T.alg 1, s * x * T.jonesProj 0 = 0) : s = 0 := by
  obtain ⟨S, hS⟩ : ∃ S : Set H,
      S = {w | ∃ x ∈ T.alg 1, ∃ v, w = (x * T.jonesProj 0) v} := ⟨_, rfl⟩
  have hSK : ∀ w ∈ S, w ∈ (Submodule.span ℂ S).topologicalClosure := fun w hw =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span hw)
  have h01 : T.alg 0 ≤ T.alg 1 := by
    rw [T.alg_zero, T.alg_one]
    exact T.le
  have hC : ∀ g ∈ insert (T.jonesProj 0) (T.alg 1 : Set (H →L[ℂ] H)),
      ∀ w ∈ (Submodule.span ℂ S).topologicalClosure,
        g w ∈ (Submodule.span ℂ S).topologicalClosure := by
    intro g hg
    refine mapsTo_closure_span fun w hw => hSK _ ?_
    rw [hS] at hw ⊢
    obtain ⟨x, hx, v, rfl⟩ := hw
    rcases hg with rfl | hg
    · obtain ⟨y, hy, -, hye⟩ := T.jonesProj_mul_jonesProj 0 x hx
      refine ⟨y, h01 hy, v, ?_⟩
      rw [← mul_apply_eq_comp, ← mul_assoc, hye]
    · exact ⟨g * x, mul_mem hg hx, v, by rw [mul_assoc]; rfl⟩
  have hCstar : ∀ g ∈ insert (T.jonesProj 0) (T.alg 1 : Set (H →L[ℂ] H)),
      star g ∈ insert (T.jonesProj 0) (T.alg 1 : Set (H →L[ℂ] H)) := by
    intro g hg
    rcases hg with rfl | hg
    · left
      exact (T.isStarProjection_jonesProj 0).isSelfAdjoint.star_eq
    · right
      exact star_mem (show g ∈ T.alg 1 from hg)
  have hPC : (Submodule.span ℂ S).topologicalClosure.starProjection ∈
      Set.centralizer (insert (T.jonesProj 0) (T.alg 1 : Set (H →L[ℂ] H))) := by
    rw [Set.mem_centralizer_iff]
    intro g hg
    exact commute_starProjection _ (hC g hg) (hC _ (hCstar g hg))
  have hcomm : ∀ g ∈ Set.centralizer (insert (T.jonesProj 0) (T.alg 1 : Set (H →L[ℂ] H))),
      ∀ w ∈ (Submodule.span ℂ S).topologicalClosure,
        g w ∈ (Submodule.span ℂ S).topologicalClosure := by
    intro g hg
    rw [Set.mem_centralizer_iff] at hg
    refine mapsTo_closure_span fun w hw => hSK _ ?_
    rw [hS] at hw ⊢
    obtain ⟨x, hx, v, rfl⟩ := hw
    refine ⟨x, hx, g v, ?_⟩
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← mul_assoc,
      ← hg x (Set.mem_insert_of_mem _ hx), mul_assoc, ← hg _ (Set.mem_insert _ _),
      ← mul_assoc]
  have hcentstar : ∀ g ∈ Set.centralizer (insert (T.jonesProj 0) (T.alg 1 : Set (H →L[ℂ] H))),
      star g ∈ Set.centralizer (insert (T.jonesProj 0) (T.alg 1 : Set (H →L[ℂ] H))) := by
    intro g hg
    rw [Set.mem_centralizer_iff] at hg ⊢
    intro m hm
    have := congrArg star (hg (star m) (hCstar m hm))
    simpa [star_mul] using this.symm
  have h2 : (T.alg 2 : Set (H →L[ℂ] H)) =
      Set.centralizer (Set.centralizer (insert (T.jonesProj 0) (T.alg 1 : Set (H →L[ℂ] H)))) :=
    T.coe_alg_add_two 0
  have hP2 : (Submodule.span ℂ S).topologicalClosure.starProjection ∈ T.alg 2 := by
    rw [← SetLike.mem_coe, h2, Set.mem_centralizer_iff]
    intro g hg
    exact commute_starProjection _ (hcomm g hg) (hcomm _ (hcentstar g hg))
  have hP2' : (Submodule.span ℂ S).topologicalClosure.starProjection ∈ (T.alg 2).commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro g hg
    rw [← SetLike.mem_coe, h2, Set.mem_centralizer_iff] at hg
    exact (hg _ hPC).symm
  rcases eq_zero_or_eq_one_of_mem_center (T.isTypeIIOne_alg 2).1.snd.1
      (Submodule.isIdempotentElem_starProjection _) hP2 hP2' with hP | hP
  · exfalso
    apply T.jonesProj_ne_zero 0
    ext v
    have hmem : T.jonesProj 0 v ∈ (Submodule.span ℂ S).topologicalClosure :=
      hSK _ (by rw [hS]; exact ⟨1, one_mem _, v, by simp⟩)
    rw [← Submodule.starProjection_eq_self_iff.2 hmem, hP]
    rfl
  · ext v
    have hzero := apply_eq_zero_of_mem_closure_span (T := s) (S := S) (by
      intro w hw
      rw [hS] at hw
      obtain ⟨x, hx, v, rfl⟩ := hw
      rw [← mul_apply_eq_comp, ← mul_assoc, h x hx]
      rfl)
    have hv : v ∈ (Submodule.span ℂ S).topologicalClosure := by
      rw [← Submodule.starProjection_eq_self_iff, hP]
      rfl
    exact hzero v hv

end VonNeumannAlgebra.JonesTower.FurtherChecks
