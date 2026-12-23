import Canon.Lemmas.BMW.MarkovModel.Semisimple
import Canon.Subfactor.BratteliDiagram
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The Bratteli diagram of the levels of a model with a walk graph

The units of the simple summands of the level of `n` strands are the sums of the idempotents of
the walks of length `n` with one end point, and a summand occurs once in each summand of a
neighbour one level up: the Bratteli diagram is the walk graph, cut down to the vertices reached.

## Main results

* `BMW.MarkovModel.isBratteliDiagram_level`: the diagram.
-/

namespace BMW

namespace MarkovModel

variable {r q : ℂˣ} {B : Type*} [Ring B] [Algebra ℂ B]
  {M : MarkovModel r q B} {Γ : WalkGraph r q} {n : ℕ}

/-- The sum of the idempotents of the walks of length `n` to a vertex. -/
noncomputable def System.summand (S : M.System Γ n) (a : Γ.V) : B :=
  open Classical in
  ∑ t ∈ (Γ.walks n).filter (fun t => t.1 = a), S.P t.2

/-- A summand belongs to its level. -/
theorem System.summand_mem (S : M.System Γ n) (a : Γ.V) : S.summand a ∈ M.level n :=
  Subalgebra.sum_mem _ fun t _ => S.mem t.2 le_rfl

/-- A summand fixes the idempotents of its walks and kills the others. -/
theorem System.summand_mul_P (S : M.System Γ n) {a b : Γ.V} (t : Γ.Walk n b) [Decidable (a = b)] :
    S.summand a * S.P t = if a = b then S.P t else 0 := by
  classical
  rw [System.summand, Finset.sum_mul]
  rcases eq_or_ne a b with rfl | hab
  · rw [if_pos rfl, Finset.sum_eq_single (⟨a, t⟩ : Σ a, Γ.Walk n a)]
    · exact S.mul_self t le_rfl
    · exact fun s _ hne => S.orth s.2 t le_rfl hne
    · exact fun h => (h (Finset.mem_filter.mpr ⟨Γ.mem_walks t, rfl⟩)).elim
  · rw [if_neg hab]
    refine Finset.sum_eq_zero fun s hs => S.orth s.2 t le_rfl fun e => hab ?_
    rw [← (Finset.mem_filter.mp hs).2]
    exact congrArg Sigma.fst e

/-- An element commuting with a summand is cut by it to the corners of its walks. -/
theorem System.commute_summand (S : M.System Γ n) (a : Γ.V) {c : B} (hc : c ∈ M.level n) :
    Commute (S.summand a) c := by
  classical
  have h1 : S.summand a * c = ∑ t ∈ (Γ.walks n).filter (fun t => t.1 = a),
      ∑ s ∈ (Γ.walks n).filter (fun t => t.1 = a), S.P t.2 * c * S.P s.2 := by
    rw [System.summand, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht => ?_
    have e : S.P t.2 * c = ∑ s ∈ Γ.walks n, S.P t.2 * c * S.P s.2 := by
      rw [← Finset.mul_sum, S.sum_P n le_rfl, mul_one]
    rw [Finset.sum_filter]
    refine e.trans (Finset.sum_congr rfl fun s _ => ?_)
    split_ifs with hs
    · rfl
    · exact S.corner_ne t.2 s.2 le_rfl (fun e' => hs (e' ▸ (Finset.mem_filter.mp ht).2)) c hc
  have h2 : c * S.summand a = ∑ t ∈ (Γ.walks n).filter (fun t => t.1 = a),
      ∑ s ∈ (Γ.walks n).filter (fun t => t.1 = a), S.P t.2 * c * S.P s.2 := by
    rw [System.summand, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs => ?_
    have e : c * S.P s.2 = ∑ t ∈ Γ.walks n, S.P t.2 * c * S.P s.2 := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, S.sum_P n le_rfl, one_mul]
    rw [Finset.sum_filter]
    refine e.trans (Finset.sum_congr rfl fun t _ => ?_)
    split_ifs with ht
    · rfl
    · exact S.corner_ne t.2 s.2 le_rfl
        (fun e' => ht (e'.trans (Finset.mem_filter.mp hs).2)) c hc
  exact h1.trans h2.symm

/-- A summand of a reached vertex is the unit of a simple summand. -/
theorem System.isPrimitiveCentralIdempotent_summand (S : M.System Γ n) (hx : loop r q ≠ 0)
    {a : Γ.V} (ha : Γ.Reach n a) :
    Subfactor.IsPrimitiveCentralIdempotent (M.level n) (S.summand a) := by
  classical
  obtain ⟨t₀⟩ := Γ.exists_walk hx ha
  refine ⟨S.summand_mem a, fun h => S.P_ne_zero hx t₀ le_rfl ?_, ?_, fun c hc => (S.commute_summand a hc).eq,
    fun p hp hpp hpc => ?_⟩
  · have e := S.summand_mul_P (a := a) t₀
    rwa [if_pos rfl, h, zero_mul, eq_comm] at e
  · conv_lhs => arg 2; rw [System.summand]
    rw [Finset.mul_sum, System.summand]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [← System.summand, S.summand_mul_P, if_pos (Finset.mem_filter.mp ht).2.symm]
  obtain ⟨l, hl⟩ := S.exists_eq_smul_P t₀ le_rfl _ hp
  have hp₀ : p * S.P t₀ = l • S.P t₀ := by
    rw [← hl, ← hpc _ (S.mem t₀ le_rfl), mul_assoc, S.mul_self t₀ le_rfl]
  have hall : ∀ t : Γ.Walk n a, p * S.P t = l • S.P t := by
    intro t
    obtain ⟨U, hU, U', -, hUU, -, -, hUt, -, -⟩ := S.corner_eq t t₀ le_rfl
    calc p * S.P t = p * (U * S.P t₀ * U') := by rw [hUt, hUU]
      _ = p * U * S.P t₀ * U' := by simp only [mul_assoc]
      _ = U * (p * S.P t₀) * U' := by rw [hpc U hU]; simp only [mul_assoc]
      _ = l • S.P t := by rw [hp₀, mul_smul_comm, smul_mul_assoc, hUt, hUU]
  have hsum : p * S.summand a = l • S.summand a := by
    rw [System.summand, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨b, t⟩ := t
    obtain rfl : b = a := (Finset.mem_filter.mp ht).2
    exact hall t
  have hll : (l * l) • S.P t₀ = l • S.P t₀ := by
    rw [← smul_smul, ← hp₀, ← mul_smul_comm, ← hp₀, ← mul_assoc, hpp]
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero, or_iff_left (S.P_ne_zero hx t₀ le_rfl), sub_eq_zero] at hll
  rcases eq_or_ne l 0 with hl0 | hl0
  · exact Or.inl (by rw [hsum, hl0, zero_smul])
  · refine Or.inr ?_
    rw [hsum, mul_right_cancel₀ hl0 (hll.trans (one_mul l).symm), one_smul]

/-- Every primitive central idempotent is a summand. -/
theorem System.exists_eq_summand (S : M.System Γ n) (hx : loop r q ≠ 0) {c : B}
    (hc : Subfactor.IsPrimitiveCentralIdempotent (M.level n) c) :
    ∃ a, Γ.Reach n a ∧ S.summand a = c := by
  classical
  obtain ⟨hcm, hc0, hcc, hcent, hmin⟩ := hc
  obtain ⟨t, -, ht⟩ : ∃ t ∈ Γ.walks n, c * S.P t.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hc0 (by rw [← mul_one c, ← S.sum_P n le_rfl, Finset.mul_sum, Finset.sum_eq_zero h])
  obtain ⟨a, t⟩ := t
  refine ⟨a, t.reach, ?_⟩
  obtain ⟨hZm, -, hZZ, hZc, hZmin⟩ := S.isPrimitiveCentralIdempotent_summand hx t.reach
  have hne : c * S.summand a ≠ 0 := fun h => ht <| by
    have e := S.summand_mul_P (a := a) t
    rw [if_pos rfl] at e
    change c * S.P t = 0
    rw [← e, ← mul_assoc, h, zero_mul]
  have h1 := (hZmin c hcm hcc hcent).resolve_left hne
  have h2 := (hmin _ hZm hZZ hZc).resolve_left (by rwa [hZc c hcm])
  rw [hZc c hcm, h1] at h2
  exact h2

/-- A minimal idempotent under a summand factors through the idempotent of a walk. -/
theorem System.exists_factor (S : M.System Γ n) {a : Γ.V}
    (t₀ : Γ.Walk n a) {e : B} (he : Subfactor.IsMinimalIdempotent (M.level n) e)
    (hea : e * S.summand a = e) :
    ∃ u ∈ M.level n, ∃ v ∈ M.level n, u * v = e ∧ v * u = S.P t₀ := by
  classical
  obtain ⟨hem, he0, hee, hmin⟩ := he
  obtain ⟨t, ht, het⟩ : ∃ t ∈ (Γ.walks n).filter (fun t => t.1 = a), e * S.P t.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact he0 (by rw [← hea, System.summand, Finset.mul_sum, Finset.sum_eq_zero h])
  obtain ⟨b, t⟩ := t
  obtain rfl : b = a := (Finset.mem_filter.mp ht).2
  obtain ⟨U, hU, U', -, hUU, -, -, hUt, -, -⟩ := S.corner_eq t t₀ le_rfl
  set u := e * U with hu
  have hum : u ∈ M.level n := mul_mem hem hU
  have hu0 : u ≠ 0 := fun h => het <| by
    show e * S.P t = 0
    rw [← hUU, ← mul_assoc, ← hu, h, zero_mul]
  obtain ⟨c, hc, hcu⟩ : ∃ c ∈ M.level n, M.tr (c * u) ≠ 0 := by
    by_contra h
    push Not at h
    exact hu0 (M.nondegenerate n u hum h)
  have hue : e * u = u := by rw [hu, ← mul_assoc, hee]
  have huP : u * S.P t₀ = u := by rw [hu, mul_assoc, hUt]
  clear_value u
  obtain ⟨k, hk⟩ := hmin (u * (S.P t₀ * c)) (mul_mem hum (mul_mem (S.mem t₀ le_rfl) hc))
  obtain ⟨j, hj⟩ := S.exists_eq_smul_P t₀ le_rfl _ (mul_mem hc (mul_mem hem hum))
  set v := S.P t₀ * c * e with hv
  have huv : u * v = k • e := by
    rw [← hk, hv, ← mul_assoc e, hue, ← mul_assoc]
  have hvu : v * u = j • S.P t₀ := by
    rw [← hj, hv, mul_assoc, hue, ← mul_assoc, mul_assoc _ u, huP]
  have hkj : k = j := by
    have e1 : k • u = j • u := by
      calc k • u = u * v * u := by rw [huv, smul_mul_assoc, hue]
        _ = j • u := by rw [mul_assoc, hvu, mul_smul_comm, huP]
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero, or_iff_left hu0, sub_eq_zero] at e1
    exact e1
  have hj0 : j ≠ 0 := fun h => hcu <| by
    have e2 : M.tr (c * u) = M.tr (v * u) := by
      calc M.tr (c * u) = M.tr (c * (e * u) * S.P t₀) := by rw [mul_assoc, mul_assoc e, huP, hue]
        _ = M.tr (v * u) := by rw [M.tr_mul_comm, hv]; simp only [mul_assoc]
    rw [e2, hvu, h, zero_smul, map_zero]
  refine ⟨u, hum, j⁻¹ • v, Subalgebra.smul_mem _ ?_ _, ?_, ?_⟩
  · exact mul_mem (mul_mem (S.mem t₀ le_rfl) hc) hem
  · rw [mul_smul_comm, huv, hkj, smul_smul, inv_mul_cancel₀ hj0, one_smul]
  · rw [smul_mul_assoc, hvu, smul_smul, inv_mul_cancel₀ hj0, one_smul]

open Classical in
/-- **The Bratteli diagram of the levels**, with the vertices labelled by an injective map. -/
theorem isBratteliDiagram_level (M : MarkovModel r q B) (Γ : WalkGraph r q) (hx : loop r q ≠ 0)
    (hη : eta q ≠ 0) {ι : Type*}
    {f : Γ.V → ι} (hf : Function.Injective f) {V : ℕ → Set ι}
    (hV : ∀ n, V n = f '' {a | Γ.Reach n a}) {mult : ι → ι → ℕ}
    (hmult : ∀ a b, mult (f a) (f b) = if b ∈ Γ.nbr a then 1 else 0) :
    Subfactor.IsBratteliDiagram M.level V mult := by
  obtain ⟨S, hS, -⟩ := M.exists_systems Γ hx hη
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ι → B, ∀ n a, p n (f a) = (S n).summand a :=
    ⟨fun n => Function.extend f (S n).summand 0, fun n => hf.extend_apply _ _⟩
  refine ⟨fun n => M.level_mono n.le_succ,
    fun n => ⟨M.finite n, M.isSemisimpleRing_level Γ hx hη n⟩, p, ?_, ?_, ?_, ?_⟩
  · intro n x hxV
    rw [hV] at hxV
    obtain ⟨a, ha, rfl⟩ := hxV
    simp only [hp]
    exact (S n).isPrimitiveCentralIdempotent_summand hx ha
  · intro n x hxV y hyV hxy
    rw [hV] at hxV hyV
    obtain ⟨a, ha, rfl⟩ := hxV
    obtain ⟨b, -, rfl⟩ := hyV
    simp only [hp] at hxy
    obtain ⟨t⟩ := Γ.exists_walk hx ha
    refine congrArg f (not_imp_comm.mp ?_ ((S n).P_ne_zero hx t le_rfl))
    intro hab
    have e := congrArg (· * (S n).P t) hxy
    simp only [System.summand_mul_P, if_neg (Ne.symm hab)] at e
    simpa using e
  · intro n c hc
    obtain ⟨a, ha, rfl⟩ := (S n).exists_eq_summand hx hc
    exact ⟨f a, hV n ▸ ⟨a, ha, rfl⟩, hp n a⟩
  · intro n x hxV y hyV e he hep
    rw [hV] at hxV hyV
    obtain ⟨a, ha, rfl⟩ := hxV
    obtain ⟨b, -, rfl⟩ := hyV
    rw [hp] at hep
    rw [hp]
    rw [hmult]
    obtain ⟨t₀⟩ := Γ.exists_walk hx ha
    obtain ⟨u, hu, v, hv, huv, hvu⟩ := (S n).exists_factor t₀ he hep
    set Z := (S (n + 1)).summand b with hZdef
    have hZm : Z ∈ M.level (n + 1) := (S (n + 1)).summand_mem b
    have hu' := M.level_mono n.le_succ hu
    have hv' := M.level_mono n.le_succ hv
    have hP : ∀ {k : ℕ} {c : Γ.V} (t : Γ.Walk k c), k ≤ n + 1 →
        (S (n + 1)).P t = (S k).P t := fun t hk => hS _ _ _ t hk
    set Q := (S n).P t₀ * Z with hQdef
    have hQ : Q = if h : b ∈ Γ.nbr a then (S (n + 1)).P (.cons t₀ b h) else 0 := by
      rw [hQdef, ← hP t₀ n.le_succ, ← (S (n + 1)).sum_cons t₀ n.lt_succ_self, Finset.sum_mul]
      have hterm : ∀ c : {c // c ∈ Γ.nbr a}, (S (n + 1)).P (.cons t₀ c.1 c.2) * Z =
          if b = c.1 then (S (n + 1)).P (.cons t₀ c.1 c.2) else 0 := fun c => by
        rw [← ((S (n + 1)).commute_summand b ((S (n + 1)).mem _ le_rfl)).eq,
          System.summand_mul_P]
      simp only [hterm]
      by_cases h : b ∈ Γ.nbr a
      · rw [dif_pos h, Finset.sum_eq_single (⟨b, h⟩ : {c // c ∈ Γ.nbr a})]
        · rw [if_pos rfl]
        · exact fun c _ hne => if_neg fun e => hne (Subtype.ext e.symm)
        · exact fun hne => absurd (Finset.mem_attach _ _) hne
      · rw [dif_neg h]
        exact Finset.sum_eq_zero fun c _ => if_neg fun (e' : b = c.1) => h (e' ▸ c.2)
    have hZv : Z * v = v * Z := ((S (n + 1)).commute_summand b hv').eq
    have hZu : Z * u = u * Z := ((S (n + 1)).commute_summand b hu').eq
    have hspan : ∀ c ∈ M.level (n + 1),
        e * Z * c * (Z * e) = u * (Q * (v * c * u) * Q) * v := by
      intro c _
      have hPu : (S n).P t₀ * (v * u) = v * u := by rw [hvu, (S n).mul_self t₀ le_rfl]
      calc e * Z * c * (Z * e) = e * e * Z * c * (Z * (e * e)) := by rw [he.2.2.1]
        _ = u * (v * u) * (v * Z) * c * ((Z * u) * (v * u) * v) := by
            rw [← huv]; simp only [mul_assoc]
        _ = u * ((S n).P t₀ * Z * (v * c * u) * (Z * (S n).P t₀)) * v := by
            rw [← hZv, hZu, hvu]; simp only [mul_assoc]
        _ = u * (Q * (v * c * u) * Q) * v := by
            rw [hQdef, ((S (n + 1)).commute_summand b
              (M.level_mono n.le_succ ((S n).mem t₀ le_rfl))).eq]
    by_cases hb : b ∈ Γ.nbr a
    · rw [dif_pos hb] at hQ
      have hone : ∀ c ∈ M.level (n + 1), ∃ l : ℂ, e * Z * c * (Z * e) = l • (u * Q * v) := by
        intro c hc
        obtain ⟨l, hl⟩ := (S (n + 1)).exists_eq_smul_P (.cons t₀ b hb) le_rfl _
          (mul_mem (mul_mem hv' hc) hu')
        refine ⟨l, ?_⟩
        rw [hspan c hc, hQ, hl, mul_smul_comm, smul_mul_assoc]
      have hne : u * Q * v ≠ 0 := fun h => by
        have e1 : v * (u * Q * v) * u = Q := by
          calc v * (u * Q * v) * u = (v * u) * Q * (v * u) := by simp only [mul_assoc]
            _ = Q := by
                rw [hvu, ← hP t₀ n.le_succ, hQ, (S (n + 1)).mul_cons t₀ b hb n.lt_succ_self,
                  (S (n + 1)).cons_mul t₀ b hb n.lt_succ_self]
        rw [h, mul_zero, zero_mul] at e1
        exact (S (n + 1)).P_ne_zero hx (.cons t₀ b hb) le_rfl (hQ ▸ e1.symm)
      have hmem : u * Q * v = e * Z * 1 * (Z * e) := by
        rw [hspan 1 (one_mem _), mul_one, hvu, hQ, ← hP t₀ n.le_succ,
          (S (n + 1)).cons_mul t₀ b hb n.lt_succ_self, (S (n + 1)).mul_self _ le_rfl]
      have hset : Submodule.span ℂ ((fun c => e * Z * c * (Z * e)) '' (M.level (n + 1) : Set B)) =
          ℂ ∙ (u * Q * v) := by
        refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
        · rintro _ ⟨c, hc, rfl⟩
          obtain ⟨l, hl⟩ := hone c hc
          exact Submodule.mem_span_singleton.mpr ⟨l, hl.symm⟩
        · rintro _ rfl
          exact ⟨1, one_mem _, hmem.symm⟩
      rw [hset, finrank_span_singleton hne, if_pos hb, one_pow]
    · rw [dif_neg hb] at hQ
      rw [if_neg hb, zero_pow two_ne_zero, Submodule.span_eq_bot.mpr, finrank_bot]
      rintro _ ⟨c, hc, rfl⟩
      show e * Z * c * (Z * e) = 0
      rw [hspan c hc, hQ]
      simp

end MarkovModel

end BMW
