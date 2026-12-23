import Canon.Lemmas.AlgebraicGeometry.Grassmannian.DoubleSubmodule

/-!
# Points of the Grassmannian are local on the base

Let finitely many `g i` generate the unit ideal of `R`.  A submodule of `R^ι` with projective
quotient is the same as a compatible family of such submodules over the `R[1/g i]`.

## Main results

* `Grassmannian.eq_of_forall_extend_eq`: submodules equal locally are equal.
* `Grassmannian.existsUnique_projective_of_locally`: gluing.
-/

open scoped Matrix

universe u v

namespace Grassmannian

variable {R : Type u} [CommRing R] {ι : Type v} [Finite ι] {σ : Type*} [Finite σ] {g : σ → R}

omit [Finite σ] in
/-- A vector lies in a submodule if it does so after inverting each of `g i` generating the unit
ideal. -/
lemma mem_of_forall_extend (hg : Ideal.span (Set.range g) = ⊤) {N : Submodule R (ι → R)}
    {v : ι → R} (h : ∀ i, vectorMap (Localization.Away (g i)) v ∈
      extendSubmodule (Localization.Away (g i)) N) : v ∈ N := by
  refine mem_of_forall_exists fun p => ?_
  by_contra! hne
  refine p.isPrime.ne_top (top_unique (hg.ge.trans (Ideal.span_le.2 ?_)))
  rintro _ ⟨i, rfl⟩
  by_contra hi
  exact hne (g i) hi (h i)

omit [Finite σ] in
/-- Submodules that agree after inverting each of `g i` generating the unit ideal are equal. -/
lemma eq_of_forall_extend_eq (hg : Ideal.span (Set.range g) = ⊤) {N N' : Submodule R (ι → R)}
    (h : ∀ i, extendSubmodule (Localization.Away (g i)) N =
      extendSubmodule (Localization.Away (g i)) N') : N = N' :=
  le_antisymm
    (fun _ hv => mem_of_forall_extend hg fun i => h i ▸ vectorMap_mem_extendSubmodule hv)
    (fun _ hv => mem_of_forall_extend hg fun i => (h i).symm ▸ vectorMap_mem_extendSubmodule hv)

/-- Compatible submodules over the `R[1/g i]` are the extensions of one submodule. -/
lemma exists_extend_eq (N : ∀ i, Submodule (Localization.Away (g i)) (ι → Localization.Away (g i)))
    (hN : ∀ i j (B : Type u) [CommRing B] [Algebra R B] [Algebra (Localization.Away (g i)) B]
      [IsScalarTower R (Localization.Away (g i)) B] [Algebra (Localization.Away (g j)) B]
      [IsScalarTower R (Localization.Away (g j)) B],
      extendSubmodule B (N i) = extendSubmodule B (N j)) :
    ∃ M : Submodule R (ι → R), ∀ i, extendSubmodule (Localization.Away (g i)) M = N i := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  let M : Submodule R (ι → R) := ⨅ i, ((N i).restrictScalars R).comap
    (vectorMap (Localization.Away (g i)))
  have hM : ∀ v, v ∈ M ↔ ∀ i, vectorMap (Localization.Away (g i)) v ∈ N i := fun v => by
    simp [M, Submodule.mem_iInf]
  refine ⟨M, fun j => le_antisymm ?_ fun w hw => ?_⟩
  · rw [extendSubmodule, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    exact (hM v).1 hv j
  obtain ⟨r, y, hy⟩ := exists_vectorMap_eq (g j) w
  have hyj : vectorMap (Localization.Away (g j)) y ∈ N j := hy ▸ Submodule.smul_mem _ _ hw
  -- a power of `g j` moves `y` into every `N i`
  have hpow : ∀ i, ∃ t : ℕ, vectorMap (Localization.Away (g i)) (g j ^ t • y) ∈ N i := by
    intro i
    let B := Localization.Away (algebraMap R (Localization.Away (g i)) (g j))
    have hu : IsUnit (algebraMap R B (g j)) := by
      rw [IsScalarTower.algebraMap_apply R (Localization.Away (g i)) B]
      exact IsLocalization.Away.algebraMap_isUnit _
    let _ : Algebra (Localization.Away (g j)) B := (IsLocalization.Away.lift (g j) hu).toAlgebra
    have : IsScalarTower R (Localization.Away (g j)) B :=
      IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.Away.lift_eq (g j) hu x).symm
    have hmem : vectorMap B (vectorMap (Localization.Away (g i)) y) ∈ extendSubmodule B (N i) := by
      rw [hN i j B, show vectorMap B (vectorMap (Localization.Away (g i)) y) =
        vectorMap B (vectorMap (Localization.Away (g j)) y) from funext fun l => by
          simp only [vectorMap_apply, ← IsScalarTower.algebraMap_apply]]
      exact vectorMap_mem_extendSubmodule hyj
    obtain ⟨a, z, hz, haz⟩ := exists_smul_eq_of_mem_extendSubmodule
      (algebraMap R (Localization.Away (g i)) (g j)) hmem
    have : Fintype ι := Fintype.ofFinite ι
    have hl : ∀ l, ∃ s : ℕ, algebraMap R (Localization.Away (g i)) (g j) ^ s *
        (algebraMap R (Localization.Away (g i)) (g j) ^ a *
          algebraMap R (Localization.Away (g i)) (y l)) =
        algebraMap R (Localization.Away (g i)) (g j) ^ s * z l := fun l => by
      have := congrFun haz l
      rw [Pi.smul_apply, smul_eq_mul, vectorMap_apply, vectorMap_apply, vectorMap_apply,
        ← map_mul] at this
      obtain ⟨⟨_, s, rfl⟩, hs⟩ := (IsLocalization.eq_iff_exists
        (Submonoid.powers (algebraMap R (Localization.Away (g i)) (g j))) B).1 this
      exact ⟨s, hs⟩
    choose s hs using hl
    refine ⟨Finset.univ.sup s + a, ?_⟩
    have : vectorMap (Localization.Away (g i)) (g j ^ (Finset.univ.sup s + a) • y) =
        algebraMap R (Localization.Away (g i)) (g j) ^ Finset.univ.sup s • z := funext fun l => by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := s) (Finset.mem_univ l))
      simp only [vectorMap_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, hd, pow_add]
      linear_combination algebraMap R (Localization.Away (g i)) (g j) ^ d * hs l
    rw [this]
    exact Submodule.smul_mem _ _ hz
  choose t ht using hpow
  have hT : g j ^ Finset.univ.sup t • y ∈ M := (hM _).2 fun i => by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := t) (Finset.mem_univ i))
    rw [hd, pow_add, mul_comm, mul_smul, map_smul, ← algebraMap_smul (Localization.Away (g i))]
    exact Submodule.smul_mem _ _ (ht i)
  have hu : IsUnit (algebraMap R (Localization.Away (g j)) (g j ^ (Finset.univ.sup t + r))) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (g j)).pow _
  refine (Submodule.smul_mem_iff_of_isUnit _ hu).1 ?_
  rw [pow_add, map_mul, mul_smul, hy, algebraMap_smul, ← map_smul]
  exact vectorMap_mem_extendSubmodule hT

/-- **Submodules with projective quotient glue.** -/
theorem existsUnique_projective_of_locally (hg : Ideal.span (Set.range g) = ⊤)
    (N : ∀ i, Submodule (Localization.Away (g i)) (ι → Localization.Away (g i)))
    (hproj : ∀ i, Module.Projective (Localization.Away (g i)) ((ι → Localization.Away (g i)) ⧸ N i))
    (hN : ∀ i j (B : Type u) [CommRing B] [Algebra R B] [Algebra (Localization.Away (g i)) B]
      [IsScalarTower R (Localization.Away (g i)) B] [Algebra (Localization.Away (g j)) B]
      [IsScalarTower R (Localization.Away (g j)) B],
      extendSubmodule B (N i) = extendSubmodule B (N j)) :
    ∃! M : Submodule R (ι → R), Module.Projective R ((ι → R) ⧸ M) ∧
      ∀ i, extendSubmodule (Localization.Away (g i)) M = N i := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨M, hM⟩ := exists_extend_eq N hN
  refine ⟨M, ⟨?_, hM⟩, fun M' h' => eq_of_forall_extend_eq hg fun i => by rw [h'.2, hM]⟩
  choose π hπN hπ using fun i => exists_retraction (N := N i)
  -- finitely many vectors generate `M`
  choose r v hv hrv using fun (p : σ × ι) => exists_smul_eq_of_mem_extendSubmodule (g p.1)
    (x := (Pi.single p.2 1 - π p.1 (Pi.single p.2 1))) (N := M)
    (by rw [hM]; exact hπ _ _)
  have hgen : Submodule.span R (Set.range v) = M := by
    refine eq_of_forall_extend_eq hg fun i => le_antisymm
      (Submodule.span_mono (Set.image_mono (Submodule.span_le.2 (Set.range_subset_iff.2 hv)))) ?_
    rw [hM]
    intro w hw
    have hwsum : w = ∑ l, w l • (Pi.single l 1 - π i (Pi.single l 1)) := by
      conv_lhs => rw [show w = w - π i w by rw [LinearMap.mem_ker.1 (hπN i hw), sub_zero],
        pi_eq_sum_univ' w, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, smul_sub]
    rw [hwsum]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    have hu : IsUnit (algebraMap R (Localization.Away (g i)) (g i ^ r (i, l))) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit (g i)).pow _
    refine (Submodule.smul_mem_iff_of_isUnit _ hu).1 ?_
    rw [hrv (i, l)]
    exact vectorMap_mem_extendSubmodule (Submodule.subset_span ⟨(i, l), rfl⟩)
  -- a retraction over each piece, with denominators cleared
  have hlin : ∀ i, ∃ (e : ℕ) (φ : (ι → R) →ₗ[R] (ι → R)), M ≤ LinearMap.ker φ ∧
      ∀ w, g i ^ e • w - φ w ∈ M := by
    intro i
    choose a z hz using fun l => exists_vectorMap_eq (g i) (π i (Pi.single l 1))
    let A := Finset.univ.sup a
    let φ : (ι → R) →ₗ[R] (ι → R) := Fintype.linearCombination R fun l => g i ^ (A - a l) • z l
    have hφ : ∀ w, vectorMap (Localization.Away (g i)) (φ w) =
        algebraMap R (Localization.Away (g i)) (g i ^ A) •
          π i (vectorMap (Localization.Away (g i)) w) := by
      intro w
      conv_rhs => rw [pi_eq_sum_univ' (vectorMap (Localization.Away (g i)) w), map_sum,
        Finset.smul_sum]
      rw [Fintype.linearCombination_apply, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, map_smul, map_smul, ← hz l, vectorMap_apply,
        ← algebraMap_smul (Localization.Away (g i)) (w l),
        ← algebraMap_smul (Localization.Away (g i)) (g i ^ (A - a l)), smul_smul, smul_smul,
        smul_smul, map_pow, map_pow, map_pow,
        mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ l)), mul_comm]
    -- powers of `g i` correct the two conditions
    have hzero : ∀ w : ι → R, vectorMap (Localization.Away (g i)) w = 0 →
        ∃ e : ℕ, ∀ e', e ≤ e' → g i ^ e' • w = 0 := fun w hw => by
      have : ∀ l, ∃ e : ℕ, g i ^ e * w l = 0 := fun l => by
        obtain ⟨⟨_, e, rfl⟩, he⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (g i))
          (Localization.Away (g i)) (w l)).1 (congrFun hw l)
        exact ⟨e, he⟩
      choose e he using this
      refine ⟨Finset.univ.sup e, fun e' he' => funext fun l => ?_⟩
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ((Finset.le_sup (Finset.mem_univ l)).trans he')
      rw [Pi.smul_apply, smul_eq_mul, hd, add_comm, pow_add, mul_assoc, he, mul_zero, Pi.zero_apply]
    choose c hc using fun p : σ × ι => hzero (φ (v p)) (by
      rw [hφ, LinearMap.mem_ker.1 (hπN i (hM i ▸ vectorMap_mem_extendSubmodule (hv p))),
        smul_zero])
    have hsub : ∀ l, ∃ e : ℕ, ∀ e', e ≤ e' →
        g i ^ e' • (g i ^ A • Pi.single l 1 - φ (Pi.single l 1)) ∈ M := by
      intro l
      obtain ⟨b, y, hy, hby⟩ := exists_smul_eq_of_mem_extendSubmodule (g i)
        (x := vectorMap (Localization.Away (g i)) (g i ^ A • Pi.single l 1 - φ (Pi.single l 1)))
        (N := M) (by
          rw [hM, map_sub, hφ, map_smul, ← algebraMap_smul (Localization.Away (g i)) (g i ^ A),
            ← smul_sub]
          exact Submodule.smul_mem _ _ (hπ i _))
      obtain ⟨e, he⟩ := hzero (g i ^ b • (g i ^ A • Pi.single l 1 - φ (Pi.single l 1)) - y) (by
        rw [map_sub, map_smul, ← algebraMap_smul (Localization.Away (g i)) (g i ^ b), hby,
          sub_self])
      refine ⟨e + b, fun e' he' => ?_⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he'
      have h0 := he (e + d) (Nat.le_add_right e d)
      rw [smul_sub, sub_eq_zero] at h0
      rw [show e + b + d = (e + d) + b by omega, pow_add, mul_smul, h0]
      exact M.smul_mem _ hy
    choose b hb using hsub
    let e := Finset.univ.sup c + Finset.univ.sup b
    refine ⟨e + A, g i ^ e • φ, ?_, fun w => ?_⟩
    · rw [← hgen, Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact hc p e ((Finset.le_sup (Finset.mem_univ p)).trans (Nat.le_add_right _ _))
    · rw [pow_add, mul_smul, LinearMap.smul_apply, ← smul_sub, pi_eq_sum_univ' w, map_sum,
        Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Submodule.sum_mem _ fun l _ => ?_
      rw [map_smul, smul_comm (g i ^ A), ← smul_sub, smul_comm]
      exact M.smul_mem _ (hb l e ((Finset.le_sup (Finset.mem_univ l)).trans (Nat.le_add_left _ _)))
  choose e φ hker hφM using hlin
  -- a partition of unity
  have htop : Ideal.span (Set.range fun i => g i ^ e i) = ⊤ := by
    rw [← Ideal.radical_eq_top, eq_top_iff, ← hg, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨e i, Ideal.subset_span ⟨i, rfl⟩⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.eq_top_iff_one _).1 htop)
  let Φ : (ι → R) →ₗ[R] (ι → R) := ∑ i, c i • φ i
  refine Module.Projective.of_split (M.liftQ Φ fun w hw => ?_) M.mkQ
    (Submodule.linearMap_qext _ (LinearMap.ext fun w => ?_))
  · rw [LinearMap.mem_ker, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [LinearMap.smul_apply, LinearMap.mem_ker.1 (hker i hw), smul_zero]
  · simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.id_apply]
    rw [Submodule.Quotient.eq, show Φ w - w = -∑ i, c i • (g i ^ e i • w - φ i w) from ?_]
    · exact neg_mem (Submodule.sum_mem _ fun i _ => M.smul_mem _ (hφM i w))
    · simp only [Φ, LinearMap.sum_apply, LinearMap.smul_apply, smul_sub, Finset.sum_sub_distrib,
        smul_smul, ← Finset.sum_smul, hc, one_smul, neg_sub]

end Grassmannian
