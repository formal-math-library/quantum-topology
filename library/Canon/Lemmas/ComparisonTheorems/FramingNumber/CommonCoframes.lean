/-
Pairs of complex coframes of a four-manifold with two common forms.
-/
import Canon.Lemmas.Bordism.P1.BoundingCoframes

/-!
# Complex coframes with two common forms

Three independent complex-valued one-forms near a closed set of a compact four-manifold continue to
two triples of forms with the same last two forms, of which one is independent at every point: two
generic forms are independent everywhere, and two further generic ones do not depend on them at the
same points.  With a fourth form they give two coframes with equal determinants.

## Main results

* `ComparisonTheorems.FramingNumber.exists_linearIndependent_or_common`: the triples.
* `ComparisonTheorems.FramingNumber.exists_coframe_pair_common`: the coframes.
* `ComparisonTheorems.FramingNumber.exists_bounding_coframe_pair`: the coframes on a bounding manifold
  which continue the trivialisation on the collar.
-/

open scoped Manifold ContDiff Topology
open Filter Function Module Set FurtherNotions.P1 Manifold

noncomputable section

namespace ComparisonTheorems.FramingNumber

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (D : TangentData I M F) {j k : ℕ}

/-- The restriction of families of forms on the trivial bundle to the tangent spaces. -/
def restrictForms (j : ℕ) : (F →L[ℝ] F) →L[ℝ] (Fin j → F →L[ℝ] ℂ) →L[ℝ] Fin j → F →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun P => ContinuousLinearMap.pi fun i =>
        ((ContinuousLinearMap.compL ℝ F F ℂ).flip P).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin j => F →L[ℝ] ℂ) i)
      map_add' := fun P Q => by
        ext v i w
        simp
      map_smul' := fun r P => by
        ext v i w
        simp }

/-- The restriction composes each form with the projection. -/
theorem restrictForms_apply (P : F →L[ℝ] F) (v : Fin j → F →L[ℝ] ℂ) (i : Fin j) :
    restrictForms j P v i = (v i).comp P := rfl

/-- **General position**: `j` generic forms do not all depend on `k` given ones at one point of a
manifold of dimension four, when `4 + 2 j k < 8 j`. -/
theorem dense_exists_comp_incl_ne_zero [CompactSpace M] [T2Space M] (hE : finrank ℝ E = 4)
    (hjk : 4 + 2 * (j * k) < 8 * j) {b : M → Fin k → F →L[ℝ] ℂ} {β : M → Fin j → F →L[ℝ] ℂ}
    (hb : ContMDiff I 𝓘(ℝ, Fin k → F →L[ℝ] ℂ) ∞ b)
    (hβ : ContMDiff I 𝓘(ℝ, Fin j → F →L[ℝ] ℂ) ∞ β) :
    Dense {v : Fin j → F →L[ℝ] ℂ | ∀ x (c : Fin j → Fin k → ℂ),
      ∃ i, (β x i + v i + ∑ l, c i l • b x l).comp (D.incl x) ≠ 0} := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let S : M × (Fin j → Fin k → ℂ) → (Fin j → F →L[ℝ] ℂ) →L[ℝ] Fin j → F →L[ℝ] ℂ :=
    fun p => restrictForms j (D.projector p.1)
  let B : M × (Fin j → Fin k → ℂ) → Fin j → F →L[ℝ] ℂ :=
    fun p => S p fun i => β p.1 i + ∑ l, p.2 i l • b p.1 l
  have hS : ContMDiff (I.prod 𝓘(ℝ, Fin j → Fin k → ℂ))
      𝓘(ℝ, (Fin j → F →L[ℝ] ℂ) →L[ℝ] Fin j → F →L[ℝ] ℂ) 1 S := by
    have h0 : ContDiff ℝ 1 fun P : F →L[ℝ] F => restrictForms j P := ContinuousLinearMap.contDiff _
    exact h0.contMDiff.comp ((D.contMDiff_projector.of_le (m := 1) (by simp)).comp contMDiff_fst)
  have hB : ContMDiff (I.prod 𝓘(ℝ, Fin j → Fin k → ℂ)) 𝓘(ℝ, Fin j → F →L[ℝ] ℂ) 1 B := by
    refine hS.clm_apply (contMDiff_pi_space.2 fun i => ?_)
    refine ((contMDiff_pi_space.1 (hβ.comp contMDiff_fst) i).of_le (by simp)).add ?_
    refine ContMDiff.sum fun l _ => ?_
    have h1 : ContMDiff (I.prod 𝓘(ℝ, Fin j → Fin k → ℂ)) 𝓘(ℝ, ℂ) 1
        fun p : M × (Fin j → Fin k → ℂ) => p.2 i l :=
      ((contDiff_apply ℝ ℂ l).comp (contDiff_apply ℝ (Fin k → ℂ) i)).contMDiff.comp contMDiff_snd
    have h2 := (contMDiff_pi_space.1 (hb.comp (contMDiff_fst (I := I)
      (J := 𝓘(ℝ, Fin j → Fin k → ℂ)) (N := Fin j → Fin k → ℂ))) l).of_le (m := 1) (by simp)
    exact ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] (F →L[ℝ] ℂ) →L[ℝ] F →L[ℝ] ℂ).contMDiff.comp
      h1).clm_apply h2
  -- the family of forms on a tangent space has dimension `8 j`
  have hr : ∀ p, finrank ℝ (E × (Fin j → Fin k → ℂ)) <
      finrank ℝ (LinearMap.range (S p : (Fin j → F →L[ℝ] ℂ) →ₗ[ℝ] Fin j → F →L[ℝ] ℂ)) := fun p => by
    let r : (Fin j → E →L[ℝ] ℂ) →ₗ[ℝ] (Fin j → F →L[ℝ] ℂ) :=
      { toFun := fun m i => (m i).comp (D.proj p.1)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hrinj : Function.Injective r := fun m m' h => funext fun i =>
      ContinuousLinearMap.ext fun v => by
        have h1 : m i (D.proj p.1 (D.incl p.1 v)) = m' i (D.proj p.1 (D.incl p.1 v)) :=
          DFunLike.congr_fun (congrFun h i) (D.incl p.1 v)
        rwa [D.proj_incl] at h1
    have h8 : finrank ℝ (E →L[ℝ] ℂ) = 8 := by
      rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℂ)).finrank_eq,
        finrank_linearMap, hE, Complex.finrank_real_complex]
    have hle : finrank ℝ (LinearMap.range r) ≤
        finrank ℝ (LinearMap.range (S p : (Fin j → F →L[ℝ] ℂ) →ₗ[ℝ] Fin j → F →L[ℝ] ℂ)) := by
      refine Submodule.finrank_mono ?_
      rintro _ ⟨m, rfl⟩
      refine ⟨fun i => (m i).comp (D.proj p.1), funext fun i => ContinuousLinearMap.ext fun w => ?_⟩
      exact congrArg (m i) (D.proj_incl p.1 (D.proj p.1 w))
    rw [LinearMap.finrank_range_of_inj hrinj, finrank_pi_fintype] at hle
    refine lt_of_lt_of_le ?_ hle
    rw [finrank_prod, hE, finrank_pi_fintype]
    simp only [finrank_pi_fintype, h8, Complex.finrank_real_complex, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    linarith
  let K : ℕ → Set (M × (Fin j → Fin k → ℂ)) := fun n => univ ×ˢ Metric.closedBall 0 n
  have hK : ∀ n, IsCompact (K n) := fun n => isCompact_univ.prod (isCompact_closedBall _ _)
  refine (dense_iInter_of_isOpen_nat (fun n => isOpen_forall_ne_zero hB hS (hK n)) fun n =>
    dense_forall_ne_zero hB hS (hK n) fun p _ => hr p).mono fun v hv x c => ?_
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_ge ‖c‖
  refine mem_iInter.1 hv n (x, c) ⟨mem_univ _, by simpa using hn⟩ (funext fun i =>
    ContinuousLinearMap.ext fun w => ?_)
  have hw := DFunLike.congr_fun (h i) (D.proj x w)
  simp only [B, S, restrictForms_apply, Pi.add_apply]
  rw [← ContinuousLinearMap.add_comp, add_right_comm]
  exact hw

omit [FiniteDimensional ℝ F] in
/-- Forms are independent on a tangent space when their extensions by the projection are. -/
theorem linearIndependent_comp_projector_iff {n : ℕ} {x : M} {v : Fin n → F →L[ℝ] ℂ} :
    (LinearIndependent ℂ fun i => (v i).comp (D.projector x)) ↔
      LinearIndependent ℂ fun i => (v i).comp (D.incl x) := by
  let f : (E →L[ℝ] ℂ) →ₗ[ℂ] (F →L[ℝ] ℂ) :=
    { toFun := fun m => m.comp (D.proj x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot'.2 fun m hm =>
    ContinuousLinearMap.ext fun v => by
      have h1 : m (D.proj x (D.incl x v)) = 0 := DFunLike.congr_fun hm (D.incl x v)
      rwa [D.proj_incl] at h1
  have he : (fun i => (v i).comp (D.projector x)) = f ∘ fun i => (v i).comp (D.incl x) :=
    funext fun i => ContinuousLinearMap.ext fun w => rfl
  rw [he]
  exact f.linearIndependent_iff hf

/-- Forms which are independent on the tangent spaces at the points of a compact set stay so under
small changes. -/
theorem exists_forall_linearIndependent_add {n : ℕ} {B : M → Fin n → F →L[ℝ] ℂ}
    (hB : ContMDiff I 𝓘(ℝ, Fin n → F →L[ℝ] ℂ) ∞ B) {K : Set M} (hK : IsCompact K)
    (h : ∀ x ∈ K, LinearIndependent ℂ fun i => (B x i).comp (D.incl x)) :
    ∃ ε > 0, ∀ v : Fin n → F →L[ℝ] ℂ, ‖v‖ < ε → ∀ x ∈ K,
      LinearIndependent ℂ fun i => ((B x + v) i).comp (D.incl x) := by
  have hc : Continuous fun p : (Fin n → F →L[ℝ] ℂ) × M =>
      restrictForms n (D.projector p.2) (B p.2 + p.1) :=
    ((restrictForms n).continuous.comp
      (D.contMDiff_projector.continuous.comp continuous_snd)).clm_apply
        ((hB.continuous.comp continuous_snd).add continuous_fst)
  have ho : IsOpen {p : (Fin n → F →L[ℝ] ℂ) × M |
      LinearIndependent ℂ (restrictForms n (D.projector p.2) (B p.2 + p.1))} :=
    isOpen_setOfPred_linearIndependent.preimage hc
  have h0 : ∀ᶠ v : Fin n → F →L[ℝ] ℂ in 𝓝 0, ∀ x ∈ K,
      LinearIndependent ℂ (restrictForms n (D.projector x) (B x + v)) := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => ho.mem_nhds ?_
    show LinearIndependent ℂ (restrictForms n (D.projector x) (B x + 0))
    rw [add_zero]
    exact (linearIndependent_comp_projector_iff D).2 (h x hx)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h0
  exact ⟨ε, hε, fun v hv x hx => (linearIndependent_comp_projector_iff D).1
    (hball (by simpa using hv) x hx)⟩

/-- Three vectors are independent when the last one is not zero, no sum of the second and a multiple
of the last is, and no sum of the first and a combination of the others. -/
theorem linearIndependent_three {V : Type*} [AddCommGroup V] [Module ℂ V] {w : Fin 3 → V}
    (h2 : w 2 ≠ 0) (h1 : ∀ c : ℂ, w 1 + c • w 2 ≠ 0)
    (h0 : ∀ c : Fin 2 → ℂ, w 0 + (c 0 • w 1 + c 1 • w 2) ≠ 0) : LinearIndependent ℂ w := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  have hg0 : g 0 = 0 := by
    by_contra h
    refine h0 ![(g 0)⁻¹ * g 1, (g 0)⁻¹ * g 2] ?_
    have := congrArg ((g 0)⁻¹ • ·) hg
    simp only [smul_add, smul_smul, inv_mul_cancel₀ h, one_smul, smul_zero] at this
    simpa [add_assoc] using this
  have hg1 : g 1 = 0 := by
    by_contra h
    refine h1 ((g 1)⁻¹ * g 2) ?_
    have := congrArg ((g 1)⁻¹ • ·) hg
    simpa [hg0, smul_add, smul_smul, inv_mul_cancel₀ h] using this
  have hg2 : g 2 = 0 := by
    by_contra h
    rw [hg0, hg1, zero_smul, zero_smul, zero_add, zero_add] at hg
    exact h2 ((smul_eq_zero.1 hg).resolve_left h)
  intro i
  fin_cases i <;> assumption

/-- **Two triples with two common forms.**  Three forms which are independent near a closed set
continue from there to two triples of forms with the same last two forms, of which one is
independent at every point. -/
theorem exists_linearIndependent_or_common [CompactSpace M] [T2Space M] (hE : finrank ℝ E = 4)
    {A : M → Fin 3 → F →L[ℝ] ℂ} {U C : Set M} (hU : IsOpen U) (hC : IsClosed C) (hCU : C ⊆ U)
    (hA : ContMDiffOn I 𝓘(ℝ, Fin 3 → F →L[ℝ] ℂ) ∞ A U)
    (hi : ∀ x ∈ U, LinearIndependent ℂ fun i => (A x i).comp (D.incl x)) :
    ∃ B B' : M → Fin 3 → F →L[ℝ] ℂ, ContMDiff I 𝓘(ℝ, Fin 3 → F →L[ℝ] ℂ) ∞ B ∧
      ContMDiff I 𝓘(ℝ, Fin 3 → F →L[ℝ] ℂ) ∞ B' ∧ (∀ᶠ x in 𝓝ˢ C, B x = A x ∧ B' x = A x) ∧
      (∀ x, B x 1 = B' x 1 ∧ B x 2 = B' x 2) ∧
      ∀ x, (LinearIndependent ℂ fun i => (B x i).comp (D.incl x)) ∨
        LinearIndependent ℂ fun i => (B' x i).comp (D.incl x) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨V, hV, hCV, hVU⟩ := normal_exists_closure_subset hC hU hCU
  obtain ⟨χ, hχ, hχU, hχ1⟩ := exists_contMDiff_cutoff (I := I) isClosed_closure hU hVU
  obtain ⟨ψ, hψ0, hψ1, hψ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) I hC
    hV.isClosed_compl (disjoint_compl_right_iff_subset.2 hCV)
  -- the given forms, cut off
  let G : M → Fin 3 → F →L[ℝ] ℂ := fun x => χ x • A x
  have hG : ContMDiff I 𝓘(ℝ, Fin 3 → F →L[ℝ] ℂ) ∞ G := contMDiff_of_tsupport fun x hx =>
    (hχ x).smul (hA.contMDiffAt (hU.mem_nhds (hχU (tsupport_smul_subset_left χ A hx))))
  have hGA : ∀ x ∈ closure V, G x = A x := fun x hx => by
    rw [show G x = χ x • A x from rfl, hχ1.self_of_nhdsSet x hx, one_smul]
  obtain ⟨ε, hε, hball⟩ := exists_forall_linearIndependent_add D hG
    (isClosed_closure (s := V)).isCompact fun x hx => by
      rw [hGA x hx]
      exact hi x (hVU hx)
  have hGi := contMDiff_pi_space.1 hG
  -- a generic last form, a generic second form and two generic first forms
  obtain ⟨v₂, hv₂, hv₂ε⟩ := (dense_exists_comp_incl_ne_zero D hE (j := 1) (k := 0) (by norm_num)
    (b := fun _ i => i.elim0) (β := fun x _ => G x 2) (contMDiff_pi_space.2 fun i => i.elim0)
    (contMDiff_pi_space.2 fun _ => hGi 2)).exists_dist_lt 0 hε
  have hb₂ : ContMDiff I 𝓘(ℝ, F →L[ℝ] ℂ) ∞ fun x => G x 2 + v₂ 0 := (hGi 2).add contMDiff_const
  obtain ⟨v₁, hv₁, hv₁ε⟩ := (dense_exists_comp_incl_ne_zero D hE (j := 1) (k := 1) (by norm_num)
    (b := fun x _ => G x 2 + v₂ 0) (β := fun x _ => G x 1) (contMDiff_pi_space.2 fun _ => hb₂)
    (contMDiff_pi_space.2 fun _ => hGi 1)).exists_dist_lt 0 hε
  have hb₁ : ContMDiff I 𝓘(ℝ, F →L[ℝ] ℂ) ∞ fun x => G x 1 + v₁ 0 := (hGi 1).add contMDiff_const
  obtain ⟨v₀, hv₀, hv₀ε⟩ := (dense_exists_comp_incl_ne_zero D hE (j := 2) (k := 2) (by norm_num)
    (b := fun x => ![G x 1 + v₁ 0, G x 2 + v₂ 0]) (β := fun x _ => G x 0)
    (contMDiff_pi_space.2 fun i => by fin_cases i; exacts [hb₁, hb₂])
    (contMDiff_pi_space.2 fun _ => hGi 0)).exists_dist_lt 0 hε
  rw [dist_comm, dist_zero_right] at hv₀ε hv₁ε hv₂ε
  let L : Fin 2 → Fin 3 → F →L[ℝ] ℂ := fun m => ![v₀ m, v₁ 0, v₂ 0]
  have hL : ∀ m, ‖L m‖ < ε := fun m => (pi_norm_lt_iff hε).2 fun i => by
    fin_cases i
    exacts [(norm_le_pi_norm v₀ m).trans_lt hv₀ε, (norm_le_pi_norm v₁ 0).trans_lt hv₁ε,
      (norm_le_pi_norm v₂ 0).trans_lt hv₂ε]
  have hsm : ∀ m, ContMDiff I 𝓘(ℝ, Fin 3 → F →L[ℝ] ℂ) ∞ fun x => G x + ψ x • L m := fun m =>
    hG.add (ψ.contMDiff.smul contMDiff_const)
  refine ⟨fun x => G x + ψ x • L 0, fun x => G x + ψ x • L 1, hsm 0, hsm 1, ?_,
    fun x => ⟨rfl, rfl⟩, fun x => ?_⟩
  · filter_upwards [hψ0, hV.mem_nhdsSet.2 hCV] with x hx hxV
    have h0 : ∀ L : Fin 3 → F →L[ℝ] ℂ, G x + ψ x • L = A x := fun L => by
      rw [hx, hGA x (subset_closure hxV)]
      exact (congrArg (A x + ·) (zero_smul ℝ L)).trans (add_zero _)
    exact ⟨h0 _, h0 _⟩
  by_cases hx : x ∈ V
  · refine Or.inl (hball _ ?_ x (subset_closure hx))
    rw [norm_smul, Real.norm_of_nonneg (hψ x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hψ x).2).trans_lt (hL 0)
  have h1 : ∀ m, G x + ψ x • L m = G x + L m := fun m => by
    rw [hψ1.self_of_nhdsSet x hx, one_smul]
  beta_reduce
  rw [h1, h1]
  have hw : ∀ m (h : ∀ c : Fin 2 → ℂ, (G x 0 + v₀ m +
      (c 0 • (G x 1 + v₁ 0) + c 1 • (G x 2 + v₂ 0))).comp (D.incl x) ≠ 0),
      LinearIndependent ℂ fun i => ((G x + L m) i).comp (D.incl x) := fun m h => by
    refine linearIndependent_three ?_ (fun c => ?_) h
    · obtain ⟨i, h2⟩ := hv₂ x fun _ i => i.elim0
      rw [Subsingleton.elim i 0] at h2
      simpa [L] using h2
    · obtain ⟨i, h1⟩ := hv₁ x fun _ _ => c
      rw [Subsingleton.elim i 0] at h1
      simpa [L] using h1
  by_contra! h
  obtain ⟨c, hc⟩ := not_forall.1 fun h' => h.1 (hw 0 h')
  obtain ⟨c', hc'⟩ := not_forall.1 fun h' => h.2 (hw 1 h')
  obtain ⟨i, h0⟩ := hv₀ x ![c, c']
  fin_cases i
  · exact hc (by simpa [Fin.sum_univ_two] using h0)
  · exact hc' (by simpa [Fin.sum_univ_two] using h0)

/-- **Two coframes with equal determinants and two common forms.**  A complex coframe near a closed
set `C` whose determinant is a density without zeros continues to a coframe `T`, which has this
determinant on an open set `U`, and there is a second one with the same last two forms and with this
determinant on an open set `U'` such that `U` and `U'` cover the manifold. -/
theorem exists_coframe_pair_common {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [CompactSpace M] [T2Space M] {b : Basis (Fin 4) ℝ E} {ν : M → ℂ}
    (hν : ∀ x, IsSmoothDensityAt I ν x) (hν0 : ∀ x, ν x ≠ 0) {T₀ : M → E →L[ℝ] (Fin 4 → ℂ)}
    {C N : Set M} (hC : IsClosed C) (hN : IsOpen N) (hCN : C ⊆ N)
    (hT₀ : ∀ x ∈ N, IsSmoothCoframeAt I T₀ x) (h₀ : ∀ x ∈ N, coframeDet b (T₀ x) = ν x) :
    ∃ (T T' : M → E →L[ℝ] (Fin 4 → ℂ)) (U U' : Set M) (l : M → ℝ), IsOpen U ∧ IsOpen U' ∧
      U ∪ U' = univ ∧ (∀ x, IsSmoothCoframeAt I T x) ∧ (∀ x, IsSmoothCoframeAt I T' x) ∧
      (∀ x v, T x v 2 = T' x v 2 ∧ T x v 3 = T' x v 3) ∧
      (∀ x ∈ U, coframeDet b (T x) = ν x) ∧ (∀ x ∈ U', coframeDet b (T' x) = ν x) ∧
      ContMDiff I 𝓘(ℝ) ∞ l ∧ tsupport (1 - l) ⊆ U ∧ tsupport l ⊆ U' ∧
      ∀ x ∈ C, T x = T₀ x ∧ ∀ᶠ y in 𝓝 x, l y = 0 := by
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have hE : finrank ℝ E = 4 := by simp [finrank_eq_card_basis b]
  obtain ⟨n, ⟨D⟩⟩ := nonempty_tangentData I M
  -- the given forms, extended to the trivial bundle
  let A : Fin 4 → M → (ℝ × (Fin n → E)) →L[ℝ] ℂ := fun i x =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℂ) i).comp (T₀ x)).comp (D.proj x)
  have hA : ∀ i, ContMDiffOn I 𝓘(ℝ, (ℝ × (Fin n → E)) →L[ℝ] ℂ) ∞ (A i) N := fun i x hx =>
    (((hT₀ x hx).clm_comp _).comp_frame (D.smooth_proj x)).contMDiffWithinAt
  have hAD : ∀ i x, (A i x).comp (D.incl x) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℂ) i).comp (T₀ x) := fun i x => by
    ext v
    exact congrArg (fun v => T₀ x v i) (D.proj_incl x v)
  have hcons : ∀ x, D.consCoframe x (A 0 x) (fun i => A i.succ x) = T₀ x := fun x => by
    ext v i
    rw [D.consCoframe_apply]
    have h := fun i => DFunLike.congr_fun (hAD i x) v
    exact Fin.cases (h 0) (fun i => h i.succ) i
  obtain ⟨B, B', hB, hB', hBA, hBB, hor⟩ := exists_linearIndependent_or_common D hE
    (A := fun x i => A i.succ x) hN hC hCN (contMDiffOn_pi_space.2 fun i => hA i.succ)
    fun x hx => by
      simp only [hAD]
      exact (linearIndependent_of_coframeDet_ne_zero b (h₀ x hx ▸ hν0 x)).comp _
        (Fin.succ_injective 3)
  obtain ⟨N', hN', hCN', hBA⟩ := eventually_nhdsSet_iff_exists.1
    (hBA.and (hN.mem_nhdsSet.2 hCN))
  have hS := TangentData.isOpen_setOf_linearIndependent (D := D) b hB
  have hS' := TangentData.isOpen_setOf_linearIndependent (D := D) b hB'
  set S := {x | LinearIndependent ℂ fun i => (B x i).comp (D.incl x)}
  set S' := {x | LinearIndependent ℂ fun i => (B' x i).comp (D.incl x)}
  have hCS : C ⊆ S := fun x hx => by
    obtain ⟨⟨h1, -⟩, h2⟩ := hBA x (hCN' hx)
    show LinearIndependent ℂ fun i => (B x i).comp (D.incl x)
    simp only [h1, hAD]
    exact (linearIndependent_of_coframeDet_ne_zero b (h₀ x h2 ▸ hν0 x)).comp _
      (Fin.succ_injective 3)
  obtain ⟨U, hU, hSU, hUS⟩ := normal_exists_closure_subset (hS'.isClosed_compl.union hC) hS
    (union_subset (fun x hx => (hor x).resolve_right hx) hCS)
  obtain ⟨U', hU', hSU', hUS'⟩ := normal_exists_closure_subset hU.isClosed_compl hS'
    fun x hx => not_not.1 fun h => hx (hSU (.inl h))
  have hr₀ : ∀ x ∈ N', D.consCoframe x (A 0 x) (B x) = T₀ x ∧
      D.consCoframe x (A 0 x) (B' x) = T₀ x := fun x hx => by
    obtain ⟨⟨h1, h2⟩, -⟩ := hBA x hx
    rw [h1, h2, hcons]
    exact ⟨rfl, rfl⟩
  have hN'N : N' ⊆ N := fun x hx => (hBA x hx).2
  obtain ⟨r, hr, hrU, hrC⟩ := TangentData.exists_fourth_form (D := D) (b := b) hν hB
    (K := closure U) isClosed_closure (fun x hx => hUS hx) hC hN' hCN' ((hA 0).mono hN'N)
    fun x hx => by rw [(hr₀ x hx).1, h₀ x (hN'N hx)]
  obtain ⟨r', hr', hrU', -⟩ := TangentData.exists_fourth_form (D := D) (b := b) hν hB'
    (K := closure U') isClosed_closure (fun x hx => hUS' hx) hC hN' hCN' ((hA 0).mono hN'N)
    fun x hx => by rw [(hr₀ x hx).2, h₀ x (hN'N hx)]
  obtain ⟨l, hl0, hl1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) I
    (hU'.isClosed_compl.union hC) hU.isClosed_compl (disjoint_compl_right_iff_subset.2
      (union_subset (fun x hx => not_not.1 fun h => hx (hSU' h)) fun x hx => hSU (.inr hx)))
  refine ⟨fun x => D.consCoframe x (r x) (B x), fun x => D.consCoframe x (r' x) (B' x), U, U', l,
    hU, hU', eq_univ_of_forall fun x => ?_, fun x =>
      TangentData.isSmoothCoframeAt_consCoframe (hr x) (hB x), fun x =>
      TangentData.isSmoothCoframeAt_consCoframe (hr' x) (hB' x), fun x v => ?_, fun x hx =>
      hrU x (subset_closure hx), fun x hx => hrU' x (subset_closure hx), l.contMDiff,
      fun x hx => ?_, fun x hx => ?_, fun x hx => ⟨?_, ?_⟩⟩
  · exact (em (x ∈ U)).imp id fun h => hSU' h
  · simp only [TangentData.consCoframe_apply]
    exact ⟨DFunLike.congr_fun (hBB x).1 _, DFunLike.congr_fun (hBB x).2 _⟩
  · refine not_not.1 fun hxU => notMem_tsupport_iff_eventuallyEq.2 ?_ hx
    exact (hl1.filter_mono (nhds_le_nhdsSet hxU)).mono fun y hy => by simp [hy]
  · refine not_not.1 fun hxU => notMem_tsupport_iff_eventuallyEq.2 ?_ hx
    exact hl0.filter_mono (nhds_le_nhdsSet (subset_union_left hxU))
  · exact (congrArg (fun r => D.consCoframe x r (B x)) (hrC x hx)).trans (hr₀ x (hCN' hx)).1
  · exact hl0.filter_mono (nhds_le_nhdsSet (subset_union_right hx))

open BordismB

/-- **The coframes on a bounding manifold.**  The trivialisation of the complexified tangent bundle
by the outward normal and a p₁-structure on the boundary continues to a coframe `T`, which has a
given determinant on an open set `U`, and there is a second one with the same last two forms and
with this determinant on an open set `U'` such that `U` and `U'` cover the manifold. -/
theorem exists_bounding_coframe_pair {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (W : Bounding (𝓡 3) M o) {β : P1Lift o 0}
    (hβ : IsSmoothP1 β) {ν : W.carrier → ℂ}
    (hν : ∀ x, IsSmoothDensityAt boundingCorners ν x) (hν0 : ∀ x, ν x ≠ 0)
    (hνβ : ∀ p, p.1.1 0 < 1 →
      (Matrix.of fun i j => collarValue W β p (boundingBasis j) i).det = ν (W.collar p)) :
    ∃ (T T' : W.carrier → BoundingModel →L[ℝ] (Fin 4 → ℂ)) (U U' : Set W.carrier), IsOpen U ∧
      IsOpen U' ∧ U ∪ U' = univ ∧ (∀ x, IsSmoothCoframeAt boundingCorners T x) ∧
      (∀ x, IsSmoothCoframeAt boundingCorners T' x) ∧
      (∀ x v, T x v 2 = T' x v 2 ∧ T x v 3 = T' x v 3) ∧
      (∀ x ∈ U, (Matrix.of fun i j => T x (boundingBasis j) i).det = ν x) ∧
      (∀ x ∈ U', (Matrix.of fun i j => T' x (boundingBasis j) i).det = ν x) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ p, p.1.1 0 < ε → W.collar p ∈ U ∧
        ∀ w, T (W.collar p) w = collarValue W β p w := by
  have := W.compactSpace_boundary
  have hcont := W.isLocalDiffeomorph_collar.contMDiff.continuous
  obtain ⟨T₀, -, -, -, l₀, -, -, -, hT₀, -, -, -, -, -, -, ε, hε, hc⟩ :=
    W.exists_coframe_pair hβ hν hν0 hνβ
  have hr : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨T, T', U, U', l, hU, hU', hUU, hT, hT', hTT, hTU, hTU', -, hl1, -, hC⟩ :=
    exists_coframe_pair_common (b := boundingBasis) hν hν0 (T₀ := T₀)
      (C := W.collar '' {p | halfLineCoord p.1 ≤ min ε 1 / 2})
      (N := W.collar '' {p | halfLineCoord p.1 < min ε 1})
      (isClosed_image_halfLineCoord_le hcont _)
      (W.isLocalDiffeomorph_collar.isLocalHomeomorph.isOpenMap _
        (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const))
      (image_mono fun p hp => lt_of_le_of_lt (show halfLineCoord p.1 ≤ min ε 1 / 2 from hp)
        (half_lt_self hr))
      (fun x _ => hT₀ x) (by
        rintro _ ⟨p, hp, rfl⟩
        have hp' : p.1.1 0 < min ε 1 := hp
        rw [← hνβ p (hp'.trans_le (min_le_right _ _)), coframeDet]
        simp only [(hc p (hp'.trans_le (min_le_left _ _))).2])
  refine ⟨T, T', U, U', hU, hU', hUU, hT, hT', hTT, hTU, hTU', min ε 1 / 2, half_pos hr,
    fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := hC _ ⟨p, le_of_lt hp, rfl⟩
  refine ⟨hl1 (subset_tsupport _ ?_), fun w => ?_⟩
  · show 1 - l (W.collar p) ≠ 0
    rw [h2.self_of_nhds, sub_zero]
    exact one_ne_zero
  · rw [h1]
    exact (hc p (hp.trans ((half_lt_self hr).trans_le (min_le_left _ _)))).2 w

end ComparisonTheorems.FramingNumber

end
