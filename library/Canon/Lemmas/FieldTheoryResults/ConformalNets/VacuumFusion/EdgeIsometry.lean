/-
A space read on the vacuum circle, inside a tensor product with the vacuum space.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectVacuum.Gluing
import Canon.Lemmas.VonNeumann.SpatialTensor.Separable

/-!
# A window of the circle split off by an isometry

A normal representation `π` of a window of the vacuum circle is carried by an isometry
`W : H → (ℓ²(κ) ⊗ H) ⊗ V`, `κ` countable, that sends a gluing arc to the second factor and every
operator with entries in a separated arc to the first.

## Main results

* `FieldTheoryResults.ConformalNets.exists_edge_isometry`: the isometry.
-/

open Set VonNeumannAlgebra ConformalNet TopologicalSpace
open scoped InnerProductSpace

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

variable {B : Net} {V : B.CircleRep}

/-- Two separated arcs resolve the vacuum space into two copies of it, one arc on each. -/
theorem exists_resolution_separated (hB : B.IsConformal) (hV : V.IsVacuum) {O K G : Interval}
    (hO : O.hi - O.lo < 4) (hK : K.hi - K.lo < 4) (hG : G.hi - G.lo < 4) (h₁ : K.lo < O.lo)
    (h₂ : O.hi < K.hi) (hKG : V.algebra G hG ≤ (V.algebra K hK).commutant) :
    ∃ (ν : Type) (S : ν → (V.space →L[ℂ] HilbertTensor V.space V.space)), IsResolution S ∧
      ∀ a ∈ V.algebra O hO, ∀ b ∈ V.algebra G hG, ∀ k v,
        S k (a (b v)) = HilbertTensor.map a b (S k v) := by
  obtain ⟨f, hf, hfl, hfr⟩ := V.exists_rep_tensor_commutant hB hV V (M := V.algebra G hG)
    (L := O) (K := K) hO hK h₁ h₂ fun m hm x =>
      (mem_commutant_iff.1 (hKG hm) _ (V.act_mem_algebra K hK x)).symm
  let ρ : NormalStarAlgHom (B.alg O).alg (V.algebra O hO) :=
    IsNormalMap.toRange (V.act O hO) (V.act_normal O hO)
  obtain ⟨Φ, hΦ, hΦl, hΦr⟩ := ρ.exists_bijective_tensor
    ⟨fun a b h => hV.act_injective hB O hO (congrArg Subtype.val h),
      IsNormalMap.toRange_surjective _ _⟩
    (NormalStarAlgHom.id (V.algebra G hG)) Function.bijective_id
  obtain ⟨ν, S, hS, hSf⟩ := exists_resolution f hf Φ.rep Φ.isNormal
    (Subtype.val_injective.comp hΦ.1)
  refine ⟨ν, S, hS, fun a ha b hb k v => ?_⟩
  obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 ha
  have hl := DFunLike.congr_fun (hSf k (leftFactor _ x)) (b v)
  have hr := DFunLike.congr_fun (hSf k (rightFactor _ ⟨b, hb⟩)) v
  simp only [ContinuousLinearMap.comp_apply] at hl hr
  rw [hfl] at hl
  rw [hfr] at hr
  rw [hl, hr]
  show ((Φ (leftFactor _ x) : HilbertTensor V.space V.space →L[ℂ] HilbertTensor V.space V.space))
    ((Φ (rightFactor _ ⟨b, hb⟩) : HilbertTensor V.space V.space →L[ℂ] HilbertTensor V.space V.space)
      (S k v)) = _
  rw [hΦl, hΦr]
  show leftAmp (V.act O hO x) (rightAmp b (S k v)) = _
  rw [HilbertTensor.map_eq_mul]
  rfl

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Only countably many members of a resolution of a separable space are nonzero. -/
theorem IsResolution.countable_ne_zero {κ F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] [SeparableSpace H] {T : κ → (H →L[ℂ] F)}
    (hT : IsResolution T) : {k | T k ≠ 0}.Countable := by
  refine (Set.countable_iUnion fun n =>
    ((hT.hasSum_norm_sq (denseSeq H n)).summable.countable_support)).mono fun k hk => ?_
  simp only [Set.mem_iUnion, Function.mem_support]
  by_contra h
  push Not at h
  refine hk (ContinuousLinearMap.coeFn_injective (Continuous.ext_on (denseRange_denseSeq H)
    (T k).continuous continuous_zero ?_))
  rintro _ ⟨n, rfl⟩
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h n))

omit [CompleteSpace H] in
/-- A countable Hilbert sum of copies of a separable space is separable. -/
theorem separableSpace_lp {κ : Type} [Countable κ] [SeparableSpace H] :
    SeparableSpace (lp (fun _ : κ => H) 2) := by
  classical
  have h := (((Set.countable_range fun p : κ × ℕ =>
    (lp.single 2 p.1 (denseSeq H p.2) : lp (fun _ : κ => H) 2)).isSeparable).span (R := ℂ)).closure
  refine isSeparable_univ_iff.1 (h.mono fun v _ => ?_)
  let P := (Submodule.span ℂ (Set.range fun p : κ × ℕ =>
      (lp.single 2 p.1 (denseSeq H p.2) : lp (fun _ : κ => H) 2))).topologicalClosure
  have hP : v ∈ (P : Set (lp (fun _ : κ => H) 2)) := by
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
      (lp.hasSum_single (p := 2) (by norm_num) v) (.of_forall fun s => sum_mem fun i _ => ?_)
    have hc : Continuous fun x : H => (lp.single 2 i x : lp (fun _ : κ => H) 2) :=
      (lp.singleContinuousLinearMap ℂ (fun _ : κ => H) 2 i).continuous
    exact (denseRange_denseSeq H).induction_on (v i)
      ((Submodule.isClosed_topologicalClosure _).preimage hc) fun n =>
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(i, n), rfl⟩)
  exact hP

variable [SeparableSpace H] {Jw : Interval} (hw : Jw.hi - Jw.lo < 4)
  (π : (B.alg Jw).Elements →⋆ₐ[ℂ] (H →L[ℂ] H))

include hw in
set_option maxHeartbeats 800000 in
-- the Hilbert tensor products make the unification of instances slow
/-- **A window of the circle split off by an isometry.** -/
theorem exists_edge_isometry (hB : B.IsConformal) (hV : V.IsVacuum)
    (hπ : IsNormalMap fun x => π x) {O K A₀ G Jc : Interval} (hO : O.hi - O.lo < 4)
    (hK : K.hi - K.lo < 4) (hA : A₀.hi - A₀.lo < 4) (hG : G.hi - G.lo < 4)
    (hc : Jc.hi - Jc.lo < 4) (h₁ : K.lo < O.lo) (h₂ : O.hi < K.hi)
    (hKG : V.algebra G hG ≤ (V.algebra K hK).commutant) (hcl : Jc.lo = Jw.hi)
    (hch : Jc.hi = Jw.lo + 4) (hcO : V.algebra Jc hc ≤ V.algebra O hO)
    (iA : Interval.Emb A₀ Jw) (hiA : ∀ t, (iA t : ℝ) = t)
    (hAO : V.algebra A₀ hA ≤ V.algebra O hO)
    (iG : Interval.Emb G Jw) (hiG : ∀ t, (iG t : ℝ) = t) :
    ∃ (κ : Type) (_ : Countable κ)
      (W : H →ₗᵢ[ℂ] HilbertTensor (lp (fun _ : κ => H) 2) V.space),
      (∀ a : H →L[ℂ] H, (∀ x, a * π x = π x * a) →
        ∀ v, W (a v) = HilbertTensor.map (ampCLM a) 1 (W v)) ∧
      (∀ x v, W (π (B.map iA x) v) = HilbertTensor.map (ampCLM (π (B.map iA x))) 1 (W v)) ∧
      ∀ x v, W (π (B.map iG x) v) = HilbertTensor.map 1 (V.act G hG x) (W v) := by
  classical
  obtain ⟨α, T, hT, hTπ⟩ := exists_resolution π hπ (V.act Jw hw) (V.act_normal Jw hw)
    (hV.act_injective hB Jw hw)
  have hTv : ∀ p x v, T p (π x v) = V.act Jw hw x (T p v) := fun p x v =>
    DFunLike.congr_fun (hTπ p x) v
  have hent : ∀ (a : H →L[ℂ] H), (∀ x, a * π x = π x * a) → ∀ p q,
      T p ∘L a ∘L (T q).adjoint ∈ V.algebra O hO := fun a ha p q => by
    refine hcO ?_
    rw [← hV.commutant_algebra hB hw hc hcl hch]
    refine mem_commutant_iff.2 fun z hz => ?_
    obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hz
    refine ContinuousLinearMap.ext fun u => ?_
    have hadj : (T q).adjoint (V.act Jw hw x u) = π x ((T q).adjoint u) :=
      ext_inner_left ℂ fun w => by
        rw [ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.adjoint_inner_left (π x),
          ← ContinuousLinearMap.adjoint_inner_left (V.act Jw hw x),
          ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
          ← map_star, ← map_star, ← hTv, ContinuousLinearMap.adjoint_inner_right]
    show V.act Jw hw x (T p (a ((T q).adjoint u))) = T p (a ((T q).adjoint (V.act Jw hw x u)))
    rw [← hTv, hadj]
    exact congrArg (T p) (DFunLike.congr_fun (ha x) _).symm
  have hent₁ : ∀ p q, T p ∘L (T q).adjoint ∈ V.algebra O hO := fun p q =>
    hent 1 (fun x => by rw [one_mul, mul_one]) p q
  obtain ⟨ν, S, hS, hSab⟩ := exists_resolution_separated hB hV hO hK hG h₁ h₂ hKG
  have hSa : ∀ a ∈ V.algebra O hO, ∀ k v, S k (a v) = HilbertTensor.map a 1 (S k v) :=
    fun a ha k v => by simpa using hSab a ha 1 (one_mem _) k v
  let Wr : α → (HilbertTensor H V.space →L[ℂ] HilbertTensor V.space V.space) :=
    fun p => HilbertTensor.map (T p) (1 : V.space →L[ℂ] V.space)
  have hWr : IsResolution Wr := hT.tensor_left
  have hWadj : ∀ q, (Wr q).adjoint = HilbertTensor.map (T q).adjoint 1 := fun q => by
    rw [HilbertTensor.adjoint_map, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
  obtain ⟨T', hT', -, hint⟩ := hT.exists_transfer hWr hS fun p q k v => by
    rw [hWadj, ← ContinuousLinearMap.comp_apply, ← HilbertTensor.map_comp]
    exact (hSa _ (hent₁ p q) k v).symm
  have hleft : ∀ a : H →L[ℂ] H, (∀ p q, T p ∘L a ∘L (T q).adjoint ∈ V.algebra O hO) →
      ∀ k v, T' k (a v) = HilbertTensor.map a 1 (T' k v) := fun a ha k v =>
    hint a (HilbertTensor.map a 1) (fun p q k v => by
      rw [hWadj]
      show (Wr p ∘L HilbertTensor.map a 1 ∘L HilbertTensor.map (T q).adjoint 1) (S k v) = _
      rw [← HilbertTensor.map_comp, ← HilbertTensor.map_comp]
      exact (hSa _ (ha p q) k v).symm) k v
  have hright : ∀ x k v, T' k (π (B.map iG x) v) = HilbertTensor.map 1 (V.act G hG x) (T' k v) := by
    refine fun x k v => hint (π (B.map iG x)) (HilbertTensor.map 1 (V.act G hG x))
      (fun p q k v => ?_) k v
    rw [hWadj]
    show (Wr p ∘L HilbertTensor.map 1 (V.act G hG x) ∘L
      HilbertTensor.map (T q).adjoint 1) (S k v) = _
    rw [← HilbertTensor.map_comp, ← HilbertTensor.map_comp, hTv,
      V.act_incl hG hw iG hiG x]
    have hg := V.act_mem_algebra G hG x
    have hcm : ∀ u, V.act G hG x (T p ((T q).adjoint u)) =
        T p ((T q).adjoint (V.act G hG x u)) := fun u =>
      (DFunLike.congr_fun (mem_commutant_iff.1 (hKG hg) _ (Net.CircleRep.algebra_mono hO hK
        h₁.le h₂.le (hent₁ p q))) u).symm
    rw [hcm]
    show _ = S k ((T p ∘L (T q).adjoint) (V.act G hG x v))
    rw [hSab _ (hent₁ p q) _ hg]
    simp [ContinuousLinearMap.one_def]
  -- the nonzero members
  let κ := {k // T' k ≠ 0}
  have hκ : Countable κ := Set.countable_coe_iff.2 hT'.countable_ne_zero
  let s : κ → (H →L[ℂ] lp (fun _ : κ => H) 2) := fun k =>
    lp.singleContinuousLinearMap ℂ (fun _ : κ => H) 2 k
  have hss : ∀ i j : κ, ∀ u u', ⟪s i u, s j u'⟫_ℂ = if i = j then ⟪u, u'⟫_ℂ else 0 :=
    fun i j u u' => by
      show ⟪(lp.single 2 i u : lp (fun _ : κ => H) 2), lp.single 2 j u'⟫_ℂ = _
      rw [lp.inner_single_left]
      by_cases h : i = j
      · subst h
        rw [lp.single_apply_self, if_pos rfl]
      · rw [lp.single_apply_ne _ _ _ h, inner_zero_right, if_neg h]
  have hcomp : ∀ i j : κ, (s i).adjoint ∘L s j = if i = j then 1 else 0 := fun i j =>
    ContinuousLinearMap.ext fun u' => ext_inner_left ℂ fun u => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, hss]
      by_cases h : i = j
      · rw [if_pos h, if_pos h, one_apply_eq_self]
      · rw [if_neg h, if_neg h, zero_apply, inner_zero_right]
  let e : κ → (HilbertTensor H V.space →L[ℂ] HilbertTensor (lp (fun _ : κ => H) 2) V.space) :=
    fun k => HilbertTensor.map (s k) (1 : V.space →L[ℂ] V.space)
  have he : ∀ i j u u', ⟪e i u, e j u'⟫_ℂ = if i = j then ⟪u, u'⟫_ℂ else 0 := fun i j u u' => by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply]
    simp only [e, HilbertTensor.adjoint_map, ← HilbertTensor.map_comp, hcomp]
    by_cases h : i = j
    · simp [h, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
      rw [← ContinuousLinearMap.one_def, ← ContinuousLinearMap.one_def, HilbertTensor.map_one,
        one_apply_eq_self]
    · rw [if_neg h, if_neg h]
      have h0 : HilbertTensor.map (0 : H →L[ℂ] H)
          ((1 : V.space →L[ℂ] V.space).adjoint ∘L (1 : V.space →L[ℂ] V.space)) = 0 :=
        (congrArg (HilbertTensor.map · _) (zero_smul ℂ (0 : H →L[ℂ] H)).symm).trans
          ((HilbertTensor.map_smul_left 0 0 _).trans (zero_smul ℂ _))
      rw [h0, zero_apply, inner_zero_right]
  let E : κ → (HilbertTensor H V.space →ₗᵢ[ℂ] HilbertTensor (lp (fun _ : κ => H) 2) V.space) :=
    fun k => (e k).toLinearMap.isometryOfInner fun u u' => by
      show ⟪e k u, e k u'⟫_ℂ = _
      rw [he, if_pos rfl]
  have hE : OrthogonalFamily ℂ (fun _ : κ => HilbertTensor H V.space) E := fun i j hij u u' => by
    show ⟪e i u, e j u'⟫_ℂ = 0
    rw [he, if_neg hij]
  have hres : IsResolution fun k : κ => T' k := IsResolution.of_hasSum fun v => by
    refine (Subtype.coe_injective.hasSum_iff (f := fun k => ‖T' k v‖ ^ 2) fun k hk => ?_).2
      (hT'.hasSum_norm_sq v)
    have : T' k = 0 := by
      by_contra hne
      exact hk ⟨⟨k, hne⟩, rfl⟩
    rw [this, zero_apply, norm_zero, zero_pow two_ne_zero]
  obtain ⟨U, hU⟩ := hres.exists_isometry
  let W := hE.linearIsometry.comp U
  have hW : ∀ v, HasSum (fun k => e k (T' k v)) (W v) := fun v =>
    (hE.hasSum_linearIsometry (U v)).congr_fun fun k => congrArg (e k) (hU v k).symm
  have hmove : ∀ (a : H →L[ℂ] H) (b : H →L[ℂ] H) (c : V.space →L[ℂ] V.space)
      (bb : lp (fun _ : κ => H) 2 →L[ℂ] lp (fun _ : κ => H) 2),
      (∀ k u, bb (s k u) = s k (b u)) → (∀ k v, T' k (a v) = HilbertTensor.map b c (T' k v)) →
        ∀ v, W (a v) = HilbertTensor.map bb c (W v) := fun a b c bb hs h v => by
    refine (hW (a v)).unique (((hW v).mapL (HilbertTensor.map bb c)).congr_fun fun k => ?_)
    rw [h]
    show (HilbertTensor.map (s k) 1 ∘L HilbertTensor.map b c) _ =
      (HilbertTensor.map bb c ∘L HilbertTensor.map (s k) 1) _
    rw [← HilbertTensor.map_comp, ← HilbertTensor.map_comp]
    have e1 : bb ∘L s k = s k ∘L b := ContinuousLinearMap.ext (hs k)
    rw [e1]
    rfl
  refine ⟨κ, hκ, W, fun a ha => hmove a a 1 (ampCLM a)
      (fun k u => Bicommutant.ampCLM_single a k u) (hleft a (hent a ha)),
    fun x => hmove _ _ 1 (ampCLM (π (B.map iA x)))
      (fun k u => Bicommutant.ampCLM_single _ k u) (hleft _ fun p q => ?_),
    fun x => hmove _ 1 _ 1 (fun k u => rfl) (hright x)⟩
  have : T p ∘L π (B.map iA x) ∘L (T q).adjoint =
      V.act A₀ hA x * (T p ∘L (T q).adjoint) := ContinuousLinearMap.ext fun u => by
    show T p (π (B.map iA x) ((T q).adjoint u)) = V.act A₀ hA x (T p ((T q).adjoint u))
    rw [hTv, V.act_incl hA hw iA hiA x]
  rw [this]
  exact mul_mem (hAO (V.act_mem_algebra A₀ hA x)) (hent₁ p q)

end FieldTheoryResults.ConformalNets
