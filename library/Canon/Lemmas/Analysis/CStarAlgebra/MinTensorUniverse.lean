import Canon.Lemmas.Analysis.CStarAlgebra.MinTensorDegenerate
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The spatial norm and representations in other universes

The spatial norm of an element of the algebraic tensor product of two C*-algebras is computed with
representations on Hilbert spaces in the universe of the algebras.  A pair of representations on
Hilbert spaces in any universes gives the same norms as such a pair: the vectors that nearly attain
the norms form a small family, and the closed invariant subspace that a small family generates is
small.

## Main results

* `NonUnitalStarAlgHom.exists_rep_forall_mem_range`: small invariant subspaces.
* `CStarRepPair.exists_norm_tensorHom_eq_tensorOperator`: the pair with the same norms.
* `CStarSeminorm.norm_tensorOperator_le`: the spatial norm bounds the norms of all pairs.
-/

noncomputable section

open scoped TensorProduct InnerProductSpace lp

universe u v w

section

variable {A : Type u} [CStarAlgebra A] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A Hilbert space whose points form a small type is isometric to one in the given universe. -/
theorem InnerProductSpace.exists_linearIsometryEquiv_of_small [CompleteSpace H] [Small.{u} H] :
    ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V) (_ : CompleteSpace V),
      Nonempty (V ≃ₗᵢ[ℂ] H) := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℂ H
  have hv : Orthonormal ℂ fun i : Shrink.{u} w => b ((equivShrink w).symm i) :=
    b.orthonormal.comp _ (equivShrink w).symm.injective
  refine ⟨ℓ²(Shrink.{u} w, ℂ), inferInstance, inferInstance, inferInstance,
    ⟨(HilbertBasis.mk hv ?_).repr.symm⟩⟩
  rw [show (Set.range fun i : Shrink.{u} w => b ((equivShrink w).symm i)) = Set.range b from
    (equivShrink w).symm.surjective.range_comp b, b.dense_span]

/-- The closed subspace spanned by a small family is small. -/
theorem Submodule.small_topologicalClosure_span_range {J : Type u} (s : J → H) :
    Small.{u} (Submodule.span ℂ (Set.range s)).topologicalClosure := by
  have hR : Small.{u} (Submodule.span ℂ (Set.range s)) := by
    rw [← Finsupp.range_linearCombination]
    exact small_range (Finsupp.linearCombination ℂ s)
  have h (x : (Submodule.span ℂ (Set.range s)).topologicalClosure) :
      ∃ f : ℕ → Submodule.span ℂ (Set.range s),
        Filter.Tendsto (fun n => (f n : H)) Filter.atTop (nhds x) := by
    obtain ⟨f, hf, hx⟩ := mem_closure_iff_seq_limit.1 x.2
    exact ⟨fun n => ⟨f n, hf n⟩, hx⟩
  choose f hf using h
  exact small_of_injective (f := f) fun x y hxy =>
    Subtype.ext (tendsto_nhds_unique (hf x) (hxy ▸ hf y))

/-- A representation on a Hilbert space in any universe restricts to a closed invariant subspace
that contains a given family of vectors and is isometric to a Hilbert space in the universe of the
algebra. -/
theorem NonUnitalStarAlgHom.exists_rep_forall_mem_range [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {J : Type u} (s : J → H) :
    ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V) (_ : CompleteSpace V)
      (σ : A →⋆ₙₐ[ℂ] (V →L[ℂ] V)) (i : V →ₗᵢ[ℂ] H), (∀ a v, i (σ a v) = π a (i v)) ∧
      ∀ j, s j ∈ Set.range i := by
  let t : J ⊕ A × J → H := Sum.elim s fun p => π p.1 (s p.2)
  let W : Submodule ℂ H := (Submodule.span ℂ (Set.range t)).topologicalClosure
  have hsmall : Small.{u} W := Submodule.small_topologicalClosure_span_range t
  have hcomplete : CompleteSpace W :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hspan (a : A) : ∀ x ∈ Submodule.span ℂ (Set.range t), π a x ∈
      Submodule.span ℂ (Set.range t) := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j | ⟨b, j⟩, rfl⟩ := hx
      · exact Submodule.subset_span ⟨.inr (a, j), rfl⟩
      · refine Submodule.subset_span ⟨.inr (a * b, j), ?_⟩
        change π (a * b) (s j) = π a (π b (s j))
        rw [map_mul]; rfl
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  have hW (a : A) (x : W) : π a x ∈ W :=
    map_mem_closure (π a).continuous x.2 (hspan a)
  let ρ : A →⋆ₙₐ[ℂ] (W →L[ℂ] W) :=
    { toFun := fun a => ((π a).comp W.subtypeL).codRestrict W fun v => hW a v
      map_smul' := fun c a => ContinuousLinearMap.ext fun v => Subtype.ext (by
        change π (c • a) v = c • π a v
        rw [map_smul]; rfl)
      map_zero' := ContinuousLinearMap.ext fun v => Subtype.ext (by
        change π 0 v = 0
        rw [map_zero]; rfl)
      map_add' := fun a b => ContinuousLinearMap.ext fun v => Subtype.ext (by
        change π (a + b) v = π a v + π b v
        rw [map_add]; rfl)
      map_mul' := fun a b => ContinuousLinearMap.ext fun v => Subtype.ext (by
        change π (a * b) v = π a (π b v)
        rw [map_mul]; rfl)
      map_star' := fun a => by
        refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun v w => ?_
        change ⟪π (star a) v, (w : H)⟫_ℂ = ⟪(v : H), π a w⟫_ℂ
        rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left] }
  obtain ⟨V, _, _, _, ⟨e⟩⟩ := InnerProductSpace.exists_linearIsometryEquiv_of_small.{u} (H := W)
  refine ⟨V, inferInstance, inferInstance, inferInstance,
    (e.symm.conjStarAlgEquiv : (W →L[ℂ] W) →⋆ₙₐ[ℂ] (V →L[ℂ] V)).comp ρ,
    W.subtypeₗᵢ.comp e.toLinearIsometry, fun a v => ?_, fun j => ?_⟩
  · change ((e (e.symm (ρ a (e v))) : W) : H) = π a (e v)
    rw [e.apply_symm_apply]; rfl
  · have hj : s j ∈ W := subset_closure (Submodule.subset_span ⟨.inl j, rfl⟩)
    exact ⟨e.symm ⟨s j, hj⟩, by
      change ((e (e.symm ⟨s j, hj⟩) : W) : H) = s j
      rw [e.apply_symm_apply]⟩

end

variable {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] {H : Type v} {K : Type w}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A pair of representations on Hilbert spaces in any universes gives the same norms as a pair of
unital representations on Hilbert spaces in the universe of the algebras. -/
theorem CStarRepPair.exists_norm_tensorHom_eq_tensorOperator (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) :
    ∃ P : CStarRepPair A B, ∀ x, ‖P.tensorHom x‖ = ‖π.tensorOperator ρ x‖ := by
  have hz (p : {p : A ⊗[ℂ] B × ℝ // 0 ≤ p.2 ∧ p.2 < ‖π.tensorOperator ρ p.1‖}) :
      ∃ (n : ℕ) (h : Fin n → H) (k : Fin n → K), p.1.2 * ‖∑ l, h l ⊗ₜ[ℂ] k l‖ <
        ‖π.tensorOperator ρ p.1.1 (∑ l, h l ⊗ₜ k l)‖ := by
    obtain ⟨z, hz⟩ := (π.tensorOperator ρ p.1.1).exists_mul_lt_of_lt_opNorm p.2.1 p.2.2
    obtain ⟨n, h, k, rfl⟩ := TensorProduct.exists_sum_tmul_eq z
    exact ⟨n, h, k, hz⟩
  choose n h k hz using hz
  obtain ⟨V, _, _, _, σ, i, hi, hs⟩ := π.exists_rep_forall_mem_range (J := Σ p, Fin (n p))
    fun q => h q.1 q.2
  obtain ⟨W, _, _, _, τ, j, hj, ht⟩ := ρ.exists_rep_forall_mem_range (J := Σ p, Fin (n p))
    fun q => k q.1 q.2
  have hij (x : A ⊗[ℂ] B) (z : V ⊗[ℂ] W) : π.tensorOperator ρ x (TensorProduct.mapIsometry i j z) =
      TensorProduct.mapIsometry i j (σ.tensorOperator τ x z) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, add_apply, add_apply, map_add, hx, hy]
    | tmul a b =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
      | tmul v w => simp [NonUnitalStarAlgHom.tensorOperator_tmul, hi, hj]
  obtain ⟨P, hP⟩ := CStarRepPair.exists_norm_tensorHom_eq σ τ
  refine ⟨P, fun x => (hP x).trans
    (le_antisymm ?_ (le_of_forall_lt_imp_le_of_dense fun c hc => ?_))⟩
  · refine (σ.tensorOperator τ x).opNorm_le_bound (π.tensorOperator ρ x).opNorm_nonneg fun z => ?_
    rw [← (TensorProduct.mapIsometry i j).norm_map (σ.tensorOperator τ x z), ← hij,
      ← (TensorProduct.mapIsometry i j).norm_map z]
    exact (π.tensorOperator ρ x).le_opNorm _
  · rcases lt_or_ge c 0 with h0 | h0
    · exact h0.le.trans (σ.tensorOperator τ x).opNorm_nonneg
    let p : {p : A ⊗[ℂ] B × ℝ // 0 ≤ p.2 ∧ p.2 < ‖π.tensorOperator ρ p.1‖} := ⟨(x, c), h0, hc⟩
    choose v hv using fun l => hs ⟨p, l⟩
    choose w hw using fun l => ht ⟨p, l⟩
    have e : ∑ l, h p l ⊗ₜ[ℂ] k p l = TensorProduct.mapIsometry i j (∑ l, v l ⊗ₜ w l) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← show i (v l) = h p l from hv l, ← show j (w l) = k p l from hw l]
      simp
    have h1 := hz p
    rw [e, hij, LinearIsometry.norm_map, LinearIsometry.norm_map] at h1
    exact (lt_of_mul_lt_mul_right (h1.trans_le ((σ.tensorOperator τ x).le_opNorm _))
      (norm_nonneg _)).le

/-- The spatial norm of an element is at least its norm in any pair of representations, on Hilbert
spaces in any universes. -/
theorem CStarSeminorm.norm_tensorOperator_le (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (ρ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (x : A ⊗[ℂ] B) :
    ‖π.tensorOperator ρ x‖ ≤ CStarSeminorm.spatial A B x := by
  obtain ⟨P, hP⟩ := CStarRepPair.exists_norm_tensorHom_eq_tensorOperator π ρ
  exact (hP x).symm.trans_le (P.norm_le_iSup x)
