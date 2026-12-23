/-
The Hodge star is the isometry that the wedge product characterises.
-/
import Canon.Lemmas.Manifold.CechDeRham.WedgeTwo
import Canon.Lemmas.Manifold.HodgeStarOrthonormal
import Mathlib.Data.Fintype.CardEmbedding

/-!
# The Hodge star by its defining property

The source characterises the Hodge star on the forms of an oriented Euclidean space as the isometry
with `α ∧ ⋆β = ⟨α, β⟩ vol`.  The library defines it by a contraction with the volume form.  Here the
two are shown to agree, in every dimension and every degree, on an oriented inner product space and
on an oriented Riemannian manifold.

## Main results

* `Checks.HodgeStar.wedge_hodgeStar`: `α ∧ ⋆β = ⟨α, β⟩ vol`.
* `Checks.HodgeStar.formInner_hodgeStar`: the Hodge star is an isometry.
* `Checks.HodgeStar.eq_hodgeStar_iff`: it is the only map with the first property.
* `Checks.HodgeStar.eq_manifoldHodgeStar_iff`: the same on an oriented Riemannian manifold.
-/

open Module Manifold
open scoped RealInnerProductSpace Manifold ContDiff Bundle

set_option maxSynthPendingDepth 3

noncomputable section

namespace Checks.HodgeStar

/-- Every injective choice of `p` of the `p + q` letters is the beginning of `q!` permutations. -/
theorem sum_perm_comp_inl {p q m : ℕ} (s : Fin p ⊕ Fin q ≃ Fin m) (G : (Fin p → Fin m) → ℝ)
    (hG : ∀ f, ¬ Function.Injective f → G f = 0) :
    ∑ σ : Equiv.Perm (Fin m), G (σ ∘ s ∘ Sum.inl) = q.factorial * ∑ f, G f := by
  classical
  let e : Equiv.Perm (Fin m) ≃ Σ f : Fin p ↪ Fin m, Fin q ↪ ↥(Set.range f)ᶜ :=
    (Equiv.embeddingEquivOfFinite (Fin m)).symm.trans
      ((Equiv.embeddingCongr s.symm (Equiv.refl _)).trans
        Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted)
  have he : ∀ σ, ((e σ).1 : Fin p → Fin m) = σ ∘ s ∘ Sum.inl := fun σ => by
    funext i
    simp [e, Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted]
    rfl
  have hm : m - p = q := by
    have := Fintype.card_congr s
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  calc ∑ σ : Equiv.Perm (Fin m), G (σ ∘ s ∘ Sum.inl)
      = ∑ σ, (fun x : Σ f : Fin p ↪ Fin m, Fin q ↪ ↥(Set.range f)ᶜ => G x.1) (e σ) :=
        Finset.sum_congr rfl fun σ _ => congrArg G (he σ).symm
    _ = ∑ f : Fin p ↪ Fin m, q.factorial * G f := by
        rw [e.sum_comp (fun x => G x.1), Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun f _ => ?_
        show ∑ _y : Fin q ↪ ↥(Set.range f)ᶜ, G f = _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_compl_set,
          Set.card_range_of_injective f.injective, Fintype.card_fin, Fintype.card_fin,
          Fintype.card_fin, hm, Nat.descFactorial_self, nsmul_eq_mul]
    _ = q.factorial * ∑ f, G f := by
        rw [← Finset.mul_sum]
        congr 1
        exact Fintype.sum_of_injective (fun f : Fin p ↪ Fin m => (f : Fin p → Fin m))
          DFunLike.coe_injective _ _ (fun f hf => hG f fun hi => hf ⟨⟨f, hi⟩, rfl⟩) fun f => rfl

/-- The sign of a permutation squares to one. -/
theorem sign_mul_sign {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

variable {k l : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Two forms of top degree with the same value on a basis are equal. -/
theorem eq_of_apply_basis {m : ℕ} (b : Basis (Fin m) ℝ W) {α β : W [⋀^Fin m]→L[ℝ] ℝ}
    (h : α b = β b) : α = β := by
  refine ContinuousAlternatingMap.toAlternatingMap_injective ?_
  rw [α.toAlternatingMap.eq_smul_basis_det b, β.toAlternatingMap.eq_smul_basis_det b]
  exact congrArg (· • b.det) h

section Inner

variable [FiniteDimensional ℝ W]

/-- The inner product of two forms of degree `k`: the forms `e^{i₁} ∧ … ∧ e^{iₖ}` with
`i₁ < … < iₖ` of an orthonormal basis are orthonormal for it.  Written as a sum over all tuples of
indices, each set of indices appears `k!` times. -/
def formInner (α β : W [⋀^Fin k]→L[ℝ] ℝ) : ℝ :=
  (k.factorial : ℝ)⁻¹ * ∑ f : Fin k → Fin (finrank ℝ W),
    α (stdOrthonormalBasis ℝ W ∘ f) * β (stdOrthonormalBasis ℝ W ∘ f)

/-- The inner product may be computed in any orthonormal basis. -/
theorem formInner_eq {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ W)
    (α β : W [⋀^Fin k]→L[ℝ] ℝ) :
    formInner α β = (k.factorial : ℝ)⁻¹ * ∑ f : Fin k → ι, α (e ∘ f) * β (e ∘ f) :=
  congrArg _ ((stdOrthonormalBasis ℝ W).sum_smul_comp_eq e α.toAlternatingMap.toMultilinearMap
    β.toAlternatingMap.toMultilinearMap)

/-- The inner product is positive definite. -/
theorem eq_zero_of_formInner_self {α : W [⋀^Fin k]→L[ℝ] ℝ} (h : formInner α α = 0) : α = 0 := by
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun f _ => mul_self_nonneg _).1
    ((mul_eq_zero.1 h).resolve_left (inv_ne_zero (Nat.cast_ne_zero.2 k.factorial_ne_zero)))
  refine ContinuousAlternatingMap.toAlternatingMap_injective
    ((stdOrthonormalBasis ℝ W).toBasis.ext_alternating fun v _ => ?_)
  simpa [Function.comp_def] using h0 v (Finset.mem_univ v)

/-- The inner product as a sum over the orderings of an orthonormal basis. -/
theorem formInner_eq_sum_perm {p q m : ℕ} (s : Fin p ⊕ Fin q ≃ Fin m)
    (b : OrthonormalBasis (Fin m) ℝ W) (α β : W [⋀^Fin p]→L[ℝ] ℝ) :
    formInner α β = ((p.factorial : ℝ) * q.factorial)⁻¹ * ∑ σ : Equiv.Perm (Fin m),
      α (b ∘ σ ∘ s ∘ Sum.inl) * β (b ∘ σ ∘ s ∘ Sum.inl) := by
  have h := sum_perm_comp_inl s (fun f => α (b ∘ f) * β (b ∘ f)) fun f hf => by
    rw [show α (b ∘ f) = 0 from α.toAlternatingMap.map_eq_zero_of_not_injective _
      fun hc => hf hc.of_comp, zero_mul]
  rw [formInner_eq b, h, mul_inv, mul_assoc,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 q.factorial_ne_zero)]

end Inner

variable [FiniteDimensional ℝ W] {n : ℕ} [Fact (finrank ℝ W = n)] (o : Orientation ℝ W (Fin n))

omit [FiniteDimensional ℝ W] in
/-- The volume of an orthonormal basis is one or minus one. -/
theorem volumeForm_mul_self (h : k + l = n) (b : OrthonormalBasis (Fin (k + l)) ℝ W) :
    o.volumeForm (b ∘ Fin.cast h.symm) * o.volumeForm (b ∘ Fin.cast h.symm) = 1 := by
  subst h
  rw [← sq, ← sq_abs]
  exact (congrArg (· ^ 2) (o.abs_volumeForm_apply_of_orthonormal b)).trans (one_pow 2)

/-- The star on the last vectors of a permuted orthonormal basis. -/
theorem hodgeStar_comp_natAdd (h : k + l = n) (b : OrthonormalBasis (Fin (k + l)) ℝ W)
    (β : W [⋀^Fin k]→L[ℝ] ℝ) (σ : Equiv.Perm (Fin (k + l))) :
    o.hodgeStar l β (b ∘ σ ∘ Fin.natAdd k) = ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      (o.volumeForm (b ∘ Fin.cast h.symm) * β (b ∘ σ ∘ Fin.castAdd l)) := by
  subst h
  have h1 := o.hodgeStar_apply_natAdd rfl (b.reindex σ.symm) β
  have h2 : (b.reindex σ.symm : Fin (k + l) → W) = b ∘ σ := by
    ext i
    simp
  rw [h2] at h1
  refine h1.trans ?_
  rw [show (b ∘ σ) ∘ Fin.cast (rfl : k + l = k + l).symm = b ∘ σ from rfl, o.volumeForm.map_perm,
    Units.smul_def, zsmul_eq_mul, smul_eq_mul, mul_assoc]
  rfl

/-- The star on the first vectors of a permuted orthonormal basis, up to a common factor. -/
theorem exists_hodgeStar_comp_castAdd (h : k + l = n) (b : OrthonormalBasis (Fin (k + l)) ℝ W) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ (γ : W [⋀^Fin l]→L[ℝ] ℝ) (σ : Equiv.Perm (Fin (k + l))),
      o.hodgeStar k γ (b ∘ σ ∘ Fin.castAdd l) = ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (c * γ (b ∘ σ ∘ Fin.natAdd k)) := by
  have hb := volumeForm_mul_self o h b
  subst h
  let τ : Equiv.Perm (Fin (k + l)) := (finCongr (Nat.add_comm k l)).trans finAddFlip
  refine ⟨((Equiv.Perm.sign τ : ℤ) : ℝ) * o.volumeForm b, fun h0 => ?_, fun γ σ => ?_⟩
  · have h1 : (((Equiv.Perm.sign τ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
        (o.volumeForm b * o.volumeForm b) = 1 := by
      rw [sign_mul_sign, one_mul]
      exact hb
    rw [mul_mul_mul_comm, h0, mul_zero] at h1
    exact zero_ne_one h1
  · have h1 := o.hodgeStar_apply_natAdd (k := l) (l := k) (Nat.add_comm l k)
      (b.reindex (finAddFlip.trans σ).symm) γ
    have h2 : (b.reindex (finAddFlip.trans σ).symm : Fin (l + k) → W) = b ∘ σ ∘ finAddFlip := by
      ext i
      simp
    have h3 : (b ∘ σ ∘ finAddFlip) ∘ Fin.natAdd l = b ∘ σ ∘ Fin.castAdd l := by
      funext i
      simp
    have h4 : (b ∘ σ ∘ finAddFlip) ∘ Fin.castAdd k = b ∘ σ ∘ Fin.natAdd k := by
      funext i
      simp
    have h5 : (b ∘ σ ∘ finAddFlip) ∘ Fin.cast (Nat.add_comm l k).symm = (b ∘ σ) ∘ τ := rfl
    rw [h2, h3, h4, h5, o.volumeForm.map_perm, o.volumeForm.map_perm] at h1
    refine h1.trans ?_
    simp only [Units.smul_def, zsmul_eq_mul, smul_eq_mul]
    ring

/-- An orthonormal basis numbered by the degrees of a form and of its star. -/
theorem exists_orthonormalBasis (h : k + l = n) :
    Nonempty (OrthonormalBasis (Fin (k + l)) ℝ W) :=
  ⟨(stdOrthonormalBasis ℝ W).reindex (finCongr ((Fact.out : finrank ℝ W = n).trans h.symm))⟩

/-- **The defining property of the Hodge star**: `α ∧ ⋆β = ⟨α, β⟩ vol`. -/
theorem wedge_hodgeStar (h : k + l = n) (α β : W [⋀^Fin k]→L[ℝ] ℝ) :
    wedgeAt α (o.hodgeStar l β) = formInner α β • o.volumeFormL h := by
  obtain ⟨b⟩ := exists_orthonormalBasis (W := W) h
  refine eq_of_apply_basis b.toBasis ?_
  rw [b.coe_toBasis, CechDeRham.wedgeAt_apply, formInner_eq_sum_perm finSumFinEquiv b]
  show _ = _ * _ * o.volumeForm (b ∘ Fin.cast h.symm)
  rw [mul_assoc, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
  rw [hodgeStar_comp_natAdd o h]
  show _ = α (b ∘ σ ∘ Fin.castAdd l) * β (b ∘ σ ∘ Fin.castAdd l) * _
  linear_combination (o.volumeForm (b ∘ Fin.cast h.symm) *
    (α (b ∘ σ ∘ Fin.castAdd l) * β (b ∘ σ ∘ Fin.castAdd l))) * sign_mul_sign σ

/-- **The Hodge star is an isometry.** -/
theorem formInner_hodgeStar (h : k + l = n) (α β : W [⋀^Fin k]→L[ℝ] ℝ) :
    formInner (o.hodgeStar l α) (o.hodgeStar l β) = formInner α β := by
  obtain ⟨b⟩ := exists_orthonormalBasis (W := W) h
  rw [formInner_eq_sum_perm finSumFinEquiv b,
    formInner_eq_sum_perm ((Equiv.sumComm (Fin l) (Fin k)).trans finSumFinEquiv) b,
    mul_comm (l.factorial : ℝ)]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
  have h1 : ∀ γ : W [⋀^Fin k]→L[ℝ] ℝ, o.hodgeStar l γ
      (b ∘ σ ∘ (Equiv.sumComm (Fin l) (Fin k)).trans finSumFinEquiv ∘ Sum.inl) = _ :=
    fun γ => hodgeStar_comp_natAdd o h b γ σ
  rw [h1, h1]
  show _ = α (b ∘ σ ∘ Fin.castAdd l) * β (b ∘ σ ∘ Fin.castAdd l)
  linear_combination (o.volumeForm (b ∘ Fin.cast h.symm) * o.volumeForm (b ∘ Fin.cast h.symm) *
      (α (b ∘ σ ∘ Fin.castAdd l) * β (b ∘ σ ∘ Fin.castAdd l))) * sign_mul_sign σ +
    (α (b ∘ σ ∘ Fin.castAdd l) * β (b ∘ σ ∘ Fin.castAdd l)) * volumeForm_mul_self o h b

/-- A form whose product with every form of complementary degree is zero is zero. -/
theorem eq_zero_of_forall_wedge (h : k + l = n) {γ : W [⋀^Fin l]→L[ℝ] ℝ}
    (hγ : ∀ α : W [⋀^Fin k]→L[ℝ] ℝ, wedgeAt α γ = 0) : γ = 0 := by
  obtain ⟨b⟩ := exists_orthonormalBasis (W := W) h
  let o : Orientation ℝ W (Fin n) :=
    (b.toBasis.reindex (finCongr h)).orientation
  obtain ⟨c, hc, h1⟩ := exists_hodgeStar_comp_castAdd o h b
  refine eq_zero_of_formInner_self ((mul_eq_zero.1 (?_ : c * formInner γ γ = 0)).resolve_left hc)
  have h2 := congrArg (fun w : W [⋀^Fin (k + l)]→L[ℝ] ℝ => w b) (hγ (o.hodgeStar k γ))
  refine Eq.trans ?_ h2
  rw [formInner_eq_sum_perm ((Equiv.sumComm (Fin l) (Fin k)).trans finSumFinEquiv) b]
  show _ = wedgeAt (o.hodgeStar k γ) γ b
  rw [CechDeRham.wedgeAt_apply, mul_left_comm, Finset.mul_sum, mul_comm (l.factorial : ℝ)]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
  rw [h1]
  show c * (γ (b ∘ σ ∘ Fin.natAdd k) * γ (b ∘ σ ∘ Fin.natAdd k)) = _
  linear_combination -(c * γ (b ∘ σ ∘ Fin.natAdd k) * γ (b ∘ σ ∘ Fin.natAdd k)) * sign_mul_sign σ

/-- **The Hodge star is characterised by its defining property**: `⋆β` is the only form `γ` with
`α ∧ γ = ⟨α, β⟩ vol` for every `α`. -/
theorem eq_hodgeStar_iff (h : k + l = n) (β : W [⋀^Fin k]→L[ℝ] ℝ) (γ : W [⋀^Fin l]→L[ℝ] ℝ) :
    γ = o.hodgeStar l β ↔
      ∀ α : W [⋀^Fin k]→L[ℝ] ℝ, wedgeAt α γ = formInner α β • o.volumeFormL h := by
  refine ⟨fun hγ α => hγ ▸ wedge_hodgeStar o h α β, fun hγ => ?_⟩
  refine sub_eq_zero.1 (eq_zero_of_forall_wedge (k := k) h fun α => ?_)
  have h1 := CechDeRham.wedgeAt_add_right α (γ - o.hodgeStar l β) (o.hodgeStar l β)
  rw [sub_add_cancel, hγ α, wedge_hodgeStar o h] at h1
  exact right_eq_add.1 h1

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
  (o : Manifold.Orientation I M)

/-- **On an oriented Riemannian manifold** `⋆β` is the only form `γ` such that `α ∧ γ` has, for
every `α`, the value `⟨α, β⟩` on the positively oriented orthonormal bases of the tangent spaces.
Here `⟨α, β⟩` is the sum over the increasing tuples of indices, written over all tuples. -/
theorem eq_manifoldHodgeStar_iff [Nontrivial E] (h : k + l = finrank ℝ E)
    (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
    (γ : (x : M) → TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) :
    γ = Manifold.hodgeStar g o l β ↔
      ∀ (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (x : M)
        (b : Basis (Fin (k + l)) ℝ (TangentSpace I x)),
        (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) →
          (b.reindex (finCongr h)).orientation = o.toFun x →
            wedgeForms α γ x b =
              (k.factorial : ℝ)⁻¹ * ∑ f : Fin k → Fin (k + l), α x (b ∘ f) * β x (b ∘ f) := by
  classical
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have hf : ∀ x : M, Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := fun x => ⟨rfl⟩
  have hd : ∀ x : M, FiniteDimensional ℝ (TangentSpace I x) :=
    fun x => inferInstanceAs (FiniteDimensional ℝ E)
  -- the product of the two forms at a point, for the metric there
  have hw : ∀ (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (x : M)
      (v : Fin (k + l) → TangentSpace I x), wedgeForms α γ x v = wedgeAt (α x) (γ x) v :=
    fun α x v => (CechDeRham.wedgeAt_apply (E := E) (α x) (γ x) v).trans
      (CechDeRham.wedgeAt_apply (α x) (γ x) v).symm
  have hv : ∀ (x : M) (b : OrthonormalBasis (Fin (k + l)) ℝ (TangentSpace I x)),
      (b.toBasis.reindex (finCongr h)).orientation = o.toFun x →
        (o.toFun x).volumeFormL h b = 1 := fun x b hb => by
    have h1 : (b.reindex (finCongr h)).toBasis = b.toBasis.reindex (finCongr h) :=
      b.reindex_toBasis _
    have h2 := (o.toFun x).volumeForm_robust (b.reindex (finCongr h)) (h1 ▸ hb)
    have h3 : (b.reindex (finCongr h) : Fin (finrank ℝ E) → TangentSpace I x) =
        b ∘ Fin.cast h.symm := by
      ext i
      simp
    show (o.toFun x).volumeForm (b ∘ Fin.cast h.symm) = 1
    rw [h2, ← h3, ← OrthonormalBasis.coe_toBasis, Basis.det_self]
  constructor
  · rintro hγ α x b hb ho
    have hon : Orthonormal ℝ b := orthonormal_iff_ite.mpr hb
    have h1 := congrArg (fun w : TangentSpace I x [⋀^Fin (k + l)]→L[ℝ] ℝ =>
        w (b.toOrthonormalBasis hon))
      ((eq_hodgeStar_iff (o.toFun x) h (β x) (γ x)).1 (congrFun hγ x) (α x))
    have h2 := hv x (b.toOrthonormalBasis hon) (by simpa using ho)
    rw [hw, ← b.coe_toOrthonormalBasis hon]
    refine h1.trans ?_
    show formInner (α x) (β x) * (o.toFun x).volumeFormL h (b.toOrthonormalBasis hon) = _
    rw [h2, mul_one, formInner_eq (b.toOrthonormalBasis hon)]
  · intro hγ
    funext x
    refine (eq_hodgeStar_iff (o.toFun x) h (β x) (γ x)).2 fun α => ?_
    have : NeZero (finrank ℝ E) := ⟨finrank_pos.ne'⟩
    let e : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) :=
      ((stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
        (finCongr (show finrank ℝ (TangentSpace I x) = finrank ℝ E from rfl))).adjustToOrientation
          (o.toFun x)
    let b : OrthonormalBasis (Fin (k + l)) ℝ (TangentSpace I x) := e.reindex (finCongr h.symm)
    have hb : (b.toBasis.reindex (finCongr h)).orientation = o.toFun x := by
      have h1 : b.toBasis.reindex (finCongr h) = e.toBasis :=
        Basis.eq_of_apply_eq fun i => by simp [b]
      rw [h1]
      exact OrthonormalBasis.orientation_adjustToOrientation _ _
    refine eq_of_apply_basis b.toBasis ?_
    have h1 := hγ (Function.update (fun _ => 0) x α) x b.toBasis
      (fun i j => by
        rw [b.coe_toBasis]
        exact OrthonormalBasis.inner_eq_ite b i j) hb
    rw [hw, Function.update_self] at h1
    refine h1.trans ?_
    rw [b.coe_toBasis]
    show _ = formInner α (β x) * (o.toFun x).volumeFormL h b
    rw [hv x b hb, mul_one, formInner_eq b]

end Manifold

end Checks.HodgeStar
