/-
An open-closed topological field theory with an odd boundary metric.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.Metric
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.States
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.Union
import Canon.Lemmas.ComplementaryLemmas.OpenClosedTFT.JoinedStates

/-!
# An open-closed theory with an odd boundary metric

The states of every open string form the Clifford algebra with the basis `1`, `ξ` and `ξ * ξ = 1`,
and the closed string has one state up to a factor. The product of a surface has the amplitude of
the surface as its kernel, which is determined up to its sign.

## Main definitions and results

* `ComplementaryLemmas.Clifford.product`: the product of a surface.
* `ComplementaryLemmas.Clifford.hasOddMetric_product`: a topological metric is odd.
* `ComplementaryLemmas.Clifford.cliffordTheory`: the theory.
-/

open Finset TensorProduct
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.Clifford

open OpenClosedTopologicalFieldTheory OpenClosedBorderedSurface _root_.OpenClosedTFT
open ComplementaryLemmas.OpenClosedTFT

variable {L : Type*} {m n m₁ m₂ n₁ n₂ : ℕ}

section Join

/-- The parities of the basis states of two lists of strings, one after the other. -/
def joinParity (a₁ : Fin m₁ → Option (L × L)) (a₂ : Fin m₂ → Option (L × L)) :
    (∀ i, Parity (a₁ i)) × (∀ i, Parity (a₂ i)) ≃
      ∀ i, Parity (Sum.elim a₁ a₂ (finSumFinEquiv.symm i)) :=
  (Equiv.sumPiEquivProdPi fun s => Parity (Sum.elim a₁ a₂ s)).symm.trans
    (Equiv.piCongrLeft' _ finSumFinEquiv)

variable (a₁ : Fin m₁ → Option (L × L)) (a₂ : Fin m₂ → Option (L × L))

theorem joinTensors_stateBasis (d₁ : ∀ i, Parity (a₁ i)) (d₂ : ∀ i, Parity (a₂ i)) :
    joinTensors States a₁ a₂ (stateBasis a₁ d₁ ⊗ₜ[ℂ] stateBasis a₂ d₂) =
      stateBasis (fun i => Sum.elim a₁ a₂ (finSumFinEquiv.symm i)) (joinParity a₁ a₂ (d₁, d₂)) := by
  have h : ∀ s : Fin m₁ ⊕ Fin m₂, (Sum.rec (fun i => Pi.single (d₁ i) 1)
      (fun i => Pi.single (d₂ i) 1) s : States (Sum.elim a₁ a₂ s)) =
        Pi.single (Sum.rec d₁ d₂ s : Parity (Sum.elim a₁ a₂ s)) 1 := by
    rintro (k | k) <;> rfl
  rw [stateBasis_apply, stateBasis_apply, stateBasis_apply]
  exact (joinTensors_tmul _ _).trans (congrArg _ (funext fun i => h (finSumFinEquiv.symm i)))

/-- The parities of the first list. -/
theorem left_parityEquiv (d₁ : ∀ i, Parity (a₁ i)) (d₂ : ∀ i, Parity (a₂ i)) :
    left (joinOpen a₁ a₂) (parityEquiv _ (joinParity a₁ a₂ (d₁, d₂))) = parityEquiv a₁ d₁ := by
  have h : ∀ s : Fin m₁ ⊕ Fin m₂, ∀ i, s = .inl i →
      (Sum.rec d₁ d₂ s : Parity (Sum.elim a₁ a₂ s)).1 = (d₁ i).1 := by
    rintro _ i rfl
    rfl
  exact funext fun i => h _ i.1 (finSumFinEquiv.symm_apply_apply _)

/-- The parities of the second list. -/
theorem right_parityEquiv (d₁ : ∀ i, Parity (a₁ i)) (d₂ : ∀ i, Parity (a₂ i)) :
    right (joinOpen a₁ a₂) (parityEquiv _ (joinParity a₁ a₂ (d₁, d₂))) = parityEquiv a₂ d₂ := by
  have h : ∀ s : Fin m₁ ⊕ Fin m₂, ∀ i, s = .inr i →
      (Sum.rec d₁ d₂ s : Parity (Sum.elim a₁ a₂ s)).1 = (d₂ i).1 := by
    rintro _ i rfl
    rfl
  exact funext fun i => h _ i.1 (finSumFinEquiv.symm_apply_apply _)

/-- The sign operator on the basis states. -/
theorem signOperator_stateBasis (δ : ZMod 2) (d : ∀ i, Parity (a₁ i)) :
    signOperator (fun i => stateGrading (a₁ i)) δ (stateBasis a₁ d) =
      sgn (δ * ∑ i, parityEquiv a₁ d i) • stateBasis a₁ d := by
  have h1 : ∀ i, (parityProj (stateGrading (a₁ i)) 0 +
      (-1 : ℂ) ^ δ.val • parityProj (stateGrading (a₁ i)) 1) (Pi.single (d i) 1) =
      sgn (δ * (d i).1) • (Pi.single (d i) 1 : States (a₁ i)) := fun i => by
    have hm := single_mem (a₁ i) (d i)
    rw [LinearMap.add_apply, LinearMap.smul_apply, pow_val]
    rcases eq_zero_or_one (d i).1 with h | h <;> rw [h] at hm ⊢
    · rw [parityProj_of_mem _ hm, parityProj_of_mem_of_ne _ one_ne_zero hm, smul_zero, add_zero,
        mul_zero, sgn_zero, one_smul]
    · rw [parityProj_of_mem _ hm, parityProj_of_mem_of_ne _ zero_ne_one hm, zero_add, mul_one]
  rw [stateBasis_apply, signOperator, PiTensorProduct.map_tprod, funext h1,
    MultilinearMap.map_smul_univ, prod_sgn, ← mul_sum, sum_parityEquiv]

/-- **The product of a disjoint union** in the graded sense. -/
theorem ofKernel_join {b₁ : Fin n₁ → Option (L × L)} {b₂ : Fin n₂ → Option (L × L)} (δ : ZMod 2)
    (K₁ : Kernel (Open a₁) (Open b₁)) (K₂ : Kernel (Open a₂) (Open b₂)) :
    ofKernel (join (joinOpen a₁ a₂) (joinOpen b₁ b₂) δ K₁ K₂) ∘ₗ joinTensors States a₁ a₂ =
      joinTensors States b₁ b₂ ∘ₗ TensorProduct.map
        (ofKernel K₁ ∘ₗ signOperator (fun i => stateGrading (a₁ i)) δ) (ofKernel K₂) := by
  refine ((stateBasis a₁).tensorProduct (stateBasis a₂)).ext fun ⟨d₁, d₂⟩ => ?_
  rw [Module.Basis.tensorProduct_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    joinTensors_stateBasis, ofKernel_stateBasis, TensorProduct.map_tmul, LinearMap.comp_apply,
    signOperator_stateBasis, map_smul, ofKernel_stateBasis, ofKernel_stateBasis,
    ← Equiv.sum_comp (joinParity b₁ b₂), Fintype.sum_prod_type, smul_sum, TensorProduct.sum_tmul,
    map_sum]
  refine sum_congr rfl fun e₁ _ => ?_
  rw [TensorProduct.tmul_sum, map_sum]
  refine sum_congr rfl fun e₂ _ => ?_
  rw [smul_smul, TensorProduct.smul_tmul_smul, map_smul, joinTensors_stateBasis]
  congr 1
  rw [join, left_parityEquiv, left_parityEquiv, right_parityEquiv, right_parityEquiv]

end Join

variable {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}

/-- The product of a surface: its kernel is an amplitude of the surface. -/
def product (S : OpenClosedBorderedSurface.{0} L) {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n}
    (h : IsEnumeration S a b inc out) :
    (⨂[ℂ] i, States (a i)) →ₗ[ℂ] ⨂[ℂ] j, States (b j) :=
  ofKernel (amplitude h)

/-- A topological metric is odd. -/
theorem hasOddMetric_product [Nonempty L] :
    HasOddMetric (H := States) stateGrading fun S _ _ h => product (L := L) S h := by
  obtain ⟨c⟩ := ‹Nonempty L›
  obtain ⟨h1, h2⟩ :=
    odd_ringSurface c (isAmplitude_amplitude (isEnumeration_ringSurface c))
  exact ⟨_, _, _, _, _, isEnumeration_ringSurface c,
    not_hasDegree_ofKernel (fun x y => sum_eq_of_allSign h1) h2⟩

variable {S : OpenClosedBorderedSurface.{0} L} {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n}

/-- If all open strings of a surface lie on one boundary circle, its product is odd for an even
number of outgoing open strings, and even for an odd number. -/
theorem hasDegree_product (h : IsEnumeration S a b inc out) (s : Open a ⊕ Open b)
    (hS : ∀ t : Open a ⊕ Open b, ∃ C ⊆ (𝓡∂ 2).boundary S.W, IsPreconnected C ∧
      (S.piece (stringOf inc out s)).carrier ⊆ C ∧ (S.piece (stringOf inc out t)).carrier ⊆ C) :
    HasDegree (fun i => stateGrading (a i)) (fun j => stateGrading (b j)) (product S h)
      (Fintype.card (Open b) + 1) :=
  hasDegree_ofKernel fun _ _ => sum_eq_of_allSign
    ((isAmplitude_amplitude h).allSign_of_circle h s hS)

/-- If no boundary-sector curve of a surface is a circle, its product is not zero. -/
theorem product_ne_zero (h : IsEnumeration S a b inc out)
    (hS : ∀ k, S.label k ≠ none → (S.piece k).ends ≠ ∅) : product S h ≠ 0 :=
  ofKernel_ne_zero ((isAmplitude_amplitude h).ne_zero fun ⟨k, hk, he⟩ => hS k hk he)

/-- Surfaces that are the same up to a diffeomorphism have the same chosen amplitude. -/
theorem amplitude_congr {S' : OpenClosedBorderedSurface.{0} L} {inc' : Fin m → Fin S'.n}
    {out' : Fin n → Fin S'.n} (h : IsEnumeration S a b inc out)
    (h' : IsEnumeration S' a b inc' out') (he : IsEquivalent S S' inc out inc' out') :
    amplitude h = amplitude h' := by
  have e : (fun K : Kernel (Open a) (Open b) => IsAmplitude S inc out K ∧ 0 ≤ (K 0).re) =
      fun K => IsAmplitude S' inc' out' K ∧ 0 ≤ (K 0).re :=
    funext fun K => by rw [isAmplitude_iff_of_isEquivalent h h' he K]
  unfold amplitude
  congr

/-- The chosen amplitude of a disjoint union of cylinders and half-strips. -/
theorem amplitude_eq_idKernel {inc out : Fin m → Fin S.n} (h : IsEnumeration S a a inc out)
    (hS : IsIdentity S a inc out) : amplitude h = idKernel := by
  refine ((isAmplitude_amplitude h).eq_or_eq_neg h (isAmplitude_idKernel h hS)).resolve_right
    fun h1 => ?_
  have h2 : 0 ≤ (amplitude h 0).re := (exists_isAmplitude_nonneg h).choose_spec.2
  rw [h1] at h2
  norm_num [idKernel] at h2

/-- Two amplitudes of a surface give the same product. -/
theorem IsAmplitude.isSameProduct [Nonempty L] (h : IsEnumeration S a b inc out)
    {K K' : Kernel (Open a) (Open b)} (hK : IsAmplitude S inc out K)
    (hK' : IsAmplitude S inc out K') :
    IsSameProduct stateGrading (fun S _ _ h => product (L := L) S h) (ofKernel K)
      (ofKernel K') := by
  rcases hK.eq_or_eq_neg h hK' with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨hasOddMetric_product, ofKernel_neg K'⟩

/-- Two surfaces are parts of their disjoint union. -/
theorem exists_isPart {S₁ S₂ S : OpenClosedBorderedSurface.{0} L} {a₁ : Fin m₁ → Option (L × L)}
    {b₁ : Fin n₁ → Option (L × L)} {a₂ : Fin m₂ → Option (L × L)} {b₂ : Fin n₂ → Option (L × L)}
    {inc₁ : Fin m₁ → Fin S₁.n} {out₁ : Fin n₁ → Fin S₁.n} {inc₂ : Fin m₂ → Fin S₂.n}
    {out₂ : Fin n₂ → Fin S₂.n} {inc : Fin (m₁ + m₂) → Fin S.n} {out : Fin (n₁ + n₂) → Fin S.n}
    (h₁ : IsEnumeration S₁ a₁ b₁ inc₁ out₁) (h₂ : IsEnumeration S₂ a₂ b₂ inc₂ out₂)
    (h : IsEnumeration S (fun i => Sum.elim a₁ a₂ (finSumFinEquiv.symm i))
      (fun i => Sum.elim b₁ b₂ (finSumFinEquiv.symm i)) inc out)
    (hS : IsDisjointUnion S₁ S₂ S inc₁ out₁ inc₂ out₂ inc out) :
    ∃ (j₁ : S₁.W → S.W) (j₂ : S₂.W → S.W),
      IsPart inc₁ out₁ inc out (fun i => joinOpen a₁ a₂ (.inl i)) (fun i => joinOpen b₁ b₂ (.inl i))
        j₁ ∧
      IsPart inc₂ out₂ inc out (fun i => joinOpen a₁ a₂ (.inr i)) (fun i => joinOpen b₁ b₂ (.inr i))
        j₂ ∧ Set.range j₁ ∪ Set.range j₂ = Set.univ := by
  obtain ⟨j₁, j₂, c₁, i₁, c₂, i₂, -, -, hc, hin, hout, hl₁, hl₂⟩ := hS
  have hin₁ : ∀ i, S.piece (inc (Fin.castAdd m₂ i)) = (S₁.piece (inc₁ i)).map j₁ := fun i => by
    rw [hin, Fin.append_left]
  have hin₂ : ∀ i, S.piece (inc (Fin.natAdd m₁ i)) = (S₂.piece (inc₂ i)).map j₂ := fun i => by
    rw [hin, Fin.append_right]
  have hout₁ : ∀ i, S.piece (out (Fin.castAdd n₂ i)) = (S₁.piece (out₁ i)).map j₁ := fun i => by
    rw [hout, Fin.append_left]
  have hout₂ : ∀ i, S.piece (out (Fin.natAdd n₁ i)) = (S₂.piece (out₂ i)).map j₂ := fun i => by
    rw [hout, Fin.append_right]
  refine ⟨j₁, j₂, ⟨c₁, i₁, fun i => hin₁ i.1, fun i => hout₁ i.1, fun q hq => ?_, fun q hq => ?_⟩,
    ⟨c₂, i₂, fun i => hin₂ i.1, fun i => hout₂ i.1, fun q hq => ?_, fun q hq => ?_⟩,
    hc.sup_eq_top⟩
  · rcases mem_range_of_label h₁ hq with ⟨i, rfl, -⟩ | ⟨i, rfl, -⟩
    · exact ⟨_, (h.2.2.1 (Fin.castAdd m₂ i)).1, by rw [hin₁, carrier_map']⟩
    · exact ⟨_, (h.2.2.2.1 (Fin.castAdd n₂ i)).1, by rw [hout₁, carrier_map']⟩
  · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hq
    obtain ⟨k, hk, hkq⟩ := hl₁ q c hc
    exact ⟨k, by rw [hk]; exact Option.some_ne_none c, hkq⟩
  · rcases mem_range_of_label h₂ hq with ⟨i, rfl, -⟩ | ⟨i, rfl, -⟩
    · exact ⟨_, (h.2.2.1 (Fin.natAdd m₁ i)).1, by rw [hin₂, carrier_map']⟩
    · exact ⟨_, (h.2.2.2.1 (Fin.natAdd n₁ i)).1, by rw [hout₂, carrier_map']⟩
  · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hq
    obtain ⟨k, hk, hkq⟩ := hl₂ q c hc
    exact ⟨k, by rw [hk]; exact Option.some_ne_none c, hkq⟩

/-- **An open-closed theory with an odd boundary metric.** The states of an open string form the
Clifford algebra with one generator, the closed string has one state up to a factor, and the product
of a surface has an amplitude of the surface as its kernel. -/
def cliffordTheory (L : Type*) [Nonempty L] : OpenClosedTopologicalFieldTheory.{0} L where
  H := States
  grading := stateGrading
  Φ {_ _ _ _} S {_ _} h := product S h
  Φ_congr h h' he := congrArg ofKernel (amplitude_congr h h' he)
  union h₁ h₂ h hS := by
    obtain ⟨δ, hδ⟩ := (isAmplitude_amplitude h₂).exists_parity h₂
    have hδ' := fun x y => sum_eq_of_allSign hδ (x := x) (y := y)
    obtain ⟨j₁, j₂, H₁, H₂, hu⟩ := exists_isPart h₁ h₂ h hS
    refine ⟨δ, hasDegree_ofKernel hδ', ?_⟩
    rcases (isAmplitude_amplitude h).isSameProduct h (.join H₁ H₂ hu h₁ h₂ h
      (isAmplitude_amplitude h₁) (isAmplitude_amplitude h₂) hδ')
      with h3 | ⟨ho, h3⟩
    · refine Or.inl ?_
      rw [product, h3]
      exact ofKernel_join _ _ δ _ _
    · refine Or.inr ⟨ho, ?_⟩
      rw [product, h3, LinearMap.neg_comp]
      exact congrArg Neg.neg (ofKernel_join _ _ δ _ _)
  degree_one h _ ht := hasDegree_ofKernel fun _ _ => sum_eq_of_allSign <| by
    rw [sgn_zero, one_smul]
    exact (isAmplitude_amplitude h).even h (ht hasOddMetric_product).2
  degree_metric h := by
    obtain ⟨δ, hδ⟩ := (isAmplitude_amplitude h).exists_parity h
    exact ⟨δ, hasDegree_ofKernel fun _ _ => sum_eq_of_allSign hδ⟩
  sewing h₁ h₂ h hs := by
    have h1 := (isAmplitude_amplitude h).isSameProduct h
      ((isAmplitude_amplitude h₁).glue h₁ h₂ h hs (isAmplitude_amplitude h₂))
    rw [ofKernel_glue] at h1
    exact h1
  perm_in σ h h' _ := by
    have h1 := ((isAmplitude_amplitude h').permIn σ).isSameProduct h
      (isAmplitude_amplitude h)
    rw [← ofKernel_permIn] at h1
    exact h1
  perm_out τ h h' _ := by
    rcases ((isAmplitude_amplitude h').permOut τ).isSameProduct h
      (isAmplitude_amplitude h) with h3 | ⟨ho, h3⟩
    · refine Or.inl ?_
      rw [product, product, ← h3, ofKernel_permOut]
    · refine Or.inr ⟨ho, ?_⟩
      rw [product, product, ← LinearMap.comp_neg, ← h3, ofKernel_permOut]
  normalization h hS := (congrArg ofKernel (amplitude_eq_idKernel h hS)).trans ofKernel_idKernel

end ComplementaryLemmas.Clifford
