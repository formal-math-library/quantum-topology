/-
Products of groups that satisfy the standing hypothesis at a root of unity.
-/
import Canon.ChainFactorization.RootOfUnityAssumption
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples
import Canon.Lemmas.QuantumGroup.ReductiveDatumProduct
import Canon.QuantumGroup.GlDatum

/-!
# The root of unity hypothesis for products

The groups of the standing hypothesis at a root of unity are closed under products.

* `ChainFactorization.SatisfiesRootOfUnityAssumption.prod`: the product of two groups that satisfy
  the hypothesis satisfies it.
* `ChainFactorization.satisfiesRootOfUnityAssumption_pgl2`: `PGL₂` satisfies the hypothesis at every
  root of unity of odd order above one.
-/

open QuantumGroup

namespace ChainFactorization

section Transfer

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}
variable {J : Type*} [Fintype J] {Λ' : Type*} [AddCommGroup Λ'] [Module.Free ℤ Λ']
  [Module.Finite ℤ Λ'] {G' : ReductiveDatum J Λ'}

/-- A general linear factor of `G` is one of `G'` when the weights of `G` lie in those of `G'`, and
the roots and coroots are compatible. -/
theorem IsGLFactor.map {f : Λ →ₗ[ℤ] Λ'} (hf : Function.Injective f) {φ : I → J}
    (hφ : Function.Injective φ) (hr : ∀ i, G'.root (φ i) = f (G.root i))
    (hc : ∀ i x, G'.coroot (φ i) (f x) = G.coroot i x) {P : Submodule ℤ Λ} {S : Set I}
    (h : IsGLFactor G P S) : IsGLFactor G' (P.map f) (φ '' S) := by
  obtain ⟨n, ε, e, he⟩ := h
  refine ⟨n, ε.map (Submodule.equivMapOfInjective f hf P),
    e.trans (Equiv.Set.image φ S hφ), fun p => ⟨?_, fun a => (hc _ _).trans ((he p).2 a)⟩⟩
  exact (hr _).trans ((congrArg f (he p).1).trans (map_sub f _ _))

/-- A simple factor of `G` with Cartan determinant prime to `ℓ` is one of `G'` when the weights of
`G` lie in those of `G'`, and the roots and coroots are compatible. -/
theorem IsSimpleFactor.map {f : Λ →ₗ[ℤ] Λ'} {φ : I → J}
    (hφ : Function.Injective φ) (hr : ∀ i, G'.root (φ i) = f (G.root i))
    (hc : ∀ i x, G'.coroot (φ i) (f x) = G.coroot i x) {ℓ : ℕ} {P : Submodule ℤ Λ} {S : Set I}
    (h : IsSimpleFactor G ℓ P S) : IsSimpleFactor G' ℓ (P.map f) (φ '' S) := by
  classical
  have hA (i j : I) : G'.cartan.cartan (φ i) (φ j) = G.cartan.cartan i j := by
    rw [← G'.coroot_root, hr, hc, G.coroot_root]
  obtain ⟨hne, hconn, hss, hdet⟩ := h
  refine ⟨hne.image φ, fun A hAS hA₀ hA₁ => ?_, ?_, fun T _ hT => ?_⟩
  · obtain ⟨_, hx⟩ := hA₀
    obtain ⟨i₀, -, rfl⟩ := hAS hx
    obtain ⟨i, hi, j, ⟨hj, hj'⟩, hij⟩ := hconn (φ ⁻¹' A)
      (fun i hi => (hφ.mem_set_image).1 (hAS hi)) ⟨i₀, hx⟩ fun e => hA₁ <| by
        rw [← e, Set.image_preimage_eq_of_subset (hAS.trans (Set.image_subset_range φ S))]
    exact ⟨φ i, hi, φ j, ⟨⟨j, hj, rfl⟩, hj'⟩, (hA i j).trans_ne hij⟩
  · rintro _ ⟨x, hx, rfl⟩ h0
    rw [hss x hx fun i hi => (hc i x).symm.trans (h0 _ ⟨i, hi, rfl⟩), map_zero]
  · let T₀ : Finset I := T.preimage φ hφ.injOn
    have hT₀ : (T₀ : Set I) = S := by
      rw [Finset.coe_preimage, hT, Set.preimage_image_eq S hφ]
    let e : T₀ ≃ T := Equiv.ofBijective (fun i => ⟨φ i, Finset.mem_preimage.1 i.2⟩)
      ⟨fun i j h => Subtype.ext (hφ (congrArg Subtype.val h)), fun j => by
        obtain ⟨i, -, hi⟩ := hT.subset j.2
        exact ⟨⟨i, Finset.mem_preimage.2 (hi ▸ j.2)⟩, Subtype.ext hi⟩⟩
    have h := hdet T₀ hT₀
    rw [← Matrix.det_submatrix_equiv_self e]
    have hM : (G'.cartan.cartan.submatrix ((↑) : T → J) ((↑) : T → J)).submatrix e e =
        G.cartan.cartan.submatrix ((↑) : T₀ → I) ((↑) : T₀ → I) :=
      Matrix.ext fun i j => hA i j
    rw [hM]
    exact h

end Transfer

section Product

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}
variable {J : Type*} [Fintype J] {Λ' : Type*} [AddCommGroup Λ'] [Module.Free ℤ Λ']
  [Module.Finite ℤ Λ'] {G' : ReductiveDatum J Λ'}

/-- The product of two groups that are products of factors of the allowed kinds is one. -/
theorem IsAllowedProduct.prod {ℓ : ℕ} (h : IsAllowedProduct G ℓ) (h' : IsAllowedProduct G' ℓ) :
    IsAllowedProduct (G.prod G') ℓ := by
  obtain ⟨m, c, P, hP, hr, hc, hf⟩ := h
  obtain ⟨m', c', P', hP', hr', hc', hf'⟩ := h'
  let Q : Fin (m + m') → Submodule ℤ (Λ × Λ') :=
    Fin.addCases (fun t => (P t).map (LinearMap.inl ℤ Λ Λ')) fun t =>
      (P' t).map (LinearMap.inr ℤ Λ Λ')
  have hQ (t : Fin m) : Q (Fin.castAdd m' t) = (P t).map (LinearMap.inl ℤ Λ Λ') :=
    Fin.addCases_left t
  have hQ' (t : Fin m') : Q (Fin.natAdd m t) = (P' t).map (LinearMap.inr ℤ Λ Λ') :=
    Fin.addCases_right t
  let d : I ⊕ J → Fin (m + m') :=
    Sum.elim (fun i => Fin.castAdd m' (c i)) fun j => Fin.natAdd m (c' j)
  refine ⟨m + m', d, Q, ?_, ?_, ?_, ?_⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hP hP' ⊢
    refine ⟨fun t => Submodule.disjoint_def.2 fun x hx hx' => ?_, top_le_iff.1 fun x _ => ?_⟩
    · induction t using Fin.addCases with
      | left t =>
        obtain ⟨y, hy, rfl⟩ := hQ t ▸ hx
        have hle : ⨆ s, ⨆ (_ : s ≠ Fin.castAdd m' t), Q s ≤
            (⨆ s, ⨆ (_ : s ≠ t), P s).comap (LinearMap.fst ℤ Λ Λ') := by
          refine iSup₂_le fun s hs => ?_
          induction s using Fin.addCases with
          | left s =>
            rw [hQ]
            rintro _ ⟨z, hz, rfl⟩
            exact Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem
              (fun e => hs (congrArg (Fin.castAdd m') e)) hz)
          | right s =>
            rw [hQ']
            rintro _ ⟨z, -, rfl⟩
            exact Submodule.zero_mem (⨆ s, ⨆ (_ : s ≠ t), P s)
        rw [Submodule.disjoint_def.1 (hP.1 t) y hy (hle hx'), map_zero]
      | right t =>
        obtain ⟨y, hy, rfl⟩ := hQ' t ▸ hx
        have hle : ⨆ s, ⨆ (_ : s ≠ Fin.natAdd m t), Q s ≤
            (⨆ s, ⨆ (_ : s ≠ t), P' s).comap (LinearMap.snd ℤ Λ Λ') := by
          refine iSup₂_le fun s hs => ?_
          induction s using Fin.addCases with
          | left s =>
            rw [hQ]
            rintro _ ⟨z, -, rfl⟩
            exact Submodule.zero_mem (⨆ s, ⨆ (_ : s ≠ t), P' s)
          | right s =>
            rw [hQ']
            rintro _ ⟨z, hz, rfl⟩
            exact Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem
              (fun e => hs (congrArg (Fin.natAdd m) e)) hz)
        rw [Submodule.disjoint_def.1 (hP'.1 t) y hy (hle hx'), map_zero]
    · have h₁ : (⨆ t, P t).map (LinearMap.inl ℤ Λ Λ') ≤ ⨆ t, Q t := by
        rw [Submodule.map_iSup]
        exact iSup_le fun t => hQ t ▸ le_iSup Q _
      have h₂ : (⨆ t, P' t).map (LinearMap.inr ℤ Λ Λ') ≤ ⨆ t, Q t := by
        rw [Submodule.map_iSup]
        exact iSup_le fun t => hQ' t ▸ le_iSup Q _
      rw [hP.2] at h₁
      rw [hP'.2] at h₂
      rw [← Prod.fst_add_snd x]
      exact add_mem (h₁ ⟨x.1, trivial, rfl⟩) (h₂ ⟨x.2, trivial, rfl⟩)
  · rintro (i | j)
    · exact (hQ (c i)).symm ▸ ⟨_, hr i, rfl⟩
    · exact (hQ' (c' j)).symm ▸ ⟨_, hr' j, rfl⟩
  · rintro (i | j) t ht x hx
    · induction t using Fin.addCases with
      | left t =>
        obtain ⟨y, hy, rfl⟩ := hQ t ▸ hx
        exact hc i t (fun e => ht (congrArg (Fin.castAdd m') e)) y hy
      | right t =>
        obtain ⟨y, hy, rfl⟩ := hQ' t ▸ hx
        exact map_zero (G.coroot i)
    · induction t using Fin.addCases with
      | left t =>
        obtain ⟨y, hy, rfl⟩ := hQ t ▸ hx
        exact map_zero (G'.coroot j)
      | right t =>
        obtain ⟨y, hy, rfl⟩ := hQ' t ▸ hx
        exact hc' j t (fun e => ht (congrArg (Fin.natAdd m) e)) y hy
  · intro t
    induction t using Fin.addCases with
    | left t =>
      have hS : {k | d k = Fin.castAdd m' t} = Sum.inl '' {i | c i = t} := by
        ext (i | j) <;> simp [d, Fin.ext_iff]
        omega
      rw [hQ, hS]
      exact (hf t).imp
        (IsGLFactor.map LinearMap.inl_injective Sum.inl_injective (fun _ => rfl) fun _ _ => rfl)
        (IsSimpleFactor.map Sum.inl_injective (fun _ => rfl) fun _ _ => rfl)
    | right t =>
      have hS : {k | d k = Fin.natAdd m t} = Sum.inr '' {j | c' j = t} := by
        ext (i | j) <;> simp [d, Fin.ext_iff]
        omega
      rw [hQ', hS]
      exact (hf' t).imp
        (IsGLFactor.map LinearMap.inr_injective Sum.inr_injective (fun _ => rfl) fun _ _ => rfl)
        (IsSimpleFactor.map Sum.inr_injective (fun _ => rfl) fun _ _ => rfl)

/-- The product of two groups that satisfy the hypothesis at a root of unity satisfies it. -/
theorem SatisfiesRootOfUnityAssumption.prod {q : ℂˣ} (h : SatisfiesRootOfUnityAssumption G q)
    (h' : SatisfiesRootOfUnityAssumption G' q) : SatisfiesRootOfUnityAssumption (G.prod G') q :=
  ⟨⟨h.isFrobeniusOrder.one_lt, h.isFrobeniusOrder.odd, fun k => by
      cases k with
      | inl i => exact h.isFrobeniusOrder.coprime i
      | inr j => exact h'.isFrobeniusOrder.coprime j⟩,
    h.isAllowedProduct.prod h'.isAllowedProduct⟩

end Product

/-- `PGL₂`, a simple group that is not simply connected, satisfies the hypothesis at every root of
unity of odd order above one. -/
theorem satisfiesRootOfUnityAssumption_pgl2 {q : ℂˣ} (h1 : 1 < orderOf q) (h2 : Odd (orderOf q)) :
    SatisfiesRootOfUnityAssumption ReductiveDatum.pgl2 q := by
  classical
  refine ⟨⟨h1, h2, fun i => ?_⟩, 1, fun _ => 0, fun _ => ⊤, ?_, fun _ => Submodule.mem_top,
    fun _ t ht => absurd (Subsingleton.elim _ _) ht,
    fun _ => Or.inr ⟨⟨0, Subsingleton.elim _ _⟩, fun A hA hne hAne => ?_, fun x _ hx => ?_,
      fun T _ hT => ?_⟩⟩
  · fin_cases i
    exact Nat.coprime_one_right _
  · exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨fun t => by simp [Subsingleton.elim _ t], by simp⟩
  · refine absurd (Set.eq_of_subset_of_subset hA fun i _ => ?_) hAne
    obtain ⟨j, hj⟩ := hne
    rwa [Subsingleton.elim i j]
  · have h := hx 0 (Subsingleton.elim _ _)
    simpa [ReductiveDatum.pgl2] using h
  · obtain rfl : T = Finset.univ := Finset.eq_univ_of_forall fun i => by
      rw [← Finset.mem_coe, hT]; exact Subsingleton.elim _ _
    rw [Matrix.det_eq_elem_of_subsingleton _ ⟨0, Finset.mem_univ 0⟩]
    exact Nat.coprime_two_right.2 h2

end ChainFactorization
