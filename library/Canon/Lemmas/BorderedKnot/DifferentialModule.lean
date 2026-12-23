import Canon.BorderedKnot.Terminal

/-!
# Differential modules in a basis

A `BorderedKnot.DifferentialModule` lists the values of the differential and of the action on a
basis.  These are the right differential modules of Ozsváth and Szabó: modules `M` with maps
`m₁ : M → M` and `m₂ : M ⊗ B → M` that satisfy their laws, for `M` free over `F[v]`.

## Main results

* `BorderedKnot.exists_differentialModule_iff`: the comparison.
-/

noncomputable section

namespace BorderedKnot

open SliceAlgebra Finsupp Polynomial

variable {m k : ℕ} {S : Finset ℕ}

/-- Additive maps out of the algebra agree when they agree on pure elements. -/
theorem addHom_ext_basisElem {V : Type*} [AddCommGroup V] {f g : SliceAlgebra m k S →+ V}
    (h : ∀ p, f (basisElem p) = g (basisElem p)) : f = g := by
  ext a
  induction a using SliceAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single p r =>
    fin_cases r
    · exact (congrArg f (zero_smul _ _)).trans ((map_zero f).trans
        ((map_zero g).symm.trans (congrArg g (zero_smul _ _)).symm))
    · exact (congrArg f (one_smul _ _)).trans ((h p).trans (congrArg g (one_smul _ _)).symm)

/-- **Differential modules in a basis are the right differential modules** of Ozsváth and Szabó.
Let `M` be free over `F[v]` with a basis `ι` whose vectors have idempotents and gradings.  Maps
`m₁ : M → M` and `m₂ : M ⊗ B → M`, linear over `F[v]`, are the differential and the action of a
`BorderedKnot.DifferentialModule` with this basis exactly when

* `m₁ m₁ = 0`, `m₂ (m₁ x, a) + m₂ (x, ∂ a) = m₁ m₂ (x, a)`, `m₂ (m₂ (x, a), b) = m₂ (x, a b)` and
  `m₂ (x, 1) = x`;
* each basis vector is fixed by its idempotent;
* `m₁` has the bidegree `(-1, 0)` and `m₂` adds the bidegrees, `v` having `(0, 1 / 2)`;
* each bidegree is finite over `F`. -/
theorem exists_differentialModule_iff {ι : Type} (state : ι → IdemState m k) (maslov : ι → ℤ)
    (alexander : ι → ℚ) (m₁ : (ι →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] ι →₀ (ZMod 2)[X])
    (m₂ : SliceAlgebra m k S →+ ((ι →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] ι →₀ (ZMod 2)[X])) :
    (∃ (T : DifferentialModule m k S) (e : T.Gen ≃ ι), (∀ x, T.state x = state (e x)) ∧
        (∀ x, T.maslov x = maslov (e x)) ∧ (∀ x, T.alexander x = alexander (e x)) ∧
        (∀ x y, T.diff x y = m₁ (single (e x) 1) (e y)) ∧
        ∀ x a y, T.act x a y = m₂ (basisElem a) (single (e x) 1) (e y)) ↔
      ((∀ x, m₁ (m₁ x) = 0) ∧ (∀ x a, m₂ a (m₁ x) + m₂ (differential a) x = m₁ (m₂ a x)) ∧
        (∀ x a b, m₂ b (m₂ a x) = m₂ (a * b) x) ∧ ∀ x, m₂ 1 x = x) ∧
      (∀ i, m₂ (basisElem (PureElement.idem (state i))) (single i 1) = single i 1) ∧
      ((∀ i j n, (m₁ (single i 1) j).coeff n ≠ 0 →
          maslov j = maslov i - 1 ∧ alexander j + (n : ℚ) / 2 = alexander i) ∧
        ∀ i a j n, (m₂ (basisElem a) (single i 1) j).coeff n ≠ 0 →
          maslov j = maslov i + a.maslov ∧
            alexander j + (n : ℚ) / 2 = alexander i + a.alexander) ∧
      ∀ d s, {p : ι × ℕ | maslov p.1 = d ∧ alexander p.1 + (p.2 : ℚ) / 2 = s}.Finite := by
  constructor
  · rintro ⟨T, e, hs, hM, hA, hd, ha⟩
    let E : (T.Gen →₀ (ZMod 2)[X]) ≃ₗ[(ZMod 2)[X]] (ι →₀ (ZMod 2)[X]) := Finsupp.domLCongr e
    have hE : ∀ x, E (single x 1) = single (e x) 1 := fun x => by simp [E]
    have hEe : ∀ f y, E f (e y) = f y := fun f y => by simp [E]
    have hm₁ : ∀ x, m₁ (single (e x) 1) = E (T.diff x) := fun x => Finsupp.ext fun j => by
      obtain ⟨y, rfl⟩ := e.surjective j
      rw [hEe, hd]
    have hm₂ : ∀ x a, m₂ (basisElem a) (single (e x) 1) = E (T.act x a) := fun x a =>
      Finsupp.ext fun j => by
        obtain ⟨y, rfl⟩ := e.surjective j
        rw [hEe, ha]
    have hE₁ : ∀ f, m₁ (E f) = E (f.sum fun y r => r • T.diff y) := fun f => by
      have : m₁ ∘ₗ E.toLinearMap = E.toLinearMap ∘ₗ Finsupp.linearCombination _ T.diff :=
        Finsupp.lhom_ext' fun x => LinearMap.ext_ring (by simp [hE, hm₁])
      exact LinearMap.congr_fun this f
    have hE₂ : ∀ a f, m₂ (basisElem a) (E f) = E (f.sum fun y r => r • T.act y a) := fun a f => by
      have : m₂ (basisElem a) ∘ₗ E.toLinearMap =
          E.toLinearMap ∘ₗ Finsupp.linearCombination _ fun y => T.act y a :=
        Finsupp.lhom_ext' fun x => LinearMap.ext_ring (by simp [hE, hm₂])
      exact LinearMap.congr_fun this f
    have hE₃ : ∀ a x, m₂ a (single (e x) 1) = E (extend (T.act x) a) := fun a x =>
      DFunLike.congr_fun (addHom_ext_basisElem
        (f := (LinearMap.applyₗ (single (e x) (1 : (ZMod 2)[X]))).toAddMonoidHom.comp m₂)
        (g := (E.toLinearMap.toAddMonoidHom).comp (extend (T.act x)).toAddMonoidHom)
        fun p => by simp [hm₂]) a
    have hbasis : ∀ {φ ψ : (ι →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] ι →₀ (ZMod 2)[X]},
        (∀ x, φ (single (e x) 1) = ψ (single (e x) 1)) → φ = ψ := fun h =>
      Finsupp.lhom_ext' fun i => LinearMap.ext_ring (by
        obtain ⟨x, rfl⟩ := e.surjective i
        exact h x)
    refine ⟨⟨fun x => ?_, fun x a => ?_, fun x a b => ?_, fun x => ?_⟩, fun i => ?_,
      ⟨fun i j n h => ?_, fun i a j n h => ?_⟩, fun d s => ?_⟩
    · refine LinearMap.congr_fun (hbasis (φ := m₁ ∘ₗ m₁) (ψ := 0) fun x => ?_) x
      rw [LinearMap.comp_apply, hm₁, hE₁, T.diff_sq, map_zero, LinearMap.zero_apply]
    · refine LinearMap.congr_fun (DFunLike.congr_fun (addHom_ext_basisElem
        (f := AddMonoidHom.mk' (fun a => m₂ a ∘ₗ m₁ + m₂ (differential a)) fun a b => by
          rw [map_add, map_add, map_add, LinearMap.add_comp]; abel)
        (g := AddMonoidHom.mk' (fun a => m₁ ∘ₗ m₂ a) fun a b => by
          rw [map_add, LinearMap.comp_add]) fun p => hbasis fun x => ?_) a) x
      simp only [AddMonoidHom.mk'_apply, LinearMap.add_apply, LinearMap.comp_apply]
      rw [hm₁, hE₂, hE₃, hm₂, hE₁, ← T.leibniz, map_add]
    · have h : ∀ p : PureElement m k S, m₂ b ∘ₗ m₂ (basisElem p) = m₂ (basisElem p * b) := fun p =>
        DFunLike.congr_fun (addHom_ext_basisElem
          (f := AddMonoidHom.mk' (fun b => m₂ b ∘ₗ m₂ (basisElem p)) fun a b => by
            rw [map_add, LinearMap.add_comp])
          (g := AddMonoidHom.mk' (fun b => m₂ (basisElem p * b)) fun a b => by
            rw [mul_add, map_add]) fun q => hbasis fun x => by
              simp only [AddMonoidHom.mk'_apply, LinearMap.comp_apply]
              rw [hm₂, hE₂, hE₃, T.assoc]) b
      exact LinearMap.congr_fun (DFunLike.congr_fun (addHom_ext_basisElem
        (f := AddMonoidHom.mk' (fun a => m₂ b ∘ₗ m₂ a) fun a b => by
          rw [map_add, LinearMap.comp_add])
        (g := AddMonoidHom.mk' (fun a => m₂ (a * b)) fun a b => by rw [add_mul, map_add]) h) a) x
    · refine LinearMap.congr_fun (hbasis (φ := m₂ 1) (ψ := .id) fun x => ?_) x
      rw [hE₃, one_def, map_sum, Finset.sum_eq_single (T.state x) (fun s _ h => ?_) (by simp),
        extend_basisElem, T.unit, hE, LinearMap.id_apply]
      rw [extend_basisElem]
      exact Finsupp.ext fun y => by_contra fun h' => h (T.idempotents x _ y h').1
    · obtain ⟨x, rfl⟩ := e.surjective i
      rw [← hs, hm₂, T.unit, hE]
    · obtain ⟨x, rfl⟩ := e.surjective i
      obtain ⟨y, rfl⟩ := e.surjective j
      rw [← hM, ← hM, ← hA, ← hA]
      exact T.diff_graded x y n (by rwa [hd])
    · obtain ⟨x, rfl⟩ := e.surjective i
      obtain ⟨y, rfl⟩ := e.surjective j
      rw [← hM, ← hM, ← hA, ← hA]
      exact T.graded x a y n (by rwa [ha])
    · refine ((T.finite_pieces d s).image (Prod.map e id)).subset ?_
      rintro ⟨i, n⟩ h
      obtain ⟨x, rfl⟩ := e.surjective i
      exact ⟨(x, n), by simpa [hM, hA] using h, rfl⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5, ⟨h6, h7⟩, h8⟩
    have hsum : ∀ (φ : (ι →₀ (ZMod 2)[X]) →ₗ[(ZMod 2)[X]] ι →₀ (ZMod 2)[X]) (f : ι →₀ (ZMod 2)[X]),
        (f.sum fun y r => r • φ (single y 1)) = φ f := fun φ f => LinearMap.congr_fun
      (f := Finsupp.linearCombination _ fun y => φ (single y 1))
      (Finsupp.lhom_ext' fun y => LinearMap.ext_ring (by simp)) f
    have hext : ∀ i a, extend (fun p => m₂ (basisElem p) (single i 1)) a = m₂ a (single i 1) :=
      fun i a => DFunLike.congr_fun (addHom_ext_basisElem
        (f := (extend fun p => m₂ (basisElem p) (single i 1)).toAddMonoidHom)
        (g := (LinearMap.applyₗ (single i (1 : (ZMod 2)[X]))).toAddMonoidHom.comp m₂)
        fun p => by simp) a
    have hright : ∀ (a : PureElement m k S) (s : IdemState m k), a.right ≠ s →
        basisElem a * basisElem (PureElement.idem s) = 0 := fun a s h => by
      rw [mul_def, mulHom_basisElem, mul_idem, if_neg h]; rfl
    have hsupp : ∀ s f, m₂ (basisElem (PureElement.idem s)) f = f → ∀ j, f j ≠ 0 → s = state j := by
      intro s f hf j hj
      by_contra h
      refine hj ((DFunLike.congr_fun hf j).symm.trans (LinearMap.congr_fun
        (f := Finsupp.lapply j ∘ₗ m₂ (basisElem (PureElement.idem s))) (g := 0)
        (Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_) f))
      simp only [LinearMap.comp_apply, lsingle_apply, lapply_apply, LinearMap.zero_apply]
      by_cases hy : state y = s
      · subst hy
        rw [h5, single_eq_of_ne fun e => h (by rw [e])]
      · rw [← h5 y, h3, hright _ _ hy, map_zero, LinearMap.zero_apply, zero_apply]
    refine ⟨⟨ι, state, maslov, alexander, fun i => m₁ (single i 1),
      fun i a => m₂ (basisElem a) (single i 1), fun x a y h => ⟨?_, ?_⟩, fun x y h => ?_, h5,
      fun x a b => ?_, fun x => ?_, fun x a => ?_, fun x a y n => h7 x a y n,
      fun x y n => h6 x y n, h8⟩, .refl ι, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
      fun _ _ _ => rfl⟩
    · by_contra h'
      refine h ?_
      rw [← h5 x, h3, mul_def, mulHom_basisElem, idem_mul, if_neg fun e => h' e.symm]
      exact DFunLike.congr_fun (LinearMap.congr_fun (map_zero m₂) _) y
    · refine hsupp _ _ ?_ y h
      rw [h3, mul_def, mulHom_basisElem, mul_idem, if_pos rfl]
      rfl
    · refine hsupp _ _ ?_ y h
      have h' := h2 (single x 1) (basisElem (PureElement.idem (state x)))
      rw [h5, differential_basisElem, PureElement.idem, Finset.sum_empty, map_zero,
        LinearMap.zero_apply, add_zero] at h'
      exact h'
    · rw [hsum, hext, h3]
    · rw [hsum, h1]
    · rw [hsum, hext, hsum, h2]

end BorderedKnot
