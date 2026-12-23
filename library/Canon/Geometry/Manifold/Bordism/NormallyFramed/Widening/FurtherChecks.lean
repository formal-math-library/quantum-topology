import Canon.Geometry.Manifold.Bordism.NormallyFramed.Sanity


noncomputable section

namespace Manifold.NormallyFramedImmersion

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ν α : Type} [Fintype ν] [Fintype α]

theorem stabilizeInclusion_eq_sumElim (β : Type) (v : α → ℝ) :
    stabilizeInclusion α β v = Sum.elim v 0 :=
  rfl

theorem finSumFinEquiv_stabilize_val {m n : ℕ} (h : m ≤ n) (i : Fin m) (b : Fin (n - m)) :
    ((finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h))) (.inl i) : ℕ) = i ∧
      ((finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h))) (.inr b) : ℕ) = m + b :=
  ⟨rfl, rfl⟩

theorem sumElim_finSumFinEquiv_symm {m n : ℕ} (h : m ≤ n) (u : Fin m → ℝ)
    (c : Fin (n - m) → ℝ) (j : Fin n) :
    Sum.elim u c ((finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h))).symm j) =
      if hj : (j : ℕ) < m then u ⟨j, hj⟩ else c ⟨j - m, by have := j.2; omega⟩ := by
  split_ifs with hj
  · rw [show (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h))).symm j = .inl ⟨j, hj⟩
      from (Equiv.symm_apply_eq _).2 (Fin.ext rfl)]
    rfl
  · rw [show (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h))).symm j =
        .inr ⟨j - m, by have := j.2; omega⟩
      from (Equiv.symm_apply_eq _).2 (Fin.ext (show (j : ℕ) = m + (j - m) by omega))]
    rfl

theorem stabilizeInclusion_fin_apply {m n : ℕ} (h : m ≤ n) (v : Fin m → ℝ) (j : Fin n) :
    stabilizeInclusion (Fin m) (Fin (n - m)) v
        ((finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h))).symm j) =
      if hj : (j : ℕ) < m then v ⟨j, hj⟩ else 0 := by
  rw [stabilizeInclusion_eq_sumElim, sumElim_finSumFinEquiv_symm h]
  rfl

omit [FiniteDimensional ℝ E] in
theorem stabilize_normalFrame [IsManifold I ∞ M] [DecidableEq α]
    (f : NormallyFramedImmersion I M ν α) (β : Type) [Fintype β] [DecidableEq β] (x : M) :
    (∀ i, (f.stabilize β).normalFrame (.inl i) x = stabilizeInclusion α β (f.normalFrame i x)) ∧
      ∀ b, (f.stabilize β).normalFrame (.inr b) x = Pi.single (.inr b) 1 := by
  refine ⟨fun _ => rfl, fun b => ?_⟩
  ext (j | j) <;> simp [stabilize, Pi.single_apply]

theorem exists_stabilize_fin {k m n : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin k)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (f : NormallyFramedImmersion I M (Fin (m - k)) (Fin m)) (hk : k ≤ m) (h : m ≤ n) :
    ∃ g : NormallyFramedImmersion I M (Fin (n - k)) (Fin n),
      (∀ x j, g.toFun x j = (f.stabilize (Fin (n - m))).toFun x
        ((finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h))).symm j)) ∧
      (∀ i x j, g.normalFrame i x j = (f.stabilize (Fin (n - m))).normalFrame
        ((finSumFinEquiv.trans (finCongr (by omega : m - k + (n - m) = n - k))).symm i) x
        ((finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h))).symm j)) ∧
      (∀ x j, g.toFun x j = if hj : (j : ℕ) < m then f.toFun x ⟨j, hj⟩ else 0) ∧
      (∀ (i : Fin (m - k)) x j, g.normalFrame ⟨i, by have := i.2; omega⟩ x j =
        if hj : (j : ℕ) < m then f.normalFrame i x ⟨j, hj⟩ else 0) ∧
      ∀ (b : Fin (n - m)) x, g.normalFrame ⟨m - k + b, by have := b.2; omega⟩ x =
        Pi.single ⟨m + b, by have := b.2; omega⟩ 1 := by
  set F := f.stabilize (Fin (n - m)) with hF
  set eA : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h)) with heA
  set eN : Fin (m - k) ⊕ Fin (n - m) ≃ Fin (n - k) :=
    finSumFinEquiv.trans (finCongr (by omega : m - k + (n - m) = n - k)) with heN
  let L : (Fin m ⊕ Fin (n - m) → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ eA.symm
  let R : (Fin m ⊕ Fin (n - m) → ℝ) →L[ℝ] (Fin n → ℝ) := L.toContinuousLinearEquiv
  have hR : ∀ u j, R u j = u (eA.symm j) := fun _ _ => rfl
  have hd : ∀ x, mfderivVec I (R ∘ F.toFun) x = R.comp (mfderivVec I F.toFun x) := fun x => by
    unfold mfderivVec
    rw [mfderiv_comp x R.mdifferentiableAt (F.contMDiff_toFun.mdifferentiableAt (by simp)),
      ContinuousLinearMap.mfderiv_eq]
    rfl
  have hdot : ∀ u w : Fin m ⊕ Fin (n - m) → ℝ, R u ⬝ᵥ R w = u ⬝ᵥ w := fun u w => by
    simp only [dotProduct]
    exact Fintype.sum_equiv eA.symm _ _ fun _ => rfl
  refine ⟨{ toFun := R ∘ F.toFun
            contMDiff_toFun := R.contMDiff.comp F.contMDiff_toFun
            injective_mfderiv := fun x => by
              rw [hd, ContinuousLinearMap.coe_comp]
              exact L.injective.comp (F.injective_mfderiv x)
            finrank_add_card := by
              simp only [finrank_euclideanSpace_fin, Fintype.card_fin]; omega
            normalFrame := fun i x => R (F.normalFrame (eN.symm i) x)
            contMDiff_normalFrame := fun i => R.contMDiff.comp (F.contMDiff_normalFrame _)
            normalFrame_dotProduct := fun x i v => by
              rw [hd, ContinuousLinearMap.comp_apply, hdot]
              exact F.normalFrame_dotProduct x _ v
            linearIndependent_normalFrame := fun x =>
              ((F.linearIndependent_normalFrame x).comp _ eN.symm.injective).map'
                L.toLinearMap L.ker }, fun _ _ => rfl, fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro x j
    exact stabilizeInclusion_fin_apply h (f.toFun x) j
  · intro i x j
    have he : eN.symm ⟨i, by have := i.2; omega⟩ = .inl i := (Equiv.symm_apply_eq _).2 rfl
    change R (F.normalFrame (eN.symm ⟨i, _⟩) x) j = _
    rw [he]
    exact stabilizeInclusion_fin_apply h (f.normalFrame i x) j
  · intro b x
    have he : eN.symm ⟨m - k + b, by have := b.2; omega⟩ = .inr b :=
      (Equiv.symm_apply_eq _).2 rfl
    change R (F.normalFrame (eN.symm ⟨m - k + b, _⟩) x) = _
    rw [he]
    funext j
    rw [hR]
    change Sum.elim (0 : Fin m → ℝ) (Pi.single b (1 : ℝ)) (eA.symm j) = _
    rw [heA, sumElim_finSumFinEquiv_symm h]
    split_ifs with hj
    · rw [Pi.zero_apply, Pi.single_apply, if_neg]
      intro hjb
      have := congrArg Fin.val hjb
      simp only at this
      omega
    · rw [Pi.single_apply, Pi.single_apply]
      refine if_congr ⟨fun hc => Fin.ext ?_, fun hc => Fin.ext ?_⟩ rfl rfl
      · have := congrArg Fin.val hc
        simp only at this ⊢
        omega
      · have := congrArg Fin.val hc
        simp only at this ⊢
        omega

theorem dFraming_stabilize_printed {k m n : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin k)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M]
    (τ : DFraming I M (Fintype.card (Fin m))) (hk : k ≤ m) (h : m ≤ n) (x : M)
    (b : EuclideanSpace ℝ
      (Fin (Fintype.card (Fin n) - Module.finrank ℝ (EuclideanSpace ℝ (Fin k)))))
    (v : EuclideanSpace ℝ (Fin k)) :
    (standardSplit n k (hk.trans h)).symm
        ((τ.stabilize (Fintype.card (Fin n)) (by simpa using h)).toFraming.toTrivialization
          ⟨x, (b, v)⟩).2 =
      fun j => Sum.elim
        ((standardSplit m k hk).symm (τ.toFraming.toTrivialization
          ⟨x, ((DFraming.finSplit _ _ _ τ.finrank_le (by simpa using h) b).1, v)⟩).2)
        (fun c : Fin (n - m) => (DFraming.finSplit _ _ _ τ.finrank_le (by simpa using h) b).2
          (finCongr (by simp) c))
        ((finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h))).symm j) := by
  have h' : Fintype.card (Fin m) ≤ Fintype.card (Fin n) := by simpa using h
  obtain ⟨h1, h2⟩ := dFraming_stabilize_apply τ (Fintype.card (Fin n)) h' x b v
  set Q := (τ.toFraming.toTrivialization
    ⟨x, ((DFraming.finSplit _ _ _ τ.finrank_le h' b).1, v)⟩).2 with hQ
  have hQ2 := fun i => (standardSplit_apply m k hk ((standardSplit m k hk).symm Q)).1 i
  have hQ1 := fun c => (standardSplit_apply m k hk ((standardSplit m k hk).symm Q)).2 c
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hQ1 hQ2
  rw [ContinuousLinearEquiv.symm_apply_eq]
  refine Prod.ext ?_ ?_
  · apply (DFraming.finSplit _ _ _ τ.finrank_le h').injective
    rw [h1]
    refine Prod.ext ?_ ?_
    · ext c
      have hc := c.2
      simp only [Fintype.card_fin, finrank_euclideanSpace_fin] at hc
      rw [hQ1]
      change _ = Sum.elim _ _ ((finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h))).symm
        ⟨k + c, _⟩)
      rw [sumElim_finSumFinEquiv_symm h, dif_pos (by simp only; omega)]
    · ext c
      have hc := c.2
      simp only [Fintype.card_fin] at hc
      change _ = Sum.elim _ _ ((finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h))).symm
        ⟨k + (Fintype.card (Fin m) - Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) + c), _⟩)
      have hlt : ¬(k + (Fintype.card (Fin m) - Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) +
          (c : ℕ)) < m) := by
        simp only [Fintype.card_fin, finrank_euclideanSpace_fin]
        omega
      rw [sumElim_finSumFinEquiv_symm h, dif_neg hlt]
      refine congrArg (DFraming.finSplit _ _ _ τ.finrank_le h' b).2.ofLp (Fin.ext ?_)
      simp only [finCongr_apply, Fin.val_cast, Fintype.card_fin, finrank_euclideanSpace_fin]
      omega
  · rw [h2]
    ext i
    rw [hQ2]
    change _ = Sum.elim _ _ ((finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h))).symm
      ⟨i, _⟩)
    rw [sumElim_finSumFinEquiv_symm h, dif_pos (by simp only; omega)]
    rfl

theorem toDFramingStd_stabilize_fin {k m n : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin k)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (f : NormallyFramedImmersion I M (Fin (m - k)) (Fin m)) (hk : k ≤ m) (h : m ≤ n)
    (g : NormallyFramedImmersion I M (Fin (n - k)) (Fin n))
    (hg : ∀ x j, g.toFun x j = (f.stabilize (Fin (n - m))).toFun x
      ((finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h))).symm j))
    (hν : ∀ i x j, g.normalFrame i x j = (f.stabilize (Fin (n - m))).normalFrame
      ((finSumFinEquiv.trans (finCongr (by omega : m - k + (n - m) = n - k))).symm i) x
      ((finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h))).symm j))
    (x : M)
    (b : EuclideanSpace ℝ
      (Fin (Fintype.card (Fin n) - Module.finrank ℝ (EuclideanSpace ℝ (Fin k)))))
    (v : EuclideanSpace ℝ (Fin k)) :
    g.toDFramingStd.toFraming.toTrivialization ⟨x, (b, v)⟩ =
      (f.toDFramingStd.stabilize (Fintype.card (Fin n))
        (by simpa using h)).toFraming.toTrivialization ⟨x, (b, v)⟩ := by
  set F := f.stabilize (Fin (n - m)) with hF
  set eA : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h)) with heA
  set eN : Fin (m - k) ⊕ Fin (n - m) ≃ Fin (n - k) :=
    finSumFinEquiv.trans (finCongr (by omega : m - k + (n - m) = n - k)) with heN
  let L : (Fin m ⊕ Fin (n - m) → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ eA.symm
  let R : (Fin m ⊕ Fin (n - m) → ℝ) →L[ℝ] (Fin n → ℝ) := L.toContinuousLinearEquiv
  have hfun : g.toFun = R ∘ F.toFun := funext fun y => funext (hg y)
  have hmf : ∀ w, mfderivVec I g.toFun x w = R (mfderivVec I F.toFun x w) := fun w => by
    unfold mfderivVec
    rw [hfun, mfderiv_comp x R.mdifferentiableAt
      (F.contMDiff_toFun.mdifferentiableAt (by simp)), ContinuousLinearMap.mfderiv_eq]
    rfl
  have hbb : ∀ a : Fin (n - k) → ℝ, g.blackboardFrame x (a, v) =
      R (F.blackboardFrame x (a ∘ eN, v)) := fun a => by
    funext j
    rw [blackboardFrame_apply, blackboardFrame_apply, Pi.add_apply, hmf]
    change _ + _ = (∑ t, (a ∘ eN) t • F.normalFrame t x) (eA.symm j) +
      mfderivVec I F.toFun x v (eA.symm j)
    congr 1
    simp only [Finset.sum_apply, Pi.smul_apply, hν]
    exact Fintype.sum_equiv eN.symm _ _ fun i => by simp
  refine Prod.ext rfl ((standardSplit n k (hk.trans h)).symm.injective ?_)
  rw [dFraming_stabilize_printed f.toDFramingStd hk h x b v]
  change (standardSplit n k (hk.trans h)).symm (standardSplit n k (hk.trans h)
    (g.blackboardFrame x (reindexFrame (finCongr (card_sub_finrank n k)) b, v))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply, hbb,
    ← Sum.elim_comp_inl_inr (reindexFrame (finCongr (card_sub_finrank n k)) b ∘ eN),
    blackboardFrame_stabilize]
  funext j
  change Sum.elim _ _ (eA.symm j) = Sum.elim _ _ (eA.symm j)
  refine congrFun (congrArg₂ Sum.elim ?_ ?_) _
  · rw [toDFramingStd_apply f hk, ContinuousLinearEquiv.symm_apply_apply]
    congr 2
  · funext c
    exact congrArg b.ofLp (Fin.ext (congrArg (· + (c : ℕ)) (card_sub_finrank m k)))

end Manifold.NormallyFramedImmersion
