import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.ClosedTorsion

/-!
# The torsion of a subdivision for any representation

A linear subdivision changes the torsion with coefficients in a representation only by the
determinant of one of its values: on each simplex of the coarse triangulation the map of the
subdivision is that of the trivial coefficients moved by transports within the simplex. For
unimodular representations this is `SpineCalculus.matTorsion_coneMat_eq_trivial_of_subdivision`.

## Main definitions

* `Checks.SimplicialTorsion.detRange`: the determinants of the values of a representation.

## Main results

* `Checks.SimplicialTorsion.exists_matTorsion_coneMat_eq_mul_trivial`
-/

noncomputable section

open Matrix

namespace Checks.SimplicialTorsion

open SpineCalculus SpineCalculus.Torsion SpineCalculus.Singular AbstractSimplicialComplex

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {F : Type} [Field F] {r : ℕ}
  {T A : TriangulationB X} (γ : ∀ x, Path.Homotopic.Quotient x₀ x)
  (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) F)

/-- The determinants of the values of a representation. -/
def detRange : Subgroup Fˣ :=
  (Matrix.GeneralLinearGroup.det.comp ρ).range

/-- **A subdivision.** The torsion of the cone is the torsion with trivial coefficients times the
determinant of a value of the representation. -/
theorem exists_matTorsion_coneMat_eq_mul_trivial (h : IsLinearSubdivision T A)
    {P P₁ : ∀ k, Matrix (A.Simplex k × Fin r) (T.Simplex k × Fin r) F}
    (hP₁ : HasAcyclicRestrictions T A γ P₁) (hM₁ : IsSubdivisionMap T A γ 1 P₁)
    (hM : IsSubdivisionMap T A γ ρ P) :
    ∃ u ∈ detRange ρ, matTorsion (coneMat (A.twistedBoundary ρ γ) (T.twistedBoundary ρ γ) P) =
      (u : F) * matTorsion
        (coneMat (A.twistedBoundary (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F) γ)
          (T.twistedBoundary (1 : _ →* Matrix.GeneralLinearGroup (Fin r) F) γ) P₁) := by
  classical
  -- an order of the simplices of `T` that extends inclusion
  let N := Fintype.card (Finset (Fin T.numVertices))
  let lab : Finset (Fin T.numVertices) → ℕ := fun u => u.card * N + Fintype.equivFin _ u
  have hlt : ∀ u w : Finset (Fin T.numVertices), u.card < w.card → lab u < lab w :=
      fun u w huw => by
    have h1 : (u.card + 1) * N ≤ w.card * N := Nat.mul_le_mul_right N huw
    have h2 := (Fintype.equivFin (Finset (Fin T.numVertices)) u).2
    simp only [lab]
    nlinarith
  have hinj : ∀ u w, lab u = lab w → u = w := fun u w e => by
    rcases lt_trichotomy u.card w.card with hc | hc | hc
    · exact absurd e (hlt u w hc).ne
    · simp only [lab, hc] at e
      exact (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel e))
    · exact absurd e (hlt w u hc).ne'
  have hmono : ∀ u w : Finset (Fin T.numVertices), u ⊆ w → lab u ≤ lab w := fun u w huw => by
    rcases (Finset.card_le_card huw).eq_or_lt with hc | hc
    · rw [Finset.eq_of_subset_of_card_le huw hc.ge]
    · exact (hlt u w hc).le
  let K := (T.numVertices + 1) * N
  have hK : ∀ u, lab u < K := fun u => by
    have h1 : u.card ≤ T.numVertices := (Finset.card_le_univ u).trans (Fintype.card_fin _).le
    have h2 := (Fintype.equivFin (Finset (Fin T.numVertices)) u).2
    simp only [lab, K]
    nlinarith [Nat.mul_le_mul_right N h1]
  let m := max A.numVertices T.numVertices
  have hιA : ∀ i, m < i → IsEmpty (A.Simplex i × Fin r) := fun i hi =>
    ⟨fun p => (A.isEmpty_simplex_of_numVertices_le (i := i) (by omega)).false p.1⟩
  have hιT : ∀ i, m < i → IsEmpty (T.Simplex i × Fin r) := fun i hi =>
    ⟨fun p => (T.isEmpty_simplex_of_numVertices_le (i := i) (by omega)).false p.1⟩
  let bA : ∀ n, A.Simplex n × Fin r → ℕ := fun _ p => lab (carrierFace T A p.1.1)
  let bT : ∀ n, T.Simplex n × Fin r → ℕ := fun _ q => lab q.1.1
  have tA : ∀ (ρ' : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) F) n x y,
      bA (n + 1) y < bA n x → A.twistedBoundary ρ' γ n x y = 0 := fun ρ' n x y hxy => by
    have := congrFun (congrFun (blockAt_twistedBoundary γ ρ' A x.1 y.1) x.2) y.2
    refine this.trans ?_
    have : (incidence A x.1 y.1 : F) = 0 := by_contra fun hne =>
      hxy.not_ge (hmono _ _ (carrierFace_mono T A (subset_of_incidence_ne_zero hne)))
    simp [this]
  have tT : ∀ (ρ' : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) F) n x y,
      bT (n + 1) y < bT n x → T.twistedBoundary ρ' γ n x y = 0 := fun ρ' n x y hxy => by
    have := congrFun (congrFun (blockAt_twistedBoundary γ ρ' T x.1 y.1) x.2) y.2
    refine this.trans ?_
    have : (incidence T x.1 y.1 : F) = 0 := by_contra fun hne =>
      hxy.not_ge (hmono _ _ (subset_of_incidence_ne_zero hne))
    simp [this]
  have tP : ∀ {ρ'} {P' : ∀ k, Matrix (A.Simplex k × Fin r) (T.Simplex k × Fin r) F},
      IsSubdivisionMap T A γ ρ' P' → ∀ n x y, bT n y < bA n x → P' n x y = 0 :=
    fun hM' n x y hxy => congrFun (congrFun (hM'.carried n x.1 y.1
      fun hc => hxy.not_ge (hmono _ _ hc)) x.2) y.2
  have hAz := fun ρ' n => A.twistedBoundary_mul_twistedBoundary (F := F) (k := r) ρ' γ n
  have hTz := fun ρ' n => T.twistedBoundary_mul_twistedBoundary (F := F) (k := r) ρ' γ n
  -- the blocks of the trivial coefficients are acyclic
  have hblock : ∀ j < K, matTorsion (coneMat
      (diagBlock bA bA j (p := fun n => n + 1) (A.twistedBoundary 1 γ))
      (diagBlock bT bT j (p := fun n => n + 1) (T.twistedBoundary 1 γ))
      (diagBlock bA bT j (p := id) P₁)) ≠ 0 := by
    intro j _
    refine matTorsion_diagBlock_ne_zero hιA hιT bA bT j _ _ P₁ (hAz 1) (hTz 1) hM₁.chain (tA 1)
      (tT 1) (tP hM₁) ?_ ?_
    all_goals
      set i := (_ : ℕ) with hi
      let S : Finset (Finset (Fin T.numVertices)) := Finset.univ.filter fun u => lab u < i
      have hS := hP₁ S fun u hu w hw => Finset.mem_filter.2
        ⟨Finset.mem_univ _, (hmono w u hw).trans_lt (Finset.mem_filter.1 hu).2⟩
      obtain ⟨s, hs⟩ := exists_matTorsion_coneMat_submatrix (F := F)
        (fun n => Equiv.subtypeEquivRight (p := fun p : A.Simplex n × Fin r => bA n p < i)
          (q := fun p => carrierFace T A p.1.1 ∈ S) fun p => by simp [S, bA])
        (fun n => Equiv.subtypeEquivRight (p := fun q : T.Simplex n × Fin r => bT n q < i)
          (q := fun q => q.1.1 ∈ S) fun q => by simp [S, bT])
        (fun l hl => ⟨fun p => (hιA l hl).false p.1⟩) (fun l hl => ⟨fun p => (hιT l hl).false p.1⟩)
      intro h0
      refine hS (mul_left_cancel₀ (intUnit_cast_ne_zero (F := F) s) ?_)
      rw [mul_zero, ← hs]
      exact h0
  -- the change of bases on the fine simplices
  let G : ∀ n, A.Simplex n → Matrix (Fin r) (Fin r) F := fun n s =>
    if hc : carrierFace T A s.1 ∈ T.faces then
      transportMat γ ρ ⟨_, hc⟩ (T.vertex ((carrierFace T A s.1).min' (T.nonempty_of_mem _ hc)))
        (A.vertex (s.vertex 0))
    else 1
  have hG : ∀ {n} (s : A.Simplex n) {t : Finset (Fin T.numVertices)} (ht : t ∈ T.faces),
      carrierFace T A s.1 = t → G n s = transportMat γ ρ ⟨t, ht⟩
        (T.vertex (t.min' (T.nonempty_of_mem t ht))) (A.vertex (s.vertex 0)) := by
    intro n s t ht e
    subst e
    simp only [G, dif_pos ht]
  have hGdet : ∀ n s, ∃ u ∈ detRange ρ, (G n s).det = ((u : Fˣ) : F) := fun n s => by
    simp only [G]
    split_ifs
    · unfold transportMat faceTransport
      split_ifs
      · exact ⟨_, ⟨_, rfl⟩, rfl⟩
      · exact ⟨1, one_mem _, by simp⟩
    · exact ⟨1, one_mem _, by simp⟩
  choose d hd hGdet using hGdet
  let D : ∀ n, Matrix (A.Simplex n × Fin r) (A.Simplex n × Fin r) F := fun n => simplexDiag (G n)
  have hDdet : ∀ n, (D n).det = ((∏ s, d n s : Fˣ) : F) := fun n => by
    simp only [D, det_simplexDiag, hGdet, Units.coe_prod]
  have hDu : ∀ n, IsUnit (D n).det := fun n => by rw [hDdet]; exact Units.isUnit _
  let M₂ : ∀ n, Matrix (A.Simplex n × Fin r) (A.Simplex (n + 1) × Fin r) F := fun n =>
    (D n)⁻¹ * (A.twistedBoundary ρ γ n * D (n + 1))
  let f₂ : ∀ n, Matrix (A.Simplex n × Fin r) (T.Simplex n × Fin r) F := fun n => (D n)⁻¹ * P n
  have hM₂ : ∀ n, D n * M₂ n = A.twistedBoundary ρ γ n * D (n + 1) := fun n =>
    Matrix.mul_nonsing_inv_cancel_left _ _ (hDu n)
  have hf₂ : ∀ n, D n * f₂ n = P n := fun n => Matrix.mul_nonsing_inv_cancel_left _ _ (hDu n)
  have hconj := matTorsion_coneMat_conj (M := A.twistedBoundary ρ γ) (M₂ := M₂)
    (M' := T.twistedBoundary ρ γ) (M'₂ := T.twistedBoundary ρ γ) (f := P) (f₂ := f₂) (D := D)
    (D' := fun _ => 1) hDu (fun n => by rw [det_one]; exact isUnit_one) hM₂
    (fun n => by rw [Matrix.one_mul, Matrix.mul_one]) (fun n => by rw [Matrix.mul_one, hf₂])
    hιA hιT
  let w : Fˣ := ∏ i ∈ Finset.range (m + 1), (∏ s, d i s) ^ ((-1 : ℤ) ^ i)
  have hw : w ∈ detRange ρ :=
    prod_mem fun i _ => zpow_mem (prod_mem fun s _ => hd i s) _
  rw [show (∏ i ∈ Finset.range (m + 1), (D i).det ^ ((-1 : ℤ) ^ i)) = (w : F) by
      simp only [w, hDdet, Units.coe_prod, Units.val_zpow_eq_zpow_val]] at hconj
  simp only [det_one, _root_.one_zpow, Finset.prod_const_one, mul_one] at hconj
  -- the blocks of the changed map
  have hM₂b : ∀ n p s, G n p * blockAt (M₂ n) p s =
      (incidence A p s : F) •
        ((ρ (A.edgeLoop γ (s.vertex 0) (p.vertex 0)) : Matrix (Fin r) (Fin r) F) * G (n + 1) s) :=
    fun n p s => by
      rw [← blockAt_simplexDiag_mul, hM₂, blockAt_mul_simplexDiag, blockAt_twistedBoundary,
        Matrix.smul_mul]
  have hGu : ∀ n s, IsUnit (G n s) := fun n s =>
    (Matrix.isUnit_iff_isUnit_det _).2 (by rw [hGdet]; exact Units.isUnit _)
  have eM : ∀ j, diagBlock bA bA j (p := fun n => n + 1) M₂ =
      diagBlock bA bA j (p := fun n => n + 1) (A.twistedBoundary 1 γ) := by
    intro j
    funext n
    ext ⟨⟨p, i⟩, hp⟩ ⟨⟨s, l⟩, hs⟩
    show blockAt (M₂ n) p s i l = blockAt (A.twistedBoundary 1 γ n) p s i l
    have e : carrierFace T A p.1 = carrierFace T A s.1 := hinj _ _ (hp.trans hs.symm)
    have ht := h.carrierFace_mem s.2.1
    refine congrFun (congrFun ((hGu n p).mul_left_cancel ?_) i) l
    rw [hM₂b, blockAt_twistedBoundary_one, Matrix.mul_smul, Matrix.mul_one, hG p ht e, hG s ht rfl]
    by_cases hinc : (incidence A p s : F) = 0
    · simp [hinc]
    congr 1
    have hps := subset_of_incidence_ne_zero hinc
    rw [h.edgeLoop_eq ρ γ ⟨_, ht⟩ s.2.1 subset_rfl (s.vertex_mem 0) (hps (p.vertex_mem 0))]
    show transportMat γ ρ ⟨_, ht⟩ _ _ * transportMat γ ρ ⟨_, ht⟩ _ _ = _
    rw [transportMat_trans γ ρ ⟨_, ht⟩
      (coords_vertex_self (Finset.min'_mem _ _)) (coords_vertex_mem_closedFace (s.vertex_mem 0))
      (coords_vertex_mem_closedFace (hps (p.vertex_mem 0)))]
  have ef : ∀ j, diagBlock bA bT j (p := id) f₂ = diagBlock bA bT j (p := id) P₁ := by
    intro j
    funext n
    ext ⟨⟨s, i⟩, hs⟩ ⟨⟨t, l⟩, ht⟩
    show blockAt (f₂ n) s t i l = blockAt (P₁ n) s t i l
    have e : carrierFace T A s.1 = t.1 := hinj _ _ (hs.trans ht.symm)
    refine congrFun (congrFun ((hGu n s).mul_left_cancel ?_) i) l
    rw [← blockAt_simplexDiag_mul, hf₂,
      IsSubdivisionMap.blockAt_eq_transport γ ρ h hP₁ hM₁ hM s t, hG s t.2.1 e]
    have hv : T.vertex (t.vertex 0) = T.vertex (t.1.min' (T.nonempty_of_mem t.1 t.2.1)) :=
      congrArg T.vertex (Finset.orderEmbOfFin_zero t.2.2 (Nat.succ_pos n))
    rw [hv]
  have eT : ∀ j, diagBlock bT bT j (p := fun n => n + 1) (T.twistedBoundary ρ γ) =
      diagBlock bT bT j (p := fun n => n + 1) (T.twistedBoundary 1 γ) := by
    intro j
    funext n
    ext ⟨⟨u, i⟩, hu⟩ ⟨⟨t, l⟩, ht⟩
    have e : u.1 = t.1 := hinj _ _ (hu.trans ht.symm)
    have := congrArg Finset.card e
    rw [u.2.2, t.2.2] at this
    omega
  have hM₂z : ∀ n, M₂ n * M₂ (n + 1) = 0 := fun n => by
    have h0 : D n * (M₂ n * M₂ (n + 1)) = 0 := by
      rw [← Matrix.mul_assoc, hM₂, Matrix.mul_assoc, hM₂, ← Matrix.mul_assoc, hAz ρ,
        Matrix.zero_mul]
    rw [← Matrix.nonsing_inv_mul_cancel_left _ (M₂ n * M₂ (n + 1)) (hDu n), h0, Matrix.mul_zero]
  have hf₂c : ∀ n, M₂ n * f₂ (n + 1) = f₂ n * T.twistedBoundary ρ γ n := fun n => by
    simp only [M₂, f₂]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ (hDu (n + 1)),
      hM.chain, Matrix.mul_assoc]
  have tM₂ : ∀ n x y, bA (n + 1) y < bA n x → M₂ n x y = 0 := fun n x y hxy => by
    have hinc : (incidence A x.1 y.1 : F) = 0 := by_contra fun hne =>
      hxy.not_ge (hmono _ _ (carrierFace_mono T A (subset_of_incidence_ne_zero hne)))
    have h1 : blockAt (M₂ n) x.1 y.1 = 0 := (hGu n x.1).mul_left_cancel (by
      rw [hM₂b, hinc, zero_smul, Matrix.mul_zero])
    exact congrFun (congrFun h1 x.2) y.2
  have tf₂ : ∀ n x y, bT n y < bA n x → f₂ n x y = 0 := fun n x y hxy => by
    have h1 : blockAt (f₂ n) x.1 y.1 = 0 := (hGu n x.1).mul_left_cancel (by
      rw [← blockAt_simplexDiag_mul, hf₂, hM.carried n x.1 y.1
        (fun hc => hxy.not_ge (hmono _ _ hc)), Matrix.mul_zero])
    exact congrFun (congrFun h1 x.2) y.2
  obtain ⟨s, hs⟩ := exists_matTorsion_coneMat_blockTriangular (F := F) (m := m) K bA bT
    (fun n x => hK _) (fun n x => hK _) hιA hιT
  refine ⟨w⁻¹, inv_mem hw, ?_⟩
  rw [Units.val_inv_eq_inv_val, eq_inv_mul_iff_mul_eq₀ w.ne_zero, ← hconj,
    hs M₂ _ f₂ hM₂z (hTz ρ) hf₂c tM₂ (tT ρ) tf₂ (fun j hj => by
      rw [eM, eT, ef]
      exact hblock j hj),
    hs _ _ P₁ (hAz 1) (hTz 1) hM₁.chain (tA 1) (tT 1) (tP hM₁) hblock]
  exact congrArg _ (Finset.prod_congr rfl fun j _ => by rw [eM, eT, ef])

end Checks.SimplicialTorsion

end
