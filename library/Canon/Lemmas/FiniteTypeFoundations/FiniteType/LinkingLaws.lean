/-
The linking matrices of composites, juxtapositions and identities.
-/
import Canon.FiniteTypeFoundations.Cobordism.TensorClass
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Identity
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkingInvariance
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.TensorPresents

/-!
# The laws of linking matrices

The linking matrix of a Lagrangian cobordism is the one matrix which expands the classes standing
for longitudes in those standing for meridians.  Pushed into a composite or a juxtaposition the
expansions of the factors give that of the result.

## Main results

* `FiniteTypeFoundations.Cobordism.IsLagrangian.isLinkingMatrix_iff`
* `FiniteTypeFoundations.hasLinking_comp`, `hasLinking_tensor`, `hasLinking_identity`
-/

open Matrix Set

noncomputable section

namespace FiniteTypeFoundations

variable {g h f g' f' : ℕ}

/-- The linking matrix of a Lagrangian cobordism is the matrix which expands the classes standing
for longitudes in those standing for meridians. -/
theorem Cobordism.IsLagrangian.isLinkingMatrix_iff {M : Cobordism g f} (hM : M.IsLagrangian)
    {L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ} :
    M.IsLinkingMatrix L ↔ ∀ b, M.longitudeClass b = ∑ a, L a b • M.meridianClass a := by
  refine ⟨fun ⟨T, _, hTM, hL⟩ => hL.classes hTM, fun h => ?_⟩
  obtain ⟨L', T, hT, hTM, hL'⟩ := hM.exists_isLinkingMatrix
  obtain rfl : L = L' := by
    ext a b
    refine sub_eq_zero.1 (hTM.meridianClass_independent hT (fun c => L c b - L' c b) ?_ a)
    rw [Finset.sum_congr rfl fun c _ => sub_zsmul _ (L c b) (L' c b), Finset.sum_add_distrib,
      Finset.sum_neg_distrib, add_neg_eq_zero, ← h b, hL'.classes hTM b]
  exact ⟨T, hT, hTM, hL'⟩

/-- The expansions of a class of block shape. -/
theorem LagrangianClass.HasLinking.classes_blocks {c : LagrangianClass g f}
    {A : Matrix (Fin g) (Fin f) ℤ} {B : Matrix (Fin f) (Fin f) ℤ}
    (hc : c.HasLinking (fromBlocks 0 A Aᵀ B)) :
    ∃ M : Cobordism g f, Quot.mk _ M = c.1 ∧ M.IsLagrangian ∧
      (∀ t, M.longitudeClass (.inl t) = ∑ s, A t s • M.meridianClass (.inr s)) ∧
      ∀ s, M.longitudeClass (.inr s) = ∑ t, A t s • M.meridianClass (.inl t) +
        ∑ r, B r s • M.meridianClass (.inr r) := by
  obtain ⟨M, hMc, hL⟩ := hc
  obtain ⟨M₀, hM₀, hM₀'⟩ := c.2
  have hM := hM₀'.of_equivalent (Cobordism.equivalent_of_mk_eq (hM₀.trans hMc.symm))
  have e := hM.isLinkingMatrix_iff.1 hL
  exact ⟨M, hMc, hM, fun t => by simp [e, Fintype.sum_sum_type],
    fun s => by simp [e, Fintype.sum_sum_type]⟩

/-- The arithmetic of composing two expansions. -/
theorem compose_expansions {V : Type*} [AddCommGroup V] {α β : Fin g → V} {a b : Fin h → V}
    {c d : Fin f → V} {A : Matrix (Fin g) (Fin h) ℤ} {B : Matrix (Fin h) (Fin h) ℤ}
    {A' : Matrix (Fin h) (Fin f) ℤ} {B' : Matrix (Fin f) (Fin f) ℤ}
    (hα : ∀ t, α t = ∑ s, A t s • a s) (hb : ∀ s, b s = ∑ t, A t s • β t + ∑ r, B r s • a r)
    (ha : ∀ s, a s = ∑ u, A' s u • c u) (hd : ∀ u, d u = ∑ s, A' s u • b s + ∑ v, B' v u • c v) :
    (∀ t, α t = ∑ u, (A * A') t u • c u) ∧
      ∀ u, d u = ∑ t, (A * A') t u • β t + ∑ v, (B' + A'ᵀ * B * A') v u • c v := by
  have swap : ∀ {m n : ℕ} (p : Fin m → ℤ) (q : Fin m → Fin n → ℤ) (x : Fin n → V),
      ∑ i, p i • ∑ k, q i k • x k = ∑ k, (∑ i, p i * q i k) • x k := fun p q x => by
    simp only [Finset.smul_sum, Finset.sum_smul, mul_smul]
    exact Finset.sum_comm
  refine ⟨fun t => ?_, fun u => ?_⟩
  · rw [hα, Finset.sum_congr rfl fun s _ => congrArg (A t s • ·) (ha s)]
    exact swap (fun s => A t s) (fun s u => A' s u) c
  · have hBA : ∀ s, b s = ∑ t, A t s • β t + ∑ v, (Bᵀ * A') s v • c v := fun s => by
      rw [hb, Finset.sum_congr rfl fun r _ => congrArg (B r s • ·) (ha r)]
      exact congrArg (_ + ·) (swap (fun r => B r s) (fun r v => A' r v) c)
    rw [hd, Finset.sum_congr rfl fun s _ => congrArg (A' s u • ·) (hBA s)]
    simp only [smul_add, Finset.sum_add_distrib]
    rw [swap (fun s => A' s u) (fun s t => A t s) β,
      swap (fun s => A' s u) (fun s v => (Bᵀ * A') s v) c, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun t _ => congrArg (· • β t) (by
        simp [Matrix.mul_apply, mul_comm])
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [← add_smul]
      congr 1
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
        Finset.mul_sum]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring

/-- Classes pushed along maps which commute on a surface agree. -/
theorem firstHomologyMap_comm {X Y Y' Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Y'] [TopologicalSpace Z] {u : C(X, Y)} {v : C(Y, Z)} {u' : C(X, Y')}
    {v' : C(Y', Z)} (e : ∀ x, v (u x) = v' (u' x)) (a : firstHomology X) :
    firstHomologyMap v (firstHomologyMap u a) = firstHomologyMap v' (firstHomologyMap u' a) := by
  rw [show firstHomologyMap v (firstHomologyMap u a) = firstHomologyMap (v.comp u) a from
      (SingularHomology.integralH1.map_comp_apply v u a).symm,
    show v.comp u = v'.comp u' from ContinuousMap.ext e]
  exact SingularHomology.integralH1.map_comp_apply v' u' a

/-- **The linking matrix of a composite.** -/
theorem hasLinking_comp {c : LagrangianClass g h} {d : LagrangianClass h f}
    {A : Matrix (Fin g) (Fin h) ℤ} {B : Matrix (Fin h) (Fin h) ℤ}
    {A' : Matrix (Fin h) (Fin f) ℤ} {B' : Matrix (Fin f) (Fin f) ℤ}
    (hc : c.HasLinking (fromBlocks 0 A Aᵀ B)) (hd : d.HasLinking (fromBlocks 0 A' A'ᵀ B')) :
    (LagrangianClass.comp c d).HasLinking
      (fromBlocks 0 (A * A') (A * A')ᵀ (B' + A'ᵀ * B * A')) := by
  obtain ⟨M, hMc, hM, hMl, hMr⟩ := hc.classes_blocks
  obtain ⟨N, hNd, hN, hNl, hNr⟩ := hd.classes_blocks
  obtain ⟨P, hP⟩ := Cobordism.exists_isComposite M N
  have hPc : Quot.mk _ P = (LagrangianClass.comp c d).1 := by
    show _ = CobordismClass.comp c.1 d.1
    rw [← hMc, ← hNd]
    exact (CobordismClass.comp_mk hP).symm
  refine ⟨P, hPc, (hM.of_isComposite hP hN).isLinkingMatrix_iff.2 ?_⟩
  obtain ⟨i, j, -, -, -, hmeet, htop, hbot, -⟩ := hP
  have hseam : ∀ x, i (M.bottom x) = j (N.top x) := fun x =>
    (hmeet _ _).2 ⟨x, rfl, rfl⟩
  have et : ∀ x, firstHomologyMap P.top x = firstHomologyMap i (firstHomologyMap M.top x) :=
    fun x => by
      rw [show P.top = i.comp M.top from ContinuousMap.ext htop]
      exact SingularHomology.integralH1.map_comp_apply i M.top x
  have eb : ∀ x, firstHomologyMap P.bottom x = firstHomologyMap j (firstHomologyMap N.bottom x) :=
    fun x => by
      rw [show P.bottom = j.comp N.bottom from ContinuousMap.ext hbot]
      exact SingularHomology.integralH1.map_comp_apply j N.bottom x
  obtain ⟨h₁, h₂⟩ := compose_expansions (A := A) (B := B) (A' := A') (B' := B')
    (α := fun t => firstHomologyMap i (M.longitudeClass (.inl t)))
    (β := fun t => firstHomologyMap i (M.meridianClass (.inl t)))
    (a := fun s => firstHomologyMap i (M.meridianClass (.inr s)))
    (b := fun s => firstHomologyMap i (M.longitudeClass (.inr s)))
    (c := fun u => firstHomologyMap j (N.meridianClass (.inr u)))
    (d := fun u => firstHomologyMap j (N.longitudeClass (.inr u)))
    (fun t => by simp only [hMl, map_sum, map_zsmul])
    (fun s => by simp only [hMr, map_add, map_sum, map_zsmul])
    (fun s => (firstHomologyMap_comm hseam _).trans (by
      rw [show firstHomologyMap N.top (loopClassInt (alphaLoop s)) = N.longitudeClass (.inl s)
        from rfl, hNl]
      simp only [map_sum, map_zsmul]))
    (fun u => by
      simp only [hNr, map_add, map_sum, map_zsmul]
      exact congrArg (· + _) (Finset.sum_congr rfl fun s _ =>
        congrArg (A' s u • ·) (firstHomologyMap_comm hseam _).symm))
  rintro (t | u)
  · refine (et _).trans ((h₁ t).trans ?_)
    simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₁, Matrix.zero_apply,
      zero_smul, Finset.sum_const_zero, zero_add, transpose_apply]
    exact Finset.sum_congr rfl fun u _ => congrArg ((A * A') t u • ·) (eb _).symm
  · refine (eb _).trans ((h₂ u).trans ?_)
    simp only [Fintype.sum_sum_type, fromBlocks_apply₁₂, fromBlocks_apply₂₂]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun t _ => congrArg (_ • ·) (et _).symm)
      (Finset.sum_congr rfl fun v _ => congrArg (_ • ·) (eb _).symm)

/-- A summand carries the classes of the based loops to those of the handles it becomes. -/
theorem IsSummandMap.map_loopClassInt {n N : ℕ} {L : C(standardSurface n, standardSurface N)}
    {ℓ : C(ℝ, ℝ)} {idx : Fin n → Fin N} (hL : IsSummandMap L ℓ idx) (i : Fin n) :
    firstHomologyMap L (loopClassInt (alphaLoop i)) = loopClassInt (alphaLoop (idx i)) ∧
      firstHomologyMap L (loopClassInt (betaLoop i)) = loopClassInt (betaLoop (idx i)) := by
  have key : ∀ {γ : Path (surfaceBasepoint n) (surfaceBasepoint n)}
      {δ : Path (surfaceBasepoint N) (surfaceBasepoint N)},
      δ.Homotopic ((hL.edge.trans (γ.map L.continuous)).trans hL.edge.symm) →
      firstHomologyMap L (loopClassInt γ) = loopClassInt δ := fun {γ δ} e => by
    have e' : loopClassInt δ =
        loopClassInt ((hL.edge.trans (γ.map L.continuous)).trans hL.edge.symm) := by
      unfold loopClassInt
      rw [Path.Homotopic.Quotient.eq.2 e]
    rw [e', loopClassInt_conj]
    exact firstHomologyMap_loopClassInt L γ
  exact ⟨key (hL.alphaLoop_homotopic i), key (hL.betaLoop_homotopic i)⟩

/-- **The linking matrix of a juxtaposition.** -/
theorem hasLinking_tensor {c : LagrangianClass g f} {d : LagrangianClass g' f'}
    {L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ}
    {L' : Matrix (ArcIndex g' f') (ArcIndex g' f') ℤ}
    (hc : c.HasLinking L) (hd : d.HasLinking L') :
    (LagrangianClass.tensor c d).HasLinking
      ((fromBlocks L 0 0 L').reindex
        ((Equiv.sumSumSumComm (Fin g) (Fin f) (Fin g') (Fin f')).trans
          (Equiv.sumCongr finSumFinEquiv finSumFinEquiv))
        ((Equiv.sumSumSumComm (Fin g) (Fin f) (Fin g') (Fin f')).trans
          (Equiv.sumCongr finSumFinEquiv finSumFinEquiv))) := by
  obtain ⟨M, hMc, hL⟩ := hc
  obtain ⟨N, hNd, hL'⟩ := hd
  have lag : ∀ {m n : ℕ} {x : LagrangianClass m n} {K : Cobordism m n}, Quot.mk _ K = x.1 →
      K.IsLagrangian := fun {m n x K} e => by
    obtain ⟨K₀, e₀, h₀⟩ := x.2
    exact h₀.of_equivalent (Cobordism.equivalent_of_mk_eq (e₀.trans e.symm))
  have hM := lag hMc
  have hN := lag hNd
  obtain ⟨P, hP⟩ := Cobordism.exists_isTensor M N
  have hPc : Quot.mk _ P = (LagrangianClass.tensor c d).1 := by
    show _ = c.1.tensor d.1
    rw [← hMc, ← hNd]
    exact (CobordismClass.tensor_mk hP).symm
  refine ⟨P, hPc, (hP.isLagrangian hM hN).isLinkingMatrix_iff.2 fun b => ?_⟩
  obtain ⟨i, j, -, -, -, -, t₁, t₂, b₁, b₂, -, -⟩ := hP
  have step : ∀ {m n : ℕ} {Y : Type} [TopologicalSpace Y] (u : C(standardSurface m, P.carrier))
      (v : C(standardSurface n, Y)) (w : C(Y, P.carrier))
      (S : C(standardSurface n, standardSurface m)),
      (∀ x, u (S x) = w (v x)) → ∀ x, firstHomologyMap w (firstHomologyMap v x) =
        firstHomologyMap u (firstHomologyMap S x) :=
    fun u v w S e x => (firstHomologyMap_comm e x).symm
  have hl : ∀ a, firstHomologyMap i (M.longitudeClass a) =
        P.longitudeClass (Sum.map (Fin.castAdd g') (Fin.castAdd f') a) ∧
      firstHomologyMap i (M.meridianClass a) =
        P.meridianClass (Sum.map (Fin.castAdd g') (Fin.castAdd f') a) := by
    rintro (a | a) <;> constructor
    · exact (step _ _ _ _ t₁ _).trans
        (congrArg _ ((isSummandMap_sumLeft g g').map_loopClassInt a).1)
    · exact (step _ _ _ _ t₁ _).trans
        (congrArg _ ((isSummandMap_sumLeft g g').map_loopClassInt a).2)
    · exact (step _ _ _ _ b₁ _).trans
        (congrArg _ ((isSummandMap_sumLeft f f').map_loopClassInt a).2)
    · exact (step _ _ _ _ b₁ _).trans
        (congrArg _ ((isSummandMap_sumLeft f f').map_loopClassInt a).1)
  have hr : ∀ a, firstHomologyMap j (N.longitudeClass a) =
        P.longitudeClass (Sum.map (Fin.natAdd g) (Fin.natAdd f) a) ∧
      firstHomologyMap j (N.meridianClass a) =
        P.meridianClass (Sum.map (Fin.natAdd g) (Fin.natAdd f) a) := by
    rintro (a | a) <;> constructor
    · exact (step _ _ _ _ t₂ _).trans
        (congrArg _ ((isSummandMap_sumRight g g').map_loopClassInt a).1)
    · exact (step _ _ _ _ t₂ _).trans
        (congrArg _ ((isSummandMap_sumRight g g').map_loopClassInt a).2)
    · exact (step _ _ _ _ b₂ _).trans
        (congrArg _ ((isSummandMap_sumRight f f').map_loopClassInt a).2)
    · exact (step _ _ _ _ b₂ _).trans
        (congrArg _ ((isSummandMap_sumRight f f').map_loopClassInt a).1)
  set J := (Equiv.sumSumSumComm (Fin g) (Fin f) (Fin g') (Fin f')).trans
    (Equiv.sumCongr (finSumFinEquiv (m := g) (n := g')) (finSumFinEquiv (m := f) (n := f')))
    with hJ
  have jl : ∀ a, J (.inl a) = Sum.map (Fin.castAdd g') (Fin.castAdd f') a := by
    rintro (a | a) <;> rfl
  have jr : ∀ a, J (.inr a) = Sum.map (Fin.natAdd g) (Fin.natAdd f) a := by
    rintro (a | a) <;> rfl
  obtain ⟨x, rfl⟩ := J.surjective b
  simp only [← J.sum_comp, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
    Fintype.sum_sum_type (α₁ := ArcIndex g f)]
  rcases x with a | a
  · simp only [fromBlocks_apply₁₁, fromBlocks_apply₂₁, Matrix.zero_apply, zero_smul,
      Finset.sum_const_zero, add_zero, jl]
    rw [← (hl a).1, hM.isLinkingMatrix_iff.1 hL a, map_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [map_zsmul, (hl c).2]
  · simp only [fromBlocks_apply₁₂, fromBlocks_apply₂₂, Matrix.zero_apply, zero_smul,
      Finset.sum_const_zero, zero_add, jr]
    rw [← (hr a).1, hN.isLinkingMatrix_iff.1 hL' a, map_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [map_zsmul, (hr c).2]

/-- **The linking matrix of the identity.** -/
theorem hasLinking_identity (g : ℕ) :
    (LagrangianClass.mk (Cobordism.identity g) (Cobordism.isLagrangian_identity g)).HasLinking
      (fromBlocks 0 1 1 0) := by
  refine ⟨_, rfl, (Cobordism.isLagrangian_identity g).isLinkingMatrix_iff.2 fun b => ?_⟩
  have e := LinearMap.congr_fun (Cobordism.firstHomologyMap_identity_ends g).2.2
  cases b with
  | inl i =>
    refine Eq.trans (e (loopClassInt (alphaLoop i))) ?_
    simp [Fintype.sum_sum_type, Matrix.one_apply, Cobordism.meridianClass]
  | inr i =>
    refine Eq.trans (e (loopClassInt (betaLoop i))).symm ?_
    simp [Fintype.sum_sum_type, Matrix.one_apply, Cobordism.meridianClass]

end FiniteTypeFoundations

end
