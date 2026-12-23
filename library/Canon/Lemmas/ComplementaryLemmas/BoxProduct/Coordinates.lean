/-
The box product of orthogonal spectra in coordinates.
-/
import Canon.Lemmas.ComplementaryLemmas.BoxProduct.Evaluation
import Canon.Lemmas.ComplementaryLemmas.BoxProduct.Universal

/-!
# The box product in coordinates

In coordinates, a pairing of coordinate-free orthogonal spectra is a bimorphism, and the box product
of two coordinate-free spectra is a smash product of the coordinatized spectra.

## Main definitions

* `coordinates`: the bimorphism of a pairing.
* `coordinateSmashProduct`: the box product as a smash product of coordinatized spectra.
-/

open CategoryTheory KTop Topology CoordinateFreeOrthogonalSpectrum
open scoped OnePoint Matrix

noncomputable section

namespace ComplementaryLemmas.BoxProduct

/-- The isometry `(x, y) ↦ (x, y)` of `ℝⁿ ⊕ ℝᵐ` with `ℝᵏ`, `n + m = k`. -/
def join {n m k : ℕ} (h : n + m = k) : (realSum n m).carrier ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun z := WithLp.toLp 2 (blockVec h (WithLp.ofLp z.fst) (WithLp.ofLp z.snd))
  invFun z := WithLp.toLp 2 (WithLp.toLp 2 fun i => z (Fin.cast h (Fin.castAdd m i)),
    WithLp.toLp 2 fun i => z (Fin.cast h (Fin.natAdd n i)))
  map_add' x y := PiLp.ext fun j => by
    simp only [blockVec_apply, PiLp.add_apply, WithLp.add_fst, WithLp.add_snd, WithLp.ofLp_add,
      Pi.add_apply]
    split_ifs <;> rfl
  map_smul' c x := PiLp.ext fun j => by
    simp only [blockVec_apply, PiLp.smul_apply, WithLp.smul_fst, WithLp.smul_snd, WithLp.ofLp_smul,
      Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> rfl
  left_inv z := by
    subst h
    refine WithLp.ofLp_injective 2 (Prod.ext
      (WithLp.ofLp_injective 2 (funext fun i => Fin.append_left _ _ i))
      (WithLp.ofLp_injective 2 (funext fun i => Fin.append_right _ _ i)))
  right_inv z := by
    subst h
    exact WithLp.ofLp_injective 2 Fin.append_castAdd_natAdd
  norm_map' z := by
    rw [WithLp.prod_norm_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine (EuclideanSpace.norm_eq _).trans (congrArg Real.sqrt ?_)
    exact sum_blockVec h (fun a _ => ‖a‖ ^ 2) _ (WithLp.ofLp z.fst) _ (WithLp.ofLp z.snd)

/-- The point `(e, 0)` of `O(V, W)` for an isometry `e` of `V` with `W`. -/
def isoPt {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (e : V ≃ₗᵢ[ℝ] W) : OrthogonalEmbeddingSpace V W :=
  OnePoint.some ⟨(e.toContinuousLinearEquiv.toContinuousLinearMap, 0), e.norm_map,
    fun _ => inner_zero_right _⟩

theorem isoPt_comp_symm {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : V ≃ₗᵢ[ℝ] W) :
    (isoPt e).comp (isoPt e.symm) = OrthogonalEmbeddingSpace.id V :=
  congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext e.symm_apply_apply)
    ((add_zero _).trans (map_zero _))))

theorem isoPt_symm_comp {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : V ≃ₗᵢ[ℝ] W) :
    (isoPt e.symm).comp (isoPt e) = OrthogonalEmbeddingSpace.id W :=
  isoPt_comp_symm e.symm

/-- The direct sum of points of `O(ℝⁿ, ℝⁿ')` and `O(ℝᵐ, ℝᵐ')` in coordinates. -/
def sumPt {n m k n' m' k' : ℕ} (h : n + m = k) (h' : n' + m' = k')
    (τ : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n')))
    (τ' : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m'))) :
    OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k')) :=
  (isoPt (join h).symm).comp ((τ.lpSum τ').comp (isoPt (join h')))

theorem blockVec_zero {n m k : ℕ} (h : n + m = k) : blockVec h 0 0 = 0 := by
  funext j
  rw [blockVec_apply]
  split_ifs <;> rfl

theorem blockVec_assoc {n m p q k l : ℕ} (h₁ : m + p = q) (h₂ : n + q = l) (h₃ : n + m = k)
    (h₄ : k + p = l) (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ) :
    blockVec h₂ a (blockVec h₁ b c) = blockVec h₄ (blockVec h₃ a b) c := by
  funext j
  simp only [blockVec_apply]
  split_ifs with h5 h6 h7 h8 h9
  all_goals first | rfl | omega | skip
  congr 2
  omega

theorem sumPt_matrixPt {n m k : ℕ} (h : n + m = k) (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (B : Matrix.orthogonalGroup (Fin m) ℝ) (C : Matrix.orthogonalGroup (Fin k) ℝ)
    (hC : (C : Matrix (Fin k) (Fin k) ℝ) = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks A.1 0 0 B.1)) :
    sumPt h h (matrixPt A) (matrixPt B) = matrixPt C := by
  have e : ((matrixPt A).lpSum (matrixPt B)).comp (isoPt (join h)) =
      (isoPt (join h)).comp (matrixPt C) :=
    congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun _ =>
      congrArg (WithLp.toLp 2) (mulVec_blockVec h _ _ _ hC _ _).symm)
      (congrArg (· + 0) ((map_zero (join h)).trans (map_zero (orthogonalIsometry k C)).symm))))
  rw [sumPt, e, ← comp_assoc, isoPt_symm_comp, id_comp]

theorem sumPt_right {n m p q k l : ℕ} (h₁ : m + p = q) (h₂ : n + q = l) (h₃ : n + m = k)
    (h₄ : k + p = l) (u : OnePoint (Fin p → ℝ)) :
    sumPt h₃ h₂ (OrthogonalEmbeddingSpace.id _) (structurePt h₁ u) = structurePt h₄ u := by
  have e : ((OrthogonalEmbeddingSpace.id _).lpSum (structurePt h₁ u)).comp (isoPt (join h₂)) =
      (isoPt (join h₃)).comp (structurePt h₄ u) := by
    induction u using OnePoint.rec with
    | infty => rfl
    | coe u =>
      refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun _ =>
        congrArg (WithLp.toLp 2) (blockVec_assoc h₁ h₂ h₃ h₄ _ _ _)) ?_))
      refine (add_zero _).trans (Eq.trans ?_ ((congrArg (· + _) (map_zero (inclCLM h₄))).trans
        (zero_add _)).symm)
      refine congrArg (WithLp.toLp 2) ((blockVec_assoc h₁ h₂ h₃ h₄ 0 0 u).trans ?_)
      rw [blockVec_zero]
  rw [sumPt, e, ← comp_assoc, isoPt_symm_comp, id_comp]

theorem sumPt_left {n m p q k l : ℕ} (h₁ : n + p = q) (h₂ : q + m = l) (h₃ : n + m = k)
    (h₄ : k + p = l) (C : Matrix.orthogonalGroup (Fin l) ℝ)
    (hC : ∀ (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ),
      (C : Matrix (Fin l) (Fin l) ℝ) *ᵥ blockVec h₄ (blockVec h₃ a b) c =
        blockVec h₂ (blockVec h₁ a c) b) (u : OnePoint (Fin p → ℝ)) :
    sumPt h₃ h₂ (structurePt h₁ u) (OrthogonalEmbeddingSpace.id _) =
      (structurePt h₄ u).comp (matrixPt C) := by
  have e : ((structurePt h₁ u).lpSum (OrthogonalEmbeddingSpace.id _)).comp (isoPt (join h₂)) =
      (isoPt (join h₃)).comp ((structurePt h₄ u).comp (matrixPt C)) := by
    induction u using OnePoint.rec with
    | infty => rfl
    | coe u =>
      refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun _ =>
        congrArg (WithLp.toLp 2) (hC _ _ _).symm) ?_))
      refine (add_zero _).trans (Eq.trans (congrArg (WithLp.toLp 2) ((hC 0 0 u).symm.trans ?_))
        ((congrArg₂ (· + ·) (map_zero _) (add_zero _)).trans (zero_add _)).symm)
      rw [blockVec_zero]
      rfl
  rw [sumPt, e, ← comp_assoc, isoPt_symm_comp, id_comp]

/-- The orthogonal matrix that moves the last block past the second one. -/
theorem exists_blockPerm {n m p q k l : ℕ} (h₁ : n + p = q) (h₂ : q + m = l) (h₃ : n + m = k)
    (h₄ : k + p = l) : ∃ C : Matrix.orthogonalGroup (Fin l) ℝ, ∀ (a : Fin n → ℝ) (b : Fin m → ℝ)
      (c : Fin p → ℝ), (C : Matrix (Fin l) (Fin l) ℝ) *ᵥ blockVec h₄ (blockVec h₃ a b) c =
        blockVec h₂ (blockVec h₁ a c) b := by
  let e₁ := (finSumFinEquiv.trans (finCongr h₁)).sumCongr (Equiv.refl (Fin m))
  let e₃ := (finSumFinEquiv.trans (finCongr h₃)).sumCongr (Equiv.refl (Fin p))
  let s : (Fin n ⊕ Fin p) ⊕ Fin m ≃ (Fin n ⊕ Fin m) ⊕ Fin p := (Equiv.sumAssoc _ _ _).trans
    (((Equiv.refl _).sumCongr (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm)
  let e := e₁.trans (finSumFinEquiv.trans (finCongr h₂))
  let σ : Equiv.Perm (Fin l) :=
    e.symm.trans (s.trans (e₃.trans (finSumFinEquiv.trans (finCongr h₄))))
  refine ⟨⟨σ.permMatrix ℝ, (Matrix.mem_orthogonalGroup_iff' _ _).2 ?_⟩, fun a b c => ?_⟩
  · rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  · refine (Matrix.permMatrix_mulVec σ).trans
      (e.surjective.injective_comp_right (funext fun j => ?_))
    simp only [blockVec_eq, Function.comp_apply, σ, Equiv.trans_apply, Equiv.symm_apply_apply]
    rcases j with (i | i) | i <;> simp [s, e, e₁, e₃]

theorem sumPt_comp {n m k n' m' k' n'' m'' k'' : ℕ} (h : n + m = k) (h' : n' + m' = k')
    (h'' : n'' + m'' = k'')
    (τ₁ : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n')))
    (τ₂ : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n')) (EuclideanSpace ℝ (Fin n'')))
    (τ₁' : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m')))
    (τ₂' : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin m')) (EuclideanSpace ℝ (Fin m''))) :
    (sumPt h h' τ₁ τ₁').comp (sumPt h' h'' τ₂ τ₂') =
      sumPt h h'' (τ₁.comp τ₂) (τ₁'.comp τ₂') := by
  have e : (τ₁.comp τ₂).lpSum (τ₁'.comp τ₂') = (τ₁.lpSum τ₁').comp (τ₂.lpSum τ₂') := by
    cases τ₁ <;> cases τ₂ <;> cases τ₁' <;> cases τ₂' <;> rfl
  rw [sumPt, sumPt, sumPt, e, comp_assoc, comp_assoc, comp_assoc, ← comp_assoc (isoPt (join h')),
    isoPt_comp_symm, id_comp]

variable {X Y : CoordinateFreeOrthogonalSpectrum.{0}} {Z : OrthogonalSpectrum.{0}}
  (b : OrthogonalSpectrum.Bimorphism (toOrthogonalSpectrum.obj X) (toOrthogonalSpectrum.obj Y) Z)

/-- The bimorphism `b` is natural for the points `τ` and `τ'`. -/
def IsNatural {n m n' m' : ℕ}
    (τ : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n')))
    (τ' : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m'))) : Prop :=
  ∀ (k k' : ℕ) (h : n + m = k) (h' : n' + m' = k') (x : X.X (euclid n)) (y : Y.X (euclid m)),
    b.map n' m' k' h' (X.act (euclid n) (euclid n') x τ) (Y.act (euclid m) (euclid m') y τ') =
      evalAt Z (b.map n m k h x y) (sumPt h h' τ τ')

variable {b} in
theorem IsNatural.comp {n m n' m' n'' m'' : ℕ}
    {τ₁ : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n'))}
    {τ₂ : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n')) (EuclideanSpace ℝ (Fin n''))}
    {τ₁' : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m'))}
    {τ₂' : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin m')) (EuclideanSpace ℝ (Fin m''))}
    (h₁ : IsNatural b τ₁ τ₁') (h₂ : IsNatural b τ₂ τ₂') :
    IsNatural b (τ₁.comp τ₂) (τ₁'.comp τ₂') := fun k k'' h h'' x y => by
  rw [← X.act_comp (euclid n) (euclid n'), ← Y.act_comp (euclid m) (euclid m'),
    h₂ _ k'' rfl h'', h₁ k _ h rfl, evalAt_evalAt, sumPt_comp]

theorem isNatural_matrixPt {n m : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (B : Matrix.orthogonalGroup (Fin m) ℝ) : IsNatural b (matrixPt A) (matrixPt B) := by
  rintro k _ rfl rfl x y
  rw [sumPt_matrixPt rfl A B (OrthogonalSmash.blockSum rfl A B) rfl, evalAt_matrixPt]
  exact b.map_equivariant n m _ rfl A B _ rfl x y

theorem isNatural_right {n m p q : ℕ} (h₁ : m + p = q) (u : OnePoint (Fin p → ℝ)) :
    IsNatural b (OrthogonalEmbeddingSpace.id (EuclideanSpace ℝ (Fin n))) (structurePt h₁ u) := by
  intro k l h h' x y
  have h₄ : k + p = l := by omega
  rw [sumPt_right h₁ h' h h₄, evalAt_structurePt, X.act_id]
  exact b.map_σ_right n m p q k l h₁ h' h h₄ x y u

theorem isNatural_left {n m p q : ℕ} (h₁ : n + p = q) (u : OnePoint (Fin p → ℝ)) :
    IsNatural b (structurePt h₁ u) (OrthogonalEmbeddingSpace.id (EuclideanSpace ℝ (Fin m))) := by
  intro k l h h' x y
  have h₄ : k + p = l := by omega
  obtain ⟨C, hC⟩ := exists_blockPerm h₁ h' h h₄
  rw [sumPt_left h₁ h' h h₄ C hC, evalAt_comp, Y.act_id]
  exact b.map_σ_left n m p q k l h₁ h' h h₄ C hC x y u

theorem isNatural {n m n' m' : ℕ}
    (τ : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n')))
    (τ' : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m'))) :
    IsNatural b τ τ' := by
  have h₀ (h : τ = ∞ ∨ τ' = ∞) : IsNatural b τ τ' := by
    intro k l h' h'' x y
    have e : τ.lpSum τ' = ∞ := by
      rcases h with rfl | rfl
      · rfl
      · cases τ <;> rfl
    rw [sumPt, e]
    refine Eq.trans ?_ (evalAt_infty Z _).symm
    rcases h with rfl | rfl
    · rw [X.act_infty]
      exact (b.map_base n' m' l h'' (X.base (euclid n')) _).1
    · rw [Y.act_infty]
      exact (b.map_base n' m' l h'' _ (Y.base (euclid m'))).2
  rcases lt_or_ge n' n with h | h
  · exact h₀ (Or.inl (eq_infty_of_lt h τ))
  rcases lt_or_ge m' m with h' | h'
  · exact h₀ (Or.inr (eq_infty_of_lt h' τ'))
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h'
  obtain ⟨⟨A, v⟩, rfl⟩ := exists_comp_eq rfl τ
  obtain ⟨⟨B, w⟩, rfl⟩ := exists_comp_eq rfl τ'
  have h₁ := ((isNatural_left b rfl v).comp (isNatural_right b rfl w)).comp
    (isNatural_matrixPt b A B)
  rwa [comp_id, id_comp] at h₁

section Coordinates

variable {W : CoordinateFreeOrthogonalSpectrum.{0}} (c : Pairing X Y W)

/-- The value `c(x, y)` of a pairing, moved along the isometry of `ℝⁿ ⊕ ℝᵐ` with `ℝᵏ`. -/
def coordinateValue {n m k : ℕ} (h : n + m = k) (x : X.X (real n)) (y : Y.X (real m)) :
    W.X (real k) :=
  W.act (realSum n m) (real k) (c.toFun n m x y) (isoPt (join h))

theorem coordinateValue_act {n m k n' m' k' : ℕ} (h : n + m = k) (h' : n' + m' = k')
    (τ : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n')))
    (τ' : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m')))
    (x : X.X (real n)) (y : Y.X (real m)) :
    coordinateValue c h' (X.act (real n) (real n') x τ) (Y.act (real m) (real m') y τ') =
      W.act (real k) (real k') (coordinateValue c h x y) (sumPt h h' τ τ') := by
  rw [coordinateValue, coordinateValue, c.toFun_act, W.act_comp, W.act_comp, sumPt, ← comp_assoc,
    isoPt_comp_symm, id_comp]

theorem kContinuous_coordinateValue {n m k : ℕ} (h : n + m = k) :
    KContinuous.{0} fun p : X.X (real n) × Y.X (real m) => coordinateValue c h p.1 p.2 :=
  fun _ g => (W.continuous_act (realSum n m) (real k)).comp
    ((c.kContinuous_toFun n m g).prodMk continuous_const)

/-- The bimorphism of a pairing. -/
def coordinates : OrthogonalSpectrum.Bimorphism (toOrthogonalSpectrum.obj X)
    (toOrthogonalSpectrum.obj Y) (toOrthogonalSpectrum.obj W) where
  map _ _ _ h x y := coordinateValue c h x y
  continuous_map _ _ _ h := kContinuous_coordinateValue c h
  map_base n m k h x y := by
    constructor
    · exact (congrArg (W.act _ _ · _) (c.toFun_base n m (X.base _) y).1).trans (W.act_base _ _ _)
    · exact (congrArg (W.act _ _ · _) (c.toFun_base n m x (Y.base _)).2).trans (W.act_base _ _ _)
  map_equivariant n m k h A B C hC x y :=
    (coordinateValue_act c h h (matrixPt A) (matrixPt B) x y).trans
      (congrArg (W.act (real k) (real k) (coordinateValue c h x y)) (sumPt_matrixPt h A B C hC))
  map_σ_right n m p q k l h₁ h₂ h₃ h₄ x y u := by
    refine (congrArg (coordinateValue c h₂ · _) (X.act_id (real n) x).symm).trans
      ((coordinateValue_act c h₃ h₂ (OrthogonalEmbeddingSpace.id _) (structurePt h₁ u) x y).trans
        ?_)
    exact congrArg (W.act (real k) (real l) (coordinateValue c h₃ x y)) (sumPt_right h₁ h₂ h₃ h₄ u)
  map_σ_left n m p q k l h₁ h₂ h₃ h₄ C hC x y u := by
    refine (congrArg (coordinateValue c h₂ _ ·) (Y.act_id (real m) y).symm).trans
      ((coordinateValue_act c h₃ h₂ (structurePt h₁ u) (OrthogonalEmbeddingSpace.id _) x y).trans
        ?_)
    refine (congrArg (W.act (real k) (real l) (coordinateValue c h₃ x y))
      (sumPt_left h₁ h₂ h₃ h₄ C hC u)).trans ?_
    exact (W.act_comp (real k) (real l) (real l) _ _ _).symm

end Coordinates

/-- The function on the terms of the box product given by a bimorphism: `(φ, x, y) ↦ φ b(x, y)`. -/
def coordinateTerm {k : ℕ} (a : X.BoxTerm Y ⟨real k⟩) : Z.X k :=
  evalAt Z (b.map a.1.1 a.1.2 (a.1.1 + a.1.2) rfl (fromK a.2.2).1 (fromK a.2.2).2)
    ((isoPt (join rfl).symm).comp a.2.1)

theorem continuous_coordinateTerm (k : ℕ) :
    Continuous (coordinateTerm b : X.BoxTerm Y ⟨real k⟩ → Z.X k) := by
  refine continuous_sigma fun d =>
    (continuous_evalAt Z (d.1 + d.2) k).comp (Continuous.prodMk ?_ ?_)
  · exact ((WithGeneratedByTopology.continuous_from_iff (X := KTest.{0})
      fun q : WithGeneratedByTopology KTest.{0} (X.X (real d.1) × Y.X (real d.2)) =>
        b.map d.1 d.2 (d.1 + d.2) rfl (fromK q).1 (fromK q).2).2
          fun _ g => b.continuous_map d.1 d.2 (d.1 + d.2) rfl g).comp continuous_snd
  · have hc : Continuous fun φ : OrthogonalEmbeddingSpace (realSum d.1 d.2).carrier
        (EuclideanSpace ℝ (Fin k)) => (isoPt (join rfl).symm).comp φ :=
      (continuous_orthogonalEmbeddingSpace_comp _ _ _).comp (continuous_const.prodMk continuous_id)
    exact hc.comp continuous_fst

theorem coordinateTerm_base {k : ℕ} {a : X.BoxTerm Y ⟨real k⟩} (h : X.IsBoxBase Y a) :
    coordinateTerm b a = Z.base k := by
  rcases h with h | h | h
  · exact (congrArg (fun φ => evalAt Z _ (OrthogonalEmbeddingSpace.comp _ φ)) h).trans
      (evalAt_infty Z _)
  · exact (congrArg (evalAt Z · _) ((congrArg (b.map _ _ _ rfl · _) h).trans
      (b.map_base _ _ _ rfl (X.base _) _).1)).trans (evalAt_base Z _)
  · exact (congrArg (evalAt Z · _) ((congrArg (b.map _ _ _ rfl _) h).trans
      (b.map_base _ _ _ rfl _ (Y.base _)).2)).trans (evalAt_base Z _)

theorem coordinateTerm_eq {k : ℕ} {a a' : X.BoxTerm Y ⟨real k⟩} (h : X.BoxRel Y ⟨real k⟩ a a') :
    coordinateTerm b a = coordinateTerm b a' := by
  obtain ⟨d, e, φ, τ, τ', x, y, rfl, rfl⟩ | ⟨h, h'⟩ := h
  · refine Eq.symm ((congrArg (evalAt Z · _) (isNatural b τ τ' _ _ rfl rfl x y)).trans ?_)
    rw [evalAt_evalAt, sumPt, comp_assoc, comp_assoc, ← comp_assoc (isoPt (join rfl)),
      isoPt_comp_symm, id_comp]
    rfl
  · exact (coordinateTerm_base b h).trans (coordinateTerm_base b h').symm

theorem coordinateTerm_map {k l : ℕ}
    (f : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin l)))
    (a : X.BoxTerm Y ⟨real k⟩) :
    coordinateTerm b (X.boxTermMap Y (U' := ⟨real l⟩) f a : X.BoxTerm Y ⟨real l⟩) =
      evalAt Z (coordinateTerm b a) f :=
  (congrArg (evalAt Z _) (comp_assoc _ _ _).symm).trans (evalAt_evalAt Z _ _ _).symm

/-- The morphism out of the box product given by a bimorphism: `[φ, x, y] ↦ φ b(x, y)`. -/
def coordinateDesc (hZ : HasConvenientLevels Z) :
    toOrthogonalSpectrum.obj (X.boxProductSpectrum Y) ⟶ Z :=
  have (k : ℕ) := (hZ k).2
  have hc (k : ℕ) : Continuous fun z : X.boxQuotient Y ⟨real k⟩ =>
      Quot.lift (coordinateTerm b) (fun _ _ => coordinateTerm_eq b) z :=
    continuous_quot_lift _ (continuous_coordinateTerm b k)
  { f := fun k => Quotient.lift (Quot.lift (coordinateTerm b) fun _ _ => coordinateTerm_eq b)
      fun _ _ h => eq_of_weakHausdorffSetoid (hc k) h
    continuous_f := fun k => (hc k).quotient_lift _
    f_base := fun _ => coordinateTerm_base b (Or.inl rfl)
    f_act := fun _ C => (X.isQuotientMap_boxPoint Y).surjective.forall.2 fun a =>
      (coordinateTerm_map b (matrixPt C) a).trans (evalAt_matrixPt Z _ C)
    f_σ := fun _ _ _ h => (X.isQuotientMap_boxPoint Y).surjective.forall.2 fun a v =>
      (coordinateTerm_map b (structurePt h v) a).trans (evalAt_structurePt Z h _ v) }

/-- A morphism from a coordinate-free spectrum to a coordinatized one is natural for the points of
`O(ℝⁿ, ℝᵏ)`. -/
theorem map_act {W : CoordinateFreeOrthogonalSpectrum.{0}} (φ : toOrthogonalSpectrum.obj W ⟶ Z)
    {n k : ℕ} (x : W.X (real n))
    (g : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k))) :
    φ.f k (W.act (real n) (real k) x g) = evalAt Z (φ.f n x) g := by
  rcases lt_or_ge k n with h | h
  · rw [eq_infty_of_lt h g, W.act_infty, evalAt_infty]
    exact φ.f_base k
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨⟨A, v⟩, rfl⟩ := exists_comp_eq rfl g
  refine (congrArg (φ.f (n + m))
    (W.act_comp (real n) (real (n + m)) (real (n + m)) _ _ _).symm).trans
      (Eq.trans ?_ (evalAt_comp Z rfl (φ.f n x) A v).symm)
  exact (φ.f_act (n + m) A _).trans (congrArg (Z.act _ A) (φ.f_σ n m _ rfl x v))

theorem coordinateDesc_coordinateValue (hZ : HasConvenientLevels Z) {n m k : ℕ} (h : n + m = k)
    (x : X.X (real n)) (y : Y.X (real m)) :
    (coordinateDesc b hZ).f k (coordinateValue (universalPairing X Y) h x y) =
      b.map n m k h x y := by
  subst h
  refine (congrArg (evalAt Z (b.map n m (n + m) rfl x y)) ?_).trans (evalAt_id Z _)
  exact (congrArg _ (id_comp (isoPt (join rfl)))).trans (isoPt_symm_comp (join rfl))

/-- Two morphisms from the box product to a coordinatized spectrum that agree on the values of the
universal pairing are equal. -/
theorem coordinate_hom_ext {φ ψ : toOrthogonalSpectrum.obj (X.boxProductSpectrum Y) ⟶ Z}
    (h : ∀ {n m : ℕ} (x : X.X (real n)) (y : Y.X (real m)),
      φ.f (n + m) (coordinateValue (universalPairing X Y) rfl x y) =
        ψ.f (n + m) (coordinateValue (universalPairing X Y) rfl x y)) : φ = ψ := by
  refine OrthogonalSpectrum.hom_ext (funext fun k => funext
    ((X.isQuotientMap_boxPoint Y).surjective.forall.2 fun a => ?_))
  have e : X.boxPoint Y a = (X.boxProductSpectrum Y).act (real (a.1.1 + a.1.2)) (real k)
      (coordinateValue (universalPairing X Y) rfl (fromK a.2.2).1 (fromK a.2.2).2)
        ((isoPt (join rfl).symm).comp a.2.1) := by
    rw [boxPoint_eq_act, coordinateValue, CoordinateFreeOrthogonalSpectrum.act_comp, ← comp_assoc,
      isoPt_comp_symm, id_comp]
    rfl
  rw [e]
  exact (map_act φ _ _).trans ((congrArg (evalAt Z · _) (h _ _)).trans (map_act ψ _ _).symm)

variable (X Y) in
/-- **The two smash products agree**: in coordinates, the box product of two coordinate-free spectra
is a smash product of the coordinatized spectra. -/
def coordinateSmashProduct : OrthogonalSpectrum.SmashProduct (toOrthogonalSpectrum.obj X)
    (toOrthogonalSpectrum.obj Y) where
  spectrum := toOrthogonalSpectrum.obj (X.boxProductSpectrum Y)
  convenient n := ⟨(X.boxProduct Y ⟨real n⟩).is_compactly_generated,
    weakHausdorffSpace_boxProductSpectrum X Y (real n)⟩
  ι := coordinates (universalPairing X Y)
  universal _ hZ := ⟨fun _ _ h => coordinate_hom_ext fun x y =>
      congrArg (fun b => b.map _ _ _ rfl x y) h,
    fun b => ⟨coordinateDesc b hZ, OrthogonalSmash.bimorphism_ext (funext fun _ => funext fun _ =>
      funext fun _ => funext fun h => funext fun x => funext fun y =>
        coordinateDesc_coordinateValue b hZ h x y)⟩⟩

end ComplementaryLemmas.BoxProduct
