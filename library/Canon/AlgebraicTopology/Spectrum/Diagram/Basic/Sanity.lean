import Canon.AlgebraicTopology.Spectrum.Diagram.Basic

open CategoryTheory MonoidalCategory OnePoint MatrixGroupSpectrum
open scoped Matrix

noncomputable section

namespace DiagramSpectrum.Sanity

/-- `S⁰` has exactly two points. -/
theorem intSphere_zero_card : Nat.card (OnePoint.intSphere 0) = 2 := by
  have e : OnePoint.intSphere 0 ≃ Option (Fin 0 → ℝ) :=
    Equiv.subtypeUnivEquiv fun _ => Or.inl le_rfl
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_unique]

/-- `Sⁿ` is a single point for `n < 0`. -/
theorem intSphere_neg_subsingleton (n : ℤ) (hn : n < 0) :
    Subsingleton (OnePoint.intSphere n) :=
  ⟨fun p q => Subtype.ext <|
    (p.2.resolve_left (by omega)).trans (q.2.resolve_left (by omega)).symm⟩

/-- For a natural number `n`, the integer sphere `Sⁿ` is the sphere `OnePoint ℝⁿ`. -/
theorem intSphere_natCast (n : ℕ) : Nonempty (OnePoint.intSphere (n : ℤ) ≃ₜ sphere n) :=
  ⟨{ toFun := fun p => p.1
     invFun := fun p => ⟨p, Or.inl (Int.natCast_nonneg n)⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     continuous_toFun := continuous_subtype_val
     continuous_invFun := continuous_id.subtype_mk _ }⟩

/-- `S_I` sends the zero space to `S⁰`, which has two points. -/
theorem sphereFunctor_unit_card :
    Nat.card (LinearIsometryEquivCat.sphereFunctor.obj (𝟙_ LinearIsometryEquivCat.{0})) = 2 := by
  change Nat.card (Option PUnit) = 2
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_unique]

/-- `S_Σ` moves coordinate `i` to place `e i`: the transposition sends `(1, 0)` to `(0, 1)`. -/
theorem permSphereFunctor_swap :
    (PermutationCategory.sphereFunctor.map
      (show (⟨2⟩ : PermutationCategory) ⟶ ⟨2⟩ from Equiv.swap 0 1)).hom
      (((![1, 0] : Fin 2 → ℝ)) : sphere 2) = ((![0, 1] : Fin 2 → ℝ) : sphere 2) := by
  refine congrArg OnePoint.some (funext fun i => ?_)
  fin_cases i <;> rfl

/-- `I(V, W)` is nonempty exactly when `dim V = dim W` (it is then `≅ O(n)`). -/
theorem nonempty_hom_iff (V W : LinearIsometryEquivCat.{0}) :
    Nonempty (V ⟶ W) ↔ Module.finrank ℝ V.carrier = Module.finrank ℝ W.carrier :=
  ⟨fun ⟨e⟩ => (show V.carrier ≃ₗᵢ[ℝ] W.carrier from e).toLinearEquiv.finrank_eq, fun h =>
    ⟨(show V.carrier ≃ₗᵢ[ℝ] W.carrier from (stdOrthonormalBasis ℝ V.carrier).repr.trans
      ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr h)).trans
        (stdOrthonormalBasis ℝ W.carrier).repr.symm))⟩⟩

/-- `dim (V ⊕ W) = dim V + dim W`, and the unit `{0}` has dimension `0`. -/
theorem finrank_tensorObj (V W : LinearIsometryEquivCat.{0}) :
    Module.finrank ℝ (V ⊗ W).carrier = Module.finrank ℝ V.carrier + Module.finrank ℝ W.carrier ∧
      Module.finrank ℝ (𝟙_ LinearIsometryEquivCat.{0}).carrier = 0 :=
  ⟨((WithLp.linearEquiv 2 ℝ (V.carrier × W.carrier)).finrank_eq).trans
    (Module.finrank_prod ..), show Module.finrank ℝ PUnit.{1} = 0 from
      Module.finrank_zero_of_subsingleton⟩

/-- The object `ℝⁿ = EuclideanSpace ℝ (Fin n)` of `I`. -/
abbrev Rn (n : ℕ) : LinearIsometryEquivCat.{0} := ⟨EuclideanSpace ℝ (Fin n)⟩

/-- The group isomorphism `I(ℝⁿ, ℝⁿ) ≅ O(n)`: linear isometric automorphisms are the
unitary operators, which `Matrix.toEuclideanCLM` identifies with the orthogonal matrices. -/
def endMulEquiv (n : ℕ) : End (Rn n) ≃* Matrix.orthogonalGroup (Fin n) ℝ :=
  (({ Equiv.refl _ with map_mul' := fun _ _ => rfl } :
      End (Rn n) ≃* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))).trans
      Unitary.linearIsometryEquiv.symm).trans
    (Unitary.mapEquiv
      { (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toRingEquiv.toMulEquiv with
        map_star' := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).map_star' }).symm.toMulEquiv

/-- `I(ℝⁿ, ℝⁿ) ≅ O(n)` as groups: the endomorphisms of `ℝⁿ` in `I`
are its linear isometric automorphisms, i.e. the unitary operators, i.e. (in the standard basis,
`Matrix.toEuclideanCLM`) the orthogonal matrices. -/
theorem end_mulEquiv_orthogonalGroup (n : ℕ) :
    Nonempty (End (LinearIsometryEquivCat.mk (EuclideanSpace ℝ (Fin n))) ≃*
      Matrix.orthogonalGroup (Fin n) ℝ) :=
  ⟨endMulEquiv n⟩

/-- `I(ℝⁿ, ℝⁿ) ≅ O(n)` as topological groups: the group isomorphism
`end_mulEquiv_orthogonalGroup` is continuous both ways for the topology of `I(ℝⁿ, ℝⁿ)` (induced
from the operator norm), since `Matrix.toEuclideanCLM : Mₙ(ℝ) ≃ (ℝⁿ →L ℝⁿ)` is a linear
isomorphism of finite-dimensional spaces, hence a homeomorphism. -/
theorem end_mulEquiv_orthogonalGroup_continuous (n : ℕ) :
    ∃ e : End (Rn n) ≃* Matrix.orthogonalGroup (Fin n) ℝ,
      Continuous (fun f : Rn n ⟶ Rn n => e f) ∧
        Continuous (Y := Rn n ⟶ Rn n) fun A : Matrix.orthogonalGroup (Fin n) ℝ => e.symm A := by
  let c : Matrix (Fin n) (Fin n) ℝ ≃L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv
  exact ⟨endMulEquiv n,
    continuous_induced_rng.2 (c.symm.continuous.comp continuous_induced_dom),
    continuous_induced_rng.2 (c.continuous.comp continuous_subtype_val)⟩

/-- `I(ℝⁿ, ℝⁿ)` is homeomorphic to `O(n)`. -/
theorem hom_homeomorph_orthogonalGroup (n : ℕ) :
    Nonempty ((Rn n ⟶ Rn n) ≃ₜ Matrix.orthogonalGroup (Fin n) ℝ) :=
  let ⟨e, he, he'⟩ := end_mulEquiv_orthogonalGroup_continuous n
  ⟨{ e.toEquiv with continuous_toFun := he, continuous_invFun := he' }⟩

/-- `S_Σ = S_I ∘ ι`: the coordinates `EuclideanSpace ℝ (Fin n) = ℝⁿ` give `ι ⋙ S_I ≅ S_Σ`. -/
theorem sphereFunctor_comp_iso :
    Nonempty (PermutationCategory.toLinearIsometryEquivCat ⋙
      LinearIsometryEquivCat.sphereFunctor ≅ PermutationCategory.sphereFunctor) :=
  ⟨NatIso.ofComponents
    (fun n => TopCat.isoOfHomeo (EuclideanSpace.equiv (Fin n.len) ℝ).toHomeomorph.onePointCongr)
    fun _ => ConcreteCategory.hom_ext _ _ fun p => by cases p <;> rfl⟩

/-- The non-basepoint of `S⁰`. -/
abbrev s0 : sphere 0 := ((0 : Fin 0 → ℝ) : sphere 0)

/-- `OnePoint.map f` fixes exactly `∞`. -/
theorem map_eq_infty_iff {X Y : Type} (f : X → Y) (v : OnePoint X) :
    OnePoint.map f v = ∞ ↔ v = ∞ := by
  cases v with
  | infty => exact ⟨fun _ => rfl, fun _ => OnePoint.map_infty f⟩
  | coe w => exact ⟨fun h => (coe_ne_infty (f w) h).elim, fun h => (coe_ne_infty w h).elim⟩

/-- `1 ⊕ B = B` for the empty block `1 ∈ M₀`. -/
theorem blockMatrix_zero_left {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (h : 0 + n = n) :
    blockMatrix h 1 B = B := by
  have hc : ∀ k : Fin n, finSumFinEquiv.symm (Fin.cast h.symm k) = Sum.inr k := fun k =>
    finSumFinEquiv.symm_apply_eq.2
      (Fin.ext (by simp only [Fin.val_cast, finSumFinEquiv_apply_right, Fin.natAdd_zero]))
  ext i j
  simp only [Matrix.reindex_apply, Equiv.symm_trans, finCongr_symm, Equiv.coe_trans,
    Matrix.submatrix_apply, Function.comp_apply, finCongr_apply, hc, Matrix.fromBlocks_apply₂₂]

/-- `1 ⊕ B = 1` for the empty block `B ∈ M₀`. -/
theorem blockMatrix_zero_right {n : ℕ} (B : Matrix (Fin 0) (Fin 0) ℝ) (h : n + 0 = n) :
    blockMatrix h 1 B = 1 := by
  have hc : ∀ k : Fin n, (finSumFinEquiv (m := n) (n := 0)).symm k = Sum.inl k := fun k =>
    finSumFinEquiv_symm_apply_castAdd k
  ext i j
  simp only [Matrix.reindex_apply, Nat.add_zero, finCongr_refl, Equiv.trans_refl,
    Matrix.submatrix_apply, hc, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]

/-- Below the diagonal `D_S(m, n)` is the one-point space. -/
theorem indexHom_unique (G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)) {m n : ℕ}
    (h : n < m) : Nonempty (Unique (indexHom G m n)) :=
  ⟨{ default := Quot.mk _ (.inr PUnit.unit)
     uniq := fun x => by
       induction x using Quot.ind with
       | mk x =>
         rcases x with ⟨t, ht⟩ | ⟨⟩
         · exact absurd ht (by omega)
         · rfl }⟩

/-- A point `[γ, a, v]` with `a ≠ a₀`, `v ≠ ∞` is not the basepoint of `(F_m A)(n)`. -/
theorem shiftDesusp_mk_ne_base (G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ))
    {A : Type} [TopologicalSpace A] (a₀ : A) {m n : ℕ}
    (t : G n × A × OnePoint (Fin (n - m) → ℝ)) (ht : m ≤ n) (ha : t.2.1 ≠ a₀) (hv : t.2.2 ≠ ∞) :
    (Quot.mk _ (.inl ⟨t, ht⟩) : shiftDesusp G a₀ m n) ≠ Quot.mk _ (.inr PUnit.unit) := by
  intro h
  let f : (Subtype fun _ : G n × A × OnePoint (Fin (n - m) → ℝ) => m ≤ n) ⊕ PUnit.{1} → Prop :=
    Sum.elim (fun t => ¬(t.1.2.1 = a₀ ∨ t.1.2.2 = ∞)) fun _ => False
  have hdeg : ∀ x, Sum.elim (fun t => t.1.2.1 = a₀ ∨ t.1.2.2 = ∞) (fun _ => True) x →
      f x = False := by
    rintro (x | ⟨⟩) hx
    · exact eq_false (not_not_intro hx)
    · rfl
  let F : shiftDesusp G a₀ m n → Prop := Quot.lift f (by
    rintro x y (⟨hx, hy⟩ | ⟨⟨⟨γ, a, v⟩, ht⟩, B, C, -, rfl, rfl⟩)
    · exact (hdeg x hx).trans (hdeg y hy).symm
    · simp only [f, Sum.elim_inl, map_eq_infty_iff])
  exact cast (congrArg F h) (not_or.2 ⟨ha, hv⟩)

/-- The collapse of the `A`-basepoint in `(F_m A)(n)`: `[γ, a₀, v] = ∗`. -/
theorem shiftDesusp_base_collapse (G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ))
    {A : Type} [TopologicalSpace A] (a₀ : A) {m n : ℕ} (γ : G n)
    (v : OnePoint (Fin (n - m) → ℝ)) (h : m ≤ n) :
    (Quot.mk _ (.inl ⟨(γ, a₀, v), h⟩) : shiftDesusp G a₀ m n) = Quot.mk _ (.inr PUnit.unit) :=
  Quot.sound (Or.inl ⟨Or.inl rfl, trivial⟩)

/-- The collapse of `∞ ∈ S^{n-m}` in `(F_m A)(n)`: `[γ, a, ∞] = ∗`. -/
theorem shiftDesusp_infty_collapse (G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ))
    {A : Type} [TopologicalSpace A] (a₀ a : A) {m n : ℕ} (γ : G n) (h : m ≤ n) :
    (Quot.mk _ (.inl ⟨(γ, a, ∞), h⟩) : shiftDesusp G a₀ m n) = Quot.mk _ (.inr PUnit.unit) :=
  Quot.sound (Or.inl ⟨Or.inr rfl, trivial⟩)

/-- `N_S(2, 1)` is the one-point space. -/
theorem natIndexHom_unique : Nonempty (Unique (indexHom natGroup 2 1)) :=
  indexHom_unique _ (by norm_num)

/-- `N_S(0, 1) = S¹`: distinct points of `S¹` give distinct points `[1, s₀, v]` of `N_S(0, 1)`. -/
theorem natIndexHom_zero_one_injective :
    Function.Injective fun v : OnePoint (Fin (1 - 0) → ℝ) =>
      (Quot.mk _ (.inl ⟨(1, s0, v), Nat.zero_le 1⟩) : indexHom natGroup 0 1) := by
  classical
  intro v w hvw
  let f : (Subtype fun _ : natGroup 1 × sphere 0 × OnePoint (Fin (1 - 0) → ℝ) => 0 ≤ 1) ⊕
      PUnit.{1} → OnePoint (Fin (1 - 0) → ℝ) :=
    Sum.elim (fun t => if t.1.2.1 = ∞ then ∞ else t.1.2.2) fun _ => ∞
  have hdeg : ∀ x, Sum.elim (fun t => t.1.2.1 = ∞ ∨ t.1.2.2 = ∞) (fun _ => True) x →
      f x = ∞ := by
    rintro (⟨⟨γ, s, u⟩, hs⟩ | ⟨⟩) hx
    · rcases hx with hx | hx
      · change s = ∞ at hx
        simp only [Nat.sub_zero, hx, Sum.elim_inl, ↓reduceIte, f]
      · change u = ∞ at hx
        simp only [Nat.sub_zero, hx, Sum.elim_inl, ite_self, f]
    · rfl
  let F : indexHom natGroup 0 1 → OnePoint (Fin (1 - 0) → ℝ) := Quot.lift f (by
    rintro x y (⟨hx, hy⟩ | ⟨⟨⟨γ, s, u⟩, hs⟩, B, C, -, rfl, rfl⟩)
    · exact (hdeg x hx).trans (hdeg y hy).symm
    · have hB : (B : Matrix (Fin (1 - 0)) (Fin (1 - 0)) ℝ) = 1 := Submonoid.mem_bot.1 B.2
      simp only [f, Sum.elim_inl, hB, Matrix.one_mulVec]
      cases u <;> rfl)
  simpa only [Nat.sub_zero, Matrix.reindex_apply, Nat.reduceAdd, Equiv.symm_trans, finCongr_symm,
    Equiv.coe_trans, Sum.elim_inl, coe_ne_infty, ↓reduceIte, F, f] using congrArg F hvw

/-- `N_S(0, 1) = S¹` (the case `N_S(m, m + k) ≅ S^k` at `m = 0`, `k = 1`): `v ↦ [1, s₀, v]` is a
bijection `S¹ → N_S(0, 1)`; every other point is collapsed to `∗ = [1, s₀, ∞]`. -/
theorem natIndexHom_zero_one_bijective :
    Function.Bijective fun v : OnePoint (Fin (1 - 0) → ℝ) =>
      (Quot.mk _ (.inl ⟨(1, s0, v), Nat.zero_le 1⟩) : indexHom natGroup 0 1) := by
  refine ⟨natIndexHom_zero_one_injective, fun q => ?_⟩
  induction q using Quot.ind with
  | mk x =>
    rcases x with ⟨⟨γ, s, u⟩, h⟩ | ⟨⟩
    · obtain rfl : γ = 1 := Subtype.ext (Submonoid.mem_bot.1 γ.2)
      cases s with
      | infty =>
        exact ⟨∞, (shiftDesusp_infty_collapse _ _ _ _ _).trans
          (shiftDesusp_base_collapse _ _ _ _ _).symm⟩
      | coe w =>
        obtain rfl : w = 0 := Subsingleton.elim _ _
        exact ⟨u, rfl⟩
    · exact ⟨∞, shiftDesusp_infty_collapse _ _ _ _ _⟩

/-- `N_S(0, 1)` and `S¹` are in bijection. -/
theorem natIndexHom_zero_one_equiv : Nonempty (indexHom natGroup 0 1 ≃ sphere 1) :=
  ⟨(Equiv.ofBijective _ natIndexHom_zero_one_bijective).symm⟩

/-- `N_S(0, -)` is an `N`-space (`indexHomSpace` at `N`): its `N`-actions are trivial and its level
`1` is not a point, the basepoint `∗` differing from `[1, s₀, 0]`. -/
theorem natIndexHomSpace_act_base :
    (∀ g x, (indexHomSpace natGroup 0).act 1 g x = x) ∧
      (indexHomSpace natGroup 0).base 1 ≠
        Quot.mk _ (.inl ⟨(1, s0, ((0 : Fin (1 - 0) → ℝ) : OnePoint _)), Nat.zero_le 1⟩) := by
  refine ⟨fun g x => ?_, fun h => shiftDesusp_mk_ne_base _ _ _ _ (coe_ne_infty _)
    (coe_ne_infty _) h.symm⟩
  obtain rfl : g = 1 := Subtype.ext (Submonoid.mem_bot.1 g.2)
  exact (indexHomSpace natGroup 0).act_one 1 x

/-- The constant `G`-space `S⁰` with trivial actions. -/
def constSphere (G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)) : MatrixGroupSpace.{0} G where
  X _ := sphere 0
  base _ := ∞
  act _ _ x := x
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd

/-- In `(X ∧ Y)₀ = X₀ ∧ Y₀` a point with `x` at the basepoint is the basepoint. -/
theorem natSmash_base_collapse (y : sphere 0) :
    (Quot.mk _ (.inl ⟨0, 1, ∞, y⟩) : (constSphere natGroup).smash (constSphere natGroup) 0) =
      Quot.mk _ (.inr PUnit.unit) :=
  Quot.sound (Or.inl ⟨Or.inl rfl, trivial⟩)

/-- In `(S⁰ ∧ S⁰)(0) = S⁰ ∧ S⁰` the point `s₀ ∧ s₀` is not the basepoint (nothing else is
collapsed). -/
theorem natSmash_mk_ne_base :
    (Quot.mk _ (.inl ⟨0, 1, s0, s0⟩) : (constSphere natGroup).smash (constSphere natGroup) 0) ≠
      Quot.mk _ (.inr PUnit.unit) := by
  intro h
  let f : (Σ p : Fin (0 + 1), natGroup 0 × sphere 0 × sphere 0) ⊕ PUnit.{1} → Prop :=
    Sum.elim (fun s => ¬(s.2.2.1 = ∞ ∨ s.2.2.2 = ∞)) fun _ => False
  have hdeg : ∀ x, Sum.elim (fun s : Σ p : Fin (0 + 1), natGroup 0 × sphere 0 × sphere 0 =>
      s.2.2.1 = ∞ ∨ s.2.2.2 = ∞) (fun _ => True) x → f x = False := by
    rintro (x | ⟨⟩) hx
    · exact eq_false (not_not_intro hx)
    · rfl
  let F : (constSphere natGroup).smash (constSphere natGroup) 0 → Prop := Quot.lift f (by
    rintro x y (⟨hx, hy⟩ | ⟨p, γ, A, B, C, x', y', -, rfl, rfl⟩)
    · exact (hdeg x hx).trans (hdeg y hy).symm
    · rfl)
  exact cast (congrArg F h) (not_or.2 ⟨coe_ne_infty _, coe_ne_infty _⟩)

/-- The transposition of `Σ₂` as a permutation matrix. -/
def swap2 : permGroup 2 := ⟨Matrix.permMatrixHom (Equiv.swap 0 1), ⟨_, rfl⟩⟩

/-- `Σ_S(2, 1)` is the one-point space. -/
theorem permIndexHom_unique : Nonempty (Unique (indexHom permGroup 2 1)) :=
  indexHom_unique _ (by norm_num)

/-- Balancing in `Σ_S(0, 2) = Σ₂₊ ∧_{Σ₂} S²`: `[τ, v] = [1, τv]` for the transposition `τ`. -/
theorem permIndexHom_balanced (v : OnePoint (Fin (2 - 0) → ℝ)) :
    (Quot.mk _ (.inl ⟨(1 * swap2, s0, v), Nat.zero_le 2⟩) : indexHom permGroup 0 2) =
      Quot.mk _ (.inl ⟨(1, s0, OnePoint.map ((swap2 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ·) v),
        Nat.zero_le 2⟩) :=
  Quot.sound (Or.inr ⟨⟨(1, s0, v), Nat.zero_le 2⟩, swap2, swap2,
    (blockMatrix_zero_left _ _).symm, rfl, rfl⟩)

/-- `Σ₂` acts on `Σ_S(0, 2)` by left multiplication, through the `Σ`-space `Σ_S(0, -)`
(`indexHomSpace`): the transposition sends `[1, s₀, v]` to `[τ, s₀, v] = [1, s₀, τv]`. -/
theorem permIndexHomSpace_act_swap (v : OnePoint (Fin (2 - 0) → ℝ)) :
    (indexHomSpace permGroup 0).act 2 swap2 (Quot.mk _ (.inl ⟨(1, s0, v), Nat.zero_le 2⟩)) =
      Quot.mk _ (.inl ⟨(1, s0, OnePoint.map ((swap2 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ·) v),
        Nat.zero_le 2⟩) := by
  change (Quot.mk _ (.inl ⟨(swap2 * 1, s0, v), Nat.zero_le 2⟩) : indexHom permGroup 0 2) = _
  rw [← permIndexHom_balanced, mul_one, one_mul]

/-- Block balancing in `(S⁰ ∧ S⁰)(2)` over `Σ`: `[0, γ(1 ⊕ τ), s₀, s₀] = [0, γ, s₀, s₀]` for the
transposition `τ ∈ Σ₂` acting (trivially) on the second factor. -/
theorem permSmash_balanced (γ : permGroup 2) :
    (Quot.mk _ (.inl ⟨0, γ * swap2, s0, s0⟩) :
      (constSphere permGroup).smash (constSphere permGroup) 2) =
      Quot.mk _ (.inl ⟨0, γ, s0, s0⟩) :=
  Quot.sound (Or.inr ⟨0, γ, 1, swap2, swap2, s0, s0, (blockMatrix_zero_left (n := 2) _ _).symm,
    rfl, rfl⟩)

/-- `Σ_S(1, 1) = Σ₁₊` is not a point: `[1, s₀, s₀]` is not the basepoint. -/
theorem permIndexHom_one_one_ne_base :
    (Quot.mk _ (.inl ⟨(1, s0, ((0 : Fin (1 - 1) → ℝ) : OnePoint _)), le_rfl⟩) :
      indexHom permGroup 1 1) ≠ Quot.mk _ (.inr PUnit.unit) :=
  shiftDesusp_mk_ne_base _ _ _ _ (coe_ne_infty _) (coe_ne_infty _)

/-- `-1 ∈ O(1)`. -/
def negOne : Matrix.orthogonalGroup (Fin 1) ℝ := ⟨-1, by
  simp only [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_neg, Matrix.transpose_one, mul_neg,
    mul_one, neg_neg]⟩

/-- `I_S(2, 1)` (`ℝ² → ℝ¹`) is the one-point space. -/
theorem orthIndexHom_unique :
    Nonempty (Unique (indexHom (fun n => Matrix.orthogonalGroup (Fin n) ℝ) 2 1)) :=
  indexHom_unique _ (by norm_num)

/-- Balancing in `I_S(0, 1) = O(1)₊ ∧_{O(1)} S¹`: `[-1, v] = [1, -v]`. -/
theorem orthIndexHom_balanced (v : OnePoint (Fin (1 - 0) → ℝ)) :
    (Quot.mk _ (.inl ⟨(1 * negOne, s0, v), Nat.zero_le 1⟩) :
      indexHom (fun n => Matrix.orthogonalGroup (Fin n) ℝ) 0 1) =
      Quot.mk _ (.inl ⟨(1, s0, OnePoint.map ((negOne : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ·) v),
        Nat.zero_le 1⟩) :=
  Quot.sound (Or.inr ⟨⟨(1, s0, v), Nat.zero_le 1⟩, negOne, negOne,
    (blockMatrix_zero_left _ _).symm, rfl, rfl⟩)

/-- Balancing in `I_S(ℝ¹, ℝ²) = O(2)₊ ∧_{O(1)} S¹`, with `O(1)` acting on the second coordinate
through the block `1 ⊕ B`: `[diag(1, -1), s₀, v] = [1, s₀, -v]`. -/
theorem indexHom_orth_one_two_balance (v : Fin (2 - 1) → ℝ)
    (D : Matrix.orthogonalGroup (Fin 2) ℝ)
    (hD : (D : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![1, -1]) :
    (Quot.mk _ (.inl ⟨(D, ((0 : Fin 0 → ℝ) : sphere 0),
        (v : OnePoint (Fin (2 - 1) → ℝ))), by decide⟩) :
      MatrixGroupSpectrum.indexHom (fun n => Matrix.orthogonalGroup (Fin n) ℝ) 1 2) =
    Quot.mk _ (.inl ⟨(1, ((0 : Fin 0 → ℝ) : sphere 0),
        ((-v : Fin (2 - 1) → ℝ) : OnePoint (Fin (2 - 1) → ℝ))), by decide⟩) := by
  have hC : (D : Matrix (Fin 2) (Fin 2) ℝ) =
      blockMatrix (Nat.add_sub_cancel' (by decide : 1 ≤ 2)) 1
        (negOne : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hD]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hv : ((negOne : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v) = -v := by
    simp only [negOne, Matrix.neg_mulVec, Matrix.one_mulVec]
  refine Quot.sound (Or.inr ⟨⟨(1, ((0 : Fin 0 → ℝ) : sphere 0),
    (v : OnePoint (Fin (2 - 1) → ℝ))), by decide⟩, negOne, D, hC, by rw [one_mul], ?_⟩)
  simp only [OnePoint.map_some, hv]

/-- `I_S(ℝ¹, ℝ¹) = O(1)₊`: the points `[1]` and `[-1]` are distinct (nothing is divided out). -/
theorem orthIndexHom_one_one_ne :
    (Quot.mk _ (.inl ⟨(1, s0, ((0 : Fin (1 - 1) → ℝ) : OnePoint _)), le_rfl⟩) :
      indexHom (fun n => Matrix.orthogonalGroup (Fin n) ℝ) 1 1) ≠
      Quot.mk _ (.inl ⟨(negOne, s0, ((0 : Fin (1 - 1) → ℝ) : OnePoint _)), le_rfl⟩) := by
  classical
  intro h
  let f : (Subtype fun _ : Matrix.orthogonalGroup (Fin 1) ℝ × sphere 0 ×
      OnePoint (Fin (1 - 1) → ℝ) => 1 ≤ 1) ⊕ PUnit.{1} →
      Option (Matrix.orthogonalGroup (Fin 1) ℝ) :=
    Sum.elim (fun t => if t.1.2.1 = ∞ ∨ t.1.2.2 = ∞ then Option.none else Option.some t.1.1)
      fun _ => Option.none
  have hdeg : ∀ x, Sum.elim (fun t => t.1.2.1 = ∞ ∨ t.1.2.2 = ∞) (fun _ => True) x →
      f x = Option.none := by
    rintro (⟨⟨γ, s, u⟩, hs⟩ | ⟨⟩) hx
    · change s = ∞ ∨ u = ∞ at hx
      simp only [Nat.add_one_sub_one, Sum.elim_inl, hx, ↓reduceIte, f]
    · rfl
  let F : indexHom (fun n => Matrix.orthogonalGroup (Fin n) ℝ) 1 1 →
      Option (Matrix.orthogonalGroup (Fin 1) ℝ) := Quot.lift f (by
    rintro x y (⟨hx, hy⟩ | ⟨⟨⟨γ, s, u⟩, hs⟩, B, C, hC, rfl, rfl⟩)
    · exact (hdeg x hx).trans (hdeg y hy).symm
    · have hC1 : C = 1 := Subtype.ext (hC.trans (blockMatrix_zero_right _ _))
      simp only [f, Sum.elim_inl, hC1, mul_one, map_eq_infty_iff])
  have h1 : f (.inl ⟨(1, s0, ((0 : Fin (1 - 1) → ℝ) : OnePoint _)), le_rfl⟩) =
      f (.inl ⟨(negOne, s0, ((0 : Fin (1 - 1) → ℝ) : OnePoint _)), le_rfl⟩) := congrArg F h
  have h2 : Option.some (1 : Matrix.orthogonalGroup (Fin 1) ℝ) = Option.some negOne := by
    simpa only [Option.some.injEq, Nat.add_one_sub_one, s0, Matrix.zero_empty, Sum.elim_inl,
      coe_ne_infty, or_self, ↓reduceIte, f] using h1
  have h3 := congrFun (congrFun (congrArg Subtype.val (Option.some.inj h2)) 0) 0
  have h4 : (1 : ℝ) = -1 := by
    simpa only [negOne, OneMemClass.coe_one, Matrix.one_apply_eq, Matrix.neg_apply] using h3
  exact absurd h4 (by norm_num)

/-- `O(1)` acts non-trivially on `I_S(ℝ¹, ℝ¹) = O(1)₊`, through the `O`-space `I_S(ℝ¹, -)`
(`indexHomSpace`): `-1` moves `[1, s₀, 0]` to `[-1, s₀, 0]`. -/
theorem orthIndexHomSpace_act_ne :
    (indexHomSpace (fun n => Matrix.orthogonalGroup (Fin n) ℝ) 1).act 1 negOne
        (Quot.mk _ (.inl ⟨(1, s0, ((0 : Fin (1 - 1) → ℝ) : OnePoint _)), le_rfl⟩)) ≠
      Quot.mk _ (.inl ⟨(1, s0, ((0 : Fin (1 - 1) → ℝ) : OnePoint _)), le_rfl⟩) := by
  change (Quot.mk _ (.inl ⟨(negOne * 1, s0, ((0 : Fin (1 - 1) → ℝ) : OnePoint _)), le_rfl⟩) :
    indexHom (fun n => Matrix.orthogonalGroup (Fin n) ℝ) 1 1) ≠ _
  rw [mul_one]
  exact fun h => orthIndexHom_one_one_ne h.symm

/-- `O(1)` acts on `(S⁰ ∧ I_S(ℝ¹, -))(1)` by left multiplication, through the `O`-space
`smashSpace`: `-1 · [0, 1, s₀, y] = [0, -1, s₀, y] = [0, 1, s₀, -1 · y]` (block balancing). -/
theorem orthSmashSpace_act (y : indexHom (fun n => Matrix.orthogonalGroup (Fin n) ℝ) 1 1) :
    ((constSphere _).smashSpace (indexHomSpace (fun n => Matrix.orthogonalGroup (Fin n) ℝ) 1)).act
        1 negOne (Quot.mk _ (.inl ⟨0, 1, s0, y⟩)) =
      Quot.mk _ (.inl ⟨0, 1, s0,
        (indexHomSpace (fun n => Matrix.orthogonalGroup (Fin n) ℝ) 1).act 1 negOne y⟩) := by
  change (Quot.mk _ (.inl ⟨0, negOne * 1, s0, y⟩) : (constSphere _).smash
    (indexHomSpace (fun n => Matrix.orthogonalGroup (Fin n) ℝ) 1) 1) = _
  conv_lhs => rw [mul_one, ← one_mul negOne]
  exact Quot.sound (Or.inr ⟨0, 1, 1, negOne, negOne, s0, y,
    (blockMatrix_zero_left (n := 1) _ _).symm, rfl, rfl⟩)

/-- `S_A(0) = A^{∧0} = S⁰` has exactly two points, for every based `A`. -/
theorem smashPow_zero_two {A : Type} (a₀ : A) :
    ∃ x y : PermutationCategory.smashPow a₀ 0, x ≠ y ∧ ∀ z, z = x ∨ z = y := by
  have hdeg : ∀ x : (Fin 0 → A) ⊕ PUnit.{1},
      Sum.elim (fun v => ∃ i, v i = a₀) (fun _ => True) x → x.isLeft = false := by
    rintro (v | ⟨⟩) hx
    · obtain ⟨i, -⟩ := hx
      exact i.elim0
    · rfl
  let F : PermutationCategory.smashPow a₀ 0 → Bool :=
    Quot.lift Sum.isLeft fun x y h => (hdeg x h.1).trans (hdeg y h.2).symm
  refine ⟨Quot.mk _ (.inl Fin.elim0), Quot.mk _ (.inr PUnit.unit), fun h => ?_, fun z => ?_⟩
  · exact Bool.noConfusion (congrArg F h)
  · induction z using Quot.ind with
    | mk z =>
      rcases z with v | ⟨⟩
      · exact Or.inl (congrArg (fun w => Quot.mk _ (Sum.inl w)) (Subsingleton.elim _ _))
      · exact Or.inr rfl

/-- In `A^{∧2}`, a tuple with a coordinate at `a₀` (in the fat wedge) is the basepoint. -/
theorem smashPow_fatWedge {A : Type} (a₀ a : A) :
    (Quot.mk _ (.inl ![a₀, a]) : PermutationCategory.smashPow a₀ 2) =
      Quot.mk _ (.inr PUnit.unit) :=
  Quot.sound ⟨⟨0, rfl⟩, trivial⟩

/-- `S_A` permutes smash factors: the transposition sends `a ∧ b` to `b ∧ a`. -/
theorem smashPowFunctor_swap {A : Type} [TopologicalSpace A] (a₀ a b : A) :
    ((PermutationCategory.smashPowFunctor a₀).map
      (show (⟨2⟩ : PermutationCategory) ⟶ ⟨2⟩ from Equiv.swap 0 1)).hom
      (Quot.mk _ (.inl ![a, b])) = Quot.mk _ (.inl ![b, a]) := by
  have h : ![a, b] ∘ (Equiv.swap (0 : Fin 2) 1).symm = ![b, a] :=
    funext fun i => by fin_cases i <;> rfl
  exact congrArg (fun w => Quot.mk _ (Sum.inl w)) h

/-- The concatenation of `S_A` on points: `[a] · [b] = [a, b]` in `A^{∧2}`. -/
theorem smashPowConcat_mk {A : Type} (a₀ a b : A) :
    PermutationCategory.smashPowConcat a₀ 1 1 (Quot.mk _ (.inl ![a]), Quot.mk _ (.inl ![b])) =
      Quot.mk _ (.inl ![a, b]) := by
  refine congrArg (fun w => Quot.mk _ (Sum.inl w)) (funext fun i => ?_)
  fin_cases i <;> rfl

/-- The concatenation of `S_A` is based: `(∗, y) ↦ ∗`. -/
theorem smashPowConcat_base_left {A : Type} (a₀ : A) (m n : ℕ)
    (y : PermutationCategory.smashPow a₀ n) :
    PermutationCategory.smashPowConcat a₀ m n (Quot.mk _ (.inr PUnit.unit), y) =
      Quot.mk _ (.inr PUnit.unit) := by
  induction y using Quot.ind
  rfl

/-- The unit `S⁰ ≅ A^{∧0}` of `S_A` sends `∞` to the basepoint `∗` and `s₀` to the other point. -/
theorem smashPowUnit_infty_s0 {A : Type} [TopologicalSpace A] (a₀ : A) :
    PermutationCategory.smashPowUnit a₀ ∞ = Quot.mk _ (.inr PUnit.unit) ∧
      PermutationCategory.smashPowUnit a₀ s0 ≠ Quot.mk _ (.inr PUnit.unit) := by
  refine ⟨rfl, fun h => ?_⟩
  have hdeg : ∀ x : (Fin 0 → A) ⊕ PUnit.{1},
      Sum.elim (fun v => ∃ i, v i = a₀) (fun _ => True) x → x.isLeft = false := by
    rintro (v | ⟨⟩) hx
    · obtain ⟨i, -⟩ := hx
      exact i.elim0
    · rfl
  exact Bool.noConfusion (congrArg (Quot.lift Sum.isLeft fun x y h =>
    (hdeg x h.1).trans (hdeg y h.2).symm) h)

/-- The structure maps of an `S_A`-module are `Σₘ`-equivariant in the `A`-coordinates:
`σ²(x, a ∘ τ) = (1 ⊕ τ) · σ²(x, a)` for the transposition `τ`. -/
theorem smashPowModule_swap {A : Type} [TopologicalSpace A] {a₀ : A} (X : SmashPowModule a₀)
    (n : ℕ) (x : X.X n) (a : Fin 2 → A) :
    SmashPowModule.iter X.σ n 2 x (a ∘ (Equiv.swap 0 1).symm) =
      X.act (n + 2) (Equiv.Perm.blockSum n 2 (1, Equiv.swap 0 1))
        (SmashPowModule.iter X.σ n 2 x a) := by
  have h := X.equivariant n 2 1 (Equiv.swap 0 1) x a
  rw [map_one] at h
  exact h

/-- The iterated structure map of `unitModule`: `σᵐ(x, a) = ∞` if some `aᵢ = ∞`, else `x`. -/
theorem unitModule_iter (n : ℕ) :
    ∀ m (x : sphere 0) (a : Fin m → sphere 0), SmashPowModule.iter
      (fun _ (x a : sphere 0) => a.elim ∞ fun _ => x) n m x a =
        open Classical in if ∃ i, a i = ∞ then ∞ else x
  | 0, x, a => (if_neg fun ⟨i, _⟩ => i.elim0).symm
  | m + 1, x, a => by
    classical
    simp only [SmashPowModule.iter, unitModule_iter n m x (Fin.init a), Fin.exists_fin_succ',
      Fin.init]
    rcases a (Fin.last m) with _ | w
    · exact (if_pos (Or.inr rfl)).symm
    · exact if_congr (or_iff_left (coe_ne_infty w)).symm rfl rfl

/-- `S_{S⁰}` (`(S⁰)^{∧n} ≅ S⁰`, trivial actions) as an `S_{S⁰}`-module, `σ(x, a) = x ∧ a` (a
helper). -/
def unitModule : SmashPowModule (∞ : sphere 0) where
  X _ := sphere 0
  base _ := ∞
  act _ := 1
  act_base _ _ := rfl
  σ _ x a := a.elim ∞ fun _ => x
  continuous_σ _ := continuous_of_discreteTopology
  σ_base _ a := by rcases a with _ | _ <;> rfl
  σ_basepoint _ _ := rfl
  equivariant n m γ τ x a := by
    classical
    change SmashPowModule.iter (X := fun _ => sphere 0)
        (fun _ (x a : sphere 0) => a.elim ∞ fun _ => x) n m x (a ∘ τ.symm) =
      SmashPowModule.iter (X := fun _ => sphere 0)
        (fun _ (x a : sphere 0) => a.elim ∞ fun _ => x) n m x a
    rw [unitModule_iter, unitModule_iter]
    exact if_congr ⟨fun ⟨i, h⟩ => ⟨_, h⟩, fun ⟨i, h⟩ => ⟨τ i, by
      rw [Function.comp_apply, Equiv.symm_apply_apply]; exact h⟩⟩ rfl rfl

/-- An `S_A`-module need not have trivial structure maps: `S_{S⁰}` is an `S_{S⁰}`-module with
`σ(s₀, s₀) = s₀ ≠ ∗`. -/
theorem smashPowModule_σ_ne_base :
    ∃ X : SmashPowModule (∞ : sphere 0), ∃ x a, X.σ 0 x a ≠ X.base 1 :=
  ⟨unitModule, s0, s0, coe_ne_infty _⟩

section SuspModule

open Topology Filter Set

/-- The smash extension `OnePoint P × OnePoint Q → OnePoint R` of a homeomorphism
`P × Q ≃ₜ R`, sending the wedge to `∞`. -/
def smashExt {P Q R : Type} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
    [T2Space P] [T2Space Q] (e : P × Q ≃ₜ R) : C(OnePoint P × OnePoint Q, OnePoint R) where
  toFun p := p.1.elim ∞ fun a => p.2.elim ∞ fun b => ((e (a, b) : R) : OnePoint R)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨p, q⟩
    induction p using OnePoint.rec with
    | infty =>
      refine hasBasis_nhds_infty.tendsto_right_iff.2 fun s hs => ?_
      have hK := (hs.2.image e.symm.continuous).image continuous_fst
      filter_upwards [prod_mem_nhds (hasBasis_nhds_infty.mem_of_mem ⟨hK.isClosed, hK⟩) univ_mem]
      rintro ⟨p', q'⟩ ⟨hp, -⟩
      induction p' using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe a => induction q' using OnePoint.rec with
        | infty => exact Or.inr rfl
        | coe b =>
          refine Or.inl ⟨e (a, b), fun hs' => ?_, rfl⟩
          obtain ⟨a', ha', h⟩ | h := hp
          · exact ha' (by rw [coe_injective h]; exact ⟨_, ⟨_, hs', e.symm_apply_apply _⟩, rfl⟩)
          · exact coe_ne_infty a h
    | coe a₀ => induction q using OnePoint.rec with
      | infty =>
        refine hasBasis_nhds_infty.tendsto_right_iff.2 fun s hs => ?_
        have hK := (hs.2.image e.symm.continuous).image continuous_snd
        filter_upwards [prod_mem_nhds univ_mem (hasBasis_nhds_infty.mem_of_mem ⟨hK.isClosed, hK⟩)]
        rintro ⟨p', q'⟩ ⟨-, hq⟩
        induction p' using OnePoint.rec with
        | infty => exact Or.inr rfl
        | coe a => induction q' using OnePoint.rec with
          | infty => exact Or.inr rfl
          | coe b =>
            refine Or.inl ⟨e (a, b), fun hs' => ?_, rfl⟩
            obtain ⟨b', hb', h⟩ | h := hq
            · exact hb' (by rw [coe_injective h]; exact ⟨_, ⟨_, hs', e.symm_apply_apply _⟩, rfl⟩)
            · exact coe_ne_infty b h
      | coe b₀ =>
        exact ((isOpenEmbedding_coe.prodMap isOpenEmbedding_coe).continuousAt_iff
          (x := (a₀, b₀))).1 (continuous_coe.comp e.continuous).continuousAt

variable (V : Type) [TopologicalSpace V] [T2Space V]

/-- `(V × ℝⁿ) × ℝ¹ ≃ₜ V × ℝⁿ⁺¹`, `((v, w), t) ↦ (v, w ++ t)`. -/
def appendHomeo (n : ℕ) : (V × (Fin n → ℝ)) × (Fin 1 → ℝ) ≃ₜ V × (Fin (n + 1) → ℝ) :=
  (Homeomorph.prodAssoc _ _ _).trans ((Homeomorph.refl V).prodCongr (Fin.appendHomeomorph n 1))

/-- `Σₙ` acts on `OnePoint (V × ℝⁿ)` by permuting the `ℝⁿ` coordinates. -/
def suspAct (n : ℕ) : Equiv.Perm (Fin n) →* (OnePoint (V × (Fin n → ℝ)) ≃ₜ
    OnePoint (V × (Fin n → ℝ))) where
  toFun γ := ((Homeomorph.refl V).prodCongr (Equiv.Perm.coordAct n γ)).onePointCongr
  map_one' := Homeomorph.ext fun p => by cases p <;> rfl
  map_mul' _ _ := Homeomorph.ext fun p => by cases p <;> rfl

/-- The structure map `σ : OnePoint (V × ℝⁿ) ∧ S¹ → OnePoint (V × ℝⁿ⁺¹)`. -/
def suspσ (n : ℕ) (x : OnePoint (V × (Fin n → ℝ))) (t : sphere 1) :
    OnePoint (V × (Fin (n + 1) → ℝ)) :=
  smashExt (appendHomeo V n) (x, t)

/-- `σᵐ((v, w), b) = (v, w ++ b)` on finite points. -/
theorem iter_suspσ (n : ℕ) (v : V) (w : Fin n → ℝ) : ∀ (m : ℕ) (b : Fin m → Fin 1 → ℝ),
    SmashPowModule.iter (suspσ V) n m (((v, w) : V × (Fin n → ℝ)) : OnePoint _)
        (fun i => (b i : sphere 1)) =
      (((v, Fin.append w fun i => b i 0) : V × (Fin (n + m) → ℝ)) : OnePoint _)
  | 0, b => congrArg OnePoint.some (Prod.ext rfl (funext fun i =>
      (Fin.append_left w (fun i : Fin 0 => b i 0) i).symm))
  | m + 1, b => by
    show suspσ V (n + m) (SmashPowModule.iter (suspσ V) n m _ (Fin.init fun i => (b i : sphere 1)))
      (b (Fin.last m) : sphere 1) = _
    rw [show (Fin.init fun i => (b i : sphere 1)) = fun i => (Fin.init b i : sphere 1) from rfl,
      iter_suspσ n v w m (Fin.init b)]
    refine congrArg OnePoint.some (Prod.ext rfl ?_)
    show Fin.append (Fin.append w fun i => Fin.init b i 0) (b (Fin.last m)) = _
    have hb : b (Fin.last m) = fun _ : Fin 1 => b (Fin.last m) 0 :=
      funext fun j => congrArg _ (Subsingleton.elim j 0)
    rw [hb, Fin.append_right_eq_snoc, ← Fin.append_snoc]
    exact congrArg _ (Fin.snoc_init_self (fun i => b i 0))

/-- `σᵐ(∞, a) = ∞`. -/
theorem iter_suspσ_infty (n : ℕ) : ∀ (m : ℕ) (a : Fin m → sphere 1),
    SmashPowModule.iter (suspσ V) n m ∞ a = ∞
  | 0, _ => rfl
  | m + 1, a => by
    show suspσ V (n + m) (SmashPowModule.iter (suspσ V) n m ∞ (Fin.init a)) _ = ∞
    rw [iter_suspσ_infty n m]
    rfl

/-- `σᵐ(x, a) = ∞` as soon as some `aᵢ = ∞`. -/
theorem iter_suspσ_of_infty (n : ℕ) : ∀ (m : ℕ) (x : OnePoint (V × (Fin n → ℝ)))
    (a : Fin m → sphere 1), (∃ i, a i = ∞) → SmashPowModule.iter (suspσ V) n m x a = ∞
  | 0, _, _, ⟨i, _⟩ => i.elim0
  | m + 1, x, a, ⟨i, hi⟩ => by
    show suspσ V (n + m) (SmashPowModule.iter (suspσ V) n m x (Fin.init a)) _ = ∞
    induction i using Fin.lastCases with
    | last =>
      rw [hi]
      generalize SmashPowModule.iter (suspσ V) n m x (Fin.init a) = y
      cases y <;> rfl
    | cast j =>
      rw [iter_suspσ_of_infty n m x (Fin.init a) ⟨j, hi⟩]
      rfl

/-- `(γ ⊕ τ)⁻¹` on the first block. -/
theorem blockSum_symm_castAdd {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (j : Fin n) :
    (Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.castAdd m j) = Fin.castAdd m (γ.symm j) := by
  rw [Equiv.symm_apply_eq]
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply, Equiv.Perm.sumCongrHom_apply,
    Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.apply_symm_apply, finSumFinEquiv_apply_left]

/-- `(γ ⊕ τ)⁻¹` on the second block. -/
theorem blockSum_symm_natAdd {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (j : Fin m) :
    (Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.natAdd n j) = Fin.natAdd n (τ.symm j) := by
  rw [Equiv.symm_apply_eq]
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply, Equiv.Perm.sumCongrHom_apply,
    Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.apply_symm_apply, finSumFinEquiv_apply_right]

/-- Concatenating permuted coordinates is permuting by the block sum. -/
theorem append_perm {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (a : Fin n → ℝ) (b : Fin m → ℝ) :
    Fin.append (fun i => a (γ.symm i)) (fun j => b (τ.symm j)) =
      fun k => Fin.append a b ((Equiv.Perm.blockSum n m (γ, τ)).symm k) := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · rw [Fin.append_left, blockSum_symm_castAdd, Fin.append_left]
  · rw [Fin.append_right, blockSum_symm_natAdd, Fin.append_right]

/-- The `S_{S¹}`-module `Σ^V S`: levels `OnePoint (V × ℝⁿ)` based at `∞`, `Σₙ` permuting the
`ℝⁿ` coordinates, `σ((v, w), t) = (v, w, t)`. For `V = ℝᵏ` this is `S^k ∧ S`, level `Sᵏ⁺ⁿ`. -/
def suspModule : SmashPowModule (∞ : sphere 1) where
  X n := OnePoint (V × (Fin n → ℝ))
  base _ := ∞
  act := suspAct V
  act_base _ _ := rfl
  σ := suspσ V
  continuous_σ n := (smashExt (appendHomeo V n)).continuous
  σ_base _ _ := rfl
  σ_basepoint n x := by cases x <;> rfl
  equivariant n m γ τ x a := by
    induction x using OnePoint.rec with
    | infty =>
      rw [show suspAct V n γ ∞ = ∞ from rfl, iter_suspσ_infty, iter_suspσ_infty]
      rfl
    | coe p =>
      by_cases ha : ∃ i, a i = ∞
      · obtain ⟨i, hi⟩ := ha
        rw [iter_suspσ_of_infty V n m _ _ ⟨i, hi⟩,
          iter_suspσ_of_infty V n m _ _ ⟨τ i, (congrArg a (τ.symm_apply_apply i)).trans hi⟩]
        rfl
      · have hb : ∀ i, ∃ b : Fin 1 → ℝ, a i = (b : sphere 1) := fun i =>
          (ne_infty_iff_exists.1 fun h => ha ⟨i, h⟩).imp fun _ h => h.symm
        choose b hb using hb
        obtain rfl : a = fun i => (b i : sphere 1) := funext hb
        obtain ⟨v, w⟩ := p
        show SmashPowModule.iter (suspσ V) n m (((v, fun i => w (γ.symm i)) : V × _) : OnePoint _)
            (fun i => (b (τ.symm i) : sphere 1)) =
          suspAct V (n + m) _ (SmashPowModule.iter (suspσ V) n m _ fun i => (b i : sphere 1))
        rw [iter_suspσ, iter_suspσ]
        exact congrArg OnePoint.some (Prod.ext rfl (append_perm γ τ w fun i => b i 0))

variable {V} {W : Type} [TopologicalSpace W] [T2Space W]

/-- A homeomorphism `e : V ≃ₜ W` induces the map `Σ^V S → Σ^W S`, `(v, w) ↦ (e v, w)`. -/
def suspHom (e : V ≃ₜ W) : SmashPowModule.Hom (suspModule V) (suspModule W) where
  f n := (e.prodCongr (Homeomorph.refl (Fin n → ℝ))).onePointCongr
  continuous_f n := Homeomorph.continuous _
  f_base _ := rfl
  f_act n γ x := by cases x <;> rfl
  f_σ n x a := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe p => induction a using OnePoint.rec with
      | infty => rfl
      | coe t => rfl

/-- **Inhabitant.** The reflection `(v, w) ↦ (-v, w)` of `Σ^ℝ S = S¹ ∧ S`, a degree `-1` self-map
of the suspension spectrum of `S¹` as a map of `S_{S¹}`-modules. -/
example : SmashPowModule.Hom (suspModule ℝ) (suspModule ℝ) := suspHom (Homeomorph.neg ℝ)

/-- The map of `S_{S¹}`-modules induced by `-id : ℝ ≃ₜ ℝ` exists. -/
theorem nonempty_hom_susp : Nonempty (SmashPowModule.Hom (suspModule ℝ) (suspModule ℝ)) :=
  ⟨suspHom (Homeomorph.neg ℝ)⟩

/-- The reflection is neither the identity nor the zero map: it sends the finite point
`(1, ()) ∈ S¹` of level `0` to `(-1, ())`, which is neither `(1, ())` nor `∞`. -/
theorem suspHom_neg_nondegenerate :
    (suspHom (Homeomorph.neg ℝ)).f 0 (((1 : ℝ), (Fin.elim0 : Fin 0 → ℝ)) : OnePoint _) ≠
        (((1 : ℝ), (Fin.elim0 : Fin 0 → ℝ)) : OnePoint _) ∧
      (suspHom (Homeomorph.neg ℝ)).f 0 (((1 : ℝ), (Fin.elim0 : Fin 0 → ℝ)) : OnePoint _) ≠ ∞ := by
  refine ⟨fun h => ?_, coe_ne_infty _⟩
  have h1 : (-1 : ℝ) = 1 := congrArg Prod.fst (coe_injective h)
  exact absurd h1 (by norm_num)

/-- The structure maps of `Σ^ℝ S` are not trivial: `σ((1, ()), 2) = (1, (2))`. -/
theorem suspModule_σ_ne_base :
    (suspModule ℝ).σ 0 (((1 : ℝ), (Fin.elim0 : Fin 0 → ℝ)) : OnePoint _)
      ((fun _ => (2 : ℝ) : Fin 1 → ℝ) : sphere 1) ≠ (suspModule ℝ).base 1 :=
  coe_ne_infty _

/-- The `Σₙ`-actions of `Σ^ℝ S` are not trivial: the transposition sends `(0, (1, 0))` to
`(0, (0, 1))` in level `2`. -/
theorem suspModule_act_swap :
    (suspModule ℝ).act 2 (Equiv.swap 0 1) (OnePoint.some ((0 : ℝ), ![(1 : ℝ), 0])) =
      OnePoint.some ((0 : ℝ), ![(0 : ℝ), 1]) := by
  refine congrArg OnePoint.some (Prod.ext rfl (funext fun i => ?_))
  fin_cases i <;> rfl

end SuspModule

/-- **Inhabitant.** The reflection `(v, w) ↦ (-v, w)` of `Σ^ℝ S = S¹ ∧ S`, a degree `-1` self-map
of the suspension spectrum of `S¹` as a map of `S_{S¹}`-modules; it is neither the identity nor
the zero map (`reflectionHom_prepWitness_nondegenerate`).
Catalogue: ht-con-the-functors-s-a-t-and-s-a-modules. -/
def reflectionHom_prepWitness : SmashPowModule.Hom (suspModule ℝ) (suspModule ℝ) :=
  suspHom (Homeomorph.neg ℝ)

/-- The reflection moves the finite point `(1, ())` of level `0` to `(-1, ())`, which is neither
`(1, ())` nor `∞`. -/
theorem reflectionHom_prepWitness_nondegenerate :
    reflectionHom_prepWitness.f 0 (((1 : ℝ), (Fin.elim0 : Fin 0 → ℝ)) : OnePoint _) ≠
        (((1 : ℝ), (Fin.elim0 : Fin 0 → ℝ)) : OnePoint _) ∧
      reflectionHom_prepWitness.f 0 (((1 : ℝ), (Fin.elim0 : Fin 0 → ℝ)) : OnePoint _) ≠ ∞ :=
  suspHom_neg_nondegenerate

/-- The collapse of the `A`-basepoint in `(F_m A)(n) = O(n)₊ ∧_{O(n-m)} (A ∧ S^{n-m})`:
`[γ, a₀, v] = ∗` (a pre-simp lemma, applied before the entries are normalised). -/
@[simp ↓] theorem orthShiftDesusp_base_collapse {A : Type} [TopologicalSpace A] (a₀ : A)
    {m n : ℕ} (γ : Matrix.orthogonalGroup (Fin n) ℝ) (v : OnePoint (Fin (n - m) → ℝ))
    (h : m ≤ n) :
    (Quot.mk _ (.inl ⟨(γ, a₀, v), h⟩) :
      shiftDesusp (fun n => Matrix.orthogonalGroup (Fin n) ℝ) a₀ m n) =
      Quot.mk _ (.inr PUnit.unit) :=
  Quot.sound (Or.inl ⟨Or.inl rfl, trivial⟩)

/-- In `I_S(ℝ¹, ℝ¹) = O(1)₊ ∧ S⁰`, the point `[-1, ∞, 0]` (the basepoint `∞` of `S⁰`) is the
basepoint `∗`. -/
theorem orthIndexHom_infty_collapse :
    (Quot.mk _ (.inl ⟨(negOne, ∞, ((0 : Fin (1 - 1) → ℝ) : OnePoint _)), le_rfl⟩) :
      indexHom (fun n => Matrix.orthogonalGroup (Fin n) ℝ) 1 1) = Quot.mk _ (.inr PUnit.unit) :=
  orthShiftDesusp_base_collapse _ _ _ _

/-- `I_S(ℝ¹, ℝ¹) = O(1)₊`: the point `[-1, s₀, 0]` is not the basepoint, `D_S(m, n) = F_m S⁰`
being built on `S⁰` based at `∞`. Catches a `D_S` built on `S⁰` based at the other point `s₀`,
where `[-1, s₀, 0]` is collapsed to `∗`.
Catalogue: ht-con-shift-desuspension-smash-product-and-morphism-category-for-o. -/
theorem orthIndexHom_negOne_ne_base :
    (Quot.mk _ (.inl ⟨(negOne, ((0 : Fin 0 → ℝ) : sphere 0),
        ((0 : Fin (1 - 1) → ℝ) : OnePoint _)), le_rfl⟩) :
      indexHom (fun n => Matrix.orthogonalGroup (Fin n) ℝ) 1 1) ≠ Quot.mk _ (.inr PUnit.unit) :=
  shiftDesusp_mk_ne_base (fun n => Matrix.orthogonalGroup (Fin n) ℝ) (∞ : sphere 0) (m := 1)
    (n := 1) (negOne, ((0 : Fin 0 → ℝ) : sphere 0), ((0 : Fin (1 - 1) → ℝ) : OnePoint _)) le_rfl
    (coe_ne_infty _) (coe_ne_infty _)

/-- Agreement of `SymmetricSpectrum` with MMSS's definition (a `Σ`-spectrum over
`S_Σ = (n ↦ Sⁿ)`): level `m` of `S_Σ` is `Sᵐ`, and the iterated structure maps
`Xₙ ∧ S_Σ(m) → Xₙ₊ₘ` of a symmetric spectrum are `Σₙ × Σₘ`-equivariant for the action of `Σₘ`
on `S_Σ(m)` through the functor `S_Σ`.
Catalogue: ht-def-symmetric-spectrum. -/
theorem symmetricSpectrum_agreement (X : SymmetricSpectrum) (n m : ℕ) (γ : Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin m)) (x : X.X n) (p : sphere m) :
    PermutationCategory.sphereFunctor.obj ⟨m⟩ = TopCat.of (sphere m) ∧
      SymmetricSpectrum.iterStructureMap X.base X.σ n m (X.act n γ x)
          ((PermutationCategory.sphereFunctor.map
            (show (⟨m⟩ : PermutationCategory) ⟶ ⟨m⟩ from τ)).hom p) =
        X.act (n + m) (Equiv.Perm.blockSum n m (γ, τ))
          (SymmetricSpectrum.iterStructureMap X.base X.σ n m x p) :=
  ⟨rfl, X.equivariant n m γ τ x p⟩

section SourceModels

open Topology Filter Set

/-- The isomorphism of `I` given by a linear isometric isomorphism. -/
def isoOfIsometry {V W : LinearIsometryEquivCat.{0}} (e : V.carrier ≃ₗᵢ[ℝ] W.carrier) : V ≅ W :=
  ⟨e, e.symm, e.self_trans_symm, e.symm_trans_self⟩

/-- **Model.** `ℝ² = EuclideanSpace ℝ (Fin 2)` with the standard inner product, as an object of
the category `I` of finite-dimensional real inner product spaces.
See more: Schwede, Global homotopy theory, Remark 3.1.6 (Coordinatized orthogonal spectra), p. 231:
the remark describes orthogonal spectra in coordinates through the spaces `ℝⁿ`; this is the
object at `n = 2`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.4, p. 12,
where the category `I` is introduced.
Clauses carrying the content: `carrier` (`ℝ²`, dimension `2`) and `innerProductSpace` (the
standard inner product, which fixes the morphisms `I(ℝ², ℝ²) ≅ O(2)`); `normedAddCommGroup` is the
norm the inner product induces and `finiteDimensional` is a proof.
First theorem: `euclideanPlaneModel_skeleton`. Separation: `euclideanPlaneModel_not_unit`,
`euclideanPlaneModel_not_line`. -/
def euclideanPlaneModel : LinearIsometryEquivCat.{0} := Rn 2

/-- `ℝ²` has dimension `2`. -/
theorem finrank_euclideanPlaneModel : Module.finrank ℝ euclideanPlaneModel.carrier = 2 :=
  finrank_euclideanSpace_fin

/-- Schwede, Remark 3.1.6, at `ℝ²`: an object of `I` is isometrically isomorphic to `ℝ²` (with
the standard inner product) exactly when it has dimension `2`; so `ℝ²` represents its class in
the small skeleton `{ℝⁿ}`. -/
theorem euclideanPlaneModel_skeleton (V : LinearIsometryEquivCat.{0}) :
    Nonempty (V ≅ euclideanPlaneModel) ↔ Module.finrank ℝ V.carrier = 2 :=
  ⟨fun ⟨e⟩ => ((nonempty_hom_iff V euclideanPlaneModel).1 ⟨e.hom⟩).trans
      finrank_euclideanPlaneModel,
    fun h => ⟨isoOfIsometry ((stdOrthonormalBasis ℝ V.carrier).repr.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr h)))⟩⟩

/-- Separation: `ℝ²` is not the degenerate object, the unit `{0}` of `I` (there is no isometric
isomorphism `ℝ² ≅ {0}`, the dimensions being `2` and `0`). -/
theorem euclideanPlaneModel_not_unit :
    ¬ Nonempty (euclideanPlaneModel ≅ 𝟙_ LinearIsometryEquivCat.{0}) := fun ⟨e⟩ => by
  have h1 := (nonempty_hom_iff _ _).1 ⟨e.hom⟩
  have h2 := (finrank_tensorObj euclideanPlaneModel euclideanPlaneModel).2
  have h3 : (2 : ℕ) = 0 := finrank_euclideanPlaneModel.symm.trans (h1.trans h2)
  exact absurd h3 (by norm_num)

/-- Separation from the nearest degenerate object, the line `ℝ¹` (the smallest non-zero object
of `I`, whose automorphism group `O(1) = {±1}` is finite): `ℝ² ≇ ℝ¹` in `I`, since by
`euclideanPlaneModel_skeleton` an object isomorphic to `ℝ²` has dimension `2`, and `ℝ¹` has
dimension `1`. -/
theorem euclideanPlaneModel_not_line : ¬ Nonempty (euclideanPlaneModel ≅ Rn 1) := fun ⟨e⟩ => by
  have h1 := (euclideanPlaneModel_skeleton (Rn 1)).1 ⟨e.symm⟩
  rw [finrank_euclideanSpace_fin] at h1
  exact absurd h1 (by norm_num)

/-- The canonical map `Sᵐ × Sⁿ → Sᵐ⁺ⁿ` is the homeomorphism `ℝᵐ × ℝⁿ ≅ ℝᵐ⁺ⁿ` on finite points,
collapses exactly the wedge `Sᵐ ∨ Sⁿ`, and is onto: it induces `Sᵐ ∧ Sⁿ ≅ Sᵐ⁺ⁿ`. -/
theorem sphereSmash_canonical (m n : ℕ) :
    (∀ (v : Fin m → ℝ) (w : Fin n → ℝ), sphereSmash m n ((v : sphere m), (w : sphere n)) =
      ((Fin.appendHomeomorph (X := ℝ) m n (v, w) : Fin (m + n) → ℝ) : sphere (m + n))) ∧
    (∀ x y, sphereSmash m n (x, y) = ∞ ↔ x = ∞ ∨ y = ∞) ∧
    Function.Surjective (sphereSmash m n) := by
  refine ⟨fun _ _ => rfl, fun x y => ?_, fun z => ?_⟩
  · induction x using OnePoint.rec with
    | infty => exact iff_of_true rfl (Or.inl rfl)
    | coe a => induction y using OnePoint.rec with
      | infty => exact iff_of_true rfl (Or.inr rfl)
      | coe b => exact iff_of_false (coe_ne_infty _) (not_or.2 ⟨coe_ne_infty _, coe_ne_infty _⟩)
  · induction z using OnePoint.rec with
    | infty => exact ⟨(∞, ∞), rfl⟩
    | coe z =>
      obtain ⟨⟨v, w⟩, hvw⟩ := (Fin.appendHomeomorph (X := ℝ) m n).surjective z
      exact ⟨((v : sphere m), (w : sphere n)), congrArg OnePoint.some hvw⟩

/-- The structure map `σₙ = Sⁿ ∧ S¹ → Sⁿ⁺¹` of the sphere spectrum, the canonical map. -/
def sphereModelσ (n : ℕ) (x : sphere n) (t : sphere 1) : sphere (n + 1) := sphereSmash n 1 (x, t)

/-- `σᵐ(w, b) = w ++ b` on finite points. -/
theorem iter_sphereModelσ (n : ℕ) (w : Fin n → ℝ) : ∀ (m : ℕ) (b : Fin m → Fin 1 → ℝ),
    SmashPowModule.iter sphereModelσ n m (w : sphere n) (fun i => (b i : sphere 1)) =
      ((Fin.append w fun i => b i 0 : Fin (n + m) → ℝ) : sphere (n + m))
  | 0, b => congrArg OnePoint.some (funext fun i =>
      (Fin.append_left w (fun i : Fin 0 => b i 0) i).symm)
  | m + 1, b => by
    show sphereModelσ (n + m)
      (SmashPowModule.iter sphereModelσ n m _ (Fin.init fun i => (b i : sphere 1)))
      (b (Fin.last m) : sphere 1) = _
    rw [show (Fin.init fun i => (b i : sphere 1)) = fun i => (Fin.init b i : sphere 1) from rfl,
      iter_sphereModelσ n w m (Fin.init b)]
    refine congrArg OnePoint.some ?_
    show Fin.append (Fin.append w fun i => Fin.init b i 0) (b (Fin.last m)) = _
    have hb : b (Fin.last m) = fun _ : Fin 1 => b (Fin.last m) 0 :=
      funext fun j => congrArg _ (Subsingleton.elim j 0)
    rw [hb, Fin.append_right_eq_snoc, ← Fin.append_snoc]
    exact congrArg _ (Fin.snoc_init_self (fun i => b i 0))

/-- `σᵐ(∞, a) = ∞` for the sphere spectrum. -/
theorem iter_sphereModelσ_infty (n : ℕ) : ∀ (m : ℕ) (a : Fin m → sphere 1),
    SmashPowModule.iter sphereModelσ n m ∞ a = ∞
  | 0, _ => rfl
  | m + 1, a => by
    show sphereModelσ (n + m) (SmashPowModule.iter sphereModelσ n m ∞ (Fin.init a)) _ = ∞
    rw [iter_sphereModelσ_infty n m]
    rfl

/-- `σᵐ(x, a) = ∞` as soon as some `aᵢ = ∞`, for the sphere spectrum. -/
theorem iter_sphereModelσ_of_infty (n : ℕ) : ∀ (m : ℕ) (x : sphere n)
    (a : Fin m → sphere 1), (∃ i, a i = ∞) → SmashPowModule.iter sphereModelσ n m x a = ∞
  | 0, _, _, ⟨i, _⟩ => i.elim0
  | m + 1, x, a, ⟨i, hi⟩ => by
    show sphereModelσ (n + m) (SmashPowModule.iter sphereModelσ n m x (Fin.init a)) _ = ∞
    induction i using Fin.lastCases with
    | last =>
      rw [hi]
      generalize SmashPowModule.iter sphereModelσ n m x (Fin.init a) = y
      cases y <;> rfl
    | cast j =>
      rw [iter_sphereModelσ_of_infty n m x (Fin.init a) ⟨j, hi⟩]
      rfl

/-- **Model.** The symmetric sphere spectrum `S` as an `S_A`-module for `A = S¹` (a symmetric
spectrum; by MMSS Example 4.3, symmetric spectra are the `S_A`-modules for `A = S¹`): level `n`
is `Sⁿ`, `Σₙ` permutes the coordinates, and `σₙ : Sⁿ ∧ S¹ → Sⁿ⁺¹` is the canonical map.
See more: Schwede, Symmetric spectra (book project), Example 1.8, p. 12, which introduces the
sphere spectrum.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.3, p. 12.
Clauses carrying the content: `X` (the spheres `Sⁿ`), `act` (the coordinate permutations, not
trivial: `sphereModel_nontrivial`) and `σ` (the canonical homeomorphism `Sⁿ ∧ S¹ ≅ Sⁿ⁺¹`, not
null); `equivariant` does work because both `act` and `σ` are non-trivial; `base` is `∞`, and
`act_base`, `continuous_σ`, `σ_base`, `σ_basepoint` are proofs.
First theorem (Schwede, Example 1.8, p. 12, on the ring structure of `S`):
`sphereModel_commutative_ring`. Separation from the nearest degenerate module (the same spheres
and `Σₙ`-actions with null structure maps, `sphereNullModel`): `sphereModel_separation`. -/
def sphereModel : SmashPowModule (∞ : sphere 1) where
  X n := sphere n
  base _ := ∞
  act := sphereAct
  act_base _ _ := rfl
  σ := sphereModelσ
  continuous_σ n := (sphereSmash n 1).continuous
  σ_base _ _ := rfl
  σ_basepoint n x := by cases x <;> rfl
  equivariant n m γ τ x a := by
    induction x using OnePoint.rec with
    | infty =>
      rw [show sphereAct n γ ∞ = ∞ from rfl, iter_sphereModelσ_infty, iter_sphereModelσ_infty]
      rfl
    | coe w =>
      by_cases ha : ∃ i, a i = ∞
      · obtain ⟨i, hi⟩ := ha
        rw [iter_sphereModelσ_of_infty n m _ _ ⟨i, hi⟩,
          iter_sphereModelσ_of_infty n m _ _
            ⟨τ i, (congrArg a (τ.symm_apply_apply i)).trans hi⟩]
        rfl
      · have hb : ∀ i, ∃ b : Fin 1 → ℝ, a i = (b : sphere 1) := fun i =>
          (ne_infty_iff_exists.1 fun h => ha ⟨i, h⟩).imp fun _ h => h.symm
        choose b hb using hb
        obtain rfl : a = fun i => (b i : sphere 1) := funext hb
        show SmashPowModule.iter sphereModelσ n m
            ((fun i => w (γ.symm i) : Fin n → ℝ) : sphere n)
            (fun i => (b (τ.symm i) : sphere 1)) =
          sphereAct (n + m) _ (SmashPowModule.iter sphereModelσ n m _ fun i => (b i : sphere 1))
        rw [iter_sphereModelσ, iter_sphereModelσ]
        exact congrArg OnePoint.some (append_perm γ τ w fun i => b i 0)

/-- Schwede, Example 1.8, at `S`: `σₙ : Sⁿ ∧ S¹ → Sⁿ⁺¹` is the canonical homeomorphism (the
homeomorphism `ℝⁿ × ℝ¹ ≅ ℝⁿ⁺¹` on finite points, collapsing exactly the wedge, onto), and the
iterated structure maps `Sⁿ ∧ Sᵐ → Sⁿ⁺ᵐ` are the canonical maps `sphereSmash n m` (the
multiplication of the commutative symmetric ring spectrum `S`). -/
theorem sphereModel_σ_canonical (n : ℕ) :
    (∀ (v : Fin n → ℝ) (t : Fin 1 → ℝ), sphereModel.σ n (v : sphere n) (t : sphere 1) =
      ((Fin.appendHomeomorph (X := ℝ) n 1 (v, t) : Fin (n + 1) → ℝ) : sphere (n + 1))) ∧
    (∀ x t, sphereModel.σ n x t = ∞ ↔ x = ∞ ∨ t = ∞) ∧
    Function.Surjective (fun p : sphere n × sphere 1 => sphereModel.σ n p.1 p.2) ∧
    ∀ (m : ℕ) (v : Fin n → ℝ) (b : Fin m → Fin 1 → ℝ),
      SmashPowModule.iter sphereModel.σ n m (v : sphere n) (fun i => (b i : sphere 1)) =
        sphereSmash n m ((v : sphere n), ((fun i => b i 0 : Fin m → ℝ) : sphere m)) :=
  ⟨(sphereSmash_canonical n 1).1, fun x t => (sphereSmash_canonical n 1).2.1 x t,
    fun z => (sphereSmash_canonical n 1).2.2 z, fun m v b => iter_sphereModelσ n v m b⟩

/-- Separation: `S` is not a trivial module — its structure map `σ₀(s₀, 2) = (2)` is not the
basepoint, and the transposition of `Σ₂` moves `(1, 0)` to `(0, 1)` in level `2`. -/
theorem sphereModel_nontrivial :
    sphereModel.σ 0 s0 ((fun _ => (2 : ℝ) : Fin 1 → ℝ) : sphere 1) ≠ sphereModel.base 1 ∧
      sphereModel.act 2 (Equiv.swap 0 1) (((![1, 0] : Fin 2 → ℝ)) : sphere 2) =
        ((![0, 1] : Fin 2 → ℝ) : sphere 2) ∧
      ((![1, 0] : Fin 2 → ℝ) : sphere 2) ≠ ((![0, 1] : Fin 2 → ℝ) : sphere 2) := by
  refine ⟨coe_ne_infty _, congrArg OnePoint.some (funext fun i => ?_), fun h => ?_⟩
  · fin_cases i <;> rfl
  · have h1 : (1 : ℝ) = 0 := congrFun (coe_injective h) 0
    exact absurd h1 (by norm_num)

/-- A proper map extends continuously to one-point compactifications. -/
theorem tendsto_coclosedCompact_of_isProperMap {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsProperMap f) :
    Tendsto f (coclosedCompact X) (coclosedCompact Y) :=
  (hasBasis_coclosedCompact.tendsto_iff hasBasis_coclosedCompact).2 fun K hK =>
    ⟨f ⁻¹' K, ⟨hK.1.preimage hf.continuous, hf.isCompact_preimage hK.2⟩, fun _ hx => hx⟩

/-- Level `n` of `F₁S¹`: `Σₙ₊ ∧_{Σₙ₋₁} Sⁿ`, read through the coset map `γΣₙ₋₁ ↦ γ(0)` as the wedge
`⋁_{i ∈ Fin n} Sⁿ = OnePoint (Fin n × ℝⁿ)` (the point for `n = 0`). -/
abbrev freeLevel (n : ℕ) : Type := OnePoint (Fin n × (Fin n → ℝ))

/-- `Σₙ` acts on `⋁_{Fin n} Sⁿ` by `γ · (i, w) = (γ i, γ · w)`. -/
def freeAct (n : ℕ) : Equiv.Perm (Fin n) →* (freeLevel n ≃ₜ freeLevel n) where
  toFun γ := (Homeomorph.prodCongr { γ with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
    (Equiv.Perm.coordAct n γ)).onePointCongr
  map_one' := Homeomorph.ext fun p => by cases p <;> rfl
  map_mul' _ _ := Homeomorph.ext fun p => by cases p <;> rfl

/-- `Fin n × ℝᵏ → Fin (n + 1) × ℝᵏ`, `(i, w) ↦ (i, w)`, is proper. -/
theorem isProperMap_castSucc_prod (n k : ℕ) :
    IsProperMap (Prod.map Fin.castSucc id : Fin n × (Fin k → ℝ) → Fin (n + 1) × (Fin k → ℝ)) :=
  ((continuous_of_discreteTopology (f := (Fin.castSucc : Fin n → Fin (n + 1)))).isClosedEmbedding
    (Fin.castSucc_injective n)).isProperMap.prodMap isProperMap_id

/-- The structure map `σ((i, w), t) = (i, w ++ t)` of `F₁S¹`. -/
def freeσ (n : ℕ) (x : freeLevel n) (t : sphere 1) : freeLevel (n + 1) :=
  OnePoint.map (Prod.map Fin.castSucc id) (smashExt (appendHomeo (Fin n) n) (x, t))

/-- `σᵐ((i, w), b) = (i, w ++ b)` on finite points of `F₁S¹`. -/
theorem iter_freeσ (n : ℕ) (i : Fin n) (w : Fin n → ℝ) : ∀ (m : ℕ) (b : Fin m → Fin 1 → ℝ),
    SmashPowModule.iter freeσ n m (((i, w) : Fin n × (Fin n → ℝ)) : freeLevel n)
        (fun j => (b j : sphere 1)) =
      (((Fin.castAdd m i, Fin.append w fun j => b j 0) : Fin (n + m) × (Fin (n + m) → ℝ)) :
        freeLevel (n + m))
  | 0, b => congrArg OnePoint.some (Prod.ext rfl (funext fun k =>
      (Fin.append_left w (fun j : Fin 0 => b j 0) k).symm))
  | m + 1, b => by
    show freeσ (n + m) (SmashPowModule.iter freeσ n m _ (Fin.init fun j => (b j : sphere 1)))
      (b (Fin.last m) : sphere 1) = _
    rw [show (Fin.init fun j => (b j : sphere 1)) = fun j => (Fin.init b j : sphere 1) from rfl,
      iter_freeσ n i w m (Fin.init b)]
    refine congrArg OnePoint.some (Prod.ext rfl ?_)
    show Fin.append (Fin.append w fun j => Fin.init b j 0) (b (Fin.last m)) = _
    have hb : b (Fin.last m) = fun _ : Fin 1 => b (Fin.last m) 0 :=
      funext fun j => congrArg _ (Subsingleton.elim j 0)
    rw [hb, Fin.append_right_eq_snoc, ← Fin.append_snoc]
    exact congrArg _ (Fin.snoc_init_self (fun j => b j 0))

/-- `σᵐ(∞, a) = ∞` in `F₁S¹`. -/
theorem iter_freeσ_infty (n : ℕ) : ∀ (m : ℕ) (a : Fin m → sphere 1),
    SmashPowModule.iter freeσ n m ∞ a = ∞
  | 0, _ => rfl
  | m + 1, a => by
    show freeσ (n + m) (SmashPowModule.iter freeσ n m ∞ (Fin.init a)) _ = ∞
    rw [iter_freeσ_infty n m]
    rfl

/-- `σᵐ(x, a) = ∞` in `F₁S¹` as soon as some `aᵢ = ∞`. -/
theorem iter_freeσ_of_infty (n : ℕ) : ∀ (m : ℕ) (x : freeLevel n)
    (a : Fin m → sphere 1), (∃ i, a i = ∞) → SmashPowModule.iter freeσ n m x a = ∞
  | 0, _, _, ⟨i, _⟩ => i.elim0
  | m + 1, x, a, ⟨i, hi⟩ => by
    show freeσ (n + m) (SmashPowModule.iter freeσ n m x (Fin.init a)) _ = ∞
    induction i using Fin.lastCases with
    | last =>
      rw [hi]
      generalize SmashPowModule.iter freeσ n m x (Fin.init a) = y
      cases y <;> rfl
    | cast j =>
      rw [iter_freeσ_of_infty n m x (Fin.init a) ⟨j, hi⟩]
      rfl

/-- `(γ ⊕ τ)(i) = γ(i)` on the first block. -/
theorem blockSum_castAdd {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (i : Fin n) : Fin.castAdd m (γ i) = Equiv.Perm.blockSum n m (γ, τ) (Fin.castAdd m i) :=
  (Equiv.symm_apply_eq _).1
    ((blockSum_symm_castAdd γ τ (γ i)).trans (congrArg _ (γ.symm_apply_apply i)))

/-- The free `S_{S¹}`-module `F₁S¹` on `S¹` in level `1`: level `n` is
`Σₙ₊ ∧_{Σₙ₋₁} Sⁿ ≅ ⋁_{i ∈ Fin n} Sⁿ` (through `[γ, x] ↦ (γ(0), γ · x)`), `Σₙ` acting by
`γ · (i, w) = (γ i, γ · w)`, `σ((i, w), t) = (i, w ++ t)`. The identification of these levels
with the orbit formula `Σₙ₊ ∧_{Σₙ₋₁} Sⁿ` is by the coset map, not formalised here.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 8.4, p. 25. -/
def freeModel : SmashPowModule (∞ : sphere 1) where
  X := freeLevel
  base _ := ∞
  act := freeAct
  act_base _ _ := rfl
  σ := freeσ
  continuous_σ n := (OnePoint.continuous_map (continuous_of_discreteTopology.prodMap
      continuous_id) (tendsto_coclosedCompact_of_isProperMap (isProperMap_castSucc_prod n
        (n + 1)))).comp (smashExt (appendHomeo (Fin n) n)).continuous
  σ_base _ _ := rfl
  σ_basepoint n x := by cases x <;> rfl
  equivariant n m γ τ x a := by
    induction x using OnePoint.rec with
    | infty =>
      rw [show freeAct n γ ∞ = ∞ from rfl, iter_freeσ_infty, iter_freeσ_infty]
      rfl
    | coe p =>
      by_cases ha : ∃ i, a i = ∞
      · obtain ⟨i, hi⟩ := ha
        rw [iter_freeσ_of_infty n m _ _ ⟨i, hi⟩,
          iter_freeσ_of_infty n m _ _ ⟨τ i, (congrArg a (τ.symm_apply_apply i)).trans hi⟩]
        rfl
      · have hb : ∀ i, ∃ b : Fin 1 → ℝ, a i = (b : sphere 1) := fun i =>
          (ne_infty_iff_exists.1 fun h => ha ⟨i, h⟩).imp fun _ h => h.symm
        choose b hb using hb
        obtain rfl : a = fun i => (b i : sphere 1) := funext hb
        obtain ⟨i, w⟩ := p
        show SmashPowModule.iter freeσ n m
            (((γ i, fun k => w (γ.symm k)) : Fin n × (Fin n → ℝ)) : freeLevel n)
            (fun j => (b (τ.symm j) : sphere 1)) =
          freeAct (n + m) _ (SmashPowModule.iter freeσ n m _ fun j => (b j : sphere 1))
        rw [iter_freeσ, iter_freeσ]
        exact congrArg OnePoint.some
          (Prod.ext (blockSum_castAdd γ τ i) (append_perm γ τ w fun j => b j 0))

/-- The generator `S¹ → (F₁S¹)(1)`, `t ↦ (0, t)`. -/
def freeGen (t : sphere 1) : freeModel.X 1 := OnePoint.map (fun v => ((0 : Fin 1), v)) t

/-- **Model.** `λ₀ : F₁S¹ → F₀S⁰ = S`, the map of `S_{S¹}`-modules (symmetric spectra) adjoint to
the identity `S¹ = (F₀S⁰)₁`; on `(F₁S¹)(n) ≅ ⋁_{Fin n} Sⁿ` it folds the wedge onto `Sⁿ`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 8.4, p. 25,
where the maps `λ` are defined as adjoints; Lemma 8.6, p. 25.
Clauses carrying the content: `f` (the fold `⋁_{Fin n} Sⁿ → Sⁿ`, neither zero nor injective),
with `f_act` and `f_σ` (equivariance and compatibility with `σ`, which both do work: the
`Σₙ`-actions and structure maps of `F₁S¹` and `S` are non-trivial); `continuous_f`, `f_base` are
proofs. First theorem (MMSS Lemma 8.5, p. 25), at `n = 0`: `lambdaZero_lemma85`.
Separation: `lambdaZero_separation`. -/
def lambdaZero : SmashPowModule.Hom freeModel sphereModel where
  f _ := OnePoint.map Prod.snd
  continuous_f _ := OnePoint.continuous_map continuous_snd
    (tendsto_coclosedCompact_of_isProperMap isProperMap_snd_of_compactSpace)
  f_base _ := rfl
  f_act _ _ x := by cases x <;> rfl
  f_σ _ x a := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe p => induction a using OnePoint.rec with
      | infty => rfl
      | coe t => rfl

/-- `σ₀(s₀, t) = t` in the sphere spectrum: `S⁰ ∧ S¹ = S¹`. -/
theorem sphereModel_σ_s0 (t : sphere 1) : sphereModel.σ 0 s0 t = t := by
  induction t using OnePoint.rec with
  | infty => rfl
  | coe v =>
    refine congrArg OnePoint.some (funext fun k => ?_)
    obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact Fin.append_right (Fin.elim0 : Fin 0 → ℝ) v 0

/-- MMSS Definition 8.4 and Lemma 8.5 at `n = 0`, proved at `λ₀`: `λ₀` restricts on the
generator `S¹ → (F₁S¹)(1)` to the identity `S¹ = (F₀S⁰)₁`; and for every `S_{S¹}`-module `X`,
`λ₀^* : D_S(F₀S⁰, X) → D_S(F₁S¹, X)` is `σ̃ : X₀ → ΩX₁` under `ψ ↦ ψ(s₀)` and
`φ ↦ (t ↦ φ(0, t))`: `(ψ ∘ λ₀)(0, t) = σ(ψ(s₀), t)`. -/
theorem lambdaZero_adjoint (t : sphere 1) :
    lambdaZero.f 1 (freeGen t) = t ∧
      ∀ (X : SmashPowModule (∞ : sphere 1)) (ψ : SmashPowModule.Hom sphereModel X),
        ψ.f 1 (lambdaZero.f 1 (freeGen t)) = X.σ 0 (ψ.f 0 s0) t := by
  have h : lambdaZero.f 1 (freeGen t) = t := by cases t <;> rfl
  refine ⟨h, fun X ψ => ?_⟩
  rw [h]
  conv_lhs => rw [← sphereModel_σ_s0 t]
  exact ψ.f_σ 0 s0 t

/-- Separation: `λ₀` is neither the zero map (it sends `(0, 0) ∈ (F₁S¹)(1)` to `0 ≠ ∞`) nor an
isomorphism: in level `2` it identifies the two wedge summands `(0, 0) ≠ (1, 0)` of
`(F₁S¹)(2) = S² ∨ S²`. -/
theorem lambdaZero_separation :
    lambdaZero.f 1 (freeGen ((0 : Fin 1 → ℝ) : sphere 1)) ≠ ∞ ∧
      ¬ Function.Injective (lambdaZero.f 2) := by
  refine ⟨coe_ne_infty _, fun h => ?_⟩
  have h1 := h (a₁ := (((0 : Fin 2), (0 : Fin 2 → ℝ)) : freeLevel 2))
    (a₂ := (((1 : Fin 2), (0 : Fin 2 → ℝ)) : freeLevel 2)) rfl
  exact absurd (congrArg Prod.fst (coe_injective h1)) (by decide)

/-- A finite point `w ∈ Sⁿ⁺¹` is `σₙ(w|ₙ, w(n))` in the sphere spectrum. -/
theorem sphereModel_coe_eq_σ (n : ℕ) (w : Fin (n + 1) → ℝ) :
    ((w : Fin (n + 1) → ℝ) : sphere (n + 1)) = sphereModel.σ n ((Fin.init w : Fin n → ℝ) : sphere n)
      ((fun _ => w (Fin.last n) : Fin 1 → ℝ) : sphere 1) := by
  refine Eq.trans ?_ (iter_sphereModelσ n (Fin.init w) 1 fun _ _ => w (Fin.last n)).symm
  refine congrArg OnePoint.some ?_
  rw [Fin.append_right_eq_snoc]
  exact (Fin.snoc_init_self w).symm

/-- A map of `S_{S¹}`-modules out of `S = F₀S⁰` is determined by `ψ₀(s₀) ∈ X₀` (the injective
half of `D_S(F₀S⁰, X) ≅ X₀`): `S⁰ = {s₀, ∞}` and `w = σₙ(w|ₙ, w(n))` in `Sⁿ⁺¹`. -/
theorem sphereModel_hom_ext {X : SmashPowModule (∞ : sphere 1)}
    (ψ ψ' : SmashPowModule.Hom sphereModel X) (h : ψ.f 0 s0 = ψ'.f 0 s0) : ψ = ψ' := by
  have key : ∀ n x, ψ.f n x = ψ'.f n x := by
    intro n
    induction n with
    | zero =>
      intro x
      induction x using OnePoint.rec with
      | infty => exact (ψ.f_base 0).trans (ψ'.f_base 0).symm
      | coe v =>
        obtain rfl : v = 0 := Subsingleton.elim _ _
        exact h
    | succ n ih =>
      intro x
      induction x using OnePoint.rec with
      | infty => exact (ψ.f_base _).trans (ψ'.f_base _).symm
      | coe w =>
        rw [sphereModel_coe_eq_σ]
        exact (ψ.f_σ n _ _).trans ((congrArg (fun y => X.σ n y _) (ih _)).trans
          (ψ'.f_σ n _ _).symm)
  exact SmashPowModule.Hom.ext (funext fun n => funext (key n))

/-- A finite point `(j, w)` of `(F₁S¹)(n + 1)` with `j < n` is `σₙ((j, w|ₙ), w(n))`. -/
theorem freeModel_coe_eq_σ (n : ℕ) (j : Fin n) (w : Fin (n + 1) → ℝ) :
    (((Fin.castSucc j, w) : Fin (n + 1) × (Fin (n + 1) → ℝ)) : freeLevel (n + 1)) =
      freeModel.σ n (((j, Fin.init w) : Fin n × (Fin n → ℝ)) : freeLevel n)
        ((fun _ => w (Fin.last n) : Fin 1 → ℝ) : sphere 1) := by
  refine Eq.trans ?_ (iter_freeσ n j (Fin.init w) 1 fun _ _ => w (Fin.last n)).symm
  refine congrArg OnePoint.some (Prod.ext rfl ?_)
  change w = Fin.append (Fin.init w) fun _ : Fin 1 => w (Fin.last n)
  rw [Fin.append_right_eq_snoc]
  exact (Fin.snoc_init_self w).symm

/-- `F₁S¹` is generated by `S¹ → (F₁S¹)(1)`: a map of `S_{S¹}`-modules out of `F₁S¹` is
determined by its restriction `t ↦ φ₁(0, t)` to the generator (the injective half of
`D_S(F₁S¹, X) ≅ ΩX₁`). Every finite point `(i, w)` of `(F₁S¹)(n + 2)` is `γ · (0, w ∘ γ)` for
`γ = (0 i)`, and `(0, v) = σ((0, v|), v(n + 1))`; in level `1`, `(0, v)` is the generator. -/
theorem freeModel_hom_ext {X : SmashPowModule (∞ : sphere 1)}
    (φ φ' : SmashPowModule.Hom freeModel X)
    (h : ∀ t, φ.f 1 (freeGen t) = φ'.f 1 (freeGen t)) : φ = φ' := by
  have key : ∀ n x, φ.f n x = φ'.f n x := by
    intro n
    induction n with
    | zero =>
      intro x
      induction x using OnePoint.rec with
      | infty => exact (φ.f_base 0).trans (φ'.f_base 0).symm
      | coe p => exact p.1.elim0
    | succ n ih =>
      have hc : ∀ (j : Fin n) (w : Fin (n + 1) → ℝ),
          φ.f (n + 1) (((Fin.castSucc j, w) : Fin (n + 1) × (Fin (n + 1) → ℝ)) : freeLevel _) =
            φ'.f (n + 1) (((Fin.castSucc j, w) : Fin (n + 1) × _) : freeLevel _) := by
        intro j w
        rw [freeModel_coe_eq_σ]
        exact (φ.f_σ n _ _).trans ((congrArg (fun y => X.σ n y _) (ih _)).trans
          (φ'.f_σ n _ _).symm)
      intro x
      induction x using OnePoint.rec with
      | infty => exact (φ.f_base _).trans (φ'.f_base _).symm
      | coe p =>
        obtain ⟨i, w⟩ := p
        cases n with
        | zero =>
          obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
          exact h (w : sphere 1)
        | succ k =>
          let γ : Equiv.Perm (Fin (k + 1 + 1)) := Equiv.swap (Fin.castSucc 0) i
          have ha : (((i, w) : Fin (k + 1 + 1) × (Fin (k + 1 + 1) → ℝ)) : freeLevel _) =
              freeModel.act (k + 1 + 1) γ
                (((Fin.castSucc 0, w ∘ γ) : Fin (k + 1 + 1) × _) : freeLevel _) := by
            refine congrArg OnePoint.some (Prod.ext ?_ (funext fun l => ?_))
            · exact (Equiv.swap_apply_left (Fin.castSucc 0) i).symm
            · exact congrArg w (γ.apply_symm_apply l).symm
          rw [ha]
          exact (φ.f_act _ γ _).trans ((congrArg (X.act _ γ) (hc 0 _)).trans
            (φ'.f_act _ γ _).symm)
  exact SmashPowModule.Hom.ext (funext fun n => funext (key n))

/-- MMSS Lemma 8.5 at `n = 0`, proved at `λ₀ : F₁S¹ → F₀S⁰ = S`: for every `S_{S¹}`-module `X`,
`ψ ↦ ψ₀(s₀)` embeds `D_S(F₀S⁰, X)` in `X₀`, `φ ↦ (t ↦ φ₁(0, t))` embeds `D_S(F₁S¹, X)` in the
maps `S¹ → X₁`, and under these `λ₀^* : ψ ↦ ψ ∘ λ₀` is `σ̃ : X₀ → ΩX₁`, `x ↦ σ₀(x, -)`. (Only the
injective halves of the two canonical homeomorphisms are proved here.) -/
theorem lambdaZero_lemma85 (X : SmashPowModule (∞ : sphere 1)) :
    Function.Injective (fun ψ : SmashPowModule.Hom sphereModel X => ψ.f 0 s0) ∧
      Function.Injective
        (fun φ : SmashPowModule.Hom freeModel X => fun t => φ.f 1 (freeGen t)) ∧
      ∀ (ψ : SmashPowModule.Hom sphereModel X) (t : sphere 1),
        ψ.f 1 (lambdaZero.f 1 (freeGen t)) = X.σ 0 (ψ.f 0 s0) t :=
  ⟨fun _ _ h => sphereModel_hom_ext _ _ h, fun _ _ h => freeModel_hom_ext _ _ (congrFun h),
    fun ψ t => (lambdaZero_adjoint t).2 X ψ⟩

/-- **Model.** The sphere `N`-space `S = S_N`, `n ↦ Sⁿ`, with the trivial groups `N(n) = {1}`
acting trivially (the `N`-space underlying the sphere prespectrum).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.1, p. 11,
which introduces the sphere diagram spaces and their multiplication.
Clauses carrying the content: `X` (the spheres `Sⁿ`) and `base` (`∞`, which the multiplication
`sphereNatMul` on `MatrixGroupSpace.smash` needs: the canonical maps send exactly the wedge to
`∞`). `act` is the identity because the axiom `act_one` forces it (`N(n) = {1}`); `act_one`,
`act_mul`, `act_base`, `continuous_act` are proofs.
First theorem (Example 4.1, stated through `MatrixGroupSpace.smash`):
`sphereNatModel_strong_not_symmetric`. Separation from the nearest degenerate `N`-space, the
constant `S⁰` (`constSphere natGroup`, whose multiplication is symmetric):
`sphereNatModel_separation`. -/
def sphereNatModel : MatrixGroupSpace.{0} natGroup where
  X n := sphere n
  base _ := ∞
  act _ _ x := x
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd

/-- MMSS Example 4.1 at `S_N`: it is strong monoidal — the canonical maps
`Sᵐ ∧ Sⁿ → Sᵐ⁺ⁿ` on its levels are homeomorphisms off the wedge, collapse exactly the wedge and
are onto — but not symmetric: the twist of `S¹ ∧ S¹` is not carried to the identity of `S²`,
`(1) ∧ (0) ↦ (1, 0)` while `(0) ∧ (1) ↦ (0, 1)`. -/
theorem sphereNatModel_monoidal_not_symmetric :
    (∀ m n, (∀ (v : Fin m → ℝ) (w : Fin n → ℝ),
        sphereSmash m n (((v : sphere m) : sphereNatModel.X m),
            ((w : sphere n) : sphereNatModel.X n)) =
((Fin.appendHomeomorph (X := ℝ) m n (v, w) : Fin (m + n) → ℝ) : sphere (m + n))) ∧
      (∀ (x : sphereNatModel.X m) (y : sphereNatModel.X n),
        sphereSmash m n (x, y) = ∞ ↔ x = ∞ ∨ y = ∞) ∧
      Function.Surjective (sphereSmash m n)) ∧
    ∃ p q : sphereNatModel.X 1, sphereSmash 1 1 (p, q) ≠ sphereSmash 1 1 (q, p) := by
  refine ⟨fun m n => sphereSmash_canonical m n, ((fun _ => 1 : Fin 1 → ℝ) : sphere 1),
    ((fun _ => 0 : Fin 1 → ℝ) : sphere 1), fun h => ?_⟩
  have h1 : (1 : ℝ) = 0 := congrFun (coe_injective h) 0
  exact absurd h1 (by norm_num)

/-- Separation: `S_N` is not a degenerate `N`-space (the point, or the constant `S⁰`): its level
`1` is infinite and its basepoint differs from `0 ∈ S¹`. -/
theorem sphereNatModel_nontrivial :
    Infinite (sphereNatModel.X 1) ∧ sphereNatModel.base 1 ≠ ((0 : Fin 1 → ℝ) : sphere 1) :=
  ⟨Infinite.of_injective (fun r : ℝ => ((fun _ => r : Fin 1 → ℝ) : sphere 1))
    fun _ _ h => congrFun (coe_injective h) 0, (coe_ne_infty _).symm⟩

/-- The `O(n)`-action on `Sⁿ`: `A · v = Av`, `A · ∞ = ∞`. -/
def orthSphereAct (n : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ) (x : sphere n) : sphere n :=
  OnePoint.map ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ ·) x

/-- The `O(n)`-action on `Sⁿ` is continuous: off `∞` it is matrix multiplication, and near `∞`
the set of `(B, v)` with `Bv` in a compact `K` lies in `O(n) × L`, `L = {Bᵀ y | B ∈ O(n), y ∈ K}`
compact (`O(n)` is compact and `Bᵀ B = 1`). -/
theorem continuous_orthSphereAct (n : ℕ) :
    Continuous fun p : Matrix.orthogonalGroup (Fin n) ℝ × sphere n => orthSphereAct n p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨A, x⟩ => ?_
  induction x using OnePoint.rec with
  | infty =>
    refine (OnePoint.hasBasis_nhds_infty.tendsto_right_iff).2 fun K hK => ?_
    let L : Set (Fin n → ℝ) := (fun p : Matrix.orthogonalGroup (Fin n) ℝ × (Fin n → ℝ) =>
      ((p.1 : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ p.2)) '' (univ ×ˢ K)
    have hL : IsCompact L := (isCompact_univ.prod hK.2).image
      ((continuous_subtype_val.comp continuous_fst).matrix_transpose.matrix_mulVec continuous_snd)
    have hW : ((↑) '' Lᶜ ∪ {∞} : Set (sphere n)) ∈ 𝓝 (∞ : sphere n) :=
      OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨hL.isClosed, hL⟩
    filter_upwards [prod_mem_nhds univ_mem hW] with p hp
    obtain ⟨B, y⟩ := p
    rcases hp.2 with ⟨v, hv, rfl⟩ | hy
    · refine Or.inl ⟨(B : Matrix (Fin n) (Fin n) ℝ) *ᵥ v, fun hK' => hv ⟨(B, _), ⟨trivial, hK'⟩,
        ?_⟩, rfl⟩
      change (B : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ ((B : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 B.2,
        Matrix.one_mulVec]
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact Or.inr rfl
  | coe v =>
    have he : IsOpenEmbedding (Prod.map id (↑) : Matrix.orthogonalGroup (Fin n) ℝ × (Fin n → ℝ) →
        Matrix.orthogonalGroup (Fin n) ℝ × sphere n) :=
      IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    refine (he.continuousAt_iff (x := (A, v))).1 ?_
    exact (OnePoint.continuous_coe.comp
      ((continuous_subtype_val.comp continuous_fst).matrix_mulVec continuous_snd)).continuousAt

/-- **Model.** The sphere `I`-space `S = S_I`, `V ↦ S^V`, on the skeleton `{ℝⁿ}` of `I`: level
`n` is `Sⁿ = S^{ℝⁿ}`, based at `∞`, with `O(n) = I(ℝⁿ, ℝⁿ)` acting by `A · v = Av` (the one-point
extension of the isometry `A`). Its underlying `N`-space (restricting along `{1} ⊆ O(n)`) is the
sphere `N`-space `S_N`, `n ↦ Sⁿ` (`sphereNatModel`), and along `Σₙ ⊆ O(n)` it is `S_Σ`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.1, pp. 11–12,
which introduces the sphere diagram spaces; Example 4.4, p. 12, on the sphere `I`-space.
Clauses carrying the content: `X` (the spheres `Sⁿ`), `base` (`∞`) and `act` (the orthogonal
action, not trivial: `-1 ∈ O(1)` moves every non-zero finite point of `S¹`); `act_one`,
`act_mul`, `act_base`, `continuous_act` are proofs, each about the non-trivial `act`.
First theorem: `sphereOrthModel_symmetric`. Separation: `sphereOrthModel_separation`. -/
def sphereOrthModel : MatrixGroupSpace.{0} fun n => Matrix.orthogonalGroup (Fin n) ℝ where
  X n := sphere n
  base _ := ∞
  act := orthSphereAct
  act_one n x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe v => exact congrArg OnePoint.some (Matrix.one_mulVec v)
  act_mul n A B x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe v => exact congrArg OnePoint.some (Matrix.mulVec_mulVec v _ _).symm
  act_base _ _ := rfl
  continuous_act := continuous_orthSphereAct

/-- The block transposition `τ₁,₁ = [[0, 1], [1, 0]] ∈ O(2)`, swapping the two summands of
`ℝ¹ ⊕ ℝ¹ = ℝ²`. -/
def swapO : Matrix.orthogonalGroup (Fin 2) ℝ := ⟨!![0, 1; 1, 0], by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- MMSS Example 4.1 / Example 4.4 at `S_I`: the canonical map `μ : S¹ ∧ S¹ → S²` is symmetric up
to the `O(2)`-action, `μ(y, x) = τ₁,₁ · μ(x, y)` (`S_I` is strong *symmetric* monoidal), while
the action of `τ₁,₁` on `S²` is not the identity (on the underlying `N`-space `S_N`, which forgets
the action, `μ` is not symmetric: see `sphereNatModel_strong_not_symmetric`). -/
theorem sphereOrthModel_symmetric :
    (∀ x y : sphere 1, sphereSmash 1 1 (y, x) =
      sphereOrthModel.act 2 swapO (sphereSmash 1 1 (x, y))) ∧
    ∃ z : sphereOrthModel.X 2, sphereOrthModel.act 2 swapO z ≠ z := by
  have htw : ∀ x y : sphere 1, sphereSmash 1 1 (y, x) =
      sphereOrthModel.act 2 swapO (sphereSmash 1 1 (x, y)) := by
    intro x y
    induction x using OnePoint.rec with
    | infty =>
      rw [((sphereSmash_canonical 1 1).2.1 _ _).2 (Or.inr rfl),
        ((sphereSmash_canonical 1 1).2.1 _ _).2 (Or.inl rfl)]
      rfl
    | coe v => induction y using OnePoint.rec with
      | infty =>
        rw [((sphereSmash_canonical 1 1).2.1 _ _).2 (Or.inl rfl),
          ((sphereSmash_canonical 1 1).2.1 _ _).2 (Or.inr rfl)]
        rfl
      | coe w =>
        rw [(sphereSmash_canonical 1 1).1, (sphereSmash_canonical 1 1).1]
        refine congrArg OnePoint.some (funext fun k => ?_)
        fin_cases k <;>
          simp [swapO, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.appendHomeomorph] <;>
          rfl
  refine ⟨htw, ?_⟩
  obtain ⟨p, q, hpq⟩ := sphereNatModel_monoidal_not_symmetric.2
  exact ⟨sphereSmash 1 1 (p, q), fun h => hpq ((htw p q).trans h).symm⟩

/-- The nearest degenerate `O`-space: the same spheres `Sⁿ` with the trivial `O(n)`-actions
(the action `S_N` has, forced by `N(n) = {1}`). -/
def sphereTrivialOrth : MatrixGroupSpace.{0} fun n => Matrix.orthogonalGroup (Fin n) ℝ where
  X n := sphere n
  base _ := ∞
  act _ _ x := x
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd

/-- Separation: `S_I` is not the spheres with trivial actions (`sphereTrivialOrth`): `-1 ∈ O(1)`
fixes `(1) ∈ S¹` there and moves it to `(-1)` in `S_I`; nor is it the point or the constant
`S⁰` (its level `1` is infinite). -/
theorem sphereOrthModel_separation :
    sphereTrivialOrth.act 1 negOne ((fun _ => 1 : Fin 1 → ℝ) : sphere 1) =
        ((fun _ => 1 : Fin 1 → ℝ) : sphere 1) ∧
      sphereOrthModel.act 1 negOne ((fun _ => 1 : Fin 1 → ℝ) : sphere 1) ≠
        ((fun _ => 1 : Fin 1 → ℝ) : sphere 1) ∧
      Infinite (sphereOrthModel.X 1) := by
  refine ⟨rfl, fun h => ?_, sphereNatModel_nontrivial.1⟩
  have h1 := congrFun (coe_injective h) 0
  simp [negOne, Matrix.neg_mulVec] at h1
  norm_num at h1

/-- Schwede, Example 1.8, p. 12, at `S` (`sphereModel`): the ring structure of the sphere
spectrum is given by its multiplication maps, and the action maps of a right `S`-module are the
iterated structure maps `σᵐ`. Stated through the fields of `sphereModel`: the multiplication
`μₙ,ₘ = sphereSmash n m` is the iterated structure map `σᵐ` of `S` on finite points; it is
`Σₙ × Σₘ`-equivariant for the actions `sphereModel.act`; and it is commutative,
`χₙ,ₘ · μₙ,ₘ(x, y) = μₘ,ₙ(y, x)`, the shuffle `χₙ,ₘ` acting through `sphereModel.act` (the
target read in `Sⁿ⁺ᵐ` along `n + m = m + n`). -/
theorem sphereModel_commutative_ring :
    (∀ (n m : ℕ) (v : Fin n → ℝ) (b : Fin m → Fin 1 → ℝ),
      SmashPowModule.iter sphereModel.σ n m (v : sphere n) (fun i => (b i : sphere 1)) =
        sphereSmash n m ((v : sphere n), ((fun i => b i 0 : Fin m → ℝ) : sphere m))) ∧
    (∀ (n m : ℕ) (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) (x : sphere n)
        (y : sphere m),
      sphereSmash n m ((sphereModel.act n γ x : sphere n), (sphereModel.act m τ y : sphere m)) =
        sphereModel.act (n + m) (Equiv.Perm.blockSum n m (γ, τ)) (sphereSmash n m (x, y))) ∧
    ∀ (n m : ℕ) (x : sphere n) (y : sphere m),
      sphereModel.act (n + m) (Equiv.Perm.blockShuffle n m) (sphereSmash n m (x, y)) =
        OnePoint.map (fun u : Fin (m + n) → ℝ => fun k => u (Fin.cast (Nat.add_comm n m) k))
          (sphereSmash m n (y, x)) := by
  refine ⟨fun n m v b => iter_sphereModelσ n v m b, fun n m γ τ x y => ?_, fun n m x y => ?_⟩
  · induction x using OnePoint.rec with
    | infty => rfl
    | coe v => induction y using OnePoint.rec with
      | infty => rfl
      | coe w => exact congrArg OnePoint.some (append_perm γ τ v w)
  · induction x using OnePoint.rec with
    | infty => induction y using OnePoint.rec with
      | infty => rfl
      | coe w => rfl
    | coe v => induction y using OnePoint.rec with
      | infty => rfl
      | coe w =>
        refine congrArg OnePoint.some (funext fun k => ?_)
        obtain ⟨k, rfl⟩ := (Equiv.Perm.blockShuffle n m).surjective k
        show Fin.append v w ((Equiv.Perm.blockShuffle n m).symm (Equiv.Perm.blockShuffle n m k)) =
          Fin.append w v (Fin.cast (Nat.add_comm n m) (Equiv.Perm.blockShuffle n m k))
        rw [Equiv.symm_apply_apply]
        induction k using Fin.addCases with
        | left i =>
          simp [Equiv.Perm.blockShuffle, finAddFlip_apply_castAdd]
        | right j =>
          simp [Equiv.Perm.blockShuffle, finAddFlip_apply_natAdd]

/-- The nearest degenerate `S_{S¹}`-module to `S`: the same spheres `Sⁿ` and the same coordinate
`Σₙ`-actions, with the null structure maps `σₙ = ∗` (a helper for the separation). -/
def sphereNullModel : SmashPowModule (∞ : sphere 1) where
  X n := sphere n
  base _ := ∞
  act := sphereAct
  act_base _ _ := rfl
  σ _ _ _ := ∞
  continuous_σ _ := continuous_const
  σ_base _ _ := rfl
  σ_basepoint _ _ := rfl
  equivariant n m γ τ x a := by
    cases m with
    | zero =>
      have hb : (Equiv.Perm.blockSum n 0 (γ, τ) : Equiv.Perm (Fin n)) = γ :=
        Equiv.ext fun k => Fin.ext (congrArg Fin.val (blockSum_castAdd γ τ k)).symm
      show sphereAct n γ x = sphereAct n (Equiv.Perm.blockSum n 0 (γ, τ)) x
      rw [hb]
    | succ m => rfl

/-- Separation: `S` is not the nearest degenerate module `sphereNullModel` (the same spheres and
`Σₙ`-actions, null structure maps): there `σ₀(s₀, t) = ∗` for every `t`, so its `σ₀` is not the
canonical homeomorphism `S⁰ ∧ S¹ ≅ S¹` (it is not onto), while in `S`, `σ₀(s₀, t) = t`. Nor can
the actions of `S` be made trivial: with the identity `Σ₂`-action the canonical structure maps
violate `equivariant`, since `σ²(s₀, a ∘ τ⁻¹) ≠ σ²(s₀, a)` for the transposition `τ`. -/
theorem sphereModel_separation :
    (∀ t, sphereNullModel.σ 0 s0 t = sphereNullModel.base 1) ∧
      ¬ Function.Surjective (fun p : sphere 0 × sphere 1 => sphereNullModel.σ 0 p.1 p.2) ∧
      (∀ t, sphereModel.σ 0 s0 t = t) ∧
      ∃ a : Fin 2 → sphere 1,
        SmashPowModule.iter sphereModel.σ 0 2 s0 (a ∘ (Equiv.swap 0 1).symm) ≠
          SmashPowModule.iter sphereModel.σ 0 2 s0 a := by
  refine ⟨fun _ => rfl, fun h => ?_, sphereModel_σ_s0, ?_⟩
  · obtain ⟨p, hp⟩ := h ((0 : Fin 1 → ℝ) : sphere 1)
    exact coe_ne_infty _ hp.symm
  · let b : Fin 2 → Fin 1 → ℝ := ![fun _ => 1, fun _ => 0]
    refine ⟨fun i => (b i : sphere 1), fun h => ?_⟩
    have e1 := iter_sphereModelσ 0 0 2 (b ∘ (Equiv.swap 0 1).symm)
    have e2 := iter_sphereModelσ 0 0 2 b
    have h' := e1.symm.trans (h.trans e2)
    have h2 := congrFun (coe_injective h') (Fin.natAdd 0 0)
    rw [Fin.append_right, Fin.append_right] at h2
    simp [b] at h2

/-- `p + (n - p) = n` for `p ∈ Fin (n + 1)`. -/
theorem fin_add_sub_cancel {n : ℕ} (p : Fin (n + 1)) : (p : ℕ) + (n - p) = n :=
  Nat.add_sub_cancel' (Nat.le_of_lt_succ p.2)

/-- The canonical map `Sᵖ × Sⁿ⁻ᵖ → Sⁿ`: `sphereSmash p (n - p)` read in `Sⁿ` along
`p + (n - p) = n`. -/
def natSphereMulAux (n : ℕ) (p : Fin (n + 1)) (x : sphere p) (y : sphere (n - p)) : sphere n :=
  OnePoint.map
    (fun u : Fin (p + (n - p)) → ℝ => fun k => u (Fin.cast (fin_add_sub_cancel p).symm k))
    (sphereSmash p (n - p) (x, y))

/-- The multiplication `μ : (S_N ∧ S_N)(n) = ⋁_{p ≤ n} Sᵖ ∧ Sⁿ⁻ᵖ → Sⁿ` of the sphere `N`-space on
the smash product of `N`-spaces (`MatrixGroupSpace.smash`), `[p, γ, x, y] ↦ x ∧ y`; well defined
because the canonical map sends the wedge (`x` or `y` at the basepoint `∞` of `sphereNatModel`)
to `∞`, and the actions of `N(n) = {1}` are trivial. -/
def sphereNatMul (n : ℕ) : sphereNatModel.smash sphereNatModel n → sphere n :=
  Quot.lift (Sum.elim (fun s => natSphereMulAux n s.1 s.2.2.1 s.2.2.2) fun _ => ∞) (by
    have hdeg : ∀ x : (Σ p : Fin (n + 1), natGroup n × sphereNatModel.X p ×
        sphereNatModel.X (n - p)) ⊕ PUnit.{1},
        Sum.elim (fun s => s.2.2.1 = sphereNatModel.base s.1 ∨
          s.2.2.2 = sphereNatModel.base (n - s.1)) (fun _ => True) x →
        Sum.elim (fun s => natSphereMulAux n s.1 s.2.2.1 s.2.2.2) (fun _ => (∞ : sphere n)) x =
          ∞ := by
      rintro (⟨p, γ, x, y⟩ | ⟨⟩) h
      · rcases h with h | h
        · change x = ∞ at h
          subst h
          rfl
        · change y = ∞ at h
          subst h
          induction x using OnePoint.rec <;> rfl
      · rfl
    rintro x y (⟨hx, hy⟩ | ⟨p, γ, A, B, C, x', y', -, rfl, rfl⟩)
    · exact (hdeg x hx).trans (hdeg y hy).symm
    · rfl)

/-- MMSS Example 4.1, p. 11, at `S_N` (`sphereNatModel`), stated through the smash product of
`N`-spaces `(X ∧ Y)ₙ = ⋁_{p=0}^{n} Xₚ ∧ Yₙ₋ₚ` (`MatrixGroupSpace.smash`): the multiplication
`μ : S_N ∧ S_N → S_N` (`sphereNatMul`) is, on the summand `p`, the canonical map
`Sᵖ ∧ Sⁿ⁻ᵖ → Sⁿ` — `v ∧ w ↦ (v, w)` on finite points, sending exactly the wedge to the basepoint,
onto — so `S_N` is strong monoidal, but it is not symmetric: on the summand `p = 1` of level `2`,
`μ[x ∧ y] ≠ μ[y ∧ x]` (`N(2) = {1}` has no permutation to correct the twist). -/
theorem sphereNatModel_strong_not_symmetric :
    (∀ (n : ℕ) (p : Fin (n + 1)) (γ : natGroup n) (v : Fin p → ℝ) (w : Fin (n - p) → ℝ),
      sphereNatMul n (Quot.mk _ (.inl ⟨p, γ, (v : sphere p), (w : sphere (n - p))⟩)) =
        ((fun k => Fin.append v w (Fin.cast (fin_add_sub_cancel p).symm k) : Fin n → ℝ) :
          sphere n)) ∧
    (∀ (n : ℕ) (p : Fin (n + 1)) (γ : natGroup n) (x : sphereNatModel.X p)
        (y : sphereNatModel.X (n - p)),
      sphereNatMul n (Quot.mk _ (.inl ⟨p, γ, x, y⟩)) = ∞ ↔
        x = sphereNatModel.base p ∨ y = sphereNatModel.base (n - p)) ∧
    (∀ (n : ℕ) (p : Fin (n + 1)) (γ : natGroup n), Function.Surjective
      fun q : sphere p × sphere (n - p) => sphereNatMul n (Quot.mk _ (.inl ⟨p, γ, q.1, q.2⟩))) ∧
    ∃ x y : sphereNatModel.X 1,
      sphereNatMul 2 (Quot.mk _ (.inl ⟨1, 1, x, y⟩)) ≠
        sphereNatMul 2 (Quot.mk _ (.inl ⟨1, 1, y, x⟩)) := by
  have hval : ∀ (n : ℕ) (p : Fin (n + 1)) (γ : natGroup n) (v : Fin p → ℝ)
      (w : Fin (n - p) → ℝ),
      sphereNatMul n (Quot.mk _ (.inl ⟨p, γ, (v : sphere p), (w : sphere (n - p))⟩)) =
        ((fun k => Fin.append v w (Fin.cast (fin_add_sub_cancel p).symm k) : Fin n → ℝ) :
          sphere n) := fun _ _ _ _ _ => rfl
  refine ⟨hval, fun n p γ x y => ?_, fun n p γ z => ?_, ?_⟩
  · induction x using OnePoint.rec with
    | infty => exact iff_of_true rfl (Or.inl rfl)
    | coe v => induction y using OnePoint.rec with
      | infty => exact iff_of_true rfl (Or.inr rfl)
      | coe w => exact iff_of_false (coe_ne_infty _) (not_or.2 ⟨coe_ne_infty _, coe_ne_infty _⟩)
  · induction z using OnePoint.rec with
    | infty => exact ⟨(∞, ∞), rfl⟩
    | coe u =>
      obtain ⟨⟨v, w⟩, hvw⟩ := (Fin.appendHomeomorph (X := ℝ) p (n - p)).surjective
        (fun k => u (Fin.cast (fin_add_sub_cancel p) k))
      refine ⟨((v : sphere p), (w : sphere (n - p))), ?_⟩
      show OnePoint.some (fun k => Fin.append v w (Fin.cast (fin_add_sub_cancel p).symm k)) =
        OnePoint.some u
      refine congrArg OnePoint.some (funext fun k => ?_)
      exact (congrFun hvw (Fin.cast (fin_add_sub_cancel p).symm k)).trans
        (congrArg u (Fin.ext rfl))
  · refine ⟨((fun _ => 1 : Fin 1 → ℝ) : sphere 1), ((fun _ => 0 : Fin 1 → ℝ) : sphere 1),
      fun h => ?_⟩
    have e1 := hval 2 1 1 (fun _ => 1) (fun _ => 0)
    have e2 := hval 2 1 1 (fun _ => 0) (fun _ => 1)
    have h' := e1.symm.trans (h.trans e2)
    have h2 := congrFun (coe_injective h') 0
    have h3 : (1 : ℝ) = 0 := h2
    exact one_ne_zero h3

/-- The multiplication `S⁰ ∧ S⁰ → S⁰` of the constant `N`-space `S⁰` (`constSphere natGroup`) on
`(S⁰ ∧ S⁰)(n)`, `[p, γ, x, y] ↦ x ∧ y` (a helper for the separation). -/
def constNatMul (n : ℕ) : (constSphere natGroup).smash (constSphere natGroup) n → sphere 0 :=
  Quot.lift (Sum.elim (fun s => sphereSmash 0 0 (s.2.2.1, s.2.2.2)) fun _ => ∞) (by
    have hdeg : ∀ x : (Σ p : Fin (n + 1), natGroup n × sphere 0 × sphere 0) ⊕ PUnit.{1},
        Sum.elim (fun s => s.2.2.1 = (∞ : sphere 0) ∨ s.2.2.2 = ∞) (fun _ => True) x →
        Sum.elim (fun s => sphereSmash 0 0 (s.2.2.1, s.2.2.2)) (fun _ => (∞ : sphere 0)) x =
          ∞ := by
      rintro (⟨p, γ, x, y⟩ | ⟨⟩) h
      · rcases h with h | h
        · change x = ∞ at h
          subst h
          rfl
        · change y = ∞ at h
          subst h
          induction x using OnePoint.rec <;> rfl
      · rfl
    rintro x y (⟨hx, hy⟩ | ⟨p, γ, A, B, C, x', y', -, rfl, rfl⟩)
    · exact (hdeg x hx).trans (hdeg y hy).symm
    · rfl)

/-- Separation: `S_N` is not the nearest degenerate `N`-space, the constant `S⁰`
(`constSphere natGroup`, the spheres collapsed to `S⁰` in every level). The multiplication
`S⁰ ∧ S⁰ → S⁰` of the constant `S⁰` is symmetric on the summand `p = 1` of level `2`, while that
of `S_N` is not (`sphereNatModel_strong_not_symmetric`); and level `1` of `S_N` is infinite. -/
theorem sphereNatModel_separation :
    (∀ x y : sphere 0, constNatMul 2 (Quot.mk _ (.inl ⟨1, 1, x, y⟩)) =
        constNatMul 2 (Quot.mk _ (.inl ⟨1, 1, y, x⟩))) ∧
      (∃ x y : sphereNatModel.X 1, sphereNatMul 2 (Quot.mk _ (.inl ⟨1, 1, x, y⟩)) ≠
        sphereNatMul 2 (Quot.mk _ (.inl ⟨1, 1, y, x⟩))) ∧
      Infinite (sphereNatModel.X 1) := by
  refine ⟨fun x y => ?_, sphereNatModel_strong_not_symmetric.2.2.2,
    sphereNatModel_nontrivial.1⟩
  induction x using OnePoint.rec with
  | infty => induction y using OnePoint.rec <;> rfl
  | coe a => induction y using OnePoint.rec with
    | infty => rfl
    | coe b => exact congrArg OnePoint.some (funext fun k => Fin.elim0 k)

end SourceModels

end DiagramSpectrum.Sanity

