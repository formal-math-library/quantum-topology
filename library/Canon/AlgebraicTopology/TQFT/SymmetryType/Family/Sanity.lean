import Canon.AlgebraicTopology.TQFT.SymmetryType.Family

universe u

open ContinuousMap Matrix

noncomputable section

namespace SymmetryType.FamilySanity

open Algebra.GrothendieckAddGroup

/-- The trivial bundle of rank `n` has reduced class `0`. -/
theorem reduced_nsmul_one {M : Type*} [AddCommMonoid M] (one : M) (rank : M →+ ℕ)
    (h : rank one = 1) (n : ℕ) : reduced one rank (n • one) = 0 := by
  simp only [reduced, map_nsmul, h, smul_eq_mul, mul_one, sub_self]

/-- `V ⊕ W` has reduced class `V̄ + W̄`. -/
theorem reduced_add {M : Type*} [AddCommMonoid M] (one : M) (rank : M →+ ℕ) (V W : M) :
    reduced one rank (V + W) = reduced one rank V + reduced one rank W := by
  simp only [reduced, map_add, add_smul]; abel

/-- Over `S¹`, counting trivial lines and Möbius bands in `ℕ × ℕ`, the Möbius band has `V̄ ≠ 0`. -/
theorem reduced_mobius_ne_zero :
    reduced ((1, 0) : ℕ × ℕ) (AddMonoidHom.fst ℕ ℕ + AddMonoidHom.snd ℕ ℕ) (0, 1) ≠ 0 := by
  intro h
  rw [reduced, sub_eq_zero] at h
  simp only [AddMonoidHom.add_apply, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd, zero_add,
    one_smul] at h
  exact absurd (of_injective h) (by decide)

/-- `Hₘ` is the pullback: a pair `(h, A)` over `Oₙ` lifts uniquely to `Hₘ`. -/
theorem restrictedGroup_isPullback {H : Type*} [Group H] (j m : ℕ)
    (ρ : H →* orthogonalGroup (Fin (j + m)) ℝ) (h : H) (A : orthogonalGroup (Fin m) ℝ)
    (hA : ρ h = orthogonalGroup.blockEmbedding j m A) :
    ∃! x : restrictedGroup j m ρ, x.1.1 = h ∧ restrictedHom j m ρ x = A :=
  ⟨⟨(h, A), hA⟩, ⟨rfl, rfl⟩, fun _y hy => Subtype.ext (Prod.ext hy.1 hy.2)⟩

/-- For `H₂ = O₂`, an element of `H₁` over `-1 ∈ O₁` is `diag(1, -1)`. -/
theorem restrictedGroup_entries
    (x : restrictedGroup 1 1 (MonoidHom.id (orthogonalGroup (Fin (1 + 1)) ℝ)))
    (hx : (x.1.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = -1) :
    (x.1.1 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ) 0 0 = 1 ∧
      (x.1.1 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ) 1 1 = -1 := by
  have h : x.1.1 = orthogonalGroup.blockEmbedding 1 1 x.1.2 := x.2
  have h0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 := by decide
  have h1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 := by decide
  rw [h]
  refine ⟨?_, ?_⟩
  · change fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (x.1.2 : Matrix (Fin 1) (Fin 1) ℝ)
      (finSumFinEquiv.symm (0 : Fin (1 + 1))) (finSumFinEquiv.symm (0 : Fin (1 + 1))) = 1
    rw [h0, fromBlocks_apply₁₁, one_apply_eq]
  · change fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (x.1.2 : Matrix (Fin 1) (Fin 1) ℝ)
      (finSumFinEquiv.symm (1 : Fin (1 + 1))) (finSumFinEquiv.symm (1 : Fin (1 + 1))) = -1
    rw [h1, fromBlocks_apply₂₂, hx]

/-- Membership in `Hₘ` as an equation of matrices: `ρₙ h = diag(I_j, A)`. -/
theorem mem_restrictedGroup_iff {H : Type*} [Group H] (j m : ℕ)
    (ρ : H →* orthogonalGroup (Fin (j + m)) ℝ) (h : H) (A : orthogonalGroup (Fin m) ℝ) :
    (h, A) ∈ restrictedGroup j m ρ ↔
      ((ρ h : orthogonalGroup (Fin (j + m)) ℝ) : Matrix (Fin (j + m)) (Fin (j + m)) ℝ) =
        reindex finSumFinEquiv finSumFinEquiv
          (fromBlocks (1 : Matrix (Fin j) (Fin j) ℝ) 0 0 (A : Matrix (Fin m) (Fin m) ℝ)) := by
  show ρ h = orthogonalGroup.blockEmbedding j m A ↔ _
  rw [Subtype.ext_iff]
  exact Iff.rfl

/-- Degenerate case: for trivial `ρₙ`, `(1, A) ∈ Hₘ` only for `A = 1`. -/
theorem one_mem_restrictedGroup_trivial_iff {H : Type*} [Group H] (j m : ℕ)
    (A : orthogonalGroup (Fin m) ℝ) :
    ((1 : H), A) ∈ restrictedGroup j m 1 ↔ A = 1 := by
  rw [mem_restrictedGroup_iff]
  simp only [MonoidHom.one_apply, OneMemClass.coe_one]
  constructor
  · intro h
    have h' : reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (1 : Matrix (Fin j) (Fin j) ℝ) 0 0 (1 : Matrix (Fin m) (Fin m) ℝ)) =
        reindex finSumFinEquiv finSumFinEquiv
          (fromBlocks (1 : Matrix (Fin j) (Fin j) ℝ) 0 0 (A : Matrix (Fin m) (Fin m) ℝ)) := by
      rw [fromBlocks_one, reindex_apply, submatrix_one_equiv]; exact h
    have := (reindex finSumFinEquiv finSumFinEquiv).injective h'
    rw [fromBlocks_inj] at this
    exact Subtype.ext this.2.2.2.symm
  · rintro rfl
    rw [OneMemClass.coe_one, fromBlocks_one, reindex_apply, submatrix_one_equiv]

/-- If `ρₙ` is surjective, so is `ρₘ : Hₘ → Oₘ`. -/
theorem restrictedHom_surjective {H : Type*} [Group H] (j m : ℕ)
    (ρ : H →* orthogonalGroup (Fin (j + m)) ℝ) (hρ : Function.Surjective ρ) :
    Function.Surjective (restrictedHom j m ρ) := by
  intro A
  obtain ⟨h, hh⟩ := hρ (orthogonalGroup.blockEmbedding j m A)
  exact ⟨⟨(h, A), hh⟩, rfl⟩

/-- A topological group is a pointed module over itself by left multiplication. -/
theorem exists_regularModule (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    ∃ M : PointedBSpinModule.{u, u} G, ∃ e : M.carrier ≃ G,
      e M.zero = 1 ∧ ∀ V W, e (M.act (V, e.symm W)) = V * W :=
  ⟨{ carrier := G, zero := HSpace.e, act := HSpace.hmul, act_e_zero := HSpace.hmul_e_e,
      e_act := ⟨HSpace.eHmul⟩,
      act_assoc := ⟨(Homotopy.refl _).cast rfl
        (ContinuousMap.ext fun x => mul_assoc x.1.1 x.1.2 x.2)⟩ },
    Equiv.refl G, rfl, fun _ _ => rfl⟩

/-- The regular module of a topological group. -/
abbrev regularModule (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    PointedBSpinModule.{u, u} G where
  carrier := G
  zero := HSpace.e
  act := HSpace.hmul
  act_e_zero := HSpace.hmul_e_e
  e_act := ⟨HSpace.eHmul⟩
  act_assoc := ⟨(Homotopy.refl _).cast rfl (ContinuousMap.ext fun x => mul_assoc x.1.1 x.1.2 x.2)⟩

/-- The regular (additive) `ℤ`-module: the H-space `ℤ` (standing in for `BSpin`) acting on itself
by addition, as for `BSpin` acting on itself by Whitney sum (App. E.1, p. 134). -/
abbrev intModule : PointedBSpinModule.{0, 0} ℤ where
  carrier := ℤ
  zero := HSpace.e
  act := HSpace.hmul
  act_e_zero := HSpace.hmul_e_e
  e_act := ⟨HSpace.eHmul⟩
  act_assoc := ⟨(Homotopy.refl _).cast rfl (ContinuousMap.ext fun x => add_assoc x.1.1 x.1.2 x.2)⟩

/-- The module laws exclude something: no module over `ℤ` on a copy of discrete `ℤ` acts by
`(V, W) ↦ V² + W`. That action is pointed and strictly unital, but `act_assoc` fails at
`(1, 1, 0)`: `(1 + 1)² + 0 = 4` while `1 + (1 + 0) = 2`. -/
theorem not_module_sq_act :
    ¬ ∃ M : PointedBSpinModule.{0, 0} ℤ, ∃ e : M.carrier ≃ₜ ℤ,
      ∀ V W, e (M.act (V, e.symm W)) = V * V + W := by
  rintro ⟨M, e, he⟩
  obtain ⟨F⟩ := M.act_assoc
  have h : e (F (0, (((1 : ℤ), (1 : ℤ)), e.symm 0))) =
      e (F (1, (((1 : ℤ), (1 : ℤ)), e.symm 0))) :=
    PreconnectedSpace.constant inferInstance
      ((e.continuous.comp F.continuous).comp (continuous_id.prodMk continuous_const) :
        Continuous fun t : unitInterval => e (F (t, (((1 : ℤ), (1 : ℤ)), e.symm 0))))
  rw [F.apply_zero, F.apply_one] at h
  change e (M.act ((1 : ℤ) + 1, e.symm 0)) = e (M.act (1, M.act (1, e.symm 0))) at h
  have h1 : M.act (1, e.symm 0) = e.symm 1 := e.injective (by rw [he, e.apply_symm_apply]; rfl)
  rw [h1, he, he] at h
  omega

/-- The identity `ℤ → ℤ` is a module map, `BO = ℤ` a module over `BSpin = ℤ` by `i = id`. -/
theorem exists_BOMap_id :
    ∃ f : intModule.BOMap ℤ (ContinuousMap.id ℤ), ∀ x : ℤ, f.toContinuousMap x = x :=
  ⟨⟨ContinuousMap.id ℤ, rfl, ⟨(Homotopy.refl _).cast rfl (ContinuousMap.ext fun _ => rfl)⟩⟩,
    fun _ => rfl⟩

/-- `x ↦ x + 1` is not a module map `ℤ → ℤ`: it does not send `0` to `0`. -/
theorem not_BOMap_succ :
    ¬ ∃ f : intModule.BOMap ℤ (ContinuousMap.id ℤ), ∀ x : ℤ, f.toContinuousMap x = x + 1 := by
  rintro ⟨f, hf⟩
  have h := f.map_zero
  rw [hf] at h
  change (0 : ℤ) + 1 = 0 at h
  omega

/-- `i = Int.cast : ℤ → ℝ`, an H-map from discrete `ℤ` (standing in for `BSpin`) to `ℝ`. -/
def castInt : C(ℤ, ℝ) := ⟨Int.cast, continuous_of_discreteTopology⟩

/-- The module map `p = Int.cast : ℤ → ℝ` over `i = Int.cast`, `BO = ℝ` a module by
`(V, X) ↦ i V + X`: three different spaces, `p` neither zero nor the identity, `p 0 = 0` and
`p (V + W) = i V + p W` (App. E.1, p. 134). -/
def castMap : intModule.BOMap ℝ castInt :=
  ⟨castInt, Int.cast_zero,
    ⟨(Homotopy.refl _).cast rfl (ContinuousMap.ext fun x => Int.cast_add x.1 x.2)⟩⟩

/-- `Int.cast : ℤ → ℝ` is a module map over `i = Int.cast`. -/
theorem exists_BOMap_cast :
    ∃ f : intModule.BOMap ℝ castInt, ∀ x : ℤ, f.toContinuousMap x = (x : ℝ) :=
  ⟨castMap, fun _ => rfl⟩

/-- `x ↦ 2x` is pointed but not a module map `ℤ → ℤ` over `i = id`: `2 (V + W) ≠ V + 2 W`. -/
theorem not_BOMap_two :
    ¬ ∃ f : intModule.BOMap ℤ (ContinuousMap.id ℤ), ∀ x : ℤ, f.toContinuousMap x = 2 * x := by
  rintro ⟨f, hf⟩
  obtain ⟨F⟩ := f.map_act
  have h : F (0, ((1 : ℤ), (1 : ℤ))) = F (1, ((1 : ℤ), (1 : ℤ))) :=
    PreconnectedSpace.constant inferInstance
      (F.continuous.comp (continuous_id.prodMk continuous_const) :
        Continuous fun t : unitInterval => F (t, ((1 : ℤ), (1 : ℤ))))
  rw [F.apply_zero, F.apply_one] at h
  change f.toContinuousMap (1 + 1) = 1 + f.toContinuousMap 1 at h
  rw [hf, hf] at h
  omega

/-- The module map `ℤ → ℝ` constant at `0`, `i = 0`. -/
def zeroMapReal : intModule.BOMap ℝ (const ℤ 0) :=
  ⟨const _ 0, rfl, ⟨(Homotopy.refl _).cast rfl (ContinuousMap.ext fun _ => (add_zero 0).symm)⟩⟩

/-- The module map `ℤ → ℤ` constant at `0`, `i = 0`. -/
def zeroMapInt : intModule.BOMap ℤ (const ℤ 0) :=
  ⟨const _ 0, rfl, ⟨(Homotopy.refl _).cast rfl (ContinuousMap.ext fun _ => (add_zero 0).symm)⟩⟩

/-- Over `BO = ℝ`, `BHₙ` for `p = 0`, `ιₙ = 1` is non-empty (the strict fibre product is empty). -/
theorem rankPiece_nonempty : Nonempty (zeroMapReal.rankPiece (const PUnit.{1} (1 : ℝ))) :=
  ⟨⟨(⟨fun t => (t : ℝ), continuous_subtype_val⟩, (0 : ℤ), PUnit.unit), rfl, rfl⟩⟩

/-- Over discrete `BO = ℤ`, `BHₙ` for `p = 0`, `ιₙ = 1` is empty. -/
theorem rankPiece_isEmpty_discrete : IsEmpty (zeroMapInt.rankPiece (const PUnit.{1} (1 : ℤ))) := by
  refine ⟨fun x => ?_⟩
  have h := PreconnectedSpace.constant inferInstance x.1.1.continuous (x := 0) (y := 1)
  rw [x.2.1, x.2.2] at h
  change (0 : ℤ) = 1 at h
  exact absurd h (by decide)

/-- `BSpinₙ → BHₙ → BOₙ` is the projection `BSpinₙ → BOₙ`: `spinLift` lies over `BOₙ`. -/
theorem toBOn_comp_spinLift {BSpin BO BOn : Type*} [TopologicalSpace BSpin] [HSpace BSpin]
    [TopologicalSpace BO] [HSpace BO] [TopologicalSpace BOn] {M : PointedBSpinModule BSpin}
    {i : C(BSpin, BO)} (p : M.BOMap BO i) (ιn : C(BOn, BO))
    (k : Homotopy (p.toContinuousMap.comp (M.act.comp ((ContinuousMap.id BSpin).prodMk
      (const BSpin M.zero)))) i) :
    (PointedBSpinModule.BOMap.rankPiece.toBOn p ιn).comp (p.spinLift ιn k) =
      ⟨fun x : HomotopyPullback i ιn => x.1.2.2, by fun_prop⟩ := by
  ext x; rfl

/-- `BSpinₙ → BHₙ → BH` is `V ↦ V ⊕ 0` after the projection `BSpinₙ → BSpin`. -/
theorem toBH_comp_spinLift {BSpin BO BOn : Type*} [TopologicalSpace BSpin] [HSpace BSpin]
    [TopologicalSpace BO] [HSpace BO] [TopologicalSpace BOn] {M : PointedBSpinModule BSpin}
    {i : C(BSpin, BO)} (p : M.BOMap BO i) (ιn : C(BOn, BO))
    (k : Homotopy (p.toContinuousMap.comp (M.act.comp ((ContinuousMap.id BSpin).prodMk
      (const BSpin M.zero)))) i) :
    (PointedBSpinModule.BOMap.rankPiece.toBH p ιn).comp (p.spinLift ιn k) =
      (M.act.comp ((ContinuousMap.id BSpin).prodMk (const BSpin M.zero))).comp
        ⟨fun x : HomotopyPullback i ιn => x.1.2.1, by fun_prop⟩ := by
  ext x; rfl

/-- `k · x = k x` on `ℤ` (helper for the next proposition). -/
theorem nsmulMap_int (k : ℕ) (x : ℤ) : HSpace.nsmulMap k x = k * x := by
  induction k with
  | zero => show (0 : ℤ) = ((0 : ℕ) : ℤ) * x; simp
  | succ k ih =>
    change x + HSpace.nsmulMap k x = _
    rw [ih]; push_cast; ring

/-- `−x` on `ℤ`. -/
def negInt : C(ℤ, ℤ) := ⟨Neg.neg, continuous_neg⟩

/-- `m · x = m x` on `ℤ` for every `m ∈ ℤ`, with `neg = −`. -/
theorem zsmulMap_int (m x : ℤ) : HSpace.zsmulMap negInt m x = m * x := by
  cases m with
  | ofNat k => exact (nsmulMap_int k x).trans (by rw [Int.ofNat_eq_natCast])
  | negSucc k =>
    change -(HSpace.nsmulMap (k + 1) x) = _
    rw [nsmulMap_int, Int.negSucc_eq]; push_cast; ring

end SymmetryType.FamilySanity

namespace SymmetryType.FamilySanity

/-- `−1 ∈ O₁`, the reflection of the line. -/
def negOneO1 : orthogonalGroup (Fin 1) ℝ :=
  ⟨-1, by simp [Matrix.mem_orthogonalGroup_iff]⟩

/-- For `ρ = id : O₂ → O₂`, `H₁` contains `(diag(1, −1), −1)` (so it is not `⊥`) and does not
contain `(1, −1)` (so it is not `⊤`).
Catalogue: qt-con-extending-the-family-hm-to-m-n-by-a-pullback. -/
theorem restrictedGroup_test :
    (orthogonalGroup.blockEmbedding 1 1 negOneO1, negOneO1) ∈
        restrictedGroup 1 1 (MonoidHom.id (orthogonalGroup (Fin (1 + 1)) ℝ)) ∧
      ((1 : orthogonalGroup (Fin (1 + 1)) ℝ), negOneO1) ∉
        restrictedGroup 1 1 (MonoidHom.id (orthogonalGroup (Fin (1 + 1)) ℝ)) := by
  refine ⟨(rfl : orthogonalGroup.blockEmbedding 1 1 negOneO1 =
    orthogonalGroup.blockEmbedding 1 1 negOneO1), fun h => ?_⟩
  have := (restrictedGroup_entries ⟨_, h⟩ (by simp [negOneO1])).2
  norm_num [Matrix.one_apply_eq] at this

/-- `ρ₁ : H₁ → O₁` for `ρ = id` sends `(diag(1, −1), −1)` to `−1 ≠ 1`, not to `1` (the trivial
homomorphism). Catalogue: qt-con-extending-the-family-hm-to-m-n-by-a-pullback. -/
theorem restrictedHom_test :
    restrictedHom 1 1 (MonoidHom.id (orthogonalGroup (Fin (1 + 1)) ℝ))
        ⟨(orthogonalGroup.blockEmbedding 1 1 negOneO1, negOneO1),
          (rfl : orthogonalGroup.blockEmbedding 1 1 negOneO1 =
            orthogonalGroup.blockEmbedding 1 1 negOneO1)⟩ = negOneO1 ∧
      negOneO1 ≠ 1 := by
  refine ⟨rfl, fun h => ?_⟩
  have := congrArg (fun A : orthogonalGroup (Fin 1) ℝ => (A : Matrix (Fin 1) (Fin 1) ℝ) 0 0) h
  norm_num [negOneO1] at this

/-- `x ↦ x + 1` on discrete `ℤ`. -/
def succInt : C(ℤ, ℤ) := ⟨(· + 1), continuous_of_discreteTopology⟩

/-- The constant homotopy `id ∘ succ ≃ succ`. -/
def succHomotopy : Homotopy ((ContinuousMap.id ℤ).comp succInt) succInt :=
  Homotopy.refl succInt

/-- The point `(const 5, 4, 5)` of `ℤ ×ʰ_ℤ ℤ` along `succ` and `id`. -/
def succPullbackPt : HomotopyPullback succInt (ContinuousMap.id ℤ) :=
  ⟨(const _ 5, 4, 5), by show (5 : ℤ) = 4 + 1; norm_num, rfl⟩

/-- `mapOfHomotopy` along `σ = succ` sends `(const 5, 4, 5)` to a point over `(σ 4, 5) = (5, 5)`:
its `Y`-coordinate is `σ` of the input's `4`, not `4` itself nor the basepoint `0`.
Catalogue: qt-con-the-equivalence-1-b-n-3-b-n-1-and-the-resulting-pullback-squ. -/
theorem mapOfHomotopy_test :
    (HomotopyPullback.mapOfHomotopy (ContinuousMap.id ℤ) succInt succHomotopy
      succPullbackPt).1.2 = ((5 : ℤ), (5 : ℤ)) := by
  show ((4 : ℤ) + 1, (5 : ℤ)) = (5, 5)
  norm_num

/-- The point `(t ↦ 5 − 2t, 5, 3)` of `BH₁ = ℤ ×ʰ_ℝ ℝ` for `p = Int.cast`, `ιₙ = id`: a path in
`BO = ℝ` from `p 5 = 5` to `ιₙ 3 = 3`. -/
def castPullbackPt : castMap.rankPiece (ContinuousMap.id ℝ) :=
  ⟨(⟨fun t => 5 - 2 * (t : ℝ), by fun_prop⟩, (5 : ℤ), (3 : ℝ)),
    by show (5 : ℝ) - 2 * ((0 : unitInterval) : ℝ) = ((5 : ℤ) : ℝ); norm_num,
    by show (5 : ℝ) - 2 * ((1 : unitInterval) : ℝ) = 3; norm_num⟩

/-- `BHₙ → BOₙ` sends the point `(t ↦ 5 − 2t, 5, 3)` to `3`, not to a constant `0`.
Catalogue: qt-con-the-rank-n-piece-bhn-of-a-bspin-module. -/
theorem rankPiece_toBOn_test :
    PointedBSpinModule.BOMap.rankPiece.toBOn castMap (ContinuousMap.id ℝ) castPullbackPt =
      (3 : ℝ) :=
  rfl

/-- `BHₙ → BH` sends the point `(t ↦ 5 − 2t, 5, 3)` to `5`, not to the basepoint `0`.
Catalogue: qt-con-the-rank-n-piece-bhn-of-a-bspin-module. -/
theorem rankPiece_toBH_test :
    PointedBSpinModule.BOMap.rankPiece.toBH castMap (ContinuousMap.id ℝ) castPullbackPt =
      (5 : ℤ) :=
  rfl

/-- The homotopy `p (V ⊕ 0) ≃ i V` for `p = i = Int.cast`, constant since `V + 0 = V`. -/
def castZeroHomotopy : Homotopy (castMap.toContinuousMap.comp (intModule.act.comp
    ((ContinuousMap.id ℤ).prodMk (const ℤ intModule.zero)))) castInt :=
  (Homotopy.refl _).cast rfl
    (ContinuousMap.ext fun V => congrArg (Int.cast : ℤ → ℝ) (add_zero V))

/-- The point `(t ↦ 5 − 2t, 5, 3)` of `BSpin₁ = ℤ ×ʰ_ℝ ℝ` along `i = Int.cast`. -/
def castSpinPt : HomotopyPullback castInt (ContinuousMap.id ℝ) := castPullbackPt

/-- `BSpinₙ → BHₙ` sends `(t ↦ 5 − 2t, 5, 3)` to a point over `(5 ⊕ 0, 3) = (5, 3)`, not over the
basepoint `(0, 0)`. Catalogue: qt-con-the-rank-n-piece-bhn-of-a-bspin-module. -/
theorem spinLift_test :
    (PointedBSpinModule.BOMap.spinLift castMap (ContinuousMap.id ℝ) castZeroHomotopy
      castSpinPt).1.2 = ((5 : ℤ), (3 : ℝ)) := by
  show ((5 : ℤ) + 0, (3 : ℝ)) = (5, 3)
  norm_num

end SymmetryType.FamilySanity

namespace SymmetryType.FamilySanity

/-- The regular module of the discrete, non-abelian group `GL₂(ℤ)`: left multiplication on a copy
of `GL₂(ℤ)` is a pointed module, associative in the order `(V V') ⊕ W ≃ V ⊕ (V' ⊕ W)`. -/
theorem exists_regularModule_GL2Z :
    ∃ M : PointedBSpinModule.{0, 0} (Matrix (Fin 2) (Fin 2) ℤ)ˣ,
      ∃ e : M.carrier ≃ₜ (Matrix (Fin 2) (Fin 2) ℤ)ˣ, ∀ V W, e (M.act (V, e.symm W)) = V * W :=
  ⟨regularModule _, Homeomorph.refl _, fun _ _ => rfl⟩

/-- No module map `BH → ℤ` (`BSpin = BO = ℤ`, `i = id`) is `e + 1` for an identification
`e : BH ≃ ℤ` sending the basepoint to `0`: it would not be pointed. -/
theorem not_BOMap_add_one :
    ¬ ∃ M : PointedBSpinModule.{0, 0} ℤ, ∃ e : M.carrier ≃ ℤ, e M.zero = 0 ∧
      ∃ f : M.BOMap ℤ (ContinuousMap.id ℤ), ∀ x, f.toContinuousMap x = e x + 1 := by
  rintro ⟨M, e, he, f, hf⟩
  have h := f.map_zero
  rw [hf, he] at h
  change (0 : ℤ) + 1 = 0 at h
  omega

/-- `(−1) · n = −n` for every `n ∈ ℤ` with `neg = −`: negative multiples use `nsmulMap 1`, not
`nsmulMap 0` (which would give `(−1) · n = 0`). -/
theorem zsmulMap_neg_one_int :
    ∀ n : ℤ, HSpace.zsmulMap (⟨Neg.neg, continuous_neg⟩ : C(ℤ, ℤ)) (-1) n = -n := by
  intro n
  exact (zsmulMap_int (-1) n).trans (neg_one_mul n)

end SymmetryType.FamilySanity
