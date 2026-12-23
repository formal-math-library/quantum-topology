import Canon.AlgebraicTopology.Spectrum.Symmetric.ThomSpectrum
import Mathlib.Tactic.NormNum

open OnePoint Topology
open scoped Matrix

universe u

namespace SymmetricMonoid.Sanity

variable (R : SymmetricMonoid.{u})

/-- `Φ(R)₀ = map_*(S⁰, R₀) ≅ R₀`: a based map out of `S⁰` is determined by its value at the
non-base point `0`. -/
theorem phiLevel_zero_ext (f g : R.phiLevel 0)
    (h : f.1 ((0 : Fin 0 → ℝ) : sphere 0) = g.1 ((0 : Fin 0 → ℝ) : sphere 0)) : f = g := by
  refine Subtype.ext (ContinuousMap.ext fun v => ?_)
  induction v using OnePoint.rec with
  | infty => exact f.2.trans g.2.symm
  | coe w => rwa [Subsingleton.elim w 0]

/-- Conjugation is a left action of `Σₙ` on `Φ(R)ₙ`: `(γδ) · f = γ · (δ · f)`. -/
theorem phiAct_mul (n : ℕ) (γ δ : Equiv.Perm (Fin n)) (f : R.phiLevel n) :
    R.phiAct n (γ * δ) f = R.phiAct n γ (R.phiAct n δ f) := by
  refine Subtype.ext (ContinuousMap.ext fun v => ?_)
  show R.act n (γ * δ) (f.1 (sphereAct n (γ * δ)⁻¹ v)) =
    R.act n γ (R.act n δ (f.1 (sphereAct n δ⁻¹ (sphereAct n γ⁻¹ v))))
  rw [R.act_mul, mul_inv_rev, map_mul]
  rfl

/-- `f · g = μ ∘ (f ∧ g)`: `(f · g)(p ∧ q) = μₙ,ₘ(f p, g q)` at every point of `Sⁿ × Sᵐ`. -/
theorem phiMul_sphereSmash (n m : ℕ) (f : R.phiLevel n) (g : R.phiLevel m) (p : sphere n)
    (q : sphere m) :
    (R.phiMul n m (n + m) rfl f g).1 (sphereSmash n m (p, q)) =
      R.μ n m (n + m) rfl (f.1 p) (g.1 q) := by
  induction p using OnePoint.rec with
  | infty => exact ((congrArg (R.μ n m (n + m) rfl · (g.1 q)) f.2).trans
      (R.μ_base_left _ _ _ _ _)).symm
  | coe a => induction q using OnePoint.rec with
    | infty => exact ((congrArg (R.μ n m (n + m) rfl (f.1 a)) g.2).trans
        (R.μ_base_right _ _ _ _ _)).symm
    | coe b => exact (congrArg (fun ab : (Fin n → ℝ) × (Fin m → ℝ) => R.μ n m (n + m) rfl
        (f.1 (ab.1 : sphere n)) (g.1 (ab.2 : sphere m)))
        ((Fin.appendHomeomorph (X := ℝ) n m).symm_apply_apply (a, b)))

/-- `phiUnit` is a right unit for the product of `Φ(R)`: `f · 1 = f`. -/
theorem phiMul_phiUnit_right (n : ℕ) (f : R.phiLevel n) : R.phiMul n 0 n rfl f R.phiUnit = f := by
  refine Subtype.ext (ContinuousMap.ext fun v => ?_)
  induction v using OnePoint.rec with
  | infty => exact f.2.symm
  | coe w => exact R.μ_unit_right n _

/-- `phiUnit` is a left unit for the product of `Φ(R)`: `1 · f = f` (read in `Φ(R)ₙ`). -/
theorem phiMul_phiUnit_left (n : ℕ) (f : R.phiLevel n) :
    R.phiMul 0 n n (Nat.zero_add n) R.phiUnit f = f :=
  R.phi.μ_unit_left n f

/-- The trivial monoid in symmetric sequences: every `Xₙ` a point. -/
def trivialMonoid : SymmetricMonoid.{0} where
  X _ := PUnit
  base _ := PUnit.unit
  act _ _ x := x
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  continuous_act _ _ := continuous_id
  act_base _ _ := rfl
  μ _ _ _ _ _ _ := PUnit.unit
  continuous_μ _ _ _ _ := continuous_const
  μ_base_left _ _ _ _ _ := rfl
  μ_base_right _ _ _ _ _ := rfl
  μ_equivariant _ _ _ _ _ _ _ _ := rfl
  ι := PUnit.unit
  μ_assoc _ _ _ _ _ _ := rfl
  μ_unit_left _ _ := rfl
  μ_unit_right _ _ := rfl

/-- The trivial monoid is commutative. -/
theorem trivialMonoid_isComm : trivialMonoid.IsComm := fun _ _ _ _ => rfl

/-- Words: `Xₙ = Option (List Bool)` (indiscrete, `none` the basepoint), trivial `Σₙ`-actions,
`μ` concatenation, unit the empty word. -/
def wordMonoid : SymmetricMonoid.{0} where
  X _ := Option (List Bool)
  top _ := ⊤
  base _ := none
  act _ _ x := x
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  continuous_act _ _ := @continuous_id _ ⊤
  act_base _ _ := rfl
  μ _ _ _ _ x y := x.bind fun a => y.map (a ++ ·)
  continuous_μ _ _ _ _ := continuous_top (t := @instTopologicalSpaceProd _ _ ⊤ ⊤)
  μ_base_left _ _ _ _ _ := rfl
  μ_base_right _ _ _ _ x := by cases x <;> rfl
  μ_equivariant _ _ _ _ _ _ _ _ := rfl
  ι := Option.some []
  μ_assoc _ _ _ x y z := by cases x <;> cases y <;> cases z <;> simp [List.append_assoc]
  μ_unit_left _ x := by cases x <;> rfl
  μ_unit_right _ x := by cases x <;> simp

/-- Concatenation of words is not commutative, even up to the block shuffle. -/
theorem not_wordMonoid_isComm : ¬ wordMonoid.IsComm := fun h =>
  absurd (Option.some.inj (h 1 1 (Option.some [true]) (Option.some [false])))
    (by decide : ([false, true] : List Bool) ≠ [true, false])

/-- `Φ` preserves commutativity: if `R` is commutative, so is `Φ(R)` (Schwede, Example 1.18). -/
theorem phi_isComm (h : R.IsComm) : R.phi.IsComm := by
  intro n m f g
  have hv : ∀ i : Fin (n + m), (Equiv.Perm.blockShuffle n m i : ℕ) =
      (if (i : ℕ) < n then (i : ℕ) + m else (i : ℕ) - n : ℕ) := fun ⟨i, hi⟩ => by
    simp only [Equiv.Perm.blockShuffle, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
    split_ifs with h
    · rw [finAddFlip_apply_mk_left h]; exact Nat.add_comm m i
    · rw [finAddFlip_apply_mk_right (not_lt.1 h) hi]
  refine Subtype.ext (ContinuousMap.ext fun w => ?_)
  induction w using OnePoint.rec with
  | infty => exact (R.act_base _ _).symm
  | coe w =>
    refine (congrArg₂ (fun (b : Fin m → ℝ) (a : Fin n → ℝ) =>
      R.μ m n (n + m) (Nat.add_comm m n) (g.1 b) (f.1 a)) ?_ ?_).trans (h n m _ _)
    · funext j
      simp only [Fin.appendHomeomorph_symm_apply, Function.comp_apply, Fin.cast_natAdd,
        Equiv.Perm.coordAct, Equiv.Perm.inv_def, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.symm_symm,
        Homeomorph.piCongrLeft_symm_apply, Fin.cast_refl, CompTriple.comp_eq]
      exact congrArg w (Fin.ext (by
        rw [hv]
        split_ifs <;> simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd] at * <;> omega))
    · funext i
      simp only [Fin.appendHomeomorph_symm_apply, Function.comp_apply, Fin.cast_natAdd,
        Equiv.Perm.coordAct, Equiv.Perm.inv_def, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.symm_symm,
        Homeomorph.piCongrLeft_symm_apply, Fin.cast_refl, CompTriple.comp_eq]
      exact congrArg w (Fin.ext (by
        rw [hv]
        split_ifs <;> simp only [Fin.val_castAdd, Fin.val_addNat] at * <;> omega))

end SymmetricMonoid.Sanity

namespace ComplexCobordism.Sanity

/-- `(MU)₀ = S⁰`: the zeroth space of the even ring spectrum consists of the basepoint and the
unit. -/
theorem evenMonoid_zero (x : evenMonoid.X 0) : x = evenMonoid.base 0 ∨ x = evenMonoid.ι := by
  obtain ⟨z, hz⟩ := x
  induction z using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe q => exact Or.inr (Subtype.ext (congrArg OnePoint.some
      (Subtype.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))))

/-- The zero subspace of `ℂ¹ ⊕ ℂ¹` (a point of `MUP₁`) is not a point of `(MU)₁ = Th(BU(ℂ¹))`,
whose finite points lie over lines. -/
theorem zero_not_mem_evenMonoid_one (x : evenMonoid.X 1) :
    x.1 ≠ ((PeriodicThomSpectrum.Aux.zeroFib 1 : PeriodicThomSpectrum.Aux.Fib ℂ 1) :
      PeriodicThomSpectrum.level ℂ 1) := by
  intro h
  have := x.2 _ h
  simp [PeriodicThomSpectrum.Aux.zeroFib, Matrix.rank_zero] at this

/-- `Σ₂` acts nontrivially on `(MU)₂`: the swap moves the point `σ(ι, (1, 0))` (the diagonal of
`ℂ² ⊕ ℂ²` with vector `((1, 0), (1, 0))`) to the point with vector `((0, 1), (0, 1))`. -/
theorem swap_act_ne :
    evenMonoid.act 2 (Equiv.swap 0 1) (evenRingSpectrum.σ 0 2 2 rfl evenRingSpectrum.ι
      ((![1, 0] : Fin 2 → ℂ) : OnePoint (Fin 2 → ℂ))) ≠
    evenRingSpectrum.σ 0 2 2 rfl evenRingSpectrum.ι
      ((![1, 0] : Fin 2 → ℂ) : OnePoint (Fin 2 → ℂ)) := by
  intro h
  have e1 : (evenRingSpectrum.σ 0 2 2 rfl evenRingSpectrum.ι
      ((![1, 0] : Fin 2 → ℂ) : OnePoint (Fin 2 → ℂ))).1 =
      PeriodicComplexCobordism.unit 2 ((![1, 0] : Fin 2 → ℂ) : OnePoint (Fin 2 → ℂ)) :=
    (PeriodicComplexCobordism.ringSpectrum.μ_unit 2
      (PeriodicComplexCobordism.unit 2 ((![1, 0] : Fin 2 → ℂ) : OnePoint (Fin 2 → ℂ)))).1
  have h1 : PeriodicThomSpectrum.act (permUnitary 2 (Equiv.swap 0 1))
      (PeriodicComplexCobordism.unit 2 ((![1, 0] : Fin 2 → ℂ) : OnePoint (Fin 2 → ℂ))) =
      PeriodicComplexCobordism.unit 2 ((![1, 0] : Fin 2 → ℂ) : OnePoint (Fin 2 → ℂ)) := by
    have := congrArg Subtype.val h
    rw [← e1]
    exact this
  have h2 : ((Matrix.blockDiagonal fun _ : Fin 2 => (Equiv.swap (0 : Fin 2) 1)⁻¹.permMatrix ℂ) *ᵥ
      fun i : Fin 2 × Fin 2 => (![1, 0] : Fin 2 → ℂ) i.1) (0, 0) = (![1, 0] : Fin 2 → ℂ) 0 :=
    congrArg (fun z : PeriodicThomSpectrum.level ℂ 2 => z.elim 0 fun q => q.1.2 (0, 0)) h1
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply,
    PEquiv.toMatrix_apply] at h2

/-- The unit map of `MU` at level `0` is the unit of `Φ((MU))`: `0 ↦ (0 ↦ ι)`. -/
theorem unit_zero : unit 0 ((0 : Fin 0 → ℝ) : sphere 0) = evenMonoid.phiUnit := by
  refine Subtype.ext (ContinuousMap.ext fun v => ?_)
  induction v using OnePoint.rec with
  | infty => exact evenRingSpectrum.σ_infty 0 0 0 rfl evenRingSpectrum.ι
  | coe w =>
    show evenRingSpectrum.σ 0 0 0 _ evenRingSpectrum.ι
      (complexify 0 (sphereSmash 0 0 (((0 : Fin 0 → ℝ) : sphere 0), (w : sphere 0)))) = _
    rw [show complexify 0 (sphereSmash 0 0 (((0 : Fin 0 → ℝ) : sphere 0), (w : sphere 0))) =
      ((0 : Fin 0 → ℂ) : OnePoint (Fin 0 → ℂ)) from congrArg OnePoint.some (Subsingleton.elim _ _)]
    exact evenRingSpectrum.σ_zero 0 evenRingSpectrum.ι

/-- `MU₀ = map_*(S⁰, S⁰)` has exactly two points: `monoid.X 0` contains two distinct elements
`a` and `b`, and every element equals one of them. -/
theorem monoid_zero_two_points :
    ∃ a b : monoid.X 0, a ≠ b ∧ ∀ c : monoid.X 0, c = a ∨ c = b := by
  have hι : evenMonoid.ι ≠ evenMonoid.base 0 := fun h => by
    have := congrArg Subtype.val h
    simp [evenMonoid, restrictSymmetric, evenRingSpectrum,
      PeriodicComplexCobordism.summandSpectrum, PeriodicComplexCobordism.ringSpectrum,
      PeriodicThomSpectrum.ringSpectrum, PeriodicThomSpectrum.summandSpectrum] at this
  refine ⟨monoid.base 0, monoid.ι, fun h => hι ?_, fun c => ?_⟩
  · exact (congrArg (fun f : monoid.X 0 => f.1 ((0 : Fin 0 → ℝ) : sphere 0)) h).symm
  · rcases evenMonoid_zero (c.1 ((0 : Fin 0 → ℝ) : sphere 0)) with h | h
    · exact Or.inl (SymmetricMonoid.Sanity.phiLevel_zero_ext _ _ _ h)
    · exact Or.inr (SymmetricMonoid.Sanity.phiLevel_zero_ext _ _ _ h)

/-- The structure map of the bundled `MU` at the unit is the unit map: `σ(1, t) = unit 1 t`. -/
theorem spectrum_σ_unit (t : sphere 1) : spectrum.σ 0 monoid.ι t = unit 1 t :=
  monoid.μ_unit_left 1 (unit 1 t)

/-- The zeroth space of the bundled symmetric spectrum `MU` is `S⁰`: exactly two points. -/
theorem spectrum_zero_two_points :
    ∃ a b : spectrum.X 0, a ≠ b ∧ ∀ c : spectrum.X 0, c = a ∨ c = b :=
  monoid_zero_two_points

/-- `(MU)` is commutative in symmetric sequences: `μₘ,ₙ(y, x) = χ_{n,m} · μₙ,ₘ(x, y)`, `MUP`'s
twist law restricted to `Σ ⊆ U`. -/
theorem evenMonoid_isComm : evenMonoid.IsComm := by
  intro n m x y
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  refine Subtype.ext ?_
  show PeriodicThomSpectrum.mul m n (n + m) (Nat.add_comm m n) y x =
    PeriodicThomSpectrum.act (permUnitary (n + m) (Equiv.Perm.blockShuffle n m))
      (PeriodicThomSpectrum.mul n m (n + m) rfl x y)
  induction x using OnePoint.rec with
  | infty => induction y using OnePoint.rec <;> rfl
  | coe q => induction y using OnePoint.rec with
    | infty => rfl
    | coe q' =>
      let χ := Equiv.Perm.blockShuffle n m
      let e₁ : (Fin n × Fin 2) ⊕ (Fin m × Fin 2) ≃ Fin (n + m) × Fin 2 :=
        (Equiv.sumProdDistrib _ _ _).symm.trans
          ((finSumFinEquiv.trans (finCongr rfl)).prodCongr (Equiv.refl _))
      let e₂ : (Fin m × Fin 2) ⊕ (Fin n × Fin 2) ≃ Fin (n + m) × Fin 2 :=
        (Equiv.sumProdDistrib _ _ _).symm.trans
          ((finSumFinEquiv.trans (finCongr (Nat.add_comm m n))).prodCongr (Equiv.refl _))
      let τ : Equiv.Perm (Fin (n + m) × Fin 2) := χ⁻¹.prodCongr (Equiv.refl _)
      have hD : (Matrix.blockDiagonal fun _ : Fin 2 =>
          ((permUnitary (n + m) χ : Matrix.unitaryGroup (Fin (n + m)) ℂ) :
            Matrix (Fin (n + m)) (Fin (n + m)) ℂ)) = τ.permMatrix ℂ := by
        ext ⟨i, a⟩ ⟨j, b⟩
        simp only [permUnitary, MonoidHom.codRestrict_apply, Matrix.permMatrixHom_apply,
          Matrix.blockDiagonal_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
          Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Equiv.prodCongr_apply,
          Equiv.coe_refl, Prod.map_apply, id_eq, Prod.mk.injEq, ite_and, τ]
        split_ifs <;> rfl
      have hM : ∀ M : Matrix (Fin (n + m) × Fin 2) (Fin (n + m) × Fin 2) ℂ,
          τ.permMatrix ℂ * M * star (τ.permMatrix ℂ) = M.submatrix τ τ := fun M => by
        ext I J
        simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, Matrix.mul_apply,
          PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, ite_mul,
          one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Equiv.Perm.coe_inv,
          Equiv.symm_apply_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Matrix.submatrix_apply, Equiv.Perm.permMatrix]
      have hv : ∀ i : Fin (n + m), (χ i : ℕ) =
          (if (i : ℕ) < n then (i : ℕ) + m else (i : ℕ) - n : ℕ) := fun ⟨i, hi⟩ => by
        simp only [χ, Equiv.Perm.blockShuffle, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
        split_ifs with h
        · rw [finAddFlip_apply_mk_left h]; exact Nat.add_comm m i
        · rw [finAddFlip_apply_mk_right (not_lt.1 h) hi]
      have hJ : ∀ u, e₁.symm (τ (e₂ u)) = u.swap := fun u => by
        rw [Equiv.symm_apply_eq]
        rcases u with ⟨j, a⟩ | ⟨i, a⟩
        · refine Prod.ext ?_ rfl
          show χ⁻¹ _ = _
          rw [Equiv.Perm.inv_eq_iff_eq]
          refine Fin.ext ?_
          rw [hv]
          simp only [Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast,
            Fin.val_castAdd, finCongr_refl, Equiv.trans_refl, Sum.swap_inl,
            Equiv.sumProdDistrib_symm_apply_right, Equiv.prodCongr_apply, Equiv.coe_refl,
            Prod.map_apply, finSumFinEquiv_apply_right, id_eq, Fin.val_natAdd, add_lt_iff_neg_left,
            not_lt_zero, ↓reduceIte, add_tsub_cancel_left, e₁]
        · refine Prod.ext ?_ rfl
          show χ⁻¹ _ = _
          rw [Equiv.Perm.inv_eq_iff_eq]
          refine Fin.ext ?_
          rw [hv]
          simp only [Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, Fin.cast_natAdd,
            Fin.val_addNat, finCongr_refl, Equiv.trans_refl, Sum.swap_inr,
            Equiv.sumProdDistrib_symm_apply_left, Equiv.prodCongr_apply, Equiv.coe_refl,
            Prod.map_apply, finSumFinEquiv_apply_left, id_eq, Fin.val_castAdd, Fin.is_lt,
            ↓reduceIte, e₁]
      refine congrArg OnePoint.some (Subtype.ext (Prod.ext ?_ ?_))
      · show (Matrix.fromBlocks q'.1.1 0 0 q.1.1).submatrix e₂.symm e₂.symm =
          Matrix.blockDiagonal (fun _ : Fin 2 => ((permUnitary (n + m) χ :
            Matrix.unitaryGroup (Fin (n + m)) ℂ) : Matrix (Fin (n + m)) (Fin (n + m)) ℂ)) *
            (Matrix.fromBlocks q.1.1 0 0 q'.1.1).submatrix e₁.symm e₁.symm *
            star (Matrix.blockDiagonal (fun _ : Fin 2 => ((permUnitary (n + m) χ :
              Matrix.unitaryGroup (Fin (n + m)) ℂ) : Matrix (Fin (n + m)) (Fin (n + m)) ℂ)))
        rw [hD, hM]
        ext I J
        obtain ⟨u, rfl⟩ := e₂.surjective I
        obtain ⟨v, rfl⟩ := e₂.surjective J
        simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, hJ]
        rcases u with u | u <;> rcases v with v | v <;> rfl
      · show Sum.elim q'.1.2 q.1.2 ∘ e₂.symm = Matrix.blockDiagonal (fun _ : Fin 2 =>
          ((permUnitary (n + m) χ : Matrix.unitaryGroup (Fin (n + m)) ℂ) :
            Matrix (Fin (n + m)) (Fin (n + m)) ℂ)) *ᵥ (Sum.elim q.1.2 q'.1.2 ∘ e₁.symm)
        rw [hD, Matrix.permMatrix_mulVec]
        funext I
        obtain ⟨u, rfl⟩ := e₂.surjective I
        simp only [Function.comp_apply, Equiv.symm_apply_apply, hJ]
        rcases u with u | u <;> rfl

/-- `MU = Φ((MU))` is commutative, by `evenMonoid_isComm` and `Φ` preserving commutativity. -/
theorem monoid_isComm : monoid.IsComm :=
  SymmetricMonoid.Sanity.phi_isComm evenMonoid evenMonoid_isComm

end ComplexCobordism.Sanity

namespace PeriodizedOrientedThomSpectrum.Sanity

/-- `MSOP₀ = S⁰`: the oriented Grassmannian of `ℝ⁰ ⊕ ℝ⁰` is a single point (the zero space with
its unique orientation), so the Thom space has exactly one non-base point. -/
theorem fib_zero : ∃! q, q ∈ Fib 0 := by
  refine ⟨(0, 0, fun j f => if h : j = 0 then
      ((0 : Matrix (Fin 0 × Fin 2) (Fin 0) ℝ).submatrix f (Fin.cast h)).det else 0),
    ⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _, fun _ _ => rfl⟩,
    ?_⟩
  rintro ⟨P, x, ω⟩ ⟨k, B, hB, -, -, hω⟩
  obtain rfl : k = 0 := by
    by_contra hk
    have := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ =>
      M ⟨0, Nat.pos_of_ne_zero hk⟩ ⟨0, Nat.pos_of_ne_zero hk⟩) hB
    simp [Matrix.mul_apply] at this
  refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) ?_)
  funext j f
  rw [hω, Subsingleton.elim B 0]

/-- A line in `ℝ¹ ⊕ ℝ¹` carries two orientations: `(P, 0, ω)` and `(P, 0, -ω)` are distinct
finite points of `MSOP₁` over the same subspace. -/
theorem fib_one_two_orientations :
    ∃ q ∈ Fib 1, ∃ q' ∈ Fib 1, q.1 = q'.1 ∧ q.2.1 = q'.2.1 ∧ q ≠ q' := by
  let B : Matrix (Fin 1 × Fin 2) (Fin 1) ℝ := Matrix.of fun i _ => if i = (0, 0) then 1 else 0
  have hB : Bᵀ * B = 1 := Matrix.ext fun a b => by
    obtain rfl := Subsingleton.elim a 0
    obtain rfl := Subsingleton.elim b 0
    rw [Matrix.mul_apply, Finset.sum_eq_single (0, 0)]
    · simp [B]
    · intro i _ hi
      simp [B, hi]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hB' : (-B)ᵀ * -B = 1 := by
    rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hB]
  refine ⟨(B * Bᵀ, 0, fun j f => if h : j = 1 then (B.submatrix f (Fin.cast h)).det else 0),
    ⟨1, B, hB, rfl, Matrix.mulVec_zero _, fun _ _ => rfl⟩,
    ((-B) * (-B)ᵀ, 0, fun j f => if h : j = 1 then ((-B).submatrix f (Fin.cast h)).det else 0),
    ⟨1, -B, hB', rfl, Matrix.mulVec_zero _, fun _ _ => rfl⟩, ?_, rfl, ?_⟩
  · show B * Bᵀ = -B * (-B)ᵀ
    rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  · intro h
    have := congrFun (congrFun (congrArg (fun q => q.2.2) h) 1) fun _ => (0, 0)
    norm_num [B, Matrix.det_unique, Matrix.submatrix_apply, Matrix.neg_apply] at this

/-- Forgetting the orientation: a finite point `(P, x, ω)` of `MSOPₙ` gives the finite point
`(P, x)` of `MOPₙ` (`P` an orthogonal projection, `P x = x`). -/
theorem fib_forget (n : ℕ)
    (q : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ × (Fin n × Fin 2 → ℝ) ×
      (∀ j, (Fin j → Fin n × Fin 2) → ℝ)) (hq : q ∈ Fib n) :
    IsStarProjection q.1 ∧ q.1 *ᵥ q.2.1 = q.2.1 := by
  obtain ⟨k, B, hB, hP, hx, -⟩ := hq
  refine ⟨⟨?_, ?_⟩, hx⟩
  · rw [IsIdempotentElem, hP, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ, hB, Matrix.one_mul]
  · rw [IsSelfAdjoint, hP, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]

end PeriodizedOrientedThomSpectrum.Sanity
