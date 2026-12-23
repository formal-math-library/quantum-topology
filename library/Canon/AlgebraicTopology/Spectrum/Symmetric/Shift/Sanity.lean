import Canon.AlgebraicTopology.Spectrum.Symmetric.Shift
import Canon.AlgebraicTopology.Spectrum.Diagram.StableEquivalence
import Canon.Lemmas.Topology.CompactlyGeneratedProd
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

section

open CategoryTheory Limits OnePoint Topology Equiv.Perm SymmetricSpectrum

universe u

namespace SymmetricSpectrum.ShiftSanity

/-- `Σn` permutes the coordinates of a finite point of `Sⁿ`. -/
theorem sphereAct_coe (n : ℕ) (γ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    sphereAct n γ (x : sphere n) = ((fun i => x (γ.symm i) : Fin n → ℝ) : sphere n) :=
  rfl

/-- The inverse of a block sum on the first block. -/
theorem blockSum_symm_castAdd {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (j : Fin n) : (blockSum n m (γ, τ)).symm (Fin.castAdd m j) = Fin.castAdd m (γ.symm j) := by
  rw [Equiv.symm_apply_eq]
  simp only [blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, MonoidHom.coe_coe,
    Equiv.permCongrHom_coe, Function.comp_apply, sumCongrHom_apply, Equiv.permCongr_apply,
    finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply,
    finSumFinEquiv_apply_left]

/-- The inverse of a block sum on the second block. -/
theorem blockSum_symm_natAdd {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (j : Fin m) : (blockSum n m (γ, τ)).symm (Fin.natAdd n j) = Fin.natAdd n (τ.symm j) := by
  rw [Equiv.symm_apply_eq]
  simp only [blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, MonoidHom.coe_coe,
    Equiv.permCongrHom_coe, Function.comp_apply, sumCongrHom_apply, Equiv.permCongr_apply,
    finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr, Equiv.apply_symm_apply,
    finSumFinEquiv_apply_right]

/-- Concatenating permuted coordinates is permuting by the block sum. -/
theorem append_perm {n m : ℕ} (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (a : Fin n → ℝ) (b : Fin m → ℝ) :
    Fin.append (fun i => a (γ.symm i)) (fun j => b (τ.symm j)) =
      fun k => Fin.append a b ((blockSum n m (γ, τ)).symm k) := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · rw [Fin.append_left, blockSum_symm_castAdd, Fin.append_left]
  · rw [Fin.append_right, blockSum_symm_natAdd, Fin.append_right]

/-- The structure maps `σₙ : Sⁿ ∧ S¹ ≅ Sⁿ⁺¹` of the sphere spectrum. -/
noncomputable def sphereσ (n : ℕ) (x : sphere n) (t : sphere 1) : sphere (n + 1) :=
  sphereSmash n 1 (x, t)

/-- `σᵐ : Sⁿ ∧ Sᵐ → Sⁿ⁺ᵐ` of the sphere spectrum concatenates coordinates. -/
theorem iter_sphere (n : ℕ) : ∀ (m : ℕ) (a : Fin n → ℝ) (v : Fin m → ℝ),
    iterStructureMap (fun k => (∞ : sphere k)) sphereσ n m (a : sphere n) (v : sphere m) =
      ((Fin.append a v : Fin (n + m) → ℝ) : sphere (n + m))
  | 0, a, v => congrArg OnePoint.some (funext fun i => (Fin.append_left a v i).symm)
  | m + 1, a, v => by
    show sphereσ (n + m) (iterStructureMap _ sphereσ n m (a : sphere n)
      ((Fin.init v : Fin m → ℝ) : sphere m)) ((fun _ => v (Fin.last m) : Fin 1 → ℝ) : sphere 1) = _
    rw [iter_sphere n m a (Fin.init v)]
    show ((Fin.append (Fin.append a (Fin.init v)) (fun _ : Fin 1 => v (Fin.last m)) :
      Fin (n + m + 1) → ℝ) : sphere (n + m + 1)) = _
    rw [Fin.append_right_eq_snoc, ← Fin.append_snoc, Fin.snoc_init_self]

/-- `σᵐ(x, ∞) = ∞` in the sphere spectrum. -/
theorem iter_sphere_infty (n m : ℕ) (x : sphere n) :
    iterStructureMap (fun k => (∞ : sphere k)) sphereσ n m x ∞ = ∞ := by
  cases m <;> rfl

/-- `σᵐ(∞, p) = ∞` in the sphere spectrum. -/
theorem iter_sphere_base (n : ℕ) : ∀ (m : ℕ) (p : sphere m),
    iterStructureMap (fun k => (∞ : sphere k)) sphereσ n m ∞ p = ∞
  | 0, p => by cases p <;> rfl
  | m + 1, p => by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe v =>
      show sphereσ (n + m) (iterStructureMap _ sphereσ n m ∞ _) _ = ∞
      rw [iter_sphere_base n m]
      rfl

/-- The equivariance law for the sphere data. -/
theorem sphere_equivariant (n m : ℕ) (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (x : sphere n) (p : sphere m) :
    iterStructureMap (fun k => (∞ : sphere k)) sphereσ n m (sphereAct n γ x) (sphereAct m τ p) =
      sphereAct (n + m) (blockSum n m (γ, τ))
        (iterStructureMap (fun k => (∞ : sphere k)) sphereσ n m x p) := by
  induction p using OnePoint.rec with
  | infty =>
    rw [show sphereAct m τ ∞ = ∞ from rfl, iter_sphere_infty, iter_sphere_infty]
    rfl
  | coe v =>
    induction x using OnePoint.rec with
    | infty =>
      rw [show sphereAct n γ ∞ = ∞ from rfl, iter_sphere_base, iter_sphere_base]
      rfl
    | coe a =>
      rw [sphereAct_coe, sphereAct_coe, iter_sphere, iter_sphere, sphereAct_coe, append_perm]

/-- The sphere spectrum `Sₙ = Sⁿ`. -/
noncomputable def sphereSpectrum : SymmetricSpectrum.{0} where
  X := sphere
  cg _ := inferInstance
  wh _ _ f := (isCompact_range f.continuous).isClosed
  base _ := ∞
  act := sphereAct
  act_base _ _ := rfl
  σ := sphereσ
  kcont_σ n := Continuous.continuousGeneratedBy (sphereSmash n 1).continuous
  σ_base _ _ := rfl
  σ_infty _ x := by cases x <;> rfl
  equivariant := sphere_equivariant

/-- A spectrum with one-point levels has trivial naive homotopy groups. -/
theorem naive_eq_zero (Y : SymmetricSpectrum.{0}) (hY : ∀ n (a b : Y.X n), a = b) (k : ℤ)
    (a : Y.naiveHomotopyGroup k) : a = 0 := by
  have hz : ∀ j, IsZero ((Y.naiveLevels k).obj j) := fun j =>
    @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun a b => Quotient.inductionOn₂ a b fun p q => by
      obtain rfl : p = q := Subtype.ext (ContinuousMap.ext fun _ => hY _ _ _)
      rfl⟩
  have h : 𝟙 (Y.naiveHomotopyGroup k) = 0 := colimit.hom_ext fun j => (hz j).eq_of_src _ _
  exact ConcreteCategory.congr_hom h a

/-- Transporting the trivial class along `X_a = X_b`. -/
theorem cast_const (X : SymmetricSpectrum.{u}) {d a b : ℕ} (h : a = b)
    (hT : HomotopyGroup (Fin d) (X.X a) (X.base a) = HomotopyGroup (Fin d) (X.X b) (X.base b)) :
    cast hT ⟦GenLoop.const⟧ = ⟦GenLoop.const⟧ := by
  subst h; rfl

/-- `X_a = X_b = X_c` is `X_a = X_c`. -/
theorem levelCast_levelCast (X : SymmetricSpectrum.{u}) {a b c : ℕ} (h : a = b) (h' : b = c)
    (y : X.X a) : X.levelCast h' (X.levelCast h y) = X.levelCast (h.trans h') y := by
  subst h h'; rfl

/-- Transporting a class along `X_a = X_b` is represented by the transported cube. -/
theorem cast_mk_levelCast (X : SymmetricSpectrum.{u}) {n a b : ℕ} (h : a = b)
    (q : GenLoop (Fin n) (X.X a) (X.base a))
    (hT : HomotopyGroup (Fin n) (X.X a) (X.base a) = HomotopyGroup (Fin n) (X.X b) (X.base b)) :
    ∃ r : GenLoop (Fin n) (X.X b) (X.base b),
      cast hT ⟦q⟧ = ⟦r⟧ ∧ ∀ t, r t = X.levelCast h (q t) := by
  subst h; exact ⟨q, rfl, fun _ => rfl⟩

/-- `sh⁰X = X`; the structure maps of `sh⁰X` (levels `X_{0+n}`) are those of `X`. -/
theorem shift_zero_σ (X : SymmetricSpectrum.{u}) (n : ℕ) : HEq ((X.shift 0).σ n) (X.σ n) :=
  congr_arg_heq X.σ (Nat.zero_add n)

/-- `sh⁰X = X` on the `Σn`-actions: along `X_n = X_{0+n}`, `γ` acts on `sh⁰X` through
`blockSum 0 n (1, γ) = γ`, as on `X`. -/
theorem shift_zero_act (X : SymmetricSpectrum.{u}) (n : ℕ) (γ : Equiv.Perm (Fin n))
    (x : X.X n) :
    (X.shift 0).act n γ (X.levelCast (Nat.zero_add n).symm x) =
      X.levelCast (Nat.zero_add n).symm (X.act n γ x) := by
  have key : ∀ {a b : ℕ} (h : a = b) (g : Equiv.Perm (Fin a)) (g' : Equiv.Perm (Fin b)),
      (∀ i, g' (Fin.cast h i) = Fin.cast h (g i)) → ∀ y : X.X a,
        X.act b g' (X.levelCast h y) = X.levelCast h (X.act a g y) := by
    rintro a b rfl g g' hg y
    obtain rfl : g' = g := Equiv.ext fun i => (hg i).trans (Fin.ext rfl)
    rfl
  refine key _ γ _ (fun i => Fin.ext ?_) x
  rw [show Fin.cast (Nat.zero_add n).symm i = Fin.natAdd 0 i from Fin.ext (Nat.zero_add _).symm]
  show ((blockSum 0 n (1, γ)) (Fin.natAdd 0 i) : ℕ) = _
  simp only [blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right, Fin.val_natAdd,
    Fin.val_cast, Nat.zero_add]

/-- In `(sh 𝕊)₂ = S³`, `Σ2` acts through `1 + γ`: the transposition fixes the first
coordinate and swaps the last two, `(1, 2, 3) ↦ (1, 3, 2)`. -/
theorem shift_one_act_sphere :
    (sphereSpectrum.shift 1).act 2 (Equiv.swap 0 1) ((![1, 2, 3] : Fin 3 → ℝ) : sphere 3) =
      ((![1, 3, 2] : Fin 3 → ℝ) : sphere 3) := by
  have h : (blockSum 1 2 (1, Equiv.swap 0 1)).symm = Equiv.swap 1 2 := by decide
  show (((fun i => (![1, 2, 3] : Fin 3 → ℝ) ((blockSum 1 2 (1, Equiv.swap 0 1)).symm i)) :
    Fin 3 → ℝ) : sphere 3) = _
  rw [h]; congr 1; funext i; fin_cases i <;> rfl

/-- On `(sh² 𝕊)₁ = S³`, `Σ2` acts through `τ + 1`, on the first two coordinates:
`(1, 2, 3) ↦ (2, 1, 3)`. -/
theorem shiftAct_sphere :
    sphereSpectrum.shiftAct 2 (Equiv.swap 0 1) 1 ((![1, 2, 3] : Fin 3 → ℝ) : sphere 3) =
      ((![2, 1, 3] : Fin 3 → ℝ) : sphere 3) := by
  have h : (blockSum 2 1 (Equiv.swap 0 1, 1)).symm = Equiv.swap 0 1 := by decide
  show (((fun i => (![1, 2, 3] : Fin 3 → ℝ) ((blockSum 2 1 (Equiv.swap 0 1, 1)).symm i)) :
    Fin 3 → ℝ) : sphere 3) = _
  rw [h]; congr 1; funext i; fin_cases i <;> rfl

/-- For the sphere spectrum `λ⁽²⁾ : S² ∧ S¹ → S³` is the canonical identification,
`((1, 2), 3) ↦ (1, 2, 3)` (the `Sᵐ` coordinates first). -/
theorem shiftStructureMap_sphere :
    sphereSpectrum.shiftStructureMap 2 1 ((![1, 2] : Fin 2 → ℝ) : sphere 2)
      ((![3] : Fin 1 → ℝ) : sphere 1) = ((![1, 2, 3] : Fin 3 → ℝ) : sphere 3) := by
  show sphereSpectrum.levelCast (Nat.add_comm 1 2) (sphereAct (1 + 2) (blockShuffle 1 2)
    (iterStructureMap (fun k => (∞ : sphere k)) sphereσ 1 2 ((![3] : Fin 1 → ℝ) : sphere 1)
      ((![1, 2] : Fin 2 → ℝ) : sphere 2))) = _
  rw [iter_sphere, sphereAct_coe]
  have h : (blockShuffle 1 2).symm = finRotate 3 := by decide
  show (((fun i => Fin.append (![3] : Fin 1 → ℝ) ![1, 2] ((blockShuffle 1 2).symm i)) :
    Fin 3 → ℝ) : sphere 3) = _
  rw [h]; congr 1; funext i; fin_cases i <;> rfl

/-- Characterisation: `λ⁽¹⁾ = λ` (the `m = 1` case of (3.39) is (3.12)). -/
theorem shiftStructureMap_one (X : SymmetricSpectrum.{u}) (n : ℕ) (t : sphere 1) (x : X.X n) :
    X.shiftStructureMap 1 n t x = X.suspensionToShift n t x := by
  induction t using OnePoint.rec with
  | infty =>
    show X.shuffleHomeo n 1 (X.base (n + 0 + 1)) = X.shuffleHomeo n 1 (X.σ n x ∞)
    rw [X.σ_infty]
  | coe v =>
    show X.shuffleHomeo n 1 (X.σ (n + 0) x ((fun _ => v (Fin.last 0) : Fin 1 → ℝ) : sphere 1)) =
      X.shuffleHomeo n 1 (X.σ n x (v : sphere 1))
    rw [show (fun _ : Fin 1 => v (Fin.last 0)) = v from
      funext fun i => congrArg v (Subsingleton.elim _ _)]
    rfl

/-- Degenerate: `λ⁽⁰⁾` is the canonical iso `S⁰ ∧ Y ≅ Y` on the finite point of `S⁰`
(`χ_{n,0} = 1`, then `X_n = X_{0+n}`). -/
theorem shiftStructureMap_zero (X : SymmetricSpectrum.{u}) (n : ℕ) (y : X.X n) :
    X.shiftStructureMap 0 n (OnePoint.some 0) y = X.levelCast (Nat.zero_add n).symm y := by
  show X.levelCast _ (X.act (n + 0) (blockShuffle n 0) y) = _
  have h : blockShuffle n 0 = 1 := by
    ext i
    obtain ⟨j, rfl⟩ : ∃ j : Fin n, i = Fin.castAdd 0 j := ⟨i, rfl⟩
    simp only [blockShuffle, Equiv.trans_apply, finAddFlip_apply_castAdd,
      finCongr_apply, Fin.val_cast, Fin.val_natAdd, Equiv.Perm.one_apply, Fin.val_castAdd,
      Nat.zero_add]
  rw [h, map_one]
  rfl

/-- Degenerate: `λ⁽ᵐ⁾` is based in the `Sᵐ` variable: `λ⁽ᵐ⁾(∞, y) = *`. -/
theorem shiftStructureMap_infty (X : SymmetricSpectrum.{u}) (m n : ℕ) (y : X.X n) :
    X.shiftStructureMap m n ∞ y = (X.shift m).base n := by
  have hc : ∀ {a b : ℕ} (h : a = b), X.levelCast h (X.base a) = X.base b := by rintro a b rfl; rfl
  have hi : iterStructureMap X.base X.σ n m y ∞ = X.base (n + m) := by cases m <;> rfl
  show X.levelCast _ (X.act _ _ (iterStructureMap X.base X.σ n m y ∞)) = X.base (m + n)
  rw [hi, X.act_base, hc]

/-- For the sphere spectrum `λ₁ : S¹ ∧ S¹ → S²` is `(t, x) ↦ (t, x)`, `S¹` first. -/
theorem suspensionToShift_sphere :
    sphereSpectrum.suspensionToShift 1 ((![1] : Fin 1 → ℝ) : sphere 1)
      ((![2] : Fin 1 → ℝ) : sphere 1) = ((![1, 2] : Fin 2 → ℝ) : sphere 2) := by
  have h : (blockShuffle 1 1).symm = Equiv.swap 0 1 := by decide
  show (((fun i => Fin.append (![2] : Fin 1 → ℝ) ![1] ((blockShuffle 1 1).symm i)) :
    Fin 2 → ℝ) : sphere 2) = _
  rw [h]; congr 1; funext i; fin_cases i <;> rfl

/-- Degenerate: `λ_{S⁰}` is the basepoint on `∞ ∧ Xₙ` (`λ` is based in the `S¹` variable). -/
theorem suspensionToShift_infty (X : SymmetricSpectrum.{u}) (n : ℕ) (x : X.X n) :
    X.suspensionToShift n ∞ x = (X.shift 1).base n := by
  have hc : ∀ {a b : ℕ} (h : a = b), X.levelCast h (X.base a) = X.base b := by rintro a b rfl; rfl
  show X.levelCast _ (X.act _ _ (X.σ n x ∞)) = X.base (1 + n)
  rw [X.σ_infty, X.act_base, hc]

/-- `λ̃₁ : S¹ → Ω S²` for the sphere spectrum sends `2` to the loop `t ↦ (t, 2)`. -/
theorem adjointSuspensionToShift_sphere :
    (sphereSpectrum.adjointSuspensionToShift 1 ((![2] : Fin 1 → ℝ) : sphere 1)).1
      ((![1] : Fin 1 → ℝ) : sphere 1) = ((![1, 2] : Fin 2 → ℝ) : sphere 2) :=
  suspensionToShift_sphere

/-- Degenerate: `λ̃ₙ(*)` is the constant loop at the basepoint. -/
theorem adjointSuspensionToShift_base (X : SymmetricSpectrum.{u}) (n : ℕ) (t : sphere 1) :
    (X.adjointSuspensionToShift n (X.base n)).1 t = (X.shift 1).base n := by
  have hc : ∀ {a b : ℕ} (h : a = b), X.levelCast h (X.base a) = X.base b := by rintro a b rfl; rfl
  show X.levelCast _ (X.act _ _ (X.σ n (X.base n) t)) = X.base (1 + n)
  rw [X.σ_base, X.act_base, hc]

/-- The first bonding map of `Ω∞sh∞𝕊` in level 1, `S¹ → Ω S²`, sends `2` to the loop
`t ↦ (t, 2)`: the loop coordinate goes first in `X_{1+1}` (the shuffle of `λ̃_{sh⁰X}`). -/
theorem omegaShiftBond_sphere :
    sphereSpectrum.omegaShiftBond 1 0 ((![2] : Fin 1 → ℝ) : sphere 1)
      ((![1] : Fin 1 → ℝ) : sphere 1) = ((![1, 2] : Fin 2 → ℝ) : sphere 2) := by
  have h : (blockSum 0 (1 + 1) (1, blockShuffle 1 1)).symm = Equiv.swap 0 1 := by decide
  show (((fun i => Fin.append (![2] : Fin 1 → ℝ) ![1]
    ((blockSum 0 (1 + 1) (1, blockShuffle 1 1)).symm i)) : Fin 2 → ℝ) : sphere 2) = _
  rw [h]; congr 1; funext i; fin_cases i <;> rfl

/-- Degenerate: `Ωᵉ(λ̃)` sends the constant cube at `*` to the constant cube at `*` (`λ̃(*)` is
the constant loop). -/
theorem omegaShiftLoop_const (X : SymmetricSpectrum.{u}) (n e : ℕ) :
    X.omegaShiftLoop n e GenLoop.const = GenLoop.const := by
  have hc : ∀ {a b : ℕ} (h : a = b), X.levelCast h (X.base a) = X.base b := by
    rintro a b rfl; rfl
  ext t
  show X.omegaShiftBond n e (X.base (e + n)) _ = X.base (e + 1 + n)
  simp only [omegaShiftBond, X.σ_base, X.act_base, hc]

/-- Degenerate: for a spectrum with one-point levels every level of `Ω∞sh∞X` is one point: the base
points of all cylinders are one point. Catches the unreduced telescope, which gives a half-line. -/
theorem omegaShiftInfty_eq_of_subsingleton (X : SymmetricSpectrum.{0})
    (hX : ∀ n (a b : X.X n), a = b) (n : ℕ) (p q : X.OmegaShiftInfty n) : p = q := by
  induction p using Quot.ind
  induction q using Quot.ind
  exact Quot.sound (Or.inr ⟨GenLoop.ext _ _ fun _ => hX _ _ _, GenLoop.ext _ _ fun _ => hX _ _ _⟩)

/-- `σₙ` is continuous on `Xₙ × S¹`, a product of a compactly generated space with a compact
one. -/
theorem continuous_σ_type (X : SymmetricSpectrum.{0}) (n : ℕ) :
    Continuous fun p : X.X n × sphere 1 => X.σ n p.1 p.2 := by
  have := X.cg n
  have : CompactlyGeneratedSpace (X.X n × sphere 1) :=
    compactlyGeneratedSpace_prod_of_compactSpace
  exact continuous_from_uCompactlyGeneratedSpace _ fun _ g => X.kcont_σ n g

/-- The bonding map `Ωᵉ(λ̃)` is continuous. -/
theorem continuous_omegaShiftLoop (X : SymmetricSpectrum.{0}) (n e : ℕ) :
    Continuous (X.omegaShiftLoop n e) := by
  refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  have hi : Continuous fun v : Fin (e + 1) → unitInterval => fun i : Fin e => v i.castSucc :=
    continuous_pi fun i => continuous_apply i.castSucc
  have h : Continuous fun q : GenLoop (Fin e) (X.X (e + n)) (X.base (e + n)) ×
      (Fin (e + 1) → unitInterval) =>
        (q.1.1 (fun i => q.2 i.castSucc), circleCoord.1 (q.2 (Fin.last e))) :=
    (continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (hi.comp continuous_snd))).prodMk
        (circleCoord.1.continuous.comp ((continuous_apply (Fin.last e)).comp continuous_snd))
  exact ((X.act (e + n + 1) _).trans (X.levelCast _)).continuous.comp
    ((continuous_σ_type X (e + n)).comp h)

/-- Agreement with the telescope of based spaces: level `n` of `Ω∞sh∞X` is the reduced mapping
telescope of `Xₙ → Ω X_{1+n} → Ω² X_{2+n} → ⋯`, the cubes based at the constant ones. -/
theorem omegaShiftInfty_eq_reducedMappingTelescope (X : SymmetricSpectrum.{0}) (n : ℕ) :
    X.OmegaShiftInfty n = ContinuousMap.ReducedMappingTelescope
      (A := fun e => GenLoop (Fin e) (X.X (e + n)) (X.base (e + n))) (fun _ => GenLoop.const)
      fun e => ⟨X.omegaShiftLoop n e, continuous_omegaShiftLoop X n e⟩ :=
  rfl

/-- Degenerate: a spectrum with one-point levels (the zero spectrum) is semistable. -/
theorem isSemistable_of_subsingleton (Y : SymmetricSpectrum.{0})
    (hY : ∀ n (a b : Y.X n), a = b) : Y.IsSemistable := fun k =>
  ⟨fun _ _ _ _ _ _ => naive_eq_zero Y hY k _,
   fun y => ⟨(k + ((-k).toNat + 2 : ℕ)).toNat, (-k).toNat + 2, by omega, le_rfl, default,
     (naive_eq_zero _ (fun n => hY (1 + n)) (k + 1) y).trans
       (naive_eq_zero _ (fun n => hY (1 + n)) (k + 1) _).symm⟩⟩

/-- Degenerate: `λ_*` sends the trivial class of `π_d(Xₑ)` to the trivial class of
`π_{d+1}(X_{1+e})`. -/
theorem suspensionToShiftClass_const (X : SymmetricSpectrum.{u}) (d e : ℕ) :
    X.suspensionToShiftClass d e ⟦GenLoop.const⟧ = ⟦GenLoop.const⟧ := by
  have hc : ∀ {a b : ℕ} (h : a = b), X.levelCast h (X.base a) = X.base b := by rintro a b rfl; rfl
  unfold suspensionToShiftClass
  simp only [stabilization, suspensionToShift, shuffleHomeo, Homeomorph.trans_apply,
    Quotient.map_mk, stabilizationLoop, GenLoop.const_apply, X.σ_base, X.act_base, hc]
  exact cast_const X (Nat.add_comm e 1) _

/-- Characterisation: `λ_*[p]` is represented by `t ↦ λₑ(c(t_{d+1}), p(t₁, …, t_d))`, with
`λₑ = suspensionToShift e` (the shuffle `χ_{e,1}` included), the `S¹` coordinate last. -/
theorem suspensionToShiftClass_mk (X : SymmetricSpectrum.{u}) (d e : ℕ)
    (p : GenLoop (Fin d) (X.X e) (X.base e)) :
    ∃ r : GenLoop (Fin (d + 1)) ((X.shift 1).X e) ((X.shift 1).base e),
      X.suspensionToShiftClass d e ⟦p⟧ = ⟦r⟧ ∧
      ∀ t, r t = X.suspensionToShift e (circleCoord.1 (t (Fin.last d))) (p (Fin.init t)) := by
  obtain ⟨r, hr, hrt⟩ := cast_mk_levelCast X (Nat.add_comm e 1) (stabilizationLoop X.base
    (fun j y t => X.levelCast (Nat.add_comm 1 j) (X.suspensionToShift j t y)) _ _ _ p) _
  exact ⟨r, hr, fun t => (hrt t).trans (levelCast_levelCast X _ _ _)⟩

/-- For the sphere spectrum, `λ_* : π_d(S¹) → π_{d+1}(S²)` sends `[p]` to the class of
`t ↦ (c(t_{d+1}), p(t₁, …, t_d))`: the `S¹` coordinate goes FIRST in `X_{1+1} = S²` (the shuffle
`χ_{1,1}`), although it is the last cube coordinate. -/
theorem suspensionToShiftClass_sphere (d : ℕ) (p : GenLoop (Fin d) (sphere 1) ∞) :
    ∃ r : GenLoop (Fin (d + 1)) (sphere 2) ∞,
      sphereSpectrum.suspensionToShiftClass d 1 ⟦p⟧ = ⟦r⟧ ∧
      ∀ (t : Fin (d + 1) → unitInterval) (a v : Fin 1 → ℝ), p (Fin.init t) = (a : sphere 1) →
        circleCoord.1 (t (Fin.last d)) = (v : sphere 1) →
          r t = ((![v 0, a 0] : Fin 2 → ℝ) : sphere 2) := by
  obtain ⟨r, hr, hrt⟩ := suspensionToShiftClass_mk sphereSpectrum d 1 p
  refine ⟨r, hr, fun t a v ha hv =>
    (hrt t).trans ((congrArg₂ (sphereSpectrum.suspensionToShift 1) hv ha).trans ?_)⟩
  have h : (blockShuffle 1 1).symm = Equiv.swap 0 1 := by decide
  show (((fun i => Fin.append a v ((blockShuffle 1 1).symm i)) : Fin 2 → ℝ) : sphere 2) = _
  rw [h]; congr 1; funext i; fin_cases i <;> rfl

/-- Characterisation: `τ ∈ Σm` acts on `(shᵐX)ₙ = X_{m+n}` through `τ + 1 = blockSum m n (τ, 1)`,
on the first `m` coordinates. Catches `Σm` acting on the last `m` coordinates (`1 + τ`), or a
forgotten `Σm`-action.
Catalogue: ht-con-shift-of-a-symmetric-spectrum. -/
theorem shiftAct_apply_blockSum (X : SymmetricSpectrum.{0}) (m n : ℕ) (τ : Equiv.Perm (Fin m))
    (x : X.X (m + n)) : X.shiftAct m τ n x = X.act (m + n) (blockSum m n (τ, 1)) x :=
  rfl

/-- Characterisation: `λ⁽¹⁾ = λ` on every spectrum of `Type` (as `shiftStructureMap_one`).
Catches `λ⁽ᵐ⁾` without the shuffle `χ_{n,m}`.
Catalogue: ht-not-iterated-shift-structure-map-y-m. -/
theorem shiftStructureMap_one_eq_suspensionToShift (X : SymmetricSpectrum.{0}) (n : ℕ)
    (t : sphere 1) (x : X.X n) : X.shiftStructureMap 1 n t x = X.suspensionToShift n t x :=
  shiftStructureMap_one X n t x

/-- Characterisation: the shuffle `X_{n+m} → X_{m+n}` is the action of `χ_{n,m}` (not of its
inverse), then `X_{n+m} = X_{m+n}`. Catches the shuffle in the opposite direction.
Catalogue: ht-con-map-from-suspension-to-shift. -/
theorem shuffleHomeo_apply (X : SymmetricSpectrum.{0}) (n m : ℕ) (x : X.X (n + m)) :
    X.shuffleHomeo n m x = X.levelCast (Nat.add_comm n m) (X.act (n + m) (blockShuffle n m) x) :=
  rfl

/-- Characterisation: `λ̃ₙ` is adjoint to `λₙ`: `λ̃ₙ(x)(t) = λₙ(t, x)`, the shuffle `χ_{n,1}`
included. Catches `λ̃` read as the adjoint structure map `σ̃ₙ` without `Ω(χ_{n,1})`.
Catalogue: ht-con-canonical-morphism-x-x-sh-x. -/
theorem adjointSuspensionToShift_apply (X : SymmetricSpectrum.{0}) (n : ℕ) (x : X.X n)
    (t : sphere 1) : (X.adjointSuspensionToShift n x).1 t = X.suspensionToShift n t x :=
  rfl

/-- Characterisation: the bond of the tower `Ωᵉ shᵉ X` acts by `1 + χ_{n,1}` after `σ`. Catches
the bond `Ωᵉ(σ̃)` (the identity permutation) in place of `Ωᵉ(λ̃)`. Catalogue: infrastructure -/
theorem omegaShiftBond_apply (X : SymmetricSpectrum.{0}) (n e : ℕ) (y : X.X (e + n))
    (t : sphere 1) : X.omegaShiftBond n e y t = X.levelCast (Nat.add_right_comm e n 1)
      (X.act (e + n + 1) (blockSum e (n + 1) (1, blockShuffle n 1)) (X.σ (e + n) y t)) :=
  rfl

/-- Characterisation: on every spectrum of `Type` (as `suspensionToShiftClass_mk`), `λ_*[p]` is
represented by `t ↦ λₑ(c(t_{d+1}), p(t₁, …, t_d))`, the shuffle `χ_{e,1}` included. Catches `λ_*`
read as the bare stabilization `σₑ` followed by `X_{e+1} = X_{1+e}` (no `χ_{e,1}`): for a spectrum
whose `χ_{1,1}` reverses a loop of winding number one, the two classes differ.
Catalogue: ht-def-semistable-symmetric-spectrum. -/
theorem suspensionToShiftClass_mk_type (X : SymmetricSpectrum.{0}) (d e : ℕ)
    (p : GenLoop (Fin d) (X.X e) (X.base e)) :
    ∃ r : GenLoop (Fin (d + 1)) ((X.shift 1).X e) ((X.shift 1).base e),
      X.suspensionToShiftClass d e ⟦p⟧ = ⟦r⟧ ∧
      ∀ t, r t = X.suspensionToShift e (circleCoord.1 (t (Fin.last d))) (p (Fin.init t)) :=
  suspensionToShiftClass_mk X d e p

/-- `σᵐ(*, t) = *`. -/
theorem iterStructureMap_base (X : SymmetricSpectrum.{u}) (n : ℕ) :
    ∀ (m : ℕ) (t : sphere m), iterStructureMap X.base X.σ n m (X.base n) t = X.base (n + m)
  | 0, t => by cases t <;> rfl
  | m + 1, t => by
    induction t using OnePoint.rec with
    | infty => rfl
    | coe v =>
      show X.σ (n + m) (iterStructureMap X.base X.σ n m (X.base n) _) _ = _
      rw [iterStructureMap_base X n m, X.σ_base]
      rfl

/-- `σ¹ = σ`. -/
theorem iterStructureMap_one (X : SymmetricSpectrum.{u}) (n : ℕ) (x : X.X n) (t : sphere 1) :
    iterStructureMap X.base X.σ n 1 x t = X.σ n x t := by
  induction t using OnePoint.rec with
  | infty => exact (X.σ_infty n x).symm
  | coe v =>
    show X.σ (n + 0) x ((fun _ => v (Fin.last 0) : Fin 1 → ℝ) : sphere 1) = X.σ n x (v : sphere 1)
    rw [show (fun _ : Fin 1 => v (Fin.last 0)) = v from
      funext fun i => congrArg v (Subsingleton.elim _ _)]
    rfl

/-- `σ²(x, v) = σ(σ(x, v₁), v₂)`. -/
theorem iterStructureMap_two (X : SymmetricSpectrum.{u}) (n : ℕ) (x : X.X n) (v : Fin 2 → ℝ) :
    iterStructureMap X.base X.σ n 2 x (v : sphere 2) =
      X.σ (n + 1) (X.σ n x ((fun _ => v 0 : Fin 1 → ℝ) : sphere 1))
        ((fun _ => v 1 : Fin 1 → ℝ) : sphere 1) :=
  rfl

/-- `σₙ(γ · y, s) = (γ + 1) · σₙ(y, s)`. -/
theorem σ_act (X : SymmetricSpectrum.{u}) (n : ℕ) (γ : Equiv.Perm (Fin n)) (y : X.X n)
    (s : sphere 1) :
    X.σ n (X.act n γ y) s = X.act (n + 1) (blockSum n 1 (γ, 1)) (X.σ n y s) := by
  have h1 : sphereAct 1 1 s = s := by rw [map_one]; rfl
  have h := X.equivariant n 1 γ 1 y s
  rw [h1, iterStructureMap_one, iterStructureMap_one] at h
  exact h

/-- Interchanging the two circle coordinates of `σ²` is the action of `1 + χ_{1,1}`. -/
theorem σ_σ_twist (X : SymmetricSpectrum.{u}) (n : ℕ) (x : X.X n) (t s : sphere 1) :
    X.σ (n + 1) (X.σ n x s) t =
      X.act (n + 2) (blockSum n 2 (1, Equiv.swap 0 1)) (X.σ (n + 1) (X.σ n x t) s) := by
  induction t using OnePoint.rec with
  | infty => rw [X.σ_infty, X.σ_infty, X.σ_base, X.act_base]
  | coe a =>
    induction s using OnePoint.rec with
    | infty => rw [X.σ_infty, X.σ_base, X.σ_infty, X.act_base]
    | coe b =>
      have ha : (a : sphere 1) = ((fun _ => a 0 : Fin 1 → ℝ) : sphere 1) :=
        congrArg _ (funext fun i => congrArg a (Subsingleton.elim _ _))
      have hb : (b : sphere 1) = ((fun _ => b 0 : Fin 1 → ℝ) : sphere 1) :=
        congrArg _ (funext fun i => congrArg b (Subsingleton.elim _ _))
      have e1 : X.act n 1 x = x := by rw [map_one]; rfl
      have e2 : sphereAct 2 (Equiv.swap 0 1) ((![a 0, b 0] : Fin 2 → ℝ) : sphere 2) =
          ((![b 0, a 0] : Fin 2 → ℝ) : sphere 2) := by
        show (((fun i => (![a 0, b 0] : Fin 2 → ℝ) ((Equiv.swap 0 1).symm i)) : Fin 2 → ℝ) :
          sphere 2) = _
        congr 1; funext i; fin_cases i <;> rfl
      have h := X.equivariant n 2 1 (Equiv.swap 0 1) x ((![a 0, b 0] : Fin 2 → ℝ) : sphere 2)
      rw [e1, e2, iterStructureMap_two, iterStructureMap_two] at h
      rw [ha, hb]
      exact h

/-- The block sum on the first block. -/
theorem blockSum_castAdd {a b : ℕ} (g : Equiv.Perm (Fin a)) (g' : Equiv.Perm (Fin b))
    (j : Fin a) : blockSum a b (g, g') (Fin.castAdd b j) = Fin.castAdd b (g j) := by
  simp only [blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]

/-- The block sum on the second block. -/
theorem blockSum_natAdd {a b : ℕ} (g : Equiv.Perm (Fin a)) (g' : Equiv.Perm (Fin b))
    (j : Fin b) : blockSum a b (g, g') (Fin.natAdd a j) = Fin.natAdd a (g' j) := by
  simp only [blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]

/-- `χ_{n,m}` moves the first block up by `m`. -/
theorem blockShuffle_castAdd_val {n m : ℕ} (j : Fin n) :
    (blockShuffle n m (Fin.castAdd m j) : ℕ) = m + j := by
  simp only [blockShuffle, Equiv.trans_apply, finAddFlip_apply_castAdd, finCongr_apply,
    Fin.val_cast, Fin.val_natAdd]

/-- `χ_{n,m}` moves the second block down by `n`. -/
theorem blockShuffle_natAdd_val {n m : ℕ} (l : Fin m) :
    (blockShuffle n m (Fin.natAdd n l) : ℕ) = l := by
  simp only [blockShuffle, Equiv.trans_apply, finAddFlip_apply_natAdd, finCongr_apply,
    Fin.val_cast, Fin.val_castAdd]

/-- The shuffle identity `χ_{n,1} + 1 = χ_{n+1,1} ∘ (1 + χ_{1,1})` in `Σ_{n+2}`. -/
theorem blockShuffle_add_one (n : ℕ) :
    blockSum (n + 1) 1 (blockShuffle n 1, 1) =
      blockShuffle (n + 1) 1 * blockSum n 2 (1, Equiv.swap 0 1) := by
  ext i
  rw [Equiv.Perm.mul_apply]
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [show Fin.last (n + 1) = Fin.natAdd (n + 1) (0 : Fin 1) from rfl, blockSum_natAdd,
      show (Fin.natAdd (n + 1) (0 : Fin 1) : Fin (n + 2)) = Fin.natAdd n (1 : Fin 2) from rfl,
      blockSum_natAdd, Equiv.Perm.one_apply, Equiv.swap_apply_right,
      show (Fin.natAdd n (0 : Fin 2) : Fin (n + 1 + 1)) = Fin.castAdd 1 (Fin.last n) from rfl,
      blockShuffle_castAdd_val, Fin.val_natAdd, Fin.val_last]
    omega
  · refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [show Fin.castSucc (Fin.last n) = Fin.castAdd 1 (Fin.natAdd n (0 : Fin 1)) from rfl,
        blockSum_castAdd, Fin.val_castAdd, blockShuffle_natAdd_val,
        show (Fin.castAdd 1 (Fin.natAdd n (0 : Fin 1)) : Fin (n + 2)) =
          Fin.natAdd n (0 : Fin 2) from rfl,
        blockSum_natAdd, Equiv.swap_apply_left,
        show (Fin.natAdd n (1 : Fin 2) : Fin (n + 1 + 1)) = Fin.natAdd (n + 1) (0 : Fin 1)
          from rfl, blockShuffle_natAdd_val]
    · rw [show Fin.castSucc (Fin.castSucc j) = Fin.castAdd 1 (Fin.castAdd 1 j) from rfl,
        blockSum_castAdd, Fin.val_castAdd, blockShuffle_castAdd_val,
        show (Fin.castAdd 1 (Fin.castAdd 1 j) : Fin (n + 2)) = Fin.castAdd 2 j from rfl,
        blockSum_castAdd, Equiv.Perm.one_apply,
        show (Fin.castAdd 2 j : Fin (n + 1 + 1)) = Fin.castAdd 1 (Fin.castAdd 1 j) from rfl,
        blockShuffle_castAdd_val, Fin.val_castAdd]

/-- Helper (literature value): `χ_{n,1}` is the cycle `(1, …, n+1)` printed in Schwede (3.12),
`i ↦ i + 1` and `n + 1 ↦ 1`, which is Mathlib's `finRotate (n + 1)`, not its inverse.
-/
theorem blockShuffle_one_eq_finRotate (n : ℕ) : blockShuffle n 1 = finRotate (n + 1) := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [finRotate_last]
    exact blockShuffle_natAdd_val (n := n) (0 : Fin 1)
  · rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last j).ne]
    exact (blockShuffle_castAdd_val (m := 1) j).trans (Nat.add_comm 1 j)

/-- The values of a block sum. -/
theorem blockSum_val {a b : ℕ} (g : Equiv.Perm (Fin a)) (g' : Equiv.Perm (Fin b))
    (i : Fin (a + b)) : (blockSum a b (g, g') i : ℕ) =
      if h : (i : ℕ) < a then (g ⟨i, h⟩ : ℕ) else a + g' ⟨i - a, by omega⟩ := by
  refine Fin.addCases (fun j => ?_) (fun l => ?_) i
  · rw [blockSum_castAdd, dif_pos (by simp only [Fin.val_castAdd]; exact j.2)]
    rfl
  · rw [blockSum_natAdd, dif_neg (by simp only [Fin.val_natAdd]; omega), Fin.val_natAdd]
    congr 3
    ext
    simp only [Fin.val_natAdd]
    omega

/-- The values of `χ_{m,1}`. -/
theorem blockShuffle_one_val {m : ℕ} (j : Fin (m + 1)) :
    (blockShuffle m 1 j : ℕ) = if (j : ℕ) < m then (j : ℕ) + 1 else 0 := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [if_neg (by simp only [Fin.val_last]; omega)]
    exact blockShuffle_natAdd_val (n := m) (0 : Fin 1)
  · rw [if_pos (by simp only [Fin.val_castSucc]; exact k.2)]
    exact (blockShuffle_castAdd_val (m := 1) k).trans (Nat.add_comm 1 k)

/-- The values of the transposition of `Fin 2`. -/
theorem swap_val (j : Fin 2) :
    ((Equiv.swap (0 : Fin 2) 1) j : ℕ) = if (j : ℕ) = 0 then 1 else 0 := by
  fin_cases j <;> rfl

/-- `((1 + χ_{m,1}) + 1) ∘ (1 + χ_{1,1}) = 1 + χ_{m+1,1}` in `Σ_{n+m+2}`. -/
theorem blockShuffle_step (n m : ℕ) :
    blockSum (n + m + 1) 1 (blockSum n (m + 1) (1, blockShuffle m 1), 1) *
        blockSum (n + m) 2 (1, Equiv.swap 0 1) =
      blockSum n (m + 1 + 1) (1, blockShuffle (m + 1) 1) := by
  ext i
  rw [Equiv.Perm.mul_apply]
  simp only [blockSum_val, blockShuffle_one_val, swap_val, Equiv.Perm.one_apply]
  split_ifs <;> omega

/-- The values of `χ_{n,m}`. -/
theorem blockShuffle_val {n m : ℕ} (i : Fin (n + m)) :
    (blockShuffle n m i : ℕ) = if (i : ℕ) < n then (i : ℕ) + m else (i : ℕ) - n := by
  refine Fin.addCases (fun j => ?_) (fun l => ?_) i
  · rw [blockShuffle_castAdd_val, if_pos (by simp only [Fin.val_castAdd]; exact j.2),
      Fin.val_castAdd]
    omega
  · rw [blockShuffle_natAdd_val, if_neg (by simp only [Fin.val_natAdd]; omega), Fin.val_natAdd]
    omega

/-- `Sᵐ ∧ Sᵏ → Sᵐ⁺ᵏ` on finite points concatenates. -/
theorem sphereSmash_coe (m k : ℕ) (b : Fin m → ℝ) (a : Fin k → ℝ) :
    sphereSmash m k ((b : sphere m), (a : sphere k)) = ((Fin.append b a : Fin (m + k) → ℝ) :
      sphere (m + k)) :=
  rfl

/-- `init (b ++ v) = b ++ init v`. -/
theorem init_append {m k : ℕ} (b : Fin m → ℝ) (v : Fin (k + 1) → ℝ) :
    (Fin.init (Fin.append b v : Fin (m + (k + 1)) → ℝ) : Fin (m + k) → ℝ) =
      Fin.append b (Fin.init v) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun l => ?_) i
  · rw [Fin.append_left]
    exact Fin.append_left b v j
  · rw [Fin.append_right]
    exact Fin.append_right b v (Fin.castSucc l)

/-- `σᵐ(y, ∞) = *`. -/
theorem iterStructureMap_infty (X : SymmetricSpectrum.{u}) (n m : ℕ) (y : X.X n) :
    iterStructureMap X.base X.σ n m y ∞ = X.base (n + m) := by
  cases m <;> rfl

/-- `σᵏ(γ · w, t) = (γ + 1) · σᵏ(w, t)`. -/
theorem iterStructureMap_act (X : SymmetricSpectrum.{u}) (n k : ℕ) (γ : Equiv.Perm (Fin n))
    (w : X.X n) (t : sphere k) :
    iterStructureMap X.base X.σ n k (X.act n γ w) t =
      X.act (n + k) (blockSum n k (γ, 1)) (iterStructureMap X.base X.σ n k w t) := by
  have h1 : sphereAct k 1 t = t := by rw [map_one]; rfl
  have h := X.equivariant n k γ 1 w t
  rw [h1] at h
  exact h

/-- Two actions in one level are the action of the product. -/
theorem act_act (X : SymmetricSpectrum.{u}) (N : ℕ) (g g' : Equiv.Perm (Fin N)) (w : X.X N) :
    X.act N g (X.act N g' w) = X.act N (g * g') w := by
  rw [map_mul]; rfl

/-- `∞` is an open point of `S⁰`. -/
theorem isOpen_infty_sphere_zero : IsOpen ({∞} : Set (sphere 0)) := by
  have h : ({∞} : Set (sphere 0))ᶜ = (↑) '' (Set.univ : Set (Fin 0 → ℝ)) := by
    ext p
    induction p using OnePoint.rec with
    | infty => exact ⟨fun h => absurd rfl h, fun ⟨v, _, hv⟩ => (OnePoint.coe_ne_infty v hv).elim⟩
    | coe v => exact ⟨fun _ => ⟨v, trivial, rfl⟩, fun _ => OnePoint.coe_ne_infty v⟩
  rw [← isClosed_compl_iff, h]
  exact isClosed_image_coe.2 ⟨isClosed_univ, isCompact_univ⟩

/-- Every point of `Sᵐ⁺¹` is a smash of points of `Sᵐ` and `S¹`. -/
theorem sphereSmash_surjective (m : ℕ) (p : sphere (m + 1)) :
    ∃ a : sphere m × sphere 1, sphereSmash m 1 a = p := by
  induction p using OnePoint.rec with
  | infty => exact ⟨(∞, ∞), rfl⟩
  | coe v =>
    refine ⟨(((Fin.init v : Fin m → ℝ) : sphere m), ((fun _ => v (Fin.last m) : Fin 1 → ℝ) :
      sphere 1)), ?_⟩
    rw [sphereSmash_coe, Fin.append_right_eq_snoc, Fin.snoc_init_self]

/-- `σᵐ⁺¹(y, a ∧ b) = σ(σᵐ(y, a), b)`. -/
theorem iterStructureMap_smash (X : SymmetricSpectrum.{u}) (n m : ℕ) (y : X.X n)
    (a : sphere m) (b : sphere 1) :
    iterStructureMap X.base X.σ n (m + 1) y (sphereSmash m 1 (a, b)) =
      X.σ (n + m) (iterStructureMap X.base X.σ n m y a) b := by
  induction a using OnePoint.rec with
  | infty =>
    show iterStructureMap X.base X.σ n (m + 1) y ∞ = _
    rw [iterStructureMap_infty, iterStructureMap_infty, X.σ_base]
    rfl
  | coe u =>
    induction b using OnePoint.rec with
    | infty =>
      show iterStructureMap X.base X.σ n (m + 1) y ∞ = _
      rw [iterStructureMap_infty, X.σ_infty]
      rfl
    | coe w =>
      rw [sphereSmash_coe]
      show X.σ (n + m) (iterStructureMap X.base X.σ n m y
        ((Fin.init (Fin.append u w : Fin (m + 1) → ℝ) : Fin m → ℝ) : sphere m))
          ((fun _ => Fin.append u w (Fin.last m) : Fin 1 → ℝ) : sphere 1) = _
      rw [show (Fin.init (Fin.append u w : Fin (m + 1) → ℝ) : Fin m → ℝ) = u from
          funext fun i => Fin.append_left u w i,
        show (fun _ : Fin 1 => Fin.append u w (Fin.last m)) = w from
          funext fun i => (Fin.append_right u w 0).trans (congrArg w (Subsingleton.elim _ _))]

/-- `σᵐ` is k-continuous on `Xₙ × Sᵐ`. -/
theorem iterStructureMap_kcont (X : SymmetricSpectrum.{u}) (n : ℕ) :
    ∀ m : ℕ, KContinuous.{u} fun p : X.X n × sphere m => iterStructureMap X.base X.σ n m p.1 p.2
  | 0 => by
    intro K g
    rw [continuous_iff_continuousAt]
    intro k₀
    induction h : (g k₀).2 using OnePoint.rec with
    | infty =>
      have hev : ∀ᶠ k in 𝓝 k₀, (g k).2 = ∞ :=
        (continuous_snd.comp g.continuous).continuousAt.preimage_mem_nhds
          (isOpen_infty_sphere_zero.mem_nhds h)
      refine (continuousAt_const (y := X.base (n + 0))).congr ?_
      filter_upwards [hev] with k hk
      show X.base (n + 0) = iterStructureMap X.base X.σ n 0 (g k).1 (g k).2
      rw [hk]; rfl
    | coe v =>
      have hev : ∀ᶠ k in 𝓝 k₀, (g k).2 ∈ Set.range ((↑) : (Fin 0 → ℝ) → sphere 0) :=
        (continuous_snd.comp g.continuous).continuousAt.preimage_mem_nhds
          (isOpen_range_coe.mem_nhds ⟨v, h.symm⟩)
      refine (continuous_fst.comp g.continuous).continuousAt.congr ?_
      filter_upwards [hev] with k hk
      obtain ⟨w, hw⟩ := hk
      show (g k).1 = iterStructureMap X.base X.σ n 0 (g k).1 (g k).2
      rw [← hw]
      rfl
  | m + 1 => by
    intro K g
    let S := {x : K × sphere m × sphere 1 | sphereSmash m 1 (x.2.1, x.2.2) = (g x.1).2}
    have hS : IsClosed S := isClosed_eq (by fun_prop) (by fun_prop)
    have : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
    let K' : CompHaus.{u} := CompHaus.of S
    have hπ : IsQuotientMap (fun x : S => x.1.1) :=
      IsClosedMap.isQuotientMap (Continuous.isClosedMap (by fun_prop)) (by fun_prop)
        (fun k => by
          obtain ⟨a, ha⟩ := sphereSmash_surjective m (g k).2
          exact ⟨⟨(k, a), ha⟩, rfl⟩)
    rw [hπ.continuous_iff]
    have e : ((fun p : X.X n × sphere (m + 1) => iterStructureMap X.base X.σ n (m + 1) p.1 p.2) ∘
        g) ∘ (fun x : S => x.1.1) = fun x : S =>
          X.σ (n + m) (iterStructureMap X.base X.σ n m (g x.1.1).1 x.1.2.1) x.1.2.2 := by
      funext x
      show iterStructureMap X.base X.σ n (m + 1) (g x.1.1).1 (g x.1.1).2 = _
      rw [← x.2, iterStructureMap_smash]
    rw [e]
    exact X.kcont_σ (n + m) (i := K')
      ⟨fun x : S => (iterStructureMap X.base X.σ n m (g x.1.1).1 x.1.2.1, x.1.2.2),
        (iterStructureMap_kcont X n m (i := K')
          ⟨fun x : S => ((g x.1.1).1, x.1.2.1), by fun_prop⟩).prodMk (by fun_prop)⟩

/-- Acting after `X_a = X_b` is acting before it, for permutations that agree along
`Fin a = Fin b`. -/
theorem act_levelCast_act (X : SymmetricSpectrum.{u}) {a b : ℕ} (h : a = b)
    (g₁ g₂ : Equiv.Perm (Fin a)) (g' : Equiv.Perm (Fin b))
    (hg : ∀ i, (g' (Fin.cast h (g₁ i)) : ℕ) = g₂ i) (y : X.X a) :
    X.act b g' (X.levelCast h (X.act a g₁ y)) = X.levelCast h (X.act a g₂ y) := by
  subst h
  obtain rfl : g' * g₁ = g₂ := Equiv.ext fun i => Fin.ext (hg i)
  rw [map_mul]
  rfl

/-- `σ` commutes with `X_a = X_b`. -/
theorem σ_levelCast (X : SymmetricSpectrum.{u}) {a b : ℕ} (h : a = b) (y : X.X a)
    (s : sphere 1) :
    X.σ b (X.levelCast h y) s = X.levelCast (congrArg (· + 1) h) (X.σ a y s) := by
  subst h; rfl

/-- Degenerate: `λ⁽ᵐ⁾` is based in the `Y` variable: `λ⁽ᵐ⁾(t, *) = *` (with
`shiftStructureMap_infty`, `λ⁽ᵐ⁾` descends to `Sᵐ ∧ Yₙ`).
Catalogue: ht-not-iterated-shift-structure-map-y-m. -/
theorem shiftStructureMap_base (X : SymmetricSpectrum.{u}) (m n : ℕ) (t : sphere m) :
    X.shiftStructureMap m n t (X.base n) = (X.shift m).base n := by
  have hc : ∀ {a b : ℕ} (h : a = b), X.levelCast h (X.base a) = X.base b := by rintro a b rfl; rfl
  show X.levelCast _ (X.act _ _ (iterStructureMap X.base X.σ n m (X.base n) t)) = X.base (m + n)
  rw [iterStructureMap_base, X.act_base, hc]

/-- Characterisation: `(t, y) ↦ λ⁽ᵐ⁾(t, y)` is k-continuous on `Sᵐ × Yₙ`, so (with
`shiftStructureMap_infty`, `shiftStructureMap_base`) a based map `Sᵐ ∧ Yₙ → Y_{m+n}` in compactly
generated spaces.
Catalogue: ht-not-iterated-shift-structure-map-y-m. -/
theorem shiftStructureMap_kcont (X : SymmetricSpectrum.{u}) (m n : ℕ) :
    KContinuous.{u} fun p : sphere m × X.X n => X.shiftStructureMap m n p.1 p.2 := by
  intro K g
  exact (X.shuffleHomeo n m).continuous.comp (iterStructureMap_kcont X n m (i := K)
    ⟨fun k => ((g k).2, (g k).1), by fun_prop⟩)

/-- Characterisation: `λ⁽ᵐ⁾` is `Σm × Σn`-equivariant, `λ⁽ᵐ⁾(τ · t, γ · y) = (τ + γ) · λ⁽ᵐ⁾(t, y)`
with `τ + γ = blockSum m n (τ, γ)`: `Σn` through `(shᵐY).act` (`1 + γ`), `Σm` through `shiftAct`
(`τ + 1`) against `sphereAct`. The shuffle identity `(τ + γ) ∘ χ_{n,m} = χ_{n,m} ∘ (γ + τ)` is
what is tested. The statement is written with `X.act (m + n) (blockSum m n (τ, γ))`; it names
neither `shiftAct` nor `(X.shift m).act`; the form through them is
`shiftStructureMap_equivariant_shiftAct`, next below.
Catalogue: ht-not-iterated-shift-structure-map-y-m. -/
theorem shiftStructureMap_equivariant (X : SymmetricSpectrum.{u}) (m n : ℕ)
    (τ : Equiv.Perm (Fin m)) (γ : Equiv.Perm (Fin n)) (t : sphere m) (y : X.X n) :
    X.shiftStructureMap m n (sphereAct m τ t) (X.act n γ y) =
      X.act (m + n) (blockSum m n (τ, γ)) (X.shiftStructureMap m n t y) := by
  show X.levelCast (Nat.add_comm n m) (X.act (n + m) (blockShuffle n m)
      (iterStructureMap X.base X.σ n m (X.act n γ y) (sphereAct m τ t))) =
    X.act (m + n) (blockSum m n (τ, γ)) (X.levelCast (Nat.add_comm n m)
      (X.act (n + m) (blockShuffle n m) (iterStructureMap X.base X.σ n m y t)))
  rw [X.equivariant, act_levelCast_act X (Nat.add_comm n m) (blockShuffle n m)
    (blockShuffle n m * blockSum n m (γ, τ)) _ ?_, map_mul]
  · rfl
  intro i
  refine Fin.addCases (fun j => ?_) (fun l => ?_) i
  · rw [show Fin.cast (Nat.add_comm n m) (blockShuffle n m (Fin.castAdd m j)) =
        Fin.natAdd m j from Fin.ext (by rw [Fin.val_cast, blockShuffle_castAdd_val,
          Fin.val_natAdd]),
      blockSum_natAdd, Fin.val_natAdd, Equiv.Perm.mul_apply, blockSum_castAdd,
      blockShuffle_castAdd_val]
  · rw [show Fin.cast (Nat.add_comm n m) (blockShuffle n m (Fin.natAdd n l)) =
        Fin.castAdd n l from Fin.ext (by rw [Fin.val_cast, blockShuffle_natAdd_val,
          Fin.val_castAdd]),
      blockSum_castAdd, Fin.val_castAdd, Equiv.Perm.mul_apply, blockSum_natAdd,
      blockShuffle_natAdd_val]

/-- Characterisation: `λ⁽ᵐ⁾` is `Σm × Σn`-equivariant through the module's own actions,
`λ⁽ᵐ⁾(τ · t, γ · y) = shiftAct τ ((shᵐY).act γ (λ⁽ᵐ⁾(t, y)))`: `Σn` through the action of
`shᵐY`, `Σm` through `shiftAct`, against `sphereAct`. The form of
`shiftStructureMap_equivariant` through `shiftAct` and `(X.shift m).act`, which that statement does not
name.
Catalogue: ht-not-iterated-shift-structure-map-y-m. -/
theorem shiftStructureMap_equivariant_shiftAct (X : SymmetricSpectrum.{u}) (m n : ℕ)
    (τ : Equiv.Perm (Fin m)) (γ : Equiv.Perm (Fin n)) (t : sphere m) (y : X.X n) :
    X.shiftStructureMap m n (sphereAct m τ t) (X.act n γ y) =
      X.shiftAct m τ n ((X.shift m).act n γ (X.shiftStructureMap m n t y)) := by
  have key : ∀ w : X.X (m + n), X.act (m + n) (blockSum m n (τ, γ)) w =
      X.act (m + n) (blockSum m n (τ, 1)) (X.act (m + n) (blockSum m n (1, γ)) w) := fun w => by
    rw [act_act, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  rw [shiftStructureMap_equivariant]
  exact key _

/-- `σᵐ(σ(y, s), t)` is `σ(σᵐ(y, t), s)` with `s` moved in front of the `t` block by
`1 + χ_{m,1}`, read in `X_{n+1+m}`. -/
theorem iterStructureMap_σ (X : SymmetricSpectrum.{u}) (n : ℕ) (y : X.X n) (s : sphere 1) :
    ∀ (m : ℕ) (t : sphere m),
      iterStructureMap X.base X.σ (n + 1) m (X.σ n y s) t =
        X.levelCast (by omega : n + m + 1 = n + 1 + m)
          (X.act (n + m + 1) (blockSum n (m + 1) (1, blockShuffle m 1))
            (X.σ (n + m) (iterStructureMap X.base X.σ n m y t) s))
  | 0, t => by
    have hc : ∀ {a b : ℕ} (h : a = b), X.levelCast h (X.base a) = X.base b := by
      rintro a b rfl; rfl
    have e : blockSum n (0 + 1) (1, blockShuffle 0 1) = 1 := by
      ext i
      simp only [blockSum_val, blockShuffle_one_val, Equiv.Perm.one_apply]
      split_ifs <;> omega
    rw [e, map_one]
    induction t using OnePoint.rec with
    | infty =>
      show X.base (n + 1 + 0) = X.levelCast _ (X.σ n (X.base n) s)
      rw [X.σ_base, hc]
    | coe v => rfl
  | m + 1, t => by
    have hc : ∀ {a b : ℕ} (h : a = b), X.levelCast h (X.base a) = X.base b := by
      rintro a b rfl; rfl
    induction t using OnePoint.rec with
    | infty =>
      show X.base (n + 1 + m + 1) = X.levelCast _ (X.act _ _
        (X.σ (n + m + 1) (X.base (n + m + 1)) s))
      rw [X.σ_base, X.act_base, hc]
    | coe v =>
      show X.σ (n + 1 + m) (iterStructureMap X.base X.σ (n + 1) m (X.σ n y s)
        ((Fin.init v : Fin m → ℝ) : sphere m))
        ((fun _ => v (Fin.last m) : Fin 1 → ℝ) : sphere 1) = _
      rw [iterStructureMap_σ X n y s m, σ_levelCast, σ_act,
        σ_σ_twist X (n + m) _ ((fun _ => v (Fin.last m) : Fin 1 → ℝ) : sphere 1) s,
        ← blockShuffle_step n m, map_mul]
      rfl

/-- Characterisation: `λ⁽ᵐ⁾` commutes with the structure maps,
`σ^{shᵐY}_n(λ⁽ᵐ⁾ₙ(t, y), s) = λ⁽ᵐ⁾_{n+1}(t, σₙ(y, s))`: both put `t` first, then `y`, then
`s`; the shuffle identity `χ_{n+1,m} ∘ (1 + χ_{m,1}) = χ_{n,m} + 1` is what is tested.
Catalogue: ht-not-iterated-shift-structure-map-y-m. -/
theorem shiftStructureMap_σ (X : SymmetricSpectrum.{u}) (m n : ℕ) (t : sphere m) (y : X.X n)
    (s : sphere 1) :
    (X.shift m).σ n (X.shiftStructureMap m n t y) s =
      X.shiftStructureMap m (n + 1) t (X.σ n y s) := by
  show X.σ (m + n) (X.levelCast (Nat.add_comm n m) (X.act (n + m) (blockShuffle n m)
      (iterStructureMap X.base X.σ n m y t))) s =
    X.levelCast (Nat.add_comm (n + 1) m) (X.act (n + 1 + m) (blockShuffle (n + 1) m)
      (iterStructureMap X.base X.σ (n + 1) m (X.σ n y s) t))
  rw [σ_levelCast, σ_act, iterStructureMap_σ,
    act_levelCast_act X _ _ (blockSum (n + m) 1 (blockShuffle n m, 1)) _ ?_, levelCast_levelCast]
  intro i
  simp only [Fin.val_cast, blockShuffle_val, blockSum_val, blockShuffle_one_val,
    Equiv.Perm.one_apply]
  split_ifs <;> omega

/-- `σᵏ` commutes with `X_a = X_b`. -/
theorem iterStructureMap_levelCast (X : SymmetricSpectrum.{u}) {a b : ℕ} (h : a = b) (k : ℕ)
    (w : X.X a) (t : sphere k) :
    iterStructureMap X.base X.σ b k (X.levelCast h w) t =
      X.levelCast (congrArg (· + k) h) (iterStructureMap X.base X.σ a k w t) := by
  subst h; rfl

/-- `X_a = X_b` in `shᵐX` is `X_{m+a} = X_{m+b}`. -/
theorem levelCast_shift (X : SymmetricSpectrum.{u}) (m : ℕ) {a b : ℕ} (h : a = b)
    (w : (X.shift m).X a) : (X.shift m).levelCast h w = X.levelCast (congrArg (m + ·) h) w := by
  subst h; rfl

/-- The iterated structure maps of `shᵐX` are those of `X`, read in `X_{m+(n+k)}`. -/
theorem iterStructureMap_shift (X : SymmetricSpectrum.{u}) (m n : ℕ) :
    ∀ (k : ℕ) (z : X.X (m + n)) (t : sphere k),
      iterStructureMap (X.shift m).base (X.shift m).σ n k z t =
        X.levelCast (Nat.add_assoc m n k) (iterStructureMap X.base X.σ (m + n) k z t)
  | 0, z, t => by cases t <;> rfl
  | k + 1, z, t => by
    have hc : ∀ {a b : ℕ} (h : a = b), X.levelCast h (X.base a) = X.base b := by
      rintro a b rfl; rfl
    induction t using OnePoint.rec with
    | infty => exact (hc _).symm
    | coe v =>
      show X.σ (m + (n + k)) (iterStructureMap (X.shift m).base (X.shift m).σ n k z
        ((Fin.init v : Fin k → ℝ) : sphere k)) ((fun _ => v (Fin.last k) : Fin 1 → ℝ) : sphere 1) =
        _
      rw [iterStructureMap_shift X m n k, σ_levelCast]
      rfl

/-- `σᵏ(σᵐ(y, b), a) = σᵐ⁺ᵏ(y, (b, a))`, read in `X_{n+m+k}`. -/
theorem iterStructureMap_assoc (X : SymmetricSpectrum.{u}) (n m : ℕ) (y : X.X n)
    (tm : sphere m) : ∀ (k : ℕ) (tk : sphere k),
      iterStructureMap X.base X.σ (n + m) k (iterStructureMap X.base X.σ n m y tm) tk =
        X.levelCast (Nat.add_assoc n m k).symm
          (iterStructureMap X.base X.σ n (m + k) y (sphereSmash m k (tm, tk)))
  | 0, tk => by
    have hc : ∀ {a b : ℕ} (h : a = b), X.levelCast h (X.base a) = X.base b := by
      rintro a b rfl; rfl
    induction tm using OnePoint.rec with
    | infty =>
      rw [iterStructureMap_infty]
      show _ = X.levelCast _ (iterStructureMap X.base X.σ n (m + 0) y ∞)
      rw [iterStructureMap_infty, hc]
      cases tk <;> rfl
    | coe b =>
      induction tk using OnePoint.rec with
      | infty =>
        show X.base (n + m + 0) = X.levelCast _ (iterStructureMap X.base X.σ n (m + 0) y ∞)
        rw [iterStructureMap_infty, hc]
      | coe a =>
        rw [sphereSmash_coe]
        show iterStructureMap X.base X.σ n m y (b : sphere m) =
          X.levelCast _ (iterStructureMap X.base X.σ n m y (Fin.append b a : Fin (m + 0) → ℝ))
        rw [show (Fin.append b a : Fin (m + 0) → ℝ) = b from funext fun i => Fin.append_left b a i]
        rfl
  | k + 1, tk => by
    have hc : ∀ {a b : ℕ} (h : a = b), X.levelCast h (X.base a) = X.base b := by
      rintro a b rfl; rfl
    induction tk using OnePoint.rec with
    | infty =>
      have hs : sphereSmash m (k + 1) (tm, ∞) = ∞ := by cases tm <;> rfl
      rw [hs, iterStructureMap_infty, iterStructureMap_infty, hc]
    | coe v =>
      show X.σ (n + m + k) (iterStructureMap X.base X.σ (n + m) k
        (iterStructureMap X.base X.σ n m y tm) ((Fin.init v : Fin k → ℝ) : sphere k))
          ((fun _ => v (Fin.last k) : Fin 1 → ℝ) : sphere 1) = _
      rw [iterStructureMap_assoc X n m y tm k, σ_levelCast]
      induction tm using OnePoint.rec with
      | infty =>
        show X.levelCast _ (X.σ (n + (m + k)) (iterStructureMap X.base X.σ n (m + k) y ∞) _) =
          X.levelCast _ (iterStructureMap X.base X.σ n (m + (k + 1)) y ∞)
        rw [iterStructureMap_infty, iterStructureMap_infty, X.σ_base, hc, hc]
      | coe b =>
        rw [sphereSmash_coe, sphereSmash_coe]
        show _ = X.levelCast _ (X.σ (n + (m + k)) (iterStructureMap X.base X.σ n (m + k) y
          ((Fin.init (Fin.append b v : Fin (m + (k + 1)) → ℝ) : Fin (m + k) → ℝ) :
            sphere (m + k))) ((fun _ => Fin.append b v (Fin.last (m + k)) : Fin 1 → ℝ) :
              sphere 1))
        rw [init_append, show Fin.append b v (Fin.last (m + k)) = v (Fin.last k) from
          Fin.append_right b v (Fin.last k)]

/-- Acting after `X_a = X_b` is acting, by the transported permutation, before it. -/
theorem act_levelCast (X : SymmetricSpectrum.{u}) {a b : ℕ} (h : a = b) (g : Equiv.Perm (Fin b))
    (w : X.X a) : X.act b g (X.levelCast h w) =
      X.levelCast h (X.act a (((finCongr h).trans g).trans (finCongr h).symm) w) := by
  subst h
  rw [show ((finCongr (rfl : a = a)).trans g).trans (finCongr rfl).symm = g from
    Equiv.ext fun _ => rfl]
  rfl

/-- The `Σ_{n}`-action of `shᵐX` is through `1 + γ`. -/
theorem act_shift (X : SymmetricSpectrum.{u}) (m n : ℕ) (g : Equiv.Perm (Fin n))
    (w : (X.shift m).X n) : (X.shift m).act n g w = X.act (m + n) (blockSum m n (1, g)) w :=
  rfl

/-- `X_a = X_b` after actions that agree. -/
theorem levelCast_act_congr (X : SymmetricSpectrum.{u}) {a b : ℕ} (h₁ h₂ : a = b)
    (g₁ g₂ : Equiv.Perm (Fin a)) (hg : ∀ i, (g₁ i : ℕ) = g₂ i) (z : X.X a) :
    X.levelCast h₁ (X.act a g₁ z) = X.levelCast h₂ (X.act a g₂ z) := by
  obtain rfl : g₁ = g₂ := Equiv.ext fun i => Fin.ext (hg i)
  rfl

/-- Characterisation: the coherence square of (3.39) on level components,
`λ⁽ᵏ⁾_{shᵐY}(t_k, λ⁽ᵐ⁾(t_m, y)) = λ⁽ᵐ⁺ᵏ⁾((χ_{k,m} ∧ Id)(t_k ∧ t_m), y)` in
`(shᵏ(shᵐY))ₙ = X_{m+(k+n)} = X_{(m+k)+n}`: `(χ_{k,m} ∧ Id)(t_k ∧ t_m)` is the point
`sphereSmash m k (t_m, t_k)` of `Sᵐ⁺ᵏ` (the `Sᵐ` coordinates first). Both sides place `t_m`, then
`t_k`, then `y`.
Catalogue: ht-not-iterated-shift-structure-map-y-m. -/
theorem shiftStructureMap_coherence (X : SymmetricSpectrum.{u}) (k m n : ℕ) (tk : sphere k)
    (tm : sphere m) (y : X.X n) :
    (X.shift m).shiftStructureMap k n tk (X.shiftStructureMap m n tm y) =
      X.levelCast (Nat.add_assoc m k n)
        (X.shiftStructureMap (m + k) n (sphereSmash m k (tm, tk)) y) := by
  show (X.shift m).levelCast (Nat.add_comm n k) (X.act (m + (n + k))
      (blockSum m (n + k) (1, blockShuffle n k))
      (iterStructureMap (X.shift m).base (X.shift m).σ n k (X.levelCast (Nat.add_comm n m)
        (X.act (n + m) (blockShuffle n m) (iterStructureMap X.base X.σ n m y tm))) tk)) =
    X.levelCast (Nat.add_assoc m k n) (X.levelCast (Nat.add_comm n (m + k))
      (X.act (n + (m + k)) (blockShuffle n (m + k))
        (iterStructureMap X.base X.σ n (m + k) y (sphereSmash m k (tm, tk)))))
  erw [levelCast_shift, iterStructureMap_shift, iterStructureMap_levelCast, iterStructureMap_act,
    iterStructureMap_assoc, act_levelCast, levelCast_levelCast, levelCast_levelCast,
    act_levelCast, levelCast_levelCast, act_act, act_levelCast, levelCast_levelCast]
  refine levelCast_act_congr X _ _ _ _ (fun i => ?_) _
  simp only [Equiv.Perm.mul_apply, Equiv.trans_apply, finCongr_apply, finCongr_symm,
    Fin.val_cast, blockSum_val, blockShuffle_val, Equiv.Perm.one_apply]
  split_ifs <;> omega

/-- Degenerate: `λₙ(t, *) = *` (with `suspensionToShift_infty`, `λₙ` descends to `S¹ ∧ Xₙ`).
Catalogue: ht-con-map-from-suspension-to-shift. -/
theorem suspensionToShift_base (X : SymmetricSpectrum.{u}) (n : ℕ) (t : sphere 1) :
    X.suspensionToShift n t (X.base n) = (X.shift 1).base n := by
  have hc : ∀ {a b : ℕ} (h : a = b), X.levelCast h (X.base a) = X.base b := by rintro a b rfl; rfl
  show X.levelCast _ (X.act _ _ (X.σ n (X.base n) t)) = X.base (1 + n)
  rw [X.σ_base, X.act_base, hc]

/-- Characterisation: `(t, x) ↦ λₙ(t, x)` is k-continuous on `S¹ × Xₙ`, so a based map
`S¹ ∧ Xₙ → X_{1+n}` in compactly generated spaces.
Catalogue: ht-con-map-from-suspension-to-shift. -/
theorem suspensionToShift_kcont (X : SymmetricSpectrum.{u}) (n : ℕ) :
    KContinuous.{u} fun p : sphere 1 × X.X n => X.suspensionToShift n p.1 p.2 := by
  intro K g
  exact (X.shuffleHomeo n 1).continuous.comp (X.kcont_σ n (i := K)
    ⟨fun k => ((g k).2, (g k).1),
      (continuous_snd.comp g.continuous).prodMk (continuous_fst.comp g.continuous)⟩)

/-- Characterisation: `λₙ(t, γ · x) = (1 + γ) · λₙ(t, x)`, `1 + γ = blockSum 1 n (1, γ)` the
`Σn`-action of `sh X`.
Catalogue: ht-con-map-from-suspension-to-shift. -/
theorem suspensionToShift_act (X : SymmetricSpectrum.{u}) (n : ℕ) (t : sphere 1)
    (γ : Equiv.Perm (Fin n)) (x : X.X n) :
    X.suspensionToShift n t (X.act n γ x) = (X.shift 1).act n γ (X.suspensionToShift n t x) := by
  have h1 : sphereAct 1 1 t = t := by rw [map_one]; rfl
  have h := shiftStructureMap_equivariant X 1 n 1 γ t x
  rw [h1, shiftStructureMap_one, shiftStructureMap_one] at h
  exact h

/-- Characterisation: `λ` commutes with the structure maps,
`σ^{sh X}_n(λₙ(t, x), s) = λ_{n+1}(t, σₙ(x, s))`: both put `t` first, then `x`, then `s`; the
identity `χ_{n,1} + 1 = χ_{n+1,1} ∘ (1 + χ_{1,1})` is what is tested.
Catalogue: ht-con-map-from-suspension-to-shift. -/
theorem suspensionToShift_σ (X : SymmetricSpectrum.{u}) (n : ℕ) (t s : sphere 1) (x : X.X n) :
    (X.shift 1).σ n (X.suspensionToShift n t x) s =
      X.suspensionToShift (n + 1) t (X.σ n x s) := by
  show X.σ (1 + n) (X.levelCast (Nat.add_comm n 1) (X.act (n + 1) (blockShuffle n 1)
      (X.σ n x t))) s = X.levelCast (Nat.add_comm (n + 1) 1)
        (X.act (n + 1 + 1) (blockShuffle (n + 1) 1) (X.σ (n + 1) (X.σ n x s) t))
  rw [σ_levelCast, σ_act, σ_σ_twist X n x t s, blockShuffle_add_one, map_mul]
  rfl

/-- Characterisation: `λ` is natural in `X`: a family of level maps commuting with the
`Σn`-actions and the structure maps commutes with `λ` (morphisms of symmetric spectra of spaces
are not in the imports; continuity plays no part here).
Catalogue: ht-con-map-from-suspension-to-shift. -/
theorem suspensionToShift_natural (X Y : SymmetricSpectrum.{u}) (f : ∀ n, X.X n → Y.X n)
    (hact : ∀ n γ x, f n (X.act n γ x) = Y.act n γ (f n x))
    (hσ : ∀ n x t, f (n + 1) (X.σ n x t) = Y.σ n (f n x) t) (n : ℕ) (t : sphere 1)
    (x : X.X n) : f (1 + n) (X.suspensionToShift n t x) = Y.suspensionToShift n t (f n x) := by
  have hL : ∀ {a b : ℕ} (h : a = b) (z : X.X a), f b (X.levelCast h z) = Y.levelCast h (f a z) := by
    rintro a b rfl z; rfl
  show f (1 + n) (X.levelCast _ (X.act (n + 1) _ (X.σ n x t))) =
    Y.levelCast _ (Y.act (n + 1) _ (Y.σ n (f n x) t))
  rw [hL, hact, hσ]

/-- Characterisation: the shuffle of `λ` acts by the printed cycle `(1, …, n+1) = finRotate (n+1)`
on `X_{n+1}`, then `X_{n+1} = X_{1+n}`. Catches the shuffle in the opposite direction.
Catalogue: ht-con-map-from-suspension-to-shift. -/
theorem shuffleHomeo_one_eq_finRotate (X : SymmetricSpectrum.{u}) (n : ℕ) (x : X.X (n + 1)) :
    X.shuffleHomeo n 1 x =
      X.levelCast (Nat.add_comm n 1) (X.act (n + 1) (finRotate (n + 1)) x) := by
  rw [← blockShuffle_one_eq_finRotate]
  rfl

end SymmetricSpectrum.ShiftSanity

end
