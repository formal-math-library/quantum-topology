import Canon.AlgebraicGeometry.AffineGrassmannian.Definition
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section

open WithConv HopfAlgebra AlgebraicGeometry AlgebraicGeometry.AffineGrassmannian Topology

namespace AffineGrassmannianDefinitionSanity

section Gm

variable (k : Type*) [CommRing k]

/-- `k[[t]]` as a `k`-subalgebra of `k((t))`. -/
abbrev arcs : Subalgebra k (LaurentSeries k) := (LaurentSeries.ofPowerSeriesAlgHom k k).range

/-- The point `t ∈ 𝔾_m(k((t)))` (the identity cocharacter). -/
abbrev tPoint : LoopGroup k (LaurentPolynomial k) k :=
  tPow k (LaurentPolynomial k) (BialgHom.id k _)

/-- The point `t` sends the coordinate `T` to the Laurent series `t`. -/
theorem tPoint_T : (tPoint k : WithConv (LaurentPolynomial k →ₐ[k] LaurentSeries k)).ofConv
    (LaurentPolynomial.T 1) = HahnSeries.single 1 1 := by
  change LaurentPolynomial.toLaurentSeriesAlgHom k (LaurentPolynomial.T 1) = _
  rw [LaurentPolynomial.toLaurentSeriesAlgHom, LaurentPolynomial.T, AddMonoidAlgebra.lift_single]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [Algebra.smul_def, map_one, one_mul]

theorem tPoint_not_mem [Nontrivial k] {A : Type*} [CommRing A] [Algebra k A]
    (ι : A →ₐ[k] LaurentSeries k) (hι : ∀ a, ι a ∈ arcs k) :
    tPoint k ∉ (pointsMap k (LaurentPolynomial k) ι).range := by
  rintro ⟨g, hg⟩
  let φ : LaurentPolynomial k →ₐ[k] A := (g : WithConv (LaurentPolynomial k →ₐ[k] A)).ofConv
  have h1 : ι (φ (LaurentPolynomial.T 1)) = HahnSeries.single 1 1 := by
    rw [← tPoint_T k, ← hg]; rfl
  obtain ⟨p, hp⟩ := hι (φ (LaurentPolynomial.T 1))
  obtain ⟨q, hq⟩ := hι (φ (LaurentPolynomial.T (-1)))
  replace hp : LaurentSeries.ofPowerSeriesAlgHom k k p = ι (φ (LaurentPolynomial.T 1)) := hp
  replace hq : LaurentSeries.ofPowerSeriesAlgHom k k q = ι (φ (LaurentPolynomial.T (-1))) := hq
  have hpq : p * q = 1 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    change LaurentSeries.ofPowerSeriesAlgHom k k (p * q) = LaurentSeries.ofPowerSeriesAlgHom k k 1
    rw [map_mul, map_one, hp, hq, ← map_mul, ← map_mul, ← LaurentPolynomial.T_add]
    simp
  have hp0 : PowerSeries.constantCoeff p = 0 := by
    have h0 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) p 0
    rw [Nat.cast_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
    rw [← h0]
    change (LaurentSeries.ofPowerSeriesAlgHom k k p).coeff 0 = 0
    rw [hp, h1]
    exact HahnSeries.coeff_single_of_ne (by decide)
  have := congrArg PowerSeries.constantCoeff hpq
  simp [hp0] at this

/-- Test (`rt-def-affine-grassmannian`): for `G = 𝔾_m` at `O_x = k[[t]] ⊆ K_x = k((t))`, the
class of `t` is not the base point (`K_x^×/O_x^× ≅ ℤ` via the valuation, `v(t) = 1`). -/
theorem atPoint_gm_t_ne [Nontrivial k] :
    (QuotientGroup.mk (tPoint k) : atPoint k (LaurentPolynomial k) (arcs k)) ≠
      QuotientGroup.mk 1 := by
  intro h
  have h' := QuotientGroup.eq.mp h
  rw [mul_one] at h'
  exact tPoint_not_mem k (arcs k).val (fun a => a.2) (inv_mem_iff.mp h')

/-- Test (`rt-def-affine-grassmannian-5`): in `Gr_{GL₁}(k) = k((t))^×/k[[t]]^×` the class of `t`
is not the base point. -/
theorem affineGrassmannian_gm_t_ne [Nontrivial k] :
    (QuotientGroup.mk (tPoint k) : AffineGrassmannian k (LaurentPolynomial k) k) ≠
      QuotientGroup.mk 1 := by
  intro h
  have h' := QuotientGroup.eq.mp h
  rw [mul_one] at h'
  exact tPoint_not_mem k (LaurentSeries.ofPowerSeriesAlgHom k k) (fun a => ⟨a, rfl⟩)
    (inv_mem_iff.mp h')

end Gm

section General

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]

/-- Degenerate: with `O_x = K_x` the affine Grassmannian at the point is a single point. -/
theorem atPoint_top_subsingleton {K : Type*} [CommRing K] [Algebra k K] :
    Subsingleton (atPoint k H (⊤ : Subalgebra k K)) := by
  have key : ∀ g : Points k H K, g ∈ (pointsMap k H (⊤ : Subalgebra k K).val).range := fun g =>
    ⟨pointsMap k H (Subalgebra.topEquiv.symm : K ≃ₐ[k] (⊤ : Subalgebra k K)).toAlgHom g,
      Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h => by
        change (((Subalgebra.topEquiv.symm ((g : WithConv (H →ₐ[k] K)).ofConv h)) :
          (⊤ : Subalgebra k K)) : K) = _
        simp))⟩
  refine ⟨fun x y => ?_⟩
  induction x using QuotientGroup.induction_on
  induction y using QuotientGroup.induction_on
  exact QuotientGroup.eq.mpr (key _)

/-- Degenerate: for `U = 1`, `I₀` is the first congruence subgroup `ker(G(O) → G(k))`. -/
theorem proUnipotentIwahori_bot :
    ArcGroup.proUnipotentIwahori k H ⊥ = (ArcGroup.reduction k H).ker :=
  MonoidHom.comap_bot _

/-- For `U = G(k)`, `I₀` is all of `G(O)`. -/
theorem proUnipotentIwahori_top : ArcGroup.proUnipotentIwahori k H ⊤ = ⊤ :=
  Subgroup.comap_top _

/-- Agreement: `I₀` is Basic's `parahoricSubgroup` at `U`. -/
theorem proUnipotentIwahori_eq_parahoricSubgroup (U : Subgroup (Points k H k)) :
    ArcGroup.proUnipotentIwahori k H U = parahoricSubgroup k H U :=
  rfl

/-- Agreement: `F̃ℓ` is Basic's `PartialAffineFlag` at `U`. -/
theorem extendedAffineFlag_eq_partialAffineFlag (U : Subgroup (Points k H k)) :
    ExtendedAffineFlag k H U = PartialAffineFlag k H U :=
  rfl

/-- Agreement: for `U = G(k)`, `F̃ℓ` is the affine Grassmannian `G(F)/G(O)`. -/
theorem extendedAffineFlag_top :
    Nonempty (ExtendedAffineFlag k H ⊤ ≃ AffineGrassmannian k H k) :=
  ⟨Subgroup.quotientEquivOfEq (by
    rw [← proUnipotentIwahori_eq_parahoricSubgroup, proUnipotentIwahori_top,
      ← MonoidHom.range_eq_map])⟩

end General

section Loops

open Matrix.specialOrthogonalGroup

variable {n : ℕ}

/-- Non-instance: a constant loop at `g ≠ 1` is not based, so not in `ΩK`. -/
theorem const_not_mem_basedPolynomialLoopGroup
    (K : Subgroup (Matrix.specialOrthogonalGroup (Fin n) ℝ))
    (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (hg : g ≠ 1) :
    (fun _ => g) ∉ basedPolynomialLoopGroup K := fun h => hg h.1

/-- Degenerate: the based loop group of the trivial group is trivial. -/
theorem basedPolynomialLoopGroup_bot :
    basedPolynomialLoopGroup (⊥ : Subgroup (Matrix.specialOrthogonalGroup (Fin n) ℝ)) = ⊥ := by
  ext γ
  rw [Subgroup.mem_bot]
  exact ⟨fun h => funext fun z => Subgroup.mem_bot.mp (h.2.1 z), fun h => h ▸ one_mem _⟩

/-- Agreement: `m` is Mathlib's multiplication transported along `e` (`Equiv.mul`), in the same
order. -/
theorem loopMul_eq_equivMul (H : Type*) [CommRing H] [HopfAlgebra ℂ H]
    (K : Subgroup (Matrix.specialOrthogonalGroup (Fin n) ℝ))
    (e : AffineGrassmannian ℂ H ℂ ≃ basedPolynomialLoopGroup K) (x y : AffineGrassmannian ℂ H ℂ) :
    loopMul H K e x y = (letI := e.mul; x * y) :=
  rfl

/-- The point corresponding to the constant loop `1` is a left unit for `m`. -/
theorem loopMul_one_left (H : Type*) [CommRing H] [HopfAlgebra ℂ H]
    (K : Subgroup (Matrix.specialOrthogonalGroup (Fin n) ℝ))
    (e : AffineGrassmannian ℂ H ℂ ≃ basedPolynomialLoopGroup K) (x : AffineGrassmannian ℂ H ℂ) :
    loopMul H K e (e.symm 1) x = x := by
  change e.symm (e (e.symm 1) * e x) = x
  simp only [Equiv.apply_symm_apply, one_mul, Equiv.symm_apply_apply]

/-- Order: `e` carries `m(x, y)` to the loop product `e(x) · e(y)`, in this order (false for
`m(x, y) = e⁻¹(e(y) e(x))` once `ΩK` is noncommutative). -/
theorem loopMul_apply_equiv (H : Type*) [CommRing H] [HopfAlgebra ℂ H]
    (K : Subgroup (Matrix.specialOrthogonalGroup (Fin n) ℝ))
    (e : AffineGrassmannian ℂ H ℂ ≃ basedPolynomialLoopGroup K) (x y : AffineGrassmannian ℂ H ℂ) :
    e (loopMul H K e x y) = e x * e y := by
  change e (e.symm (e x * e y)) = e x * e y
  exact e.apply_symm_apply _

/-- `m` is associative. -/
theorem loopMul_assoc (H : Type*) [CommRing H] [HopfAlgebra ℂ H]
    (K : Subgroup (Matrix.specialOrthogonalGroup (Fin n) ℝ))
    (e : AffineGrassmannian ℂ H ℂ ≃ basedPolynomialLoopGroup K)
    (x y z : AffineGrassmannian ℂ H ℂ) :
    loopMul H K e (loopMul H K e x y) z = loopMul H K e x (loopMul H K e y z) := by
  apply e.injective
  simp only [loopMul_apply_equiv, mul_assoc]

/-- The rotation matrix `[[Re z, -Im z], [Im z, Re z]]` of `z ∈ S¹`. -/
def rotMatrix (z : Circle) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re]

/-- The rotation matrix lies in `SO(2)`. -/
theorem rotMatrix_mem (z : Circle) : rotMatrix z ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  have h : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [rotMatrix, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.transpose_apply, Fin.sum_univ_two, mul_neg, neg_mul, neg_neg,
        ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_eq,
        Matrix.one_apply_ne] <;>
      linarith
  · simp only [rotMatrix, Matrix.det_fin_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, neg_mul, sub_neg_eq_add]
    linarith

/-- The rotation loop `z ↦ [[Re z, -Im z], [Im z, Re z]]` of `SO(2)`. -/
def rotLoop (z : Circle) : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  ⟨rotMatrix z, rotMatrix_mem z⟩

/-- A monomial `a T^n` evaluates at `z ∈ S¹` to `a z^n`. -/
theorem eval₂_toUnits_C_mul_T (z : Circle) (n : ℤ) (a : ℂ) :
    LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits z)
      (LaurentPolynomial.C a * LaurentPolynomial.T n) = a * (z : ℂ) ^ n := by
  rw [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val]
  rfl

/-- A Laurent polynomial evaluated on `S¹` is continuous in `z`. -/
theorem continuous_eval₂_toUnits (p : LaurentPolynomial ℂ) :
    Continuous fun z : Circle => LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits z) p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | C_mul_T n a =>
    simp only [eval₂_toUnits_C_mul_T]
    exact continuous_const.mul
      (continuous_subtype_val.zpow₀ n fun z => Or.inl (Circle.coe_ne_zero z))

/-- Instance needing negative powers: the rotation loop lies in `Ω SO(2)`; its entries are
`Re z = (z + z⁻¹)/2` and `Im z = (z - z⁻¹)/(2i)`, Laurent but not polynomial in `z`. -/
theorem rotLoop_mem_basedPolynomialLoopGroup : rotLoop ∈ basedPolynomialLoopGroup ⊤ := by
  refine ⟨?_, fun _ => Subgroup.mem_top _, fun i j => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [rotLoop, rotMatrix, Circle.coe_one, Complex.one_re, Complex.one_im, neg_zero,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, OneMemClass.coe_one,
        Nat.reduceAdd, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_eq,
        Matrix.one_apply_ne]
  · have hre : ∀ z : Circle, (((z : ℂ).re : ℝ) : ℂ) =
        LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits z)
          (LaurentPolynomial.C (1 / 2) * LaurentPolynomial.T 1 +
            LaurentPolynomial.C (1 / 2) * LaurentPolynomial.T (-1)) := fun z => by
      rw [map_add, eval₂_toUnits_C_mul_T, eval₂_toUnits_C_mul_T, Complex.re_eq_add_conj,
        ← Circle.coe_inv_eq_conj]
      simp only [Circle.coe_inv, zpow_one, zpow_neg]
      ring
    have him : ∀ z : Circle, (((z : ℂ).im : ℝ) : ℂ) =
        LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits z)
          (LaurentPolynomial.C (1 / (2 * Complex.I)) * LaurentPolynomial.T 1 +
            LaurentPolynomial.C (-1 / (2 * Complex.I)) * LaurentPolynomial.T (-1)) := fun z => by
      rw [map_add, eval₂_toUnits_C_mul_T, eval₂_toUnits_C_mul_T, Complex.im_eq_sub_conj,
        ← Circle.coe_inv_eq_conj]
      simp only [Circle.coe_inv, zpow_one, zpow_neg]
      ring
    fin_cases i <;> fin_cases j
    · exact ⟨_, hre⟩
    · exact ⟨-_, fun z => by
        rw [map_neg, ← him z]
        simp only [rotLoop, rotMatrix, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
          Complex.ofReal_neg]⟩
    · exact ⟨_, him⟩
    · exact ⟨_, hre⟩

/-- `-1 ∈ SO(2)`. -/
def negOneSO : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  ⟨-1, by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · simp only [Matrix.transpose_neg, Matrix.transpose_one, mul_neg, mul_one, neg_neg]
    · simp only [Matrix.det_neg, Fintype.card_fin, even_two, Even.neg_pow, one_pow,
        Matrix.det_one, mul_one]⟩

open scoped Classical in
/-- The based loop of `SO(2)` equal to `1` except at `z = -1`, where it is `-1`. -/
def jumpLoop (z : Circle) : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  if z = -1 then negOneSO else 1

/-- `jumpLoop` is based. -/
theorem jumpLoop_one : jumpLoop 1 = 1 := by
  rw [jumpLoop, if_neg (Circle.neg_ne_self 1).symm]

/-- Non-instance: a based loop with values in `K = SO(2)` whose entry is not a Laurent polynomial
on `S¹` (it jumps at `z = -1`) is not in `ΩK`. -/
theorem jumpLoop_not_mem_basedPolynomialLoopGroup : jumpLoop ∉ basedPolynomialLoopGroup ⊤ := by
  rintro ⟨-, -, h⟩
  obtain ⟨p, hp⟩ := h 0 0
  set g : Circle → ℝ := fun z =>
    (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits z) p).re with hg
  have hgc : Continuous g := Complex.continuous_re.comp (continuous_eval₂_toUnits p)
  have hval : ∀ z, g z = ((jumpLoop z : Matrix (Fin 2) (Fin 2) ℝ) 0 0) := fun z => by
    rw [hg]; dsimp only; rw [← hp z, Complex.ofReal_re]
  have h1 : g 1 = 1 := by rw [hval, jumpLoop_one]; rfl
  have hm1 : g (-1) = -1 := by
    rw [hval, jumpLoop, if_pos rfl]
    simp only [negOneSO, Fin.isValue, Matrix.neg_apply, Matrix.one_apply_eq]
  obtain ⟨z, hz⟩ := intermediate_value_univ (-1) 1 hgc
    (show (0 : ℝ) ∈ Set.Icc (g (-1)) (g 1) by rw [h1, hm1]; norm_num)
  rw [hval, jumpLoop] at hz
  split_ifs at hz
  · simp only [negOneSO, Fin.isValue, Matrix.neg_apply, Matrix.one_apply_eq, neg_eq_zero,
      one_ne_zero] at hz
  · simp only [Fin.isValue, OneMemClass.coe_one, Matrix.one_apply_eq, one_ne_zero] at hz

end Loops

section Topology

/-- Every piece `X_i → α` of the exhaustion is continuous for the direct-limit topology. -/
theorem continuous_val_directLimit {α : Type*} (X : ℕ → Set α) (τ : ∀ i, TopologicalSpace (X i))
    (i : ℕ) : @Continuous (X i) α (τ i) (TopologicalSpace.directLimit X τ) Subtype.val :=
  continuous_iff_coinduced_le.2 (le_iSup (fun i => TopologicalSpace.coinduced Subtype.val (τ i)) i)

/-- The exhaustion `{true} ⊆ Bool ⊆ Bool ⊆ ⋯`. -/
def boolExhaustion : ℕ → Set Bool := fun n => if n = 0 then {true} else Set.univ

/-- With indiscrete pieces `{true} ⊆ Bool ⊆ ⋯`, `{true}` is not open in the direct limit (it is open
in the first piece, but not in the second). -/
theorem directLimit_bool_not_isOpen :
    ¬ IsOpen[TopologicalSpace.directLimit boolExhaustion fun _ => ⊤] {true} := by
  unfold TopologicalSpace.directLimit
  rw [isOpen_iSup_iff]
  intro h
  have h1 := h 1
  rw [isOpen_coinduced, TopologicalSpace.isOpen_top_iff] at h1
  have ht : true ∈ boolExhaustion 1 := by simp [boolExhaustion]
  have hf : false ∈ boolExhaustion 1 := by simp [boolExhaustion]
  rcases h1 with h1 | h1
  · exact (Set.ext_iff.mp h1 ⟨true, ht⟩).mp rfl
  · exact Bool.false_ne_true ((Set.ext_iff.mp h1 ⟨false, hf⟩).mpr (Set.mem_univ _))

end Topology

section Completion

variable {L M : Type*} [Group L] [MulAction L M] (Lsub : ℕ → Subgroup L) (hL : Antitone Lsub)
  (Mex : ℕ → Set M)

/-- Every point of `M_λ` gives a point of `M̂`. -/
theorem toOrbitTower_mem_completion {x : M} {lam : ℕ} (hx : x ∈ Mex lam) :
    MulAction.toOrbitTower Lsub x ∈ MulAction.completion Lsub hL Mex :=
  Set.mem_iUnion.2 ⟨lam, fun _ _ _ => rfl, fun _ => ⟨x, hx, rfl⟩⟩

/-- Degenerate: for the trivial chain `L_μ = 1`, `M̂_λ` is `M_λ` itself. -/
theorem completionStage_bot (lam : ℕ) :
    MulAction.completionStage (fun _ => (⊥ : Subgroup L)) antitone_const Mex lam =
      MulAction.toOrbitTower (fun _ => (⊥ : Subgroup L)) '' Mex lam := by
  ext x
  constructor
  · rintro ⟨hc, hm⟩
    obtain ⟨y, hy, hy0⟩ := hm 0
    refine ⟨y, hy, funext fun μ => ?_⟩
    obtain ⟨z, -, hz⟩ := hm μ
    have h := hc 0 μ (Nat.zero_le μ)
    rw [← hz, ← hy0] at h
    have h' : (Quotient.mk _ z : MulAction.orbitRel.Quotient (⊥ : Subgroup L) M) =
        Quotient.mk _ y := h
    obtain ⟨g, hg⟩ := Quotient.exact h'
    have hzy : z = y := by rw [← hg, Subsingleton.elim g 1]; exact one_smul _ _
    rw [← hz, hzy]
    rfl
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun _ _ _ => rfl, fun _ => ⟨y, hy, rfl⟩⟩

/-- Each projection `M̂ → L_μ\M` is continuous. -/
theorem continuous_apply_completionTopology
    (τ : ∀ μ, TopologicalSpace (MulAction.orbitRel.Quotient (Lsub μ) M)) (μ : ℕ) :
    @Continuous _ _ (MulAction.completionTopology Lsub hL Mex τ) (τ μ) (fun x => x μ) := by
  let _ : ∀ μ, TopologicalSpace (MulAction.orbitRel.Quotient (Lsub μ) M) := τ
  refine (@continuous_def _ _ (MulAction.completionTopology Lsub hL Mex τ) (τ μ) _).2
    fun s hs => ?_
  unfold MulAction.completionTopology TopologicalSpace.directLimit
  rw [isOpen_iSup_iff]
  intro lam
  rw [isOpen_coinduced]
  exact (hs.preimage (continuous_apply μ)).preimage continuous_subtype_val

/-- `M → M̂` is continuous for the induced topology. -/
theorem continuous_toOrbitTower
    (τ : ∀ μ, TopologicalSpace (MulAction.orbitRel.Quotient (Lsub μ) M)) :
    @Continuous _ _ (MulAction.inducedTopology Lsub hL Mex τ)
      (MulAction.completionTopology Lsub hL Mex τ) (MulAction.toOrbitTower Lsub) :=
  continuous_induced_dom

/-- With every `τ_μ` indiscrete, an open set of `M̂` meets each stage `M̂_λ` in nothing or all of
it (false for the discrete topology, and for the topology of the first stage alone). -/
theorem completionTopology_top_inter_stage
    (U : Set (∀ μ, MulAction.orbitRel.Quotient (Lsub μ) M))
    (hU : IsOpen[MulAction.completionTopology Lsub hL Mex fun _ => ⊤] U) (lam : ℕ) :
    U ∩ MulAction.completionStage Lsub hL Mex lam = ∅ ∨
      MulAction.completionStage Lsub hL Mex lam ⊆ U := by
  unfold MulAction.completionTopology TopologicalSpace.directLimit at hU
  rw [isOpen_iSup_iff] at hU
  have h := hU lam
  rw [isOpen_coinduced] at h
  have hpi : (@Pi.topologicalSpace ℕ (fun μ => MulAction.orbitRel.Quotient (Lsub μ) M)
      fun _ => ⊤) = ⊤ := by
    simp only [Pi.topologicalSpace, induced_top, iInf_top]
  change IsOpen[TopologicalSpace.induced Subtype.val
    (@Pi.topologicalSpace ℕ (fun μ => MulAction.orbitRel.Quotient (Lsub μ) M) fun _ => ⊤)] _ at h
  rw [hpi, induced_top, TopologicalSpace.isOpen_top_iff] at h
  rcases h with h | h
  · left
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hx hs => (Set.ext_iff.mp h ⟨x, hs⟩).mp hx
  · right
    intro x hs
    exact (Set.ext_iff.mp h ⟨x, hs⟩).mpr (Set.mem_univ _)

/-- Degenerate: for `L` acting on itself with every `L_μ = L`, the induced topology on `M = L` is
indiscrete (so not discrete once `L` is nontrivial). -/
theorem inducedTopology_self_top (Mex : ℕ → Set L)
    (τ : ∀ _ : ℕ, TopologicalSpace (MulAction.orbitRel.Quotient (⊤ : Subgroup L) L)) :
    MulAction.inducedTopology (fun _ => (⊤ : Subgroup L)) antitone_const Mex τ = ⊤ := by
  have h : MulAction.toOrbitTower (fun _ => (⊤ : Subgroup L)) =
      fun _ : L => MulAction.toOrbitTower (fun _ => (⊤ : Subgroup L)) 1 :=
    funext fun x => funext fun _ => Quotient.sound ⟨⟨x, Subgroup.mem_top _⟩, mul_one x⟩
  change (MulAction.completionTopology _ antitone_const Mex τ).induced _ = ⊤
  rw [h]
  exact @induced_const _ _ (MulAction.completionTopology _ antitone_const Mex τ) _

/-- For the trivial chain, with `L_0\M` indiscrete but `L_1\M` discrete, points of `M` are open:
the induced topology sees every stage, not only the first. -/
theorem inducedTopology_bot_isOpen_singleton (x : M) :
    IsOpen[MulAction.inducedTopology (fun _ => (⊥ : Subgroup L)) antitone_const Mex
      (fun μ => if μ = 0 then ⊤ else ⊥)] {x} := by
  have hc := continuous_apply_completionTopology (fun _ => (⊥ : Subgroup L)) antitone_const Mex
    (fun μ => if μ = 0 then ⊤ else ⊥) 1
  have hopen : IsOpen[(⊥ : TopologicalSpace (MulAction.orbitRel.Quotient (⊥ : Subgroup L) M))]
      {Quotient.mk _ x} := trivial
  refine ⟨(fun p => p 1) ⁻¹' {Quotient.mk _ x}, (@continuous_def _ _ _ _ _).1 hc _ hopen, ?_⟩
  ext y
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro h
    have h' : (Quotient.mk _ y : MulAction.orbitRel.Quotient (⊥ : Subgroup L) M) =
        Quotient.mk _ x := h
    obtain ⟨g, hg⟩ := Quotient.exact h'
    rw [← hg, Subsingleton.elim g 1]
    exact one_smul _ _
  · rintro rfl
    rfl

end Completion

end AffineGrassmannianDefinitionSanity
