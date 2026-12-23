import Canon.AlgebraicGeometry.Group.Reductive.AdjointQuotient.Kostant
import Canon.AlgebraicGeometry.Hamiltonian.Slice
import Canon.AlgebraicGeometry.Hamiltonian.SpecialLinear
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.KostantSlice
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SlThreeLie
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SlTwoSlice
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.TranslationFaithful
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Cap
import Canon.Lemmas.Hamiltonian.Level
import Canon.Lemmas.StatementNotions.CotangentNormalForm
import Mathlib.Algebra.Lie.AdjointAction.Derivation
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Tests for Kostant slices and their bundles

The Jordan block of `SL_{m+1}` is principal and its slice is affine of dimension `m`; the member `e`
of any triple is nilpotent.  The dimension of a Kostant slice is the rank.  For `SL₂` the slice is
the line of matrices `(0 1; a 0)`, for `SL₄` it is computed, and `SL₂ × S` and `SL₃ × S` are
Hamiltonian algebras whose moment map is the coadjoint orbit map; the bundle of a slice is unique up
to isomorphism.  The zero section and the whole of `T*G` are not slice bundles.  The torus has no
triple and the triple of the highest root of `SL₃` is not principal.
-/

noncomputable section

namespace HamiltonianSliceSanity

open TensorProduct HopfAlgebra ComplexAlgebraicGroup HamiltonianAlgebra

/-- The standard triple of `SL₂` is principal. -/
theorem isPrincipal_slTwo :
    (IsPrincipalSl2Triple SlTwo.tangentE SlTwo.tangentH SlTwo.tangentF) :=
  ⟨SlTwo.isSl2Triple, SlTwo.finrank_centralizer_e.trans SlTwo.rank_eq_one.symm⟩

/-- Exchanging the nilpotents spoils the signs of the triple. -/
theorem not_isPrincipal_slTwo_swapped :
    ¬ IsPrincipalSl2Triple SlTwo.tangentF SlTwo.tangentH SlTwo.tangentE := fun h ↦ by
  have h1 := congrFun (congrFun (congrArg SlTwo.mat h.1.lie_e_f) 0) 0
  rw [SlTwo.mat_lie, SlTwo.mat_e, SlTwo.mat_f, SlTwo.mat_h] at h1
  norm_num at h1

/-- The torus has no `𝔰𝔩₂`-triple. -/
theorem not_isPrincipal_torus (e h f : HamiltonianWitness.multiplicativeGroup.LieAlg) :
    ¬ IsPrincipalSl2Triple e h f := fun H ↦ H.1.h_ne_zero <| by
  rw [← H.1.lie_e_f]
  refine HamiltonianWitness.tangent_ext ?_
  rw [PointDerivation.toForm_lie, LinearMap.convMul_apply, LinearMap.convMul_apply,
    HamiltonianWitness.comul_character]
  simp [mul_comm]

/-- The triple of the highest root of `SL₃` is not principal, although its member `h`, the diagonal
matrix `(1, 0, -1)`, is regular. -/
theorem exists_not_isPrincipal_slThree :
    ∃ e h f : (specialLinear 3).LieAlg, IsSl2Triple h e f ∧
      Module.finrank ℂ (LinearMap.ker (LieAlgebra.ad ℂ (specialLinear 3).LieAlg h)) =
        LieAlgebra.rank ℂ (specialLinear 3).LieAlg ∧ ¬ IsPrincipalSl2Triple e h f := by
  obtain ⟨e, h, f, ht, hh, hne⟩ := SlThree.exists_isSl2Triple_not_regular
  refine ⟨e, h, f, ht, le_antisymm ?_ ?_, fun H ↦ hne H.2⟩
  · let d : LinearMap.ker (LieAlgebra.ad ℂ SlThree.Lie h) →ₗ[ℂ] Fin 2 → ℂ :=
      { toFun := fun w ↦ ![SlThree.mat w.1 0 0, SlThree.mat w.1 1 1]
        map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }
    refine (LinearMap.finrank_le_finrank_of_injective (f := d) ?_).trans
      ((Module.finrank_fin_fun ℂ).trans (SpecialLinearLie.rank_eq 2).symm).le
    refine (injective_iff_map_eq_zero _).2 fun w hw ↦ Subtype.ext (SlThree.mat_injective ?_)
    have h00 : SlThree.mat w.1 0 0 = 0 := congrFun hw 0
    have h11 : SlThree.mat w.1 1 1 = 0 := congrFun hw 1
    have h22 : SlThree.mat w.1 2 2 = 0 := by
      linear_combination SlThree.trace_mat w.1 - h00 - h11
    ext i j
    have key := SlThree.mat_ad_pow hh 1 w.1 i j
    rw [pow_one, LinearMap.mem_ker.1 w.2, map_zero, Matrix.zero_apply, pow_one] at key
    fin_cases i <;> fin_cases j <;>
      first
        | simpa using h00
        | simpa using h11
        | simpa using h22
        | exact (mul_eq_zero.1 key.symm).resolve_left (by simp <;> norm_num)
  · refine (LieAlgebra.rank_le_finrank_engel ℂ h).trans (Submodule.finrank_mono fun w hw ↦ ?_)
    obtain ⟨n, hn⟩ := (LieSubalgebra.mem_engel_iff ℂ h w).1 hw
    refine LinearMap.mem_ker.2 (SlThree.mat_injective ?_)
    ext i j
    have key := SlThree.mat_ad_pow hh n w i j
    have h1 := SlThree.mat_ad_pow hh 1 w i j
    rw [hn, map_zero, Matrix.zero_apply] at key
    rw [pow_one, pow_one] at h1
    rw [h1, map_zero, Matrix.zero_apply]
    exact (mul_eq_zero.1 key.symm).elim (fun h ↦ by rw [eq_zero_of_pow_eq_zero h, zero_mul])
      fun h ↦ by rw [h, mul_zero]

/-- The member `e` of an `𝔰𝔩₂`-triple is nilpotent. -/
theorem isNilpotent_ad {G : ComplexAlgebraicGroup} {e h f : G.LieAlg} (ht : IsSl2Triple h e f) :
    IsNilpotent (LieAlgebra.ad ℂ G.LieAlg e) := by
  let H : Module.End ℂ G.LieAlg := LieAlgebra.ad ℂ G.LieAlg h
  let E : Module.End ℂ G.LieAlg := LieAlgebra.ad ℂ G.LieAlg e
  let L : Module.End ℂ (Module.End ℂ G.LieAlg) := LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H
  have h1 : H * E = E * H + (2 : ℂ) • E := LinearMap.ext fun v ↦ by
    simp only [H, E, Module.End.mul_apply, LieAlgebra.ad_apply, LinearMap.add_apply,
      LinearMap.smul_apply]
    rw [leibniz_lie h e v, ht.lie_h_e_smul ℂ, smul_lie, add_comm]
  have hk : ∀ k : ℕ, L (E ^ k) = (2 * k : ℂ) • E ^ k := fun k ↦ by
    induction k with
    | zero => simp [L]
    | succ k ih =>
      simp only [L, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        sub_eq_iff_eq_add] at ih ⊢
      rw [pow_succ, ← mul_assoc, ih, add_mul, smul_mul_assoc, mul_assoc (E ^ k) H E, h1, mul_add,
        mul_smul_comm, ← mul_assoc (E ^ k) E H]
      push_cast
      rw [mul_add (2 : ℂ), mul_one, add_smul]
      abel
  by_contra hE
  rw [IsNilpotent, not_exists] at hE
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ (2 * k : ℂ))
    (fun a b hab ↦ ?_) (fun k ↦ ?_) (Module.End.finite_hasEigenvalue L)
  · simpa using hab
  · exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (hk k), hE k⟩

open SpecialLinearLie in
/-- The Jordan block of `SL_{m+1}` is principal and its slice is affine of dimension `m`. -/
theorem exists_isPrincipal_jordan (m : ℕ) (hm : 0 < m) :
    ∃ (e h f : (specialLinear (m + 1)).LieAlg) (hP : IsPrincipalSl2Triple e h f),
      mat e = jordan (m + 1) ∧
      Module.finrank ℂ (slodowySlice hP.1).direction = m := by
  obtain ⟨e, h, f, he, -, -, ht, hreg, hfin⟩ := exists_jordanTriple hm
  refine ⟨e, h, f, ⟨ht, hreg⟩, he, ?_⟩
  rw [slodowySlice, AffineSubspace.direction_mk']
  exact hfin

open SpecialLinearLie in
/-- The slice of the Jordan block of `SL₄`: its upper triangle is the block, its lower one has
the constant diagonals of the centraliser of the partner `(3, 4, 3)` of the block. -/
theorem exists_slodowySlice_slFour :
    ∃ (e h f : (specialLinear 4).LieAlg) (hP : IsPrincipalSl2Triple e h f),
      mat e = !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0] ∧
      ∀ x, x ∈ slodowySlice hP.1 ↔ ∃ a b c : ℂ,
        mat x = !![0, 1, 0, 0; 3 * a, 0, 1, 0; b, 4 * a, 0, 1; c, b, 3 * a, 0] := by
  obtain ⟨e, h, f, he, -, hf, ht, hreg, -⟩ := exists_jordanTriple (m := 3) (by norm_num)
  have he' : mat e = !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0] := by
    rw [he]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jordan]
  have hf' : mat f = !![0, 0, 0, 0; 3, 0, 0, 0; 0, 4, 0, 0; 0, 0, 3, 0] := by
    rw [hf]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lower] <;> norm_num
  refine ⟨e, h, f, ⟨ht, hreg⟩, he', fun x ↦ ?_⟩
  rw [mem_slodowySlice, ← mat_injective.eq_iff, mat_lie, map_sub, hf', he', map_zero, sub_eq_zero]
  constructor
  · intro hc
    have htr := trace_mat x
    have c := congrFun₂ hc
    have h00 := c 0 0
    have h01 := c 0 1
    have h02 := c 0 2
    have h03 := c 0 3
    have h10 := c 1 0
    have h11 := c 1 1
    have h12 := c 1 2
    have h13 := c 1 3
    have h20 := c 2 0
    have h21 := c 2 1
    have h22 := c 2 2
    have h30 := c 3 0
    have h31 := c 3 1
    have h32 := c 3 2
    simp [Matrix.mul_apply, Fin.sum_univ_four]
      at h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h30 h31 h32
    simp [Matrix.trace, Fin.sum_univ_four] at htr
    refine ⟨mat x 1 0 / 3, mat x 2 0, mat x 3 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> grind
  · rintro ⟨a, b, c, hx⟩
    rw [hx]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring

open LieAlgebra LieAlgebra.SpecialLinear in
/-- The slice is that of a homomorphism of `SL₂` whose differential gives the triple. -/
theorem slodowySlice_eq_sl2Homomorphism {G : ComplexAlgebraicGroup} {Γ : Type} [Group Γ]
    {Ad : Representation ℂ Γ G.LieAlg} (ϕ : Sl2Homomorphism ℂ Γ G.LieAlg Ad) {h : G.LieAlg}
    (ht : IsSl2Triple h ϕ.nilpotent (ϕ.diff (single 1 0 one_ne_zero 1))) :
    ComplexAlgebraicGroup.slodowySlice ht = ϕ.slodowySlice :=
  rfl

/-- The Killing form moves exactly the points of the Slodowy slice into the Kostant slice. -/
theorem killingForm_mem_kostantSlice_iff {G : ComplexAlgebraicGroup}
    [LieAlgebra.IsSemisimple ℂ G.LieAlg] {e h f : G.LieAlg} (hP : IsPrincipalSl2Triple e h f)
    (x : G.LieAlg) :
    killingForm ℂ G.LieAlg x ∈ kostantSlice hP ↔ ⁅f, x - e⁆ = 0 := by
  have hinj : Function.Injective (killingForm ℂ G.LieAlg) :=
    LinearMap.ker_eq_bot.1 (LieAlgebra.IsKilling.ker_killingForm_eq_bot ℂ G.LieAlg)
  rw [kostantSlice, Function.Injective.mem_set_image hinj]
  exact mem_slodowySlice hP.1

/-- A multiple of the Killing form moves the slice of `(e, h, f)` to that of `(c e, h, c⁻¹ f)`. -/
theorem smul_kostantSlice {G : ComplexAlgebraicGroup} [LieAlgebra.IsSemisimple ℂ G.LieAlg]
    {e h f : G.LieAlg} (hP : IsPrincipalSl2Triple e h f) {c : ℂ} (hc : c ≠ 0) :
    (c • ·) '' kostantSlice hP = kostantSlice (hP.rescale hc) := by
  ext ν
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨c • x, (mem_slodowySlice _).2 ?_, map_smul _ _ _⟩
    rw [← smul_sub, smul_lie, lie_smul, (mem_slodowySlice hP.1).1 hx, smul_zero, smul_zero]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨_, ⟨c⁻¹ • x, (mem_slodowySlice hP.1).2 ?_, rfl⟩, ?_⟩
    · rw [← (mem_slodowySlice _).1 hx, smul_lie, ← lie_smul, smul_sub, smul_smul,
        inv_mul_cancel₀ hc, one_smul]
    · change c • killingForm ℂ G.LieAlg (c⁻¹ • x) = _
      rw [map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- The Lie algebra of `SL₂` is semisimple. -/
theorem isSemisimple_slTwo : LieAlgebra.IsSemisimple ℂ SlTwo.Lie :=
  SpecialLinearLie.isSemisimple 2

/-- The points of the slice of the standard triple of `SL₂`. -/
theorem mem_slodowySlice_slTwo {x : SlTwo.Lie} :
    x ∈ slodowySlice SlTwo.isSl2Triple ↔ ∃ t : ℂ, x = SlTwo.tangentE + t • SlTwo.tangentF := by
  rw [mem_slodowySlice]
  refine ⟨fun hx ↦ ⟨SlTwo.mat (x - SlTwo.tangentE) 1 0, ?_⟩, ?_⟩
  · rw [← SlTwo.eq_smul_f_of_lie_eq_zero hx, add_sub_cancel]
  · rintro ⟨t, rfl⟩
    rw [add_sub_cancel_left, lie_smul, lie_self, smul_zero]

/-- The slice of `SL₂` is the affine line where `h` vanishes and `f` takes the value four. -/
theorem mem_kostantSlice_slTwo [LieAlgebra.IsSemisimple ℂ SlTwo.Lie]
    (hP : IsPrincipalSl2Triple SlTwo.tangentE SlTwo.tangentH SlTwo.tangentF) :
    ∀ ν, ν ∈ kostantSlice hP ↔
      ν SlTwo.tangentH = 0 ∧ ν SlTwo.tangentF = 4 := by
  intro ν
  refine ⟨?_, fun ⟨h0, h4⟩ ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, rfl⟩ := mem_slodowySlice_slTwo.1 hx
    change SlTwo.sliceForm _ _ = 0 ∧ SlTwo.sliceForm _ _ = 4
    simp [SlTwo.sliceForm_apply, SlTwo.mat_h, SlTwo.mat_f]
  · refine ⟨_, mem_slodowySlice_slTwo.2 ⟨ν SlTwo.tangentE / 4, rfl⟩, LinearMap.ext fun ξ ↦ ?_⟩
    change SlTwo.sliceForm _ ξ = ν ξ
    conv_rhs => rw [SlTwo.eq_combination ξ]
    rw [map_add, map_add, map_smul, map_smul, map_smul, h0, h4, SlTwo.sliceForm_apply]
    simp only [smul_eq_mul]
    ring

/-- The slice of `SL₂` is the line of the matrices `(0 1; a 0)`, four times the trace form. -/
theorem kostantSlice_slTwo [LieAlgebra.IsSemisimple ℂ SlTwo.Lie]
    (hP : IsPrincipalSl2Triple SlTwo.tangentE SlTwo.tangentH SlTwo.tangentF) :
    kostantSlice hP =
      Set.range fun a : ℂ ↦ (4 : ℂ) • traceDual (!![0, 1; a, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hform : ∀ (a : ℂ) (ξ : SlTwo.Lie),
      ((4 : ℂ) • traceDual (!![0, 1; a, 0] : Matrix (Fin 2) (Fin 2) ℂ)) ξ =
        SlTwo.sliceForm a ξ := fun a ξ ↦ by
    rw [SlTwo.sliceForm_apply]
    change (4 : ℂ) * (!![0, 1; a, 0] * SlTwo.mat ξ).trace = _
    simp [Matrix.trace_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  ext ν
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, rfl⟩ := mem_slodowySlice_slTwo.1 hx
    exact ⟨t, LinearMap.ext fun ξ ↦ hform t ξ⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, mem_slodowySlice_slTwo.2 ⟨a, rfl⟩, LinearMap.ext fun ξ ↦ (hform a ξ).symm⟩

/-- The slice is not a linear subspace. -/
theorem zero_notMem_kostantSlice [LieAlgebra.IsSemisimple ℂ SlTwo.Lie]
    (hP : IsPrincipalSl2Triple SlTwo.tangentE SlTwo.tangentH SlTwo.tangentF) :
    0 ∉ kostantSlice hP := fun h ↦ by
  simpa using ((mem_kostantSlice_slTwo hP 0).1 h).2

/-- The line of `SL₂` and the plane of `SL₃` in the trace form are Kostant slices. -/
theorem isKostantSlice_examples :
    IsKostantSlice (G := specialLinear 2) (Set.range fun t : ℂ ↦ traceDual !![0, 1; t, 0]) ∧
      IsKostantSlice (G := specialLinear 3) (Set.range fun p : ℂ × ℂ ↦
        traceDual !![0, 1, 0; p.1, 0, 1; p.2, p.1, 0]) :=
  ⟨isKostantSlice_specialLinear_two, isKostantSlice_specialLinear_three⟩

/-- The two nilpotent members of an `𝔰𝔩₂`-triple have centralisers of the same dimension, since
an automorphism takes `e` to `-f`. -/
theorem finrank_centralizer_eq {G : ComplexAlgebraicGroup} {e h f : G.LieAlg}
    (ht : IsSl2Triple h e f) :
    Module.finrank ℂ (LinearMap.ker (LieAlgebra.ad ℂ G.LieAlg f)) =
      Module.finrank ℂ (LinearMap.ker (LieAlgebra.ad ℂ G.LieAlg e)) := by
  let _ : Module ℚ G.LieAlg := Module.compHom _ (algebraMap ℚ ℂ)
  let _ : LieAlgebra ℚ G.LieAlg := ⟨fun t x y ↦ lie_smul (t : ℂ) x y⟩
  have hexp (D : LieDerivation ℂ G.LieAlg G.LieAlg) (hD : IsNilpotent D.toLinearMap) (x : G.LieAlg)
      (h3 : D (D (D x)) = 0) : LieDerivation.exp D hD x = x + D x + (2 : ℂ)⁻¹ • D (D x) := by
    refine (IsNilpotent.exp_smul_eq_sum (m := x) (k := 3) h3 hD).trans ?_
    have h2 : (((2 : ℕ).factorial : ℚ)⁻¹ • D (D x) : G.LieAlg) = (2 : ℂ)⁻¹ • D (D x) :=
      congrArg (· • D (D x)) (by simp : algebraMap ℚ ℂ ((2 : ℕ).factorial : ℚ)⁻¹ = 2⁻¹)
    rw [← h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp
    rfl
  have he := isNilpotent_ad ht
  have hf := (isNilpotent_ad ht.symm).neg
  let E := LieDerivation.exp (LieDerivation.ad ℂ G.LieAlg e) (by simpa using he)
  let F := LieDerivation.exp (-LieDerivation.ad ℂ G.LieAlg f) (by simpa using hf)
  have heh : ⁅e, h⁆ = -((2 : ℂ) • e) := by rw [← lie_skew, ht.lie_h_e_smul ℂ]
  have hfe : ⁅f, e⁆ = -h := by rw [← lie_skew, ht.lie_e_f]
  have hfh : ⁅f, h⁆ = (2 : ℂ) • f := by rw [← lie_skew, ht.lie_lie_smul_f ℂ, neg_neg]
  have hEe : E e = e := by
    rw [hexp _ _ _ (by simp)]
    simp
  have hFe : F e = e + h - f := by
    rw [hexp _ _ _ (by simp [hfe, hfh])]
    simp [hfe, hfh, sub_eq_add_neg]
  have hθ : E (F (E e)) = -f := by
    rw [hEe, hFe, map_sub, map_add, hEe, hexp _ _ h (by simp [heh]),
      hexp _ _ f (by simp [heh, ht.lie_e_f])]
    simp [heh, ht.lie_e_f]
    module
  have hker : LinearMap.ker (LieAlgebra.ad ℂ G.LieAlg e) = (LinearMap.ker
      (LieAlgebra.ad ℂ G.LieAlg f)).comap ((E.trans F).trans E).toLinearEquiv.toLinearMap := by
    ext x
    have h1 : ⁅f, E (F (E x))⁆ = -E (F (E ⁅e, x⁆)) := by
      rw [LieEquiv.map_lie, LieEquiv.map_lie, LieEquiv.map_lie, hθ, neg_lie, neg_neg]
    simp [h1]
  rw [hker, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

/-- A Kostant slice is an affine space, and its dimension is the rank of the Lie algebra. -/
theorem exists_affineSubspace_of_isKostantSlice {G : ComplexAlgebraicGroup}
    {S : Set (Module.Dual ℂ G.LieAlg)} (hS : IsKostantSlice S) :
    ∃ A : AffineSubspace ℂ (Module.Dual ℂ G.LieAlg), S = A ∧
      Module.finrank ℂ A.direction = LieAlgebra.rank ℂ G.LieAlg := by
  obtain ⟨_, e, h, f, hP, rfl⟩ := hS
  refine ⟨(slodowySlice hP.1).map (killingForm ℂ G.LieAlg).toAffineMap, rfl, ?_⟩
  have hinj : Function.Injective (killingForm ℂ G.LieAlg) :=
    LinearMap.ker_eq_bot.1 (LieAlgebra.IsKilling.ker_killingForm_eq_bot ℂ G.LieAlg)
  rw [AffineSubspace.map_direction, slodowySlice, AffineSubspace.direction_mk',
    LinearMap.toAffineMap_linear, ← (Submodule.equivMapOfInjective _ hinj _).finrank_eq,
    finrank_centralizer_eq hP.1, hP.2]

/-- A Kostant slice does not contain zero. -/
theorem zero_notMem_of_isKostantSlice {G : ComplexAlgebraicGroup}
    {S : Set (Module.Dual ℂ G.LieAlg)} (hS : IsKostantSlice S) :
    (0 : Module.Dual ℂ G.LieAlg) ∉ S := by
  obtain ⟨hss, e, h, f, hP, rfl⟩ := hS
  intro h0
  rw [← map_zero (killingForm ℂ G.LieAlg), killingForm_mem_kostantSlice_iff, zero_sub, lie_neg,
    neg_eq_zero, ← lie_skew, neg_eq_zero, hP.1.lie_e_f] at h0
  exact hP.1.h_ne_zero h0

/-- The torus has no Kostant slice. -/
theorem not_isKostantSlice_torus
    (S : Set (Module.Dual ℂ HamiltonianWitness.multiplicativeGroup.LieAlg)) :
    ¬ IsKostantSlice S := fun ⟨_, e, h, f, hP, _⟩ ↦ not_isPrincipal_torus e h f hP

/-- The empty set is no Kostant slice. -/
theorem not_isKostantSlice_empty :
    ¬ IsKostantSlice (G := specialLinear 2) (∅ : Set (Module.Dual ℂ SlTwo.Lie)) := by
  rintro ⟨hss, e, h, f, hP, heq⟩
  exact (Set.mem_empty_iff_false _).1
    (heq ▸ (killingForm_mem_kostantSlice_iff hP e).2 (by rw [sub_self, lie_zero]))

/-- The product of `SL₂` with its slice is a Hamiltonian algebra. -/
theorem exists_isSliceBundle_slTwo [hss : LieAlgebra.IsSemisimple ℂ SlTwo.Lie]
    (hP : IsPrincipalSl2Triple SlTwo.tangentE SlTwo.tangentH SlTwo.tangentF) :
    ∃ Z, IsSliceBundle (kostantSlice hP) Z := by
  obtain ⟨T, e, hT⟩ := SlTwo.exists_cotangent
  obtain ⟨Z, π, hπ, hker, hext, hbr, hact, hμ⟩ := SlTwo.exists_sliceRestriction T e hT
  refine ⟨Z, ⟨hss, _, _, _, hP, rfl⟩, T, e, π, hT, hπ,
    fun x ↦ (hker x).trans ((SlTwo.restrictSlice_eq_zero_iff x).trans
      ⟨fun h g ν hν ↦ ?_, fun h g t ↦ ?_⟩), hext, hbr, hact, hμ⟩
  · obtain ⟨y, hy, rfl⟩ := hν
    obtain ⟨t, rfl⟩ := mem_slodowySlice_slTwo.1 hy
    exact h g _
  · exact h g (SlTwo.sliceForm t) ⟨_, mem_slodowySlice_slTwo.2 ⟨t, rfl⟩, rfl⟩

/-- The bundle of a slice is unique up to isomorphism. -/
theorem isomorphic_of_isSliceBundle {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]
    {S : Set (Module.Dual ℂ G.LieAlg)} {Z Z' : HamiltonianAlgebra fun _ : Unit ↦ G}
    (hZ : IsSliceBundle S Z) (hZ' : IsSliceBundle S Z') : Z.Isomorphic Z' := by
  obtain ⟨-, T, e, π, hT, hπ, hker, hext, hbr, hact, hμ⟩ := hZ
  obtain ⟨-, T', e', π', hT', hπ', hker', -, hbr', hact', hμ'⟩ := hZ'
  obtain ⟨tbr, tact, -, tμ, -⟩ := StatementNotions.isomorphic_of_isCotangentTrivialization hT hT'
  let τ : T.carrier ≃ₐ[ℂ] T'.carrier := e.symm.trans e'
  have hk : ∀ a, π a = 0 ↔ π' (τ a) = 0 := fun a ↦ by
    rw [← e.apply_symm_apply a, hker, show τ (e (e.symm a)) = e' (e.symm a) by simp [τ], hker']
  let φ₀ : Z.carrier →ₐ[ℂ] Z'.carrier := AlgHom.liftOfSurjective π hπ (π'.comp τ.toAlgHom)
    fun a ha ↦ (hk a).1 ha
  have hφ : ∀ a, φ₀ (π a) = π' (τ a) := fun a ↦ AlgHom.liftOfSurjective_apply _ _ _ _ a
  have hbij : Function.Bijective φ₀ := by
    refine ⟨(injective_iff_map_eq_zero φ₀).2 fun z hz ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := hπ z
      exact (hk a).2 ((hφ a).symm.trans hz)
    · obtain ⟨b, rfl⟩ := hπ' w
      exact ⟨π (τ.symm b), (hφ _).trans (by rw [τ.apply_symm_apply])⟩
  have htan : ∀ a, (∀ b, π b = 0 → π (T.poisson.bracket a b) = 0) →
      ∀ b, π' b = 0 → π' (T'.poisson.bracket (τ a) b) = 0 := fun a ha b hb ↦ by
    obtain ⟨b, rfl⟩ := τ.surjective b
    exact (congrArg π' (tbr a b)).symm.trans ((hk _).1 (ha b ((hk b).2 hb)))
  refine isomorphic_iff.2 ⟨AlgEquiv.ofBijective φ₀ hbij, fun z w ↦ ?_, fun _ g z ↦ ?_, fun _ ξ ↦ ?_⟩
  · obtain ⟨a, rfl, ha⟩ := hext z
    obtain ⟨b, rfl⟩ := hπ w
    change φ₀ _ = Z'.poisson.bracket (φ₀ (π a)) (φ₀ (π b))
    rw [← hbr a ha, hφ, hφ, hφ, ← hbr' _ (htan a ha)]
    exact congrArg π' (tbr a b)
  · obtain ⟨a, rfl⟩ := hπ z
    exact (congrArg φ₀ (hact g a).symm).trans ((hφ _).trans ((congrArg π' (tact g a)).trans
      ((hact' g _).trans (congrArg ((Z'.action ()).act g) (hφ a).symm))))
  · exact (congrArg φ₀ (hμ ξ).symm).trans ((hφ _).trans ((congrArg π' (tμ ξ)).trans (hμ' ξ)))

/-- The product of `SL₃` with the plane of its slice is a Hamiltonian algebra, and the only one up
to isomorphism. -/
theorem exists_isSliceBundle_slThree :
    ∃ Z, IsSliceBundle (G := specialLinear 3)
      (Set.range fun p : ℂ × ℂ ↦ traceDual !![0, 1, 0; p.1, 0, 1; p.2, p.1, 0]) Z ∧
      ∀ Z', IsSliceBundle (G := specialLinear 3)
        (Set.range fun p : ℂ × ℂ ↦ traceDual !![0, 1, 0; p.1, 0, 1; p.2, p.1, 0]) Z' →
          Z.Isomorphic Z' :=
  have := GarsideBaxter.MooreTachikawa.SlThree.smooth_functions
  let ⟨Z, _, hZ, _⟩ := GarsideBaxter.MooreTachikawa.SlThree.exists_cap
  ⟨Z, hZ, fun _ ↦ isomorphic_of_isSliceBundle hZ⟩

/-- At the point `(g, ν)` of `G × 𝔤*` a function on the group has its value at `g`, and an element
of the Lie algebra has its value under `ν`. -/
theorem cotangentEval_functions {G : ComplexAlgebraicGroup} (g : G.Point)
    (ν : Module.Dual ℂ G.LieAlg) (f : G.functions) (η : G.LieAlg) :
    cotangentEval g ν (baseFunction f) = g f ∧ cotangentEval g ν (fibreFunction η) = ν η := by
  constructor <;> simp [cotangentEval, restrictFibre]

/-- The points `(g, ν)` of `G × S` are points of the bundle, where the moment map is `Ad*_g ν`. -/
theorem exists_point_comoment {G : ComplexAlgebraicGroup}
    {S : Set (Module.Dual ℂ G.LieAlg)} {Z : HamiltonianAlgebra fun _ : Unit ↦ G}
    (hZ : IsSliceBundle S Z) (g : G.Point) {ν : Module.Dual ℂ G.LieAlg} (hν : ν ∈ S) :
    ∃ ψ : Z.carrier →ₐ[ℂ] ℂ, ∀ ξ,
      ψ ((Z.action ()).comoment ξ) = ν (PointDerivation.adjoint (pointInv g) ξ) := by
  obtain ⟨-, T, e, π, hT, hπ, hker, -, -, -, hμ⟩ := hZ
  let χ : T.carrier →ₐ[ℂ] ℂ := (cotangentEval g ν).comp e.symm.toAlgHom
  have hle : RingHom.ker π.toRingHom ≤ RingHom.ker χ.toRingHom := fun a ha ↦ by
    rw [RingHom.mem_ker] at ha ⊢
    have := (hker (e.symm a)).1 (by rwa [e.apply_symm_apply]) g ν hν
    simpa [χ] using this
  let ψ₀ : Z.carrier →+* ℂ := RingHom.liftOfSurjective π.toRingHom hπ ⟨χ.toRingHom, hle⟩
  have hψ : ∀ a, ψ₀ (π a) = χ a := fun a ↦
    RingHom.liftOfRightInverse_comp_apply π.toRingHom _ _ ⟨χ.toRingHom, hle⟩ a
  have hc : ∀ c : ℂ, ψ₀ (algebraMap ℂ Z.carrier c) = algebraMap ℂ ℂ c := fun c ↦ by
    rw [← π.commutes c, hψ, AlgHom.commutes]
  let ψ : Z.carrier →ₐ[ℂ] ℂ := { ψ₀ with commutes' := hc }
  refine ⟨ψ, fun ξ ↦ ?_⟩
  change ψ₀ _ = _
  refine (congrArg ψ₀ (hμ ξ).symm).trans ((hψ _).trans ?_)
  change SymmetricAlgebra.lift ν (restrictFibre g (e.symm _)) = _
  rw [hT.comoment_left, SymmetricAlgebra.lift_ι_apply]

/-- The zero section of a group of positive dimension is not a symplectic subvariety. -/
theorem not_isSliceBundle_zero {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]
    {ξ : G.LieAlg} (hξ : ξ ≠ 0) (Z : HamiltonianAlgebra fun _ : Unit ↦ G) :
    ¬ IsSliceBundle {0} Z := by
  rintro ⟨-, T, e, π, hT, hπ, hker, -, -, hact, hμ⟩
  have hμ0 : (Z.action ()).comoment ξ = 0 := by
    refine (hμ ξ).symm.trans ?_
    rw [← e.apply_symm_apply ((T.action (.inl ())).comoment ξ), hker]
    rintro g ν rfl
    change SymmetricAlgebra.lift _ (restrictFibre g _) = 0
    rw [hT.comoment_left, SymmetricAlgebra.lift_ι_apply]
    rfl
  exact hξ (eq_zero_of_comoment_eq_zero hT hπ (fun x hx ↦ (hker x).1 hx _ 0 rfl) hact hμ0)

/-- The zero section of `T*SL₂` is not the bundle of a slice. -/
theorem not_isSliceBundle_slTwo_zero (Z : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 2) :
    ¬ IsSliceBundle {0} Z :=
  have := SlTwo.smooth_functions
  not_isSliceBundle_zero SlTwo.isSl2Triple.h_ne_zero Z

/-- The cotangent bundle, the product with all of `𝔤*`, is not the bundle of a slice. -/
theorem not_isSliceBundle_slTwo_univ :
    ∀ Z : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 2, ¬ IsSliceBundle Set.univ Z :=
  fun _ hZ ↦ zero_notMem_of_isKostantSlice hZ.1 trivial

end HamiltonianSliceSanity

end
