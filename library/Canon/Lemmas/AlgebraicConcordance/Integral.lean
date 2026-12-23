/-
Algebraic concordance of abstract Seifert forms is an equivalence relation.
-/
import Canon.Knot.AlgebraicConcordance
import Canon.Lemmas.AlgebraicConcordance.Metabolic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Localization.Module
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Metabolic integral forms

Being metabolic is kept by isometries, negation and orthogonal sums.  An integral form is
metabolic exactly when its rational form has a metaboliser, as a rational subspace meets the
lattice in a direct summand; so algebraic concordance is transitive on abstract Seifert forms.
-/

open Module

namespace LinearMap.BilinForm

variable {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

/-! ### Operations -/

/-- An isometry carries metabolic forms to metabolic forms. -/
theorem IsMetabolic.of_isometry {V : LinearMap.BilinForm ℤ M} {W : LinearMap.BilinForm ℤ N}
    (h : V.IsMetabolic) (e : M ≃ₗ[ℤ] N) (he : ∀ x y, W (e x) (e y) = V x y) : W.IsMetabolic := by
  obtain ⟨M₁, M₂, hc, ⟨f⟩, h0⟩ := h
  refine ⟨M₁.map (e : M →ₗ[ℤ] N), M₂.map (e : M →ₗ[ℤ] N),
    (Submodule.orderIsoMapComap e).isCompl hc,
    ⟨(e.submoduleMap M₁).symm ≪≫ₗ f ≪≫ₗ e.submoduleMap M₂⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (he x y).trans (h0 x hx y hy)

/-- The negative of a metabolic form is metabolic. -/
theorem IsMetabolic.neg {V : LinearMap.BilinForm ℤ M} (h : V.IsMetabolic) : (-V).IsMetabolic := by
  obtain ⟨M₁, M₂, hc, hf, h0⟩ := h
  exact ⟨M₁, M₂, hc, hf, fun x hx y hy => by simp [h0 x hx y hy]⟩

/-- A product of submodules, as a module, is the product of the two modules. -/
def prodSubmoduleEquiv (A : Submodule ℤ M) (B : Submodule ℤ N) : A.prod B ≃ₗ[ℤ] A × B where
  toFun p := (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The orthogonal sum of metabolic forms is metabolic. -/
theorem IsMetabolic.sum {V : LinearMap.BilinForm ℤ M} {W : LinearMap.BilinForm ℤ N}
    (hV : V.IsMetabolic) (hW : W.IsMetabolic) : (orthogonalSum V W).IsMetabolic := by
  obtain ⟨M₁, M₂, hM, ⟨f⟩, hM0⟩ := hV
  obtain ⟨N₁, N₂, hN, ⟨g⟩, hN0⟩ := hW
  refine ⟨M₁.prod N₁, M₂.prod N₂, ⟨?_, ?_⟩, ⟨?_⟩, fun x hx y hy => ?_⟩
  · rw [disjoint_iff, Submodule.prod_inf_prod, hM.1.eq_bot, hN.1.eq_bot, Submodule.prod_bot]
  · rw [codisjoint_iff, Submodule.prod_sup_prod, hM.2.eq_top, hN.2.eq_top, Submodule.prod_top]
  · exact prodSubmoduleEquiv M₁ N₁ ≪≫ₗ f.prodCongr g ≪≫ₗ (prodSubmoduleEquiv M₂ N₂).symm
  · rw [orthogonalSum_apply, hM0 _ hx.1 _ hy.1, hN0 _ hx.2 _ hy.2, add_zero]

/-- The form on a zero module is metabolic. -/
theorem isMetabolic_of_subsingleton [Subsingleton M] (V : LinearMap.BilinForm ℤ M) :
    V.IsMetabolic :=
  ⟨⊥, ⊤, isCompl_bot_top, ⟨LinearEquiv.ofSubsingleton _ _⟩, fun x _ y _ => by
    rw [Subsingleton.elim x 0]; simp⟩

/-- Isometric forms are algebraically concordant: the graph is a metabolizer. -/
theorem IsAlgebraicallyConcordant.of_isometry {V : LinearMap.BilinForm ℤ M}
    {W : LinearMap.BilinForm ℤ N} (e : M ≃ₗ[ℤ] N) (he : ∀ x y, W (e x) (e y) = V x y) :
    V.IsAlgebraicallyConcordant W := by
  refine ⟨LinearMap.range ((LinearMap.id : M →ₗ[ℤ] M).prod (e : M →ₗ[ℤ] N)),
    LinearMap.range (LinearMap.inr ℤ M N), ⟨?_, ?_⟩, ⟨?_⟩, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have hx : (0 : M) = x := congrArg Prod.fst hy
    simp [← hx]
  · rw [codisjoint_iff, eq_top_iff]
    rintro ⟨x, y⟩ -
    exact Submodule.mem_sup.2 ⟨(x, e x), ⟨x, rfl⟩, (0, y - e x), ⟨_, rfl⟩, by simp⟩
  · exact (LinearEquiv.ofInjective _ fun x y h => congrArg Prod.fst h).symm ≪≫ₗ e ≪≫ₗ
      LinearEquiv.ofInjective _ LinearMap.inr_injective
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    simp [he]

/-- A form is algebraically concordant to itself. -/
theorem IsAlgebraicallyConcordant.refl (V : LinearMap.BilinForm ℤ M) :
    V.IsAlgebraicallyConcordant V :=
  IsAlgebraicallyConcordant.of_isometry (LinearEquiv.refl ℤ M) fun _ _ => rfl

/-- Algebraic concordance is symmetric. -/
theorem IsAlgebraicallyConcordant.symm {V : LinearMap.BilinForm ℤ M}
    {W : LinearMap.BilinForm ℤ N} (h : V.IsAlgebraicallyConcordant W) :
    W.IsAlgebraicallyConcordant V :=
  (IsMetabolic.neg h).of_isometry (LinearEquiv.prodComm ℤ M N) fun x y => by
    simp [add_comm]

/-- Negation preserves algebraic concordance. -/
theorem IsAlgebraicallyConcordant.neg {V : LinearMap.BilinForm ℤ M}
    {W : LinearMap.BilinForm ℤ N} (h : V.IsAlgebraicallyConcordant W) :
    (-V).IsAlgebraicallyConcordant (-W) :=
  (IsMetabolic.neg h).of_isometry (LinearEquiv.refl ℤ _) fun x y => by simp [add_comm]

/-- Orthogonal sums preserve algebraic concordance. -/
theorem IsAlgebraicallyConcordant.sum {M' N' : Type*} [AddCommGroup M'] [AddCommGroup N']
    {V : LinearMap.BilinForm ℤ M} {W : LinearMap.BilinForm ℤ N}
    {V' : LinearMap.BilinForm ℤ M'} {W' : LinearMap.BilinForm ℤ N'}
    (h : V.IsAlgebraicallyConcordant W) (h' : V'.IsAlgebraicallyConcordant W') :
    (orthogonalSum V V').IsAlgebraicallyConcordant (orthogonalSum W W') :=
  (IsMetabolic.sum h h').of_isometry (LinearEquiv.prodProdProdComm ℤ M N M' N') fun x y => by
    simp
    ring

/-! ### Abstract Seifert forms -/

/-- The skew part of an abstract Seifert form has no radical. -/
theorem IsSeifertForm.eq_zero {V : LinearMap.BilinForm ℤ M} (h : V.IsSeifertForm) {x : M}
    (hx : ∀ y, V x y = V y x) : x = 0 := by
  obtain ⟨n, b, hb⟩ := h
  exact (LinearMap.BilinForm.nondegenerate_of_det_ne_zero (V - V.flip) b hb.ne_zero).1 x fun y => by
    simp [hx y]

/-- The negative of an abstract Seifert form is one. -/
theorem IsSeifertForm.neg {V : LinearMap.BilinForm ℤ M} (h : V.IsSeifertForm) :
    (-V).IsSeifertForm := by
  obtain ⟨n, b, hb⟩ := h
  refine ⟨n, b, ?_⟩
  have e : -V - (-V).flip = -(V - V.flip) := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    simp [add_comm, sub_eq_add_neg]
  rw [e, map_neg, Matrix.det_neg]
  exact ((isUnit_one.neg).pow _).mul hb

/-- A form isometric to an abstract Seifert form is one. -/
theorem IsSeifertForm.of_isometry {V : LinearMap.BilinForm ℤ M} {W : LinearMap.BilinForm ℤ N}
    (h : V.IsSeifertForm) (e : M ≃ₗ[ℤ] N) (he : ∀ x y, W (e x) (e y) = V x y) :
    W.IsSeifertForm := by
  obtain ⟨n, b, hb⟩ := h
  refine ⟨n, b.map e, ?_⟩
  convert hb using 2
  ext i j
  simp [he]

/-- The orthogonal sum of abstract Seifert forms is one. -/
theorem IsSeifertForm.sum {V : LinearMap.BilinForm ℤ M} {W : LinearMap.BilinForm ℤ N}
    (hV : V.IsSeifertForm) (hW : W.IsSeifertForm) : (orthogonalSum V W).IsSeifertForm := by
  obtain ⟨m, b, hb⟩ := hV
  obtain ⟨n, c, hc⟩ := hW
  refine ⟨m + n, (b.prod c).reindex finSumFinEquiv, ?_⟩
  have e : LinearMap.BilinForm.toMatrix ((b.prod c).reindex finSumFinEquiv)
      (orthogonalSum V W - (orthogonalSum V W).flip) =
      (Matrix.fromBlocks (LinearMap.BilinForm.toMatrix b (V - V.flip)) 0 0
        (LinearMap.BilinForm.toMatrix c (W - W.flip))).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp
  rw [e, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]
  exact hb.mul hc

/-! ### Rational forms -/

/-- The rational span of the image of a submodule under an injective map to a rational vector
space has dimension the rank of the submodule. -/
theorem finrank_span_image [Module.Finite ℤ M] [Module.Free ℤ M] {E : Type*} [AddCommGroup E]
    [Module ℚ E] (ι : M →ₗ[ℤ] E) (hι : Function.Injective ι) (N : Submodule ℤ M) :
    finrank ℚ (Submodule.span ℚ (ι '' (N : Set M))) = finrank ℤ N := by
  set c := Module.finBasis ℤ N
  have hli : LinearIndependent ℤ fun i => ι (c i : M) :=
    c.linearIndependent.map' (ι.comp N.subtype)
      (LinearMap.ker_eq_bot.2 (hι.comp Subtype.val_injective))
  have hspan : Submodule.span ℚ (ι '' (N : Set M)) =
      Submodule.span ℚ (Set.range fun i => ι (c i : M)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : ι x = ∑ i, c.repr ⟨x, hx⟩ i • ι (c i : M) := by
        have h := congrArg (fun y : N => ι (y : M)) (c.sum_repr ⟨x, hx⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at h
        exact h.symm
      rw [SetLike.mem_coe, hx']
      exact Submodule.sum_mem _ fun i _ => zsmul_mem (Submodule.subset_span (Set.mem_range_self (f := fun i => ι (c i : M)) i)) _
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨(c i : M), (c i).2, rfl⟩
  rw [hspan, finrank_span_eq_card ((LinearIndependent.iff_fractionRing ℤ ℚ).1 hli),
    Fintype.card_fin]

/-- **An integral form is metabolic exactly when its rational form has a metaboliser.** -/
theorem isMetabolic_iff_hasMetaboliser [Module.Finite ℤ M] [Module.Free ℤ M]
    {E : Type*} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    (V : LinearMap.BilinForm ℤ M) (ι : M →ₗ[ℤ] E) (hι : Function.Injective ι)
    (hE : ∀ v, ∃ k : ℤ, k ≠ 0 ∧ ∃ x, ι x = k • v) (B : LinearMap.BilinForm ℚ E)
    (hB : ∀ x y, B (ι x) (ι y) = (V x y : ℚ)) :
    V.IsMetabolic ↔ AlgConc.HasMetaboliser B := by
  have hdim : finrank ℚ E = finrank ℤ M := by
    rw [← finrank_top ℤ M, ← finrank_span_image ι hι ⊤]
    have h : Submodule.span ℚ (ι '' ((⊤ : Submodule ℤ M) : Set M)) = ⊤ := by
      refine eq_top_iff.2 fun v _ => ?_
      obtain ⟨k, hk, x, hx⟩ := hE v
      have hv : v = (k : ℚ)⁻¹ • ι x := by
        rw [hx, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hk),
          one_smul]
      rw [hv]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, trivial, rfl⟩)
    rw [h, finrank_top]
  constructor
  · rintro ⟨M₁, M₂, hc, ⟨f⟩, h0⟩
    refine ⟨Submodule.span ℚ (ι '' (M₁ : Set M)), fun v hv w hw => ?_, ?_⟩
    · have h1 : ∀ x ∈ M₁, B (ι x) w = 0 := by
        intro x hx
        refine LinearMap.mem_ker.1 (Submodule.span_le.2 ?_ hw)
        rintro _ ⟨y, hy, rfl⟩
        simp [hB, h0 x hx y hy]
      refine LinearMap.mem_ker.1 ((Submodule.span_le (p := LinearMap.ker (B.flip w))).2 ?_ hv)
      rintro _ ⟨x, hx, rfl⟩
      simpa using h1 x hx
    · rw [finrank_span_image ι hι, hdim, ← (Submodule.prodEquivOfIsCompl M₁ M₂ hc).finrank_eq,
        Module.finrank_prod, f.finrank_eq, two_mul]
  · rintro ⟨L, hL, hd⟩
    set N : Submodule ℤ M := (L.restrictScalars ℤ).comap ι with hN
    have hspan : Submodule.span ℚ (ι '' (N : Set M)) = L := by
      refine le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact hx
      obtain ⟨k, hk, x, hx⟩ := hE v
      have hxN : x ∈ N := by
        change ι x ∈ L
        rw [hx, ← Int.cast_smul_eq_zsmul ℚ]
        exact L.smul_mem _ hv
      have hv' : v = (k : ℚ)⁻¹ • ι x := by
        rw [hx, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hk),
          one_smul]
      rw [hv']
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hxN, rfl⟩)
    let φ : (M ⧸ N) →ₗ[ℤ] E ⧸ L :=
      N.liftQ (((L.mkQ).restrictScalars ℤ).comp ι) fun x hx => by
        simpa [Submodule.Quotient.mk_eq_zero] using (show ι x ∈ L from hx)
    have hφ : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro q hq
      obtain ⟨x, rfl⟩ := N.mkQ_surjective q
      have hx : ι x ∈ L := by simpa [φ, Submodule.Quotient.mk_eq_zero] using hq
      simpa [Submodule.Quotient.mk_eq_zero] using (show x ∈ N from hx)
    have : Module.IsTorsionFree ℤ (E ⧸ L) := Module.IsTorsionFree.comap (fun r : ℤ => (r : ℚ))
      (fun r hr => isRegular_iff_ne_zero.2 (Int.cast_ne_zero.2 (isRegular_iff_ne_zero.1 hr)))
      fun r m => Int.cast_smul_eq_zsmul ℚ r m
    have : Module.IsTorsionFree ℤ (M ⧸ N) := hφ.moduleIsTorsionFree φ fun c x => map_smul φ c x
    have : Module.Free ℤ (M ⧸ N) := Module.free_of_finite_type_torsion_free'
    obtain ⟨g, hg⟩ := Module.projective_lifting_property N.mkQ LinearMap.id N.mkQ_surjective
    have hg' : ∀ q, N.mkQ (g q) = q := LinearMap.congr_fun hg
    have hc : IsCompl N (LinearMap.range g) := by
      refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
      · rintro _ hx ⟨q, rfl⟩
        have : q = 0 := by
          rw [← hg' q, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact hx
        simp [this]
      · refine Submodule.mem_sup.2 ⟨x - g (N.mkQ x), ?_, g (N.mkQ x), ⟨_, rfl⟩, by simp⟩
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hg', sub_self]
    have hN1 : finrank ℤ N = finrank ℚ L := by rw [← finrank_span_image ι hι N, hspan]
    have hsum := (Submodule.prodEquivOfIsCompl N _ hc).finrank_eq
    rw [Module.finrank_prod, ← hdim, ← hd] at hsum
    refine ⟨N, LinearMap.range g, hc, ⟨LinearEquiv.ofFinrankEq _ _ (by omega)⟩, fun x hx y hy => ?_⟩
    have h := hL _ hx _ hy
    rw [hB] at h
    exact_mod_cast h

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The rational form of a form on `ℤ ^ ι`. -/
noncomputable def ratForm (V : LinearMap.BilinForm ℤ (ι → ℤ)) :
    LinearMap.BilinForm ℚ (ι → ℚ) :=
  Matrix.toBilin' ((LinearMap.BilinForm.toMatrix' V).map (Int.cast : ℤ → ℚ))

/-- The inclusion of `ℤ ^ ι` in `ℚ ^ ι`. -/
def ratIncl (ι : Type*) : (ι → ℤ) →ₗ[ℤ] (ι → ℚ) :=
  (Int.castAddHom ℚ).toIntLinearMap.compLeft ι

omit [Fintype ι] [DecidableEq ι] in
/-- The inclusion is injective. -/
theorem ratIncl_injective : Function.Injective (ratIncl ι) := fun x y h =>
  funext fun i => Int.cast_injective (congrFun h i)

omit [DecidableEq ι] in
/-- Every rational vector has a multiple in the lattice. -/
theorem exists_ratIncl_eq (v : ι → ℚ) :
    ∃ k : ℤ, k ≠ 0 ∧ ∃ x, ratIncl ι x = k • v := by
  obtain ⟨⟨k, hk⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) v
  choose x hx using h
  refine ⟨k, nonZeroDivisors.ne_zero hk, x, funext fun i => ?_⟩
  simpa [ratIncl] using hx i

/-- The rational form extends the integral one. -/
theorem ratForm_ratIncl (V : LinearMap.BilinForm ℤ (ι → ℤ)) (x y : ι → ℤ) :
    ratForm V (ratIncl ι x) (ratIncl ι y) = (V x y : ℚ) := by
  rw [← congrArg (fun B => B x y) (Matrix.toBilin'_toMatrix' V)]
  simp only [ratForm, Matrix.toBilin'_apply]
  simp [ratIncl]

/-- The rational form of an abstract Seifert form has nondegenerate skew part. -/
theorem IsSeifertForm.isSkewUnimodular {V : LinearMap.BilinForm ℤ (ι → ℤ)} (h : V.IsSeifertForm) :
    AlgConc.IsSkewUnimodular (ratForm V) := by
  intro v hv
  obtain ⟨k, hk, x, hx⟩ := exists_ratIncl_eq v
  have hx0 : x = 0 := h.eq_zero fun y => by
    have h1 := hv (ratIncl ι y)
    have this : ratForm V (k • v) (ratIncl ι y) = ratForm V (ratIncl ι y) (k • v) := by
      rw [map_zsmul, LinearMap.smul_apply, map_zsmul, h1]
    rw [← hx, ratForm_ratIncl, ratForm_ratIncl] at this
    exact_mod_cast this
  rw [hx0, map_zero] at hx
  exact (smul_eq_zero.1 hx.symm).resolve_left hk

/-- Algebraic concordance of forms on lattices is Witt equivalence of the rational forms. -/
theorem isAlgebraicallyConcordant_iff_witt (V : LinearMap.BilinForm ℤ (ι → ℤ))
    (W : LinearMap.BilinForm ℤ (κ → ℤ)) :
    V.IsAlgebraicallyConcordant W ↔ AlgConc.Witt (ratForm V) (ratForm W) := by
  refine isMetabolic_iff_hasMetaboliser _ ((ratIncl ι).prodMap (ratIncl κ))
    (ratIncl_injective.prodMap ratIncl_injective) (fun v => ?_) _ fun x y => ?_
  · obtain ⟨a, ha, x, hx⟩ := exists_ratIncl_eq v.1
    obtain ⟨b, hb, y, hy⟩ := exists_ratIncl_eq v.2
    refine ⟨a * b, mul_ne_zero ha hb, (b • x, a • y), Prod.ext ?_ ?_⟩
    · change ratIncl ι (b • x) = (a * b) • v.1
      rw [map_smul, hx, smul_smul, mul_comm]
    · change ratIncl κ (a • y) = (a * b) • v.2
      rw [map_smul, hy, smul_smul]
  · simp [ratForm_ratIncl]

/-- **Algebraic concordance is transitive** on abstract Seifert forms. -/
theorem IsAlgebraicallyConcordant.trans {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    {U : LinearMap.BilinForm ℤ (ι → ℤ)} {V : LinearMap.BilinForm ℤ (κ → ℤ)}
    {W : LinearMap.BilinForm ℤ (ρ → ℤ)} (hU : U.IsSeifertForm) (hV : V.IsSeifertForm)
    (hW : W.IsSeifertForm) (h₁ : U.IsAlgebraicallyConcordant V)
    (h₂ : V.IsAlgebraicallyConcordant W) : U.IsAlgebraicallyConcordant W :=
  (isAlgebraicallyConcordant_iff_witt U W).2 <|
    ((isAlgebraicallyConcordant_iff_witt U V).1 h₁).trans hU.isSkewUnimodular hV.isSkewUnimodular
      hW.isSkewUnimodular ((isAlgebraicallyConcordant_iff_witt V W).1 h₂)

end LinearMap.BilinForm
