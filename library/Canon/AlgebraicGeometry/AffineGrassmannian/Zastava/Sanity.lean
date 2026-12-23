import Canon.AlgebraicGeometry.AffineGrassmannian.Zastava
import Canon.RepresentationTheory.GeometricLanglands.Satake.Family

universe u

open CategoryTheory Limits Opposite HopfAlgebra

noncomputable section

namespace AlgebraicGeometry.Zastava.Sanity

variable {k : Type u} [CommRing k]

/-- `X_{𝔸¹} = X`: the base change of `X → 𝔸¹` along `id_{𝔸¹}` maps bijectively to `X` on
`R`-points; fails if `X_S` drops the condition `τ₁τ₂ = f(s)` (then `X × 𝔸¹`).
Catalogue: rt-not-base-change-x-s-hyperbola-family. -/
theorem hyperbolaBaseChange_id_bijective (R : CommAlgCat.{u} k) :
    Function.Bijective fun p : (hyperbolaBaseChange (forget (CommAlgCat.{u} k)) (𝟙 _)).obj R =>
      p.1.1 :=
  ⟨fun p q h => Subtype.ext (Prod.ext h
      (p.2.symm.trans ((congrArg (hyperbolaFamilyProj.app R) h).trans q.2))),
    fun τ => ⟨⟨(τ, hyperbolaFamilyProj.app R τ), rfl⟩, rfl⟩⟩

/-- The `R`-points of `X_R = X ×_{𝔸¹} Spec R` (over `t ∈ R`) lying over `id_R` are exactly the
`(τ₁, τ₂)` with `τ₁τ₂ = t`; fails if the fibre condition uses another coordinate (e.g. `τ₁`),
is dropped, or `Spec R → 𝔸¹` is not given by `t`.
Catalogue: rt-not-base-change-x-s-hyperbola-family. -/
theorem hyperbolaBaseChangeSpec_mem_iff (R : CommAlgCat.{u} k) (t : R) (τ : R × R) :
    (∃ p : (hyperbolaBaseChangeSpec R t).obj R, p.1 = (τ, 𝟙 R)) ↔ τ.1 * τ.2 = t := by
  constructor
  · rintro ⟨p, hp⟩
    have h := p.2
    rw [hp] at h
    exact h
  · intro h
    exact ⟨⟨(τ, 𝟙 R), h⟩, rfl⟩

/-- `X_S = X ×_{𝔸¹} S`: the square of the projections `X_S ⟶ X`, `X_S ⟶ S` over `τ₁τ₂` and
`f` is a pullback in the functor category (objectwise Mathlib's `Types.pullbackLimitCone`);
fails if `X_S` drops the fibre condition (then `X × S`) or a projection is wrong.
Catalogue: rt-not-base-change-x-s-hyperbola-family. -/
theorem hyperbolaBaseChange_isPullback (S : CommAlgCat.{u} k ⥤ Type u)
    (f : S ⟶ forget (CommAlgCat.{u} k)) :
    IsPullback (hyperbolaBaseChange.fst S f) (hyperbolaBaseChange.snd S f)
      hyperbolaFamilyProj f :=
  IsPullback.of_forall_isPullback_app fun R =>
    IsPullback.of_isLimit (Types.pullbackLimitCone (hyperbolaFamilyProj.app R) (f.app R)).isLimit

/-- `σ₁` and `σ₂` are sections of `X → 𝔸¹`: `τ₁τ₂ ∘ σᵢ = id`; fails for `σ₁(t) = (1, 1)` or
`σ₂(t) = (t, t)`.
Catalogue: rt-not-canonical-sections-1-2-x-1. -/
theorem hyperbolaSection_comp_proj :
    hyperbolaSection₁ ≫ hyperbolaFamilyProj = 𝟙 (forget (CommAlgCat.{u} k)) ∧
      hyperbolaSection₂ ≫ hyperbolaFamilyProj = 𝟙 (forget (CommAlgCat.{u} k)) := by
  constructor <;> ext R t
  · exact one_mul (t : R)
  · exact mul_one (t : R)

/-- At `t = 0`, `σ₁(0) = (1, 0)` lies on the branch `X₀⁺ = {τ₂ = 0}` and not on `X₀⁻`, and
`σ₂(0) = (0, 1)` on `X₀⁻` and not on `X₀⁺`; fails if `σ₁` and `σ₂` are swapped or coincide.
Catalogue: rt-not-canonical-sections-1-2-x-1. -/
theorem hyperbolaSection_zero (R : CommAlgCat.{u} k) [Nontrivial R] :
    hyperbolaSection₁.app R (0 : R) ∈ hyperbolaFiberPos.obj R ∧
      hyperbolaSection₁.app R (0 : R) ∉ hyperbolaFiberNeg.obj R ∧
      hyperbolaSection₂.app R (0 : R) ∈ hyperbolaFiberNeg.obj R ∧
      hyperbolaSection₂.app R (0 : R) ∉ hyperbolaFiberPos.obj R :=
  ⟨rfl, one_ne_zero, rfl, one_ne_zero⟩

/-- `σ₁(t)` and `σ₂(t)` are the points at which `Interpolation`'s ring maps
`hyperbolaRing.evalSection₁/₂ : R[τ₁, τ₂]/(τ₁τ₂ − t) → R` evaluate (agreement).
Catalogue: rt-not-canonical-sections-1-2-x-1. -/
theorem hyperbolaSection_eq_evalSection (R : CommAlgCat.{u} k) (t : R) :
    ((hyperbolaRing.evalSection₁ t).hom (hyperbolaRing.τ R t 0),
        (hyperbolaRing.evalSection₁ t).hom (hyperbolaRing.τ R t 1)) =
        hyperbolaSection₁.app R t ∧
      ((hyperbolaRing.evalSection₂ t).hom (hyperbolaRing.τ R t 0),
        (hyperbolaRing.evalSection₂ t).hom (hyperbolaRing.τ R t 1)) =
        hyperbolaSection₂.app R t := by
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;>
    simp only [hyperbolaRing.evalSection₁, hyperbolaRing.evalSection₂] <;>
    erw [hyperbolaRing.lift_mk] <;>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, CommAlgCat.hom_id, AlgHom.id_toRingHom,
      Fin.isValue, MvPolynomial.map_X, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hyperbolaSection₁, hyperbolaSection₂,
      TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]

section Zastava

open AffineGrassmannian

variable (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- A point of `G(k((t)))` coming from the trivial subgroup `1 → G` (a bialgebra map
`H → k`) is the unit. -/
theorem ofAlgHom_comp_trivial (q : H →ₐc[k] k) (f : k →ₐ[k] LaurentSeries k) :
    Points.ofAlgHom k H (f.comp (q : H →ₐ[k] k)) = 1 :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h =>
    (f.commutes (q h)).trans
      (congrArg (algebraMap k (LaurentSeries k)) (CoalgHomClass.counit_comp_apply q h))))

/-- With `N = N⁻ = 1` (the counit `H → k`), `Z^{λ−λ}` is the single point `t^λ G(O)`, at any
`G`; fails if the opposite orbit is through `t^{−µ}` (sign) or the intersection is replaced by
something missing `t^λ`.
Catalogue: rt-def-zastava-space-3. -/
theorem zastavaSpace_trivial_self (lam : H →ₐc[k] LaurentPolynomial k) :
    zastavaSpace k H (Bialgebra.counitBialgHom k H) (Bialgebra.counitBialgHom k H) lam lam =
      {(QuotientGroup.mk (tPow k H lam) : AffineGrassmannian k H k)} := by
  ext x
  constructor
  · rintro ⟨⟨f, rfl⟩, -⟩
    beta_reduce
    rw [Set.mem_singleton_iff, ofAlgHom_comp_trivial, one_smul]
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨⟨Algebra.ofId k _, by beta_reduce; rw [ofAlgHom_comp_trivial, one_smul]⟩,
      ⟨Algebra.ofId k _, by beta_reduce; rw [ofAlgHom_comp_trivial, one_smul]⟩⟩

/-- With `N = 1` and `N⁻ = G` (the identity of `H`) the opposite orbit is all of `Gr_G(k)`, so
`Z^{λ−µ} = S_λ = {t^λ G(O)}` for all `λ, µ`; fails if the opposite orbit is taken for `N`
instead of `N⁻`.
Catalogue: rt-def-zastava-space-3. -/
theorem zastavaSpace_trivial_full (lam mu : H →ₐc[k] LaurentPolynomial k) :
    zastavaSpace k H (Bialgebra.counitBialgHom k H) (BialgHom.id k H) lam mu =
      {(QuotientGroup.mk (tPow k H lam) : AffineGrassmannian k H k)} := by
  ext x
  constructor
  · rintro ⟨⟨f, rfl⟩, -⟩
    beta_reduce
    rw [Set.mem_singleton_iff, ofAlgHom_comp_trivial, one_smul]
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨⟨Algebra.ofId k _, by beta_reduce; rw [ofAlgHom_comp_trivial, one_smul]⟩,
      ⟨WithConv.ofConv (tPow k H lam * (tPow k H mu)⁻¹).val, ?_⟩⟩
    have e : Points.ofAlgHom k H ((WithConv.ofConv (tPow k H lam * (tPow k H mu)⁻¹).val).comp
        (BialgHom.id k H : H →ₐ[k] H)) = tPow k H lam * (tPow k H mu)⁻¹ :=
      Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))
    beta_reduce
    rw [e, MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel_right]

/-- The image of `N(k((t))) → G(k((t)))` written as the points `f ∘ q` is the range of
`AffineFlag`'s `Points.comap`. -/
theorem range_ofAlgHom_comp_eq_range_comap {HB : Type*} [CommRing HB] [HopfAlgebra k HB]
    (q : H →ₐc[k] HB) :
    Set.range (fun f : HB →ₐ[k] LaurentSeries k =>
        Points.ofAlgHom k H (f.comp (q : H →ₐ[k] HB))) =
      Set.range (Points.comap k q (LaurentSeries k)) := by
  ext x
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨Points.ofAlgHom k HB f, Units.ext rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨WithConv.ofConv g.val, Units.ext rfl⟩

/-- `Z(λ, µ) = S_λ ∩ S⁻_µ` for `Satake.Family`'s semi-infinite orbits `semiInfiniteOrbit`
(agreement); fails if `zastavaSpace` drops an orbit, swaps `N` and `N⁻`, or moves a base point.
Catalogue: rt-def-zastava-space-3. -/
theorem zastavaSpace_eq_inter_semiInfiniteOrbit {HN HNm : Type*} [CommRing HN]
    [HopfAlgebra k HN] [CommRing HNm] [HopfAlgebra k HNm] (qN : H →ₐc[k] HN)
    (qNm : H →ₐc[k] HNm) (lam mu : H →ₐc[k] LaurentPolynomial k) :
    zastavaSpace k H qN qNm lam mu =
      semiInfiniteOrbit k H qN lam ∩ semiInfiniteOrbit k H qNm mu := by
  unfold zastavaSpace semiInfiniteOrbit
  congr 1
  · ext x
    constructor
    · rintro ⟨f, rfl⟩
      obtain ⟨g, hg⟩ := (range_ofAlgHom_comp_eq_range_comap H qN).le ⟨f, rfl⟩
      exact ⟨g, by simp only [hg]⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨f, hf⟩ := (range_ofAlgHom_comp_eq_range_comap H qN).ge ⟨g, rfl⟩
      exact ⟨f, by simp only [hf]⟩
  · ext x
    constructor
    · rintro ⟨f, rfl⟩
      obtain ⟨g, hg⟩ := (range_ofAlgHom_comp_eq_range_comap H qNm).le ⟨f, rfl⟩
      exact ⟨g, by simp only [hg]⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨f, hf⟩ := (range_ofAlgHom_comp_eq_range_comap H qNm).ge ⟨g, rfl⟩
      exact ⟨f, by simp only [hf]⟩

end Zastava

section Gm

variable (K : Type u) [CommRing K] [Nontrivial K]

/-- The coordinate `T ∈ K[T, T⁻¹]`. -/
abbrev coordT : LaurentPolynomial K := AddMonoidAlgebra.single (1 : ℤ) (1 : K)

/-- The trivial cocharacter `𝔾ₘ → 𝔾ₘ`, `T ↦ 1`. -/
abbrev cocharZero : LaurentPolynomial K →ₐc[K] LaurentPolynomial K :=
  (Bialgebra.unitBialgHom K (LaurentPolynomial K)).comp
    (Bialgebra.counitBialgHom K (LaurentPolynomial K))

/-- The identity cocharacter `𝔾ₘ → 𝔾ₘ`, `T ↦ T`. -/
abbrev cocharOne : LaurentPolynomial K →ₐc[K] LaurentPolynomial K := BialgHom.id K _

omit [Nontrivial K] in
/-- Evaluation of points of `𝔾ₘ` at `T` is multiplicative. -/
theorem val_mul_coordT (g h : LoopGroup K (LaurentPolynomial K) K) :
    (g * h).val (coordT K) = g.val (coordT K) * h.val (coordT K) := by
  rw [Units.val_mul]
  simp only [LaurentPolynomial.single_eq_C_mul_T, map_one, one_mul, AlgHom.convMul_apply,
    LaurentPolynomial.comul_T, Algebra.TensorProduct.lift_tmul]

/-- For `G = 𝔾ₘ` and `N = N⁻ = 1`, `Z^{λ−µ}` is empty for `λ = 1 ≠ 0 = µ` (for a torus
`Z^{λ−µ} ≠ ∅` iff `λ ⩾ µ` iff `λ = µ`), as `t G(O) ≠ G(O)`; fails if `Z` drops the opposite
orbit (then `Z = S_λ ∋ t G(O)`) or takes a union.
Catalogue: rt-def-zastava-space-3. -/
theorem zastavaSpace_Gm_one_zero :
    AffineGrassmannian.zastavaSpace K (LaurentPolynomial K)
      (Bialgebra.counitBialgHom K _) (Bialgebra.counitBialgHom K _)
      (cocharOne K) (cocharZero K) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro x ⟨⟨f, rfl⟩, ⟨g, hg⟩⟩
  beta_reduce at hg
  rw [ofAlgHom_comp_trivial, ofAlgHom_comp_trivial, one_smul, one_smul] at hg
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (QuotientGroup.eq.mp hg.symm)
  have h : AffineGrassmannian.tPow K _ (cocharZero K) =
      AffineGrassmannian.tPow K _ (cocharOne K) * ArcGroup.toLoopGroup K _ K a := by
    rw [ha, mul_inv_cancel_left]
  have h1 := congrArg (fun g : LoopGroup K (LaurentPolynomial K) K => (g.val (coordT K)).coeff 0) h
  simp only [val_mul_coordT] at h1
  have e0 : (AffineGrassmannian.tPow K _ (cocharZero K)).val (coordT K) = 1 := by
    show LaurentPolynomial.toLaurentSeriesAlgHom K
      (algebraMap K (LaurentPolynomial K) (Coalgebra.counit (coordT K))) = 1
    simp only [LaurentPolynomial.single_eq_C_mul_T, map_one, one_mul, LaurentPolynomial.counit_T]
  have e1 : (AffineGrassmannian.tPow K _ (cocharOne K)).val (coordT K) = HahnSeries.single 1 1 := by
    show LaurentPolynomial.toLaurentSeriesAlgHom K (AddMonoidAlgebra.single (1 : ℤ) (1 : K)) = _
    exact AddMonoidAlgebra.lift_of' _ (1 : ℤ)
  have ea : (ArcGroup.toLoopGroup K _ K a).val (coordT K) =
      HahnSeries.ofPowerSeries ℤ K (a.val (coordT K)) := rfl
  rw [e0, e1, ea] at h1
  have key := HahnSeries.coeff_single_mul_add (r := (1 : K))
    (x := HahnSeries.ofPowerSeries ℤ K (a.val (coordT K))) (a := -1) (b := 1)
  rw [show (-1 : ℤ) + 1 = 0 by norm_num, one_mul, PowerSeries.coeff_coe,
    if_pos (show (-1 : ℤ) < 0 by norm_num)] at key
  rw [HahnSeries.coeff_one, if_pos rfl, key] at h1
  exact one_ne_zero h1

end Gm

end AlgebraicGeometry.Zastava.Sanity
