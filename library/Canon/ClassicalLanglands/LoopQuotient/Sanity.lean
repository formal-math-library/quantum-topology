import Canon.ClassicalLanglands.LoopQuotient
import Canon.Lemmas.AffineGrassmannian.GeneralLinearTwo
import Canon.Lemmas.AffineGrassmannian.MultiplicativeGroup
import Canon.Lemmas.ClassicalLanglands.LoopQuotient.ReductiveCosets
import Canon.Lemmas.ClassicalLanglands.LoopQuotientSheaf.Descent
import Canon.Lemmas.FurtherNotions.LoopTests.ArcValues
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# Tests for the loop group, the arc group and the presheaf of cosets

Functoriality acts on coefficients, the arcs form a subgroup, and for `G = 𝔾_m` the powers of `t`
give distinct cosets over every field, while over the dual numbers the loop `1 + ε t⁻¹` gives a
coset that is not the base point but becomes it at `ε = 0`.  For `G = GL₂` an arc may be multiplied
to a loop on the right, but not on the left.  For a connected reductive group over `ℂ` the presheaf
of cosets is already a sheaf and an ind-projective ind-scheme: the affine Grassmannian.
-/

noncomputable section

universe u w

open CategoryTheory Opposite HopfAlgebra WithConv Polynomial
open scoped DualNumber TensorProduct

namespace AlgebraicGeometry.LoopQuotientTests

section General

variable (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H] {R S : CommAlgCat.{u} k}
  (φ : R ⟶ S)

/-- A change of parameters maps a loop coefficientwise. -/
theorem loopGroupFunctor_coeff (g : LoopGroup k H R) (h : H) (n : ℤ) :
    ((Units.val (((loopGroupPresheaf k H).map φ).hom g)).ofConv h).coeff n =
      φ.hom (((Units.val g).ofConv h).coeff n) :=
  rfl

/-- A change of parameters maps an arc coefficientwise. -/
theorem arcGroupFunctor_coeff (g : ArcGroup k H R) (h : H) (n : ℕ) :
    PowerSeries.coeff n ((Units.val (((arcGroupFunctor k H).map φ).hom g)).ofConv h) =
      φ.hom (PowerSeries.coeff n ((Units.val g).ofConv h)) := by
  change PowerSeries.coeff n (PowerSeries.mapAlgHom φ.hom ((Units.val g).ofConv h)) = _
  simp [PowerSeries.mapAlgHom_apply]

/-- An arc is seen as the loop with the same coefficients. -/
theorem arcGroupToLoopGroup_apply (g : ArcGroup k H R) (h : H) :
    (Units.val (((arcGroupToLoopGroup k H).app R).hom g)).ofConv h =
      HahnSeries.ofPowerSeries ℤ R ((Units.val g).ofConv h) :=
  rfl

/-- Arcs inject into loops. -/
theorem arcGroupToLoopGroup_injective :
    Function.Injective ((arcGroupToLoopGroup k H).app R).hom := by
  intro a b hab
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => ?_))
  exact HahnSeries.ofPowerSeries_injective
    (congrArg (fun u : LoopGroup k H R => (Units.val u).ofConv x) hab)

/-- The coset of a loop maps to the coset of its image. -/
theorem loopCosetFunctor_map_ofLoop (g : LoopGroup k H R) :
    (loopCosetFunctor k H).map φ (AffineGrassmannian.ofLoop k H R g) =
      AffineGrassmannian.ofLoop k H S (((loopGroupPresheaf k H).map φ).hom g) :=
  rfl

/-- An arc gives the base coset. -/
theorem loopCosetFunctor_arc (g : ArcGroup k H R) :
    AffineGrassmannian.ofLoop k H R (((arcGroupToLoopGroup k H).app R).hom g) =
      AffineGrassmannian.ofLoop k H R 1 := by
  refine QuotientGroup.eq.2 ⟨g⁻¹, ?_⟩
  rw [mul_one, map_inv]
  rfl

/-- Two loops have the same coset exactly if they differ by an arc on the right. -/
theorem loopCosetFunctor_ofLoop_eq_iff (g g' : LoopGroup k H R) :
    (AffineGrassmannian.ofLoop k H R g : (loopCosetFunctor k H).obj R) =
        AffineGrassmannian.ofLoop k H R g' ↔
      ∃ a : ArcGroup k H R, g' = g * ArcGroup.toLoopGroup k H R a :=
  QuotientGroup.eq.trans ⟨fun ⟨a, ha⟩ => ⟨a, eq_mul_of_inv_mul_eq ha.symm⟩,
    fun ⟨a, ha⟩ => ⟨a, eq_inv_mul_of_mul_eq ha.symm⟩⟩

/-- **The action `LG × Gr → Gr`**: loops act on the cosets on the left, naturally in the algebra. -/
theorem loopCosetFunctor_action :
    ∃! act : ∀ R : CommAlgCat.{u} k,
        LoopGroup k H R → (loopCosetFunctor k H).obj R → (loopCosetFunctor k H).obj R,
      (∀ R g x, act R g (AffineGrassmannian.ofLoop k H R x) =
        AffineGrassmannian.ofLoop k H R (g * x)) ∧
      ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S) g c, (loopCosetFunctor k H).map φ (act R g c) =
        act S (((loopGroupPresheaf k H).map φ).hom g) ((loopCosetFunctor k H).map φ c) := by
  refine ⟨fun R g => (g • · : AffineGrassmannian k H R → AffineGrassmannian k H R),
    ⟨fun _ _ _ => rfl, fun {R S} φ g c => ?_⟩, fun act h => ?_⟩
  · induction (c : AffineGrassmannian k H R) using QuotientGroup.induction_on with
    | H x =>
      exact congrArg (AffineGrassmannian.ofLoop k H S)
        (map_mul ((loopGroupPresheaf k H).map φ).hom g x)
  · funext R g c
    induction (c : AffineGrassmannian k H R) using QuotientGroup.induction_on with
    | H x => exact h.1 R g x

/-- **Formal smoothness**: for a smooth group every coset lifts along a square-zero extension. -/
theorem loopCosetFunctor_formallySmooth [Algebra.FormallySmooth k H]
    (hφ : Function.Surjective φ.hom) (hφ' : ∀ a b, φ.hom a = 0 → φ.hom b = 0 → a * b = 0) :
    Function.Surjective ((loopCosetFunctor k H).map φ) := by
  intro (c : AffineGrassmannian k H S)
  induction c using QuotientGroup.induction_on with
  | H g =>
    let ψ := LaurentSeries.mapCoeffAlgHom φ.hom
    have hψ : Function.Surjective ψ := fun y => by
      classical
      choose s hs using hφ
      let s' : S → R := fun y => if y = 0 then 0 else s y
      have hs' : ∀ y, φ.hom (s' y) = y := fun y => by
        by_cases hy : y = 0
        · simp [s', hy]
        · simp [s', hy, hs]
      refine ⟨⟨fun n => s' (y.coeff n), y.isPWO_support.mono fun n hn hy => hn (by simp [s', hy])⟩,
        HahnSeries.ext (funext fun n => hs' _)⟩
    have hψ' : IsNilpotent (RingHom.ker (ψ : LaurentSeries R →+* LaurentSeries S)) := by
      refine ⟨2, ?_⟩
      rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
      intro x hx y hy
      refine HahnSeries.ext (funext fun n => ?_)
      rw [HahnSeries.coeff_mul]
      exact Finset.sum_eq_zero fun p _ => hφ' _ _
        (congrArg (fun z => z.coeff p.1) (RingHom.mem_ker.1 hx))
        (congrArg (fun z => z.coeff p.2) (RingHom.mem_ker.1 hy))
    refine ⟨AffineGrassmannian.ofLoop k H R (Points.ofAlgHom k H
      (Algebra.FormallySmooth.liftOfSurjective g.val.ofConv ψ hψ hψ')),
        congrArg (AffineGrassmannian.ofLoop k H S) (Units.ext (WithConv.ofConv_injective ?_))⟩
    exact Algebra.FormallySmooth.comp_liftOfSurjective _ ψ hψ hψ'

/-- The loops at `R` are all algebra maps `H → R((t))`: each of them is invertible. -/
theorem loopGroupPresheaf_bijective_algHom :
    Function.Bijective fun g : LoopGroup k H R => (Units.val g).ofConv :=
  ⟨fun _ _ h => Units.ext (WithConv.ofConv_injective h),
    fun f => ⟨Points.ofAlgHom k H f, AlgHom.ext fun _ => rfl⟩⟩

/-- For `𝔾_m` the arcs are the units of `R⟦t⟧`, naturally in `R`. -/
theorem arcGroupFunctor_gm :
    (Function.Bijective fun g : (arcGroupFunctor k (LaurentPolynomial k)).obj R =>
        gmPointValue k (PowerSeries R) g) ∧
      ∀ g, gmPointValue k (PowerSeries S)
          (((arcGroupFunctor k (LaurentPolynomial k)).map φ).hom g) =
        Units.map (PowerSeries.mapAlgHom φ.hom : PowerSeries R →* PowerSeries S)
          (gmPointValue k (PowerSeries R) g) :=
  FurtherNotions.arcGroupFunctor_gm φ

variable {H} in
/-- For `𝔾_a` the arcs are the power series with their addition: the functions on `𝔾_a` are the
polynomials in one primitive element. -/
theorem arcGroupFunctor_ga (e : k[X] ≃ₐ[k] H)
    (he : Coalgebra.comul (R := k) (e X) = e X ⊗ₜ[k] 1 + 1 ⊗ₜ e X) :
    (Function.Bijective fun g : (arcGroupFunctor k H).obj R => (Units.val g).ofConv (e X)) ∧
      ∀ g g' : (arcGroupFunctor k H).obj R, (Units.val (g * g')).ofConv (e X) =
        (Units.val g).ofConv (e X) + (Units.val g').ofConv (e X) :=
  FurtherNotions.arcGroupFunctor_ga e he R

variable {H} in
/-- For `𝔾_a` the loops are the Laurent series with their addition. -/
theorem loopGroupPresheaf_ga (e : k[X] ≃ₐ[k] H)
    (he : Coalgebra.comul (R := k) (e X) = e X ⊗ₜ[k] 1 + 1 ⊗ₜ e X) :
    (Function.Bijective fun g : (loopGroupPresheaf k H).obj R => (Units.val g).ofConv (e X)) ∧
      ∀ g g' : (loopGroupPresheaf k H).obj R, (Units.val (g * g')).ofConv (e X) =
        (Units.val g).ofConv (e X) + (Units.val g').ofConv (e X) :=
  FurtherNotions.points_ga e he (LaurentSeries R)

/-- For `𝔾_m` the loops are the units of `R((t))`, naturally in `R`. -/
theorem loopGroupPresheaf_gm :
    Function.Bijective (gmPointValue k (LaurentSeries R)) ∧
      ∀ g : LoopGroup k (LaurentPolynomial k) R,
        gmPointValue k (LaurentSeries S) (((loopGroupPresheaf k (LaurentPolynomial k)).map φ).hom g) =
          Units.map (LaurentSeries.mapCoeffAlgHom φ.hom : LaurentSeries R →* LaurentSeries S)
            (gmPointValue k (LaurentSeries R) g) :=
  ⟨gmPointValue_bijective k _, fun g => gmPointValue_pointsMap k _ g⟩

/-- The cosets embed in their fppf sheafification `LG/L⁺G` at every algebra, every point of which
is locally a coset: the sheaf adds only the gluings. -/
theorem loopCosetFunctor_separated (R : CommAlgCat.{u} k) :
    Function.Injective (fun c : (loopCosetFunctor k H).obj R =>
      (toSheafify (affineFppfTopology (CommRingCat.of k))
        (unopUnop _ ⋙ loopCosetFunctor k H ⋙ uliftFunctor.{u + 1})).app (op (op R))
          (ULift.up c)) := by
  intro (a : AffineGrassmannian k H R) (b : AffineGrassmannian k H R) h
  induction a using QuotientGroup.induction_on with
  | H g =>
    induction b using QuotientGroup.induction_on with
    | H g' => exact QuotientGroup.eq.2 ((loopQuotientPoint_eq_iff k H R g g').1 h)

end General

/-- For `k = ℂ` the value at `ℂ` is the coset space `G(K)/G(O)` with `K = ℂ((t))` and
`O = ℂ⟦t⟧`. -/
theorem loopCosetFunctor_complex (H : Type) [CommRing H] [HopfAlgebra ℂ H] :
    ∃ e : (loopCosetFunctor ℂ H).obj (CommAlgCat.of ℂ ℂ) ≃
        Points ℂ H (LaurentSeries ℂ) ⧸
          (pointsMap ℂ H (LaurentSeries.ofPowerSeriesAlgHom ℂ ℂ)).range,
      ∀ g, e (AffineGrassmannian.ofLoop ℂ H ℂ g) = g :=
  ⟨Equiv.refl _, fun _ => rfl⟩

section Reductive

variable (k H : Type u) [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)]

/-- **The cosets are the affine Grassmannian**: for a connected reductive group over an
algebraically closed field of characteristic zero, such as `ℂ`, the presheaf of cosets is already a
sheaf, for the fpqc topology too, so sheafification adds no points at any algebra. -/
theorem loopCosetFunctor_isSheaf (hH : IsReductive k H) :
    Presheaf.IsSheaf (affineFpqcTopology (CommRingCat.of k))
        (unopUnop _ ⋙ loopCosetFunctor k H ⋙ uliftFunctor.{u + 1}) ∧
      ∀ R : CommAlgCat.{u} k, Function.Bijective fun c : (loopCosetFunctor k H).obj R =>
        (toSheafify (affineFppfTopology (CommRingCat.of k))
          (unopUnop _ ⋙ loopCosetFunctor k H ⋙ uliftFunctor.{u + 1})).app (op (op R))
            (ULift.up c) := by
  refine ⟨(isSheaf_iff_isSheaf_of_type _ _).2 hH.isSheaf_loopCosets, fun R => ?_⟩
  have := isIso_toSheafify (affineFppfTopology (CommRingCat.of k))
    ((isSheaf_iff_isSheaf_of_type _ _).2 (Presieve.isSheaf_of_le _
      affineFppfTopology_le_affineFpqcTopology hH.isSheaf_loopCosets))
  exact ((isIso_iff_bijective _).1 inferInstance).comp Equiv.ulift.symm.bijective

/-- For a connected reductive group the functor of cosets is an ind-projective ind-scheme. -/
theorem loopCosetFunctor_isIndProjective (hH : IsReductive k H)
    (p : loopCosetFunctor k H ⋙ uliftFunctor.{w} ⟶
      (Scheme.schemePoints (CommRingCat.of k)).obj (Over.mk (𝟙 _)) ⋙ uliftFunctor.{w}) :
    IsIndProjectiveOnAlgebras.{u, w} (k := CommRingCat.of k) p :=
  hH.isIndProjective_loopCosets p

end Reductive

section MultiplicativeGroup

variable (F : Type u) [Field F]

/-- For `𝔾_m` the cosets over a field are the powers of `t`: there is more than one. -/
theorem loopCosetFunctor_gm_bijective :
    Function.Bijective fun n : ℤ => (AffineGrassmannian.ofLoop F (LaurentPolynomial F) F
        (gmPointOfUnit F (LaurentSeries F) (LaurentSeries.singleUnit F n)) :
      (loopCosetFunctor F (LaurentPolynomial F)).obj (CommAlgCat.of F F)) :=
  HopfAlgebra.bijective_mk_gmPointOfUnit_singleUnit F (LaurentSeries.ofPowerSeriesAlgHom F F)
    fun _ => rfl

/-- The series `1 + a₀ t + a₁ t² + ⋯` with coefficients `0` and `1` read from `a`. -/
def binarySeries (a : ℕ → Bool) : (PowerSeries F)ˣ :=
  IsUnit.unit (show IsUnit (1 + PowerSeries.X * PowerSeries.mk fun n => if a n then (1 : F) else 0)
    from PowerSeries.isUnit_iff_constantCoeff.2 (by simp))

/-- A series is determined by its digits. -/
theorem binarySeries_injective : Function.Injective (binarySeries F) := by
  intro a b h
  funext n
  have h1 := congrArg (PowerSeries.coeff (n + 1)) (congrArg Units.val h)
  simp only [binarySeries, IsUnit.unit_spec, map_add, PowerSeries.coeff_one,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk] at h1
  cases ha : a n <;> cases hb : b n <;> simp [ha, hb] at h1 ⊢

/-- The sequences of zeros and ones are uncountably many, by the diagonal argument. -/
theorem uncountable_nat_bool : Uncountable (ℕ → Bool) :=
  ⟨fun h => by
    obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨n, hn⟩ := hg fun m => !(g m m)
    simpa using congrFun hn n⟩

/-- The arcs of `𝔾_m` are uncountably many over every field: they are the units of `F⟦t⟧`. -/
theorem arcGroupFunctor_gm_uncountable :
    Uncountable ((arcGroupFunctor F (LaurentPolynomial F)).obj (CommAlgCat.of F F)) :=
  haveI := uncountable_nat_bool
  Function.Injective.uncountable (α := ℕ → Bool)
    (f := fun a => gmPointOfUnit F (PowerSeries F) (binarySeries F a)) fun a b h =>
      binarySeries_injective F (by simpa using congrArg (gmPointValue F (PowerSeries F)) h)

/-- The loops of `𝔾_m` are uncountably many over every field: they are the units of `F((t))`. -/
theorem loopGroupPresheaf_gm_uncountable :
    Uncountable ((loopGroupPresheaf F (LaurentPolynomial F)).obj (CommAlgCat.of F F)) :=
  haveI := uncountable_nat_bool
  Function.Injective.uncountable (α := ℕ → Bool)
    (f := fun a => gmPointOfUnit F (LaurentSeries F)
      (Units.map (HahnSeries.ofPowerSeries ℤ F : PowerSeries F →* LaurentSeries F)
        (binarySeries F a))) fun a b h =>
      binarySeries_injective F (Units.map_injective HahnSeries.ofPowerSeries_injective
        (by simpa using congrArg (gmPointValue F (LaurentSeries F)) h))

/-- The cosets of `𝔾_m` are countably many over every field, though the loops are not. -/
theorem loopCosetFunctor_gm_countable :
    Countable ((loopCosetFunctor F (LaurentPolynomial F)).obj (CommAlgCat.of F F)) :=
  (loopCosetFunctor_gm_bijective F).2.countable

/-- The cosets of `𝔾_m` are infinitely many over every field. -/
theorem loopCosetFunctor_gm_infinite :
    Infinite ((loopCosetFunctor F (LaurentPolynomial F)).obj (CommAlgCat.of F F)) :=
  Infinite.of_injective _ (loopCosetFunctor_gm_bijective F).1

/-- The unit `1 + ε t⁻¹` of the Laurent series over the dual numbers. -/
def nilpotentPole : (LaurentSeries F[ε])ˣ where
  val := 1 + HahnSeries.single (-1 : ℤ) (DualNumber.eps : F[ε])
  inv := 1 - HahnSeries.single (-1 : ℤ) (DualNumber.eps : F[ε])
  val_inv := by
    rw [add_mul, one_mul, mul_sub, mul_one, HahnSeries.single_mul_single, DualNumber.eps_mul_eps]
    simp
  inv_val := by
    rw [sub_mul, one_mul, mul_add, mul_one, HahnSeries.single_mul_single, DualNumber.eps_mul_eps]
    simp

/-- Over the dual numbers the loop `1 + ε t⁻¹` is no arc, so its coset is not the base point:
the affine Grassmannian of `𝔾_m` is not reduced. -/
theorem nilpotentPole_ne :
    AffineGrassmannian.ofLoop F (LaurentPolynomial F) F[ε]
        (gmPointOfUnit F (LaurentSeries F[ε]) (nilpotentPole F)) ≠
      AffineGrassmannian.ofLoop F (LaurentPolynomial F) F[ε] 1 := by
  intro h
  obtain ⟨a, ha⟩ := QuotientGroup.eq.1 h.symm
  rw [inv_one, one_mul] at ha
  have h2 := congrArg (fun g => (gmPointValue F (LaurentSeries F[ε]) g :
    LaurentSeries F[ε]).coeff (-1)) ha
  simp only [gmPointValue_gmPointOfUnit] at h2
  rw [show ArcGroup.toLoopGroup F (LaurentPolynomial F) F[ε] a =
    pointsMap F (LaurentPolynomial F) (LaurentSeries.ofPowerSeriesAlgHom F F[ε]) a from rfl,
    gmPointValue_pointsMap] at h2
  have h3 : (HahnSeries.ofPowerSeries ℤ F[ε]
      (gmPointValue F (PowerSeries F[ε]) a : PowerSeries F[ε])).coeff (-1) = 0 := by
    rw [PowerSeries.coeff_coe, if_pos (by omega)]
  have h4 := h3.symm.trans h2
  simp [nilpotentPole] at h4
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h4.symm)

end MultiplicativeGroup

section GeneralLinear

open HopfPoint

variable (F : Type u) [Field F]

/-- The loop of `GL₂` with the rows `(t, c)` and `(0, 1)`. -/
def triangularLoop (c : F) : LoopGroup F (GLTwo F) F :=
  GLTwo.pointOfMatrix (!![HahnSeries.single 1 1, HahnSeries.C c; 0, 1] : Matrix _ _ _) (by simp)

theorem triangularLoop_val_x (c : F) (i j : Fin 2) :
    (Units.val (triangularLoop F c)).ofConv (GLTwo.x i j) =
      (!![HahnSeries.single 1 1, HahnSeries.C c; 0, 1] : Matrix _ _ (LaurentSeries F)) i j :=
  GLTwo.pointOfMatrix_val_x _ _ i j

/-- For `GL₂` the loops with the rows `(t, c)` and `(0, 1)` have distinct cosets, though they
differ by arcs on the left. -/
theorem ofLoop_triangularLoop_injective : Function.Injective fun c =>
    (AffineGrassmannian.ofLoop F (GLTwo F) F (triangularLoop F c) :
      (loopCosetFunctor F (GLTwo F)).obj (CommAlgCat.of F F)) := by
  intro c d h
  obtain ⟨a, ha⟩ := (loopCosetFunctor_ofLoop_eq_iff F (GLTwo F) (R := CommAlgCat.of F F) _ _).1 h
  have hx : ∀ i j, (Units.val (ArcGroup.toLoopGroup F (GLTwo F) F a)).ofConv (GLTwo.x i j) =
        HahnSeries.ofPowerSeries ℤ F ((Units.val a).ofConv (GLTwo.x i j)) := fun _ _ => rfl
  have h01 := congrArg (fun u : LoopGroup F (GLTwo F) F => (Units.val u).ofConv (GLTwo.x 0 1)) ha
  have h11 := congrArg (fun u : LoopGroup F (GLTwo F) F => (Units.val u).ofConv (GLTwo.x 1 1)) ha
  simp only [GLTwo.mul_val_x, Fin.sum_univ_two, hx, triangularLoop_val_x] at h01 h11
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add, one_mul] at h01 h11
  rw [← h11, mul_one, ← HahnSeries.ofPowerSeries_C, ← HahnSeries.ofPowerSeries_C,
    ← HahnSeries.ofPowerSeries_X, ← map_mul, ← map_add] at h01
  have h1 := congrArg (PowerSeries.constantCoeff (R := F)) (HahnSeries.ofPowerSeries_injective h01)
  simpa using h1.symm

/-- For `GL₂` there are uncountably many cosets over an uncountable field, though the arcs have
only countably many double cosets. -/
theorem loopCosetFunctor_glTwo_uncountable [Uncountable F] :
    Uncountable ((loopCosetFunctor F (GLTwo F)).obj (CommAlgCat.of F F)) :=
  (ofLoop_triangularLoop_injective F).uncountable

end GeneralLinear

end AlgebraicGeometry.LoopQuotientTests

end
