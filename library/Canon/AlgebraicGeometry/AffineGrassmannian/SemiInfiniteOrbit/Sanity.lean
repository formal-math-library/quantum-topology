import Canon.AlgebraicGeometry.AffineGrassmannian.SemiInfiniteOrbit
import Canon.Lemmas.ComplementaryLemmas.Torsor.SquareRoot
import Mathlib.Algebra.DualNumber

noncomputable section

universe u

open CategoryTheory HopfAlgebra AlgebraicGeometry AlgebraicGeometry.AffineGrassmannian
open scoped TensorProduct DualNumber

namespace SemiInfiniteOrbitSanity

/-- Non-instance: `ℤ → 0` is not a Zariski cover (the `fᵢ` must generate the unit ideal).
Catalogue: rt-def-locally-trivial-torsor. -/
theorem not_isCover_zariski_zero :
    ¬ Prestack.CoverKind.zariski.IsCover (Int.castRingHom PUnit.{1}) := by
  rintro ⟨n, f, hspan, e, -⟩
  obtain ⟨j, hj⟩ : ∃ j, f j ≠ 0 := by
    by_contra! h
    have hbot : Ideal.span (Set.range f) = ⊥ :=
      Ideal.span_eq_bot.2 (by rintro _ ⟨j, rfl⟩; exact h j)
    exact bot_ne_top (hbot.symm.trans hspan)
  have hinj := IsLocalization.injective (Localization.Away (f j))
    (powers_le_nonZeroDivisors_of_noZeroDivisors hj)
  have h01 : (0 : Localization.Away (f j)) ≠ 1 := by
    simpa only [map_zero, map_one] using hinj.ne (zero_ne_one (α := ℤ))
  exact h01 (congrFun (e.symm.injective (Subsingleton.elim (e.symm 0) (e.symm 1))) j)

/-- The identity chart `R → R` is a Zariski cover (`n = 1`, `f₀ = 1`). -/
lemma isCover_zariski_id (R : Type u) [CommRing R] :
    Prestack.CoverKind.zariski.IsCover (RingHom.id R) := by
  refine ⟨1, fun _ => 1, by simp only [Set.range_const, Ideal.span_singleton_one], ?_⟩
  let A := IsLocalization.atOne R (Localization.Away (1 : R))
  refine ⟨A.toRingEquiv.trans (RingEquiv.piUnique fun _ : Fin 1 => Localization.Away (1 : R)).symm,
    fun r => funext fun i => ?_⟩
  obtain rfl := Subsingleton.elim i default
  exact A.commutes r

/-- `ℚ[ε]` is finite over `ℚ` (it is `ℚ × ℚ` as a module). -/
instance : Module.Finite ℚ ℚ[ε] := inferInstanceAs (Module.Finite ℚ (ℚ × ℚ))

/-- Non-instance: `ℚ → ℚ[ε]` is an fppf cover (free of rank 2) but not a Zariski cover: a finite
product of localisations of `ℚ` is reduced, and `ε² = 0`.
Catalogue: rt-def-locally-trivial-torsor. -/
theorem isCover_fppf_not_zariski_dualNumber :
    Prestack.CoverKind.fppf.IsCover (algebraMap ℚ ℚ[ε]) ∧
      ¬ Prestack.CoverKind.zariski.IsCover (algebraMap ℚ ℚ[ε]) := by
  refine ⟨⟨RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance,
    RingHom.finitePresentation_algebraMap.2
      (Algebra.FinitePresentation.of_finiteType.1 inferInstance)⟩, ?_⟩
  rintro ⟨n, f, -, e, -⟩
  have : IsReduced ℚ[ε] := isReduced_of_injective e e.injective
  have h0 : (ε : ℚ[ε]) = 0 :=
    IsReduced.eq_zero _ ⟨2, by rw [pow_two, DualNumber.eps_mul_eps]⟩
  simpa only [DualNumber.snd_eps, TrivSqZeroExt.snd_zero, one_ne_zero] using
    congrArg TrivSqZeroExt.snd h0

section RealTwist

open ComplementaryLemmas.Torsor

/-- `ℂ` is étale over `ℝ` (finite separable). -/
instance : Algebra.Etale ℝ ℂ where
  formallyEtale := Algebra.FormallyEtale.of_isSeparable ℝ ℂ
  finitePresentation := Algebra.FinitePresentation.of_finiteType.1 inferInstance

/-- Characterisation (cover kinds differ): over the real numbers the square roots of `-1` form a
torsor under the square roots of `1` that is étale-locally trivial (chart `R → R ⊗[ℝ] ℂ`, where
`-1 = (1 ⊗ i)²`) but not Zariski-locally trivial: at `R = ℝ` a Zariski chart `R' ≅ ∏ ℝ_{fᵢ}` has an
`ℝ`-point through a unit `fⱼ`, and `-1` has no real square root.
Catalogue: rt-def-locally-trivial-torsor. -/
theorem isLocallyTrivialTorsor_etale_not_zariski :
    Prestack.IsLocallyTrivialTorsor .etale (unitRoots ℝ) (squareRootsProj (-1 : ℝ)) ∧
      ¬ Prestack.IsLocallyTrivialTorsor .zariski (unitRoots ℝ) (squareRootsProj (-1 : ℝ)) := by
  have hu : IsUnit (-1 : ℝ) := isUnit_one.neg
  have hI : Complex.I * Complex.I = algebraMap ℝ ℂ (-1) := Complex.I_mul_I.trans (by simp)
  refine ⟨⟨isTorsor_squareRoots hu hI, fun R _ => ⟨CommAlgCat.of ℝ (R ⊗[ℝ] ℂ),
    CommAlgCat.ofHom Algebra.TensorProduct.includeLeft,
    ⟨RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance,
      RingHom.etale_algebraMap.2 inferInstance⟩,
    squareRootsBaseChange hI R, rfl, fun S _ r _ => existsUnique_smul_squareRoots hu S _ r⟩⟩,
    fun ⟨_, h⟩ => ?_⟩
  obtain ⟨R', φ, ⟨n, f, hspan, e, -⟩, ⟨r, hr⟩, -⟩ := h (CommAlgCat.of ℝ ℝ) PUnit.unit
  obtain ⟨j, hj⟩ : ∃ j, f j ≠ 0 := by
    by_contra! h0
    have hbot : Ideal.span (Set.range f) = ⊥ :=
      Ideal.span_eq_bot.2 (by rintro _ ⟨j, rfl⟩; exact h0 j)
    exact bot_ne_top (hbot.symm.trans hspan)
  let ev : R' →+* ℝ := (IsLocalization.Away.lift (f j) (g := RingHom.id ℝ)
    (Ne.isUnit hj)).comp ((Pi.evalRingHom _ j).comp e.toRingHom)
  have h1 : ev r * ev r = -1 := by rw [← map_mul, hr, map_neg, map_one, map_neg, map_one]
  nlinarith [mul_self_nonneg (ev r)]

end RealTwist

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})

/-- The underlying prestack of sets of a `k`-group. -/
abbrev underlying : CommAlgCat.{u} k ⥤ Type u := G ⋙ forget GrpCat

/-- `G(R)` acting on the points of its underlying prestack by left multiplication. -/
instance (R : CommAlgCat.{u} k) : MulAction (G.obj R) ((underlying G).obj R) :=
  inferInstanceAs (MulAction (G.obj R) (G.obj R))

/-- The structure map `G → pt`. -/
def toPoint : underlying G ⟶ (Functor.const (CommAlgCat.{u} k)).obj PUnit.{u + 1} where
  app _ := TypeCat.ofHom fun _ => PUnit.unit

/-- Degenerate: the trivial torsor `G → pt` (`G` acting on itself) is Zariski-locally trivial.
Catalogue: rt-def-locally-trivial-torsor. -/
theorem isLocallyTrivialTorsor_trivial :
    Prestack.IsLocallyTrivialTorsor .zariski G (toPoint G) := by
  have key : ∀ (S : CommAlgCat.{u} k) (e : (underlying G).obj S),
      ∃! g : G.obj S, g • (1 : G.obj S) = e := fun S e =>
    ⟨e, mul_one e, fun g hg => (mul_one g).symm.trans hg⟩
  have hone : ∀ (R S : CommAlgCat.{u} k) (ψ : R ⟶ S),
      (underlying G).map ψ (1 : G.obj R) = 1 := fun _ _ ψ => map_one (G.map ψ).hom
  refine ⟨⟨fun f g e => map_mul (G.map f).hom g e, fun _ _ => rfl,
      fun R _ => ⟨R, 𝟙 R, ?_, (1 : G.obj R), rfl, fun S ψ e _ => ?_⟩,
      fun hG R S φ hφ x e _ he => ?_⟩,
    fun R _ => ⟨R, 𝟙 R, isCover_zariski_id R, (1 : G.obj R), rfl, fun S ψ e _ => ?_⟩⟩
  · exact Module.FaithfullyFlat.self R
  · rw [hone]; exact key S e
  · obtain ⟨g, hg, hu⟩ := hG φ hφ e he
    exact ⟨g, ⟨rfl, hg⟩, fun p hp => hu p hp.2⟩
  · rw [hone]; exact key S e

section Thick

variable {k H R : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]

/-- Right translation by a negative loop `G(R[t⁻¹])` does not move a point of `LG/L⁻G`.
Catalogue: rt-def-thick-affine-grassmannian. -/
theorem thick_mk_mul_oppositeArc (x : LoopGroup k H R) (g : OppositeArcGroup k H R) :
    (QuotientGroup.mk (x * OppositeArcGroup.toLoopGroup k H R g) :
      ThickAffineGrassmannian k H R) = QuotientGroup.mk x :=
  QuotientGroup.mk_mul_of_mem x ⟨g, rfl⟩

/-- Degenerate: for the trivial group (`H = k`) the thick Grassmannian is a point.
Catalogue: rt-def-thick-affine-grassmannian. -/
theorem subsingleton_thick_trivial : Subsingleton (ThickAffineGrassmannian k k R) := by
  have : Subsingleton (LoopGroup k k R) :=
    ⟨fun a b => Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _))⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  rw [Subsingleton.elim a b]

/-- A polynomial in `t⁻¹` has no `t¹` term. -/
lemma coeff_one_ofPolynomialInv (p : Polynomial k) :
    (LaurentSeries.ofPolynomialInvAlgHom k k p).coeff 1 = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, HahnSeries.coeff_add, hp, hq, add_zero]
  | monomial m a =>
    have hC : LaurentSeries.ofPolynomialInvAlgHom k k (Polynomial.C a) = HahnSeries.C a :=
      Polynomial.eval₂_C _ _
    have hX : LaurentSeries.ofPolynomialInvAlgHom k k Polynomial.X = HahnSeries.single (-1) 1 :=
      Polynomial.eval₂_X _ _
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hC, hX, HahnSeries.single_pow,
      HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_single_of_ne, smul_zero]
    simp only [smul_neg, nsmul_eq_mul, mul_one]
    omega

/-- Non-instance: for `𝔾_m` (`H = k[T, T⁻¹]`, `k ≠ 0`) the class of `t`, the point `t^λ` of the
identity cocharacter, is not the class of `1` in `LG/L⁻G`: `t` is not a unit of `k[t⁻¹]`.
Catalogue: rt-def-thick-affine-grassmannian. -/
theorem thick_tPow_id_ne_one [Nontrivial k] :
    (QuotientGroup.mk (tPow k (LaurentPolynomial k) (BialgHom.id k _)) :
      ThickAffineGrassmannian k (LaurentPolynomial k) k) ≠ QuotientGroup.mk 1 := by
  intro h
  obtain ⟨g, hg⟩ : tPow k (LaurentPolynomial k) (BialgHom.id k _) ∈
      (OppositeArcGroup.toLoopGroup k (LaurentPolynomial k) k).range := by
    rw [← QuotientGroup.eq_one_iff]; exact h
  have hT := congrArg (fun x : LoopGroup k (LaurentPolynomial k) k =>
    ((x : WithConv (LaurentPolynomial k →ₐ[k] LaurentSeries k)).ofConv
      (LaurentPolynomial.T 1)).coeff 1) hg
  change (LaurentSeries.ofPolynomialInvAlgHom k k
      ((g : WithConv (LaurentPolynomial k →ₐ[k] Polynomial k)).ofConv
        (LaurentPolynomial.T 1))).coeff 1 =
    (LaurentPolynomial.toLaurentSeriesAlgHom k (LaurentPolynomial.T 1)).coeff 1 at hT
  rw [coeff_one_ofPolynomialInv, LaurentPolynomial.toLaurentSeriesAlgHom,
    show LaurentPolynomial.T (R := k) 1 = AddMonoidAlgebra.single 1 1 from rfl,
    AddMonoidAlgebra.lift_single, Algebra.smul_def, map_one, one_mul] at hT
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, HahnSeries.coeff_single_same] at hT
  exact zero_ne_one hT

end Thick

section Minuscule

/-- The character `e₁ - e₂`. -/
abbrev αGL : Module.Dual ℤ (ℤ × ℤ) := LinearMap.fst ℤ ℤ ℤ - LinearMap.snd ℤ ℤ ℤ

/-- The root datum of `GL₂`: roots `±(e₁ - e₂)`, coroots `±(1, -1)`. -/
def gl2Datum : RootPairing Bool ℤ (Module.Dual ℤ (ℤ × ℤ)) (ℤ × ℤ) where
  toLinearMap := LinearMap.id
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.id
  root := ⟨fun b => if b then αGL else -αGL, by
    intro a b h
    have := LinearMap.congr_fun h (1, 0)
    cases a <;> cases b <;>
      first
      | rfl
      | simp only [Bool.false_eq_true, ↓reduceIte, neg_sub, LinearMap.sub_apply,
          LinearMap.snd_apply, LinearMap.fst_apply, zero_sub, Int.reduceNeg, sub_zero,
          reduceCtorEq] at this⟩
  coroot := ⟨fun b => if b then (1, -1) else (-1, 1), by
    intro a b h; cases a <;> cases b <;>
      simp_all only [Bool.false_eq_true, ↓reduceIte, Int.reduceNeg, Prod.mk.injEq, reduceCtorEq,
        and_self]⟩
  root_coroot_two i := by cases i <;> rfl
  reflectionPerm _ := Equiv.swap true false
  reflectionPerm_root i j := by
    cases i <;> cases j <;> ext <;>
      simp only [neg_sub, Function.Embedding.coeFn_mk, Bool.false_eq_true, ↓reduceIte,
        LinearMap.id_coe, id_eq, Int.reduceNeg, LinearMap.sub_apply, LinearMap.snd_apply,
        LinearMap.fst_apply, LinearMap.coe_comp, LinearMap.coe_inl, LinearMap.coe_inr,
        Function.comp_apply, zero_sub, LinearMap.smul_apply, Int.zsmul_eq_mul, mul_neg, mul_one,
        Equiv.swap_apply_right, Equiv.swap_apply_left, sub_zero] <;> rfl
  reflectionPerm_coroot i j := by
    cases i <;> cases j <;>
      simp only [Int.reduceNeg, neg_sub, Function.Embedding.coeFn_mk, Bool.false_eq_true,
        ↓reduceIte, LinearMap.id_coe, id_eq, LinearMap.sub_apply, LinearMap.snd_apply,
        LinearMap.fst_apply, zsmul_eq_mul, Int.cast_sub, Equiv.swap_apply_right,
        Equiv.swap_apply_left] <;> rfl

/-- The base `{e₁ - e₂}`. -/
def gl2Base : gl2Datum.Base where
  support := {true}
  linearIndepOn_root := by
    simpa only [Finset.coe_singleton, linearIndepOn_singleton_iff, ne_eq] using
      LinearIndepOn.singleton (R := ℤ) (v := gl2Datum.root) (i := true)
      (gl2Datum.ne_zero true)
  linearIndepOn_coroot := by
    simpa only [Finset.coe_singleton, linearIndepOn_singleton_iff, ne_eq] using
      LinearIndepOn.singleton (R := ℤ) (v := gl2Datum.coroot) (i := true)
      (gl2Datum.ne_zero' true)
  root_mem_or_neg_mem i := by
    cases i
    · right
      simpa only [gl2Datum, neg_sub, Int.reduceNeg, Function.Embedding.coeFn_mk,
        Finset.coe_singleton, Set.image_singleton, ↓reduceIte, Bool.false_eq_true,
        SetLike.mem_coe] using AddSubmonoid.subset_closure (Set.mem_image_of_mem gl2Datum.root
          (by simp only [Finset.coe_singleton, Set.mem_singleton_iff] :
            true ∈ (({true} : Finset Bool) : Set Bool)))
    · left; exact AddSubmonoid.subset_closure (Set.mem_image_of_mem _
        (by simp only [Finset.coe_singleton, Set.mem_singleton_iff]))
  coroot_mem_or_neg_mem i := by
    cases i
    · have h : -gl2Datum.coroot false = gl2Datum.coroot true := by
        show -((-1 : ℤ), (1 : ℤ)) = ((1 : ℤ), (-1 : ℤ))
        simp only [Int.reduceNeg, Prod.neg_mk, neg_neg]
      exact Or.inr (by
        rw [h]; exact AddSubmonoid.subset_closure ⟨true, Finset.mem_singleton_self true, rfl⟩)
    · exact Or.inl (AddSubmonoid.subset_closure ⟨true, Finset.mem_singleton_self true, rfl⟩)

/-- The positive roots of `gl2Base` are `true` (`e₁ - e₂`) alone. -/
lemma gl2Base_isPos_iff (i : Bool) : gl2Base.IsPos i ↔ i = true := by
  have h1 : gl2Base.IsPos true :=
    RootPairing.Base.isPos_of_mem_support (by simp only [gl2Base, Finset.mem_singleton])
  cases i
  · refine ⟨fun hn => ((RootPairing.Base.IsPos.neg_iff_not gl2Base true).mp ?_ h1).elim,
      fun h => absurd h (by decide)⟩
    exact hn
  · simpa only [iff_true] using h1

/-- `⟨e₁ - e₂, μ⟩ = μ₁ - μ₂`. -/
lemma gl2_pair_true (μ : ℤ × ℤ) : gl2Datum.toLinearMap (gl2Datum.root true) μ = μ.1 - μ.2 := rfl

/-- `μ` is dominant for `gl2Base` iff `μ₁ ≥ μ₂`. -/
lemma gl2_mem_dominantCoweights_iff (μ : ℤ × ℤ) :
    μ ∈ gl2Base.dominantCoweights ↔ 0 ≤ μ.1 - μ.2 := by
  change (∀ i ∈ gl2Base.flip.support, ∃ n : ℕ,
    gl2Datum.flip.toLinearMap μ (gl2Datum.flip.coroot i) = n) ↔ _
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h true
      (by simp only [gl2Base, RootPairing.Base.flip_support, Finset.mem_singleton])
    have : μ.1 - μ.2 = n := hn
    omega
  · intro h i hi
    obtain rfl : i = true := by
      simpa only [gl2Base, RootPairing.Base.flip_support, Finset.mem_singleton] using hi
    exact ⟨(μ.1 - μ.2).toNat, show μ.1 - μ.2 = _ by omega⟩

/-- Characterisation for `GL₂`: `μ` is minuscule iff `0 ≤ μ₁ - μ₂ ≤ 1` and `μ ≠ 0`.
Catalogue: rt-def-minuscule-coweight. -/
theorem gl2_isMinuscule_iff (μ : ℤ × ℤ) :
    gl2Base.IsMinuscule μ ↔ 0 ≤ μ.1 - μ.2 ∧ μ ≠ 0 ∧ μ.1 - μ.2 ≤ 1 := by
  unfold RootPairing.Base.IsMinuscule
  rw [gl2_mem_dominantCoweights_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ?_, fun h i hi => ?_⟩
  · exact (gl2_pair_true μ).symm.trans_le (h true ((gl2Base_isPos_iff true).2 rfl))
  · obtain rfl := (gl2Base_isPos_iff i).1 hi
    exact (gl2_pair_true μ).trans_le h

/-- The standard coweight `(1, 0)` of `GL₂` (giving `Gr(1, 2) = ℙ¹`) is minuscule.
Catalogue: rt-def-minuscule-coweight. -/
theorem isMinuscule_gl2_e1 : gl2Base.IsMinuscule ((1, 0) : ℤ × ℤ) :=
  (gl2_isMinuscule_iff _).2 ⟨by decide,
    by simp only [ne_eq, Prod.mk_eq_zero, one_ne_zero, and_true, not_false_eq_true], by decide⟩

/-- Non-instance: `(0, 1)` satisfies `⟨α, μ⟩ ≤ 1` but is not dominant.
Catalogue: rt-def-minuscule-coweight. -/
theorem not_isMinuscule_gl2_e2 : ¬ gl2Base.IsMinuscule ((0, 1) : ℤ × ℤ) := fun h =>
  absurd ((gl2_isMinuscule_iff _).1 h).1 (by decide)

/-- Non-instance: `(2, 0)`, with `⟨α, μ⟩ = 2`, is dominant but not minuscule.
Catalogue: rt-def-minuscule-coweight. -/
theorem not_isMinuscule_gl2_two : ¬ gl2Base.IsMinuscule ((2, 0) : ℤ × ℤ) := fun h =>
  absurd ((gl2_isMinuscule_iff _).1 h).2.2 (by decide)

end Minuscule

section Closures

variable {k H HN HM HP : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing HN]
  [HopfAlgebra k HN] [CommRing HM] [HopfAlgebra k HM] [CommRing HP] [HopfAlgebra k HP]

/-- For every `n` in `N(K)`, the point `n · 1` of the affine Grassmannian lies in
`Gr^pos`. The point lies in the set of such translates of the base point, and `Gr^pos` is the
closure of that set. -/
theorem comap_smul_one_mem_positiveSemiInfiniteClosure
    [TopologicalSpace (AffineGrassmannian k H k)] (qN : H →ₐc[k] HN) (n : LoopGroup k HN k) :
    Points.comap k qN (LaurentSeries k) n • (QuotientGroup.mk 1 : AffineGrassmannian k H k) ∈
      positiveSemiInfiniteClosure qN :=
  subset_closure ⟨n, rfl⟩

/-- Degenerate: for the trivial subgroup (`qN` the counit) `Gr^pos` is the closure of the unit.
Catalogue: rt-def-semi-infinite-orbit-closure-gr-pos-g. -/
theorem positiveSemiInfiniteClosure_counit [TopologicalSpace (AffineGrassmannian k H k)] :
    positiveSemiInfiniteClosure (Bialgebra.counitBialgHom k H) =
      closure {(QuotientGroup.mk 1 : AffineGrassmannian k H k)} := by
  have hs : Subsingleton (LoopGroup k k k) :=
    ⟨fun a b => Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _))⟩
  unfold positiveSemiInfiniteClosure
  congr 1
  ext x
  constructor
  · rintro ⟨n, rfl⟩
    rw [Subsingleton.elim n 1]
    simp only [map_one, one_smul]
    exact Set.mem_singleton _
  · rintro rfl
    exact ⟨1, by simp only [map_one, one_smul]⟩

/-- Characterisation: for `N = G` (`qN` the identity) the orbit of the unit under the loop group
`G(K)` is all of `Gr_G(k)`, so `Gr^pos = Gr_G(k)` in every topology. This fails for the orbit of
the arc group `G(O)`, which fixes the unit.
Catalogue: rt-def-semi-infinite-orbit-closure-gr-pos-g. -/
theorem positiveSemiInfiniteClosure_id [TopologicalSpace (AffineGrassmannian k H k)] :
    positiveSemiInfiniteClosure (BialgHom.id k H) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => subset_closure ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  refine ⟨g, ?_⟩
  change g • (QuotientGroup.mk 1 : AffineGrassmannian k H k) = QuotientGroup.mk g
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

/-- The point `(p · 1, p̄ · 1)` of the diagonal unit orbit of `L(P⁻)` lies in
`(Gr_G × Gr_M)^neg`. -/
theorem prod_mem_negativeSemiInfiniteClosure [TopologicalSpace (AffineGrassmannian k H k)]
    [TopologicalSpace (AffineGrassmannian k HM k)] (qG : H →ₐc[k] HP) (qM : HM →ₐc[k] HP)
    (p : LoopGroup k HP k) :
    (Points.comap k qG (LaurentSeries k) p • (QuotientGroup.mk 1 : AffineGrassmannian k H k),
      Points.comap k qM (LaurentSeries k) p • (QuotientGroup.mk 1 : AffineGrassmannian k HM k)) ∈
      negativeSemiInfiniteClosure qG qM :=
  subset_closure ⟨p, rfl⟩

/-- Degenerate: for the trivial group `P⁻ = 1` (`H_P = k`), `(Gr_G × Gr_M)^neg` is the closure
of the unit point `(1, 1)`.
Catalogue: rt-def-negative-semi-infinite-orbit-closure-neg. -/
theorem negativeSemiInfiniteClosure_trivial [TopologicalSpace (AffineGrassmannian k H k)]
    [TopologicalSpace (AffineGrassmannian k HM k)] (qG : H →ₐc[k] k) (qM : HM →ₐc[k] k) :
    negativeSemiInfiniteClosure qG qM =
      closure {((QuotientGroup.mk 1 : AffineGrassmannian k H k),
        (QuotientGroup.mk 1 : AffineGrassmannian k HM k))} := by
  have hs : Subsingleton (LoopGroup k k k) :=
    ⟨fun a b => Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _))⟩
  unfold negativeSemiInfiniteClosure
  congr 1
  ext x
  constructor
  · rintro ⟨n, rfl⟩
    rw [Subsingleton.elim n 1]
    simp only [map_one, one_smul]
    exact Set.mem_singleton _
  · rintro rfl
    exact ⟨1, by simp only [map_one, one_smul]⟩

/-- Characterisation: for `P⁻ = G = M` (`qG = qM` the identity) the diagonal `{(y, y)}` lies in
`(Gr × Gr)^neg`, in every topology: `L(P⁻)` acts diagonally on the two factors.
Catalogue: rt-def-negative-semi-infinite-orbit-closure-neg. -/
theorem diag_mem_negativeSemiInfiniteClosure_id [TopologicalSpace (AffineGrassmannian k H k)]
    (y : AffineGrassmannian k H k) :
    (y, y) ∈ negativeSemiInfiniteClosure (BialgHom.id k H) (BialgHom.id k H) := by
  refine subset_closure ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  refine ⟨g, ?_⟩
  change (g • (QuotientGroup.mk 1 : AffineGrassmannian k H k),
    g • (QuotientGroup.mk 1 : AffineGrassmannian k H k)) = (QuotientGroup.mk g, QuotientGroup.mk g)
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

/-- Characterisation: for `P⁻ = G = M` (`qG = qM` the identity) and the discrete topology,
`(Gr × Gr)^neg` is exactly the diagonal: `L(P⁻)` moves both factors by the same loop, so `(1, y)`
with `y ≠ 1` is not in it. This fails for the closure of the product of the two unit orbits.
Catalogue: rt-def-negative-semi-infinite-orbit-closure-neg. -/
theorem negativeSemiInfiniteClosure_id_discrete [TopologicalSpace (AffineGrassmannian k H k)]
    [DiscreteTopology (AffineGrassmannian k H k)] :
    negativeSemiInfiniteClosure (BialgHom.id k H) (BialgHom.id k H) = {p | p.1 = p.2} := by
  unfold negativeSemiInfiniteClosure
  rw [closure_discrete]
  ext ⟨x, y⟩
  constructor
  · rintro ⟨g, hg⟩
    rw [← hg]
    rfl
  · rintro (rfl : x = y)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    refine ⟨g, ?_⟩
    change (g • (QuotientGroup.mk 1 : AffineGrassmannian k H k),
      g • (QuotientGroup.mk 1 : AffineGrassmannian k H k)) =
        (QuotientGroup.mk g, QuotientGroup.mk g)
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

end Closures

end SemiInfiniteOrbitSanity
