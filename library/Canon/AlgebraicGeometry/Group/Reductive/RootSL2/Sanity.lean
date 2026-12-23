import Canon.AlgebraicGeometry.Group.Reductive.RootSL2
import Canon.Lemmas.AlgebraicGroup.SLTwoSplit
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Sheaves.SheafCondition.Sites

noncomputable section

universe u w u₁ u₂

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace RootSL2Sanity

/-- Agreement with Pinning's coroot relation: `u(t) u₋(-t⁻¹) u(t) = α^∨(t) · u(1) u₋(-1) u(1)`.
Fails for a lower unipotent of the wrong sign, an upper unipotent of the wrong sign, or the coroot
`diag(t⁻¹, t)`.
Catalogue: rt-con-root-sl2-subgroup. -/
theorem weyl_eq_coroot_mul (R : Type*) [CommRing R] (t : Rˣ) :
    rootUpperUnipotent R t * rootLowerUnipotent R (-((t⁻¹ : Rˣ) : R)) * rootUpperUnipotent R t =
      corootHom R t *
        (rootUpperUnipotent R 1 * rootLowerUnipotent R (-1) * rootUpperUnipotent R 1) := by
  obtain ⟨a, b, hab, hba⟩ := t
  apply Subtype.ext
  simp only [coe_mul, rootUpperUnipotent_coe, rootLowerUnipotent_coe, corootHom_apply]
  change !![(1 : R), a; 0, 1] * !![(1 : R), 0; -b, 1] * !![(1 : R), a; 0, 1] =
    !![a, 0; 0, b] * (!![(1 : R), 1; 0, 1] * !![(1 : R), 0; -1, 1] * !![(1 : R), 1; 0, 1])
  simp only [mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  all_goals first
    | linear_combination (-1 : R) * hab
    | linear_combination (-a) * hab

/-- Agreement with Mathlib: the upper unipotent is the transvection `1 + x E₀₁`. Fails for the
sign flip `!![1, -x; 0, 1]` or the transpose.
Catalogue: rt-con-root-sl2-subgroup. -/
theorem rootUpperUnipotent_eq_transvection (R : Type*) [CommRing R] (x : R) :
    rootUpperUnipotent R x = transvection (show (0 : Fin 2) ≠ 1 by decide) x :=
  rfl

/-- Agreement with Mathlib: the lower unipotent is the transvection `1 + x E₁₀`. Fails for the
sign flip `!![1, 0; -x, 1]` or the transpose.
Catalogue: rt-con-root-sl2-subgroup. -/
theorem rootLowerUnipotent_eq_transvection (R : Type*) [CommRing R] (x : R) :
    rootLowerUnipotent R x = transvection (show (1 : Fin 2) ≠ 0 by decide) x :=
  rfl

/-- `α^∨ : 𝔾_m → T^α` is injective (an isomorphism onto `T^α`); fails for a coroot that is not a
monomorphism, e.g. `t ↦ diag(t², t⁻²)` in characteristic `2` or the trivial map.
Catalogue: rt-con-root-sl2-subgroup. -/
theorem corootHom_injective (R : Type*) [CommRing R] : Function.Injective (corootHom R) := by
  intro s t h
  have h00 := congrArg (fun g : SL(2, R) => g 0 0) h
  exact Units.ext (by simpa using h00)

/-- Agreement with Mathlib: over a field, `α^∨(a) = diag2 a ha = !![a, 0; 0, a⁻¹]`, Mathlib's
diagonal element of `SL₂`. Fails for the coroot `diag(t⁻¹, t)`.
Catalogue: rt-con-root-sl2-subgroup. -/
theorem corootHom_units_mk0 (F : Type*) [Field F] (a : F) (ha : a ≠ 0) :
    corootHom F (Units.mk0 a ha) = diag2 a ha := by
  apply Subtype.ext
  rw [corootHom_apply, diag2_coe']
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `α^∨(2) = diag(2, 1/2)` in `SL₂(ℚ)`. Fails for the coroot `diag(t⁻¹, t)`, for
`diag(t, t)` or for the trivial map.
Catalogue: rt-con-root-sl2-subgroup. -/
theorem corootHom_two :
    ((corootHom ℚ (Units.mk0 2 two_ne_zero) : SL(2, ℚ)) : Matrix (Fin 2) (Fin 2) ℚ) =
      !![2, 0; 0, 1 / 2] := by
  rw [corootHom_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `T^α` is exactly the diagonal matrices of `SL₂`; fails if the torus is `SL₂` itself, its
centre, or the image of a non-surjective cocharacter.
Catalogue: rt-con-root-sl2-subgroup. -/
theorem mem_diagonalTorus_iff (R : Type*) [CommRing R] (g : SL(2, R)) :
    g ∈ diagonalTorus R ↔ g 0 1 = 0 ∧ g 1 0 = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    simp
  · obtain ⟨M, hM⟩ := g
    rintro ⟨h01, h10⟩
    change M 0 1 = 0 at h01
    change M 1 0 = 0 at h10
    have h : M 0 0 * M 1 1 = 1 := by rw [det_fin_two, h01, h10] at hM; simpa using hM
    refine ⟨⟨M 0 0, M 1 1, h, by rw [mul_comm]; exact h⟩, Subtype.ext ?_⟩
    change !![M 0 0, 0; 0, M 1 1] = M
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10]

section RootSL2
open HopfAlgebra
variable {k : Type u₁} [CommRing k] {H : Type u₂} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
  {G : SplitReductiveGroup k H ι X Y} {i : ι}

/-- Agreement: the root homomorphisms of any root `SL₂` satisfy Pinning's coroot relation
`w_α(t) w_α(1)⁻¹ = α^∨(t)` in `G(R)`. Fails if `RootSL2` sends `diag(t, t⁻¹)` to `α^∨(t⁻¹)`.
Catalogue: rt-con-root-sl2-subgroup. -/
theorem RootSL2.coroot_relation (φ : G.RootSL2.{w} i) (R : Type (max u₁ u₂ w)) [CommRing R]
    [Algebra k R] (t : Rˣ) :
    rootPoint φ.rootHom (t : R) * rootPoint φ.negRootHom (-((t⁻¹ : Rˣ) : R)) *
        rootPoint φ.rootHom (t : R) *
      (rootPoint φ.rootHom (1 : R) * rootPoint φ.negRootHom (-1 : R) *
        rootPoint φ.rootHom (1 : R))⁻¹ =
      torusPoint (G.torus : H →ₐ[k] AddMonoidAlgebra k X)
        (cocharacterPoint (G.rootDatum.coroot' i) t) := by
  rw [← φ.toHom_coroot R t, ← mul_inv_eq_of_eq_mul (weyl_eq_coroot_mul R t)]
  simp only [map_mul, map_inv, φ.toHom_upper, φ.toHom_lower]

end RootSL2

/-- The Weyl element `!![0, 1; -1, 0] ∈ L^α`. -/
def weylElement (R : Type*) [CommRing R] : antidiagonal R :=
  ⟨⟨!![0, 1; -1, 0], by simp [det_fin_two_of]⟩, ⟨rfl, rfl⟩⟩

/-- `t • w = w · diag(t, t⁻¹) = !![0, t⁻¹; -t, 0]`. Fails for the left action
`α^∨(t) · w = !![0, t; -t⁻¹, 0]` (the inverse torsor) or the coroot `diag(t⁻¹, t)`.
Catalogue: rt-def-c-torsor-l-normalizer-root-sl2-s-torus. -/
theorem smul_weylElement (R : Type*) [CommRing R] (t : Rˣ) :
    ((t • weylElement R : antidiagonal R) : SL(2, R)) =
      ⟨!![0, ((t⁻¹ : Rˣ) : R); -(t : R), 0], by simp [det_fin_two_of]⟩ := by
  apply Subtype.ext
  change !![(0 : R), 1; -1, 0] * !![(t : R), 0; 0, ((t⁻¹ : Rˣ) : R)] =
    !![0, ((t⁻¹ : Rˣ) : R); -(t : R), 0]
  rw [mul_fin_two]
  simp

/-- Non-instance: the Weyl element is not in `T^α`, so `L^α` and `T^α` are disjoint. Fails if
`T^α` is all of `SL₂`.
Catalogue: rt-con-root-sl2-subgroup. -/
theorem weylElement_notMem_diagonalTorus (R : Type*) [CommRing R] [Nontrivial R] :
    (weylElement R : SL(2, R)) ∉ diagonalTorus R := by
  rintro ⟨t, ht⟩
  have h := congrArg (fun g : SL(2, R) => g 0 1) ht
  simp [weylElement] at h

/-- Characterisation: the `𝔾_m`-action on `L^α` is free over every ring. Fails for an action
that is not free, e.g. conjugation by `α^∨(t)` or right multiplication by `α^∨(t²)` (stabiliser
`μ₂`).
Catalogue: rt-def-c-torsor-l-normalizer-root-sl2-s-torus. -/
theorem antidiagonal_smul_free (R : Type*) [CommRing R] (t : Rˣ) (n : antidiagonal R)
    (h : t • n = n) : t = 1 := by
  obtain ⟨⟨M, hM⟩, h0, h1⟩ := n
  change M 0 0 = 0 at h0
  rw [det_fin_two] at hM
  have hA : M 0 1 * M 1 0 = -1 := by linear_combination -hM + M 1 1 * h0
  have h10 := congrArg (fun n : antidiagonal R => (n : SL(2, R)) 1 0) h
  change (M * !![(t : R), 0; 0, ((t⁻¹ : Rˣ) : R)]) 1 0 = M 1 0 at h10
  simp [mul_apply, Fin.sum_univ_two] at h10
  apply Units.ext
  rw [Units.val_one]
  linear_combination (-(M 0 1)) * h10 + ((t : R) - 1) * hA

/-- Characterisation: the `𝔾_m`-action on `L^α` is transitive, so `L^α` is a `𝔾_m`-torsor over
every ring. Fails for a carrier larger than one `T^α`-coset (dropping `g 1 1 = 0`).
Catalogue: rt-def-c-torsor-l-normalizer-root-sl2-s-torus. -/
theorem antidiagonal_smul_transitive (R : Type*) [CommRing R] (n n' : antidiagonal R) :
    ∃ t : Rˣ, t • n = n' := by
  obtain ⟨⟨M, hM⟩, h0, h1⟩ := n
  obtain ⟨⟨M', hM'⟩, h0', h1'⟩ := n'
  change M 0 0 = 0 at h0
  change M 1 1 = 0 at h1
  change M' 0 0 = 0 at h0'
  change M' 1 1 = 0 at h1'
  rw [det_fin_two] at hM hM'
  have hA : M 0 1 * M 1 0 = -1 := by linear_combination -hM + M 1 1 * h0
  have hA' : M' 0 1 * M' 1 0 = -1 := by linear_combination -hM' + M' 1 1 * h0'
  refine ⟨⟨-(M 0 1) * M' 1 0, -(M' 0 1) * M 1 0,
    by linear_combination (M' 0 1 * M' 1 0) * hA - hA',
    by linear_combination (M' 0 1 * M' 1 0) * hA - hA'⟩, Subtype.ext (Subtype.ext ?_)⟩
  change M * !![-(M 0 1) * M' 1 0, 0; 0, -(M' 0 1) * M 1 0] = M'
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
  all_goals first
    | linear_combination (-(M 0 1) * M' 1 0) * h0 - h0'
    | linear_combination (-(M' 0 1)) * hA
    | linear_combination (-(M' 1 0)) * hA
    | linear_combination (-(M' 0 1) * M 1 0) * h1 - h1'

/-- Degenerate case (`𝔽₃`, where `T(𝔽₃) = {±1}` is central): `L^α(𝔽₃)` has `2` points, one
`𝔽₃ˣ`-orbit, not the `24 - 2 = 22` of the points-level `N(T(𝔽₃)) ∖ T(𝔽₃)`. Fails for that
points-level carrier, or for a carrier larger than one `T^α`-coset (dropping `g 1 1 = 0`).
Catalogue: rt-def-c-torsor-l-normalizer-root-sl2-s-torus. -/
theorem card_antidiagonal_zmod_three : Nat.card (antidiagonal (ZMod 3)) = 2 := by
  have hinj : Function.Injective fun t : (ZMod 3)ˣ => t • weylElement (ZMod 3) := by
    intro s t h
    have h' : (t⁻¹ * s) • weylElement (ZMod 3) = weylElement (ZMod 3) := by
      rw [mul_smul]; exact (congrArg (t⁻¹ • ·) h).trans (inv_smul_smul t _)
    exact (inv_mul_eq_one.mp (antidiagonal_smul_free _ _ _ h')).symm
  rw [← Nat.card_eq_of_bijective _ ⟨hinj, fun n => antidiagonal_smul_transitive _ _ n⟩,
    Nat.card_eq_fintype_card]
  rfl

/-- Degenerate case: the zero ideal (defined by `0`, not Cartier) has no local equation. Fails if
local equations need not be nonzerodivisors (`0` generates `⊥`).
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
theorem localEquations_bot : (⊥ : Ideal (Polynomial ℚ)).localEquations = ∅ := by
  ext f
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hf, hI⟩
  rw [Ideal.span_singleton_eq_bot.mp hI.symm] at hf
  exact zero_notMem_nonZeroDivisors hf

/-- The origin `(X) ⊆ ℚ[X]`. -/
abbrev origin : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X}

/-- `X` is a local equation of the origin `(X) ⊆ ℚ[X]`. Fails if local equations are
required to be units, or are the generators of the complementary ideal.
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
theorem X_mem_localEquations : (Polynomial.X : Polynomial ℚ) ∈ origin.localEquations :=
  ⟨mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero, rfl⟩

/-- The unit `2 ∈ ℚ[X]ˣ`. -/
def two : (Polynomial ℚ)ˣ :=
  ⟨Polynomial.C 2, Polynomial.C (1 / 2), by rw [← Polynomial.C_mul]; norm_num,
    by rw [← Polynomial.C_mul]; norm_num⟩

/-- `2 • X = X / 2`, the frame `1/X` of `O(D)` scaled by `2`. Fails for the action
`v • f = v f` (frames of `O(-D)`, i.e. `R^α` replaced by its inverse bundle).
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
theorem two_smul_X :
    ((two • (⟨Polynomial.X, X_mem_localEquations⟩ : origin.localEquations) :
      origin.localEquations) : Polynomial ℚ) = Polynomial.C (1 / 2) * Polynomial.X :=
  rfl

section Cameral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
variable {C : Scheme.{u}} {W : Type*} [Group W] (X : Action (Over C) W) {ι : Type*} (s : ι → W)
  {M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootDatum ι M N) (i : ι)
  (U : X.V.left.affineOpensᵒᵖ)

/-- The fixed locus of `1` is all of `C̃` (`C̃^1 → C̃` is an isomorphism). -/
instance isIso_fixedLocusι_one : IsIso (fixedLocusι X 1) := by
  have key : ∀ g, g = pullback.diagonal X.V.hom →
      IsIso (pullback.snd (pullback.diagonal X.V.hom) g) := by
    rintro g rfl; infer_instance
  refine key _ (pullback.hom_ext ?_ ?_)
  · rw [pullback.lift_fst, pullback.diagonal_fst]
  · rw [pullback.lift_snd, pullback.diagonal_snd, Action.ρ_one]; rfl

/-- Degenerate case: for `s i = 1` the locus `D^α` is all of `C̃`, so its ideal is `0`. Fails if
`rootBundle` uses the fixed locus of another element of `W`, or the ideal of the complement.
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
theorem rootBundle_ideal_eq_bot (h : s i = 1) :
    (Scheme.Hom.ker (fixedLocusι X (s i))).ideal U.unop = ⊥ := by
  rw [h, Scheme.Hom.ker_eq_bot_of_isIso]; rfl

/-- Degenerate case: for `s i = 1` (`D^α = C̃`, not a Cartier divisor) `R^α` has no section on a
nonempty `U`. Fails if `R^α(U)` is the whole ideal of `D^α` (which contains `0`), or if local
equations need not be nonzerodivisors.
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
theorem isEmpty_rootBundle_of_eq_one (h : s i = 1) [Nonempty (U.unop : X.V.left.Opens)] :
    IsEmpty ((rootBundle X s i).obj U) := by
  refine ⟨fun f => ?_⟩
  have hI : (⊥ : Ideal Γ(X.V.left, U.unop)) = Ideal.span {f.1} :=
    (rootBundle_ideal_eq_bot X s i U h).symm.trans f.2.2
  have h0 : f.1 = 0 := Ideal.span_singleton_eq_bot.mp hI.symm
  exact zero_notMem_nonZeroDivisors (h0 ▸ f.2.1)

/-- Characterisation: `R^α(U)` is a `Γ(U)^×`-torsor: any two sections differ by a unique unit.
Fails if `R^α(U)` is the whole ideal of `D^α`, or local equations need not be nonzerodivisors.
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
theorem rootBundle_existsUnique_smul (f g : (rootBundle X s i).obj U) :
    ∃! v : Γ(X.V.left, U.unop)ˣ, v • f = g := by
  obtain ⟨f, hf0, hf⟩ := f
  obtain ⟨g, hg0, hg⟩ := g
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hf ▸ hg ▸ Ideal.mem_span_singleton_self g)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hg ▸ hf ▸ Ideal.mem_span_singleton_self f)
  have hca : c * a = 1 := by
    have h0 : (c * a - 1) * f = 0 := by rw [sub_mul, mul_assoc, ha, hc, one_mul, sub_self]
    exact sub_eq_zero.mp ((mul_right_mem_nonZeroDivisors_eq_zero_iff hf0).mp h0)
  refine ⟨⟨c, a, hca, by rw [mul_comm, hca]⟩, Subtype.ext ha, fun v hv => ?_⟩
  have hv' : ((v⁻¹ : Γ(X.V.left, U.unop)ˣ) : Γ(X.V.left, U.unop)) * f = a * f :=
    (congrArg Subtype.val hv).trans ha.symm
  have hva : ((v⁻¹ : Γ(X.V.left, U.unop)ˣ) : Γ(X.V.left, U.unop)) = a :=
    sub_eq_zero.mp ((mul_right_mem_nonZeroDivisors_eq_zero_iff hf0).mp
      (by rw [sub_mul, hv', sub_self]))
  exact inv_inj.mp (Units.ext (hva.trans rfl))

/-- Characterisation: the `Γ(U)^×`-action on `R^α` commutes with restriction. Fails for a
restriction that is not a ring map, or an action not given by multiplication.
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
theorem rootBundle_map_smul {U V : X.V.left.affineOpensᵒᵖ} (h : U ⟶ V)
    (v : Γ(X.V.left, U.unop)ˣ) (f : (rootBundle X s i).obj U) :
    (rootBundle X s i).map h (v • f) =
      Units.map (X.V.left.presheaf.map (homOfLE (X := X.V.left.Opens) h.unop.le).op).hom.toMonoidHom
        v • (rootBundle X s i).map h f :=
  Subtype.ext (map_mul _ _ _)

/-- `[v • f, t] = [f, α^∨(v) t]` in `R^{ρ_α}(U)`, the contracted product along `α^∨`.
Fails if the relation is dropped (pairs), or uses `α^∨(v⁻¹)`.
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
theorem rootTorusBundle_mk_smul (v : Γ(X.V.left, U.unop)ˣ) (f : (rootBundle X s i).obj U)
    (t : Multiplicative M →* Γ(X.V.left, U.unop)) :
    (Quot.mk _ (v • f, t) : (rootTorusBundle X s P i).obj U) =
      Quot.mk _ (f, HopfAlgebra.cocharacterPoint (P.coroot' i) v * t) :=
  Quot.sound ⟨v, rfl, rfl⟩

/-- `T(U)` acts on `R^{ρ_α}(U)` through the second factor, `t • [f, t₀] = [f, t t₀]`.
Fails for the trivial action or an action through `R^α`.
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
theorem smul_rootTorusBundle_mk (t t₀ : Multiplicative M →* Γ(X.V.left, U.unop))
    (f : (rootBundle X s i).obj U) :
    letI q : (rootTorusBundle X s P i).obj U := Quot.mk _ (f, t₀)
    t • q = (Quot.mk _ (f, t * t₀) : (rootTorusBundle X s P i).obj U) :=
  rfl

/-- Characterisation: the `T(U)`-action on `R^{ρ_α}` commutes with restriction. Fails if
restriction ignores the `T`-factor.
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
theorem rootTorusBundle_map_smul {U V : X.V.left.affineOpensᵒᵖ} (h : U ⟶ V)
    (t : Multiplicative M →* Γ(X.V.left, U.unop)) (q : (rootTorusBundle X s P i).obj U) :
    (rootTorusBundle X s P i).map h (t • q) =
      (X.V.left.presheaf.map (homOfLE (X := X.V.left.Opens) h.unop.le).op).hom.toMonoidHom.comp t •
        (rootTorusBundle X s P i).map h q := by
  induction q using Quot.ind with
  | mk p =>
    refine congrArg (Quot.mk _) (Prod.ext rfl (MonoidHom.ext fun χ => ?_))
    exact map_mul (X.V.left.presheaf.map (homOfLE (X := X.V.left.Opens) h.unop.le).op).hom _ _

/-- Characterisation: `R^{ρ_α}(U)` is a `T(U)`-torsor: for `f ∈ R^α(U)`, `t ↦ [f, t]` is a
bijection `T(U) → R^{ρ_α}(U)`. Fails if the contracted-product relation ignores the `T`-factor
(then `R^{ρ_α}(U) = R^α(U)/Γ(U)^×` with the trivial `T(U)`-action), or for bare pairs.
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
theorem rootTorusBundle_mk_bijective (f : (rootBundle X s i).obj U) :
    Function.Bijective fun t : Multiplicative M →* Γ(X.V.left, U.unop) =>
      (Quot.mk _ (f, t) : (rootTorusBundle X s P i).obj U) := by
  have hα : ∀ w w' : Γ(X.V.left, U.unop)ˣ,
      HopfAlgebra.cocharacterPoint (P.coroot' i) (w * w') =
        HopfAlgebra.cocharacterPoint (P.coroot' i) w *
          HopfAlgebra.cocharacterPoint (P.coroot' i) w' :=
    fun w w' => MonoidHom.ext fun χ => by simp [HopfAlgebra.cocharacterPoint, mul_zpow]
  have hα1 : HopfAlgebra.cocharacterPoint (P.coroot' i) (1 : Γ(X.V.left, U.unop)ˣ) = 1 :=
    MonoidHom.ext fun χ => by simp [HopfAlgebra.cocharacterPoint]
  choose v hv using fun g => (rootBundle_existsUnique_smul X s i U f g).exists
  have hvu : ∀ g (w : Γ(X.V.left, U.unop)ˣ), w • f = g → w = v g := fun g w hw =>
    (rootBundle_existsUnique_smul X s i U f g).unique hw (hv g)
  let φ : (rootTorusBundle X s P i).obj U → (Multiplicative M →* Γ(X.V.left, U.unop)) :=
    Quot.lift (fun p => HopfAlgebra.cocharacterPoint (P.coroot' i) (v p.1) * p.2) (by
      rintro p q ⟨w, h1, h2⟩
      have hw : v p.1 = w * v q.1 := (hvu _ _ (by rw [mul_smul, hv]; exact h1.symm)).symm
      change HopfAlgebra.cocharacterPoint (P.coroot' i) (v p.1) * p.2 =
        HopfAlgebra.cocharacterPoint (P.coroot' i) (v q.1) * q.2
      rw [h2, hw, hα, mul_assoc, mul_left_comm])
  have hφ : ∀ t, φ (Quot.mk _ (f, t)) = t := fun t => by
    change HopfAlgebra.cocharacterPoint (P.coroot' i) (v f) * t = t
    rw [← hvu f 1 (one_smul _ _), hα1, one_mul]
  refine ⟨fun t t' h => by rw [← hφ t, ← hφ t']; exact congrArg φ h, fun q => ?_⟩
  induction q using Quot.ind with
  | mk p =>
    exact ⟨HopfAlgebra.cocharacterPoint (P.coroot' i) (v p.1) * p.2,
      (Quot.sound ⟨v p.1, (hv p.1).symm, rfl⟩).symm⟩

/-- Characterisation: the affine opens are a cover-dense subsite of `C̃` (a basis), so sheaves on
`affineOpensTopology` are sheaves on `C̃`. Fails for a family of opens that is not a basis.
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
theorem affineOpensInclusion_isCoverDense (Y : Scheme.{u}) :
    Y.affineOpensInclusion.IsCoverDense (Opens.grothendieckTopology Y) := by
  refine (TopCat.Opens.coverDense_iff_isBasis _).2 ?_
  have h : Set.range Y.affineOpensInclusion.obj = Y.affineOpens := Subtype.range_coe
  rw [h]
  exact Y.isBasis_affineOpens

/-- Characterisation: a sieve on an affine open `U` covers for `affineOpensTopology` iff its
affine members cover `U` pointwise. Fails for `affineOpensTopology := ⊤` (every sheaf terminal,
so `rootTorusSheaf` a point) or `:= ⊥` (sheafification does nothing).
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
theorem mem_affineOpensTopology_iff (Y : Scheme.{u}) (U : Y.affineOpens) (S : Sieve U) :
    S ∈ Y.affineOpensTopology U ↔
      ∀ x ∈ (U : Y.Opens), ∃ (V : Y.affineOpens) (f : V ⟶ U), S f ∧ x ∈ (V : Y.Opens) := by
  have := affineOpensInclusion_isCoverDense Y
  have : Y.affineOpensInclusion.Full := ⟨fun {_ _} f => ⟨homOfLE f.le, rfl⟩⟩
  have : Y.affineOpensInclusion.Faithful := ⟨fun {_ _} _ _ _ => Subsingleton.elim _ _⟩
  rw [Scheme.affineOpensTopology, Functor.mem_inducedTopology_iff_of_isCoverDense]
  constructor
  · intro hS x hx
    obtain ⟨W, g, ⟨V, f, h, hf, -⟩, hxW⟩ := hS x hx
    exact ⟨V, f, hf, h.le hxW⟩
  · intro hS x hx
    obtain ⟨V, f, hf, hxV⟩ := hS x hx
    exact ⟨_, Y.affineOpensInclusion.map f, ⟨V, f, 𝟙 _, hf, (Category.id_comp _).symm⟩, hxV⟩

/-- Degenerate case: the empty sieve does not cover a nonempty affine open. Fails for
`affineOpensTopology := ⊤` (under which every sheaf is terminal and `R^{ρ_α}` is a point).
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
theorem bot_notMem_affineOpensTopology (Y : Scheme.{u}) (U : Y.affineOpens) (x : Y)
    (hx : x ∈ (U : Y.Opens)) : (⊥ : Sieve U) ∉ Y.affineOpensTopology U := by
  have := affineOpensInclusion_isCoverDense Y
  have : Y.affineOpensInclusion.Full := ⟨fun {_ _} f => ⟨homOfLE f.le, rfl⟩⟩
  have : Y.affineOpensInclusion.Faithful := ⟨fun {_ _} _ _ _ => Subsingleton.elim _ _⟩
  rw [Scheme.affineOpensTopology, Functor.mem_inducedTopology_iff_of_isCoverDense]
  intro h
  obtain ⟨W, g, ⟨V, f, h, hf, -⟩, -⟩ := h x hx
  exact hf

/-- Agreement with Mathlib's small affine Zariski site `Scheme.AffineZariskiSite` (whose arrows
are the basic-open inclusions only, against all inclusions of affine opens here): the two sites
have equivalent categories of sheaves, both being the sheaves on `Y`. Fails for
`affineOpensTopology := ⊥` or `⊤`, or for a family of opens that is not a basis.
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
theorem nonempty_sheafEquiv_affineZariskiSite (Y : Scheme.{u}) (A : Type*) [Category A]
    [HasLimitsOfSize.{u, u} A] :
    Nonempty (Sheaf Y.affineOpensTopology A ≌
      Sheaf (Scheme.AffineZariskiSite.grothendieckTopology Y) A) := by
  have := affineOpensInclusion_isCoverDense Y
  have : Y.affineOpensInclusion.Full := ⟨fun {_ _} f => ⟨homOfLE f.le, rfl⟩⟩
  have : Y.affineOpensInclusion.Faithful := ⟨fun {_ _} _ _ _ => Subsingleton.elim _ _⟩
  exact ⟨(Y.affineOpensInclusion.sheafInducedTopologyEquivOfIsCoverDense
    (Opens.grothendieckTopology Y) A).trans
    (Scheme.AffineZariskiSite.sheafEquiv (X := Y) (A := A)).symm⟩

/-- Characterisation: `R^{ρ_α}` has a section on `U` exactly when `R^α` has one (`D^α` is
principal on `U`). Fails for a carrier of equivariant maps `R^α(U) → T(U)`, which is nonempty
where `R^α(U)` is empty.
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
theorem nonempty_rootTorusBundle_iff :
    Nonempty ((rootTorusBundle X s P i).obj U) ↔ Nonempty ((rootBundle X s i).obj U) := by
  constructor
  · rintro ⟨q⟩
    exact Quot.ind (β := fun _ => Nonempty ((rootBundle X s i).obj U)) (fun p => ⟨p.1⟩) q
  · rintro ⟨f⟩
    exact ⟨Quot.mk _ (f, 1)⟩

end Cameral

section CameralAct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
variable {C : Scheme.{u}} {W : Type*} [Group W] (X : Action (Over C) W) {ι : Type*} (s : ι → W)
  {M : Type w} {N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootDatum ι M N) (i : ι)

/-- Characterisation: `R^{ρ_α}` is a `T`-torsor sheaf: `(t, q) ↦ (t • q, q)` is an isomorphism
`T^# ⨯ R^{ρ_α} ≅ R^{ρ_α} ⨯ R^{ρ_α}` (the sheafification of the objectwise bijection given by
`rootTorusBundle_mk_bijective`). Fails for the trivial action `act := Limits.prod.snd`.
Catalogue: rt-con-root-bundles-r-r-attached-cameral-cover. -/
theorem isIso_prodLift_rootTorusSheaf_act :
    IsIso (prod.lift (rootTorusSheaf.act X s P i) Limits.prod.snd) := by
  unfold rootTorusSheaf.act rootTorusSheaf
  let F := presheafToSheaf X.V.left.affineOpensTopology (Type (max u w))
  let Tp := X.V.left.torusPresheaf M
  let Rp := rootTorusBundle X s P i
  let L' : FunctorToTypes.prod Tp Rp ⟶ FunctorToTypes.prod Rp Rp :=
    FunctorToTypes.prod.lift (rootTorusBundle.act X s P i) FunctorToTypes.prod.snd
  have hinv : ∀ (U : X.V.left.affineOpensᵒᵖ) (t : Multiplicative M →* Γ(X.V.left, U.unop)),
      t * t.comp invMonoidHom = 1 := fun U t => MonoidHom.ext fun χ => by
    simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, invMonoidHom_apply, ← map_mul,
      mul_inv_cancel, map_one, MonoidHom.one_apply]
  have : ∀ U, IsIso (L'.app U) := fun U => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  rotate_left
  · rintro ⟨t, q⟩ ⟨t', q'⟩ h
    change Multiplicative M →* Γ(X.V.left, U.unop) at t t'
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    change q = q' at h2
    subst h2
    induction q using Quot.ind with
    | mk p =>
      have h3 : t * p.2 = t' * p.2 :=
        (rootTorusBundle_mk_bijective X s P i U p.1).1 h1
      have h4 : t = t' := by
        rw [← mul_one t, ← mul_one t', ← hinv U p.2, ← mul_assoc, ← mul_assoc, h3]
      rw [h4]
  · rintro ⟨q1, q2⟩
    induction q2 using Quot.ind with
    | mk p =>
      obtain ⟨t1, rfl⟩ := (rootTorusBundle_mk_bijective X s P i U p.1).2 q1
      refine ⟨(t1 * p.2.comp invMonoidHom, Quot.mk _ p), Prod.ext ?_ rfl⟩
      change Quot.mk _ (p.1, t1 * p.2.comp invMonoidHom * p.2) = Quot.mk _ (p.1, t1)
      rw [mul_assoc, mul_comm (p.2.comp invMonoidHom), hinv U p.2, mul_one]
  have hL' : IsIso L' := NatIso.isIso_of_isIso_app L'
  let L : Tp ⨯ Rp ⟶ Rp ⨯ Rp := (FunctorToTypes.binaryProductIso Tp Rp).hom ≫ L' ≫
    (FunctorToTypes.binaryProductIso Rp Rp).inv
  have hL : prod.lift ((FunctorToTypes.binaryProductIso Tp Rp).hom ≫
      rootTorusBundle.act X s P i) Limits.prod.snd = L := by
    apply prod.hom_ext
    · rw [prod.lift_fst, Category.assoc, Category.assoc,
        FunctorToTypes.binaryProductIso_inv_comp_fst]
      rfl
    · rw [prod.lift_snd, Category.assoc, Category.assoc,
        FunctorToTypes.binaryProductIso_inv_comp_snd]
      rfl
  have key : prod.lift ((PreservesLimitPair.iso F Tp Rp).inv ≫
      F.map ((FunctorToTypes.binaryProductIso Tp Rp).hom ≫ rootTorusBundle.act X s P i))
        Limits.prod.snd =
      (PreservesLimitPair.iso F Tp Rp).inv ≫ F.map L ≫ (PreservesLimitPair.iso F Rp Rp).hom := by
    rw [← hL]
    apply prod.hom_ext
    · rw [prod.lift_fst, Category.assoc, Category.assoc, PreservesLimitPair.iso_hom,
        prodComparison_fst, ← F.map_comp, prod.lift_fst]
    · rw [prod.lift_snd, Category.assoc, Category.assoc, PreservesLimitPair.iso_hom,
        prodComparison_snd, ← F.map_comp, prod.lift_snd, ← prodComparison_snd,
        ← PreservesLimitPair.iso_hom, Iso.inv_hom_id_assoc]
  have : IsIso (F.map L) := Functor.map_isIso F L
  rw [key]
  infer_instance

end CameralAct

instance : (LinearMap.mul ℤ ℤ).IsPerfPair :=
  .mk ⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
      fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩
    ⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
      fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩

/-- The roots `±2` of `SL₂`. -/
def sl2Root : Fin 2 ↪ ℤ := ⟨![2, -2], by intro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩

/-- The coroots `±1` of `SL₂` (the roots of `PGL₂`). -/
def sl2Coroot : Fin 2 ↪ ℤ := ⟨![1, -1], by intro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩

@[simp] lemma sl2Root_apply (j : Fin 2) : sl2Root j = ![2, -2] j := rfl

@[simp] lemma sl2Coroot_apply (j : Fin 2) : sl2Coroot j = ![1, -1] j := rfl

/-- The root datum of `SL₂`: `X = Y = ℤ`, roots `±2`, coroots `±1`. -/
def sl2 : RootDatum (Fin 2) ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  root := sl2Root
  coroot := sl2Coroot
  root_coroot_two j := by fin_cases j <;> simp
  reflectionPerm _ := Equiv.swap 0 1
  reflectionPerm_root j l := by fin_cases j <;> fin_cases l <;> simp
  reflectionPerm_coroot j l := by fin_cases j <;> fin_cases l <;> simp

/-- The root datum of `PGL₂`: `X = Y = ℤ`, roots `±1`, coroots `±2`. -/
def pgl2 : RootDatum (Fin 2) ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  root := sl2Coroot
  coroot := sl2Root
  root_coroot_two j := by fin_cases j <;> simp
  reflectionPerm _ := Equiv.swap 0 1
  reflectionPerm_root j l := by fin_cases j <;> fin_cases l <;> simp
  reflectionPerm_coroot j l := by fin_cases j <;> fin_cases l <;> simp

/-- The base `{α}` of a rank-one datum with roots `r, -r` and coroots `c, -c`. -/
def rankOneBase (P : RootDatum (Fin 2) ℤ ℤ) (hr : P.root 1 = -P.root 0)
    (hc : P.coroot 1 = -P.coroot 0) (hr0 : P.root 0 ≠ 0) (hc0 : P.coroot 0 ≠ 0) : P.Base where
  support := {0}
  linearIndepOn_root := by simpa using hr0
  linearIndepOn_coroot := by simpa using hc0
  root_mem_or_neg_mem j := by
    fin_cases j
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
    · exact Or.inr (by
        show -P.root 1 ∈ _
        rw [hr, neg_neg]; exact AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
  coroot_mem_or_neg_mem j := by
    fin_cases j
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
    · exact Or.inr (by
        show -P.coroot 1 ∈ _
        rw [hc, neg_neg]; exact AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)

/-- The base of `SL₂`. -/
def sl2Base : sl2.Base :=
  rankOneBase sl2 (by simp [sl2]) (by simp [sl2]) (by simp [sl2]) (by simp [sl2])

/-- The base of `PGL₂`. -/
def pgl2Base : pgl2.Base :=
  rankOneBase pgl2 (by simp [pgl2]) (by simp [pgl2]) (by simp [pgl2]) (by simp [pgl2])

lemma rankOneBase_isPos_zero (P : RootDatum (Fin 2) ℤ ℤ) (hr hc hr0 hc0) :
    (rankOneBase P hr hc hr0 hc0).IsPos 0 := by
  rw [RootPairing.Base.isPos_iff, (rankOneBase P hr hc hr0 hc0).height_one_of_mem_support
    (by simp [rankOneBase])]
  norm_num

lemma rankOneBase_not_isPos_one (P : RootDatum (Fin 2) ℤ ℤ) (hr hc hr0 hc0) :
    ¬ (rankOneBase P hr hc hr0 hc0).IsPos 1 := by
  have h : P.root 1 = ∑ j ∈ (rankOneBase P hr hc hr0 hc0).support, (-1 : ℤ) • P.root j := by
    simp [rankOneBase, hr]
  rw [RootPairing.Base.isPos_iff, (rankOneBase P hr hc hr0 hc0).height_eq_sum h]
  simp [rankOneBase]

lemma sl2Base_isPos_zero : sl2Base.IsPos 0 := rankOneBase_isPos_zero _ _ _ _ _

lemma sl2Base_not_isPos_one : ¬ sl2Base.IsPos 1 := rankOneBase_not_isPos_one _ _ _ _ _

lemma pgl2Base_isPos_zero : pgl2Base.IsPos 0 := rankOneBase_isPos_zero _ _ _ _ _

lemma pgl2Base_not_isPos_one : ¬ pgl2Base.IsPos 1 := rankOneBase_not_isPos_one _ _ _ _ _

/-- Dominance of a coweight, read on the simple roots. -/
lemma mem_dominantCoweights_iff {ι : Type*} {P : RootDatum ι ℤ ℤ} (b : P.Base) (μ : ℤ) :
    μ ∈ b.dominantCoweights ↔ ∀ j ∈ b.support, 0 ≤ P.toLinearMap (P.root j) μ := by
  change (∀ j ∈ b.support, ∃ n : ℕ, P.toLinearMap (P.root j) μ = n) ↔ _
  refine forall₂_congr fun j _ => ⟨?_, fun h => ⟨_, (Int.toNat_of_nonneg h).symm⟩⟩
  rintro ⟨n, hn⟩
  rw [hn]; exact Int.natCast_nonneg n

/-- A quasi-minuscule coweight satisfies the three clauses of the source: it is not `0`, it is not
minuscule, and it pairs to at most `2` with each positive root.
Catalogue: rt-def-quasi-minuscule-coweight. -/
theorem isQuasiMinuscule_clauses {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootDatum ι M N} {b : P.Base} {μ : N} (h : b.IsQuasiMinuscule μ) :
    μ ≠ 0 ∧ ¬ b.IsMinuscule μ ∧ ∀ j, b.IsPos j → P.toLinearMap (P.root j) μ ≤ 2 := by
  obtain ⟨-, i, hi, rfl, h⟩ := h
  have h2 : P.toLinearMap (P.root i) (P.coroot i) = 2 := P.root_coroot_two i
  refine ⟨fun h0 => ?_, fun hm => ?_, fun j hj => ?_⟩
  · rw [h0, map_zero] at h2
    norm_num at h2
  · have := hm.2.2 i hi
    omega
  · rcases eq_or_ne j i with rfl | hne
    · exact h2.le
    · exact (h j hj hne).trans one_le_two

/-- For `SL₂` the quasi-minuscule coweight is the positive coroot `α^∨ = 1`. Fails if
dominance and the positivity of the root are dropped (then `-1` qualifies).
Catalogue: rt-def-quasi-minuscule-coweight. -/
theorem sl2_isQuasiMinuscule_iff (μ : ℤ) : sl2Base.IsQuasiMinuscule μ ↔ μ = sl2.coroot 0 := by
  constructor
  · rintro ⟨-, i, hi, rfl, -⟩
    fin_cases i
    · rfl
    · exact absurd hi sl2Base_not_isPos_one
  · rintro rfl
    refine ⟨(mem_dominantCoweights_iff _ _).mpr fun j hj => ?_, 0, sl2Base_isPos_zero, rfl,
      fun j hj hne => ?_⟩
    · obtain rfl : j = 0 := Finset.mem_singleton.1 hj
      exact (sl2.root_coroot_two 0).symm ▸ zero_le_two
    · fin_cases j
      · exact absurd rfl hne
      · exact absurd hj sl2Base_not_isPos_one

/-- At the adjoint group: for `PGL₂` it is the coroot `2`, not the minuscule `1`. Fails if
any dominant coweight with values at most `2` counts (then `1` qualifies too).
Catalogue: rt-def-quasi-minuscule-coweight. -/
theorem pgl2_isQuasiMinuscule_iff (μ : ℤ) : pgl2Base.IsQuasiMinuscule μ ↔ μ = 2 := by
  constructor
  · rintro ⟨-, i, hi, rfl, -⟩
    fin_cases i
    · rfl
    · exact absurd hi pgl2Base_not_isPos_one
  · rintro rfl
    refine ⟨(mem_dominantCoweights_iff _ _).mpr fun j hj => ?_, 0, pgl2Base_isPos_zero, rfl,
      fun j hj hne => ?_⟩
    · obtain rfl : j = 0 := Finset.mem_singleton.1 hj
      exact (pgl2.root_coroot_two 0).symm ▸ zero_le_two
    · fin_cases j
      · exact absurd rfl hne
      · exact absurd hj pgl2Base_not_isPos_one

/-- Degenerate case: `0` is never quasi-minuscule.
Catalogue: rt-def-quasi-minuscule-coweight. -/
theorem not_isQuasiMinuscule_zero {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootDatum ι M N} (b : P.Base) : ¬ b.IsQuasiMinuscule 0 :=
  fun h => (isQuasiMinuscule_clauses h).1 rfl

/-- The root datum of `𝔾_m`: `X = Y = ℤ`, no roots. -/
def torus : RootDatum Empty ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  root := ⟨isEmptyElim, fun a => isEmptyElim a⟩
  coroot := ⟨isEmptyElim, fun a => isEmptyElim a⟩
  root_coroot_two := isEmptyElim
  reflectionPerm := isEmptyElim
  reflectionPerm_root := isEmptyElim
  reflectionPerm_coroot := isEmptyElim

/-- The empty base of `𝔾_m`. -/
def torusBase : torus.Base where
  support := ∅
  linearIndepOn_root := by simp
  linearIndepOn_coroot := by simp
  root_mem_or_neg_mem := isEmptyElim
  coroot_mem_or_neg_mem := isEmptyElim

/-- Degenerate case: a root datum with no roots has no quasi-minuscule coweight (every nonzero
coweight is minuscule).
Catalogue: rt-def-quasi-minuscule-coweight. -/
theorem torus_not_isQuasiMinuscule (μ : ℤ) : ¬ torusBase.IsQuasiMinuscule μ :=
  fun ⟨_, i, _⟩ => isEmptyElim i

/-- `λ = ρ̌` takes the value `1` at the simple root of `SL₂` (`λ(t)` acts on `𝔤_α` by
`t`). Fails for the normalisation `2ρ̌` on the root lattice.
Catalogue: rt-con-cocharacters-lambda-gm-h-ad-lambda-gm-h-lifting-f-had-isomor. -/
theorem sl2_rhoCheckAdjoint_root :
    sl2Base.rhoCheckAdjoint ⟨sl2.root 0, Submodule.subset_span ⟨0, rfl⟩⟩ = 1 := by
  have h0 : (0 : Fin 2) ∈ sl2Base.support := by simp [sl2Base, rankOneBase]
  have : (⟨sl2.root 0, Submodule.subset_span ⟨0, rfl⟩⟩ : sl2.rootSpan ℤ) =
      sl2Base.toWeightBasisInt ⟨0, h0⟩ := Subtype.ext (by simp)
  rw [this, RootPairing.Base.rhoCheckAdjoint, Module.Basis.sumCoords_self_apply]

/-- Characterisation: `λ#(t) mod Z = λ(t)²` for `SL₂`, i.e. `2ρ̌ ↦ 2 λ` under
`X_*(T) → X_*(T_ad)`. Fails if `λ#` sums all coroots, if `λ` is `2ρ̌`, or if `T → T_ad` is taken
with the wrong sign.
Catalogue: rt-con-cocharacters-lambda-gm-h-ad-lambda-gm-h-lifting-f-had-isomor. -/
theorem sl2_toAdjoint_twoRhoCheck :
    sl2.toAdjointCocharacter sl2Base.twoRhoCheck = 2 • sl2Base.rhoCheckAdjoint := by
  have htr : sl2Base.twoRhoCheck = 1 := by
    rw [RootPairing.Base.twoRhoCheck, Finset.sum_filter, Fin.sum_univ_two,
      if_pos sl2Base_isPos_zero, if_neg sl2Base_not_isPos_one, add_zero]
    rfl
  refine sl2Base.toWeightBasisInt.ext fun j => ?_
  obtain ⟨j, hj⟩ := j
  obtain rfl : j = 0 := by simpa [sl2Base, rankOneBase] using hj
  rw [LinearMap.smul_apply, RootPairing.Base.rhoCheckAdjoint, Module.Basis.sumCoords_self_apply,
    htr]
  change sl2.toLinearMap ((sl2Base.toWeightBasisInt ⟨0, hj⟩ : sl2.rootSpan ℤ) : ℤ) 1 = 2 • 1
  rw [RootPairing.Base.coe_toWeightBasisInt_apply]
  simp [sl2]

/-- Degenerate case: with no roots, `λ = 0` and `λ# = 0`. Fails if `λ#` is not a sum over roots
(e.g. a sum of fundamental coweights of a fixed lattice basis).
Catalogue: rt-con-cocharacters-lambda-gm-h-ad-lambda-gm-h-lifting-f-had-isomor. -/
theorem torus_twoRhoCheck_rhoCheckAdjoint :
    torusBase.twoRhoCheck = 0 ∧ torusBase.rhoCheckAdjoint = 0 := by
  refine ⟨Finset.sum_eq_zero fun j _ => isEmptyElim j, LinearMap.ext fun x => ?_⟩
  exact LinearMap.congr_fun (torusBase.toWeightBasisInt.ext (f₁ := torusBase.rhoCheckAdjoint)
    (f₂ := 0) fun j => isEmptyElim j.1) x

/-- The standard pairing `⟨x, y⟩ = x₁ y₁ + x₂ y₂` on `ℤ²`. -/
def dot : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y => x.1 * y.1 + x.2 * y.2) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

@[simp] lemma dot_apply (x y : ℤ × ℤ) : dot x y = x.1 * y.1 + x.2 * y.2 := rfl

lemma dot_flip : dot.flip = dot := by
  ext <;> simp [mul_comm]

lemma dot_bijective : Function.Bijective dot := by
  refine ⟨fun x y h => ?_, fun f => ⟨(f (1, 0), f (0, 1)), ?_⟩⟩
  · have h1 := LinearMap.congr_fun h (1, 0)
    have h2 := LinearMap.congr_fun h (0, 1)
    simp at h1 h2
    exact Prod.ext h1 h2
  · ext <;> simp

instance dotPerfPair : dot.IsPerfPair where
  bijective_left := dot_bijective
  bijective_right := by rw [dot_flip]; exact dot_bijective

/-- Roots of `A₂`: `α, β, α + β, -α, -β, -(α + β)`. -/
def a2Root : Fin 6 ↪ ℤ × ℤ :=
  ⟨![(1, 0), (0, 1), (1, 1), (-1, 0), (0, -1), (-1, -1)], by decide⟩

/-- Coroots of `A₂`. -/
def a2Coroot : Fin 6 ↪ ℤ × ℤ :=
  ⟨![(2, -1), (-1, 2), (1, 1), (-2, 1), (1, -2), (-1, -1)], by decide⟩

/-- The reflections of `A₂` as permutations of the six roots. -/
def a2Perm : Fin 6 → Equiv.Perm (Fin 6) :=
  ![Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 4 5,
    Equiv.swap 1 4 * Equiv.swap 0 2 * Equiv.swap 3 5,
    Equiv.swap 2 5 * Equiv.swap 0 4 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 4 5,
    Equiv.swap 1 4 * Equiv.swap 0 2 * Equiv.swap 3 5,
    Equiv.swap 2 5 * Equiv.swap 0 4 * Equiv.swap 1 3]

/-- The root datum of type `A₂` (of `PGL₃`). -/
def a2 : RootDatum (Fin 6) (ℤ × ℤ) (ℤ × ℤ) where
  toLinearMap := dot
  root := a2Root
  coroot := a2Coroot
  root_coroot_two i := by fin_cases i <;> decide
  reflectionPerm := a2Perm
  reflectionPerm_root i j := by fin_cases i <;> fin_cases j <;> decide
  reflectionPerm_coroot i j := by fin_cases i <;> fin_cases j <;> decide

lemma a2_root_mem_closure {s : Set (ℤ × ℤ)} (h0 : a2.root 0 ∈ AddSubmonoid.closure s)
    (h1 : a2.root 1 ∈ AddSubmonoid.closure s) (i : Fin 6) :
    a2.root i ∈ AddSubmonoid.closure s ∨ -a2.root i ∈ AddSubmonoid.closure s := by
  have h2 : a2.root 2 = a2.root 0 + a2.root 1 := by decide
  have h3 : -a2.root 3 = a2.root 0 := by decide
  have h4 : -a2.root 4 = a2.root 1 := by decide
  have h5 : -a2.root 5 = a2.root 0 + a2.root 1 := by decide
  fin_cases i
  · exact Or.inl h0
  · exact Or.inl h1
  · exact Or.inl (h2 ▸ add_mem h0 h1)
  · exact Or.inr (h3 ▸ h0)
  · exact Or.inr (h4 ▸ h1)
  · exact Or.inr (h5 ▸ add_mem h0 h1)

lemma a2_coroot_mem_closure {s : Set (ℤ × ℤ)} (h0 : a2.coroot 0 ∈ AddSubmonoid.closure s)
    (h1 : a2.coroot 1 ∈ AddSubmonoid.closure s) (i : Fin 6) :
    a2.coroot i ∈ AddSubmonoid.closure s ∨ -a2.coroot i ∈ AddSubmonoid.closure s := by
  have h2 : a2.coroot 2 = a2.coroot 0 + a2.coroot 1 := by decide
  have h3 : -a2.coroot 3 = a2.coroot 0 := by decide
  have h4 : -a2.coroot 4 = a2.coroot 1 := by decide
  have h5 : -a2.coroot 5 = a2.coroot 0 + a2.coroot 1 := by decide
  fin_cases i
  · exact Or.inl h0
  · exact Or.inl h1
  · exact Or.inl (h2 ▸ add_mem h0 h1)
  · exact Or.inr (h3 ▸ h0)
  · exact Or.inr (h4 ▸ h1)
  · exact Or.inr (h5 ▸ add_mem h0 h1)

/-- The base `Δ = {α, β}` of `A₂`. -/
def a2Base : a2.Base where
  support := {0, 1}
  linearIndepOn_root := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    simp [a2, a2Root] at h
    exact h
  linearIndepOn_coroot := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    simp [a2, a2Coroot] at h
    omega
  root_mem_or_neg_mem := a2_root_mem_closure
    (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
    (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
  coroot_mem_or_neg_mem := a2_coroot_mem_closure
    (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
    (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)

lemma a2_isPos_zero : a2Base.IsPos 0 :=
  RootPairing.Base.isPos_of_mem_support (by simp [a2Base])
lemma a2_isPos_one : a2Base.IsPos 1 :=
  RootPairing.Base.isPos_of_mem_support (by simp [a2Base])
lemma a2_isPos_two : a2Base.IsPos 2 := a2_isPos_zero.add a2_isPos_one (by decide)

lemma a2_not_isPos {i : Fin 6} (c : ℤ × ℤ) (hc : c.1 + c.2 < 0)
    (h : a2.root i = c.1 • a2.root 0 + c.2 • a2.root 1) : ¬ a2Base.IsPos i := by
  rw [RootPairing.Base.isPos_iff, a2Base.height_eq_sum (f := ![c.1, c.2, 0, 0, 0, 0])]
  · simp [a2Base]; omega
  · rw [show a2Base.support = {0, 1} from rfl, Finset.sum_pair (by decide)]
    simpa using h

lemma a2_not_isPos_three : ¬ a2Base.IsPos 3 := a2_not_isPos (-1, 0) (by decide) (by decide)
lemma a2_not_isPos_four : ¬ a2Base.IsPos 4 := a2_not_isPos (0, -1) (by decide) (by decide)
lemma a2_not_isPos_five : ¬ a2Base.IsPos 5 := a2_not_isPos (-1, -1) (by decide) (by decide)

/-- Dominance for `A₂`: the simple roots are the coordinates of `ℤ²`. -/
lemma a2_mem_dominantCoweights_iff (μ : ℤ × ℤ) :
    μ ∈ a2Base.dominantCoweights ↔ 0 ≤ μ.1 ∧ 0 ≤ μ.2 := by
  have h0 : a2.toLinearMap (a2.root 0) μ = μ.1 := by simp [a2, a2Root]
  have h1 : a2.toLinearMap (a2.root 1) μ = μ.2 := by simp [a2, a2Root]
  change (∀ j ∈ ({0, 1} : Finset (Fin 6)), ∃ n : ℕ, a2.toLinearMap (a2.root j) μ = n) ↔ _
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, h0, h1]
  exact and_congr ⟨fun ⟨n, hn⟩ => by omega, fun h => ⟨_, (Int.toNat_of_nonneg h).symm⟩⟩
    ⟨fun ⟨n, hn⟩ => by omega, fun h => ⟨_, (Int.toNat_of_nonneg h).symm⟩⟩

/-- Test (rank 2): for `A₂` the quasi-minuscule coweight is `θ = α^∨ + β^∨ = (1, 1)`, the dominant
coroot.
Catalogue: rt-def-quasi-minuscule-coweight. -/
theorem a2_isQuasiMinuscule_iff (μ : ℤ × ℤ) : a2Base.IsQuasiMinuscule μ ↔ μ = (1, 1) := by
  constructor
  · rintro ⟨hd, i, hi, rfl, -⟩
    rw [a2_mem_dominantCoweights_iff] at hd
    fin_cases i
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
    · rfl
    · exact absurd hi a2_not_isPos_three
    · exact absurd hi a2_not_isPos_four
    · exact absurd hi a2_not_isPos_five
  · rintro rfl
    refine ⟨(a2_mem_dominantCoweights_iff _).2 ⟨zero_le_one, zero_le_one⟩, 2, a2_isPos_two, rfl,
      fun j hj hne => ?_⟩
    fin_cases j
    · decide
    · decide
    · exact absurd rfl hne
    · exact absurd hj a2_not_isPos_three
    · exact absurd hj a2_not_isPos_four
    · exact absurd hj a2_not_isPos_five

/-- Non-instance (rank 2): for `A₂` the coweight `2ω₁^∨ = (2, 0)` is dominant, not `0` and not
minuscule, and pairs to at most `2` with each positive root; it is no coroot, so not
quasi-minuscule.
Catalogue: rt-def-quasi-minuscule-coweight. -/
theorem a2_two_fundamental_not_isQuasiMinuscule :
    ((2, 0) : ℤ × ℤ) ∈ a2Base.dominantCoweights ∧ ((2, 0) : ℤ × ℤ) ≠ 0 ∧
      ¬ a2Base.IsMinuscule ((2, 0) : ℤ × ℤ) ∧
      (∀ j, a2Base.IsPos j → a2.toLinearMap (a2.root j) ((2, 0) : ℤ × ℤ) ≤ 2) ∧
      ¬ a2Base.IsQuasiMinuscule ((2, 0) : ℤ × ℤ) := by
  refine ⟨(a2_mem_dominantCoweights_iff _).2 ⟨zero_le_two, le_rfl⟩, by decide,
    fun h => absurd (h.2.2 0 a2_isPos_zero) (by decide), fun j _ => ?_,
    fun h => absurd ((a2_isQuasiMinuscule_iff _).1 h) (by decide)⟩
  fin_cases j <;> decide

/-- Test (rank 2): for `A₂`, `λ# = 2ρ̌` is the sum `(2, -1) + (-1, 2) + (1, 1) = (2, 2)` of the
three positive coroots. Fails if `λ#` sums only the simple coroots (`(1, 1)`), or all coroots.
Catalogue: rt-con-cocharacters-lambda-gm-h-ad-lambda-gm-h-lifting-f-had-isomor. -/
theorem a2_twoRhoCheck : a2Base.twoRhoCheck = (2, 2) := by
  rw [RootPairing.Base.twoRhoCheck, Finset.sum_filter, Fin.sum_univ_six, if_pos a2_isPos_zero,
    if_pos a2_isPos_one, if_pos a2_isPos_two, if_neg a2_not_isPos_three,
    if_neg a2_not_isPos_four, if_neg a2_not_isPos_five]
  decide

/-- Characterisation (rank 2): `λ#(t) mod Z = λ(t)²` for `A₂`: `2ρ̌` pairs to `2` with both
simple roots. Fails if `λ#` sums only simple coroots (pairing `1`), if `λ = 2ρ̌`, or if
`T → T_ad` has the wrong sign.
Catalogue: rt-con-cocharacters-lambda-gm-h-ad-lambda-gm-h-lifting-f-had-isomor. -/
theorem a2_toAdjoint_twoRhoCheck :
    a2.toAdjointCocharacter a2Base.twoRhoCheck = 2 • a2Base.rhoCheckAdjoint := by
  refine a2Base.toWeightBasisInt.ext fun j => ?_
  obtain ⟨j, hj⟩ := j
  rw [LinearMap.smul_apply, RootPairing.Base.rhoCheckAdjoint, Module.Basis.sumCoords_self_apply,
    a2_twoRhoCheck]
  change a2.toLinearMap ((a2Base.toWeightBasisInt ⟨j, hj⟩ : a2.rootSpan ℤ) : ℤ × ℤ) (2, 2) = 2 • 1
  rw [RootPairing.Base.coe_toWeightBasisInt_apply]
  have hj' : j = 0 ∨ j = 1 := by simpa [a2Base] using hj
  rcases hj' with rfl | rfl <;> rfl

section Harmonic
open LieAlgebra MvPolynomial
variable {k L ι : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
  (b : Module.Basis ι k L)

omit [CharZero k] in
/-- Characterisation: on `S¹(𝔤) ≅ 𝔤` the derivation `ad x` of `S(𝔤)` is the bracket `[x, -]`.
Fails for the opposite sign `X_j ↦ [b j, x]` or a derivation not extending `ad`.
Catalogue: rt-def-harmonic-polynomials. -/
theorem symmetricAdjointField_linear (x y : L) :
    symmetricAdjointField b x (Finsupp.linearCombination k X (b.repr y)) =
      Finsupp.linearCombination k X (b.repr ⁅x, y⁆) := by
  have := LinearMap.congr_fun (b.ext (f₁ := (symmetricAdjointField b x).toLinearMap ∘ₗ
      Finsupp.linearCombination k X ∘ₗ b.repr.toLinearMap)
    (f₂ := Finsupp.linearCombination k X ∘ₗ b.repr.toLinearMap ∘ₗ LieModule.toEnd k L L x)
    fun j => by simp [symmetricAdjointField, mkDerivation_X]) y
  simpa using this

/-- Degenerate case: the constants are harmonic (`J₊` has no constant term). Fails if all of `J`
(including `1`) is used instead of `J₊`.
Catalogue: rt-def-harmonic-polynomials. -/
theorem one_mem_harmonicPolynomials :
    (1 : MvPolynomial ι k) ∈ harmonicPolynomials b := by
  classical
  simp only [harmonicPolynomials, Submodule.mem_iInf, LinearMap.mem_ker]
  intro u hu
  have h0 : u.coeff 0 = 0 :=
    (Ideal.span_le.mpr fun v hv => hv.1 :
      Ideal.span _ ≤ RingHom.ker (constantCoeff : MvPolynomial ι k →+* k)) hu
  rw [apolarPairing, LinearMap.sum_apply, Finset.sum_eq_single 0]
  · simp [h0]
  · intro a _ ha
    simp [coeff_one, Ne.symm ha]
  · intro h
    simp [notMem_support_iff.mp h]

end Harmonic

/-- The apolar pairing is `⟨u, f⟩ = (∂(u) f)(0)`, so `⟨X², X²⟩ = 2! = 2`. Fails for the
factorial-free pairing `Σ u_a f_a` (value `1`).
Catalogue: rt-def-harmonic-polynomials. -/
theorem apolarPairing_X_sq :
    LieAlgebra.apolarPairing (MvPolynomial.X () ^ 2 : MvPolynomial Unit ℚ)
      (MvPolynomial.X () ^ 2) = 2 := by
  rw [LieAlgebra.apolarPairing, MvPolynomial.X_pow_eq_monomial, MvPolynomial.support_monomial,
    if_neg one_ne_zero]
  simp [Finsupp.prod_single_index]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Non-instance: for the abelian `𝔤 = ℚ` the coordinate `X` is invariant, hence not harmonic.
Fails if `H` is confused with the invariants `J`, or if `ad` ignores the bracket.
Catalogue: rt-def-harmonic-polynomials. -/
theorem X_notMem_harmonicPolynomials_abelian :
    MvPolynomial.X () ∉
      LieAlgebra.harmonicPolynomials (k := ℚ) (L := ℚ) (Module.Basis.singleton Unit ℚ) := by
  intro h
  simp only [LieAlgebra.harmonicPolynomials, Submodule.mem_iInf, LinearMap.mem_ker] at h
  have := h (MvPolynomial.X ()) (Ideal.subset_span ⟨by simp, fun x => by
    simp [LieAlgebra.symmetricAdjointField, Ring.lie_def]⟩)
  simp [LieAlgebra.apolarPairing, MvPolynomial.support_X, Finsupp.prod_single_index] at this

section HarmonicSl2
open LieAlgebra MvPolynomial
variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] (b : Module.Basis (Fin 3) ℚ L)

/-- The linear part `Σ_l f_{e_l} b l ∈ 𝔤` of `f ∈ S(𝔤)`. -/
def linPart (f : MvPolynomial (Fin 3) ℚ) : L := ∑ l, coeff (Finsupp.single l 1) f • b l

lemma coeff_single_one_mul (l : Fin 3) (p q : MvPolynomial (Fin 3) ℚ) :
    coeff (Finsupp.single l 1) (p * q) =
      constantCoeff p * coeff (Finsupp.single l 1) q +
        constantCoeff q * coeff (Finsupp.single l 1) p := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ, constantCoeff, mul_comm]

lemma coeff_linearCombination_X (c : Fin 3 →₀ ℚ) (a : Fin 3 →₀ ℕ) :
    coeff a (Finsupp.linearCombination ℚ X c : MvPolynomial (Fin 3) ℚ) =
      ∑ l, c l * if Finsupp.single l 1 = a then 1 else 0 := by
  classical
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), coeff_sum]
  simp [coeff_X]

lemma linPart_linearCombination_X (y : L) :
    linPart b (Finsupp.linearCombination ℚ X (b.repr y)) = y := by
  classical
  conv_rhs => rw [← b.sum_repr y]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [coeff_linearCombination_X]
  simp [Finsupp.single_left_inj one_ne_zero]

lemma constantCoeff_linearCombination_X (c : Fin 3 →₀ ℚ) :
    constantCoeff (Finsupp.linearCombination ℚ X c : MvPolynomial (Fin 3) ℚ) = 0 := by
  classical
  change coeff 0 _ = 0
  rw [coeff_linearCombination_X]
  simp

/-- `ad x` preserves the constant term (`0`) and acts on the linear part by `[x, -]`. -/
lemma symmetricAdjointField_linPart (x : L) (p : MvPolynomial (Fin 3) ℚ) :
    constantCoeff (symmetricAdjointField b x p) = 0 ∧
      linPart b (symmetricAdjointField b x p) = ⁅x, linPart b p⁆ := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← algebraMap_eq, Derivation.map_algebraMap]
    have h0 : ∀ l : Fin 3, (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single l 1 :=
      fun l h => one_ne_zero (Finsupp.single_eq_zero.mp h.symm)
    simp [linPart, coeff_C, h0]
  | add p q hp hq =>
    simp only [map_add, linPart, coeff_add, add_smul, Finset.sum_add_distrib, lie_add] at hp hq ⊢
    exact ⟨by rw [hp.1, hq.1, add_zero], by rw [hp.2, hq.2]⟩
  | mul_X p n hp =>
    have hX : symmetricAdjointField b x (X n) =
        Finsupp.linearCombination ℚ X (b.repr ⁅x, b n⁆) := mkDerivation_X _ _ _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hX]
    refine ⟨by simp [constantCoeff_linearCombination_X, hp.1], ?_⟩
    have hl : ∀ q : MvPolynomial (Fin 3) ℚ, linPart b (q * X n) = constantCoeff q • b n := by
      intro q
      simp only [linPart, coeff_single_one_mul, constantCoeff_X, zero_mul, add_zero, coeff_X,
        Finsupp.single_left_inj one_ne_zero, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hm : ∀ q r : MvPolynomial (Fin 3) ℚ, linPart b (q * r) =
        constantCoeff q • linPart b r + constantCoeff r • linPart b q := by
      intro q r
      simp only [linPart, coeff_single_one_mul, add_smul, mul_smul, Finset.sum_add_distrib,
        Finset.smul_sum]
    have ha : ∀ q r : MvPolynomial (Fin 3) ℚ, linPart b (q + r) = linPart b q + linPart b r := by
      intro q r
      simp only [linPart, coeff_add, add_smul, Finset.sum_add_distrib]
    rw [ha, hm p, hm (X n), hl p, constantCoeff_linearCombination_X, linPart_linearCombination_X,
      hp.1, constantCoeff_X]
    simp [lie_smul]

/-- The Casimir `X₁² + 4 X₀ X₂` (`h² + 4ef`) of `𝔰𝔩₂` in `S(𝔤)`. -/
def casimir : MvPolynomial (Fin 3) ℚ := X 1 ^ 2 + (4 : ℚ) • (X 0 * X 2)

/-- `⟨u, X^a⟩ = a! u_a`. -/
lemma apolarPairing_monomial_one (u : MvPolynomial (Fin 3) ℚ) (a : Fin 3 →₀ ℕ) :
    apolarPairing u (monomial a 1) = u.coeff a * a.prod fun _ n => (n.factorial : ℚ) := by
  classical
  rw [apolarPairing, LinearMap.sum_apply, Finset.sum_eq_single a]
  · simp
  · intro c _ hc
    simp [coeff_monomial, Ne.symm hc]
  · intro ha
    simp [notMem_support_iff.mp ha]

variable {b}
variable (he : ⁅b 1, b 0⁆ = (2 : ℚ) • b 0) (hf : ⁅b 1, b 2⁆ = (-2 : ℚ) • b 2)
  (hef : ⁅b 0, b 2⁆ = b 1)
include he hf hef

/-- `𝔰𝔩₂` has trivial centre. -/
lemma eq_zero_of_lie_eq_zero (y : L) (hy : ∀ x : L, ⁅x, y⁆ = 0) : y = 0 := by
  rw [← b.sum_repr y, Fin.sum_univ_three] at hy ⊢
  have h1 := congrArg (fun z => b.repr z) (hy (b 1))
  have h0 := congrArg (fun z => b.repr z) (hy (b 0))
  have he' : ⁅b 0, b 1⁆ = (-2 : ℚ) • b 0 := by rw [← lie_skew, he, neg_smul]
  simp only [lie_add, lie_smul, lie_self, he, hf, he', hef, smul_zero, map_add, map_smul,
    b.repr_self, map_zero, add_zero, zero_add] at h1 h0
  have a0 := Finsupp.ext_iff.mp h1 0
  have a2 := Finsupp.ext_iff.mp h1 2
  have a1 := Finsupp.ext_iff.mp h0 0
  simp [Finsupp.single_apply] at a0 a2 a1
  simp [a0, a1, a2]

/-- `J₊ S(𝔰𝔩₂)` has no terms of degree `≤ 1` (there are no invariant linear forms). -/
lemma coeff_single_one_eq_zero_of_mem {u : MvPolynomial (Fin 3) ℚ}
    (hu : u ∈ Ideal.span {v | constantCoeff v = 0 ∧ ∀ x, symmetricAdjointField b x v = 0}) :
    constantCoeff u = 0 ∧ ∀ l, coeff (Finsupp.single l 1) u = 0 := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    refine ⟨hv.1, fun l => ?_⟩
    have hc : linPart b v = 0 := eq_zero_of_lie_eq_zero he hf hef _ fun x => by
      rw [← (symmetricAdjointField_linPart b x v).2, hv.2 x]
      simp [linPart]
    have := congrArg (fun z => b.repr z l) hc
    simpa [linPart, map_sum, Finsupp.single_apply] using this
  | zero => simp
  | add p q _ _ hp hq => exact ⟨by rw [map_add, hp.1, hq.1, add_zero],
      fun l => by rw [coeff_add, hp.2 l, hq.2 l, add_zero]⟩
  | smul a p _ hp => exact ⟨by rw [smul_eq_mul, map_mul, hp.1, mul_zero],
      fun l => by rw [smul_eq_mul, coeff_single_one_mul, hp.1, hp.2 l]; ring⟩

/-- Test (degree `1` of `Ch(γ, H) = a(γ)⁻¹` at `γ = 1`, for `𝔰𝔩₂` over `ℚ`): `dim H₁ = 3`, the
`q⁻¹`-coefficient of `(1 + q⁻¹)/(1 - q⁻¹)²`; all linear forms are harmonic. Fails if `H` is the
invariants `J` (`dim J₁ = 0`), or if the constant-term condition on `J₊` is dropped.
Catalogue: rt-def-harmonic-polynomials. -/
theorem sl2_finrank_harmonic_one :
    Module.finrank ℚ (harmonicPolynomials b ⊓ homogeneousSubmodule (Fin 3) ℚ 1 :
      Submodule ℚ (MvPolynomial (Fin 3) ℚ)) = 3 := by
  classical
  have hle : homogeneousSubmodule (Fin 3) ℚ 1 ≤ harmonicPolynomials b := by
    rw [homogeneousSubmodule_one_eq_span_X, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    simp only [SetLike.mem_coe, harmonicPolynomials, Submodule.mem_iInf, LinearMap.mem_ker]
    intro u hu
    rw [apolarPairing, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    simp only [LinearMap.smul_apply, lcoeff_apply, coeff_X, smul_eq_mul]
    split_ifs with ha
    · rw [← ha, (coeff_single_one_eq_zero_of_mem he hf hef hu).2 l]; ring
    · ring
  rw [inf_eq_right.mpr hle, homogeneousSubmodule_one_eq_span_X,
    finrank_span_eq_card (MvPolynomial.linearIndependent_X (R := ℚ) (σ := Fin 3)), Fintype.card_fin]

/-- The Casimir is `ad`-invariant. -/
lemma symmetricAdjointField_casimir (x : L) : symmetricAdjointField b x casimir = 0 := by
  have hX : ∀ j, symmetricAdjointField b x (X j) =
      Finsupp.linearCombination ℚ X (b.repr ⁅x, b j⁆) := fun j => mkDerivation_X _ _ _
  have h01 : ⁅b 0, b 1⁆ = (-2 : ℚ) • b 0 := by rw [← lie_skew, he, neg_smul]
  have h21 : ⁅b 2, b 1⁆ = (2 : ℚ) • b 2 := by rw [← lie_skew, hf, neg_smul, neg_neg]
  have h20 : ⁅b 2, b 0⁆ = -b 1 := by rw [← lie_skew, hef]
  have hx := b.sum_repr x
  rw [Fin.sum_univ_three] at hx
  simp only [casimir, map_add, Derivation.map_smul, Derivation.leibniz_pow, Derivation.leibniz,
    hX]
  rw [← hx]
  simp only [add_lie, smul_lie, lie_self, he, hf, hef, h01, h21, h20, smul_zero, add_zero,
    zero_add, smul_neg, map_neg, map_add, map_smul, b.repr_self, Finsupp.smul_single,
    Finsupp.linearCombination_single, smul_eq_C_mul, smul_eq_mul, nsmul_eq_mul]
  simp only [map_neg, map_mul, map_ofNat]
  ring

/-- Non-instance (degree `3`, meets `J₊ S(𝔤)` beyond `J₊`): for `𝔰𝔩₂`, `X_h³ ∉ H`, since
`⟨Casimir · X_h, X_h³⟩ = 3! ≠ 0`. Fails if `H ⊥ J₊` only (dropping `Ideal.span`: `J₊` has no
degree-`3` part), or if `H` is the invariants `J`.
Catalogue: rt-def-harmonic-polynomials. -/
theorem X_one_pow_three_notMem_harmonicPolynomials :
    (X 1 ^ 3 : MvPolynomial (Fin 3) ℚ) ∉ harmonicPolynomials b := by
  classical
  intro h
  simp only [harmonicPolynomials, Submodule.mem_iInf, LinearMap.mem_ker] at h
  have hu : casimir * X 1 ∈ Ideal.span {v : MvPolynomial (Fin 3) ℚ |
      constantCoeff v = 0 ∧ ∀ x, symmetricAdjointField b x v = 0} :=
    Ideal.mul_mem_right _ _ (Ideal.subset_span
      ⟨by simp [casimir], symmetricAdjointField_casimir he hf hef⟩)
  have h3 := h _ hu
  rw [X_pow_eq_monomial, apolarPairing_monomial_one, coeff_mul_X', if_pos (by simp)] at h3
  have hs : Finsupp.single (1 : Fin 3) 3 - Finsupp.single 1 1 = Finsupp.single 1 2 := by
    ext l; by_cases hl : l = 1 <;> simp [hl]
  rw [hs, casimir, coeff_add, coeff_smul, coeff_mul_X', if_neg (by simp), X_pow_eq_monomial,
    coeff_monomial, if_pos rfl, Finsupp.prod_single_index (by simp)] at h3
  norm_num [Nat.factorial] at h3

end HarmonicSl2

end RootSL2Sanity

namespace Given_0e3f35fd

namespace GivenExample

def target : Prop :=
    ∃ (k : Type)
      (inst1 : CommRing.{0} k)
      (H : Type)
      (inst3 : CommRing.{0} H)
      (inst4 : HopfAlgebra.{0, 0} k H)
      (ι : Type)
      (X : Type)
      (Y : Type)
      (inst8 : Finite.{1} ι)
      (inst9 : AddCommGroup.{0} X)
      (inst10 : AddCommGroup.{0} Y)
      (inst11 : Module.Finite.{0, 0} Int X)
      (inst12 : Module.Finite.{0, 0} Int Y)
      (G : HopfAlgebra.SplitReductiveGroup.{0, 0, 0, 0, 0} k H ι X Y)
      (i : ι),
      Nontrivial.{0} k ∧
      Nontrivial.{0} H ∧
      Nontrivial.{0} ι ∧
      Nontrivial.{0} X ∧
      Nontrivial.{0} Y ∧
      Nonempty.{2} (HopfAlgebra.SplitReductiveGroup.RootSL2.{0, 0, 0, 0, 0, 0} G i)

end GivenExample

namespace SL2

open Matrix HopfAlgebra HopfAlgebra.SLTwo WithConv MatrixGroups

noncomputable section

variable (k : Type) [CommRing k]

lemma upper_coe (R : Type) [CommRing R] (x : R) :
    (Matrix.SpecialLinearGroup.rootUpperUnipotent R x).1 = !![1, x; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.transvection, Matrix.transvection, Matrix.single]

lemma lower_coe (R : Type) [CommRing R] (x : R) :
    (Matrix.SpecialLinearGroup.rootLowerUnipotent R x).1 = !![1, 0; x, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.transvection, Matrix.transvection, Matrix.single]

lemma coroot_coe (R : Type) [CommRing R] (t : Rˣ) :
    (Matrix.SpecialLinearGroup.corootHom R t).1 = !![(t : R), 0; 0, ((t⁻¹ : Rˣ) : R)] := rfl

variable [IsDomain k]

/-- The `SL₂` attached to the positive root. -/
def rootSL2 : SplitReductiveGroup.RootSL2.{0, 0, 0, 0, 0, 0} (G k) 0 where
  toHom R _ _ := toHom k R
  toHom_map {R S} _ _ _ _ f g := by
    apply ptMat_injective
    rw [ptMat_pointsMap, ptMat_toHom, ptMat_toHom]
    rfl
  rootHom := upperAlg k
  negRootHom := lowerAlg k
  isRootHom := isRootHom_upper k
  isRootHom_neg := isRootHom_lower k
  toHom_upper R _ _ x := by
    apply ptMat_injective
    rw [ptMat_toHom, ptMat_upper, upper_coe]
  toHom_lower R _ _ x := by
    apply ptMat_injective
    rw [ptMat_toHom, ptMat_lower, lower_coe]
  toHom_coroot R _ _ t := by
    apply ptMat_injective
    rw [ptMat_toHom, coroot_coe]
    change _ = ptMat R (torusPoint (torusAlg k) (cocharacterPoint ((rootDatum).coroot' 0) t))
    rw [ptMat_torus, cochar_apply, cochar_apply]
    simp

end

end SL2

namespace GivenExample

theorem solution : GivenExample.target :=
  ⟨ℤ, _, HopfAlgebra.SLTwo.Coord ℤ, _, _, Fin 2, ℤ, ℤ, _, _, _, _, _, HopfAlgebra.SLTwo.G ℤ, 0, inferInstance,
    Bialgebra.nontrivial ℤ, inferInstance, inferInstance, inferInstance, ⟨SL2.rootSL2 ℤ⟩⟩

end GivenExample

/-- The closed term that `GivenExample.solution` above gives for
`RootSL2`, read off its proof term and written out; compilation checks it. -/
theorem example_RootSL2 : type_of% (And.right (And.right (And.right (And.right (And.right (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (GivenExample.solution))))))))))))))))))))) :=
  And.right (And.right (And.right (And.right (And.right (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (GivenExample.solution))))))))))))))))))))

end Given_0e3f35fd

