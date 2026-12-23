import Canon.AlgebraicGeometry.AlgebraicCycle.Numerical
import Canon.AlgebraicGeometry.EtaleCohomology.Divisor
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.KrullDimension.Polynomial

universe u

open CategoryTheory Limits Order TopologicalSpace

noncomputable section

namespace AlgebraicGeometry

variable {k : Type u} [Field k]

/-- `Z^r(X) = 0` for `r > dim X`, since every point has coheight at most `dim X`.
Catalogue: nt-def-group-of-algebraic-cycles. -/
theorem Scheme.cycles_eq_bot_of_krullDim_lt (X : Scheme.{u}) {r : ℕ} (h : krullDim X < r) :
    X.cycles r = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun c hc ↦
    Function.locallyFinsuppWithin.ext fun x ↦ by_contra fun hx ↦ ?_
  have h1 := (coheight_le_krullDim x).trans_lt h
  rw [(show ∀ x, c x ≠ 0 → coheight x = r from hc) x hx] at h1
  exact lt_irrefl (r : WithBot ℕ∞) (by exact_mod_cast h1)

open scoped Classical in
/-- The fundamental class of an irreducible scheme (`1` at the generic point) is a nonzero element
of `C(X)` in degree `0`; in particular `C(Spec K) ≠ 0`. Catches a grading shifted off
codimension `0`. Catalogue: nt-def-group-of-algebraic-cycles. -/
theorem Scheme.CycleGroup.nontrivial_of_irreducibleSpace (X : Scheme.{u}) [IrreducibleSpace X] :
    Nontrivial X.CycleGroup := by
  have hc : Function.locallyFinsuppWithin.single (genericPoint X) (1 : ℤ) ∈ X.cycles 0 := by
    refine fun x hx ↦ ?_
    rw [Function.locallyFinsuppWithin.single_apply] at hx
    split_ifs at hx with h
    · rw [h, coheight_eq_zero.2 fun y _ ↦ genericPoint_specializes y, Nat.cast_zero]
    · exact (hx rfl).elim
  refine ⟨⟨DirectSum.of (fun r ↦ X.cycles r) 0 ⟨_, hc⟩, 0, fun h ↦ ?_⟩⟩
  have h1 := congrArg
    (fun c : X.CycleGroup ↦ ((c 0 : X.cycles 0) : AlgebraicCycle X ℤ) (genericPoint X)) h
  simp only [DirectSum.of_eq_same, Function.locallyFinsuppWithin.single_apply, ↓reduceIte,
    DirectSum.zero_apply, ZeroMemClass.coe_zero, Function.locallyFinsuppWithin.coe_zero,
    Pi.zero_apply, one_ne_zero] at h1

open scoped Classical in
/-- A Weil divisor's cycle at `x` is its coefficient at the prime divisor with generic point `x`,
and `0` off the points of coheight one. -/
theorem Scheme.WeilDivisor.toCycle_apply {X : Scheme.{u}} (D : X.WeilDivisor) (x : X) :
    Scheme.WeilDivisor.toCycle D x =
      if h : coheight x = 1 then D (⟨x, h⟩ : X.PrimeDivisor) else 0 := by
  induction D using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    split_ifs <;> rfl
  | add D E hD hE =>
    rw [map_add, Function.locallyFinsuppWithin.coe_add, Pi.add_apply, hD, hE]
    split_ifs
    · rfl
    · exact add_zero 0
  | single Z n =>
    rw [Scheme.WeilDivisor.toCycle, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply,
      Function.locallyFinsuppWithin.coe_zsmul, Pi.smul_apply,
      Function.locallyFinsuppWithin.single_apply]
    split_ifs with h1 h2 h2
    · subst h1
      show n • (1 : ℤ) = Finsupp.single Z n Z
      rw [Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · exact (h2 (h1 ▸ Z.2)).elim
    · rw [smul_zero]
      exact (Finsupp.single_eq_of_ne (a' := (⟨x, h2⟩ : X.PrimeDivisor))
        fun e ↦ h1 (congrArg Subtype.val e)).symm
    · exact smul_zero n

/-- `Z^1(X)` is the group of Weil divisors. On a quasi-compact scheme a locally finite
cycle has finite support, so the codimension-one cycles are exactly the cycles of the Weil divisors
`Σ n_Z Z` of `Canon.AlgebraicGeometry.EtaleCohomology.Divisor`.
Catalogue: nt-def-group-of-algebraic-cycles. -/
theorem Scheme.range_weilDivisor_toCycle (X : Scheme.{u}) [CompactSpace X] :
    (Scheme.WeilDivisor.toCycle (X := X)).range = X.cycles 1 := by
  classical
  refine le_antisymm ?_ fun c hc ↦ ?_
  · rintro _ ⟨D, rfl⟩ x hx
    rw [Scheme.WeilDivisor.toCycle_apply] at hx
    split_ifs at hx with h
    · exact_mod_cast h
    · exact (hx rfl).elim
  · have hfin : (Function.support fun Z : X.PrimeDivisor ↦ c Z.1).Finite :=
      ((c.locallyFiniteSupport.finite_inter_support_of_isCompact isCompact_univ).preimage
        Subtype.val_injective.injOn).subset fun Z hZ ↦ ⟨trivial, hZ⟩
    refine ⟨Finsupp.ofSupportFinite _ hfin, Function.locallyFinsuppWithin.ext fun x ↦ ?_⟩
    rw [Scheme.WeilDivisor.toCycle_apply]
    split_ifs with h
    · rfl
    · exact (not_not.1 fun hx : c x ≠ 0 ↦ h (by exact_mod_cast hc x hx)).symm

/-- The identity `(X, X)` of a smooth `k`-variety is a smooth pair of codimension `0`.
Catalogue: nt-def-smooth-pair. -/
theorem Scheme.Hom.isSmoothPair_id {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsVariety f]
    [Smooth f] : Scheme.Hom.IsSmoothPair (𝟙 X) f ∧ Scheme.Hom.HasCodimension (𝟙 X) 0 :=
  ⟨⟨inferInstance, inferInstance, inferInstance, by rw [Category.id_comp]; infer_instance⟩,
    fun z ↦ by rw [Nat.cast_zero, add_zero]; rfl⟩

/-- Degenerate case: the empty subscheme of a smooth variety is a smooth pair of every
codimension. Catches a nonempty `Z`. Catalogue: nt-def-smooth-pair. -/
theorem Scheme.Hom.isSmoothPair_emptyTo {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsVariety f]
    [Smooth f] (c : ℕ) :
    Scheme.Hom.IsSmoothPair (Scheme.emptyTo X) f ∧
      Scheme.Hom.HasCodimension (Scheme.emptyTo X) c :=
  ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance⟩, fun z ↦ isEmptyElim z⟩

/-- The components of `Z` in a pair of codimension `c` have dimension at most that of the
corresponding components of `X`. Catches the codimension read from `Z` to `X`.
Catalogue: nt-def-smooth-pair. -/
theorem Scheme.Hom.HasCodimension.dim_le {X Z : Scheme.{u}} {i : Z ⟶ X} {c : ℕ}
    (h : Scheme.Hom.HasCodimension i c) (z : Z) :
    topologicalKrullDim (connectedComponent z) ≤
      topologicalKrullDim (connectedComponent (i z)) := by
  rw [h z]
  exact le_add_of_nonneg_right (Nat.cast_nonneg c)

/-- Non-instance: the identity pair of `Spec K` has no codimension `c ≠ 0`. Catches an upper
bound `dim C(i z) ≤ dim C(z) + c` for the equality. Catalogue: nt-def-smooth-pair. -/
theorem Scheme.Hom.not_hasCodimension_id_spec (K : Type u) [Field K] {c : ℕ} (hc : c ≠ 0) :
    ¬ Scheme.Hom.HasCodimension (𝟙 (Spec (.of K))) c := by
  intro h
  let x : Spec (.of K) := default
  have hC : Nonempty (IrreducibleCloseds (connectedComponent x)) :=
    ⟨⟨closure {⟨x, mem_connectedComponent⟩}, isIrreducible_singleton.closure,
      isClosed_closure⟩⟩
  have h0 : topologicalKrullDim (connectedComponent x) = 0 :=
    le_antisymm (topologicalKrullDim_zero_of_discreteTopology _) (haveI := hC; krullDim_nonneg)
  have h1 := h x
  rw [show (𝟙 (Spec (.of K))) x = x from Subsingleton.elim _ _, h0, zero_add] at h1
  exact hc (by exact_mod_cast h1.symm)

/-- The cycle of an empty closed subscheme is `0`. -/
theorem Scheme.Hom.fundamentalCycle_eq_zero_of_isEmpty {X Y : Scheme.{u}} (i : Y ⟶ X)
    [IsClosedImmersion i] [NoetherianSpace Y] [IsEmpty Y] : i.fundamentalCycle = 0 := by
  ext x
  simp only [Scheme.Hom.fundamentalCycle, Function.locallyFinsuppWithin.coe_mk,
    Set.eq_empty_of_isEmpty (i ⁻¹' {x} ∩ genericPoints Y), finsum_mem_empty,
    Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]

namespace IntersectionProduct

variable {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} [NoetherianSpace X]

/-- The fundamental class `[X]` is the unit of the intersection product: `[X] · a = a` in
`CH^•(X)`. Catches a product whose unit is not `[X]`. Catalogue: nt-def-chow-ring. -/
theorem of_fundamentalClass_mul (P : IntersectionProduct f)
    (h : Scheme.Hom.fundamentalCycle (𝟙 X) ∈ X.cycles 0) {r : ℕ} (a : X.ChowGroup r) :
    P.of 0 (QuotientAddGroup.mk ⟨_, h⟩) * P.of r a = P.of r a := by
  let _ := P.gcommRing
  rw [← P.one_eq h]
  exact one_mul (P.of r a)

/-- Disjoint smooth closed subvarieties have intersection product `0`. Catches a product not
computed by the intersection `Z ×_X W`. Catalogue: nt-def-chow-ring. -/
theorem mul_eq_zero_of_isEmpty (P : IntersectionProduct f) {Z W : Scheme.{u}} (ιZ : Z ⟶ X)
    (ιW : W ⟶ X) [IsClosedImmersion ιZ] [IsClosedImmersion ιW] [NoetherianSpace Z]
    [NoetherianSpace W] [NoetherianSpace (pullback ιZ ιW : Scheme.{u})]
    [IsEmpty (pullback ιZ ιW : Scheme.{u})] [Smooth (ιZ ≫ f)] [Smooth (ιW ≫ f)] {r s : ℕ}
    (hZ : ιZ.fundamentalCycle ∈ X.cycles r) (hW : ιW.fundamentalCycle ∈ X.cycles s) :
    P.mul (QuotientAddGroup.mk ⟨_, hZ⟩ : X.ChowGroup r)
      (QuotientAddGroup.mk ⟨_, hW⟩ : X.ChowGroup s) = 0 := by
  have h0 := Scheme.Hom.fundamentalCycle_eq_zero_of_isEmpty (pullback.fst ιZ ιW ≫ ιZ)
  have hZW : (pullback.fst ιZ ιW ≫ ιZ).fundamentalCycle ∈ X.cycles (r + s) := by
    rw [h0]; exact zero_mem _
  refine (P.mul_fundamentalCycle ιZ ιW hZ hW hZW).trans ((QuotientAddGroup.eq_zero_iff _).2 ?_)
  show (pullback.fst ιZ ιW ≫ ιZ).fundamentalCycle ∈ X.rationalEquivalence (r + s)
  rw [h0]
  exact zero_mem _

end IntersectionProduct

/-- The degree is Mathlib's proper push-forward `f_* c` to `Spec k`, read at its point. Catches a
degree without the residue degrees `[κ(x) : k]`.
Catalogue: nt-con-degree-map-and-intersection-pairing-on-the-chow-ring. -/
theorem Scheme.Hom.map_apply_eq_cycleDegree {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [QuasiCompact f] [CompactSpace X] (c : AlgebraicCycle X ℤ) (y : Spec (.of k)) :
    AlgebraicCycle.map f Order.height Order.height c y = f.cycleDegree c := by
  obtain rfl : y = default := Subsingleton.elim _ _
  rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply, ← Set.univ_unique,
    Set.preimage_univ, finsum_mem_univ]
  rfl

/-- Test, zero-dimensional case: on `Spec K` over `K` the degree of `n [pt]` is `n`.
Catalogue: nt-con-degree-map-and-intersection-pairing-on-the-chow-ring. -/
theorem Scheme.Hom.cycleDegree_id_spec (K : Type u) [Field K]
    (c : AlgebraicCycle (Spec (.of K)) ℤ) :
    Scheme.Hom.cycleDegree (𝟙 (Spec (.of K))) c = c default := by
  rw [← Scheme.Hom.map_apply_eq_cycleDegree (𝟙 _) c default, AlgebraicCycle.map_id]

/-- On `CH^0(Spec K)`: the degree of the class of `n [pt]` is `n`. Catches a sign or
normalisation change in the descent of the degree to Chow groups.
Catalogue: nt-con-degree-map-and-intersection-pairing-on-the-chow-ring. -/
theorem Scheme.Hom.chowDegree_id_spec (K : Type u) [Field K]
    (hdeg : ∀ n, ((Spec (.of K)).rationalEquivalence n).addSubgroupOf
      ((Spec (.of K)).cycles n) ≤
      ((Scheme.Hom.cycleDegree (𝟙 (Spec (.of K)))).comp ((Spec (.of K)).cycles n).subtype).ker)
    (c : (Spec (.of K)).cycles 0) :
    Scheme.Hom.chowDegree (𝟙 (Spec (.of K))) hdeg 0 (QuotientAddGroup.mk c) =
      (c : AlgebraicCycle (Spec (.of K)) ℤ) default :=
  Scheme.Hom.cycleDegree_id_spec K c

namespace IntersectionProduct

variable {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} [CompactSpace X] [NoetherianSpace X]
  (hdeg : ∀ n, (X.rationalEquivalence n).addSubgroupOf (X.cycles n) ≤
    (f.cycleDegree.comp (X.cycles n).subtype).ker)

omit [NoetherianSpace X] in
/-- The degree respects equality in the graded monoid `Σ n, CH^n(X)`. -/
theorem chowDegree_congr {p q : GradedMonoid fun n : ℕ ↦ X.ChowGroup n} (h : p = q) :
    f.chowDegree hdeg p.1 p.2 = f.chowDegree hdeg q.1 q.2 := by
  subst h; rfl

/-- Pairing with the fundamental class `[X] ∈ CH^0(X)` is the degree: `(Z · [X]) = deg Z`.
Catches a pairing by the product of degrees and a unit other than `[X]`.
Catalogue: nt-con-degree-map-and-intersection-pairing-on-the-chow-ring. -/
theorem intersectionPairing_fundamentalClass (P : IntersectionProduct f)
    (h : Scheme.Hom.fundamentalCycle (𝟙 X) ∈ X.cycles 0) {r : ℕ} (Z : X.ChowGroup r) :
    P.intersectionPairing hdeg r 0 Z (QuotientAddGroup.mk ⟨_, h⟩) = f.chowDegree hdeg r Z := by
  let _ := P.gcommRing
  rw [← P.one_eq h]
  have h1 := chowDegree_congr hdeg
    (GradedMonoid.GMonoid.mul_one (⟨r, Z⟩ : GradedMonoid fun n : ℕ ↦ X.ChowGroup n))
  exact h1

/-- Non-instance: a class of nonzero degree is not numerically trivial (pair it with `[X]`).
Catches numerical equivalence tested against codimension `r` only.
Catalogue: nt-def-numerical-equivalence-of-algebraic-cycles. -/
theorem not_mem_numericallyTrivial_of_chowDegree_ne_zero (P : IntersectionProduct f)
    (h : Scheme.Hom.fundamentalCycle (𝟙 X) ∈ X.cycles 0) {r : ℕ} (Z : X.ChowGroup r)
    (hZ : f.chowDegree hdeg r Z ≠ 0) : Z ∉ P.numericallyTrivial hdeg r := by
  intro hmem
  have h1 := DFunLike.congr_fun ((AddMonoidHom.mem_ker).1 (AddSubgroup.mem_iInf.1 hmem 0))
    (QuotientAddGroup.mk ⟨_, h⟩)
  rw [intersectionPairing_fundamentalClass hdeg P h] at h1
  exact hZ h1

/-- `N^r(X)` is torsion-free: if `n • Z` is numerically trivial for some `n ≠ 0`, so is `Z`.
Catches the quotient by rational equivalence only, `N^r = CH^r`.
Catalogue: nt-def-numerical-equivalence-of-algebraic-cycles. -/
theorem mem_numericallyTrivial_of_zsmul_mem (P : IntersectionProduct f) {r : ℕ} {n : ℤ}
    (hn : n ≠ 0) {Z : X.ChowGroup r} (h : n • Z ∈ P.numericallyTrivial hdeg r) :
    Z ∈ P.numericallyTrivial hdeg r := by
  refine AddSubgroup.mem_iInf.2 fun s ↦ (AddMonoidHom.mem_ker).2 (AddMonoidHom.ext fun Y ↦ ?_)
  have h1 := DFunLike.congr_fun ((AddMonoidHom.mem_ker).1 (AddSubgroup.mem_iInf.1 h s)) Y
  simp only [map_zsmul] at h1
  have h2 : n = 0 ∨ P.intersectionPairing hdeg r s Z Y = 0 := by
    simpa only [AddMonoidHom.smul_apply, AddMonoidHom.zero_apply, smul_eq_mul, mul_eq_zero]
      using h1
  exact h2.resolve_left hn

end IntersectionProduct

/-- Degenerate case: on the point `Spec K` no nonzero class of `CH^0` is numerically trivial,
whatever the intersection product, so `N^0(Spec K) = CH^0(Spec K) ≅ ℤ`. Catches
`numericallyTrivial = ⊤` (every class numerically trivial).
Catalogue: nt-def-numerical-equivalence-of-algebraic-cycles. -/
theorem IntersectionProduct.numericallyTrivial_id_spec_eq_bot (K : Type u) [Field K]
    (P : IntersectionProduct (𝟙 (Spec (.of K))))
    (hdeg : ∀ n, ((Spec (.of K)).rationalEquivalence n).addSubgroupOf
      ((Spec (.of K)).cycles n) ≤
      ((Scheme.Hom.cycleDegree (𝟙 (Spec (.of K)))).comp ((Spec (.of K)).cycles n).subtype).ker) :
    P.numericallyTrivial hdeg 0 = ⊥ := by
  have h : Scheme.Hom.fundamentalCycle (𝟙 (Spec (.of K))) ∈ (Spec (.of K)).cycles 0 :=
    fun x _ ↦ by
      rw [coheight_eq_zero.2 fun y _ ↦ (Subsingleton.elim x y ▸ le_rfl), Nat.cast_zero]
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun Z hZ ↦ ?_
  induction Z using QuotientAddGroup.induction_on with
  | H c =>
    by_contra hc
    refine IntersectionProduct.not_mem_numericallyTrivial_of_chowDegree_ne_zero hdeg P h _
      (fun h0 ↦ hc ?_) hZ
    rw [Scheme.Hom.chowDegree_id_spec] at h0
    have hc0 : c = 0 := Subtype.ext (Function.locallyFinsuppWithin.ext fun x ↦ by
      rw [Subsingleton.elim x default]
      exact h0)
    rw [hc0, QuotientAddGroup.mk_zero]

namespace NumericalPrep

open Polynomial

/-- The structure morphism `𝔸¹_ℚ = Spec ℚ[X] ⟶ Spec ℚ`. -/
def lineStructure : Spec (.of ℚ[X]) ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X]))

/-- The origin `Spec ℚ ⟶ 𝔸¹_ℚ`, the closed point `X = 0`. -/
def origin : Spec (.of ℚ) ⟶ Spec (.of ℚ[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))

instance : IsClosedImmersion origin :=
  IsClosedImmersion.spec_of_surjective _ fun a ↦ ⟨Polynomial.C a, by simp⟩

instance : Smooth lineStructure := by
  rw [lineStructure, HasRingHomProperty.Spec_iff (P := @Smooth)]
  simp only [CommRingCat.hom_ofHom]
  rw [RingHom.smooth_algebraMap]
  exact ⟨inferInstance, inferInstance⟩

instance : IsVariety lineStructure where
  toIsSeparated := inferInstance
  toLocallyOfFiniteType := by
    rw [lineStructure, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    simp only [CommRingCat.hom_ofHom]
    rw [RingHom.finiteType_algebraMap]
    infer_instance
  toQuasiCompact := inferInstance

/-- The origin is a section of the structure morphism of `𝔸¹_ℚ`. -/
theorem origin_comp_lineStructure : origin ≫ lineStructure = 𝟙 _ := by
  rw [origin, lineStructure, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  simp

section Concentrated
variable {A : ℕ → Type*} [∀ n, AddCommGroup (A n)] (φ : ∀ n, A n →+ ℤ) (ψ : ∀ n, ℤ →+ A n)
  (hψφ : ∀ n a, ψ n (φ n a) = a) (hφψ : ∀ m, φ 0 (ψ 0 m) = m)
  (hsub : ∀ n, n ≠ 0 → Subsingleton (A n))

/-- Transport of `ψ n z` along `n = m` in the graded monoid. -/
theorem sigma_mk_ψ {n m : ℕ} (h : n = m) (z : ℤ) :
    (⟨n, ψ n z⟩ : GradedMonoid A) = ⟨m, ψ m z⟩ := by subst h; rfl

omit [∀ n, AddCommGroup (A n)] in
include hsub in
/-- Any two elements of the same nonzero degree agree in the graded monoid. -/
theorem sigma_eq_of_ne_zero {n m : ℕ} (h : n = m) (hn : n ≠ 0) (x : A n) (y : A m) :
    (⟨n, x⟩ : GradedMonoid A) = ⟨m, y⟩ := by
  subst h; have := hsub n hn; rw [Subsingleton.elim x y]

/-- The graded commutative ring `ℤ` concentrated in degree `0`. -/
@[instance_reducible]
def concentratedGCommRing : DirectSum.GCommRing A :=
  have hφψ' : ∀ n, n = 0 → ∀ m, φ n (ψ n m) = m := by rintro n rfl; exact hφψ
  { one := ψ 0 1
    mul := fun {i j} a b ↦ ψ (i + j) (φ i a * φ j b)
    one_mul := by
      rintro ⟨i, a⟩
      show (⟨0 + i, ψ (0 + i) (φ 0 (ψ 0 1) * φ i a)⟩ : GradedMonoid A) = ⟨i, a⟩
      rw [hφψ, one_mul, sigma_mk_ψ ψ (zero_add i), hψφ]
    mul_one := by
      rintro ⟨i, a⟩
      show (⟨i + 0, ψ (i + 0) (φ i a * φ 0 (ψ 0 1))⟩ : GradedMonoid A) = ⟨i, a⟩
      rw [hφψ, mul_one, sigma_mk_ψ ψ (add_zero i), hψφ]
    mul_assoc := by
      rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, c⟩
      show (⟨i + j + k, ψ (i + j + k) (φ (i + j) (ψ (i + j) (φ i a * φ j b)) * φ k c)⟩ :
        GradedMonoid A) = ⟨i + (j + k), ψ _ (φ i a * φ (j + k) (ψ (j + k) (φ j b * φ k c)))⟩
      by_cases h : i + j + k = 0
      · obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 0 ∧ k = 0 := by omega
        rw [hφψ' (0 + 0) rfl, hφψ' (0 + 0) rfl, mul_assoc]
      · exact sigma_eq_of_ne_zero hsub (add_assoc i j k) h _ _
    gnpow := fun n {i} a ↦ ψ (n • i) (φ i a ^ n)
    gnpow_zero' := by
      rintro ⟨i, a⟩
      show (⟨0 • i, ψ (0 • i) (φ i a ^ 0)⟩ : GradedMonoid A) = ⟨0, ψ 0 1⟩
      rw [pow_zero, sigma_mk_ψ ψ (zero_smul ℕ i)]
    gnpow_succ' := by
      rintro n ⟨i, a⟩
      show (⟨(n + 1) • i, ψ _ (φ i a ^ (n + 1))⟩ : GradedMonoid A) =
        ⟨n • i + i, ψ _ (φ (n • i) (ψ (n • i) (φ i a ^ n)) * φ i a)⟩
      by_cases h : i = 0
      · subst h
        rw [hφψ' (n • 0) (smul_zero n), pow_succ, sigma_mk_ψ ψ (succ_nsmul 0 n)]
      · exact sigma_eq_of_ne_zero hsub (succ_nsmul i n) (by simp [h]) _ _
    mul_comm := by
      rintro ⟨i, a⟩ ⟨j, b⟩
      show (⟨i + j, ψ (i + j) (φ i a * φ j b)⟩ : GradedMonoid A) = ⟨j + i, ψ _ (φ j b * φ i a)⟩
      rw [mul_comm, sigma_mk_ψ ψ (add_comm i j)]
    mul_zero := fun a ↦ by simp
    zero_mul := fun b ↦ by simp
    mul_add := fun a b c ↦ by simp [mul_add]
    add_mul := fun a b c ↦ by simp [add_mul]
    natCast := fun n ↦ ψ 0 n
    natCast_zero := by simp
    natCast_succ := fun n ↦ by simp
    intCast := fun n ↦ ψ 0 n
    intCast_ofNat := fun n ↦ rfl
    intCast_negSucc_ofNat := fun n ↦ by rw [Int.negSucc_eq, ← map_neg]; push_cast; rfl }

end Concentrated

/-- There are no nonzero cycles rationally equivalent to zero in codimension `0`. -/
theorem rationalEquivalence_zero_eq_bot (X : Scheme.{u}) : X.rationalEquivalence 0 = ⊥ := by
  refine AddSubgroup.closure_eq_bot_iff.2 fun c hc ↦ ?_
  obtain ⟨W, ι, _, _, _, g, _, h, _⟩ := hc
  simp at h

section Line
variable (K : Type u) [Field K]
local notation "L" => Spec (CommRingCat.of K[X])

/-- `dim K[X] = 1`. -/
theorem ringKrullDim_polynomial_field : ringKrullDim K[X] = 1 := by
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]; rfl

/-- On `𝔸¹` coheight is the height of the prime. -/
theorem line_coheight_eq_height (x : L) : coheight x = x.asIdeal.height :=
  (idealHeight_eq_coheight _ x).symm

/-- The closed points of `𝔸¹` have coheight one. -/
theorem line_coheight_of_ne_bot {x : L} (hx : x.asIdeal ≠ ⊥) : coheight x = 1 := by
  rw [line_coheight_eq_height]
  have h1 : (x.asIdeal.height : WithBot ℕ∞) ≤ 1 := by
    have := x.isPrime
    rw [← ringKrullDim_polynomial_field K]; exact Ideal.height_le_ringKrullDim_of_isPrime
  have h0 : x.asIdeal.height ≠ 0 := fun h ↦ hx (Ideal.height_eq_zero_iff_eq_bot.1 h)
  have h1' : x.asIdeal.height ≤ 1 := by exact_mod_cast h1
  exact le_antisymm h1' (Order.one_le_iff_ne_zero.2 h0)

/-- The generic point of `𝔸¹` has coheight zero. -/
theorem line_coheight_of_eq_bot {x : L} (hx : x.asIdeal = ⊥) : coheight x = 0 := by
  rw [line_coheight_eq_height, hx, Ideal.height_bot]

/-- Every point of `𝔸¹` has coheight at most one. -/
theorem line_coheight_le_one (x : L) : coheight x ≤ 1 := by
  by_cases hx : x.asIdeal = ⊥
  · rw [line_coheight_of_eq_bot K hx]; exact zero_le_one
  · rw [line_coheight_of_ne_bot K hx]

/-- The generic point of `𝔸¹` is the zero ideal. -/
theorem line_genericPoint_asIdeal : (genericPoint L).asIdeal = ⊥ := by
  rw [genericPoint_eq_bot_of_affine]; rfl

/-- The zero ideal is the generic point of `𝔸¹`. -/
theorem line_eq_genericPoint {x : L} (hx : x.asIdeal = ⊥) : x = genericPoint L :=
  PrimeSpectrum.ext (hx.trans (line_genericPoint_asIdeal K).symm)

/-- `Z^n(𝔸¹) = 0` for `n ≥ 2`. -/
theorem line_cycles_eq_bot {n : ℕ} (hn : 2 ≤ n) : (L).cycles n = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun c hc ↦
    Function.locallyFinsuppWithin.ext fun x ↦ by_contra fun hx ↦ ?_
  have h := (show ∀ x, c x ≠ 0 → coheight x = n from hc) x hx
  have := h ▸ line_coheight_le_one K x
  have : n ≤ 1 := by exact_mod_cast this
  omega

instance nonempty_top_opens (X : Scheme.{u}) [Nonempty X] : Nonempty (⊤ : X.Opens) :=
  ⟨⟨Classical.arbitrary X, trivial⟩⟩

/-- The polynomial generating the prime of a point of `𝔸¹`. -/
def linePoly (x : L) : K[X] := Submodule.IsPrincipal.generator x.asIdeal

/-- The prime of a point of `𝔸¹` is generated by `linePoly`. -/
theorem line_asIdeal_eq (x : L) : x.asIdeal = Ideal.span {linePoly K x} :=
  (Ideal.span_singleton_generator x.asIdeal).symm

/-- The function `p_x` on `𝔸¹` as a global section. -/
def lineSection (x : L) : Γ(L, ⊤) := (Scheme.ΓSpecIso (.of K[X])).inv (linePoly K x)

/-- The non-vanishing locus of `p_x`. -/
theorem line_mem_basicOpen_iff (x w : L) :
    w ∈ (L).basicOpen (lineSection K x) ↔ linePoly K x ∉ w.asIdeal := by
  rw [lineSection, basicOpen_eq_of_affine]; rfl

/-- The germ of `p_x` at `w`. -/
theorem line_germ_eq (x w : L) :
    (L).presheaf.germ ⊤ w trivial (lineSection K x) =
      @algebraMap (CommRingCat.of K[X]) _ _ _ (StructureSheaf.stalkAlgebra _ w) (linePoly K x) :=
  rfl

/-- `p_x ≠ 0` at a closed point. -/
theorem linePoly_ne_zero {x : L} (hx : x.asIdeal ≠ ⊥) : linePoly K x ≠ 0 := fun h ↦
  hx (by rw [line_asIdeal_eq, h, Ideal.span_singleton_eq_bot])

/-- `p_x` is a nonzero rational function. -/
theorem lineFun_ne_zero {x : L} (hx : x.asIdeal ≠ ⊥) :
    (L).germToFunctionField ⊤ (lineSection K x) ≠ 0 := by
  rw [Ne, ← map_zero ((L).germToFunctionField ⊤).hom,
    (Scheme.germToFunctionField_injective (L) ⊤).eq_iff, lineSection, ← map_zero
    (Scheme.ΓSpecIso (CommRingCat.of K[X])).inv.hom,
    ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).1).eq_iff]
  exact linePoly_ne_zero K hx

/-- `p_x` vanishes to order one at `x`. -/
theorem line_ord_self {x : L} (hx : x.asIdeal ≠ ⊥) :
    Scheme.ord ((L).germToFunctionField ⊤ (lineSection K x)) x = 1 := by
  have hc := line_coheight_of_ne_bot K hx
  have hf := lineFun_ne_zero K hx
  rw [Scheme.ord_eq_iff hc hf, Scheme.ordHom, ← Scheme.algebraMap_germ_eq_germToFunctionField _
    (show x ∈ (⊤ : (L).Opens) from trivial)]
  have := x.isPrime
  let _ : Algebra (CommRingCat.of K[X]) ((L).presheaf.stalk x) := StructureSheaf.stalkAlgebra _ x
  have : IsLocalization.AtPrime ((L).presheaf.stalk x) x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk _ x
  have : IsDiscreteValuationRing ((L).presheaf.stalk x) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain K[X] hx _
  have hirr : Irreducible ((L).presheaf.germ ⊤ x trivial (lineSection K x)) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal x.asIdeal, line_asIdeal_eq, Ideal.map_span,
      Set.image_singleton, line_germ_eq]
    rfl
  rw [Ring.ordFrac_irreducible hirr]
  rfl

/-- `p_x` has order zero away from `x`. -/
theorem line_ord_of_ne {x w : L} (hx : x.asIdeal ≠ ⊥) (hw : w ≠ x) :
    Scheme.ord ((L).germToFunctionField ⊤ (lineSection K x)) w = 0 := by
  by_cases hw1 : w.asIdeal = ⊥
  · exact Scheme.ord_eq_zero_of_coheight_neq_one (by rw [line_coheight_of_eq_bot K hw1]; simp) _
  have hmem : w ∈ (L).basicOpen (lineSection K x) := by
    rw [line_mem_basicOpen_iff]
    intro h
    have := x.isPrime
    have hmax : x.asIdeal.IsMaximal := this.isMaximal hx
    have hle : x.asIdeal ≤ w.asIdeal := by
      rw [line_asIdeal_eq, Ideal.span_singleton_le_iff_mem]; exact h
    exact hw (PrimeSpectrum.ext (hmax.eq_of_le w.isPrime.ne_top hle).symm)
  have : Nonempty ((L).basicOpen (lineSection K x)) := ⟨⟨w, hmem⟩⟩
  have hu : IsUnit ((L).presheaf.map (homOfLE le_top).op (lineSection K x) :
      Γ(L, (L).basicOpen (lineSection K x))) :=
    (L).toRingedSpace.isUnit_res_basicOpen (lineSection K x)
  have := Scheme.ord_of_isUnit hu hmem
  convert this using 2
  exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

open scoped Classical in
/-- A closed point of `𝔸¹` is rationally equivalent to zero: it is `div p_x`. -/
theorem line_single_mem_rationalEquivalence {x : L} (hx : x.asIdeal ≠ ⊥) :
    Function.locallyFinsuppWithin.single x (1 : ℤ) ∈ (L).rationalEquivalence 1 := by
  refine AddSubgroup.subset_closure ⟨L, 𝟙 L, inferInstance, inferInstance, inferInstance,
    (L).germToFunctionField ⊤ (lineSection K x), lineFun_ne_zero K hx, ?_, fun w ↦ ?_,
    fun y h ↦ (h y rfl).elim⟩
  · show coheight (genericPoint L) + 1 = ((1 : ℕ) : ℕ∞)
    rw [line_coheight_of_eq_bot K (line_genericPoint_asIdeal K)]
    simp
  · show Function.locallyFinsuppWithin.single x (1 : ℤ) w = _
    rw [Function.locallyFinsuppWithin.single_apply]
    split_ifs with h
    · subst h; exact (line_ord_self K hx).symm
    · exact (line_ord_of_ne K hx h).symm

/-- Evaluation of a cycle at a point. -/
def evalAt {Y : Scheme.{u}} (y : Y) : AlgebraicCycle Y ℤ →+ ℤ :=
  AddMonoidHom.mk' (fun c ↦ c y) fun _ _ ↦ rfl

/-- Evaluation at a point is evaluation. -/
@[simp] theorem evalAt_apply {Y : Scheme.{u}} (y : Y) (c : AlgebraicCycle Y ℤ) :
    evalAt y c = c y := rfl

/-- A point of coheight one of `𝔸¹` is closed. -/
theorem line_asIdeal_ne_bot_of_coheight {x : L} (h : coheight x = 1) : x.asIdeal ≠ ⊥ := by
  intro hx; rw [line_coheight_of_eq_bot K hx] at h; simp at h

open scoped Classical in
/-- Every codimension-one cycle on `𝔸¹` is rationally equivalent to zero. -/
theorem line_cycles_one_le : (L).cycles 1 ≤ (L).rationalEquivalence 1 := by
  intro c hc
  have hfin := (c.locallyFiniteSupport.finite_inter_support_of_isCompact isCompact_univ)
  have hsum : c = ∑ x ∈ hfin.toFinset, c x • Function.locallyFinsuppWithin.single x (1 : ℤ) := by
    refine Function.locallyFinsuppWithin.ext fun y ↦ ?_
    have := map_sum (evalAt y) (fun x ↦ c x • Function.locallyFinsuppWithin.single x (1 : ℤ))
      hfin.toFinset
    simp only [evalAt_apply, map_zsmul, Function.locallyFinsuppWithin.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    rw [this, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · by_contra hy
      exact h (hfin.mem_toFinset.2 ⟨trivial, hy⟩)
  rw [hsum]
  refine AddSubgroup.sum_mem _ fun x hx ↦ AddSubgroup.zsmul_mem _ ?_ _
  simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_univ, true_and,
    Function.mem_support] at hx
  exact line_single_mem_rationalEquivalence K
    (line_asIdeal_ne_bot_of_coheight K ((show ∀ x, c x ≠ 0 → coheight x = 1 from hc) x hx))

/-- Every cycle of positive codimension on `𝔸¹` is rationally trivial. -/
theorem line_cycles_le {n : ℕ} (hn : n ≠ 0) : (L).cycles n ≤ (L).rationalEquivalence n := by
  rcases eq_or_ne n 1 with rfl | h1
  · exact line_cycles_one_le K
  · rw [line_cycles_eq_bot K (by omega)]; exact bot_le

/-- `CH^n(𝔸¹) = 0` for `n ≠ 0`. -/
theorem line_subsingleton_chowGroup {n : ℕ} (hn : n ≠ 0) : Subsingleton ((L).ChowGroup n) := by
  refine ⟨fun a b ↦ ?_⟩
  have h0 (a : (L).ChowGroup n) : a = 0 := by
    induction a using QuotientAddGroup.induction_on with | H c => ?_
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact line_cycles_le K hn c.2
  rw [h0 a, h0 b]

open scoped Classical in
/-- A codimension-zero cycle on `𝔸¹` is a multiple of `[𝔸¹]`. -/
theorem line_cycles_zero_eq (c : AlgebraicCycle L ℤ) (hc : c ∈ (L).cycles 0) :
    c = c (genericPoint L) • Function.locallyFinsuppWithin.single (genericPoint L) (1 : ℤ) := by
  refine Function.locallyFinsuppWithin.ext fun y ↦ ?_
  have := (evalAt y).map_zsmul (c (genericPoint L))
    (Function.locallyFinsuppWithin.single (genericPoint L) (1 : ℤ))
  simp only [evalAt_apply, Function.locallyFinsuppWithin.single_apply, smul_eq_mul] at this
  rw [this]
  split_ifs with h
  · rw [h, mul_one]
  · rw [mul_zero]
    by_contra hy
    have h0 := (show ∀ x, c x ≠ 0 → coheight x = 0 from hc) y hy
    rw [line_coheight_eq_height, Ideal.height_eq_zero_iff_eq_bot] at h0
    exact h (line_eq_genericPoint K h0)

/-- The coefficient at the generic point kills rational equivalence. -/
theorem line_chowCoeff_ker (n : ℕ) :
    ((L).rationalEquivalence n).addSubgroupOf ((L).cycles n) ≤
      ((evalAt (genericPoint L)).comp ((L).cycles n).subtype).ker := by
  rintro ⟨c, hc⟩ h
  rcases eq_or_ne n 0 with rfl | hn
  · rw [AddSubgroup.mem_addSubgroupOf, rationalEquivalence_zero_eq_bot] at h
    simp only [AddSubgroup.mem_bot] at h
    subst h; simp
  · simp only [AddMonoidHom.mem_ker, AddMonoidHom.coe_comp, Function.comp_apply,
      AddSubgroup.coe_subtype, evalAt_apply]
    by_contra hne
    have h0 := (show ∀ x, c x ≠ 0 → coheight x = n from hc) _ hne
    rw [line_coheight_of_eq_bot K (line_genericPoint_asIdeal K)] at h0
    exact hn (by exact_mod_cast h0.symm)

/-- `CH^n(𝔸¹) → ℤ`, the coefficient at the generic point. -/
def lineChowCoeff (n : ℕ) : (L).ChowGroup n →+ ℤ :=
  QuotientAddGroup.lift _ ((evalAt (genericPoint L)).comp ((L).cycles n).subtype)
    (line_chowCoeff_ker K n)

open scoped Classical in
/-- The fundamental cycle `[𝔸¹] ∈ Z^0(𝔸¹)`. -/
def lineCycle : (L).cycles 0 :=
  ⟨Function.locallyFinsuppWithin.single (genericPoint L) 1, fun x hx ↦ by
    rw [Function.locallyFinsuppWithin.single_apply] at hx
    split_ifs at hx with h
    · rw [h, line_coheight_of_eq_bot K (line_genericPoint_asIdeal K)]; rfl
    · exact (hx rfl).elim⟩

/-- `ℤ → CH^n(𝔸¹)`, `m ↦ m [𝔸¹]` in codimension `0`. -/
def lineChowOf : (n : ℕ) → ℤ →+ (L).ChowGroup n
  | 0 => (QuotientAddGroup.mk' _).comp (zmultiplesHom _ (lineCycle K))
  | _ + 1 => 0

/-- `lineChowCoeff` on a class. -/
@[simp] theorem lineChowCoeff_mk (n : ℕ) (c : (L).cycles n) :
    lineChowCoeff K n (QuotientAddGroup.mk c) = (c : AlgebraicCycle L ℤ) (genericPoint L) := rfl

/-- `lineChowOf` inverts `lineChowCoeff`. -/
theorem lineChowOf_chowCoeff (n : ℕ) (a : (L).ChowGroup n) :
    lineChowOf K n (lineChowCoeff K n a) = a := by
  rcases n with _ | n
  · induction a using QuotientAddGroup.induction_on with | H c => ?_
    refine congrArg _ (Subtype.ext ?_)
    exact (line_cycles_zero_eq K c c.2).symm
  · exact (line_subsingleton_chowGroup K n.succ_ne_zero).elim _ _

open scoped Classical in
/-- `lineChowCoeff` inverts `lineChowOf` in codimension `0`. -/
theorem lineChowCoeff_chowOf (m : ℤ) : lineChowCoeff K 0 (lineChowOf K 0 m) = m := by
  show (m • Function.locallyFinsuppWithin.single (genericPoint L) (1 : ℤ)) (genericPoint L) = m
  rw [← evalAt_apply, map_zsmul, evalAt_apply, Function.locallyFinsuppWithin.single_apply,
    if_pos rfl, smul_eq_mul, mul_one]

/-- A closed subscheme of `𝔸¹` meeting the generic point is all of `𝔸¹`: its cycle has
coefficient `1` there. -/
theorem line_fundamentalCycle_eq_one {Y : Scheme.{u}} (i : Y ⟶ L) [IsClosedImmersion i]
    [NoetherianSpace Y] (y : Y) (hy : i y = genericPoint L) :
    i.fundamentalCycle (genericPoint L) = 1 := by
  have hsurj : Function.Surjective i := by
    have hcl : IsClosed (Set.range i) := i.isClosedEmbedding.isClosed_range
    have h := hcl.closure_subset_iff.2 (Set.singleton_subset_iff.2 ⟨y, hy⟩)
    rw [genericPoint_closure] at h
    exact fun z ↦ h (Set.mem_univ z)
  have : Surjective i := ⟨hsurj⟩
  have := isIso_of_isClosedImmersion_of_surjective i
  have : Nonempty Y := ⟨y⟩
  have : IsIntegral Y := isIntegral_of_isOpenImmersion i
  have hg := genericPoint_eq_of_isOpenImmersion i
  have hS : i ⁻¹' {genericPoint L} ∩ genericPoints Y = {genericPoint Y} := by
    rw [genericPoints_eq_singleton]
    exact Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hg)
  simp only [Scheme.Hom.fundamentalCycle, Function.locallyFinsuppWithin.coe_mk, hS,
    finsum_mem_singleton]
  rw [show Module.length (Y.presheaf.stalk (genericPoint Y)) (Y.presheaf.stalk (genericPoint Y))
    = 1 from Module.length_eq_one (R := Y.functionField) (M := Y.functionField)]
  rfl

/-- A closed subscheme of `𝔸¹` missing the generic point has coefficient `0` there. -/
theorem line_fundamentalCycle_eq_zero {Y : Scheme.{u}} (i : Y ⟶ L) [IsClosedImmersion i]
    [NoetherianSpace Y] (h : ∀ y, i y ≠ genericPoint L) :
    i.fundamentalCycle (genericPoint L) = 0 := by
  have hS : i ⁻¹' {genericPoint L} ∩ genericPoints Y = ∅ :=
    Set.eq_empty_of_forall_notMem fun y hy ↦ h y hy.1
  simp only [Scheme.Hom.fundamentalCycle, Function.locallyFinsuppWithin.coe_mk, hS,
    finsum_mem_empty]

/-- The structure morphism `𝔸¹_K ⟶ Spec K`. -/
def lineStr : L ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K K[X]))

end Line

/-- The origin of the affine line over `ℚ` is a smooth pair `(Spec ℚ, 𝔸¹_ℚ)`. The point
`0 ∈ 𝔸¹_ℚ` is a nonsingular closed subvariety of codimension one of the nonsingular variety
`𝔸¹_ℚ` (Milne, Lectures on étale cohomology, §16, p. 108). This pair is neither the identity
pair nor the empty pair.
Catalogue: nt-def-smooth-pair. -/
theorem isSmoothPair_origin_prepWitness : Scheme.Hom.IsSmoothPair origin lineStructure :=
  ⟨inferInstance, inferInstance, inferInstance, by
    rw [origin_comp_lineStructure]; infer_instance⟩

/-- The Chow ring of the affine line over a field `K`: `CH^•(𝔸¹_K) = ℤ [𝔸¹]`, concentrated in
codimension `0` (`CH^1(𝔸¹) = 0`: the point `x = V(p)` is `div p`), with unit `[𝔸¹]` and
`[Z] · [W] = [Z ×_{𝔸¹} W]` for smooth closed subschemes meeting properly.
Catalogue: nt-def-chow-ring. -/
def intersectionProductLine (K : Type u) [Field K] : IntersectionProduct (lineStr K) where
  gcommRing := concentratedGCommRing (lineChowCoeff K) (lineChowOf K) (lineChowOf_chowCoeff K)
    (lineChowCoeff_chowOf K) fun _ hn ↦ line_subsingleton_chowGroup K hn
  one_eq h := by
    show lineChowOf K 0 1 = _
    rw [← lineChowOf_chowCoeff K 0 (QuotientAddGroup.mk _), lineChowCoeff_mk,
      line_fundamentalCycle_eq_one K (𝟙 (Spec (CommRingCat.of K[X])))
        (genericPoint (Spec (CommRingCat.of K[X]))) rfl]
  mul_fundamentalCycle := by
    intro Z W ιZ ιW _ _ _ _ _ _ _ r s hZ hW hZW
    show lineChowOf K (r + s) (lineChowCoeff K r _ * lineChowCoeff K s _) = _
    rcases eq_or_ne (r + s) 0 with h | h
    · obtain ⟨rfl, rfl⟩ : r = 0 ∧ s = 0 := by omega
      rw [← lineChowOf_chowCoeff K _ (QuotientAddGroup.mk ⟨_, hZW⟩)]
      congr 1
      simp only [lineChowCoeff_mk]
      have hcond (p : (pullback ιZ ιW : Scheme.{u})) :
          ιZ (pullback.fst ιZ ιW p) = ιW (pullback.snd ιZ ιW p) := by
        rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      by_cases hz : ∃ z, ιZ z = genericPoint (Spec (CommRingCat.of K[X]))
      · by_cases hw : ∃ w, ιW w = genericPoint (Spec (CommRingCat.of K[X]))
        · obtain ⟨z, hz⟩ := hz
          obtain ⟨w, hw⟩ := hw
          obtain ⟨p, hp, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := ιZ) (g := ιW)
            z w (hz.trans hw.symm)
          rw [line_fundamentalCycle_eq_one K ιZ z hz, line_fundamentalCycle_eq_one K ιW w hw,
            line_fundamentalCycle_eq_one K (pullback.fst ιZ ιW ≫ ιZ) p
              (by rw [Scheme.Hom.comp_apply, hp, hz]), mul_one]
        · have hw' : ∀ w, ιW w ≠ genericPoint (Spec (CommRingCat.of K[X])) :=
            fun w h ↦ hw ⟨w, h⟩
          rw [line_fundamentalCycle_eq_zero K ιW hw', line_fundamentalCycle_eq_zero K
            (pullback.fst ιZ ιW ≫ ιZ) fun p ↦ by rw [Scheme.Hom.comp_apply, hcond]; exact hw' _,
            mul_zero]
      · have hz' : ∀ z, ιZ z ≠ genericPoint (Spec (CommRingCat.of K[X])) :=
          fun z h ↦ hz ⟨z, h⟩
        rw [line_fundamentalCycle_eq_zero K ιZ hz', line_fundamentalCycle_eq_zero K
          (pullback.fst ιZ ιW ≫ ιZ) fun p ↦ by rw [Scheme.Hom.comp_apply]; exact hz' _, zero_mul]
    · exact (line_subsingleton_chowGroup K h).elim _ _

/-- The Chow ring of the affine line over `ℚ`: `CH^•(𝔸¹_ℚ) = ℤ [𝔸¹]` in codimension `0`, with
unit `[𝔸¹]` and `[Z] · [W] = [Z ×_{𝔸¹} W]` for smooth closed subschemes meeting properly
(Milne, Lectures on étale cohomology, p. 141). A positive-dimensional variety with a nonzero
unit; the class of a closed point is proved zero, not assumed.
Catalogue: nt-def-chow-ring. -/
def intersectionProductAffineLine_prepWitness : IntersectionProduct lineStructure :=
  intersectionProductLine ℚ

end NumericalPrep

end AlgebraicGeometry
