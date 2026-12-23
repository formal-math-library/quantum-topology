import Canon.AlgebraicGeometry.Variety.WeilRestriction
import Canon.AlgebraicGeometry.Perfect.Greenberg.Sanity
import Canon.AlgebraicGeometry.FunctorOfPoints.AffineRing
import Canon.Lemmas.ComplementaryLemmas.Greenberg.Equichar
import Canon.Lemmas.ComplementaryLemmas.Greenberg.Truncated
import Mathlib.RingTheory.WittVector.Complete

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

/-- Degenerate case: the Weil restriction along `∅ → S` (from the zero algebra) is a point: every
`S`-scheme `T` has exactly one `T`-point. Catches `Res` without base change,
`T ↦ Hom_S(T, Y)`, which is empty on non-empty `T`.
Catalogue: nt-def-weil-restriction-along-a-finite-locally-free-morphism. -/
theorem weilRestriction_empty_unique {S : Scheme.{u}} (Y : Over (∅ : Scheme.{u})) (T : Over S) :
    Nonempty (Unique ((weilRestriction (Scheme.emptyTo S) Y).obj (op T))) := by
  change Nonempty (Unique ((Over.pullback (Scheme.emptyTo S)).obj T ⟶ Y))
  have : IsEmpty ((Over.pullback (Scheme.emptyTo S)).obj T).left :=
    ⟨fun x => isEmptyElim (show (∅ : Scheme.{u}) from pullback.snd T.hom (Scheme.emptyTo S) x)⟩
  exact ⟨{ default := Over.homMk (isInitialOfIsEmpty.to _) (isInitialOfIsEmpty.hom_ext _ _)
           uniq := fun g => Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _) }⟩

/-- Test (Poonen, Definition 4.6.1 at `S = Spec k`): `Res_{S'/S}(Y)(S) = Y(S')`, e.g. the
`k`-points of `Res_{L/k} Y` are the `L`-points of `Y`. Catches `Res` without base change and `Res`
pulled back along the wrong map. Catalogue: nt-con-weil-restriction-of-scalars-2. -/
theorem weilRestriction_obj_base {S S' : Scheme.{u}} (f : S' ⟶ S) (Y : Over S') :
    Nonempty ((weilRestriction f Y).obj (op (Over.mk (𝟙 S))) ≃ (Over.mk (𝟙 S') ⟶ Y)) :=
  ⟨(Over.isoMk (f := (Over.pullback f).obj (Over.mk (𝟙 S))) (g := Over.mk (𝟙 S'))
    (asIso (pullback.snd (𝟙 S) f)) (Category.comp_id _)).homCongr (Iso.refl Y)⟩

/-- Positive instance: `S` itself is the Weil restriction along `∅ → S`. Catches
`IsWeilRestriction` made unsatisfiable. Catalogue:
nt-def-weil-restriction-along-a-finite-locally-free-morphism. -/
theorem isWeilRestriction_empty {S : Scheme.{u}} (Y : Over (∅ : Scheme.{u})) :
    IsWeilRestriction (Scheme.emptyTo S) Y (Over.mk (𝟙 S)) :=
  ⟨{ homEquiv := fun {T} => @Equiv.ofUnique _ _
        ⟨⟨Over.mkIdTerminal.from T⟩, fun _ => Over.mkIdTerminal.hom_ext _ _⟩
        (weilRestriction_empty_unique Y T).some
     homEquiv_comp := fun {T _} _ _ => @Subsingleton.elim _
        (@Unique.instSubsingleton _ (weilRestriction_empty_unique Y T).some) _ _ }⟩

/-- Non-instance: along `∅ → S` with `S` non-empty, the empty `S`-scheme is not the Weil
restriction (which has an `S`-point). Catches `IsWeilRestriction` asking only for a morphism of
functors, and `Res` without base change. Catalogue:
nt-def-weil-restriction-along-a-finite-locally-free-morphism. -/
theorem not_isWeilRestriction_empty {S : Scheme.{u}} (s : S) (Y : Over (∅ : Scheme.{u})) :
    ¬ IsWeilRestriction (Scheme.emptyTo S) Y (Over.mk (Scheme.emptyTo S)) := by
  rintro ⟨r⟩
  exact isEmptyElim (show (∅ : Scheme.{u}) from (r.homEquiv.symm
    (@default _ (weilRestriction_empty_unique Y (Over.mk (𝟙 S))).some.toInhabited)).left s)

/-- `Spec Γ ×_{Spec k} Spec k' ≅ Spec (k' ⊗_k Γ)` as `k'`-schemes. -/
noncomputable def pullbackAlgSpecIso (k k' : Type u) [CommRing k] [CommRing k'] [Algebra k k']
    (Γ : CommAlgCat.{u} k) :
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k k')))).obj
        ((algSpec (.of k)).obj (op Γ)) ≅
      (algSpec (.of k')).obj (op ((commAlgCatEquivUnder (.of k')).inverse.obj
        ((CommRingCat.tensorProd (.of k) (.of k')).obj
          ((commAlgCatEquivUnder (.of k)).functor.obj Γ)))) := by
  let A := (commAlgCatEquivUnder (.of k)).functor.obj Γ
  letI : Algebra k A.right := A.hom.hom.toAlgebra
  exact Over.isoMk (pullbackSymmetry _ _ ≪≫ pullbackSpecIso k k' A.right)
    ((Category.assoc _ _ _).trans (((pullbackSymmetry _ _).hom ≫=
      pullbackSpecIso_hom_fst' k k' A.right).trans (pullbackSymmetry_hom_comp_fst _ _)))

/-- Agreement with Canon's `FunctorOfPoints.weilRestriction` (`X'(R) = X'(k' ⊗_k R)` on
`k'`-algebras): on an affine test scheme `Spec Γ`, `Res_{k'/k}(Y)(Spec Γ) = Y(k' ⊗_k Γ)`, the
value of `FunctorOfPoints.weilRestriction k k'` on the points functor of `Y` at `Γ`. Catches `Res`
without base change. Catalogue: nt-con-weil-restriction-of-scalars-2. -/
theorem nonempty_weilRestriction_algSpec_equiv (k k' : Type u) [CommRing k] [CommRing k']
    [Algebra k k'] (Y : Over (Spec (.of k'))) (Γ : CommAlgCat.{u} k) :
    Nonempty ((weilRestriction (Spec.map (CommRingCat.ofHom (algebraMap k k'))) Y).obj
        (op ((algSpec (.of k)).obj (op Γ))) ≃
      ((FunctorOfPoints.weilRestriction k k').obj (pointsFunctor Y)).obj
        ((commAlgCatEquivUnder (.of k)).functor.obj Γ)) :=
  ⟨(pullbackAlgSpecIso k k' Γ).homCongr (Iso.refl Y)⟩

/-- Along an isomorphism `f`, `Res_{S'/S}(X_{S'})(T) = X(T)`. -/
noncomputable def weilRestrictionBaseChangeEquivOfIsIso {S S' : Scheme.{u}} (f : S' ⟶ S) [IsIso f]
    (X T : Over S) : (weilRestriction f ((Over.pullback f).obj X)).obj (op T) ≃ (T ⟶ X) :=
  ((Over.mapPullbackAdj f).homEquiv ((Over.pullback f).obj T) X).symm.trans
    ((Over.isoMk (g := T) (asIso (pullback.fst T.hom f)) pullback.condition).homCongr (Iso.refl X))

/-- Degenerate case: `J_0(X) = X` (`k⟦t⟧/(t) = k`), naturally `J_0(X)(T) = X(T)`. Catches the
thickening `k⟦t⟧/(t^n)` (then `J_0` is over the zero ring). Catalogue: nt-def-jet-space. -/
theorem jetSpace_zero (k : Type u) [Field k] (X T : Over (Spec (.of k))) :
    Nonempty ((jetSpace k 0 X).obj (op T) ≃ (T ⟶ X)) := by
  have hne : Ideal.span {(PowerSeries.X : PowerSeries k) ^ (0 + 1)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top, zero_add, pow_one]
    intro h
    have := PowerSeries.X_dvd_iff.1 (isUnit_iff_dvd_one.1 h)
    simp at this
  have := Ideal.Quotient.nontrivial_iff.mpr hne
  have hbij : Function.Bijective (algebraMap k
      (PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k) ^ (0 + 1)})) := by
    refine ⟨(algebraMap k _).injective, fun q => ?_⟩
    obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨PowerSeries.constantCoeff φ, ?_⟩
    change Ideal.Quotient.mk _ (PowerSeries.C (PowerSeries.constantCoeff φ)) = _
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, zero_add, pow_one, PowerSeries.X_dvd_iff]
    simp
  have : IsIso (CommRingCat.ofHom (algebraMap k
      (PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k) ^ (0 + 1)}))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hbij
  unfold jetSpace
  exact ⟨weilRestrictionBaseChangeEquivOfIsIso _ X T⟩

/-- Characterisation: an `n`-jet of `X` on `T` is a `k`-morphism `T ×_k Spec k⟦t⟧/(t^{n+1}) → X`.
Catches a jet space over the wrong thickening. Catalogue: nt-def-jet-space. -/
theorem jetSpace_obj_equiv (k : Type u) [Field k] (n : ℕ) (X T : Over (Spec (.of k))) :
    Nonempty ((jetSpace k n X).obj (op T) ≃
      ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap k
        (PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k) ^ (n + 1)}))))).obj
        ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k
          (PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k) ^ (n + 1)}))))).obj T) ⟶
        X)) := by
  unfold jetSpace
  exact ⟨((Over.mapPullbackAdj _).homEquiv _ _).symm⟩

end AlgebraicGeometry.Scheme

namespace MvPolynomial

variable {k L : Type u} [CommRing k] [CommRing L] [Algebra k L] {ι σ : Type u} {ρ : Type*}
  [Fintype ι]

/-- Characterisation: the coefficients of `F_{r,ℓ}` are the `ℓ`-th `e`-coordinates of those of
`f_r(Σ_j y_{ij} e_j)`. Catches the substitution `x_i = Σ_j y_{ij}` (basis dropped) and a wrong
coordinate. Catalogue: nt-con-explicit-construction-of-the-restriction-of-scalars-for-an-a. -/
theorem coeff_weilRestrictionEquations (e : Module.Basis ι k L) (f : ρ → MvPolynomial σ L)
    (rl : ρ × ι) (m : σ × ι →₀ ℕ) :
    coeff m (weilRestrictionEquations e f rl) =
      e.repr ((aeval (fun i : σ => ∑ j, X (i, j) * C (e j)) (f rl.1)).coeff m) rl.2 := by
  classical
  rw [weilRestrictionEquations, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero, Finsupp.zero_apply]

/-- Characterisation (Poonen's defining identity): `f_r(Σ_j y_{ij} e_j) = Σ_ℓ e_ℓ F_{r,ℓ}` in
`L[y_{ij}]`. Catches a wrong coordinate (another basis index, a dropped coordinate).
Catalogue: nt-con-explicit-construction-of-the-restriction-of-scalars-for-an-a. -/
theorem aeval_eq_sum_weilRestrictionEquations (e : Module.Basis ι k L) (f : ρ → MvPolynomial σ L)
    (r : ρ) :
    aeval (fun i : σ => ∑ j, X (i, j) * C (e j)) (f r) =
      ∑ l, C (e l) * map (algebraMap k L) (weilRestrictionEquations e f (r, l)) := by
  ext m
  simp only [coeff_sum, coeff_C_mul, coeff_map, coeff_weilRestrictionEquations]
  refine (e.sum_repr _).symm.trans (Finset.sum_congr rfl fun l _ => ?_)
  rw [Algebra.smul_def, mul_comm]

/-- Characterisation: at `a = (a_{ij}) ∈ k^{σ × ι}`, `F_{r,ℓ}(a)` is the `ℓ`-th coordinate of
`f_r(Σ_j a_{ij} e_j)`. Catches the substitution `x_i = Σ_j y_{ij}` (basis dropped).
Catalogue: nt-con-explicit-construction-of-the-restriction-of-scalars-for-an-a. -/
theorem aeval_weilRestrictionEquations (e : Module.Basis ι k L) (f : ρ → MvPolynomial σ L)
    (a : σ × ι → k) (r : ρ) (l : ι) :
    aeval a (weilRestrictionEquations e f (r, l)) =
      e.repr (aeval (fun i => ∑ j, a (i, j) • e j) (f r)) l := by
  have key : aeval (fun i => ∑ j, a (i, j) • e j) (f r) =
      ∑ l', aeval a (weilRestrictionEquations e f (r, l')) • e l' := by
    have h := congrArg (aeval (algebraMap k L ∘ a)) (aeval_eq_sum_weilRestrictionEquations e f r)
    rw [← AlgHom.comp_apply, comp_aeval, map_sum] at h
    refine Eq.trans ?_ (h.trans (Finset.sum_congr rfl fun l' _ => ?_))
    · have hx : (fun i => ∑ j, a (i, j) • e j) =
          fun i => aeval (algebraMap k L ∘ a) (∑ j, X (i, j) * C (e j)) := by
        funext i
        simp [Algebra.smul_def]
      exact congrArg (fun x => aeval x (f r)) hx
    · rw [map_mul, aeval_C, aeval_map_algebraMap, aeval_algebraMap_apply, Algebra.smul_def]
      exact mul_comm _ _
  rw [key, e.repr_sum_self]

/-- `a ∈ k^{σ × ι}` solves all `F_{r,ℓ}` iff `x_i = Σ_j a_{ij} e_j` solves all `f_r`, i.e.
the `k`-points of `Res_{L/k} X` are the `L`-points of `X`. Catches the basis dropped from the
substitution. Catalogue: nt-con-explicit-construction-of-the-restriction-of-scalars-for-an-a. -/
theorem weilRestrictionEquations_eq_zero_iff (e : Module.Basis ι k L) (f : ρ → MvPolynomial σ L)
    (a : σ × ι → k) :
    (∀ rl, aeval a (weilRestrictionEquations e f rl) = 0) ↔
      ∀ r, aeval (fun i => ∑ j, a (i, j) • e j) (f r) = 0 := by
  simp only [Prod.forall, aeval_weilRestrictionEquations]
  refine forall_congr' fun r => ⟨fun h => ?_, fun h l => by rw [h, map_zero, Finsupp.zero_apply]⟩
  exact e.repr.injective (by ext l; rw [h l, map_zero, Finsupp.zero_apply])

end MvPolynomial

namespace AlgebraicGeometry.Scheme

open MvPolynomial

variable {k L : Type u} [CommRing k] [CommRing L] [Algebra k L] {ι σ : Type u} {ρ : Type*}
  [Fintype ι]

/-- `Spec k[y_{ij}]/(F_{r,ℓ})` has a `k`-point iff `X = Spec L[x_i]/(f_r)` has an
`L`-point. Catches the quotient dropped (`Spec k[y_{ij}]` always has a `k`-point).
Catalogue: nt-con-explicit-construction-of-the-restriction-of-scalars-for-an-a. -/
theorem nonempty_weilRestrictionSpec_point_iff (e : Module.Basis ι k L)
    (f : ρ → MvPolynomial σ L) :
    Nonempty ((algSpec (.of k)).obj (op (CommAlgCat.of k k)) ⟶ weilRestrictionSpec e f) ↔
      ∃ x : σ → L, ∀ r, aeval x (f r) = 0 := by
  constructor
  · rintro ⟨g⟩
    dsimp only [weilRestrictionSpec] at g
    let φ := ((algSpec.fullyFaithful (R := .of k)).preimage g).unop.hom
    let a : σ × ι → k := fun q => φ (Ideal.Quotient.mk _ (X q))
    have hφ : φ.comp (Ideal.Quotient.mkₐ k _) = aeval a := MvPolynomial.algHom_ext fun q => by
      simp [a]
    refine ⟨fun i => ∑ j, a (i, j) • e j, (weilRestrictionEquations_eq_zero_iff e f a).1 ?_⟩
    intro rl
    rw [← hφ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self rl)), map_zero]
  · rintro ⟨x, hx⟩
    let a : σ × ι → k := fun q => e.repr (x q.1) q.2
    have hxa : (fun i => ∑ j, a (i, j) • e j) = x := funext fun i => e.sum_repr (x i)
    have hF := (weilRestrictionEquations_eq_zero_iff e f a).2 (hxa ▸ hx)
    have hle : Ideal.span (Set.range (weilRestrictionEquations e f)) ≤
        RingHom.ker (aeval (R := k) a) :=
      Ideal.span_le.2 (by rintro _ ⟨rl, rfl⟩; exact RingHom.mem_ker.2 (hF rl))
    let ψ : (MvPolynomial (σ × ι) k ⧸ Ideal.span (Set.range (weilRestrictionEquations e f))) →ₐ[k]
        k :=
      Ideal.Quotient.liftₐ (Ideal.span (Set.range (weilRestrictionEquations e f))) (aeval a)
        fun b hb => RingHom.mem_ker.1 (hle hb)
    refine ⟨?_⟩
    dsimp only [weilRestrictionSpec]
    exact (algSpec (.of k)).map (CommAlgCat.ofHom ψ).op

/-- Degenerate case: for the empty `L`-scheme `Spec L[x_i]/(1)` the restriction of scalars has no
`k`-point. Catches the quotient dropped. Catalogue:
nt-con-explicit-construction-of-the-restriction-of-scalars-for-an-a. -/
theorem isEmpty_weilRestrictionSpec_point_one [Nontrivial L] (e : Module.Basis ι k L) :
    IsEmpty ((algSpec (.of k)).obj (op (CommAlgCat.of k k)) ⟶
      weilRestrictionSpec (σ := σ) e (fun _ : Unit => 1)) := by
  rw [← not_nonempty_iff, nonempty_weilRestrictionSpec_point_iff]
  rintro ⟨x, hx⟩
  exact one_ne_zero (α := L) (by simpa using hx ())

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry

variable (p : ℕ) [Fact p.Prime]

/-- `R_0 = R/𝔪^0 = 0`, so the transform of level `0` has exactly one point in every
`k`-algebra. -/
@[instance_reducible]
noncomputable def uniqueGreenbergTransformZero (k R : Type u) [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra (WittVector p k) (R ⧸ IsLocalRing.maximalIdeal R ^ 0)]
    (X : Over (Spec (.of (R ⧸ IsLocalRing.maximalIdeal R ^ 0)))) (Γ : CommAlgCat.{u} k) :
    Unique ((greenbergTransform p k R 0 X).obj Γ) := by
  have : Subsingleton (R ⧸ IsLocalRing.maximalIdeal R ^ 0) :=
    Ideal.Quotient.subsingleton_iff.2 (by simp)
  exact @uniquePointsOfSubsingleton _ X _ (Module.subsingleton (R ⧸ IsLocalRing.maximalIdeal R ^ 0)
    ((ComplementaryLemmas.greenbergRing p k (R ⧸ IsLocalRing.maximalIdeal R ^ 0)).obj Γ))

/-- Computed case: the `Γ`-points of the transform of the affine line are the Witt vectors of `Γ`
with coefficients in `R_n`. Catalogue: nt-def-greenberg-transform. -/
theorem greenbergTransform_affineLine (k R : Type u) [CommRing k] [CommRing R] [IsLocalRing R]
    (n : ℕ) [Algebra (WittVector p k) (R ⧸ IsLocalRing.maximalIdeal R ^ n)]
    (Γ : CommAlgCat.{u} k) :
    Nonempty ((greenbergTransform p k R n ((algSpec (.of (R ⧸ IsLocalRing.maximalIdeal R ^ n))).obj
      (op (CommAlgCat.of (R ⧸ IsLocalRing.maximalIdeal R ^ n)
        (Polynomial (R ⧸ IsLocalRing.maximalIdeal R ^ n)))))).obj Γ ≃
      (ComplementaryLemmas.greenbergRing p k (R ⧸ IsLocalRing.maximalIdeal R ^ n)).obj Γ) :=
  ⟨pointsAffineLineEquiv _⟩

/-- Characterisation (Poonen, Remark 4.6.7): over a perfect `k` the `k`-points of the transform of
`X` are the `R_n`-points of `X`, as for a restriction of scalars. Catches a transform that forgets
`R_n`. Catalogue: nt-def-greenberg-transform. -/
theorem nonempty_greenbergTransform_obj_self (k R : Type u) [CommRing k] [CharP k p]
    [PerfectRing k p] [CommRing R] [IsLocalRing R] (n : ℕ)
    [Algebra (WittVector p k) (R ⧸ IsLocalRing.maximalIdeal R ^ n)]
    (X : Over (Spec (.of (R ⧸ IsLocalRing.maximalIdeal R ^ n)))) :
    Nonempty ((greenbergTransform p k R n X).obj (.of k k) ≃ (pointsFunctor X).obj
      (Under.mk (𝟙 (CommRingCat.of (R ⧸ IsLocalRing.maximalIdeal R ^ n))))) := by
  let := ComplementaryLemmas.wittAlgebra p k k
  have h : Function.Bijective (WittVector.map (p := p) (algebraMap k k)) := by
    rw [Algebra.algebraMap_self, WittVector.map_id]
    exact Function.bijective_id
  have hbot : ComplementaryLemmas.greenbergIdeal p k (R ⧸ IsLocalRing.maximalIdeal R ^ n) k = ⊥ :=
    ComplementaryLemmas.Greenberg.span_tmul_verschiebung_eq_bot (CharP.cast_eq_zero k p)
  have hmk : Function.Bijective (Ideal.Quotient.mk
      (ComplementaryLemmas.greenbergIdeal p k (R ⧸ IsLocalRing.maximalIdeal R ^ n) k)) :=
    ⟨(RingHom.injective_iff_ker_eq_bot _).2 (Ideal.mk_ker.trans hbot),
      Ideal.Quotient.mk_surjective⟩
  let A := (ComplementaryLemmas.greenbergRing p k (R ⧸ IsLocalRing.maximalIdeal R ^ n)).obj (.of k k)
  let e := RingEquiv.ofBijective (algebraMap (R ⧸ IsLocalRing.maximalIdeal R ^ n) A)
    (hmk.comp (Algebra.TensorProduct.includeLeft_bijective
      (S := R ⧸ IsLocalRing.maximalIdeal R ^ n) h))
  exact ⟨((pointsFunctor X).mapIso (Under.isoMk (f := Under.mk (𝟙 _))
    (g := (commAlgCatEquivUnder (.of _)).functor.obj A) e.toCommRingCatIso
    (Category.id_comp _))).toEquiv.symm⟩

/-- Non-instance: `∅` is not `Gr_n` of the terminal `R_n`-scheme, which has a `k`-point. Catches
`IsGreenbergTransform` asking only for a morphism of functors. Catalogue:
nt-def-greenberg-transform. -/
theorem not_isGreenbergTransform_empty (k R : Type u) [Field k] [CommRing R] [IsLocalRing R] (n : ℕ)
    [Algebra (WittVector p k) (R ⧸ IsLocalRing.maximalIdeal R ^ n)] :
    ¬ IsGreenbergTransform p k R n (Over.mk (𝟙 _)) (Over.mk (Scheme.emptyTo (Spec (.of k)))) := by
  rintro ⟨e⟩
  have g := e.inv.app (.of k k) (Over.mkIdTerminal.from _)
  exact isEmptyElim (show (∅ : Scheme.{u}) from g.left (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum k))

/-- Positive instance: at level `0` the point `Spec k` is `Gr_0(X)` of every `X`. Catches
`IsGreenbergTransform` made unsatisfiable. Catalogue: nt-def-greenberg-transform. -/
theorem isGreenbergTransform_zero_terminal (k R : Type u) [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra (WittVector p k) (R ⧸ IsLocalRing.maximalIdeal R ^ 0)]
    (X : Over (Spec (.of (R ⧸ IsLocalRing.maximalIdeal R ^ 0)))) :
    IsGreenbergTransform p k R 0 X (Over.mk (𝟙 (Spec (.of k)))) := by
  refine ⟨NatIso.ofComponents (fun Γ => ?_) fun _ => ?_⟩
  · exact (@Equiv.ofUnique _ _ (uniquePointsTerminal _)
      (uniqueGreenbergTransformZero p k R X Γ)).toIso
  · ext x
    exact @Subsingleton.elim _
      (@Unique.instSubsingleton _ (uniqueGreenbergTransformZero p k R X _)) _ _

/-- Uniqueness: two Greenberg transforms of the same scheme are isomorphic over `k`. Catches a
definition that sees reduced algebras only. Catalogue: nt-def-greenberg-transform. -/
theorem IsGreenbergTransform.nonempty_iso {k R : Type u} [CommRing k] [CommRing R] [IsLocalRing R]
    {n : ℕ} [Algebra (WittVector p k) (R ⧸ IsLocalRing.maximalIdeal R ^ n)]
    {X : Over (Spec (.of (R ⧸ IsLocalRing.maximalIdeal R ^ n)))} {G G' : Over (Spec (.of k))}
    (h : IsGreenbergTransform p k R n X G) (h' : IsGreenbergTransform p k R n X G') :
    Nonempty (G ≅ G') :=
  ComplementaryLemmas.Greenberg.nonempty_iso h h'

/-- Degenerate case: the transform of the point `Spec R_n` is the point `Spec k`.
Catalogue: nt-def-greenberg-transform. -/
theorem isGreenbergTransform_terminal (k R : Type u) [CommRing k] [CommRing R] [IsLocalRing R]
    (n : ℕ) [Algebra (WittVector p k) (R ⧸ IsLocalRing.maximalIdeal R ^ n)] :
    IsGreenbergTransform p k R n (Over.mk (𝟙 _)) (Over.mk (𝟙 _)) :=
  ComplementaryLemmas.Greenberg.isGreenbergTransform_point

/-- Non-instance: the transform of the point `Spec R_n` is not the double point `Spec k[ε]`, which
has the same points in all reduced algebras. Catalogue: nt-def-greenberg-transform. -/
theorem not_isGreenbergTransform_dualNumber (k R : Type u) [CommRing k] [Nontrivial k] [CommRing R]
    [IsLocalRing R] (n : ℕ) [Algebra (WittVector p k) (R ⧸ IsLocalRing.maximalIdeal R ^ n)] :
    ¬ IsGreenbergTransform p k R n (Over.mk (𝟙 _))
      ((algSpec (.of k)).obj (op (.of k (DualNumber k)))) :=
  ComplementaryLemmas.Greenberg.not_isGreenbergTransform_dualNumber

section WittVector

variable (k : Type u) [Field k] [CharP k p] [PerfectRing k p] (n : ℕ)

/-- Example (Poonen, Remark 4.6.7): for `R = W(k)`, where `R_n` is the ring of Witt vectors of
length `n`, the transform of level `n` of the affine line is affine `n`-space.
Catalogue: nt-def-greenberg-transform. -/
theorem isGreenbergTransform_affineLine_wittVector :
    IsGreenbergTransform p k (WittVector p k) n
      ((algSpec (.of _)).obj (op (.of _ (Polynomial
        (WittVector p k ⧸ IsLocalRing.maximalIdeal (WittVector p k) ^ n)))))
      ((algSpec (.of k)).obj (op (.of k (MvPolynomial (Fin n) k)))) :=
  ComplementaryLemmas.Greenberg.isGreenbergTransform_affineLine_wittVector k n

/-- Agreement: for `R = W(k)` the transform of level `n` of `X` is the Greenberg realization
`Γ ↦ X(W_n(Γ))` of `X`, as a scheme over `W(k)`. Catalogue: nt-def-greenberg-transform. -/
theorem nonempty_greenbergTransform_iso_greenbergRealization
    (X : Over (Spec (.of (WittVector p k ⧸ IsLocalRing.maximalIdeal (WittVector p k) ^ n)))) :
    Nonempty (greenbergTransform p k (WittVector p k) n X ≅ greenbergRealization p k n
      ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap (WittVector p k)
        (WittVector p k ⧸ IsLocalRing.maximalIdeal (WittVector p k) ^ n))))).obj X)) :=
  ComplementaryLemmas.Greenberg.nonempty_greenbergTransform_iso Ideal.Quotient.mk_surjective
    (ComplementaryLemmas.Greenberg.ker_algebraMap_quotient k n) X

end WittVector

/-- Agreement: if `R_n` is an algebra over `k`, the transform of `X` is the one in equal
characteristic, `Γ ↦ X(R_n ⊗_k Γ)`. Catalogue: nt-def-greenberg-transform. -/
theorem nonempty_greenbergTransform_iso_greenbergTransformEquichar (k R : Type u) [CommRing k]
    [CharP k p] [CommRing R] [IsLocalRing R] (n : ℕ)
    [Algebra (WittVector p k) (R ⧸ IsLocalRing.maximalIdeal R ^ n)]
    [Algebra k (R ⧸ IsLocalRing.maximalIdeal R ^ n)]
    (h : ∀ x : WittVector p k, algebraMap (WittVector p k) (R ⧸ IsLocalRing.maximalIdeal R ^ n) x =
      algebraMap k (R ⧸ IsLocalRing.maximalIdeal R ^ n) (x.coeff 0))
    (X : Over (Spec (.of (R ⧸ IsLocalRing.maximalIdeal R ^ n)))) :
    Nonempty (greenbergTransform p k R n X ≅ greenbergTransformEquichar k R n X) :=
  (ComplementaryLemmas.Greenberg.nonempty_greenbergRing_iso_pushout h).map fun θ =>
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight θ (pointsFunctor X) ≪≫
      Functor.associator _ _ _

/-- Degenerate case (equal characteristic): `R_0 = 0`, so `Gr_0(X)(Γ) = X(0 ⊗_k Γ)` has at most one
point. Catches `R_n = R/𝔪^{n+1}` (then `Gr_0(X)(Γ) = X(k' ⊗_k Γ)`, `k' = R/𝔪`).
Catalogue: nt-def-greenberg-transform. -/
theorem subsingleton_greenbergTransformEquichar_zero (k R : Type u) [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra k (R ⧸ IsLocalRing.maximalIdeal R ^ 0)]
    (X : Over (Spec (.of (R ⧸ IsLocalRing.maximalIdeal R ^ 0)))) (Γ : CommAlgCat.{u} k) :
    Subsingleton ((greenbergTransformEquichar k R 0 X).obj Γ) := by
  let f := CommRingCat.ofHom (algebraMap k (R ⧸ IsLocalRing.maximalIdeal R ^ 0))
  let A := (commAlgCatEquivUnder (.of k)).functor.obj Γ
  refine subsingleton_pointsFunctor_of_eq X ((Under.pushout f).obj A) ?_
  have : Subsingleton (R ⧸ IsLocalRing.maximalIdeal R ^ 0) :=
    Ideal.Quotient.subsingleton_iff.2 (by simp)
  have h01 : (0 : R ⧸ IsLocalRing.maximalIdeal R ^ 0) = 1 := Subsingleton.elim _ _
  have g := (pushout.inr A.hom f).hom
  exact (map_zero g).symm.trans ((congrArg g h01).trans (map_one g))

/-- Computed case (equal characteristic): `Gr_n(𝔸¹)(Γ) = Γ ⊗_k R_n`. Catches a transform that
forgets the truncation `R_n` or the test algebra `Γ`. Catalogue: nt-def-greenberg-transform. -/
theorem greenbergTransformEquichar_affineLine (k R : Type u) [CommRing k] [CommRing R]
    [IsLocalRing R] (n : ℕ) [Algebra k (R ⧸ IsLocalRing.maximalIdeal R ^ n)]
    (Γ : CommAlgCat.{u} k) :
    Nonempty ((greenbergTransformEquichar k R n
      ((algSpec (.of (R ⧸ IsLocalRing.maximalIdeal R ^ n))).obj
        (op (CommAlgCat.of (R ⧸ IsLocalRing.maximalIdeal R ^ n)
          (Polynomial (R ⧸ IsLocalRing.maximalIdeal R ^ n)))))).obj Γ ≃
      TensorProduct k Γ (R ⧸ IsLocalRing.maximalIdeal R ^ n)) :=
  ⟨(pointsAffineLineEquiv _).trans (colimit.isoColimitCocone
    ⟨_, CommRingCat.pushoutCoconeIsColimit k Γ (R ⧸ IsLocalRing.maximalIdeal R ^ n)⟩
      ).commRingCatIsoToRingEquiv.toEquiv⟩

/-- Agreement (equal characteristic): on an affine test scheme `Spec Γ`,
`Gr_n(X)(Γ) = X(R_n ⊗_k Γ) = Res_{R_n/k}(X)(Spec Γ)`, the Weil restriction along
`Spec R_n → Spec k`. Catches a transform forgetting the truncation `R_n` or the test algebra `Γ`.
Catalogue: nt-def-greenberg-transform. -/
theorem nonempty_greenbergTransformEquichar_equiv_weilRestriction (k R : Type u) [CommRing k]
    [CommRing R] [IsLocalRing R] (n : ℕ) [Algebra k (R ⧸ IsLocalRing.maximalIdeal R ^ n)]
    (X : Over (Spec (.of (R ⧸ IsLocalRing.maximalIdeal R ^ n)))) (Γ : CommAlgCat.{u} k) :
    Nonempty ((greenbergTransformEquichar k R n X).obj Γ ≃
      (Scheme.weilRestriction (Spec.map (CommRingCat.ofHom
        (algebraMap k (R ⧸ IsLocalRing.maximalIdeal R ^ n)))) X).obj
          (op ((algSpec (.of k)).obj (op Γ)))) :=
  ⟨((pointsFunctor X).mapIso (CommRingCat.tensorProdObjIsoPushoutObj
      (CommRingCat.of (R ⧸ IsLocalRing.maximalIdeal R ^ n))
      ((commAlgCatEquivUnder (.of k)).functor.obj Γ))).toEquiv.symm.trans
    ((Scheme.pullbackAlgSpecIso k _ Γ).homCongr (Iso.refl X)).symm⟩

/-- Non-instance (equal characteristic): `∅` is not `Gr_n` of the terminal `R_n`-scheme, which
has a `k`-point. Catches `IsGreenbergTransformEquichar` asking only for a morphism of functors.
Catalogue: nt-def-greenberg-transform. -/
theorem not_isGreenbergTransformEquichar_empty (k R : Type u) [Field k] [CommRing R]
    [IsLocalRing R] (n : ℕ) [Algebra k (R ⧸ IsLocalRing.maximalIdeal R ^ n)] :
    ¬ IsGreenbergTransformEquichar k R n (Over.mk (𝟙 _))
      (Over.mk (Scheme.emptyTo (Spec (.of k)))) := by
  rintro ⟨e⟩
  have g := e.inv.app (CommAlgCat.of k k) (Over.mkIdTerminal.from _)
  exact isEmptyElim (show (∅ : Scheme.{u}) from g.left (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum k))

/-- Positive instance (equal characteristic): at level `0` the point `Spec k` is `Gr_0(X)` of
every `X`. Catches `IsGreenbergTransformEquichar` made unsatisfiable.
Catalogue: nt-def-greenberg-transform. -/
theorem isGreenbergTransformEquichar_zero_terminal (k R : Type u) [CommRing k] [CommRing R]
    [IsLocalRing R] [Algebra k (R ⧸ IsLocalRing.maximalIdeal R ^ 0)]
    (X : Over (Spec (.of (R ⧸ IsLocalRing.maximalIdeal R ^ 0)))) :
    IsGreenbergTransformEquichar k R 0 X (Over.mk (𝟙 (Spec (.of k)))) := by
  have hz (Γ : CommAlgCat.{u} k) : Subsingleton ((Under.pushout (CommRingCat.ofHom
      (algebraMap k (R ⧸ IsLocalRing.maximalIdeal R ^ 0)))).obj
        ((commAlgCatEquivUnder (.of k)).functor.obj Γ)).right := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    have : Subsingleton (R ⧸ IsLocalRing.maximalIdeal R ^ 0) :=
      Ideal.Quotient.subsingleton_iff.2 (by simp)
    have g := (pushout.inr ((commAlgCatEquivUnder (.of k)).functor.obj Γ).hom
      (CommRingCat.ofHom (algebraMap k (R ⧸ IsLocalRing.maximalIdeal R ^ 0)))).hom
    have h : (0 : (pushout ((commAlgCatEquivUnder (.of k)).functor.obj Γ).hom
      (CommRingCat.ofHom (algebraMap k (R ⧸ IsLocalRing.maximalIdeal R ^ 0))) :
        CommRingCat)) = 1 :=
      (map_zero g).symm.trans ((congrArg g (Subsingleton.elim 0 1)).trans (map_one g))
    exact (mul_one x).symm.trans ((congrArg (x * ·) h.symm).trans (mul_zero x))
  refine ⟨NatIso.ofComponents (fun Γ => ?_) fun _ => ?_⟩
  · exact (@Equiv.ofUnique _ _ (uniquePointsTerminal _)
      (@uniquePointsOfSubsingleton _ X _ (hz Γ))).toIso
  · ext x
    exact @Subsingleton.elim _
      (@Unique.instSubsingleton _ (@uniquePointsOfSubsingleton _ X _ (hz _))) _ _

end AlgebraicGeometry
