import Canon.AlgebraicGeometry.RanSpace.DisjointLocus
import Canon.AlgebraicGeometry.IndScheme.JetScheme
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

universe v v' u' u₁ u

open CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace AlgebraicGeometry.DisjointLocusSanity

/-- The graph of `(a, a)` is the diagonal: `pullback.lift a a = a ≫ Δ`. -/
theorem pullback_lift_self {C : Type*} [Category C] {X B W : C} (f : X ⟶ B) [HasPullback f f]
    (a : W ⟶ X) (h : a ≫ f = a ≫ f) : pullback.lift a a h = a ≫ pullback.diagonal f :=
  pullback.hom_ext ((pullback.lift_fst _ _ _).trans
      (by simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id]))
    ((pullback.lift_snd _ _ _).trans
      (by simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]))

/-- `ℤ` is not a zero object of `ℤ`-modules. -/
theorem not_isZero_int : ¬ IsZero (ModuleCat.of ℤ ℤ) := fun h =>
  zero_ne_one ((ModuleCat.isZero_iff_subsingleton.1 h).elim (0 : ℤ) 1)

/-- `ℚ` is not a zero object of `ℚ`-vector spaces. -/
theorem not_isZero_rat : ¬ IsZero (ModuleCat.of ℚ ℚ) := fun h =>
  zero_ne_one ((ModuleCat.isZero_iff_subsingleton.1 h).elim (0 : ℚ) 1)

/-- `R ⧸ nil(R)` is reduced. -/
instance isReduced_quotient_nilradical (R : Type*) [CommRing R] :
    _root_.IsReduced (R ⧸ nilradical R) :=
  (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical ⊥)

/-- A ring map `ℤ[ε] → R` into a reduced ring kills `ε`, so there is at most one. -/
theorem dualNumber_ringHom_subsingleton (R : Type*) [CommRing R] [_root_.IsReduced R] :
    Subsingleton (DualNumber ℤ →+* R) := by
  have h : ∀ φ : DualNumber ℤ →+* R, φ DualNumber.eps = 0 := fun φ =>
    IsReduced.eq_zero _ ⟨2, by rw [pow_two, ← map_mul, DualNumber.eps_mul_eps, map_zero]⟩
  refine ⟨fun φ ψ => ?_⟩
  have := DualNumber.algHom_ext (f := φ.toIntAlgHom) (g := ψ.toIntAlgHom)
    ((h φ).trans (h ψ).symm)
  exact RingHom.ext fun x => congrArg (fun χ : DualNumber ℤ →ₐ[ℤ] R => χ x) this

/-- Maps from the spectrum of a reduced ring to `Spec ℤ[ε]`: at most one. -/
theorem spec_hom_dualNumber_subsingleton (R : CommRingCat.{0}) [_root_.IsReduced R] :
    Subsingleton (Spec R ⟶ Spec (.of (DualNumber ℤ))) :=
  ⟨fun g h => by
    rw [← Spec.map_preimage g, ← Spec.map_preimage h]
    congr 1
    exact CommRingCat.hom_ext_iff.2 ((dualNumber_ringHom_subsingleton R).elim _ _)⟩

/-- Maps `Spec ℤ → Spec ℤ[ε]` of affine schemes: at most one. -/
theorem specZ_dual_subsingleton : Subsingleton (AffineScheme.of (Spec (.of ℤ)) ⟶
    AffineScheme.of (Spec (.of (DualNumber ℤ)))) :=
  ⟨fun g h => AffineScheme.forgetToScheme.map_injective
    ((spec_hom_dualNumber_subsingleton (.of ℤ)).elim (AffineScheme.forgetToScheme.map g)
      (AffineScheme.forgetToScheme.map h))⟩

/-- `Spec K_red` has a point for `K` nontrivial. -/
theorem nonempty_reduction_spec (K : CommRingCat.{u}) [Nontrivial K] :
    Nonempty (AffineScheme.forgetToScheme.obj
      (AffineScheme.reduction.obj (AffineScheme.of (Spec K)))) := by
  let R := (AffineScheme.equivCommRingCat.functor.obj (AffineScheme.of (Spec K))).unop
  have : Nontrivial R := (Scheme.ΓSpecIso K).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  have : Nontrivial (R ⧸ nilradical R) := Ideal.Quotient.nontrivial_iff.2 fun h => by
    obtain ⟨n, hn⟩ := mem_nilradical.1 ((Ideal.eq_top_iff_one _).1 h)
    exact one_ne_zero ((one_pow n).symm.trans hn)
  change Nonempty (PrimeSpectrum (R ⧸ nilradical R))
  infer_instance

open Prestack AffineScheme

variable {X B : Scheme.{u}}

/-- Degenerate case: over an affine `S` with `S_red = ∅` every pair lies in `(Ran × Ran)_disj`
(the graphs are empty). Catches set-level disjointness of `x, y` as sets of maps (which rejects
`(x, x)` even over `∅`) and a coincidence locus in place of the disjoint one.
Catalogue: rt-def-disjoint-locus-product-ran-spaces. -/
theorem mem_ranDisj_of_isEmpty (p : X ⟶ B) (S : AffineOver B)
    [IsEmpty (forgetToScheme.obj (reduction.obj S.left))] (q : (ran p ⊗ ran p).obj (op S)) :
    q ∈ (ranDisj p).obj (op S) := by
  intro a _ b _
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨y, -⟩
  exact isEmptyElim y

/-- Non-instance: over `S` with `S_red ≠ ∅` no pair `(x, x)` is disjoint, the graphs of `a ∈ x`
meet the diagonal. Catches `ranDisj = ⊤` and the coincidence locus (graphs inside the diagonal).
Catalogue: rt-def-disjoint-locus-product-ran-spaces. -/
theorem pair_self_not_mem_ranDisj (p : X ⟶ B) (S : AffineOver B)
    [Nonempty (forgetToScheme.obj (reduction.obj S.left))] (x : (ran p).obj (op S)) :
    (x, x) ∉ (ranDisj p).obj (op S) := by
  intro h
  obtain ⟨a, ha⟩ := x.2.2
  obtain ⟨s⟩ := ‹Nonempty (forgetToScheme.obj (reduction.obj S.left))›
  refine Set.disjoint_left.1 (h a ha a ha) ⟨s, rfl⟩ ⟨a.1 s, ?_⟩
  rw [pullback_lift_self, Scheme.Hom.comp_apply]

/-- Degenerate case: over `S_red = ∅` every triple is pairwise disjoint. Catches a triple locus
not built from `ranDisj` pairwise. Catalogue: rt-def-disjoint-locus-product-ran-spaces. -/
theorem mem_ranDisjTriple_of_isEmpty (p : X ⟶ B) (S : AffineOver B)
    [IsEmpty (forgetToScheme.obj (reduction.obj S.left))]
    (q : (ran p ⊗ ran p ⊗ ran p).obj (op S)) : q ∈ (ranDisjTriple p).obj (op S) :=
  ⟨mem_ranDisj_of_isEmpty p S _, mem_ranDisj_of_isEmpty p S _, mem_ranDisj_of_isEmpty p S _⟩

/-- Non-instance: `(x, y, y)` is never pairwise disjoint when `S_red ≠ ∅` (the last two meet).
Catches a triple locus that drops the `(y, z)` condition.
Catalogue: rt-def-disjoint-locus-product-ran-spaces. -/
theorem not_mem_ranDisjTriple_of_eq (p : X ⟶ B) (S : AffineOver B)
    [Nonempty (forgetToScheme.obj (reduction.obj S.left))] (x y : (ran p).obj (op S)) :
    (x, (y, y)) ∉ (ranDisjTriple p).obj (op S) :=
  fun h => pair_self_not_mem_ranDisj p S y h.2.2

/-- Non-degenerate membership, for every `p`: if `a(s) ≠ b(s)` for all `a ∈ x`, `b ∈ y` and all
points `s` of `S_red`, then `(x, y) ∈ (Ran × Ran)_disj` (if `(a, b)(s) = Δ(t)`, the two projections
give `a(s) = t = b(s)`). The sufficient half of characterisation 2. Catches the empty-base locus
`{q | IsEmpty S_red}`, which all four propositions above admit.
Catalogue: rt-def-disjoint-locus-product-ran-spaces. -/
theorem mem_ranDisj_of_forall_ne (p : X ⟶ B) (S : AffineOver B)
    (q : (ran p ⊗ ran p).obj (op S)) (h : ∀ a ∈ q.1.1, ∀ b ∈ q.2.1, ∀ s, a.1 s ≠ b.1 s) :
    q ∈ (ranDisj p).obj (op S) := by
  intro a ha b hb
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  have h1 := congrArg (pullback.fst p p) ht
  have h2 := congrArg (pullback.snd p p) ht
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.diagonal_fst,
    pullback.lift_fst] at h1
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.diagonal_snd,
    pullback.lift_snd] at h2
  exact h a ha b hb s (h1.symm.trans h2)

/-- The codiagonal `B ⊔ B → B`: two disjoint copies of the base. -/
abbrev codiag (B : Scheme.{u}) : B ⨿ B ⟶ B := coprod.desc (𝟙 B) (𝟙 B)

/-- The reduced point `S_red ↪ S → B ↪ B ⊔ B` of the left copy. -/
def inlPt (S : AffineOver B) : (redPointsOver (codiag B)).obj (op S) :=
  ⟨forgetToScheme.map (fromReduction.app S.left) ≫ S.hom ≫ coprod.inl, by
    rw [Category.assoc, Category.assoc, coprod.inl_desc, Category.comp_id]⟩

/-- The reduced point `S_red ↪ S → B ↪ B ⊔ B` of the right copy. -/
def inrPt (S : AffineOver B) : (redPointsOver (codiag B)).obj (op S) :=
  ⟨forgetToScheme.map (fromReduction.app S.left) ≫ S.hom ≫ coprod.inr, by
    rw [Category.assoc, Category.assoc, coprod.inr_desc, Category.comp_id]⟩

/-- The point `{a}` of `Ran X`. -/
def ranSingleton {p : X ⟶ B} {S : AffineOver B} (a : (redPointsOver p).obj (op S)) :
    (ran p).obj (op S) :=
  ⟨{a}, Set.finite_singleton a, Set.singleton_nonempty a⟩

/-- For `X = B ⊔ B` over `B`, `({inl}, {inr}) ∈ (Ran × Ran)_disj` over every `S`: the two copies
never meet. Catalogue: rt-def-disjoint-locus-product-ran-spaces. -/
theorem inl_inr_mem_ranDisj (S : AffineOver B) :
    (ranSingleton (inlPt S), ranSingleton (inrPt S)) ∈ (ranDisj (codiag B)).obj (op S) :=
  mem_ranDisj_of_forall_ne _ S _ fun a ha b hb s => by
    rw [Set.mem_singleton_iff.1 ha, Set.mem_singleton_iff.1 hb]
    simp only [inlPt, inrPt, Scheme.Hom.comp_apply]
    exact inl_ne_inr _ _ _ _

/-- `Spec ℤ` as an affine scheme over itself. -/
abbrev specZAffineOver : AffineOver (Spec (.of ℤ)) :=
  CostructuredArrow.mk (Y := AffineScheme.of (Spec (.of ℤ))) (𝟙 (Spec (.of ℤ)))

/-- Non-degenerate instance: over `S = Spec ℤ`, whose `S_red` is nonempty, the pair
`({inl}, {inr})` of `Ran (Spec ℤ ⊔ Spec ℤ)` lies in `(Ran × Ran)_disj`; the hypothesis of
`mem_ranDisj_of_forall_ne` is satisfiable away from `S_red = ∅`. Catches the empty-base locus
`{q | IsEmpty S_red}` and `ranDisj = ⊥`. Catalogue: rt-def-disjoint-locus-product-ran-spaces. -/
theorem ranDisj_specZ_inl_inr :
    Nonempty (forgetToScheme.obj (reduction.obj specZAffineOver.left)) ∧
      (ranSingleton (inlPt specZAffineOver), ranSingleton (inrPt specZAffineOver)) ∈
        (ranDisj (codiag (Spec (.of ℤ)))).obj (op specZAffineOver) :=
  ⟨nonempty_reduction_spec _, inl_inr_mem_ranDisj _⟩

variable {Z : (AffineOver B)ᵒᵖ ⥤ Type u}

/-- The big set of `union(x, (z, x'))` contains `x`. Catches a union map that forgets the new
points (`(x, (z, x')) ↦ (z, x')`). Catalogue: rt-con-union-map-disjoint-locus-z. -/
theorem subset_ranUnionSubset (p : X ⟶ B) (π : Z ⟶ ran p) (S : (AffineOver B)ᵒᵖ)
    (q : (ran p ⊗ ((ranSubset p).preimage (π ▷ ran p)).toFunctor).obj S) :
    q.1.1 ⊆ ((ranUnionSubset p π).app S q).1.2.1 :=
  fun _ h => Or.inl h

/-- The small point of `union(x, (z, x'))` is `z` and its big set contains `x'`
(`pr_Z ∘ union = pr_Z ∘ pr_2`). Catches a union map replacing `z` or dropping `x'`.
Catalogue: rt-con-union-map-disjoint-locus-z. -/
theorem ranUnionSubset_fst (p : X ⟶ B) (π : Z ⟶ ran p) (S : (AffineOver B)ᵒᵖ)
    (q : (ran p ⊗ ((ranSubset p).preimage (π ▷ ran p)).toFunctor).obj S) :
    ((ranUnionSubset p π).app S q).1.1 = q.2.1.1 ∧
      q.2.1.2.1 ⊆ ((ranUnionSubset p π).app S q).1.2.1 :=
  ⟨rfl, fun _ h => Or.inr h⟩

/-- Degenerate case: over `S_red = ∅` all of `Ran × Z^⊆` is disjoint. Catches a disjoint locus
not pulled back from `(Ran × Ran)_disj`. Catalogue: rt-con-union-map-disjoint-locus-z. -/
theorem mem_ranDisjSubset_of_isEmpty (p : X ⟶ B) (π : Z ⟶ ran p) (S : AffineOver B)
    [IsEmpty (forgetToScheme.obj (reduction.obj S.left))]
    (q : (ran p ⊗ ((ranSubset p).preimage (π ▷ ran p)).toFunctor).obj (op S)) :
    q ∈ (ranDisjSubset p π).obj (op S) :=
  mem_ranDisj_of_isEmpty p S _

/-- Non-instance: `(x, union(x, w))` is never in `(Ran × Z^⊆)_disj` when `S_red ≠ ∅`, since its
big set contains `x`. Catches a disjoint locus tested against `pr_small = π ∘ pr_Z` instead of
`pr_big`, and a union map that forgets `x`. Catalogue: rt-con-union-map-disjoint-locus-z. -/
theorem union_not_mem_ranDisjSubset (p : X ⟶ B) (π : Z ⟶ ran p) (S : AffineOver B)
    [Nonempty (forgetToScheme.obj (reduction.obj S.left))] (x : (ran p).obj (op S))
    (w : ((ranSubset p).preimage (π ▷ ran p)).toFunctor.obj (op S)) :
    (x, (ranUnionSubset p π).app (op S) (x, w)) ∉ (ranDisjSubset p π).obj (op S) := by
  intro h
  obtain ⟨a, ha⟩ := x.2.2
  obtain ⟨s⟩ := ‹Nonempty (forgetToScheme.obj (reduction.obj S.left))›
  refine Set.disjoint_left.1 (h a ha a (Or.inl ha)) ⟨s, rfl⟩ ⟨a.1 s, ?_⟩
  rw [pullback_lift_self, Scheme.Hom.comp_apply]

/-- Non-degenerate membership: if `a(s) ≠ b(s)` for all `a ∈ x`, all `b` in the big set `x'` of
`w = (z, x')` and all points `s` of `S_red`, then `(x, w) ∈ (Ran × Z^⊆)_disj` (`ranDisj` applied to
`(x, pr_big w)`). Catches the empty-base locus `{q | IsEmpty S_red}`.
Catalogue: rt-con-union-map-disjoint-locus-z. -/
theorem mem_ranDisjSubset_of_forall_ne (p : X ⟶ B) (π : Z ⟶ ran p) (S : AffineOver B)
    (q : (ran p ⊗ ((ranSubset p).preimage (π ▷ ran p)).toFunctor).obj (op S))
    (h : ∀ a ∈ q.1.1, ∀ b ∈ q.2.1.2.1, ∀ s, a.1 s ≠ b.1 s) :
    q ∈ (ranDisjSubset p π).obj (op S) :=
  mem_ranDisj_of_forall_ne p S _ h

/-- The point `(y, y)` of `Ran^⊆ = Z^⊆` for `Z = Ran`, `π = 𝟙`. -/
def selfSubset {p : X ⟶ B} {S : AffineOver B} (y : (ran p).obj (op S)) :
    ((ranSubset p).preimage (𝟙 (ran p) ▷ ran p)).toFunctor.obj (op S) :=
  ⟨(y, y), show y.1 ⊆ y.1 from subset_rfl⟩

/-- Non-degenerate instance: for `X = Spec ℤ ⊔ Spec ℤ`, `Z = Ran`, `π = 𝟙`, over `S = Spec ℤ`
(`S_red` nonempty), `({inl}, ({inr}, {inr})) ∈ (Ran × Z^⊆)_disj`. Catches the empty-base locus
`{q | IsEmpty S_red}` and `ranDisjSubset = ⊥`. Catalogue: rt-con-union-map-disjoint-locus-z. -/
theorem ranDisjSubset_specZ_inl_inr :
    Nonempty (forgetToScheme.obj (reduction.obj specZAffineOver.left)) ∧
      (ranSingleton (inlPt specZAffineOver), selfSubset (ranSingleton (inrPt specZAffineOver))) ∈
        (ranDisjSubset (codiag (Spec (.of ℤ))) (𝟙 _)).obj (op specZAffineOver) :=
  ⟨nonempty_reduction_spec _, mem_ranDisjSubset_of_forall_ne _ _ _ _ fun a ha b hb s => by
    rw [Set.mem_singleton_iff.1 ha, Set.mem_singleton_iff.1 hb]
    simp only [inlPt, inrPt, Scheme.Hom.comp_apply]
    exact inl_ne_inr _ _ _ _⟩

/-- The affine line `A¹ = Spec 𝔽₂[x]` over `𝔽₂`. -/
abbrev affineLineStructure :
    Spec (.of (Polynomial (ZMod 2))) ⟶ Spec (.of (ZMod 2)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) (Polynomial (ZMod 2))))

/-- `𝔽₂` as an `𝔽₂`-algebra. -/
abbrev F2 : CommAlgCat (ZMod 2) := CommAlgCat.of (ZMod 2) (ZMod 2)

/-- The jet `x ↦ tⁿ` of `A¹` over `𝔽₂`. -/
def jetPow (n : ℕ) : (Scheme.jetScheme affineLineStructure).obj F2 :=
  ⟨Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := ZMod 2)
      (PowerSeries.X ^ n : PowerSeries F2) : Polynomial (ZMod 2) →+* PowerSeries F2)), by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap]⟩

/-- `J(A¹)(𝔽₂) = 𝔽₂⟦t⟧` is infinite (the jets `x ↦ tⁿ` are distinct), while `A¹(𝔽₂)` and every
truncation `J_m(A¹)(𝔽₂)` are finite. Catches `R⟦t⟧` replaced by `R` or by `R[t]/tᵐ`.
Catalogue: rt-con-jet-scheme. -/
theorem jetScheme_affineLine_infinite :
    Infinite ((Scheme.jetScheme affineLineStructure).obj F2) := by
  refine Infinite.of_injective jetPow fun m n h => ?_
  unfold jetPow at h
  have h3 := congrArg (fun φ => PowerSeries.coeff m (CommRingCat.Hom.hom φ Polynomial.X))
    (Spec.map_injective (congrArg Subtype.val h))
  by_contra hmn
  simp only [ConcreteCategory.hom_ofHom, RingHom.coe_coe, Polynomial.aeval_X,
    PowerSeries.coeff_X_pow, ↓reduceIte, hmn, one_ne_zero] at h3

/-- Degenerate case: the jet scheme of the empty scheme has no points over a nonzero `R`
(`Spec R⟦t⟧ ≠ ∅`). Catches a carrier not made of maps into `X`. Catalogue: rt-con-jet-scheme. -/
theorem jetScheme_empty_isEmpty {k : Type u} [CommRing k] (R : CommAlgCat.{u} k) [Nontrivial R] :
    IsEmpty ((Scheme.jetScheme (Scheme.emptyTo (Spec (.of k)))).obj R) :=
  ⟨fun f => isEmptyElim (f.1 (Classical.arbitrary _))⟩

/-- `Scheme.jetScheme π` is the library's `jetScheme k` (`JY(R) = Y(R⟦t⟧)`) of the functor of
points `A ↦ Hom_k(Spec A, X)` of `X`: componentwise, a map `Spec R⟦t⟧ → X` over `Spec k` is a map
`Spec R⟦t⟧ → X` in `Over (Spec k)`. Catalogue: rt-con-jet-scheme. -/
def jetSchemeIsoFunctorOfPoints {k : Type u} [CommRing k] {X : Scheme.{u}}
    (π : X ⟶ Spec (.of k)) : Scheme.jetScheme π ≅
      AlgebraicGeometry.jetScheme k ((Scheme.functorOfPoints (.of k)).obj (Over.mk π)) :=
  NatIso.ofComponents (fun R => Equiv.toIso
    { toFun f := Over.homMk f.1 f.2
      invFun g := ⟨g.left, Over.w g⟩
      left_inv _ := rfl
      right_inv _ := rfl }) fun _ => by
    ext
    rfl

/-- Agreement: `Scheme.jetScheme π ≅ jetScheme k (X(-))` with the library's jet scheme of a
prestack (notion rt-def-jet-scheme-2) applied to the functor of points (notion rt-def-functor-points).
Catches `R⟦t⟧` replaced by `R` or by `R[t]/tᵐ`, which the library's `arcAlgebraFunctor` rules out.
Catalogue: rt-con-jet-scheme. -/
theorem jetScheme_agrees_functorOfPoints {k : Type u} [CommRing k] {X : Scheme.{u}}
    (π : X ⟶ Spec (.of k)) : Nonempty (Scheme.jetScheme π ≅
      AlgebraicGeometry.jetScheme k ((Scheme.functorOfPoints (.of k)).obj (Over.mk π))) :=
  ⟨jetSchemeIsoFunctorOfPoints π⟩

/-- The constant pseudofunctor `(S, y) ↦ D` on affines over `Y`. -/
abbrev constPseudofunctor {C : Type u₁} [Category.{v} C] (Y : Cᵒᵖ ⥤ Type v) (D : Cat.{v', u'}) :
    Pseudofunctor (LocallyDiscrete (CostructuredArrow yoneda Y)ᵒᵖ) Cat.{v', u'} :=
  ((Functor.const (CostructuredArrow yoneda Y)ᵒᵖ).obj D).toPseudofunctor'

/-- The constant section with value `b` of the constant sheaf `Discrete Bool` over `f`. -/
def constSection {C : Type u₁} [Category.{v} C] {Y Z : Cᵒᵖ ⥤ Type v} (f : Z ⟶ Y) (b : Bool) :
    (constPseudofunctor Y (Cat.of (Discrete Bool))).SectionsOver f where
  obj _ _ := Discrete.mk b
  hom _ _ _ _ _ _ _ _ := 𝟙 _
  pullHom_hom _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  hom_self _ _ _ _ := rfl
  hom_comp _ _ _ _ _ _ _ _ _ _ _ _ := rfl

/-- Degenerate case: `C_Z` over an empty `Z` has at most one object (the empty limit). Catches
sections taken over `Y` (ignoring `f`). Catalogue:
rt-not-sheaf-categories-notation-factorization-category. -/
theorem sectionsOver_subsingleton_of_isEmpty {C : Type u₁} [Category.{v} C] {Y Z : Cᵒᵖ ⥤ Type v}
    (𝒮 : Pseudofunctor (LocallyDiscrete (CostructuredArrow yoneda Y)ᵒᵖ) Cat.{v', u'})
    (f : Z ⟶ Y) (hZ : ∀ S, IsEmpty (Z.obj S)) : Subsingleton (𝒮.SectionsOver f) :=
  ⟨fun M N => by
    obtain ⟨o₁, h₁, _, _, _⟩ := M
    obtain ⟨o₂, h₂, _, _, _⟩ := N
    obtain rfl : o₁ = o₂ := funext fun _ => funext fun y => ((hZ _).false (Subtype.val y)).elim
    obtain rfl : h₁ = h₂ := by
      funext _ _ _ _ _ y
      exact ((hZ _).false (Subtype.val y)).elim
    rfl⟩

/-- Degenerate case: `C_Z` over an empty `Z` has an object (so it is the terminal category).
Catches sections taken over `Y` (ignoring `f`), empty for an `𝒮` with an empty fibre.
Catalogue: rt-not-sheaf-categories-notation-factorization-category. -/
theorem sectionsOver_nonempty_of_isEmpty {C : Type u₁} [Category.{v} C] {Y Z : Cᵒᵖ ⥤ Type v}
    (𝒮 : Pseudofunctor (LocallyDiscrete (CostructuredArrow yoneda Y)ᵒᵖ) Cat.{v', u'})
    (f : Z ⟶ Y) (hZ : ∀ S, IsEmpty (Z.obj S)) : Nonempty (𝒮.SectionsOver f) :=
  ⟨{ obj _ y := ((hZ _).false (Subtype.val y)).elim
     hom _ _ _ _ _ y := ((hZ _).false (Subtype.val y)).elim
     pullHom_hom _ _ _ _ _ _ _ _ _ _ _ y := ((hZ _).false (Subtype.val y)).elim
     hom_self _ _ _ y := ((hZ _).false (Subtype.val y)).elim
     hom_comp _ _ _ _ _ _ _ y := ((hZ _).false (Subtype.val y)).elim }⟩

/-- The base `Discrete PUnit` with the point prestack `Y = pt`. -/
abbrev ptY : (Discrete PUnit.{1})ᵒᵖ ⥤ Type := (Functor.const _).obj PUnit.{1}

/-- `C_Y` for the constant sheaf `Discrete Bool` over the point has two distinct objects, the
value `Discrete Bool` of the fibre. Catches a carrier with at most one object (a terminal or
empty fallback). Catalogue: rt-not-sheaf-categories-notation-factorization-category. -/
theorem constSection_ne : constSection (𝟙 ptY) true ≠ constSection (𝟙 ptY) false := fun h =>
  Bool.false_ne_true (congrArg (fun M => (M.obj (CostructuredArrow.mk
    (yonedaEquiv.symm PUnit.unit : yoneda.obj (⟨PUnit.unit⟩ : Discrete PUnit.{1}) ⟶ ptY))
      ⟨PUnit.unit, ⟨rfl⟩⟩).as) h).symm

/-- The point prestack on affine schemes. -/
abbrev ptPrestack : AffineScheme.{0}ᵒᵖ ⥤ Type := (Functor.const _).obj PUnit.{1}

/-- Crystalline objects of the constant crystal `Discrete Bool` on the point: two distinct ones.
Catches a carrier with at most one object. Catalogue: rt-not-crystal-categories. -/
theorem crystalline_constSection_ne :
    constSection ((Prestack.deRham Type).map (𝟙 ptPrestack)) true ≠
      constSection ((Prestack.deRham Type).map (𝟙 ptPrestack)) false := fun h =>
  Bool.false_ne_true (congrArg (fun M => (M.obj (CostructuredArrow.mk
    (yonedaEquiv.symm PUnit.unit : yoneda.obj (AffineScheme.of (Spec (.of ℤ))) ⟶
      (Prestack.deRham Type).obj ptPrestack)) ⟨PUnit.unit, ⟨rfl⟩⟩).as) h).symm

/-- Degenerate case: crystalline objects restricted to an empty `Z` form at most one object
(`Z_dR = ∅`). Catches restriction along `𝟙 Y_dR` (ignoring `f`).
Catalogue: rt-not-crystal-categories. -/
theorem crystallineSections_subsingleton_of_isEmpty {Y Z : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    (𝒮 : Pseudofunctor (LocallyDiscrete
      (CostructuredArrow yoneda ((Prestack.deRham (Type u)).obj Y))ᵒᵖ) Cat.{v', u'})
    (f : Z ⟶ Y) (hZ : ∀ S, IsEmpty (Z.obj S)) : Subsingleton (CrystallineSections 𝒮 f) :=
  sectionsOver_subsingleton_of_isEmpty 𝒮 _ fun _ => hZ _

/-- Degenerate case: crystalline objects restricted to an empty `Z`: there is one. Catches
restriction along `𝟙 Y_dR` (ignoring `f`). Catalogue: rt-not-crystal-categories. -/
theorem crystallineSections_nonempty_of_isEmpty {Y Z : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    (𝒮 : Pseudofunctor (LocallyDiscrete
      (CostructuredArrow yoneda ((Prestack.deRham (Type u)).obj Y))ᵒᵖ) Cat.{v', u'})
    (f : Z ⟶ Y) (hZ : ∀ S, IsEmpty (Z.obj S)) : Nonempty (CrystallineSections 𝒮 f) :=
  sectionsOver_nonempty_of_isEmpty 𝒮 _ fun _ => hZ _

/-- `Spec ℤ[ε]`, `ε² = 0`, as an affine scheme. -/
abbrev dualNumberScheme : AffineScheme.{0} := AffineScheme.of (Spec (.of (DualNumber ℤ)))

/-- `Z = Spec ℤ[ε]` as a prestack. -/
abbrev dualPrestack : AffineScheme.{0}ᵒᵖ ⥤ Type := yoneda.obj dualNumberScheme

/-- `Z → pt`. -/
def dualToPt : dualPrestack ⟶ ptPrestack where
  app _ := TypeCat.ofHom fun _ => PUnit.unit

/-- The discrete crystal `(S, y) ↦ Z(S)` on the point, `Z = Spec ℤ[ε]`. -/
abbrev dualCrystal : Pseudofunctor (LocallyDiscrete
    (CostructuredArrow yoneda ((Prestack.deRham Type).obj ptPrestack))ᵒᵖ) Cat.{0, 0} :=
  ((CostructuredArrow.proj yoneda _).op ⋙ dualPrestack ⋙ typeToCat).toPseudofunctor'

/-- `Spec ℤ` over the de Rham point. -/
abbrev specZOver : CostructuredArrow yoneda ((Prestack.deRham Type).obj ptPrestack) :=
  CostructuredArrow.mk (yonedaEquiv.symm PUnit.unit :
    yoneda.obj (AffineScheme.of (Spec (.of ℤ))) ⟶ (Prestack.deRham Type).obj ptPrestack)

/-- The map to `Spec ℤ` (terminal) over the de Rham point. -/
def toSpecZOver (c : CostructuredArrow yoneda ((Prestack.deRham Type).obj ptPrestack)) :
    c ⟶ specZOver :=
  CostructuredArrow.homMk (forgetToScheme.preimage (specZIsTerminal.from _)) (by
    ext
    rfl)

/-- `Z_dR(S) = Z(S_red)` has at most one point for `Z = Spec ℤ[ε]` (`S_red` is reduced). -/
theorem deRham_dual_subsingleton (S : AffineScheme.{0}) :
    Subsingleton (((Prestack.deRham Type).obj dualPrestack).obj (op S)) :=
  letI : _root_.IsReduced
      ↑(unop (CommRingCat.reduction.op.obj (equivCommRingCat.functor.obj S))) :=
    isReduced_quotient_nilradical _
  ⟨fun g h => forgetToScheme.map_injective
    ((spec_hom_dualNumber_subsingleton _).elim (forgetToScheme.map g) (forgetToScheme.map h))⟩

/-- The point of `Z_dR(Spec ℤ)` over the de Rham point. -/
def specZPoint : ((overEquivPresheafCostructuredArrow _).functor.obj
    (Over.mk ((Prestack.deRham Type).map dualToPt))).obj (op specZOver) :=
  ⟨fromReduction.app _ ≫ forgetToScheme.preimage
    (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toRingHom)), ⟨rfl⟩⟩

/-- Crystalline objects of the discrete crystal `Z(-)` restricted along `Z → pt`,
`Z = Spec ℤ[ε]`: at most one, since `Z_dR = pt` and a section over `pt_dR` is a global point
of `Z`, and `Z(Spec ℤ)` is a point. Catches sections over `Z` instead of `Z_dR` (restriction along
`Z → pt → pt_dR`), which contain the two distinct sections `id` and `0` of `End(Spec ℤ[ε])`.
Catalogue: rt-not-crystal-categories. -/
theorem crystallineSections_dual_subsingleton :
    Subsingleton (CrystallineSections dualCrystal dualToPt) := by
  have key : ∀ (M : CrystallineSections dualCrystal dualToPt) c z,
      (M.obj c z).as = (toSpecZOver c).left ≫ (M.obj specZOver specZPoint).as := by
    intro M c z
    have := Discrete.eq_of_hom (M.hom (𝟙 c) (toSpecZOver c) (y₁ := z) (y₂ := specZPoint)
      (Subtype.ext ((deRham_dual_subsingleton c.left).elim _ _)))
    exact (Category.id_comp _).symm.trans this
  refine ⟨fun M N => ?_⟩
  have e : ∀ c z, (M.obj c z).as = (N.obj c z).as := fun c z =>
    (key M c z).trans ((congrArg _ (specZ_dual_subsingleton.elim _ _)).trans (key N c z).symm)
  obtain ⟨o₁, h₁, _, _, _⟩ := M
  obtain ⟨o₂, h₂, _, _, _⟩ := N
  obtain rfl : o₁ = o₂ := funext fun c => funext fun z => Discrete.ext (e c z)
  obtain rfl : h₁ = h₂ := by
    funext T S₁ S₂ f₁ f₂ y₁ y₂ h
    exact (Discrete.instSubsingletonDiscreteHom (α := dualPrestack.obj (op T.left)) _ _).elim _ _
  rfl

/-- Agreement: `Ψ = Φ.rightAdjoint` (Mathlib `Functor.rightAdjoint`); for `Φ` fully faithful the
unit `Id → Ψ ∘ Φ` is an isomorphism, as the source states.
Catalogue: rt-con-right-adjoint-c-ran-y-c-ran-shv. -/
theorem rightAdjoint_unit_isIso {D E : Type*} [Category D] [Category E] (Φ : D ⥤ E)
    [Φ.IsLeftAdjoint] [Φ.Full] [Φ.Faithful] :
    IsIso ((Adjunction.ofIsLeftAdjoint Φ).unit : 𝟭 D ⟶ Φ ⋙ Φ.rightAdjoint) :=
  inferInstance

/-- The chart clause of the definition: `SingSupp(F) ∩ Sing(Z)_{U_α} = SingSupp(F|_{U_α})` for
every atlas and every chart. Catches data without compatibility of the affine supports (false
there: two affine opens on one point with disagreeing supports) and an intersection-glued
`SingSupp`.
Catalogue: rt-def-singular-support-indcoh-y-non-affine-quasi-smooth-z. -/
theorem singSupp_inter_range {𝒞 : Type u₁} [Category.{v} 𝒞] {Sing : Type}
    {D : SingularSupportData 𝒞 Sing} (A : SingularSupportAtlas D) (F : 𝒞) (α : A.ι) :
    A.singSupp F ∩ Set.range (D.incl (A.chart α)) =
      D.incl (A.chart α) '' D.singSuppLocal (A.chart α) ((D.restrict (A.chart α)).obj F) := by
  ext s
  constructor
  · rintro ⟨hs, x, rfl⟩
    obtain ⟨β, y, hy, hyx⟩ := Set.mem_iUnion.1 hs
    exact ⟨x, (D.singSuppLocal_compat F _ _ y x hyx).1 hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Set.mem_iUnion.2 ⟨α, x, hx, rfl⟩, x, rfl⟩

/-- Characterisation: `F ∈ IndCoh_Y(Z)` iff `SingSupp(F) ⊆ Y`, for every atlas. Catches a
chartwise condition on some chart only, and an intersection-glued `SingSupp`.
Catalogue: rt-def-singular-support-indcoh-y-non-affine-quasi-smooth-z. -/
theorem indCohWithSupport_iff {𝒞 : Type u₁} [Category.{v} 𝒞] {Sing : Type}
    {D : SingularSupportData 𝒞 Sing} (A : SingularSupportAtlas D) (Y : Set Sing) (F : 𝒞) :
    A.indCohWithSupport Y F ↔ A.singSupp F ⊆ Y := by
  simp only [SingularSupportAtlas.indCohWithSupport, SingularSupportAtlas.singSupp,
    Set.iUnion_subset_iff, Set.image_subset_iff]

/-- Independence of the cover (Cor. 4.5.7): two atlases of the same data of `Z` give the same
`SingSupp(F)`. Catches affine supports carried by the atlas instead of by `Z` (then two atlases
with the same charts can disagree), and a `SingSupp` read off one chart only.
Catalogue: rt-def-singular-support-indcoh-y-non-affine-quasi-smooth-z. -/
theorem singSupp_cover_independent {𝒞 : Type u₁} [Category.{v} 𝒞] {Sing : Type}
    {D : SingularSupportData 𝒞 Sing} (A A' : SingularSupportAtlas D) (F : 𝒞) :
    A.singSupp F = A'.singSupp F := by
  have key : ∀ B B' : SingularSupportAtlas D, B.singSupp F ⊆ B'.singSupp F := by
    intro B B' s hs
    obtain ⟨α, x, hx, rfl⟩ := Set.mem_iUnion.1 hs
    obtain ⟨β, y, hy⟩ := B'.covers (D.incl (B.chart α) x)
    exact Set.mem_iUnion.2 ⟨β, y, (D.singSuppLocal_compat F _ _ x y hy.symm).1 hx, hy⟩
  exact (key A A').antisymm (key A' A)

/-- Independence of the cover (Cor. 4.5.7): two atlases of the same data of `Z` give the same
`IndCoh_Y(Z)`. Catches affine supports carried by the atlas instead of by `Z`.
Catalogue: rt-def-singular-support-indcoh-y-non-affine-quasi-smooth-z. -/
theorem indCohWithSupport_cover_independent {𝒞 : Type u₁} [Category.{v} 𝒞] {Sing : Type}
    {D : SingularSupportData 𝒞 Sing} (A A' : SingularSupportAtlas D) (Y : Set Sing) (F : 𝒞) :
    A.indCohWithSupport Y F ↔ A'.indCohWithSupport Y F := by
  rw [indCohWithSupport_iff, indCohWithSupport_iff, singSupp_cover_independent A A']

/-- Two affine opens over `Sing(Z) = {false, true}`, each a point; the affine singular support
is empty on `false`, full on `true`. -/
def twoChartData : SingularSupportData (Discrete PUnit.{1}) Bool where
  Aff := Bool
  SingLocal _ := PUnit.{1}
  incl U _ := U
  incl_injective _ _ _ _ := rfl
  localCat _ := Cat.of (Discrete PUnit.{1})
  restrict _ := 𝟭 _
  singSuppLocal U _ := {_x | U = true}
  singSuppLocal_compat _ U V _ _ h := by
    obtain rfl : U = V := h
    exact Iff.rfl

/-- The atlas of `twoChartData` by both of its affine opens. -/
def twoChartAtlas : SingularSupportAtlas twoChartData where
  ι := Bool
  chart := id
  covers s := ⟨s, PUnit.unit, rfl⟩

/-- `SingSupp(F) = {true}` in the two-chart atlas. Catches gluing by the intersection of
the chart supports (which gives `∅`) instead of the union.
Catalogue: rt-def-singular-support-indcoh-y-non-affine-quasi-smooth-z. -/
theorem twoChart_singSupp : twoChartAtlas.singSupp ⟨PUnit.unit⟩ = {true} := by
  ext s
  constructor
  · intro hs
    obtain ⟨α, hα⟩ := Set.mem_iUnion.1 hs
    obtain ⟨x, hx, rfl⟩ := hα
    exact hx
  · rintro rfl
    exact Set.mem_iUnion.2 ⟨true, PUnit.unit, rfl, rfl⟩

/-- Non-instance: in the two-chart atlas `F ∉ IndCoh_∅(Z)`, chart `true` has nonempty support.
Catches the condition on some chart (chart `false` satisfies it) instead of every chart.
Catalogue: rt-def-singular-support-indcoh-y-non-affine-quasi-smooth-z. -/
theorem twoChart_not_mem_empty : ¬ twoChartAtlas.indCohWithSupport ∅ ⟨PUnit.unit⟩ :=
  fun h => h true (show PUnit.unit ∈ {_x : PUnit.{1} | true = true} from rfl)

/-- The two charts `A¹ → P¹_ℚ` on `ℚ`-points: chart `false` is `x ↦ [x : 1]`, chart `true` is
`y ↦ [1 : y]`, i.e. `0 ↦ ∞` and `y ↦ y⁻¹` for `y ≠ 0` (`none` is `∞`). -/
def p1Chart : Bool → ℚ → Option ℚ
  | false, x => some x
  | true, y => if y = 0 then none else some y⁻¹

/-- The charts are injective (`y ↦ y⁻¹` on `y ≠ 0`, `0 ↦ ∞`). -/
theorem p1Chart_injective (α : Bool) : Function.Injective (p1Chart α) := by
  intro x y h
  cases α with
  | false => exact Option.some_injective _ h
  | true =>
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      simp only [p1Chart, hx, hy, if_true, if_false, reduceCtorEq, Option.some.injEq,
        inv_inj] at h ⊢
    all_goals exact h

/-- The singular support data of the smooth (so quasi-smooth) non-affine curve `Z = P¹_ℚ`, on
its two standard affine opens `U_false = P¹ ∖ {∞}`, `U_true = P¹ ∖ {0}` (the only affine opens
recorded), recorded on `ℚ`-points: `Sing(Z) = Z` (the zero section, `H¹(T_Z) = 0` for smooth `Z`),
here `P¹(ℚ) = Option ℚ`, and `Sing(U) = A¹(ℚ) = ℚ`. `𝒞` is the full subcategory of
`IndCoh(P¹) = QCoh(P¹)` (abelian heart) of direct sums `⊕_s i_{s,*} V_s` of skyscrapers at
`ℚ`-points, which is `∏_{s ∈ P¹(ℚ)} Vect_ℚ`; `j_U^*` keeps the skyscrapers at points of `U`
and `SingSupp` on the smooth `U` is the support `{x | V_x ≠ 0}`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §4.5.11, p. 39. -/
def p1Data : SingularSupportData (Option ℚ → ModuleCat.{0} ℚ) (Option ℚ) where
  Aff := Bool
  SingLocal _ := ℚ
  incl := p1Chart
  incl_injective := p1Chart_injective
  localCat _ := Cat.of (ℚ → ModuleCat.{0} ℚ)
  restrict U := Pi.comap (fun _ => ModuleCat.{0} ℚ) (p1Chart U)
  singSuppLocal _ G := {x | ¬ IsZero (G x)}
  singSuppLocal_compat F U V x y h := by
    change ¬ IsZero (F (p1Chart U x)) ↔ ¬ IsZero (F (p1Chart V y))
    rw [h]

/-- The atlas of `Z = P¹_ℚ` by the two affine lines `U_false`, `U_true` meeting in `G_m`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §4.5.11, p. 39. -/
def p1Atlas : SingularSupportAtlas p1Data where
  ι := Bool
  chart := id
  covers
    | none => ⟨(true : Bool), (0 : ℚ),
        show (if (0 : ℚ) = 0 then none else some (0 : ℚ)⁻¹) = none from if_pos rfl⟩
    | some x => ⟨(false : Bool), x, rfl⟩

/-- In the `P¹` model, `SingSupp(F)` is the support of `F`, glued from both charts. -/
theorem p1Atlas_singSupp (F : Option ℚ → ModuleCat.{0} ℚ) :
    p1Atlas.singSupp F = {s | ¬ IsZero (F s)} := by
  ext s
  constructor
  · rintro hs
    obtain ⟨α, x, hx, rfl⟩ := Set.mem_iUnion.1 hs
    exact hx
  · intro hs
    obtain ⟨α, x, rfl⟩ := p1Atlas.covers s
    exact Set.mem_iUnion.2 ⟨α, x, hs, rfl⟩

/-- The skyscraper `i_{s,*} ℚ` at a `ℚ`-point `s` of `P¹`. -/
def skyscraper (s : Option ℚ) : Option ℚ → ModuleCat.{0} ℚ :=
  fun t => if t = s then ModuleCat.of ℚ ℚ else ModuleCat.of ℚ PUnit

/-- In the `P¹` model `SingSupp(i_{∞,*} ℚ) = {∞}`; `∞` lies only in the chart
`U_true` (at `y = 0`). Catches gluing by the intersection of the chart supports (`∅`: `∞ ∉ U_false`)
and a `SingSupp` read off one chart only.
Catalogue: rt-def-singular-support-indcoh-y-non-affine-quasi-smooth-z. -/
theorem p1Atlas_singSupp_skyscraper_infty : p1Atlas.singSupp (skyscraper none) = {none} := by
  rw [p1Atlas_singSupp]
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, skyscraper]
  by_cases hs : s = none
  · simp only [hs, if_true, not_isZero_rat, not_false_eq_true]
  · simp only [hs, if_false, not_not, iff_false]
    exact ModuleCat.isZero_of_subsingleton _

/-- `i_{s,*} ℚ` vanishes at `t ≠ s`. -/
theorem skyscraper_isZero {s t : Option ℚ} (h : t ≠ s) : IsZero (skyscraper s t) := by
  rw [skyscraper, if_neg h]
  exact ModuleCat.isZero_of_subsingleton _

/-- `y = 1` in the chart `U_true` is the point `1 ∈ P¹`. -/
theorem p1Chart_true_one : p1Chart true 1 = some 1 := by
  simp only [p1Chart, one_ne_zero, if_false, inv_one]

/-- In the `P¹` model the chart clause at the overlap point `1 ∈ G_m`: `i_{1,*} ℚ` restricted to
`U_true` has support `{1}` (`y = 1⁻¹`), whose image is `SingSupp ∩ U_true = {1}`. Catches local
supports that disagree on the overlap.
Catalogue: rt-def-singular-support-indcoh-y-non-affine-quasi-smooth-z. -/
theorem p1Atlas_singSupp_skyscraper_one :
    p1Atlas.singSupp (skyscraper (some 1)) ∩ Set.range (p1Data.incl (p1Atlas.chart true)) =
      {some 1} := by
  refine (singSupp_inter_range p1Atlas (skyscraper (some 1)) true).trans ?_
  ext s
  constructor
  · rintro ⟨y, hy, rfl⟩
    by_contra hne
    exact hy (skyscraper_isZero hne)
  · rintro rfl
    refine ⟨(1 : ℚ), ?_, p1Chart_true_one⟩
    change ¬ IsZero (skyscraper (some 1) (p1Chart true 1))
    rw [p1Chart_true_one, skyscraper, if_pos rfl]
    exact not_isZero_rat

/-- The identity fibre functors on `ℤ`-modules at the two points of `Bool`. -/
abbrev idFib : Bool → (ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ) := fun _ => 𝟭 _

/-- Non-instance: `ℤ` is not supported on `∅`, its fibres are nonzero. Catches the vanishing
condition imposed on `R` instead of off `R`.
Catalogue: rt-con-restricted-support-subcategory-qcoh-restr-inclusion. -/
theorem int_not_fibreSupportedOn_empty : ¬ fibreSupportedOn idFib ∅ (ModuleCat.of ℤ ℤ) :=
  fun h => not_isZero_int (h true fun h' => h')

/-- Degenerate case: every object is supported on the whole space `R = P`. Catches the vanishing
condition imposed on `R` instead of off `R`.
Catalogue: rt-con-restricted-support-subcategory-qcoh-restr-inclusion. -/
theorem int_fibreSupportedOn_univ : fibreSupportedOn idFib Set.univ (ModuleCat.of ℤ ℤ) :=
  fun σ hσ => (hσ (Set.mem_univ σ)).elim

end AlgebraicGeometry.DisjointLocusSanity

