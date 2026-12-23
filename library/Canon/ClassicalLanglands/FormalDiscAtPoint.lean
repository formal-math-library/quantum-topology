import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.NonUnitalSubsemiring.Basic
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors

/-!
# The formal disc at a rational point of a curve

Let `X` be a scheme over a field `k`, let `x` be a `k`-point of `X` and let `t` be a uniformiser
at `x`: a nonzerodivisor of the local ring at `x` that generates the maximal ideal.  Every germ
`f` has one expansion `f₀ + f₁ t + f₂ t² + ⋯` with coefficients in `k`, and the resulting
homomorphism from the local ring to `k⟦t⟧` gives the map from the disc `Spec k⟦t⟧` to `X`.

## Main definitions

* `AlgHom.expansionAt`: the expansion of the elements of an augmented algebra in powers of a
  generator of the augmentation ideal.
* `AlgebraicGeometry.IsUniformizerAt`: the uniformisers at a rational point.
* `AlgebraicGeometry.discMap`, `AlgebraicGeometry.discMapOver`: the map `Spec R⟦t⟧ → X × Spec R`
  that sends the disc at `x` to `X`.
-/

noncomputable section

universe u

open CategoryTheory PowerSeries IsLocalRing
open scoped PowerSeries

namespace AlgHom

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- The quotient of `f - ε f` by the generator `t` of the augmentation ideal. -/
def divAt (ε : A →ₐ[k] k) (t : A) (hε : RingHom.ker ε = Ideal.span {t}) (f : A) : A :=
  (Ideal.mem_span_singleton'.1 (show f - algebraMap k A (ε f) ∈ Ideal.span {t} by
    rw [← hε, RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, sub_self])).choose

variable (ε : A →ₐ[k] k) (t : A) (hε : RingHom.ker ε = Ideal.span {t})

theorem divAt_mul (f : A) : divAt ε t hε f * t = f - algebraMap k A (ε f) :=
  (Ideal.mem_span_singleton'.1 (show f - algebraMap k A (ε f) ∈ Ideal.span {t} by
    rw [← hε, RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, sub_self])).choose_spec

variable (ht : t ∈ nonZeroDivisors A)

include ht in
theorem eq_divAt {f g : A} (h : g * t = f - algebraMap k A (ε f)) : divAt ε t hε f = g :=
  mul_cancel_right_mem_nonZeroDivisors ht |>.1 ((divAt_mul ε t hε f).trans h.symm)

/-- The coefficients of the expansion: the constant term of the iterated quotients. -/
def expansionCoeff : ℕ → A → k
  | 0, f => ε f
  | n + 1, f => expansionCoeff n (divAt ε t hε f)

include ht in
theorem expansionCoeff_add (n : ℕ) (f g : A) :
    expansionCoeff ε t hε n (f + g) = expansionCoeff ε t hε n f + expansionCoeff ε t hε n g := by
  induction n generalizing f g with
  | zero => exact map_add ε f g
  | succ n ih =>
    simp only [expansionCoeff]
    rw [eq_divAt ε t hε ht (g := divAt ε t hε f + divAt ε t hε g) (by
      rw [add_mul, divAt_mul, divAt_mul, map_add, map_add]; ring), ih]

include ht in
theorem expansionCoeff_algebraMap (n : ℕ) (c : k) :
    expansionCoeff ε t hε n (algebraMap k A c) = PowerSeries.coeff n (PowerSeries.C c) := by
  induction n generalizing c with
  | zero => simp [expansionCoeff]
  | succ n ih =>
    simp only [expansionCoeff]
    rw [eq_divAt ε t hε ht (g := algebraMap k A 0) (by simp), ih]
    simp

/-- The expansion as a power series. -/
def expansionSeries (f : A) : k⟦X⟧ :=
  PowerSeries.mk fun n => expansionCoeff ε t hε n f

theorem expansionSeries_eq (f : A) : expansionSeries ε t hε f =
    C (ε f) + X * expansionSeries ε t hε (divAt ε t hε f) := by
  ext (_ | n) <;> simp [expansionSeries, expansionCoeff, coeff_succ_X_mul]

include ht in
theorem coeff_expansionSeries_mul (n : ℕ) (f g : A) :
    coeff n (expansionSeries ε t hε (f * g)) =
      coeff n (expansionSeries ε t hε f * expansionSeries ε t hε g) := by
  induction n generalizing f g with
  | zero => simp [expansionSeries, expansionCoeff, coeff_mul]
  | succ n ih =>
    have hq : divAt ε t hε (f * g) =
        divAt ε t hε f * g + algebraMap k A (ε f) * divAt ε t hε g := by
      refine eq_divAt ε t hε ht ?_
      rw [map_mul, map_mul, add_mul, mul_assoc (algebraMap k A (ε f)), divAt_mul,
        mul_right_comm, divAt_mul]
      ring
    have hC : expansionSeries ε t hε (algebraMap k A (ε f)) = C (ε f) := by
      ext m
      simp [expansionSeries, expansionCoeff_algebraMap ε t hε ht]
    rw [show coeff (n + 1) (expansionSeries ε t hε (f * g)) =
      coeff n (expansionSeries ε t hε (divAt ε t hε (f * g))) by
        simp [expansionSeries, expansionCoeff]]
    rw [hq, expansionSeries_eq ε t hε f, add_mul, map_add, mul_assoc, coeff_succ_X_mul,
      coeff_C_mul, show coeff (n + 1) (expansionSeries ε t hε g) =
        coeff n (expansionSeries ε t hε (divAt ε t hε g)) by
          simp [expansionSeries, expansionCoeff]]
    simp only [expansionSeries, coeff_mk, expansionCoeff_add ε t hε ht]
    rw [add_comm]
    congr 1
    · have h := ih (algebraMap k A (ε f)) (divAt ε t hε g)
      rw [hC, coeff_C_mul] at h
      simpa [expansionSeries] using h
    · simpa [expansionSeries] using ih (divAt ε t hε f) g

/-- **Expansion in powers of `t`**: for an augmented `k`-algebra `ε : A → k` whose augmentation
ideal is generated by a nonzerodivisor `t`, the homomorphism `A → k⟦T⟧` of `k`-algebras with
`t ↦ T` and constant term `ε`; it sends `f` to `∑ cₙ Tⁿ`, where `f ≡ c₀ + ⋯ + cₙ tⁿ`
modulo `tⁿ⁺¹`. -/
def expansionAt : A →ₐ[k] k⟦X⟧ where
  toFun := expansionSeries ε t hε
  map_one' := by
    ext n
    simpa [expansionSeries] using expansionCoeff_algebraMap ε t hε ht n 1
  map_mul' f g := PowerSeries.ext fun n => coeff_expansionSeries_mul ε t hε ht n f g
  map_zero' := by
    ext n
    simpa [expansionSeries] using expansionCoeff_algebraMap ε t hε ht n 0
  map_add' f g := PowerSeries.ext fun n => by
    simp [expansionSeries, expansionCoeff_add ε t hε ht]
  commutes' c := by
    ext n
    simp [expansionSeries, expansionCoeff_algebraMap ε t hε ht]

end AlgHom

namespace AlgebraicGeometry

/-- The disc `D_R = Spec R⟦t⟧` with parameters in the `k`-algebra `R`, as a scheme over `k`. -/
abbrev discOver (k : Type u) [CommRing k] (R : Type u) [CommRing R] [Algebra k R] :
    Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R⟦X⟧)))

/-- The punctured disc `D*_R = Spec R((t))` with parameters in `R`, as a scheme over `k`.  The base
`k` may be any commutative ring; the source has a field.

See more: zhu-intro-affine-grassmannians p.7 -/
abbrev puncturedDiscOver (k : Type u) [CommRing k] (R : Type u) [CommRing R] [Algebra k R] :
    Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentSeries R))))

/-- The inclusion of the punctured disc in the disc, given by `R⟦t⟧ ⊆ R((t))`. -/
def puncturedDiscInclusion (k : Type u) [CommRing k] (R : Type u) [CommRing R] [Algebra k R] :
    puncturedDiscOver k R ⟶ discOver k R :=
  Over.homMk (Spec.map (CommRingCat.ofHom (LaurentSeries.ofPowerSeriesAlgHom k R).toRingHom)) (by
    change _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2)

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)

/-- The point of the underlying space at a rational point `x`: the image of the point of `Spec k`. -/
abbrev ratPointImage : X.left :=
  x.left (closedPoint k)

/-- The structure map from `k` to the local ring at a point of a `k`-scheme. -/
def constantsToStalk (X : Over (Spec (CommRingCat.of k))) (p : X.left) :
    CommRingCat.of k ⟶ X.left.presheaf.stalk p :=
  (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appTop ≫ X.left.presheaf.germ ⊤ p trivial

theorem fromSpecStalk_hom (X : Over (Spec (CommRingCat.of k))) (p : X.left) :
    X.left.fromSpecStalk p ≫ X.hom = Spec.map (constantsToStalk X p) := by
  rw [constantsToStalk, Spec.map_comp, Spec.map_comp, ← Scheme.fromSpecStalk_toSpecΓ,
    Category.assoc, Category.assoc, ← Category.assoc X.left.toSpecΓ,
    ← Scheme.toSpecΓ_naturality, ← SpecMap_ΓSpecIso_hom]
  simp

theorem constantsToStalk_stalkClosedPointTo :
    constantsToStalk X (ratPointImage x) ≫ Scheme.stalkClosedPointTo x.left = 𝟙 _ := by
  apply Spec.map_injective
  rw [Spec.map_comp, ← fromSpecStalk_hom, Scheme.Spec_stalkClosedPointTo_fromSpecStalk_assoc,
    Spec.map_id]
  exact Over.w x

/-- A **uniformiser** at the rational point `x` of a curve `X` over `k`: an element of the local
ring at `x` that is no zero divisor and generates the maximal ideal.  It is taken in the local ring
itself, where the source chooses one in the completed local ring.

See more: zhu-intro-affine-grassmannians p.7
Convention: defined at a rational point of any scheme over `k`; at a point of a smooth curve these are the generators of the maximal ideal of the discrete valuation ring. -/
structure IsUniformizerAt (t : X.left.presheaf.stalk (ratPointImage x)) : Prop where
  /-- The element generates the maximal ideal. -/
  span_eq : Ideal.span {t} = maximalIdeal (X.left.presheaf.stalk (ratPointImage x))
  /-- The element is no zero divisor. -/
  regular : t ∈ nonZeroDivisors (X.left.presheaf.stalk (ratPointImage x))

variable {x} {t : X.left.presheaf.stalk (ratPointImage x)}

/-- The expansion in powers of a uniformiser, as a ring homomorphism from the local ring. -/
def IsUniformizerAt.expansion (ht : IsUniformizerAt x t) :
    X.left.presheaf.stalk (ratPointImage x) →+* k⟦X⟧ :=
  letI := (constantsToStalk X (ratPointImage x)).hom.toAlgebra
  let ε : X.left.presheaf.stalk (ratPointImage x) →ₐ[k] k :=
    { (Scheme.stalkClosedPointTo x.left).hom with
      commutes' := fun c =>
        congrArg (fun φ : CommRingCat.of k ⟶ CommRingCat.of k => φ.hom c)
          (constantsToStalk_stalkClosedPointTo x) }
  (AlgHom.expansionAt ε t
    ((IsLocalRing.eq_maximalIdeal
      (RingHom.ker_isMaximal_of_surjective ε fun c => ⟨algebraMap k _ c, ε.commutes c⟩)).trans
        ht.span_eq.symm) ht.regular).toRingHom

theorem IsUniformizerAt.constantsToStalk_comp_expansion (ht : IsUniformizerAt x t) :
    constantsToStalk X (ratPointImage x) ≫ CommRingCat.ofHom ht.expansion =
      CommRingCat.ofHom (algebraMap k k⟦X⟧) := by
  ext c : 2
  let := (constantsToStalk X (ratPointImage x)).hom.toAlgebra
  exact AlgHom.commutes (AlgHom.expansionAt (k := k) _ t _ ht.regular) c

/-- The **disc at a rational point**: for a uniformiser `t` at `x`, the map
`D = Spec k⟦t⟧ → X` over `k` given by expanding germs at `x` in powers of `t`.

See more: zhu-intro-affine-grassmannians p.7
Convention: the completed local ring at `x` is identified with `k⟦t⟧` by the uniformiser. -/
def discMap (ht : IsUniformizerAt x t) :
    discOver k k ⟶ X :=
  Over.homMk (Spec.map (CommRingCat.ofHom ht.expansion) ≫ X.left.fromSpecStalk (ratPointImage x))
    (by
      rw [Category.assoc, fromSpecStalk_hom, ← Spec.map_comp]
      exact congrArg Spec.map ht.constantsToStalk_comp_expansion)

open MonoidalCategory CartesianMonoidalCategory

/-- The **family of discs at a rational point**: for a uniformiser `t` at `x` and a commutative
`k`-algebra `R`, the map `D_R = Spec R⟦t⟧ → X ×_k Spec R` over `k` whose components are the
disc at `x` and the projection to the parameters.  Here `X` is any scheme over the field `k` and `x`
a rational point with a uniformiser; the source has a smooth curve.

See more: zhu-intro-affine-grassmannians p.7 -/
def discMapOver (ht : IsUniformizerAt x t) (R : Type u) [CommRing R] [Algebra k R] :
    discOver k R ⟶
      X ⊗ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))) :=
  CartesianMonoidalCategory.lift
    (Over.homMk (V := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k⟦X⟧))))
      (Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap k R))))
      (by
        change _ ≫ Spec.map _ = Spec.map _
        rw [← Spec.map_comp]
        congr 1) ≫ discMap ht)
    (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R R⟦X⟧)))
      (by
        change _ ≫ Spec.map _ = Spec.map _
        rw [← Spec.map_comp]
        congr 1
        ext c : 2
        simp [PowerSeries.algebraMap_apply]))

theorem IsUniformizerAt.expansion_self (ht : IsUniformizerAt x t) :
    ht.expansion t = PowerSeries.X := by
  ext n
  let := (constantsToStalk X (ratPointImage x)).hom.toAlgebra
  have h0 : (Scheme.stalkClosedPointTo x.left).hom t = 0 := by
    by_contra h
    have : IsLocalHom (Scheme.stalkClosedPointTo x.left).hom :=
      Scheme.isLocalHom_stalkClosedPointTo' (R := k) x.left
    exact (IsLocalRing.mem_maximalIdeal _).1 (ht.span_eq ▸ Ideal.mem_span_singleton_self t)
      (isUnit_of_map_unit (Scheme.stalkClosedPointTo x.left).hom t (isUnit_iff_ne_zero.2 h))
  rw [IsUniformizerAt.expansion]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  change PowerSeries.coeff n (AlgHom.expansionSeries _ t _ t) = _
  rw [AlgHom.expansionSeries, PowerSeries.coeff_mk]
  rcases n with _ | n
  · simpa [AlgHom.expansionCoeff] using h0
  · rw [AlgHom.expansionCoeff, AlgHom.eq_divAt _ t _ ht.regular (g := algebraMap k _ 1)
      (by simp [h0]), AlgHom.expansionCoeff_algebraMap _ t _ ht.regular]
    simp [PowerSeries.coeff_X]

variable (x) in
/-- A rational point of a separated scheme is closed. -/
theorem isClosed_singleton_ratPointImage [IsSeparated X.hom] :
    IsClosed ({ratPointImage x} : Set X.left) := by
  have : IsClosedImmersion (x.left ≫ X.hom) := by
    rw [Over.w x]
    exact inferInstanceAs (IsClosedImmersion (𝟙 (Spec (CommRingCat.of k))))
  have := IsClosedImmersion.of_comp x.left X.hom
  have h : Set.range x.left = {ratPointImage x} := Set.eq_singleton_iff_unique_mem.2
    ⟨⟨_, rfl⟩, fun _ ⟨p, hp⟩ => hp.symm.trans (congrArg x.left (@Subsingleton.elim (PrimeSpectrum k) _ p _))⟩
  exact h ▸ x.left.isClosedEmbedding.isClosed_range

variable (x) in
/-- The open subscheme `(X ∖ x) ×_k S` of `X ×_k S`: the complement of `x × S`, for a rational point
`x` of any separated scheme `X`; the source has a closed point of a smooth curve.

See more: zhu-intro-affine-grassmannians p.7 -/
def punctureAt [IsSeparated X.hom] (S : Over (Spec (CommRingCat.of k))) : (X ⊗ S).left.Opens :=
  (fst X S).left ⁻¹ᵁ ⟨{ratPointImage x}ᶜ, (isClosed_singleton_ratPointImage x).isOpen_compl⟩

variable (R : Type u) [CommRing R] [Algebra k R]

theorem range_puncturedDiscInclusion_discMapOver (ht : IsUniformizerAt x t)
    [IsSeparated X.hom] :
    Set.range (puncturedDiscInclusion k R ≫ discMapOver ht R).left ⊆
      punctureAt x (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))) := by
  rintro _ ⟨q, rfl⟩ hq
  let φ : X.left.presheaf.stalk (ratPointImage x) ⟶ CommRingCat.of (LaurentSeries R) :=
    CommRingCat.ofHom (((LaurentSeries.ofPowerSeriesAlgHom k R).toRingHom.comp
      (PowerSeries.map (algebraMap k R))).comp ht.expansion)
  have hcomp : (puncturedDiscInclusion k R ≫ discMapOver ht R ≫ fst _ _).left =
      Spec.map φ ≫ X.left.fromSpecStalk (ratPointImage x) := by
    rw [discMapOver, CartesianMonoidalCategory.lift_fst]
    simp only [Over.comp_left, discMap, puncturedDiscInclusion, Over.homMk_left]
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    rfl
  have hq' : X.left.fromSpecStalk (ratPointImage x) (Spec.map φ q) = ratPointImage x := by
    have h := congrArg (fun f : _ ⟶ X.left => f q) hcomp
    exact h.symm.trans hq
  have hp : Spec.map φ q = closedPoint _ := (X.left.fromSpecStalk _).isEmbedding.injective
    (hq'.trans Scheme.fromSpecStalk_closedPoint.symm)
  have hmem : φ.hom t ∈ q.asIdeal := by
    have h : t ∈ (closedPoint (X.left.presheaf.stalk (ratPointImage x))).asIdeal :=
      show t ∈ maximalIdeal _ from ht.span_eq ▸ Ideal.mem_span_singleton_self t
    rw [← hp] at h
    exact h
  refine q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem ?_)
  refine IsUnit.of_mul_eq_one (HahnSeries.single (-1 : ℤ) (1 : R)) ?_
  change HahnSeries.ofPowerSeries ℤ R (PowerSeries.map (algebraMap k R) (ht.expansion t)) * _ = 1
  rw [ht.expansion_self, PowerSeries.map_X, HahnSeries.ofPowerSeries_X,
    HahnSeries.single_mul_single]
  simp

/-- The **family of punctured discs at a rational point**: the disc map carries `D*_R` into the
complement `(X ∖ x) ×_k Spec R`.  Here `X` is any separated scheme over the field `k`; the source
has a smooth curve.

See more: zhu-intro-affine-grassmannians p.7 -/
def puncturedDiscMapOver (ht : IsUniformizerAt x t) [IsSeparated X.hom] :
    puncturedDiscOver k R ⟶
      Over.mk ((punctureAt x (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R))))).ι ≫
        (X ⊗ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))).hom) :=
  Over.homMk (IsOpenImmersion.lift (punctureAt x _).ι
      (puncturedDiscInclusion k R ≫ discMapOver ht R).left
      (by simpa using range_puncturedDiscInclusion_discMapOver R ht))
    (by
      change _ ≫ _ ≫ _ = _
      rw [IsOpenImmersion.lift_fac_assoc]
      exact Over.w (puncturedDiscInclusion k R ≫ discMapOver ht R))

end AlgebraicGeometry
