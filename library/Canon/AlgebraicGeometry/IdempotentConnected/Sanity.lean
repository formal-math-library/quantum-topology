/-
Tests of connected affine group schemes, in terms of idempotent functions.
-/
import Canon.AlgebraicGeometry.IdempotentConnected
import Canon.AlgebraicGeometry.Group.Affine.Basic
import Canon.Lemmas.AffineGroupScheme.Connected
import Canon.Lemmas.AffineGroupScheme.Examples
import Canon.Lemmas.AffineGroupScheme.Smoothness
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.ZMod.Basic

/-!
# Tests of connected affine group schemes, in terms of idempotent functions

## Affine schemes

* The source's notion: `Spec R` is connected in the sense of idempotents exactly when `0` and `1`
  are the only idempotents of `R`.
* Link with topology: an affine scheme is connected in the sense of idempotents exactly when its
  underlying space is preconnected, that is, connected or empty; for a nonzero ring `R`, exactly
  when `Spec R` is a connected space.
* Examples: the spectrum of a domain, such as `Spec ℤ`, `Spec ℤ[x]` and `Spec ℚ[t, t⁻¹]`; the
  spectrum of the zero ring; the spectrum of `𝔽₂[ε]`, the ring of functions of the infinitesimal
  group schemes `α₂` and `μ₂` over `𝔽₂`.
* Non-examples: the spectra of `ℚ × ℚ` and of the group algebra `ℚ[ℤ/2]`.

## Affine group schemes

* The representing algebra that is chosen plays no role: a group scheme represented by the
  algebra `A` is connected exactly when `0` and `1` are the only idempotents of `A`.
* Link with `AlgebraicGeometry.AffineGroupScheme.IsConnected`, which asks for a connected
  topological space: the two agree over every nonzero ring `k`, and differ over the zero ring.
* Examples: the additive group over a domain, the multiplicative group over a field, the group
  `μ₂` over a field of characteristic `2`, the trivial group over the zero ring and over the ring
  of the pairs of integers of the same parity, whose spectrum is not irreducible.
* Non-examples: the group `μ₂` over a field of characteristic other than `2`, and the trivial
  group over `ℚ × ℚ`.
-/

namespace IdempotentConnectedSanity

open AlgebraicGeometry CategoryTheory

universe u

/-! ### Affine schemes -/

/-- The source's notion: the affine scheme `Spec R` is connected in the sense of idempotents
exactly when `0` and `1` are the only idempotents of the ring `R`. -/
theorem hasTrivialIdempotents_Spec_iff (R : CommRingCat.{u}) :
    (Spec R).HasTrivialIdempotents ↔ ∀ e : R, e * e = e → e = 0 ∨ e = 1 := by
  let φ : Γ(Spec R, ⊤) ≃+* R := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  constructor
  · intro h e he
    rcases h (φ.symm e) (by rw [← map_mul, he]) with h0 | h1
    · left; simpa using congrArg φ h0
    · right; simpa using congrArg φ h1
  · intro h e he
    rcases h (φ e) (by rw [← map_mul, he]) with h0 | h1
    · left; exact φ.injective (by simpa using h0)
    · right; exact φ.injective (by simpa using h1)

/-- In a commutative ring, `0` and `1` are the only idempotents exactly when the prime spectrum
is a preconnected space. -/
theorem forall_idempotent_iff_preconnectedSpace (R : Type u) [CommRing R] :
    (∀ e : R, e * e = e → e = 0 ∨ e = 1) ↔ PreconnectedSpace (PrimeSpectrum R) := by
  rw [preconnectedSpace_iff_clopen]
  constructor
  · intro h s hs
    obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hs
    rcases h e he with rfl | rfl
    · left; simp
    · right; simp
  · intro h e he
    have hmul : PrimeSpectrum.basicOpen e ⊓ PrimeSpectrum.basicOpen (1 - e) = ⊥ := by
      rw [← PrimeSpectrum.basicOpen_mul, mul_sub, mul_one, he, sub_self,
        PrimeSpectrum.basicOpen_zero]
    have he' : IsIdempotentElem (1 - e) := IsIdempotentElem.one_sub he
    rcases h _ (PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩) with h0 | h1
    · left
      refine IsIdempotentElem.eq_zero_of_isNilpotent he ?_
      rw [← PrimeSpectrum.basicOpen_eq_bot_iff]
      exact TopologicalSpace.Opens.ext h0
    · right
      have htop : PrimeSpectrum.basicOpen e = ⊤ := TopologicalSpace.Opens.ext h1
      rw [htop, top_inf_eq, PrimeSpectrum.basicOpen_eq_bot_iff] at hmul
      exact (sub_eq_zero.mp (IsIdempotentElem.eq_zero_of_isNilpotent he' hmul)).symm

/-- Link with topology: an affine scheme is connected in the sense of idempotents exactly when
its underlying topological space is preconnected, that is, connected or empty. -/
theorem hasTrivialIdempotents_iff_preconnectedSpace (X : Scheme.{u}) [IsAffine X] :
    X.HasTrivialIdempotents ↔ PreconnectedSpace X := by
  have h : X.HasTrivialIdempotents ↔ PreconnectedSpace (PrimeSpectrum Γ(X, ⊤)) :=
    forall_idempotent_iff_preconnectedSpace Γ(X, ⊤)
  rw [h]
  let f : X ≃ₜ PrimeSpectrum Γ(X, ⊤) := Scheme.homeoOfIso X.isoSpec
  exact ⟨fun _ => f.symm.surjective.denseRange.preconnectedSpace f.symm.continuous,
    fun _ => f.surjective.denseRange.preconnectedSpace f.continuous⟩

/-- Link with topology: for a nonzero ring `R`, the scheme `Spec R` is connected in the sense of
idempotents exactly when it is a connected topological space. -/
theorem hasTrivialIdempotents_Spec_iff_connectedSpace (R : CommRingCat.{u}) [Nontrivial R] :
    (Spec R).HasTrivialIdempotents ↔ ConnectedSpace (Spec R) := by
  rw [hasTrivialIdempotents_iff_preconnectedSpace]
  exact ⟨fun h => { h with toNonempty := inferInstanceAs (Nonempty (PrimeSpectrum R)) },
    fun h => h.toPreconnectedSpace⟩

/-- The spectrum of a domain is connected in the sense of idempotents. -/
theorem hasTrivialIdempotents_Spec_of_isDomain (R : CommRingCat.{u}) [IsDomain R] :
    (Spec R).HasTrivialIdempotents := by
  rw [hasTrivialIdempotents_Spec_iff]
  intro e he
  have h : e * (e - 1) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  rcases mul_eq_zero.mp h with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- `Spec ℤ` is connected in the sense of idempotents. -/
theorem hasTrivialIdempotents_Spec_int : (Spec (.of ℤ)).HasTrivialIdempotents :=
  hasTrivialIdempotents_Spec_of_isDomain (.of ℤ)

/-- The additive group scheme `𝔾ₐ = Spec ℤ[x]` is connected. -/
theorem hasTrivialIdempotents_Spec_polynomial :
    (Spec (.of (Polynomial ℤ))).HasTrivialIdempotents :=
  hasTrivialIdempotents_Spec_of_isDomain (.of (Polynomial ℤ))

/-- The multiplicative group scheme `𝔾ₘ = Spec ℚ[t, t⁻¹]` over `ℚ` is connected. -/
theorem hasTrivialIdempotents_Spec_laurentPolynomial :
    (Spec (.of (LaurentPolynomial ℚ))).HasTrivialIdempotents :=
  hasTrivialIdempotents_Spec_of_isDomain (.of (LaurentPolynomial ℚ))

/-- The spectrum of the zero ring, the empty scheme, is connected in the sense of idempotents,
although it is not a connected topological space. -/
theorem hasTrivialIdempotents_Spec_punit : (Spec (.of PUnit.{1})).HasTrivialIdempotents := by
  rw [hasTrivialIdempotents_Spec_iff]
  intro e _
  exact Or.inl (Subsingleton.elim _ _)

/-- The spectrum of the zero ring is not a connected topological space: it is empty. -/
theorem not_connectedSpace_Spec_punit : ¬ ConnectedSpace (Spec (.of PUnit.{1})) := fun h =>
  (inferInstance : IsEmpty (PrimeSpectrum PUnit.{1})).false
    (h.toNonempty : Nonempty (PrimeSpectrum PUnit.{1})).some

/-- The ring `𝔽₂[ε]` of dual numbers over `𝔽₂` is the ring of functions of the group schemes
`α₂` and `μ₂` over `𝔽₂`: these are connected, although the ring is not a domain. -/
theorem hasTrivialIdempotents_Spec_dualNumber :
    (Spec (.of (DualNumber (ZMod 2)))).HasTrivialIdempotents := by
  rw [hasTrivialIdempotents_Spec_iff]
  intro e he
  have h1 : e.fst * e.fst = e.fst := by simpa using congrArg TrivSqZeroExt.fst he
  have h2 : e.fst * e.snd + e.fst * e.snd = e.snd := by
    simpa [mul_comm] using congrArg TrivSqZeroExt.snd he
  have h3 : e.snd = 0 := by
    rw [← h2]
    generalize e.fst * e.snd = c
    revert c
    decide
  have h4 : e.fst = 0 ∨ e.fst = 1 := by
    generalize e.fst = c
    revert c
    decide
  rcases h4 with h4 | h4
  · exact Or.inl (TrivSqZeroExt.ext (by simpa using h4) (by simpa using h3))
  · exact Or.inr (TrivSqZeroExt.ext (by simpa using h4) (by simpa using h3))

/-- The ring of dual numbers over `𝔽₂` is not a domain: `ε * ε = 0`. -/
theorem dualNumber_eps_mul_eps :
    (DualNumber.eps : DualNumber (ZMod 2)) * DualNumber.eps = 0 ∧
      (DualNumber.eps : DualNumber (ZMod 2)) ≠ 0 :=
  ⟨DualNumber.eps_mul_eps, fun h => by simpa using congrArg TrivSqZeroExt.snd h⟩

/-- The constant group scheme `ℤ/2` over `ℚ`, the spectrum of `ℚ × ℚ`, is not connected: `(1, 0)`
is an idempotent other than `0` and `1`. -/
theorem not_hasTrivialIdempotents_Spec_prod : ¬ (Spec (.of (ℚ × ℚ))).HasTrivialIdempotents := by
  rw [hasTrivialIdempotents_Spec_iff]
  intro h
  rcases h ((1, 0) : ℚ × ℚ) (by simp) with h0 | h1
  · simpa using congrArg Prod.fst h0
  · simpa using congrArg Prod.snd h1

/-- The group scheme `μ₂` over `ℚ`, the spectrum of the group algebra `ℚ[ℤ/2]`, is not connected:
with `g` the generator of `ℤ/2`, the element `(1 + g) / 2` is an idempotent other than `0` and
`1`. -/
theorem not_hasTrivialIdempotents_Spec_groupAlgebra :
    ¬ (Spec (.of (AddMonoidAlgebra ℚ (ZMod 2)))).HasTrivialIdempotents := by
  rw [hasTrivialIdempotents_Spec_iff]
  intro h
  let e : AddMonoidAlgebra ℚ (ZMod 2) :=
    AddMonoidAlgebra.single 0 (1 / 2) + AddMonoidAlgebra.single 1 (1 / 2)
  have he : e * e = e := by
    simp only [e, mul_add, add_mul, AddMonoidAlgebra.single_mul_single]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, zero_add, add_zero, zero_add]
    have : AddMonoidAlgebra.single (0 : ZMod 2) ((1 / 2 : ℚ) * (1 / 2)) +
        AddMonoidAlgebra.single (1 : ZMod 2) ((1 / 2 : ℚ) * (1 / 2)) +
        (AddMonoidAlgebra.single (1 : ZMod 2) ((1 / 2 : ℚ) * (1 / 2)) +
          AddMonoidAlgebra.single (0 : ZMod 2) ((1 / 2 : ℚ) * (1 / 2))) =
        AddMonoidAlgebra.single (0 : ZMod 2) ((1 / 2 : ℚ) * (1 / 2) + (1 / 2) * (1 / 2)) +
        AddMonoidAlgebra.single (1 : ZMod 2) ((1 / 2 : ℚ) * (1 / 2) + (1 / 2) * (1 / 2)) := by
      rw [AddMonoidAlgebra.single_add, AddMonoidAlgebra.single_add]
      abel
    rw [this]
    norm_num
  have e0 : e.coeff 0 = 1 / 2 := by
    simp [e]
  rcases h e he with h0 | h1
  · have := congrArg (fun f : AddMonoidAlgebra ℚ (ZMod 2) => f.coeff 0) h0
    simp only [e0] at this
    norm_num at this
  · have := congrArg (fun f : AddMonoidAlgebra ℚ (ZMod 2) => f.coeff 0) h1
    simp only [e0] at this
    norm_num at this

/-! ### Affine group schemes -/

section GroupSchemes

open AffineGroupScheme Polynomial

section Criterion

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  [(G ⋙ forget GrpCat).IsCorepresentable] {A : CommAlgCat.{u} k}

/-- The representing algebra that is chosen plays no role: if the `k`-algebra `A` represents the
group scheme `G`, then `G` is connected exactly when `0` and `1` are the only idempotents of
`A`. -/
theorem isIdempotentConnected_iff_of_corepresentableBy
    (e : (G ⋙ forget GrpCat).CorepresentableBy A) :
    IsIdempotentConnected G ↔ ∀ a : A, a * a = a → a = 0 ∨ a = 1 := by
  let φ : A ≃ₐ[k] (G ⋙ forget GrpCat).coreprX :=
    CommAlgCat.algEquivOfIso (e.uniqueUpToIso (G ⋙ forget GrpCat).corepresentableBy)
  rw [IsIdempotentConnected, hasTrivialIdempotents_Spec_iff]
  constructor
  · intro h a ha
    rcases h (φ a) (by rw [← map_mul, ha]) with h0 | h1
    · left; exact φ.injective (by simpa using h0)
    · right; exact φ.injective (by simpa using h1)
  · intro h a ha
    rcases h (φ.symm a) (by rw [← map_mul, ha]) with h0 | h1
    · left; simpa using congrArg φ h0
    · right; simpa using congrArg φ h1

/-- Link with `AffineGroupScheme.IsConnected`, which asks the spectrum of the ring of functions
to be a connected topological space: it holds exactly when the ring of functions is not zero and
the group scheme is connected in the sense of idempotents. -/
theorem isConnected_iff_nontrivial_and_isIdempotentConnected :
    IsConnected G ↔ Nontrivial (G ⋙ forget GrpCat).coreprX ∧ IsIdempotentConnected G := by
  rw [isIdempotentConnected_iff_of_corepresentableBy (G ⋙ forget GrpCat).corepresentableBy]
  exact ConnectedExample.connectedSpace_primeSpectrum_iff _

/-- The ring of functions of a group scheme over a nonzero ring `k` is not zero: the unit element
of the group `G(k)` is a `k`-algebra map from it to `k`. -/
theorem nontrivial_coreprX [Nontrivial k] : Nontrivial (G ⋙ forget GrpCat).coreprX :=
  ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
    (1 : G.obj (CommAlgCat.of k k))).hom.toRingHom.domain_nontrivial

/-- Over a nonzero ring, a group scheme is connected in the sense of idempotents exactly when
its spectrum is a connected topological space. -/
theorem isConnected_iff_isIdempotentConnected [Nontrivial k] :
    IsConnected G ↔ IsIdempotentConnected G :=
  isConnected_iff_nontrivial_and_isIdempotentConnected.trans (and_iff_right nontrivial_coreprX)

end Criterion

section Examples

/-- The additive group over a domain is connected: its ring of functions `k[X]` is a domain. -/
theorem isIdempotentConnected_additiveGroup (k : Type u) [CommRing k] [IsDomain k] :
    IsIdempotentConnected (PointsExample.additiveGroup k) :=
  (isIdempotentConnected_iff_of_corepresentableBy (PointsExample.additiveGroupCorep k)).2
    fun _ ha => IsIdempotentElem.iff_eq_zero_or_one.1 ha

/-- The additive group over `ℤ` is connected. -/
theorem isIdempotentConnected_additiveGroup_int :
    IsIdempotentConnected (PointsExample.additiveGroup ℤ) :=
  isIdempotentConnected_additiveGroup ℤ

/-- The multiplicative group over a field is connected: its ring of functions `K[T, T⁻¹]` is a
domain. -/
theorem isIdempotentConnected_unitsGroup (K : Type u) [Field K] :
    IsIdempotentConnected (PointsExample.unitsGroup K) :=
  (isIdempotentConnected_iff_of_corepresentableBy (PointsExample.unitsGroupCorep K)).2
    fun _ ha => IsIdempotentElem.iff_eq_zero_or_one.1 ha

/-- Where `2` is invertible, the group `μ₂` of the square roots of `1` is not connected: the
class of `(1 + X) / 2` is an idempotent of `K[X] / (X ^ 2 - 1)` other than `0` and `1`. -/
theorem not_isIdempotentConnected_rootsOfUnityGroup_two (K : Type u) [Field K]
    (h2 : (2 : K) ≠ 0) : ¬ IsIdempotentConnected (SmoothnessExample.rootsOfUnityGroup K 2) := by
  intro h
  have hr : AdjoinRoot.root (X ^ 2 - C 1 : K[X]) ^ 2 = 1 :=
    SmoothnessExample.root_pow_eq_one K 2
  have hc : 2 * AdjoinRoot.of (X ^ 2 - C 1 : K[X]) 2⁻¹ = 1 := by
    rw [← map_ofNat (AdjoinRoot.of (X ^ 2 - C 1 : K[X])) 2, ← map_mul, mul_inv_cancel₀ h2]
    exact map_one _
  have hp : eval₂ (RingHom.id K) (1 : K) (X ^ 2 - C 1 : K[X]) = 0 := by simp
  have hm : eval₂ (RingHom.id K) (-1 : K) (X ^ 2 - C 1 : K[X]) = 0 := by simp
  rcases (isIdempotentConnected_iff_of_corepresentableBy
    (SmoothnessExample.rootsOfUnityGroupCorep K 2)).1 h
    (AdjoinRoot.of (X ^ 2 - C 1 : K[X]) 2⁻¹ * (1 + AdjoinRoot.root (X ^ 2 - C 1 : K[X])))
    (by linear_combination (AdjoinRoot.of (X ^ 2 - C 1 : K[X]) 2⁻¹ ^ 2) * hr +
      (AdjoinRoot.of (X ^ 2 - C 1 : K[X]) 2⁻¹ *
        (1 + AdjoinRoot.root (X ^ 2 - C 1 : K[X]))) * hc) with h0 | h1
  · have h3 := congrArg (AdjoinRoot.lift (RingHom.id K) 1 hp) h0
    simp only [map_mul, map_add, map_one, AdjoinRoot.lift_root, AdjoinRoot.lift_of, map_zero,
      RingHom.id_apply, one_add_one_eq_two, inv_mul_cancel₀ h2] at h3
    exact one_ne_zero h3
  · have h3 := congrArg (AdjoinRoot.lift (RingHom.id K) (-1) hm) h1
    simp only [map_mul, map_add, map_one, AdjoinRoot.lift_root, AdjoinRoot.lift_of,
      add_neg_cancel, mul_zero] at h3
    exact zero_ne_one h3

/-- The group `μ₂` over `ℚ` is not connected. -/
theorem not_isIdempotentConnected_rootsOfUnityGroup_two_rat :
    ¬ IsIdempotentConnected (SmoothnessExample.rootsOfUnityGroup ℚ 2) :=
  not_isIdempotentConnected_rootsOfUnityGroup_two ℚ two_ne_zero

/-- In characteristic `2` the group `μ₂` is connected, although its ring of functions
`K[X] / (X - 1) ^ 2` is not a domain: an idempotent is `0` or `1` modulo the nilpotent `X - 1`,
hence equal to `0` or `1`. -/
theorem isIdempotentConnected_rootsOfUnityGroup_two (K : Type u) [Field K] [CharP K 2] :
    IsIdempotentConnected (SmoothnessExample.rootsOfUnityGroup K 2) := by
  have hp : eval₂ (RingHom.id K) (1 : K) (X ^ 2 - C 1 : K[X]) = 0 := by simp
  have hnil : ∀ a : AdjoinRoot (X ^ 2 - C 1 : K[X]),
      AdjoinRoot.lift (RingHom.id K) 1 hp a = 0 → IsNilpotent a := by
    intro a ha
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective a
    rw [AdjoinRoot.lift_mk, eval₂_id] at ha
    obtain ⟨g, rfl⟩ := dvd_iff_isRoot.2 ha
    refine ⟨2, ?_⟩
    rw [← map_pow, AdjoinRoot.mk_eq_zero]
    refine ⟨g ^ 2, ?_⟩
    rw [mul_pow]
    congr 1
    have h2 : (2 : K[X]) = 0 := CharTwo.two_eq_zero
    rw [C_1]
    linear_combination (1 - X) * h2
  refine (isIdempotentConnected_iff_of_corepresentableBy
    (SmoothnessExample.rootsOfUnityGroupCorep K 2)).2 fun a ha => ?_
  have ha' : IsIdempotentElem a := ha
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 (ha'.map (AdjoinRoot.lift (RingHom.id K) 1 hp))
    with h0 | h1
  · exact Or.inl (ha'.eq_zero_of_isNilpotent (hnil a h0))
  · refine Or.inr (sub_eq_zero.1 (ha'.one_sub.eq_zero_of_isNilpotent (hnil _ ?_))).symm
    rw [map_sub, map_one, h1, sub_self]

/-- The group `μ₂` over a field is connected exactly in characteristic `2`. -/
theorem isIdempotentConnected_rootsOfUnityGroup_two_iff (K : Type u) [Field K] :
    IsIdempotentConnected (SmoothnessExample.rootsOfUnityGroup K 2) ↔ (2 : K) = 0 :=
  ⟨fun h => by_contra fun h2 => not_isIdempotentConnected_rootsOfUnityGroup_two K h2 h, fun h2 =>
    haveI : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    isIdempotentConnected_rootsOfUnityGroup_two K⟩

/-- The trivial group over `k`, the functor `R ↦ 1`, is an affine group scheme: it is
represented by `k`. -/
instance (k : Type u) [CommRing k] :
    ((Functor.const (CommAlgCat.{u} k)).obj (GrpCat.of PUnit.{u + 1}) ⋙
      forget GrpCat).IsCorepresentable :=
  (ConnectedExample.pointCorep k).isCorepresentable

/-- The trivial group over `k` is connected exactly when `0` and `1` are the only idempotents
of `k`. -/
theorem isIdempotentConnected_trivial_iff (k : Type u) [CommRing k] :
    IsIdempotentConnected ((Functor.const (CommAlgCat.{u} k)).obj (GrpCat.of PUnit.{u + 1})) ↔
      ∀ a : k, a * a = a → a = 0 ∨ a = 1 :=
  isIdempotentConnected_iff_of_corepresentableBy (ConnectedExample.pointCorep k)

/-- Over the product ring `ℚ × ℚ` the trivial group is two points, and it is not connected. -/
theorem not_isIdempotentConnected_trivial_prod :
    ¬ IsIdempotentConnected
      ((Functor.const (CommAlgCat.{0} (ℚ × ℚ))).obj (GrpCat.of PUnit.{1})) := by
  rw [isIdempotentConnected_trivial_iff]
  intro h
  rcases h ((1, 0) : ℚ × ℚ) (by simp) with h0 | h1
  · simpa using congrArg Prod.fst h0
  · simpa using congrArg Prod.snd h1

/-- Over the zero ring the trivial group is connected in the sense of idempotents: the only
function on it is `0 = 1`. -/
theorem isIdempotentConnected_trivial_punit :
    IsIdempotentConnected
      ((Functor.const (CommAlgCat.{0} PUnit.{1})).obj (GrpCat.of PUnit.{1})) :=
  (isIdempotentConnected_trivial_iff PUnit.{1}).2 fun _ _ => Or.inl (Subsingleton.elim _ _)

/-- Over the zero ring the trivial group is not connected in the sense of
`AffineGroupScheme.IsConnected`: its spectrum is empty. -/
theorem not_isConnected_trivial_punit :
    ¬ IsConnected ((Functor.const (CommAlgCat.{0} PUnit.{1})).obj (GrpCat.of PUnit.{1})) :=
  fun h => by
    obtain ⟨a, b, hab⟩ := (isConnected_iff_nontrivial_and_isIdempotentConnected.1 h).1
    exact hab ((Module.subsingleton PUnit.{1} _).elim a b)

/-- Over the ring of the pairs of integers of the same parity the trivial group is connected,
although its spectrum, two copies of `Spec ℤ` that meet at the prime `2`, is not irreducible:
connected is weaker than irreducible. -/
theorem isIdempotentConnected_trivial_parityPairs :
    IsIdempotentConnected ((Functor.const (CommAlgCat.{0} ConnectedExample.ParityPairs)).obj
      (GrpCat.of PUnit.{1})) ∧
    ¬ IrreducibleSpace (PrimeSpectrum ConnectedExample.ParityPairs) :=
  ⟨(isIdempotentConnected_trivial_iff ConnectedExample.ParityPairs).2
    ConnectedExample.eq_zero_or_one_of_isIdempotentElem_parityPairs,
    ConnectedExample.not_irreducibleSpace_primeSpectrum_parityPairs⟩

end Examples

end GroupSchemes

end IdempotentConnectedSanity
