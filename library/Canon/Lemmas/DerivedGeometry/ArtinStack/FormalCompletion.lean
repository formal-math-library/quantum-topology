import Canon.Lemmas.DerivedGeometry.ArtinStack.AffineDiagonal
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasCover
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscretePoints
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectQC.NilpotentLocus
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Formal completions are no Artin stacks

Let `c` be a non-zero-divisor of the ground ring `k`.  Over an affine with a map to the completion
of `Spec k` along `c = 0` some power `cⁿ` vanishes, and if the map is smooth, then the fibre over
`k ⧸ (cⁿ⁺¹)` is flat and killed by `cⁿ`, so it is empty.  So the completion has no smooth atlas,
unless it is empty.

## Main results

* `DerivedGeometry.Prestack.not_isArtinStack_nilpotentLocus`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat nonZeroDivisors

/-- A flat algebra over `k ⧸ (cⁿ⁺¹)` in which `cⁿ` is zero is zero, for `c` a non-zero-divisor. -/
theorem AlgHom.subsingleton_of_flat_of_pow_eq_zero {k S : Type*} [CommRing k] [CommRing S]
    [Algebra k S] {c : k} (hc : c ∈ k⁰) {n : ℕ} {φ : (k ⧸ Ideal.span {c ^ (n + 1)}) →ₐ[k] S}
    (hφ : φ.toRingHom.Flat) (h : algebraMap k S c ^ n = 0) : Subsingleton S := by
  replace h : φ (Ideal.Quotient.mk _ c) ^ n = 0 := (congrArg (· ^ n) (φ.commutes c)).trans h
  let R := k ⧸ Ideal.span {c ^ (n + 1)}
  let c' : R := Ideal.Quotient.mk _ c
  algebraize [φ.toRingHom]
  have : Module.Flat R S := hφ
  obtain ⟨l, a, y, hx, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := R) (M := S)
    (f := fun _ : Unit => c' ^ n) (x := fun _ => 1) (by
      rw [Finset.univ_unique, Finset.sum_singleton, Algebra.smul_def, map_pow, mul_one]
      exact h)
  have hdvd : ∀ j, ∃ b, a () j = c' * b := fun j => by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (a () j)
    have h' := ha j
    rw [Finset.univ_unique, Finset.sum_singleton] at h'
    change c' ^ n * a () j = 0 at h'
    rw [← hr, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      pow_succ] at h'
    obtain ⟨t, ht⟩ := h'
    have : r = c * t := sub_eq_zero.1 ((mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem hc n)).1
      (by rw [mul_sub, ht]; ring))
    exact ⟨Ideal.Quotient.mk _ t, by rw [← hr, this, map_mul]⟩
  choose b hb using hdvd
  have h₁ : (1 : S) = φ c' * ∑ j, b j • y j := by
    rw [Finset.mul_sum]
    refine (hx ()).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [hb, mul_smul, Algebra.smul_def]
    rfl
  refine subsingleton_of_zero_eq_one ?_
  rw [← one_pow n, h₁, mul_pow, h, zero_mul]

/-- The same for an algebra that is `k ⧸ (cⁿ⁺¹)` up to isomorphism. -/
theorem CommAlgCat.subsingleton_of_flat_of_pow_eq_zero {k : Type u} [CommRing k] {c : k}
    (hc : c ∈ k⁰) {n : ℕ} {R S : CommAlgCat.{u} k}
    (i : R ≅ CommAlgCat.of k (k ⧸ Ideal.span {c ^ (n + 1)})) (f : R ⟶ S)
    (hf : f.hom.toRingHom.Flat) (h : algebraMap k S c ^ n = 0) : Subsingleton S :=
  AlgHom.subsingleton_of_flat_of_pow_eq_zero hc (φ := (i.inv ≫ f).hom)
    ((RingHom.Flat.of_bijective (f := i.inv.hom.toRingHom)
      (ConcreteCategory.bijective_of_isIso i.inv)).comp hf) h

open DerivedGeometry.FurtherTheory

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {c : k}

/-- The completion of `Spec k` along `c = 0` has a point over every algebra in which `c` is
nilpotent. -/
theorem exists_discretePoint_nilpotentLocus {R : CommAlgCat.{u} k}
    (h : IsNilpotent (algebraMap k R c)) :
    ∃ y : (nilpotentLocus c).points _⦋0⦌, (nilpotentLocus c).proj.app _ y = discreteVertex R :=
  ⟨⟨discreteVertex R, (vertex_mem_fullSubcomplex_iff _).2
    (isNilpotent_algebraMap_of_hom c (piZeroOfAlgebraIso R).inv h)⟩, rfl⟩

/-- **The completion of `Spec k` along a non-zero-divisor `c` is no Artin stack**, unless `c` is a
unit. -/
theorem not_isArtinStack_nilpotentLocus (hc : c ∈ k⁰) (hu : ¬IsUnit c) :
    ¬IsArtinStack (nilpotentLocus c) := by
  have := animatedAlgebras.quasicategory k
  let Y := nilpotentLocus c
  have : Quasicategory Y.points := quasicategory_of_leftFibrations Y.2
  rintro ⟨-, -, ι, -, v, hv⟩
  let R (n : ℕ) : CommAlgCat.{u} k := CommAlgCat.of k (k ⧸ Ideal.span {c ^ (n + 1)})
  have hR (n : ℕ) : IsNilpotent (algebraMap k (R n) c) := ⟨n + 1, by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)⟩
  -- a prime at the point over `k ⧸ (c)`, reached from a member of the atlas
  obtain ⟨z, hz⟩ := exists_discretePoint_nilpotentLocus (hR 0)
  let Z : DiscretePoint Y.proj := ⟨z, R 0, hz⟩
  have : Nontrivial (R 0) := Ideal.Quotient.nontrivial_iff.2 fun h =>
    hu (Ideal.span_singleton_eq_top.1 ((pow_one c).symm ▸ (zero_add 1 ▸ h)))
  have : Nontrivial (pointRing (animatedAlgebras.piZero k) Y.proj z) :=
    (CommAlgCat.algEquivOfIso Z.ringIso).toEquiv.nontrivial
  obtain ⟨i, z', e, e', q, -⟩ := hv.2 z Classical.ofNonempty
  obtain ⟨n, hn⟩ : IsNilpotent (algebraMap k (pointRing (animatedAlgebras.piZero k) Y.proj (v i)) c) :=
    (vertex_mem_fullSubcomplex_iff _).1 (v i).2
  -- the point over `k ⧸ (cⁿ⁺¹)` and its fibre in that member
  obtain ⟨z₁, hz₁⟩ := exists_discretePoint_nilpotentLocus (hR n)
  let Z₁ : DiscretePoint Y.proj := ⟨z₁, R n, hz₁⟩
  obtain ⟨z₀, hz₀, g, -, -⟩ := DiscretePoint.exists_lift Y.2 Z₁ (S := R 0) (CommAlgCat.ofHom
    (Ideal.Quotient.factorₐ k ((Ideal.span_singleton_le_span_singleton).2
      (pow_dvd_pow c (Nat.succ_le_succ n.zero_le)))))
  obtain rfl : z₀ = z := Subtype.ext (hz₀.trans hz.symm)
  obtain ⟨d, -⟩ := TwoCells.exists_homMk_eq
    (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj Y.points) g.toTruncated ≫
      Truncated.HomotopyCategory.homMk (V := (truncation 2).obj Y.points) e.toTruncated)
  obtain ⟨z₂, f, f', s, hf, -⟩ := exists_initial_edges Y.proj _ (hv.1 i) d e'
  have hflat : (pointMap (animatedAlgebras.piZero k) Y.proj f).hom.toRingHom.Flat :=
    nerve_homEquiv_of_edge (C := CommAlgCat.{u} k)
      (P := fun {R S : CommAlgCat.{u} k} (f : R ⟶ S) ↦ f.hom.toRingHom.Flat)
      (f.map (Y.proj ≫ animatedAlgebras.piZero k)) hf.1.1
  have hpow := congrArg (pointMap (animatedAlgebras.piZero k) Y.proj f').hom hn
  rw [map_pow, AlgHom.commutes, map_zero] at hpow
  have : Subsingleton (pointRing (animatedAlgebras.piZero k) Y.proj z₂) :=
    CommAlgCat.subsingleton_of_flat_of_pow_eq_zero hc Z₁.ringIso _ hflat hpow
  have := (pointMap (animatedAlgebras.piZero k) Y.proj s).hom.toRingHom.codomain_trivial
  exact q.2.ne_top (Subsingleton.elim _ _)

end DerivedGeometry.Prestack
