import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Spectrum.Prime.Basic

/-!
# Schemes supported at the prime two

The schemes over a base whose image lies in a given subset form a sheaf, a formal completion when
the subset is closed. At the closed point `(2)` of `Spec ℤ` no scheme maps flatly onto all the
thickenings of the point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AlgebraicGeometry.Scheme

variable {B : Scheme.{u}} (Z : Set B)

/-- The schemes over `B` with image in the subset `Z`. -/
def supportedIn : ObjectProperty (Over B) :=
  fun T => Set.range T.hom ⊆ Z

/-- The image in the base shrinks along a map over it. -/
theorem range_subset_of_hom {T T' : Over B} (g : T' ⟶ T) (h : Set.range T.hom ⊆ Z) :
    Set.range T'.hom ⊆ Z := by
  rintro _ ⟨x, rfl⟩
  rw [← Over.w g]
  exact h ⟨g.left x, rfl⟩

/-- A scheme over the base whose étale cover lands in a subset lands in it. -/
theorem range_subset_of_sieve {S : Over B} (R : Sieve S) (hR : R ∈ etaleTopology.over B S)
    (h : ∀ ⦃Y : Over B⦄ (f : Y ⟶ S), R f → Set.range Y.hom ⊆ Z) :
    Set.range S.hom ⊆ Z := by
  rintro _ ⟨x, rfl⟩
  rw [GrothendieckTopology.mem_over_iff] at hR
  obtain ⟨𝒰, h𝒰⟩ := exists_cover_of_mem_grothendieckTopology hR
  have hc : ∀ x : S.left, ∃ i y, 𝒰.f i y = x := by
    simpa [jointlySurjectivePrecoverage] using 𝒰.mem₀.1
  obtain ⟨i, y, rfl⟩ := hc x
  exact h _ ((Sieve.overEquiv_iff _ _).1 (h𝒰 _ _ ⟨i⟩)) ⟨y, by simp⟩

/-- The base `Spec ℤ`. -/
abbrev specInt : Scheme.{u} :=
  Spec (.of (ULift.{u} ℤ))

/-- The point `(2)` of `Spec ℤ`. -/
abbrev twoPoint : Set specInt.{u} :=
  PrimeSpectrum.zeroLocus {(2 : ULift.{u} ℤ)}

/-- The thickening `Spec (ℤ/2^n)` of the point `(2)`. -/
def thickening (n : ℕ) : Over specInt.{u} :=
  Over.mk (specULiftZIsTerminal.from (Spec (.of (ULift.{u} (ZMod (2 ^ n))))))

theorem supportedIn_thickening (n : ℕ) : supportedIn twoPoint.{u} (thickening n) := by
  rintro _ ⟨q, rfl⟩ _ rfl
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (thickening.{u} n).hom
  rw [← hφ]
  show φ (2 : ULift.{u} ℤ) ∈ q.asIdeal
  refine q.2.mem_of_pow_mem n ?_
  have h : ((2 ^ n : ℕ) : ULift.{u} (ZMod (2 ^ n))) = 0 :=
    ULift.ext _ _ (ZMod.natCast_self _)
  rw [Nat.cast_pow, Nat.cast_two] at h
  rw [map_ofNat]
  exact h ▸ q.asIdeal.zero_mem

/-- The inclusion of the point in its thickening. -/
def pointToThickening (n : ℕ) : thickening.{u} 1 ⟶ thickening.{u} (n + 1) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp
      ((ZMod.castHom (pow_dvd_pow 2 n.succ_pos) (ZMod (2 ^ 1))).comp
        ULift.ringEquiv.toRingHom))))
    (specULiftZIsTerminal.hom_ext _ _)

/-- Where all points lie over `(2)`, a power of `2` vanishes on a neighbourhood of each point. -/
theorem exists_pow_two_eq_zero {X : Scheme.{u}}
    (f : X ⟶ specInt) (hX : Set.range f ⊆ twoPoint) (x : X) :
    ∃ (V : X.Opens) (N : ℕ), x ∈ V ∧ (2 : Γ(X, V)) ^ N = 0 := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hx, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  suffices h : IsNilpotent (2 : Γ(X, V)) by
    obtain ⟨N, hN⟩ := h
    exact ⟨V, N, hx, hN⟩
  refine nilpotent_iff_mem_prime.2 fun p hp => ?_
  let q : Spec Γ(X, V) := ⟨p, hp⟩
  have hq : (2 : ULift.{u} ℤ) ∈ ((Spec.map (Spec.preimage (hV.fromSpec ≫ f))) q).asIdeal := by
    rw [Spec.map_preimage]
    exact hX ⟨_, rfl⟩ rfl
  simpa [map_ofNat, q] using Ideal.mem_comap.1 hq

/-- No flat map onto the spectrum of `ℤ/2^(N+1)` factors near a point through a scheme on which
`2 ^ N` vanishes. -/
theorem not_flat_to_thickening {X W : Scheme.{u}} {V : X.Opens} {N : ℕ}
    (hN : (2 : Γ(X, V)) ^ N = 0) (a : W ⟶ X)
    (b : W ⟶ Spec (.of (ULift.{u} (ZMod (2 ^ (N + 1)))))) [Flat b] (w : W) (hw : a w ∈ V) :
    False := by
  obtain ⟨_, ⟨W', hW', rfl⟩, hw', hle⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open (a := w) hw (a ⁻¹ᵁ V).2
  let R := ULift.{u} (ZMod (2 ^ (N + 1)))
  let φ : CommRingCat.of R ⟶ Γ(W, W') := Spec.preimage (hW'.fromSpec ≫ b)
  have hflat : Flat (Spec.map φ) := by
    rw [Spec.map_preimage]
    have : IsOpenImmersion hW'.fromSpec := hW'.isOpenImmersion_fromSpec
    infer_instance
  let : Algebra R Γ(W, W') := φ.hom.toAlgebra
  have : Module.Flat R Γ(W, W') := (HasRingHomProperty.Spec_iff (P := @Flat)).1 hflat
  let e : ZMod (2 ^ (N + 1)) ≃+* R := ULift.ringEquiv.symm
  have : CharP R (2 ^ (N + 1)) := charP_of_injective_ringHom (f := e.toRingHom) e.injective _
  have hfix : (2 : R) ^ (N + 1) = 0 := by
    have h := CharP.cast_eq_zero R (2 ^ (N + 1))
    rwa [Nat.cast_pow, Nat.cast_two] at h
  have : Module.FaithfullyFlat R Γ(W, W') := by
    refine Module.FaithfullyFlat.of_comap_surjective fun p =>
      ⟨hW'.primeIdealOf ⟨w, hw'⟩, ?_⟩
    have hfield : ∀ p : PrimeSpectrum R, p.asIdeal = Ideal.span {(2 : R)} := fun p =>
      le_antisymm (fun r hr => by
        obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : R) = r :=
          ⟨(e.symm r).val,
          e.symm.injective (by rw [map_natCast, ZMod.natCast_zmod_val])⟩
        rcases Nat.even_or_odd m with ⟨j, rfl⟩ | hodd
        · exact Ideal.mem_span_singleton.2 ⟨j, by rw [Nat.cast_add, two_mul]⟩
        · exfalso
          obtain ⟨j, rfl⟩ := hodd
          have h2 : (2 : R) ∈ p.asIdeal :=
            p.2.mem_of_pow_mem _ (hfix ▸ p.asIdeal.zero_mem)
          refine p.2.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
          have := p.asIdeal.sub_mem hr (p.asIdeal.mul_mem_right (j : R) h2)
          rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_two, add_sub_cancel_left]
            at this)
        ((Ideal.span_singleton_le_iff_mem _).2
          (p.2.mem_of_pow_mem _ (hfix ▸ p.asIdeal.zero_mem)))
    exact PrimeSpectrum.ext ((hfield _).trans (hfield _).symm)
  have h0 : algebraMap R Γ(W, W') ((2 : R) ^ N) = 0 := by
    simpa [map_pow, map_ofNat] using congrArg (a.appLE V W' hle) hN
  have h := FaithfulSMul.algebraMap_injective R Γ(W, W') (h0.trans (map_zero _).symm)
  have : ((2 ^ N : ℕ) : R) = 0 := by rwa [Nat.cast_pow, Nat.cast_two]
  rw [CharP.cast_eq_zero_iff R (2 ^ (N + 1))] at this
  exact absurd (Nat.le_of_dvd (by positivity) this) (by simp [Nat.pow_lt_pow_succ])

end AlgebraicGeometry.Scheme

end
