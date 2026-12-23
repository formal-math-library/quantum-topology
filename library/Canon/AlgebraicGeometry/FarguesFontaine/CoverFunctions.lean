import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Nonarchimedean.Bases
import Mathlib.Topology.Algebra.UniformRing

/-!
# Functions on the covering space of the Fargues–Fontaine curve

Let `A` be a ring with elements `π` and `t`, such as `A = W(R⁺)`, `π = p` and `t = [ϖ]` for an
affinoid perfectoid space `S = Spa(R, R⁺)` with a pseudo-uniformizer `ϖ`. The space `Y_S` is the
locus `πt ≠ 0` of `Spa A`, the union of the subspaces `Y_n = {|π|ⁿ ≤ |t|, |t|ⁿ ≤ |π|}`. The ring of
functions on `Y_S` is the completion of `A[1/π, 1/t]` for the topology of uniform convergence on
each `Y_n`.

## Main definitions

* `ComplementaryLemmas.CoverFunctions π t`: the ring of functions on `Y_S`.
* `ComplementaryLemmas.CoverFunctions.map`: the pull-back of functions along a map of such spaces.
-/

noncomputable section

universe u

namespace ComplementaryLemmas

variable {A A' A'' : Type u} [CommRing A] [CommRing A'] [CommRing A'']

/-- The ring `A[1/π, 1/t]`, with the topology of uniform convergence on the subspaces
`{|π|ⁿ ≤ |t|, |t|ⁿ ≤ |π|}`. -/
def CoverFractions (π t : A) : Type u := Localization.Away (π * t)

namespace CoverFractions

section Topology

variable (π t : A)

instance : CommRing (CoverFractions π t) := inferInstanceAs (CommRing (Localization.Away (π * t)))

instance : Algebra A (CoverFractions π t) :=
  inferInstanceAs (Algebra A (Localization.Away (π * t)))

instance : IsLocalization.Away (π * t) (CoverFractions π t) :=
  inferInstanceAs (IsLocalization.Away (π * t) (Localization.Away (π * t)))

/-- The inverse of `πt`. -/
def inv : CoverFractions π t := IsLocalization.Away.invSelf (π * t)

/-- The ring `A[πⁿ/t, tⁿ/π]` of functions that are bounded by `1` on `Y_n`. -/
def bounded (n : ℕ) : Subalgebra A (CoverFractions π t) :=
  Algebra.adjoin A {algebraMap _ _ π ^ (n + 1) * inv π t, algebraMap _ _ t ^ (n + 1) * inv π t}

/-- The functions that are bounded by `|π|ᵐ` on `Y_n`, for `i = (m, n)`. -/
def nhd (i : ℕ × ℕ) : AddSubgroup (CoverFractions π t) :=
  (bounded π t i.2).toSubmodule.toAddSubgroup.map (AddMonoidHom.mulLeft (algebraMap _ _ π ^ i.1))

variable {π t}

theorem mem_nhd {i : ℕ × ℕ} {x : CoverFractions π t} :
    x ∈ nhd π t i ↔ ∃ y ∈ bounded π t i.2, algebraMap _ _ π ^ i.1 * y = x := Iff.rfl

theorem mul_inv : algebraMap A (CoverFractions π t) π * algebraMap _ _ t * inv π t = 1 := by
  rw [← map_mul]
  exact IsLocalization.Away.mul_invSelf (π * t)

theorem pow_mul_inv_mem (n : ℕ) :
    algebraMap A (CoverFractions π t) π ^ (n + 1) * inv π t ∈ bounded π t n :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

theorem pow_mul_inv_mem' (n : ℕ) :
    algebraMap A (CoverFractions π t) t ^ (n + 1) * inv π t ∈ bounded π t n :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)

theorem bounded_anti {n n' : ℕ} (h : n ≤ n') : bounded π t n' ≤ bounded π t n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  refine Algebra.adjoin_le ?_
  rintro _ (rfl | rfl) <;> rw [add_assoc, add_comm, add_assoc, add_comm 1 n, pow_add, mul_assoc]
  · exact mul_mem (pow_mem (Subalgebra.algebraMap_mem _ _) _) (pow_mul_inv_mem n)
  · exact mul_mem (pow_mem (Subalgebra.algebraMap_mem _ _) _) (pow_mul_inv_mem' n)

theorem nhd_mono {i j : ℕ × ℕ} (h₁ : i.1 ≤ j.1) (h₂ : i.2 ≤ j.2) : nhd π t j ≤ nhd π t i := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le h₁
  refine mem_nhd.2 ⟨algebraMap _ _ π ^ l * y,
    mul_mem (pow_mem (Subalgebra.algebraMap_mem _ _) _) (bounded_anti h₂ hy), ?_⟩
  rw [← mul_assoc, ← pow_add, ← hl]
  rfl

theorem exists_eq_mul_inv_pow (x : CoverFractions π t) :
    ∃ (a : A) (N : ℕ), x = algebraMap _ _ a * inv π t ^ N := by
  obtain ⟨N, a, ha⟩ := IsLocalization.Away.surj (π * t) x
  refine ⟨a, N, ?_⟩
  rw [← ha, mul_assoc, map_mul, ← mul_pow, mul_inv, one_pow, mul_one]

variable (π t) in
theorem ringSubgroupsBasis : RingSubgroupsBasis (nhd π t) := by
  refine .of_comm _ (fun i j => ⟨(max i.1 j.1, max i.2 j.2), ?_⟩) (fun i => ⟨i, ?_⟩) fun x i => ?_
  · exact le_inf (nhd_mono (le_max_left _ _) (le_max_left _ _))
      (nhd_mono (le_max_right _ _) (le_max_right _ _))
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact mem_nhd.2 ⟨x * (algebraMap _ _ π ^ i.1 * y),
      mul_mem hx (mul_mem (pow_mem (Subalgebra.algebraMap_mem _ _) _) hy), (mul_assoc _ _ _).symm⟩
  · obtain ⟨a, N, rfl⟩ := exists_eq_mul_inv_pow x
    refine ⟨(i.1 + (i.2 + 1) * N, i.2), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    refine mem_nhd.2 ⟨algebraMap _ _ a * (algebraMap _ _ π ^ (i.2 + 1) * inv π t) ^ N * y,
      mul_mem (mul_mem (Subalgebra.algebraMap_mem _ _) (pow_mem (pow_mul_inv_mem _) _)) hy, ?_⟩
    change _ = algebraMap _ _ a * inv π t ^ N * (algebraMap _ _ π ^ (i.1 + (i.2 + 1) * N) * y)
    ring

instance : TopologicalSpace (CoverFractions π t) := (ringSubgroupsBasis π t).topology

instance : IsTopologicalRing (CoverFractions π t) :=
  (ringSubgroupsBasis π t).toRingFilterBasis.isTopologicalRing

instance : UniformSpace (CoverFractions π t) := IsTopologicalAddGroup.rightUniformSpace _

instance : IsUniformAddGroup (CoverFractions π t) := isUniformAddGroup_of_addCommGroup

end Topology

end CoverFractions

/-- Two elements have the same zeros when each of them divides a power of the other. -/
structure SameZeros {M : Type*} [CommMonoid M] (a b : M) : Prop where
  /-- The first element divides a power of the second. -/
  exists_dvd_pow : ∃ n, a ∣ b ^ n
  /-- The second element divides a power of the first. -/
  exists_dvd_pow' : ∃ n, b ∣ a ^ n

namespace SameZeros

variable {M N : Type*} [CommMonoid M] [CommMonoid N] {a b c : M}

theorem refl (a : M) : SameZeros a a := ⟨⟨1, by simp⟩, 1, by simp⟩

theorem symm (h : SameZeros a b) : SameZeros b a := ⟨h.2, h.1⟩

theorem trans (h : SameZeros a b) (h' : SameZeros b c) : SameZeros a c := by
  obtain ⟨⟨m, hm⟩, m', hm'⟩ := h
  obtain ⟨⟨n, hn⟩, n', hn'⟩ := h'
  refine ⟨⟨n * m, hm.trans ?_⟩, m' * n', hn'.trans ?_⟩ <;> rw [pow_mul]
  · exact pow_dvd_pow_of_dvd hn m
  · exact pow_dvd_pow_of_dvd hm' n'

theorem map (h : SameZeros a b) (f : M →* N) : SameZeros (f a) (f b) := by
  obtain ⟨⟨m, hm⟩, n, hn⟩ := h
  exact ⟨⟨m, map_pow f b m ▸ map_dvd f hm⟩, n, map_pow f a n ▸ map_dvd f hn⟩

end SameZeros

/-- A ring map `g : A → A'` that takes `π` to `π'`, and `t` to an element with the same zeros as
`t'`. It gives a map from the locus `π't' ≠ 0` to the locus `πt ≠ 0`. -/
structure IsCoverMap (π t : A) (π' t' : A') (g : A →+* A') : Prop where
  /-- The map takes `π` to `π'`. -/
  map_eq : g π = π'
  /-- The image of `t` has the same zeros as `t'`. -/
  sameZeros : SameZeros (g t) t'

namespace IsCoverMap

theorem id (π t : A) : IsCoverMap π t π t (RingHom.id A) := ⟨rfl, .refl t⟩

theorem comp {π t : A} {π' t' : A'} {π'' t'' : A''} {g : A →+* A'} {g' : A' →+* A''}
    (hg' : IsCoverMap π' t' π'' t'' g') (hg : IsCoverMap π t π' t' g) :
    IsCoverMap π t π'' t'' (g'.comp g) :=
  ⟨(congrArg g' hg.map_eq).trans hg'.map_eq, (hg.sameZeros.map g'.toMonoidHom).trans hg'.sameZeros⟩

end IsCoverMap

namespace CoverFractions

variable {π t : A} {π' t' : A'} {g : A →+* A'} (hg : IsCoverMap π t π' t' g)

include hg

theorem isUnit_map : IsUnit (((algebraMap A' (CoverFractions π' t')).comp g) (π * t)) := by
  obtain ⟨a, c, h⟩ := hg.sameZeros.exists_dvd_pow
  have h₁ : IsUnit (algebraMap A' (CoverFractions π' t') π' * algebraMap _ _ t') :=
    .of_mul_eq_one _ mul_inv
  have h₂ := (isUnit_of_mul_isUnit_right h₁).pow a
  rw [← map_pow, h, map_mul] at h₂
  rw [RingHom.comp_apply, map_mul, map_mul, hg.map_eq]
  exact (isUnit_of_mul_isUnit_left h₁).mul (isUnit_of_mul_isUnit_left h₂)

/-- The map `A[1/π, 1/t] → A'[1/π', 1/t']`. -/
def map : CoverFractions π t →+* CoverFractions π' t' :=
  IsLocalization.Away.lift (π * t) (isUnit_map hg)

@[simp] theorem map_algebraMap (a : A) : map hg (algebraMap _ _ a) = algebraMap _ _ (g a) :=
  IsLocalization.Away.lift_eq _ (isUnit_map hg) a

theorem exists_map_bounded_le (n' : ℕ) :
    ∃ n, ∀ x ∈ bounded π t n, map hg x ∈ bounded π' t' n' := by
  obtain ⟨⟨a, c, hc⟩, b, d, hd⟩ := hg.sameZeros
  let i := algebraMap A' (CoverFractions π' t')
  let u := map hg (inv π t)
  let v := inv π' t'
  have hu : i π' * i (g t) * u = 1 := by
    have h := congrArg (map hg) (mul_inv (π := π) (t := t))
    rwa [map_mul, map_mul, map_algebraMap, map_algebraMap, map_one, hg.map_eq] at h
  have hv : i π' * i t' * v = 1 := mul_inv
  have hv' : (i π' * i t' * v) ^ a = 1 := by rw [hv, one_pow]
  have hc' : i t' ^ a = i (g t) * i c := by rw [← map_mul, ← hc, map_pow]
  have hd' : (i (g t) ^ b) ^ n' = (i t' * i d) ^ n' := by rw [← map_mul, ← hd, map_pow]
  refine ⟨a * n' + b * n', fun x hx => ?_⟩
  induction hx using Algebra.adjoin_induction with
  | algebraMap r => rw [map_algebraMap]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  | mem x hx =>
    obtain rfl | rfl := hx <;> rw [map_mul, map_pow, map_algebraMap]
    · have h : i (g π) ^ (a * n' + b * n' + 1) * u =
          i c * i π' ^ (b * n') * (i π' ^ (n' + 1) * v) ^ a := by
        rw [hg.map_eq]
        linear_combination i π' ^ (a * n' + b * n') * (i π' ^ a * v ^ a * i c * hu +
          i π' * u * i π' ^ a * v ^ a * hc' - i π' * u * hv')
      exact h ▸ mul_mem (mul_mem (Subalgebra.algebraMap_mem _ _)
        (pow_mem (Subalgebra.algebraMap_mem _ _) _)) (pow_mem (pow_mul_inv_mem _) _)
    · have h : i (g t) ^ (a * n' + b * n' + 1) * u =
          i (g t) ^ (a * n') * i d ^ n' * (i t' ^ (n' + 1) * v) := by
        linear_combination i (g t) ^ (a * n') * ((i (g t) * u) * hd' +
          (i t' * i d) ^ n' * (i t' * v * hu - i (g t) * u * hv))
      exact h ▸ mul_mem (mul_mem (pow_mem (Subalgebra.algebraMap_mem _ _) _)
        (pow_mem (Subalgebra.algebraMap_mem _ _) _)) (pow_mul_inv_mem' _)

theorem continuous_map : Continuous (map hg) := by
  refine continuous_of_continuousAt_zero (map hg).toAddMonoidHom ?_
  rw [ContinuousAt, map_zero]
  refine ((ringSubgroupsBasis π t).hasBasis_nhds_zero.tendsto_iff
    (ringSubgroupsBasis π' t').hasBasis_nhds_zero).2 fun i _ => ?_
  obtain ⟨n, hn⟩ := exists_map_bounded_le hg i.2
  refine ⟨(i.1, n), trivial, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  refine mem_nhd.2 ⟨_, hn y hy, ?_⟩
  change _ = map hg (algebraMap _ _ π ^ i.1 * y)
  rw [map_mul, map_pow, map_algebraMap, hg.map_eq]

theorem map_comp {π'' t'' : A''} {g' : A' →+* A''} (hg' : IsCoverMap π' t' π'' t'' g') :
    (map hg').comp (map hg) = map (hg'.comp hg) :=
  IsLocalization.ringHom_ext (.powers (π * t)) (RingHom.ext fun a => by
    simp only [RingHom.comp_apply, map_algebraMap])

omit hg in
theorem map_id (π t : A) : map (.id π t) = RingHom.id _ :=
  IsLocalization.ringHom_ext (.powers (π * t)) (RingHom.ext fun a => map_algebraMap (.id π t) a)

end CoverFractions

/-- The ring of functions on the locus `πt ≠ 0` of `Spa A`, for the `(π, t)`-adic topology of `A`.
For `A = W(R⁺)`, `π = p` and `t = [ϖ]` it is the ring `𝒪(Y_S)` of the covering space `Y_S` of the
Fargues–Fontaine curve over `S = Spa(R, R⁺)`. -/
abbrev CoverFunctions (π t : A) : Type u := UniformSpace.Completion (CoverFractions π t)

namespace CoverFunctions

variable {π t : A} {π' t' : A'} {g : A →+* A'}

variable (π t) in
/-- The function on `πt ≠ 0` given by an element of `A`. -/
def of : A →+* CoverFunctions π t :=
  UniformSpace.Completion.coeRingHom.comp (algebraMap A (CoverFractions π t))

theorem isUnit_of_left : IsUnit (of π t π) := by
  refine .map UniformSpace.Completion.coeRingHom
    (.of_mul_eq_one (algebraMap A (CoverFractions π t) t * CoverFractions.inv π t) ?_)
  rw [← mul_assoc, CoverFractions.mul_inv]

/-- The pull-back of functions along a map of such loci. -/
def map (hg : IsCoverMap π t π' t' g) : CoverFunctions π t →+* CoverFunctions π' t' :=
  UniformSpace.Completion.mapRingHom (CoverFractions.map hg) (CoverFractions.continuous_map hg)

theorem map_of (hg : IsCoverMap π t π' t' g) (a : A) : map hg (of π t a) = of π' t' (g a) :=
  (UniformSpace.Completion.mapRingHom_coe _ _).trans
    (congrArg _ (CoverFractions.map_algebraMap hg a))

theorem map_id (π t : A) : map (.id π t) = RingHom.id _ := by
  simp only [map, CoverFractions.map_id]
  exact UniformSpace.Completion.mapRingHom_id

theorem map_comp {π'' t'' : A''} {g' : A' →+* A''} (hg' : IsCoverMap π' t' π'' t'' g')
    (hg : IsCoverMap π t π' t' g) : (map hg').comp (map hg) = map (hg'.comp hg) := by
  simp only [← CoverFractions.map_comp hg hg', map]
  exact UniformSpace.Completion.mapRingHom_comp (CoverFractions.continuous_map hg')
    (CoverFractions.continuous_map hg)

end CoverFunctions

end ComplementaryLemmas
