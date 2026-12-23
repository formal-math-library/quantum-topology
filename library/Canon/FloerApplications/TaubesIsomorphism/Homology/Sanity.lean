/-
Tests for embedded contact homology with integer coefficients.
-/
import Canon.EmbeddedContact.Homology.Sanity
import Canon.FloerApplications.TaubesIsomorphism.Homology
import Canon.Lemmas.EmbeddedContact.EllipticOrbits.Homology
import Canon.Lemmas.FloerApplications.TaubesIsomorphism.EmptyManifold
import Canon.Lemmas.FloerApplications.Taubes.FramingReversal
import Canon.Lemmas.FloerApplications.Taubes.HyperbolicOrientation
import Canon.Lemmas.FloerApplications.Taubes.Orientation.Exists
import Canon.Lemmas.FloerApplications.Taubes.PlaneSign
import Canon.Lemmas.GaugeAnalysis.CompatibleStructure
import Canon.Lemmas.GaugeAnalysis.EmbeddedContact.CompatibleBaire
import Canon.Lemmas.Manifold.QuaternionFrameSmooth
import Canon.Manifold3.ReebOrbit.Sanity
import Canon.Models.FurtherNotions.EllipsoidSphere
import Canon.MonopoleFloer.IntegralHomology.Sanity

/-!
# Tests for embedded contact homology over the integers

* The coefficient of the differential is the signed count; where the signs exist it reduces
  modulo two to the count of `EmbeddedContact.differential`, and so do the maps.
* A pair of generators joined by one current has coefficient `1` or `-1`, as the circle and the
  empty set of the hyperboloid form have for all data with signs, and the homology of that complex
  is then zero.
* For explicit data on the hyperboloid all signs exist: the translates of the plane have the sign
  `-1`, the differential takes the circle to minus the empty set.
* Reversing the orientation of a hyperbolic orbit negates the signs through it, conjugates the
  differential and leaves the homology as it is.  On the hyperboloid this needs no hypothesis:
  two data there have opposite counts, so a count without signs is not this one.
* The classes split the complexes: an orbit set generates the complex of one class only, the empty
  set that of class zero only.
* The three-sphere, as the boundary of an irrational ellipsoid, has two closed orbits, both
  elliptic; its embedded contact homology is the free abelian group on the pairs of their
  multiplicities, so no group of finite rank.
* The empty current has no sign, and neither has its class.
* The manifold without points has orientation data, and its embedded contact homology of class
  zero is `ℤ`, neither zero nor of order two.
* The relation is kept by isomorphisms of the group and determines it, as the compatible
  structures of a compact manifold form a Baire space, so the generic set does not matter; a class
  without orbit sets has only zero; a manifold that is not compact and a form that is not contact
  have no such homology.  On a closed contact manifold compatible structures exist, so asking
  for one excludes nothing.
-/

noncomputable section

namespace FarFloer.Taubes.HomologySanity

open scoped Manifold ContDiff
open Set EmbeddedContact EmbeddedContact.HomologySanity

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {d : OrientationData α J} {Γ : H1 M}

/-! ### The coefficients -/

/-- The sign of a class is `1` or `-1`. -/
theorem isUnit_of_isClassSign {p m : Set M →₀ ℕ} {P : Set (Set (ℝ × M) →₀ ℕ)} {σ : ℤ}
    (h : IsClassSign d p m P σ) : IsUnit σ :=
  let ⟨_, _, ⟨hσ, _⟩, _⟩ := h
  hσ

/-- Where each current has one sign the signed count reduces to the count modulo two. -/
theorem intCast_integralCount (hs : HasSigns d Γ) (p m : Generator α Γ) :
    ((integralCount d Γ p m : ℤ) : ZMod 2) =
      ((unparametrisedModuli α J p.1 m.1).ncard : ZMod 2) :=
  MonopoleFloer.IntegralHomology.Sanity.intCast_signedCount
    fun P hP => ⟨hs p m P hP, fun _ => isUnit_of_isClassSign⟩

/-- One current with the sign `σ` gives the count `σ`. -/
theorem integralCount_eq_of_unique {p m : Generator α Γ} {P : Set (Set (ℝ × M) →₀ ℕ)} {σ : ℤ}
    (hP : unparametrisedModuli α J p.1 m.1 = {P})
    (hσ : ∀ τ, IsClassSign d p.1 m.1 P τ ↔ τ = σ) : integralCount d Γ p m = σ := by
  rw [integralCount, hP, MonopoleFloer.IntegralHomology.Sanity.signedCount_eq_sum
    (finite_singleton P) (fun _ => σ) (by simpa using hσ)]
  simp

/-- Without currents the count is zero. -/
theorem integralCount_eq_zero {p m : Generator α Γ}
    (h : unparametrisedModuli α J p.1 m.1 = ∅) : integralCount d Γ p m = 0 := by
  simp [integralCount, MonopoleFloer.signedCount, h]

/-- Where the counts are finite the coefficient of `m` in the image of the generator `p` at plus
infinity is the signed count of the currents from `p` to `m`. -/
theorem differential_single_apply (h : HasFiniteCounts α J Γ) (p m : Generator α Γ) :
    differential d Γ (Finsupp.single p 1) m = integralCount d Γ p m := by
  classical
  show MonopoleFloer.matrixEndomorphism (integralCount d Γ) (Finsupp.single p 1) m = _
  rw [MonopoleFloer.matrixEndomorphism, Finsupp.linearCombination_single, one_smul,
    finsum_eq_sum_of_support_subset (s := (h p).1.toFinset) _ fun y hy => ?_]
  · rw [Finsupp.finsetSum_apply, Finset.sum_eq_single m]
    · simp
    · intro y _ hy
      exact Finsupp.single_eq_of_ne (Ne.symm hy)
    · intro hm
      simp [integralCount_eq_zero (p := p) (m := m)
        (by simpa [Set.not_nonempty_iff_eq_empty] using hm)]
  · simp only [Set.Finite.coe_toFinset, mem_ofPred_eq]
    by_contra he
    exact hy (by simp [integralCount_eq_zero (Set.not_nonempty_iff_eq_empty.1 he)])

/-- The coefficient modulo two is the coefficient of the differential over the field with two
elements. -/
theorem intCast_differential_single_apply (hf : HasFiniteCounts α J Γ) (hs : HasSigns d Γ)
    (p m : Generator α Γ) :
    ((differential d Γ (Finsupp.single p 1) m : ℤ) : ZMod 2) =
      EmbeddedContact.differential α J Γ (Finsupp.single p 1) m := by
  rw [differential_single_apply hf, intCast_integralCount hs,
    EmbeddedContact.HomologySanity.differential_single_apply hf]

/-- **The link with the complex over the field with two elements**: reduction modulo two commutes
with the differentials. -/
theorem mapRange_differential (hf : HasFiniteCounts α J Γ) (hs : HasSigns d Γ)
    (x : Generator α Γ →₀ ℤ) :
    Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2)) (differential d Γ x) =
      EmbeddedContact.differential α J Γ
        (Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2)) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single p c =>
    have e : Finsupp.single p c = c • Finsupp.single p (1 : ℤ) := by simp
    rw [e, map_smul, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    ext m
    simpa using intCast_differential_single_apply hf hs p m

/-- So a differential that squares to zero over the integers does so modulo two. -/
theorem comp_differential_modTwo_eq_zero (hf : HasFiniteCounts α J Γ) (hs : HasSigns d Γ)
    (h : differential d Γ ∘ₗ differential d Γ = 0) :
    EmbeddedContact.differential α J Γ ∘ₗ EmbeddedContact.differential α J Γ = 0 := by
  refine Finsupp.lhom_ext fun p c => ?_
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c
  have e : Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2)) (Finsupp.single p k) =
      Finsupp.single p (k : ZMod 2) := by simp
  rw [LinearMap.comp_apply, ← e, ← mapRange_differential hf hs, ← mapRange_differential hf hs,
    ← LinearMap.comp_apply, h]
  simp

/-- One current gives the coefficient `1` or `-1`. -/
theorem coefficient_eq_one_or (hf : HasFiniteCounts α J Γ) (hs : HasSigns d Γ)
    {p m : Generator α Γ} (h : (unparametrisedModuli α J p.1 m.1).ncard = 1) :
    differential d Γ (Finsupp.single p 1) m = 1 ∨
      differential d Γ (Finsupp.single p 1) m = -1 := by
  obtain ⟨P, hP⟩ := ncard_eq_one.1 h
  obtain ⟨σ, hσ, huniq⟩ := hs p m P (hP ▸ rfl)
  rw [differential_single_apply hf,
    integralCount_eq_of_unique hP fun τ => ⟨huniq τ, fun e => e ▸ hσ⟩]
  exact Int.isUnit_iff.1 (isUnit_of_isClassSign hσ)

/-! ### Change of the orientation of a hyperbolic orbit -/

section Reversal

variable [T2Space M] {d' : OrientationData α J} {C : Set M}

/-- Reversing the orientation of the hyperbolic orbit `C` changes the sign of a class by one
factor for each of the two orbit sets that contain `C`. -/
theorem isClassSign_reversal_iff (h : d.IsReversalAt d' C) {p m : Set M →₀ ℕ} (hp : p C ≤ 1)
    (hm : m C ≤ 1) (P : Set (Set (ℝ × M) →₀ ℕ)) (σ : ℤ) :
    IsClassSign d' p m P σ ↔ IsClassSign d p m P ((-1) ^ (p C + m C) * σ) := by
  refine ⟨fun ⟨𝒞, h𝒞, hσ⟩ => ⟨𝒞, h𝒞, h.symm.hasCurrentSign hp hm hσ⟩, fun ⟨𝒞, h𝒞, hσ⟩ =>
    ⟨𝒞, h𝒞, ?_⟩⟩
  have := h.hasCurrentSign hp hm hσ
  rwa [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at this

/-- The coefficients are conjugated by the signs of the generators. -/
theorem integralCount_reversal (h : d.IsReversalAt d' C) (hC : Manifold3.IsHyperbolicOrbit α C)
    (p m : Generator α Γ) :
    integralCount d' Γ p m = (-1) ^ p.1 C * (-1) ^ m.1 C * integralCount d Γ p m := by
  rw [← pow_add]
  exact MonopoleFloer.IntegralHomology.Sanity.signedCount_scale
    (by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow])
    fun P _ σ => isClassSign_reversal_iff h (p.2.1.2 C hC) (m.2.1.2 C hC) P σ

/-- **The choice of the orientation of a hyperbolic orbit does not matter**: the homology of the
two complexes is the same. -/
theorem nonempty_homology_reversal (h : d.IsReversalAt d' C)
    (hC : Manifold3.IsHyperbolicOrbit α C) : Nonempty (homology d' Γ ≃ₗ[ℤ] homology d Γ) :=
  (MonopoleFloer.IntegralHomology.Sanity.nonempty_homology_conjugate (v := 0) (v' := 0)
    (η := fun g : Generator α Γ => (-1) ^ g.1 C)
    (fun g => by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow])
    (integralCount_reversal h hC) fun x y => by simp).1

/-- The differential follows the orientations: with the orientation of the hyperbolic orbit `C`
reversed, the coefficient of `m` in the image of `p` changes sign for each of `p` and `m` that
contains `C`; where just one of them does it is negated. -/
theorem differential_reversal_apply (h : d.IsReversalAt d' C)
    (hC : Manifold3.IsHyperbolicOrbit α C) (hf : HasFiniteCounts α J Γ) (p m : Generator α Γ) :
    (differential d' Γ (Finsupp.single p 1) m =
        (-1) ^ p.1 C * (-1) ^ m.1 C * differential d Γ (Finsupp.single p 1) m) ∧
      (p.1 C + m.1 C = 1 →
        differential d' Γ (Finsupp.single p 1) m = -differential d Γ (Finsupp.single p 1) m) := by
  rw [differential_single_apply hf, differential_single_apply hf, integralCount_reversal h hC]
  exact ⟨rfl, fun e => by rw [← pow_add, e, pow_one, neg_one_mul]⟩

omit [T2Space M] in
/-- Such data exist: one equation of a hyperbolic framing may be reversed. -/
theorem exists_reversal (hC : Manifold3.IsHyperbolicOrbit α C) (i : Fin (d.framing C 1).n) :
    ∃ d' : OrientationData α J, d.IsReversalAt d' C :=
  ⟨_, d.isReversalAt_reverseAt C hC i⟩

end Reversal

/-! ### The hyperboloid -/

section Hyperboloid

open EmbeddedContact.Hyperboloid

variable {d : OrientationData form adaptedStructure}
  {p m : Generator form (0 : H1 Manifold3.RadialForm.Space3)}

/-- **A nonzero differential**: on the hyperboloid the circle goes to the empty set with the
coefficient `1` or `-1`, the empty set to nothing, and the homology is zero, for all data with
signs. -/
theorem differential_hyperboloid (hs : HasSigns d (0 : H1 Manifold3.RadialForm.Space3))
    (hp : p.1 = Finsupp.single (range circle) 1) (hm : m.1 = 0) :
    (differential d 0 (Finsupp.single p 1) m = 1 ∨
        differential d 0 (Finsupp.single p 1) m = -1) ∧
      differential d 0 (Finsupp.single m 1) = 0 ∧
      differential d (0 : H1 Manifold3.RadialForm.Space3) ∘ₗ differential d 0 = 0 ∧
      Subsingleton (homology d (0 : H1 Manifold3.RadialForm.Space3)) := by
  classical
  obtain ⟨p', m', hp', hm', hne, hall⟩ := exists_generators_hyperboloid
  obtain rfl : p' = p := Subtype.ext (hp'.trans hp.symm)
  obtain rfl : m' = m := Subtype.ext (hm'.trans hm.symm)
  have hf := (homology_hyperboloid hp hm).1
  have h1 := coefficient_eq_one_or hf hs (p := p') (m := m')
    (by rw [hp, hm]; exact ncard_unparametrisedModuli_circle_zero)
  have h0 : differential d 0 (Finsupp.single m' 1) = 0 := Finsupp.ext fun g => by
    rw [differential_single_apply hf, Finsupp.coe_zero, Pi.zero_apply]
    refine integralCount_eq_zero ?_
    rcases hall g with rfl | rfl
    · rw [hp, hm]; exact unparametrisedModuli_zero_circle
    · rw [hm]; exact unparametrisedModuli_zero_zero
  set D := differential d (0 : H1 Manifold3.RadialForm.Space3)
  obtain ⟨σ, hσ, hdp⟩ : ∃ σ : ℤ, σ * σ = 1 ∧
      D (Finsupp.single p' 1) = Finsupp.single m' σ := by
    refine ⟨D (Finsupp.single p' 1) m', by rcases h1 with h | h <;> simp [h],
      Finsupp.ext fun g => ?_⟩
    rcases hall g with rfl | rfl
    · rw [differential_single_apply hf, integralCount_eq_zero
        (by rw [hp]; exact unparametrisedModuli_circle_circle), Finsupp.single_eq_of_ne hne]
    · rw [Finsupp.single_eq_same]
  have hdecomp : ∀ f : Generator form (0 : H1 Manifold3.RadialForm.Space3) →₀ ℤ,
      f = f p' • Finsupp.single p' 1 + f m' • Finsupp.single m' 1 := fun f =>
    Finsupp.ext fun g => by
      rcases hall g with rfl | rfl <;> simp [hne, hne.symm]
  have hval : ∀ f, D f = Finsupp.single m' (f p' * σ) := fun f => by
    conv_lhs => rw [hdecomp f]
    rw [map_add, map_smul, map_smul, hdp, h0, smul_zero, add_zero, Finsupp.smul_single,
      smul_eq_mul]
  refine ⟨h1, h0, LinearMap.ext fun f => ?_, ?_⟩
  · rw [LinearMap.comp_apply, hval f, hval, Finsupp.single_eq_of_ne hne]
    simp
  · suffices h : ∀ z : homology d (0 : H1 Manifold3.RadialForm.Space3), z = 0 from
      ⟨fun a b => (h a).trans (h b).symm⟩
    intro z
    induction z using Submodule.Quotient.induction_on with
    | _ z =>
      refine (Submodule.Quotient.mk_eq_zero _).2 ⟨Finsupp.single p' (σ * z.1 m'), ?_⟩
      have hz : z.1 p' = 0 := by
        have e : D z.1 = 0 := z.2
        rw [hval, Finsupp.single_eq_zero] at e
        exact (mul_eq_zero.1 e).resolve_right fun h => by simp [h] at hσ
      show D (Finsupp.single p' (σ * z.1 m')) = z.1
      rw [hval, Finsupp.single_eq_same, mul_right_comm, hσ, one_mul]
      conv_rhs => rw [hdecomp z.1, hz, zero_smul, zero_add, Finsupp.smul_single, smul_eq_mul,
        mul_one]

omit d p m in
/-- **The signs exist**: for the data of the circle in which the end reads the real part in the
radial frame every translate of the plane has the sign `-1`. -/
theorem hasCurrentSign_hyperboloid (c : ℝ) :
    HasCurrentSign Hyperbolic.orientationData (Finsupp.single (range circle) 1) 0
      (translate c planeCurrent) (-1) :=
  FarFloer.Taubes.HyperboloidPlane.hasCurrentSign_translate c

omit d p m in
/-- The class of the plane has the sign `-1` and no other. -/
theorem isClassSign_hyperboloid_iff (σ : ℤ) :
    IsClassSign Hyperbolic.orientationData (Finsupp.single (range circle) 1) 0
      (range fun c : ℝ => translate c planeCurrent) σ ↔ σ = -1 := by
  refine ⟨?_, fun h => ⟨_, ⟨0, rfl⟩, h ▸ hasCurrentSign_hyperboloid 0⟩⟩
  rintro ⟨_, ⟨c, rfl⟩, h⟩
  exact (hasCurrentSign_hyperboloid c).2 σ h.1

omit d p m in
/-- **Every current of index one of the hyperboloid form has one sign** for those data. -/
theorem hasSigns_hyperboloid :
    HasSigns Hyperbolic.orientationData (0 : H1 Manifold3.RadialForm.Space3) := by
  intro p m P hP
  obtain ⟨k, hk, hp⟩ := isAdmissibleOrbitSet_iff.1 p.2.1
  obtain ⟨l, hl, hm⟩ := isAdmissibleOrbitSet_iff.1 m.2.1
  rw [hp, hm] at hP ⊢
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hl with rfl | rfl <;>
    try simp only [Finsupp.single_zero] at hP ⊢
  · simp [unparametrisedModuli_zero_zero] at hP
  · simp [unparametrisedModuli_zero_circle] at hP
  · rw [unparametrisedModuli, image_range_translate_indexOne, mem_singleton_iff] at hP
    subst hP
    exact ⟨-1, (isClassSign_hyperboloid_iff _).2 rfl,
      fun σ h => (isClassSign_hyperboloid_iff σ).1 h⟩
  · simp [unparametrisedModuli_circle_circle] at hP

/-- **A nonzero differential without hypotheses**: for those data the circle goes to minus the
empty set, the homology is zero. -/
theorem differential_hyperboloid_eq (hp : p.1 = Finsupp.single (range circle) 1) (hm : m.1 = 0) :
    differential Hyperbolic.orientationData 0 (Finsupp.single p 1) m = -1 ∧
      Subsingleton (homology Hyperbolic.orientationData (0 : H1 Manifold3.RadialForm.Space3)) := by
  refine ⟨?_, (differential_hyperboloid hasSigns_hyperboloid hp hm).2.2.2⟩
  rw [differential_single_apply (homology_hyperboloid hp hm).1]
  refine integralCount_eq_of_unique (P := range fun c : ℝ => translate c planeCurrent) ?_
    fun σ => ?_
  · rw [hp, hm, unparametrisedModuli, image_range_translate_indexOne]
  · rw [hp, hm]
    exact isClassSign_hyperboloid_iff σ

omit d p m in
/-- **The signs follow the data**: on the hyperboloid two orientation data have opposite counts
from the circle to the empty set and opposite coefficients of the differential there. -/
theorem differential_hyperboloid_reversal :
    ∃ d d' : OrientationData form adaptedStructure,
      ∀ p m : Generator form (0 : H1 Manifold3.RadialForm.Space3),
        p.1 = Finsupp.single (range circle) 1 → m.1 = 0 →
          integralCount d' 0 p m = -integralCount d 0 p m ∧
            differential d' 0 (Finsupp.single p 1) m =
              -differential d 0 (Finsupp.single p 1) m := by
  classical
  obtain ⟨d', h⟩ := exists_reversal (d := Hyperbolic.orientationData) isHyperbolicOrbit_circle
    (show Fin (Hyperbolic.orientationData.framing (range circle) 1).n from (0 : Fin 1))
  refine ⟨Hyperbolic.orientationData, d', fun p m hp hm => ?_⟩
  have hf := (homology_hyperboloid hp hm).1
  have hd := (differential_reversal_apply h isHyperbolicOrbit_circle hf p m).2 (by simp [hp, hm])
  exact ⟨by rwa [differential_single_apply hf, differential_single_apply hf] at hd, hd⟩

end Hyperboloid

/-! ### The empty current -/

/-- The empty current has no sign: its operator has index zero, so nothing frames it by one
equation. -/
theorem not_hasCurrentSign_zero (p m : Set M →₀ ℕ) (σ : ℤ) :
    ¬ HasCurrentSign d p m 0 σ :=
  EmptyManifold.not_hasCurrentSign_zero d p m σ

/-- The sign of a class is the sign of one of its currents, and is not attached to every class:
the empty current has none. -/
theorem not_isClassSign_zero (p m : Set M →₀ ℕ) (σ : ℤ) :
    ¬ IsClassSign d p m {0} σ := by
  rintro ⟨𝒞, h𝒞, h⟩
  exact not_hasCurrentSign_zero p m σ (mem_singleton_iff.1 h𝒞 ▸ h)

/-! ### The manifold without points -/

section Empty

attribute [local instance] emptyChartedSpace

variable [IsManifold (𝓡 3) ∞ Empty]

/-- Orientation data of the manifold without points: nothing is chosen. -/
def emptyData (J : (x : Empty) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) :
    OrientationData emptyForm J :=
  EmptyManifold.orientationData emptyForm J

/-- Without points nothing is counted: in class zero the differential is zero, not the identity. -/
theorem differential_empty {J : (x : Empty) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    (hJ : IsCompatibleStructure emptyForm J) (d : OrientationData emptyForm J) :
    differential d (0 : H1 Empty) = 0 := by
  have hc : integralCount d (0 : H1 Empty) = 0 := by
    funext p m
    exact integralCount_eq_zero (by
      rw [EmptyManifold.generator_eq_zero p, EmptyManifold.generator_eq_zero m]
      exact EmptyManifold.unparametrisedModuli_eq_empty hJ)
  rw [differential, hc]
  exact MonopoleFloer.FloerComplexSanity.matrixEndomorphism_zero

/-- **The manifold without points**: in class zero its embedded contact homology is `ℤ`, and
only that. -/
theorem isEmbeddedContactHomology_empty (V : ModuleCat.{0} ℤ) :
    IsEmbeddedContactHomology emptyForm (0 : H1 Empty) emptyOrientation V ↔
      Nonempty (V ≃ₗ[ℤ] ℤ) := by
  have hzero : ∀ g : Generator emptyForm (0 : H1 Empty), g.1 = 0 :=
    EmptyManifold.generator_eq_zero
  have : Unique (Generator emptyForm (0 : H1 Empty)) :=
    { default := exists_generator_zero.choose
      uniq := fun g => Subtype.ext ((hzero g).trans exists_generator_zero.choose_spec.symm) }
  have hmod : ∀ {J : (x : Empty) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x},
      IsCompatibleStructure emptyForm J → unparametrisedModuli emptyForm J 0 0 = ∅ :=
    EmptyManifold.unparametrisedModuli_eq_empty
  have hiso : ∀ {J : (x : Empty) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x},
      IsCompatibleStructure emptyForm J → ∀ d : OrientationData emptyForm J,
        differential d (0 : H1 Empty) = 0 ∧
          Nonempty (homology d (0 : H1 Empty) ≃ₗ[ℤ] ℤ) := fun {J} hJ d => by
    have hc : integralCount d (0 : H1 Empty) = 0 := by
      funext p m
      exact integralCount_eq_zero (by rw [hzero, hzero]; exact hmod hJ)
    rw [differential, homology, hc]
    exact ⟨MonopoleFloer.FloerComplexSanity.matrixEndomorphism_zero,
      MonopoleFloer.FloerComplexSanity.nonempty_matrixHomology_zero.map fun e =>
        e.trans (Finsupp.uniqueLinearEquiv ℤ ℤ default)⟩
  have hne : Nonempty {J : HeegaardFloer.EndomorphismField (𝓡 3) Empty //
      IsCompatibleStructure emptyForm J} :=
    ⟨⟨fun x => x.elim, fun x => x.elim, fun x => x.elim, fun x => x.elim, fun x => x.elim⟩⟩
  constructor
  · rintro ⟨-, -, -, -, -, G, -, hG, hall⟩
    obtain ⟨J, hJ⟩ := hG.nonempty
    obtain ⟨e⟩ := ((hall J hJ).2.2 (emptyData J.1)).2.2
    exact (hiso J.2 (emptyData J.1)).2.map fun e' => e.toLinearEquiv.symm.trans e'
  · rintro ⟨eV⟩
    refine ⟨inferInstance, inferInstance, ⟨fun x => x.elim, fun x => x.elim⟩,
      ⟨fun _ x => x, ⟨contMDiff_snd, fun _ => rfl, fun x => x.elim⟩, fun x => x.elim⟩, hne,
      univ, IsGδ.univ, dense_univ, fun J _ => ⟨fun p => ⟨toFinite _, fun m => ?_⟩,
        ⟨emptyData J.1⟩, fun d => ⟨fun p m P hP => ?_, ?_, ?_⟩⟩⟩
    · simp [hzero, hmod J.2]
    · rw [hzero, hzero, hmod J.2] at hP
      exact hP.elim
    · rw [(hiso J.2 d).1]
      simp
    · exact (hiso J.2 d).2.map fun e => (e.trans eV.symm).toModuleIso

/-- Non-example: the zero group is not the homology of the manifold without points. -/
theorem not_isEmbeddedContactHomology_empty_zero :
    ¬ IsEmbeddedContactHomology emptyForm (0 : H1 Empty) emptyOrientation
      (ModuleCat.of ℤ (Fin 0 → ℤ)) := by
  rw [isEmbeddedContactHomology_empty]
  rintro ⟨e⟩
  exact one_ne_zero (e.symm.injective (Subsingleton.elim (e.symm 1) (e.symm 0)))

/-- Non-example: neither is the group of order two, the homology modulo two. -/
theorem not_isEmbeddedContactHomology_empty_modTwo :
    ¬ IsEmbeddedContactHomology emptyForm (0 : H1 Empty) emptyOrientation
      (ModuleCat.of ℤ (ZMod 2)) := by
  rw [isEmbeddedContactHomology_empty]
  rintro ⟨e⟩
  have h := congrArg e (show (2 : ℤ) • (e.symm 1) = 0 from by
    rw [two_smul]; exact ZModModule.add_self (e.symm 1))
  rw [map_smul, e.apply_symm_apply, map_zero] at h
  simp at h

end Empty

/-! ### The relation -/

/-- The classes split the complexes: an orbit set is a generator in one class only. -/
theorem class_eq_of_generator_eq [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
    (hα : Manifold3.IsContactForm o α) (hn : Manifold3.IsNondegenerateReeb α) {Γ' : H1 M}
    (g : Generator α Γ) (g' : Generator α Γ') (h : g.1 = g'.1) : Γ = Γ' := by
  obtain ⟨φ, hφ, -⟩ := hn
  exact Manifold3.ReebOrbitSanity.hasOrbitSetClass_unique hα hφ g.2.2 (h ▸ g'.2.2)

/-- So the empty orbit set generates the complex of class zero only. -/
theorem generator_ne_zero_of_class_ne_zero [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
    (hα : Manifold3.IsContactForm o α) (hn : Manifold3.IsNondegenerateReeb α) (hΓ : Γ ≠ 0)
    (g : Generator α Γ) : g.1 ≠ 0 := fun h =>
  hΓ (class_eq_of_generator_eq hα hn g exists_generator_zero.choose
    (h.trans exists_generator_zero.choose_spec.symm))

/-- The relation is kept by isomorphisms of the group. -/
theorem isEmbeddedContactHomology_of_iso {o : Manifold.Orientation (𝓡 3) M}
    {V W : ModuleCat.{0} ℤ} (h : IsEmbeddedContactHomology α Γ o V) (e : V ≅ W) :
    IsEmbeddedContactHomology α Γ o W := by
  obtain ⟨h1, h2, h3, h4, h5, G, hG, hGd, hall⟩ := h
  refine ⟨h1, h2, h3, h4, h5, G, hG, hGd, fun J hJ => ⟨(hall J hJ).1, (hall J hJ).2.1,
    fun d => ⟨((hall J hJ).2.2 d).1, ((hall J hJ).2.2 d).2.1, ?_⟩⟩⟩
  exact ((hall J hJ).2.2 d).2.2.map fun e' => e' ≪≫ e

/-- **The choices do not matter**: two groups that satisfy the relation are isomorphic.  The
manifold is compact, so the compatible structures form a Baire space, and the two generic sets
have a structure in common. -/
theorem nonempty_iso_of_isEmbeddedContactHomology {o : Manifold.Orientation (𝓡 3) M}
    {V W : ModuleCat.{0} ℤ} (hV : IsEmbeddedContactHomology α Γ o V)
    (hW : IsEmbeddedContactHomology α Γ o W) : Nonempty (V ≅ W) := by
  obtain ⟨hc, -, -, -, hne, G, hG, hGd, hall⟩ := hV
  obtain ⟨-, -, -, -, -, G', hG', hGd', hall'⟩ := hW
  have := GaugeAnalysis.CompatibleStructure.baireSpace (α := α)
  obtain ⟨J', hJ, hJ'⟩ := (hGd.inter_of_Gδ hG hG' hGd').nonempty
  obtain ⟨-, ⟨d'⟩, hd⟩ := hall J' hJ
  obtain ⟨e⟩ := (hd d').2.2
  obtain ⟨e'⟩ := ((hall' J' hJ').2.2 d').2.2
  exact ⟨e.symm ≪≫ e'⟩

/-- So the relation fixes the group: the groups that satisfy it are those isomorphic to one. -/
theorem isEmbeddedContactHomology_iff_nonempty_iso {o : Manifold.Orientation (𝓡 3) M}
    {V W : ModuleCat.{0} ℤ} (hV : IsEmbeddedContactHomology α Γ o V) :
    IsEmbeddedContactHomology α Γ o W ↔ Nonempty (V ≅ W) :=
  ⟨nonempty_iso_of_isEmbeddedContactHomology hV,
    fun ⟨e⟩ => isEmbeddedContactHomology_of_iso hV e⟩

/-- A class without admissible orbit sets has no homology but zero. -/
theorem subsingleton_of_isEmpty_generator [IsEmpty (Generator α Γ)]
    {o : Manifold.Orientation (𝓡 3) M}
    {V : ModuleCat.{0} ℤ} (h : IsEmbeddedContactHomology α Γ o V) : Subsingleton V := by
  obtain ⟨-, -, -, -, hJ, G, -, hG, hall⟩ := h
  obtain ⟨J', hJ'⟩ := hG.nonempty
  obtain ⟨-, ⟨d'⟩, hd⟩ := hall J' hJ'
  obtain ⟨e⟩ := (hd d').2.2
  have : Subsingleton (homology d' Γ) := by
    show Subsingleton (MonopoleFloer.matrixHomology (integralCount d' Γ))
    unfold MonopoleFloer.matrixHomology
    infer_instance
  exact e.toLinearEquiv.symm.injective.subsingleton

/-- Non-example: the tube is not compact, so it has no embedded contact homology. -/
theorem not_isEmbeddedContactHomology_tube (s : ℝ) (Γ : H1 Manifold3.SolidTube)
    (o : Manifold.Orientation (𝓡 3) Manifold3.SolidTube) (V : ModuleCat.{0} ℤ) :
    ¬ IsEmbeddedContactHomology (Manifold3.SaddleTube.saddleForm s) Γ o V := by
  rintro ⟨hc, -⟩
  have hb : Continuous fun q : Manifold3.SolidTube => q.1.1 :=
    (continuous_fst.comp continuous_fst :
      Continuous fun q : (ℝ × ℝ) × UnitAddCircle => q.1.1)
  obtain ⟨B, hB⟩ := (isCompact_range hb).bddAbove
  have : B + 1 ≤ B := hB ⟨((B + 1, 0), 0), rfl⟩
  linarith

/-- Non-example: the zero form is no contact form. -/
theorem not_isEmbeddedContactHomology_zero [Nonempty M] (o : Manifold.Orientation (𝓡 3) M)
    (V : ModuleCat.{0} ℤ) : ¬ IsEmbeddedContactHomology (fun _ => 0) Γ o V := by
  rintro ⟨-, -, -, ⟨φ, hφ, -⟩, -⟩
  exact zero_ne_one (((hφ.2.2 (Classical.arbitrary M)).2 0).1)

/-- The clause that compatible structures exist excludes no manifold: on a closed one with a
contact form there is one. -/
theorem nonempty_compatibleStructure [T2Space M] [CompactSpace M]
    {o : Manifold.Orientation (𝓡 3) M} (hα : Manifold3.IsContactForm o α) :
    Nonempty {J : HeegaardFloer.EndomorphismField (𝓡 3) M // IsCompatibleStructure α J} :=
  let ⟨J', hJ'⟩ := GaugeAnalysis.exists_isCompatibleStructure hα
  ⟨⟨J', hJ'⟩⟩

/-! ### The three-sphere -/

/-- **Without hyperbolic orbits** all curves have an even index, so a generic structure has no
currents of index one: the homology is the free abelian group on the orbit sets of the class. -/
theorem isEmbeddedContactHomology_iff_of_elliptic [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡 3) M} (hα : Manifold3.IsContactForm o α)
    (hn : Manifold3.IsNondegenerateReeb α) (hh : ∀ C, ¬ Manifold3.IsHyperbolicOrbit α C)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (V : ModuleCat.{0} ℤ) :
    IsEmbeddedContactHomology α Γ o V ↔ Nonempty (V ≃ₗ[ℤ] (Generator α Γ →₀ ℤ)) := by
  have hfree : IsEmbeddedContactHomology α Γ o (ModuleCat.of ℤ (Generator α Γ →₀ ℤ)) := by
    obtain ⟨J, hJ⟩ := GaugeAnalysis.exists_isCompatibleStructure hα
    obtain ⟨G, hG, hGd, h⟩ := exists_isGδ_unparametrisedModuli_eq_empty hα hn hh he
    refine ⟨‹_›, ‹_›, hα, hn, ⟨⟨J, hJ⟩⟩, G, hG, hGd, fun J hJ =>
      ⟨fun p => ⟨by simp [h J hJ], fun m => by simp [h J hJ]⟩,
        nonempty_orientationData hα hn J.2, fun d => ?_⟩⟩
    have hc : integralCount d Γ = 0 := by
      funext p m
      exact integralCount_eq_zero (h J hJ p.1 m.1)
    have hd : differential d Γ = 0 := by
      show MonopoleFloer.matrixEndomorphism (integralCount d Γ) = 0
      rw [hc, MonopoleFloer.FloerComplexSanity.matrixEndomorphism_zero]
    have hH : Nonempty (MonopoleFloer.matrixHomology (integralCount d Γ) ≃ₗ[ℤ]
        (Generator α Γ →₀ ℤ)) := by
      rw [hc]
      exact MonopoleFloer.FloerComplexSanity.nonempty_matrixHomology_zero
    exact ⟨fun p m P hP => by simp [h J hJ] at hP, by rw [hd, LinearMap.comp_zero],
      hH.map LinearEquiv.toModuleIso⟩
  rw [isEmbeddedContactHomology_iff_nonempty_iso hfree]
  exact ⟨fun ⟨i⟩ => ⟨i.toLinearEquiv.symm⟩, fun ⟨i⟩ => ⟨i.symm.toModuleIso⟩⟩

/-- **The three-sphere**, as the boundary of an irrational ellipsoid, has two closed orbits, both
elliptic, and its embedded contact homology over the integers is the free abelian group on the
pairs of their multiplicities. -/
theorem isEmbeddedContactHomology_ellipsoid {c : ℝ} (hc : 0 < c) (hi : Irrational c)
    (Γ : H1 Manifold3.ContactSanity.S3) (V : ModuleCat.{0} ℤ) :
    IsEmbeddedContactHomology (Supplements.EllipsoidSphere.form c) Γ
        (Manifold.sphereOrientation 3) V ↔ Nonempty (V ≃ₗ[ℤ] (ℕ × ℕ →₀ ℤ)) := by
  rw [isEmbeddedContactHomology_iff_of_elliptic
    (Supplements.EllipsoidSphere.isContactForm_form hc)
    (Supplements.EllipsoidSphere.isNondegenerateReeb_form hc hi)
    (Supplements.EllipsoidSphere.not_isHyperbolicOrbit hc) Manifold.isLocalFrameOn_quatFrame]
  let e := Finsupp.domLCongr (R := ℤ) (M := ℤ)
    (Supplements.EllipsoidSphere.generatorEquiv hc hi Γ)
  exact ⟨fun ⟨f⟩ => ⟨f.trans e⟩, fun ⟨f⟩ => ⟨f.trans e.symm⟩⟩

/-- Non-example: so the homology of the three-sphere has no finite rank. -/
theorem not_isEmbeddedContactHomology_ellipsoid {c : ℝ} (hc : 0 < c) (hi : Irrational c)
    (Γ : H1 Manifold3.ContactSanity.S3) (n : ℕ) :
    ¬ IsEmbeddedContactHomology (Supplements.EllipsoidSphere.form c) Γ
      (Manifold.sphereOrientation 3) (ModuleCat.of ℤ (Fin n → ℤ)) := by
  rw [isEmbeddedContactHomology_ellipsoid hc hi]
  rintro ⟨e⟩
  have := Module.Finite.equiv e
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℤ) (ι := ℕ × ℕ))
  exact _root_.not_finite (ℕ × ℕ)

end FarFloer.Taubes.HomologySanity

end
