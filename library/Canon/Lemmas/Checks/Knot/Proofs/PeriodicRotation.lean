/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Knot.Periodic.Proofs.Position
import Canon.Knot.Periodic.Proofs.Rotation
import Canon.Lemmas.Knot.Periodic.FixedOrientation
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily

/-!
# Periodic links, actions of a cyclic group and rotations of space

A periodic link is defined by a semi-free action of a cyclic group on the 3-sphere: the fixed points
form an unknot off the link, and the link is invariant.  Such an action preserves orientation and is
by rotations in suitable coordinates, so the link is, up to isotopy, invariant under a rotation of
space and disjoint from its axis.

## Main results

* `Checks.isPeriodicSymmetry_iff_fixedPoints`: a diffeomorphism of order `p` that leaves the link
  invariant and whose fixed points form an unknotted circle off the link is a symmetry of period
  `p`.
* `Checks.isPeriodicSymmetry_iff_of_prime`: the same for a prime `p`, where it is enough that the
  `p`-th power is the identity.
* `Checks.isPeriodicSymmetry_iff`: the symmetries of period `p` are the generators of such actions
  of the cyclic group of order `p`.
* `Checks.exists_isRotationInvariant`: for prime `p` an oriented link carried to itself by such a
  diffeomorphism is isotopic to a link of space invariant under the rotation of order `p`.
* `Checks.isPeriodic_iff_exists_rotation`: the periodic links are, up to isotopy, the links of space
  that are disjoint from an axis and invariant under the rotation of order `p` about it.
-/

noncomputable section

open scoped Manifold ContDiff Pointwise
open Metric Real Knot AddAction

namespace Checks

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The points of the axis are fixed by every rotation. -/
private theorem sphereTurn_eq_self (θ : ℝ) {x : S3} (hx : x ∈ Link.poleCircle.carrier) :
    sphereTurn θ x = x := by
  obtain ⟨h0, h1⟩ := mem_carrier_poleCircle_iff.1 hx
  refine Subtype.ext ((coe_sphereTurn θ x).trans ?_)
  ext k
  fin_cases k <;> simp [fourTurnBy, h0, h1]

variable {n p : ℕ} {h φ : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3} {θ : ℝ}

/-- The iterates of a map that is a rotation in some coordinates. -/
private theorem iterate_of_sphereTurn (hφ : ∀ x, φ (h x) = sphereTurn θ (φ x)) (m : ℕ) (x : S3) :
    φ ((⇑h)^[m] x) = sphereTurn (m * θ) (φ x) := by
  rw [← sphereTurn_iterate]
  exact (Function.Semiconj.iterate_right (f := φ) (ga := h) (gb := sphereTurn θ) hφ m) x

/-- The angle `2 π k m / p` is a whole number of turns only if `p` divides `k m`. -/
private theorem cos_ne_one {k m : ℕ} (hp : 0 < p) (hd : ¬ p ∣ k * m) :
    cos (m * (2 * π * k / p)) ≠ 1 := by
  have h1 := cos_turn_ne_one hp hd
  rwa [show ((k * m : ℕ) : ℝ) * (2 * π / p) = m * (2 * π * k / p) by push_cast; ring] at h1

/-- A map that is a rotation of order `p` in suitable oriented coordinates, fixes no point of the
link and leaves it invariant is a symmetry of period `p`. -/
private theorem isPeriodicSymmetry_of_sphereTurn (hp : 2 ≤ p) {k : ℕ} (hk : k.Coprime p)
    {L : Link (𝓡 3) S3 n}
    (hφ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) φ)
    (hrot : ∀ x, φ (h x) = sphereTurn (2 * π * k / p) (φ x)) (hoff : ∀ x ∈ L.carrier, h x ≠ x)
    (hinv : h '' L.carrier = L.carrier) : L.IsPeriodicSymmetry p h := by
  have hd : ∀ f : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3, MDifferentiable (𝓡 3) (𝓡 3) f :=
    fun f => f.contMDiff.mdifferentiable (by simp)
  have hφ' : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) φ.symm :=
    hφ.of_inverse φ.apply_symm_apply (hd φ) (hd φ.symm)
  have hne : ∀ m, 0 < m → m < p → cos (m * (2 * π * k / p)) ≠ 1 := fun m hm hmp =>
    cos_ne_one (by omega) fun hdvd =>
      absurd (Nat.le_of_dvd hm (hk.symm.dvd_of_dvd_mul_left hdvd)) (by omega)
  refine ⟨by omega, ?_, funext fun x => φ.injective ?_, fun m hm hmp he => ?_,
    ⟨Link.poleCircle.mapDiffeo φ.symm, (Link.isotopicB_mapDiffeo_sphere _ _ hφ').trans
      Link.poleCircle_isotopic_unknot_toSphere, ?_⟩,
    ⟨φ, k, hφ, hk, fun x => (congrArg Subtype.val (hrot x)).trans (coe_sphereTurn _ _)⟩, hoff, hinv⟩
  · have hh : ⇑h = (φ.symm ∘ sphereTurn (2 * π * k / p)) ∘ φ := funext fun x => by simp [← hrot x]
    rw [hh]
    exact (hφ'.comp (preserves_sphereTurn _) (hd _) (hd _)).comp hφ ((hd _).comp (hd _)) (hd _)
  · have hp0 : (p : ℝ) ≠ 0 := by positivity
    show φ _ = φ _
    rw [iterate_of_sphereTurn hrot, mul_div_cancel₀ _ hp0, mul_comm (2 * π)]
    exact congrFun (sphereTurn_two_pi_mul k) _
  · have h0 := iterate_of_sphereTurn hrot m (φ.symm (unknot.toSphere 0 0))
    rw [he, id, φ.apply_symm_apply] at h0
    have h1 := (mem_carrier_poleCircle_iff.1 ((sphereTurn_eq_self_iff (hne m hm hmp)).1 h0.symm)).1
    rw [Link.coe_unknot_toSphere_apply] at h1
    simp at h1
  · rw [Link.carrier_mapDiffeo]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine φ.injective (show φ _ = φ _ from ?_)
      rw [hrot, φ.apply_symm_apply]
      exact sphereTurn_eq_self _ hy
    · intro hx
      refine ⟨φ x, (sphereTurn_eq_self_iff (θ := 2 * π * k / p)
        (by simpa using hne 1 one_pos hp)).1 ?_, φ.symm_apply_apply x⟩
      rw [← hrot]
      exact congrArg φ hx

/-- **Periodic symmetries by their fixed points.**  A diffeomorphism of the 3-sphere is a symmetry
of period `p` of the link `L` if and only if it has order exactly `p`, its fixed points form an
unknotted circle, `L` is disjoint from the circle and `L` is invariant.  It then preserves
orientation and is a rotation about the circle in suitable coordinates. -/
theorem isPeriodicSymmetry_iff_fixedPoints (L : Link (𝓡 3) S3 n) (h : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3) :
    L.IsPeriodicSymmetry p h ↔
      0 < p ∧ (⇑h)^[p] = id ∧ (∀ k, 0 < k → k < p → (⇑h)^[k] ≠ id) ∧
        (∃ A : Link (𝓡 3) S3 1, A.IsotopicB unknot.toSphere ∧ A.carrier = {x | h x = x}) ∧
        (∀ x ∈ L.carrier, h x ≠ x) ∧ h '' L.carrier = L.carrier := by
  constructor
  · rintro ⟨hp, -, hper, hmin, hA, -, hoff, hinv⟩
    exact ⟨hp, hper, hmin, hA, hoff, hinv⟩
  · rintro ⟨hp, hper, hmin, ⟨A, hA, hfix⟩, hoff, hinv⟩
    obtain ⟨T⟩ := Tube.nonempty_sphere A
    have := Manifold.connectedSpace_sphere 3
    have hor := FurtherNotions.PeriodicLinks.preserves_of_fixedPoints_eq T
      (Manifold.sphereOrientation 3) h hp.ne' hper hfix.symm
    exact ⟨hp, hor, hper, hmin, ⟨A, hA, hfix⟩,
      exists_rotation_coordinates hp h hor hper hmin hA hfix, hoff, hinv⟩

/-- A knot does not fill the sphere. -/
private theorem exists_notMem_carrier (A : Link (𝓡 3) S3 1) : ∃ x, x ∉ A.carrier := by
  obtain ⟨T⟩ := Tube.nonempty_sphere A
  exact ⟨_, T.mem_complement 0 0 one_ne_zero⟩

/-- **Periodic symmetries of prime order.**  For a prime `p` a diffeomorphism of the 3-sphere is a
symmetry of period `p` of the link `L` if and only if its `p`-th power is the identity, `L` is
invariant, and its fixed points form an unknotted circle off `L`. -/
theorem isPeriodicSymmetry_iff_of_prime (hp : p.Prime) (L : Link (𝓡 3) S3 n)
    (h : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3) :
    L.IsPeriodicSymmetry p h ↔ (⇑h)^[p] = id ∧ h '' L.carrier = L.carrier ∧
      (∀ x ∈ L.carrier, h x ≠ x) ∧
        ∃ A : Link (𝓡 3) S3 1, A.IsotopicB unknot.toSphere ∧ A.carrier = {x | h x = x} := by
  rw [isPeriodicSymmetry_iff_fixedPoints]
  constructor
  · rintro ⟨-, hper, -, hA, hoff, hinv⟩
    exact ⟨hper, hinv, hoff, hA⟩
  · rintro ⟨hper, hinv, hoff, A, hA, hfix⟩
    refine ⟨hp.pos, hper, fun k hk hkp he => ?_, ⟨A, hA, hfix⟩, hoff, hinv⟩
    obtain ⟨x, hx⟩ := exists_notMem_carrier A
    have h1 : Function.IsPeriodicPt h (k.gcd p) x :=
      (show Function.IsPeriodicPt h k x from congrFun he x).gcd (congrFun hper x)
    rw [(Nat.coprime_of_lt_prime hk.ne' hkp hp).symm.gcd_eq_one] at h1
    exact hx (hfix.ge h1)

/-- **Periodic links in a position invariant under a rotation.**  For a prime `p`, an oriented link
that a diffeomorphism of order `p` of the 3-sphere carries to itself with its orientation, the
fixed points being an unknotted circle off the link, is isotopic to a link of space that is
invariant under the rotation of order `p` about an axis off the link. -/
theorem exists_isRotationInvariant (hp : p.Prime) (L : Link (𝓡 3) S3 n) (h : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3)
    (hper : (⇑h)^[p] = id) {A : Link (𝓡 3) S3 1} (hA : A.IsotopicB unknot.toSphere)
    (hfix : A.carrier = {x | h x = x}) (hoff : Disjoint L.carrier A.carrier)
    (hL : L.IsPreservedBy h) :
    ∃ L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      L₁.IsRotationInvariant p ∧ L.IsotopicB L₁.toSphere :=
  ((isPeriodicSymmetry_iff_of_prime hp L h).2 ⟨hper, hL.1,
    fun _ hx hf => Set.disjoint_left.1 hoff hx (hfix.ge hf), A, hA, hfix⟩).exists_rotationInvariant
      hp hL

/-- A map whose `p`-th power is the identity generates an action of the cyclic group `ZMod p`. -/
private theorem exists_addAction (h : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3) (hp : (⇑h)^[p] = id) :
    ∃ _ : AddAction (ZMod p) S3, ∀ x : S3, (1 : ZMod p) +ᵥ x = h x := by
  let f : { f : ℤ →+ Additive (Equiv.Perm S3) // f p = 0 } :=
    ⟨zmultiplesHom _ (Additive.ofMul h.toEquiv), by
      refine Additive.toMul.injective (Equiv.ext fun x => ?_)
      have hx : (h.toEquiv ^ p) x = (⇑h)^[p] x := by rw [Equiv.Perm.coe_pow]; rfl
      simpa [hx] using congrFun hp x⟩
  refine ⟨AddAction.compHom S3 (ZMod.lift p f), fun x => ?_⟩
  have h' := congrArg (fun g : Additive (Equiv.Perm S3) => g.toMul x) (ZMod.lift_coe p f 1)
  rw [Int.cast_one] at h'
  exact h'.trans (by simp [f])

/-- In an action of a cyclic group the elements act by the iterates of the generator. -/
private theorem natCast_vadd [AddAction (ZMod p) S3] (h1 : ∀ x : S3, (1 : ZMod p) +ᵥ x = h x)
    (m : ℕ) (x : S3) : (m : ZMod p) +ᵥ x = (⇑h)^[m] x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, add_comm, add_vadd, ih, h1, Function.iterate_succ_apply']

/-- The fixed points of the action are those of the generator. -/
private theorem mem_fixedPoints_iff [NeZero p] [AddAction (ZMod p) S3]
    (h1 : ∀ x : S3, (1 : ZMod p) +ᵥ x = h x) {x : S3} :
    x ∈ fixedPoints (ZMod p) S3 ↔ h x = x := by
  refine ⟨fun hx => (h1 x).symm.trans (hx 1), fun hx g => ?_⟩
  rw [← ZMod.natCast_zmod_val g, natCast_vadd h1]
  exact Function.iterate_fixed hx _

/-- **The definition of a periodic link by an action.**  A diffeomorphism `h` of the 3-sphere is a
symmetry of period `p` of the link `L` if and only if the cyclic group of order `p` acts on the
sphere with `h` as its generator, semi-freely, such that the fixed points form an unknot, `L` is
disjoint from them and `L` is invariant. -/
theorem isPeriodicSymmetry_iff [NeZero p] (L : Link (𝓡 3) S3 n) (h : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3) :
    L.IsPeriodicSymmetry p h ↔
      ∃ _ : AddAction (ZMod p) S3, (∀ x : S3, (1 : ZMod p) +ᵥ x = h x) ∧
        (∀ x : S3, stabilizer (ZMod p) x = ⊥ ∨ x ∈ fixedPoints (ZMod p) S3) ∧
        (∃ A : Link (𝓡 3) S3 1, A.IsotopicB unknot.toSphere ∧
          A.carrier = fixedPoints (ZMod p) S3) ∧
        Disjoint L.carrier (fixedPoints (ZMod p) S3) ∧
        ∀ g : ZMod p, g +ᵥ L.carrier = L.carrier := by
  constructor
  · rintro ⟨hp, hor, hper, hmin, ⟨A, hA, hfix⟩, -, hoff, hinv⟩
    obtain ⟨a, h1⟩ := exists_addAction h hper
    refine ⟨a, h1, fun x => ?_, ⟨A, hA, ?_⟩, ?_, fun g => ?_⟩
    · by_cases hx : h x = x
      · exact Or.inr ((mem_fixedPoints_iff h1).2 hx)
      · refine Or.inl ((AddSubgroup.eq_bot_iff_forall _).2 fun g hg => ?_)
        by_contra hg0
        rw [mem_stabilizer_iff, ← ZMod.natCast_zmod_val g, natCast_vadd h1] at hg
        have hd : ¬ p ∣ g.val := fun hd =>
          hg0 ((ZMod.val_eq_zero g).1 (Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt g)))
        exact hx (hfix.le
          (mem_carrier_of_iterate_eq h.contMDiff hor hp.ne' hper hmin hfix.le hd hg))
    · rw [hfix]
      exact Set.ext fun x => (mem_fixedPoints_iff h1).symm
    · exact Set.disjoint_left.2 fun x hx hf => hoff x hx ((mem_fixedPoints_iff h1).1 hf)
    · have hg : (fun x : S3 => g +ᵥ x) = (⇑h)^[g.val] := funext fun x => by
        rw [← natCast_vadd h1, ZMod.natCast_zmod_val]
      rw [← Set.image_vadd, hg, Set.image_iterate_eq]
      exact Function.iterate_fixed hinv _
  · rintro ⟨a, h1, hsemi, ⟨A, hA, hfix⟩, hoff, hinv⟩
    refine (isPeriodicSymmetry_iff_fixedPoints L h).2 ⟨Nat.pos_of_neZero p, funext fun x => ?_,
      fun k hk hkp he => ?_, ⟨A, hA, hfix.trans (Set.ext fun x => mem_fixedPoints_iff h1)⟩,
      fun x hx hf => Set.disjoint_left.1 hoff hx ((mem_fixedPoints_iff h1).2 hf), ?_⟩
    · rw [← natCast_vadd h1, ZMod.natCast_self, zero_vadd, id]
    · obtain ⟨x, hx⟩ := exists_notMem_carrier A
      have h2 : (k : ZMod p) ∈ stabilizer (ZMod p) x := by
        rw [mem_stabilizer_iff, natCast_vadd h1, he, id]
      rw [(hsemi x).resolve_right (hfix ▸ hx), AddSubgroup.mem_bot,
        ZMod.natCast_eq_zero_iff] at h2
      exact absurd (Nat.le_of_dvd hk h2) (by omega)
    · have h' := hinv 1
      rwa [← Set.image_vadd, show (fun x : S3 => (1 : ZMod p) +ᵥ x) = h from funext h1] at h'

/-- The stereographic chart turns the rotation of space into that of the sphere. -/
private theorem sphereTurn_stereoInv (p : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    sphereTurn (2 * π / p) (stereoInv x) = stereoInv (axisTurnBy p x) :=
  Subtype.ext ((coe_sphereTurn _ _).trans (fourTurnBy_stereoInv _ x))

private theorem sphereTurn_add_int_turns (θ : ℝ) (j : ℤ) :
    sphereTurn (θ + j * (2 * π)) = sphereTurn θ :=
  Diffeomorph.ext fun x => Subtype.ext <| by
    rw [coe_sphereTurn, coe_sphereTurn, fourTurnBy, fourTurnBy, cos_add_int_mul_two_pi,
      sin_add_int_mul_two_pi]

/-- A set invariant under the rotation by `2 π k / p`, `k` prime to `p`, is invariant under the
rotation by `2 π / p`. -/
private theorem image_sphereTurn_eq {k : ℕ} (hp : 1 < p) (hk : k.Coprime p) {s : Set S3}
    (hs : sphereTurn (2 * π * k / p) '' s = s) : sphereTurn (2 * π / p) '' s = s := by
  obtain ⟨c, -, hc⟩ := Nat.exists_mul_mod_eq_one_of_coprime hk hp
  have hdm := Nat.div_add_mod (k * c) p
  rw [hc] at hdm
  have hdmR : (k : ℝ) * c = p * ((k * c / p : ℕ) : ℝ) + 1 := by exact_mod_cast hdm.symm
  have hang : (c : ℝ) * (2 * π * k / p) = 2 * π / p + ((k * c / p : ℕ) : ℤ) * (2 * π) := by
    have : (p : ℝ) ≠ 0 := by positivity
    rw [Int.cast_natCast]
    field_simp
    linear_combination hdmR
  rw [← sphereTurn_add_int_turns _ ((k * c / p : ℕ) : ℤ), ← hang, ← sphereTurn_iterate,
    Set.image_iterate_eq]
  exact Function.iterate_fixed hs c

/-- **The definition of a periodic link by a rotation.**  A link in the 3-sphere has period `p` if
and only if `p ≥ 2` and it is isotopic to a link of space that is invariant under the rotation of
order `p` about an axis and disjoint from the axis. -/
theorem isPeriodic_iff_exists_rotation (L : Link (𝓡 3) S3 n) :
    L.IsPeriodic p ↔ 2 ≤ p ∧ ∃ L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L₀.toSphere ∧ axisTurnBy p '' L₀.carrier = L₀.carrier ∧
        ∀ x ∈ L₀.carrier, ¬ IsOnAxis x := by
  constructor
  · rintro ⟨h, hp, -, hper, hmin, ⟨A, hA, hfix⟩, ⟨φ, k, hφ, hk, hrot⟩, hoff, hinv⟩
    have hrot' : ∀ x, φ (h x) = sphereTurn (2 * π * k / p) (φ x) :=
      fun x => Subtype.ext ((hrot x).trans (coe_sphereTurn _ _).symm)
    have hp2 : 2 ≤ p := by
      by_contra hlt
      obtain rfl : p = 1 := by omega
      obtain ⟨x, hx⟩ := exists_notMem_carrier A
      exact hx (hfix ▸ congrFun hper x)
    have hcar : ∀ x ∈ (L.mapDiffeo φ).carrier, x ∉ Link.poleCircle.carrier := by
      rw [Link.carrier_mapDiffeo]
      rintro _ ⟨x, hx, rfl⟩ hx'
      exact hoff x hx (φ.injective ((hrot' x).trans (sphereTurn_eq_self _ hx')))
    obtain ⟨L₀, hL₀, -⟩ := Link.exists_toSphere_eq (L.mapDiffeo φ) fun i t he =>
      hcar _ (Set.mem_iUnion.2 ⟨i, t, rfl⟩) (mem_carrier_poleCircle_iff.2 (by
        rw [he]; simp [spherePole]))
    refine ⟨hp2, L₀, hL₀ ▸ (Link.isotopicB_mapDiffeo_sphere L φ hφ).symm, ?_, fun x hx hax => ?_⟩
    · have himg : sphereTurn (2 * π * k / p) '' (L.mapDiffeo φ).carrier =
          (L.mapDiffeo φ).carrier := by
        rw [Link.carrier_mapDiffeo, Set.image_image]
        simp only [← hrot']
        rw [← Set.image_image φ h, hinv]
      replace himg := image_sphereTurn_eq hp2 hk himg
      rw [← hL₀, Link.carrier_toSphere, Set.image_image] at himg
      simp only [sphereTurn_stereoInv] at himg
      rw [← Set.image_image stereoInv (axisTurnBy p)] at himg
      exact Set.image_injective.2 stereoInv_injective himg
    · refine hcar (stereoInv x) ?_ (mem_carrier_poleCircle_iff.2 ?_)
      · rw [← hL₀, Link.carrier_toSphere]
        exact Set.mem_image_of_mem _ hx
      · rw [stereoInv_apply]
        simp [hax.1, hax.2]
  · rintro ⟨hp2, L₀, hL, hinv, hoff⟩
    obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hL.exists_diffeomorph_family_sphere
    have hor := (Manifold.sphereOrientation 3).preserves_of_diffeomorph_family ψ hψ hψ0 1
    have hcar : L₀.toSphere.carrier = ψ 1 '' L.carrier := by
      rw [← Link.carrier_mapDiffeo, show L.mapDiffeo (ψ 1) = L₀.toSphere from Link.ext hψ1]
    rw [Link.carrier_toSphere] at hcar
    have hrot : ∀ x, ψ 1 ((((ψ 1).trans (sphereTurn (2 * π / p))).trans (ψ 1).symm) x) =
        sphereTurn (2 * π * (1 : ℕ) / p) (ψ 1 x) := fun x => by simp
    refine ⟨_, isPeriodicSymmetry_of_sphereTurn hp2 (Nat.coprime_one_left p) hor hrot
      (fun x hx hf => ?_) (Set.image_injective.2 (ψ 1).injective ?_)⟩
    · have h1 := hrot x
      rw [hf] at h1
      have hc : cos (2 * π * (1 : ℕ) / p) ≠ 1 := by
        have h2 : ¬ p ∣ 1 * 1 := fun hdvd => absurd (Nat.le_of_dvd one_pos hdvd) (by omega)
        simpa using cos_ne_one (by omega) h2
      obtain ⟨h2, h3⟩ := mem_carrier_poleCircle_iff.1 ((sphereTurn_eq_self_iff hc).1 h1.symm)
      obtain ⟨y, hy, hyx⟩ := hcar ▸ Set.mem_image_of_mem (ψ 1) hx
      have hne : ‖y‖ ^ 2 + 1 ≠ 0 := by positivity
      rw [← hyx] at h2 h3
      exact hoff y hy ⟨by simpa [stereoInv_apply, hne] using h2,
        by simpa [stereoInv_apply, hne] using h3⟩
    · show ψ 1 '' _ = ψ 1 '' _
      rw [Set.image_image]
      simp only [hrot, Nat.cast_one, mul_one]
      rw [← Set.image_image (sphereTurn (2 * π / p)) (ψ 1), ← hcar, Set.image_image]
      simp only [sphereTurn_stereoInv]
      rw [← Set.image_image stereoInv (axisTurnBy p), hinv]

end Checks
