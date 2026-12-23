/-
Tests for `Canon.Export.Surgery.FieldCharge`.
-/
import Canon.Export.Surgery.FieldCharge
import Canon.Lemmas.CGP.EmptyLink
import Canon.Lemmas.EulerStructure.ChargeDetermined
import Canon.Lemmas.EulerStructure.SphereCharge
import Canon.Lemmas.EulerStructure.UnknotCharge
import Canon.Lemmas.EulerStructure.ZeroSurgery.Values
import Canon.Lemmas.EulerStructure.ZeroSurgeryCharge
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.Manifold3.SurgeryMapOrientation

/-!
# Tests for the charges of a field on a surgery presentation

* With the parity of the integers the relation is that of a presented Euler structure.
* The 3-sphere, presented by the empty link and by the unknot with framing `-1`; the zero field
  has no charges, and with the reversed orientation no field has any.
* The relation only depends on the class of the field.
* On the surgery on the unknot with framing `0` the exponents obey the congruence of a charge:
  they are odd, so no field has the exponent `0` or any even one.
* On the surgery on the unknot with framing `0` the sign and the value of the charge are fixed:
  a field of charge `-1` carried from minus the rotation does not have the charge `1`.
-/

namespace Export

open scoped Manifold ContDiff
open Set Metric SmoothEulerStructure Manifold3 Manifold3.IsChargeStructure

section FieldChargeTests

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {o : Manifold.Orientation (𝓡 3) M} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {k : Fin n → ℤ} {u u' : ∀ x : M, TangentSpace (𝓡 3) x}

/-- Link. With the parity of the integers the relation is that of an Euler structure presented
by a charge, for the class of the field. -/
theorem hasCharges_and_isCharge_iff (hu : IsRelativeVectorField (𝓡 3) u) :
    HasCharges o Tb φ u k ∧ IsCharge L k ↔
      Manifold3.IsChargeStructure o Tb φ k (SmoothEulerStructure.mk u hu) := by
  constructor
  · rintro ⟨⟨hS, _, h⟩, hk⟩
    exact ⟨hS, hk, h⟩
  · rintro ⟨hS, hk, h⟩
    exact ⟨⟨hS, hu, h⟩, hk⟩

/-- Property. The charges of a field are those of every field of its class. -/
theorem HasCharges.congr (h : HasCharges o Tb φ u k) (hu' : IsRelativeVectorField (𝓡 3) u')
    (he : ∀ hu : IsRelativeVectorField (𝓡 3) u,
      SmoothEulerStructure.mk u hu = SmoothEulerStructure.mk u' hu') :
    HasCharges o Tb φ u' k := by
  obtain ⟨hS, hu, v, K, Tb', u₀, u₁, G, hG, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨hS, hu', v, K, Tb', u₀, u₁, G, hG, h1, h2, h3, h4, h5, h6.trans (he hu)⟩

/-- Property. A field with charges vanishes nowhere. -/
theorem HasCharges.ne_zero (h : HasCharges o Tb φ u k) (x : M) : u x ≠ 0 := by
  obtain ⟨-, hu, -⟩ := h
  exact hu.2.1 x

/-- Failing example. The zero field of a manifold with a point has no charges. -/
theorem not_hasCharges_zero [Nonempty M] :
    ¬ HasCharges o Tb φ (fun _ => 0) k :=
  fun h => h.ne_zero (Classical.arbitrary M) rfl

/-- Example. The field `x ↦ x i` of the 3-sphere has the empty family of charges on the
presentation by the empty link. -/
theorem hasCharges_sphere (k : Fin 0 → ℤ) :
    HasCharges (Manifold.sphereOrientation 3) CGP.emptyTube id
      (fun x => Manifold.quatFrame x (EuclideanSpace.single 0 1)) k :=
  ((hasCharges_and_isCharge_iff _).2 (isChargeStructure_emptyTube k)).1

/-- Example. The field `x ↦ x i` of the 3-sphere has the charges `1` and `-1` on the presentation
by the unknot with framing `-1`. -/
theorem hasCharges_unknot (k : ℤ) (hk : k = 1 ∨ k = -1) :
    HasCharges (Manifold.sphereOrientation 3) (Knot.SphereTube.tube (-1))
      UnknotSurgery.unknotTwist (fun x => Manifold.quatFrame x (EuclideanSpace.single 0 1)) (fun _ => k) :=
  ((hasCharges_and_isCharge_iff _).2 (UnknotCharge.isChargeStructure_unknot k hk)).1

/-- Failing example. Through the identity no field of the 3-sphere with the reversed orientation
has charges on the empty link. -/
theorem not_hasCharges_sphere_neg (k : Fin 0 → ℤ)
    (w : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x) :
    ¬ HasCharges (-Manifold.sphereOrientation 3) CGP.emptyTube id w k := by
  intro h
  refine CGP.isSurgeryMap_id_emptyTube.not_neg
    ⟨⟨⟨EuclideanSpace.single 0 1, by simp⟩, ?_⟩⟩ h.1
  rw [Knot.Link.mem_complement]
  exact fun i => i.elim0

/-- Value. On a surgery on the unknot framed by `0` the field carried from minus the rotation of
the second coordinate has the charge `-1` and not the charge `1`. -/
theorem exists_hasCharges_unknot_zero
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0) 0 1 o
      φ) :
    ∃ v : ∀ x : M, TangentSpace (𝓡 3) x,
      (∀ y ∈ Knot.SphereTube.greatCircle.complement, v (φ y) = mfderiv (𝓡 3) (𝓡 3) φ y
        (Knot.SphereTube.torusField (fun _ => 0) (fun _ => 0) (fun _ => -1) y)) ∧
      HasCharges o (Knot.SphereTube.tube 0) φ v (fun _ => -1) ∧
      ¬ HasCharges o (Knot.SphereTube.tube 0) φ v (fun _ => 1) := by
  obtain ⟨v, hv, hcar, h⟩ := UnknotCharge.exists_isChargeStructure_zero_neg_one hφ
  obtain ⟨σ₁, h₁⟩ := UnknotCharge.exists_isChargeStructure_zero_one hφ
  refine ⟨v, hcar, ((hasCharges_and_isCharge_iff hv).2 h).1, fun h' => ?_⟩
  have := (ZeroSurgery.eq_iff_charge_eq h
    ((hasCharges_and_isCharge_iff hv).1 ⟨h', h₁.2.1⟩)).1 rfl
  exact absurd (congrFun this 0) (by norm_num)

/-- Law. On the surgery on the unknot framed by `0` the congruence of a charge holds without
being asked: the exponents of every field are odd. -/
theorem odd_of_hasCharges_unknot_zero {k : Fin 1 → ℤ}
    (h : HasCharges o (Knot.SphereTube.tube 0) φ u k) :
    IsCharge Knot.SphereTube.greatCircle k ∧ Odd (k 0) := by
  obtain ⟨-, -, v, K, Tb', u₀, u₁, G, hG, hv, -⟩ := h
  obtain ⟨m, hm⟩ : ∃ m, PoleDegree.HasPoleDegree (ChargeDetermined.exteriorDisc v) m := by
    obtain ⟨l, V, ⟨ū, ⟨u', hu', -⟩, -⟩, -⟩ := hv
    rw [Knot.SphereTube.range_collar_tube] at hu'
    exact ChargeDetermined.exists_exterior_degree hu'.1
  have hk : k 0 = 2 * m - 1 := ChargeDetermined.charge_eq_degree hv hm
  refine ⟨fun j => ?_, ⟨m - 1, by omega⟩⟩
  rw [Subsingleton.elim j 0, Fin.sum_univ_one, Knot.Link.sphereLinkingNumber_self]
  exact ⟨m - 1, by omega⟩

/-- Failing example. On the surgery on the unknot framed by `0` no field has the exponent `0`. -/
theorem not_hasCharges_unknot_zero_zero :
    ¬ HasCharges o (Knot.SphereTube.tube 0) φ u (fun _ => 0) := fun h => by
  obtain ⟨-, a, ha⟩ := odd_of_hasCharges_unknot_zero h
  omega

end FieldChargeTests

end Export
