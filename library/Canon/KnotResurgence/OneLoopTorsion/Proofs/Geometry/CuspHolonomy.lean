/-
The completeness equations of fitting shapes.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Geometry.Structure
import Canon.Lemmas.SpineCalculus.OneLoop.CuspPotential

/-!
# Fitting horospheres make the shapes complete

Along a normal loop of a cusp the pairings keep the horospheres, so they multiply the vectors at
the cusp by numbers of modulus one.  Seen from the cusp the sides of the triangles met turn by the
corners cut off, whose product is hence the inverse square of the product of these numbers.  The
product of the pairings has no fixed point, so it is parabolic and the holonomy is one.

## Main results

* `SpineCalculus.isCompleteShape_of_structure`: fitting shapes with the edge equations and a
  structure of their gluing are complete.
-/

noncomputable section

open Matrix Canon Canon.IdealTetrahedron TuraevViro Finset
open scoped MatrixGroups Fin.NatCast Fin.CommRing

namespace SpineCalculus

open GluedTetrahedra

/-- The segment between two points in the plane seen from a third vector. -/
def sightSegment (q x y : Fin 2 → ℂ) : ℂ :=
  vecDet x y / (vecDet q x * vecDet q y)

/-- The segment changes its sign with the order of its ends. -/
theorem sightSegment_swap (q x y : Fin 2 → ℂ) : sightSegment q y x = -sightSegment q x y := by
  rw [sightSegment, sightSegment, vecDet_swap y x, neg_div, mul_comm (vecDet q y)]

/-- A matrix taking three vectors to multiples of three others divides the segment by the square
of the multiplier at the vector it is seen from. -/
theorem sightSegment_mulVec {P : SL(2, ℂ)} {q x y q' x' y' : Fin 2 → ℂ} {u a b : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hq : (P : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ q = u • q')
    (hx : (P : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x = a • x')
    (hy : (P : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ y = b • y') :
    sightSegment q x y = (u ^ 2)⁻¹ * sightSegment q' x' y' := by
  rw [sightSegment, ← IdealGluing.vecDet_mulVec P x y, ← IdealGluing.vecDet_mulVec P q x,
    ← IdealGluing.vecDet_mulVec P q y, hq, hx, hy]
  simp only [vecDet_smul_left, vecDet_smul_right, sightSegment]
  rw [show a * (u * vecDet q' x') * (b * (u * vecDet q' y')) =
      (a * b) * (u ^ 2 * (vecDet q' x' * vecDet q' y')) by ring,
    show b * (a * vecDet x' y') = (a * b) * vecDet x' y' by ring,
    mul_div_mul_left _ _ (mul_ne_zero ha hb), div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- The inverse cross ratio is a quotient of segments. -/
theorem inv_crossRatio_eq {q w x y : Fin 2 → ℂ} (hw : vecDet q w ≠ 0) :
    (crossRatio q w x y)⁻¹ = sightSegment q w x / sightSegment q w y := by
  simp only [crossRatio, sightSegment, div_eq_mul_inv, mul_inv, inv_inv]
  field_simp

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {z : T.Tet → ℂ}
  {g : T.Tet → SL(2, ℂ)} {c : T.Tet → Fin 4 → ℂ}

/-- **Fitting shapes are complete** when their edge equations hold and the pairings lie in a group
without fixed points. -/
theorem isCompleteShape_of_structure (hf : IsFitted T z c)
    (hprod : ∀ e, ∏ t, ∏ j, UpperHalfSpace.edgeParameters (z t) j ^ T.edgeCount e t j = 1)
    {X : Type*} [TopologicalSpace X] (S : Hyperbolic.CompleteStructure X)
    (hpair : ∀ t a, Hyperbolic.moebius ((idealGluing T z g c).pairing t a) ∈ S.Γ) :
    T.IsCompleteShape z := by
  refine ⟨hf.oriented, hf.shape_ne, hprod, fun L => ?_⟩
  let v := placedVector T z g c
  let t : Fin (L.n + 1) → T.Tet := fun i => (L.step i).1
  let π : Fin (L.n + 1) → Equiv.Perm (Fin 4) := fun i => (L.step i).2
  let q : Fin (L.n + 1) → Fin 2 → ℂ := fun i => v (t i) (π i 0)
  let sg : Fin (L.n + 1) → ℂ := fun i => ((Equiv.Perm.sign (π i) : ℤ) : ℂ)
  let σin : Fin (L.n + 1) → ℂ := fun i =>
    sg i * sightSegment (q i) (v (t i) (π i 1)) (v (t i) (π i 3))
  let σout : Fin (L.n + 1) → ℂ := fun i =>
    sg i * sightSegment (q i) (v (t i) (π i 1)) (v (t i) (π i 2))
  have hv : ∀ t {a b : Fin 4}, a ≠ b → vecDet (v t a) (v t b) ≠ 0 :=
    fun t _ _ hab => hf.vecDet_placedVector_ne_zero g t hab
  have hseg : ∀ i a b, a ≠ b → a ≠ 0 → b ≠ 0 →
      sg i * sightSegment (q i) (v (t i) (π i a)) (v (t i) (π i b)) ≠ 0 := fun i a b hab ha hb =>
    mul_ne_zero (by simp [sg]) (div_ne_zero (hv _ ((π i).injective.ne hab))
      (mul_ne_zero (hv _ ((π i).injective.ne ha.symm)) (hv _ ((π i).injective.ne hb.symm))))
  -- the multiplier of each crossing and the segments on its two sides
  have hstep : ∀ i, ∃ u : ℂ, ‖u‖ = 1 ∧
      ((idealGluing T z g c).pairing (t i) (π i 3) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ q i =
        u • q (i + 1) ∧ σout i = (u ^ 2)⁻¹ * σin (i + 1) := by
    intro i
    set P := (idealGluing T z g c).pairing (t i) (π i 3) with hP
    set τ := T.gluingPerm (t i) (π i 3) with hτ
    have hn : (t (i + 1), π (i + 1) 2) = T.neighbourSide (t i) (π i 3) := L.tet_step_succ i
    have hn1 : (T.neighbourSide (t i) (π i 3)).1 = t (i + 1) := (congrArg Prod.fst hn).symm
    have hτ3 : τ (π i 3) = π (i + 1) 2 := by
      rw [hτ, T.gluingPerm_apply_self]
      exact (congrArg Prod.snd hn).symm
    have hτ0 : π (i + 1) 0 = τ (π i 0) := L.vertex_step_succ i
    have hside : ∀ b, b ≠ 3 → ∃ ε : ℂ, ‖ε‖ = 1 ∧
        (P : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v (t i) (π i b) = ε • v (t (i + 1)) (τ (π i b)) := by
      intro b hb
      have h := hf.isFacePairing_pairing g (t i) (π i 3) (π i b) ((π i).injective.ne hb)
      rw [hn1] at h
      obtain ⟨ε, hε, e⟩ := exists_phase_smul_eq
        (ne_zero_of_vecDet_ne_zero (hv (t (i + 1)) (a := τ (π i b)) (b := τ (π i 3))
          (τ.injective.ne ((π i).injective.ne hb)))).1 h
      exact ⟨ε, hε, e⟩
    obtain ⟨u, hu, eu⟩ := hside 0 (by decide)
    obtain ⟨a, ha, ea⟩ := hside 1 (by decide)
    obtain ⟨b, hb, eb⟩ := hside 2 (by decide)
    have hnz : ∀ w : ℂ, ‖w‖ = 1 → w ≠ 0 := fun w hw h0 => by simp [h0] at hw
    refine ⟨u, hu, by rw [eu, ← hτ0], ?_⟩
    show sg i * sightSegment _ _ _ = _
    rw [sightSegment_mulVec (hnz a ha) (hnz b hb) eu ea eb, ← hτ0, mul_left_comm]
    congr 1
    show _ = sg (i + 1) * sightSegment _ _ _
    have hperm : ∀ p p' : Equiv.Perm (Fin 4), ∀ s : Equiv.Perm (Fin 4),
        Equiv.Perm.sign s = -1 → p' 0 = s (p 0) → p' 2 = s (p 3) →
        (p' 1 = s (p 1) ∧ p' 3 = s (p 2) ∧ Equiv.Perm.sign p' = Equiv.Perm.sign p) ∨
        (p' 1 = s (p 2) ∧ p' 3 = s (p 1) ∧ Equiv.Perm.sign p' = -Equiv.Perm.sign p) := by
      intro p p' s hs h0 h2
      have key : ∀ r : Equiv.Perm (Fin 4), r 0 = 0 → r 2 = 3 →
          (r 1 = 1 ∧ r 3 = 2 ∧ Equiv.Perm.sign r = -1) ∨
          (r 1 = 2 ∧ r 3 = 1 ∧ Equiv.Perm.sign r = 1) := by decide +kernel
      have hr : p' = s * p * (p⁻¹ * s⁻¹ * p') := by group
      rcases key (p⁻¹ * s⁻¹ * p') (by simp [Equiv.Perm.mul_apply, h0])
        (by simp [Equiv.Perm.mul_apply, h2]) with ⟨r1, r3, rs⟩ | ⟨r1, r3, rs⟩
      · refine Or.inl ⟨?_, ?_, ?_⟩
        · rw [hr, Equiv.Perm.mul_apply, r1, Equiv.Perm.mul_apply]
        · rw [hr, Equiv.Perm.mul_apply, r3, Equiv.Perm.mul_apply]
        · rw [hr, Equiv.Perm.sign_mul, rs, Equiv.Perm.sign_mul, hs]
          simp
      · refine Or.inr ⟨?_, ?_, ?_⟩
        · rw [hr, Equiv.Perm.mul_apply, r1, Equiv.Perm.mul_apply]
        · rw [hr, Equiv.Perm.mul_apply, r3, Equiv.Perm.mul_apply]
        · rw [hr, Equiv.Perm.sign_mul, rs, Equiv.Perm.sign_mul, hs]
          simp
    rcases hperm (π i) (π (i + 1)) τ (hf.oriented.sign_gluingPerm _ _) hτ0 hτ3.symm with
      ⟨e1, e3, es⟩ | ⟨e1, e3, es⟩
    · rw [e1, e3]
      simp only [sg, es]
      rfl
    · rw [e1, e3, sightSegment_swap]
      simp only [sg, es]
      push_cast
      ring
  choose u hu hmul hstep using hstep
  have hfac : ∀ i, UpperHalfSpace.edgeParameters (z (t i)) (leadingEdge (π i)).parameterIndex ^
      (-(Equiv.Perm.sign (π i) : ℤ)) = σout i / σin i := by
    intro i
    rw [mul_div_mul_left _ _ (by simp [sg]), ← inv_crossRatio_eq (hv _ ((π i).injective.ne
      (show (0 : Fin 4) ≠ 1 by decide)))]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (π i)) with hs | hs
    · rw [hs, hf.crossRatio_placedVector g _ hs]
      simp
    · rw [hs, hf.crossRatio_placedVector_odd g _ hs]
      simp
  have hshift : ∏ i, σin (i + 1) = ∏ i, σin i := Equiv.prod_comp (Equiv.addRight 1) σin
  have hH : L.holonomy z = ((∏ i, u i) ^ 2)⁻¹ := by
    rw [OneLoop.holonomy_eq_prod_edgeParameters hf.shape_ne L, prod_congr rfl fun i _ => hfac i,
        prod_div_distrib,
      prod_congr rfl fun i _ => hstep i, prod_mul_distrib, hshift, mul_div_assoc,
      div_self (prod_ne_zero_iff.2 fun i _ => hseg i 1 3 (by decide) (by decide) (by decide)),
      mul_one, ← prod_pow, prod_inv_distrib]
  -- the product of the pairings fixes the vector at the cusp up to a multiplier
  have hiter : ∀ k : ℕ, ∃ E : SL(2, ℂ), Hyperbolic.moebius E ∈ S.Γ ∧
      (E : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ q 0 =
        (∏ i ∈ range k, u (i : Fin (L.n + 1))) • q (k : Fin (L.n + 1)) := by
    intro k
    induction k with
    | zero => exact ⟨1, by rw [map_one]; exact one_mem _, by simp⟩
    | succ k ih =>
      obtain ⟨E, hE, e⟩ := ih
      refine ⟨(idealGluing T z g c).pairing (t k) (π k 3) * E,
        by rw [map_mul]; exact mul_mem (hpair _ _) hE, ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_mul, ← mulVec_mulVec, e, mulVec_smul, hmul, smul_smul,
        prod_range_succ, Nat.cast_succ]
  obtain ⟨E, hE, e⟩ := hiter (L.n + 1)
  rw [Fin.natCast_self] at e
  have hall : ∏ i ∈ range (L.n + 1), u (i : Fin (L.n + 1)) = ∏ i, u i := by
    rw [← Fin.prod_univ_eq_prod_range]
    simp
  rw [hall] at e
  have hsq := sq_eq_one_of_mulVec_eq E (v := q 0)
    (ne_zero_of_vecDet_ne_zero (hv (t 0) ((π 0).injective.ne (show (0 : Fin 4) ≠ 1 by decide)))).1
    (by rw [norm_prod]; simp [hu]) e fun p hp =>
      (Hyperbolic.moebius_eq_one_iff E).1 (S.free _ hE p hp)
  rw [hH, hsq, inv_one]

end SpineCalculus

end
