/-
A longitude of a link with a diagram of non-zero determinant is no power of its meridian.
-/
import Canon.Bridge.Proofs.Diagram.OrientedCode
import Canon.Bridge.Proofs.Knot.Menasco.DehnWirtinger
import Canon.Lemmas.Diagram.GroupPotential
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SurgeredDiagram.Colouring
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The upper arcs passed by one component are no power of its meridian

Let a connected code have only constant Fox colourings modulo some prime, and let two visits lie
on different components.  Then the product of the upper arcs passed along the component of the
first is no power of the generator that leaves it.

The colours are read in the affine group of a module over the Laurent polynomials, every arc
having degree one.  If the product were a power, the rows of the Wirtinger relations along the
component would enter a linear dependence of all rows with coefficients that are `±1` at `t = 1`.
By planarity the rows have a dependence with all coefficients units, and by the hypothesis on
colourings, which is about `t = -1`, every dependence is proportional to it.

## Main results

* `Canon.LinkDiagram.upperProduct_notMem_zpowers`: the statement for a diagram with weights;
* `Diagram.PD.upperProduct_notMem_zpowers`: the statement for a connected code.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)
open Function

namespace Canon.LinkDiagram

variable {Q : Type} [AddCommGroup Q] [Module ℤ[T;T⁻¹] Q]

/-- The colours with `(1 - t) x = (1 - t ^ n) z`, that is, the powers of the colour of linear part
`z` and degree one when `1 - t` has no kernel. -/
def lineSubgroup (z : Q) : Subgroup (ColourGroup Q) where
  carrier := {a | ∃ x n, a = degreeColour x n ∧
    ((1 : ℤ[T;T⁻¹]) - T 1) • x = ((1 : ℤ[T;T⁻¹]) - T n) • z}
  one_mem' := ⟨0, 0, degreeColour_zero.symm, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨x, m, rfl, hx⟩ ⟨y, n, rfl, hy⟩
    refine ⟨_, _, degreeColour_mul x y m n, ?_⟩
    rw [smul_add, smul_comm ((1 : ℤ[T;T⁻¹]) - T 1) (T m : ℤ[T;T⁻¹]) y, hx, hy, smul_smul,
      ← add_smul, LaurentPolynomial.T_add]
    exact congrArg (· • z) (by ring)
  inv_mem' := by
    rintro _ ⟨x, n, rfl, hx⟩
    refine ⟨_, _, degreeColour_inv x n, ?_⟩
    rw [smul_neg, smul_comm ((1 : ℤ[T;T⁻¹]) - T 1) (T (-n) : ℤ[T;T⁻¹]) x, hx, smul_smul,
      ← neg_smul]
    refine congrArg (· • z) ?_
    rw [mul_sub, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, mul_one]
    ring

/-- The colour of linear part `z` and degree one lies on its line. -/
theorem degreeColour_mem_lineSubgroup (z : Q) : degreeColour z 1 ∈ lineSubgroup z :=
  ⟨z, 1, rfl, rfl⟩

variable (D : LinkDiagram)

/-- The colouring of degree one with linear part `X v` on the edge that starts at `v`. -/
def uniformColouring (X : Fin D.numCrossings × Bool → Q) (x : Fin D.numCrossings × Fin 4) :
    ColourGroup Q :=
  degreeColour (X (D.edgeStart x)) 1

/-- The row of the relation at a visit when every arc has degree one. -/
def uniformRow (w : Fin D.numCrossings × Bool) : Fin D.numCrossings × Bool → ℤ[T;T⁻¹] :=
  Pi.single w 1 - (T (D.longitudeExponent w) : ℤ[T;T⁻¹]) • Pi.single (D.nextVisit.symm w) 1 -
    ((1 : ℤ[T;T⁻¹]) - T (D.longitudeExponent w)) • Pi.single (D.upperStart w.1) 1

variable {D}

/-- Along a component the upper arcs passed give, in the affine group, the colour of the arc
reached, up to the rows of the relations passed; these enter with coefficients that count the
passages at `t = 1`. -/
theorem exists_upperProduct_eq_degreeColour (ev : ℤ[T;T⁻¹] →+* ℤ) (hev : ∀ n, ev (T n) = 1)
    (v : Fin D.numCrossings × Bool) (j : ℕ) :
    ∃ (x : Fin D.numCrossings × Bool → ℤ[T;T⁻¹]) (d : ℤ)
      (c : Fin D.numCrossings × Bool → ℤ[T;T⁻¹]),
      D.upperProduct (D.uniformColouring fun u => Pi.single u (1 : ℤ[T;T⁻¹])) v j =
          degreeColour x d ∧
        ((1 : ℤ[T;T⁻¹]) - T 1) • x + (T d : ℤ[T;T⁻¹]) • Pi.single v 1 -
            Pi.single (D.nextVisit^[j] v) 1 = ∑ r, c r • D.uniformRow r ∧
        ∀ r, ev (c r) = -∑ i ∈ Finset.range j, if D.nextVisit^[i + 1] v = r then 1 else 0 := by
  induction j with
  | zero => exact ⟨0, 0, 0, degreeColour_zero.symm, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨x, d, c, hU, hE, hc⟩ := ih
    set v' := D.nextVisit^[j + 1] v with hv'
    set e := D.longitudeExponent v'
    set g := D.uniformColouring (fun u => Pi.single u (1 : ℤ[T;T⁻¹])) (v'.1, 1) with hg
    obtain ⟨u, n, hu, hlin⟩ := Subgroup.zpow_mem _
      (degreeColour_mem_lineSubgroup
        (Pi.single (D.edgeStart (v'.1, 1)) (1 : ℤ[T;T⁻¹]) :
          Fin D.numCrossings × Bool → ℤ[T;T⁻¹])) e
    have hn : n = e := by
      have h := congrArg (fun a => Multiplicative.toAdd (SemidirectProduct.rightHom a)) hu
      simpa [degreeColour, map_zpow] using h.symm
    subst hn
    refine ⟨u + (T e : ℤ[T;T⁻¹]) • x, e + d,
      fun r => T e * c r - (Pi.single v' 1 : Fin D.numCrossings × Bool → ℤ[T;T⁻¹]) r,
      ?_, ?_, fun r => ?_⟩
    · rw [upperProduct_succ, hU, ← degreeColour_mul, ← hu]
      rfl
    · have hrow : D.uniformRow v' = Pi.single v' 1 -
          (T e : ℤ[T;T⁻¹]) • Pi.single (D.nextVisit^[j] v) 1 -
            ((1 : ℤ[T;T⁻¹]) - T e) • Pi.single (D.edgeStart (v'.1, 1)) 1 := by
        rw [uniformRow, show D.nextVisit.symm v' = D.nextVisit^[j] v by
          rw [hv', iterate_succ_apply', Equiv.symm_apply_apply]]
        rfl
      have hsum : ∑ r, (T e * c r - (Pi.single v' 1 : Fin D.numCrossings × Bool → ℤ[T;T⁻¹]) r) •
            D.uniformRow r =
          (T e : ℤ[T;T⁻¹]) • ∑ r, c r • D.uniformRow r - D.uniformRow v' := by
        simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, Finset.smul_sum]
        congr 1
        rw [Finset.sum_eq_single v' (fun r _ hr => by simp [hr]) (by simp)]
        simp
      rw [hsum, ← hE, hrow, smul_add, hlin, LaurentPolynomial.T_add]
      module
    · rw [map_sub, map_mul, hev, one_mul, hc, Finset.sum_range_succ, neg_add, ← sub_eq_add_neg]
      congr 1
      rcases eq_or_ne v' r with rfl | h
      · rw [Pi.single_eq_same, map_one, if_pos hv'.symm]
      · rw [Pi.single_eq_of_ne h.symm, map_zero, if_neg (hv' ▸ h)]

/-- A colouring of degree one in a module in which the rows of the relations vanish is a
labelling. -/
theorem isWirtingerLabelling_uniformColouring {X : Fin D.numCrossings × Bool → Q}
    (hX : ∀ w, X w - (T (D.longitudeExponent w) : ℤ[T;T⁻¹]) • X (D.nextVisit.symm w) -
      ((1 : ℤ[T;T⁻¹]) - T (D.longitudeExponent w)) • X (D.upperStart w.1) = 0) :
    D.IsWirtingerLabelling (D.uniformColouring X) := by
  have hout : ∀ w : Fin D.numCrossings × Bool,
      D.uniformColouring X (w.1, D.outSlot w.1 w.2) = degreeColour (X w) 1 := fun w => by
    rw [uniformColouring, edgeStart_outSlot]
  have hin : ∀ w : Fin D.numCrossings × Bool,
      D.uniformColouring X (w.1, D.inSlot w.1 w.2) = degreeColour (X (D.nextVisit.symm w)) 1 :=
    fun w => by rw [uniformColouring, edgeStart_inSlot]
  refine ⟨fun x => by rw [uniformColouring, uniformColouring, edgeStart_edge], fun c => ?_,
    fun c => ?_⟩
  · have e := hX (c, true)
    have h1 := hout (c, true)
    have h2 := hin (c, true)
    simp only [longitudeExponent, if_true, LaurentPolynomial.T_zero, sub_self, zero_smul,
      sub_zero, one_smul, sub_eq_zero] at e
    cases hp : D.isPositive c <;>
      simp only [outSlot, inSlot, hp, if_true, if_false, Bool.false_eq_true] at h1 h2 <;>
      rw [h1, h2, e]
  · have e := hX (c, false)
    have h1 := hout (c, false)
    have h2 := hin (c, false)
    simp only [outSlot, inSlot, if_false, Bool.false_eq_true] at h1 h2
    rw [h1, h2, show D.uniformColouring X (c, 1) = degreeColour (X (D.upperStart c)) 1 from rfl]
    rw [sub_sub, sub_eq_zero] at e
    cases hp : D.isPositive c <;>
      simp only [longitudeExponent, sign, hp, if_true, if_false, Bool.false_eq_true] at e ⊢ <;>
      rw [degreeColour_inv, degreeColour_mul, degreeColour_mul, degreeColour_inj, e] <;>
      refine ⟨?_, by norm_num⟩
    · match_scalars <;> simp only [mul_one, neg_add_cancel, LaurentPolynomial.T_zero]
      ring
    · match_scalars <;> simp only [mul_one, mul_neg, ← LaurentPolynomial.T_add]
      norm_num
      ring

/-- **A longitude is no power of the meridian.**  Let the relations of a diagram have a
dependence with coefficients `1` at `t = 1`, and let all its Fox colourings modulo the prime `p`
be constant.  If `v` and `v'` lie on different components, the product of the upper arcs passed
along the component of `v` is no power of the generator that leaves `v`. -/
theorem upperProduct_notMem_zpowers {p : ℕ} [Fact p.Prime]
    (hcol : ∀ ξ : Fin D.numCrossings × Fin 4 → ZMod p, (∀ x, ξ (D.edge x) = ξ x) →
      (∀ c, ξ (c, 1) = ξ (c, 3)) → (∀ c, ξ (c, 0) + ξ (c, 2) = 2 * ξ (c, 1)) →
      ∀ x y, ξ x = ξ y)
    (ev : ℤ[T;T⁻¹] →+* ℤ) (hev : ∀ n, ev (T n) = 1)
    {w : Fin D.numCrossings × Bool → ℤ[T;T⁻¹]} (hw : ∀ r, IsUnit (w r))
    (hw1 : ∀ r, ev (w r) = 1) (hdep : ∑ r, w r • D.uniformRow r = 0)
    {v v' : Fin D.numCrossings × Bool} (hv : D.componentAt v ≠ D.componentAt v') :
    D.upperProduct D.arcGen v (minimalPeriod D.nextVisit v) ∉
      Subgroup.zpowers (D.arcGen (v.1, D.outSlot v.1 v.2)) := by
  rintro ⟨k, hk⟩
  classical
  set N := minimalPeriod D.nextVisit v
  let S := Submodule.span ℤ[T;T⁻¹] (Set.range D.uniformRow)
  let X₀ : Fin D.numCrossings × Bool → Fin D.numCrossings × Bool → ℤ[T;T⁻¹] :=
    fun u => Pi.single u 1
  -- the colouring modulo the rows
  have hlab : D.IsWirtingerLabelling (D.uniformColouring fun u => S.mkQ (X₀ u)) := by
    refine isWirtingerLabelling_uniformColouring fun r => ?_
    rw [← map_smul, ← map_smul, ← map_sub, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero S).2 (Submodule.subset_span ⟨r, rfl⟩)
  obtain ⟨x, d, c, hU, hE, hc⟩ := exists_upperProduct_eq_degreeColour (D := D) ev hev v N
  have hN : D.nextVisit^[N] v = v := iterate_minimalPeriod
  rw [hN] at hE
  -- the power of the meridian, in the free module
  obtain ⟨x', n, hx', hlin⟩ := Subgroup.zpow_mem _
    (degreeColour_mem_lineSubgroup (X₀ v)) k
  let ψ := hlab.hom fun _ => 1
  have hψ : ∀ y, ψ (D.arcGen y) = mapColour S.mkQ (D.uniformColouring X₀ y) := fun y =>
    hlab.hom_arcGen _ y
  have hk' := congrArg ψ hk
  simp only [map_zpow, map_upperProduct] at hk'
  rw [hψ, show (fun y => ψ (D.arcGen y)) = fun y => mapColour S.mkQ (D.uniformColouring X₀ y) from
      funext hψ, ← map_zpow, ← map_upperProduct, hU,
    show D.uniformColouring X₀ (v.1, D.outSlot v.1 v.2) = degreeColour (X₀ v) 1 by
      rw [uniformColouring, edgeStart_outSlot], hx'] at hk'
  obtain ⟨hxe, rfl⟩ := degreeColour_inj.1
    (show degreeColour (S.mkQ x') n = degreeColour (S.mkQ x) d from hk')
  -- a dependence that counts the passages
  obtain ⟨c', hc'⟩ := Submodule.mem_span_range_iff_exists_fun ℤ[T;T⁻¹] |>.1
    ((Submodule.Quotient.eq S).1 hxe.symm)
  let a : Fin D.numCrossings × Bool → ℤ[T;T⁻¹] := fun r => ((1 : ℤ[T;T⁻¹]) - T 1) * c' r - c r
  have ha : ∑ r, a r • D.uniformRow r = 0 := by
    simp only [a, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, ← hE]
    erw [hc']
    linear_combination (norm := module) (-1 : ℤ[T;T⁻¹]) • hlin
  have ha1 : ∀ r, ev (a r) = ∑ i ∈ Finset.range N, if D.nextVisit^[i + 1] v = r then 1 else 0 :=
    fun r => by
      show ev (_ * _ - _) = _
      rw [map_sub, map_mul, map_sub, map_one, hev, sub_self, zero_mul, hc, zero_sub, neg_neg]
  -- the matrix with one row replaced
  let χ : ℤ[T;T⁻¹] →+* ZMod p := LaurentPolynomial.eval₂ (Int.castRingHom _) (-1)
  let M : Matrix (Fin D.numCrossings × Bool) (Fin D.numCrossings × Bool) ℤ[T;T⁻¹] :=
    fun r => if r = v then Pi.single v 1 else D.uniformRow r
  have hdet : M.det ≠ 0 := by
    intro h0
    have h1 : (M.map χ).det = 0 := by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
    obtain ⟨X, hX0, hX⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
    let L : (Fin D.numCrossings × Bool → ℤ[T;T⁻¹]) → ZMod p := fun f => ∑ j, χ (f j) * X j
    have hM : ∀ r, L (M r) = 0 := fun r => congrFun hX r
    have hLsingle : ∀ (u : Fin D.numCrossings × Bool) (z : ℤ[T;T⁻¹]),
        L (z • Pi.single u 1) = χ z * X u := fun u z => by
      simp only [L, Pi.smul_apply, smul_eq_mul, map_mul]
      rw [Finset.sum_eq_single u (fun j _ hj => by simp [hj]) (by simp)]
      simp
    have hLsub : ∀ f g, L (f - g) = L f - L g := fun f g => by
      simp [L, sub_mul, Finset.sum_sub_distrib]
    have hLrow : ∀ r, L (D.uniformRow r) = 0 := by
      intro r
      rcases eq_or_ne r v with rfl | hr
      · -- the row at `v` follows from the others
        have hL0 : ∑ s, χ (w s) * L (D.uniformRow s) = 0 := by
          have h := congrArg L hdep
          simp only [L, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
            Finset.sum_mul, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero] at h
          rw [Finset.sum_comm] at h
          simpa [L, Finset.mul_sum, mul_assoc] using h
        rw [Finset.sum_eq_single r (fun s _ hs => by
          have := hM s
          simp only [M, hs, if_false] at this
          rw [this, mul_zero]) (by simp)] at hL0
        exact ((hw r).map χ).mul_right_eq_zero.1 hL0
      · have := hM r
        simpa [M, hr] using this
    have heq : ∀ r, X r - χ (T (D.longitudeExponent r)) * X (D.nextVisit.symm r) -
        (1 - χ (T (D.longitudeExponent r))) * X (D.upperStart r.1) = 0 := fun r => by
      have h := hLrow r
      rw [uniformRow, hLsub, hLsub, hLsingle, hLsingle] at h
      have h1 := hLsingle r 1
      rw [one_smul, map_one, one_mul] at h1
      rwa [h1, map_sub, map_one] at h
    have hconst := hcol (fun y => X (D.edgeStart y)) (fun y => by rw [edgeStart_edge])
      (fun q => by
        have e := heq (q, true)
        have h1 := D.edgeStart_outSlot (q, true)
        have h2 := D.edgeStart_inSlot (q, true)
        simp only [longitudeExponent, if_true, LaurentPolynomial.T_zero, map_one, sub_self,
          zero_mul, sub_zero, one_mul, sub_eq_zero] at e
        cases hp : D.isPositive q <;>
          simp only [outSlot, inSlot, hp, if_true, if_false, Bool.false_eq_true] at h1 h2 <;>
          simp only [h1, h2, e])
      (fun q => by
        have e := heq (q, false)
        have h1 := D.edgeStart_outSlot (q, false)
        have h2 := D.edgeStart_inSlot (q, false)
        simp only [outSlot, inSlot, if_false, Bool.false_eq_true] at h1 h2
        have hχ : χ (T (D.longitudeExponent (q, false))) = -1 := by
          cases hp : D.isPositive q <;> simp [χ, longitudeExponent, sign, hp]
        rw [hχ] at e
        show X (D.edgeStart (q, 0)) + X (D.edgeStart (q, 2)) = 2 * X (D.upperStart q)
        rw [h1, h2]
        linear_combination e)
    refine hX0 (funext fun u => ?_)
    have hXv : X v = 0 := by
      have h := hM v
      simp only [M, if_true] at h
      simpa [one_smul] using (hLsingle v 1).symm.trans (by rw [one_smul]; exact h)
    have := hconst (u.1, D.outSlot u.1 u.2) (v.1, D.outSlot v.1 v.2)
    simpa [edgeStart_outSlot, hXv] using this
  -- the two dependences are proportional
  have hprop : ∀ r, a r * w v - a v * w r = 0 := by
    have hker : Matrix.vecMul (fun r => a r * w v - a v * w r) M = 0 := by
      have h0 : ∑ r, (a r * w v - a v * w r) • D.uniformRow r = 0 := by
        simp only [sub_smul, mul_comm (a _) (w v), mul_smul, Finset.sum_sub_distrib,
          ← Finset.smul_sum, ha, hdep, smul_zero, sub_zero]
      funext j
      refine Eq.trans ?_ (congrFun h0 j)
      simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rcases eq_or_ne r v with rfl | hr
      · simp
      · simp [M, hr]
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdet hker)
  have h := congrArg ev (hprop v')
  rw [map_sub, map_mul, map_mul, hw1, hw1, mul_one, mul_one, map_zero, sub_eq_zero, ha1, ha1,
    Finset.sum_eq_zero (fun i _ => if_neg fun hi => hv (by
      rw [← hi, D.componentAt_iterate_nextVisit])),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hpos : N - 1 ∈ (Finset.range N).filter fun i => D.nextVisit^[i + 1] v = v := by
    have := D.minimalPeriod_nextVisit_pos v
    rw [Finset.mem_filter, Finset.mem_range, Nat.sub_add_cancel this]
    exact ⟨by omega, hN⟩
  have := Finset.card_pos.2 ⟨_, hpos⟩
  omega

end Canon.LinkDiagram

namespace Diagram.PD

variable {P : PD}

/-- **A longitude is no power of the meridian, on a code.**  If all Fox colourings modulo the
prime `p` of a connected code are constant and `v`, `v'` lie on different components, the product
of the upper arcs passed along the component of `v` is no power of the generator that leaves
`v`. -/
theorem upperProduct_notMem_zpowers (o : P.Orientation) (hc : P.IsConnected) {p : ℕ}
    [Fact p.Prime]
    (hcol : ∀ ξ : Fin P.numCrossings × Fin 4 → ZMod p,
      (∀ x, ξ ((P.toLinkDiagram o).edge x) = ξ x) → (∀ c, ξ (c, 1) = ξ (c, 3)) →
      (∀ c, ξ (c, 0) + ξ (c, 2) = 2 * ξ (c, 1)) → ∀ x y, ξ x = ξ y)
    {v v' : Fin P.numCrossings × Bool}
    (hv : (P.toLinkDiagram o).componentAt v ≠ (P.toLinkDiagram o).componentAt v') :
    (P.toLinkDiagram o).upperProduct (P.toLinkDiagram o).arcGen v
        (minimalPeriod (P.toLinkDiagram o).nextVisit v) ∉
      Subgroup.zpowers ((P.toLinkDiagram o).arcGen
        (v.1, (P.toLinkDiagram o).outSlot v.1 v.2)) := by
  classical
  set D := P.toLinkDiagram o
  let M : P.Dart → Multiplicative ℤ := fun d => Multiplicative.ofAdd (if o.out d then 1 else -1)
  obtain ⟨Y, -, hnext, hY⟩ := exists_groupPotential hc M
    (fun d => by
      simp only [M, o.out_edge, ← ofAdd_neg]
      cases o.out d <;> simp)
    (fun d => by
      obtain ⟨⟨c, s⟩, rfl⟩ := (P.slotDart o).surjective d
      rw [rot_slotDart, rot_slotDart, rot_slotDart]
      simp only [M, out_slotDart, ← ofAdd_add]
      rw [← ofAdd_zero]
      fin_cases s <;> cases P.isPositiveAt o c <;> simp)
    (P.slotDart o (v.1, 0))
  let y : Fin D.numCrossings × Fin 4 → ℤ := fun x => Multiplicative.toAdd (Y (P.slotDart o x))
  have hy : ∀ (c : Fin D.numCrossings) s, y (c, s) =
      (if ![false, P.isPositiveAt o c, true, !P.isPositiveAt o c] s then 1 else -1) +
        y (c, s + 1) := fun c s => by
    show Multiplicative.toAdd (Y _) = _ + Multiplicative.toAdd (Y _)
    erw [hY (P.slotDart o (c, s)), toAdd_mul, rot_slotDart]
    simp [M, out_slotDart]
    rfl
  -- the height of an edge, read on its right
  let ρ : Fin D.numCrossings × Fin 4 → ℤ := fun x =>
    if D.isOutgoing x then y x else y (x.1, x.2 + 1)
  have hedge : ∀ x, y (x.1, x.2 + 1) = y (D.edge x) := fun x => by
    show Multiplicative.toAdd (Y _) = Multiplicative.toAdd (Y _)
    erw [slotDart_toLinkDiagram_edge, ← rot_slotDart]
    rw [← hnext (P.edge (P.slotDart o x))]
    show _ = Multiplicative.toAdd (Y (P.rot (P.edge (P.edge _))))
    rw [P.edge_edge]
    rfl
  have hρ : ∀ x, ρ (D.edge x) = ρ x := fun x => by
    show ite _ _ _ = ite _ _ _
    rw [Canon.LinkDiagram.isOutgoing_edge]
    cases h : D.isOutgoing x
    · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]
      exact (hedge x).symm
    · simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false]
      rw [hedge (D.edge x), D.edge_edge]
  let ev : ℤ[T;T⁻¹] →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
  have hev : ∀ n, ev (T n) = 1 := fun n => by simp [ev]
  -- the weights
  let wt : Fin D.numCrossings × Bool → ℤ[T;T⁻¹] := fun r =>
    T (if r.2 then (if P.isPositiveAt o r.1 then ρ (r.1, 2) else ρ (r.1, 0)) else ρ (r.1, 2))
  refine D.upperProduct_notMem_zpowers hcol ev hev (w := wt)
    (fun r => LaurentPolynomial.isUnit_T _) (fun r => hev _) ?_ hv
  let ξ : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Bool → ℤ[T;T⁻¹] := fun x =>
    (T (ρ x) : ℤ[T;T⁻¹]) • Pi.single (D.edgeStart x) 1
  have hcross : ∀ c : Fin D.numCrossings, wt (c, true) • D.uniformRow (c, true) +
      wt (c, false) • D.uniformRow (c, false) =
      (ξ (c, D.outSlot c true) - ξ (c, D.inSlot c true)) +
        (ξ (c, D.outSlot c false) - ξ (c, D.inSlot c false)) := fun c => by
    have h0 := hy c 0
    have h1 := hy c 1
    have h2 := hy c 2
    have o1 := D.edgeStart_outSlot (c, true)
    have i1 := D.edgeStart_inSlot (c, true)
    have o2 := D.edgeStart_outSlot (c, false)
    have i2 := D.edgeStart_inSlot (c, false)
    have hpos : D.isPositive c = P.isPositiveAt o c := rfl
    simp only [Canon.LinkDiagram.uniformRow, Canon.LinkDiagram.upperStart,
      Canon.LinkDiagram.longitudeExponent, Canon.LinkDiagram.sign,
      Canon.LinkDiagram.outSlot, Canon.LinkDiagram.inSlot, if_true, if_false,
      Bool.false_eq_true, hpos] at o1 i1 o2 i2 ⊢
    cases hp : P.isPositiveAt o c <;>
      simp [wt, ξ, ρ, Canon.LinkDiagram.isOutgoing, hpos, hp] at h0 h1 h2 o1 i1 o2 i2 ⊢ <;>
      erw [o1, i1, o2, i2] <;>
      simp only [h0, h1, h2] <;>
      match_scalars
    all_goals simp only [mul_one, mul_neg, mul_sub, ← LaurentPolynomial.T_add]
    all_goals ring_nf
  have hflow : ∑ r : Fin D.numCrossings × Bool,
      (ξ (r.1, D.outSlot r.1 r.2) - ξ (r.1, D.inSlot r.1 r.2)) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    refine Fintype.sum_equiv D.nextVisit _ _ fun r => ?_
    have h : D.edge (r.1, D.outSlot r.1 r.2) =
        ((D.nextVisit r).1, D.inSlot (D.nextVisit r).1 (D.nextVisit r).2) :=
      (D.inSlot_visitOfSlot (x := D.edge (r.1, D.outSlot r.1 r.2))
        (by rw [Canon.LinkDiagram.isOutgoing_edge, Canon.LinkDiagram.isOutgoing_outSlot]; rfl)).symm
    refine Eq.trans ?_ (congrArg ξ h)
    show _ = (T (ρ (D.edge _)) : ℤ[T;T⁻¹]) • Pi.single (D.edgeStart (D.edge _)) 1
    rw [hρ, D.edgeStart_edge]
  rw [Fintype.sum_prod_type] at hflow ⊢
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) hflow
  rw [Fintype.sum_bool, Fintype.sum_bool]
  exact hcross c

end Diagram.PD

end
