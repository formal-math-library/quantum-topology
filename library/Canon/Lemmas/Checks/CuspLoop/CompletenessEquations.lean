import Canon.Lemmas.SpineCalculus.EdgeWedges
import Canon.Lemmas.SpineCalculus.OneLoop.ChainFlux
import Canon.Lemmas.SpineCalculus.OneLoop.CuspPotential

/-!
# The completeness equations

A complete shape asks for holonomy one along every loop on the cusps. Where the edge equations
hold, the holonomy of a loop depends only on its class in the homology of the cusps, and does so
multiplicatively: the ratio of sides at a crossing extends to chains of crossings, and the circle
around a vertex of the cusp triangulation has the product of an edge equation for its holonomy. So
the completeness equations have to be asked only for loops that generate.

## Main results

* `Checks.CompletenessEquations.exists_holonomyHom`: the holonomy is a homomorphism on the homology
  of the cusps.
* `Checks.CompletenessEquations.isCompleteShape_iff`: the shapes of an ideal triangulation are
  complete exactly when they are nondegenerate and solve the edge equations and the completeness
  equations of loops that generate.

## See more

* J. Purcell, *Hyperbolic Knot Theory*, 4.3
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra UpperHalfSpace SpineCalculus
open SpineCalculus.OneLoop

namespace Checks.CompletenessEquations

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {z : T.Tet → ℂ}

/-- The crossing from the first side of a face to the second. -/
def crossing (x : FaceCorner T) : Crossing T :=
  ⟨(((T.side (x.1.1, false)).1, x.1.2), (T.side (x.1.1, false)).2), x.2.symm⟩

/-- The ratio of a crossing as a unit. -/
def ratio (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1) (x : Crossing T) : ℂˣ :=
  Units.mk0 (crossingRatio z x) (by simp [crossingRatio, sideOf, sideVector_ne_zero (hz _)])

/-- The way back has the inverse ratio. -/
theorem ratio_back (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1) (x : Crossing T) :
    ratio hz (back x) = (ratio hz x)⁻¹ :=
  Units.ext <| by rw [Units.val_inv_eq_inv_val]; exact crossingRatio_back x

/-- The product of the ratios along a chain of crossings. -/
def chainHolonomy (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1) : (FaceCorner T → ℤ) →+ Additive ℂˣ where
  toFun c := .ofMul (∏ x, ratio hz (crossing x) ^ c x)
  map_zero' := by simp
  map_add' c c' := by simp [zpow_add, prod_mul_distrib]

open Classical in
/-- The holonomy of one crossing is its ratio. -/
theorem chainHolonomy_single (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1) (x : FaceCorner T) :
    chainHolonomy hz (Pi.single x 1) = .ofMul (ratio hz (crossing x)) := by
  refine congrArg Additive.ofMul ?_
  rw [Fintype.prod_eq_single x fun y hy => by rw [Pi.single_eq_of_ne hy, zpow_zero],
    Pi.single_eq_same, zpow_one]

/-- The holonomy of a crossing out of a tetrahedron is its ratio, from either side of the face. -/
theorem chainHolonomy_crossOut (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1) {t : T.Tet} {a b : Fin 4}
    (h : b ≠ a) : chainHolonomy hz (crossOut T ℤ t b a) = .ofMul (ratio hz ⟨((t, a), b), h⟩) := by
  classical
  obtain ⟨f, i, hf⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [hf]
  cases i
  · rw [crossOut_side_false f h.symm, chainHolonomy_single]
    rfl
  · obtain ⟨a, rfl⟩ := (T.perm f).surjective a
    have ha : a ≠ (T.side (f, false)).2 := fun e => h (by rw [e, T.perm_apex])
    rw [crossOut_side_true f ha, map_neg, chainHolonomy_single, ← ofMul_inv, ← ratio_back]
    refine congrArg (fun x => Additive.ofMul (ratio hz x)) (Subtype.ext ?_)
    simp [back, beyond, crossing, T.neighbourSide_side_false, T.gluingPerm_side_false]

/-- The holonomy of a loop is the product of its ratios. -/
theorem chainHolonomy_loopCrossings (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1) (L : T.CuspLoop) :
    ((chainHolonomy hz (loopCrossings T ℤ L)).toMul : ℂ) = L.holonomy z := by
  have h03 : ∀ i, (L.step i).2 3 ≠ (L.step i).2 0 := fun i =>
    (L.step i).2.injective.ne (by decide)
  rw [loopCrossings, map_sum, sum_congr rfl fun i _ => chainHolonomy_crossOut hz (h03 i),
    toMul_sum, Units.coe_prod, holonomy_eq_prod T L hz]
  let B : Fin (L.n + 1) → ℂ := fun i =>
    sideVector (z (L.step i).1) (pairIndex ((L.step i).2 0) ((L.step i).2 2))
  have hB : ∀ i, sideOf z (back ⟨(((L.step i).1, (L.step i).2 0), (L.step i).2 3), h03 i⟩) =
      B (i + 1) := fun i => by
    have h1 := L.tet_step_succ i
    have h2 := L.vertex_step_succ i
    rw [Prod.ext_iff] at h1
    simp only [B, sideOf, back, beyond, ← h1.1, ← h1.2, ← h2]
  have e : ∀ i, ((Additive.toMul (Additive.ofMul
      (ratio hz ⟨(((L.step i).1, (L.step i).2 0), (L.step i).2 3), h03 i⟩)) : ℂˣ) : ℂ) =
        -(sideVector (z (L.step i).1) (pairIndex ((L.step i).2 0) ((L.step i).2 3)) /
          B (i + 1)) := fun i => by rw [← hB]; rfl
  simp only [e, ← neg_div, prod_div_distrib]
  exact congrArg _ (Equiv.prod_comp (Equiv.addRight (1 : Fin (L.n + 1))) B)

open Classical in
/-- A product over the edges of the tetrahedra with the exponents of an edge row. -/
theorem prod_pow_edgeCount (e : T.Edge) (g : T.Tet → Fin 3 → ℂ) :
    ∏ t, ∏ j, g t j ^ T.edgeCount e t j =
      ∏ p : T.Tet × TetEdge with T.edge p.1 p.2 = e, g p.1 p.2.parameterIndex := by
  rw [prod_filter, Fintype.prod_prod_type]
  refine prod_congr rfl fun t _ => ?_
  rw [← prod_filter, ← prod_fiberwise (g := TetEdge.parameterIndex)]
  refine prod_congr rfl fun j _ => ?_
  rw [prod_congr rfl (g := fun _ => g t j) fun s hs => by rw [(mem_filter.1 hs).2], prod_const,
    GluedTetrahedra.edgeCount, filter_filter]

open Classical in
/-- The wedges at a vertex of a cusp triangulation are the cycle of one of them. -/
theorem wedgeCycle_eq_filter (hT : T.IsOrientedIdeal) (w : T.Wedge) :
    wedgeCycle hT w = univ.filter fun s : T.Wedge =>
      T.vertexAt (Wedge.corner T s) = T.vertexAt (Wedge.corner T w) := by
  ext s
  simp only [wedgeCycle, mem_filter, mem_univ, true_and]
  refine ⟨fun h => ?_, fun h => sameCycle_of_vertexAt_eq hT h.symm⟩
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ← ih]
    exact vertexAt_corner_nextWedge hT _

/-- Where the edge equations hold, the circles around the vertices have holonomy one. -/
theorem chainHolonomy_cuspCircle (hT : T.IsOrientedIdeal) (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1)
    (he : ∀ e, ∏ t, ∏ j, edgeParameters (z t) j ^ T.edgeCount e t j = 1) (v : T.CuspVertex) :
    chainHolonomy hz (cuspCircle T ℤ v) = 0 := by
  classical
  obtain ⟨x, rfl⟩ := Quot.mk_surjective v
  obtain ⟨w, rfl⟩ := (Wedge.corner_bijective T).2 x
  change chainHolonomy hz (cuspCircle T ℤ (T.vertexAt (Wedge.corner T w))) = 0
  have h02 : ∀ s : T.Wedge, s.2.1 2 ≠ s.2.1 0 := fun s => s.2.1.injective.ne (by decide)
  let B : T.Wedge → ℂ := fun s => sideVector (z s.1) (pairIndex (s.2.1 0) (s.2.1 3))
  have hB : ∀ s : T.Wedge, sideOf z (back ⟨((s.1, s.2.1 0), s.2.1 2), h02 s⟩) =
      B (nextWedge hT s) := fun s => by
    simp [B, sideOf, back, beyond, nextWedge, Perm.mul_apply,
      show swap (2 : Fin 4) 3 0 = 0 by decide, T.gluingPerm_apply_self]
  rw [cuspCircle, map_sum, sum_congr rfl fun s _ => chainHolonomy_crossOut hz (h02 s)]
  refine Additive.toMul.injective (Units.ext ?_)
  rw [toMul_sum, Units.coe_prod, toMul_zero, Units.val_one]
  have e : ∀ s : T.Wedge, ((Additive.toMul (Additive.ofMul
      (ratio hz ⟨((s.1, s.2.1 0), s.2.1 2), h02 s⟩)) : ℂˣ) : ℂ) =
        -sideVector (z s.1) (pairIndex (s.2.1 0) (s.2.1 2)) / B (nextWedge hT s) := fun s => by
    rw [← hB, neg_div]
    rfl
  have hnext := congrArg Additive.toMul
    (sum_nextWedge hT (T.vertexAt (Wedge.corner T w)) fun s => Additive.ofMul (B s))
  rw [toMul_sum, toMul_sum] at hnext
  simp only [toMul_ofMul] at hnext
  simp only [e, prod_div_distrib, hnext]
  rw [← prod_div_distrib, ← wedgeCycle_eq_filter hT]
  have hp : ∀ s : T.Wedge, -sideVector (z s.1) (pairIndex (s.2.1 0) (s.2.1 2)) / B s =
      edgeParameters (z s.1) (wedgeType s) := fun s => by
    have := edgeParameters_zpow_sign (hz s.1) s.2.1
    rw [s.2.2, Units.val_one, zpow_neg_one, inv_eq_iff_eq_inv, inv_neg, inv_div] at this
    rw [neg_div]
    exact this.symm
  simp only [hp]
  rw [← he (edgeAtWedge w), prod_pow_edgeCount, ← image_incidence_wedgeCycle hT w,
    prod_image (incidence_injOn_wedgeCycle hT w)]
  rfl

/-- **The holonomy is a homomorphism on the homology of the cusps** where the edge equations
hold. -/
theorem exists_holonomyHom (hT : T.IsOrientedIdeal) (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1)
    (he : ∀ e, ∏ t, ∏ j, edgeParameters (z t) j ^ T.edgeCount e t j = 1) :
    ∃ H : T.PeripheralHomology →+ Additive ℂˣ,
      ∀ L : T.CuspLoop, ((H (loopClass L)).toMul : ℂ) = L.holonomy z := by
  have hc : ∀ c : FaceCorner T → ℤ, chainOfFlux (chainFlux c) = c := fun c =>
    funext fun x => chainFlux_side_false c x
  let K : T.peripheralCycles →+ Additive ℂˣ :=
    { toFun := fun φ => chainHolonomy hz (chainOfFlux φ.1)
      map_zero' := map_zero (chainHolonomy hz)
      map_add' := fun φ ψ => map_add (chainHolonomy hz) (chainOfFlux φ.1) (chainOfFlux ψ.1) }
  refine ⟨QuotientAddGroup.lift _ K fun φ hφ => ?_, fun L => ?_⟩
  · obtain ⟨u, hu⟩ := AddSubgroup.mem_addSubgroupOf.1 hφ
    change chainHolonomy hz (chainOfFlux φ.1) = 0
    rw [← hu]
    change chainHolonomy hz (chainOfFlux (T.sideFlux (T.vertexWeight u))) = 0
    rw [← neg_neg u, ← chainFlux_sum_smul_cuspCircle_eq_sideFlux hT, hc, map_sum]
    exact sum_eq_zero fun v _ => by rw [map_zsmul, chainHolonomy_cuspCircle hT hz he, smul_zero]
  · change ((chainHolonomy hz (chainOfFlux (loopFlux L))).toMul : ℂ) = _
    rw [← chainFlux_loopCrossings, hc, chainHolonomy_loopCrossings]

/-- **The completeness equations.** The shapes of an ideal triangulation are complete exactly when
they are nondegenerate, solve the edge equations and have holonomy one along loops whose classes
generate the homology of the cusps. -/
theorem isCompleteShape_iff (hT : T.IsOrientedIdeal) {ι : Type*} (L : ι → T.CuspLoop)
    (hL : AddSubgroup.closure (Set.range fun i => loopClass (L i)) = ⊤) :
    T.IsCompleteShape z ↔ (∀ t, z t ≠ 0 ∧ z t ≠ 1) ∧
      (∀ e, ∏ t, ∏ j, edgeParameters (z t) j ^ T.edgeCount e t j = 1) ∧
        ∀ i, (L i).holonomy z = 1 := by
  refine ⟨fun h => ⟨h.2.1, h.2.2.1, fun i => h.2.2.2 _⟩, fun ⟨hz, he, h⟩ => ⟨hT, hz, he, ?_⟩⟩
  obtain ⟨H, hH⟩ := exists_holonomyHom hT hz he
  have h0 : H = 0 := AddMonoidHom.eq_of_eqOn_dense hL <| by
    rintro _ ⟨i, rfl⟩
    exact Additive.toMul.injective (Units.ext ((hH (L i)).trans (h i)))
  exact fun K => by rw [← hH, h0]; rfl

end Checks.CompletenessEquations

end
