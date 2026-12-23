import Canon.FiniteTypeFoundations.JacobiCategory.Parts
import Canon.FiniteTypeFoundations.SymplecticJacobi.Contraction

/-!
# From boundary colours to symplectic Jacobi diagrams

A diagram whose legs are coloured by `i⁺` and `i⁻`, for `i < g`, gives a symplectic Jacobi diagram
once vectors `α i` and `β i` are chosen: the legs `i⁻` are put below the legs `i⁺`, they get the
colours `α i` and `β i`, the diagram gets the sign of its Euler characteristic, and the order is
removed by the inverse of the symmetrisation.

## Main definitions

* `FiniteTypeFoundations.SymplecticJacobi.Space.chiInverseSPhi ω α β`: the map `χ⁻¹ ∘ s ∘ φ` on diagrams.
* `FiniteTypeFoundations.SymplecticJacobi.Series.chiInverseSPhi ω α β`: the same map on series.
-/

noncomputable section

namespace FiniteTypeFoundations

namespace SymplecticJacobi

open Jacobi

namespace Space

variable {H : Type} [AddCommGroup H] [Module ℚ H] {g : ℕ}
variable {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]

/-- The map `s` that multiplies a graph by `(-1)^χ`, for its Euler characteristic `χ`: a graph with
`n` trivalent vertices and `e` legs has `n + e` vertices and `(3n + e)/2` edges.

See more: habiro-massuyeau-symplectic-jacobi-diagrams p.1, §2.1, s(D) = (-1)^χ(D) D
Convention: stated on graphs with named points modulo AS and IHX, which keep both numbers; the sign is taken before any leg is glued. -/
def eulerSign : Jacobi.Space ℚ L →ₗ[ℚ] Jacobi.Space ℚ L :=
  Jacobi.Space.lift
    (fun n D => (-1 : ℚ) ^ (n + Fintype.card L + (3 * n + Fintype.card L) / 2) •
      Jacobi.Space.of ℚ n D)
    (fun n D f => by rw [Jacobi.Space.of_relabel])
    (fun n D v i j hij => by rw [Jacobi.Space.of_swap_slots _ _ _ hij, smul_neg])
    (fun n D v w hvw h => by rw [← smul_add, ← Jacobi.Space.of_ihx n D hvw h])

@[simp]
theorem eulerSign_of (n : ℕ) (D : Diagram (Fin n) L) :
    eulerSign (Jacobi.Space.of ℚ n D) =
      (-1 : ℚ) ^ (n + Fintype.card L + (3 * n + Fintype.card L) / 2) • Jacobi.Space.of ℚ n D :=
  Jacobi.Space.lift_of _ _ _ _ n D

theorem eulerSign_relabelLegs (e : L ≃ M) (x : Jacobi.Space ℚ L) :
    eulerSign (Jacobi.Space.relabelLegs ℚ e x) = Jacobi.Space.relabelLegs ℚ e (eulerSign x) := by
  have key : eulerSign.comp (Jacobi.Space.relabelLegs ℚ e) =
      (Jacobi.Space.relabelLegs ℚ e).comp eulerSign :=
    Jacobi.Space.hom_ext fun n D => by simp [Fintype.card_congr e]
  exact LinearMap.congr_fun key x

/-- Every point of a colour `i⁻` precedes every point of a colour `j⁺`. -/
def minusBeforePlus (col : L → Fin g ⊕ Fin g) (a b : L) : Prop :=
  (col a).isRight ∧ (col b).isLeft

/-- The element of `A(H)` given by graphs whose points have the colours `i⁺` (written `Sum.inl i`)
and `i⁻` (written `Sum.inr i`): each graph gets the sign `(-1)^χ`, the colours become `β i` and
`α i`, and `χ⁻¹` is applied with each `i⁻` before each `j⁺`. -/
def phiPoints (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (α β : Fin g → H) (col : L → Fin g ⊕ Fin g) :
    Jacobi.Space ℚ L →ₗ[ℚ] Space H :=
  (chiInverse ω (minusBeforePlus col) fun l => Sum.elim β α (col l)).comp eulerSign

/-- The map does not depend on the names of the points. -/
theorem phiPoints_relabelLegs (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (α β : Fin g → H)
    (col : M → Fin g ⊕ Fin g) (e : L ≃ M) (x : Jacobi.Space ℚ L) :
    phiPoints ω α β col (Jacobi.Space.relabelLegs ℚ e x) = phiPoints ω α β (col ∘ e) x := by
  simp only [phiPoints, LinearMap.comp_apply, eulerSign_relabelLegs, chiInverse_relabelLegs]
  rfl

/-- The map `χ⁻¹ ∘ s ∘ φ` from the diagrams with legs coloured by `i⁺` and `i⁻`, `i < g`, to
`A(H)`, for vectors `α i` and `β i`. A diagram with a strut component goes to zero. Any other
diagram `D` goes to `(-1)^χ(D)`, for its Euler characteristic `χ(D)`, times the sum over all ways
of gluing some legs `i⁻` to as many legs `j⁺` of the product, over the glued pairs, of
`(1/2) ω (α i) (β j)` times the glued diagram, in which a leg `i⁻` left free gets the colour
`α i` and a leg `i⁺` left free the colour `β i`. This is the formula of `χ⁻¹` on the diagram with
each leg `i⁻` placed before each leg `j⁺`.

See more: habiro-massuyeau-symplectic-jacobi-diagrams p.1, §2.3 and §8, χ⁻¹sφ: A^Y(⌊g⌉⁺ ∪ ⌊g⌉⁻) → A(H_ℚ), φ: i⁻ ↦ α_i, i⁺ ↦ β_i, i⁻ below i⁺
Convention: `Sum.inl i` is `(i+1)⁺`, `Sum.inr i` is `(i+1)⁻`; `ω`, `α`, `β` are arbitrary, and the formula is `χ⁻¹ ∘ s ∘ φ` when `ω` is zero on any two `α`s and on any two `β`s, as for a symplectic basis. -/
def chiInverseSPhi (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (α β : Fin g → H) :
    DiagramSpace ℚ (Fin g ⊕ Fin g) →ₗ[ℚ] Space H :=
  DiagramSpace.lift (fun _ _ _ col => phiPoints ω α β col)
    fun _ _ _ _ _ _ e col x => phiPoints_relabelLegs ω α β col e x

omit [Fintype M] [DecidableEq M] in
/-- The value of the map on a coloured graph. -/
theorem phi_of (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (α β : Fin g → H) {V : Type} [Fintype V]
    (G : Diagram V L) (col : L → Fin g ⊕ Fin g) :
    chiInverseSPhi ω α β (DiagramSpace.of ℚ G col) = phiPoints ω α β col (G.cls ℚ) :=
  DiagramSpace.lift_of _ _ G col

omit [Fintype M] [DecidableEq M] in
/-- An element given by graphs with a number of trivalent vertices has that internal degree. -/
theorem ofSpace_of_mem_degreePart (c : L → H) (n : ℕ) (D : Diagram (Fin n) L) :
    ofSpace c (Jacobi.Space.of ℚ n D) ∈ degreePart H n := by
  rw [ofSpace_eq_fin c (Fintype.equivFin L), Jacobi.Space.relabelLegs_of, ofSpace_of]
  exact Submodule.subset_span ⟨_, _, _, rfl⟩

omit [Fintype M] [DecidableEq M] in
/-- The map keeps the number of trivalent vertices. -/
theorem phiPoints_mem_degreePart (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (α β : Fin g → H)
    (col : L → Fin g ⊕ Fin g) (n : ℕ) (D : Diagram (Fin n) L) :
    phiPoints ω α β col (Jacobi.Space.of ℚ n D) ∈ degreePart H n := by
  rw [phiPoints, LinearMap.comp_apply, eulerSign_of, map_smul, chiInverse, LinearMap.comp_apply,
    strutFree_of]
  refine Submodule.smul_mem _ _ ?_
  split_ifs
  · rw [contraction, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun P _ => ?_
    rw [LinearMap.smul_apply, glueTerm, LinearMap.comp_apply, Jacobi.Space.contract_of]
    rw [map_smul, Diagram.cls_fin]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (ofSpace_of_mem_degreePart _ n _))
  · rw [map_zero]
    exact Submodule.zero_mem _

/-- The image of the diagrams with `k` trivalent vertices lies in internal degree `k`. -/
theorem phi_keep_mem_degreePart (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (α β : Fin g → H) (k : ℕ)
    (x : DiagramSpace ℚ (Fin g ⊕ Fin g)) :
    chiInverseSPhi ω α β (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable k) x) ∈ degreePart H k := by
  have key : ((degreePart H k).mkQ.comp (chiInverseSPhi ω α β)).comp
      (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable k)) = 0 := by
    refine DiagramSpace.hom_ext fun n L _ _ G col => ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, DiagramSpace.keep_of]
    split_ifs with h
    · rw [phi_of, Diagram.cls_fin, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      rw [Nat.card_fin] at h
      subst h
      exact phiPoints_mem_degreePart ω α β col n G
    · rw [map_zero, map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun key x)

end Space

namespace Series

variable {H : Type} [AddCommGroup H] [Module ℚ H] {g : ℕ}

/-- The image of a term of a part of internal degree `k` lies in internal degree `k`. -/
theorem phi_component_iDegreePart_mem (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (α β : Fin g → H) (k d : ℕ)
    (x : JacobiSeries ℚ (Fin g ⊕ Fin g)) :
    Space.chiInverseSPhi ω α β (GradedCompletion.component (DiagramSpace.degreePart ℚ (Fin g ⊕ Fin g)) d
      (JacobiSeries.iDegreePart ℚ (Fin g ⊕ Fin g) k x)) ∈ Space.degreePart H k := by
  have h : GradedCompletion.component (DiagramSpace.degreePart ℚ (Fin g ⊕ Fin g)) d
      (JacobiSeries.iDegreePart ℚ (Fin g ⊕ Fin g) k x) =
      DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable k)
        (GradedCompletion.component (DiagramSpace.degreePart ℚ (Fin g ⊕ Fin g)) d x) :=
    by
      simp only [GradedCompletion.component, JacobiSeries.iDegreePart, GradedCompletion.mapL,
        LinearMap.comp_apply, LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply,
        Subalgebra.coe_val, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk]
  rw [h]
  exact Space.phi_keep_mem_degreePart ω α β k _

/-- The map `χ⁻¹ ∘ s ∘ φ` on the degree completion of the diagrams without strut component on the
colours `i⁺` and `i⁻`, written on all series: its term of internal degree `k` is the image of the
part with `k` trivalent vertices of the terms of degree at most `2 k`. Without strut component
there is no such diagram of higher degree, so the whole completion is read; a diagram with a
strut component goes to zero, so a general series is read through its `Y`-reduction.

See more: habiro-massuyeau-symplectic-jacobi-diagrams p.1, §2.3 and §8, χ⁻¹sφ: A^Y(⌊g⌉⁺ ∪ ⌊g⌉⁻) → A(H_ℚ), φ: i⁻ ↦ α_i, i⁺ ↦ β_i, i⁻ below i⁺
Convention: `ω`, `α` and `β` as in `SymplecticJacobi.Space.chiInverseSPhi`; the domain in the source is the completed `A^Y`; on other series the value is that of the `Y`-reduction, diagrams with a strut component in any degree going to zero; the degree is half the number of all vertices. -/
def chiInverseSPhi (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (α β : Fin g → H)
    (x : JacobiSeries ℚ (Fin g ⊕ Fin g)) : Series H :=
  fun k => ⟨∑ d ∈ Finset.range (2 * k + 1), Space.chiInverseSPhi ω α β
      (GradedCompletion.component (DiagramSpace.degreePart ℚ (Fin g ⊕ Fin g)) d
        (JacobiSeries.iDegreePart ℚ (Fin g ⊕ Fin g) k x)),
    Submodule.sum_mem _ fun d _ => phi_component_iDegreePart_mem ω α β k d x⟩

end Series

end SymplecticJacobi

end FiniteTypeFoundations

end
