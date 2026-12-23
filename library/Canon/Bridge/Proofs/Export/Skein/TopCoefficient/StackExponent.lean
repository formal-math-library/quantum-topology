import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.TriangleValue
import Canon.Other.Proofs.Lemmas.Skein.Stated.ClassSum

/-!
# The power of the parameter in the trace of a stack of positive arcs

Arcs with positive signs between different sides of an ideal triangle, one above the other, have
as trace the monomial of their numbers of ends times the power of the parameter that sums the
form of the triangle over the pairs of arcs, the lower one first.

## Main definitions

* `Canon.IdealTriangulation.plusArcExponent`: the exponent of one positive arc.

## Main results

* `Canon.IdealTriangulation.value_plus_stack_eq`
-/

noncomputable section

open scoped Manifold Matrix

namespace Canon.IdealTriangulation

open Skein BasedQuantumTorus MulOpposite

/-- The exponent of the arc `i` with positive signs: one at each of its two edges. -/
def plusArcExponent {m n : ℕ} (onEdge : Fin n × Bool → Fin m) (i : Fin n) : Fin m → ℤ :=
  Pi.single (onEdge (i, false)) 1 + Pi.single (onEdge (i, true)) 1

/-- The numbers of ends on the edges are the sum of the exponents of the arcs. -/
theorem signSum_one_eq_sum_plusArcExponent {m n : ℕ} (onEdge : Fin n × Bool → Fin m) :
    signSum onEdge (fun _ => 1) = ∑ i, plusArcExponent onEdge i := by
  funext e
  simp only [signSum, plusArcExponent, Units.val_one, Finset.sum_filter, Fintype.sum_prod_type,
    Fintype.sum_bool, Finset.sum_apply, Pi.add_apply, Pi.single_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [add_comm, eq_comm]

variable {P : MarkedSurface} {R : Type*} [CommRing R]

/-- An algebra map with the values of a triangle sends positive vertical arcs between different
sides, passing one below the next, to the monomial of their numbers of ends times the power of
the parameter which sums the form on the exponents of two arcs, the lower one first. -/
theorem value_plus_stack_eq (hP : P.IsIdealTriangle) (T : IdealTriangulation P)
    (ω : Rˣ) (g : StatedSkeinAlgebra P.puncturedOrientation ω⁻¹ →ₐ[R]
      (T.gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ)
    (hg : T.HasCornerValues ω fun α =>
      unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ α)))
    (α : StatedTangle P.punctured) (hplus : α.IsPlus) (hloop : α.numLoops = 0)
    (hinj : ∀ i, Set.InjOn (fun t => (α.arc i t).proj.1) (Set.Icc 0 1))
    (hvert : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), (α.arc i t).vector = (0, c))
    (onEdge : α.End → Fin T.numEdges) (hedge : ∀ p, T.EndOnEdge α.toTangle p (onEdge p))
    (hdiff : ∀ i, onEdge (i, false) ≠ onEdge (i, true))
    (r : Fin α.numArcs → ℤ) (hr : Function.Injective r)
    (hsep : ∀ i j, r i < r j → α.IsBelow i j) :
    unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ α)) =
      ((ω ^ (∑ i, ∑ j, if r i < r j then plusArcExponent onEdge i ⬝ᵥ
            T.gluing.skewAdjacency *ᵥ plusArcExponent onEdge j else 0) : Rˣ) : R) •
        monomial ω T.gluing.skewAdjacency (signSum onEdge fun _ => 1) := by
  classical
  rw [signSum_one_eq_sum_plusArcExponent]
  obtain ⟨k, hn⟩ : ∃ k, α.numArcs = k := ⟨_, rfl⟩
  induction k generalizing α with
  | zero =>
    have : IsEmpty (Fin α.numArcs) := ⟨fun i => (Fin.cast hn i).elim0⟩
    have he : α.IsIsotopic (StatedTangle.empty P.punctured) := .rel _ _
      ⟨finCongr hn, fun _ => false, ⟨finCongr hloop, fun _ => false,
        fun i => (Fin.cast hloop i).elim0, fun i => (Fin.cast hn i).elim0,
        fun i => (Fin.cast hloop i).elim0, fun i => (Fin.cast hn i).elim0,
        fun _ => by
          convert α.isTangleBand using 1
          funext i
          exact (Fin.cast hloop i).elim0,
        fun i => (Fin.cast hloop i).elim0, fun i => (Fin.cast hn i).elim0,
        fun i => (Fin.cast hloop i).elim0, fun i => (Fin.cast hn i).elim0⟩,
        fun i => (Fin.cast hn i).elim0⟩
    rw [StatedSkeinAlgebra.mk_eq_of_isIsotopic he, show StatedSkeinAlgebra.mk P.puncturedOrientation
        ω⁻¹ (StatedTangle.empty P.punctured) = (1 : StatedSkeinAlgebra _ ω⁻¹) from rfl,
      map_one, unop_one, Fintype.sum_empty, Fintype.sum_empty, monomial_zero, zpow_zero,
      Units.val_one, one_smul]
  | succ k ih =>
    have : Nonempty (Fin α.numArcs) := ⟨⟨0, by omega⟩⟩
    obtain ⟨i₀, hi₀⟩ := Finite.exists_max r
    let f : Fin 1 → Fin α.numArcs := fun _ => i₀
    let φ : Fin k → Fin α.numArcs := fun j => Fin.cast hn.symm (Fin.succAbove (Fin.cast hn i₀) j)
    have hf : Function.Injective f := fun a b _ => Subsingleton.elim a b
    have hφ : Function.Injective φ :=
      (Fin.cast_injective _).comp Fin.succAbove_right_injective
    have hne : ∀ j, φ j ≠ i₀ := fun j h =>
      Fin.succAbove_ne (Fin.cast hn i₀) j (Fin.ext (congrArg Fin.val h :))
    have hbij : Function.Bijective (Fin.append f φ) := by
      refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp [hn, add_comm]⟩
      exact Fin.append_injective_iff.2 ⟨hf, hφ, fun a b h => hne b h.symm⟩
    have hbot : ∀ j, r (φ j) < r i₀ := fun j => lt_of_le_of_ne (hi₀ _) fun e => hne j (hr e)
    have hstack := α.isIsotopic_stack_part hloop hf hφ hbij fun i j => hsep _ _ (hbot j)
    have hz := ih (α.part φ hφ) (fun p => hplus _) rfl (fun i => hinj _) (fun i => hvert _)
      (fun p => onEdge (φ p.1, p.2)) (fun p => hedge _) (fun i => hdiff _)
      (r ∘ φ) (hr.comp hφ) (fun i j h => hsep _ _ h) rfl
    have harc : (α.part f hf).IsVerticalArc :=
      ⟨rfl, rfl, fun i => ⟨hinj _, hvert _⟩⟩
    -- the value of the top arc
    have hd : unop (g (StatedSkeinAlgebra.mk P.puncturedOrientation ω⁻¹ (α.part f hf))) =
        monomial ω T.gluing.skewAdjacency (plusArcExponent onEdge i₀) := by
      obtain ⟨b, t, n, hn₁, hn₂⟩ := exists_side_succ_of_ne hP T onEdge (hdiff i₀)
      refine (hg (α.part f hf) (0, b) (0, !b) harc (by simp) t n ?_ ?_).trans ?_
      · exact (show T.gluing.side _ (n + 1) = onEdge (i₀, b) from hn₁) ▸ hedge (i₀, b)
      · exact (show T.gluing.side _ n = onEdge (i₀, !b) from hn₂) ▸ hedge (i₀, !b)
      · rw [show T.gluing.side t (n + 1) = onEdge (i₀, b) from hn₁,
          show T.gluing.side t n = onEdge (i₀, !b) from hn₂]
        cases b <;> simp [plusArcExponent, f, hplus _, add_comm]
    have hsum : ∑ i, plusArcExponent onEdge i = plusArcExponent onEdge i₀ +
        ∑ i, plusArcExponent (fun p : Fin k × Bool => onEdge (φ p.1, p.2)) i := by
      rw [← (Equiv.ofBijective _ hbij).sum_comp, Fin.sum_univ_add]
      simp [f, plusArcExponent]
    -- the pairs with the top arc give the form on the sum of the others and the top arc
    have hexp : ∑ i, ∑ j, (if r i < r j then plusArcExponent onEdge i ⬝ᵥ
          T.gluing.skewAdjacency *ᵥ plusArcExponent onEdge j else 0) =
        (∑ i, ∑ j, if r (φ i) < r (φ j) then plusArcExponent onEdge (φ i) ⬝ᵥ
          T.gluing.skewAdjacency *ᵥ plusArcExponent onEdge (φ j) else 0) +
        (∑ i, plusArcExponent onEdge (φ i)) ⬝ᵥ T.gluing.skewAdjacency *ᵥ
          plusArcExponent onEdge i₀ := by
      rw [← (Equiv.ofBijective _ hbij).sum_comp, Fin.sum_univ_add, sum_dotProduct,
        ← Finset.sum_add_distrib]
      simp only [Equiv.ofBijective_apply, Fin.append_left, Fin.append_right, f,
        if_neg (hi₀ _).not_gt, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← (Equiv.ofBijective _ hbij).sum_comp, Fin.sum_univ_add]
      simp only [Equiv.ofBijective_apply, Fin.append_left, Fin.append_right, f,
        Fintype.sum_unique, if_pos (hbot i)]
      rw [add_comm]
    rw [← StatedSkeinAlgebra.mk_eq_of_isIsotopic hstack, ← StatedSkeinAlgebra.mk_mul_mk, map_mul,
      unop_mul, hd, hz, smul_mul_assoc, monomial_mul_monomial, smul_smul, hsum,
      add_comm (plusArcExponent onEdge i₀), hexp, zpow_add, Units.val_mul]
    rfl

end Canon.IdealTriangulation

end
