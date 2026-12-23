import Canon.AlgebraicTopology.InstantonFloer.Cobordism.Map
import Mathlib.Data.ZMod.Basic

/-!
# Checks of the maps given by finitely many oriented points

No points give the zero map, and a critical point that no point leaves goes to zero.  Between two
single critical points the map is the multiplication by the number of points, counted with signs:
a positive and a negative point cancel.  Points may leave different critical points.
-/

namespace InstantonFloer.Cobordism.OrientedPointsSanity

section General

variable {Cr₁ Cr₀ : Type} [DecidableEq Cr₁] [DecidableEq Cr₀] {Λ₁ : Cr₁ → Type}
  {Λ₀ : Cr₀ → Type} [∀ β, InvolutiveNeg (Λ₁ β)] [∀ β, InvolutiveNeg (Λ₀ β)] {P : Type} [Fintype P]

omit [DecidableEq Cr₁] in
/-- No points give the zero map. -/
theorem count_of_isEmpty [IsEmpty P] (O : OrientedPoints Λ₁ Λ₀ P) : O.count = 0 := by
  simp [OrientedPoints.count]

/-- A critical point that no point leaves goes to zero. -/
theorem count_of_ne (O : OrientedPoints Λ₁ Λ₀ P) (β : Cr₁) (h : ∀ p, O.src p ≠ β)
    (f : oddFunctions (Λ₁ β)) : O.count (DirectSum.of (fun β => oddFunctions (Λ₁ β)) β f) = 0 := by
  rw [OrientedPoints.count, AddMonoidHom.finsetSum_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  change DirectSum.of (fun β => oddFunctions (Λ₀ β)) (O.tgt p) (oddFunctions.map (O.e p) (O.he p)
    ((DirectSum.of (fun β => oddFunctions (Λ₁ β)) β f) (O.src p))) = 0
  rw [DirectSum.of_eq_of_ne _ _ _ (h p), map_zero, map_zero]

end General

/-- Between two single critical points the count is the signed number of points. -/
theorem count_eq {P : Type} [Fintype P]
    (O : OrientedPoints (fun _ : Unit => ℤˣ) (fun _ : Unit => ℤˣ) P)
    (x : FloerChainGroup fun _ : Unit => ℤˣ) :
    O.count x = (∑ p, ((O.e p 1 : ℤˣ) : ℤ)) • x := by
  rw [OrientedPoints.count, AddMonoidHom.finsetSum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p _ => DFinsupp.ext fun β => Subtype.ext (funext fun o => ?_)
  refine (congrArg (fun f : oddFunctions ℤˣ => (f : ℤˣ → ℤ) o) (DirectSum.of_eq_same β _)).trans ?_
  change (x β : ℤˣ → ℤ) ((O.e p).symm o) = (O.e p 1 : ℤˣ) * (x β : ℤˣ → ℤ) o
  have h₁ : (O.e p).symm o = O.e p 1 * o := by
    have h := O.he p 1
    rw [Equiv.symm_apply_eq]
    obtain h' | h' := Int.units_eq_one_or (O.e p 1) <;>
      obtain rfl | rfl := Int.units_eq_one_or o <;> simp_all
  rw [h₁]
  obtain h | h := Int.units_eq_one_or (O.e p 1)
  · simp [h]
  · rw [h, neg_one_mul, (x β).2 o]
    simp

/-- A positive and a negative point cancel. -/
theorem exists_count_eq_zero :
    ∃ O : OrientedPoints (fun _ : Unit => ℤˣ) (fun _ : Unit => ℤˣ) Bool, O.count = 0 := by
  refine ⟨⟨fun _ => (), fun _ => (), fun b => if b then .refl _ else .neg _, fun b o => ?_⟩, ?_⟩
  · cases b <;> simp
  · exact AddMonoidHom.ext fun x => (count_eq _ x).trans (by simp)

/-- One positive point from each of two critical points to itself gives the identity. -/
theorem exists_count_eq_id :
    ∃ O : OrientedPoints (fun _ : Bool => ℤˣ) (fun _ : Bool => ℤˣ) Bool,
      O.count = AddMonoidHom.id _ := by
  refine ⟨⟨id, id, fun _ => .refl _, fun _ _ => rfl⟩, AddMonoidHom.ext fun x => ?_⟩
  rw [OrientedPoints.count, AddMonoidHom.finsetSum_apply]
  exact DirectSum.sum_univ_of x

/-- One positive point from each critical point to itself gives a map of Floer complexes, the
identity. -/
theorem exists_cobordismMap {Cr M B : Type} [DecidableEq Cr] [Fintype Cr] {Λ : Cr → Type}
    [∀ β, InvolutiveNeg (Λ β)] [Fintype M] [TopologicalSpace B] (D : FloerData Λ M B) :
    ∃ c : CobordismMap D D Cr, c.homologyMap = AddMonoidHom.id _ := by
  let O : OrientedPoints Λ Λ Cr := ⟨id, id, fun _ => .refl _, fun _ _ => rfl⟩
  have h : O.count = AddMonoidHom.id _ := AddMonoidHom.ext fun x => by
    rw [OrientedPoints.count, AddMonoidHom.finsetSum_apply]
    exact DirectSum.sum_univ_of x
  refine ⟨⟨O, by rw [h]; rfl⟩, AddMonoidHom.ext fun x => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact congrArg QuotientAddGroup.mk (Subtype.ext (congrArg (· x.1) h))

end InstantonFloer.Cobordism.OrientedPointsSanity
