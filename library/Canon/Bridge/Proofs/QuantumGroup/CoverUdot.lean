/-
The integral idempotented quantum group over covers with finitely many colours.
-/
import Canon.QuantumGroup.Idempotented
import Canon.Lemmas.QuantumGroup.Idempotented
import Canon.Bridge.Proofs.QuantumGroup.CoverIdeal

/-!
# The integral idempotented quantum group over covers with finitely many colours

The relations of the idempotented quantum group of a lattice with finitely many colours and
independent simple roots map to relations, so its integral form maps to that of arbitrary
colours and weights, products of divided powers to products of divided powers.

## Main definitions

* `QuantumGroup.AUdot.push`: the map from the weight spaces of a cover.

## Main statements

* `QuantumGroup.AUdot.push_divWord`.
-/

noncomputable section

namespace QuantumGroup

variable {I : Type*} {X : Type*} [AddCommGroup X]

namespace UdotOver

variable (C : CartanDatum I) (α : I → X) (h : I → X →+ ℤ) (k : Type*) [Field k] (q : kˣ)

/-- The relations of `U̇` on elements of left weight `μ`. -/
def relsAt (μ : X) : Set (FreeAlgebra k (ℤˣ × I)) :=
  {r | (∃ i : I, r = FreeAlgebra.ι k (1, i) * FreeAlgebra.ι k (-1, i) -
      FreeAlgebra.ι k (-1, i) * FreeAlgebra.ι k (1, i) -
      algebraMap k _ (qInt (q ^ C.d i) (h i μ))) ∨
    (∃ i j : I, i ≠ j ∧ r = FreeAlgebra.ι k (1, i) * FreeAlgebra.ι k (-1, j) -
      FreeAlgebra.ι k (-1, j) * FreeAlgebra.ι k (1, i)) ∨
    ∃ (e : ℤˣ) (i j : I), i ≠ j ∧ r = qSerre k (q ^ C.d i) (C.serreExp i j)
      (FreeAlgebra.ι k (e, i)) (FreeAlgebra.ι k (e, j))}

/-- The relation ideal of `U̇` is the ideal of its relations. -/
theorem relIdeal_eq_idealOf (hα : ∀ i j, h i (α j) = C.cartan i j) (lam : X) :
    relIdeal C α h k q lam = Cover.idealOf k α (relsAt C h k q) lam := by
  refine congrArg (Submodule.span _) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro (((⟨i, v, rfl⟩ | ⟨i, j, v, hij, rfl⟩) | ⟨e, i, j, v, hij, rfl⟩) | hx)
    · exact ⟨v, _, Or.inl ⟨i, rfl⟩, rfl⟩
    · exact ⟨v, _, Or.inr (Or.inl ⟨i, j, hij, rfl⟩), rfl⟩
    · exact ⟨v, _, Or.inr (Or.inr ⟨e, i, j, hij, rfl⟩), rfl⟩
    · exact absurd hα hx
  · rintro ⟨v, r, ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨e, i, j, hij, rfl⟩, rfl⟩
    · exact Or.inl (Or.inl (Or.inl ⟨i, v, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨i, j, v, hij, rfl⟩))
    · exact Or.inl (Or.inr ⟨e, i, j, v, hij, rfl⟩)

/-- The relations of a cover map to relations. -/
theorem mapWords_mem_relsAt (s : Finset I) (lam : X) (x : Cover.Lattice s)
    (r : FreeAlgebra k (ℤˣ × s))
    (hr : r ∈ relsAt (C.restrict s) (Cover.coroot α h s lam) k q x) :
    Cover.mapWords k s r ∈ relsAt C h k q (Cover.proj α s lam x) := by
  rcases hr with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨e, i, j, hij, rfl⟩
  · exact Or.inl ⟨i, by simp [Cover.coroot]⟩
  · exact Or.inr (Or.inl ⟨i, j, fun e => hij (Subtype.ext e), by simp⟩)
  · exact Or.inr (Or.inr ⟨e, i, j, fun e => hij (Subtype.ext e), by
      simp [qSerre, CartanDatum.serreExp]⟩)

/-- Products of divided powers push forward. -/
theorem mapWords_divWordFree (s : Finset I) (w : List (ℤˣ × s × ℕ)) :
    Cover.mapWords k s (divWordFree (C.restrict s) k q w) =
      divWordFree C k q (w.map fun p => (p.1, ((p.2.1 : I), p.2.2))) := by
  simp [divWordFree, map_list_prod, Function.comp_def, dividedPowerB]

end UdotOver

namespace AUdot

variable (C : CartanDatum I) (α : I → X) (h : I → X →+ ℤ)
  (hα : ∀ i j, h i (α j) = C.cartan i j) (s : Finset I) (lam : X)

open UdotOver (mkFrom)

/-- The map on classes from a cover. -/
def pushFrom (x : Cover.Lattice s) :
    UdotOver.From (C.restrict s) (Cover.root s) (Cover.coroot α h s lam) (RatFunc ℚ)
        Udot.indeterminate x →ₗ[RatFunc ℚ]
      UdotOver.From C α h (RatFunc ℚ) Udot.indeterminate (Cover.proj α s lam x) :=
  (Submodule.liftQ
      ((UdotOver.relIdeal (C.restrict s) (Cover.root s) (Cover.coroot α h s lam) (RatFunc ℚ)
        Udot.indeterminate x).restrictScalars (RatFunc ℚ))
      ((mkFrom C α h (RatFunc ℚ) Udot.indeterminate (Cover.proj α s lam x)).restrictScalars
        (RatFunc ℚ) ∘ₗ (Cover.mapWords (RatFunc ℚ) s).toLinearMap)
      fun a ha => LinearMap.mem_ker.2 <|
        (Submodule.Quotient.mk_eq_zero _).2 <| by
          rw [UdotOver.relIdeal_eq_idealOf C α h _ _ hα]
          rw [Submodule.restrictScalars_mem,
            UdotOver.relIdeal_eq_idealOf _ _ _ _ _ (Cover.coroot_root α h s lam C hα)] at ha
          exact Cover.mapWords_mem_idealOf α (UdotOver.mapWords_mem_relsAt C α h _ _ s lam) ha) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv (RatFunc ℚ) _).symm.toLinearMap

/-- The value on a class. -/
theorem pushFrom_mkFrom (x : Cover.Lattice s) (a : FreeAlgebra (RatFunc ℚ) (ℤˣ × s)) :
    pushFrom C α h hα s lam x (mkFrom (C.restrict s) (Cover.root s) (Cover.coroot α h s lam)
        (RatFunc ℚ) Udot.indeterminate x a) =
      mkFrom C α h (RatFunc ℚ) Udot.indeterminate (Cover.proj α s lam x)
        (Cover.mapWords (RatFunc ℚ) s a) :=
  rfl

/-- The weight spaces go to the weight spaces. -/
theorem pushFrom_mem (x y : Cover.Lattice s)
    {z : UdotOver.From (C.restrict s) (Cover.root s) (Cover.coroot α h s lam) (RatFunc ℚ)
      Udot.indeterminate x}
    (hz : z ∈ UdotOver.homSubmodule (C.restrict s) (Cover.root s) (Cover.coroot α h s lam)
      (RatFunc ℚ) Udot.indeterminate x y) :
    pushFrom C α h hα s lam x z ∈ UdotOver.homSubmodule C α h (RatFunc ℚ) Udot.indeterminate
      (Cover.proj α s lam x) (Cover.proj α s lam y) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v, hv, rfl⟩ := hz
    rw [pushFrom_mkFrom]
    refine Submodule.subset_span ⟨_, ?_, congrArg _ (Cover.mapWords_monomial (RatFunc ℚ) s v)⟩
    rw [← hv, map_add, Cover.proj_wt]
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- The map on weight spaces of `U̇` from a cover. -/
def pushUdot (x y : Cover.Lattice s) :
    UdotOver.Hom (C.restrict s) (Cover.root s) (Cover.coroot α h s lam) (RatFunc ℚ)
        Udot.indeterminate x y →ₗ[RatFunc ℚ]
      UdotOver.Hom C α h (RatFunc ℚ) Udot.indeterminate (Cover.proj α s lam x)
        (Cover.proj α s lam y) :=
  LinearMap.restrict (pushFrom C α h hα s lam x) fun _ hz => pushFrom_mem C α h hα s lam x y hz

/-- The weight of a pushed sequence. -/
theorem proj_add_wtDiv {x y : Cover.Lattice s} (w : List (ℤˣ × s × ℕ))
    (hw : x + Udot.wtDiv (Cover.root s) w = y) :
    Cover.proj α s lam x + Udot.wtDiv α (w.map fun p => (p.1, ((p.2.1 : I), p.2.2))) =
      Cover.proj α s lam y := by
  rw [← hw, map_add, Cover.proj_wtDiv]

/-- Products of divided powers of `U̇` push forward. -/
theorem pushUdot_divWord (x y : Cover.Lattice s) (w : List (ℤˣ × s × ℕ))
    (hw : x + Udot.wtDiv (Cover.root s) w = y) :
    pushUdot C α h hα s lam x y (UdotOver.divWord (C.restrict s) (Cover.root s)
        (Cover.coroot α h s lam) (RatFunc ℚ) Udot.indeterminate w x y hw) =
      UdotOver.divWord C α h (RatFunc ℚ) Udot.indeterminate
        (w.map fun p => (p.1, ((p.2.1 : I), p.2.2))) (Cover.proj α s lam x) (Cover.proj α s lam y)
        (proj_add_wtDiv α s lam w hw) :=
  Subtype.ext ((pushFrom_mkFrom C α h hα s lam x _).trans
    (congrArg _ (UdotOver.mapWords_divWordFree C (RatFunc ℚ) Udot.indeterminate s w)))

/-- The integral forms go to the integral forms. -/
theorem pushUdot_mem (x y : Cover.Lattice s)
    {z : UdotOver.Hom (C.restrict s) (Cover.root s) (Cover.coroot α h s lam) (RatFunc ℚ)
      Udot.indeterminate x y}
    (hz : z ∈ AUdotOver.homSubmodule (C.restrict s) (Cover.root s) (Cover.coroot α h s lam)
      (RatFunc ℚ) Udot.indeterminate x y) :
    pushUdot C α h hα s lam x y z ∈ AUdotOver.homSubmodule C α h (RatFunc ℚ) Udot.indeterminate
      (Cover.proj α s lam x) (Cover.proj α s lam y) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w, hw, rfl⟩ := hz
    rw [pushUdot_divWord]
    exact Submodule.subset_span ⟨_, _, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha =>
    rw [AUdotOver.laurent_smul_def, map_smul, ← AUdotOver.laurent_smul_def]
    exact Submodule.smul_mem _ c ha

/-- The map on weight spaces of the integral form from a cover. -/
def push (x y : Cover.Lattice s) :
    AUdot.Hom (C.restrict s) (Cover.root s) (Cover.coroot α h s lam) x y →ₗ[LaurentPolynomial ℤ]
      AUdot.Hom C α h (Cover.proj α s lam x) (Cover.proj α s lam y) where
  toFun z := ⟨pushUdot C α h hα s lam x y z.1, pushUdot_mem C α h hα s lam x y z.2⟩
  map_add' a b := Subtype.ext (map_add (pushUdot C α h hα s lam x y) a.1 b.1)
  map_smul' _ a := Subtype.ext (map_smul (pushUdot C α h hα s lam x y) _ a.1)

/-- Products of divided powers of the integral form push forward. -/
theorem push_divWord (x y : Cover.Lattice s) (w : List (ℤˣ × s × ℕ))
    (hw : x + Udot.wtDiv (Cover.root s) w = y) :
    push C α h hα s lam x y (AUdot.divWord (C.restrict s) (Cover.root s) (Cover.coroot α h s lam)
        w x y hw) =
      AUdot.divWord C α h (w.map fun p => (p.1, ((p.2.1 : I), p.2.2))) (Cover.proj α s lam x)
        (Cover.proj α s lam y) (proj_add_wtDiv α s lam w hw) :=
  Subtype.ext (pushUdot_divWord C α h hα s lam x y w hw)

end AUdot

end QuantumGroup
