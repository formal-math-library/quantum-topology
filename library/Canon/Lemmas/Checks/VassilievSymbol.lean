/-
The symbol of a Vassiliev invariant in the order of the invariant, and the finiteness of the
modules of Vassiliev invariants.
-/
import Canon.Lemmas.Vassiliev.Fundamental.Assembly
import Canon.Lemmas.Vassiliev.SymbolUnique
import Canon.Lemmas.ChordDiagram.Order
import Mathlib.RingTheory.Noetherian.Basic

/-!
# The order of a Vassiliev invariant and its symbol

For knots in `ℝ³` the relation `Vassiliev.IsSymbol d v f` is the graph of a linear map `α_d` on
the module `V_d` of the invariants of order at most `d`.  The map of order `0` is injective and
the kernel of `α_{d+1}` is `V_d`.

* `Checks.VassilievSymbol.isSymbol_iff`: on `V_d` the relation is the graph of the linear map.
* `Checks.VassilievSymbol.isLeast_iff_exists_isSymbol`: the order of an invariant `v ≠ 0` is the
  only number `d` for which `v` has a symbol in order `d` that is not the zero function.  So the
  symbol of `v`, which is taken in the order of `v`, is its only symbol that is not zero.
* `Checks.VassilievSymbol.finite_invariantsOfOrderLE`: over a Noetherian ring the module `V_d` is
  finitely generated, as there are finitely many chord diagrams of each order.
-/

open scoped Manifold

namespace Checks.VassilievSymbol

open Knot Vassiliev ChordDiagram

variable {R : Type*} [CommRing R]

/-- Let `v` be a Vassiliev invariant of knots of order at most `d`.  A function `f` on the chord
diagrams of order `d` is the symbol of `v` in order `d` exactly when it is the value at `v` of the
linear map `Vassiliev.symbolMap d`. -/
theorem isSymbol_iff {d : ℕ} (v : ↥(invariantsOfOrderLE R 1 d))
    (f : {D : OnCircles 1 // D.order = d} → R) :
    IsSymbol d v.1 f ↔ f = (symbolMap d v).1 :=
  ⟨fun h => funext fun D => isSymbolAt_unique (h D) (isSymbol_symbolMap v D),
    fun h => h ▸ isSymbol_symbolMap v⟩

/-- An invariant of knots that has a symbol in order `d` is of order at most `d`. -/
theorem mem_of_isSymbol {d : ℕ}
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → R}
    {f : {D : OnCircles 1 // D.order = d} → R} (h : IsSymbol d v f) :
    v ∈ invariantsOfOrderLE R 1 d := by
  have h0 := (h ⟨ofEndpoints fun (_ : Fin d) _ => ((0 : Fin 1), (0 : ℝ)),
    order_ofEndpoints _⟩).1
  rwa [order_ofEndpoints] at h0

/-- Let `v` be a function of knots that is not zero.  The order of `v` is `d`, which means that
`v` is a Vassiliev invariant of order at most `d` and of order at most no smaller number, exactly
when `v` has a symbol in order `d` that is not the zero function. -/
theorem isLeast_iff_exists_isSymbol
    {v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → R} (hv : v ≠ 0)
    (d : ℕ) :
    IsLeast {m | v ∈ invariantsOfOrderLE R 1 m} d ↔
      ∃ f : {D : OnCircles 1 // D.order = d} → R, IsSymbol d v f ∧ f ≠ 0 := by
  constructor
  · rintro ⟨hd, hmin⟩
    refine ⟨_, isSymbol_symbolMap ⟨v, hd⟩, fun h0 => ?_⟩
    have hker : (⟨v, hd⟩ : ↥(invariantsOfOrderLE R 1 d)) ∈ LinearMap.ker (symbolMap (R := R) d) :=
      LinearMap.mem_ker.2 (Subtype.ext h0)
    cases d with
    | zero =>
      rw [LinearMap.ker_eq_bot.2 injective_symbolMap_zero, Submodule.mem_bot] at hker
      exact hv (congrArg Subtype.val hker)
    | succ n =>
      rw [ker_symbolMap] at hker
      exact absurd (hmin hker) (Nat.not_succ_le_self n)
  · rintro ⟨f, hf, hf0⟩
    refine ⟨mem_of_isSymbol hf, fun m hm => not_lt.1 fun hmd => hf0 ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hmd)
    have hn : Link.IsVassilievOfOrderLE n v :=
      ⟨hm.1, fun k K T hk hT => hm.2 k K T ((Nat.le_of_lt_succ hmd).trans_lt hk) hT⟩
    have hker : (⟨v, mem_of_isSymbol hf⟩ : ↥(invariantsOfOrderLE R 1 (n + 1))) ∈
        LinearMap.ker (symbolMap (R := R) (n + 1)) := by
      rw [ker_symbolMap]
      exact hn
    exact ((isSymbol_iff ⟨v, mem_of_isSymbol hf⟩ f).1 hf).trans
      (congrArg Subtype.val (LinearMap.mem_ker.1 hker))

/-- Over a Noetherian ring the module of the Vassiliev invariants of knots of order at most `d` is
finitely generated. -/
theorem finite_invariantsOfOrderLE [IsNoetherianRing R] (d : ℕ) :
    Module.Finite R ↥(invariantsOfOrderLE R 1 d) := by
  have hfin (m : ℕ) : Finite {D : OnCircles 1 // D.order = m} :=
    (OnCircles.finite_order 1 m).to_subtype
  have key : IsNoetherian R ↥(invariantsOfOrderLE R 1 d) := by
    induction d with
    | zero => exact isNoetherian_of_injective (symbolMap (R := R) 0) injective_symbolMap_zero
    | succ n ih =>
      have hle : invariantsOfOrderLE R 1 n ≤ invariantsOfOrderLE R 1 (n + 1) :=
        fun v hv => ⟨hv.1, fun k K T hk hT => hv.2 k K T (n.lt_succ_self.trans hk) hT⟩
      have := isNoetherian_of_linearEquiv (Submodule.submoduleOfEquivOfLe hle).symm
      exact isNoetherian_of_range_eq_ker
        (M := ↥((invariantsOfOrderLE R 1 n).submoduleOf (invariantsOfOrderLE R 1 (n + 1))))
        (Submodule.subtype _) (symbolMap (R := R) (n + 1))
        ((Submodule.range_subtype _).trans (ker_symbolMap n).symm)
  infer_instance

end Checks.VassilievSymbol
