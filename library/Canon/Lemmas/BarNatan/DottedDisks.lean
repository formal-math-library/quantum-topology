/-
The dotted disks span the morphisms out of a smoothing without loops.
-/
import Canon.Lemmas.BarNatan.DottedSpan

/-!
# The dotted disks out of the empty smoothing

Let `O₀` and `O'` be smoothings without boundary points.  The dotted cobordism
`BarNatan.DottedCobordism.dotDisks O₀ O' T` consists of one disk bounded by each loop, the disks
bounded by the loops of the set `T` of loops of `O'` carrying one dot each.  When `O₀` has no
loop, these `2 ^ n` families of disks, `n` the number of loops of `O'`, span the morphisms from
`O₀` to `O'` of `BarNatan.Cob3Dotl R 0` (`BarNatan.Cob3Dotl.span_dotDisks`).
-/

namespace BarNatan

open Finset

namespace DottedCobordism

/-- The number of dots at a port in the family of disks whose dots lie on the loops of `T`. -/
def dotsOn {O₀ O' : Smoothing 0} (T : Finset O'.Loop) : Port O₀ O' → ℕ
  | Sum.inr (Sum.inr l) => if l ∈ T then 1 else 0
  | _ => 0

/-- The family of disks, one bounded by each loop of `O₀` and of `O'`, in which the disks
bounded by the loops of `T` carry one dot each and the others none. -/
def dotDisks (O₀ O' : Smoothing 0) (T : Finset O'.Loop) : DottedCobordism O₀ O' :=
  disks O₀ O' (dotsOn T) (by
    rintro (i | l) (j | m) h
    · exact i.elim0
    · exact h.elim
    · exact h.elim
    · rw [show l = m from h])

variable {O₀ O' : Smoothing 0}

/-- In a family of disks, two ports lie on the same component only if they are equal. -/
theorem dotDisks_rel (T : Finset O'.Loop) (x y : Port O₀ O') :
    (dotDisks O₀ O' T).rel.r x y ↔ x = y := by
  rcases x with i | l
  · exact i.elim0
  rcases y with j | m
  · exact j.elim0
  · exact ⟨fun h => congrArg Sum.inr h, fun h => Sum.inr_injective h⟩

/-- The components of a family of disks have genus `0`. -/
theorem dotDisks_genus (T : Finset O'.Loop) (x : Port O₀ O') : (dotDisks O₀ O' T).genus x = 0 :=
  rfl

/-- A family of disks has no closed component. -/
theorem dotDisks_closed (T : Finset O'.Loop) : (dotDisks O₀ O' T).closed = 0 :=
  rfl

/-- In the family of disks `dotDisks O₀ O' T`, the disk of a loop of `O'` carries one dot when
the loop lies in `T` and none otherwise. -/
theorem dotDisks_dots (T : Finset O'.Loop) (l : O'.Loop) :
    (dotDisks O₀ O' T).dots (Sum.inr (Sum.inr l)) = if l ∈ T then 1 else 0 :=
  rfl

/-- A dotted cobordism out of a smoothing without loops all of whose components are disks with
at most one dot is the family of disks whose dots lie on the loops that carry a dot. -/
theorem IsDisks.eq_dotDisks [IsEmpty O₀.Loop] {C : DottedCobordism O₀ O'} (h : C.IsDisks) :
    C = dotDisks O₀ O' (univ.filter fun l => C.dots (Sum.inr (Sum.inr l)) = 1) := by
  refine h.eq_disks.trans ?_
  have hδ : C.dots = dotsOn (univ.filter fun l => C.dots (Sum.inr (Sum.inr l)) = 1) := by
    funext x
    rcases x with i | l | l
    · exact i.elim0
    · exact isEmptyElim l
    · have h1 := (h.2 (Sum.inr (Sum.inr l))).2
      change _ = if l ∈ _ then 1 else 0
      by_cases h0 : C.dots (Sum.inr (Sum.inr l)) = 1
      · rw [if_pos (mem_filter.2 ⟨mem_univ l, h0⟩), h0]
      · have hl : l ∉ univ.filter fun l => C.dots (Sum.inr (Sum.inr l)) = 1 :=
          fun hl => h0 (mem_filter.1 hl).2
        rw [if_neg hl]
        omega
  unfold dotDisks
  congr 1

end DottedCobordism

namespace Cob3Dotl

variable (R : Type) [CommRing R] (O₀ O' : Smoothing 0)

/-- **The dotted disks span the morphisms out of a smoothing without loops.**  In
`Cob3Dotl R 0`, every morphism from a smoothing `O₀` without loops to `O'` is an `R`-linear
combination of the families of disks `dotDisks O₀ O' T`, one for each set `T` of loops of
`O'`. -/
theorem span_dotDisks [IsEmpty O₀.Loop] :
    Submodule.span R (Set.range fun T : Finset O'.Loop =>
      Cob3Dotl.homMk R (DottedCobordism.dotDisks O₀ O' T)) = ⊤ := by
  refine top_unique fun f _ => ?_
  refine Submodule.span_mono ?_ (mem_span_isDisks R f)
  rintro _ ⟨C, hC, rfl⟩
  exact ⟨_, congrArg (Cob3Dotl.homMk R) hC.eq_dotDisks.symm⟩

end Cob3Dotl

end BarNatan
