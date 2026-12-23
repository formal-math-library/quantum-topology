import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Syzygies
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Covers closed under intersection, with principal restrictions

In the order on the members of a cover by stable affine opens smaller opens are larger, so that
intersections are joins.  A function on `U` cuts out `V` if its restriction to each `W` inside `U`
cuts out the intersection of `V` and `W`.

## Main definitions

* `FurtherTheory.HasIntersections`, `FurtherTheory.inter`: intersections.
* `FurtherTheory.IsCutOut`: a function that cuts out a smaller open.
* `FurtherTheory.HasCuts`: every smaller open is cut out by a function.
-/

open AlgebraicGeometry GradedRingDiagram

noncomputable section

namespace FurtherTheory

variable {P : Type} [Preorder P]

/-- Any two opens have an intersection. -/
class HasIntersections (P : Type) [Preorder P] : Prop where
  exists_isLUB (U V : P) : ∃ W, IsLUB {U, V} W

section inter

variable [HasIntersections P] (U V : P) {U' V' W : P}

/-- The intersection of two opens. -/
def inter : P := (HasIntersections.exists_isLUB U V).choose

theorem isLUB_inter : IsLUB {U, V} (inter U V) :=
  (HasIntersections.exists_isLUB U V).choose_spec

theorem le_inter_left : U ≤ inter U V := (isLUB_inter U V).1 (Set.mem_insert _ _)

theorem le_inter_right : V ≤ inter U V := (isLUB_inter U V).1 (Set.mem_insert_of_mem _ rfl)

variable {U V}

theorem inter_le (h : U ≤ W) (h' : V ≤ W) : inter U V ≤ W :=
  (isLUB_inter U V).2 (by simp [h, h'])

theorem inter_mono (h : U ≤ U') (h' : V ≤ V') : inter U V ≤ inter U' V' :=
  inter_le (h.trans (le_inter_left _ _)) (h'.trans (le_inter_right _ _))

end inter

variable {X : GradedRingDiagram P} {U V W : P}

/-- The function `g` on `U` cuts the smaller open `V` out of `U`, and so it does on every open
inside `U`. -/
def IsCutOut (V : P) (g : X.ring U) : Prop :=
  ∀ ⦃W T : P⦄ (hW : U ≤ W) (hT : W ≤ T), IsLUB {V, W} T →
    letI := (X.res hT).toRingHom.toAlgebra
    IsLocalization.Away (X.res hW g) (X.ring T)

namespace IsCutOut

variable {g : X.ring U}

theorem isLocalization (hg : IsCutOut V g) (h : U ≤ V) :
    letI := (X.res h).toRingHom.toAlgebra
    IsLocalization.Away g (X.ring V) := by
  have h' := hg le_rfl h ⟨by simp [upperBounds, h], fun _ hW => hW (Set.mem_insert _ _)⟩
  rwa [X.res_self] at h'

/-- The restriction of a function that cuts out `V` cuts out the intersection with `V`. -/
theorem res (hg : IsCutOut V g) (h : U ≤ W) {T : P} (hT : IsLUB {V, W} T) :
    IsCutOut T (X.res h g) := by
  intro W' T' hW' hT' hl
  rw [X.res_trans]
  refine hg (h.trans hW') hT' ⟨?_, fun Z hZ => hl.2 ?_⟩
  · rintro _ (rfl | rfl)
    exacts [(hT.1 (Set.mem_insert _ _)).trans (hl.1 (Set.mem_insert _ _)),
      hl.1 (Set.mem_insert_of_mem _ rfl)]
  · have hZ' := hZ (Set.mem_insert_of_mem _ rfl)
    rintro _ (rfl | rfl)
    · exact hT.2 (by
        rintro _ (rfl | rfl)
        exacts [hZ (Set.mem_insert _ _), hW'.trans hZ'])
    · exact hZ'

end IsCutOut

/-- Every smaller open is cut out by a function. -/
class HasCuts (X : GradedRingDiagram P) : Prop where
  exists_isCutOut {U V : P} (h : U ≤ V) : ∃ g : X.ring U, IsCutOut V g

end FurtherTheory

end
