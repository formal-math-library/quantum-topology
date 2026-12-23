/-
Dotted cobordisms between the two smoothings on two strands, and under a cap.
-/
import Canon.Khovanov.JonesWenzlProjector.UniversalProjector
import Canon.Lemmas.BarNatan.DottedCircle
import Canon.Lemmas.BarNatan.DottedRelations

/-!
# Cobordisms of two strands

The saddle from the two vertical strands to the turnback, the dots on the two arcs of the
turnback, and their images under a cap: the turnback becomes a cap and a circle, the dot on its
upper arc lies on the circle and the dot on its lower arc on the cap.  Neck cutting on the circle
gives the equations of a contraction.

## Main results

* `BarNatan.TwoStrand.saddle_comp_sub`, `BarNatan.TwoStrand.diff_comp_sum`: the composites of
  neighbouring differentials of the projector on two strands vanish.
* `BarNatan.TwoStrand.merge_comp_split_cut`, `BarNatan.TwoStrand.circleCut`: the identities
  of neck cutting under the cap.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

namespace TwoStrand

open TemperleyLiebB (Diagram)

/-- The two vertical strands. -/
abbrev strands : Smoothing (2 + 2) := Smoothing.ofDiagram (Diagram.id 2)

/-- The turnback on two strands. -/
abbrev turn : Smoothing (2 + 2) := Smoothing.ofDiagram (Diagram.cupCap 0 (Nat.lt_succ_self 1))

/-- The cap on two points. -/
abbrev capArc : Smoothing (2 + 0) := Smoothing.ofDiagram (capDiagram 2 0 (Nat.lt_succ_self 1))

/-- A smoothing below the cap, as the contents of the stacking diagram. -/
def underCap (O : Smoothing (2 + 2)) : ∀ i, Smoothing (stackSizes 2 2 0 i)
  | ⟨0, _⟩ => capArc
  | ⟨1, _⟩ => O

/-- The smoothing under the cap. -/
abbrev capped (O : Smoothing (2 + 2)) : Smoothing (2 + 0) :=
  (stackArcs 2 2 0).smoothing (underCap O)

/-- A cobordism below the cap. -/
def underCapCob {O O' : Smoothing (2 + 2)} (C : DottedCobordism O O') :
    ∀ i, DottedCobordism (underCap O i) (underCap O' i)
  | ⟨0, _⟩ => DottedCobordism.id capArc
  | ⟨1, _⟩ => C

variable {k : ℕ}

/-- The product cobordism with `d` dots on the sheets over the arcs, read at their first ends, and
`l` on every cylinder. -/
def dotted (O : Smoothing k) (d : Fin k → ℕ) (l : ℕ) : DottedCobordism O O :=
  { DottedCobordism.id O with
    dots := fun x => Sum.elim d (fun _ => l) (Cobordism.idLabel O x)
    dots_congr := fun _ _ e => congrArg (Sum.elim d fun _ => l) e }

/-- Three components at most: all boundary points lie on the one called `p`, the loops on those
given by `g`. -/
def sheets (O O' : Smoothing k) (p : Fin 3) (g : O.Loop ⊕ O'.Loop → Fin 3) :
    DottedCobordism O O' where
  rel := Setoid.ker (Sum.elim (fun _ => p) g : Port O O' → Fin 3)
  decRel := fun _ _ => inferInstanceAs (Decidable (_ = _))
  rel_pair := fun _ => rfl
  rel_pair' := fun _ => rfl
  genus := fun _ => 0
  genus_congr := fun _ _ _ => rfl
  dots := fun _ => 0
  dots_congr := fun _ _ _ => rfl
  closed := 0

/-- The saddle from the strands to the turnback. -/
def saddle : DottedCobordism strands turn := sheets strands turn 0 fun _ => 0

/-- The dot on the upper arc of the turnback. -/
def dotUpper : DottedCobordism turn turn := dotted turn ![0, 0, 1, 0] 0

/-- The dot on the lower arc of the turnback. -/
def dotLower : DottedCobordism turn turn := dotted turn ![1, 0, 0, 0] 0

/-- Under the cap: the dot on the circle. -/
def dotCircle : DottedCobordism (capped turn) (capped turn) := dotted (capped turn) ![0, 0] 1

/-- Under the cap: the dot on the arc. -/
def dotArc : DottedCobordism (capped turn) (capped turn) := dotted (capped turn) ![1, 0] 0

/-- Under the cap: the circle split off the arc. -/
def split : DottedCobordism (capped strands) (capped turn) :=
  sheets (capped strands) (capped turn) 0 fun _ => 0

/-- Under the cap: the circle dies. -/
def death : DottedCobordism (capped turn) (capped strands) :=
  sheets (capped turn) (capped strands) 2 (Sum.elim (fun _ => 0) fun _ => 2)

/-- Under the cap: the circle dies and is born again. -/
def deathBirth : DottedCobordism (capped turn) (capped turn) :=
  sheets (capped turn) (capped turn) 2 (Sum.elim (fun _ => 0) fun _ => 1)

/-- The cylinder over the circle, cut open. -/
def cutCylinder : DottedCobordism ((capped turn).addLoops 2) (capped turn) :=
  sheets ((capped turn).addLoops 2) (capped turn) 2
    (Sum.elim (fun m => Sum.elim (fun _ => 0) Fin.castSucc ((capped turn).splitLoop m)) fun _ => 1)

/-- The death of the circle followed by the split, cut open. -/
def cutSplit : DottedCobordism ((capped turn).addLoops 2) (capped turn) :=
  sheets ((capped turn).addLoops 2) (capped turn) 0
    (Sum.elim (fun m => Sum.elim (fun _ => 2) Fin.castSucc ((capped turn).splitLoop m)) fun _ => 1)

theorem dotMap_saddle : (stackArcs 2 2 0).dotMap (underCapCob saddle) = split := by decide +kernel

theorem dotMap_dotUpper : (stackArcs 2 2 0).dotMap (underCapCob dotUpper) = dotCircle := by
  decide +kernel

theorem dotMap_dotLower : (stackArcs 2 2 0).dotMap (underCapCob dotLower) = dotArc := by
  decide +kernel

theorem deg_saddle : saddle.deg = -1 := by decide +kernel

theorem deg_dotUpper : dotUpper.deg = -2 := by decide +kernel

theorem deg_dotLower : dotLower.deg = -2 := by decide +kernel

theorem deg_death : death.deg = 1 := by decide +kernel

theorem deg_deathBirth : deathBirth.deg = 2 := by decide +kernel

variable (R : Type) [CommRing R]

/-- A dot moves across the saddle. -/
theorem saddle_comp_sub :
    Cob3Dotl.homMk R saddle ≫ (Cob3Dotl.homMk R dotUpper - Cob3Dotl.homMk R dotLower) = 0 := by
  rw [Preadditive.comp_sub, Cob3Dotl.homMk_comp, Cob3Dotl.homMk_comp,
    show saddle.comp dotUpper = saddle.comp dotLower by decide +kernel, sub_self]

/-- Neighbouring differentials between turnbacks compose to zero. -/
theorem diff_comp_sum :
    (Cob3Dotl.homMk R dotUpper - Cob3Dotl.homMk R dotLower) ≫
        (Cob3Dotl.homMk R dotUpper + Cob3Dotl.homMk R dotLower) = 0 ∧
      (Cob3Dotl.homMk R dotUpper + Cob3Dotl.homMk R dotLower) ≫
        (Cob3Dotl.homMk R dotUpper - Cob3Dotl.homMk R dotLower) = 0 := by
  have hU : Cob3Dotl.homMk R (dotUpper.comp dotUpper) = 0 :=
    Cob3Dotl.homMk_eq_zero_of_two_le_dots R _ (Sum.inl (2 : Fin 4)) (by decide +kernel)
  have hL : Cob3Dotl.homMk R (dotLower.comp dotLower) = 0 :=
    Cob3Dotl.homMk_eq_zero_of_two_le_dots R _ (Sum.inl (0 : Fin 4)) (by decide +kernel)
  have hc : dotUpper.comp dotLower = dotLower.comp dotUpper := by decide +kernel
  constructor <;>
    simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sub_comp,
      Preadditive.comp_sub, Cob3Dotl.homMk_comp, hU, hL, hc] <;> abel

/-- The circle split off the arc dies to leave the arc. -/
theorem split_comp_death :
    Cob3Dotl.homMk R split ≫ Cob3Dotl.homMk R death = 𝟙 (Cob3Dotl.of R (capped strands)) := by
  rw [Cob3Dotl.homMk_comp, show split.comp death = DottedCobordism.id (capped strands) by
    decide +kernel, Cob3Dotl.homMk_id]

/-- The dot on the arc commutes with death and birth. -/
theorem deathBirth_comp_dotArc :
    Cob3Dotl.homMk R deathBirth ≫ Cob3Dotl.homMk R dotArc =
      Cob3Dotl.homMk R dotArc ≫ Cob3Dotl.homMk R deathBirth := by
  rw [Cob3Dotl.homMk_comp, Cob3Dotl.homMk_comp,
    show deathBirth.comp dotArc = dotArc.comp deathBirth by decide +kernel]

/-- Neck cutting on the cylinder over the circle. -/
theorem circleCut :
    Cob3Dotl.homMk R dotCircle ≫ Cob3Dotl.homMk R deathBirth +
        Cob3Dotl.homMk R deathBirth ≫ Cob3Dotl.homMk R dotCircle =
      𝟙 (Cob3Dotl.of R (capped turn)) := by
  have h := Cob3Dotl.homMk_neck_comp R cutCylinder
  rw [show (DottedCobordism.neck (capped turn)).comp cutCylinder =
      DottedCobordism.id (capped turn) by decide +kernel,
    show (DottedCobordism.caps (capped turn) ![1, 0]).comp cutCylinder =
      dotCircle.comp deathBirth by decide +kernel,
    show (DottedCobordism.caps (capped turn) ![0, 1]).comp cutCylinder =
      deathBirth.comp dotCircle by decide +kernel,
    Cob3Dotl.homMk_id, ← Cob3Dotl.homMk_comp, ← Cob3Dotl.homMk_comp] at h
  exact h.symm

/-- Neck cutting on the death of the circle followed by the split. -/
theorem merge_comp_split_cut :
    Cob3Dotl.homMk R death ≫ Cob3Dotl.homMk R split =
      Cob3Dotl.homMk R dotArc ≫ Cob3Dotl.homMk R deathBirth +
        Cob3Dotl.homMk R deathBirth ≫ Cob3Dotl.homMk R dotCircle := by
  have h := Cob3Dotl.homMk_neck_comp R cutSplit
  rw [show (DottedCobordism.neck (capped turn)).comp cutSplit = death.comp split by decide +kernel,
    show (DottedCobordism.caps (capped turn) ![1, 0]).comp cutSplit = dotArc.comp deathBirth by
      decide +kernel,
    show (DottedCobordism.caps (capped turn) ![0, 1]).comp cutSplit =
      deathBirth.comp dotCircle by decide +kernel,
    ← Cob3Dotl.homMk_comp, ← Cob3Dotl.homMk_comp, ← Cob3Dotl.homMk_comp] at h
  exact h

end TwoStrand

end BarNatan

end
