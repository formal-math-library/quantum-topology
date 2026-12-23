import Canon.Lemmas.BarNatan.CircleContraction
import Canon.Lemmas.BarNatan.ReidemeisterOne

/-!
# The cobordisms of the first Reidemeister move

The retraction and the inclusion of the invariance proof for the first Reidemeister move
(`BarNatan.kinkRetractBot`, `BarNatan.kinkRetractTop`) are made of the cobordisms
`BarNatan.Cobordism.disks` and `BarNatan.Cob3l.handleSubTube`: the curtain with a disk bounded by
the loop, and the curtain with a handle on the loop minus the curtain joined to the loop
(`BarNatan.kinkRetractBot_eq`, `BarNatan.kinkRetractTop_eq`).
-/

open CategoryTheory

namespace BarNatan

open TangleDiagram

set_option maxRecDepth 100000 in
/-- The sheets of the first Reidemeister move in which the loop bounds a component of its own
are the cobordisms in which every circle bounds a component of its own. -/
theorem kinkSheet_false_eq :
    (∀ b : Bool, kinkSheet (kinkLoop b) strandSmoothing false 0 =
        Cobordism.disksOfGenus (kinkLoop b) strandSmoothing 0) ∧
      (∀ b : Bool, kinkSheet (kinkLoop b) strandSmoothing false 1 =
        Cobordism.disksOfGenus (kinkLoop b) strandSmoothing 1) ∧
      (∀ b : Bool, kinkSheet strandSmoothing (kinkLoop b) false 0 =
        Cobordism.disksOfGenus strandSmoothing (kinkLoop b) 0) ∧
      ∀ b : Bool, kinkSheet strandSmoothing (kinkLoop b) false 1 =
        Cobordism.disksOfGenus strandSmoothing (kinkLoop b) 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The sheets of the first Reidemeister move in which the loop lies on the curtain are the
connected cobordisms of genus `0`. -/
theorem kinkSheet_true_eq :
    (∀ b : Bool, kinkSheet (kinkLoop b) strandSmoothing true 0 =
        Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) (fun _ => rfl)) ∧
      ∀ b : Bool, kinkSheet strandSmoothing (kinkLoop b) true 0 =
        Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) (fun _ => rfl) := by
  decide +kernel

/-- The retraction of the first Reidemeister move for the curl whose `0`-smoothing has a loop is
the disk that caps the loop off, and the inclusion is the handle on the loop minus the tube. -/
theorem kinkRetractBot_eq :
    kinkRetractBot.G = Cob3l.homMk (Cobordism.disks (kinkLoop false) strandSmoothing) ∧
      kinkRetractBot.F = Cob3l.handleSubTube strandSmoothing (kinkLoop false) := by
  refine ⟨congrArg Cob3l.homMk (kinkSheet_false_eq.1 false), ?_⟩
  change Cob3l.homMk (kinkSheet strandSmoothing (kinkLoop false) false 1) -
    Cob3l.homMk (kinkSheet strandSmoothing (kinkLoop false) true 0) = _
  rw [kinkSheet_false_eq.2.2.2 false, kinkSheet_true_eq.2 false]
  rfl

/-- The inclusion of the first Reidemeister move for the curl whose `1`-smoothing has a loop is
the disk that creates the loop, and the retraction is the handle on the loop minus the tube. -/
theorem kinkRetractTop_eq :
    kinkRetractTop.F = Cob3l.homMk (Cobordism.disks strandSmoothing (kinkLoop true)) ∧
      kinkRetractTop.G = Cob3l.handleSubTube (kinkLoop true) strandSmoothing := by
  refine ⟨congrArg Cob3l.homMk (kinkSheet_false_eq.2.2.1 true), ?_⟩
  change Cob3l.homMk (kinkSheet (kinkLoop true) strandSmoothing false 1) -
    Cob3l.homMk (kinkSheet (kinkLoop true) strandSmoothing true 0) = _
  rw [kinkSheet_false_eq.2.1 true, kinkSheet_true_eq.1 true]
  rfl

/-- **The relation `T` behind the first Reidemeister move**: the disk on the loop, glued to the
disk with a handle on the loop, leaves a closed torus beside the curtain, that is twice the
identity of the strand; in both orders of the two. -/
theorem homMk_disks_comp_disksOfGenus_kink :
    Cob3l.homMk (Cobordism.disks strandSmoothing (kinkLoop true)) ≫
        Cob3l.homMk (Cobordism.disksOfGenus (kinkLoop true) strandSmoothing 1) =
          2 • 𝟙 (Cob3l.of strandSmoothing) ∧
      Cob3l.homMk (Cobordism.disksOfGenus strandSmoothing (kinkLoop false) 1) ≫
        Cob3l.homMk (Cobordism.disks (kinkLoop false) strandSmoothing) =
          2 • 𝟙 (Cob3l.of strandSmoothing) := by
  constructor
  · have h1 : Cob3l.homMk (Cobordism.disks strandSmoothing (kinkLoop true)) =
        Cob3l.homMk (kinkSheet strandSmoothing (kinkLoop true) false 0) :=
      congrArg Cob3l.homMk (kinkSheet_false_eq.2.2.1 true).symm
    have h2 : Cob3l.homMk (Cobordism.disksOfGenus (kinkLoop true) strandSmoothing 1) =
        Cob3l.homMk (kinkSheet (kinkLoop true) strandSmoothing false 1) :=
      congrArg Cob3l.homMk (kinkSheet_false_eq.2.1 true).symm
    rw [h1, h2, Cob3l.homMk_comp, kink_true_comp.2.1, Cob3l.homMk_addClosed_one,
      Cob3l.homMk_id, two_smul]
  · have h1 : Cob3l.homMk (Cobordism.disksOfGenus strandSmoothing (kinkLoop false) 1) =
        Cob3l.homMk (kinkSheet strandSmoothing (kinkLoop false) false 1) :=
      congrArg Cob3l.homMk (kinkSheet_false_eq.2.2.2 false).symm
    have h2 : Cob3l.homMk (Cobordism.disks (kinkLoop false) strandSmoothing) =
        Cob3l.homMk (kinkSheet (kinkLoop false) strandSmoothing false 0) :=
      congrArg Cob3l.homMk (kinkSheet_false_eq.1 false).symm
    rw [h1, h2, Cob3l.homMk_comp, kink_false_comp.2.1, Cob3l.homMk_addClosed_one,
      Cob3l.homMk_id, two_smul]

end BarNatan
